/-
Copyright 2026 John Thompson.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Cerny.RegularClusters.Support.Cluster

@[expose] public section

/-!
# Regular clusters, part 4: control layers, free blocks and the cluster-supported bridge

Setting of `RegularCluster`: `M` a DFA on `n` states, `C` a regular cluster of `m` states for the
free letters `Γ` (every `Γ`-word of length `ℓ` drives every state into `C`). Let `V` be the
zero-sum rows on `Q` and `R` the zero-sum rows supported on `C` (`RC`). Free letters preserve
`R`, and every `Γ`-word of length `ℓ` maps `V` into `R`.

## Results

1. `jointNilpotence.rel`, `jointNilpotence.index_le_finrank`: if every product of length `ℓ` of
   the maps `T_γ` sends `A` into `B` (both invariant, `B ≤ A`), then so does every product of
   length `dim A − dim B`. Proof: `W_0 = A`, `W_{j+1} = B + Σ_γ W_j T_γ` descends, and once it
   stops descending it is stuck at `W_ℓ = B`.
2. Control layers `L_j = span {u_f P_w : w has ≤ j controls}` (`Lg`), `L_{−1} = 0`, and the
   transient dimensions `δ_j = dim (L_j + R) − dim (L_{j−1} + R)` (`transientDim`).
3. `transientDimension.sum_le`: `Σ_{j ≤ r} δ_j = dim (L_r + R) − dim R ≤ n − m`.
4. `freeBlock.of_length_ge_transientDimension`: for `x ∈ L_j` and a `Γ`-word `v` with
   `|v| ≥ δ_j`, `x P_v ∈ L_{j−1} + R`.
5. `blockDichotomy`, `firstLongBlock.prefix_bound`: a word `w = w_0 b_1 w_1 ⋯ b_r w_r` either has
   a first long block (`w = π v ω` with `v` a `Γ`-word of length `δ_j`, `j` the number of
   controls of `π`, and `|π| ≤ Σ_{i<j} δ_i`), so `p = 1 + |π| + δ_j ≤ n − m + 1` and
   `N = n − p − s' ≥ m − 1 − s'` for `s' = r − j`; or
6. `allShortBlocks.length_bound`: all blocks are short and `|f w| ≤ n − m`.
7. `short_witness_orth`: in the relative-extension contradiction setting (no word of length
   `≤ n` extends `S` for any tail, lower levels orthogonal), every word with
   `|f w| ≤ n − m + 1` has `ν_τ(f w) = |S|` for every tail `τ`. The proof sums the pairings of
   `u_f P_w P_τ P_{ρ_g}` over `g ∈ G` (`ρ_g` a `Γ`-word of length `≤ m − 1` representing `g`,
   `exists_short_gword`): the sum vanishes by regularity, every term is `≤ 0` after rotating the
   tail, so the `g = 1` term vanishes.
8. `ClusterSupportedBridge` (the "stage 2" slot): relations for the `C`-supported component
   `z` of `u_f P_π P_v`. From it: `relative_extension_supported`,
   `reset_bound_supported` (`rt ≤ (m − 1)(n − 1) + m ℓ`) and `cerny_supported`.
-/

set_option linter.unusedSectionVars false

namespace Cerny.Multiscale.RegularCluster

open Finset Matrix Cerny.Core

/-! ### 1. Joint nilpotence -/

section JointNilpotence

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- `x T_{w_1} T_{w_2} ⋯`: apply `T_{w_1}` first. -/
def actW (T : ι → Module.End K V) : List ι → V → V
  | [], x => x
  | i :: w, x => actW T w (T i x)

variable {T : ι → Module.End K V}

theorem actW_add (w : List ι) (x y : V) : actW T w (x + y) = actW T w x + actW T w y := by
  induction w generalizing x y with
  | nil => rfl
  | cons i w ih => simp only [actW, map_add, ih]

theorem actW_zero (w : List ι) : actW T w (0 : V) = 0 := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [actW, map_zero, ih]

theorem actW_mem {B : Submodule K V} (hB : ∀ i, B ≤ B.comap (T i)) (w : List ι) {x : V}
    (hx : x ∈ B) : actW T w x ∈ B := by
  induction w generalizing x with
  | nil => exact hx
  | cons i w ih => exact ih (hB i hx)

/-- The descending chain `W_0 = A`, `W_{j+1} = B + Σ_i T_i(W_j)`. -/
def chainW (T : ι → Module.End K V) (A B : Submodule K V) : ℕ → Submodule K V
  | 0 => A
  | j + 1 => B ⊔ ⨆ i, (chainW T A B j).map (T i)

variable {A B : Submodule K V}

theorem chainW_succ (j : ℕ) : chainW T A B (j + 1) = B ⊔ ⨆ i, (chainW T A B j).map (T i) := rfl

theorem chainW_le (hBA : B ≤ A) (hA : ∀ i, A ≤ A.comap (T i)) (j : ℕ) : chainW T A B j ≤ A := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [chainW_succ]
    exact sup_le hBA (iSup_le fun i => Submodule.map_le_iff_le_comap.mpr (ih.trans (hA i)))

theorem le_chainW (hBA : B ≤ A) (j : ℕ) : B ≤ chainW T A B j := by
  cases j with
  | zero => exact hBA
  | succ j => exact le_sup_left

theorem chainW_succ_le (hBA : B ≤ A) (hA : ∀ i, A ≤ A.comap (T i)) (j : ℕ) :
    chainW T A B (j + 1) ≤ chainW T A B j := by
  induction j with
  | zero => exact chainW_le hBA hA 1
  | succ j ih =>
    rw [chainW_succ, chainW_succ (j := j)]
    exact sup_le_sup_left (iSup_mono fun i => Submodule.map_mono ih) _

theorem chainW_antitone (hBA : B ≤ A) (hA : ∀ i, A ≤ A.comap (T i)) {j k : ℕ} (h : j ≤ k) :
    chainW T A B k ≤ chainW T A B j :=
  (antitone_nat_of_succ_le (chainW_succ_le hBA hA)) h

theorem chainW_stable {j : ℕ} (h : chainW T A B (j + 1) = chainW T A B j) (k : ℕ) :
    chainW T A B (j + k) = chainW T A B j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← add_assoc, chainW_succ, ih, ← chainW_succ, h]

theorem actW_mem_chainW (w : List ι) {j : ℕ} {x : V} (hx : x ∈ chainW T A B j) :
    actW T w x ∈ chainW T A B (j + w.length) := by
  induction w generalizing j x with
  | nil => exact hx
  | cons i w ih =>
    have h1 : T i x ∈ chainW T A B (j + 1) := by
      rw [chainW_succ]
      exact Submodule.mem_sup_right
        (Submodule.mem_iSup_of_mem i (Submodule.mem_map_of_mem hx))
    have := ih h1
    rw [show j + 1 + w.length = j + (w.length + 1) by omega] at this
    simpa [actW] using this

theorem chainW_ell_le (hB : ∀ i, B ≤ B.comap (T i)) {ℓ : ℕ}
    (hnil : ∀ w : List ι, w.length = ℓ → ∀ x ∈ A, actW T w x ∈ B) :
    chainW T A B ℓ ≤ B := by
  have key : ∀ j, ∀ x ∈ chainW T A B j, ∀ w : List ι, w.length + j = ℓ → actW T w x ∈ B := by
    intro j
    induction j with
    | zero => intro x hx w hw; exact hnil w (by omega) x hx
    | succ j ih =>
      intro x hx w hw
      rw [chainW_succ, Submodule.mem_sup] at hx
      obtain ⟨b, hb, y, hy, rfl⟩ := hx
      rw [actW_add]
      refine add_mem (actW_mem hB w hb) ?_
      refine Submodule.iSup_induction _ (motive := fun y => actW T w y ∈ B) hy ?_ ?_ ?_
      · intro i y hy
        obtain ⟨z, hz, rfl⟩ := hy
        exact ih z hz (i :: w) (by simp; omega)
      · rw [actW_zero]; exact zero_mem _
      · intro y₁ y₂ h₁ h₂
        rw [actW_add]; exact add_mem h₁ h₂
  intro x hx
  exact key ℓ x hx [] (by simp)

variable [FiniteDimensional K V]

theorem chainW_dim (hBA : B ≤ A) (hA : ∀ i, A ≤ A.comap (T i)) (hB : ∀ i, B ≤ B.comap (T i))
    {ℓ : ℕ} (hnil : ∀ w : List ι, w.length = ℓ → ∀ x ∈ A, actW T w x ∈ B) (j : ℕ) :
    chainW T A B j = B ∨ Module.finrank K (chainW T A B j) + j ≤ Module.finrank K A := by
  induction j with
  | zero => right; simp [chainW]; rfl
  | succ j ih =>
    rcases ih with h | h
    · left
      exact le_antisymm ((chainW_succ_le hBA hA j).trans h.le) (le_chainW hBA _)
    · by_cases hs : chainW T A B (j + 1) = chainW T A B j
      · left
        refine le_antisymm ?_ (le_chainW hBA _)
        rw [hs]
        have h1 := chainW_stable hs ℓ
        rw [← h1]
        exact (chainW_antitone hBA hA (by omega : ℓ ≤ j + ℓ)).trans (chainW_ell_le hB hnil)
      · right
        have hlt : chainW T A B (j + 1) < chainW T A B j :=
          lt_of_le_of_ne (chainW_succ_le hBA hA j) hs
        have := Submodule.finrank_lt_finrank_of_lt hlt
        omega

/-- **Relative joint nilpotence.** If `B ≤ A` are invariant under every `T_i` and every product
of length `ℓ` maps `A` into `B`, then every product of length at least `dim A − dim B` maps `A`
into `B`. -/
theorem jointNilpotence.rel (hBA : B ≤ A) (hA : ∀ i, A ≤ A.comap (T i))
    (hB : ∀ i, B ≤ B.comap (T i)) {ℓ : ℕ}
    (hnil : ∀ w : List ι, w.length = ℓ → ∀ x ∈ A, actW T w x ∈ B) :
    ∀ w : List ι, Module.finrank K A - Module.finrank K B ≤ w.length →
      ∀ x ∈ A, actW T w x ∈ B := by
  set d := Module.finrank K A - Module.finrank K B
  have hd : chainW T A B d = B := by
    rcases chainW_dim hBA hA hB hnil d with h | h
    · exact h
    · by_contra hne
      have hlt : B < chainW T A B d := lt_of_le_of_ne (le_chainW hBA d) (Ne.symm hne)
      have h1 := Submodule.finrank_lt_finrank_of_lt hlt
      have h2 := Submodule.finrank_mono hBA
      omega
  intro w hw x hx
  have h1 := actW_mem_chainW (T := T) (A := A) (B := B) w (j := 0) hx
  rw [zero_add] at h1
  exact hd ▸ chainW_antitone hBA hA hw h1

/-- **Joint nilpotence.** If every product of length `ℓ` of the `T_i` vanishes on `V`, then
every product of length at least `dim V` vanishes. -/
theorem jointNilpotence.index_le_finrank {ℓ : ℕ}
    (hnil : ∀ w : List ι, w.length = ℓ → ∀ x : V, actW T w x = 0) :
    ∀ w : List ι, Module.finrank K V ≤ w.length → ∀ x : V, actW T w x = 0 := by
  intro w hw x
  have := jointNilpotence.rel (A := ⊤) (B := ⊥) (T := T) bot_le (fun _ _ _ => trivial)
    (fun i x hx => by
      rw [Submodule.mem_bot] at hx
      rw [Submodule.mem_comap, hx, map_zero]; exact zero_mem _)
    (fun w hw x _ => by rw [Submodule.mem_bot]; exact hnil w hw x) w
    (by rw [finrank_top, finrank_bot]; omega) x trivial
  rwa [Submodule.mem_bot] at this

end JointNilpotence

/-! ### 2–4. Control layers, transient dimensions, free blocks -/

section Layers

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq α]
variable {M : DFA α σ} {Γ : Finset α} {C : Finset σ}

/-- `R`: the zero-sum rows supported on `C`. -/
def RC (C : Finset σ) : Submodule ℚ (σ → ℚ) where
  carrier := {v | (∀ q, q ∉ C → v q = 0) ∧ ∑ q, v q = 0}
  add_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    exact ⟨fun q hq => by simp [ha1 q hq, hb1 q hq], by simp [Finset.sum_add_distrib, ha2, hb2]⟩
  zero_mem' := ⟨fun _ _ => rfl, by simp⟩
  smul_mem' := by
    rintro c a ⟨ha1, ha2⟩
    exact ⟨fun q hq => by simp [ha1 q hq], by simp [← Finset.mul_sum, ha2]⟩

theorem mem_RC {v : σ → ℚ} : v ∈ RC C ↔ (∀ q, q ∉ C → v q = 0) ∧ ∑ q, v q = 0 := Iff.rfl

theorem RC_le_zeroSum : RC C ≤ DFA.zeroSum ℚ σ := fun _ hv => DFA.mem_zeroSum.mpr hv.2

theorem YC_apply_eq_zero {v : σ → ℚ} (hv : v ∈ YC C) : ∀ q, q ∉ C → v q = 0 := by
  intro q hq
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    show (Pi.single (c : σ) (1 : ℚ) : σ → ℚ) q = 0
    rw [Pi.single_apply, ite_eq_right]
    rintro rfl
    exact hq c.2
  | zero => rfl
  | add x y _ _ hx hy => simp [hx, hy]
  | smul t x _ hx => simp [hx]

theorem finrank_zeroSum_eq [Nonempty σ] :
    Module.finrank ℚ (DFA.zeroSum ℚ σ) = Fintype.card σ - 1 := by
  have h1 := Submodule.finrank_quotient_add_finrank (DFA.zeroSum ℚ σ)
  rw [OneCluster.finrank_quot_zeroSum, Module.finrank_fintype_fun_eq_card] at h1
  omega

/-- `dim R ≥ m − 1`. -/
theorem finrank_RC_ge : C.card - 1 ≤ Module.finrank ℚ (RC C) := by
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · have : C.card ≤ Fintype.card σ := card_le_univ _
    rw [Fintype.card_eq_zero] at this
    omega
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (YC C) (DFA.zeroSum ℚ σ)
  have h2 : Module.finrank ℚ (YC C ⊔ DFA.zeroSum ℚ σ : Submodule ℚ (σ → ℚ)) ≤ Fintype.card σ :=
    (Submodule.finrank_le _).trans (by rw [Module.finrank_fintype_fun_eq_card])
  have h4 : Module.finrank ℚ (YC C ⊓ DFA.zeroSum ℚ σ : Submodule ℚ (σ → ℚ)) ≤
      Module.finrank ℚ (RC C) :=
    Submodule.finrank_mono fun v hv => ⟨YC_apply_eq_zero hv.1, DFA.mem_zeroSum.mp hv.2⟩
  rw [finrank_YC, finrank_zeroSum_eq] at h1
  omega

theorem vecMul_wordMatrix_apply' (x : σ → ℚ) (u : List α) (d : σ) :
    (x ᵥ* M.wordMatrix ℚ u) d = ∑ q, if M.evalFrom q u = d then x q else 0 := by
  simp [Matrix.vecMul, dotProduct]

/-- `x P_u` vanishes off `C` when every state in the support of `x` is driven into `C` by `u`. -/
theorem vecMul_eq_zero_off (x : σ → ℚ) (u : List α)
    (hx : ∀ q, x q ≠ 0 → M.evalFrom q u ∈ C) : ∀ d, d ∉ C → (x ᵥ* M.wordMatrix ℚ u) d = 0 := by
  intro d hd
  rw [vecMul_wordMatrix_apply']
  refine Finset.sum_eq_zero fun q _ => ?_
  split_ifs with h
  · by_contra hne
    exact hd (h ▸ hx q hne)
  · rfl

/-- A word driving every state into `C` maps zero-sum rows into `R`. -/
theorem vecMul_mem_RC_of_tail {x : σ → ℚ} (hx : x ∈ DFA.zeroSum ℚ σ) {u : List α}
    (hu : ∀ q, M.evalFrom q u ∈ C) : x ᵥ* M.wordMatrix ℚ u ∈ RC C :=
  ⟨vecMul_eq_zero_off x u fun q _ => hu q, by
    rw [DFA.sum_vecMul_wordMatrix]; exact DFA.mem_zeroSum.mp hx⟩

/-- Free words preserve `R`. -/
theorem vecMul_mem_RC_of_gword (h : IsGammaPerm M Γ C) {x : σ → ℚ} (hx : x ∈ RC C) {u : List α}
    (hu : IsGWord Γ u) : x ᵥ* M.wordMatrix ℚ u ∈ RC C :=
  ⟨vecMul_eq_zero_off x u fun q hq => h.evalFrom_mem hu q (by
      by_contra hqC; exact hq (hx.1 q hqC)), by
    rw [DFA.sum_vecMul_wordMatrix]; exact hx.2⟩

theorem RC_Tb (h : IsGammaPerm M Γ C) {a : α} (ha : a ∈ Γ) {x : σ → ℚ} (hx : x ∈ RC C) :
    OneCluster.Tb M a x ∈ RC C :=
  vecMul_mem_RC_of_gword h hx (fun b hb => by simp at hb; exact hb ▸ ha)

variable (M Γ C) in
/-- The transient dimension `δ_j = dim (L_j + R) − dim (L_{j−1} + R)`. -/
noncomputable def transientDim (j : ℕ) : ℕ :=
  Module.finrank ℚ (Lg M Γ C j ⊔ RC C : Submodule ℚ (σ → ℚ)) -
    Module.finrank ℚ (OneCluster.Lm (Lg M Γ C) j ⊔ RC C : Submodule ℚ (σ → ℚ))

theorem transientDim_sum_add (r : ℕ) :
    ∑ j ∈ range (r + 1), transientDim M Γ C j + Module.finrank ℚ (RC C) =
      Module.finrank ℚ (Lg M Γ C r ⊔ RC C : Submodule ℚ (σ → ℚ)) := by
  induction r with
  | zero =>
    have := Submodule.finrank_mono (le_sup_right : RC C ≤ Lg M Γ C 0 ⊔ RC C)
    have hδ : transientDim M Γ C 0 =
        Module.finrank ℚ (Lg M Γ C 0 ⊔ RC C : Submodule ℚ (σ → ℚ)) -
          Module.finrank ℚ (RC C) := by
      rw [transientDim, show OneCluster.Lm (Lg M Γ C) 0 ⊔ RC C = RC C from bot_sup_eq _]
    rw [zero_add, range_one, sum_singleton, hδ]
    omega
  | succ r ih =>
    have := Submodule.finrank_mono (sup_le_sup_right (Lg_mono (M := M) (Γ := Γ) (C := C) r)
      (RC C))
    have hδ : transientDim M Γ C (r + 1) =
        Module.finrank ℚ (Lg M Γ C (r + 1) ⊔ RC C : Submodule ℚ (σ → ℚ)) -
          Module.finrank ℚ (Lg M Γ C r ⊔ RC C : Submodule ℚ (σ → ℚ)) := rfl
    rw [sum_range_succ, hδ]
    omega

/-- **Telescoping.** `Σ_{j ≤ r} δ_j = dim (L_r + R) − dim R ≤ n − m`. -/
theorem transientDimension.sum_le (r : ℕ) :
    ∑ j ∈ range (r + 1), transientDim M Γ C j ≤ Fintype.card σ - C.card := by
  have h1 := transientDim_sum_add (M := M) (Γ := Γ) (C := C) r
  have h2 : Module.finrank ℚ (Lg M Γ C r ⊔ RC C : Submodule ℚ (σ → ℚ)) ≤
      Module.finrank ℚ (DFA.zeroSum ℚ σ) :=
    Submodule.finrank_mono (sup_le (Lg_le_zeroSum r) RC_le_zeroSum)
  have h3 := OneCluster.finrank_zeroSum_le (σ := σ)
  have h4 := finrank_RC_ge (C := C)
  have h5 : C.card ≤ Fintype.card σ := card_le_univ _
  omega

theorem exists_list_subtype {v : List α} (hv : IsGWord Γ v) :
    ∃ vs : List Γ, vs.map Subtype.val = v := by
  induction v with
  | nil => exact ⟨[], rfl⟩
  | cons a v ih =>
    obtain ⟨vs, hvs⟩ := ih fun b hb => hv b (List.mem_cons_of_mem _ hb)
    exact ⟨⟨a, hv a (List.mem_cons_self ..)⟩ :: vs, by simp [hvs]⟩

theorem actW_Tb (vs : List Γ) (x : σ → ℚ) :
    actW (fun a : Γ => OneCluster.Tb M a.1) vs x = x ᵥ* M.wordMatrix ℚ (vs.map Subtype.val) := by
  induction vs generalizing x with
  | nil => simp [actW]
  | cons a vs ih =>
    rw [actW, ih, OneCluster.Tb, vecMulLinear_apply, vecMul_vecMul, ← DFA.wordMatrix_append]
    rfl

/-- **Free blocks.** For `x ∈ L_j` and a `Γ`-word `v` with `|v| ≥ δ_j`, `x P_v ∈ L_{j−1} + R`
(joint nilpotence on `(L_j + R)/(L_{j−1} + R)`, where every `Γ^ℓ` word acts by zero). -/
theorem freeBlock.of_length_ge_transientDimension (h : IsGammaPerm M Γ C) {ℓ : ℕ}
    (htail : ∀ u : List α, (∀ a ∈ u, a ∈ Γ) → u.length = ℓ → ∀ q, M.evalFrom q u ∈ C)
    (j : ℕ) {x : σ → ℚ} (hx : x ∈ Lg M Γ C j) {v : List α} (hv : IsGWord Γ v)
    (hlen : transientDim M Γ C j ≤ v.length) :
    x ᵥ* M.wordMatrix ℚ v ∈ OneCluster.Lm (Lg M Γ C) j ⊔ RC C := by
  obtain ⟨vs, rfl⟩ := exists_list_subtype hv
  set T : Γ → Module.End ℚ (σ → ℚ) := fun a => OneCluster.Tb M a.1
  have hA : ∀ i, (Lg M Γ C j ⊔ RC C) ≤ (Lg M Γ C j ⊔ RC C).comap (T i) := by
    intro i y hy
    rw [Submodule.mem_comap]
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add]
    exact add_mem (Submodule.mem_sup_left (Lg_T i.2 j a ha))
      (Submodule.mem_sup_right (RC_Tb h i.2 hb))
  have hB : ∀ i, (OneCluster.Lm (Lg M Γ C) j ⊔ RC C) ≤
      (OneCluster.Lm (Lg M Γ C) j ⊔ RC C).comap (T i) := by
    intro i y hy
    rw [Submodule.mem_comap]
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add]
    exact add_mem (Submodule.mem_sup_left (OneCluster.T_Lm (fun j => Lg_T i.2 j) ha))
      (Submodule.mem_sup_right (RC_Tb h i.2 hb))
  have hBA : OneCluster.Lm (Lg M Γ C) j ⊔ RC C ≤ Lg M Γ C j ⊔ RC C :=
    sup_le_sup_right (OneCluster.Lm_le Lg_mono j) _
  have hnil : ∀ w : List Γ, w.length = ℓ → ∀ y ∈ Lg M Γ C j ⊔ RC C,
      actW T w y ∈ OneCluster.Lm (Lg M Γ C) j ⊔ RC C := by
    intro w hw y hy
    rw [actW_Tb]
    refine Submodule.mem_sup_right (vecMul_mem_RC_of_tail
      ((sup_le (Lg_le_zeroSum j) RC_le_zeroSum) hy) (htail _ ?_ (by simp [hw])))
    intro a ha
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
    exact b.2
  have := jointNilpotence.rel hBA hA hB hnil vs (by simpa [transientDim] using hlen) x
    (Submodule.mem_sup_left hx)
  rwa [actW_Tb] at this

end Layers

/-! ### 5–6. Blocks of a word -/

section Blocks

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq α]
variable {M : DFA α σ} {Γ : Finset α} {C : Finset σ}

theorem blockDichotomy_aux (δ : ℕ → ℕ) (w : List α) :
    ∀ (c : ℕ) (g : List α), IsGWord Γ g → g.length < δ c →
      (∃ π v ω : List α, g ++ w = π ++ v ++ ω ∧ IsGWord Γ v ∧ v.length = δ (c + ctrlD Γ π) ∧
        π.length ≤ ∑ i ∈ range (ctrlD Γ π), δ (c + i)) ∨
      (g ++ w).length + 1 ≤ ∑ i ∈ range (ctrlD Γ (g ++ w) + 1), δ (c + i) := by
  have e : ∀ c k, ∑ i ∈ range k, δ (c + 1 + i) = ∑ i ∈ range k, δ (c + (i + 1)) :=
    fun c k => sum_congr rfl fun i _ => by rw [show c + 1 + i = c + (i + 1) by omega]
  induction w with
  | nil =>
    intro c g hg hlt
    right
    rw [List.append_nil, ctrlD_of_forall_mem hg]
    simpa using hlt
  | cons a w ih =>
    intro c g hg hlt
    by_cases ha : a ∈ Γ
    · have hg' : IsGWord Γ (g ++ [a]) :=
        isGWord_append hg (fun b hb => by simp at hb; exact hb ▸ ha)
      by_cases hl : (g ++ [a]).length < δ c
      · have := ih c (g ++ [a]) hg' hl
        simpa using this
      · left
        refine ⟨[], g ++ [a], w, by simp, hg', ?_, by simp [ctrlD]⟩
        have hc0 : ctrlD Γ ([] : List α) = 0 := rfl
        rw [hc0, add_zero]
        simp only [List.length_append, List.length_singleton] at hl hlt ⊢
        omega
    · have hga : ctrlD Γ (g ++ [a]) = 1 := by
        rw [ctrlD_append, ctrlD_of_forall_mem hg, ctrlD_singleton, ite_eq_right ha]
      by_cases h0 : δ (c + 1) = 0
      · left
        refine ⟨g ++ [a], [], w, by simp, fun _ h => by simp at h, ?_, ?_⟩
        · rw [hga]; simp [h0]
        · rw [hga]; simp; omega
      · rcases ih (c + 1) [] (fun _ h => by simp at h) (by simp; omega) with
          ⟨π, v, ω, he, hv, hvl, hπ⟩ | hr
        · left
          have hc : ctrlD Γ (g ++ a :: π) = ctrlD Γ π + 1 := by
            rw [ctrlD_append, ctrlD_of_forall_mem hg]; simp [ctrlD, ha]; omega
          refine ⟨g ++ a :: π, v, ω, ?_, hv, ?_, ?_⟩
          · simp only [List.nil_append] at he; simp [he]
          · rw [hvl, hc]; congr 1; omega
          · rw [hc, sum_range_succ', ← e]
            simp only [List.length_append, List.length_cons, add_zero]
            omega
        · right
          have hc : ctrlD Γ (g ++ a :: w) = ctrlD Γ w + 1 := by
            rw [ctrlD_append, ctrlD_of_forall_mem hg]; simp [ctrlD, ha]; omega
          simp only [List.nil_append] at hr
          rw [hc, sum_range_succ', ← e]
          simp only [List.length_append, List.length_cons, add_zero]
          omega

/-- **Block dichotomy.** Write `w = w_0 b_1 w_1 ⋯ b_r w_r`. Either some block is long: there are
`π, v, ω` with `w = π v ω`, `v` a `Γ`-word with `|v| = δ_j` where `j = ctrl(π)`, and
`|π| ≤ Σ_{i<j} δ_i` (all earlier blocks short); or every block is short and
`|w| + 1 ≤ Σ_{i ≤ r} δ_i`. -/
theorem blockDichotomy (δ : ℕ → ℕ) (w : List α) :
    (∃ π v ω : List α, w = π ++ v ++ ω ∧ IsGWord Γ v ∧ v.length = δ (ctrlD Γ π) ∧
      π.length ≤ ∑ i ∈ range (ctrlD Γ π), δ i) ∨
    w.length + 1 ≤ ∑ i ∈ range (ctrlD Γ w + 1), δ i := by
  by_cases h0 : δ 0 = 0
  · left
    exact ⟨[], [], w, by simp, fun _ h => by simp at h, by simp [ctrlD, h0], by simp [ctrlD]⟩
  · have := blockDichotomy_aux (Γ := Γ) δ w 0 [] (fun _ h => by simp at h) (by simp; omega)
    simpa using this

/-- **First long block.** With `j = ctrl(π) ≤ r` and earlier blocks short, the prefix length
`p = 1 + |π| + δ_j` is at most `n − m + 1`, and for `s' = r − j` the remaining free budget
`N = n − p − s'` is at least `m − 1 − s'`. -/
theorem firstLongBlock.prefix_bound {r : ℕ} {π : List α} (hj : ctrlD Γ π ≤ r)
    (hπ : π.length ≤ ∑ i ∈ range (ctrlD Γ π), transientDim M Γ C i) :
    1 + π.length + transientDim M Γ C (ctrlD Γ π) ≤ Fintype.card σ - C.card + 1 ∧
      C.card - 1 - (r - ctrlD Γ π) ≤
        Fintype.card σ - (1 + π.length + transientDim M Γ C (ctrlD Γ π)) - (r - ctrlD Γ π) := by
  have h1 := transientDimension.sum_le (M := M) (Γ := Γ) (C := C) r
  have h2 : ∑ i ∈ range (ctrlD Γ π + 1), transientDim M Γ C i ≤
      ∑ i ∈ range (r + 1), transientDim M Γ C i :=
    sum_le_sum_of_subset (range_subset_range.mpr (by omega))
  rw [sum_range_succ] at h2
  have h5 : C.card ≤ Fintype.card σ := card_le_univ _
  constructor <;> omega

/-- **All blocks short.** If every block is short, `|f w| ≤ n − m`. -/
theorem allShortBlocks.length_bound (f : α) (w : List α)
    (hw : ¬ ∃ π v ω : List α, w = π ++ v ++ ω ∧ IsGWord Γ v ∧
      v.length = transientDim M Γ C (ctrlD Γ π) ∧
      π.length ≤ ∑ i ∈ range (ctrlD Γ π), transientDim M Γ C i) :
    (f :: w).length ≤ Fintype.card σ - C.card := by
  rcases blockDichotomy (Γ := Γ) (transientDim M Γ C) w with h | h
  · exact absurd h hw
  · have := transientDimension.sum_le (M := M) (Γ := Γ) (C := C) (ctrlD Γ w)
    simp only [List.length_cons]
    omega

end Blocks

/-! ### 7. Short words: averaging over the group -/

section Short

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq α]
variable {M : DFA α σ} {Γ : Finset α} {C : Finset σ} {G : Type*} [Group G] {e : C ≃ G}
  {φ : α → G} {ℓ : ℕ}

/-- A `Γ`-word acts on `C` as right translation by the product of its letters. -/
theorem IsRegularCluster.evalFrom_gword (hR : IsRegularCluster M Γ C G e φ ℓ) {ρ : List α}
    (hρ : IsGWord Γ ρ) (q : σ) (hq : q ∈ C) :
    ∃ h : M.evalFrom q ρ ∈ C, e ⟨M.evalFrom q ρ, h⟩ = e ⟨q, hq⟩ * (ρ.map φ).prod := by
  induction ρ generalizing q with
  | nil => exact ⟨hq, by simp⟩
  | cons a ρ ih =>
    have ha := hρ a (List.mem_cons_self ..)
    obtain ⟨h1, he⟩ := ih (fun b hb => hρ b (List.mem_cons_of_mem _ hb)) (M.step q a)
      (hR.stable a ha q hq)
    refine ⟨h1, ?_⟩
    rw [List.map_cons, List.prod_cons, ← mul_assoc, ← hR.transl a ha q hq]
    exact he

/-- **Cayley digraph diameter.** If `φ(Γ)` generates the finite group `G`, every element is the
product of a `Γ`-word of length at most `|G| − 1`. -/
theorem exists_short_gword [Fintype G] (hgen : Subgroup.closure (φ '' (Γ : Set α)) = ⊤)
    (g : G) : ∃ ρ : List α, IsGWord Γ ρ ∧ ρ.length + 1 ≤ Fintype.card G ∧ (ρ.map φ).prod = g := by
  classical
  let B : ℕ → Finset G := fun k =>
    univ.filter fun g => ∃ ρ : List α, IsGWord Γ ρ ∧ ρ.length ≤ k ∧ (ρ.map φ).prod = g
  have hB1 : ∀ k, (1 : G) ∈ B k := fun k =>
    mem_filter.mpr ⟨mem_univ _, [], fun _ h => by simp at h, by simp, rfl⟩
  have hmono : ∀ k, B k ⊆ B (k + 1) := by
    intro k g hg
    obtain ⟨ρ, hρ, hl, he⟩ := (mem_filter.mp hg).2
    exact mem_filter.mpr ⟨mem_univ _, ρ, hρ, by omega, he⟩
  have hclosed : ∀ k, B (k + 1) ⊆ B k → B k = univ := by
    intro k hk
    have hstep : ∀ a ∈ Γ, ∀ g ∈ B k, g * φ a ∈ B k := by
      intro a ha g hg
      obtain ⟨ρ, hρ, hl, rfl⟩ := (mem_filter.mp hg).2
      exact hk (mem_filter.mpr ⟨mem_univ _, ρ ++ [a],
        isGWord_append hρ (fun b hb => by simp at hb; exact hb ▸ ha), by simp; omega,
        by simp⟩)
    have hall : ∀ x ∈ Subgroup.closure (φ '' (Γ : Set α)), ∀ g ∈ B k, g * x ∈ B k := by
      intro x hx
      induction hx using Subgroup.closure_induction with
      | mem x hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        exact hstep a ha
      | one => intro g hg; rwa [mul_one]
      | mul x y _ _ hx hy =>
        intro g hg
        rw [← mul_assoc]
        exact hy _ (hx g hg)
      | inv x _ hx =>
        intro g hg
        obtain ⟨g', hg', he⟩ := Finset.surj_on_of_inj_on_of_card_le (s := B k) (t := B k)
          (fun g _ => g * x) (fun g hg => hx g hg) (fun a b _ _ h => mul_right_cancel h) le_rfl
          g hg
        rw [he, mul_inv_cancel_right]
        exact hg'
    ext g
    simp only [mem_univ, iff_true]
    have := hall g (hgen ▸ Subgroup.mem_top g) 1 (hB1 k)
    rwa [one_mul] at this
  have hcard : ∀ k, B k = univ ∨ k + 1 ≤ (B k).card := by
    intro k
    induction k with
    | zero => right; exact card_pos.mpr ⟨1, hB1 0⟩
    | succ k ih =>
      by_cases hs : B (k + 1) ⊆ B k
      · left
        have := hclosed k hs
        exact eq_univ_of_forall fun g => hmono k (this ▸ mem_univ g)
      · rcases ih with h | h
        · exact absurd (h ▸ subset_univ _) hs
        · right
          have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hmono k, fun he => hs (he ▸ subset_rfl)⟩)
          omega
  have hG : 0 < Fintype.card G := Fintype.card_pos
  have hBu : B (Fintype.card G - 1) = univ := by
    rcases hcard (Fintype.card G - 1) with h | h
    · exact h
    · exact eq_univ_of_card _ (le_antisymm (card_le_univ _) (by omega))
  have hg : g ∈ B (Fintype.card G - 1) := hBu ▸ mem_univ g
  obtain ⟨ρ, hρ, hl, he⟩ := (mem_filter.mp hg).2
  exact ⟨ρ, hρ, by omega, he⟩

theorem sum_indS_regular [Fintype G] (hR : IsRegularCluster M Γ C G e φ ℓ) (ρ : G → List α)
    (hρ : ∀ g, IsGWord Γ (ρ g)) (hρg : ∀ g, ((ρ g).map φ).prod = g) {S : Finset σ}
    (hS : S ⊆ C) (q : σ) (hq : q ∈ C) :
    ∑ g, indS S (M.evalFrom q (ρ g)) = S.card := by
  have h1 : ∀ g, M.evalFrom q (ρ g) = (e.symm (e ⟨q, hq⟩ * g) : σ) := by
    intro g
    obtain ⟨h, he⟩ := hR.evalFrom_gword (hρ g) q hq
    rw [hρg] at he
    rw [(e.symm_apply_eq).mpr he.symm]
  simp_rw [h1]
  let E : G ≃ C := (Equiv.mulLeft (e ⟨q, hq⟩)).trans e.symm
  rw [show (∑ g, indS S (e.symm (e ⟨q, hq⟩ * g) : σ)) = ∑ g, indS S (E g : σ) from rfl,
    Equiv.sum_comp E (fun c : C => indS S (c : σ)), Finset.sum_coe_sort C (fun x => indS S x)]
  simp only [indS]
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS]

/-- **Regular averaging.** For `z` supported on `C` with zero sum and words `ρ_g` representing
every `g ∈ G` once, `Σ_g ⟨z P_{ρ_g}, [S]⟩ = |S| Σ_q z_q = 0`. -/
theorem sum_regular_pair_zero [Fintype G] (hR : IsRegularCluster M Γ C G e φ ℓ)
    (ρ : G → List α) (hρ : ∀ g, IsGWord Γ (ρ g)) (hρg : ∀ g, ((ρ g).map φ).prod = g)
    {S : Finset σ} (hS : S ⊆ C) (z : σ → ℚ) (hz : ∀ q, q ∉ C → z q = 0)
    (hz0 : ∑ q, z q = 0) :
    ∑ g, (z ᵥ* M.wordMatrix ℚ (ρ g)) ⬝ᵥ indS S = 0 := by
  have h1 : ∀ g, (z ᵥ* M.wordMatrix ℚ (ρ g)) ⬝ᵥ indS S =
      ∑ q, z q * indS S (M.evalFrom q (ρ g)) := by
    intro g
    rw [← Matrix.dotProduct_mulVec]
    simp only [dotProduct, DFA.wordMatrix_mulVec]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ q, ∑ g, z q * indS S (M.evalFrom q (ρ g)) = z q * S.card := by
    intro q
    rw [← Finset.mul_sum]
    by_cases hq : q ∈ C
    · rw [sum_indS_regular hR ρ hρ hρg hS q hq]
    · rw [hz q hq, zero_mul, zero_mul]
  simp_rw [h2]
  rw [← Finset.sum_mul, hz0, zero_mul]

/-- **Short witnesses (Case B).** In the relative-extension contradiction setting (no word of
length `≤ n` extends `S ⊆ C` relative to any tail; all lower levels orthogonal), every word
with `|f w| ≤ n − m + 1` and at most `r` controls has `ν_τ(f w) = |S|` for every tail `τ`. -/
theorem short_witness_orth [Fintype G] (hR : IsRegularCluster M Γ C G e φ ℓ) {S : Finset σ}
    (hS : S ⊆ C)
    (hshort : ∀ τ ∈ tailSet Γ ℓ, ∀ w : List α, w.length ≤ Fintype.card σ → nu M C τ S w ≤ S.card)
    {r : ℕ} (hprev : ∀ r' < r, ∀ τ ∈ tailSet Γ ℓ, OrthG M Γ C τ S r')
    (f : α) (w : List α) (hw : ctrlD Γ w ≤ r) (hlen : w.length + C.card ≤ Fintype.card σ)
    {τ : List α} (hτ : τ ∈ tailSet Γ ℓ) :
    nu M C τ S (f :: w) = S.card := by
  classical
  have hcardG : Fintype.card G = C.card := by
    rw [← Fintype.card_coe C]; exact (Fintype.card_congr e).symm
  have hm : 0 < C.card := card_pos.mpr ⟨_, (e.symm 1).2⟩
  have hex : ∀ g : G, ∃ ρ : List α, IsGWord Γ ρ ∧ ρ.length + 1 ≤ C.card ∧
      (ρ.map φ).prod = g ∧ (g = 1 → ρ = []) := by
    intro g
    by_cases hg : g = 1
    · exact ⟨[], fun _ h => by simp at h, Nat.succ_le_of_lt hm, by simp [hg], fun _ => rfl⟩
    · obtain ⟨ρ, h1, h2, h3⟩ := exists_short_gword hR.gen g
      exact ⟨ρ, h1, hcardG ▸ h2, h3, fun h => absurd h hg⟩
  choose ρ hρ hρl hρg hρ1 using hex
  have h := hR.isGammaPerm
  set z := tailRow M C τ f w with hzdef
  have hτC : ∀ q, M.evalFrom q τ ∈ C := hR.tail τ hτ.1 hτ.2
  have hz : ∀ q, q ∉ C → z q = 0 :=
    vecMul_eq_zero_off _ _ (fun q _ => by rw [DFA.evalFrom_of_append]; exact hτC _)
  have hz0 : ∑ q, z q = 0 := by
    rw [hzdef, tailRow, DFA.sum_vecMul_wordMatrix]
    exact DFA.mem_zeroSum.mp (uC_mem_zeroSum f)
  have hsum := sum_regular_pair_zero hR ρ hρ hρg hS z hz hz0
  have hterm : ∀ g, (z ᵥ* M.wordMatrix ℚ (ρ g)) ⬝ᵥ indS S ≤ 0 := by
    intro g
    set W := τ ++ ρ g with hW
    set σg := W.take (ρ g).length with hσg
    set τg := W.drop (ρ g).length with hτgdef
    have hWG : IsGWord Γ W := isGWord_append hτ.1 (hρ g)
    have hτg : τg ∈ tailSet Γ ℓ :=
      ⟨fun a ha => hWG a (List.mem_of_mem_drop ha), by simp [τg, W, hτ.2]⟩
    have hσG : IsGWord Γ σg := fun a ha => hWG a (List.mem_of_mem_take ha)
    have hσl : σg.length = (ρ g).length := by simp [σg, W]
    have hrow : z ᵥ* M.wordMatrix ℚ (ρ g) = tailRow M C τg f (w ++ σg) := by
      have hw' : (w ++ τ) ++ ρ g = (w ++ σg) ++ τg := by
        simp only [σg, τg, W, List.append_assoc, List.take_append_drop]
      rw [hzdef, tailRow, tailRow, vecMul_vecMul, ← DFA.wordMatrix_append, hw']
    rw [hrow, pair_tailRow, nu_eq_card h hτg.1 hS (fun r' hr => hprev r' hr _ hτg) (w ++ σg)
      (by rw [ctrlD_append, ctrlD_of_forall_mem hσG]; omega), sub_nonpos]
    have hl := hρl g
    exact_mod_cast hshort _ hτg _ (by simp only [List.length_cons, List.length_append]; omega)
  have h1 := (Finset.sum_eq_zero_iff_of_nonpos (fun g _ => hterm g)).mp hsum 1 (mem_univ _)
  rw [hρ1 1 rfl, DFA.wordMatrix_nil, vecMul_one, hzdef, pair_tailRow,
    nu_eq_card h hτ.1 hS (fun r' hr => hprev r' hr _ hτ) w hw, sub_eq_zero] at h1
  exact_mod_cast h1

end Short

/-! ### 8. The cluster-supported bridge -/

section SupportedBridge

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq α]
variable {M : DFA α σ} {Γ : Finset α} {C : Finset σ}

theorem Lg_word {k : ℕ} {v : σ → ℚ} (hv : v ∈ Lg M Γ C k) (u : List α) :
    v ᵥ* M.wordMatrix ℚ u ∈ Lg M Γ C (k + ctrlD Γ u) := by
  induction u generalizing v k with
  | nil => simpa [ctrlD] using hv
  | cons b u ih =>
    have h1 : OneCluster.Tb M b v ∈ Lg M Γ C (k + (if b ∈ Γ then 0 else 1)) :=
      Lg_Tb b le_rfl v hv
    have := ih h1
    rw [OneCluster.Tb, vecMulLinear_apply, vecMul_vecMul, ← DFA.wordMatrix_append] at this
    have e : [b] ++ u = b :: u := rfl
    rw [e, add_assoc] at this
    exact this

theorem Lg_mono' {j k : ℕ} (h : j ≤ k) : Lg M Γ C j ≤ Lg M Γ C k :=
  (monotone_nat_of_le_succ (Lg_mono (M := M) (Γ := Γ) (C := C))) h

theorem Lm_mono {j k : ℕ} (h : j ≤ k) :
    OneCluster.Lm (Lg M Γ C) j ≤ OneCluster.Lm (Lg M Γ C) k := by
  cases j with
  | zero => exact bot_le
  | succ j =>
    cases k with
    | zero => omega
    | succ k => exact Lg_mono' (by omega)

theorem Lm_word {j s : ℕ} {v : σ → ℚ} (hv : v ∈ OneCluster.Lm (Lg M Γ C) j) {u : List α}
    (hu : ctrlD Γ u ≤ s) : v ᵥ* M.wordMatrix ℚ u ∈ OneCluster.Lm (Lg M Γ C) (j + s) := by
  cases j with
  | zero =>
    rw [OneCluster.Lm, Submodule.mem_bot] at hv
    rw [hv, zero_vecMul]
    exact zero_mem _
  | succ j =>
    rw [show j + 1 + s = (j + s) + 1 by omega]
    exact Lg_mono' (by omega) (Lg_word hv u)

variable (M Γ C) in
/-- **The cluster-supported bridge ("stage 2").** Let `f` be a control and `π v` a prefix in
which `v` is the first long block: `v` is a `Γ`-word of length `δ_j` (`j = ctrl(π)`) and the
earlier blocks are short (`|π| ≤ Σ_{i<j} δ_i`). Let `z ∈ R` be a `C`-supported component of
`x = u_f P_π P_v` modulo `L_{j−1}` (`x − z ∈ L_{j−1}`; one exists by
`freeBlock.of_length_ge_transientDimension`). For every tail `τ ∈ T` and every suffix `ω` with
`|f π v ω| ≤ n − 1`, there are a tail `τ' ∈ T` and weighted suffixes `(λ, u)` with

* `λ ≥ 0`, `ctrl(u) ≤ ctrl(ω) = s'` and `|f π v u| ≤ n` (free length of `u` at most
  `N = n − p − s'`, `p = 1 + |π| + δ_j`);
* some `λ > 0` entry represents `ω`: `u_f P_{π v u τ'} = u_f P_{π v ω τ}`;
* `Σ λ z P_u ∈ L_{j + s' − 1}` modulo the right kernel of `P_{τ'}`.

The representation is required only for `ω` within `N − 1` free letters, the relation may use
words up to `N`. This is the group stage of the two-stage certificate (with the prefix
`p = π v` held at word level), stated for the `C`-supported row `z`. -/
def ClusterSupportedBridge (T : Set (List α)) : Prop :=
  ∀ f : α, f ∉ Γ → ∀ π v : List α,
    π.length ≤ ∑ i ∈ range (ctrlD Γ π), transientDim M Γ C i →
    IsGWord Γ v → v.length = transientDim M Γ C (ctrlD Γ π) →
    ∀ z ∈ RC C, uC M C f ᵥ* M.wordMatrix ℚ (π ++ v) - z ∈ OneCluster.Lm (Lg M Γ C) (ctrlD Γ π) →
    ∀ τ ∈ T, ∀ ω : List α, (π ++ v ++ ω).length + 2 ≤ Fintype.card σ →
      ∃ τ' ∈ T, ∃ ws : List (ℚ × List α),
        (∀ p ∈ ws, 0 ≤ p.1 ∧ ctrlD Γ p.2 ≤ ctrlD Γ ω ∧
          (π ++ v ++ p.2).length + 1 ≤ Fintype.card σ) ∧
        (∃ p ∈ ws, 0 < p.1 ∧
          tailRow M C τ' f (π ++ v ++ p.2) = tailRow M C τ f (π ++ v ++ ω)) ∧
        ∃ y ∈ OneCluster.Lm (Lg M Γ C) (ctrlD Γ π + ctrlD Γ ω),
          ((ws.map fun p => p.1 • (z ᵥ* M.wordMatrix ℚ p.2)).sum - y) ᵥ* M.wordMatrix ℚ τ' = 0

variable {G : Type*} [Group G] {e : C ≃ G} {φ : α → G} {ℓ : ℕ}

/-- **Level `r`, short words, from the supported bridge.** Case A (a long block) uses the free
block lemma and the slot; Case B (all blocks short) uses `short_witness_orth`. -/
theorem level_short_supported [Fintype G] (hR : IsRegularCluster M Γ C G e φ ℓ)
    (hB : ClusterSupportedBridge M Γ C (tailSet Γ ℓ)) {S : Finset σ} (hS : S ⊆ C)
    (hshort : ∀ τ ∈ tailSet Γ ℓ, ∀ w : List α, w.length ≤ Fintype.card σ → nu M C τ S w ≤ S.card)
    {r : ℕ} (hprev : ∀ r' < r, ∀ τ ∈ tailSet Γ ℓ, OrthG M Γ C τ S r') (f : α) (hf : f ∉ Γ)
    {τ : List α} (hτ : τ ∈ tailSet Γ ℓ) (w : List α) (hc : ctrlD Γ w = r)
    (hlen : w.length + 2 ≤ Fintype.card σ) :
    nu M C τ S (f :: w) = S.card := by
  have h := hR.isGammaPerm
  have hprev' : ∀ τ' ∈ tailSet Γ ℓ, ∀ r' < r, OrthG M Γ C τ' S r' :=
    fun τ' h' r' hr => hprev r' hr τ' h'
  rcases blockDichotomy (Γ := Γ) (transientDim M Γ C) w with ⟨π, v, ω, rfl, hv, hvl, hπ⟩ | hall
  · -- Case A: a first long block.
    have hctrl : ctrlD Γ (π ++ v ++ ω) = ctrlD Γ π + ctrlD Γ ω := by
      rw [ctrlD_append, ctrlD_append, ctrlD_of_forall_mem hv, add_zero]
    have hx : uC M C f ᵥ* M.wordMatrix ℚ π ∈ Lg M Γ C (ctrlD Γ π) :=
      Submodule.subset_span ⟨f, π, le_rfl, rfl⟩
    have hxv := freeBlock.of_length_ge_transientDimension h hR.tail (ctrlD Γ π) hx hv hvl.ge
    obtain ⟨y0, hy0, z, hz, hsum⟩ := Submodule.mem_sup.mp hxv
    have hxz : uC M C f ᵥ* M.wordMatrix ℚ (π ++ v) - z ∈
        OneCluster.Lm (Lg M Γ C) (ctrlD Γ π) := by
      rw [DFA.wordMatrix_append, ← vecMul_vecMul, ← hsum, add_sub_cancel_right]
      exact hy0
    obtain ⟨τ', hτ', ws, hws, ⟨p, hp, hp0, hrow⟩, y, hy, hker⟩ :=
      hB f hf π v hπ hv hvl z hz hxz τ hτ ω hlen
    have hτ'G := hτ'.1
    set g : ℚ × List α → ℚ := fun p => p.1 * ((nu M C τ' S (f :: (π ++ v ++ p.2)) : ℚ) - S.card)
    have hcu : ∀ p ∈ ws, ctrlD Γ (π ++ v ++ p.2) ≤ r := by
      intro p hp
      rw [ctrlD_append, ctrlD_append, ctrlD_of_forall_mem hv]
      have := (hws p hp).2.1
      omega
    have hg : ∀ p ∈ ws, (p.1 • (z ᵥ* M.wordMatrix ℚ p.2)) ⬝ᵥ zS M τ' S = g p := by
      intro p hp
      have hd : (uC M C f ᵥ* M.wordMatrix ℚ (π ++ v) - z) ᵥ* M.wordMatrix ℚ p.2 ∈
          OneCluster.Lm (Lg M Γ C) r :=
        Lm_mono (by have := (hws p hp).2.1; omega) (Lm_word hxz le_rfl)
      have h0 := pair_Lm_zero (hprev' τ' hτ') _ hd
      rw [sub_vecMul, sub_dotProduct, vecMul_vecMul, ← DFA.wordMatrix_append, pair_uC,
        nu_eq_card h hτ'G hS (hprev' τ' hτ') (π ++ v ++ p.2) (hcu p hp)] at h0
      rw [smul_dotProduct, smul_eq_mul]
      simp only [g]
      congr 1
      linarith
    have hd : ((ws.map fun p => p.1 • (z ᵥ* M.wordMatrix ℚ p.2)).sum - y) ⬝ᵥ zS M τ' S = 0 := by
      rw [dotProduct_zS, hker, zero_dotProduct]
    have hy0' : y ⬝ᵥ zS M τ' S = 0 :=
      pair_Lm_zero (hprev' τ' hτ') y (by rw [← hctrl, hc] at hy; exact hy)
    rw [sub_dotProduct, hy0', sub_zero, list_sum_dotProduct'] at hd
    rw [List.map_congr_left hg] at hd
    have hgle : ∀ p ∈ ws, g p ≤ 0 := by
      intro p hp
      refine mul_nonpos_of_nonneg_of_nonpos (hws p hp).1 ?_
      rw [sub_nonpos]
      exact_mod_cast hshort τ' hτ' _ (by simp only [List.length_cons]; exact (hws p hp).2.2)
    have hz0 := list_sum_eq_zero_of_nonpos ws g hgle hd p hp
    have hnp : (nu M C τ' S (f :: (π ++ v ++ p.2)) : ℚ) = S.card := by
      rcases mul_eq_zero.mp hz0 with h0 | h0
      · exact absurd h0 (ne_of_gt hp0)
      · linarith
    have e1 := pair_tailRow (M := M) (C := C) (u := τ') S f (π ++ v ++ p.2)
    have e2 := pair_tailRow (M := M) (C := C) (u := τ) S f (π ++ v ++ ω)
    rw [hrow, e2, hnp, nu_eq_card h hτ'G hS (hprev' τ' hτ') (π ++ v ++ p.2) (hcu p hp),
      nu_eq_card h hτ.1 hS (hprev' τ hτ) (π ++ v ++ ω) hc.le] at e1
    exact_mod_cast (sub_left_inj.mp e1)
  · -- Case B: all blocks short.
    have h1 := transientDimension.sum_le (M := M) (Γ := Γ) (C := C) (ctrlD Γ w)
    have h2 : C.card ≤ Fintype.card σ := card_le_univ _
    exact short_witness_orth hR hS hshort hprev f w hc.le (by omega) hτ

/-- **One level of the induction** from the supported bridge, for every tail at once. -/
theorem orth_level_supported [Fintype G] (hR : IsRegularCluster M Γ C G e φ ℓ)
    (hB : ClusterSupportedBridge M Γ C (tailSet Γ ℓ)) {S : Finset σ} (hS : S ⊆ C)
    (hshort : ∀ τ ∈ tailSet Γ ℓ, ∀ w : List α, w.length ≤ Fintype.card σ → nu M C τ S w ≤ S.card)
    {r : ℕ} (hprev : ∀ r' < r, ∀ τ ∈ tailSet Γ ℓ, OrthG M Γ C τ S r') :
    ∀ τ ∈ tailSet Γ ℓ, OrthG M Γ C τ S r := by
  intro τ hτ
  have h := hR.isGammaPerm
  have hu := hτ.1
  have hprevτ : ∀ r' < r, OrthG M Γ C τ S r' := fun r' hr => hprev r' hr τ hτ
  have key : ∀ L f w, ctrlD Γ w ≤ r → w.length = L →
      (uC M C f ᵥ* M.wordMatrix ℚ w) ⬝ᵥ zS M τ S = 0 := by
    intro L
    induction L using Nat.strong_induction_on with
    | _ L ih =>
      intro f w hw hL
      by_cases hf : f ∈ Γ
      · rw [pair_uC, nu_cons h S hf, sub_self]
      by_cases hlt : ctrlD Γ w < r
      · rw [pair_uC, hprevτ _ hlt f w le_rfl, sub_self]
      by_cases hsh : w.length + 2 ≤ Fintype.card σ
      · rw [pair_uC, level_short_supported hR hB hS hshort hprev f hf hτ w (by omega) hsh,
          nu_eq_card h hu hS hprevτ w hw, sub_self]
      · exact pair_zero_of_long _ (uC_mem_zeroSum f) _ w (by omega) fun w' hc hl =>
          ih w'.length (hL ▸ hl) f w' (hc.trans hw) rfl
  intro f w hw
  have := key _ f w hw rfl
  rw [pair_uC, sub_eq_zero] at this
  exact_mod_cast this

/-- **Relative extension from the supported bridge.** For a regular cluster in a synchronizing
automaton, every nonempty `S ⊊ C` has a tail `τ ∈ Γ^ℓ` and a word `w`, `|w| ≤ n`, with
`|S| < |{q ∈ C : q · w τ ∈ S}|`. -/
theorem relative_extension_supported [Fintype G] (hR : IsRegularCluster M Γ C G e φ ℓ)
    (hΓ : Γ.Nonempty) (hB : ClusterSupportedBridge M Γ C (tailSet Γ ℓ))
    (hM : M.IsSynchronizing) {S : Finset σ} (hS : S ⊆ C) (hS0 : S.Nonempty) (hS1 : S ≠ C) :
    ∃ τ ∈ tailSet Γ ℓ, ∃ w : List α, w.length ≤ Fintype.card σ ∧
      S.card < (C.filter fun q => M.evalFrom q (w ++ τ) ∈ S).card := by
  by_contra hcon
  push Not at hcon
  have h := hR.isGammaPerm
  have hshort : ∀ τ ∈ tailSet Γ ℓ, ∀ w : List α, w.length ≤ Fintype.card σ →
      nu M C τ S w ≤ S.card :=
    fun τ hτ w hw => hcon τ hτ w hw
  have horth : ∀ r, ∀ τ ∈ tailSet Γ ℓ, OrthG M Γ C τ S r := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih => exact orth_level_supported hR hB hS hshort ih
  obtain ⟨τ, hτ⟩ := tailSet_nonempty hΓ ℓ
  have hconst : ∀ w, nu M C τ S w = S.card := by
    intro w
    induction w with
    | nil => exact nu_nil h hτ.1 hS
    | cons f w ih => rw [horth _ τ hτ f w le_rfl, ih]
  obtain ⟨z, p0, hz⟩ := hM
  have h1 := hconst z
  unfold nu at h1
  simp only [DFA.evalFrom_of_append, hz] at h1
  have hlt : S.card < C.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hS, hS1⟩)
  have hpos : 0 < S.card := hS0.card_pos
  by_cases hq : M.evalFrom p0 τ ∈ S
  · simp only [hq, Finset.filter_true] at h1
    omega
  · simp [hq] at h1
    omega

end SupportedBridge

/-! ### Growing and the reset bound from a relative extension property -/

section ResetFromExtension

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq α]
variable {M : DFA α σ} {Γ : Finset α} {C : Finset σ}

/-- Growing a subset of `C` backwards, from any relative extension property. -/
theorem grow_of_ext {T : Set (List α)} {ℓ : ℕ} (hT : IsTailSet M Γ C T ℓ)
    (hExt : ∀ S : Finset σ, S ⊆ C → S.Nonempty → S ≠ C → ∃ τ ∈ T, ∃ w : List α,
      w.length ≤ Fintype.card σ ∧ S.card < (C.filter fun q => M.evalFrom q (w ++ τ) ∈ S).card) :
    ∀ d, ∀ S : Finset σ, S ⊆ C → S.Nonempty → C.card - S.card = d →
      ∃ v : List α, v.length ≤ d * (Fintype.card σ + ℓ) ∧
        ∀ q ∈ C, M.evalFrom q v ∈ S := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro S hS hS0 hd
    by_cases hSC : S = C
    · exact ⟨[], by simp, fun q hq => by simpa [hSC] using hq⟩
    obtain ⟨τ, hτ, w, hw, hlt⟩ := hExt S hS hS0 hSC
    have hτl := (hT τ hτ).2.2
    set S' := C.filter fun q => M.evalFrom q (w ++ τ) ∈ S
    have hS' : S' ⊆ C := Finset.filter_subset _ _
    have hS'0 : S'.Nonempty := Finset.card_pos.mp (by omega)
    have hcard := Finset.card_le_card hS'
    obtain ⟨v', hv', hmap⟩ := ih (C.card - S'.card) (by omega) S' hS' hS'0 rfl
    refine ⟨v' ++ (w ++ τ), ?_, fun q hq => ?_⟩
    · have hmul : (C.card - S'.card + 1) * (Fintype.card σ + ℓ) ≤
          d * (Fintype.card σ + ℓ) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [add_one_mul] at hmul
      simp only [List.length_append]
      omega
    · rw [DFA.evalFrom_of_append]
      exact (Finset.mem_filter.mp (hmap q hq)).2

/-- **Reset bound from a relative extension property.** `rt(M) ≤ (m − 1)(n − 1) + m ℓ`. -/
theorem reset_bound_of_ext (h : IsGammaPerm M Γ C) {T : Set (List α)} {ℓ : ℕ}
    (hT : IsTailSet M Γ C T ℓ) (hT0 : T.Nonempty)
    (hExt : ∀ S : Finset σ, S ⊆ C → S.Nonempty → S ≠ C → ∃ τ ∈ T, ∃ w : List α,
      w.length ≤ Fintype.card σ ∧ S.card < (C.filter fun q => M.evalFrom q (w ++ τ) ∈ S).card)
    (hM : M.IsSynchronizing) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ (C.card - 1) * (Fintype.card σ - 1) + C.card * ℓ := by
  obtain ⟨u, huT⟩ := hT0
  obtain ⟨hu, htail, hul⟩ := hT u huT
  subst hul
  obtain ⟨z0, p00, -⟩ := id hM
  have hm : 0 < C.card := Finset.card_pos.mpr ⟨_, htail p00⟩
  have hmn : C.card ≤ Fintype.card σ := Finset.card_le_univ _
  rcases Nat.lt_or_ge C.card 2 with hm1 | hm2
  · refine ⟨u, ⟨M.evalFrom p00 u, fun q => ?_⟩, by
      rw [show C.card = 1 by omega]; simp⟩
    exact Finset.card_le_one.mp (by omega) _ (htail q) _ (htail p00)
  obtain ⟨w0, hw0, q1, hq1, q2, hq2, hne, heq⟩ := init h hu htail hm2 hM
  set p := M.evalFrom q1 (w0 ++ u)
  set S1 := C.filter fun q => M.evalFrom q (w0 ++ u) = p
  have hS1 : S1 ⊆ C := Finset.filter_subset _ _
  have h2 : 1 < S1.card :=
    Finset.one_lt_card.mpr ⟨q1, by simp [S1, hq1, p], q2, by simp [S1, hq2, p, heq], hne⟩
  have hS1p : ∀ q ∈ S1, M.evalFrom q (w0 ++ u) ∈ ({p} : Finset σ) := fun q hq => by
    simpa using (Finset.mem_filter.mp hq).2
  obtain ⟨v, hv, hmap⟩ := grow_of_ext hT hExt _ S1 hS1 (Finset.card_pos.mp (by omega)) rfl
  refine ⟨u ++ v ++ (w0 ++ u), ⟨p, fun q => ?_⟩, ?_⟩
  · have := hS1p _ (hmap _ (htail q))
    simpa [DFA.evalFrom_of_append] using this
  · have hcard := Finset.card_le_card hS1
    have hv' : v.length ≤ (C.card - 2) * (Fintype.card σ + u.length) :=
      hv.trans (Nat.mul_le_mul_right _ (by omega))
    simp only [List.length_append]
    obtain ⟨k, hk⟩ : ∃ k, C.card = k + 2 := ⟨C.card - 2, by omega⟩
    obtain ⟨t, ht⟩ : ∃ t, Fintype.card σ = k + 2 + t := ⟨Fintype.card σ - (k + 2), by omega⟩
    rw [hk, ht] at hv' hw0 ⊢
    rw [show k + 2 - 2 = k by omega] at hv'
    rw [show k + 2 + t - (k + 2) + 1 = t + 1 by omega] at hw0
    rw [show k + 2 - 1 = k + 1 by omega, show k + 2 + t - 1 = k + 1 + t by omega]
    have e : u.length + k * (k + 2 + t + u.length) + (t + 1) + u.length =
        (k + 1) * (k + 1 + t) + (k + 2) * u.length := by ring
    omega

variable {G : Type*} [Group G] {e : C ≃ G} {φ : α → G} {ℓ : ℕ}

/-- **Reset bound from the supported bridge.** `rt(M) ≤ (m − 1)(n − 1) + m ℓ`. -/
theorem reset_bound_supported [Fintype G] (hR : IsRegularCluster M Γ C G e φ ℓ)
    (hΓ : Γ.Nonempty) (hB : ClusterSupportedBridge M Γ C (tailSet Γ ℓ))
    (hM : M.IsSynchronizing) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ (C.card - 1) * (Fintype.card σ - 1) + C.card * ℓ :=
  reset_bound_of_ext hR.isGammaPerm hR.isTailSet (tailSet_nonempty hΓ ℓ)
    (fun _ hS hS0 hS1 => relative_extension_supported hR hΓ hB hM hS hS0 hS1) hM

/-- **The Černý bound from the supported bridge** when `ℓ ≤ n − m`. -/
theorem cerny_supported [Fintype G] (hR : IsRegularCluster M Γ C G e φ ℓ)
    (hΓ : Γ.Nonempty) (hB : ClusterSupportedBridge M Γ C (tailSet Γ ℓ))
    (hM : M.IsSynchronizing) (hℓ : ℓ ≤ Fintype.card σ - C.card) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1) ^ 2 := by
  obtain ⟨w, hw, hlen⟩ := reset_bound_supported hR hΓ hB hM
  refine ⟨w, hw, hlen.trans ?_⟩
  have hm : 0 < C.card := Finset.card_pos.mpr ⟨_, (e.symm 1).2⟩
  have hmn : C.card ≤ Fintype.card σ := Finset.card_le_univ _
  obtain ⟨k, hk⟩ : ∃ k, C.card = k + 1 := ⟨C.card - 1, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, Fintype.card σ = k + 1 + t := ⟨Fintype.card σ - (k + 1), by omega⟩
  rw [hk, ht] at hℓ ⊢
  rw [show k + 1 + t - (k + 1) = t by omega] at hℓ
  rw [show k + 1 - 1 = k by omega, show k + 1 + t - 1 = k + t by omega]
  have h1 : (k + 1) * ℓ ≤ (k + 1) * t := Nat.mul_le_mul_left _ hℓ
  rcases Nat.eq_zero_or_pos t with rfl | htp
  · have : ℓ = 0 := by omega
    rw [this]
    nlinarith
  · have h2 : (k + 1) * t ≤ (k + t) * t := Nat.mul_le_mul_right _ (by omega)
    nlinarith

end ResetFromExtension

end Cerny.Multiscale.RegularCluster
