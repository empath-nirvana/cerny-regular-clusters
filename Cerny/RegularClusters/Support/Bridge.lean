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

public import Cerny.RegularClusters.Support.OneCluster
public import Cerny.Core

@[expose] public section

/-!
# Regular clusters, part 1: the pairing, the filtration, and the abstract bridge

This file is the generic half of the regular-cluster programme. Steinberg asked whether Zhu's
one-cluster theorem (arXiv:2607.19675) extends to *regular clusters*: a set `C` of `m` states
on which a set `Γ` of letters acts as right translations of a group acting regularly on `C`,
with every state driven into `C` by every `Γ`-word of length `ℓ`. Here only two features are
used:

* `IsGammaPerm M Γ C`: every letter of `Γ` permutes `C`;
* *tails*: `Γ`-words `τ` of a fixed length `ℓ` with `q · τ ∈ C` for every state `q`.

Letters outside `Γ` are *controls*; `ctrlD Γ w` counts them.

## Contents

* The pairing `ν(w) = |{q ∈ C : q · w u ∈ S}|` for a tail `u` (`nu`), with `nu_nil`, `nu_cons` (a leading
  `Γ`-letter is invisible) and the row form `(u_f P_w) · P_u [S] = ν(f w) − ν(w)` (`pair_uC`),
  where `u_f = 𝟙_C (P_f − I)` (`uC`).
* The filtration `L_j = span {u_f P_w : w has at most j controls}` (`Lg`): stable under every
  `Γ`-letter, raised by one level by a control, inside the zero-sum rows.
* **The bridge** (`ClusterBridge M Γ C T`, for a family `T` of tails of length `ℓ`,
  `IsTailSet`). For every level `r`, control `f`, tail `τ ∈ T` and word `w₀` with `r` controls
  and `|w₀| ≤ n − 1`, a tail `τ' ∈ T` and a finite list of weighted words `(λ_i, w_i)` with
  `λ_i ≥ 0`, each `w_i` with at most `r` controls and `|w_i| ≤ n − 1`, such that
  `Σ λ_i u_f P_{w_i} ≡ 0` modulo `L_{r−1}` plus the right kernel of `P_{τ'}`, and some `w_i`
  with `λ_i > 0` has `u_f P_{w_i τ'} = u_f P_{w₀ τ}`. This is exactly what the level argument
  of `OneCluster.level_short` consumes. Allowing `τ' ≠ τ` lets short words be padded by
  `γ^{km}` at the cost of rotating the tail.
* From the bridge, with all tails of `T` handled simultaneously in the induction:
  `relative_extension_cluster` (every nonempty proper `S ⊆ C` has a tail `τ ∈ T` and a word
  `w`, `|w| ≤ n`, with `|S| < |{q ∈ C : q · w τ ∈ S}|`), `reset_bound_cluster`
  (`rt ≤ (m − 1)(n − 1) + m ℓ`) and `cerny_cluster` (`rt ≤ (n − 1)²` when `ℓ ≤ n − m`).

The proofs follow `OneCluster` step by step, with the single letter `a` replaced by `Γ` and
`a^ℓ` by a tail.
-/

set_option linter.unusedSectionVars false

namespace Cerny.Multiscale.RegularCluster

open Finset Matrix Polynomial Cerny.Core

/-! ### Γ permutes C -/

section Perm

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq α]

/-- Every letter of `Γ` permutes `C`. -/
structure IsGammaPerm (M : DFA α σ) (Γ : Finset α) (C : Finset σ) : Prop where
  stable : ∀ a ∈ Γ, ∀ q ∈ C, M.step q a ∈ C
  inj : ∀ a ∈ Γ, ∀ q ∈ C, ∀ q' ∈ C, M.step q a = M.step q' a → q = q'

/-- A word over `Γ`. -/
def IsGWord (Γ : Finset α) (w : List α) : Prop := ∀ a ∈ w, a ∈ Γ

theorem isGWord_append {Γ : Finset α} {x y : List α} (hx : IsGWord Γ x) (hy : IsGWord Γ y) :
    IsGWord Γ (x ++ y) := fun a ha => by
  rcases List.mem_append.mp ha with h | h
  · exact hx a h
  · exact hy a h

variable {M : DFA α σ} {Γ : Finset α} {C : Finset σ}

theorem IsGammaPerm.evalFrom_mem (h : IsGammaPerm M Γ C) {x : List α} (hx : IsGWord Γ x) :
    ∀ q ∈ C, M.evalFrom q x ∈ C := by
  induction x with
  | nil => exact fun q hq => hq
  | cons a x ih =>
    intro q hq
    rw [DFA.evalFrom_cons]
    exact ih (fun b hb => hx b (List.mem_cons_of_mem _ hb)) _
      (h.stable a (hx a (List.mem_cons_self ..)) q hq)

theorem IsGammaPerm.evalFrom_inj (h : IsGammaPerm M Γ C) {x : List α} (hx : IsGWord Γ x) :
    ∀ q ∈ C, ∀ q' ∈ C, M.evalFrom q x = M.evalFrom q' x → q = q' := by
  induction x with
  | nil => exact fun q _ q' _ h => h
  | cons a x ih =>
    intro q hq q' hq' he
    rw [DFA.evalFrom_cons, DFA.evalFrom_cons] at he
    have ha := hx a (List.mem_cons_self ..)
    exact h.inj a ha q hq q' hq' (ih (fun b hb => hx b (List.mem_cons_of_mem _ hb)) _
      (h.stable a ha q hq) _ (h.stable a ha q' hq') he)

theorem IsGammaPerm.evalFrom_surj (h : IsGammaPerm M Γ C) {x : List α} (hx : IsGWord Γ x) :
    ∀ p ∈ C, ∃ q ∈ C, M.evalFrom q x = p := by
  intro p hp
  obtain ⟨q, hq, he⟩ := Finset.surj_on_of_inj_on_of_card_le (s := C) (t := C)
    (fun q _ => M.evalFrom q x) (fun q hq => h.evalFrom_mem hx q hq)
    (fun q1 q2 h1 h2 he => h.evalFrom_inj hx q1 h1 q2 h2 he) le_rfl p hp
  exact ⟨q, hq, he.symm⟩

/-- A `Γ`-word permutes `C`, so it preserves the size of every filter of `C`. -/
theorem IsGammaPerm.card_filter_evalFrom (h : IsGammaPerm M Γ C) {x : List α}
    (hx : IsGWord Γ x) (X : σ → Prop) [DecidablePred X] :
    (C.filter fun q => X (M.evalFrom q x)).card = (C.filter X).card := by
  refine Finset.card_bij (fun q _ => M.evalFrom q x) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter] at hq ⊢
    exact ⟨h.evalFrom_mem hx q hq.1, hq.2⟩
  · intro q1 h1 q2 h2 he
    exact h.evalFrom_inj hx q1 (Finset.mem_filter.mp h1).1 q2 (Finset.mem_filter.mp h2).1 he
  · intro p hp
    simp only [Finset.mem_filter] at hp
    obtain ⟨q, hq, rfl⟩ := h.evalFrom_surj hx p hp.1
    exact ⟨q, Finset.mem_filter.mpr ⟨hq, hp.2⟩, rfl⟩

end Perm

/-! ### The pairing -/

section Pairing

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq α]

/-- `ν(w) = |{q ∈ C : q · w u ∈ S}|` for the tail `u`. -/
def nu (M : DFA α σ) (C : Finset σ) (u : List α) (S : Finset σ) (w : List α) : ℕ :=
  (C.filter fun q => M.evalFrom q (w ++ u) ∈ S).card

variable {M : DFA α σ} {Γ : Finset α} {C : Finset σ} {u : List α}

theorem nu_nil (h : IsGammaPerm M Γ C) (hu : IsGWord Γ u) {S : Finset σ} (hS : S ⊆ C) :
    nu M C u S [] = S.card := by
  unfold nu
  simp only [List.nil_append]
  rw [h.card_filter_evalFrom hu (· ∈ S), Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr hS]

/-- A leading `Γ`-letter is invisible. -/
theorem nu_cons (h : IsGammaPerm M Γ C) (S : Finset σ) {a : α} (ha : a ∈ Γ) (w : List α) :
    nu M C u S (a :: w) = nu M C u S w := by
  unfold nu
  have := h.card_filter_evalFrom (x := [a]) (fun b hb => by simp at hb; exact hb ▸ ha)
    (fun p => M.evalFrom p (w ++ u) ∈ S)
  have e : (C.filter fun q => M.evalFrom q (a :: w ++ u) ∈ S) =
      C.filter fun q => M.evalFrom (M.evalFrom q [a]) (w ++ u) ∈ S := by
    ext q
    rw [Finset.mem_filter, Finset.mem_filter]
    simp
  rw [e]
  exact this

/-- Padding: a word `π` with `π u ≡ u` on every state does not change `ν`. -/
theorem nu_pad (S : Finset σ) (x π : List α)
    (hπ : ∀ q, M.evalFrom q (π ++ u) = M.evalFrom q u) :
    nu M C u S (x ++ π) = nu M C u S x := by
  unfold nu
  congr 1
  apply Finset.filter_congr
  intro q _
  rw [List.append_assoc, DFA.evalFrom_of_append, hπ, ← DFA.evalFrom_of_append]

/-- `𝟙_C`. -/
def indC (C : Finset σ) : σ → ℚ := fun q => if q ∈ C then 1 else 0

/-- `u_f = 𝟙_C (P_f − I)`. -/
def uC (M : DFA α σ) (C : Finset σ) (f : α) : σ → ℚ :=
  indC C ᵥ* M.wordMatrix ℚ [f] - indC C

/-- `[S]`. -/
def indS (S : Finset σ) : σ → ℚ := fun q => if q ∈ S then 1 else 0

/-- `P_u [S]`. -/
def zS (M : DFA α σ) (u : List α) (S : Finset σ) : σ → ℚ := M.wordMatrix ℚ u *ᵥ indS S

/-- The tail row `u_f P_{w u}`. -/
def tailRow (M : DFA α σ) (C : Finset σ) (u : List α) (f : α) (w : List α) : σ → ℚ :=
  uC M C f ᵥ* M.wordMatrix ℚ (w ++ u)

theorem pair_indC (S : Finset σ) (x : List α) :
    (indC C ᵥ* M.wordMatrix ℚ x) ⬝ᵥ zS M u S = (nu M C u S x : ℚ) := by
  rw [← Matrix.dotProduct_mulVec, zS, Matrix.mulVec_mulVec, ← DFA.wordMatrix_append]
  simp only [dotProduct, DFA.wordMatrix_mulVec, indC, indS, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.sum_boole, nu]
  congr 2
  ext q
  simp

theorem pair_uC (S : Finset σ) (f : α) (w : List α) :
    (uC M C f ᵥ* M.wordMatrix ℚ w) ⬝ᵥ zS M u S =
      (nu M C u S (f :: w) : ℚ) - nu M C u S w := by
  rw [uC, Matrix.sub_vecMul, sub_dotProduct, Matrix.vecMul_vecMul, ← DFA.wordMatrix_append,
    pair_indC, pair_indC]
  rfl

theorem dotProduct_zS (v : σ → ℚ) (S : Finset σ) :
    v ⬝ᵥ zS M u S = (v ᵥ* M.wordMatrix ℚ u) ⬝ᵥ indS S := by
  rw [zS, Matrix.dotProduct_mulVec]

theorem pair_tailRow (S : Finset σ) (f : α) (w : List α) :
    tailRow M C u f w ⬝ᵥ indS S = (nu M C u S (f :: w) : ℚ) - nu M C u S w := by
  rw [← pair_uC (u := u), dotProduct_zS, tailRow, DFA.wordMatrix_append, Matrix.vecMul_vecMul]

theorem uC_mem_zeroSum (f : α) : uC M C f ∈ DFA.zeroSum ℚ σ := by
  rw [DFA.mem_zeroSum, uC]
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, DFA.sum_vecMul_wordMatrix, sub_self]

end Pairing

/-! ### The filtration -/

section Filtration

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq α]

/-- `L_j = span {u_f P_w : ctrl(w) ≤ j}`. -/
def Lg (M : DFA α σ) (Γ : Finset α) (C : Finset σ) (j : ℕ) : Submodule ℚ (σ → ℚ) :=
  Submodule.span ℚ {v | ∃ f w, ctrlD Γ w ≤ j ∧ v = uC M C f ᵥ* M.wordMatrix ℚ w}

variable {M : DFA α σ} {Γ : Finset α} {C : Finset σ}

theorem ctrlD_singleton (b : α) : ctrlD Γ [b] = if b ∈ Γ then 0 else 1 := by
  simp [ctrlD]

theorem Lg_Tb (b : α) {j j' : ℕ} (hj : j + (if b ∈ Γ then 0 else 1) ≤ j') :
    ∀ v ∈ Lg M Γ C j, OneCluster.Tb M b v ∈ Lg M Γ C j' := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, w, hw, rfl⟩ := hx
    refine Submodule.subset_span ⟨f, w ++ [b], ?_, ?_⟩
    · rw [ctrlD_append, ctrlD_singleton]
      omega
    · rw [OneCluster.Tb, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul,
        ← DFA.wordMatrix_append]
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul t x _ hx => rw [map_smul]; exact Submodule.smul_mem _ t hx

theorem Lg_T {a : α} (ha : a ∈ Γ) (j : ℕ) : ∀ v ∈ Lg M Γ C j, OneCluster.Tb M a v ∈ Lg M Γ C j :=
  Lg_Tb a (by simp [ha])

theorem Lg_B (b : α) (j : ℕ) : ∀ v ∈ Lg M Γ C j, OneCluster.Tb M b v ∈ Lg M Γ C (j + 1) :=
  Lg_Tb b (by split_ifs <;> omega)

theorem Lg_mono (j : ℕ) : Lg M Γ C j ≤ Lg M Γ C (j + 1) := by
  apply Submodule.span_mono
  rintro _ ⟨f, w, hw, rfl⟩
  exact ⟨f, w, by omega, rfl⟩

theorem Lg_le_zeroSum (j : ℕ) : Lg M Γ C j ≤ DFA.zeroSum ℚ σ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨f, w, -, rfl⟩
  exact DFA.zeroSum_le_comap_vecMulLinear (M := M) w (uC_mem_zeroSum f)

theorem uC_mem_Lg (f : α) : uC M C f ∈ Lg M Γ C 0 :=
  Submodule.subset_span ⟨f, [], by simp [ctrlD], by simp⟩

end Filtration

/-! ### The bridge -/

section Bridge

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq α]

/-- A family of tails of length `ℓ`: `Γ`-words of length `ℓ` driving every state into `C`. -/
def IsTailSet (M : DFA α σ) (Γ : Finset α) (C : Finset σ) (T : Set (List α)) (ℓ : ℕ) : Prop :=
  ∀ τ ∈ T, IsGWord Γ τ ∧ (∀ q, M.evalFrom q τ ∈ C) ∧ τ.length = ℓ

/-- **The bridge hypothesis** for a family `T` of tails. For every level `r`, control `f`,
tail `τ ∈ T` and word `w₀` with exactly `r` controls and `|w₀| + 1 ≤ n`, there are a tail
`τ' ∈ T` and a finite list `ws` of weighted words `(λ, w)` such that

* every entry has `λ ≥ 0`, at most `r` controls and `|w| + 1 ≤ n`;
* some entry has `λ > 0` and represents `w₀`: `u_f P_{w τ'} = u_f P_{w₀ τ}`;
* `Σ λ · u_f P_w ∈ L_{r−1} + ker(· P_{τ'})`: some `y ∈ L_{r−1}` has
  `(Σ λ u_f P_w − y) P_{τ'} = 0`.

The tail may change (`τ'` instead of `τ`): this is what allows padding a short word by
`γ^{km}` at the cost of rotating the tail. With `T = {u}` it is the single-tail bridge.
This is the slot a proof of the general regular-cluster case must fill; the instance
`bridge_of_spectral` (in `RegularCluster.Spectral`) fills it under a relative spectral criterion. -/
def ClusterBridge (M : DFA α σ) (Γ : Finset α) (C : Finset σ) (T : Set (List α)) : Prop :=
  ∀ (r : ℕ) (f : α), f ∉ Γ → ∀ τ ∈ T, ∀ w₀ : List α, ctrlD Γ w₀ = r →
    w₀.length + 1 ≤ Fintype.card σ →
    ∃ τ' ∈ T, ∃ ws : List (ℚ × List α),
      (∀ p ∈ ws, 0 ≤ p.1 ∧ ctrlD Γ p.2 ≤ r ∧ p.2.length + 1 ≤ Fintype.card σ) ∧
      (∃ p ∈ ws, 0 < p.1 ∧ tailRow M C τ' f p.2 = tailRow M C τ f w₀) ∧
      ∃ y ∈ OneCluster.Lm (Lg M Γ C) r,
        ((ws.map fun p => p.1 • (uC M C f ᵥ* M.wordMatrix ℚ p.2)).sum - y) ᵥ*
          M.wordMatrix ℚ τ' = 0

end Bridge

/-! ### The level argument -/

section Level

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq α]
variable {M : DFA α σ} {Γ : Finset α} {C : Finset σ} {u : List α}

/-- `L_r ⊥ P_u [S]`: `ν(f w) = ν(w)` whenever `w` has at most `r` controls. -/
def OrthG (M : DFA α σ) (Γ : Finset α) (C : Finset σ) (u : List α) (S : Finset σ) (r : ℕ) :
    Prop :=
  ∀ f w, ctrlD Γ w ≤ r → nu M C u S (f :: w) = nu M C u S w

theorem pair_Lg_zero {S : Finset σ} {j : ℕ} (h : OrthG M Γ C u S j) :
    ∀ v ∈ Lg M Γ C j, v ⬝ᵥ zS M u S = 0 := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, w, hw, rfl⟩ := hx
    rw [pair_uC, h f w hw, sub_self]
  | zero => simp
  | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
  | smul t x _ hx => rw [smul_dotProduct, hx, smul_zero]

theorem pair_Lm_zero {S : Finset σ} {r : ℕ} (hprev : ∀ r' < r, OrthG M Γ C u S r') :
    ∀ v ∈ OneCluster.Lm (Lg M Γ C) r, v ⬝ᵥ zS M u S = 0 := by
  intro v hv
  cases r with
  | zero =>
    rw [OneCluster.Lm, Submodule.mem_bot] at hv
    rw [hv, zero_dotProduct]
  | succ j => exact pair_Lg_zero (hprev j (by omega)) v hv

/-- Leftmost-control deletion. -/
theorem nu_eq_card (h : IsGammaPerm M Γ C) (hu : IsGWord Γ u) {S : Finset σ} (hS : S ⊆ C)
    {r : ℕ} (hprev : ∀ r' < r, OrthG M Γ C u S r') (x : List α) (hx : ctrlD Γ x ≤ r) :
    nu M C u S x = S.card := by
  induction x with
  | nil => exact nu_nil h hu hS
  | cons b x ih =>
    simp only [ctrlD] at hx
    by_cases hb : b ∈ Γ
    · rw [nu_cons h S hb]
      exact ih (by rw [ite_eq_left hb] at hx; omega)
    · rw [ite_eq_right hb] at hx
      rw [hprev (ctrlD Γ x) (by omega) b x le_rfl]
      exact ih (by omega)

theorem list_sum_dotProduct' {β : Type*} (l : List β) (g : β → σ → ℚ) (z : σ → ℚ) :
    (l.map g).sum ⬝ᵥ z = (l.map fun p => g p ⬝ᵥ z).sum := by
  induction l with
  | nil => simp
  | cons w l ih => simp [add_dotProduct, ih]

theorem list_sum_eq_zero_of_nonpos {β : Type*} (l : List β) (g : β → ℚ)
    (hg : ∀ p ∈ l, g p ≤ 0) (hs : (l.map g).sum = 0) : ∀ p ∈ l, g p = 0 := by
  have key : ∀ l : List β, (∀ p ∈ l, g p ≤ 0) → (l.map g).sum ≤ 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [List.map_cons, List.sum_cons]
      exact add_nonpos (hl p (List.mem_cons_self ..)) (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons, List.sum_cons] at hs
    have h1 := hg p (List.mem_cons_self ..)
    have h2 := key l fun q hq => hg q (List.mem_cons_of_mem _ hq)
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · linarith
    · exact ih (fun q hq => hg q (List.mem_cons_of_mem _ hq)) (by linarith) q hq

/-- **Level `r`, short words, from the bridge.** All tails of `T` are treated at once. -/
theorem level_short_bridge (h : IsGammaPerm M Γ C) {T : Set (List α)} {ℓ : ℕ}
    (hT : IsTailSet M Γ C T ℓ) (hB : ClusterBridge M Γ C T) {S : Finset σ} (hS : S ⊆ C)
    (hshort : ∀ τ ∈ T, ∀ w : List α, w.length ≤ Fintype.card σ → nu M C τ S w ≤ S.card)
    {r : ℕ} (hprev : ∀ r' < r, ∀ τ ∈ T, OrthG M Γ C τ S r') (f : α) (hf : f ∉ Γ)
    {τ : List α} (hτ : τ ∈ T) (w₀ : List α)
    (hc : ctrlD Γ w₀ = r) (hlen : w₀.length + 1 ≤ Fintype.card σ) :
    nu M C τ S (f :: w₀) = S.card := by
  obtain ⟨τ', hτ', ws, hws, ⟨p, hp, hp0, hrow⟩, y, hy, hker⟩ := hB r f hf τ hτ w₀ hc hlen
  have hu' := (hT τ' hτ').1
  have hu := (hT τ hτ).1
  have hprev' : ∀ r' < r, OrthG M Γ C τ' S r' := fun r' hr => hprev r' hr τ' hτ'
  have hprevτ : ∀ r' < r, OrthG M Γ C τ S r' := fun r' hr => hprev r' hr τ hτ
  have hy0 : y ⬝ᵥ zS M τ' S = 0 := pair_Lm_zero hprev' y hy
  have hd : ((ws.map fun p => p.1 • (uC M C f ᵥ* M.wordMatrix ℚ p.2)).sum - y) ⬝ᵥ
      zS M τ' S = 0 := by
    rw [dotProduct_zS, hker, zero_dotProduct]
  rw [sub_dotProduct, hy0, sub_zero, list_sum_dotProduct'] at hd
  set g : ℚ × List α → ℚ := fun p => p.1 * ((nu M C τ' S (f :: p.2) : ℚ) - S.card)
  have hg : ∀ p ∈ ws, (p.1 • (uC M C f ᵥ* M.wordMatrix ℚ p.2)) ⬝ᵥ zS M τ' S = g p := by
    intro p hp
    rw [smul_dotProduct, pair_uC, nu_eq_card h hu' hS hprev' p.2 (hws p hp).2.1, smul_eq_mul]
  rw [List.map_congr_left hg] at hd
  have hgle : ∀ p ∈ ws, g p ≤ 0 := by
    intro p hp
    refine mul_nonpos_of_nonneg_of_nonpos (hws p hp).1 ?_
    rw [sub_nonpos]
    exact_mod_cast hshort τ' hτ' _ (by simp only [List.length_cons]; exact (hws p hp).2.2)
  have hz := list_sum_eq_zero_of_nonpos ws g hgle hd p hp
  have hnp : (nu M C τ' S (f :: p.2) : ℚ) = S.card := by
    rcases mul_eq_zero.mp hz with h0 | h0
    · exact absurd h0 (ne_of_gt hp0)
    · linarith
  have e1 := pair_tailRow (M := M) (C := C) (u := τ') S f p.2
  have e2 := pair_tailRow (M := M) (C := C) (u := τ) S f w₀
  rw [hrow, e2, hnp, nu_eq_card h hu' hS hprev' p.2 (hws p hp).2.1,
    nu_eq_card h hu hS hprevτ w₀ hc.le] at e1
  exact_mod_cast (sub_left_inj.mp e1)

/-- **Long words.** A word of length `≥ n − 1` pairs to zero against any `z` if all shorter
words with no more controls do. -/
theorem pair_zero_of_long (v : σ → ℚ) (hv : v ∈ DFA.zeroSum ℚ σ) (z : σ → ℚ) (w : List α)
    (hL : Fintype.card σ - 1 ≤ w.length)
    (ih : ∀ w' : List α, ctrlD Γ w' ≤ ctrlD Γ w → w'.length < w.length →
      (v ᵥ* M.wordMatrix ℚ w') ⬝ᵥ z = 0) :
    (v ᵥ* M.wordMatrix ℚ w) ⬝ᵥ z = 0 := by
  classical
  set L := w.length with hLdef
  set Z := DFA.zeroSum ℚ σ
  let x : Fin (L + 1) → σ → ℚ := fun i => v ᵥ* M.wordMatrix ℚ (w.take i)
  have hxZ : ∀ i, x i ∈ Z := fun i => DFA.zeroSum_le_comap_vecMulLinear (M := M) _ hv
  let vec : Fin (L + 1) → Z := fun i => ⟨x i, hxZ i⟩
  have hdep : ¬ LinearIndependent ℚ vec := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    have : Module.finrank ℚ Z ≤ Fintype.card σ - 1 := OneCluster.finrank_zeroSum_le
    simp only [Fintype.card_fin] at hle
    omega
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨cf, hsum0, p₀, hp₀⟩ := hdep
  let Pnz : Finset (Fin (L + 1)) := univ.filter fun p => cf p ≠ 0
  obtain ⟨q, hqmem, hqmax⟩ :=
    Finset.exists_max_image Pnz (fun p => p.val) ⟨p₀, by simp [Pnz, hp₀]⟩
  have hcq : cf q ≠ 0 := (mem_filter.mp hqmem).2
  have hsumP : ∑ p ∈ Pnz, cf p • x p = 0 := by
    have hval := congrArg Subtype.val hsum0
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero] at hval
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun p => cf p ≠ 0)] at hval
    have hrest : ∑ p ∈ univ.filter (fun p => ¬ cf p ≠ 0), cf p • x p = 0 :=
      Finset.sum_eq_zero fun p hp => by rw [not_not.mp (mem_filter.mp hp).2, zero_smul]
    rw [hrest, add_zero] at hval
    exact hval
  have hxq : x q = ∑ p ∈ Pnz.erase q, (-(cf p / cf q)) • x p := by
    have hadd := Finset.add_sum_erase Pnz (fun p => cf p • x p) hqmem
    rw [hsumP] at hadd
    have hcqx : cf q • x q = - ∑ p ∈ Pnz.erase q, cf p • x p := eq_neg_of_add_eq_zero_left hadd
    calc x q = (cf q)⁻¹ • (cf q • x q) := by rw [smul_smul, inv_mul_cancel₀ hcq, one_smul]
      _ = (cf q)⁻¹ • (- ∑ p ∈ Pnz.erase q, cf p • x p) := by rw [hcqx]
      _ = ∑ p ∈ Pnz.erase q, (-(cf p / cf q)) • x p := by
        rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [smul_smul, ← neg_smul, div_eq_inv_mul]
  have hlt : ∀ p ∈ Pnz.erase q, p.val < q.val := by
    intro p hp
    refine lt_of_le_of_ne (hqmax p (Finset.mem_of_mem_erase hp)) fun h => ?_
    exact Finset.ne_of_mem_erase hp (Fin.ext h)
  have hw : v ᵥ* M.wordMatrix ℚ w = x q ᵥ* M.wordMatrix ℚ (w.drop q) := by
    simp only [x, Matrix.vecMul_vecMul, ← DFA.wordMatrix_append, List.take_append_drop]
  rw [hw, hxq, Matrix.sum_vecMul, sum_dotProduct]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Matrix.smul_vecMul, smul_dotProduct]
  have hpq := hlt p hp
  have hq := q.isLt
  simp only [x, Matrix.vecMul_vecMul, ← DFA.wordMatrix_append]
  rw [ih _ ?_ ?_, smul_zero]
  · have h1 := ctrlD_take_le (D := Γ) w (le_of_lt hpq)
    have h2 := List.take_append_drop q.val w
    have h3 : ctrlD Γ w = ctrlD Γ (w.take q) + ctrlD Γ (w.drop q) := by
      rw [← ctrlD_append, h2]
    rw [ctrlD_append]
    omega
  · simp only [List.length_append, List.length_take, List.length_drop]
    omega

/-- **One level of the induction**, for every tail of `T` at once. -/
theorem orth_level_bridge (h : IsGammaPerm M Γ C) {T : Set (List α)} {ℓ : ℕ}
    (hT : IsTailSet M Γ C T ℓ) (hB : ClusterBridge M Γ C T) {S : Finset σ} (hS : S ⊆ C)
    (hshort : ∀ τ ∈ T, ∀ w : List α, w.length ≤ Fintype.card σ → nu M C τ S w ≤ S.card)
    {r : ℕ} (hprev : ∀ r' < r, ∀ τ ∈ T, OrthG M Γ C τ S r') :
    ∀ τ ∈ T, OrthG M Γ C τ S r := by
  intro τ hτ
  have hu := (hT τ hτ).1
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
      by_cases hsh : w.length + 1 ≤ Fintype.card σ
      · rw [pair_uC, level_short_bridge h hT hB hS hshort hprev f hf hτ w (by omega) hsh,
          nu_eq_card h hu hS hprevτ w hw, sub_self]
      · exact pair_zero_of_long _ (uC_mem_zeroSum f) _ w (by omega) fun w' hc hl =>
          ih w'.length (hL ▸ hl) f w' (hc.trans hw) rfl
  intro f w hw
  have := key _ f w hw rfl
  rw [pair_uC, sub_eq_zero] at this
  exact_mod_cast this

/-- **Relative extension from the bridge.** In a synchronizing automaton where `Γ` permutes
`C` and `T` is a nonempty family of tails, the bridge for `T` gives: every nonempty `S ⊊ C`
has a tail `τ ∈ T` and a word `w`, `|w| ≤ n`, with `|S| < |{q ∈ C : q · w τ ∈ S}|`. -/
theorem relative_extension_cluster (h : IsGammaPerm M Γ C) {T : Set (List α)} {ℓ : ℕ}
    (hT : IsTailSet M Γ C T ℓ) (hT0 : T.Nonempty) (hB : ClusterBridge M Γ C T)
    (hM : M.IsSynchronizing) {S : Finset σ} (hS : S ⊆ C) (hS0 : S.Nonempty) (hS1 : S ≠ C) :
    ∃ τ ∈ T, ∃ w : List α, w.length ≤ Fintype.card σ ∧
      S.card < (C.filter fun q => M.evalFrom q (w ++ τ) ∈ S).card := by
  by_contra hcon
  push Not at hcon
  have hshort : ∀ τ ∈ T, ∀ w : List α, w.length ≤ Fintype.card σ → nu M C τ S w ≤ S.card :=
    fun τ hτ w hw => hcon τ hτ w hw
  have horth : ∀ r, ∀ τ ∈ T, OrthG M Γ C τ S r := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih => exact orth_level_bridge h hT hB hS hshort ih
  obtain ⟨τ, hτ⟩ := hT0
  have hconst : ∀ w, nu M C τ S w = S.card := by
    intro w
    induction w with
    | nil => exact nu_nil h (hT τ hτ).1 hS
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

end Level

/-! ### Initialization and the reset bound -/

section Reset

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq α]
variable {M : DFA α σ} {Γ : Finset α} {C : Finset σ} {u : List α}

/-- `Y_C = span {e_x : x ∈ C}`. -/
def YC (C : Finset σ) : Submodule ℚ (σ → ℚ) :=
  Submodule.span ℚ (Set.range fun x : C => Pi.single (x : σ) (1 : ℚ))

theorem finrank_YC : Module.finrank ℚ (YC C) = C.card := by
  rw [YC, finrank_span_eq_card, Fintype.card_coe]
  have := (Pi.basisFun ℚ σ).linearIndependent.comp (fun x : C => (x : σ))
    Subtype.val_injective
  convert this using 1
  funext x
  simp

theorem indC_vecMul_apply (x : List α) (y : σ) :
    (indC C ᵥ* M.wordMatrix ℚ x) y = ((C.filter fun q => M.evalFrom q x = y).card : ℚ) := by
  simp only [Matrix.vecMul, dotProduct, indC, DFA.wordMatrix_apply, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.sum_boole]
  congr 2
  ext q
  simp

/-- If `w u` is injective on `C`, then `𝟙_C P_{w u} = 𝟙_C`. -/
theorem indC_of_injOn (htail : ∀ q, M.evalFrom q u ∈ C) (w : List α)
    (hinj : ∀ q1 ∈ C, ∀ q2 ∈ C, M.evalFrom q1 (w ++ u) = M.evalFrom q2 (w ++ u) → q1 = q2) :
    indC C ᵥ* M.wordMatrix ℚ (w ++ u) = indC C := by
  have hmem : ∀ q, M.evalFrom q (w ++ u) ∈ C := fun q => by
    rw [DFA.evalFrom_of_append]; exact htail _
  funext y
  rw [indC_vecMul_apply]
  set g := fun q => M.evalFrom q (w ++ u)
  by_cases hy : y ∈ C
  · obtain ⟨q0, hq0, hq0y⟩ := Finset.surj_on_of_inj_on_of_card_le (s := C) (t := C)
      (fun q _ => g q) (fun q _ => hmem q)
      (fun q1 q2 h1 h2 h => hinj q1 h1 q2 h2 h) le_rfl y hy
    have : C.filter (fun q => g q = y) = {q0} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hq, hqy⟩
        exact hinj q hq q0 hq0 (hqy.trans hq0y)
      · rintro rfl
        exact ⟨hq0, hq0y.symm⟩
    rw [this, Finset.card_singleton]
    simp [indC, hy]
  · have : C.filter (fun q => g q = y) = ∅ := by
      ext q
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ hqy
      exact hy (hqy ▸ hmem q)
    rw [this, Finset.card_empty]
    simp [indC, hy]

/-- The left kernel of `P_u` has dimension at most `n − m`. -/
theorem finrank_ker_le (h : IsGammaPerm M Γ C) (hu : IsGWord Γ u) :
    Module.finrank ℚ (LinearMap.ker (Matrix.vecMulLinear (M.wordMatrix ℚ u))) ≤
      Fintype.card σ - C.card := by
  set φ := Matrix.vecMulLinear (M.wordMatrix ℚ u)
  have hY : YC C ≤ LinearMap.range φ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, -, hy⟩ := h.evalFrom_surj hu x x.2
    refine ⟨Pi.single y 1, ?_⟩
    simp only [φ, Matrix.vecMulLinear_apply, OneCluster.single_vecMul_wordMatrix, hy]
  have h1 := Submodule.finrank_mono hY
  rw [finrank_YC] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker φ
  rw [Module.finrank_fintype_fun_eq_card] at h2
  omega

/-- **Long words for the initialization.** -/
theorem indC_all (h : IsGammaPerm M Γ C) (hu : IsGWord Γ u) (hm : 0 < C.card)
    (hshort : ∀ w : List α, w.length ≤ Fintype.card σ - C.card + 1 →
      indC C ᵥ* M.wordMatrix ℚ (w ++ u) = indC C) :
    ∀ w : List α, indC C ᵥ* M.wordMatrix ℚ (w ++ u) = indC C := by
  classical
  set P := M.wordMatrix ℚ u
  set N := LinearMap.ker (Matrix.vecMulLinear P)
  set E := Submodule.span ℚ {indC C} ⊔ N
  have hE : Module.finrank ℚ E ≤ Fintype.card σ - C.card + 1 := by
    have h1 := Submodule.finrank_add_le_finrank_add_finrank (Submodule.span ℚ {indC C}) N
    have h2 : Module.finrank ℚ (Submodule.span ℚ ({indC C} : Set (σ → ℚ))) ≤ 1 :=
      (finrank_span_le_card ({indC C} : Set (σ → ℚ))).trans (by simp)
    have h3 : Module.finrank ℚ N ≤ Fintype.card σ - C.card := finrank_ker_le h hu
    have h1' : Module.finrank ℚ E ≤ Module.finrank ℚ (Submodule.span ℚ ({indC C} : Set _)) +
      Module.finrank ℚ N := h1
    omega
  have hG : ∀ x : List α, indC C ᵥ* M.wordMatrix ℚ (x ++ u) =
      (indC C ᵥ* M.wordMatrix ℚ x) ᵥ* P := fun x => by
    rw [DFA.wordMatrix_append, Matrix.vecMul_vecMul]
  have h0 : indC C ᵥ* P = indC C := by
    have := hshort [] (by simp)
    simpa using this
  have hsumC : ∀ x : List α, ∑ y, (indC C ᵥ* M.wordMatrix ℚ x) y = C.card := by
    intro x
    rw [DFA.sum_vecMul_wordMatrix]
    simp only [indC]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have key : ∀ L, ∀ w : List α, w.length = L →
      indC C ᵥ* M.wordMatrix ℚ (w ++ u) = indC C := by
    intro L
    induction L using Nat.strong_induction_on with
    | _ L ih =>
      intro w hL
      by_cases hsh : L ≤ Fintype.card σ - C.card + 1
      · exact hshort w (by omega)
      let x : Fin L → σ → ℚ := fun i => indC C ᵥ* M.wordMatrix ℚ (w.take i)
      have hxE : ∀ i, x i ∈ E := by
        intro i
        have hxi : x i ᵥ* P = indC C := by
          rw [← hG]
          exact ih _ (by rw [List.length_take]; omega) _ rfl
        have : x i = indC C + (x i - indC C) := by abel
        rw [this]
        refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.subset_span rfl))
          (Submodule.mem_sup_right ?_)
        rw [LinearMap.mem_ker, map_sub, Matrix.vecMulLinear_apply, Matrix.vecMulLinear_apply,
          hxi, h0, sub_self]
      let vec : Fin L → E := fun i => ⟨x i, hxE i⟩
      have hdep : ¬ LinearIndependent ℚ vec := by
        intro hli
        have hle := hli.fintype_card_le_finrank
        simp only [Fintype.card_fin] at hle
        omega
      rw [Fintype.linearIndependent_iff] at hdep
      push Not at hdep
      obtain ⟨cf, hsum0, p₀, hp₀⟩ := hdep
      have hsum : ∑ i, cf i • x i = 0 := by
        have hval := congrArg Subtype.val hsum0
        simpa using hval
      let Pnz : Finset (Fin L) := univ.filter fun p => cf p ≠ 0
      obtain ⟨q, hqmem, hqmax⟩ :=
        Finset.exists_max_image Pnz (fun p => p.val) ⟨p₀, by simp [Pnz, hp₀]⟩
      have hcq : cf q ≠ 0 := (mem_filter.mp hqmem).2
      have hzero : ∀ p : Fin L, q.val < p.val → cf p = 0 := by
        intro p hp
        by_contra h
        have := hqmax p (by simp [Pnz, h])
        omega
      have hcsum : ∑ i, cf i = 0 := by
        have := congrArg (fun v : σ → ℚ => ∑ y, v y) hsum
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Finset.sum_const_zero] at this
        rw [Finset.sum_comm] at this
        simp only [← Finset.mul_sum, x, hsumC] at this
        rw [← Finset.sum_mul] at this
        exact (mul_eq_zero.mp this).resolve_right (by exact_mod_cast hm.ne')
      set D := M.wordMatrix ℚ (w.drop q ++ u)
      have happ := congrArg (fun v => v ᵥ* D) hsum
      simp only [Matrix.sum_vecMul, Matrix.smul_vecMul, Matrix.zero_vecMul] at happ
      have hterm : ∀ p : Fin L, cf p • (x p ᵥ* D) = cf p • (if p = q then
          indC C ᵥ* M.wordMatrix ℚ (w ++ u) else indC C) := by
        intro p
        rcases lt_trichotomy p.val q.val with hpq | hpq | hpq
        · rw [ite_eq_right (fun h => by subst h; omega)]
          congr 1
          simp only [x, D, Matrix.vecMul_vecMul, ← DFA.wordMatrix_append, ← List.append_assoc]
          exact ih _ (by
            simp only [List.length_append, List.length_take, List.length_drop]
            have := q.isLt
            omega) _ rfl
        · have hpq' : p = q := Fin.ext hpq
          subst hpq'
          rw [ite_eq_left rfl]
          congr 1
          simp only [x, D, Matrix.vecMul_vecMul, ← DFA.wordMatrix_append, ← List.append_assoc,
            List.take_append_drop]
        · rw [hzero p hpq, zero_smul, zero_smul]
      simp only [hterm] at happ
      have hsplit : ∑ p : Fin L, cf p • (if p = q then
          indC C ᵥ* M.wordMatrix ℚ (w ++ u) else indC C) =
          (∑ p, cf p) • indC C + cf q •
            (indC C ᵥ* M.wordMatrix ℚ (w ++ u) - indC C) := by
        rw [Finset.sum_smul, smul_sub, ← Finset.add_sum_erase _ _ (Finset.mem_univ q),
          ← Finset.add_sum_erase _ (fun p => cf p • indC C) (Finset.mem_univ q), ite_eq_left rfl]
        rw [Finset.sum_congr rfl fun p hp => by rw [ite_eq_right (Finset.ne_of_mem_erase hp)]]
        abel
      rw [hsplit, hcsum, zero_smul, zero_add, smul_eq_zero] at happ
      rcases happ with h | h
      · exact absurd h hcq
      · exact sub_eq_zero.mp h
  exact fun w => key _ w rfl

/-- **Initialization.** If `m ≥ 2` and `M` is synchronizing, some word `w` with
`|w| ≤ n − m + 1` makes `w u` non-injective on `C`. -/
theorem init (h : IsGammaPerm M Γ C) (hu : IsGWord Γ u) (htail : ∀ q, M.evalFrom q u ∈ C)
    (hm2 : 2 ≤ C.card) (hM : M.IsSynchronizing) :
    ∃ w : List α, w.length ≤ Fintype.card σ - C.card + 1 ∧ ∃ q1 ∈ C, ∃ q2 ∈ C,
      q1 ≠ q2 ∧ M.evalFrom q1 (w ++ u) = M.evalFrom q2 (w ++ u) := by
  by_contra hcon
  push Not at hcon
  have hall := indC_all h hu (by omega) fun w hw => indC_of_injOn htail w fun q1 h1 q2 h2 he => by
    by_contra hne
    exact hcon w hw q1 h1 q2 h2 hne he
  obtain ⟨z, p0, hz⟩ := hM
  set y0 := M.evalFrom p0 u
  have h1 := congrFun (hall z) y0
  rw [indC_vecMul_apply] at h1
  have hfil : C.filter (fun q => M.evalFrom q (z ++ u) = y0) = C := by
    apply Finset.filter_true_of_mem
    intro q _
    rw [DFA.evalFrom_of_append, hz]
  have hy0 : y0 ∈ C := htail p0
  rw [hfil] at h1
  simp only [indC, hy0, ite_true] at h1
  have : C.card = 1 := by exact_mod_cast h1
  omega

/-- Growing a subset of `C` backwards (each step may use its own tail). -/
theorem grow (h : IsGammaPerm M Γ C) {T : Set (List α)} {ℓ : ℕ}
    (hT : IsTailSet M Γ C T ℓ) (hT0 : T.Nonempty) (hB : ClusterBridge M Γ C T)
    (hM : M.IsSynchronizing) :
    ∀ d, ∀ S : Finset σ, S ⊆ C → S.Nonempty → C.card - S.card = d →
      ∃ v : List α, v.length ≤ d * (Fintype.card σ + ℓ) ∧
        ∀ q ∈ C, M.evalFrom q v ∈ S := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro S hS hS0 hd
    by_cases hSC : S = C
    · exact ⟨[], by simp, fun q hq => by simpa [hSC] using hq⟩
    obtain ⟨τ, hτ, w, hw, hlt⟩ := relative_extension_cluster h hT hT0 hB hM hS hS0 hSC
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

/-- **Reset bound from the bridge.** `rt(M) ≤ (m − 1)(n − 1) + m ℓ`. -/
theorem reset_bound_cluster (h : IsGammaPerm M Γ C) {T : Set (List α)} {ℓ : ℕ}
    (hT : IsTailSet M Γ C T ℓ) (hT0 : T.Nonempty) (hB : ClusterBridge M Γ C T)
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
  obtain ⟨v, hv, hmap⟩ := grow h hT ⟨u, huT⟩ hB hM _ S1 hS1 (Finset.card_pos.mp (by omega)) rfl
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

/-- **The Černý bound from the bridge.** If moreover `ℓ ≤ n − m`, `rt(M) ≤ (n − 1)²`. -/
theorem cerny_cluster (h : IsGammaPerm M Γ C) {T : Set (List α)} {ℓ : ℕ}
    (hT : IsTailSet M Γ C T ℓ) (hT0 : T.Nonempty) (hB : ClusterBridge M Γ C T)
    (hM : M.IsSynchronizing) (hℓ : ℓ ≤ Fintype.card σ - C.card) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1) ^ 2 := by
  obtain ⟨w, hw, hlen⟩ := reset_bound_cluster h hT hT0 hB hM
  refine ⟨w, hw, hlen.trans ?_⟩
  obtain ⟨z0, p00, -⟩ := hM
  obtain ⟨u, huT⟩ := hT0
  have hm : 0 < C.card := Finset.card_pos.mpr ⟨_, (hT u huT).2.1 p00⟩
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

end Reset

end Cerny.Multiscale.RegularCluster
