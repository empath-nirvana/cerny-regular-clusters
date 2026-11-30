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

public import Cerny.RegularClusters.Support.Bridge

@[expose] public section

/-!
# Regular clusters, part 2: the filtered Cayley–Hamilton identity for `A = Σ_Γ P_a`

Continuing `RegularCluster.Bridge` (the regular-cluster question is Steinberg's; the one-cluster
case is Zhu's theorem, arXiv:2607.19675). Let `A = Σ_{a ∈ Γ} P_a` act on rows (`Aop`) and let
`χ_Z` be its characteristic polynomial on the zero-sum rows (`chiZ`).

* `annulusG`: Zhu's annulus identity with `T = A` in place of `T = P_a`. For controls `g_1, g_2, …`
  and a level `r`, the `r`-th block component of `χ_Z(𝒯) (u_f, 0, 0, …)` lies in `L_{r−1}`,
  where `𝒯` is the block bidiagonal operator `(y_i) ↦ (y_i A + y_{i−1} P_{g_i})`
  (`OneCluster.filtered_cayley_hamilton`). Expanding `A^h` over `Γ`-words, the component is a sum
  of rows `u_f P_w` over actual words `w` with every weight `1` (`blkG_pow_single`, `WdG`): no
  regrouping is needed, exactly as in the one-letter case.
* `bridge_of_spectral` (**relative spectral criterion**): if `χ_Z = X^t · p` with all
  coefficients of `p` nonnegative, and every short word `w₀` has a *witness* (`SpectralWitness`):
  a word `w` with the same number of controls and the same tail row (possibly for another tail),
  of length in the window `t ≤ |w| ≤ n − 1`, at an index with `p_{|w| − t} > 0`, then
  `ClusterBridge` holds. Zero coefficients are not assumed away: the witness must sit at a
  positive index.
* Witnesses: `witness_window` (`w = w₀` when `t ≤ |w₀|` and `p_{|w₀|−t} > 0`) and
  `spectralWitness_of_pad` (short words padded by a `Γ`-word `ρ` before a rotated tail,
  `ρ τ' ≡ τ`), which `RegularCluster` supplies with `ρ τ' = τ γ^{km}`.
-/

set_option linter.unusedSectionVars false

namespace Cerny.Multiscale.RegularCluster

open Finset Matrix Polynomial Cerny.Core

section Spectral

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq α]

/-- `A = Σ_{a ∈ Γ} P_a`, acting on rows. -/
noncomputable def Aop (M : DFA α σ) (Γ : Finset α) : Module.End ℚ (σ → ℚ) :=
  ∑ a ∈ Γ, OneCluster.Tb M a

variable {M : DFA α σ} {Γ : Finset α} {C : Finset σ}

theorem Aop_apply (v : σ → ℚ) : Aop M Γ v = ∑ a ∈ Γ, OneCluster.Tb M a v := by
  simp [Aop, LinearMap.sum_apply]

theorem Lg_A (j : ℕ) : ∀ v ∈ Lg M Γ C j, Aop M Γ v ∈ Lg M Γ C j := fun v hv => by
  rw [Aop_apply]
  exact Submodule.sum_mem _ fun a ha => Lg_T ha j v hv

theorem zeroSum_stable_A : DFA.zeroSum ℚ σ ≤ (DFA.zeroSum ℚ σ).comap (Aop M Γ) := by
  intro v hv
  rw [Submodule.mem_comap, Aop_apply]
  exact Submodule.sum_mem _ fun a _ => OneCluster.zeroSum_stable (M := M) (a := a) hv

theorem Lg_stable (j : ℕ) : Lg M Γ C j ≤ (Lg M Γ C j).comap (Aop M Γ) :=
  fun v hv => Lg_A j v hv

theorem Lm_stable (j : ℕ) :
    OneCluster.Lm (Lg M Γ C) j ≤ (OneCluster.Lm (Lg M Γ C) j).comap (Aop M Γ) :=
  fun _ hv => OneCluster.T_Lm (fun j => Lg_A j) hv

variable (M Γ C) in
/-- `χ_Z`, the characteristic polynomial of `A` on the zero-sum rows. -/
noncomputable def chiZ : ℚ[X] :=
  (OneCluster.res (Aop M Γ) (DFA.zeroSum ℚ σ) zeroSum_stable_A).charpoly

variable (M Γ C) in
/-- `p_j`, the characteristic polynomial of `A` on `L_j / L_{j−1}`. -/
noncomputable def pjG (j : ℕ) : ℚ[X] :=
  OneCluster.sqPoly (Aop M Γ) (OneCluster.Lm (Lg M Γ C) j) (Lg M Γ C j) (Lm_stable j)
    (Lg_stable j)

theorem charpoly_Lg (r : ℕ) :
    (OneCluster.res (Aop M Γ) (Lg M Γ C r) (Lg_stable r)).charpoly =
      ∏ j ∈ range (r + 1), pjG M Γ C j := by
  induction r with
  | zero =>
    have h := OneCluster.charpoly_restrict_mul (Aop M Γ) (A := OneCluster.Lm (Lg M Γ C) 0)
      (B := Lg M Γ C 0) (OneCluster.Lm_le (L := Lg M Γ C) (fun j => Lg_mono j) 0)
      (Lm_stable 0) (Lg_stable 0)
    have h0 : (OneCluster.res (Aop M Γ) (OneCluster.Lm (Lg M Γ C) 0) (Lm_stable 0)).charpoly =
        1 := OneCluster.charpoly_eq_one_of_finrank _ (Submodule.finrank_eq_zero.mpr rfl)
    rw [h0, one_mul] at h
    rw [Finset.prod_range_one]
    exact h
  | succ r ih =>
    have h := OneCluster.charpoly_restrict_mul (Aop M Γ) (A := OneCluster.Lm (Lg M Γ C) (r + 1))
      (B := Lg M Γ C (r + 1)) (OneCluster.Lm_le (L := Lg M Γ C) (fun j => Lg_mono j) (r + 1))
      (Lm_stable (r + 1)) (Lg_stable (r + 1))
    rw [Finset.prod_range_succ, ← ih]
    exact h

/-! ### Interleaved words over `Γ` -/

/-- The words `x_0 g_1 x_1 ⋯ g_i x_i` of length `k` with `x_j` words over `Γl`, `g_j = gs j`. -/
def WdG (Γl : List α) (gs : ℕ → α) : ℕ → ℕ → List (List α)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | k + 1, 0 => (WdG Γl gs k 0).flatMap fun w => Γl.map fun a => w ++ [a]
  | k + 1, i + 1 => ((WdG Γl gs k (i + 1)).flatMap fun w => Γl.map fun a => w ++ [a]) ++
      (WdG Γl gs k i).map (· ++ [gs (i + 1)])

theorem mem_WdG {Γl : List α} (hΓl : ∀ a ∈ Γl, a ∈ Γ) {gs : ℕ → α} {k i : ℕ} {w : List α}
    (h : w ∈ WdG Γl gs k i) : w.length = k ∧ ctrlD Γ w ≤ i := by
  induction k generalizing i w with
  | zero =>
    cases i with
    | zero =>
      simp only [WdG, List.mem_singleton] at h
      subst h
      simp [ctrlD]
    | succ i => simp [WdG] at h
  | succ k ih =>
    have hstep : ∀ i, ∀ w ∈ (WdG Γl gs k i).flatMap (fun w => Γl.map fun a => w ++ [a]),
        w.length = k + 1 ∧ ctrlD Γ w ≤ i := by
      intro i w hw
      obtain ⟨w', hw', hw⟩ := List.mem_flatMap.mp hw
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw
      have := ih hw'
      rw [ctrlD_append, ctrlD_singleton, ite_eq_left (hΓl a ha)]
      simp only [List.length_append, List.length_singleton]
      omega
    cases i with
    | zero => exact hstep 0 w h
    | succ i =>
      simp only [WdG, List.mem_append] at h
      rcases h with h | h
      · exact hstep (i + 1) w h
      · obtain ⟨w', hw', rfl⟩ := List.mem_map.mp h
        have := ih hw'
        rw [ctrlD_append, ctrlD_singleton]
        simp only [List.length_append, List.length_singleton]
        split_ifs <;> omega

theorem WdG_congr {Γl : List α} {gs gs' : ℕ → α} (k : ℕ) :
    ∀ i, (∀ j, 1 ≤ j → j ≤ i → gs j = gs' j) → WdG Γl gs k i = WdG Γl gs' k i := by
  induction k with
  | zero => intro i _; cases i <;> rfl
  | succ k ih =>
    intro i h
    cases i with
    | zero => simp only [WdG, ih 0 (fun j h1 h2 => by omega)]
    | succ i =>
      simp only [WdG]
      rw [ih (i + 1) h, ih i (fun j h1 h2 => h j h1 (by omega)), h (i + 1) (by omega) le_rfl]

variable (Γ) in
/-- The control letters of `w`, indexed from `1` (default `d`). -/
def ctrlFunG (d : α) (w : List α) : ℕ → α :=
  fun j => (w.filter (fun b => decide (b ∉ Γ))).getD (j - 1) d

theorem length_filter_ctrl (w : List α) :
    (w.filter (fun b => decide (b ∉ Γ))).length = ctrlD Γ w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    by_cases hb : b ∈ Γ
    · rw [List.filter_cons_of_neg (by simpa using hb)]
      simp only [ctrlD, ite_eq_left hb]
      omega
    · rw [List.filter_cons_of_pos (by simpa using hb), List.length_cons]
      simp only [ctrlD, ite_eq_right hb]
      omega

theorem mem_WdG_self {Γl : List α} (hΓl : ∀ a ∈ Γ, a ∈ Γl) (d : α) (w : List α) :
    w ∈ WdG Γl (ctrlFunG Γ d w) w.length (ctrlD Γ w) := by
  induction w using List.reverseRecOn with
  | nil => simp [WdG, ctrlD]
  | append_singleton w b ih =>
    rw [List.length_append, List.length_singleton]
    by_cases hb : b ∈ Γ
    · have hf : ctrlFunG Γ d (w ++ [b]) = ctrlFunG Γ d w := by
        funext j
        simp [ctrlFunG, List.filter_append, hb]
      have hc : ctrlD Γ (w ++ [b]) = ctrlD Γ w := by
        rw [ctrlD_append, ctrlD_singleton, ite_eq_left hb, add_zero]
      rw [hf, hc]
      have hmem : w ++ [b] ∈ (WdG Γl (ctrlFunG Γ d w) w.length (ctrlD Γ w)).flatMap
          (fun w => Γl.map fun a => w ++ [a]) :=
        List.mem_flatMap.mpr ⟨w, ih, List.mem_map.mpr ⟨b, hΓl b hb, rfl⟩⟩
      cases hcw : ctrlD Γ w with
      | zero =>
        rw [hcw] at hmem
        exact hmem
      | succ i =>
        rw [hcw] at hmem
        exact List.mem_append_left _ hmem
    · have hc : ctrlD Γ (w ++ [b]) = ctrlD Γ w + 1 := by
        rw [ctrlD_append, ctrlD_singleton, ite_eq_right hb]
      rw [hc]
      have hlen := length_filter_ctrl (Γ := Γ) w
      have hfil : (w ++ [b]).filter (fun b => decide (b ∉ Γ)) =
          w.filter (fun b => decide (b ∉ Γ)) ++ [b] := by
        simp [List.filter_append, hb]
      have hcongr : WdG Γl (ctrlFunG Γ d (w ++ [b])) w.length (ctrlD Γ w) =
          WdG Γl (ctrlFunG Γ d w) w.length (ctrlD Γ w) := by
        apply WdG_congr
        intro j h1 h2
        simp only [ctrlFunG, hfil]
        rw [List.getD_append _ _ _ _ (by omega)]
      have hlast : ctrlFunG Γ d (w ++ [b]) (ctrlD Γ w + 1) = b := by
        simp only [ctrlFunG, hfil, Nat.add_sub_cancel]
        rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
        rfl
      simp only [WdG]
      apply List.mem_append_right
      rw [hlast, hcongr]
      exact List.mem_map.mpr ⟨w, ih, rfl⟩

variable (M Γ) in
/-- The block operator of the filtration, with `T = A` and controls `gs`. -/
noncomputable def blkG (gs : ℕ → α) : Module.End ℚ (ℕ → σ → ℚ) :=
  OneCluster.blockOp (Aop M Γ) fun i => OneCluster.Tb M (gs i)

theorem Tb_list_sum (b : α) (v : σ → ℚ) (l : List (List α)) :
    OneCluster.Tb M b ((l.map fun w => v ᵥ* M.wordMatrix ℚ w).sum) =
      ((l.map (· ++ [b])).map fun w => v ᵥ* M.wordMatrix ℚ w).sum := by
  rw [map_list_sum, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro w _
  simp [OneCluster.Tb, Matrix.vecMul_vecMul, DFA.wordMatrix_append]

theorem Aop_list_sum (v : σ → ℚ) (l : List (List α)) :
    Aop M Γ ((l.map fun w => v ᵥ* M.wordMatrix ℚ w).sum) =
      ((l.flatMap fun w => Γ.toList.map fun a => w ++ [a]).map
        fun w => v ᵥ* M.wordMatrix ℚ w).sum := by
  induction l with
  | nil => simp
  | cons w l ih =>
    rw [List.map_cons, List.sum_cons, map_add, ih, List.flatMap_cons, List.map_append,
      List.sum_append]
    congr 1
    rw [Aop_apply, ← Finset.sum_map_toList, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    simp [OneCluster.Tb, Matrix.vecMul_vecMul, DFA.wordMatrix_append]

theorem blkG_pow_single (gs : ℕ → α) (v : σ → ℚ) (k : ℕ) :
    ∀ i, ((blkG M Γ gs) ^ k) (Pi.single 0 v) i =
      ((WdG Γ.toList gs k i).map fun w => v ᵥ* M.wordMatrix ℚ w).sum := by
  induction k with
  | zero =>
    intro i
    cases i with
    | zero => simp [WdG]
    | succ i => simp [WdG]
  | succ k ih =>
    intro i
    rw [pow_succ', mul_apply_eq_comp]
    cases i with
    | zero => rw [blkG, OneCluster.blockOp_zero, ← blkG, ih, Aop_list_sum]; rfl
    | succ i =>
      rw [blkG, OneCluster.blockOp_succ, ← blkG, ih, ih, Aop_list_sum, Tb_list_sum]
      simp only [WdG, List.map_append, List.sum_append]

/-- **The annulus identity for `A = Σ_Γ P_a`.** -/
theorem annulusG (gs : ℕ → α) (f : α) (r : ℕ) :
    (aeval (blkG M Γ gs) (chiZ M Γ) (Pi.single 0 (uC M C f))) r ∈
      OneCluster.Lm (Lg M Γ C) r := by
  have hfch := OneCluster.filtered_cayley_hamilton (T := Aop M Γ)
    (B := fun i => OneCluster.Tb M (gs i)) (L := Lg M Γ C) (fun j => Lg_A j)
    (fun i j => Lg_B (gs i) j) (fun j => Lg_mono j) (pjG M Γ C)
    (fun j _ hv => OneCluster.aeval_sqPoly_mem _ _ _ hv) (uC_mem_Lg f)
    (OneCluster.sqPoly (Aop M Γ) (Lg M Γ C r) (DFA.zeroSum ℚ σ) (Lg_stable r)
      zeroSum_stable_A) r
  have hpoly : OneCluster.sqPoly (Aop M Γ) (Lg M Γ C r) (DFA.zeroSum ℚ σ) (Lg_stable r)
      zeroSum_stable_A * ∏ j ∈ range (r + 1), pjG M Γ C j = chiZ M Γ := by
    have e2 := OneCluster.charpoly_restrict_mul (Aop M Γ) (Lg_le_zeroSum (M := M) (C := C) r)
      (Lg_stable r) (zeroSum_stable_A (M := M) (Γ := Γ))
    rw [charpoly_Lg] at e2
    rw [mul_comm]
    exact e2.symm
  rw [hpoly] at hfch
  exact hfch

/-! ### Expanding the identity over words -/

theorem aeval_X_pow_mul_apply (B : Module.End ℚ (ℕ → σ → ℚ)) (t : ℕ) (p : ℚ[X])
    (x : ℕ → σ → ℚ) (r : ℕ) :
    (aeval B (X ^ t * p) x) r =
      ∑ i ∈ range (p.natDegree + 1), p.coeff i • ((B ^ (t + i)) x) r := by
  rw [map_mul, map_pow, aeval_X, aeval_eq_sum_range, mul_apply_eq_comp,
    LinearMap.sum_apply, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, map_smul, Pi.smul_apply, pow_add, mul_apply_eq_comp]

theorem sum_range_eq_list {E : Type*} [AddCommMonoid E] (N : ℕ) (g : ℕ → E) :
    ∑ i ∈ range N, g i = ((List.range N).map g).sum := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]
    simp

theorem sum_map_flatMap {β γ E : Type*} [AddCommMonoid E] (L : List β) (F : β → List γ)
    (g : γ → E) : ((L.flatMap F).map g).sum = (L.map fun b => ((F b).map g).sum).sum := by
  induction L with
  | nil => simp
  | cons b L ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

/-! ### The relative spectral criterion -/

variable (M Γ C) in
/-- **Witness support.** Every short word `w₀` (with tail `τ ∈ T`) is represented by a word
`w` (with tail `τ' ∈ T`) having the same number of controls and the same tail row,
`u_f P_{w τ'} = u_f P_{w₀ τ}`, whose length lies in the window `t ≤ |w| ≤ n − 1` at an index
where `p` is strictly positive. -/
def SpectralWitness (T : Set (List α)) (t : ℕ) (p : ℚ[X]) : Prop :=
  ∀ f, f ∉ Γ → ∀ τ ∈ T, ∀ w₀ : List α, w₀.length + 1 ≤ Fintype.card σ →
    ∃ τ' ∈ T, ∃ w : List α, ctrlD Γ w = ctrlD Γ w₀ ∧ t ≤ w.length ∧
      w.length + 1 ≤ Fintype.card σ ∧ 0 < p.coeff (w.length - t) ∧
      tailRow M C τ' f w = tailRow M C τ f w₀

theorem natDegree_chiZ_le : (chiZ M Γ).natDegree ≤ Fintype.card σ - 1 := by
  rw [chiZ, LinearMap.charpoly_natDegree]
  exact OneCluster.finrank_zeroSum_le

/-- **The relative spectral criterion gives the bridge.** If `χ_Z = X^t · p`, every coefficient
of `p` is nonnegative, and every short word has a witness at a positive index of `p`, then
`ClusterBridge` holds for `T`. The weights are the coefficients of `p`, the words are actual
words (`Γ`-letters at the `A`-steps), and nothing is regrouped. -/
theorem bridge_of_spectral {T : Set (List α)} {t : ℕ} {p : ℚ[X]}
    (hp : chiZ M Γ = X ^ t * p) (hnn : ∀ i, 0 ≤ p.coeff i)
    (hW : SpectralWitness M Γ C T t p) : ClusterBridge M Γ C T := by
  intro r f hf τ hτ w₀ hc hlen
  obtain ⟨τ', hτ', w, hwc, htw, hwl, hcpos, hrow⟩ := hW f hf τ hτ w₀ hlen
  have hp0 : p ≠ 0 := by
    intro h0
    have hm := LinearMap.charpoly_monic
      (OneCluster.res (Aop M Γ) (DFA.zeroSum ℚ σ) zeroSum_stable_A)
    rw [← chiZ, hp, h0, mul_zero] at hm
    exact hm.ne_zero rfl
  have hdeg : t + p.natDegree ≤ Fintype.card σ - 1 := by
    have := natDegree_chiZ_le (M := M) (Γ := Γ)
    rw [hp, natDegree_X_pow_mul t hp0] at this
    omega
  set gs := ctrlFunG Γ f w
  set N := p.natDegree + 1
  set F : ℕ → List (ℚ × List α) := fun i =>
    (WdG Γ.toList gs (t + i) r).map fun w' => (p.coeff i, w')
  set ws := (List.range N).flatMap F
  set g : ℚ × List α → σ → ℚ := fun q => q.1 • (uC M C f ᵥ* M.wordMatrix ℚ q.2)
  have hΓl : ∀ a ∈ Γ.toList, a ∈ Γ := fun a ha => Finset.mem_toList.mp ha
  have hsum : (ws.map g).sum =
      (aeval (blkG M Γ gs) (chiZ M Γ) (Pi.single 0 (uC M C f))) r := by
    rw [hp, aeval_X_pow_mul_apply, sum_range_eq_list, sum_map_flatMap]
    congr 1
    apply List.map_congr_left
    intro i _
    rw [blkG_pow_single, List.smul_sum, List.map_map, List.map_map]
    rfl
  refine ⟨τ', hτ', ws, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨i, hi, hqi⟩ := List.mem_flatMap.mp hq
    obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hqi
    have hi' := List.mem_range.mp hi
    have := mem_WdG hΓl hw'
    refine ⟨hnn i, this.2, ?_⟩
    rw [this.1]
    omega
  · have hi0 : w.length - t < N := by
      have := le_natDegree_of_ne_zero (ne_of_gt hcpos)
      omega
    refine ⟨(p.coeff (w.length - t), w), ?_, hcpos, hrow⟩
    refine List.mem_flatMap.mpr ⟨w.length - t, List.mem_range.mpr hi0, ?_⟩
    refine List.mem_map.mpr ⟨w, ?_, rfl⟩
    rw [show t + (w.length - t) = w.length by omega, ← hc, ← hwc]
    exact mem_WdG_self (fun a ha => Finset.mem_toList.mpr ha) f w
  · refine ⟨(ws.map g).sum, ?_, ?_⟩
    · rw [hsum]
      exact annulusG gs f r
    · rw [sub_self, Matrix.zero_vecMul]

/-! ### Witnesses -/

theorem wordMatrix_congr {x y : List α} (h : ∀ q, M.evalFrom q x = M.evalFrom q y) :
    M.wordMatrix ℚ x = M.wordMatrix ℚ y := by
  ext a b
  simp [DFA.wordMatrix_apply, h]

/-- A window word at a positive index is its own witness. -/
theorem witness_window {T : Set (List α)} {t : ℕ} {p : ℚ[X]} {τ : List α} (hτ : τ ∈ T)
    (f : α) (w₀ : List α) (ht : t ≤ w₀.length) (hlen : w₀.length + 1 ≤ Fintype.card σ)
    (hpos : 0 < p.coeff (w₀.length - t)) :
    ∃ τ' ∈ T, ∃ w : List α, ctrlD Γ w = ctrlD Γ w₀ ∧ t ≤ w.length ∧
      w.length + 1 ≤ Fintype.card σ ∧ 0 < p.coeff (w.length - t) ∧
      tailRow M C τ' f w = tailRow M C τ f w₀ :=
  ⟨τ, hτ, w₀, rfl, ht, hlen, hpos, rfl⟩

/-- Inserting a `Γ`-word `π` that fixes `C` pointwise right after a block `y` that drives every
state into `C` does not change the action: `x y π z ≡ x y z`. -/
theorem evalFrom_insert {x y π z : List α} (hy : ∀ s, M.evalFrom s y ∈ C)
    (hπ : ∀ c ∈ C, M.evalFrom c π = c) (q : σ) :
    M.evalFrom q (x ++ y ++ π ++ z) = M.evalFrom q (x ++ y ++ z) := by
  rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append (x := x ++ y),
    DFA.evalFrom_of_append (x := x ++ y), hπ _ (by rw [DFA.evalFrom_of_append]; exact hy _)]

/-- **Witnesses by padding.** Suppose every coefficient of `p` in the window is positive, and every
word shorter than `t` can be padded by a `Γ`-word `ρ` into the window, rotating its tail:
`ρ τ' ≡ τ` on every state for some `τ' ∈ T`. Then every short word has a witness. -/
theorem spectralWitness_of_pad {T : Set (List α)} {t : ℕ} {p : ℚ[X]}
    (hpos : ∀ i, t + i + 1 ≤ Fintype.card σ → 0 < p.coeff i)
    (hpad : ∀ τ ∈ T, ∀ L, L < t → ∃ τ' ∈ T, ∃ ρ : List α, IsGWord Γ ρ ∧ t ≤ L + ρ.length ∧
      L + ρ.length + 1 ≤ Fintype.card σ ∧ ∀ q, M.evalFrom q (ρ ++ τ') = M.evalFrom q τ) :
    SpectralWitness M Γ C T t p := by
  intro f _ τ hτ w₀ hlen
  by_cases ht : t ≤ w₀.length
  · exact witness_window hτ f w₀ ht hlen (hpos _ (by omega))
  · obtain ⟨τ', hτ', ρ, hρ, h1, h2, hρτ⟩ := hpad τ hτ w₀.length (by omega)
    refine ⟨τ', hτ', w₀ ++ ρ, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ctrlD_append, ctrlD_of_forall_mem hρ, add_zero]
    · rw [List.length_append]; exact h1
    · rw [List.length_append]; exact h2
    · exact hpos _ (by rw [List.length_append]; omega)
    · rw [tailRow, tailRow, List.append_assoc]
      congr 1
      apply wordMatrix_congr
      intro q
      rw [DFA.evalFrom_of_append, hρτ, ← DFA.evalFrom_of_append]

/-- **Extension of nonnegative charpoly.** The relative extension under the relative spectral
criterion. -/
theorem extension_of_nonnegative_charpoly (h : IsGammaPerm M Γ C) {T : Set (List α)} {ℓ t : ℕ}
    {p : ℚ[X]} (hT : IsTailSet M Γ C T ℓ) (hT0 : T.Nonempty) (hp : chiZ M Γ = X ^ t * p)
    (hnn : ∀ i, 0 ≤ p.coeff i) (hW : SpectralWitness M Γ C T t p) (hM : M.IsSynchronizing)
    {S : Finset σ} (hS : S ⊆ C) (hS0 : S.Nonempty) (hS1 : S ≠ C) :
    ∃ τ ∈ T, ∃ w : List α, w.length ≤ Fintype.card σ ∧
      S.card < (C.filter fun q => M.evalFrom q (w ++ τ) ∈ S).card :=
  relative_extension_cluster h hT hT0 (bridge_of_spectral hp hnn hW) hM hS hS0 hS1

end Spectral

end Cerny.Multiscale.RegularCluster
