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

public import Cerny.Historical.Circulant.Spectral

@[expose] public section

/-!
# Lemma S for a diagonalizable operator in the span of two free letters

This file generalizes the spectral identity `lemmaS` of `Cerny/Historical/Circulant/Spectral.lean` from a
single cycle letter `T = P_a` with `T^m = 1` to an operator `A` and spectral projectors `E_j`
satisfying only:

* `Σ_j E_j = 1` and `E_j A = λ_j E_j`;
* right multiplication by every `E_j` preserves each filtration level (for example, `E_j` is a
  polynomial in `A = P_s + P_t`);
* `dim (V_{λ_j} ∩ Z) ≤ d_j`, where `V_λ = {v : v A = λ v}` and `Z` is the zero-sum space;
* `Π_j (1 − λ_j x + x²)^{d_j} = (1 + x + ⋯ + x^{n−1})²` and `Σ_j d_j = n − 1`.

The free letters are two letters `s, t`; a *control* is any other letter (`ctrl2`).
The filtration is `genLt r = span {u_f P_w : w has fewer than r controls}`, so
`genLt (r + 1)` is the `L_r` of `Basic.lean` with two free letters, and `genLt 0 = 0`.

The weights are not the coefficients `κ` of `χ_Z`. They are the Chebyshev weights: with
`U_0 = 1`, `U_1 = A`, `U_{e+2} = A U_{e+1} − U_e`, and `a_0 = 1`, `a_j = 2` for `j ≥ 1`,

`Σ_{|e| ≤ D} a_{D − |e|} u_f U_{e_0}(A) G_1 U_{e_1}(A) ⋯ G_r U_{e_r}(A) ∈ genLt r`,
`D = n − 1 − r` (`lemmaS_two`).

For the undirected `n`-cycle this identity reads, in Chebyshev form, `Σ_n χ_n[t_0..t_r] x^{n−1−r} = (1+x)/(1−x) Π_i Σ_e U_e(t_i) x^e`.
In this form every coefficient is visibly nonnegative after `U_e(A)` is expanded into words
(`Cerny/Historical/Group/UndirectedDubuc.lean`), so the grouped coefficients of `Kappa.lean`
(`aggK_eq_choose`) are not needed.

* (S-a) `sa_mem_genLt`: copied from `sa_chainE_mem_genSpan_of_mult`, with `E_j` abstract.
* (S-b) `sb_coefU_eq_zero`: the coefficient of a projector chain is `[x^D] F` with
  `F = a(x) Π_i Σ_{e ≤ D} U_e(λ_{α_i}) x^e`. Modulo `x^{D+1}`, `F ≡ (1 − x²) R` where
  `Θ = Π_i (1 − λ_{α_i} x + x²) · R`. `R` is palindromic of degree `2D − 2`, so the middle
  coefficient of `(1 − x²) R` vanishes. This replaces the degree argument of `sb_coefS_eq_zero`.
-/

namespace Cerny.Circulant.TwoFree

open Finset Matrix

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq α]

/-! ### Controls and the filtration -/

/-- The number of controls (letters other than `s` and `t`) in a word. -/
def ctrl2 (s t : α) : List α → ℕ
  | [] => 0
  | b :: w => (if b = s ∨ b = t then 0 else 1) + ctrl2 s t w

theorem ctrl2_append (s t : α) (u v : List α) :
    ctrl2 s t (u ++ v) = ctrl2 s t u + ctrl2 s t v := by
  induction u with
  | nil => simp [ctrl2]
  | cons b u ih => simp only [List.cons_append, ctrl2, ih]; omega

theorem ctrl2_le_length (s t : α) (w : List α) : ctrl2 s t w ≤ w.length := by
  induction w with
  | nil => simp [ctrl2]
  | cons b w ih => simp only [ctrl2, List.length_cons]; split_ifs <;> omega

/-- `genLt r = span {u_f P_w : ctrl2 w < r}`; this is `L_{r−1}` and `genLt 0 = 0`. -/
def genLt (M : DFA α σ) (s t : α) (r : ℕ) : Submodule ℂ (σ → ℂ) :=
  Submodule.span ℂ {v | ∃ f w, ctrl2 s t w < r ∧ v = uRow M ℂ f ᵥ* M.wordMatrix ℂ w}

variable {M : DFA α σ} {s t : α}

theorem genLt_mono {r r' : ℕ} (h : r ≤ r') : genLt M s t r ≤ genLt M s t r' := by
  apply Submodule.span_mono
  rintro _ ⟨f, w, hw, rfl⟩
  exact ⟨f, w, by omega, rfl⟩

theorem uRow_mem_genLt (f : α) : uRow M ℂ f ∈ genLt M s t 1 :=
  Submodule.subset_span ⟨f, [], by simp [ctrl2], by simp⟩

theorem vecMul_letter_mem_genLt' (b : α) {r : ℕ} {v : σ → ℂ} (hv : v ∈ genLt M s t r) :
    v ᵥ* M.letterMatrix ℂ b ∈ genLt M s t (r + if b = s ∨ b = t then 0 else 1) := by
  have hle : (genLt M s t r).map (Matrix.vecMulLinear (M.letterMatrix ℂ b)) ≤
      genLt M s t (r + if b = s ∨ b = t then 0 else 1) := by
    rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨f, w, hw, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    refine Submodule.subset_span ⟨f, w ++ [b], ?_, ?_⟩
    · rw [ctrl2_append]
      simp only [ctrl2]
      split_ifs <;> omega
    · simp [DFA.wordMatrix_append, DFA.wordMatrix_cons, Matrix.vecMul_vecMul]
  exact hle ⟨v, hv, rfl⟩

theorem vecMul_letter_mem_genLt (b : α) {r : ℕ} {v : σ → ℂ} (hv : v ∈ genLt M s t r) :
    v ᵥ* M.letterMatrix ℂ b ∈ genLt M s t (r + 1) := by
  have := vecMul_letter_mem_genLt' b hv
  exact genLt_mono (by split_ifs <;> omega) this

theorem vecMul_free_mem_genLt {b : α} (hb : b = s ∨ b = t) {r : ℕ} {v : σ → ℂ}
    (hv : v ∈ genLt M s t r) : v ᵥ* M.letterMatrix ℂ b ∈ genLt M s t r := by
  have := vecMul_letter_mem_genLt' b hv
  rwa [ite_eq_left hb, add_zero] at this

/-- `L ⊆ Z`. -/
theorem genLt_le_ker (r : ℕ) :
    genLt M s t r ≤ LinearMap.ker (∑ q : σ, LinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) q) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨f, w, -, rfl⟩
  have hrow : ∀ (P : Matrix σ σ ℂ) (v : σ → ℂ), (∀ x, ∑ y, P x y = 1) →
      ∑ y, (v ᵥ* P) y = ∑ x, v x := by
    intro P v hP
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hP]
  have hw : ∀ x, ∑ y, M.wordMatrix ℂ w x y = 1 := by
    intro x
    simp [DFA.wordMatrix_apply]
  have hf : ∀ x, ∑ y, M.letterMatrix ℂ f x y = 1 := by
    intro x
    simp [DFA.letterMatrix_apply]
  simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sum_apply, LinearMap.proj_apply]
  rw [hrow _ _ hw]
  simp only [uRow, Pi.sub_apply, Finset.sum_sub_distrib]
  rw [hrow _ _ hf]
  simp

/-! ### Chebyshev operators and chains -/

/-- `U_0 = 1`, `U_1 = A`, `U_{e+2} = A U_{e+1} − U_e`. -/
noncomputable def UM (A : Matrix σ σ ℂ) : ℕ → Matrix σ σ ℂ
  | 0 => 1
  | 1 => A
  | e + 2 => A * UM A (e + 1) - UM A e

/-- The scalar Chebyshev sequence `U_e(μ)`. -/
noncomputable def US (μ : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => μ
  | e + 2 => μ * US μ (e + 1) - US μ e

theorem mul_UM {A E : Matrix σ σ ℂ} {μ : ℂ} (h : E * A = μ • E) (e : ℕ) :
    E * UM A e = US μ e • E := by
  have key : ∀ e, E * UM A e = US μ e • E ∧ E * UM A (e + 1) = US μ (e + 1) • E := by
    intro e
    induction e with
    | zero => exact ⟨by simp [UM, US], by simp [UM, US, h]⟩
    | succ e ih =>
      refine ⟨ih.2, ?_⟩
      rw [show UM A (e + 1 + 1) = A * UM A (e + 1) - UM A e from rfl,
        show US μ (e + 1 + 1) = μ * US μ (e + 1) - US μ e from rfl, mul_sub, ← mul_assoc, h,
        Matrix.smul_mul, ih.2, ih.1, smul_smul, sub_smul]
  exact (key e).1

section Spectral

variable {J : Type*} [Fintype J]

theorem UM_eq_sum {A : Matrix σ σ ℂ} {E : J → Matrix σ σ ℂ} {lam : J → ℂ}
    (hsum : ∑ j, E j = 1) (heig : ∀ j, E j * A = lam j • E j) (e : ℕ) :
    UM A e = ∑ j, US (lam j) e • E j := by
  conv_lhs => rw [← one_mul (UM A e), ← hsum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => mul_UM (heig j) e

/-- `U_{e_0}(A) P_{g_1} U_{e_1}(A) ⋯ P_{g_r} U_{e_r}(A)`. -/
noncomputable def chainU (A : Matrix σ σ ℂ) (M : DFA α σ) :
    (r : ℕ) → (Fin r → α) → (Fin (r + 1) → ℕ) → Matrix σ σ ℂ
  | 0, _, e => UM A (e 0)
  | r + 1, g, e => UM A (e 0) * M.letterMatrix ℂ (g 0) * chainU A M r (Fin.tail g) (Fin.tail e)

/-- `E_{k_0} P_{g_1} E_{k_1} ⋯ P_{g_r} E_{k_r}`. -/
noncomputable def chainEJ (E : J → Matrix σ σ ℂ) (M : DFA α σ) :
    (r : ℕ) → (Fin r → α) → (Fin (r + 1) → J) → Matrix σ σ ℂ
  | 0, _, k => E (k 0)
  | r + 1, g, k => E (k 0) * M.letterMatrix ℂ (g 0) * chainEJ E M r (Fin.tail g) (Fin.tail k)

theorem sum_pi_succ {β : Type*} [AddCommMonoid β] (n : ℕ) (F : (Fin (n + 1) → J) → β) :
    ∑ k, F k = ∑ a, ∑ k' : Fin n → J, F (Fin.cons a k') := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => J).sum_comp, Fintype.sum_prod_type]
  rfl

omit [DecidableEq α] in
theorem chainU_eq_sum {A : Matrix σ σ ℂ} {E : J → Matrix σ σ ℂ} {lam : J → ℂ}
    (hsum : ∑ j, E j = 1) (heig : ∀ j, E j * A = lam j • E j) (r : ℕ) (g : Fin r → α)
    (e : Fin (r + 1) → ℕ) :
    chainU A M r g e = ∑ k : Fin (r + 1) → J, (∏ i, US (lam (k i)) (e i)) • chainEJ E M r g k := by
  induction r with
  | zero =>
    rw [sum_pi_succ]
    simp only [chainU, chainEJ, UM_eq_sum hsum heig (e 0)]
    apply Finset.sum_congr rfl
    intro a _
    simp
  | succ r ih =>
    rw [sum_pi_succ]
    simp only [chainU, chainEJ]
    rw [ih (Fin.tail g) (Fin.tail e), UM_eq_sum hsum heig (e 0), Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k' _
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail_cons, smul_mul_assoc,
      mul_smul_comm, smul_smul]
    congr 1
    simp only [Fin.tail]
    ring

/-- `a_0 = 1`, `a_j = 2` for `j ≥ 1`: the coefficients of `(1 + x)/(1 − x)`. -/
noncomputable def aC (j : ℕ) : ℂ := if j = 0 then 1 else 2

/-- The coefficient of a projector chain. -/
noncomputable def coefU (lam : J → ℂ) (r D : ℕ) (k : Fin (r + 1) → J) : ℂ :=
  ∑ e ∈ boxH r D, aC (D - ∑ i, e i) * ∏ i, US (lam (k i)) (e i)

omit [DecidableEq α] in
/-- Expansion: the Lemma S sum is `Σ_α c(α) u_f E_{α_0} G_1 ⋯ G_r E_{α_r}`. -/
theorem sum_eq_sum_coefU {A : Matrix σ σ ℂ} {E : J → Matrix σ σ ℂ} {lam : J → ℂ}
    (hsum : ∑ j, E j = 1) (heig : ∀ j, E j * A = lam j • E j) (r D : ℕ) (f : α)
    (g : Fin r → α) :
    ∑ e ∈ boxH r D, aC (D - ∑ i, e i) • (uRow M ℂ f ᵥ* chainU A M r g e) =
      ∑ k : Fin (r + 1) → J, coefU lam r D k • (uRow M ℂ f ᵥ* chainEJ E M r g k) := by
  simp_rw [chainU_eq_sum hsum heig, Matrix.vecMul_sum, Matrix.vecMul_smul, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  unfold coefU
  rw [Finset.sum_smul]

/-! ### (S-a) control deletion -/

/-- `E_{k_i} G_{g_i} E_{k_{i+1}} ⋯ G_{g_{i+l−1}} E_{k_{i+l}}` for `ℕ`-indexed data. -/
noncomputable def segEJ (E : J → Matrix σ σ ℂ) (M : DFA α σ) (g : ℕ → α) (k : ℕ → J) (i : ℕ) :
    ℕ → Matrix σ σ ℂ
  | 0 => E (k i)
  | l + 1 => segEJ E M g k i l * M.letterMatrix ℂ (g (i + l)) * E (k (i + l + 1))

variable {E : J → Matrix σ σ ℂ}

omit [DecidableEq α] [Fintype J] in
theorem segEJ_succ_left (g : ℕ → α) (k : ℕ → J) (i l : ℕ) :
    segEJ E M g k i (l + 1) = E (k i) * M.letterMatrix ℂ (g i) * segEJ E M g k (i + 1) l := by
  induction l with
  | zero => simp [segEJ]
  | succ l ih =>
    rw [segEJ, ih, segEJ]
    simp only [mul_assoc, show i + 1 + l = i + (l + 1) by omega]

omit [DecidableEq α] [Fintype J] in
theorem segEJ_congr {g g' : ℕ → α} {k k' : ℕ → J} (i i' l : ℕ)
    (hg : ∀ j < l, g (i + j) = g' (i' + j)) (hk : ∀ j ≤ l, k (i + j) = k' (i' + j)) :
    segEJ E M g k i l = segEJ E M g' k' i' l := by
  induction l with
  | zero => simpa [segEJ] using congrArg E (hk 0 le_rfl)
  | succ l ih =>
    rw [segEJ, segEJ, ih (fun j hj => hg j (by omega)) (fun j hj => hk j (by omega)),
      hg l (by omega), show i + l + 1 = i + (l + 1) by omega,
      show i' + l + 1 = i' + (l + 1) by omega, hk (l + 1) le_rfl]

omit [DecidableEq α] [Fintype J] in
theorem segEJ_split (g : ℕ → α) (k : ℕ → J) (i p l : ℕ) :
    segEJ E M g k i (p + 1 + l) =
      segEJ E M g k i p * (M.letterMatrix ℂ (g (i + p)) * segEJ E M g k (i + p + 1) l) := by
  induction l with
  | zero => simp [segEJ, mul_assoc]
  | succ l ih =>
    rw [show p + 1 + (l + 1) = (p + 1 + l) + 1 by omega, segEJ, ih, segEJ]
    simp only [mul_assoc, show i + (p + 1 + l) = i + p + 1 + l by omega]

omit [DecidableEq α] [Fintype J] in
theorem chainEJ_eq_segEJ (a : α) : ∀ (r : ℕ) (g : Fin r → α) (k : Fin (r + 1) → J),
    chainEJ E M r g k = segEJ E M (extN a g) (extN (k 0) k) 0 r
  | 0, g, k => by simp [chainEJ, segEJ, extN]
  | r + 1, g, k => by
    rw [chainEJ, chainEJ_eq_segEJ a r, segEJ_succ_left]
    have hE : extN (k 0) k 0 = k 0 := by simp [extN]
    have hG : extN a g 0 = g 0 := by simp [extN]
    rw [hE, hG]
    congr 1
    apply segEJ_congr 0 1
    · intro j hj
      simp only [extN, zero_add, Fin.tail]
      rw [dite_eq_left hj, dite_eq_left (by omega)]
      congr 1
      ext
      simp [Fin.succ, add_comm]
    · intro j hj
      simp only [extN, zero_add, Fin.tail]
      rw [dite_eq_left (by omega), dite_eq_left (by omega)]
      congr 1
      ext
      simp [Fin.succ, add_comm]

omit [Fintype J] in
/-- Prefix rows: `u_f E_{k_0} G_1 ⋯ G_p E_{k_p} ∈ genLt (p + 1)`. -/
theorem prefix_mem_genLt (hE : ∀ j k (v : σ → ℂ), v ∈ genLt M s t k → v ᵥ* E j ∈ genLt M s t k)
    (f : α) (g : ℕ → α) (k : ℕ → J) (p : ℕ) :
    uRow M ℂ f ᵥ* segEJ E M g k 0 p ∈ genLt M s t (p + 1) := by
  induction p with
  | zero => exact hE _ _ _ (uRow_mem_genLt f)
  | succ p ih =>
    rw [segEJ, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
    exact hE _ _ _ (vecMul_letter_mem_genLt _ ih)

omit [Fintype J] in
theorem suffix_mem_genLt (hE : ∀ j k (v : σ → ℂ), v ∈ genLt M s t k → v ᵥ* E j ∈ genLt M s t k)
    (g : ℕ → α) (k : ℕ → J) (i : ℕ) {q : ℕ} {v : σ → ℂ} (hv : v ∈ genLt M s t q) (l : ℕ) :
    v ᵥ* (M.letterMatrix ℂ (g i) * segEJ E M g k (i + 1) l) ∈ genLt M s t (q + l + 1) := by
  induction l with
  | zero =>
    rw [segEJ, ← Matrix.vecMul_vecMul]
    exact hE _ _ _ (vecMul_letter_mem_genLt _ hv)
  | succ l ih =>
    rw [segEJ, ← mul_assoc, ← mul_assoc, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
    exact hE _ _ _ (vecMul_letter_mem_genLt _ ih)

omit [DecidableEq α] [Fintype J] in
theorem segEJ_eq_mul (g : ℕ → α) (k : ℕ → J) (i l : ℕ) :
    ∃ B : Matrix σ σ ℂ, segEJ E M g k i l = B * E (k (i + l)) := by
  cases l with
  | zero => exact ⟨1, by simp [segEJ]⟩
  | succ l => exact ⟨segEJ E M g k i l * M.letterMatrix ℂ (g (i + l)), by rw [segEJ]; rfl⟩

omit [Fintype J] in
/-- **(S-a) Control deletion.** If some index `j` occurs more than `d_j` times in `k`, the
chain row lies in `genLt r`. -/
theorem sa_mem_genLt [DecidableEq J] {A : Matrix σ σ ℂ} {lam : J → ℂ} {d : J → ℕ}
    (hE : ∀ j k (v : σ → ℂ), v ∈ genLt M s t k → v ᵥ* E j ∈ genLt M s t k)
    (heig : ∀ j, E j * A = lam j • E j)
    (hdim : ∀ j, Module.finrank ℂ ↥(LinearMap.ker (Matrix.vecMulLinear A - lam j • LinearMap.id) ⊓
        LinearMap.ker (∑ q : σ, LinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) q)) ≤ d j)
    {r : ℕ} (f : α) (g : Fin r → α) (k : Fin (r + 1) → J) {j : J}
    (hj : d j < (univ.filter fun i => k i = j).card) :
    uRow M ℂ f ᵥ* chainEJ E M r g k ∈ genLt M s t r := by
  classical
  rw [chainEJ_eq_segEJ f r g k]
  set gN := extN f g with hgN
  set kN := extN (k 0) k with hkN
  let x : ℕ → σ → ℂ := fun p => uRow M ℂ f ᵥ* segEJ E M gN kN 0 p
  let V : Submodule ℂ (σ → ℂ) :=
    LinearMap.ker (Matrix.vecMulLinear A - lam j • LinearMap.id) ⊓
      LinearMap.ker (∑ q : σ, LinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) q)
  have hfin : Module.finrank ℂ V ≤ d j := hdim j
  set S := univ.filter fun i : Fin (r + 1) => k i = j with hS
  have hxV : ∀ p ∈ S, x p.val ∈ V := by
    intro p hp
    have hkp : kN p.val = j := by
      simp only [hkN, extN, dite_eq_left p.isLt, Fin.eta]
      exact (mem_filter.mp hp).2
    refine ⟨?_, genLt_le_ker (p.val + 1) (prefix_mem_genLt hE f gN kN p.val)⟩
    obtain ⟨B, hB⟩ := segEJ_eq_mul (E := E) (M := M) gN kN 0 p.val
    rw [zero_add, hkp] at hB
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, Matrix.vecMulLinear_apply, sub_eq_zero]
    simp only [x, hB, Matrix.vecMul_vecMul, mul_assoc, heig j, Matrix.mul_smul,
      Matrix.vecMul_smul]
  let vec : S → V := fun p => ⟨x p.val.val, hxV p.val p.property⟩
  have hdep : ¬ LinearIndependent ℂ vec := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_coe] at hle
    omega
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨c, hsum0, p₀, hp₀⟩ := hdep
  let Pnz : Finset S := univ.filter fun p => c p ≠ 0
  obtain ⟨q, hqmem, hqmax⟩ :=
    Finset.exists_max_image Pnz (fun p : S => p.val.val) ⟨p₀, by simp [Pnz, hp₀]⟩
  have hcq : c q ≠ 0 := (mem_filter.mp hqmem).2
  have hsumP : ∑ p ∈ Pnz, c p • x p.val.val = 0 := by
    have hval := congrArg Subtype.val hsum0
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero] at hval
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun p => c p ≠ 0)] at hval
    have hrest : ∑ p ∈ univ.filter (fun p => ¬ c p ≠ 0), c p • x p.val.val = 0 :=
      Finset.sum_eq_zero fun p hp => by
        rw [not_not.mp (mem_filter.mp hp).2, zero_smul]
    rw [hrest, add_zero] at hval
    exact hval
  have hxq : x q.val.val = ∑ p ∈ Pnz.erase q, (-(c p / c q)) • x p.val.val := by
    have hadd := Finset.add_sum_erase Pnz (fun p => c p • x p.val.val) hqmem
    rw [hsumP] at hadd
    have hcqx : c q • x q.val.val = - ∑ p ∈ Pnz.erase q, c p • x p.val.val :=
      eq_neg_of_add_eq_zero_left hadd
    calc x q.val.val = (c q)⁻¹ • (c q • x q.val.val) := by
          rw [smul_smul, inv_mul_cancel₀ hcq, one_smul]
      _ = (c q)⁻¹ • (- ∑ p ∈ Pnz.erase q, c p • x p.val.val) := by rw [hcqx]
      _ = ∑ p ∈ Pnz.erase q, (-(c p / c q)) • x p.val.val := by
        rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [smul_smul, ← neg_smul, div_eq_inv_mul]
  have hlt : ∀ p ∈ Pnz.erase q, p.val.val < q.val.val := by
    intro p hp
    refine lt_of_le_of_ne (hqmax p (Finset.mem_of_mem_erase hp)) fun h => ?_
    exact Finset.ne_of_mem_erase hp (Subtype.ext (Fin.ext h))
  have hqr : q.val.val ≤ r := Nat.lt_succ_iff.mp q.val.isLt
  rcases Nat.lt_or_ge q.val.val r with hq | hq
  · obtain ⟨l, hl⟩ : ∃ l, q.val.val + 1 + l = r := ⟨r - q.val.val - 1, by omega⟩
    have hterm : uRow M ℂ f ᵥ* segEJ E M gN kN 0 r =
        x q.val.val ᵥ* (M.letterMatrix ℂ (gN q.val.val) *
          segEJ E M gN kN (q.val.val + 1) l) := by
      have h := segEJ_split (E := E) (M := M) gN kN 0 q.val.val l
      simp only [zero_add] at h
      rw [hl] at h
      rw [h, ← Matrix.vecMul_vecMul]
    rw [hterm, hxq, ← Matrix.vecMulLinear_apply, map_sum]
    refine Submodule.sum_mem _ fun p hp => ?_
    rw [map_smul, Matrix.vecMulLinear_apply]
    refine Submodule.smul_mem _ _ ?_
    have hmem := suffix_mem_genLt hE gN kN q.val.val
      (prefix_mem_genLt hE f gN kN p.val.val) l
    exact genLt_mono (by have := hlt p hp; omega) hmem
  · have hqr' : q.val.val = r := le_antisymm hqr hq
    rw [show uRow M ℂ f ᵥ* segEJ E M gN kN 0 r = x q.val.val by simp only [x, hqr'], hxq]
    refine Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ ?_
    exact genLt_mono (by have := hlt p hp; omega) (prefix_mem_genLt hE f gN kN p.val.val)

end Spectral

/-! ### (S-b) vanishing by palindromy -/

section SignedVanishing

open Polynomial

/-- `1 − μ x + x²`. -/
noncomputable def quadP (μ : ℂ) : ℂ[X] := 1 - C μ * X + X ^ 2

/-- `Σ_{e ≤ D} U_e(μ) x^e`. -/
noncomputable def usPoly (μ : ℂ) (D : ℕ) : ℂ[X] := ∑ e ∈ range (D + 1), C (US μ e) * X ^ e

/-- `Σ_{j ≤ D} a_j x^j`. -/
noncomputable def aPoly (D : ℕ) : ℂ[X] := ∑ j ∈ range (D + 1), C (aC j) * X ^ j

theorem quadP_mul_usPoly (μ : ℂ) (D : ℕ) :
    quadP μ * usPoly μ D =
      1 - C (US μ (D + 1)) * X ^ (D + 1) + C (US μ D) * X ^ (D + 2) := by
  induction D with
  | zero =>
    simp only [usPoly, zero_add, Finset.sum_range_one, pow_zero, mul_one, quadP]
    simp only [US, map_one, pow_one]
    ring
  | succ D ih =>
    rw [usPoly, Finset.sum_range_succ, ← usPoly, mul_add, ih,
      show US μ (D + 1 + 1) = μ * US μ (D + 1) - US μ D from rfl]
    simp only [quadP, map_sub, map_mul]
    ring

theorem one_sub_X_mul_aPoly (D : ℕ) : (1 - X) * aPoly D = 1 + X - 2 * X ^ (D + 1) := by
  induction D with
  | zero =>
    simp only [aPoly, zero_add, Finset.sum_range_one, aC, ite_true, pow_zero, mul_one, map_one]
    ring
  | succ D ih =>
    rw [aPoly, Finset.sum_range_succ, ← aPoly, mul_add, ih]
    rw [show aC (D + 1) = 2 from ite_eq_right (Nat.add_one_ne_zero D)]
    have h2 : (C (2 : ℂ) : ℂ[X]) = 2 := map_ofNat C 2
    rw [h2]
    ring

variable {J : Type*} [Fintype J]

omit [Fintype J] in
theorem coefU_eq_coeff (lam : J → ℂ) (r D : ℕ) (k : Fin (r + 1) → J) :
    coefU lam r D k = (aPoly D * ∏ i, usPoly (lam (k i)) D).coeff D := by
  have hprod : ∏ i, usPoly (lam (k i)) D =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin (r + 1) => range (D + 1)),
        C (∏ i, US (lam (k i)) (x i)) * X ^ (∑ i, x i) := by
    unfold usPoly
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
  have hterm : ∀ (a b : ℂ) (j s : ℕ), (C a * X ^ j * (C b * X ^ s)).coeff D =
      if D = j + s then a * b else 0 := by
    intro a b j s
    rw [show C a * X ^ j * (C b * X ^ s) = C (a * b) * X ^ (j + s) by
      rw [map_mul, pow_add]; ring, coeff_C_mul_X_pow]
  rw [hprod, aPoly, Finset.sum_mul, finsetSum_coeff]
  simp_rw [Finset.mul_sum, finsetSum_coeff, hterm]
  rw [Finset.sum_comm]
  unfold coefU boxH
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with hle
  · rw [Finset.sum_eq_single (D - ∑ i, x i)]
    · rw [ite_eq_left (by omega)]
    · intro j _ hj
      rw [ite_eq_right (by omega)]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  · exact (Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)).symm

theorem coeff_eq_of_mk_eq {D : ℕ} {p q : ℂ[X]}
    (h : Ideal.Quotient.mk (Ideal.span {(X : ℂ[X]) ^ (D + 1)}) p =
      Ideal.Quotient.mk (Ideal.span {(X : ℂ[X]) ^ (D + 1)}) q) :
    p.coeff D = q.coeff D := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  have := (Polynomial.X_pow_dvd_iff.mp h) D (by omega)
  rw [coeff_sub, sub_eq_zero] at this
  exact this

theorem natDegree_quadP_le (μ : ℂ) : (quadP μ).natDegree ≤ 2 := by
  unfold quadP
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
  · simp
  · exact (natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by norm_num))
  · exact natDegree_X_pow_le 2

theorem reflect_quadP (μ : ℂ) : reflect 2 (quadP μ) = quadP μ := by
  ext i
  rw [coeff_reflect]
  by_cases hi : i ≤ 2
  · rw [revAt_le hi]
    interval_cases i <;> simp [quadP, coeff_one, coeff_X, coeff_X_pow]
  · rw [revAt_eq_self_of_lt (by omega)]

theorem reflect_quadP_pow (μ : ℂ) (k : ℕ) :
    (quadP μ ^ k).natDegree ≤ 2 * k ∧ reflect (2 * k) (quadP μ ^ k) = quadP μ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · rw [pow_succ]
      refine (natDegree_mul_le).trans ?_
      have := natDegree_quadP_le μ
      omega
    · rw [pow_succ, show 2 * (k + 1) = 2 * k + 2 by ring,
        reflect_mul _ _ ih.1 (natDegree_quadP_le μ), ih.2, reflect_quadP]

omit [Fintype J] in
theorem reflect_prod_quadP (lam : J → ℂ) (e : J → ℕ) (S : Finset J) :
    (∏ j ∈ S, quadP (lam j) ^ e j).natDegree ≤ 2 * ∑ j ∈ S, e j ∧
      reflect (2 * ∑ j ∈ S, e j) (∏ j ∈ S, quadP (lam j) ^ e j) =
        ∏ j ∈ S, quadP (lam j) ^ e j := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_add]
    have h1 := reflect_quadP_pow (lam a) (e a)
    refine ⟨(natDegree_mul_le).trans (by omega), ?_⟩
    rw [reflect_mul _ _ h1.1 ih.1, h1.2, ih.2]

/-- **(S-b) Vanishing.** If every index `j` occurs at most `d_j` times in `k`, the coefficient
`c(α)` is zero. -/
theorem sb_coefU_eq_zero [DecidableEq J] {lam : J → ℂ} {d : J → ℕ} {n : ℕ}
    (htheta : ∏ j, quadP (lam j) ^ d j = (∑ i ∈ range n, (X : ℂ[X]) ^ i) ^ 2)
    (hdsum : ∑ j, d j = n - 1) {r : ℕ} (hr : r + 2 ≤ n) (k : Fin (r + 1) → J)
    (hmult : ∀ j, (univ.filter fun i => k i = j).card ≤ d j) :
    coefU lam r (n - 1 - r) k = 0 := by
  set D := n - 1 - r with hD
  set cnt : J → ℕ := fun j => (univ.filter fun i => k i = j).card with hcnt
  set R : ℂ[X] := ∏ j, quadP (lam j) ^ (d j - cnt j) with hR
  have hQ : ∏ i, quadP (lam (k i)) = ∏ j, quadP (lam j) ^ cnt j := by
    rw [← Finset.prod_fiberwise (s := univ) (g := k)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2], Finset.prod_const]
  have hsplit : (∑ i ∈ range n, (X : ℂ[X]) ^ i) ^ 2 = (∏ i, quadP (lam (k i))) * R := by
    rw [← htheta, hQ, hR, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← pow_add, Nat.add_sub_cancel' (hmult j)]
  set I := Ideal.span {(X : ℂ[X]) ^ (D + 1)} with hI
  have hX : ∀ m, D + 1 ≤ m → Ideal.Quotient.mk I (X ^ m) = 0 := by
    intro m hm
    rw [Ideal.Quotient.eq_zero_iff_mem, hI, Ideal.mem_span_singleton]
    exact pow_dvd_pow X hm
  have hA : Ideal.Quotient.mk I ((1 - X) * aPoly D) = Ideal.Quotient.mk I (1 + X) := by
    rw [one_sub_X_mul_aPoly, map_sub, map_mul, hX _ le_rfl, mul_zero, sub_zero]
  have hU : ∀ μ, Ideal.Quotient.mk I (quadP μ * usPoly μ D) = 1 := by
    intro μ
    rw [quadP_mul_usPoly, map_add, map_sub, map_mul, map_mul, hX _ le_rfl, hX _ (by omega),
      mul_zero, mul_zero, sub_zero, add_zero, map_one]
  have hT : Ideal.Quotient.mk I ((1 - X) ^ 2 * (∑ i ∈ range n, (X : ℂ[X]) ^ i) ^ 2) = 1 := by
    rw [show (1 - X) ^ 2 * (∑ i ∈ range n, (X : ℂ[X]) ^ i) ^ 2 =
        ((∑ i ∈ range n, (X : ℂ[X]) ^ i) * (1 - X)) ^ 2 by ring, geom_sum_mul_neg, map_pow,
      map_sub, hX _ (by omega), map_one, sub_zero, one_pow]
  have hcoef : coefU lam r D k = ((1 - X ^ 2) * R).coeff D := by
    rw [coefU_eq_coeff]
    apply coeff_eq_of_mk_eq
    have e1 : Ideal.Quotient.mk I (aPoly D * ∏ i, usPoly (lam (k i)) D) =
        Ideal.Quotient.mk I ((1 - X) ^ 2 * (∑ i ∈ range n, (X : ℂ[X]) ^ i) ^ 2) *
          Ideal.Quotient.mk I (aPoly D * ∏ i, usPoly (lam (k i)) D) := by
      rw [hT, one_mul]
    have e2 : (1 - X) ^ 2 * ((∏ i, quadP (lam (k i))) * R) *
        (aPoly D * ∏ i, usPoly (lam (k i)) D) =
        ((1 - X) * aPoly D) * ((1 - X) * R) *
          ∏ i, (quadP (lam (k i)) * usPoly (lam (k i)) D) := by
      rw [Finset.prod_mul_distrib]
      ring
    rw [e1, hsplit, ← map_mul, e2, map_mul, map_mul, hA, map_prod]
    simp_rw [hU]
    rw [Finset.prod_const_one, mul_one, ← map_mul]
    exact congrArg (Ideal.Quotient.mk I) (by ring)
  -- palindromy of `R`
  have hsumcnt : ∑ j, cnt j = r + 1 := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin (r + 1))))
      (t := univ) (f := k) (fun i _ => Finset.mem_univ _)
    simpa [hcnt] using h.symm
  have hsumR : ∑ j, (d j - cnt j) = D - 1 := by
    have hadd : ∑ j, (d j - cnt j) + ∑ j, cnt j = ∑ j, d j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hmult j)
    omega
  obtain ⟨hdeg, hrefl⟩ := reflect_prod_quadP lam (fun j => d j - cnt j) univ
  rw [hsumR, ← hR] at hdeg hrefl
  rw [hcoef, sub_mul, one_mul, coeff_sub, coeff_X_pow_mul']
  split_ifs with h2
  · have hrev : R.coeff D = R.coeff (D - 2) := by
      conv_lhs => rw [← hrefl]
      rw [coeff_reflect, revAt_le (by omega)]
      congr 1
      omega
    rw [hrev, sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]

end SignedVanishing

/-! ### Lemma S -/

/-- **Lemma S for a diagonalizable operator (Chebyshev form).** For `0 ≤ r ≤ n − 2`,
`Σ_{|e| ≤ D} a_{D − |e|} u_f U_{e_0}(A) G_1 ⋯ G_r U_{e_r}(A) ∈ genLt r`, `D = n − 1 − r`.
For `r = 0` the sum is `0`. -/
theorem lemmaS_two {J : Type*} [Fintype J] [DecidableEq J] {A : Matrix σ σ ℂ}
    {E : J → Matrix σ σ ℂ} {lam : J → ℂ} {d : J → ℕ} {n : ℕ}
    (hE : ∀ j k (v : σ → ℂ), v ∈ genLt M s t k → v ᵥ* E j ∈ genLt M s t k)
    (hsum : ∑ j, E j = 1) (heig : ∀ j, E j * A = lam j • E j)
    (hdim : ∀ j, Module.finrank ℂ ↥(LinearMap.ker (Matrix.vecMulLinear A - lam j • LinearMap.id) ⊓
        LinearMap.ker (∑ q : σ, LinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) q)) ≤ d j)
    (htheta : ∏ j, quadP (lam j) ^ d j = (∑ i ∈ range n, (Polynomial.X : Polynomial ℂ) ^ i) ^ 2)
    (hdsum : ∑ j, d j = n - 1) {r : ℕ} (hr : r + 2 ≤ n) (f : α) (g : Fin r → α) :
    ∑ e ∈ boxH r (n - 1 - r), aC (n - 1 - r - ∑ i, e i) • (uRow M ℂ f ᵥ* chainU A M r g e) ∈
      genLt M s t r := by
  rw [sum_eq_sum_coefU hsum heig]
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases hm : ∃ j, d j < (univ.filter fun i => k i = j).card
  · obtain ⟨j, hj⟩ := hm
    exact Submodule.smul_mem _ _ (sa_mem_genLt hE heig hdim f g k hj)
  · push Not at hm
    rw [sb_coefU_eq_zero htheta hdsum hr k hm, zero_smul]
    exact Submodule.zero_mem _

end Cerny.Circulant.TwoFree
