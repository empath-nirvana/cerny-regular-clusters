/-
Copyright 2026 John Thompson.
Portions ported from A. Borisov, `cerny-lean`, `Cerny/ClusterBalanced.lean`.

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

public import Cerny.Historical.Circulant.Kappa
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.PowerSeries.WellKnown

@[expose] public section

/-!
# Permutation letters with cycles of equal length, part 3: Lemma S (the signed identity)

Lemma S (re-derived from Borisov's Lemmas 2.4–2.5). Over `ℂ`, `T = P_a`
satisfies `T^m = 1`. With `ζ` a primitive `m`-th root of unity,
`E_k = (1/m) Σ_{j<m} ζ^{−jk} T^j` are the spectral projectors, and `T^h = Σ_k ζ^{kh} E_k`.
Expanding each `T^{h_i}` writes the signed sum as `Σ_α c(α) u_f E_{α_0} G_1 ⋯ G_r E_{α_r}`.

* (S-a) If some index `k` occurs more than `d_k` times in `α` (`d_0 = c − 1`, `d_k = c`
  otherwise), the prefix rows through `E_k` are dependent in `V_k ∩ Z`, and the term lies in
  `L_{r−1}`.
* (S-b) Otherwise `∏(1 − ζ^{α_i} x)` divides `∏_k (1 − ζ^k x)^{d_k} = Σ_j κ_j x^{n−1−j}`, and
  `c(α) = [x^{n−1−r}]` of the cofactor, which is `0` by degree.
-/

namespace Cerny.Circulant

open Finset Matrix

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq α] {M : DFA α σ}

/-- The spectral projector `E_k = (1/m) Σ_{j<m} ζ^{−jk} T^j`. -/
noncomputable def proj (m : ℕ) (ζ : ℂ) (T : Matrix σ σ ℂ) (k : ℕ) : Matrix σ σ ℂ :=
  (1 / (m : ℂ)) • ∑ j ∈ range m, (ζ⁻¹ ^ (j * k)) • T ^ j

/-- `E_{α_0} P_{g_1} E_{α_1} ⋯ P_{g_r} E_{α_r}`. -/
noncomputable def chainE (m : ℕ) (ζ : ℂ) (T : Matrix σ σ ℂ) (M : DFA α σ) :
    (r : ℕ) → (Fin r → α) → (Fin (r + 1) → ℕ) → Matrix σ σ ℂ
  | 0, _, k => proj m ζ T (k 0)
  | r + 1, g, k => proj m ζ T (k 0) * M.letterMatrix ℂ (g 0) *
      chainE m ζ T M r (Fin.tail g) (Fin.tail k)

/-- The coefficient `c(α) = Σ_{|h| ≤ n−1−r} κ_{r+|h|} ∏_i ζ^{α_i h_i}`. -/
noncomputable def coefS (m c : ℕ) (ζ : ℂ) (r : ℕ) (k : Fin (r + 1) → ℕ) : ℂ :=
  ∑ h ∈ boxH r (m * c - 1 - r), (kappa m c (r + ∑ i, h i) : ℂ) * ∏ i, ζ ^ (k i * h i)

/-- `d_k`: `c − 1` for `k = 0`, `c` otherwise. -/
def multBound (c k : ℕ) : ℕ := if k = 0 then c - 1 else c

section Projectors

variable {m : ℕ} {ζ : ℂ} {T : Matrix σ σ ℂ}

omit [DecidableEq α] in
theorem letterMatrix_pow_eq_one {a : α} {π : Equiv.Perm σ} (hπ : ∀ q, M.step q a = π q)
    (hcyc : ∀ x, Function.minimalPeriod π x = m) : M.letterMatrix ℂ a ^ m = 1 := by
  have hpow : π ^ m = 1 := Circulant.pow_eq_one_of_minimalPeriod hcyc
  have hmat : ∀ k : ℕ, M.letterMatrix ℂ a ^ k = M.wordMatrix ℂ (List.replicate k a) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ih, List.replicate_succ, DFA.wordMatrix_cons]
  rw [hmat]
  ext x y
  rw [DFA.wordMatrix_apply, evalFrom_replicate hπ, hpow, Equiv.Perm.one_apply, Matrix.one_apply]

/-- Character sums: `Σ_{k<m} ζ^{ke} = m [m ∣ e]`. -/
theorem sum_pow_mul_eq (hζ : IsPrimitiveRoot ζ m) (e : ℕ) :
    ∑ k ∈ range m, ζ ^ (k * e) = if m ∣ e then (m : ℂ) else 0 := by
  have h : ∀ k, ζ ^ (k * e) = (ζ ^ e) ^ k := fun k => by rw [← pow_mul, mul_comm]
  simp_rw [h]
  split_ifs with hd
  · rw [(hζ.pow_eq_one_iff_dvd e).mpr hd]
    simp
  · have hne : ζ ^ e ≠ 1 := fun h1 => hd ((hζ.pow_eq_one_iff_dvd e).mp h1)
    rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
      zero_div]

/-- `Σ_{k<m} E_k = I` (Lemma 7.1(1)). -/
theorem sum_proj (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) :
    ∑ k ∈ range m, proj m ζ T k = 1 := by
  unfold proj
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have h : ∀ j ∈ range m, (∑ k ∈ range m, ζ⁻¹ ^ (j * k)) = if j = 0 then (m : ℂ) else 0 := by
    intro j hj
    have := sum_pow_mul_eq hζ.inv j
    rw [Finset.sum_congr rfl fun k _ => by rw [mul_comm]]
    rw [this]
    have hj' := Finset.mem_range.mp hj
    by_cases hj0 : j = 0
    · simp [hj0]
    · rw [ite_eq_right hj0, ite_eq_right]
      intro hd
      exact hj0 (Nat.eq_zero_of_dvd_of_lt hd hj')
  rw [Finset.sum_congr rfl fun j hj => by rw [h j hj]]
  simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_range, hm, ite_true, pow_zero]
  rw [smul_smul]
  have : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp
  exact one_smul _ _

/-- `E_k T = ζ^k E_k` (Lemma 7.1(1)). -/
theorem proj_mul (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) (hT : T ^ m = 1) (k : ℕ) :
    proj m ζ T k * T = ζ ^ k • proj m ζ T k := by
  set A : ℕ → Matrix σ σ ℂ := fun j => ζ⁻¹ ^ (j * k) • T ^ j with hAdef
  have hz : ζ ≠ 0 := hζ.ne_zero hm.ne'
  have hper : A m = A 0 := by
    simp only [A, hT, pow_zero, pow_mul, inv_pow, hζ.pow_eq_one, inv_one,
      one_pow]
  have hshift : ∑ j ∈ range m, A (j + 1) = ∑ j ∈ range m, A j := by
    have h1 := Finset.sum_range_succ' A m
    have h2 := Finset.sum_range_succ A m
    rw [hper] at h2
    exact add_right_cancel (h1.symm.trans h2)
  have hA : ∀ j, ζ⁻¹ ^ (j * k) • T ^ (j + 1) = ζ ^ k • A (j + 1) := by
    intro j
    simp only [A, smul_smul]
    congr 1
    rw [add_mul, one_mul, pow_add, inv_pow ζ k]
    field_simp
  unfold proj
  rw [smul_mul_assoc, Finset.sum_mul]
  simp_rw [smul_mul_assoc, ← pow_succ, hA, ← Finset.smul_sum, hshift, smul_comm (ζ ^ k)]
  rfl

/-- `E_k T^j = ζ^{kj} E_k`. -/
theorem proj_mul_pow (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) (hT : T ^ m = 1) (k j : ℕ) :
    proj m ζ T k * T ^ j = ζ ^ (k * j) • proj m ζ T k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, proj_mul hζ hm hT, smul_smul, ← pow_add]
    ring_nf

/-- `T^h = Σ_k ζ^{kh} E_k` (Lemma 7.1(2)). -/
theorem pow_eq_sum_proj (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) (hT : T ^ m = 1) (h : ℕ) :
    T ^ h = ∑ k ∈ range m, ζ ^ (k * h) • proj m ζ T k := by
  conv_lhs => rw [← one_mul (T ^ h), ← sum_proj (T := T) hζ hm, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => proj_mul_pow hζ hm hT k h

theorem proj_mul_proj_self (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) (hT : T ^ m = 1) (k : ℕ) :
    proj m ζ T k * proj m ζ T k = proj m ζ T k := by
  have hz : ζ ≠ 0 := hζ.ne_zero hm.ne'
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  nth_rw 2 [proj]
  rw [Matrix.mul_smul, Finset.mul_sum]
  simp_rw [Matrix.mul_smul, proj_mul_pow hζ hm hT, smul_smul]
  have h1 : ∀ j, ζ⁻¹ ^ (j * k) * ζ ^ (k * j) = 1 := by
    intro j
    rw [inv_pow, mul_comm j k, inv_mul_cancel₀ (pow_ne_zero _ hz)]
  simp_rw [h1, one_smul, Finset.sum_const, Finset.card_range]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, one_div, inv_mul_cancel₀ hm0, one_smul]

/-- `E_k 𝟙 = [k = 0] 𝟙` for a stochastic `T`. -/
theorem proj_mulVec_one (hζ : IsPrimitiveRoot ζ m) (hT1 : T *ᵥ (fun _ => 1) = fun _ => 1)
    {k : ℕ} (hk : k < m) :
    proj m ζ T k *ᵥ (fun _ => 1) = if k = 0 then (fun _ => (1 : ℂ)) else (0 : σ → ℂ) := by
  have hpow : ∀ j : ℕ, T ^ j *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hT1, ih]
  unfold proj
  have hm : 0 < m := by omega
  rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
  simp_rw [Matrix.smul_mulVec, hpow]
  rw [← Finset.sum_smul, sum_pow_mul_eq hζ.inv k]
  by_cases hk0 : k = 0
  · subst hk0
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    simp only [dvd_zero, ite_true]
    rw [smul_smul, one_div, inv_mul_cancel₀ hm0, one_smul]
  · have hnd : ¬ m ∣ k := fun hd => hk0 (Nat.eq_zero_of_dvd_of_lt hd hk)
    simp [hk0, hnd]

end Projectors

/-- Each `π`-cycle has `m` states when every minimal period is `m`. -/
theorem card_sameCycle_eq {π : Equiv.Perm σ} {m : ℕ}
    (hcyc : ∀ x, Function.minimalPeriod π x = m) (z : σ) :
    (univ.filter fun y => π.SameCycle z y).card = m := by
  classical
  have hsum : ∑ y, ((range m).filter fun s => (π ^ s) z = y).card = m := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun s => (π ^ s) z) (t := univ)
      (fun _ _ => Finset.mem_univ _), Finset.card_range]
  rw [Finset.card_filter, ← hsum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [card_pow_eq_of_minimalPeriod hcyc z y]

omit [DecidableEq α] in
/-- An eigenvector of `P_a` for `ζ^k`, `a` acting as `π`, scales by `(ζ^k)⁻¹` along `π`. -/
theorem eigen_apply_pow {a : α} {π : Equiv.Perm σ} (hπ : ∀ q, M.step q a = π q) {ζ : ℂ}
    (hz : ζ ≠ 0) {k : ℕ} {v : σ → ℂ} (hv : v ᵥ* M.letterMatrix ℂ a = ζ ^ k • v) (x : σ)
    (i : ℕ) : v ((π ^ i) x) = ((ζ ^ k)⁻¹) ^ i * v x := by
  have hstep : ∀ y, v (π y) = (ζ ^ k)⁻¹ * v y := by
    intro y
    have h := congrFun hv (π y)
    have hl : (v ᵥ* M.letterMatrix ℂ a) (π y) = v y := by
      simp only [Matrix.vecMul, dotProduct, DFA.letterMatrix_apply, hπ, mul_ite, mul_one,
        mul_zero, π.injective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hl, Pi.smul_apply, smul_eq_mul] at h
    rw [h, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hz), one_mul]
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih, pow_succ', mul_assoc]

omit [DecidableEq α] in
/-- **Lemma 7.1(4–5).** The eigenspace `V_k = {v : v T = ζ^k v}` meets `Z = 𝟙^⊥` in dimension at most `d_k`. -/
theorem finrank_eigen_inf_le {a : α} {π : Equiv.Perm σ} (hπ : ∀ q, M.step q a = π q) {m : ℕ}
    (hm : 0 < m) (hcyc : ∀ x, Function.minimalPeriod π x = m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) {k : ℕ} (hk : k < m) :
    Module.finrank ℂ ↥(LinearMap.ker (Matrix.vecMulLinear (M.letterMatrix ℂ a) -
        ζ ^ k • LinearMap.id) ⊓ LinearMap.ker (∑ q : σ, LinearMap.proj (R := ℂ) q)) ≤
      multBound (Fintype.card σ / m) k := by
  classical
  have hz : ζ ≠ 0 := hζ.ne_zero hm.ne'
  set W := LinearMap.ker (Matrix.vecMulLinear (M.letterMatrix ℂ a) - ζ ^ k • LinearMap.id) ⊓
    LinearMap.ker (∑ q : σ, LinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) q) with hW
  let Q := Quotient (Equiv.Perm.SameCycle.setoid π)
  -- membership facts
  have hmemV : ∀ v ∈ W, v ᵥ* M.letterMatrix ℂ a = ζ ^ k • v := by
    intro v hv
    have := (Submodule.mem_inf.mp hv).1
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at this
    simpa using this
  have hmemZ : ∀ v ∈ W, ∑ x, v x = 0 := by
    intro v hv
    have := (Submodule.mem_inf.mp hv).2
    rw [LinearMap.mem_ker] at this
    simpa [LinearMap.sum_apply] using this
  have hrep : ∀ y : σ, π.SameCycle (Quotient.out (⟦y⟧ : Q)) y := fun y =>
    Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid π) y
  -- sizes of classes
  have hclass : ∀ q : Q, (univ.filter fun x => (⟦x⟧ : Q) = q).card = m := by
    intro q
    rw [← card_sameCycle_eq hcyc (Quotient.out q)]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro rfl
      exact hrep x
    · intro h
      rw [← Quotient.out_eq q]
      exact Quotient.sound (h.symm)
  have hcard : Fintype.card σ = Fintype.card Q * m := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fun x => (⟦x⟧ : Q))
      (t := univ) (fun _ _ => Finset.mem_univ _)]
    rw [Finset.sum_congr rfl fun q _ => hclass q, Finset.sum_const, smul_eq_mul]
    rfl
  have hcQ : Fintype.card σ / m = Fintype.card Q := by
    rw [hcard, Nat.mul_div_cancel _ hm]
  -- the map to representatives
  let Φ : (σ → ℂ) →ₗ[ℂ] (Q → ℂ) := LinearMap.pi fun q => LinearMap.proj (Quotient.out q)
  have hinj : Function.Injective (Φ ∘ₗ W.subtype) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨v, hv⟩ h0
    have h0' : ∀ q : Q, v (Quotient.out q) = 0 := fun q => congrFun h0 q
    ext y
    obtain ⟨i, hi⟩ := (hrep y).exists_nat_pow_eq
    show v y = 0
    rw [← hi, eigen_apply_pow hπ hz (hmemV v hv), h0', mul_zero]
  rw [hcQ]
  unfold multBound
  split_ifs with hk0
  · -- k = 0: the image lies in the sum-zero subspace of `Q → ℂ`
    subst hk0
    set ZQ := LinearMap.ker (∑ q : Q, LinearMap.proj (R := ℂ) (φ := fun _ : Q => ℂ) q)
    have hrange : LinearMap.range (Φ ∘ₗ W.subtype) ≤ ZQ := by
      rintro _ ⟨⟨v, hv⟩, rfl⟩
      rw [LinearMap.mem_ker]
      have hconst : ∀ x, v x = v (Quotient.out (⟦x⟧ : Q)) := by
        intro x
        obtain ⟨i, hi⟩ := (hrep x).exists_nat_pow_eq
        conv_lhs => rw [← hi]
        rw [eigen_apply_pow hπ hz (hmemV v hv)]
        simp
      have hsum := hmemZ v hv
      rw [← Finset.sum_fiberwise (s := univ) (g := fun x => (⟦x⟧ : Q))] at hsum
      have hfib : ∀ q : Q, ∑ x ∈ univ with (⟦x⟧ : Q) = q, v x = m * v (Quotient.out q) := by
        intro q
        rw [Finset.sum_congr rfl fun x hx => by
          rw [hconst x, (Finset.mem_filter.mp hx).2]]
        rw [Finset.sum_const, hclass q, nsmul_eq_mul]
      simp_rw [hfib, ← Finset.mul_sum] at hsum
      have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      simpa [LinearMap.sum_apply, Φ] using (mul_eq_zero.mp hsum).resolve_left hm0
    have h1 := LinearMap.finrank_range_of_inj hinj
    have h2 := Submodule.finrank_mono hrange
    have h3 : Module.finrank ℂ ZQ ≤ Fintype.card Q - 1 := by
      rcases isEmpty_or_nonempty Q with hQ | ⟨⟨q0⟩⟩
      · have := Submodule.finrank_le ZQ
        simp [Module.finrank_fintype_fun_eq_card] at this ⊢
        omega
      · have hne : ZQ ≠ ⊤ := by
          intro htop
          have hmem : (Pi.single q0 (1 : ℂ) : Q → ℂ) ∈ ZQ := htop ▸ Submodule.mem_top
          rw [LinearMap.mem_ker] at hmem
          simp only [LinearMap.sum_apply, LinearMap.proj_apply] at hmem
          rw [Finset.sum_eq_single q0 (fun b _ hb => by simp [hb])
            (fun h => absurd (Finset.mem_univ q0) h), Pi.single_eq_same] at hmem
          exact one_ne_zero hmem
        have hlt := Submodule.finrank_lt hne
        rw [Module.finrank_fintype_fun_eq_card] at hlt
        omega
    omega
  · have := LinearMap.finrank_le_finrank_of_injective hinj
    simpa [Module.finrank_fintype_fun_eq_card] using this

/-- `P_{cw(g,h)} = T^{h_0} G_1 T^{h_1} ⋯ G_r T^{h_r}`. -/
noncomputable def chainT (T : Matrix σ σ ℂ) (M : DFA α σ) :
    (r : ℕ) → (Fin r → α) → (Fin (r + 1) → ℕ) → Matrix σ σ ℂ
  | 0, _, h => T ^ h 0
  | r + 1, g, h => T ^ h 0 * M.letterMatrix ℂ (g 0) * chainT T M r (Fin.tail g) (Fin.tail h)

omit [DecidableEq α] in
theorem wordMatrix_cw (a : α) (r : ℕ) (g : Fin r → α) (h : Fin (r + 1) → ℕ) :
    M.wordMatrix ℂ (cw a r g h) = chainT (M.letterMatrix ℂ a) M r g h := by
  have hrep : ∀ k, M.wordMatrix ℂ (List.replicate k a) = M.letterMatrix ℂ a ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [List.replicate_succ, DFA.wordMatrix_cons, ih, pow_succ']
  induction r with
  | zero => simp [cw, chainT, hrep]
  | succ r ih =>
    simp only [cw, chainT, DFA.wordMatrix_append, DFA.wordMatrix_cons, hrep, ih, mul_assoc]

/-- Splitting a sum over `ℕ^{n+1}`-tuples with entries in `s` at the first coordinate. -/
theorem sum_piFinset_succ {β : Type*} [AddCommMonoid β] (s : Finset ℕ) (n : ℕ)
    (F : (Fin (n + 1) → ℕ) → β) :
    ∑ k ∈ Fintype.piFinset (fun _ : Fin (n + 1) => s), F k =
      ∑ a ∈ s, ∑ k' ∈ Fintype.piFinset (fun _ : Fin n => s), F (Fin.cons a k') := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun k => (k 0, Fin.tail k)) (fun p => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Fintype.mem_piFinset, Finset.mem_product] at hk ⊢
    exact ⟨hk 0, fun i => hk _⟩
  · intro p hp
    simp only [Fintype.mem_piFinset, Finset.mem_product] at hp ⊢
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hp.1
    · simpa using hp.2 j
  · intro k _
    simp
  · intro p _
    simp
  · intro k _
    simp

omit [DecidableEq α] in
/-- Lemma 7.1(2) at every position: `chainT = Σ_α (∏ ζ^{α_i h_i}) chainE α`. -/
theorem chainT_eq_sum {m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m)
    {T : Matrix σ σ ℂ} (hT : T ^ m = 1) (r : ℕ) (g : Fin r → α) (h : Fin (r + 1) → ℕ) :
    chainT T M r g h = ∑ k ∈ Fintype.piFinset (fun _ : Fin (r + 1) => range m),
      (∏ i, ζ ^ (k i * h i)) • chainE m ζ T M r g k := by
  induction r with
  | zero =>
    rw [sum_piFinset_succ]
    simp only [chainT, chainE, pow_eq_sum_proj hζ hm hT (h 0)]
    apply Finset.sum_congr rfl
    intro a _
    simp
  | succ r ih =>
    rw [sum_piFinset_succ]
    simp only [chainT, chainE]
    rw [ih (Fin.tail g) (Fin.tail h), pow_eq_sum_proj hζ hm hT (h 0), Finset.sum_mul,
      Finset.sum_mul]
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

omit [DecidableEq α] in
/-- **Lemma 7.4**, expansion step (Lemma 7.1(2) at each position). The signed sum is `Σ_α c(α) u_f E_{α_0} G_1 ⋯ G_r E_{α_r}`. -/
theorem sum_kappa_eq_sum_coefS {a : α} {π : Equiv.Perm σ} (hπ : ∀ q, M.step q a = π q) {m : ℕ}
    (hm : 0 < m) (hcyc : ∀ x, Function.minimalPeriod π x = m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (c r : ℕ)
    (f : α) (g : Fin r → α) :
    ∑ h ∈ boxH r (m * c - 1 - r), (kappa m c (r + ∑ i, h i) : ℂ) •
        (uRow M ℂ f ᵥ* M.wordMatrix ℂ (cw a r g h)) =
      ∑ k ∈ Fintype.piFinset (fun _ : Fin (r + 1) => range m),
        coefS m c ζ r k • (uRow M ℂ f ᵥ* chainE m ζ (M.letterMatrix ℂ a) M r g k) := by
  have hT := letterMatrix_pow_eq_one hπ hcyc
  simp_rw [wordMatrix_cw, chainT_eq_sum hζ hm hT, Matrix.vecMul_sum, Matrix.vecMul_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  unfold coefS
  rw [Finset.sum_smul]

section ControlDeletion

/-! Helpers for Lemma 7.3 (S-a). The dependence step (largest index with a nonzero coefficient)
follows A. Borisov, `cerny-lean`, `Cerny/ClusterBalanced.lean`, `higherMult_controlDeletion`
(Apache-2.0); the segment calculus for `chainE` and the `genSpan` closure lemmas are new. -/

/-- `E_{k_i} G_{g_i} E_{k_{i+1}} ⋯ G_{g_{i+l−1}} E_{k_{i+l}}` for `ℕ`-indexed data. -/
noncomputable def segE (m : ℕ) (ζ : ℂ) (T : Matrix σ σ ℂ) (M : DFA α σ) (g : ℕ → α)
    (k : ℕ → ℕ) (i : ℕ) : ℕ → Matrix σ σ ℂ
  | 0 => proj m ζ T (k i)
  | l + 1 => segE m ζ T M g k i l * M.letterMatrix ℂ (g (i + l)) * proj m ζ T (k (i + l + 1))

variable {m : ℕ} {ζ : ℂ} {T : Matrix σ σ ℂ}

omit [DecidableEq α] in
theorem segE_succ_left (g : ℕ → α) (k : ℕ → ℕ) (i l : ℕ) :
    segE m ζ T M g k i (l + 1) =
      proj m ζ T (k i) * M.letterMatrix ℂ (g i) * segE m ζ T M g k (i + 1) l := by
  induction l with
  | zero => simp [segE]
  | succ l ih =>
    rw [segE, ih, segE]
    simp only [mul_assoc, show i + 1 + l = i + (l + 1) by omega]

omit [DecidableEq α] in
/-- `segE` only reads the data on its own range. -/
theorem segE_congr {g g' : ℕ → α} {k k' : ℕ → ℕ} (i i' l : ℕ)
    (hg : ∀ j < l, g (i + j) = g' (i' + j)) (hk : ∀ j ≤ l, k (i + j) = k' (i' + j)) :
    segE m ζ T M g k i l = segE m ζ T M g' k' i' l := by
  induction l with
  | zero => simpa [segE] using congrArg (proj m ζ T) (hk 0 le_rfl)
  | succ l ih =>
    rw [segE, segE, ih (fun j hj => hg j (by omega)) (fun j hj => hk j (by omega)),
      hg l (by omega), show i + l + 1 = i + (l + 1) by omega,
      show i' + l + 1 = i' + (l + 1) by omega, hk (l + 1) le_rfl]

omit [DecidableEq α] in
theorem segE_split (g : ℕ → α) (k : ℕ → ℕ) (i p l : ℕ) :
    segE m ζ T M g k i (p + 1 + l) =
      segE m ζ T M g k i p * (M.letterMatrix ℂ (g (i + p)) * segE m ζ T M g k (i + p + 1) l) := by
  induction l with
  | zero => simp [segE, mul_assoc]
  | succ l ih =>
    rw [show p + 1 + (l + 1) = (p + 1 + l) + 1 by omega, segE, ih, segE]
    simp only [mul_assoc, show i + (p + 1 + l) = i + p + 1 + l by omega]

/-- Extension of `Fin`-indexed data by a default value. -/
def extN {β : Type*} (d : β) {n : ℕ} (f : Fin n → β) (i : ℕ) : β :=
  if h : i < n then f ⟨i, h⟩ else d

omit [DecidableEq α] in
theorem chainE_eq_segE (a : α) : ∀ (r : ℕ) (g : Fin r → α) (k : Fin (r + 1) → ℕ),
    chainE m ζ T M r g k = segE m ζ T M (extN a g) (extN 0 k) 0 r
  | 0, g, k => by simp [chainE, segE, extN]
  | r + 1, g, k => by
    rw [chainE, chainE_eq_segE a r, segE_succ_left]
    have hE : extN 0 k 0 = k 0 := by simp [extN]
    have hG : extN a g 0 = g 0 := by simp [extN]
    rw [hE, hG]
    congr 1
    apply segE_congr 0 1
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

/-! Closure properties of `L_r = genSpan`. -/

theorem vecMul_letter_mem_genSpan (a b : α) {s : ℕ} {v : σ → ℂ} (hv : v ∈ genSpan M ℂ a s) :
    v ᵥ* M.letterMatrix ℂ b ∈ genSpan M ℂ a (s + 1) := by
  have hle : (genSpan M ℂ a s).map (Matrix.vecMulLinear (M.letterMatrix ℂ b)) ≤
      genSpan M ℂ a (s + 1) := by
    rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨f, w, hw, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    refine Submodule.subset_span ⟨f, w ++ [b], ?_, ?_⟩
    · rw [ctrlCount_append, ctrlCount_cons, ctrlCount_nil]
      split_ifs <;> omega
    · simp [DFA.wordMatrix_append, DFA.wordMatrix_cons, Matrix.vecMul_vecMul]
  exact hle ⟨v, hv, rfl⟩

theorem vecMul_pow_mem_genSpan (a : α) {s : ℕ} {v : σ → ℂ} (hv : v ∈ genSpan M ℂ a s) (j : ℕ) :
    v ᵥ* M.letterMatrix ℂ a ^ j ∈ genSpan M ℂ a s := by
  induction j with
  | zero => simpa using hv
  | succ j ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul]
    exact genSpan_map_le ℂ a s ⟨_, ih, rfl⟩

theorem vecMul_proj_mem_genSpan (a : α) {s : ℕ} {v : σ → ℂ} (hv : v ∈ genSpan M ℂ a s)
    (j : ℕ) : v ᵥ* proj m ζ (M.letterMatrix ℂ a) j ∈ genSpan M ℂ a s := by
  unfold proj
  rw [Matrix.vecMul_smul, Matrix.vecMul_sum]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => ?_)
  rw [Matrix.vecMul_smul]
  exact Submodule.smul_mem _ _ (vecMul_pow_mem_genSpan a hv i)

theorem uRow_mem_genSpan (a f : α) : uRow M ℂ f ∈ genSpan M ℂ a 0 :=
  Submodule.subset_span ⟨f, [], by simp [ctrlCount_nil], by simp⟩

/-- Prefix rows: `u_f E_{k_0} G_1 ⋯ G_p E_{k_p} ∈ L_p`. -/
theorem prefix_mem_genSpan (a f : α) (g : ℕ → α) (k : ℕ → ℕ) (p : ℕ) :
    uRow M ℂ f ᵥ* segE m ζ (M.letterMatrix ℂ a) M g k 0 p ∈ genSpan M ℂ a p := by
  induction p with
  | zero => exact vecMul_proj_mem_genSpan a (uRow_mem_genSpan a f) _
  | succ p ih =>
    rw [segE, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
    exact vecMul_proj_mem_genSpan a (vecMul_letter_mem_genSpan a _ ih) _

/-- A suffix `G_{g_i} E ⋯` of `l + 1` controls raises the level by `l + 1`. -/
theorem suffix_mem_genSpan (a : α) (g : ℕ → α) (k : ℕ → ℕ) (i : ℕ) {s : ℕ} {v : σ → ℂ}
    (hv : v ∈ genSpan M ℂ a s) (l : ℕ) :
    v ᵥ* (M.letterMatrix ℂ (g i) * segE m ζ (M.letterMatrix ℂ a) M g k (i + 1) l) ∈
      genSpan M ℂ a (s + l + 1) := by
  induction l with
  | zero =>
    rw [segE, ← Matrix.vecMul_vecMul]
    exact vecMul_proj_mem_genSpan a (vecMul_letter_mem_genSpan a _ hv) _
  | succ l ih =>
    rw [segE, ← mul_assoc, ← mul_assoc, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
    exact vecMul_proj_mem_genSpan a (vecMul_letter_mem_genSpan a _ ih) _

omit [DecidableEq α] in
theorem segE_eq_mul_proj (g : ℕ → α) (k : ℕ → ℕ) (i l : ℕ) :
    ∃ A : Matrix σ σ ℂ, segE m ζ T M g k i l = A * proj m ζ T (k (i + l)) := by
  cases l with
  | zero => exact ⟨1, by simp [segE]⟩
  | succ l => exact ⟨segE m ζ T M g k i l * M.letterMatrix ℂ (g (i + l)), by rw [segE]; rfl⟩

/-- **Lemma 7.3** (control deletion). The prefix rows through `E_j` lie in `V_j ∩ Z`; more than
`d_j` of them are dependent; writing the last one with a nonzero coefficient through the earlier
ones removes at least one control. -/
theorem sa_chainE_mem_genSpan_of_mult {a : α} {π : Equiv.Perm σ} (hπ : ∀ q, M.step q a = π q)
    (hm : 0 < m) (hcyc : ∀ x, Function.minimalPeriod π x = m) (hζ : IsPrimitiveRoot ζ m)
    {r : ℕ} (hr : 1 ≤ r) (f : α) (g : Fin r → α) (k : Fin (r + 1) → ℕ) (hk : ∀ i, k i < m)
    {j : ℕ} (hj : multBound (Fintype.card σ / m) j < (univ.filter fun i => k i = j).card) :
    uRow M ℂ f ᵥ* chainE m ζ (M.letterMatrix ℂ a) M r g k ∈ genSpan M ℂ a (r - 1) := by
  classical
  have hT : M.letterMatrix ℂ a ^ m = 1 := letterMatrix_pow_eq_one hπ hcyc
  rw [chainE_eq_segE a r g k]
  set T' := M.letterMatrix ℂ a with hT'
  set gN := extN a g with hgN
  set kN := extN 0 k with hkN
  let x : ℕ → σ → ℂ := fun p => uRow M ℂ f ᵥ* segE m ζ T' M gN kN 0 p
  have hjm : j < m := by
    by_contra hjm
    have hempty : (univ.filter fun i => k i = j) = ∅ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h
      have := hk i
      omega
    rw [hempty, card_empty] at hj
    omega
  let V : Submodule ℂ (σ → ℂ) :=
    LinearMap.ker (Matrix.vecMulLinear T' - ζ ^ j • LinearMap.id) ⊓
      LinearMap.ker (∑ q : σ, LinearMap.proj (R := ℂ) q)
  have hfin : Module.finrank ℂ V ≤ multBound (Fintype.card σ / m) j :=
    finrank_eigen_inf_le hπ hm hcyc hζ hjm
  set S := univ.filter fun i : Fin (r + 1) => k i = j with hS
  have hxV : ∀ p ∈ S, x p.val ∈ V := by
    intro p hp
    have hkp : kN p.val = j := by
      simp only [hkN, extN, dite_eq_left p.isLt, Fin.eta]
      exact (mem_filter.mp hp).2
    refine ⟨?_, genSpan_le_ker ℂ a p.val (prefix_mem_genSpan a f gN kN p.val)⟩
    obtain ⟨A, hA⟩ := segE_eq_mul_proj (m := m) (ζ := ζ) (T := T') (M := M) gN kN 0 p.val
    rw [zero_add, hkp] at hA
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply,
      Matrix.vecMulLinear_apply, sub_eq_zero]
    simp only [x, hA, Matrix.vecMul_vecMul, mul_assoc, proj_mul hζ hm hT j, Matrix.mul_smul,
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
  -- every other index in the relation is strictly before `q`
  have hlt : ∀ p ∈ Pnz.erase q, p.val.val < q.val.val := by
    intro p hp
    refine lt_of_le_of_ne (hqmax p (Finset.mem_of_mem_erase hp)) fun h => ?_
    exact Finset.ne_of_mem_erase hp (Subtype.ext (Fin.ext h))
  have hqr : q.val.val ≤ r := Nat.lt_succ_iff.mp q.val.isLt
  rcases Nat.lt_or_ge q.val.val r with hq | hq
  · -- split the chain after position `q`
    obtain ⟨l, hl⟩ : ∃ l, q.val.val + 1 + l = r := ⟨r - q.val.val - 1, by omega⟩
    have hterm : uRow M ℂ f ᵥ* segE m ζ T' M gN kN 0 r =
        x q.val.val ᵥ* (M.letterMatrix ℂ (gN q.val.val) *
          segE m ζ T' M gN kN (q.val.val + 1) l) := by
      have h := segE_split (m := m) (ζ := ζ) (T := T') (M := M) gN kN 0 q.val.val l
      simp only [zero_add] at h
      rw [hl] at h
      rw [h, ← Matrix.vecMul_vecMul]
    rw [hterm, hxq, ← Matrix.vecMulLinear_apply, map_sum]
    refine Submodule.sum_mem _ fun p hp => ?_
    rw [map_smul, Matrix.vecMulLinear_apply]
    refine Submodule.smul_mem _ _ ?_
    have hmem := suffix_mem_genSpan (m := m) (ζ := ζ) a gN kN q.val.val
      (prefix_mem_genSpan (M := M) (m := m) (ζ := ζ) a f gN kN p.val.val) l
    exact genSpan_mono ℂ a (by have := hlt p hp; omega) hmem
  · -- `q` is the last position
    have hqr' : q.val.val = r := le_antisymm hqr hq
    rw [show uRow M ℂ f ᵥ* segE m ζ T' M gN kN 0 r = x q.val.val by simp only [x, hqr'], hxq]
    refine Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ ?_
    exact genSpan_mono ℂ a (by have := hlt p hp; omega)
      (prefix_mem_genSpan (M := M) (m := m) (ζ := ζ) a f gN kN p.val.val)

end ControlDeletion

/-- **Lemma 7.3** (control deletion; Borisov Lemma 2.4, re-derived). A term in which some index `k`
occurs more than `d_k` times lies in `L_{r−1}`. -/
theorem chainE_mem_genSpan_of_mult {a : α} {π : Equiv.Perm σ} (hπ : ∀ q, M.step q a = π q)
    {m : ℕ} (hm : 0 < m) (hcyc : ∀ x, Function.minimalPeriod π x = m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) {r : ℕ} (hr : 1 ≤ r) (f : α) (g : Fin r → α)
    (k : Fin (r + 1) → ℕ) (hk : ∀ i, k i < m) {j : ℕ}
    (hj : multBound (Fintype.card σ / m) j < (univ.filter fun i => k i = j).card) :
    uRow M ℂ f ᵥ* chainE m ζ (M.letterMatrix ℂ a) M r g k ∈ genSpan M ℂ a (r - 1) := by
  exact sa_chainE_mem_genSpan_of_mult hπ hm hcyc hζ hr f g k hk hj

section SignedVanishing

/-! Helpers for Lemma 7.4 (S-b). The truncated-generating-polynomial identity
(`coeff_prod_one_sub_mul_sbHPoly` and its supporting definitions) is ported from A. Borisov,
`cerny-lean`, `Cerny/ClusterBalanced.lean` (Apache-2.0); the rest is new. -/

open Polynomial

/-- Coefficients up to `D` of a product depend only on coefficients up to `D`.
Ported from A. Borisov, `cerny-lean`, `Cerny/ClusterBalanced.lean` (`coeff_mul_congr_of_le`),
Apache-2.0. -/
theorem sb_coeff_mul_congr_of_le {D : ℕ} {p₁ p₂ q₁ q₂ : ℂ[X]}
    (hp : ∀ i ≤ D, p₁.coeff i = p₂.coeff i) (hq : ∀ i ≤ D, q₁.coeff i = q₂.coeff i) :
    ∀ j ≤ D, (p₁ * q₁).coeff j = (p₂ * q₂).coeff j := by
  intro j hj
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hsum : x.1 + x.2 = j := Finset.mem_antidiagonal.mp hx
  rw [hp x.1 (by omega), hq x.2 (by omega)]

/-- `m`-tuples of naturals with sum `s`. Ported from A. Borisov, `cerny-lean`,
`Cerny/ClusterBalanced.lean` (`tuplesWithSum`), Apache-2.0. -/
def sbTuples (m s : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset (fun _ : Fin m => Finset.range (s + 1))).filter (fun hs => ∑ i, hs i = s)

theorem mem_sbTuples (m s : ℕ) (hs : Fin m → ℕ) : hs ∈ sbTuples m s ↔ ∑ i, hs i = s := by
  simp only [sbTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum i
  have hle : hs i ≤ ∑ j, hs j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (hs j)) (Finset.mem_univ i)
  omega

/-- The complete homogeneous symmetric polynomial `h_s(xs)`. Ported from Borisov (`hSum`). -/
noncomputable def sbH (m s : ℕ) (xs : Fin m → ℂ) : ℂ :=
  ∑ hs ∈ sbTuples m s, ∏ i : Fin m, (xs i) ^ (hs i)

theorem sbH_zero (s : ℕ) (xs : Fin 0 → ℂ) : sbH 0 s xs = if s = 0 then 1 else 0 := by
  unfold sbH
  by_cases hs : s = 0
  · subst hs
    have hmem : (Fin.elim0 : Fin 0 → ℕ) ∈ sbTuples 0 0 := by
      rw [mem_sbTuples]; simp
    rw [Finset.sum_eq_single Fin.elim0]
    · simp
    · intro f _ hne
      exact absurd (Subsingleton.elim f Fin.elim0) hne
    · intro h; exact absurd hmem h
  · simp only [hs, ↓reduceIte]
    refine Finset.sum_eq_zero fun f hf => ?_
    rw [mem_sbTuples] at hf
    simp at hf
    exact absurd hf.symm hs

theorem sbH_succ (m s : ℕ) (xs : Fin (m + 1) → ℂ) :
    sbH (m + 1) s xs =
      ∑ a ∈ Finset.range (s + 1), (xs 0) ^ a * sbH m (s - a) (fun i => xs i.succ) := by
  unfold sbH
  have hmaps : ∀ hs ∈ sbTuples (m + 1) s, hs 0 ∈ Finset.range (s + 1) := by
    intro hs hhs
    rw [Finset.mem_range]
    have hsum : ∑ i, hs i = s := (mem_sbTuples (m + 1) s hs).mp hhs
    have hle : hs 0 ≤ ∑ i, hs i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (hs i)) (Finset.mem_univ (0 : Fin (m + 1)))
    omega
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun hs : Fin (m + 1) → ℕ => hs 0)
    (t := Finset.range (s + 1)) hmaps]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha_le : a ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [Finset.mul_sum]
  refine Finset.sum_nbij (fun hs => fun i : Fin m => hs i.succ) ?_ ?_ ?_ ?_
  · intro hs hhs
    simp only [Finset.mem_filter, mem_sbTuples] at hhs ⊢
    rw [Fin.sum_univ_succ, hhs.2] at hhs
    omega
  · intro hs₁ h₁ hs₂ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    funext i
    refine Fin.cases ?_ ?_ i
    · exact h₁.2.trans h₂.2.symm
    · intro j; exact congrFun heq j
  · intro t ht
    simp only [Finset.mem_coe, mem_sbTuples] at ht
    refine ⟨Fin.cons a t, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, mem_sbTuples]
      refine ⟨?_, by simp⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      omega
    · funext j; simp
  · intro hs hhs
    have h0 : hs 0 = a := (Finset.mem_filter.mp hhs).2
    rw [Fin.prod_univ_succ, h0]

/-- `H_D(X) = Σ_{s ≤ D} h_s(xs) X^s`. Ported from Borisov (`HPoly`). -/
noncomputable def sbHPoly (m D : ℕ) (xs : Fin m → ℂ) : ℂ[X] :=
  ∑ s ∈ Finset.range (D + 1), C (sbH m s xs) * X ^ s

theorem coeff_sbHPoly (m D : ℕ) (xs : Fin m → ℂ) (s : ℕ) :
    (sbHPoly m D xs).coeff s = if s ≤ D then sbH m s xs else 0 := by
  rw [sbHPoly, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hs : s ≤ D
  · simp only [hs, ↓reduceIte]
    rw [Finset.sum_eq_single s]
    · simp
    · intro i _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · simp only [hs, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_lt := Finset.mem_range.mp hi
    have hne : s ≠ i := by omega
    simp [hne]

/-- `(∏ i, (1 − xs i · X)) · H_D ≡ 1 (mod X^{D+1})`. Ported from Borisov
(`coeff_prod_one_sub_mul_HPoly`). -/
theorem coeff_prod_one_sub_mul_sbHPoly (m D : ℕ) (xs : Fin m → ℂ) :
    ∀ j ≤ D, ((∏ i : Fin m, (1 - C (xs i) * X)) * sbHPoly m D xs).coeff j =
      if j = 0 then 1 else 0 := by
  induction m with
  | zero =>
    intro j hj
    rw [Fin.prod_univ_zero, one_mul, coeff_sbHPoly]
    simp only [hj, ↓reduceIte, sbH_zero]
  | succ m ih =>
    let G : ℂ[X] := ∑ a ∈ Finset.range (D + 1), C ((xs 0) ^ a) * X ^ a
    have hG_coeff : ∀ a ≤ D, G.coeff a = (xs 0) ^ a := by
      intro a ha
      rw [show G = ∑ i ∈ Finset.range (D + 1), C ((xs 0) ^ i) * X ^ i from rfl,
        finsetSum_coeff]
      simp_rw [coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single a]
      · simp
      · intro i _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    have hH_split : ∀ s ≤ D,
        (sbHPoly (m + 1) D xs).coeff s = (G * sbHPoly m D (fun i => xs i.succ)).coeff s := by
      intro s hs
      rw [coeff_sbHPoly]
      simp only [hs, ↓reduceIte]
      rw [sbH_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => G.coeff a * (sbHPoly m D (fun i => xs i.succ)).coeff b)]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha_le : a ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hsa_le : s - a ≤ D := by omega
      rw [hG_coeff a (ha_le.trans hs), coeff_sbHPoly]
      simp only [hsa_le, ↓reduceIte]
    have h1G : ∀ j ≤ D, ((1 - C (xs 0) * X) * G).coeff j = (1 : ℂ[X]).coeff j := by
      intro j hj
      have hgeom : (1 - C (xs 0) * X) * G = 1 - C ((xs 0) ^ (D + 1)) * X ^ (D + 1) := by
        have hG_pow : G = ∑ a ∈ Finset.range (D + 1), (C (xs 0) * X) ^ a := by
          refine Finset.sum_congr rfl fun a _ => by rw [mul_pow, map_pow]
        rw [hG_pow]
        have h := mul_geom_sum (C (xs 0) * X) (D + 1)
        have hneg : (1 - C (xs 0) * X) * ∑ a ∈ Finset.range (D + 1), (C (xs 0) * X) ^ a =
            1 - (C (xs 0) * X) ^ (D + 1) := by
          calc
            (1 - C (xs 0) * X) * ∑ a ∈ Finset.range (D + 1), (C (xs 0) * X) ^ a
                = - ((C (xs 0) * X - 1) * ∑ a ∈ Finset.range (D + 1), (C (xs 0) * X) ^ a) := by
                  ring
            _ = - ((C (xs 0) * X) ^ (D + 1) - 1) := by rw [h]
            _ = 1 - (C (xs 0) * X) ^ (D + 1) := by ring
        rw [hneg, mul_pow, map_pow]
      rw [hgeom, coeff_sub, coeff_C_mul_X_pow]
      have hne : j ≠ D + 1 := by omega
      simp [hne]
    intro j hj
    rw [Fin.prod_univ_succ]
    have hstep1 :
        (((1 - C (xs 0) * X) * ∏ i : Fin m, (1 - C (xs i.succ) * X)) *
          sbHPoly (m + 1) D xs).coeff j =
        (((1 - C (xs 0) * X) * ∏ i : Fin m, (1 - C (xs i.succ) * X)) *
          (G * sbHPoly m D (fun i => xs i.succ))).coeff j :=
      sb_coeff_mul_congr_of_le (fun _ _ => rfl) hH_split j hj
    rw [hstep1]
    have hrearr :
        ((1 - C (xs 0) * X) * ∏ i : Fin m, (1 - C (xs i.succ) * X)) *
          (G * sbHPoly m D (fun i => xs i.succ)) =
        ((1 - C (xs 0) * X) * G) *
          ((∏ i : Fin m, (1 - C (xs i.succ) * X)) * sbHPoly m D (fun i => xs i.succ)) := by
      ring
    rw [hrearr]
    have hih1 : ∀ i ≤ D,
        ((∏ k : Fin m, (1 - C (xs k.succ) * X)) * sbHPoly m D (fun k => xs k.succ)).coeff i =
          (1 : ℂ[X]).coeff i := by
      intro i hi
      rw [ih (fun k => xs k.succ) i hi, coeff_one]
    rw [sb_coeff_mul_congr_of_le h1G hih1 j hj, one_mul, coeff_one]

/-- `X^m − 1 = ∏_{i<m} (X − ζ^i)`. -/
theorem sb_X_pow_sub_one_eq_prod {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    (X ^ m - C 1 : ℂ[X]) = ∏ i ∈ range m, (X - C (ζ ^ i)) := by
  have hmon : (X ^ m - C (1 : ℂ)).Monic := monic_X_pow_sub_C 1 hm.ne'
  have hroots : (X ^ m - C (1 : ℂ)).roots = (Multiset.range m).map (fun i => ζ ^ i * 1) :=
    hζ.nthRoots_eq (one_pow m)
  have hcard : Multiset.card (X ^ m - C (1 : ℂ)).roots = (X ^ m - C (1 : ℂ)).natDegree := by
    rw [hroots, natDegree_X_pow_sub_C]
    simp
  have h := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon hcard
  rw [hroots, Multiset.map_map] at h
  rw [← h, Finset.prod_eq_multiset_prod, Finset.range_val]
  simp

/-- `1 − X^m = ∏_{i<m} (1 − ζ^i X)`. -/
theorem sb_one_sub_X_pow_eq_prod {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    (1 - X ^ m : ℂ[X]) = ∏ i ∈ range m, (1 - C (ζ ^ i) * X) := by
  apply Polynomial.funext
  intro y
  simp only [eval_sub, eval_one, eval_pow, eval_X, eval_prod, eval_mul, eval_C]
  by_cases hy : y = 0
  · subst hy
    simp [zero_pow hm.ne']
  · have h := congrArg (eval y⁻¹) (sb_X_pow_sub_one_eq_prod hm hζ)
    simp only [eval_sub, eval_pow, eval_X, eval_C, eval_prod] at h
    have hfac : ∏ i ∈ range m, (1 - ζ ^ i * y) = ∏ i ∈ range m, (y * (y⁻¹ - ζ ^ i)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_sub, mul_inv_cancel₀ hy]
      ring
    rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, card_range, ← h, mul_sub, ← mul_pow,
      mul_inv_cancel₀ hy, one_pow, mul_one]

theorem sb_one_sub_X_ne_zero : (1 - X : ℂ[X]) ≠ 0 := by
  intro h
  have := congrArg (fun p : ℂ[X] => p.coeff 1) h
  simp [Polynomial.coeff_one] at this

/-- `Θ = ∏_{j<m} (1 − ζ^j X)^{d_j} = (1 + X + ⋯ + X^{m−1}) (1 − X^m)^{c−1}`. -/
theorem sb_theta_eq {m c : ℕ} (hm : 0 < m) (hc : 0 < c) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    ∏ j ∈ range m, (1 - C (ζ ^ j) * X) ^ multBound c j =
      (∑ s ∈ range m, (X : ℂ[X]) ^ s) * (1 - X ^ m) ^ (c - 1) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have hB0 := sb_one_sub_X_pow_eq_prod hm hζ
  rw [Finset.prod_range_succ'] at hB0 ⊢
  simp only [multBound, Nat.add_one_ne_zero, ↓reduceIte, pow_zero, map_one, one_mul,
    Nat.add_sub_cancel] at hB0 ⊢
  have hgeom : (1 - X ^ (m' + 1) : ℂ[X]) = (∑ s ∈ range (m' + 1), X ^ s) * (1 - X) :=
    (geom_sum_mul_neg X (m' + 1)).symm
  have hG : ∏ i ∈ range m', (1 - C (ζ ^ (i + 1)) * X) = ∑ s ∈ range (m' + 1), (X : ℂ[X]) ^ s :=
    mul_right_cancel₀ sb_one_sub_X_ne_zero (hB0.symm.trans hgeom)
  rw [Finset.prod_pow, hG, hgeom, mul_pow, pow_succ', mul_assoc]

theorem sb_natDegree_geom (m : ℕ) : (∑ s ∈ range m, (X : ℂ[X]) ^ s).natDegree ≤ m - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun s hs =>
    (natDegree_X_pow_le s).trans (by have := Finset.mem_range.mp hs; omega)

theorem sb_natDegree_X_pow_sub_one (m : ℕ) : ((X : ℂ[X]) ^ m - 1).natDegree ≤ m :=
  (natDegree_sub_le _ _).trans (by simp)

theorem sb_reflect_geom (m : ℕ) :
    reflect (m - 1) (∑ s ∈ range m, (X : ℂ[X]) ^ s) = ∑ s ∈ range m, (X : ℂ[X]) ^ s := by
  ext i
  rw [coeff_reflect]
  simp only [finsetSum_coeff, coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  by_cases hi : i ≤ m - 1
  · rw [revAt_le hi]
    by_cases hm : m = 0
    · subst hm; simp
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  · have : revAt (m - 1) i = i := revAt_eq_self_of_lt (by omega)
    rw [this]

theorem sb_reflect_pow (m k : ℕ) :
    reflect (m * k) (((X : ℂ[X]) ^ m - 1) ^ k) = (1 - X ^ m) ^ k := by
  induction k with
  | zero => simp [reflect_one]
  | succ k ih =>
    have hdeg : (((X : ℂ[X]) ^ m - 1) ^ k).natDegree ≤ m * k :=
      (natDegree_pow_le_of_le k (sb_natDegree_X_pow_sub_one m)).trans (by rw [mul_comm])
    rw [pow_succ, mul_add, mul_one, reflect_mul _ _ hdeg (sb_natDegree_X_pow_sub_one m), ih,
      reflect_sub, reflect_monomial, reflect_one, revAt_le le_rfl, Nat.sub_self, pow_zero, pow_succ]

/-- The coefficients of `Θ` are the `κ` read backwards. -/
theorem sb_coeff_theta {m c : ℕ} (hm : 0 < m) (hc : 0 < c) {j : ℕ} (hj : j ≤ m * c - 1) :
    ((∑ s ∈ range m, (X : ℂ[X]) ^ s) * (1 - X ^ m) ^ (c - 1)).coeff j =
      (kappa m c (m * c - 1 - j) : ℂ) := by
  set P : ℂ[X] := (∑ s ∈ range m, X ^ s) * (X ^ m - 1) ^ (c - 1) with hP
  have hmap : ((∑ s ∈ range m, (X : ℤ[X]) ^ s) * (X ^ m - 1) ^ (c - 1)).map
      (Int.castRingHom ℂ) = P := by
    simp [P, Polynomial.map_sum]
  have hκ : ∀ k, (kappa m c k : ℂ) = P.coeff k := by
    intro k
    rw [← hmap, Polynomial.coeff_map]
    simp [kappa]
  have hN : m * c - 1 = (m - 1) + m * (c - 1) := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring_nf
    omega
  have hrefl : reflect (m * c - 1) P = (∑ s ∈ range m, (X : ℂ[X]) ^ s) * (1 - X ^ m) ^ (c - 1) := by
    rw [hN, hP, reflect_mul _ _ (sb_natDegree_geom m)
      ((natDegree_pow_le_of_le _ (sb_natDegree_X_pow_sub_one m)).trans (by rw [mul_comm])),
      sb_reflect_geom, sb_reflect_pow]
  rw [← hrefl, coeff_reflect, revAt_le hj, hκ]

/-- `coefS` grouped by `|h| = s`. -/
theorem sb_coefS_eq (m c : ℕ) (ζ : ℂ) (r : ℕ) (k : Fin (r + 1) → ℕ) :
    coefS m c ζ r k = ∑ s ∈ range (m * c - 1 - r + 1),
      (kappa m c (r + s) : ℂ) * sbH (r + 1) s (fun i => ζ ^ k i) := by
  unfold coefS
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun h : Fin (r + 1) → ℕ => ∑ i, h i)
    (t := range (m * c - 1 - r + 1)) (fun h hh => by
      simp only [boxH, Finset.mem_filter] at hh
      exact Finset.mem_range.mpr (by omega))]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsD : s ≤ m * c - 1 - r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  unfold sbH
  rw [Finset.mul_sum]
  have hset : (boxH r (m * c - 1 - r)).filter (fun h => ∑ i, h i = s) = sbTuples (r + 1) s := by
    ext h
    simp only [boxH, sbTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, _⟩, hsum⟩
      refine ⟨fun i => ?_, hsum⟩
      have := Finset.single_le_sum (fun j _ => Nat.zero_le (h j)) (Finset.mem_univ i)
      omega
    · rintro ⟨_, hsum⟩
      refine ⟨⟨fun i => ?_, by omega⟩, hsum⟩
      have := Finset.single_le_sum (fun j _ => Nat.zero_le (h j)) (Finset.mem_univ i)
      omega
  rw [hset]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [(mem_sbTuples _ _ _).mp hh]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [pow_mul]

/-- **Lemma 7.4, vanishing step (S-b).** If every index `j` occurs at most `d_j` times in `α`,
then `c(α) = [x^D] (Θ · H_D) = [x^D] R = 0`, where `Θ = ∏_j (1 − ζ^j x)^{d_j}
= (1 + ⋯ + x^{m−1})(1 − x^m)^{c−1}` (coefficients `κ` reversed), `Θ = ∏_i (1 − ζ^{α_i} x) · R`
with `deg R < D`, and `∏_i (1 − ζ^{α_i} x) · H_D ≡ 1 (mod x^{D+1})`. -/
theorem sb_coefS_eq_zero {m c : ℕ} (hm : 0 < m) (hc : 0 < c) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    {r : ℕ} (hr : r + 2 ≤ m * c) (k : Fin (r + 1) → ℕ) (hk : ∀ i, k i < m)
    (hmult : ∀ j, (univ.filter fun i => k i = j).card ≤ multBound c j) :
    coefS m c ζ r k = 0 := by
  have hprod : ∏ i, (1 - C (ζ ^ k i) * X) =
      ∏ j ∈ range m, (1 - C (ζ ^ j) * X) ^ (univ.filter fun i => k i = j).card := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := k) (t := range m)
      (fun i _ => Finset.mem_range.mpr (hk i))]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2], Finset.prod_const]
  set R : ℂ[X] := ∏ j ∈ range m,
    (1 - C (ζ ^ j) * X) ^ (multBound c j - (univ.filter fun i => k i = j).card) with hR
  have hsplit : (∑ s ∈ range m, (X : ℂ[X]) ^ s) * (1 - X ^ m) ^ (c - 1) =
      (∏ i, (1 - C (ζ ^ k i) * X)) * R := by
    rw [← sb_theta_eq hm hc hζ, hprod, hR, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← pow_add, Nat.add_sub_cancel' (hmult j)]
  have hsum_d : ∑ j ∈ range m, multBound c j = m * c - 1 := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simp only [multBound, Nat.add_one_ne_zero, ↓reduceIte, Finset.sum_const, card_range,
      smul_eq_mul]
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring_nf
    omega
  have hsum_cnt : ∑ j ∈ range m, (univ.filter fun i => k i = j).card = r + 1 := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin (r + 1))))
      (t := range m) (f := k) (fun i _ => Finset.mem_range.mpr (hk i))
    simpa using h.symm
  have hRdeg : R.natDegree < m * c - 1 - r := by
    have hle : R.natDegree ≤ ∑ j ∈ range m, (multBound c j - (univ.filter fun i => k i = j).card) := by
      refine (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      refine (natDegree_pow_le).trans ?_
      have h1 : (1 - C (ζ ^ j) * X : ℂ[X]).natDegree ≤ 1 := by
        refine (natDegree_sub_le _ _).trans ?_
        simp only [natDegree_one, zero_le, max_le_iff, true_and]
        exact (natDegree_C_mul_le _ _).trans natDegree_X_le
      calc _ ≤ (multBound c j - (univ.filter fun i => k i = j).card) * 1 :=
            Nat.mul_le_mul_left _ h1
        _ = _ := mul_one _
    have hadd : ∑ j ∈ range m, (multBound c j - (univ.filter fun i => k i = j).card) +
        ∑ j ∈ range m, (univ.filter fun i => k i = j).card = ∑ j ∈ range m, multBound c j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hmult j)
    omega
  set D := m * c - 1 - r with hD
  have hcoef : coefS m c ζ r k =
      (((∑ s ∈ range m, (X : ℂ[X]) ^ s) * (1 - X ^ m) ^ (c - 1)) *
        sbHPoly (r + 1) D (fun i => ζ ^ k i)).coeff D := by
    rw [sb_coefS_eq, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr (by rw [hD]) fun s hs => ?_
    have hs' := Finset.mem_range.mp hs
    have e3 : m * c - 1 - (D - s) = r + s := by omega
    simp only [Prod.swap_prod_mk]
    rw [sb_coeff_theta hm hc (by omega), e3, coeff_sbHPoly, ite_eq_left (by omega)]
  rw [hcoef, hsplit, show ∀ A B H : ℂ[X], A * B * H = B * (A * H) from fun A B H => by ring]
  have hone : ∀ i ≤ D, ((∏ i, (1 - C (ζ ^ k i) * X)) *
      sbHPoly (r + 1) D (fun i => ζ ^ k i)).coeff i = (1 : ℂ[X]).coeff i := by
    intro i hi
    rw [coeff_prod_one_sub_mul_sbHPoly (r + 1) D _ i hi, coeff_one]
  rw [sb_coeff_mul_congr_of_le (p₁ := R) (p₂ := R) (fun _ _ => rfl) hone D le_rfl, mul_one]
  exact coeff_eq_zero_of_natDegree_lt hRdeg

end SignedVanishing

/-- **Lemma 7.4**, vanishing step (Borisov Lemma 2.5, re-derived). If every index `j` occurs at most `d_j`
times in `α`, the coefficient `c(α)` is zero. -/
theorem coefS_eq_zero {m c : ℕ} (hm : 0 < m) (hc : 0 < c) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    {r : ℕ} (hr : r + 2 ≤ m * c) (k : Fin (r + 1) → ℕ) (hk : ∀ i, k i < m)
    (hmult : ∀ j, (univ.filter fun i => k i = j).card ≤ multBound c j) :
    coefS m c ζ r k = 0 := by
  exact sb_coefS_eq_zero hm hc hζ hr k hk hmult

/-- **Lemma 7.4 (Lemma S)**, vector form. For `1 ≤ r ≤ n − 2`,
`Σ_{|h| ≤ n−1−r} κ_{r+|h|} u_f P_{cw(g,h)} ∈ L_{r−1}`. -/
theorem lemmaS {a : α} {π : Equiv.Perm σ} (hπ : ∀ q, M.step q a = π q) {m : ℕ} (hm : 0 < m)
    (hcyc : ∀ x, Function.minimalPeriod π x = m) {r : ℕ} (hr1 : 1 ≤ r)
    (hr2 : r + 2 ≤ Fintype.card σ) (f : α) (g : Fin r → α) :
    ∑ h ∈ boxH r (Fintype.card σ - 1 - r),
        (kappa m (Fintype.card σ / m) (r + ∑ i, h i) : ℂ) •
          (uRow M ℂ f ᵥ* M.wordMatrix ℂ (cw a r g h)) ∈ genSpan M ℂ a (r - 1) := by
  have hζ := Complex.isPrimitiveRoot_exp m hm.ne'
  set ζ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hn := card_eq_mul_div hm hcyc
  set c := Fintype.card σ / m
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0, mul_zero] at hn; omega
    · exact h0
  rw [hn, sum_kappa_eq_sum_coefS hπ hm hcyc hζ c r f g]
  refine Submodule.sum_mem _ fun k hk => ?_
  have hk' : ∀ i, k i < m := by simpa [Fintype.mem_piFinset] using hk
  by_cases hmult : ∃ j, multBound c j < (univ.filter fun i => k i = j).card
  · obtain ⟨j, hj⟩ := hmult
    exact Submodule.smul_mem _ _ (chainE_mem_genSpan_of_mult hπ hm hcyc hζ hr1 f g k hk' hj)
  · push Not at hmult
    rw [coefS_eq_zero hm hc hζ (by omega) k hk' hmult, zero_smul]
    exact Submodule.zero_mem _

/-- **Lemma 7.4 (Lemma S)**, paired with `[S]`. If `L_{r−1} ⊥ [S]`, then
`Σ_{|h| ≤ n−1−r} κ_{r+|h|} (μ(f · cw(g,h)) − μ(cw(g,h))) = 0`. -/
theorem lemmaS_paired {a : α} {π : Equiv.Perm σ} (hπ : ∀ q, M.step q a = π q) {m : ℕ}
    (hm : 0 < m) (hcyc : ∀ x, Function.minimalPeriod π x = m) {S : Set σ} {r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r + 2 ≤ Fintype.card σ) (horth : Orth M a S (r - 1)) (f : α)
    (g : Fin r → α) :
    ∑ h ∈ boxH r (Fintype.card σ - 1 - r), kappa m (Fintype.card σ / m) (r + ∑ i, h i) *
      ((mu M S (f :: cw a r g h) : ℤ) - mu M S (cw a r g h)) = 0 := by
  have hmem := lemmaS hπ hm hcyc hr1 hr2 f g
  have h0 := (orth_iff_genSpan ℂ a S (r - 1)).mp horth _ hmem
  rw [sum_dotProduct] at h0
  simp only [smul_dotProduct, uRow_wordMatrix_dotProduct, smul_eq_mul] at h0
  exact_mod_cast h0

end Cerny.Circulant
