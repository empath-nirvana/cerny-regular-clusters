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

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.PowerSeries.WellKnown

@[expose] public section

/-!
# Regular clusters: the linear-algebra lemmas

Source: the paper *Regular clusters and the Černý bound: a proof by returns, free slots and adjugates*,
§6.

* **Lemma 6.2, a product of resolvents** (`resolvent_product`, `resolvent_product_series`):
  `[t^N] p(t) α (I − tA₀)⁻¹ D₁ ⋯ D_q (I − tA_q)⁻¹ λ = 0` for `N ≥ D − q` when
  `p = H ∏ det(I − tA_i)` and `deg H + ∑ dim E_i ≤ D`.

Formal power series are handled through their coefficient sequences: `cv T x` is the
coefficient sequence of `T(t) x(t)` and `ccomp T U` that of `T(t) U(t)`. The adjugate degree bound
of the paper is replaced by its operator form (`ccomp_pRev_rs_eq_zero`): the coefficients of
`det(I − tA)·(I − tA)⁻¹` vanish from degree `dim E` on, by Cayley–Hamilton. This also covers
`dim E_i = 0` without a separate case.
-/

namespace Cerny.RegularClusters

open Finset Polynomial

section Conv

variable {R : Type*} [CommRing R]

/-- Convolution of an operator sequence with a vector sequence: the coefficients of
`T(t) · x(t)` for formal power series in `t`. -/
def cv {E F : Type*} [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
    (T : ℕ → E →ₗ[R] F) (x : ℕ → E) : ℕ → F :=
  fun N => ∑ p ∈ antidiagonal N, T p.1 (x p.2)

/-- Convolution of operator sequences: the coefficients of `T(t) · U(t)`. -/
def ccomp {E F G : Type*} [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
    [AddCommGroup G] [Module R G] (T : ℕ → F →ₗ[R] G) (U : ℕ → E →ₗ[R] F) : ℕ → E →ₗ[R] G :=
  fun N => ∑ p ∈ antidiagonal N, T p.1 ∘ₗ U p.2

variable {E F G : Type*} [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
  [AddCommGroup G] [Module R G]

theorem cv_cv (T : ℕ → F →ₗ[R] G) (U : ℕ → E →ₗ[R] F) (x : ℕ → E) :
    cv T (cv U x) = cv (ccomp T U) x := by
  funext n
  classical
  simp only [cv, ccomp, map_sum, LinearMap.sum_apply, LinearMap.comp_apply, Finset.sum_sigma']
  apply Finset.sum_nbij' (fun x ↦ ⟨(x.1.1 + x.2.1, x.2.2), (x.1.1, x.2.1)⟩)
    (fun x ↦ ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩) <;> aesop (add simp [add_assoc])

/-- Scalars as an operator sequence. -/
def sc (c : ℕ → R) : ℕ → E →ₗ[R] E := fun n => c n • LinearMap.id

/-- The resolvent `(I − tA)⁻¹ = ∑ tʰ Aʰ` as an operator sequence. -/
def rs (A : Module.End R E) : ℕ → E →ₗ[R] E := fun h => A ^ h

theorem ccomp_sc_comm (c : ℕ → R) (T : ℕ → E →ₗ[R] F) :
    ccomp (sc c) T = ccomp T (sc c) := by
  funext N
  simp only [ccomp, sc]
  rw [← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  ext x
  simp

theorem cv_sc_map (c : ℕ → R) (D : E →ₗ[R] F) (x : ℕ → E) :
    cv (sc c) (fun n => D (x n)) = fun n => D (cv (sc c) x n) := by
  funext N
  simp [cv, sc, map_sum]

theorem ccomp_sc_sc (c d : ℕ → R) :
    ccomp (sc c) (sc d) = (sc (fun N => ∑ p ∈ antidiagonal N, c p.1 * d p.2) :
      ℕ → E →ₗ[R] E) := by
  funext N
  simp only [ccomp, sc, Finset.sum_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  ext x
  simp [mul_smul]

end Conv

section CH

variable {K : Type*} [Field K] {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- `p(t) = det(I − tA)`, as the reverse of the characteristic polynomial. -/
noncomputable def pRev (A : Module.End K E) : K[X] := A.charpoly.reverse

/-- **The adjugate degree bound, operator form**: the coefficients of `p(t)·(I − tA)⁻¹` vanish
from degree `dim E` on (Cayley–Hamilton). -/
theorem ccomp_pRev_rs_eq_zero (A : Module.End K E) {h : ℕ} (hh : Module.finrank K E ≤ h) :
    ccomp (sc (pRev A).coeff) (rs A) h = 0 := by
  set d := Module.finrank K E
  set χ := A.charpoly
  have hd : χ.natDegree = d := LinearMap.charpoly_natDegree A
  have hc : ∀ j, (pRev A).coeff j = if j ≤ d then χ.coeff (d - j) else 0 := by
    intro j
    rw [pRev, coeff_reverse, hd]
    split_ifs with hj
    · rw [revAt_le hj]
    · rw [revAt_eq_self_of_lt (by omega)]
      exact coeff_eq_zero_of_natDegree_lt (by
        rw [show (LinearMap.charpoly A).natDegree = d from hd]; omega)
  simp only [ccomp, sc, rs]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [LinearMap.smul_comp, LinearMap.id_comp]
  -- keep `j ≤ d`
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (show d + 1 ≤ h + 1 by omega))]
  · rw [← Finset.sum_range_reflect]
    have : ∀ k ∈ range (d + 1), (pRev A).coeff (d + 1 - 1 - k) • A ^ (h - (d + 1 - 1 - k)) =
        A ^ (h - d) * (χ.coeff k • A ^ k) := by
      intro k hk
      rw [mem_range] at hk
      rw [hc, ite_eq_left (by omega), show d - (d + 1 - 1 - k) = k by omega, mul_smul_comm, ← pow_add,
        show h - d + k = h - (d + 1 - 1 - k) by omega]
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
    have hCH : ∑ k ∈ range (d + 1), χ.coeff k • A ^ k = 0 := by
      have := LinearMap.aeval_self_charpoly A
      rw [aeval_eq_sum_range, hd] at this
      exact this
    rw [hCH, mul_zero]
  · intro j _ hj
    rw [mem_range] at hj
    rw [hc, ite_eq_right (by omega), zero_smul]

/-- `pRev A = det(I − tA)` in any basis. -/
theorem pRev_eq_det {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K E)
    (A : Module.End K E) :
    pRev A = Matrix.det (1 - (X : K[X]) • (LinearMap.toMatrix b b A).map C) := by
  rw [pRev, ← LinearMap.charpoly_toMatrix A b, Matrix.reverse_charpoly, Matrix.charpolyRev]

end CH

section Chain

variable {K : Type*} [Field K] {E : ℕ → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
  [∀ i, FiniteDimensional K (E i)]

/-- A single vector at degree `0`. -/
def dlt {V : Type*} [AddCommGroup V] (α : V) : ℕ → V := fun n => if n = 0 then α else 0

/-- **The resolvent chain** `α (I − tA₀)⁻¹ D₁ (I − tA₁)⁻¹ ⋯ D_i (I − tA_i)⁻¹`, as the sequence of
its coefficients in `E i` (maps written on the left; `D i : E i → E (i + 1)` is the paper's
`D_{i+1}`). -/
def chain (A : ∀ i, Module.End K (E i)) (D : ∀ i, E i →ₗ[K] E (i + 1)) (α : E 0) :
    (i : ℕ) → ℕ → E i
  | 0 => cv (rs (A 0)) (dlt α)
  | i + 1 => cv (rs (A (i + 1))) fun n => D i (chain A D α i n)

/-- `∏_{k ≤ i} det(I − tA_k)`. -/
noncomputable def pProd (A : ∀ i, Module.End K (E i)) (i : ℕ) : K[X] :=
  ∏ k ∈ range (i + 1), pRev (A k)

theorem sc_coeff_mul {V : Type*} [AddCommGroup V] [Module K V] (f g : K[X]) :
    (sc (f * g).coeff : ℕ → V →ₗ[K] V) = ccomp (sc f.coeff) (sc g.coeff) := by
  rw [ccomp_sc_sc]
  rw [show (f * g).coeff = fun N => ∑ p ∈ antidiagonal N, f.coeff p.1 * g.coeff p.2 from
    funext fun N => coeff_mul f g N]

/-- The partial products times the partial chains vanish from degree `∑ d_k − i` on. -/
theorem chain_vanish (A : ∀ i, Module.End K (E i)) (D : ∀ i, E i →ₗ[K] E (i + 1)) (α : E 0) :
    ∀ i N, ∑ k ∈ range (i + 1), Module.finrank K (E k) ≤ N + i →
      cv (sc (pProd A i).coeff) (chain A D α i) N = 0 := by
  intro i
  induction i with
  | zero =>
    intro N hN
    simp only [pProd, zero_add, range_one, prod_singleton, sum_singleton] at hN ⊢
    rw [chain, cv_cv]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases hb : x.2 = 0
    · rw [ccomp_pRev_rs_eq_zero (A 0) (by omega), LinearMap.zero_apply]
    · simp [dlt, hb]
  | succ i ih =>
    intro N hN
    have hP : pProd A (i + 1) = pProd A i * pRev (A (i + 1)) := by
      simp only [pProd]; rw [prod_range_succ]
    rw [hP, sc_coeff_mul, ← cv_cv, chain, cv_cv (sc _) (rs _), cv_cv (sc (pProd A i).coeff),
      ccomp_sc_comm, ← cv_cv, cv_sc_map]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases ha : Module.finrank K (E (i + 1)) ≤ x.1
    · rw [ccomp_pRev_rs_eq_zero (A (i + 1)) ha, LinearMap.zero_apply]
    · have hb : cv (sc (pProd A i).coeff) (chain A D α i) x.2 = 0 := by
        apply ih
        rw [sum_range_succ] at hN
        omega
      simp [hb]

/-- **Lemma 6.2 (a product of resolvents)**, §6 of the paper. Let `E 0, …, E q` be
finite-dimensional, `A i` an endomorphism of `E i`, `p_i(t) = det(I − tA_i)` (`pRev`), and
`p = H · ∏ p_i` with `deg H + ∑ dim E_i ≤ D`. Then for every `N ≥ D − q` the coefficient of
`t^N` in `p(t) · λ(α (I − tA₀)⁻¹ D₁ ⋯ D_q (I − tA_q)⁻¹)` is zero. -/
theorem resolvent_product (A : ∀ i, Module.End K (E i)) (D : ∀ i, E i →ₗ[K] E (i + 1))
    (α : E 0) (q : ℕ) (lam : Module.Dual K (E q)) (H p : K[X]) (hp : p = H * pProd A q)
    (Dm : ℕ) (hD : H.natDegree + ∑ i ∈ range (q + 1), Module.finrank K (E i) ≤ Dm)
    (N : ℕ) (hN : Dm ≤ N + q) :
    ∑ x ∈ antidiagonal N, p.coeff x.1 * lam (chain A D α q x.2) = 0 := by
  have h0 : cv (sc p.coeff) (chain A D α q) N = 0 := by
    rw [hp, sc_coeff_mul, ← cv_cv]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases ha : H.natDegree < x.1
    · simp [sc, coeff_eq_zero_of_natDegree_lt ha]
    · rw [chain_vanish A D α q x.2 (by omega), map_zero]
  have := congrArg lam h0
  simpa [cv, sc, map_sum] using this

/-- **Lemma 6.2, power-series form**: `[t^N] p(t) · λ(α R₀(t) D₁ ⋯ D_q R_q(t)) = 0` for
`N ≥ D − q`, with the chain as a formal power series. -/
theorem resolvent_product_series (A : ∀ i, Module.End K (E i))
    (D : ∀ i, E i →ₗ[K] E (i + 1)) (α : E 0) (q : ℕ) (lam : Module.Dual K (E q)) (H p : K[X])
    (hp : p = H * pProd A q) (Dm : ℕ)
    (hD : H.natDegree + ∑ i ∈ range (q + 1), Module.finrank K (E i) ≤ Dm) (N : ℕ)
    (hN : Dm ≤ N + q) :
    PowerSeries.coeff N ((p : PowerSeries K) *
      PowerSeries.mk fun n => lam (chain A D α q n)) = 0 := by
  rw [PowerSeries.coeff_mul]
  simpa [Polynomial.coeff_coe] using resolvent_product A D α q lam H p hp Dm hD N hN

section Interface

variable {K : Type*} [Field K] {E : ℕ → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]

/-- Coefficient `N` of `α R₀ D₁ R₁ ⋯ D_i R_i`, as a vector in `E i` (pilot-angelic's interface;
equal to `chain`, by `chainCoeff_eq_chain`). -/
noncomputable def chainCoeffA (A : ∀ i, Module.End K (E i)) (Dm : ∀ i, E i →ₗ[K] E (i + 1))
    (al : E 0) : ∀ i, ℕ → E i
  | 0, N => (A 0 ^ N) al
  | i + 1, N => ∑ h ∈ Finset.range (N + 1), (A (i + 1) ^ h) (Dm i (chainCoeffA A Dm al i (N - h)))

/-- The scalar series `α (I − tA₀)⁻¹ D₁ ⋯ D_q (I − tA_q)⁻¹ λ`. -/
noncomputable def resolventChainA (A : ∀ i, Module.End K (E i)) (Dm : ∀ i, E i →ₗ[K] E (i + 1))
    (al : E 0) (q : ℕ) (lam : Module.Dual K (E q)) : PowerSeries K :=
  PowerSeries.mk fun N => lam (chainCoeffA A Dm al q N)

theorem chainCoeff_eq_chain [∀ i, FiniteDimensional K (E i)] (A : ∀ i, Module.End K (E i))
    (Dm : ∀ i, E i →ₗ[K] E (i + 1)) (al : E 0) :
    ∀ i N, chainCoeffA A Dm al i N = chain A Dm al i N := by
  intro i
  induction i with
  | zero =>
    intro N
    simp only [chainCoeffA, chain, cv, rs, dlt]
    rw [Finset.sum_eq_single (N, 0)]
    · simp
    · intro x hx hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have : x.2 ≠ 0 := fun h => hne (Prod.ext (by omega) h)
      simp [this]
    · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)) h
  | succ i ih =>
    intro N
    simp only [chainCoeffA, chain, cv, rs]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact Finset.sum_congr rfl fun h _ => by rw [ih]

/-- **Lemma 6.2** in the interface form used by `Paper.lean`. -/
theorem lemma_6_2_alg [∀ i, FiniteDimensional K (E i)] (A : ∀ i, Module.End K (E i))
    (Dm : ∀ i, E i →ₗ[K] E (i + 1)) (al : E 0) (q : ℕ) (lam : Module.Dual K (E q)) (p H : K[X])
    (D : ℕ) (hp : p = H * ∏ i ∈ Finset.range (q + 1), (A i).charpoly.reverse)
    (hdeg : H.natDegree + ∑ i ∈ Finset.range (q + 1), Module.finrank K (E i) ≤ D) :
    ∀ N, D - q ≤ N →
      PowerSeries.coeff N ((p : PowerSeries K) * resolventChainA A Dm al q lam) = 0 := by
  intro N hN
  have h := resolvent_product_series A Dm al q lam H p hp D hdeg N (by omega)
  have he : resolventChainA A Dm al q lam = PowerSeries.mk fun n => lam (chain A Dm al q n) := by
    simp only [resolventChainA, chainCoeff_eq_chain]
  rw [he]
  exact h

end Interface

end Chain

end Cerny.RegularClusters
