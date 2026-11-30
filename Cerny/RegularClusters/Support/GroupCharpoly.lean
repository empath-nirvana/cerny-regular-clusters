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

public import Cerny.RegularClusters.Support.CayleyWalkPositivity
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

@[expose] public section

/-!
# Characteristic polynomials and Cayley-walk weights

Linear-algebra and Cayley-walk lemmas shared by the regular-cluster proof and by the historical
proof for finite groups (`Cerny/Historical/Group`).

* `charpoly_eq_mul_mapQ`, `exists_factor`: for an invariant subspace `W`, the characteristic
  polynomial factors as `χ_W · χ_{V/W}`.
* `R_first`, `cw_succ_zero`, `cw_succ_succ`: first-step recursions for the walk series `R`.
* `wts`, `sum_wts`: generator weights `w(g) = #{a ∈ Dl : φ a = g}`.
* `red`, `charpoly_eq_mul_red`: for `P` with constant row sums `s`, `χ_P = (X − s) χ_{red o P}`,
  where `red o P` is the matrix of `v ↦ v P` on the zero-sum rows.
-/

namespace Cerny.Multiscale.GroupDubuc

open Polynomial

section CharpolyMul

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

open Module.Basis in
theorem charpoly_eq_mul_mapQ (W : Submodule K V) (e : V →ₗ[K] V) (he : W ≤ W.comap e) :
    e.charpoly = (e.restrict he).charpoly * (W.mapQ W e he).charpoly := by
  classical
  let m := Module.Free.ChooseBasisIndex K W
  let bW : Module.Basis m K W := Module.Free.chooseBasis K W
  let n := Module.Free.ChooseBasisIndex K (V ⧸ W)
  let bQ : Module.Basis n K (V ⧸ W) := Module.Free.chooseBasis K (V ⧸ W)
  let b := sumQuot bW bQ
  let A : Matrix m m K := LinearMap.toMatrix bW bW (e.restrict he)
  let B : Matrix m n K := Matrix.of fun i l ↦
    ((sumQuot bW bQ).repr (e ((sumQuot bW bQ) (Sum.inr l)))) (Sum.inl i)
  let D : Matrix n n K := LinearMap.toMatrix bQ bQ (W.mapQ W e he)
  suffices LinearMap.toMatrix b b e = Matrix.fromBlocks A B 0 D by
    rw [← LinearMap.charpoly_toMatrix e b, this, ← LinearMap.charpoly_toMatrix _ bW,
      ← LinearMap.charpoly_toMatrix _ bQ, Matrix.charpoly_fromBlocks_zero₂₁]
  ext u v
  cases u with
  | inl i =>
    cases v with
    | inl k =>
      simp only [b, sumQuot_inl, Matrix.fromBlocks_apply₁₁, A, LinearMap.toMatrix_apply]
      apply sumQuot_repr_inl_of_mem
    | inr l => simp [b, LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂, B]
  | inr j =>
    cases v with
    | inl k =>
      suffices W.mkQ (e (bW k)) = 0 by simp [LinearMap.toMatrix_apply, b, this]
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact he (Submodule.coe_mem (bW k))
    | inr l =>
      simp only [LinearMap.toMatrix_apply, sumQuot_repr_inr,
        Matrix.fromBlocks_apply₂₂, b, D]
      rw [← sumQuot_inr bW bQ l, W.mapQ_apply]
      simp

omit [FiniteDimensional K V] in
theorem aeval_mapQ_mkQ (W : Submodule K V) (e : V →ₗ[K] V) (he : W ≤ W.comap e) (p : K[X])
    (v : V) : aeval (W.mapQ W e he) p (W.mkQ v) = W.mkQ (aeval e p v) := by
  induction p using Polynomial.induction_on generalizing v with
  | C a => simp [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, map_mul (aeval (W.mapQ W e he)) (C a * X ^ k) X,
      map_mul (aeval e) (C a * X ^ k) X, aeval_X, aeval_X, mul_apply_eq_comp,
      mul_apply_eq_comp, ← ih]
    rfl

omit [FiniteDimensional K V] in
theorem aeval_restrict_coe (W : Submodule K V) (e : V →ₗ[K] V) (he : W ≤ W.comap e) (p : K[X])
    (v : W) : ((aeval (e.restrict he) p v : W) : V) = aeval e p (v : V) := by
  induction p using Polynomial.induction_on generalizing v with
  | C a => simp [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hp, hq]
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, map_mul (aeval (e.restrict he)) (C a * X ^ k) X,
      map_mul (aeval e) (C a * X ^ k) X, aeval_X, aeval_X, mul_apply_eq_comp,
      mul_apply_eq_comp]
    exact ih _

theorem charpoly_restrict_eq_one (e : V →ₗ[K] V) {W : Submodule K V} (he : W ≤ W.comap e)
    (hW : W = ⊥) : (e.restrict he).charpoly = 1 := by
  have hd := LinearMap.charpoly_natDegree (e.restrict he)
  rw [Submodule.finrank_eq_zero.mpr hW] at hd
  exact (LinearMap.charpoly_monic _).natDegree_eq_zero.mp hd

/-- Flag step: for invariant `W' ≤ W`, `χ_W = χ_{W'} · c` with `c(e) W ⊆ W'`. -/
theorem exists_factor (e : V →ₗ[K] V) {W' W : Submodule K V} (hle : W' ≤ W)
    (h' : W' ≤ W'.comap e) (h : W ≤ W.comap e) :
    ∃ c : K[X], (e.restrict h).charpoly = (e.restrict h').charpoly * c ∧
      ∀ v ∈ W, aeval e c v ∈ W' := by
  set eW : W →ₗ[K] W := e.restrict h
  set U : Submodule K W := W'.comap W.subtype
  have hU : U ≤ U.comap eW := by
    intro x hx
    simp only [U, Submodule.mem_comap, Submodule.subtype_apply] at hx ⊢
    exact h' hx
  refine ⟨(U.mapQ U eW hU).charpoly, ?_, ?_⟩
  · rw [charpoly_eq_mul_mapQ U eW hU]
    congr 1
    rw [← LinearEquiv.charpoly_conj (Submodule.comapSubtypeEquivOfLe hle)]
    congr 1
  · intro v hv
    have h0 := congrArg (fun F => F (U.mkQ ⟨v, hv⟩)) (LinearMap.aeval_self_charpoly (U.mapQ U eW hU))
    simp only [LinearMap.zero_apply] at h0
    rw [aeval_mapQ_mkQ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    have h1 : ((aeval eW (U.mapQ U eW hU).charpoly ⟨v, hv⟩ : W) : V) ∈ W' := h0
    rwa [aeval_restrict_coe] at h1

end CharpolyMul

section Group

open Matrix Cerny.Multiscale.CayleyWalk

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

variable (w : G → ℕ)

theorem R_first (y : G) :
    R w y = PowerSeries.C (if y = 1 then (1 : ℤ) else 0) +
      PowerSeries.X * ∑ g, (w g : ℤ) • R w (g⁻¹ * y) := by
  ext t
  cases t with
  | zero =>
    simp [R, Matrix.one_apply, eq_comm]
  | succ t =>
    rw [map_add, PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero t), zero_add,
      PowerSeries.coeff_succ_X_mul, map_sum]
    simp only [R, PowerSeries.coeff_mk, map_zsmul, smul_eq_mul]
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [cayleyMat_pow_apply w t g y]
    simp [cayleyMat]

/-- The Cayley weight `[t^m] t^j ∏_k R_{x_k}(t)`. -/
noncomputable def cw (m j : ℕ) (x : Fin (j + 1) → G) : ℤ :=
  PowerSeries.coeff m (PowerSeries.X ^ j * ∏ k, R w (x k))

theorem prod_update_zero {j : ℕ} (x : Fin (j + 1) → G) (y : G) :
    ∏ k, R w (Function.update x 0 y k) = R w y * ∏ k : Fin j, R w (x k.succ) := by
  rw [Fin.prod_univ_succ, Function.update_self]
  simp only [Function.update_of_ne (Fin.succ_ne_zero _)]

theorem X_pow_prod_expand {j : ℕ} (x : Fin (j + 1) → G) :
    PowerSeries.X ^ j * ∏ k, R w (x k) =
      PowerSeries.C (if x 0 = 1 then (1 : ℤ) else 0) *
        (PowerSeries.X ^ j * ∏ k : Fin j, R w (x k.succ)) +
      PowerSeries.X * ∑ g, (w g : ℤ) •
        (PowerSeries.X ^ j * ∏ k, R w (Function.update x 0 (g⁻¹ * x 0) k)) := by
  rw [Fin.prod_univ_succ, R_first, add_mul, mul_add]
  congr 1
  · ring
  · simp only [Finset.mul_sum, Finset.sum_mul, prod_update_zero]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [zsmul_eq_mul, zsmul_eq_mul]
    ring

theorem cw_succ_zero (m : ℕ) (x : Fin 1 → G) :
    cw w (m + 1) 0 x = ∑ g, (w g : ℤ) * cw w m 0 (Function.update x 0 (g⁻¹ * x 0)) := by
  unfold cw
  rw [X_pow_prod_expand, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, map_sum]
  simp only [map_zsmul, smul_eq_mul, pow_zero, one_mul, Finset.univ_eq_empty,
    Finset.prod_empty, PowerSeries.coeff_one, Nat.succ_ne_zero, ite_false, mul_zero, zero_add]

theorem cw_succ_succ (m j : ℕ) (x : Fin (j + 2) → G) :
    cw w (m + 1) (j + 1) x = ∑ g, (w g : ℤ) * cw w m (j + 1) (Function.update x 0 (g⁻¹ * x 0)) +
      if x 0 = 1 then cw w m j (Fin.tail x) else 0 := by
  unfold cw
  rw [X_pow_prod_expand, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, map_sum,
    pow_succ', mul_assoc, PowerSeries.coeff_succ_X_mul, add_comm]
  simp only [map_zsmul, smul_eq_mul]
  congr 1
  split_ifs <;> simp [Fin.tail]

/-- Left multiplication of the first entry by `g`. -/
def upd0 (g : G) (j : ℕ) : (Fin (j + 1) → G) ≃ (Fin (j + 1) → G) where
  toFun x := Function.update x 0 (g * x 0)
  invFun x := Function.update x 0 (g⁻¹ * x 0)
  left_inv x := by
    funext k
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk]
  right_inv x := by
    funext k
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk]

end Group

section Weights

variable {G α : Type*} [Group G] [Fintype G] [DecidableEq G] [DecidableEq α]
  {Dl : Finset α} {φ : α → G}

variable (Dl φ) in
/-- `w(g) = #{a ∈ Dl : φ a = g}`. -/
def wts (g : G) : ℕ := (Dl.filter fun a => φ a = g).card

omit [Group G] [DecidableEq α] in
theorem sum_wts : ∑ g, (wts Dl φ g : ℤ) = Dl.card := by
  rw [← Nat.cast_sum]
  congr 1
  exact (Finset.card_eq_sum_card_fiberwise (fun a _ => Finset.mem_univ (φ a))).symm

end Weights

end Cerny.Multiscale.GroupDubuc

namespace Cerny.Multiscale.GroupDubucCH

open Polynomial Matrix

/-! ### Cayley–Hamilton on the zero-sum rows, over any commutative ring -/

section Red

variable {G R : Type*} [Fintype G] [DecidableEq G] [CommRing R] (o : G)

/-- The matrix of `v ↦ v P` on the zero-sum rows, in the basis `e_i − e_o` (`i ≠ o`). -/
def red (P : Matrix G G R) : Matrix {x // x ≠ o} {x // x ≠ o} R :=
  Matrix.of fun i j => P i j - P o j

variable {o}

theorem vecMul_red_apply {u : G → R} (hu : ∑ x, u x = 0) (P : Matrix G G R)
    (j : {x // x ≠ o}) : (u ᵥ* P) j = ((fun i : {x // x ≠ o} => u i) ᵥ* red o P) j := by
  have h1 := Fintype.sum_eq_add_sum_subtype_ne u o
  rw [hu] at h1
  simp only [vecMul, dotProduct, red, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib]
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun x => u x * P x j) o, ← Finset.sum_mul,
    show u o = -∑ i : {x // x ≠ o}, u i by linear_combination -h1]
  ring

omit [DecidableEq G] in
theorem sum_vecMul_of_rowsum {P : Matrix G G R} {s : R} (hP : ∀ x, ∑ y, P x y = s)
    (u : G → R) : ∑ y, (u ᵥ* P) y = s * ∑ x, u x := by
  simp only [vecMul, dotProduct]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum, hP, mul_comm]

theorem eq_zero_of_restrict {y : G → R} (h0 : ∑ x, y x = 0)
    (h1 : ∀ i : {x // x ≠ o}, y i = 0) : y = 0 := by
  have h := Fintype.sum_eq_add_sum_subtype_ne y o
  rw [h0, Finset.sum_eq_zero fun i _ => h1 i, add_zero] at h
  funext x
  by_cases hx : x = o
  · subst hx; exact h.symm
  · exact h1 ⟨x, hx⟩

theorem vecMul_pow_red {P : Matrix G G R} {s : R} (hP : ∀ x, ∑ y, P x y = s) (m : ℕ) :
    ∀ u : G → R, ∑ x, u x = 0 → ∑ y, (u ᵥ* P ^ m) y = 0 ∧
      ∀ j : {x // x ≠ o}, (u ᵥ* P ^ m) j = ((fun i : {x // x ≠ o} => u i) ᵥ* red o P ^ m) j := by
  induction m with
  | zero => intro u hu; simp [hu]
  | succ m ih =>
    intro u hu
    have hu' : ∑ y, (u ᵥ* P) y = 0 := by rw [sum_vecMul_of_rowsum hP, hu, mul_zero]
    obtain ⟨h1, h2⟩ := ih _ hu'
    refine ⟨by rw [pow_succ', ← vecMul_vecMul]; exact h1, fun j => ?_⟩
    rw [pow_succ', ← vecMul_vecMul, h2, pow_succ', ← vecMul_vecMul]
    congr 2
    funext i
    exact vecMul_red_apply hu P i

/-- **Cayley–Hamilton on `Z`.** For a matrix with constant row sums and a zero-sum row `u`,
`Σ_j c_j · u P^j = 0`, where `c_j` are the coefficients of the characteristic polynomial of
`P` restricted to the zero-sum rows. -/
theorem cayley_hamilton_Z {P : Matrix G G R} {s : R} (hP : ∀ x, ∑ y, P x y = s) {u : G → R}
    (hu : ∑ x, u x = 0) :
    ∑ j ∈ Finset.range ((red o P).charpoly.natDegree + 1),
      (red o P).charpoly.coeff j • (u ᵥ* P ^ j) = 0 := by
  refine eq_zero_of_restrict (o := o) ?_ fun i => ?_
  · have hj : ∀ j, ∑ x, ((red o P).charpoly.coeff j • (u ᵥ* P ^ j)) x = 0 := fun j => by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [(vecMul_pow_red (o := o) hP j u hu).1, mul_zero]
    simp only [Finset.sum_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => hj j
  · have h := congrArg (fun N => ((fun i : {x // x ≠ o} => u i) ᵥ* N) i)
      (Matrix.aeval_self_charpoly (red o P))
    simp only [aeval_eq_sum_range, vecMul_sum, vecMul_smul, Finset.sum_apply, Pi.smul_apply,
      vecMul_zero, Pi.zero_apply] at h
    simp only [Finset.sum_apply, Pi.smul_apply]
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(vecMul_pow_red hP j u hu).2 i]


variable (o) in
def eqv : {x // x ≠ o} ⊕ Unit ≃ G where
  toFun := Sum.elim Subtype.val fun _ => o
  invFun x := if h : x = o then Sum.inr () else Sum.inl ⟨x, h⟩
  left_inv := by
    rintro (i | i)
    · simp [i.2]
    · simp
  right_inv x := by
    by_cases h : x = o
    · subst h; simp
    · simp [h]

theorem charpoly_eq_mul_red {P : Matrix G G R} {s : R} (hP : ∀ x, ∑ y, P x y = s) :
    P.charpoly = (X - C s) * (red o P).charpoly := by
  set Q : Matrix ({x // x ≠ o} ⊕ Unit) ({x // x ≠ o} ⊕ Unit) R :=
    fromBlocks 1 (Matrix.of fun _ _ => -1) 0 1
  set Q' : Matrix ({x // x ≠ o} ⊕ Unit) ({x // x ≠ o} ⊕ Unit) R :=
    fromBlocks 1 (Matrix.of fun _ _ => 1) 0 1
  have hQ'Q : Q' * Q = 1 := by
    simp only [Q, Q', fromBlocks_multiply]
    rw [← fromBlocks_one]
    congr 1 <;> ext <;> simp
  have hsum : ∀ x, ∑ j : {x // x ≠ o}, P x j = s - P x o := fun x => by
    rw [← hP x, Fintype.sum_eq_add_sum_subtype_ne (fun y => P x y) o]; ring
  have key : Q * reindex (eqv o).symm (eqv o).symm P * Q' =
      fromBlocks (red o P) 0 (Matrix.of fun _ j => P o j) (Matrix.of fun _ _ => s) := by
    ext (i | i) (j | j) <;>
      simp [Q, Q', Matrix.mul_apply, fromBlocks, Fintype.sum_sum_type, eqv, red, Matrix.one_apply,
        hsum, ← sub_eq_add_neg, Finset.sum_sub_distrib]
  have h1 : (Q * reindex (eqv o).symm (eqv o).symm P * Q').charpoly = P.charpoly := by
    rw [mul_assoc, charpoly_mul_comm, mul_assoc, hQ'Q, mul_one, charpoly_reindex]
  rw [← h1, key, charpoly_fromBlocks_zero₁₂, mul_comm]
  congr 1
  rw [Matrix.charpoly, det_unique]
  simp

end Red

end Cerny.Multiscale.GroupDubucCH
