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

public import Mathlib

@[expose] public section

/-!
# Cayley-walk positivity

`G` is a finite group, `n = |G|`, and `w : G → ℕ` are generator weights. `A = cayleyMat w`
has `A x (x a) = w a`, `d = ∑_a w a`, and `R_h(t) = ∑_j [h]A^j t^j` counts weighted walks
from `1` to `h`. For `N = n - 1 - r`, define

  `K_r(g_0, …, g_r) = [t^N] det(I - tA)/(1 - dt) · ∏_i R_{g_i}(t)`   (`K`).

## Main results

* `K_nonneg`: `K_r(g) ≥ 0`, for any weights (no generation hypothesis).
* `K_pos`: if the support of `w` generates `G` and `g_i` is the product of a word of length
  `ℓ_i` over the support with `r + ∑ ℓ_i ≤ n - 1`, then `K_r(g) > 0`. With shortest words this
  is the condition `r + ∑ dist(e, g_i) ≤ n - 1`.

## Proof

Let `P_V = det(I - tA_V)` and `W_V = (I - tA_V)⁻¹` (walks inside `V`). Write
`1/(1 - dt) = ∑_h R_h` (`sum_R`), so `K_r = ∑_h Ψ(G, [g_0, …, g_r, h], N)` with
`Ψ(V, hs, k) = [t^k] P_V ∏_{h ∈ hs} R_h`. Two identities drive a recursion that deletes one
vertex at a time:

* `walkSer_split` (first exit): for `x ∈ V`, a walk of `G` from `x` stays in `V` or first
  leaves it along an edge `z → u`: `W_G(x,y) = W_V(x,y) + t ∑_{z ∈ V, u ∉ V} W_V(x,z) A_{zu}
  W_G(u,y)`, and `W_G(u,y) = R_{u⁻¹y}` by translation invariance.
* `Pser_mul_walkSer` (deletion of `x`): `P_V W_V(x,z) = P_{V∖x} (δ_{xz} + t ∑_{v ≠ x} A_{xv}
  W_{V∖x}(v,z))`. This is the abstract matrix identity `det_mul_inv_apply` (Cramer's rule for
  the `(x,x)` cofactor plus a one-row elimination).

With `Ψ'(V,x,z,hs,k) = [t^k] P_V W_V(x,z) ∏ R_h` both recursions have nonnegative
coefficients and preserve the potential `k + |hs| - |V|` (`Ψ'` counts as one more factor).
`nonneg_aux` proves `Ψ ≥ 0` when `|V| + 1 ≤ k + |hs|` and `Ψ' ≥ 0` when `|V| ≤ k + |hs|` by
induction on `|V|`. Base cases: `V = ∅` (a product of walk series) and `hs = []`
(`[t^k] P_V = 0` for `k > |V|`, `natDegree_charpolyRev_mask_le`). The `1/(1 - dt)` factor is
handled as one more `R_h`, so the M-matrix fact `det(dI - A_U) ≥ 0` is not needed separately.

For strictness (`pos_aux`), each word is processed along its (simple) path from a vertex
`x ∈ V`. The path either stays in `V` (`path_le`) or first leaves `V` (`first_exit`); in the
second case the rest of the word becomes a new factor. When only the free factor `∑_h R_h` is
left, the generation hypothesis gives an exit edge from every nonempty proper `V`
(`exists_exit`). A run ends at `V = ∅` with a single factor `R_1` and `k = 0`.
-/

open Matrix Finset

namespace Cerny.Multiscale.CayleyWalk

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
set_option linter.unusedSectionVars false

/-- The weighted Cayley adjacency matrix: `cayleyMat w x y = w (x⁻¹ * y)`, so that
`cayleyMat w x (x * a) = w a`. -/
def cayleyMat (w : G → ℕ) : Matrix G G ℤ := fun x y => (w (x⁻¹ * y) : ℤ)

/-- The principal submatrix on `V`, padded by zeros. -/
def mask (V : Finset G) (B : Matrix G G ℤ) : Matrix G G ℤ :=
  fun x y => if x ∈ V ∧ y ∈ V then B x y else 0

/-- The walk generating function matrix `∑_j B^j t^j`. -/
noncomputable def walkSer (B : Matrix G G ℤ) : Matrix G G (PowerSeries ℤ) :=
  fun x y => PowerSeries.mk fun j => (B ^ j) x y

/-- `I - t B` over power series. -/
noncomputable def resM (B : Matrix G G ℤ) : Matrix G G (PowerSeries ℤ) :=
  1 - (PowerSeries.X : PowerSeries ℤ) • B.map PowerSeries.C

lemma coeff_lift_mul (B : Matrix G G ℤ) (W : Matrix G G (PowerSeries ℤ)) (x y : G) (j : ℕ) :
    PowerSeries.coeff j ((B.map PowerSeries.C * W) x y) =
      ∑ u, B x u * PowerSeries.coeff j (W u y) := by
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, PowerSeries.coeff_C_mul]

lemma coeff_mul_lift (B : Matrix G G ℤ) (W : Matrix G G (PowerSeries ℤ)) (x y : G) (j : ℕ) :
    PowerSeries.coeff j ((W * B.map PowerSeries.C) x y) =
      ∑ u, PowerSeries.coeff j (W x u) * B u y := by
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, PowerSeries.coeff_mul_C]

lemma resM_mul_walkSer (B : Matrix G G ℤ) : resM B * walkSer B = 1 := by
  ext x y j
  rw [resM, sub_mul, Matrix.smul_mul, one_mul, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, map_sub]
  rcases j with _ | j
  · simp [walkSer, Matrix.one_apply]
  · rw [PowerSeries.coeff_succ_X_mul, coeff_lift_mul]
    simp only [walkSer, PowerSeries.coeff_mk, Matrix.one_apply]
    rw [pow_succ', Matrix.mul_apply]
    split_ifs <;> simp

lemma walkSer_mul_resM (B : Matrix G G ℤ) : walkSer B * resM B = 1 := by
  ext x y j
  rw [resM, mul_sub, Matrix.mul_smul, mul_one, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, map_sub]
  rcases j with _ | j
  · simp [walkSer, Matrix.one_apply]
  · rw [PowerSeries.coeff_succ_X_mul, coeff_mul_lift]
    simp only [walkSer, PowerSeries.coeff_mk, Matrix.one_apply]
    rw [pow_succ, Matrix.mul_apply]
    split_ifs <;> simp
@[simp] lemma coeff_walkSer (B : Matrix G G ℤ) (x y : G) (j : ℕ) :
    PowerSeries.coeff j (walkSer B x y) = (B ^ j) x y := by
  simp [walkSer]

lemma mask_univ (B : Matrix G G ℤ) : mask Finset.univ B = B := by
  ext x y; simp [mask]

lemma mask_empty (B : Matrix G G ℤ) : mask ∅ B = 0 := by
  ext x y; simp [mask]

lemma pow_apply_nonneg {B : Matrix G G ℤ} (hB : ∀ x y, 0 ≤ B x y) (j : ℕ) (x y : G) :
    0 ≤ (B ^ j) x y := by
  induction j generalizing y with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ j ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun u _ => mul_nonneg (ih u) (hB u y)

lemma mask_nonneg {B : Matrix G G ℤ} (hB : ∀ x y, 0 ≤ B x y) (V : Finset G) (x y : G) :
    0 ≤ mask V B x y := by
  unfold mask; split_ifs
  · exact hB x y
  · exact le_rfl

lemma mask_pow_apply_of_notMem {V : Finset G} {B : Matrix G G ℤ} {x z : G} (hz : z ∉ V)
    (hxz : x ≠ z) (j : ℕ) : (mask V B ^ j) x z = 0 := by
  rcases j with _ | j
  · simp [hxz]
  · rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun u _ => by simp [mask, hz]

lemma walkSer_mask_of_notMem {V : Finset G} {B : Matrix G G ℤ} {x z : G} (hz : z ∉ V)
    (hxz : x ≠ z) : walkSer (mask V B) x z = 0 := by
  ext j; simp [mask_pow_apply_of_notMem hz hxz]

lemma cayleyMat_nonneg (w : G → ℕ) (x y : G) : 0 ≤ cayleyMat w x y := by
  simp [cayleyMat]

/-- Left translation invariance of walk counts. -/
lemma cayleyMat_pow_apply (w : G → ℕ) (j : ℕ) (x y : G) :
    (cayleyMat w ^ j) x y = (cayleyMat w ^ j) 1 (x⁻¹ * y) := by
  induction j generalizing y with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    congr 1
    apply propext
    constructor
    · rintro rfl; simp
    · intro h; rw [eq_inv_mul_iff_mul_eq, mul_one] at h; exact h
  | succ j ih =>
    rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine Fintype.sum_equiv (Equiv.mulLeft x⁻¹) _ _ fun u => ?_
    simp only [ih, cayleyMat, Equiv.coe_mulLeft, _root_.mul_inv_rev, inv_inv, mul_assoc,
      mul_inv_cancel_left]

lemma cayleyMat_pow_row_sum (w : G → ℕ) (j : ℕ) (x : G) :
    ∑ y, (cayleyMat w ^ j) x y = (∑ a, (w a : ℤ)) ^ j := by
  induction j with
  | zero => simp [Matrix.one_apply]
  | succ j ih =>
    simp_rw [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    have h : ∀ u, ∑ y, (cayleyMat w ^ j) x u * cayleyMat w u y =
        (cayleyMat w ^ j) x u * ∑ a, (w a : ℤ) := by
      intro u
      rw [← Finset.mul_sum]
      congr 1
      exact Fintype.sum_equiv (Equiv.mulLeft u⁻¹) _ _ (fun y => by simp [cayleyMat])
    simp_rw [h, ← Finset.sum_mul, ih]

section Generic

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- **One-vertex deletion identity.** Abstract form: `M'` agrees with `M` off row and column `x`
and has row and column `x` equal to the unit vector; `W = M⁻¹`, `W' = M'⁻¹`. Then
`det M * W x z = det M' * (δ_{xz} - ∑_{v ≠ x} M x v * W' v z)`. For `M = I - tA_V` and
`M' = I - tA_{V∖x}` this is `P_V W_V(x,z) = P_{V∖x} (δ_{xz} + t ∑_{v ≠ x} A x v W_{V∖x}(v,z))`:
a closed walk at `x`, then the last departure from `x` into a walk avoiding `x`. -/
theorem det_mul_inv_apply (M M' W W' : Matrix n n R) (x : n)
    (hWM : W * M = 1) (hMW : M * W = 1) (hW'M' : W' * M' = 1)
    (h1 : ∀ j, M' x j = if x = j then 1 else 0)
    (h2 : ∀ i, M' i x = if i = x then 1 else 0)
    (h3 : ∀ i j, i ≠ x → j ≠ x → M i j = M' i j) (z : n) :
    M.det * W x z =
      M'.det * ((if x = z then 1 else 0) - ∑ v, (if v = x then 0 else M x v) * W' v z) := by
  set c : n → R := fun v => if v = x then 0 else M x v with hc
  set ρ : n → R := fun j => (if x = j then 1 else 0) - ∑ v, c v * W' v j with hρdef
  -- column `x` of `W'`
  have hW'col : ∀ v, W' v x = if v = x then 1 else 0 := by
    intro v
    have := congrFun (congrFun hW'M' v) x
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [h2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    exact this
  have hρx : ρ x = 1 := by
    simp only [hρdef, ite_true]
    rw [Finset.sum_eq_zero, sub_zero]
    intro v _
    by_cases hv : v = x
    · simp [hc, hv]
    · simp [hc, hv, hW'col]
  -- `ρ M` vanishes off `x`
  have hρM : ∀ y, y ≠ x → ∑ u, ρ u * M u y = 0 := by
    intro y hy
    have hT : ∀ v, c v * ∑ u, W' v u * M u y = c v * (if v = y then 1 else 0) := by
      intro v
      by_cases hv : v = x
      · simp [hc, hv]
      have hsplit : ∀ u, M u y = M' u y + (if u = x then M x y - M' x y else 0) := by
        intro u
        by_cases hu : u = x
        · subst hu; simp
        · simp [hu, h3 u y hu hy]
      have e1 : ∑ u, W' v u * M' u y = if v = y then 1 else 0 := by
        have := congrFun (congrFun hW'M' v) y
        rw [Matrix.mul_apply, Matrix.one_apply] at this
        exact this
      congr 1
      have hs2 : ∑ u, W' v u * M u y = ∑ u, W' v u * M' u y +
          ∑ u, W' v u * (if u = x then M x y - M' x y else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ => by rw [← mul_add, ← hsplit u]
      rw [hs2, e1]
      simp [hW'col v, hv]
    have hsum : ∑ u, ρ u * M u y =
        M x y - ∑ v, c v * ∑ u, W' v u * M u y := by
      simp only [hρdef, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      congr 1
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [hsum]
    simp_rw [hT, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      hc, ite_eq_right hy, sub_self]
  set γ := ∑ u, ρ u * M u x with hγ
  have hρ : ∀ y, ρ y = γ * W x y := by
    intro y
    calc ρ y = ∑ u, ρ u * (M * W) u y := by
            rw [hMW]; simp [Matrix.one_apply]
      _ = ∑ v, (∑ u, ρ u * M u v) * W v y := by
            simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
            exact Finset.sum_comm
      _ = γ * W x y := by
            rw [Finset.sum_eq_single x]
            · intro v _ hv; rw [hρM v hv, zero_mul]
            · intro h; exact absurd (Finset.mem_univ x) h
  -- Cramer: `adj M x x = det M'`
  have hadj : adjugate M = M.det • W := by
    calc adjugate M = (W * M) * adjugate M := by rw [hWM, one_mul]
      _ = W * (M.det • (1 : Matrix n n R)) := by rw [mul_assoc, mul_adjugate]
      _ = M.det • W := by rw [Matrix.mul_smul, mul_one]
  have hxx : M.det * W x x = M'.det := by
    have h := congrFun (congrFun hadj x) x
    rw [Matrix.smul_apply, smul_eq_mul, adjugate_apply] at h
    rw [← h]
    refine det_eq_of_forall_row_eq_smul_add_const (fun i => if i = x then 0 else M i x) x
      (by simp) ?_
    intro i j
    by_cases hi : i = x
    · subst hi
      rw [Matrix.updateRow_self, h1, Pi.single_apply]
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, Ne.symm hj]
    · rw [Matrix.updateRow_ne hi, h1]
      by_cases hj : j = x
      · subst hj; simp [hi, h2]
      · simp [hi, Ne.symm hj, h3 i j hi hj]
  have hγW : γ * W x x = 1 := by rw [← hρ x, hρx]
  calc M.det * W x z = M.det * W x z * (γ * W x x) := by rw [hγW, mul_one]
    _ = (M.det * W x x) * (γ * W x z) := by ring
    _ = M'.det * ρ z := by rw [hxx, ← hρ z]

end Generic

variable (w : G → ℕ)

/-- `R_h(t) = ∑_j [h]A^j t^j`, the weighted walk counts from `1` to `h`. -/
noncomputable def R (h : G) : PowerSeries ℤ := PowerSeries.mk fun j => (cayleyMat w ^ j) 1 h

/-- `1/(1 - d t) = ∑_j d^j t^j`. -/
noncomputable def geomSer (d : ℤ) : PowerSeries ℤ := PowerSeries.mk fun j => d ^ j

/-- `P_V(t) = det(I - t A_V)` (as a power series; `A_V` padded by zeros). -/
noncomputable def Pser (V : Finset G) : PowerSeries ℤ := (resM (mask V (cayleyMat w))).det

/-- **The kernel** `K_r(g_0, …, g_r) = [t^N] det(I - tA)/(1 - dt) · ∏_i R_{g_i}(t)`,
`N = n - 1 - r`, `d = ∑_a w_a`. Division by `1 - dt` is multiplication by the geometric
series. (For `r ≥ n` the natural-number subtraction gives `N = 0`.) -/
noncomputable def K (r : ℕ) (g : Fin (r + 1) → G) : ℤ :=
  PowerSeries.coeff (Fintype.card G - 1 - r)
    ((charpolyRev (cayleyMat w) : PowerSeries ℤ) * geomSer (∑ a, (w a : ℤ)) *
      ∏ i, R w (g i))

lemma walkSer_cayleyMat (x y : G) : walkSer (cayleyMat w) x y = R w (x⁻¹ * y) := by
  ext j; simp [R, cayleyMat_pow_apply w j x y]

lemma sum_R : ∑ h, R w h = geomSer (∑ a, (w a : ℤ)) := by
  ext j; simp [R, geomSer, map_sum, cayleyMat_pow_row_sum]

lemma coeff_R_nonneg (h : G) (j : ℕ) : 0 ≤ PowerSeries.coeff j (R w h) := by
  simp only [R, PowerSeries.coeff_mk]
  exact pow_apply_nonneg (cayleyMat_nonneg w) j 1 h

lemma coeff_mul_nonneg {f g : PowerSeries ℤ} (hf : ∀ j, 0 ≤ PowerSeries.coeff j f)
    (hg : ∀ j, 0 ≤ PowerSeries.coeff j g) (j : ℕ) : 0 ≤ PowerSeries.coeff j (f * g) := by
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hf _) (hg _)

lemma coeff_prod_R_nonneg (hs : List G) (j : ℕ) :
    0 ≤ PowerSeries.coeff j ((hs.map (R w)).prod) := by
  induction hs generalizing j with
  | nil => simp [PowerSeries.coeff_one]; split_ifs <;> norm_num
  | cons h hs ih =>
    rw [List.map_cons, List.prod_cons]
    exact coeff_mul_nonneg (coeff_R_nonneg w h) ih j

lemma coe_charpolyRev (B : Matrix G G ℤ) :
    ((charpolyRev B : Polynomial ℤ) : PowerSeries ℤ) = (resM B).det := by
  rw [charpolyRev, ← Polynomial.coeToPowerSeries.ringHom_apply, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, resM, Matrix.sub_apply,
    Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, map_sub,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_X,
    Polynomial.coe_C]
  split_ifs <;> simp

lemma natDegree_charpolyRev_mask_le (V : Finset G) (B : Matrix G G ℤ) :
    (charpolyRev (mask V B)).natDegree ≤ V.card := by
  rw [charpolyRev, Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  rw [Units.smul_def]
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hcard : ∑ i : G, (if i ∈ V then 1 else 0) = V.card := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]; simp
  rw [← hcard]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul]
  by_cases hi : i ∈ V
  · rw [ite_eq_left hi]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · split_ifs <;> simp
    · exact (Polynomial.natDegree_mul_le).trans (by simp)
  · rw [ite_eq_right hi]
    have : mask V B (σ i) i = 0 := by simp [mask, hi]
    rw [this]
    split_ifs <;> simp

lemma coeff_Pser_eq_zero (V : Finset G) {k : ℕ} (hk : V.card < k) :
    PowerSeries.coeff k (Pser w V) = 0 := by
  rw [Pser, ← coe_charpolyRev, Polynomial.coeff_coe]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt
    ((natDegree_charpolyRev_mask_le _ _).trans_lt hk)

lemma Pser_empty : Pser w ∅ = 1 := by
  simp [Pser, mask_empty, resM]

lemma Pser_univ : Pser w Finset.univ = (charpolyRev (cayleyMat w) : PowerSeries ℤ) := by
  rw [Pser, mask_univ, coe_charpolyRev]

lemma resM_mask_eq (V : Finset G) :
    resM (mask V (cayleyMat w)) =
      resM (cayleyMat w) + (PowerSeries.X : PowerSeries ℤ) •
        (cayleyMat w - mask V (cayleyMat w)).map PowerSeries.C := by
  refine Matrix.ext fun i j => ?_
  simp only [resM, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, map_sub]
  ring

/-- **Exit decomposition.** A walk in `G` from `x ∈ V` either stays in `V`, or leaves `V` for the
first time along an edge `z → u`, `z ∈ V`, `u ∉ V`. -/
lemma walkSer_split (V : Finset G) {x : G} (hx : x ∈ V) (y : G) :
    walkSer (cayleyMat w) x y = walkSer (mask V (cayleyMat w)) x y +
      PowerSeries.X * ∑ z, ∑ u, (if z ∈ V ∧ u ∉ V then
        PowerSeries.C (cayleyMat w z u) * walkSer (mask V (cayleyMat w)) x z *
          walkSer (cayleyMat w) u y else 0) := by
  set A := cayleyMat w
  set WV := walkSer (mask V A)
  set WG := walkSer A
  set D : Matrix G G (PowerSeries ℤ) := (PowerSeries.X : PowerSeries ℤ) • (A - mask V A).map
    PowerSeries.C
  have key : WG = WV + WV * D * WG := by
    calc WG = (WV * resM (mask V A)) * WG := by rw [walkSer_mul_resM, one_mul]
      _ = WV * (resM A * WG) + WV * D * WG := by
          rw [resM_mask_eq, mul_add, add_mul, mul_assoc]
      _ = WV + WV * D * WG := by rw [resM_mul_walkSer, mul_one]
  have hxy := congrFun (congrFun key x) y
  rw [hxy, Matrix.add_apply]
  congr 1
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => ?_
  simp only [D, Matrix.smul_apply, Matrix.map_apply, Matrix.sub_apply, smul_eq_mul]
  by_cases hz : z ∈ V
  · by_cases hu : u ∈ V
    · simp [hz, hu, mask]
    · simp only [hz, hu, not_false_eq_true, and_self, ite_true, mask, and_false, ite_false,
        sub_zero]
      ring
  · have hxz : x ≠ z := fun h => hz (h ▸ hx)
    simp [hz, WV, walkSer_mask_of_notMem hz hxz]

/-- **Vertex deletion** (`P_V W_V(x,·)` in terms of `P_{V∖x}`). -/
lemma Pser_mul_walkSer (V : Finset G) (x z : G) :
    Pser w V * walkSer (mask V (cayleyMat w)) x z =
      Pser w (V.erase x) * ((if x = z then 1 else 0) + PowerSeries.X *
        ∑ v, PowerSeries.C (if v = x then 0 else mask V (cayleyMat w) x v) *
          walkSer (mask (V.erase x) (cayleyMat w)) v z) := by
  have h := det_mul_inv_apply (resM (mask V (cayleyMat w)))
    (resM (mask (V.erase x) (cayleyMat w))) (walkSer (mask V (cayleyMat w)))
    (walkSer (mask (V.erase x) (cayleyMat w))) x (walkSer_mul_resM _) (resM_mul_walkSer _)
    (walkSer_mul_resM _)
    (fun j => by simp [resM, mask, Matrix.one_apply])
    (fun i => by simp [resM, mask, Matrix.one_apply])
    (fun i j hi hj => by simp [resM, mask, Finset.mem_erase, hi, hj]) z
  rw [Pser, Pser, h]
  congr 2
  rw [sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : v = x
  · simp [hv]
  · simp only [hv, ite_false, resM, Matrix.sub_apply, Matrix.one_apply, Ne.symm hv,
      Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    ring

/-- `Ψ(V, hs, k) = [t^k] P_V ∏_{h ∈ hs} R_h`. -/
noncomputable def Ψ (V : Finset G) (hs : List G) (k : ℕ) : ℤ :=
  PowerSeries.coeff k (Pser w V * (hs.map (R w)).prod)

/-- `Ψ'(V, x, z, hs, k) = [t^k] P_V W_V(x,z) ∏_{h ∈ hs} R_h` (a factor in progress). -/
noncomputable def Ψ' (V : Finset G) (x z : G) (hs : List G) (k : ℕ) : ℤ :=
  PowerSeries.coeff k (Pser w V * walkSer (mask V (cayleyMat w)) x z * (hs.map (R w)).prod)

lemma Ψ_cons_series (V : Finset G) {x : G} (hx : x ∈ V) (h : G) (hs : List G) :
    Pser w V * ((h :: hs).map (R w)).prod =
      Pser w V * walkSer (mask V (cayleyMat w)) x (x * h) * (hs.map (R w)).prod +
      PowerSeries.X * ∑ z, ∑ u, (if z ∈ V ∧ u ∉ V then
        PowerSeries.C (cayleyMat w z u) * (Pser w V * walkSer (mask V (cayleyMat w)) x z *
          (((u⁻¹ * (x * h)) :: hs).map (R w)).prod) else 0) := by
  have e : R w h = walkSer (cayleyMat w) x (x * h) := by
    rw [walkSer_cayleyMat, inv_mul_cancel_left]
  rw [List.map_cons, List.prod_cons, e, walkSer_split w V hx, add_mul, mul_add, ← mul_assoc]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => ?_
  split_ifs
  · simp only [List.map_cons, List.prod_cons, walkSer_cayleyMat]
    ring
  · simp

lemma Ψ_cons_zero (V : Finset G) {x : G} (hx : x ∈ V) (h : G) (hs : List G) :
    Ψ w V (h :: hs) 0 = Ψ' w V x (x * h) hs 0 := by
  rw [Ψ, Ψ', Ψ_cons_series w V hx, map_add, PowerSeries.coeff_zero_X_mul, add_zero]

lemma Ψ_cons_succ (V : Finset G) {x : G} (hx : x ∈ V) (h : G) (hs : List G) (k : ℕ) :
    Ψ w V (h :: hs) (k + 1) = Ψ' w V x (x * h) hs (k + 1) +
      ∑ z, ∑ u, (if z ∈ V ∧ u ∉ V then
        cayleyMat w z u * Ψ' w V x z ((u⁻¹ * (x * h)) :: hs) k else 0) := by
  rw [Ψ, Ψ', Ψ_cons_series w V hx, map_add, PowerSeries.coeff_succ_X_mul]
  congr 1
  simp only [map_sum]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => ?_
  split_ifs
  · rw [PowerSeries.coeff_C_mul, Ψ']
  · simp

lemma Ψ'_series (V : Finset G) (x : G) (z : G) (hs : List G) :
    Pser w V * walkSer (mask V (cayleyMat w)) x z * (hs.map (R w)).prod =
      (if x = z then Pser w (V.erase x) * (hs.map (R w)).prod else 0) +
      PowerSeries.X * ∑ v, PowerSeries.C (if v = x then 0 else mask V (cayleyMat w) x v) *
        (Pser w (V.erase x) * walkSer (mask (V.erase x) (cayleyMat w)) v z *
          (hs.map (R w)).prod) := by
  rw [Pser_mul_walkSer w V x]
  simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_ite, ite_mul, mul_one,
    mul_zero, zero_mul]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

lemma Ψ'_zero (V : Finset G) (x : G) (z : G) (hs : List G) :
    Ψ' w V x z hs 0 = if x = z then Ψ w (V.erase x) hs 0 else 0 := by
  rw [Ψ', Ψ'_series w V x, map_add, PowerSeries.coeff_zero_X_mul, add_zero]
  split_ifs <;> simp [Ψ]

lemma Ψ'_succ (V : Finset G) (x : G) (z : G) (hs : List G) (k : ℕ) :
    Ψ' w V x z hs (k + 1) = (if x = z then Ψ w (V.erase x) hs (k + 1) else 0) +
      ∑ v, (if v = x then 0 else mask V (cayleyMat w) x v) * Ψ' w (V.erase x) v z hs k := by
  rw [Ψ', Ψ'_series w V x, map_add, PowerSeries.coeff_succ_X_mul]
  congr 1
  · split_ifs <;> simp [Ψ]
  · simp only [map_sum, PowerSeries.coeff_C_mul, Ψ']

/-! ## Nonnegativity -/

lemma Ψ_empty_nonneg (hs : List G) (k : ℕ) : 0 ≤ Ψ w ∅ hs k := by
  rw [Ψ, Pser_empty, one_mul]; exact coeff_prod_R_nonneg w hs k

lemma Ψ_nil_eq_zero (V : Finset G) {k : ℕ} (hk : V.card < k) : Ψ w V [] k = 0 := by
  rw [Ψ, List.map_nil, List.prod_nil, mul_one]; exact coeff_Pser_eq_zero w V hk

lemma coef_nonneg (V : Finset G) (x v : G) :
    0 ≤ (if v = x then 0 else mask V (cayleyMat w) x v) := by
  split_ifs
  · exact le_rfl
  · exact mask_nonneg (cayleyMat_nonneg w) V x v

lemma coef_eq_zero (V : Finset G) {x v : G} (hv : v ∉ V.erase x) :
    (if v = x then 0 else mask V (cayleyMat w) x v) = 0 := by
  split_ifs with h
  · rfl
  · have hvV : v ∉ V := fun hvV => hv (Finset.mem_erase.2 ⟨h, hvV⟩)
    simp [mask, hvV]

lemma coef_eq (V : Finset G) {x v : G} (hx : x ∈ V) (hv : v ∈ V.erase x) :
    (if v = x then 0 else mask V (cayleyMat w) x v) = cayleyMat w x v := by
  rw [Finset.mem_erase] at hv
  simp [hv.1, mask, hx, hv.2]

/-- Nonnegativity of `Ψ` and `Ψ'` under the potential condition, by induction on `|V|`. -/
theorem nonneg_aux (m : ℕ) : ∀ V : Finset G, V.card = m →
    (∀ x ∈ V, ∀ z hs k, V.card ≤ k + hs.length → 0 ≤ Ψ' w V x z hs k) ∧
    (∀ hs k, V.card + 1 ≤ k + hs.length → 0 ≤ Ψ w V hs k) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro V hV
  have hΨ' : ∀ x ∈ V, ∀ z hs k, V.card ≤ k + hs.length → 0 ≤ Ψ' w V x z hs k := by
    intro x hx z hs k hk
    have hcard : (V.erase x).card + 1 = V.card := Finset.card_erase_add_one hx
    have IH := ih (V.erase x).card (by omega) (V.erase x) rfl
    rcases k with _ | k
    · rw [Ψ'_zero w V x]
      split_ifs
      · exact IH.2 hs 0 (by omega)
      · exact le_rfl
    · rw [Ψ'_succ w V x]
      refine add_nonneg ?_ (Finset.sum_nonneg fun v _ => ?_)
      · split_ifs
        · exact IH.2 hs (k + 1) (by omega)
        · exact le_rfl
      · by_cases hv : v ∈ V.erase x
        · exact mul_nonneg (coef_nonneg w V x v) (IH.1 v hv z hs k (by omega))
        · rw [coef_eq_zero w V hv, zero_mul]
  refine ⟨hΨ', fun hs k hk => ?_⟩
  rcases hs with _ | ⟨h, hs⟩
  · simp only [List.length_nil, add_zero] at hk
    exact le_of_eq (Ψ_nil_eq_zero w V (by omega)).symm
  · simp only [List.length_cons] at hk
    rcases V.eq_empty_or_nonempty with hVe | ⟨x, hx⟩
    · subst hVe; exact Ψ_empty_nonneg w _ k
    · rcases k with _ | k
      · rw [Ψ_cons_zero w V hx]; exact hΨ' x hx _ hs 0 (by omega)
      · rw [Ψ_cons_succ w V hx]
        refine add_nonneg (hΨ' x hx _ hs _ (by omega))
          (Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun u _ => ?_)
        split_ifs
        · exact mul_nonneg (cayleyMat_nonneg w z u)
            (hΨ' x hx _ _ _ (by simp only [List.length_cons]; omega))
        · exact le_rfl

theorem Ψ_nonneg {V : Finset G} {hs : List G} {k : ℕ} (hk : V.card + 1 ≤ k + hs.length) :
    0 ≤ Ψ w V hs k :=
  (nonneg_aux w V.card V rfl).2 hs k hk

theorem Ψ'_nonneg {V : Finset G} {x : G} (hx : x ∈ V) (z : G) {hs : List G} {k : ℕ}
    (hk : V.card ≤ k + hs.length) : 0 ≤ Ψ' w V x z hs k :=
  (nonneg_aux w V.card V rfl).1 x hx z hs k hk

lemma K_eq_sum (r : ℕ) (g : Fin (r + 1) → G) :
    K w r g = ∑ h, Ψ w Finset.univ (List.ofFn g ++ [h]) (Fintype.card G - 1 - r) := by
  rw [K, ← Pser_univ, ← sum_R]
  simp only [Ψ]
  rw [← map_sum]
  congr 1
  simp only [List.map_append, List.prod_append, List.map_ofFn, List.prod_ofFn,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Function.comp_apply,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  ring

/-- **Cayley-walk positivity, nonnegativity half.** `K_r(g) ≥ 0` for every finite group,
every weight function `w : G → ℕ` and every tuple `g`. (No generation hypothesis is needed.) -/
theorem K_nonneg (r : ℕ) (g : Fin (r + 1) → G) : 0 ≤ K w r g := by
  rw [K_eq_sum]
  exact Finset.sum_nonneg fun h _ => Ψ_nonneg w (by simp; omega)

/-! ## One-term lower bounds -/

lemma stay_le (V : Finset G) {x : G} (hx : x ∈ V) (h : G) (hs : List G) (k : ℕ)
    (hk : V.card + 1 ≤ k + (h :: hs).length) :
    Ψ' w V x (x * h) hs k ≤ Ψ w V (h :: hs) k := by
  simp only [List.length_cons] at hk
  rcases k with _ | k
  · exact le_of_eq (Ψ_cons_zero w V hx h hs).symm
  · rw [Ψ_cons_succ w V hx]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun u _ => ?_)
    split_ifs
    · exact mul_nonneg (cayleyMat_nonneg w z u)
        (Ψ'_nonneg w hx _ (by simp only [List.length_cons]; omega))
    · exact le_rfl

lemma exit_le (V : Finset G) {x : G} (hx : x ∈ V) (h : G) (hs : List G) (k : ℕ) {z u : G}
    (hz : z ∈ V) (hu : u ∉ V) (hk : V.card + 1 ≤ k + 1 + (h :: hs).length) :
    cayleyMat w z u * Ψ' w V x z ((u⁻¹ * (x * h)) :: hs) k ≤ Ψ w V (h :: hs) (k + 1) := by
  simp only [List.length_cons] at hk
  rw [Ψ_cons_succ w V hx]
  have hnn : ∀ z' u', 0 ≤ (if z' ∈ V ∧ u' ∉ V then
      cayleyMat w z' u' * Ψ' w V x z' ((u'⁻¹ * (x * h)) :: hs) k else 0) := by
    intro z' u'
    split_ifs
    · exact mul_nonneg (cayleyMat_nonneg w z' u')
        (Ψ'_nonneg w hx _ (by simp only [List.length_cons]; omega))
    · exact le_rfl
  refine le_trans ?_ (le_add_of_nonneg_left (Ψ'_nonneg w hx _ (by omega)))
  calc cayleyMat w z u * Ψ' w V x z ((u⁻¹ * (x * h)) :: hs) k
      = (if z ∈ V ∧ u ∉ V then
          cayleyMat w z u * Ψ' w V x z ((u⁻¹ * (x * h)) :: hs) k else 0) := by
        rw [ite_eq_left ⟨hz, hu⟩]
    _ ≤ ∑ u', (if z ∈ V ∧ u' ∉ V then
          cayleyMat w z u' * Ψ' w V x z ((u'⁻¹ * (x * h)) :: hs) k else 0) :=
        Finset.single_le_sum (f := fun u' => (if z ∈ V ∧ u' ∉ V then
          cayleyMat w z u' * Ψ' w V x z ((u'⁻¹ * (x * h)) :: hs) k else 0))
          (fun u' _ => hnn z u') (Finset.mem_univ u)
    _ ≤ _ := Finset.single_le_sum (f := fun z' => ∑ u', (if z' ∈ V ∧ u' ∉ V then
          cayleyMat w z' u' * Ψ' w V x z' ((u'⁻¹ * (x * h)) :: hs) k else 0))
          (fun z' _ => Finset.sum_nonneg fun u' _ => hnn z' u') (Finset.mem_univ z)

lemma step_terms_nonneg (V : Finset G) (x z : G) (hs : List G) (k : ℕ)
    (hk : (V.erase x).card ≤ k + hs.length) (v : G) :
    0 ≤ (if v = x then 0 else mask V (cayleyMat w) x v) * Ψ' w (V.erase x) v z hs k := by
  by_cases hv : v ∈ V.erase x
  · exact mul_nonneg (coef_nonneg w V x v) (Ψ'_nonneg w hv z hk)
  · rw [coef_eq_zero w V hv, zero_mul]

lemma stay2_le (V : Finset G) {x : G} (hx : x ∈ V) (hs : List G) (k : ℕ)
    (hk : V.card ≤ k + hs.length) : Ψ w (V.erase x) hs k ≤ Ψ' w V x x hs k := by
  have hcard : (V.erase x).card + 1 = V.card := Finset.card_erase_add_one hx
  rcases k with _ | k
  · rw [Ψ'_zero w V x, ite_eq_left rfl]
  · rw [Ψ'_succ w V x, ite_eq_left rfl]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun v _ =>
      step_terms_nonneg w V x x hs k (by omega) v)

lemma step_le (V : Finset G) {x : G} (hx : x ∈ V) {v : G} (hv : v ∈ V.erase x) (z : G)
    (hs : List G) (k : ℕ) (hk : V.card ≤ k + 1 + hs.length) :
    cayleyMat w x v * Ψ' w (V.erase x) v z hs k ≤ Ψ' w V x z hs (k + 1) := by
  have hcard : (V.erase x).card + 1 = V.card := Finset.card_erase_add_one hx
  rw [Ψ'_succ w V x]
  have h0 : 0 ≤ (if x = z then Ψ w (V.erase x) hs (k + 1) else 0) := by
    split_ifs
    · exact Ψ_nonneg w (by omega)
    · exact le_rfl
  refine le_trans ?_ (le_add_of_nonneg_left h0)
  rw [← coef_eq w V hx hv]
  exact Finset.single_le_sum
    (f := fun v => (if v = x then 0 else mask V (cayleyMat w) x v) * Ψ' w (V.erase x) v z hs k)
    (fun v _ => step_terms_nonneg w V x z hs k (by omega) v) (Finset.mem_univ v)

/-! ## Words and the paths they trace -/

/-- The vertices visited by the word `l` read from `c`: `c, c a₁, c a₁ a₂, …`. -/
def pos : G → List G → List G
  | c, [] => [c]
  | c, a :: l => c :: pos (c * a) l

lemma pos_length (c : G) (l : List G) : (pos c l).length = l.length + 1 := by
  induction l generalizing c with
  | nil => rfl
  | cons a l ih => simp [pos, ih]

lemma head_mem_pos (c : G) (l : List G) : c ∈ pos c l := by
  cases l <;> simp [pos]

lemma mem_pos_end (c : G) (l : List G) : c * l.prod ∈ pos c l := by
  induction l generalizing c with
  | nil => simp [pos]
  | cons a l ih =>
    simp only [pos, List.prod_cons, List.mem_cons]
    right; rw [← mul_assoc]; exact ih (c * a)

lemma pos_append_cons (c : G) (l1 : List G) (a : G) (l2 : List G) :
    pos c (l1 ++ a :: l2) = pos c l1 ++ pos (c * l1.prod * a) l2 := by
  induction l1 generalizing c with
  | nil => simp [pos]
  | cons b l1 ih => simp [pos, ih, mul_assoc]

lemma pos_mul (c d : G) (l : List G) : pos (c * d) l = (pos d l).map (c * ·) := by
  induction l generalizing d with
  | nil => simp [pos]
  | cons a l ih => simp [pos, ← ih, mul_assoc]

lemma nodup_pos_iff (c : G) (l : List G) : (pos c l).Nodup ↔ (pos 1 l).Nodup := by
  have h := pos_mul c 1 l
  rw [mul_one] at h
  rw [h]
  exact List.nodup_map_iff (mul_right_injective c)

lemma mem_pos {d p : G} {l : List G} (hp : p ∈ pos d l) :
    ∃ i ≤ l.length, p = d * (l.take i).prod := by
  induction l generalizing d with
  | nil => simp [pos] at hp; exact ⟨0, le_rfl, by simp [hp]⟩
  | cons a l ih =>
    simp only [pos, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨0, Nat.zero_le _, by simp⟩
    · obtain ⟨i, hi, rfl⟩ := ih hp
      exact ⟨i + 1, by simp; omega, by simp [mul_assoc]⟩

lemma pos_drop (d : G) (l : List G) (i : ℕ) (hi : i ≤ l.length) :
    (pos d l).drop i = pos (d * (l.take i).prod) (l.drop i) := by
  induction l generalizing d i with
  | nil => simp at hi; subst hi; simp
  | cons a l ih =>
    rcases i with _ | i
    · simp
    · simp only [List.length_cons] at hi
      simp [pos, ih (d * a) i (by omega), mul_assoc]

/-- Every word can be replaced by a no longer word, over the same letters, with the same
product, whose path is simple. -/
lemma exists_simple (l : List G) (c : G) : ∃ l' : List G, (pos c l').Nodup ∧
    l'.prod = l.prod ∧ l'.length ≤ l.length ∧ ∀ a ∈ l', a ∈ l := by
  induction l generalizing c with
  | nil => exact ⟨[], by simp [pos], rfl, le_rfl, by simp⟩
  | cons a l ih =>
    obtain ⟨l'', hnd, hprod, hlen, hmem⟩ := ih (c * a)
    by_cases hc : c ∈ pos (c * a) l''
    · obtain ⟨i, hi, hci⟩ := mem_pos hc
      refine ⟨l''.drop i, ?_, ?_, ?_, ?_⟩
      · have h := pos_drop (c * a) l'' i hi
        rw [← hci] at h
        rw [← h]
        exact hnd.sublist (List.drop_sublist _ _)
      · have h1 : a * (l''.take i).prod = 1 := by
          have h2 : c * 1 = c * (a * (l''.take i).prod) := by
            rw [mul_one, ← mul_assoc]; exact hci
          exact (mul_left_cancel h2).symm
        rw [List.prod_cons, ← hprod, ← List.prod_take_mul_prod_drop l'' i, ← mul_assoc, h1,
          one_mul]
      · simp only [List.length_drop, List.length_cons]; omega
      · intro b hb; exact List.mem_cons_of_mem _ (hmem b (List.mem_of_mem_drop hb))
    · refine ⟨a :: l'', ?_, ?_, ?_, ?_⟩
      · simp only [pos, List.nodup_cons]; exact ⟨hc, hnd⟩
      · simp [hprod]
      · simp only [List.length_cons]; omega
      · intro b hb
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem b hb)

/-- The first exit of the path of `l` from `V`. -/
lemma first_exit (V : Finset G) (l : List G) (c : G) (hc : c ∈ V) :
    (∀ p ∈ pos c l, p ∈ V) ∨ ∃ l1 a l2, l = l1 ++ a :: l2 ∧ (∀ p ∈ pos c l1, p ∈ V) ∧
      c * l1.prod * a ∉ V := by
  induction l generalizing c with
  | nil =>
    left; intro p hp; simp [pos] at hp; rw [hp]; exact hc
  | cons a l ih =>
    by_cases hca : c * a ∈ V
    · rcases ih (c * a) hca with h | ⟨l1, b, l2, rfl, h1, h2⟩
      · left; intro p hp
        simp only [pos, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact hc
        · exact h p hp
      · right; refine ⟨a :: l1, b, l2, rfl, ?_, ?_⟩
        · intro p hp
          simp only [pos, List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact hc
          · exact h1 p hp
        · simpa [mul_assoc] using h2
    · right
      exact ⟨[], a, l, rfl, by intro p hp; simp [pos] at hp; rw [hp]; exact hc,
        by simpa using hca⟩

/-- **Following a simple path** inside `V` bounds `Ψ'` below by the path weight times the
`Ψ` of the remaining vertex set. -/
lemma path_le (l : List G) : ∀ (V : Finset G) (c : G) (hs : List G) (k : ℕ),
    (pos c l).Nodup → (∀ p ∈ pos c l, p ∈ V) → V.card ≤ k + hs.length → l.length ≤ k →
    (l.map fun a => (w a : ℤ)).prod * Ψ w (V \ (pos c l).toFinset) hs (k - l.length) ≤
      Ψ' w V c (c * l.prod) hs k := by
  induction l with
  | nil =>
    intro V c hs k _ hV hk _
    have hc : c ∈ V := hV c (by simp [pos])
    have hset : V \ (pos c []).toFinset = V.erase c := by
      ext p; simp [pos, Finset.mem_erase, and_comm]
    simp only [List.map_nil, List.prod_nil, one_mul, List.length_nil, Nat.sub_zero, mul_one,
      hset]
    exact stay2_le w V hc hs k hk
  | cons a l ih =>
    intro V c hs k hnd hV hk hlen
    simp only [pos, List.nodup_cons] at hnd
    have hc : c ∈ V := hV c (by simp [pos])
    have hV' : ∀ p ∈ pos (c * a) l, p ∈ V.erase c := fun p hp =>
      Finset.mem_erase.2 ⟨fun h => hnd.1 (h ▸ hp), hV p (by simp [pos, hp])⟩
    have hca : c * a ∈ V.erase c := hV' _ (head_mem_pos _ _)
    simp only [List.length_cons] at hlen
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hcard := Finset.card_erase_add_one hc
    have IH := ih (V.erase c) (c * a) hs k hnd.2 hV' (by omega) (by omega)
    have hset : V \ (pos c (a :: l)).toFinset = V.erase c \ (pos (c * a) l).toFinset := by
      ext p; simp only [pos, Finset.mem_sdiff, List.mem_toFinset, List.mem_cons,
        Finset.mem_erase]; tauto
    have hA : cayleyMat w c (c * a) = (w a : ℤ) := by simp [cayleyMat]
    have hstep := step_le w V hc hca (c * a * l.prod) hs k (by omega)
    rw [hA] at hstep
    have e : c * (a :: l).prod = c * a * l.prod := by simp [mul_assoc]
    rw [e, hset, List.map_cons, List.prod_cons, List.length_cons,
      show k + 1 - (l.length + 1) = k - l.length by omega, mul_assoc]
    calc (w a : ℤ) * ((l.map fun a => (w a : ℤ)).prod *
          Ψ w (V.erase c \ (pos (c * a) l).toFinset) hs (k - l.length))
        ≤ (w a : ℤ) * Ψ' w (V.erase c) (c * a) (c * a * l.prod) hs k :=
          mul_le_mul_of_nonneg_left IH (by positivity)
      _ ≤ Ψ' w V c (c * a * l.prod) hs (k + 1) := hstep

/-! ## Strict positivity -/

/-- If the support of `w` generates `G`, every nonempty proper `V` has an out-edge. -/
lemma exists_exit (hS : Subgroup.closure {a : G | 0 < w a} = ⊤) (V : Finset G)
    (hne : V.Nonempty) (hV : V ≠ Finset.univ) : ∃ z ∈ V, ∃ u ∉ V, 0 < w (z⁻¹ * u) := by
  by_contra hcon
  push Not at hcon
  have hstab : ∀ a, 0 < w a → ∀ z ∈ V, z * a ∈ V := by
    intro a ha z hz
    by_contra h
    have := hcon z hz (z * a) h
    simp at this; omega
  let H : Subgroup G :=
    { carrier := {g | ∀ z ∈ V, z * g ∈ V}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb z hz
        rw [← mul_assoc]; exact hb _ (ha z hz)
      inv_mem' := by
        intro a ha z hz
        have himg : V.image (· * a) = V :=
          Finset.eq_of_subset_of_card_le
            (fun p hp => by
              obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hp
              exact ha z' hz')
            (by rw [Finset.card_image_of_injective _ (mul_left_injective a)])
        rw [← himg] at hz
        obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hz
        simpa using hz' }
  have hle : Subgroup.closure {a : G | 0 < w a} ≤ H :=
    (Subgroup.closure_le H).2 (fun a ha z hz => hstab a ha z hz)
  rw [hS] at hle
  apply hV
  rw [Finset.eq_univ_iff_forall]
  intro u
  obtain ⟨z, hz⟩ := hne
  have := hle (Subgroup.mem_top (z⁻¹ * u)) z hz
  simpa using this

/-- The positivity induction. `ls` is the list of words still to be processed (each tracing a
simple path); the last factor `R_h` stands for the factor `1/(1 - dt) = ∑_h R_h`. -/
theorem pos_aux (hgen : ∀ V : Finset G, V.Nonempty → V ≠ Finset.univ →
      ∃ z ∈ V, ∃ u ∉ V, 0 < w (z⁻¹ * u)) (m : ℕ) :
    ∀ (V : Finset G), V.card = m → ∀ (ls : List (List G)) (k : ℕ),
      (∀ l ∈ ls, (pos 1 l).Nodup ∧ ∀ a ∈ l, 0 < w a) →
      k + ls.length = V.card → ls.length + (ls.map List.length).sum ≤ V.card →
      (ls ≠ [] ∨ V ≠ Finset.univ) → ∃ h, 0 < Ψ w V (ls.map List.prod ++ [h]) k := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro V hV ls k hls hk hsum hne
  rcases ls with _ | ⟨l, rest⟩
  · simp only [List.length_nil, add_zero] at hk
    simp only [List.map_nil, List.nil_append]
    rcases V.eq_empty_or_nonempty with hVe | hVne
    · subst hVe
      simp only [Finset.card_empty] at hk
      subst hk
      refine ⟨1, ?_⟩
      rw [Ψ, Pser_empty, one_mul, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, R, PowerSeries.coeff_mk, pow_zero, Matrix.one_apply_eq]
      norm_num
    · have hVu : V ≠ Finset.univ := by simpa using hne
      obtain ⟨z, hz, u, hu, hwu⟩ := hgen V hVne hVu
      have hcard := Finset.card_erase_add_one hz
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hzu : V.erase z ≠ Finset.univ := fun h => by
        have := Finset.mem_univ z
        rw [← h] at this
        simp at this
      obtain ⟨h', hpos⟩ := ih (V.erase z).card (by omega) (V.erase z) rfl [] k'
        (by simp) (by simp; omega) (by simp) (Or.inr hzu)
      simp only [List.map_nil, List.nil_append] at hpos
      refine ⟨z⁻¹ * u * h', ?_⟩
      have e : u⁻¹ * (z * (z⁻¹ * u * h')) = h' := by group
      have h1 := exit_le w V hz (z⁻¹ * u * h') [] k' hz hu (by simp; omega)
      rw [e] at h1
      have h2 := stay2_le w V hz [h'] k' (by simp; omega)
      have hA : 0 < cayleyMat w z u := by simp [cayleyMat]; exact hwu
      calc 0 < cayleyMat w z u * Ψ w (V.erase z) [h'] k' := mul_pos hA hpos
        _ ≤ cayleyMat w z u * Ψ' w V z z [h'] k' := mul_le_mul_of_nonneg_left h2 hA.le
        _ ≤ _ := h1
  · simp only [List.length_cons, List.map_cons, List.sum_cons] at hk hsum
    obtain ⟨hl_nd, hl_pos⟩ := hls l List.mem_cons_self
    have hrest : ∀ l' ∈ rest, (pos 1 l').Nodup ∧ ∀ a ∈ l', 0 < w a :=
      fun l' hl' => hls l' (List.mem_cons_of_mem _ hl')
    obtain ⟨x, hx⟩ : V.Nonempty := Finset.card_pos.1 (by omega)
    have hndx : (pos x l).Nodup := (nodup_pos_iff x l).2 hl_nd
    simp only [List.map_cons, List.cons_append]
    rcases first_exit V l x hx with hall | ⟨l1, a, l2, rfl, h1, h2⟩
    · -- the whole path stays in `V`
      have hsub : (pos x l).toFinset ⊆ V := fun p hp => hall p (List.mem_toFinset.1 hp)
      have hcardsub : (pos x l).toFinset.card = l.length + 1 := by
        rw [List.toFinset_card_of_nodup hndx, pos_length]
      have hle := Finset.card_le_card hsub
      have hcardV' : (V \ (pos x l).toFinset).card = V.card - (l.length + 1) := by
        rw [Finset.card_sdiff_of_subset hsub, hcardsub]
      have hV'u : V \ (pos x l).toFinset ≠ Finset.univ := fun h => by
        have := Finset.mem_univ x
        rw [← h] at this
        simp only [Finset.mem_sdiff, List.mem_toFinset] at this
        exact this.2 (head_mem_pos x l)
      obtain ⟨h, hpos⟩ := ih (V \ (pos x l).toFinset).card (by omega) (V \ (pos x l).toFinset)
        rfl rest (k - l.length) hrest (by omega) (by omega) (Or.inr hV'u)
      refine ⟨h, ?_⟩
      have hP := path_le w l V x (rest.map List.prod ++ [h]) k hndx hall
        (by simp; omega) (by omega)
      have hS := stay_le w V hx l.prod (rest.map List.prod ++ [h]) k (by simp; omega)
      have hw : 0 < (l.map fun a => (w a : ℤ)).prod := List.prod_pos (by
        intro b hb
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
        exact_mod_cast hl_pos a ha)
      calc 0 < (l.map fun a => (w a : ℤ)).prod *
            Ψ w (V \ (pos x l).toFinset) (rest.map List.prod ++ [h]) (k - l.length) :=
            mul_pos hw hpos
        _ ≤ _ := hP
        _ ≤ _ := hS
    · -- the path leaves `V` along the edge `x l1 → x l1 a`
      have hsplit := pos_append_cons x l1 a l2
      rw [hsplit, List.nodup_append] at hndx
      have hnd1 : (pos x l1).Nodup := hndx.1
      have hnd2 : (pos 1 l2).Nodup := (nodup_pos_iff _ l2).1 hndx.2.1
      have hz : x * l1.prod ∈ V := h1 _ (mem_pos_end x l1)
      have hsub : (pos x l1).toFinset ⊆ V := fun p hp => h1 p (List.mem_toFinset.1 hp)
      have hcardsub : (pos x l1).toFinset.card = l1.length + 1 := by
        rw [List.toFinset_card_of_nodup hnd1, pos_length]
      have hle := Finset.card_le_card hsub
      have hcardV' : (V \ (pos x l1).toFinset).card = V.card - (l1.length + 1) := by
        rw [Finset.card_sdiff_of_subset hsub, hcardsub]
      simp only [List.length_append, List.length_cons] at hsum
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hls' : ∀ l' ∈ l2 :: rest, (pos 1 l').Nodup ∧ ∀ a ∈ l', 0 < w a := by
        intro l' hl'
        simp only [List.mem_cons] at hl'
        rcases hl' with rfl | hl'
        · exact ⟨hnd2, fun b hb => hl_pos b (by simp [hb])⟩
        · exact hrest l' hl'
      obtain ⟨h, hpos⟩ := ih (V \ (pos x l1).toFinset).card (by omega)
        (V \ (pos x l1).toFinset) rfl (l2 :: rest) (k' - l1.length) hls'
        (by simp; omega) (by simp; omega) (Or.inl (List.cons_ne_nil _ _))
      simp only [List.map_cons, List.cons_append] at hpos
      refine ⟨h, ?_⟩
      have hP := path_le w l1 V x (l2.prod :: (rest.map List.prod ++ [h])) k' hnd1 h1
        (by simp; omega) (by omega)
      have hE := exit_le w V hx (l1 ++ a :: l2).prod (rest.map List.prod ++ [h]) k' hz h2
        (by simp; omega)
      have e : (x * l1.prod * a)⁻¹ * (x * (l1 ++ a :: l2).prod) = l2.prod := by
        simp only [List.prod_append, List.prod_cons]; group
      rw [e] at hE
      have hA : cayleyMat w (x * l1.prod) (x * l1.prod * a) = (w a : ℤ) := by
        simp [cayleyMat, mul_assoc]
      rw [hA] at hE
      have hwa : (0 : ℤ) < w a := by exact_mod_cast hl_pos a (by simp)
      have hw : 0 < (l1.map fun a => (w a : ℤ)).prod := List.prod_pos (by
        intro b hb
        obtain ⟨a', ha', rfl⟩ := List.mem_map.1 hb
        exact_mod_cast hl_pos a' (by simp [ha']))
      calc (0 : ℤ) < (w a : ℤ) * ((l1.map fun a => (w a : ℤ)).prod *
            Ψ w (V \ (pos x l1).toFinset) (l2.prod :: (rest.map List.prod ++ [h]))
              (k' - l1.length)) := mul_pos hwa (mul_pos hw hpos)
        _ ≤ (w a : ℤ) * Ψ' w V x (x * l1.prod) (l2.prod :: (rest.map List.prod ++ [h])) k' :=
            mul_le_mul_of_nonneg_left hP hwa.le
        _ ≤ _ := hE

/-- **Cayley-walk positivity, strict half.** Suppose the support of `w` generates `G`, and each
`g_i` is the product of a word `l_i` over the support of `w`, with
`r + ∑_i |l_i| ≤ n - 1`. Then `K_r(g) > 0`. Taking `l_i` a shortest word gives the
hypothesis `r + ∑_i dist(e, g_i) ≤ n - 1`. -/
theorem K_pos (hS : Subgroup.closure {a : G | 0 < w a} = ⊤) (r : ℕ) (g : Fin (r + 1) → G)
    (l : Fin (r + 1) → List G) (hl : ∀ i, (∀ a ∈ l i, 0 < w a) ∧ (l i).prod = g i)
    (hlen : r + ∑ i, (l i).length ≤ Fintype.card G - 1) : 0 < K w r g := by
  choose l' hl'nd hl'prod hl'len hl'mem using fun i => exists_simple (l i) 1
  have hgls : List.ofFn g = (List.ofFn l').map List.prod := by
    rw [List.map_ofFn]
    congr 1
    funext i
    simp [hl'prod, (hl i).2]
  have hsum_le : ((List.ofFn l').map List.length).sum ≤ ∑ i, (l i).length := by
    rw [List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_le_sum fun i _ => hl'len i
  have hcardpos : 0 < Fintype.card G := Fintype.card_pos
  obtain ⟨h, hpos⟩ := pos_aux w (exists_exit w hS) _ Finset.univ rfl (List.ofFn l')
    (Fintype.card G - 1 - r)
    (by
      intro l0 hl0
      rw [List.mem_ofFn] at hl0
      obtain ⟨i, rfl⟩ := hl0
      exact ⟨hl'nd i, fun a ha => (hl i).1 a (hl'mem i a ha)⟩)
    (by simp only [List.length_ofFn, Finset.card_univ]; omega)
    (by simp only [List.length_ofFn, Finset.card_univ]; omega)
    (Or.inl (by simp))
  rw [K_eq_sum]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun h' _ => Ψ_nonneg w (by simp; omega))
    (Finset.mem_univ h))
  rw [hgls]
  exact hpos

end Cerny.Multiscale.CayleyWalk
