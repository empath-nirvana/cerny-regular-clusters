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

public import Cerny.RegularClusters.Support.CayleyWalkHigher
public import Cerny.RegularClusters.Support.GroupCharpoly

@[expose] public section

/-!
# Regular clusters: Cayley-walk positivity in the paper's form

Source: the paper *Regular clusters and the Černý bound: a proof by returns, free slots and adjugates*, §2.

The Cayley multigraph is given by generator weights `w : G → ℕ` (`w g` = the number of free
letters `a` with `φ(a) = g`), `A = cayleyMat w`, `d = ∑ w` (`dW`).

* **(2.1)** `charpolyRev_cayley_pV`: `det(I − tA) = (1 − dt) · p(t)`, `p = det(I − tA|_V)`
  (`pV`), with `A|_V` written in the coordinates `(u_x)_{x ≠ 1}` of a zero-sum row
  (`GroupDubucCH.red`).
* **Lemma 2.1** in the paper's form `K_{q,N} = [t^N] p(t) ∏ R_{g_i}` (`Kpaper`):
  `lemma_2_1_nonneg`, `lemma_2_1_pos_iff`. Lean's proof (`KN_nonneg`, `KN_pos_iff` in
  `Support/CayleyWalkHigher.lean`) works with `det(I − tA)·(1 − dt)⁻¹`; the bridge is
  `Kpaper_eq_KN`.
-/

namespace Cerny.RegularClusters

open Polynomial Cerny.Multiscale.CayleyWalk

section Cayley

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (w : G → ℕ)

/-- The total weight `d = ∑_a w a` (the number of free letters). -/
def dW : ℤ := ∑ a, (w a : ℤ)

omit [DecidableEq G] in
theorem cayleyMat_row_sum (x : G) : ∑ y, cayleyMat w x y = dW w := by
  simp only [cayleyMat, dW]
  exact Fintype.sum_equiv (Equiv.mulLeft x⁻¹) _ _ (fun y => rfl)

/-- `p(t) = det(I − tA|_V)` (2.1), with `A|_V` in the coordinates `(u_x)_{x ≠ 1}` of a zero-sum
row `u` (`GroupDubucCH.red`). -/
noncomputable def pV : ℤ[X] :=
  Matrix.charpolyRev (Cerny.Multiscale.GroupDubucCH.red (1 : G) (cayleyMat w))

theorem reverse_X_sub_C (s : ℤ) : (X - C s).reverse = 1 - C s * X := by
  ext n
  rw [coeff_reverse, natDegree_X_sub_C]
  rcases n with _ | _ | n
  · rw [revAt_le (by omega)]
    simp only [coeff_sub, coeff_X, coeff_C, coeff_one, coeff_C_mul]
    norm_num
  · rw [revAt_le (by omega)]
    simp only [coeff_sub, coeff_X, coeff_C, coeff_one, coeff_C_mul]
    norm_num
  · rw [revAt_eq_self_of_lt (by omega)]
    simp only [coeff_sub, coeff_X, coeff_C, coeff_one, coeff_C_mul]
    simp

/-- **(2.1)**: `det(I − tA) = (1 − dt) · det(I − tA|_V)`. -/
theorem charpolyRev_cayley_pV : Matrix.charpolyRev (cayleyMat w) = (1 - C (dW w) * X) * pV w := by
  rw [← Matrix.reverse_charpoly, Cerny.Multiscale.GroupDubucCH.charpoly_eq_mul_red
    (o := (1 : G)) (cayleyMat_row_sum w), reverse_mul_of_domain, reverse_X_sub_C, pV,
    ← Matrix.reverse_charpoly]

theorem one_sub_mul_geomSer (d : ℤ) :
    ((1 - C d * X : ℤ[X]) : PowerSeries ℤ) * geomSer d = 1 := by
  ext n
  simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_X, sub_mul, one_mul, map_sub]
  rcases n with _ | n
  · simp [geomSer]
  · rw [mul_comm (PowerSeries.C d), mul_assoc, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_C_mul]
    simp only [geomSer, PowerSeries.coeff_mk, pow_succ, PowerSeries.coeff_one]
    simp [mul_comm]

/-- `K_{q,N}(g_0, …, g_q) = [t^N] p(t) ∏ R_{g_i}(t)` (2.2), with `p = det(I − tA|_V)`. -/
noncomputable def Kpaper (q N : ℕ) (g : Fin (q + 1) → G) : ℤ :=
  PowerSeries.coeff N ((pV w : PowerSeries ℤ) * ∏ i, R w (g i))

theorem Kpaper_eq_KN (q N : ℕ) (g : Fin (q + 1) → G) : Kpaper w q N g = KN w q N g := by
  rw [Kpaper, KN, charpolyRev_cayley_pV, Polynomial.coe_mul, mul_comm ((1 - C (dW w) * X : ℤ[X]) :
    PowerSeries ℤ), mul_assoc (pV w : PowerSeries ℤ), ← dW, one_sub_mul_geomSer, mul_one]

/-- **Lemma 2.1 (Cayley-walk positivity)**, nonnegativity: `K_{q,N} ≥ 0` for `N ≥ m − 1 − q`.
Generator weights `w` (`w g` = number of free letters `a` with `φ(a) = g`). From `KN_nonneg`. -/
theorem lemma_2_1_nonneg (q N : ℕ) (g : Fin (q + 1) → G) (hN : Fintype.card G ≤ N + q + 1) :
    0 ≤ Kpaper w q N g := by
  rw [Kpaper_eq_KN]; exact KN_nonneg w q N g hN

/-- **Lemma 2.1**, exact support: if the support of `w` generates `G` and some weight is
positive, then for `N ≥ m − 1 − q`, `K_{q,N}(g) > 0` iff the `g_i` are products of words over
the support of total length at most `N` (i.e. `∑ ℓ(g_i) ≤ N`). From `KN_pos_iff`. -/
theorem lemma_2_1_pos_iff (hS : Subgroup.closure {a : G | 0 < w a} = ⊤) {b : G} (hb : 0 < w b)
    (q N : ℕ) (g : Fin (q + 1) → G) (hN : Fintype.card G ≤ N + q + 1) :
    0 < Kpaper w q N g ↔ ∃ l : Fin (q + 1) → List G,
      (∀ i, (∀ a ∈ l i, 0 < w a) ∧ (l i).prod = g i) ∧ ∑ i, (l i).length ≤ N := by
  rw [Kpaper_eq_KN]; exact KN_pos_iff w hS hb q N g hN

end Cayley

end Cerny.RegularClusters
