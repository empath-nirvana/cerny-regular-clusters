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

public import Cerny.RegularClusters.Cayley
public import Cerny.RegularClusters.Paths

@[expose] public section

/-!
# Regular clusters: the proof of Lemma 2.1 in the paper's form

Source: the paper *Regular clusters and the Černý bound: a proof by returns, free slots and adjugates*, §2. Generator weights
`w : G → ℕ`, `A = cayleyMat w`, `d = dW w`, `D_U = Pser w U`, `R_g = R w g`.

* `HUw`: `H_U(g_1, …, g_k; N) = [t^N] D_U(t)/(1 − dt) ∏ R_{g_i}(t)`, for every `U ⊆ G`.
* `HU_nonneg` (`N ≥ |U| − k`), `HU_pos` and `exists_words_of_HU_ne_zero` (for `k ≥ 1`,
  `H_U > 0` iff `∑ ℓ(g_i) ≤ N`): the paper's auxiliary statement for all `U`. Lean's induction is
  the `Ψ`/`Pser` induction of `Support/CayleyWalkPositivity.lean` (`Ψ_nonneg`, `pos_aux_ge`), which deletes one vertex at a time
  as the paper does.
* `HU_nil`: `H_U(; N) = d^{N − |U|} det(dI − A_U)`, with `A_U` the principal submatrix (`AU`).
* `det_pos`: `det(dI − A_U) > 0` for every proper `U`. Lean derives it from `pos_aux_ge` with an
  empty list through `HU_nil`; the paper uses a spectral-radius bound instead.
* `Pser_mul_walkSer_eq_sum_paths`: identity (2.4) for the Cayley multigraph, walk-series form.
* `first_exit_paths`: the first-exit identity (2.5), from `walkSer_split` and (2.4).
-/

namespace Cerny.RegularClusters
open Polynomial Cerny.Multiscale.CayleyWalk
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (w : G → ℕ)

/-- The principal submatrix `A_U` on the subtype `U`. -/
def AU (U : Finset G) : Matrix U U ℤ := (cayleyMat w).submatrix (↑) (↑)

/-- `det(I − tA_U)` computed on the padded matrix equals the one on the principal submatrix. -/
theorem charpolyRev_mask (U : Finset G) :
    Matrix.charpolyRev (mask U (cayleyMat w)) = Matrix.charpolyRev (AU w U) := by
  have hMe : ∀ i j, (1 - (X : ℤ[X]) • (mask U (cayleyMat w)).map C) i j =
      (if i = j then 1 else 0) - X * C (if i ∈ U ∧ j ∈ U then cayleyMat w i j else 0) := by
    intro i j
    rw [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    rfl
  rw [Matrix.charpolyRev, Matrix.charpolyRev,
    Matrix.twoBlockTriangular_det _ (fun i => i ∈ U) (fun i hi j hj => by
      have hij : i ≠ j := fun e => hi (e ▸ hj)
      rw [hMe, ite_eq_right hij, ite_eq_right (fun h => hi h.1), map_zero, mul_zero, sub_zero])]
  have h2 : (Matrix.toSquareBlockProp (1 - (X : ℤ[X]) • (mask U (cayleyMat w)).map C)
      fun i => ¬ i ∈ U) = 1 := by
    refine Matrix.ext fun i j => ?_
    have hn : ¬ ((i : G) ∈ U ∧ (j : G) ∈ U) := fun h => i.2 h.1
    rw [Matrix.toSquareBlockProp, Matrix.toBlock_apply, hMe, ite_eq_right hn, map_zero, mul_zero,
      sub_zero, Matrix.one_apply]
    by_cases hij : i = j
    · rw [ite_eq_left hij, ite_eq_left (congrArg Subtype.val hij)]
    · rw [ite_eq_right hij, ite_eq_right (fun e => hij (Subtype.ext e))]
  have h1 : (Matrix.toSquareBlockProp (1 - (X : ℤ[X]) • (mask U (cayleyMat w)).map C)
      fun i => i ∈ U) = 1 - (X : ℤ[X]) • (AU w U).map C := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.toSquareBlockProp, Matrix.toBlock_apply, hMe,
      ite_eq_left (show (i : G) ∈ U ∧ (j : G) ∈ U from ⟨i.2, j.2⟩), Matrix.sub_apply,
      Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    have hA : AU w U i j = cayleyMat w i j := rfl
    rw [hA]
    by_cases hij : i = j
    · rw [ite_eq_left hij, ite_eq_left (congrArg Subtype.val hij)]
    · rw [ite_eq_right hij, ite_eq_right (fun e => hij (Subtype.ext e))]
  rw [h2, Matrix.det_one, mul_one, h1]
  convert rfl
/-- `H_U(g_1, …, g_k; N) = [t^N] D_U(t)/(1 − dt) · ∏ R_{g_i}(t)` (p. 4). -/
noncomputable def HUw (U : Finset G) (k : ℕ) (g : Fin k → G) (N : ℕ) : ℤ :=
  PowerSeries.coeff N (Pser w U * geomSer (dW w) * ∏ i, R w (g i))

theorem HU_eq_sum (U : Finset G) (k : ℕ) (g : Fin k → G) (N : ℕ) :
    HUw w U k g N = ∑ h, Ψ w U (List.ofFn g ++ [h]) N := by
  rw [HUw, dW, ← sum_R]
  simp only [Ψ]
  rw [← map_sum]
  congr 1
  simp only [List.map_append, List.prod_append, List.map_ofFn, List.prod_ofFn,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Function.comp_apply,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  ring

/-- **`H_U ≥ 0`** for `N ≥ |U| − k` (p. 4), any `U`. Lean's proof is the induction
`Ψ_nonneg`, the same induction on `|U|` as the paper's. -/
theorem HU_nonneg (U : Finset G) (k : ℕ) (g : Fin k → G) (N : ℕ) (hN : U.card ≤ N + k) :
    0 ≤ HUw w U k g N := by
  rw [HU_eq_sum]
  exact Finset.sum_nonneg fun h _ => Ψ_nonneg w (by simp; omega)

/-- **`H_U > 0` when the lengths fit** (p. 4, step 4), any `U`, `k ≥ 1`: if the `g_i` are products
of words over the support of total length at most `N`, and `N ≥ |U| − k`, then `H_U > 0`. -/
theorem HU_pos (hS : Subgroup.closure {a : G | 0 < w a} = ⊤) {b : G} (hb : 0 < w b)
    (U : Finset G) (k : ℕ) (hk : 0 < k) (g : Fin k → G) (N : ℕ) (hN : U.card ≤ N + k)
    (l : Fin k → List G) (hl : ∀ i, (∀ a ∈ l i, 0 < w a) ∧ (l i).prod = g i)
    (hlen : ∑ i, (l i).length ≤ N) : 0 < HUw w U k g N := by
  choose l' hl'nd hl'prod hl'len hl'mem using fun i => exists_simple (l i) 1
  have hgls : List.ofFn g = (List.ofFn l').map List.prod := by
    rw [List.map_ofFn]
    congr 1
    funext i
    simp [hl'prod, (hl i).2]
  have hsum_le : ((List.ofFn l').map List.length).sum ≤ ∑ i, (l i).length := by
    rw [List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_le_sum fun i _ => hl'len i
  obtain ⟨h, hpos⟩ := pos_aux_ge w (exists_exit w hS) hb _ U rfl (List.ofFn l') N
    (by
      intro l0 hl0
      rw [List.mem_ofFn] at hl0
      obtain ⟨i, rfl⟩ := hl0
      exact ⟨hl'nd i, fun a ha => (hl i).1 a (hl'mem i a ha)⟩)
    (by simp only [List.length_ofFn]; omega)
    (by omega)
    (Or.inl (by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp))
  rw [HU_eq_sum]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun h' _ => Ψ_nonneg w (by simp; omega))
    (Finset.mem_univ h))
  rw [hgls]
  exact hpos

/-- **Converse** (p. 4, step 4): if `H_U ≠ 0` then the `g_i` are products of words over the support
of total length at most `N` (any `U`, no index hypothesis). -/
theorem exists_words_of_HU_ne_zero (U : Finset G) (k : ℕ) (g : Fin k → G) (N : ℕ)
    (hK : HUw w U k g N ≠ 0) :
    ∃ l : Fin k → List G, (∀ i, (∀ a ∈ l i, 0 < w a) ∧ (l i).prod = g i) ∧
      ∑ i, (l i).length ≤ N := by
  by_cases hz : ∃ i, ∀ j, PowerSeries.coeff j (R w (g i)) = 0
  · obtain ⟨i, hi⟩ := hz
    have h0 : R w (g i) = 0 := PowerSeries.ext fun j => by simpa using hi j
    exact absurd (by rw [HUw, Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero, map_zero])
      hK
  push Not at hz
  classical
  let D : Fin k → ℕ := fun i => Nat.find (hz i)
  have hword : ∀ i, ∃ l : List G, (∀ a ∈ l, 0 < w a) ∧ l.prod = g i ∧ l.length = D i :=
    fun i => word_of_coeff_ne_zero w (D i) (g i) (Nat.find_spec (hz i))
  choose l hl hprod hlen using hword
  refine ⟨l, fun i => ⟨hl i, hprod i⟩, ?_⟩
  by_contra hN
  push Not at hN
  apply hK
  have hdvd : ∀ i, (PowerSeries.X : PowerSeries ℤ) ^ D i ∣ R w (g i) := fun i =>
    PowerSeries.X_pow_dvd_iff.2 fun j hj => by
      by_contra hne
      exact Nat.find_min (hz i) hj hne
  have hprodvd : (PowerSeries.X : PowerSeries ℤ) ^ (∑ i, D i) ∣ ∏ i, R w (g i) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => hdvd i
  obtain ⟨Q, hQ⟩ := hprodvd
  have hS : ∑ i, D i = ∑ i, (l i).length := Finset.sum_congr rfl fun i _ => (hlen i).symm
  rw [HUw, hQ, mul_left_comm, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]

/-- `[t^N] P(t)/(1 − dt) = d^{N − c} · χ(d)` when `P = reverse χ`, `deg χ = c ≤ N`. -/
theorem coeff_reverse_mul_geomSer (χ : ℤ[X]) (d : ℤ) {N : ℕ} (hN : χ.natDegree ≤ N) :
    PowerSeries.coeff N ((χ.reverse : PowerSeries ℤ) * geomSer d) =
      d ^ (N - χ.natDegree) * χ.eval d := by
  set c := χ.natDegree
  have hc : ∀ j, χ.reverse.coeff j = if j ≤ c then χ.coeff (c - j) else 0 := by
    intro j
    rw [coeff_reverse]
    split_ifs with hj
    · rw [revAt_le hj]
    · rw [revAt_eq_self_of_lt (by omega)]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Polynomial.coeff_coe, geomSer, PowerSeries.coeff_mk]
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (show c + 1 ≤ N + 1 by omega))]
  · rw [← Finset.sum_range_reflect, eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [hc, ite_eq_left (by omega), show c - (c + 1 - 1 - i) = i by omega,
      show N - (c + 1 - 1 - i) = (N - c) + i by omega, pow_add]
    ring
  · intro j _ hj
    rw [Finset.mem_range] at hj
    rw [hc, ite_eq_right (by omega), zero_mul]

/-- **Empty-list formula** (p. 4): `H_U(; N) = d^{N − |U|} · det(dI − A_U)` for `N ≥ |U|`. -/
theorem HU_nil (U : Finset G) (g : Fin 0 → G) {N : ℕ} (hN : U.card ≤ N) :
    HUw w U 0 g N = dW w ^ (N - U.card) * (Matrix.scalar U (dW w) - AU w U).det := by
  have hdeg : (AU w U).charpoly.natDegree = U.card := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_coe]
  rw [HUw, Finset.univ_eq_empty, Finset.prod_empty, mul_one, Pser, ← coe_charpolyRev,
    charpolyRev_mask, ← Matrix.reverse_charpoly, coeff_reverse_mul_geomSer _ _ (by omega),
    hdeg, Matrix.eval_charpoly]

/-- **Boundary case** (p. 4–5): `det(dI − A_U) > 0` for every proper `U` (for `U = ∅` it is
`1`), when the support of `w` generates `G`. Lean derives it from the positivity induction
(`pos_aux_ge` with an empty list: a walk leaves every proper `U`) through `HU_nil`, not from
the paper's spectral-radius argument. -/
theorem det_pos (hS : Subgroup.closure {a : G | 0 < w a} = ⊤) {b : G} (hb : 0 < w b)
    (U : Finset G) (hU : U ≠ Finset.univ) :
    0 < (Matrix.scalar U (dW w) - AU w U).det := by
  obtain ⟨h, hpos⟩ := pos_aux_ge w (exists_exit w hS) hb _ U rfl [] U.card (by simp)
    (by simp) (by simp) (Or.inr hU)
  have hH : 0 < HUw w U 0 Fin.elim0 U.card := by
    rw [HU_eq_sum]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun h' _ => Ψ_nonneg w (by simp))
      (Finset.mem_univ h))
    simpa using hpos
  rwa [HU_nil w U _ le_rfl, Nat.sub_self, pow_zero, one_mul] at hH

theorem MtS_eq_resM (U : Finset G) : MtS (cayleyMat w) U = resM (mask U (cayleyMat w)) := by
  refine Matrix.ext fun i j => ?_
  simp only [MtS, Mt, maskW, mask, resM, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_sub, Polynomial.coe_mul,
    Polynomial.coe_X, Polynomial.coe_C]
  split_ifs <;> simp

theorem walkSer_mask_eq_inv (U : Finset G) :
    walkSer (mask U (cayleyMat w)) = (MtS (cayleyMat w) U)⁻¹ := by
  rw [MtS_eq_resM]
  exact (Matrix.inv_eq_left_inv (walkSer_mul_resM _)).symm

theorem Pser_eq_Dt (U : Finset G) : Pser w U = (Dt (cayleyMat w) U : PowerSeries ℤ) := by
  rw [Pser, ← MtS_eq_resM, MtS, ← RingHom.map_det]; rfl

/-- **Identity (2.4) for the Cayley multigraph**, walk-series form:
`D_U(t) (I − tA_U)⁻¹_{py} = ∑_π t^{|π|} weight(π) D_{U∖V(π)}(t)`. -/
theorem Pser_mul_walkSer_eq_sum_paths (U : Finset G) {p : G} (hp : p ∈ U) (y : G) :
    Pser w U * walkSer (mask U (cayleyMat w)) p y =
      ∑ l ∈ paths U p y, (term (cayleyMat w) U l : PowerSeries ℤ) := by
  rw [Pser_eq_Dt, walkSer_mask_eq_inv]
  exact det_mul_inv_eq_sum_paths (cayleyMat w) U hp y

/-- **The first-exit identity (2.5)**, weighted form: for `p ∈ U`,
`D_U(t) R_{p⁻¹y}(t) = ∑_{π: p → y in U} t^{|π|} wt(π) D_{U∖V(π)}(t)
  + ∑_{z ∈ U, u ∉ U} A_{zu} ∑_{π: p → z in U} t^{|π|+1} wt(π) D_{U∖V(π)}(t) R_{u⁻¹y}(t)`.
With `A_{zu}` the number of letters `a` with `u = z φ(a)`, this is the paper's (2.5). Lean
combines the first-exit decomposition `walkSer_split` with (2.4). -/
theorem first_exit_paths (U : Finset G) {p : G} (hp : p ∈ U) (y : G) :
    Pser w U * R w (p⁻¹ * y) =
      ∑ l ∈ paths U p y, (term (cayleyMat w) U l : PowerSeries ℤ) +
      ∑ z ∈ U, ∑ u ∈ Finset.univ \ U, PowerSeries.C (cayleyMat w z u) * PowerSeries.X *
        (∑ l ∈ paths U p z, (term (cayleyMat w) U l : PowerSeries ℤ)) * R w (u⁻¹ * y) := by
  rw [← walkSer_cayleyMat, walkSer_split w U hp y, mul_add,
    Pser_mul_walkSer_eq_sum_paths w U hp y]
  congr 1
  rw [mul_left_comm, Finset.mul_sum]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ U)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun z => ¬ z ∈ U) (fun z hz => by
    rw [Finset.mem_filter] at hz
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun u _ => by simp [hz.2]), add_zero, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ U)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun u => u ∈ U) (fun u hu => by
    rw [Finset.mem_filter] at hu
    simp [hz, hu.2]), zero_add]
  have hset : Finset.univ.filter (fun u => ¬ u ∈ U) = Finset.univ \ U := by
    ext u; simp
  rw [hset]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mem_sdiff] at hu
  rw [ite_eq_left ⟨hz, hu.2⟩, ← walkSer_cayleyMat, ← Pser_mul_walkSer_eq_sum_paths w U hp z]
  ring

end Cerny.RegularClusters
