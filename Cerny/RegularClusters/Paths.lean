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

@[expose] public section

/-!
# Regular clusters: a cofactor counts simple paths (identity (2.4))

Source: the paper *Regular clusters and the Černý bound: a proof by returns, free slots and adjugates*, §2,
step 2.

For any matrix `A` over a commutative ring and `p ∈ U` (`adjugate_eq_sum_paths`):
`adj(I − tA_U)_{py} = ∑_{π} t^{|π|} · weight(π) · det(I − tA_{U ∖ V(π)})`, the sum over the simple
paths `π = [p, …, y]` inside `U` (`paths`, characterised by `mem_paths`), with `weight(π)` the
product of the entries of `A` along `π` (`wt`). With `A` the Cayley multigraph matrix this is the
paper's labelled-path form: a path's weight is the number of its labellings.

`A_W` is `A` with the rows and columns outside `W` set to zero (`maskW`), so `I − tA_W` is the
paper's principal submatrix padded with the identity, and has the same determinant.

Proof: induction on `|U|` with the one-vertex deletion identity (`adjugate_Mt_delete`), which is
`det_mul_inv_apply` (`Support/CayleyWalkPositivity.lean`) transported to polynomials
through formal power series. The paper's proof instead expands the determinant by permutations.
-/

namespace Cerny.RegularClusters

open Finset Polynomial

section Paths

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- `A` restricted to `W × W` (zero elsewhere). -/
def maskW (W : Finset n) (A : Matrix n n R) : Matrix n n R :=
  fun i j => if i ∈ W ∧ j ∈ W then A i j else 0

/-- `I − tA_W`, padded with the identity outside `W`. -/
noncomputable def Mt (A : Matrix n n R) (W : Finset n) : Matrix n n R[X] :=
  1 - (X : R[X]) • (maskW W A).map C

/-- `D_W(t) = det(I − tA_W)`. -/
noncomputable def Dt (A : Matrix n n R) (W : Finset n) : R[X] := (Mt A W).det

omit [Fintype n] in
theorem eval_zero_Mt (A : Matrix n n R) (W : Finset n) :
    (Mt A W).map (Polynomial.eval 0) = 1 := by
  ext i j
  simp only [Mt, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- **One-vertex deletion, adjugate form**: for `p ∈ U`,
`adj(I − tA_U)_{py} = δ_{py} D_{U∖p} + t ∑_{v ∈ U∖p} A_{pv} adj(I − tA_{U∖p})_{vy}`. -/
theorem adjugate_Mt_delete (A : Matrix n n R) {U : Finset n} {p : n} (hp : p ∈ U) (y : n) :
    (Mt A U).adjugate p y = (if p = y then Dt A (U.erase p) else 0) +
      X * ∑ v ∈ U.erase p, C (A p v) * (Mt A (U.erase p)).adjugate v y := by
  classical
  set φ : R[X] →+* PowerSeries R := Polynomial.coeToPowerSeries.ringHom
  have hφ : Function.Injective φ := Polynomial.coe_injective R
  have hunit : ∀ W : Finset n, IsUnit (φ.mapMatrix (Mt A W)).det := by
    intro W
    rw [← RingHom.map_det, PowerSeries.isUnit_iff_constantCoeff]
    have h1 : (Mt A W).det.eval 0 = 1 := by
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
      have := eval_zero_Mt A W
      simp only [RingHom.mapMatrix_apply, Polynomial.coe_evalRingHom] at this ⊢
      rw [this, Matrix.det_one]
    simp only [φ, Polynomial.coeToPowerSeries.ringHom_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero, h1, isUnit_one]
  have hadj : ∀ W : Finset n, (φ.mapMatrix (Mt A W)).adjugate =
      (φ.mapMatrix (Mt A W)).det • (φ.mapMatrix (Mt A W))⁻¹ := by
    intro W
    rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ (hunit W), one_smul]
  set M := φ.mapMatrix (Mt A U)
  set M' := φ.mapMatrix (Mt A (U.erase p))
  have key := Cerny.Multiscale.CayleyWalk.det_mul_inv_apply M M' M⁻¹ M'⁻¹ p
    (Matrix.nonsing_inv_mul M (hunit U)) (Matrix.mul_nonsing_inv M (hunit U))
    (Matrix.nonsing_inv_mul M' (hunit _))
    (fun j => by simp [M', Mt, maskW, Matrix.one_apply])
    (fun i => by simp [M', Mt, maskW, Matrix.one_apply])
    (fun i j hi hj => by simp [M, M', Mt, maskW, Matrix.one_apply, mem_erase, hi, hj]) y
  apply hφ
  have e1 : φ ((Mt A U).adjugate p y) = M.det * M⁻¹ p y := by
    rw [show φ ((Mt A U).adjugate p y) = (φ.mapMatrix (Mt A U).adjugate) p y from rfl,
      RingHom.map_adjugate, hadj]
    rfl
  have e2 : ∀ v, φ ((Mt A (U.erase p)).adjugate v y) = M'.det * M'⁻¹ v y := by
    intro v
    rw [show φ ((Mt A (U.erase p)).adjugate v y) =
      (φ.mapMatrix (Mt A (U.erase p)).adjugate) v y from rfl, RingHom.map_adjugate, hadj]
    rfl
  have e3 : φ (Dt A (U.erase p)) = M'.det := by rw [Dt, RingHom.map_det]
  have hc : ∀ v, (if v = p then 0 else M p v) =
      if v ∈ U.erase p then -(φ X * φ (C (A p v))) else 0 := by
    intro v
    by_cases hv : v = p
    · simp [hv]
    · by_cases hvU : v ∈ U
      · simp only [M, Mt, maskW, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
          Matrix.one_apply, Matrix.smul_apply, ite_eq_right hv, ite_eq_right (Ne.symm hv), hp, hvU, and_self,
          ite_true, mem_erase, ne_eq, smul_eq_mul, zero_sub]
        rw [ite_eq_left ⟨hv, trivial⟩, map_neg, map_mul]
      · simp [hv, hvU, M, Mt, maskW, Ne.symm hv]
  rw [e1, key]
  simp only [hc, ite_mul, zero_mul, Finset.sum_ite_mem, univ_inter]
  rw [map_add, map_mul, map_sum]
  simp only [map_mul, e2]
  rw [apply_ite φ, map_zero, e3]
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
  split_ifs <;> simp only [mul_one, mul_zero, zero_add, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  · congr 1
    exact Finset.sum_congr rfl fun v _ => by ring
  · exact Finset.sum_congr rfl fun v _ => by ring

/-- The simple paths from `p` to `y` inside `U`, as vertex lists `[p, …, y]` without repeats. -/
def paths (U : Finset n) (p y : n) : Finset (List n) :=
  if _h : p ∈ U then
    (if p = y then {[p]} else ∅) ∪
      (U.erase p).biUnion fun v => (paths (U.erase p) v y).image (List.cons p)
  else ∅
termination_by U.card
decreasing_by exact card_erase_lt_of_mem _h

/-- The weight of a vertex list: the product of the entries along its edges. -/
def wt (A : Matrix n n R) : List n → R
  | x :: z :: l => A x z * wt A (z :: l)
  | _ => 1

omit [Fintype n] in
theorem mem_paths_cons {U : Finset n} {p y : n} {l : List n} (hl : l ∈ paths U p y) :
    ∃ l', l = p :: l' := by
  rw [paths] at hl
  split_ifs at hl with hp hpy
  · rcases mem_union.mp hl with h | h
    · exact ⟨[], mem_singleton.mp h⟩
    · obtain ⟨v, -, h⟩ := mem_biUnion.mp h
      obtain ⟨l', -, rfl⟩ := mem_image.mp h
      exact ⟨l', rfl⟩
  · rcases mem_union.mp hl with h | h
    · simp at h
    · obtain ⟨v, -, h⟩ := mem_biUnion.mp h
      obtain ⟨l', -, rfl⟩ := mem_image.mp h
      exact ⟨l', rfl⟩
  · simp at hl

/-- The summand of a path: `t^{|π|} · weight(π) · D_{U ∖ V(π)}(t)`. -/
noncomputable def term (A : Matrix n n R) (U : Finset n) (l : List n) : R[X] :=
  X ^ (l.length - 1) * C (wt A l) * Dt A (U \ l.toFinset)

/-- **Identity (2.4), a cofactor counts simple paths** (§2): for
`p ∈ U`, `adj(I − tA_U)_{py} = ∑_{π simple path p → y in U} t^{|π|} weight(π) D_{U∖V(π)}(t)`,
over any commutative ring. -/
theorem adjugate_eq_sum_paths (A : Matrix n n R) :
    ∀ (U : Finset n) (p y : n), p ∈ U →
      (Mt A U).adjugate p y = ∑ l ∈ paths U p y, term A U l := by
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
    intro p y hp
    rw [adjugate_Mt_delete A hp y, paths, dite_eq_left hp]
    have hdisj : Disjoint (if p = y then ({[p]} : Finset (List n)) else ∅)
        ((U.erase p).biUnion fun v => (paths (U.erase p) v y).image (List.cons p)) := by
      split_ifs
      · rw [disjoint_singleton_left]
        intro h
        obtain ⟨v, hv, h⟩ := mem_biUnion.mp h
        obtain ⟨l', hl', he⟩ := mem_image.mp h
        obtain ⟨l'', rfl⟩ := mem_paths_cons hl'
        simp at he
      · exact disjoint_empty_left _
    rw [sum_union hdisj]
    congr 1
    · split_ifs with hpy
      · rw [sum_singleton, term]
        simp [wt, sdiff_singleton_eq_erase]
      · rw [sum_empty]
    · rw [sum_biUnion]
      · rw [mul_sum]
        refine sum_congr rfl fun v hv => ?_
        rw [ih (U.erase p) (erase_ssubset hp) v y hv, mul_sum, mul_sum,
          sum_image (fun _ _ _ _ h => List.cons_injective h)]
        refine sum_congr rfl fun l hl => ?_
        obtain ⟨l', rfl⟩ := mem_paths_cons hl
        simp only [term, wt, List.length_cons, List.toFinset_cons]
        rw [show U \ insert p (insert v l'.toFinset) = U.erase p \ insert v l'.toFinset by
          ext x; simp only [mem_sdiff, mem_erase, mem_insert]; tauto]
        rw [map_mul, show l'.length + 1 + 1 - 1 = (l'.length + 1 - 1) + 1 by omega, pow_succ]
        ring
      · intro v _ v' _ hvv'
        simp only [Function.onFun]
        rw [disjoint_left]
        intro l h h'
        obtain ⟨l₁, hl₁, rfl⟩ := mem_image.mp h
        obtain ⟨l₂, hl₂, he⟩ := mem_image.mp h'
        obtain ⟨a, rfl⟩ := mem_paths_cons hl₁
        obtain ⟨b, rfl⟩ := mem_paths_cons hl₂
        simp only [List.cons.injEq] at he
        exact hvv' he.2.1.symm

omit [Fintype n] in
/-- `paths U p y` is exactly the set of simple paths `[p, …, y]` with all vertices in `U`. -/
theorem mem_paths : ∀ (U : Finset n) (p y : n) (l : List n),
    l ∈ paths U p y ↔ l.head? = some p ∧ l.getLast? = some y ∧ l.Nodup ∧ ∀ x ∈ l, x ∈ U := by
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
    intro p y l
    constructor
    · intro hl
      by_cases hp : p ∈ U
      · have hB : l ∈ (U.erase p).biUnion (fun v => (paths (U.erase p) v y).image (List.cons p)) →
            l.head? = some p ∧ l.getLast? = some y ∧ l.Nodup ∧ ∀ x ∈ l, x ∈ U := by
          intro h
          obtain ⟨v, hv, h⟩ := mem_biUnion.mp h
          obtain ⟨l', hl', rfl⟩ := mem_image.mp h
          obtain ⟨h1, h2, h3, h4⟩ := (ih (U.erase p) (erase_ssubset hp) v y l').mp hl'
          obtain ⟨l'', rfl⟩ := mem_paths_cons hl'
          refine ⟨rfl, by simpa [List.getLast?_cons_cons] using h2, ?_, ?_⟩
          · refine List.nodup_cons.mpr ⟨fun hm => ?_, h3⟩
            exact (notMem_erase p U) (h4 p hm)
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hp
            · exact mem_of_mem_erase (h4 x hx)
        rw [paths, dite_eq_left hp] at hl
        rcases mem_union.mp hl with h | h
        · by_cases hpy : p = y
          · rw [ite_eq_left hpy] at h
            rw [mem_singleton.mp h]; subst hpy; simp [hp]
          · rw [ite_eq_right hpy] at h; simp at h
        · exact hB h
      · rw [paths, dite_eq_right hp] at hl; simp at hl
    · rintro ⟨h1, h2, h3, h4⟩
      cases l with
      | nil => simp at h1
      | cons a l' =>
        simp only [List.head?_cons, Option.some.injEq] at h1
        subst h1
        have hp : a ∈ U := h4 a List.mem_cons_self
        rw [paths, dite_eq_left hp]
        cases l' with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at h2
          subst h2
          simp
        | cons b l'' =>
          refine mem_union_right _ (mem_biUnion.mpr ⟨b, ?_, mem_image.mpr ⟨b :: l'', ?_, rfl⟩⟩)
          · have hab : b ≠ a := fun e => (List.nodup_cons.mp h3).1 (e ▸ List.mem_cons_self)
            exact mem_erase.mpr ⟨hab, h4 b (by simp)⟩
          · refine (ih (U.erase a) (erase_ssubset hp) b y (b :: l'')).mpr
              ⟨rfl, by simpa [List.getLast?_cons_cons] using h2, (List.nodup_cons.mp h3).2, ?_⟩
            intro x hx
            refine mem_erase.mpr ⟨fun e => (List.nodup_cons.mp h3).1 (e ▸ hx), h4 x ?_⟩
            exact List.mem_cons_of_mem _ hx

section Series

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- `I − tA_U` as a matrix of formal power series. -/
noncomputable def MtS (A : Matrix n n R) (U : Finset n) : Matrix n n (PowerSeries R) :=
  (Polynomial.coeToPowerSeries.ringHom (R := R)).mapMatrix (Mt A U)

theorem isUnit_det_MtS (A : Matrix n n R) (U : Finset n) : IsUnit (MtS A U).det := by
  rw [MtS, ← RingHom.map_det, PowerSeries.isUnit_iff_constantCoeff]
  have h1 : (Mt A U).det.eval 0 = 1 := by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    have := eval_zero_Mt A U
    simp only [RingHom.mapMatrix_apply, Polynomial.coe_evalRingHom] at this ⊢
    rw [this, Matrix.det_one]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
    Polynomial.coeff_zero_eq_eval_zero, h1, isUnit_one]

/-- **Identity (2.4), power-series form**: for `p ∈ U`,
`D_U(t) · (I − tA_U)⁻¹_{py} = ∑_π t^{|π|} weight(π) D_{U∖V(π)}(t)`, where `(I − tA_U)⁻¹` is the
inverse in matrices over `R⟦t⟧` (it equals `∑ tʰ A_Uʰ`). -/
theorem det_mul_inv_eq_sum_paths (A : Matrix n n R) (U : Finset n) {p : n} (hp : p ∈ U)
    (y : n) :
    (Dt A U : PowerSeries R) * (MtS A U)⁻¹ p y =
      ∑ l ∈ paths U p y, (term A U l : PowerSeries R) := by
  have hadj : (MtS A U).adjugate = (MtS A U).det • (MtS A U)⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ (isUnit_det_MtS A U), one_smul]
  have h := congrArg (Polynomial.coeToPowerSeries.ringHom (R := R))
    (adjugate_eq_sum_paths A U p y hp)
  rw [map_sum] at h
  simp only [Polynomial.coeToPowerSeries.ringHom_apply] at h
  rw [← h]
  have e : ((Mt A U).adjugate p y : PowerSeries R) = (MtS A U).adjugate p y := by
    rw [MtS, ← RingHom.map_adjugate]; rfl
  rw [e, hadj, Matrix.smul_apply, smul_eq_mul]
  congr 1
  rw [Dt, MtS, ← RingHom.map_det]; rfl

end Series

end Paths

end Cerny.RegularClusters
