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

public import Mathlib.GroupTheory.PGroup
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Modular spanning for transitive actions of `p`-groups

Let a `p`-group `G` act transitively on a finite set `σ`, and let `S ⊆ σ` have size prime to `p`.
Then the indicators of the translates of `S` span the space of functions on `σ`. We prove the dual
form, which is the one used: a function `v` that is orthogonal to every translate of `S` vanishes.

* `eq_zero_of_sum_translate_eq_zero_zmod`: over `ZMod p`. The annihilator of the translates is a
  `G`-invariant subgroup `U`. If it is nonzero, `p` divides `|U|`, so the `p`-group fixed-point
  congruence gives a nonzero fixed vector. It is constant by transitivity, and its pairing with
  `S` is a nonzero multiple of `|S|`, which is nonzero modulo `p`.
* `eq_zero_of_sum_translate_eq_zero_int`: over `ℤ`, by infinite descent on the power of `p`
  dividing `v`. This replaces the determinant argument of the paper sketch.

The pairing of `v` with the translate $g^{-1} S$ is written `∑ q, if g • q ∈ S then v q else 0`.
-/

namespace Cerny.PGroup

variable {G σ : Type*} [Group G] [MulAction G σ] [Fintype σ] {p : ℕ} [Fact p.Prime]

open Classical in
/-- **Modular spanning, dual form over `ZMod p`.** For a transitive action of a `p`-group and a
set `S` of size prime to `p`, a function orthogonal to all translates of `S` is zero. -/
theorem eq_zero_of_sum_translate_eq_zero_zmod (hG : IsPGroup p G) [MulAction.IsPretransitive G σ]
    (S : Set σ) (hS : ¬ p ∣ S.ncard) (v : σ → ZMod p)
    (hv : ∀ g : G, ∑ q, (if g • q ∈ S then v q else 0) = 0) : v = 0 := by
  -- the annihilator of the translates of `S`
  let U : AddSubgroup (σ → ZMod p) :=
    { carrier := {v | ∀ g : G, ∑ q, (if g • q ∈ S then v q else 0) = 0}
      zero_mem' := fun g => by simp
      add_mem' := by
        intro a b ha hb g
        have h : ∀ q, (if g • q ∈ S then (a + b) q else 0) =
            (if g • q ∈ S then a q else 0) + (if g • q ∈ S then b q else 0) := by
          intro q; split_ifs <;> simp
        simp only [h, Finset.sum_add_distrib, ha g, hb g, add_zero]
      neg_mem' := by
        intro a ha g
        have h : ∀ q, (if g • q ∈ S then (-a) q else 0) = -(if g • q ∈ S then a q else 0) := by
          intro q; split_ifs <;> simp
        simp only [h, Finset.sum_neg_distrib, ha g, neg_zero] }
  let _ : MulAction G U :=
    { smul := fun g u => ⟨fun q => u.1 (g⁻¹ • q), fun h => by
        refine Eq.trans ?_ (u.2 (h * g))
        refine Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ fun q => ?_
        simp [mul_smul]⟩
      one_smul := fun u => by
        apply Subtype.ext; funext q
        change u.1 ((1 : G)⁻¹ • q) = u.1 q
        simp
      mul_smul := fun g h u => by
        apply Subtype.ext; funext q
        change u.1 ((g * h)⁻¹ • q) = u.1 (h⁻¹ • g⁻¹ • q)
        simp [mul_smul] }
  have smul_apply : ∀ (g : G) (u : U) (q : σ), (g • u).1 q = u.1 (g⁻¹ • q) := fun _ _ _ => rfl
  by_contra hne
  have hvU : v ∈ U := hv
  have hcard : p ∣ Nat.card U := by
    have hord : addOrderOf (⟨v, hvU⟩ : U) = p := by
      apply addOrderOf_eq_prime
      · apply Subtype.ext; funext q
        simp
      · intro h
        exact hne (congrArg Subtype.val h)
    have h := addOrderOf_dvd_natCard (⟨v, hvU⟩ : U)
    rwa [hord] at h
  have h0 : (0 : U) ∈ MulAction.fixedPoints G U := fun g => Subtype.ext (funext fun q => rfl)
  obtain ⟨w, hw, hw0⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point U hcard h0
  obtain ⟨q0⟩ : Nonempty σ := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hne (funext fun q => isEmptyElim q)
  have hconst : ∀ q, w.1 q = w.1 q0 := by
    intro q
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G q q0
    have h := smul_apply g w (g • q)
    rw [hw g, inv_smul_smul] at h
    rw [← hg, h]
  have hc : w.1 q0 ≠ 0 := by
    intro h
    apply hw0
    apply Subtype.ext; funext q
    change (0 : ZMod p) = w.1 q
    rw [hconst q, h]
  have hsum := w.2 1
  simp only [one_smul, hconst] at hsum
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_eq_zero] at hsum
  rcases hsum with hsum | hsum
  · rw [ZMod.natCast_eq_zero_iff] at hsum
    apply hS
    convert hsum using 1
    rw [Set.ncard_eq_toFinset_card' S]
    congr 1
    ext q; simp
  · exact hc hsum

open Classical in
/-- **Modular spanning, dual form over `ℤ`.** For a transitive action of a `p`-group and a set
`S` of size prime to `p`, an integer function orthogonal to all translates of `S` is zero. -/
theorem eq_zero_of_sum_translate_eq_zero_int (hG : IsPGroup p G) [MulAction.IsPretransitive G σ]
    (S : Set σ) (hS : ¬ p ∣ S.ncard) (v : σ → ℤ)
    (hv : ∀ g : G, ∑ q, (if g • q ∈ S then v q else 0) = 0) : v = 0 := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hdiv : ∀ v : σ → ℤ, (∀ g : G, ∑ q, (if g • q ∈ S then v q else 0) = 0) →
      ∀ q, (p : ℤ) ∣ v q := by
    intro v hv q
    have h := eq_zero_of_sum_translate_eq_zero_zmod hG S hS (fun q => (v q : ZMod p)) (by
      intro g
      have := congrArg (Int.cast : ℤ → ZMod p) (hv g)
      simpa [Int.cast_sum, apply_ite (Int.cast : ℤ → ZMod p)] using this)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun h q)
  have hpow : ∀ (k : ℕ) (v : σ → ℤ), (∀ g : G, ∑ q, (if g • q ∈ S then v q else 0) = 0) →
      ∀ q, (p : ℤ) ^ k ∣ v q := by
    intro k
    induction k with
    | zero => intro v _ q; simp
    | succ k ih =>
      intro v hv q
      have hv' : ∀ q, v q = p * (v q / p) := fun q => (Int.mul_ediv_cancel' (hdiv v hv q)).symm
      have h' : ∀ g : G, ∑ q, (if g • q ∈ S then v q / p else 0) = 0 := by
        intro g
        have h2 : (p : ℤ) * ∑ q, (if g • q ∈ S then v q / p else 0) =
            ∑ q, (if g • q ∈ S then v q else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          split_ifs
          · exact (hv' q).symm
          · simp
        apply mul_left_cancel₀ hp
        rw [mul_zero, h2, hv g]
      rw [hv' q, pow_succ, mul_comm]
      exact mul_dvd_mul_left _ (ih _ h' q)
  funext q
  have h1 : (p : ℤ) ^ (v q).natAbs ∣ v q := hpow _ v hv q
  apply Int.eq_zero_of_abs_lt_dvd h1
  have h2 : (v q).natAbs < p ^ (v q).natAbs := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h2

end Cerny.PGroup
