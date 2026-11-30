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

public import Cerny.Historical.PGroup.Extension
public import Cerny.Historical.PGroup.Diameter
public import Cerny.DFA.Classes

@[expose] public section

/-!
# Finite `p`-groups are Černý groups

Let `G` be a finite `p`-group of order `n`, and `D` a generating set of `G`. Let `M` be a DFA with
state set `G` whose alphabet contains the right translations $x \mapsto xg$ for $g \in D$
(`HasTranslations M D`), together with arbitrary other letters.

* `reset_bound_of_not_isCyclic`: if `G` is not cyclic and `M` is synchronizing, then
  $\mathrm{rt}(M) \le 1 + (n-2)(2n/p + p - 2)$.
* `cerny_of_not_isCyclic`: hence $\mathrm{rt}(M) \le (n-1)^2$.
* `isCircular_of_isCyclic`: if `G` is cyclic with at least two elements, some element of `D` has
  order `n`, so `M` is circular.
* `pgroup_cerny`: $\mathrm{rt}(M) \le (n-1)^2$ for every finite `p`-group, **given** the Černý bound
  for circular automata as the hypothesis `hcirc` (Dubuc 1998).

The noncyclic results are complete proofs. The proof is in three files: modular spanning
(`Spanning.lean`), extension bounds and cardinality charging (`Extension.lean`), and the directed
Cayley diameter (`Diameter.lean`).
-/

namespace Cerny.PGroup

variable {G α : Type*} [Group G] [Fintype G]

/-- The alphabet of `M` contains the right translation by each element of `D`. -/
def HasTranslations (M : DFA α G) (D : Set G) : Prop :=
  ∀ g ∈ D, ∃ c : α, ∀ x, M.step x c = x * g

omit [Fintype G] in
/-- If every element of `G` is a product of at most `d` elements of `D`, the right translations
are realized by words of length at most `d`. They form the action of `Gᵐᵒᵖ` on `G`. -/
theorem realizes_op (M : DFA α G) {D : Set G} (hT : HasTranslations M D) {d : ℕ}
    (hd : ∀ g : G, ∃ l : List G, (∀ x ∈ l, x ∈ D) ∧ l.prod = g ∧ l.length ≤ d) :
    Realizes M Gᵐᵒᵖ d := by
  intro h
  obtain ⟨l, hl, hprod, hlen⟩ := hd h.unop
  lift l to List D using hl
  refine ⟨l.map fun d => (hT d.1 d.2).choose, by simpa using hlen, fun q => ?_⟩
  rw [MulOpposite.smul_eq_mul_unop, ← hprod]
  clear hprod hlen
  induction l generalizing q with
  | nil => simp
  | cons g l ih =>
    rw [List.map_cons, DFA.evalFrom_cons, (hT g.1 g.2).choose_spec, ih, List.map_cons,
      List.prod_cons, mul_assoc]

/-- **Reset bound for noncyclic `p`-groups.** A synchronizing DFA on a noncyclic `p`-group of
order `n` whose alphabet contains the translations by a generating set has a reset word of length
at most $1 + (n-2)(2n/p + p - 2)$. -/
theorem reset_bound_of_not_isCyclic {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (hnc : ¬ IsCyclic G) (M : DFA α G) {D : Set G} (hD : Subgroup.closure D = ⊤)
    (hT : HasTranslations M D) (hM : M.IsSynchronizing) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ 1 + (Fintype.card G - 2) * (2 * (Fintype.card G / p) + p - 2) := by
  have hreal : Realizes M Gᵐᵒᵖ (Fintype.card G / p + p - 2) := realizes_op M hT fun g => by
    obtain ⟨l, h1, h2, h3⟩ := exists_list_noncyclic hG hnc hD g
    exact ⟨l, h1, h2, by omega⟩
  have hG' : IsPGroup p Gᵐᵒᵖ := fun g =>
    (hG g.unop).imp fun k hk => MulOpposite.unop_injective (by simpa using hk)
  let _ : Fintype Gᵐᵒᵖ := Fintype.ofEquiv G MulOpposite.opEquiv
  obtain ⟨w, hw, hwl⟩ := reset_bound_of_pgroup_action hG' M hM hreal
  refine ⟨w, hw, hwl.trans (le_of_eq ?_)⟩
  have := (Fact.out : p.Prime).two_le
  congr 2
  omega

/-- **Černý bound for noncyclic `p`-groups.** -/
theorem cerny_of_not_isCyclic {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (hnc : ¬ IsCyclic G) (M : DFA α G) {D : Set G} (hD : Subgroup.closure D = ⊤)
    (hT : HasTranslations M D) (hM : M.IsSynchronizing) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card G - 1) ^ 2 := by
  obtain ⟨w, hw, hwl⟩ := reset_bound_of_not_isCyclic hG hnc M hD hT hM
  refine ⟨w, hw, hwl.trans ?_⟩
  have hp := (Fact.out : p.Prime)
  obtain ⟨N, hN⟩ := (IsPGroup.iff_card.1 hG)
  rw [Nat.card_eq_fintype_card] at hN
  rcases N with _ | N
  · exfalso
    apply hnc
    have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.1 (by simp [hN])
    exact isCyclic_of_subsingleton
  have he : Fintype.card G / p = p ^ N := by
    rw [hN, pow_succ, Nat.mul_div_cancel _ hp.pos]
  have hn : Fintype.card G = p * p ^ N := by rw [hN, pow_succ, mul_comm]
  have he1 : 1 ≤ p ^ N := Nat.one_le_pow _ _ hp.pos
  rw [he, hn]
  generalize p ^ N = e at he1
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  have h1 : 2 * (e' + 1) + (p' + 2) - 2 ≤ (p' + 2) * (e' + 1) := by
    have : (p' + 2) * (e' + 1) = p' * e' + p' + 2 * e' + 2 := by ring
    omega
  obtain ⟨k, hk⟩ : ∃ k, (p' + 2) * (e' + 1) = k + 2 := ⟨(p' + 2) * (e' + 1) - 2, by
    have : (p' + 2) * (e' + 1) = p' * e' + p' + 2 * e' + 2 := by ring
    omega⟩
  rw [hk] at h1 ⊢
  have h2 := Nat.mul_le_mul_left k h1
  simp only [Nat.add_sub_cancel]
  rw [show k + 2 - 1 = k + 1 by omega]
  nlinarith

/-- If some element of `D` has order `n`, its translation is a cyclic permutation of the states,
so the automaton is circular. -/
theorem isCircular_of_orderOf_eq_card (M : DFA α G) {D : Set G} (hT : HasTranslations M D) {a : G}
    (ha : a ∈ D) (haord : orderOf a = Nat.card G) : M.IsCircular := by
  obtain ⟨c, hc⟩ := hT a ha
  have htop : Subgroup.zpowers a = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, haord])
  refine ⟨c, Equiv.mulRight a, ?_, fun x y => ?_⟩
  · funext x
    simp [hc x]
  · have hmem : x⁻¹ * y ∈ Subgroup.zpowers a := by rw [htop]; trivial
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 hmem
    exact ⟨i, by simp [Equiv.zpow_mulRight, hi]⟩

/-- In a cyclic `p`-group with at least two elements, every generating set contains an element of
order `n`, whose translation is a cyclic permutation of the states. -/
theorem isCircular_of_isCyclic {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) (hc : IsCyclic G)
    (hn : 2 ≤ Fintype.card G) (M : DFA α G) {D : Set G} (hD : Subgroup.closure D = ⊤)
    (hT : HasTranslations M D) : M.IsCircular := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨N, hN⟩ := (IsPGroup.iff_card.1 hG)
  rcases N with _ | N
  · rw [Nat.card_eq_fintype_card] at hN
    simp at hN
    omega
  obtain ⟨x₀, hx₀⟩ := hc.exists_generator
  have hx₀ord : orderOf x₀ = p ^ (N + 1) := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hx₀, hN]
  obtain ⟨a, ha, haord⟩ : ∃ a ∈ D, orderOf a = Nat.card G := by
    by_contra hcon
    simp only [not_exists, not_and] at hcon
    have hcomm : ∀ x y : G, x * y = y * x := by
      intro x y
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hx₀ x)
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hx₀ y)
      rw [← zpow_add, ← zpow_add, add_comm]
    let K : Subgroup G :=
      { carrier := {x | x ^ p ^ N = 1}
        one_mem' := by simp
        mul_mem' := by
          intro x y hx hy
          change x ^ p ^ N = 1 at hx
          change y ^ p ^ N = 1 at hy
          change (x * y) ^ p ^ N = 1
          rw [(show Commute x y from hcomm x y).mul_pow, hx, hy, one_mul]
        inv_mem' := by
          intro x hx
          change x ^ p ^ N = 1 at hx
          change x⁻¹ ^ p ^ N = 1
          rw [inv_pow, hx, inv_one] }
    have hDK : D ⊆ K := by
      intro a ha
      obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.1 hG) a
      have hdvd := orderOf_dvd_natCard a
      rw [hk, hN] at hdvd
      have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 hdvd
      have hne : k ≠ N + 1 := fun h => hcon a ha (by rw [hk, hN, h])
      change a ^ p ^ N = 1
      rw [← orderOf_dvd_iff_pow_eq_one, hk]
      exact pow_dvd_pow p (by omega)
    have hx₀K : x₀ ∈ K := by
      have : x₀ ∈ Subgroup.closure D := by rw [hD]; trivial
      exact (Subgroup.closure_le K).2 hDK this
    have hdvd : orderOf x₀ ∣ p ^ N := orderOf_dvd_iff_pow_eq_one.2 hx₀K
    rw [hx₀ord] at hdvd
    have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 hdvd
    omega
  exact isCircular_of_orderOf_eq_card M hT ha haord

/-- **Finite `p`-groups are Černý groups, given the circular case.** A synchronizing DFA on a
finite `p`-group of order `n` whose alphabet contains the translations by a generating set has a
reset word of length at most $(n-1)^2$. The hypothesis `hcirc` is the Černý bound for `M` when `M`
is circular (Dubuc 1998). It is used only when `G` is cyclic. -/
theorem pgroup_cerny {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) (M : DFA α G) {D : Set G}
    (hD : Subgroup.closure D = ⊤) (hT : HasTranslations M D) (hM : M.IsSynchronizing)
    (hcirc : M.IsCircular →
      ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card G - 1) ^ 2) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card G - 1) ^ 2 := by
  by_cases hc : IsCyclic G
  · by_cases hn : Fintype.card G ≤ 1
    · obtain ⟨w0, p0, hp0⟩ := hM
      exact ⟨[], ⟨p0, fun q => Fintype.card_le_one_iff.1 hn q p0⟩, by simp⟩
    · exact hcirc (isCircular_of_isCyclic hG hc (by omega) M hD hT)
  · exact cerny_of_not_isCyclic hG hc M hD hT hM

end Cerny.PGroup
