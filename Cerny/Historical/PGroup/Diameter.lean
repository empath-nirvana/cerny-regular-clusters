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
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Directed Cayley diameter of a noncyclic `p`-group

Let `G` be a finite group and `D` a generating set. Every element of `G` is a product of elements
of `D` (no inverses), and we bound the number of factors.

* `exists_short_path`: in a finite set with `N` points, a point reachable by a sequence of steps
  is reachable by at most `N - 1` steps.
* `exists_list_coset_bound`: for `a ∈ D` of order `m`, every element is a product of at most
  $m + n/m - 2$ elements of `D`. A word of length at most $n/m - 1$ reaches the right coset
  $\langle a \rangle g$, and a power $a^j$ with $j < m$ is put **in front** of it. No normality is
  used.
* `exists_list_noncyclic`: for a noncyclic `p`-group of order `n`, every element is a product of
  at most $n/p + p - 2$ elements of `D`.
-/

namespace Cerny.PGroup

open Finset

/-- A point reachable from `x₀` by a sequence of steps in a finite set `X` is reachable by fewer
than `|X|` steps. -/
theorem exists_short_path {X ι : Type*} [Fintype X] (step : ι → X → X) (x₀ : X) (l : List ι) :
    ∃ l' : List ι, l'.length + 1 ≤ Fintype.card X ∧
      l'.foldl (fun x i => step i x) x₀ = l.foldl (fun x i => step i x) x₀ := by
  classical
  let R : ℕ → Finset X := fun k => univ.filter fun x =>
    ∃ l' : List ι, l'.length ≤ k ∧ l'.foldl (fun x i => step i x) x₀ = x
  have hmem : ∀ k x, x ∈ R k ↔
      ∃ l' : List ι, l'.length ≤ k ∧ l'.foldl (fun x i => step i x) x₀ = x := by
    intro k x; simp [R]
  have hclosed : ∀ k, R (k + 1) ⊆ R k →
      ∀ l : List ι, l.foldl (fun x i => step i x) x₀ ∈ R k := by
    intro k hk l
    induction l using List.reverseRecOn with
    | nil => exact (hmem _ _).2 ⟨[], by simp, rfl⟩
    | append_singleton l i ih =>
      obtain ⟨l', hl', he⟩ := (hmem _ _).1 ih
      apply hk
      refine (hmem _ _).2 ⟨l' ++ [i], by simpa using hl', ?_⟩
      rw [List.foldl_append, List.foldl_append, he]
  have hgrow : ∀ k, k + 1 ≤ (R k).card ∨ R (k + 1) ⊆ R k := by
    intro k
    induction k with
    | zero => exact Or.inl (Finset.card_pos.2 ⟨x₀, (hmem _ _).2 ⟨[], le_rfl, rfl⟩⟩)
    | succ k ih =>
      by_cases hs : R (k + 1) ⊆ R k
      · right
        intro x hx
        obtain ⟨l', -, rfl⟩ := (hmem _ _).1 hx
        obtain ⟨l'', h1, h2⟩ := (hmem _ _).1 (hclosed k hs l')
        exact (hmem _ _).2 ⟨l'', by omega, h2⟩
      · left
        have hk : k + 1 ≤ (R k).card := ih.resolve_right hs
        have hsub : R k ⊆ R (k + 1) := fun x hx => by
          obtain ⟨l', h1, h2⟩ := (hmem _ _).1 hx
          exact (hmem _ _).2 ⟨l', by omega, h2⟩
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun h => hs h.ge⟩)
        omega
  have hN : 1 ≤ Fintype.card X := Fintype.card_pos_iff.2 ⟨x₀⟩
  obtain ⟨N, hNe⟩ : ∃ N, Fintype.card X = N + 1 := ⟨Fintype.card X - 1, by omega⟩
  have hin : l.foldl (fun x i => step i x) x₀ ∈ R N := by
    rcases hgrow N with h | h
    · have hu : R N = univ :=
        Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by omega))
      rw [hu]
      exact mem_univ _
    · exact hclosed N h l
  obtain ⟨l', h1, h2⟩ := (hmem _ _).1 hin
  exact ⟨l', by omega, h2⟩

variable {G : Type*} [Group G]

/-- In a finite group, every element is a product of elements of a generating set. -/
theorem exists_list_prod_eq [Finite G] {D : Set G} (hD : Subgroup.closure D = ⊤) (g : G) :
    ∃ l : List G, (∀ x ∈ l, x ∈ D) ∧ l.prod = g := by
  apply Submonoid.exists_list_of_mem_closure
  rw [← Subgroup.closure_toSubmonoid_of_finite, hD]
  simp

/-- **Coset bound for the directed diameter.** If `a` belongs to the generating set `D` and has
order `m`, every element of a group of order `n` is a product of at most $m + n/m - 2$ elements of
`D`. -/
theorem exists_list_coset_bound [Fintype G] {D : Set G} (hD : Subgroup.closure D = ⊤) {a : G}
    (ha : a ∈ D) (g : G) :
    ∃ l : List G, (∀ x ∈ l, x ∈ D) ∧ l.prod = g ∧
      l.length + 2 ≤ orderOf a + Fintype.card G / orderOf a := by
  classical
  let H : Subgroup G := Subgroup.zpowers a
  have hm : 0 < orderOf a := orderOf_pos a
  have hcard : Fintype.card G = Nat.card (G ⧸ H) * orderOf a := by
    rw [← Nat.card_zpowers a, ← Nat.card_eq_fintype_card]
    exact Subgroup.card_eq_card_quotient_mul_card_subgroup H
  have hdiv : Fintype.card G / orderOf a = Nat.card (G ⧸ H) := by
    rw [hcard, Nat.mul_div_cancel _ hm]
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite _
  obtain ⟨l₀, hl₀, rfl⟩ := exists_list_prod_eq hD g
  lift l₀ to List D using hl₀
  have hfold : ∀ (l : List D) (x : G ⧸ H),
      l.foldl (fun x (d : D) => (d : G)⁻¹ • x) x = ((l.map Subtype.val).prod)⁻¹ • x := by
    intro l
    induction l with
    | nil => intro x; simp
    | cons d l ih => intro x; simp [ih, mul_smul]
  obtain ⟨l', hl'len, hl'⟩ :=
    exists_short_path (fun (d : D) (x : G ⧸ H) => (d : G)⁻¹ • x) ((1 : G) : G ⧸ H) l₀
  rw [hfold, hfold, MulAction.Quotient.smul_coe, MulAction.Quotient.smul_coe,
    QuotientGroup.eq] at hl'
  have hmem : (l₀.map Subtype.val).prod * ((l'.map Subtype.val).prod)⁻¹ ∈ H := by
    simpa using H.inv_mem hl'
  rw [mem_zpowers_iff_mem_range_orderOf] at hmem
  obtain ⟨j, hj, hje⟩ := Finset.mem_image.1 hmem
  refine ⟨List.replicate j a ++ l'.map Subtype.val, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.1 hx with h | h
    · rw [List.eq_of_mem_replicate h]
      exact ha
    · obtain ⟨d, -, rfl⟩ := List.mem_map.1 h
      exact d.2
  · rw [List.prod_append, List.prod_replicate]
    rw [hje]
    simp
  · rw [List.length_append, List.length_replicate, List.length_map, hdiv]
    have := Finset.mem_range.1 hj
    rw [← Nat.card_eq_fintype_card] at hl'len
    omega

/-- If $mc = pe$ and $0 < p \le m \le e$, then $m + c \le p + e$. -/
theorem add_le_add_of_mul_eq {m c p e : ℕ} (hp : 0 < p) (h : m * c = p * e) (hpm : p ≤ m)
    (hme : m ≤ e) :
    m + c ≤ p + e := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hpm
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hme
  by_contra hcon
  have h1 : p + y + 1 ≤ c := by omega
  have h2 := Nat.mul_le_mul_left (p + x) h1
  rw [h] at h2
  nlinarith [Nat.zero_le (x * y)]

/-- **Directed diameter of a noncyclic `p`-group.** In a noncyclic `p`-group of order `n`, every
element is a product of at most $n/p + p - 2$ elements of any generating set. -/
theorem exists_list_noncyclic [Fintype G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (hnc : ¬ IsCyclic G) {D : Set G} (hD : Subgroup.closure D = ⊤) (g : G) :
    ∃ l : List G, (∀ x ∈ l, x ∈ D) ∧ l.prod = g ∧ l.length + 2 ≤ Fintype.card G / p + p := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨a, ha, ha1⟩ : ∃ a ∈ D, a ≠ 1 := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    apply hnc
    have hbot : Subgroup.closure D = ⊥ :=
      le_bot_iff.1 ((Subgroup.closure_le _).2 fun x hx => by simp [hcon x hx])
    have h1 : ∀ x : G, x = 1 := fun x => by
      have hx : x ∈ Subgroup.closure D := by rw [hD]; trivial
      rw [hbot] at hx
      exact Subgroup.mem_bot.1 hx
    have : Subsingleton G := ⟨fun x y => (h1 x).trans (h1 y).symm⟩
    exact isCyclic_of_subsingleton
  obtain ⟨l, hl, hprod, hlen⟩ := exists_list_coset_bound hD ha g
  refine ⟨l, hl, hprod, hlen.trans ?_⟩
  obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.1 hG) a
  obtain ⟨N, hN⟩ := (IsPGroup.iff_card.1 hG)
  rw [Nat.card_eq_fintype_card] at hN
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact ha1 (orderOf_eq_one_iff.1 (by simpa using hk))
  have hkN : k ≠ N := by
    rintro rfl
    exact hnc (isCyclic_of_orderOf_eq_card a (by rw [hk, Nat.card_eq_fintype_card, hN]))
  have hle : k ≤ N := by
    have h := orderOf_dvd_card (x := a)
    rw [hk, hN] at h
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  have he : Fintype.card G / p = p ^ N' := by
    rw [hN, pow_succ, Nat.mul_div_cancel _ hp.pos]
  have hc : Fintype.card G / orderOf a = p ^ (N' + 1 - k) := by
    rw [hN, hk, Nat.pow_div hle hp.pos]
  rw [he, hc, hk, add_comm (p ^ N')]
  apply add_le_add_of_mul_eq hp.pos
  · rw [← pow_add, ← pow_succ']
    congr 1
    omega
  · exact le_self_pow hp.one_lt.le hk0
  · exact Nat.pow_le_pow_right hp.pos (by omega)

end Cerny.PGroup
