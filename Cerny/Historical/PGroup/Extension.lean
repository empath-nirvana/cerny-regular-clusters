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

public import Cerny.Historical.Eulerian
public import Cerny.Historical.PGroup.Spanning
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

/-!
# Extension bounds from a transitive group of translations

Let a finite group `G` act transitively on the states of a DFA `M`, and suppose every `g : G` is
realized by a word of length at most `d` (`Realizes M G d`). Write `n` for the number of states.

* `sum_card_smul_preimage` (averaging): for every map `f` on the states,
  $\sum_g |f^{-1}(g^{-1} S)| = |G|\,|S|$. So if one translate changes the preimage size, some
  translate increases it (`exists_smul_card_gt`).
* `exists_extending_general`: if `M` is synchronizing, every nonempty proper set extends within
  `n - 1 + d` letters (Kari's linear-algebra lemma, then one translation).
* `exists_extending_cheap`: if `G` is a `p`-group and `p ∤ |S|`, the set `S` extends within `d + 1`
  letters. This uses modular spanning.
* `reset_bound_of_card_extension` (cardinality charging): if every nonempty proper set `S` extends
  within `c |S|` letters, then $\mathrm{rt} \le 1 + \sum_{2 \le s < n} c(s)$. This is independent
  of groups.
* `reset_bound_of_pgroup_action`: for a `p`-group, $\mathrm{rt} \le 1 + (n-2)(d + n/p)$.
-/

namespace Cerny.PGroup

open Finset

variable {α σ G : Type*} [Fintype σ]

/-! ### Cardinality charging -/

/-- Every nonempty set of states contains the image of a word of length at most
$\sum_{|P| \le s < n} c(s)$, when every nonempty proper set `S` extends within `c |S|`. -/
theorem exists_range_subset_of_card_extension (M : DFA α σ) (c : ℕ → ℕ)
    (hext : ∀ S : Set σ, S.Nonempty → S ≠ Set.univ →
      ∃ w : List α, w.length ≤ c S.ncard ∧ S.ncard < (M.wordPreimage w S).ncard) :
    ∀ P : Set σ, P.Nonempty → ∃ w : List α, (∀ q, M.evalFrom q w ∈ P) ∧
      w.length ≤ ∑ s ∈ Ico P.ncard (Fintype.card σ), c s := by
  intro P
  induction hd : Fintype.card σ - P.ncard using Nat.strong_induction_on generalizing P with
  | _ d ih =>
    intro hne
    by_cases hfull : P = Set.univ
    · exact ⟨[], fun q => by simp [hfull], by simp⟩
    · obtain ⟨v, hvl, hv⟩ := hext P hne hfull
      have hne' : (M.wordPreimage v P).Nonempty :=
        Set.nonempty_of_ncard_ne_zero (by omega)
      have hle' := (Set.ncard_le_card (M.wordPreimage v P)).trans_eq Nat.card_eq_fintype_card
      obtain ⟨u, hu, hul⟩ :=
        ih (Fintype.card σ - (M.wordPreimage v P).ncard) (by omega) _ rfl hne'
      refine ⟨u ++ v, fun q => ?_, ?_⟩
      · rw [DFA.evalFrom_of_append]
        exact hu q
      · rw [List.length_append, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
        have := Finset.sum_le_sum_of_subset (f := c)
          (Finset.Ico_subset_Ico_left (show P.ncard + 1 ≤ (M.wordPreimage v P).ncard by omega)
            (b := Fintype.card σ))
        omega

/-- A synchronizing DFA with at least two states has a letter that is not injective. -/
theorem exists_not_injective_letter (M : DFA α σ) (hM : M.IsSynchronizing)
    (hn : 2 ≤ Fintype.card σ) : ∃ b : α, ¬ Function.Injective (M.step · b) := by
  obtain ⟨w0, p0, hp0⟩ := hM
  by_contra hno
  simp only [not_exists, not_not] at hno
  have hinj : ∀ w : List α, Function.Injective fun q => M.evalFrom q w := by
    intro w
    induction w with
    | nil => exact fun q₁ q₂ h => h
    | cons a v ih => exact fun q₁ q₂ h => hno a (ih h)
  have : Fintype.card σ ≤ 1 := Fintype.card_le_one_iff.2 fun q₁ q₂ =>
    hinj w0 ((hp0 q₁).trans (hp0 q₂).symm)
  omega

/-- **Cardinality charging.** If every nonempty proper set `S` of states extends within `c |S|`
letters, a synchronizing DFA with $n$ states has a reset word of length at most
$1 + \sum_{2 \le s < n} c(s)$. -/
theorem reset_bound_of_card_extension (M : DFA α σ) (hM : M.IsSynchronizing) (c : ℕ → ℕ)
    (hext : ∀ S : Set σ, S.Nonempty → S ≠ Set.univ →
      ∃ w : List α, w.length ≤ c S.ncard ∧ S.ncard < (M.wordPreimage w S).ncard) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ 1 + ∑ s ∈ Ico 2 (Fintype.card σ), c s := by
  by_cases hn : Fintype.card σ ≤ 1
  · obtain ⟨w0, p0, hp0⟩ := hM
    exact ⟨[], ⟨p0, fun q => Fintype.card_le_one_iff.1 hn q p0⟩, by simp⟩
  · obtain ⟨a, ha⟩ := exists_not_injective_letter M hM (by omega)
    obtain ⟨q₁, q₂, hstep, hq⟩ : ∃ q₁ q₂, M.step q₁ a = M.step q₂ a ∧ q₁ ≠ q₂ := by
      simpa [Function.Injective] using ha
    let P : Set σ := {q | M.step q a = M.step q₁ a}
    have hP2 : 2 ≤ P.ncard := by
      have hsub : ({q₁, q₂} : Set σ) ⊆ P := by
        rintro q (rfl | rfl)
        · rfl
        · exact hstep.symm
      have := Set.ncard_le_ncard hsub
      rwa [Set.ncard_pair hq] at this
    obtain ⟨u, hu, hul⟩ := exists_range_subset_of_card_extension M c hext P ⟨q₁, rfl⟩
    have hul' : u.length ≤ ∑ s ∈ Ico 2 (Fintype.card σ), c s :=
      hul.trans (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left hP2))
    refine ⟨u ++ [a], ⟨M.step q₁ a, fun q => ?_⟩, ?_⟩
    · rw [DFA.evalFrom_append_singleton]
      exact hu q
    · rw [List.length_append, List.length_singleton]
      omega

/-! ### Averaging over a transitive group -/

section Action

variable [Group G] [Fintype G] [MulAction G σ] [MulAction.IsPretransitive G σ]

omit [Fintype σ] in
open Classical in
/-- For a transitive action, the number of group elements that send a state into `S` does not
depend on the state. -/
theorem card_smul_mem_eq (S : Set σ) (y y' : σ) :
    #{g : G | g • y ∈ S} = #{g : G | g • y' ∈ S} := by
  obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq G y' y
  exact Finset.card_equiv (Equiv.mulRight h) fun g => by simp [mul_smul]

omit [Fintype G] [MulAction.IsPretransitive G σ] in
open Classical in
/-- A translate of `S` has the size of `S`. -/
theorem card_smul_mem (g : G) (S : Set σ) : #{x | g • x ∈ S} = S.ncard := by
  rw [Set.ncard_eq_toFinset_card' S]
  exact Finset.card_equiv (MulAction.toPerm g) fun x => by simp

open Classical in
/-- **Averaging.** Over all `g`, the sets $\{x : g \cdot f(x) \in S\}$ have average size $|S|$. -/
theorem sum_card_smul_preimage (f : σ → σ) (S : Set σ) :
    ∑ g : G, #{x | g • f x ∈ S} = Fintype.card G * S.ncard := by
  have key : ∀ f : σ → σ, ∑ g : G, #{x | g • f x ∈ S} = ∑ x, #{g : G | g • f x ∈ S} := by
    intro f
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hid := key id
  simp only [id] at hid
  rw [key f, Finset.sum_congr rfl fun x _ => card_smul_mem_eq S (f x) x, ← hid]
  rw [Finset.sum_const_nat (m := S.ncard), Finset.card_univ]
  exact fun g _ => card_smul_mem g S

open Classical in
/-- If one translate of `S` has a preimage under `f` of a different size, then some translate
has a larger preimage. -/
theorem exists_smul_card_gt (f : σ → σ) (S : Set σ) (g₀ : G)
    (h : #{x | g₀ • f x ∈ S} ≠ S.ncard) : ∃ g : G, S.ncard < #{x | g • f x ∈ S} := by
  by_contra hcon
  replace hcon : ∀ g : G, #{x | g • f x ∈ S} ≤ S.ncard := fun g => not_lt.1 fun h => hcon ⟨g, h⟩
  have hlt : ∑ g : G, #{x | g • f x ∈ S} < ∑ _g : G, S.ncard :=
    Finset.sum_lt_sum (fun g _ => hcon g) ⟨g₀, mem_univ _, lt_of_le_of_ne (hcon g₀) h⟩
  rw [sum_card_smul_preimage] at hlt
  simp at hlt

/-- Every element of `G` is realized on the states by a word of length at most `d`. -/
def Realizes (M : DFA α σ) (G : Type*) [Group G] [MulAction G σ] (d : ℕ) : Prop :=
  ∀ g : G, ∃ u : List α, u.length ≤ d ∧ ∀ q, M.evalFrom q u = g • q

omit [Fintype G] [MulAction.IsPretransitive G σ] in
open Classical in
theorem ncard_wordPreimage_append (M : DFA α σ) (w u : List α) (g : G)
    (hu : ∀ q, M.evalFrom q u = g • q) (S : Set σ) :
    (M.wordPreimage (w ++ u) S).ncard = #{x | g • M.evalFrom x w ∈ S} := by
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext x
  simp [DFA.mem_wordPreimage, DFA.evalFrom_of_append, hu]

open Classical in
/-- A word `w` that changes the size of the preimage of `S`, followed by a suitable translation,
extends `S`. -/
theorem exists_extending_of_ne (M : DFA α σ) {d : ℕ} (hreal : Realizes M G d) (S : Set σ)
    (w : List α) (g₀ : G) (h : #{x | g₀ • M.evalFrom x w ∈ S} ≠ S.ncard) :
    ∃ v : List α, v.length ≤ w.length + d ∧ S.ncard < (M.wordPreimage v S).ncard := by
  obtain ⟨g, hg⟩ := exists_smul_card_gt (fun x => M.evalFrom x w) S g₀ h
  obtain ⟨u, hul, hu⟩ := hreal g
  refine ⟨w ++ u, by rw [List.length_append]; omega, ?_⟩
  rwa [ncard_wordPreimage_append M w u g hu S]

/-- **General extension bound.** In a synchronizing DFA with $n$ states whose translations by a
transitive group are realized within `d`, every nonempty proper set extends within $n - 1 + d$
letters. -/
theorem exists_extending_general (M : DFA α σ) (hM : M.IsSynchronizing) {d : ℕ}
    (hreal : Realizes M G d) (S : Set σ) (hS : S.Nonempty) (hS' : S ≠ Set.univ) :
    ∃ v : List α, v.length ≤ Fintype.card σ - 1 + d ∧ S.ncard < (M.wordPreimage v S).ncard := by
  classical
  have hlt : S.ncard < Fintype.card σ := by
    have := Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hS')
    rwa [Set.ncard_univ, Nat.card_eq_fintype_card] at this
  obtain ⟨w, hwl, hw⟩ := exists_ncard_preimage_ne M hM S ((Set.ncard_pos).2 hS) hlt
  obtain ⟨v, hvl, hv⟩ := exists_extending_of_ne M hreal S w 1 (by
    rw [← ncard_wordPreimage_append M w [] (1 : G) (fun q => by simp) S]
    simpa using hw)
  exact ⟨v, by omega, hv⟩

/-- **Cheap extension.** If the group is a `p`-group and `p ∤ |S|`, then a letter that is not
injective, followed by a translation, extends `S`: within $d + 1$ letters. -/
theorem exists_extending_cheap {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) (M : DFA α σ) {d : ℕ}
    (hreal : Realizes M G d) (b : α) (hb : ¬ Function.Injective (M.step · b)) (S : Set σ)
    (hS : ¬ p ∣ S.ncard) :
    ∃ v : List α, v.length ≤ d + 1 ∧ S.ncard < (M.wordPreimage v S).ncard := by
  classical
  have hex : ∃ g₀ : G, #{x | g₀ • M.evalFrom x [b] ∈ S} ≠ S.ncard := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    -- the defect vector of `b`
    let v : σ → ℤ := fun y => (∑ x, if M.step x b = y then (1 : ℤ) else 0) - 1
    have hv : ∀ g : G, ∑ y, (if g • y ∈ S then v y else 0) = 0 := by
      intro g
      have h1 : ∑ y, (if g • y ∈ S then ∑ x, (if M.step x b = y then (1 : ℤ) else 0) else 0) =
          (S.ncard : ℤ) := by
        calc ∑ y, (if g • y ∈ S then ∑ x, (if M.step x b = y then (1 : ℤ) else 0) else 0)
            = ∑ y, ∑ x, (if M.step x b = y then (if g • y ∈ S then (1 : ℤ) else 0) else 0) := by
              refine Finset.sum_congr rfl fun y _ => ?_
              split_ifs <;> simp
          _ = ∑ x, ∑ y, (if M.step x b = y then (if g • y ∈ S then (1 : ℤ) else 0) else 0) :=
              Finset.sum_comm
          _ = ∑ x, (if g • M.step x b ∈ S then (1 : ℤ) else 0) := by simp
          _ = (S.ncard : ℤ) := by
              rw [← hcon g, Finset.sum_boole]
              simp
              congr!
      have h2 : ∑ y, (if g • y ∈ S then (1 : ℤ) else 0) = (S.ncard : ℤ) := by
        rw [← card_smul_mem g S, Finset.sum_boole]
      have h3 : ∀ y, (if g • y ∈ S then v y else 0) =
          (if g • y ∈ S then ∑ x, (if M.step x b = y then (1 : ℤ) else 0) else 0) -
            (if g • y ∈ S then (1 : ℤ) else 0) := by
        intro y; split_ifs <;> simp [v]
      simp only [h3, Finset.sum_sub_distrib, h1, h2, sub_self]
    have hv0 := eq_zero_of_sum_translate_eq_zero_int hG S hS v hv
    obtain ⟨x₁, x₂, hstep, hx⟩ : ∃ x₁ x₂, M.step x₁ b = M.step x₂ b ∧ x₁ ≠ x₂ := by
      simpa [Function.Injective] using hb
    have h4 := congrFun hv0 (M.step x₁ b)
    simp only [v, Pi.zero_apply, Finset.sum_boole] at h4
    have h5 : 1 < #{x | M.step x b = M.step x₁ b} :=
      Finset.one_lt_card.2 ⟨x₁, by simp, x₂, by simp [hstep], hx⟩
    omega
  obtain ⟨g₀, hg₀⟩ := hex
  obtain ⟨v, hvl, hv⟩ := exists_extending_of_ne M hreal S [b] g₀ hg₀
  exact ⟨v, by simpa [add_comm] using hvl, hv⟩

/-! ### The reset bound for a `p`-group -/

/-- The budget of the charging argument: sizes divisible by `p` pay $n - 1 + d$, the others
$d + 1$, and at most $n/p - 1$ sizes in $[2, n)$ are divisible by `p`. -/
theorem sum_charge_le {n p d : ℕ} (hp : 2 ≤ p) (hpn : p ∣ n) (hn : 2 ≤ n) :
    ∑ s ∈ Ico 2 n, (if p ∣ s then n - 1 + d else d + 1) ≤ (n - 2) * (d + n / p) := by
  have h1 : ∀ s, (if p ∣ s then n - 1 + d else d + 1) =
      (d + 1) + (if p ∣ s then n - 2 else 0) := by
    intro s; split_ifs <;> omega
  simp only [h1, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have h2 : #{s ∈ Ico 2 n | p ∣ s} ≤ n / p - 1 := by
    have hsub : {s ∈ Ico 2 n | p ∣ s} ⊆ {s ∈ Ioc 0 (n - 1) | p ∣ s} := by
      intro s hs
      simp only [mem_filter, mem_Ico, mem_Ioc] at hs ⊢
      exact ⟨⟨by omega, by omega⟩, hs.2⟩
    have h := (Finset.card_le_card hsub).trans_eq (Nat.Ioc_filter_dvd_card_eq_div (n - 1) p)
    have h3 : (n - 1) / p < n / p := by
      obtain ⟨e, rfl⟩ := hpn
      rw [Nat.mul_div_cancel_left _ (by omega)]
      apply Nat.div_lt_of_lt_mul
      omega
    omega
  have h4 : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) (by omega)
  obtain ⟨e, he⟩ : ∃ e, n / p = e + 1 := ⟨n / p - 1, by omega⟩
  rw [he] at h2 ⊢
  have h5 : #{s ∈ Ico 2 n | p ∣ s} * (n - 2) ≤ e * (n - 2) :=
    Nat.mul_le_mul_right _ (by omega)
  calc _ ≤ (n - 2) * d + (n - 2) * 1 + e * (n - 2) := Nat.add_le_add_left h5 _
    _ = (n - 2) * (d + (e + 1)) := by ring

omit [Fintype G] in
/-- A transitive action of a `p`-group on at least two points has degree divisible by `p`. -/
theorem prime_dvd_card_of_two_le {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (hn : 2 ≤ Fintype.card σ) : p ∣ Fintype.card σ := by
  obtain ⟨q0⟩ : Nonempty σ := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨k, hk⟩ := hG.card_orbit q0
  rw [MulAction.orbit_eq_univ, Nat.card_coe_set_eq, Set.ncard_univ,
    Nat.card_eq_fintype_card] at hk
  rw [hk] at hn ⊢
  rcases k with _ | k
  · simp at hn
  · exact dvd_pow_self p (Nat.succ_ne_zero k)

/-- **Reset bound for a transitive `p`-group of translations.** If a `p`-group acts transitively
on the $n$ states of a synchronizing DFA and each of its elements is realized by a word of length
at most `d`, the DFA has a reset word of length at most $1 + (n-2)(d + n/p)$. -/
theorem reset_bound_of_pgroup_action {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) (M : DFA α σ)
    (hM : M.IsSynchronizing) {d : ℕ} (hreal : Realizes M G d) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ 1 + (Fintype.card σ - 2) * (d + Fintype.card σ / p) := by
  by_cases hn : Fintype.card σ ≤ 1
  · obtain ⟨w0, p0, hp0⟩ := hM
    exact ⟨[], ⟨p0, fun q => Fintype.card_le_one_iff.1 hn q p0⟩, by simp⟩
  have hn2 : 2 ≤ Fintype.card σ := by omega
  obtain ⟨b, hb⟩ := exists_not_injective_letter M hM hn2
  obtain ⟨w, hw, hwl⟩ := reset_bound_of_card_extension M hM
    (fun s => if p ∣ s then Fintype.card σ - 1 + d else d + 1) (by
      intro S hS hS'
      by_cases hp : p ∣ S.ncard
      · simp only [ite_eq_left hp]
        exact exists_extending_general M hM hreal S hS hS'
      · simp only [ite_eq_right hp]
        exact exists_extending_cheap hG M hreal b hb S hp)
  exact ⟨w, hw, hwl.trans (Nat.add_le_add_left (sum_charge_le (Fact.out : p.Prime).two_le
    (prime_dvd_card_of_two_le hG hn2) hn2) 1)⟩

end Action

end Cerny.PGroup
