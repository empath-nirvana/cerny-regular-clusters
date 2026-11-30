/-
Copyright 2026 The Formal Conjectures Authors.
Portions ported from `Cerny.lean` by GitHub user baobingzhang.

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

public import Cerny.DFA.Classes
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Kari's theorem for Eulerian automata

If every state of a synchronizing DFA with $n$ states has exactly $|\Sigma|$ incoming transitions,
counted with multiplicity, then it has a reset word of length at most
$(n-2)(n-1) + 1 = n^2 - 3n + 3 \le (n-1)^2$.

* J. Kari, *Synchronizing finite automata on Eulerian digraphs*, Theoret. Comput. Sci. 295
  (2003), 223–232, Theorem 2.

Ported from `Cerny.lean` by baobingzhang (Apache-2.0), TheJustinSunPrize/awards#605 at
3062d340. Changes: the copied synchronizing definitions are replaced by those of
`Cerny.DFA`; the source's `pre M P w` (a `Finset`) is replaced
by the set `M.wordPreimage w P` and its `Set.ncard`; the corollary `kari_eulerian_bound_of_isEulerian` is added for `DFA.IsEulerian`.

## Main results

* `Cerny.kari_eulerian_bound`: Kari's theorem under the in-degree condition alone.
* `Cerny.kari_eulerian_bound_of_isEulerian`: the same bound for `DFA.IsEulerian`.

`DFA.IsEulerian` is the in-degree condition together with strong connectivity, so the first
theorem implies the second.

## Proof

Write $P.w^{-1} = \{q \mid q.w \in P\}$. The in-degree condition gives
$\sum_{b \in \Sigma} |P.(bw)^{-1}| = |\Sigma| \cdot |P.w^{-1}|$, so if $|P.w^{-1}| \ne |P|$ then
some word of length at most $|w|$ has $|P.w^{-1}| > |P|$. For $0 < |P| < n$ put
$x = n [P] - |P| \mathbf{1} \in \mathbb{Q}^Q$ and let $V_i$ be the span of the vectors
$q \mapsto x(q.w)$ with $|w| \le i$. If $|P.w^{-1}| = |P|$ for all $|w| \le n - 1$, then
$V_{n-1}$ lies in the hyperplane of coordinate sum zero. The chain $V_i$ stabilises before
$n - 1$, so every $V_i$ lies in that hyperplane, which a synchronizing word contradicts. Hence
each proper nonempty $P$ grows under some word of length at most $n - 1$. Starting from
$P = \{q \mid q.a = r\}$ with $|P| \ge 2$ gives the bound $(n-2)(n-1) + 1$.
-/

open Finset

namespace Cerny

section Kari

variable {α σ : Type*} [Fintype σ]

theorem ncard_eq_card_filter (P : Set σ) [DecidablePred (· ∈ P)] :
    P.ncard = (univ.filter (· ∈ P)).card := by
  rw [← Set.ncard_coe_finset, coe_filter]
  simp

variable [DecidableEq σ] [Fintype α]

/-- Kari's equation (1): $\sum_{b \in \Sigma} |R.b^{-1}| = |R| \cdot |\Sigma|$ under the
in-degree condition. -/
theorem sum_ncard_preimage_step (M : DFA α σ)
    (hE : ∀ q : σ, Fintype.card {pa : σ × α // M.step pa.1 pa.2 = q} = Fintype.card α)
    (R : Set σ) :
    ∑ b : α, (M.wordPreimage [b] R).ncard = R.ncard * Fintype.card α := by
  classical
  have h1 : ∀ r, Fintype.card {pa : σ × α // M.step pa.1 pa.2 = r} =
      ∑ pa : σ × α, if M.step pa.1 pa.2 = r then 1 else 0 := by
    intro r
    rw [Fintype.card_subtype, card_filter]
  calc ∑ b : α, (M.wordPreimage [b] R).ncard
      = ∑ b : α, ∑ q : σ, if M.step q b ∈ R.toFinset then 1 else 0 := by
        refine sum_congr rfl fun b _ => ?_
        rw [ncard_eq_card_filter, card_filter]
        exact sum_congr rfl fun q _ => by simp
    _ = ∑ pa : σ × α, if M.step pa.1 pa.2 ∈ R.toFinset then 1 else 0 := by
        rw [Fintype.sum_prod_type, sum_comm]
    _ = ∑ pa : σ × α, ∑ r ∈ R.toFinset, if M.step pa.1 pa.2 = r then 1 else 0 := by
        refine sum_congr rfl fun pa _ => ?_
        rw [sum_ite_eq]
    _ = ∑ r ∈ R.toFinset, Fintype.card {pa : σ × α // M.step pa.1 pa.2 = r} := by
        rw [sum_comm]
        exact sum_congr rfl fun r _ => (h1 r).symm
    _ = R.ncard * Fintype.card α := by
        simp only [hE, sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card']

/-- If $|P.w^{-1}| \ne |P|$, then some word $w'$ with $|w'| \le |w|$ has
$|P.w'^{-1}| > |P|$. -/
theorem exists_ncard_preimage_gt (M : DFA α σ)
    (hE : ∀ q : σ, Fintype.card {pa : σ × α // M.step pa.1 pa.2 = q} = Fintype.card α)
    (P : Set σ) :
    ∀ w : List α, (M.wordPreimage w P).ncard ≠ P.ncard →
      ∃ w' : List α, w'.length ≤ w.length ∧ P.ncard < (M.wordPreimage w' P).ncard := by
  intro w
  induction w with
  | nil => intro h; exact absurd rfl h
  | cons a v ih =>
    intro h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · by_cases hv : (M.wordPreimage v P).ncard = P.ncard
      · by_contra hno
        have hle : ∀ b : α, (M.wordPreimage (b :: v) P).ncard ≤ P.ncard := fun b =>
          not_lt.1 fun hb => hno ⟨b :: v, le_rfl, hb⟩
        have hsum := sum_ncard_preimage_step M hE (M.wordPreimage v P)
        simp only [← DFA.wordPreimage_cons, hv] at hsum
        have hlt' : ∑ b : α, (M.wordPreimage (b :: v) P).ncard < ∑ _b : α, P.ncard :=
          sum_lt_sum (fun b _ => hle b) ⟨a, mem_univ _, hlt⟩
        rw [hsum, sum_const, card_univ, smul_eq_mul, mul_comm] at hlt'
        exact lt_irrefl _ hlt'
      · obtain ⟨w', hw', hgt'⟩ := ih hv
        exact ⟨w', by simp only [List.length_cons]; omega, hgt'⟩
    · exact ⟨a :: v, le_rfl, hgt⟩

omit [DecidableEq σ] [Fintype α] in
/-- Kari's Lemmas 3 and 4, linear algebra part: in a synchronizing DFA with $n$ states, every
set $P$ with $0 < |P| < n$ has $|P.w^{-1}| \ne |P|$ for some word $w$ with $|w| \le n - 1$. -/
theorem exists_ncard_preimage_ne (M : DFA α σ) (hM : M.IsSynchronizing) (P : Set σ)
    (hP0 : 0 < P.ncard) (hP1 : P.ncard < Fintype.card σ) :
    ∃ w : List α, w.length ≤ Fintype.card σ - 1 ∧ (M.wordPreimage w P).ncard ≠ P.ncard := by
  classical
  by_contra H
  simp only [not_exists, not_and, not_not] at H
  set n := Fintype.card σ with hn
  -- `T w` is the linear map `g ↦ (q ↦ g (q.w))`
  let T : List α → (σ → ℚ) →ₗ[ℚ] (σ → ℚ) := fun w =>
    LinearMap.funLeft ℚ ℚ (fun q => M.evalFrom q w)
  let x : σ → ℚ := fun q => (if q ∈ P then (n : ℚ) else 0) - P.ncard
  let wt : (σ → ℚ) →ₗ[ℚ] ℚ := ∑ q, LinearMap.proj q
  have hwt : ∀ g : σ → ℚ, wt g = ∑ q, g q := by
    intro g; simp [wt]
  have hwtT : ∀ w, wt (T w x) = n * (((M.wordPreimage w P).ncard : ℚ) - P.ncard) := by
    intro w
    rw [hwt]
    simp only [T, x, LinearMap.funLeft_apply, sum_sub_distrib, sum_const, card_univ,
      nsmul_eq_mul, ← hn]
    rw [← sum_filter, sum_const, nsmul_eq_mul, ncard_eq_card_filter (M.wordPreimage w P)]
    simp only [DFA.mem_wordPreimage]
    ring
  let K := LinearMap.ker wt
  have hK : Module.finrank ℚ K < n := by
    have hne : K ≠ ⊤ := by
      intro h
      have : (fun _ : σ => (1 : ℚ)) ∈ K := h ▸ Submodule.mem_top
      rw [LinearMap.mem_ker, hwt] at this
      simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, Nat.cast_eq_zero, ← hn] at this
      omega
    have := Submodule.finrank_lt hne
    rwa [Module.finrank_fintype_fun_eq_card] at this
  -- the Krylov-type chain `V₀ ≤ V₁ ≤ ⋯`
  let Vs : ℕ → Submodule ℚ (σ → ℚ) := fun i =>
    Submodule.span ℚ {g | ∃ w : List α, w.length ≤ i ∧ T w x = g}
  have hmono : ∀ i j, i ≤ j → Vs i ≤ Vs j := by
    intro i j hij
    exact Submodule.span_mono fun g ⟨w, hw, hg⟩ => ⟨w, hw.trans hij, hg⟩
  have hmem : ∀ w : List α, T w x ∈ Vs w.length := fun w =>
    Submodule.subset_span ⟨w, le_rfl, rfl⟩
  have hTcons : ∀ a v g, T (a :: v) g = T [a] (T v g) := fun _ _ _ => rfl
  have hstep : ∀ i a, ∀ g ∈ Vs i, T [a] g ∈ Vs (i + 1) := by
    intro i a g hg
    have : (Vs i).map (T [a]) ≤ Vs (i + 1) := by
      rw [Submodule.map_span_le]
      rintro _ ⟨v, hv, rfl⟩
      rw [← hTcons]
      exact Submodule.subset_span ⟨a :: v, by simp only [List.length_cons]; omega, rfl⟩
    exact this ⟨g, hg, rfl⟩
  have hstable : ∀ i, Vs i = Vs (i + 1) → Vs (i + 1) = Vs (i + 2) := by
    intro i hi
    refine le_antisymm (hmono _ _ (by omega)) (Submodule.span_le.2 ?_)
    rintro _ ⟨w, hw, rfl⟩
    cases w with
    | nil => exact hmono 0 _ (by omega) (hmem [])
    | cons a v =>
      rw [hTcons]
      have hv : T v x ∈ Vs i := by
        rw [hi]
        exact hmono _ _ (by simp only [List.length_cons] at hw; omega) (hmem v)
      exact hstep i a _ hv
  have hstable' : ∀ i, Vs i = Vs (i + 1) → ∀ j, Vs (i + j) = Vs i := by
    intro i hi
    have h1 : ∀ j, Vs (i + j) = Vs (i + j + 1) := by
      intro j
      induction j with
      | zero => exact hi
      | succ j ih => exact hstable _ ih
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [← ih, ← add_assoc]; exact (h1 j).symm
  have hVK : Vs (n - 1) ≤ K := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    change T w x ∈ LinearMap.ker wt
    rw [LinearMap.mem_ker, hwtT, H w hw, sub_self, mul_zero]
  have hx0 : x ≠ 0 := by
    obtain ⟨p, hp⟩ := (Set.ncard_pos).1 hP0
    intro h
    have := congrFun h p
    simp only [x, hp, ite_true, Pi.zero_apply, sub_eq_zero, Nat.cast_inj] at this
    omega
  have hex : ∃ i, i < n - 1 ∧ Vs i = Vs (i + 1) := by
    by_contra hno
    simp only [not_exists, not_and] at hno
    have hrank : ∀ i, i ≤ n - 1 → i + 1 ≤ Module.finrank ℚ (Vs i) := by
      intro i
      induction i with
      | zero =>
        intro _
        rw [zero_add, Nat.one_le_iff_ne_zero]
        intro h0
        rw [Submodule.finrank_eq_zero] at h0
        have : x ∈ Vs 0 := hmem []
        rw [h0, Submodule.mem_bot] at this
        exact hx0 this
      | succ i ih =>
        intro hi
        have hlt : Vs i < Vs (i + 1) :=
          lt_of_le_of_ne (hmono _ _ (by omega)) (hno i (by omega))
        have := Submodule.finrank_lt_finrank_of_lt hlt
        have := ih (by omega)
        omega
    have h1 := hrank (n - 1) le_rfl
    have h2 := Submodule.finrank_mono hVK
    omega
  obtain ⟨i, hi, hVi⟩ := hex
  obtain ⟨w0, p0, hp0⟩ := hM
  have hw0 : T w0 x ∈ K := by
    apply hVK
    by_cases hl : w0.length ≤ n - 1
    · exact hmono _ _ hl (hmem w0)
    · have := hstable' i hVi (w0.length - i)
      rw [Nat.add_sub_cancel' (by omega)] at this
      have hm := hmem w0
      rw [this] at hm
      exact hmono i (n - 1) (by omega) hm
  rw [LinearMap.mem_ker, hwtT, mul_eq_zero, sub_eq_zero, Nat.cast_eq_zero, Nat.cast_inj] at hw0
  have hpre : M.wordPreimage w0 P = if p0 ∈ P then Set.univ else ∅ := by
    ext q
    split_ifs with h <;> simp [hp0, h]
  rcases hw0 with h | h
  · omega
  · rw [hpre] at h
    split_ifs at h
    · rw [Set.ncard_univ, Nat.card_eq_fintype_card] at h; omega
    · rw [Set.ncard_empty] at h; omega

/-- Kari's extension step: every nonempty set $P$ of states contains the image of some word of
length at most $(n - |P|)(n - 1)$. -/
theorem exists_range_subset (M : DFA α σ)
    (hE : ∀ q : σ, Fintype.card {pa : σ × α // M.step pa.1 pa.2 = q} = Fintype.card α)
    (hM : M.IsSynchronizing) :
    ∀ P : Set σ, P.Nonempty → ∃ w : List α, (∀ q, M.evalFrom q w ∈ P) ∧
      w.length ≤ (Fintype.card σ - P.ncard) * (Fintype.card σ - 1) := by
  intro P
  induction hd : Fintype.card σ - P.ncard using Nat.strong_induction_on generalizing P with
  | _ d ih =>
    intro hne
    by_cases hfull : P.ncard = Fintype.card σ
    · refine ⟨[], fun q => ?_, by simp⟩
      have hP : P = Set.univ :=
        Set.eq_of_subset_of_ncard_le (Set.subset_univ P)
          (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, hfull])
      rw [DFA.evalFrom_nil, hP]
      exact Set.mem_univ q
    · have hlt : P.ncard < Fintype.card σ := lt_of_le_of_ne ((Set.ncard_le_card P).trans_eq (Nat.card_eq_fintype_card)) hfull
      obtain ⟨v, hvl, hv⟩ := exists_ncard_preimage_ne M hM P ((Set.ncard_pos).2 hne) hlt
      obtain ⟨v', hv'l, hv'⟩ := exists_ncard_preimage_gt M hE P v hv
      have hne' : (M.wordPreimage v' P).Nonempty :=
        Set.nonempty_of_ncard_ne_zero (by omega)
      have hle' := (Set.ncard_le_card (M.wordPreimage v' P)).trans_eq Nat.card_eq_fintype_card
      obtain ⟨u, hu, hul⟩ :=
        ih (Fintype.card σ - (M.wordPreimage v' P).ncard) (by omega) _ rfl hne'
      refine ⟨u ++ v', fun q => ?_, ?_⟩
      · rw [DFA.evalFrom_of_append]
        exact hu q
      · rw [List.length_append]
        have h1 : Fintype.card σ - (M.wordPreimage v' P).ncard + 1 ≤ d := by omega
        calc u.length + v'.length
            ≤ (Fintype.card σ - (M.wordPreimage v' P).ncard) * (Fintype.card σ - 1) +
                (Fintype.card σ - 1) := by omega
          _ = (Fintype.card σ - (M.wordPreimage v' P).ncard + 1) * (Fintype.card σ - 1) := by
              ring
          _ ≤ d * (Fintype.card σ - 1) := Nat.mul_le_mul_right _ h1

end Kari

/-- **Kari's theorem (2003), Theorem 2.** Let $M$ be a synchronizing DFA with $n$ states over a
finite alphabet $\Sigma$ in which every state $q$ has exactly $|\Sigma|$ incoming transitions
$(p, a)$ with $p.a = q$. Then $M$ has a synchronizing word of length at most
$(n-2)(n-1) + 1 = n^2 - 3n + 3$, and in particular at most $(n-1)^2$. Strong connectivity is
not assumed. -/
theorem kari_eulerian_bound {α σ : Type*} [Fintype α] [Fintype σ] [DecidableEq σ] (M : DFA α σ)
    (hE : ∀ q : σ, Fintype.card {pa : σ × α // M.step pa.1 pa.2 = q} = Fintype.card α)
    (hM : M.IsSynchronizing) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ (Fintype.card σ - 2) * (Fintype.card σ - 1) + 1 ∧
      w.length ≤ (Fintype.card σ - 1) ^ 2 := by
  obtain ⟨w0, p0, hp0⟩ := hM
  by_cases hn : Fintype.card σ ≤ 1
  · refine ⟨[], ⟨p0, fun q => ?_⟩, by simp, by simp⟩
    exact Fintype.card_le_one_iff.1 hn q p0
  · -- some letter merges two states
    have hna : ∃ a : α, ∃ q₁ q₂ : σ, q₁ ≠ q₂ ∧ M.step q₁ a = M.step q₂ a := by
      by_contra hno
      simp only [not_exists, not_and] at hno
      have hinj : ∀ w : List α, Function.Injective fun q => M.evalFrom q w := by
        intro w
        induction w with
        | nil => exact fun q₁ q₂ h => h
        | cons a v ih =>
          intro q₁ q₂ h
          by_contra hne
          exact hno a q₁ q₂ hne (ih h)
      have : ∀ q₁ q₂ : σ, q₁ = q₂ := fun q₁ q₂ =>
        hinj w0 ((hp0 q₁).trans (hp0 q₂).symm)
      exact hn (Fintype.card_le_one_iff.2 this)
    obtain ⟨a, q₁, q₂, hq, hstep⟩ := hna
    let P : Set σ := {q | M.step q a = M.step q₁ a}
    have hP2 : 2 ≤ P.ncard := by
      have hsub : ({q₁, q₂} : Set σ) ⊆ P := by
        rintro q (rfl | rfl)
        · rfl
        · exact hstep.symm
      have := Set.ncard_le_ncard hsub
      rwa [Set.ncard_pair hq] at this
    obtain ⟨u, hu, hul⟩ := exists_range_subset M hE ⟨w0, p0, hp0⟩ P ⟨q₁, rfl⟩
    have hul' : u.length ≤ (Fintype.card σ - 2) * (Fintype.card σ - 1) :=
      hul.trans (Nat.mul_le_mul_right _ (by omega))
    refine ⟨u ++ [a], ⟨M.step q₁ a, fun q => ?_⟩, ?_, ?_⟩
    · rw [DFA.evalFrom_append_singleton]
      exact hu q
    · rw [List.length_append, List.length_singleton]
      omega
    · rw [List.length_append, List.length_singleton]
      have : (Fintype.card σ - 1) ^ 2 = (Fintype.card σ - 2) * (Fintype.card σ - 1) +
          (Fintype.card σ - 1) := by
        have e : Fintype.card σ - 1 = (Fintype.card σ - 2) + 1 := by omega
        rw [e]
        ring
      omega

/-- The Černý conjecture holds for automata satisfying Kari's in-degree condition, in the shape
of `CernyConjecture.cerny_conjecture`. -/
theorem cerny_conjecture_eulerian {α σ : Type*} [Fintype α] [Fintype σ] [DecidableEq σ]
    (M : DFA α σ)
    (hE : ∀ q : σ, Fintype.card {pa : σ × α // M.step pa.1 pa.2 = q} = Fintype.card α)
    (hM : M.IsSynchronizing) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1) ^ 2 := by
  obtain ⟨w, hw, -, h⟩ := kari_eulerian_bound M hE hM
  exact ⟨w, hw, h⟩

/-- **Kari's theorem (2003)** for `DFA.IsEulerian`: a synchronizing Eulerian DFA with $n$ states
has a synchronizing word of length at most $(n-2)(n-1) + 1 \le (n-1)^2$. -/
theorem kari_eulerian_bound_of_isEulerian {α σ : Type*} [Finite α] [Fintype σ] (M : DFA α σ)
    (hE : M.IsEulerian) (hM : M.IsSynchronizing) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length ≤ (Fintype.card σ - 2) * (Fintype.card σ - 1) + 1 ∧
      w.length ≤ (Fintype.card σ - 1) ^ 2 := by
  classical
  have := Fintype.ofFinite α
  exact kari_eulerian_bound M (fun q => by simpa only [Nat.card_eq_fintype_card] using hE.2 q) hM

end Cerny
