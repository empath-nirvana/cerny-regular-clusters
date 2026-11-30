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

public import Cerny.Historical.Extension
public import Cerny.DFA.Classes
public import Cerny.DFA.Matrix
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Permutation letters with cycles of equal length, part 1: words, controls, the filtration and the pairing

Labels such as Lemma 7.2 and Lemma S are local names: in each file, a label is attached to the
declarations of that file that state the labelled result. Letter `a` acts as a
permutation `π`. A *control* is a letter other than `a`. For a set `S` of states,
`μ(w) = |S w⁻¹|`. The row vector `u_f = 𝟙 P_f − 𝟙` satisfies
`u_f P_w [S]ᵀ = μ(f w) − μ(w)`, so "the filtration level `L_r` is orthogonal to `[S]`" is the
integer statement `Orth r`: `μ(f w) = μ(w)` for every letter `f` and every `w` with at most `r`
controls. Every claim of the proof is stated in this pairing form, except the spectral
identity of `Spectral.lean`, which also has a vector form over `ℂ` (`lemmaS`; paired form
`lemmaS_paired`).
-/

namespace Cerny.Circulant

open Finset Matrix

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq α] (M : DFA α σ)

/-- The row `u_f = 𝟙 P_f − 𝟙`: entry `q` is `|q f⁻¹| − 1`. -/
def uRow (R : Type*) [Ring R] (f : α) : σ → R :=
  (fun _ => (1 : R)) ᵥ* M.letterMatrix R f - fun _ => 1

/-- The number of controls (letters other than `a`) in a word. -/
def ctrlCount (a : α) (w : List α) : ℕ := (w.filter (· ≠ a)).length

/-- `μ(w) = |S w⁻¹|`. -/
noncomputable def mu (S : Set σ) (w : List α) : ℕ := (M.wordPreimage w S).ncard

/-- `L_r ⊥ [S]` in pairing form: `μ(f w) = μ(w)` whenever `w` has at most `r` controls. -/
def Orth (a : α) (S : Set σ) (r : ℕ) : Prop :=
  ∀ f w, ctrlCount a w ≤ r → mu M S (f :: w) = mu M S w

/-- The filtration `L_r = span{u_f P_w : w has at most r controls}`. -/
def genSpan (K : Type*) [Field K] (a : α) (r : ℕ) : Submodule K (σ → K) :=
  Submodule.span K {v | ∃ f w, ctrlCount a w ≤ r ∧ v = uRow M K f ᵥ* M.wordMatrix K w}

/-- `a^{h_0} g_1 a^{h_1} ⋯ g_r a^{h_r}`. -/
def cw (a : α) : (r : ℕ) → (Fin r → α) → (Fin (r + 1) → ℕ) → List α
  | 0, _, h => List.replicate (h 0) a
  | r + 1, g, h => List.replicate (h 0) a ++ g 0 :: cw a r (Fin.tail g) (Fin.tail h)

/-- Exponent vectors `h ∈ ℕ^{r+1}` with `Σ h ≤ B`. -/
def boxH (r B : ℕ) : Finset (Fin (r + 1) → ℕ) :=
  (Fintype.piFinset fun _ => range (B + 1)).filter fun h => ∑ i, h i ≤ B

/-- The balance hypothesis for a letter `f`: words `F_i ∋ [f]` of length at most `m + 1`
and weights `β_i > 0` with `Σ_i β_i (|C F_i⁻¹| − m) = 0` for every `π`-cycle `C`. -/
def Balanced (π : Equiv.Perm σ) (m : ℕ) (f : α) : Prop :=
  ∃ (p : ℕ) (F : Fin p → List α) (β : Fin p → ℝ), (∃ i, F i = [f]) ∧ (∀ i, 0 < β i) ∧
    (∀ i, (F i).length ≤ m + 1) ∧
    ∀ x : σ, ∑ i, β i * (((M.wordPreimage (F i) {y | π.SameCycle x y}).ncard : ℝ) - m) = 0

variable {M}

/-! ### Words and controls -/

theorem ctrlCount_nil (a : α) : ctrlCount a ([] : List α) = 0 := rfl

theorem ctrlCount_cons (a b : α) (w : List α) :
    ctrlCount a (b :: w) = (if b = a then 0 else 1) + ctrlCount a w := by
  by_cases hb : b = a <;> simp [ctrlCount, hb]
  omega

theorem ctrlCount_append (a : α) (u v : List α) :
    ctrlCount a (u ++ v) = ctrlCount a u + ctrlCount a v := by
  simp [ctrlCount, List.filter_append]

theorem ctrlCount_replicate (a : α) (k : ℕ) : ctrlCount a (List.replicate k a) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, ctrlCount_cons, ite_eq_left rfl, ih]

theorem ctrlCount_le_length (a : α) (w : List α) : ctrlCount a w ≤ w.length :=
  List.length_filter_le _ _

/-- The part of `cw` after the first block `a^{h_0}`. -/
def cwTail (a : α) : (r : ℕ) → (Fin r → α) → (Fin r → ℕ) → List α
  | 0, _, _ => []
  | r + 1, g, h => g 0 :: cw a r (Fin.tail g) h

omit [DecidableEq α] in
theorem cw_eq_replicate_append (a : α) (r : ℕ) (g : Fin r → α) (h : Fin (r + 1) → ℕ) :
    cw a r g h = List.replicate (h 0) a ++ cwTail a r g (Fin.tail h) := by
  cases r with
  | zero => simp [cw, cwTail]
  | succ r => rfl

theorem ctrlCount_cw_le (a : α) (r : ℕ) (g : Fin r → α) (h : Fin (r + 1) → ℕ) :
    ctrlCount a (cw a r g h) ≤ r := by
  induction r with
  | zero => simp [cw, ctrlCount_replicate]
  | succ r ih =>
    simp only [cw, ctrlCount_append, ctrlCount_replicate, ctrlCount_cons]
    have := ih (Fin.tail g) (Fin.tail h)
    split_ifs <;> omega

omit [DecidableEq α] in
theorem length_cw (a : α) (r : ℕ) (g : Fin r → α) (h : Fin (r + 1) → ℕ) :
    (cw a r g h).length = r + ∑ i, h i := by
  induction r with
  | zero => simp [cw]
  | succ r ih =>
    simp only [cw, List.length_append, List.length_replicate, List.length_cons, ih,
      Fin.sum_univ_succ, Fin.tail]
    ring

omit [DecidableEq α] in
theorem length_cwTail (a : α) (r : ℕ) (g : Fin r → α) (h : Fin r → ℕ) :
    (cwTail a r g h).length = r + ∑ i, h i := by
  cases r with
  | zero => simp [cwTail]
  | succ r =>
    simp only [cwTail, List.length_cons, length_cw]
    ring

theorem ctrlCount_cwTail_le (a : α) (r : ℕ) (g : Fin r → α) (h : Fin r → ℕ) :
    ctrlCount a (cwTail a r g h) ≤ r := by
  cases r with
  | zero => simp [cwTail, ctrlCount_nil]
  | succ r =>
    simp only [cwTail, ctrlCount_cons]
    have := ctrlCount_cw_le a r (Fin.tail g) h
    split_ifs <;> omega

omit [DecidableEq α] in
theorem cw_update_zero (a : α) (r : ℕ) (g : Fin r → α) (h : Fin (r + 1) → ℕ) :
    cw a r g (Function.update h 0 (h 0 + 1)) = a :: cw a r g h := by
  cases r with
  | zero => simp [cw, List.replicate_succ]
  | succ r =>
    have ht : Fin.tail (Function.update h 0 (h 0 + 1)) = Fin.tail h := by
      funext i
      simp [Fin.tail, Function.update, Fin.succ_ne_zero]
    simp only [cw, Function.update_self, ht, List.replicate_succ, List.cons_append]

/-- Every word is `cw a r g h` with `r` its number of controls. -/
theorem exists_eq_cw (a : α) (w : List α) :
    ∃ (r : ℕ) (g : Fin r → α) (h : Fin (r + 1) → ℕ),
      w = cw a r g h ∧ ctrlCount a w = r ∧ r + ∑ i, h i = w.length := by
  induction w with
  | nil => exact ⟨0, Fin.elim0, fun _ => 0, by simp [cw], rfl, by simp⟩
  | cons b w ih =>
    obtain ⟨r, g, h, rfl, hr, hlen⟩ := ih
    by_cases hb : b = a
    · subst hb
      refine ⟨r, g, Function.update h 0 (h 0 + 1), (cw_update_zero b r g h).symm, ?_, ?_⟩
      · rw [ctrlCount_cons, ite_eq_left rfl, hr, zero_add]
      · simp only [List.length_cons, ← hlen, Fin.sum_univ_succ, Function.update_self]
        have : ∀ i : Fin r, Function.update h 0 (h 0 + 1) i.succ = h i.succ := fun i => by
          simp [Function.update, Fin.succ_ne_zero]
        simp only [this]
        ring
    · refine ⟨r + 1, Fin.cons b g, Fin.cons 0 h, ?_, ?_, ?_⟩
      · simp [cw, Fin.tail_cons]
      · rw [ctrlCount_cons, ite_eq_right hb, hr]
        ring
      · simp only [List.length_cons, ← hlen, Fin.sum_cons]
        ring

/-! ### Pairing -/

omit [DecidableEq α] in
/-- **Pairing**: `u_f P_w [S]ᵀ = μ(f w) − μ(w)`. -/
theorem uRow_wordMatrix_dotProduct (K : Type*) [Field K] (S : Set σ) (f : α) (w : List α) :
    (uRow M K f ᵥ* M.wordMatrix K w) ⬝ᵥ S.indicator (fun _ => (1 : K)) =
      (mu M S (f :: w) : K) - mu M S w := by
  unfold uRow mu
  rw [Matrix.sub_vecMul, sub_dotProduct, Matrix.vecMul_vecMul, ← DFA.wordMatrix_cons]
  have h1 := M.one_vecMul_wordMatrix_dotProduct (R := K) (f :: w) S
  have h2 := M.one_vecMul_wordMatrix_dotProduct (R := K) w S
  rw [Pi.one_def] at h1 h2
  rw [h1, h2]

/-- `Orth r` says exactly that `L_r ⊥ [S]`. -/
theorem orth_iff_genSpan (K : Type*) [Field K] [CharZero K] (a : α) (S : Set σ) (r : ℕ) :
    Orth M a S r ↔
      ∀ v ∈ genSpan M K a r, v ⬝ᵥ S.indicator (fun _ => (1 : K)) = 0 := by
  constructor
  · intro h v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, w, hw, rfl⟩ := hx
      rw [uRow_wordMatrix_dotProduct, h f w hw, sub_self]
    | zero => simp
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul t x _ hx => rw [smul_dotProduct, hx, smul_zero]
  · intro h f w hw
    have := h _ (Submodule.subset_span ⟨f, w, hw, rfl⟩)
    rw [uRow_wordMatrix_dotProduct, sub_eq_zero] at this
    exact_mod_cast this

/-! ### Basic facts about `μ` -/

omit [Fintype σ] [DecidableEq σ] [DecidableEq α] in
/-- A permutation letter does not change `μ`. -/
theorem mu_cons_of_isPermutationLetter (S : Set σ) {f : α} (hf : M.IsPermutationLetter f)
    (w : List α) : mu M S (f :: w) = mu M S w := by
  unfold mu
  rw [DFA.wordPreimage_cons]
  have hinj : Function.Injective fun q => M.evalFrom q [f] := by
    intro x y hxy
    exact hf.1 (by simpa using hxy)
  have hsurj : Function.Surjective fun q => M.evalFrom q [f] := by
    intro y
    obtain ⟨x, hx⟩ := hf.2 y
    exact ⟨x, by simpa using hx⟩
  exact Set.ncard_preimage_of_injective_subset_range hinj
    (by rw [hsurj.range_eq]; exact Set.subset_univ _)

omit [Fintype σ] [DecidableEq σ] in
/-- Words without controls keep `|S|`. -/
theorem mu_eq_ncard_of_ctrlCount_eq_zero {a : α} (ha : M.IsPermutationLetter a) (S : Set σ)
    (x : List α) (hx : ctrlCount a x = 0) : mu M S x = S.ncard := by
  induction x with
  | nil => simp [mu]
  | cons b x ih =>
    rw [ctrlCount_cons] at hx
    have hb : b = a := by
      by_contra hne
      rw [ite_eq_right hne] at hx
      omega
    subst hb
    rw [mu_cons_of_isPermutationLetter S ha, ih (by rw [ite_eq_left rfl] at hx; omega)]

omit [Fintype σ] [DecidableEq σ] in
/-- **Lemma 7.6(a)**, leftmost-control deletion. If `L_r ⊥ [S]`, every word with at most `r + 1` controls
keeps `|S|`. -/
theorem mu_eq_ncard_of_orth {a : α} (ha : M.IsPermutationLetter a) {S : Set σ} {r : ℕ}
    (horth : Orth M a S r) (x : List α) (hx : ctrlCount a x ≤ r + 1) : mu M S x = S.ncard := by
  induction x with
  | nil => simp [mu]
  | cons b x ih =>
    rw [ctrlCount_cons] at hx
    by_cases hb : b = a
    · subst hb
      rw [mu_cons_of_isPermutationLetter S ha]
      exact ih (by rw [ite_eq_left rfl] at hx; omega)
    · rw [ite_eq_right hb] at hx
      rw [horth b x (by omega)]
      exact ih (by omega)

omit [Fintype σ] [DecidableEq σ] [DecidableEq α] in
theorem evalFrom_replicate {a : α} {π : Equiv.Perm σ} (hπ : ∀ q, M.step q a = π q) (x : σ)
    (k : ℕ) : M.evalFrom x (List.replicate k a) = (π ^ k) x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, DFA.evalFrom_cons, ih, hπ, pow_succ, Equiv.Perm.mul_apply]

omit [Fintype σ] [DecidableEq σ] in
theorem pow_mod_eq {π : Equiv.Perm σ} {m : ℕ} (hm : π ^ m = 1) (k : ℕ) : π ^ k = π ^ (k % m) := by
  conv_lhs => rw [← Nat.mod_add_div k m, pow_add, pow_mul, hm, one_pow, mul_one]

omit [Fintype σ] [DecidableEq σ] [DecidableEq α] in
theorem evalFrom_cw_mod {a : α} {π : Equiv.Perm σ} (hπ : ∀ q, M.step q a = π q) {m : ℕ}
    (hm : π ^ m = 1) (r : ℕ) (g : Fin r → α) (h : Fin (r + 1) → ℕ) (x : σ) :
    M.evalFrom x (cw a r g h) = M.evalFrom x (cw a r g fun i => h i % m) := by
  induction r generalizing x with
  | zero =>
    simp only [cw, evalFrom_replicate hπ]
    rw [pow_mod_eq hm (h 0)]
  | succ r ih =>
    simp only [cw, DFA.evalFrom_of_append, DFA.evalFrom_cons, evalFrom_replicate hπ]
    rw [pow_mod_eq hm (h 0)]
    exact ih (Fin.tail g) (Fin.tail h) _

omit [Fintype σ] [DecidableEq σ] [DecidableEq α] in
/-- **Lemma 7.6(c)**, periodicity. If `π^m = 1`, `μ(F · cw(g, h))` depends on `h` only modulo `m`. -/
theorem mu_append_cw_mod {a : α} {π : Equiv.Perm σ} (hπ : ∀ q, M.step q a = π q) {m : ℕ}
    (hm : π ^ m = 1) (S : Set σ) (F : List α) (r : ℕ) (g : Fin r → α) (h : Fin (r + 1) → ℕ) :
    mu M S (F ++ cw a r g h) = mu M S (F ++ cw a r g fun i => h i % m) := by
  unfold mu
  congr 1
  ext x
  simp only [DFA.mem_wordPreimage, DFA.evalFrom_of_append]
  rw [evalFrom_cw_mod hπ hm]

omit [Fintype σ] [DecidableEq σ] in
theorem pow_eq_one_of_minimalPeriod {π : Equiv.Perm σ} {m : ℕ}
    (hcyc : ∀ x, Function.minimalPeriod π x = m) : π ^ m = 1 := by
  ext x
  have := Function.isPeriodicPt_minimalPeriod π x
  rw [hcyc x] at this
  have h2 : (⇑π)^[m] x = x := this
  simpa [Equiv.Perm.coe_pow] using h2

/-- All cycles of length `m` force `m ∣ n`: `n = m · (n / m)`. -/
theorem card_eq_mul_div {π : Equiv.Perm σ} {m : ℕ} (hm : 0 < m)
    (hcyc : ∀ x, Function.minimalPeriod π x = m) :
    Fintype.card σ = m * (Fintype.card σ / m) := by
  classical
  have hparts : ∀ k ∈ π.partition.parts, k = m := by
    intro k hk
    rw [Equiv.Perm.parts_partition] at hk
    rcases Multiset.mem_add.mp hk with hk | hk
    · rw [Equiv.Perm.cycleType_def] at hk
      obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hk
      have hc' : c ∈ π.cycleFactorsFinset := hc
      have hcyc' := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc').1
      obtain ⟨x, hx⟩ := hcyc'.nonempty_support
      have hcx : c = π.cycleOf x := Equiv.Perm.cycle_is_cycleOf hx hc'
      have hmove : c x ≠ x := Equiv.Perm.mem_support.mp hx
      have hpow : ∀ k : ℕ, (c ^ k) x = (π ^ k) x := by
        intro k
        rw [hcx, Equiv.Perm.cycleOf_pow_apply_self]
      have h1 : orderOf c ∣ m := by
        apply orderOf_dvd_of_pow_eq_one
        rw [hcyc'.pow_eq_one_iff' hmove, hpow, Equiv.Perm.coe_pow, ← hcyc x]
        exact Function.isPeriodicPt_minimalPeriod _ _
      have h2 : m ∣ orderOf c := by
        rw [← hcyc x]
        apply Function.IsPeriodicPt.minimalPeriod_dvd
        change (⇑π)^[orderOf c] x = x
        rw [← Equiv.Perm.coe_pow, ← hpow, pow_orderOf_eq_one, Equiv.Perm.coe_one, id]
      change c.support.card = m
      rw [← hcyc'.orderOf]
      exact Nat.dvd_antisymm h1 h2
    · have := (Multiset.mem_replicate.mp hk).2
      subst this
      have hpos : 0 < Fintype.card σ - π.support.card := by
        have := (Multiset.mem_replicate.mp hk).1
        omega
      obtain ⟨x, hx⟩ : ∃ x, x ∉ π.support := by
        by_contra! hall
        have : (Finset.univ : Finset σ) ⊆ π.support := fun x _ => hall x
        have := Finset.card_le_card this
        rw [Finset.card_univ] at this
        omega
      have hfix : Function.IsFixedPt π x := Equiv.Perm.notMem_support.mp hx
      rw [← hcyc x, Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix]
  have hsum := π.partition.parts_sum
  rw [Multiset.eq_replicate_of_mem hparts, Multiset.sum_replicate, smul_eq_mul] at hsum
  rw [← hsum, Nat.mul_div_cancel _ hm, mul_comm]

/-! ### The filtration: generation bound and stabilisation -/

/-- Short generators: at most `r` controls and length at most `k`. -/
def shortSpan (K : Type*) [Field K] (a : α) (r k : ℕ) : Submodule K (σ → K) :=
  Submodule.span K {v | ∃ f w, ctrlCount a w ≤ r ∧ w.length ≤ k ∧
    v = uRow M K f ᵥ* M.wordMatrix K w}

/-- A chain `Y_{j+1} = Y_0 ⊔ T(Y_j)` inside `U` stabilises by step `dim U − dim Y_0`. -/
theorem chain_stable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : V →ₗ[K] V) (Y : ℕ → Submodule K V)
    (hY : ∀ j, Y (j + 1) = Y 0 ⊔ (Y j).map T) (U : Submodule K V) (hU : ∀ j, Y j ≤ U) :
    ∀ i, Y i ≤ Y (Module.finrank K U - Module.finrank K (Y 0)) := by
  have hmono : ∀ j, Y j ≤ Y (j + 1) := by
    intro j
    induction j with
    | zero => rw [hY 0]; exact le_sup_left
    | succ j ih =>
      rw [hY (j + 1), hY j]
      exact sup_le_sup_left (Submodule.map_mono (ih.trans (hY j).le)) _
  have hstab : ∀ j, Y j = Y (j + 1) → ∀ i, j ≤ i → Y i = Y j := by
    intro j hj i hi
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih => rw [hY i, ih, ← hY j, ← hj]
  have hmono' : Monotone Y := monotone_nat_of_le_succ hmono
  have hgrow : ∀ j, (∀ i < j, Y i ≠ Y (i + 1)) →
      Module.finrank K (Y 0) + j ≤ Module.finrank K (Y j) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hne
      have h1 := ih fun i hi => hne i (by omega)
      have h2 := Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne (hmono j) (hne j (by omega)))
      omega
  set N := Module.finrank K U - Module.finrank K (Y 0)
  have hfin : ∀ j, Module.finrank K (Y j) ≤ Module.finrank K U :=
    fun j => Submodule.finrank_mono (hU j)
  have hstop : ∃ j ≤ N, Y j = Y (j + 1) := by
    by_contra! hno
    have := hgrow (N + 1) fun i hi => hno i (by omega)
    have := hfin (N + 1)
    have := hfin 0
    omega
  obtain ⟨j, hjN, hj⟩ := hstop
  intro i
  rcases le_total i N with hiN | hiN
  · exact hmono' hiN
  · rw [hstab j hj i (by omega), hstab j hj N hjN]

/-- (F1) `L_r ⊆ Z`. -/
theorem genSpan_le_ker (K : Type*) [Field K] (a : α) (r : ℕ) :
    genSpan M K a r ≤ LinearMap.ker (∑ q : σ, LinearMap.proj (R := K) q) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨f, w, -, rfl⟩
  have hrow : ∀ (P : Matrix σ σ K) (v : σ → K), (∀ x, ∑ y, P x y = 1) →
      ∑ y, (v ᵥ* P) y = ∑ x, v x := by
    intro P v hP
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hP]
  have hw : ∀ x, ∑ y, M.wordMatrix K w x y = 1 := by
    intro x
    simp [DFA.wordMatrix_apply]
  have hf : ∀ x, ∑ y, M.letterMatrix K f x y = 1 := by
    intro x
    simp [DFA.letterMatrix_apply]
  simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sum_apply,
    LinearMap.proj_apply]
  rw [hrow _ _ hw]
  simp only [uRow, Pi.sub_apply, Finset.sum_sub_distrib]
  rw [hrow _ _ hf]
  simp

/-- (F5) `d_r ≤ n − 1`. -/
theorem finrank_genSpan_le (K : Type*) [Field K] (a : α) (r : ℕ) :
    Module.finrank K (genSpan M K a r) ≤ Fintype.card σ - 1 := by
  classical
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨p⟩⟩
  · have h0 : Module.finrank K (σ → K) = 0 := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_eq_zero]
    have := Submodule.finrank_le (genSpan M K a r)
    omega
  have hle := Submodule.finrank_mono (genSpan_le_ker (M := M) K a r)
  have hsurj : LinearMap.range (∑ q : σ, LinearMap.proj (R := K) (φ := fun _ : σ => K) q) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    refine ⟨Pi.single p c, ?_⟩
    simp [LinearMap.sum_apply, Pi.single_apply]
  have hrank := LinearMap.finrank_range_add_finrank_ker
    (∑ q : σ, LinearMap.proj (R := K) (φ := fun _ : σ => K) q)
  rw [hsurj, finrank_top, Module.finrank_fintype_fun_eq_card, Module.finrank_self] at hrank
  omega

/-- Lemma 7.2 helper: `shortSpan` is monotone in both indices. -/
theorem shortSpan_mono (K : Type*) [Field K] (a : α) {r r' k k' : ℕ} (hr : r ≤ r')
    (hk : k ≤ k') : shortSpan (M := M) K a r k ≤ shortSpan (M := M) K a r' k' := by
  apply Submodule.span_mono
  rintro _ ⟨f, w, hw, hl, rfl⟩
  exact ⟨f, w, hw.trans hr, hl.trans hk, rfl⟩

/-- Lemma 7.2 helper (F2): `L_{r−1} ⊆ L_r`. -/
theorem genSpan_mono (K : Type*) [Field K] (a : α) {r r' : ℕ} (hr : r ≤ r') :
    genSpan M K a r ≤ genSpan M K a r' := by
  apply Submodule.span_mono
  rintro _ ⟨f, w, hw, rfl⟩
  exact ⟨f, w, hw.trans hr, rfl⟩

theorem shortSpan_le_genSpan (K : Type*) [Field K] (a : α) (r k : ℕ) :
    shortSpan (M := M) K a r k ≤ genSpan M K a r := by
  apply Submodule.span_mono
  rintro _ ⟨f, w, hw, -, rfl⟩
  exact ⟨f, w, hw, rfl⟩

/-- Lemma 7.2 helper: `L_r = ⨆_k short(r, k)`. -/
theorem genSpan_le_iSup_shortSpan (K : Type*) [Field K] (a : α) (r : ℕ) :
    genSpan M K a r ≤ ⨆ k, shortSpan (M := M) K a r k := by
  apply Submodule.span_le.mpr
  rintro _ ⟨f, w, hw, rfl⟩
  exact Submodule.mem_iSup_of_mem w.length (Submodule.subset_span ⟨f, w, hw, le_rfl, rfl⟩)

/-- (F3) `L_r T ⊆ L_r`: appending `a` keeps the number of controls. -/
theorem genSpan_map_le (K : Type*) [Field K] (a : α) (r : ℕ) :
    (genSpan M K a r).map (Matrix.vecMulLinear (M.letterMatrix K a)) ≤ genSpan M K a r := by
  rw [Submodule.map_le_iff_le_comap]
  apply Submodule.span_le.mpr
  rintro _ ⟨f, w, hw, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  refine Submodule.subset_span ⟨f, w ++ [a], ?_, ?_⟩
  · rw [ctrlCount_append, ctrlCount_cons, ite_eq_left rfl, ctrlCount_nil]
    omega
  · show uRow M K f ᵥ* M.wordMatrix K w ᵥ* M.letterMatrix K a = _
    rw [DFA.wordMatrix_append, ← Matrix.vecMul_vecMul]
    congr 1
    simp [DFA.wordMatrix]

/-- Lemma 7.2, chain step at level `0`: a word without controls is `ε` or ends in `a`. -/
theorem shortSpan_zero_succ (K : Type*) [Field K] (a : α) (j : ℕ) :
    shortSpan (M := M) K a 0 (j + 1) = shortSpan (M := M) K a 0 0 ⊔
      (shortSpan (M := M) K a 0 j).map (Matrix.vecMulLinear (M.letterMatrix K a)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨f, w, hw, hl, rfl⟩
    rcases List.eq_nil_or_concat w with rfl | ⟨w', b, rfl⟩
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨f, [], hw, le_rfl, rfl⟩)
    · rw [List.concat_eq_append] at hw hl ⊢
      rw [ctrlCount_append, ctrlCount_cons, ctrlCount_nil] at hw
      have hb : b = a := by
        by_contra hne
        rw [ite_eq_right hne] at hw
        omega
      subst hb
      apply Submodule.mem_sup_right
      simp only [List.length_append, List.length_singleton] at hl
      refine ⟨uRow M K f ᵥ* M.wordMatrix K w',
        Submodule.subset_span ⟨f, w', by omega, by omega, rfl⟩, ?_⟩
      show uRow M K f ᵥ* M.wordMatrix K w' ᵥ* M.letterMatrix K b = _
      rw [DFA.wordMatrix_append, ← Matrix.vecMul_vecMul]
      congr 1
      simp [DFA.wordMatrix]
  · apply sup_le (shortSpan_mono K a le_rfl (Nat.zero_le _))
    rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨f, w, hw, hl, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    refine Submodule.subset_span ⟨f, w ++ [a], ?_, by simp; omega, ?_⟩
    · rw [ctrlCount_append, ctrlCount_cons, ite_eq_left rfl, ctrlCount_nil]
      omega
    · show uRow M K f ᵥ* M.wordMatrix K w ᵥ* M.letterMatrix K a = _
      rw [DFA.wordMatrix_append, ← Matrix.vecMul_vecMul]
      congr 1
      simp [DFA.wordMatrix]

/-- Lemma 7.2 helper: appending a letter `b` maps `short(r', k)` into
`short(r' + [b ≠ a], k + 1)`. -/
theorem shortSpan_map_le (K : Type*) [Field K] (a b : α) (r' k : ℕ) :
    (shortSpan (M := M) K a r' k).map (Matrix.vecMulLinear (M.letterMatrix K b)) ≤
      shortSpan (M := M) K a (r' + if b = a then 0 else 1) (k + 1) := by
  rw [Submodule.map_le_iff_le_comap]
  apply Submodule.span_le.mpr
  rintro _ ⟨f, w, hw, hl, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  refine Submodule.subset_span ⟨f, w ++ [b], ?_, by simp; omega, ?_⟩
  · rw [ctrlCount_append, ctrlCount_cons, ctrlCount_nil]
    split_ifs <;> omega
  · show uRow M K f ᵥ* M.wordMatrix K w ᵥ* M.letterMatrix K b = _
    rw [DFA.wordMatrix_append, ← Matrix.vecMul_vecMul]
    congr 1
    simp [DFA.wordMatrix]

/-- Lemma 7.2, chain step at level `r ≥ 1`. Put `Y_j = L_{r−1} + short(r, d + j)` with
`d = d_{r−1}` and `L_{r−1} = short(r − 1, d − 1)`. Then `Y_{j+1} = Y_0 + Y_j T`: a new word ends
in `a` (it comes from `Y_j T`) or in a control `g` (then it is `L_{r−1} P_g ⊆ short(r, d)`). -/
theorem chainY_succ (K : Type*) [Field K] (a : α) {r d : ℕ} (hr : 1 ≤ r)
    (hprev : genSpan M K a (r - 1) ≤ shortSpan (M := M) K a (r - 1) (d - 1))
    (hd : d = 0 → genSpan M K a (r - 1) = ⊥) (j : ℕ) :
    genSpan M K a (r - 1) ⊔ shortSpan (M := M) K a r (d + (j + 1)) =
      (genSpan M K a (r - 1) ⊔ shortSpan (M := M) K a r (d + 0)) ⊔
        (genSpan M K a (r - 1) ⊔ shortSpan (M := M) K a r (d + j)).map
          (Matrix.vecMulLinear (M.letterMatrix K a)) := by
  apply le_antisymm
  · apply sup_le
    · exact le_sup_left.trans le_sup_left
    · apply Submodule.span_le.mpr
      rintro _ ⟨f, w, hw, hl, rfl⟩
      by_cases hwd : w.length ≤ d + 0
      · exact Submodule.mem_sup_left
          (Submodule.mem_sup_right (Submodule.subset_span ⟨f, w, hw, hwd, rfl⟩))
      · rcases List.eq_nil_or_concat w with rfl | ⟨w', b, rfl⟩
        · simp at hwd
        · rw [List.concat_eq_append] at hw hl hwd ⊢
          simp only [List.length_append, List.length_singleton] at hl hwd
          have hsplit : uRow M K f ᵥ* M.wordMatrix K (w' ++ [b]) =
              Matrix.vecMulLinear (M.letterMatrix K b) (uRow M K f ᵥ* M.wordMatrix K w') := by
            show _ = uRow M K f ᵥ* M.wordMatrix K w' ᵥ* M.letterMatrix K b
            rw [DFA.wordMatrix_append, ← Matrix.vecMul_vecMul]
            congr 1
            simp [DFA.wordMatrix]
          rw [ctrlCount_append, ctrlCount_cons, ctrlCount_nil] at hw
          by_cases hb : b = a
          · subst hb
            rw [ite_eq_left rfl] at hw
            apply Submodule.mem_sup_right
            rw [hsplit]
            exact Submodule.mem_map_of_mem
              (Submodule.mem_sup_right (Submodule.subset_span ⟨f, w', by omega, by omega, rfl⟩))
          · rw [ite_eq_right hb] at hw
            apply Submodule.mem_sup_left
            apply Submodule.mem_sup_right
            have hin : uRow M K f ᵥ* M.wordMatrix K w' ∈ genSpan M K a (r - 1) :=
              Submodule.subset_span ⟨f, w', by omega, rfl⟩
            rcases Nat.eq_zero_or_pos d with hd0 | hdpos
            · rw [hd hd0] at hin
              rw [(Submodule.mem_bot K).mp hin, map_zero] at hsplit
              rw [hsplit]
              exact Submodule.zero_mem _
            · rw [hsplit]
              have := shortSpan_map_le (M := M) K a b (r - 1) (d - 1)
                (Submodule.mem_map_of_mem (hprev hin))
              rw [ite_eq_right hb, show r - 1 + 1 = r by omega, show d - 1 + 1 = d + 0 by omega] at this
              exact this
  · apply sup_le
    · apply sup_le le_sup_left
      exact le_sup_of_le_right (shortSpan_mono K a le_rfl (by omega))
    · rw [Submodule.map_sup]
      apply sup_le
      · exact (genSpan_map_le K a (r - 1)).trans le_sup_left
      · refine (shortSpan_map_le K a a r (d + j)).trans ?_
        rw [ite_eq_left rfl, add_zero]
        exact le_sup_of_le_right (shortSpan_mono K a le_rfl (by omega))

/-- **Lemma 7.2**, core: `L_r` is spanned by generators of length at most `d_r − 1`. -/
theorem genSpan_le_shortSpan (K : Type*) [Field K] (a : α) (r : ℕ) :
    genSpan M K a r ≤ shortSpan (M := M) K a r (Module.finrank K (genSpan M K a r) - 1) := by
  induction r with
  | zero =>
    set Y : ℕ → Submodule K (σ → K) := fun j => shortSpan (M := M) K a 0 j with hYdef
    have hY : ∀ j, Y (j + 1) = Y 0 ⊔ (Y j).map (Matrix.vecMulLinear (M.letterMatrix K a)) :=
      fun j => shortSpan_zero_succ K a j
    have hstab := chain_stable _ Y hY (genSpan M K a 0) fun j => shortSpan_le_genSpan K a 0 j
    have hall : genSpan M K a 0 ≤ Y (Module.finrank K (genSpan M K a 0) -
        Module.finrank K (Y 0)) :=
      (genSpan_le_iSup_shortSpan K a 0).trans (iSup_le hstab)
    by_cases h0 : Y 0 = ⊥
    · have hz : genSpan M K a 0 = ⊥ := by
        have hz : ∀ j, Y j = ⊥ := by
          intro j
          induction j with
          | zero => exact h0
          | succ j ih => rw [hY j, h0, ih, Submodule.map_bot, sup_bot_eq]
        exact le_bot_iff.mp (hall.trans (hz _).le)
      rw [hz]
      exact bot_le
    · have hpos : 0 < Module.finrank K (Y 0) :=
        Nat.pos_of_ne_zero fun h => h0 (Submodule.finrank_eq_zero.mp h)
      exact hall.trans (shortSpan_mono K a le_rfl (by omega))
  | succ r ih =>
    set d := Module.finrank K (genSpan M K a r) with hd
    set Y : ℕ → Submodule K (σ → K) :=
      fun j => genSpan M K a r ⊔ shortSpan (M := M) K a (r + 1) (d + j) with hYdef
    have hdz : d = 0 → genSpan M K a (r + 1 - 1) = ⊥ := by
      intro h0
      simpa using Submodule.finrank_eq_zero.mp h0
    have hY : ∀ j, Y (j + 1) = Y 0 ⊔ (Y j).map (Matrix.vecMulLinear (M.letterMatrix K a)) := by
      intro j
      have := chainY_succ (M := M) K a (r := r + 1) (d := d) (by omega) (by simpa using ih) hdz j
      simpa [Y] using this
    have hU : ∀ j, Y j ≤ genSpan M K a (r + 1) := fun j =>
      sup_le (genSpan_mono K a (by omega)) (shortSpan_le_genSpan K a _ _)
    have hstab := chain_stable _ Y hY _ hU
    set N := Module.finrank K (genSpan M K a (r + 1)) - Module.finrank K (Y 0) with hN
    have hall : genSpan M K a (r + 1) ≤ Y N := by
      refine (genSpan_le_iSup_shortSpan K a (r + 1)).trans (iSup_le fun k => ?_)
      exact (shortSpan_mono K a le_rfl (Nat.le_add_left k d)).trans (le_sup_right.trans (hstab k))
    have hdY : d ≤ Module.finrank K (Y 0) := Submodule.finrank_mono le_sup_left
    have hYU : Module.finrank K (Y 0) ≤ Module.finrank K (genSpan M K a (r + 1)) :=
      Submodule.finrank_mono (hU 0)
    by_cases heq : Module.finrank K (Y 0) = d
    · have hY0 : genSpan M K a r = Y 0 :=
        Submodule.eq_of_le_of_finrank_eq le_sup_left heq.symm
      have hall' : ∀ j, Y j = genSpan M K a r := by
        intro j
        induction j with
        | zero => exact hY0.symm
        | succ j ih' =>
          rw [hY j, ih', ← hY0]
          exact sup_eq_left.mpr (genSpan_map_le K a r)
      have h1 : genSpan M K a (r + 1) ≤ genSpan M K a r := hall.trans (hall' N).le
      have h2 : Module.finrank K (genSpan M K a (r + 1)) = d :=
        le_antisymm (Submodule.finrank_mono h1) (Submodule.finrank_mono (genSpan_mono K a (by omega)))
      rw [h2]
      exact h1.trans (ih.trans (shortSpan_mono K a (by omega) le_rfl))
    · refine hall.trans (sup_le ?_ ?_)
      · exact ih.trans (shortSpan_mono K a (by omega) (by omega))
      · exact shortSpan_mono K a le_rfl (by omega)

/-- **Lemma 7.2** (generation bound). `L_r` is spanned by the
generators with at most `r` controls and length at most `n − 2`. -/
theorem genSpan_eq_span_short (K : Type*) [Field K] (a : α) (r : ℕ) :
    genSpan M K a r = Submodule.span K {v | ∃ f w, ctrlCount a w ≤ r ∧
      w.length ≤ Fintype.card σ - 2 ∧ v = uRow M K f ᵥ* M.wordMatrix K w} := by
  apply le_antisymm
  · refine (genSpan_le_shortSpan K a r).trans (Submodule.span_mono ?_)
    rintro _ ⟨f, w, hw, hlen, rfl⟩
    have := finrank_genSpan_le (M := M) K a r
    exact ⟨f, w, hw, by omega, rfl⟩
  · apply Submodule.span_mono
    rintro _ ⟨f, w, hw, -, rfl⟩
    exact ⟨f, w, hw, rfl⟩

/-- Pairing form of the generation bound: short words suffice for `Orth r`. -/
theorem orth_of_short {a : α} {S : Set σ} {r : ℕ}
    (h : ∀ f w, ctrlCount a w ≤ r → w.length ≤ Fintype.card σ - 2 →
      mu M S (f :: w) = mu M S w) : Orth M a S r := by
  rw [orth_iff_genSpan ℚ, genSpan_eq_span_short]
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, w, hw, hlen, rfl⟩ := hx
    rw [uRow_wordMatrix_dotProduct, h f w hw hlen, sub_self]
  | zero => simp
  | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
  | smul t x _ hx => rw [smul_dotProduct, hx, smul_zero]

/-! ### Balance in pairing form -/

/-- `π`-cycles of length `m`: for every `z`, `#{s < m : π^s z = y} = [z ~ y]`. -/
theorem card_pow_eq_of_minimalPeriod {π : Equiv.Perm σ} {m : ℕ}
    (hcyc : ∀ x, Function.minimalPeriod π x = m) (z y : σ) :
    ((range m).filter fun s => (π ^ s) z = y).card = if π.SameCycle z y then 1 else 0 := by
  split_ifs with hzy
  · rw [Finset.card_eq_one]
    obtain ⟨i, hi⟩ := hzy.exists_pow_eq'
    have hm := hcyc z
    have hper : Function.IsPeriodicPt π (orderOf π) z := by
      change (⇑π)^[orderOf π] z = z
      rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one, Equiv.Perm.coe_one, id]
    have hmpos : 0 < m := hm ▸ hper.minimalPeriod_pos (orderOf_pos π)
    have hval : (⇑π)^[i % m] z = y := by
      rw [← hm, Function.iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow, hi.2]
    refine ⟨i % m, ?_⟩
    ext s
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hs, hsz⟩
      have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := ⇑π) (x := z)
      rw [hm] at hinj
      apply hinj (Set.mem_Iio.mpr hs) (Set.mem_Iio.mpr (Nat.mod_lt _ hmpos))
      change (⇑π)^[s] z = (⇑π)^[i % m] z
      rw [hval, ← Equiv.Perm.coe_pow, hsz]
    · rintro rfl
      exact ⟨Nat.mod_lt _ hmpos, by rw [Equiv.Perm.coe_pow, hval]⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s _ hs
    exact hzy ⟨s, by simpa using hs⟩

omit [DecidableEq α] in
/-- **Lemma 7.7**, paired with `[S]`. For balancing words and weights,
`Σ_i β_i Σ_{s<m} (μ(F_i a^s x) − μ(a^s x)) = 0` for every word `x`. -/
theorem sum_balance {a : α} {π : Equiv.Perm σ} (hπ : ∀ q, M.step q a = π q) {m : ℕ}
    (hcyc : ∀ x, Function.minimalPeriod π x = m) (S : Set σ) {p : ℕ} (F : Fin p → List α)
    (β : Fin p → ℝ)
    (hF : ∀ x : σ, ∑ i, β i * (((M.wordPreimage (F i) {y | π.SameCycle x y}).ncard : ℝ) - m) = 0)
    (x : List α) :
    ∑ i, β i * ∑ s ∈ range m, ((mu M S (F i ++ List.replicate s a ++ x) : ℝ) -
      mu M S (List.replicate s a ++ x)) = 0 := by
  classical
  set X := M.wordPreimage x S
  have hmu : ∀ u : List α, (mu M S (u ++ x) : ℝ) = ∑ q, if M.evalFrom q u ∈ X then 1 else 0 := by
    intro u
    unfold mu
    rw [DFA.wordPreimage_append, Set.ncard_eq_toFinset_card']
    simp [Finset.sum_boole, DFA.mem_wordPreimage, X]
  have hcount : ∀ z : σ, (∑ s ∈ range m, if (π ^ s) z ∈ X then (1 : ℝ) else 0) =
      ∑ y, if y ∈ X then (if π.SameCycle z y then 1 else 0) else 0 := by
    intro z
    have : ∀ s, (if (π ^ s) z ∈ X then (1 : ℝ) else 0) =
        ∑ y, if y ∈ X then (if (π ^ s) z = y then 1 else 0) else 0 := by
      intro s
      rw [Finset.sum_eq_single ((π ^ s) z)]
      · simp
      · intro y _ hy
        simp [Ne.symm hy]
      · simp
    simp_rw [this]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    split_ifs with hy
    · have := card_pow_eq_of_minimalPeriod hcyc z y
      rw [Finset.card_filter] at this
      split_ifs at this ⊢
      exact_mod_cast this
    · simp
      intro s _ h
      exact (by assumption : ¬π.SameCycle z y) ⟨s, by simpa [zpow_natCast] using h⟩
    simp
  have hF' : ∀ u : List α, (∑ s ∈ range m, (mu M S (u ++ List.replicate s a ++ x) : ℝ)) =
      ∑ y, if y ∈ X then ((M.wordPreimage u {z | π.SameCycle y z}).ncard : ℝ) else 0 := by
    intro u
    simp_rw [List.append_assoc, ← List.append_assoc u, hmu, DFA.evalFrom_of_append,
      evalFrom_replicate hπ]
    rw [Finset.sum_comm]
    simp_rw [hcount]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    split_ifs with hy
    · rw [Set.ncard_eq_toFinset_card']
      rw [Finset.sum_boole]
      congr 2
      ext q
      simp [DFA.mem_wordPreimage, Equiv.Perm.sameCycle_comm]
    · simp
  have hconst : ∀ s, (mu M S (List.replicate s a ++ x) : ℝ) = (∑ y, if y ∈ X then (1 : ℝ) else 0) := by
    intro s
    rw [hmu]
    simp_rw [evalFrom_replicate hπ]
    exact Equiv.sum_comp (π ^ s) fun y => if y ∈ X then (1 : ℝ) else 0
  simp_rw [Finset.sum_sub_distrib, hF', hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  have key : ∀ (c : ℝ) (P : Prop) [Decidable P],
      ((if P then c else 0) - (m : ℝ) * if P then 1 else 0) = if P then c - m else 0 := by
    intro c P _
    split_ifs <;> simp
  simp_rw [key, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro y _
  by_cases hy : y ∈ X
  · simp only [hy, ite_true]
    exact hF y
  · simp [hy]

omit [DecidableEq α] in
/-- **Case `r ≤ c − 2`**: the length count. -/
theorem length_le_of_low {m c r : ℕ} (hr : r + 2 ≤ c) {F : List α} (hF : F.length ≤ m + 1)
    {s : ℕ} (hs : s < m) (ρ : Fin r → ℕ) (hρ : ∀ i, ρ i < m) :
    F.length + s + r + ∑ i, ρ i ≤ m * c := by
  have hm : 1 ≤ m := by omega
  have hsum : ∑ i, ρ i ≤ r * (m - 1) := by
    calc ∑ i, ρ i ≤ ∑ _i : Fin r, (m - 1) := Finset.sum_le_sum fun i _ => by
            have := hρ i
            omega
      _ = r * (m - 1) := by simp
  have h1 : r * (m - 1) + r = r * m := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  have h2 : (r + 2) * m ≤ c * m := Nat.mul_le_mul_right m hr
  have h3 : (r + 2) * m = 2 * m + r * m := by ring
  have h4 : m * c = c * m := mul_comm _ _
  set t := r * (m - 1)
  set u := r * m
  set v := (r + 2) * m
  set w := c * m
  omega

end Cerny.Circulant
