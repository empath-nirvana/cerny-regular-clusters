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

public import Cerny.Historical.Circulant.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

/-!
# Permutation letters with cycles of equal length, part 2: the signed coefficients and Lemma K

`κ_k = [t^k] (1 + t + ⋯ + t^{m−1}) (t^m − 1)^{c−1}`. Grouping the signed sum of `lemmaS`
(`Spectral.lean`) by residues modulo `m` gives the aggregated coefficients `K(ρ)`. Lemma K:
`K(ρ) = C(r − i₀, c − 1 − i₀) > 0` for `r ≥ c − 1`.
-/

namespace Cerny.Circulant

open Finset Polynomial

/-- `κ_k`. -/
noncomputable def kappa (m c k : ℕ) : ℤ :=
  ((∑ s ∈ range m, (X : ℤ[X]) ^ s) * (X ^ m - 1) ^ (c - 1)).coeff k

/-- Residue vectors `ρ ∈ [0, m)^{r+1}` with `r + |ρ| ≤ mc − 1`. -/
def resBox (m c r : ℕ) : Finset (Fin (r + 1) → ℕ) :=
  (Fintype.piFinset fun _ => range m).filter fun ρ => r + ∑ i, ρ i ≤ m * c - 1

/-- `K(ρ) = Σ κ_{r + |ρ| + m|e|}` over `e ∈ ℕ^{r+1}` with `r + |ρ| + m|e| ≤ mc − 1`. -/
noncomputable def aggK (m c r : ℕ) (ρ : Fin (r + 1) → ℕ) : ℤ :=
  ∑ e ∈ boxH r ((m * c - 1 - (r + ∑ i, ρ i)) / m), kappa m c (r + ∑ i, ρ i + m * ∑ i, e i)

/-- `(X^m − 1)^{c−1} = Σ_{i<c} (−1)^{c−1−i} C(c−1, i) X^{mi}`. -/
theorem pow_X_pow_sub_one (m c : ℕ) (hc : 0 < c) :
    ((X : ℤ[X]) ^ m - 1) ^ (c - 1) =
      ∑ i ∈ range c, C ((-1) ^ (c - 1 - i) * ((c - 1).choose i : ℤ)) * X ^ (m * i) := by
  rw [sub_eq_add_neg, add_pow]
  have hc' : c - 1 + 1 = c := by omega
  rw [hc']
  apply Finset.sum_congr rfl
  intro i _
  rw [← pow_mul, neg_one_pow_eq_pow_mod_two]
  simp only [C_mul, C_pow, C_neg, C_1, map_natCast]
  rw [← neg_one_pow_eq_pow_mod_two]
  ring

/-- **(7.1)** `κ` is constant on blocks: `κ_k = (−1)^{c−1−i} C(c−1, i)` for `im ≤ k < (i+1)m`, `i < c`. -/
theorem kappa_eq_block {m c k : ℕ} (hm : 0 < m) (hc : 0 < c) (hk : k < m * c) :
    kappa m c k = (-1) ^ (c - 1 - k / m) * ((c - 1).choose (k / m) : ℤ) := by
  unfold kappa
  rw [pow_X_pow_sub_one m c hc, Finset.sum_mul, finsetSum_coeff]
  simp_rw [Finset.mul_sum, finsetSum_coeff]
  -- the term (s, i) contributes iff s + m i = k, i.e. i = k / m and s = k % m
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single (k / m)]
  · rw [Finset.sum_eq_single (k % m)]
    · rw [← mul_assoc, mul_comm (X ^ _) (C _), mul_assoc, ← pow_add, coeff_C_mul_X_pow,
        ite_eq_left (Nat.mod_add_div k m).symm]
    · intro s _ hs
      rw [← mul_assoc, mul_comm (X ^ _) (C _), mul_assoc, ← pow_add, coeff_C_mul_X_pow, ite_eq_right]
      have := Nat.mod_add_div k m
      omega
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.mod_lt k hm)) h
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro s hs
    rw [← mul_assoc, mul_comm (X ^ _) (C _), mul_assoc, ← pow_add, coeff_C_mul_X_pow, ite_eq_right]
    intro h
    apply hi
    rw [h, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (mem_range.1 hs), zero_add]
  · intro h
    exact absurd (Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr (by linarith))) h

/-- `κ_k = 1` on the top block `n − m ≤ k ≤ n − 1`. -/
theorem kappa_eq_one_of_top {m c k : ℕ} (hm : 0 < m) (hc : 0 < c) (hk1 : m * (c - 1) ≤ k)
    (hk2 : k < m * c) : kappa m c k = 1 := by
  rw [kappa_eq_block hm hc hk2]
  have hkm : k / m = c - 1 := by
    apply le_antisymm
    · have := (Nat.div_lt_iff_lt_mul hm).mpr (by rw [mul_comm] at hk2; exact hk2)
      omega
    · exact (Nat.le_div_iff_mul_le hm).mpr (by rw [mul_comm]; exact hk1)
  rw [hkm]
  simp

/-- **Case `r ≥ c − 1`**: aggregation by residues. For `v` that depends on each `h_i` only modulo `m`,
`Σ_{|h| ≤ mc−1−r} κ_{r+|h|} v(h) = Σ_ρ K(ρ) v(ρ)`. -/
theorem sum_kappa_eq_sum_aggK {m c r : ℕ} (hm : 0 < m) (hr : r ≤ m * c - 1)
    (v : (Fin (r + 1) → ℕ) → ℤ) (hv : ∀ h, v h = v fun i => h i % m) :
    ∑ h ∈ boxH r (m * c - 1 - r), kappa m c (r + ∑ i, h i) * v h =
      ∑ ρ ∈ resBox m c r, aggK m c r ρ * v ρ := by
  unfold aggK
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij' (fun x _ => fun i => x.1 i + m * x.2 i)
    (fun h _ => ⟨fun i => h i % m, fun i => h i / m⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨ρ, e⟩ hx
    simp only [Finset.mem_sigma, resBox, boxH, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_range] at hx ⊢
    obtain ⟨⟨hρ, hρs⟩, he, hes⟩ := hx
    have hes' := (Nat.le_div_iff_mul_le hm).mp hes
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    refine ⟨fun i => ?_, by rw [mul_comm] at hes'; omega⟩
    have : ρ i + m * e i ≤ ∑ j, (ρ j + m * e j) :=
      Finset.single_le_sum (f := fun j => ρ j + m * e j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at this
    rw [mul_comm] at hes'
    omega
  · intro h hh
    simp only [Finset.mem_sigma, resBox, boxH, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_range] at hh ⊢
    obtain ⟨-, hhs⟩ := hh
    have hsplit : ∑ i, h i = ∑ i, h i % m + m * ∑ i, h i / m := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (Nat.mod_add_div (h i) m).symm
    refine ⟨⟨fun i => Nat.mod_lt _ hm, by omega⟩, fun i => ?_, ?_⟩
    · have hle : h i / m ≤ ∑ i, h i / m :=
        Finset.single_le_sum (f := fun j => h j / m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hle2 : ∑ i, h i / m ≤ (m * c - 1 - (r + ∑ i, h i % m)) / m := by
        apply (Nat.le_div_iff_mul_le hm).mpr
        rw [mul_comm]
        omega
      omega
    · apply (Nat.le_div_iff_mul_le hm).mpr
      rw [mul_comm]
      omega
  · rintro ⟨ρ, e⟩ hx
    simp only [Finset.mem_sigma, resBox, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_range] at hx
    simp only [Sigma.mk.injEq]
    refine ⟨funext fun i => ?_, ?_⟩
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hx.1.1 i)]
    · apply heq_of_eq
      funext i
      rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (hx.1.1 i), zero_add]
  · intro h _
    funext i
    exact Nat.mod_add_div (h i) m
  · rintro ⟨ρ, e⟩ hx
    simp only [Finset.mem_sigma, resBox, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_range] at hx
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← add_assoc]
    congr 1
    rw [hv (fun i => ρ i + m * e i)]
    congr 1
    funext i
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hx.1.1 i)]

/-- Stars and bars: `#{e ∈ ℕ^{r+1} : |e| = j} = C(j + r, r)`. -/
theorem card_sum_eq (r j : ℕ) :
    ((boxH r j).filter fun e => ∑ i, e i = j).card = (j + r).choose r := by
  classical
  induction r generalizing j with
  | zero =>
    have hset : ((boxH 0 j).filter fun e => ∑ i, e i = j) = {fun _ => j} := by
      ext e
      simp only [boxH, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
        Finset.mem_singleton]
      constructor
      · rintro ⟨-, he⟩
        have he' : e 0 = j := by simpa using he
        funext i
        rw [Fin.fin_one_eq_zero i, he']
      · rintro rfl
        exact ⟨⟨fun _ => Nat.lt_succ_self j, by simp⟩, by simp⟩
    rw [hset, Finset.card_singleton, Nat.choose_zero_right]
  | succ r ih =>
    have hmaps : ∀ e ∈ (boxH (r + 1) j).filter (fun e => ∑ i, e i = j), e 0 ∈ range (j + 1) := by
      intro e he
      simp only [boxH, Finset.mem_filter, Fintype.mem_piFinset] at he
      exact he.1.1 0
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ a ∈ range (j + 1),
        (((boxH (r + 1) j).filter fun e => ∑ i, e i = j).filter fun e => e 0 = a).card =
          (j - a + r).choose r := by
      intro a ha
      have haj : a ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [← ih (j - a)]
      apply Finset.card_nbij' (fun e => Fin.tail e) (fun e' => Fin.cons a e')
      · intro e he
        simp only [boxH, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
          Finset.mem_coe] at he ⊢
        obtain ⟨⟨⟨-, -⟩, hsum⟩, h0⟩ := he
        rw [Fin.sum_univ_succ, h0] at hsum
        have hs : ∑ i : Fin (r + 1), Fin.tail e i = j - a := by
          simp only [Fin.tail]; omega
        refine ⟨⟨fun i => ?_, hs.le⟩, hs⟩
        have := Finset.single_le_sum (f := Fin.tail e) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
        omega
      · intro e' he'
        simp only [boxH, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
          Finset.mem_coe] at he' ⊢
        obtain ⟨⟨-, -⟩, hsum⟩ := he'
        have hs : ∑ i, (Fin.cons a e' : Fin (r + 1 + 1) → ℕ) i = j := by
          rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; omega
        refine ⟨⟨⟨fun i => ?_, hs.le⟩, hs⟩, by simp⟩
        have := Finset.single_le_sum (f := (Fin.cons a e' : Fin (r + 1 + 1) → ℕ))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      · intro e he
        simp only [Finset.mem_coe, Finset.mem_filter] at he
        rw [← he.2]
        exact Fin.cons_self_tail e
      · intro e' _
        funext i
        simp [Fin.tail]
    rw [Finset.sum_congr rfl hfib]
    have hrefl := Finset.sum_range_reflect (fun t => (t + r).choose r) (j + 1)
    simp only [Nat.add_sub_cancel] at hrefl
    rw [hrefl, Nat.sum_range_add_choose, show j + (r + 1) = j + r + 1 by omega]

/-- The alternating convolution behind Lemma K:
`Σ_{j ≤ q} C(j + r, r) (−1)^{q−j} C(c−1, q−j) = C(q + r + 1 − c, q)` for `r ≥ c − 1`. -/
theorem sum_choose_alternating (c q r : ℕ) (hc : 0 < c) (hr : c - 1 ≤ r) :
    ∑ j ∈ range (q + 1), ((j + r).choose r : ℤ) * (-1) ^ (q - j) * ((c - 1).choose (q - j) : ℤ) =
      ((q + r + 1 - c).choose q : ℤ) := by
  induction c generalizing q r with
  | zero => omega
  | succ c ih =>
    rcases Nat.eq_zero_or_pos c with rfl | hc0
    · -- c + 1 = 1: only the term j = q survives
      simp only [zero_add, Nat.sub_self]
      rw [Finset.sum_eq_single q]
      · simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_self]
        exact_mod_cast (Nat.choose_symm_add).symm
      · intro j hj hjq
        have : 0 < q - j := by
          have := Finset.mem_range.mp hj
          omega
        simp [Nat.choose_eq_zero_of_lt this]
      · intro h
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self q)) h
    · obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      rw [show c' + 1 + 1 - 1 = c' + 1 by omega]
      rcases q with _ | q
      · simp
      · have ih1 := ih (q + 1) r (by omega) (by omega)
        have ih0 := ih q r (by omega) (by omega)
        rw [show c' + 1 - 1 = c' by omega] at ih1 ih0
        have key : ∑ j ∈ range (q + 1 + 1), ((j + r).choose r : ℤ) * (-1) ^ (q + 1 - j) *
              ((c' + 1).choose (q + 1 - j) : ℤ) =
            (∑ j ∈ range (q + 1 + 1), ((j + r).choose r : ℤ) * (-1) ^ (q + 1 - j) *
              (c'.choose (q + 1 - j) : ℤ)) -
            ∑ j ∈ range (q + 1), ((j + r).choose r : ℤ) * (-1) ^ (q - j) * (c'.choose (q - j) : ℤ) := by
          rw [Finset.sum_range_succ _ (q + 1), Finset.sum_range_succ _ (q + 1), Nat.sub_self,
            Nat.choose_zero_right, Nat.choose_zero_right, add_sub_right_comm, ← Finset.sum_sub_distrib]
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          have hjq : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [show q + 1 - j = (q - j) + 1 by omega, Nat.choose_succ_succ', pow_succ]
          push_cast
          ring
        rw [key, ih1, ih0]
        have hN : q + 1 + r + 1 - (c' + 1) = (q + r - c') + 1 := by omega
        have hN0 : q + r + 1 - (c' + 1) = q + r - c' := by omega
        have hN2 : q + 1 + r + 1 - (c' + 1 + 1) = q + r - c' := by omega
        rw [hN, hN0, hN2, Nat.choose_succ_succ']
        push_cast
        ring

/-- **Lemma 7.5 (Lemma K)**. With `i₀ = ⌊(r + |ρ|)/m⌋`,
`K(ρ) = C(r − i₀, c − 1 − i₀)`. -/
theorem aggK_eq_choose {m c r : ℕ} (hm : 0 < m) (hc : 0 < c) (hr : c - 1 ≤ r)
    {ρ : Fin (r + 1) → ℕ} (hρ : r + ∑ i, ρ i ≤ m * c - 1) :
    aggK m c r ρ =
      ((r - (r + ∑ i, ρ i) / m).choose (c - 1 - (r + ∑ i, ρ i) / m) : ℤ) := by
  set b := r + ∑ i, ρ i with hb
  set i₀ := b / m
  have hi₀ : i₀ ≤ c - 1 := by
    have : b < m * c := by
      have : 0 < m * c := Nat.mul_pos hm hc
      omega
    have := (Nat.div_lt_iff_lt_mul hm).mpr (by rw [mul_comm] at this; exact this)
    omega
  have hq : (m * c - 1 - b) / m = c - 1 - i₀ := by
    have h1 : m * i₀ + b % m = b := Nat.div_add_mod b m
    have h2 := Nat.mod_lt b hm
    obtain ⟨d, hd⟩ : ∃ d, c - 1 = i₀ + d := ⟨c - 1 - i₀, by omega⟩
    have hc' : c = i₀ + d + 1 := by omega
    have hmc : m * c - 1 - b = m * d + (m - 1 - b % m) := by
      rw [hc']
      have : m * (i₀ + d + 1) = m * i₀ + m * d + m := by ring
      rw [this]
      omega
    rw [hmc, show c - 1 - i₀ = d by omega, Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ hm,
      Nat.div_eq_of_lt (by omega), zero_add]
  -- group the `e` by `|e| = j`
  have hgroup : aggK m c r ρ = ∑ j ∈ range (c - 1 - i₀ + 1),
      (((boxH r j).filter fun e => ∑ i, e i = j).card : ℤ) * kappa m c (b + m * j) := by
    unfold aggK
    rw [← hb, hq]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun e : Fin (r + 1) → ℕ => ∑ i, e i)
      (t := range (c - 1 - i₀ + 1))]
    · apply Finset.sum_congr rfl
      intro j hj
      have hjq : j ≤ c - 1 - i₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hset : ((boxH r (c - 1 - i₀)).filter fun e => ∑ i, e i = j) =
          (boxH r j).filter fun e => ∑ i, e i = j := by
        ext e
        simp only [boxH, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
        constructor
        · rintro ⟨⟨-, -⟩, he⟩
          refine ⟨⟨fun i => ?_, he.le⟩, he⟩
          have := Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        · rintro ⟨⟨-, -⟩, he⟩
          refine ⟨⟨fun i => ?_, by omega⟩, he⟩
          have := Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
      rw [Finset.sum_congr rfl (fun e he => by rw [(Finset.mem_filter.1 he).2]), Finset.sum_const,
        nsmul_eq_mul, hset]
    · intro e he
      simp only [boxH, Finset.mem_filter, Finset.mem_range] at he ⊢
      omega
  have hblock : ∀ j ∈ range (c - 1 - i₀ + 1), kappa m c (b + m * j) =
      (-1) ^ (c - 1 - i₀ - j) * ((c - 1).choose (c - 1 - i₀ - j) : ℤ) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hlt : b + m * j < m * c := by
      have h1 : m * i₀ + b % m = b := Nat.div_add_mod b m
      have h2 := Nat.mod_lt b hm
      have hj2 : i₀ + j + 1 ≤ c := by omega
      have h3 : m * (i₀ + j + 1) ≤ m * c := Nat.mul_le_mul_left m hj2
      have e : m * (i₀ + j + 1) = m * i₀ + m * j + m := by ring
      omega
    rw [kappa_eq_block hm hc hlt]
    have hdiv : (b + m * j) / m = i₀ + j := by
      rw [Nat.add_mul_div_left _ _ hm]
    rw [hdiv, show c - 1 - (i₀ + j) = c - 1 - i₀ - j by omega]
    congr 2
    rw [Nat.choose_symm_of_eq_add]
    omega
  rw [hgroup, Finset.sum_congr rfl fun j hj => by rw [card_sum_eq, hblock j hj]]
  have := sum_choose_alternating c (c - 1 - i₀) r hc hr
  rw [show c - 1 - i₀ + r + 1 - c = r - i₀ by omega] at this
  rw [← this]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- **Lemma 7.5 (Lemma K)**, positivity. -/
theorem aggK_pos {m c r : ℕ} (hm : 0 < m) (hc : 0 < c) (hr : c - 1 ≤ r)
    {ρ : Fin (r + 1) → ℕ} (hρ : r + ∑ i, ρ i ≤ m * c - 1) : 0 < aggK m c r ρ := by
  rw [aggK_eq_choose hm hc hr hρ]
  set i₀ := (r + ∑ i, ρ i) / m
  exact_mod_cast Nat.choose_pos (by omega)

end Cerny.Circulant
