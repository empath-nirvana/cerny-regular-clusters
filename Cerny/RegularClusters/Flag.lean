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

public import Cerny.RegularClusters.Algebra
public import Cerny.RegularClusters.Support.GroupCharpoly

@[expose] public section

/-!
# Regular clusters: the block-triangular factorisation (6.6)

Source: the paper *Regular clusters and the Černý bound: a proof by returns, free slots and adjugates*, §6.3. For an `A`-invariant flag
`0 = F 0 ≤ F 1 ≤ ⋯`, `det(I − tA)` is the product of `det(I − tA)` on the successive quotients
and on `V / F r` (`pRev_flag`); for any chosen quotients, `det(I − tA) = H ∏ p_i` with
`deg H + ∑ d_i ≤ dim V` (`pRev_flag_select`), the hypothesis of `resolvent_product`. Built on
`charpoly_eq_mul_mapQ` (`Support/GroupCharpoly.lean`). Indexing: the paper's `F_{j}` is
`F (j + 1)` here, so that `F 0 = 0`.
-/

namespace Cerny.RegularClusters

open Finset Polynomial Cerny.Multiscale.GroupDubuc

section Flag

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The `j`-th successive quotient `F (j + 1) / F j` of a flag. -/
abbrev subq (F : ℕ → Submodule K V) (j : ℕ) : Type _ :=
  ↥(F (j + 1)) ⧸ (F j).comap (F (j + 1)).subtype

/-- The operator induced on the `j`-th successive quotient. -/
noncomputable def subqMap (A : Module.End K V) (F : ℕ → Submodule K V)
    (hinv : ∀ j, F j ≤ (F j).comap A) (j : ℕ) :
    Module.End K (subq F j) :=
  ((F j).comap (F (j + 1)).subtype).mapQ _ (A.restrict (hinv (j + 1))) (by
    intro x hx
    simp only [Submodule.mem_comap, Submodule.subtype_apply] at hx ⊢
    exact hinv j hx)

/-- The operator induced on `V / F r`. -/
noncomputable def topMap (A : Module.End K V) (F : ℕ → Submodule K V)
    (hinv : ∀ j, F j ≤ (F j).comap A) (r : ℕ) : Module.End K (V ⧸ F r) :=
  (F r).mapQ (F r) A (hinv r)

/-- The restriction of a flag step. -/
theorem charpoly_restrict_succ (A : Module.End K V) (F : ℕ → Submodule K V)
    (hinv : ∀ j, F j ≤ (F j).comap A) (hmono : Monotone F) (j : ℕ) :
    (A.restrict (hinv (j + 1))).charpoly =
      (A.restrict (hinv j)).charpoly * (subqMap A F hinv j).charpoly := by
  set U : Submodule K (F (j + 1)) := (F j).comap (F (j + 1)).subtype
  have hU : U ≤ U.comap (A.restrict (hinv (j + 1))) := by
    intro x hx
    simp only [U, Submodule.mem_comap, Submodule.subtype_apply] at hx ⊢
    exact hinv j hx
  rw [charpoly_eq_mul_mapQ U (A.restrict (hinv (j + 1))) hU]
  congr 1
  rw [← LinearEquiv.charpoly_conj (Submodule.comapSubtypeEquivOfLe (hmono (Nat.le_succ j)))]
  congr 1

/-- **Block-triangular factorisation** (6.6): for an `A`-invariant flag with `F 0 = 0`,
`χ_A = ∏_{j < r} χ(F (j+1)/F j) · χ(V / F r)`. -/
theorem charpoly_flag (A : Module.End K V) (F : ℕ → Submodule K V)
    (hinv : ∀ j, F j ≤ (F j).comap A) (hmono : Monotone F) (h0 : F 0 = ⊥) (r : ℕ) :
    A.charpoly = (∏ j ∈ range r, (subqMap A F hinv j).charpoly) *
      (topMap A F hinv r).charpoly := by
  have hres : ∀ r, (A.restrict (hinv r)).charpoly =
      ∏ j ∈ range r, (subqMap A F hinv j).charpoly := by
    intro r
    induction r with
    | zero => rw [range_zero, prod_empty]; exact charpoly_restrict_eq_one A (hinv 0) h0
    | succ r ih => rw [charpoly_restrict_succ A F hinv hmono r, ih, prod_range_succ]
  rw [charpoly_eq_mul_mapQ (F r) A (hinv r), hres]
  rfl

theorem natDegree_pRev_le {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (B : Module.End K W) : (pRev B).natDegree ≤ Module.finrank K W :=
  (reverse_natDegree_le _).trans (LinearMap.charpoly_natDegree B).le

/-- `det(I − tA)` factors over the flag. -/
theorem pRev_flag (A : Module.End K V) (F : ℕ → Submodule K V)
    (hinv : ∀ j, F j ≤ (F j).comap A) (hmono : Monotone F) (h0 : F 0 = ⊥) (r : ℕ) :
    pRev A = (∏ j ∈ range r, pRev (subqMap A F hinv j)) * pRev (topMap A F hinv r) := by
  rw [pRev, charpoly_flag A F hinv hmono h0 r, reverse_mul_of_domain]
  congr 1
  induction r with
  | zero => simp only [range_zero, prod_empty]; simpa using reverse_C (1 : K)
  | succ r ih => rw [prod_range_succ, reverse_mul_of_domain, ih, prod_range_succ]; rfl

/-- The dimensions of the successive quotients add up. -/
theorem finrank_flag (F : ℕ → Submodule K V) (hmono : Monotone F) (h0 : F 0 = ⊥) (r : ℕ) :
    ∑ j ∈ range r, Module.finrank K (subq F j) + Module.finrank K (V ⧸ F r) =
      Module.finrank K V := by
  have hF : ∀ r, Module.finrank K (F r) = ∑ j ∈ range r, Module.finrank K (subq F j) := by
    intro r
    induction r with
    | zero => rw [h0]; simp
    | succ r ih =>
      rw [sum_range_succ, ← ih]
      have h1 : Module.finrank K (subq F r) +
          Module.finrank K ((F r).comap (F (r + 1)).subtype) = Module.finrank K (F (r + 1)) :=
        Submodule.finrank_quotient_add_finrank _
      have h2 : Module.finrank K ((F r).comap (F (r + 1)).subtype) = Module.finrank K (F r) :=
        (Submodule.comapSubtypeEquivOfLe (hmono (Nat.le_succ r))).finrank_eq
      omega
  have := Submodule.finrank_quotient_add_finrank (F r)
  rw [← hF]
  omega

/-- **(6.6) with a chosen subfamily**: for indices `k 0 < ⋯ < k q < r`,
`det(I − tA) = H · ∏_i det(I − tA_{k i})` with `deg H + ∑_i dim(F (k i + 1)/F (k i)) ≤ dim V`. -/
theorem pRev_flag_select (A : Module.End K V) (F : ℕ → Submodule K V)
    (hinv : ∀ j, F j ≤ (F j).comap A) (hmono : Monotone F) (h0 : F 0 = ⊥) (r q : ℕ)
    (k : ℕ → ℕ) (hk : StrictMono k) (hkr : k q < r) :
    ∃ H : K[X], pRev A = H * ∏ i ∈ range (q + 1), pRev (subqMap A F hinv (k i)) ∧
      H.natDegree + ∑ i ∈ range (q + 1), Module.finrank K (subq F (k i)) ≤
        Module.finrank K V := by
  classical
  set S := (range (q + 1)).image k
  have hS : S ⊆ range r := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    rw [mem_range] at hi ⊢
    exact (hk.monotone (by omega : i ≤ q)).trans_lt hkr
  have hinj : Set.InjOn k (range (q + 1) : Set ℕ) := hk.injective.injOn
  refine ⟨(∏ j ∈ range r \ S, pRev (subqMap A F hinv j)) * pRev (topMap A F hinv r), ?_, ?_⟩
  · rw [pRev_flag A F hinv hmono h0 r, ← prod_sdiff hS, prod_image hinj]
    ring
  · have hdeg := natDegree_mul_le (p := ∏ j ∈ range r \ S, pRev (subqMap A F hinv j))
      (q := pRev (topMap A F hinv r))
    have hprod := natDegree_prod_le (s := range r \ S) (f := fun j => pRev (subqMap A F hinv j))
    have hsum : ∑ j ∈ range r \ S, (pRev (subqMap A F hinv j)).natDegree ≤
        ∑ j ∈ range r \ S, Module.finrank K (subq F j) :=
      sum_le_sum fun j _ => natDegree_pRev_le _
    have htop := natDegree_pRev_le (topMap A F hinv r)
    have hsplit := sum_sdiff hS (f := fun j => Module.finrank K (subq F j))
    rw [sum_image hinj] at hsplit
    have htot := finrank_flag F hmono h0 r
    omega

section SixSeven

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **(6.7) in abstract form** (§6.3): let `A` preserve a flag
`0 = F 0 ≤ F 1 ≤ ⋯` in `V`, and select successive quotients `E i = F (k i + 1)/F (k i)`,
`k 0 < ⋯ < k q < r`, with the induced operators `A_i`. For arbitrary linear maps
`D i : E i → E (i + 1)`, `α ∈ E 0` and `λ ∈ (E q)*`, the coefficient of `t^N` in
`det(I − tA) · α (I − tA₀)⁻¹ D₁ ⋯ D_q (I − tA_q)⁻¹ λ` vanishes for `N ≥ dim V − q`. -/
theorem coeff_flag_chain_eq_zero (A : Module.End K V) (F : ℕ → Submodule K V)
    (hinv : ∀ j, F j ≤ (F j).comap A) (hmono : Monotone F) (h0 : F 0 = ⊥) (r q : ℕ)
    (k : ℕ → ℕ) (hk : StrictMono k) (hkr : k q < r)
    (D : ∀ i, subq F (k i) →ₗ[K] subq F (k (i + 1))) (α : subq F (k 0))
    (lam : Module.Dual K (subq F (k q))) (N : ℕ) (hN : Module.finrank K V ≤ N + q) :
    PowerSeries.coeff N ((pRev A : PowerSeries K) *
      PowerSeries.mk fun n => lam (chain (E := fun i => subq F (k i))
        (fun i => subqMap A F hinv (k i)) D α q n)) = 0 := by
  obtain ⟨H, hH, hdeg⟩ := pRev_flag_select A F hinv hmono h0 r q k hk hkr
  exact resolvent_product_series (E := fun i => subq F (k i)) (fun i => subqMap A F hinv (k i))
    D α q lam H (pRev A) hH (Module.finrank K V) hdeg N hN

end SixSeven

end Flag

end Cerny.RegularClusters
