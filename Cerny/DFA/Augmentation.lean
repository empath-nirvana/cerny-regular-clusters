/-
Copyright 2026 The Formal Conjectures Authors.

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

public import Cerny.DFA.Matrix
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

@[expose] public section

/-!
# The augmentation module of a DFA

Words of a DFA act on row vectors `v : σ → K` by `v ↦ v P_w`. This action preserves the zero-sum
space `H = DFA.zeroSum K σ`, the augmentation module of the state set. A word is synchronizing
exactly when it acts as zero on `H`. This is the mortality reformulation of the Černý problem.

## Main definitions

* `DFA.zeroSumAction M K w`: the action of `w` restricted to `H`, as an element of `End(H)`.
* `DFA.wordSpan M K`: the span of all `zeroSumAction M K w` in `End(H)`.
* `DFA.HasFullWordSpan M K`: `wordSpan M K` has dimension `(n - 1)²`.

## Main results

* `DFA.finrank_zeroSum`: `H` has dimension `n - 1` for nonempty `σ`.
* `DFA.isSynchronizingWord_iff_zeroSumAction_eq_zero`: the mortality reformulation.
* `DFA.HasFullWordSpan.isZeroSumIrreducible`: full word span over `ℂ` implies
  `DFA.IsZeroSumIrreducible`.
* `DFA.isSynchronizingWord_append_of_vecMul_mem`: if `v` maps `H` into `W` and `u` kills `W`,
  then `v ++ u` is synchronizing.

## References

* J. Almeida, S. Margolis, B. Steinberg, M. Volkov, *Representation theory of finite semigroups,
  semigroup radicals and formal language theory*, Trans. Amer. Math. Soc. 361 (2009),
  arXiv:math/0702400, §7.
-/

namespace DFA

open Matrix Module

variable {α σ : Type*} (M : DFA α σ) (K : Type*)

section Field

variable [Fintype σ] [Field K]

/-- `DFA.zeroSum` is the kernel of the sum of the coordinate projections. -/
theorem zeroSum_eq_ker :
    zeroSum K σ = LinearMap.ker (∑ q : σ, LinearMap.proj (R := K) (φ := fun _ : σ => K) q) :=
  rfl

/-- The zero-sum space has dimension `n - 1`. -/
theorem finrank_zeroSum [Nonempty σ] : finrank K (zeroSum K σ) = Fintype.card σ - 1 := by
  classical
  have hf : LinearMap.range (∑ q : σ, LinearMap.proj (R := K) (φ := fun _ : σ => K) q) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    obtain ⟨x⟩ := ‹Nonempty σ›
    refine ⟨Pi.single x c, ?_⟩
    simp [LinearMap.sum_apply]
  have h := LinearMap.finrank_range_add_finrank_ker
    (∑ q : σ, LinearMap.proj (R := K) (φ := fun _ : σ => K) q)
  rw [hf, finrank_top, finrank_self, finrank_fintype_fun_eq_card, ← zeroSum_eq_ker] at h
  omega

variable [DecidableEq σ]

/-- The action `v ↦ v P_w` of a word `w`, restricted to the zero-sum space. -/
def zeroSumAction (w : List α) : Module.End K (zeroSum K σ) :=
  (M.wordMatrix K w).vecMulLinear.restrict fun _ hv => M.zeroSum_le_comap_vecMulLinear w hv

@[simp]
theorem coe_zeroSumAction_apply (w : List α) (v : zeroSum K σ) :
    (M.zeroSumAction K w v : σ → K) = (v : σ → K) ᵥ* M.wordMatrix K w :=
  rfl

/-- Reading `u` and then `v` acts by `v` after `u`. -/
theorem zeroSumAction_append (u v : List α) :
    M.zeroSumAction K (u ++ v) = M.zeroSumAction K v * M.zeroSumAction K u := by
  ext x : 2
  simp [wordMatrix_append, vecMul_vecMul]

/-- The row action of `P_w` sends the basis vector of `x` to the basis vector of `x · w`. -/
theorem single_vecMul_wordMatrix (w : List α) (x : σ) :
    Pi.single x 1 ᵥ* M.wordMatrix K w = Pi.single (M.evalFrom x w) (1 : K) := by
  ext y
  simp only [vecMul, dotProduct]
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
  by_cases h : M.evalFrom x w = y <;> simp [h]

/-- **Mortality reformulation.** For nonempty `σ`, a word is synchronizing if and only if it acts
as zero on the zero-sum space (Almeida–Margolis–Steinberg–Volkov, arXiv:math/0702400, §7). -/
theorem isSynchronizingWord_iff_zeroSumAction_eq_zero [Nonempty σ] (w : List α) :
    M.IsSynchronizingWord w ↔ M.zeroSumAction K w = 0 := by
  constructor
  · rintro ⟨p, hp⟩
    ext v y
    have hv := mem_zeroSum.mp v.2
    simp only [coe_zeroSumAction_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero,
      Pi.zero_apply, vecMul, dotProduct, wordMatrix_apply, hp, mul_ite, mul_one, mul_zero]
    split_ifs <;> simp [hv]
  · intro h
    obtain ⟨x₀⟩ := ‹Nonempty σ›
    refine ⟨M.evalFrom x₀ w, fun q => ?_⟩
    by_contra hq
    have hmem : Pi.single q (1 : K) - Pi.single x₀ 1 ∈ zeroSum K σ := by
      simp [Finset.sum_sub_distrib]
    have h0 := congrArg (fun f : Module.End K (zeroSum K σ) => (f ⟨_, hmem⟩ : σ → K)
      (M.evalFrom q w)) h
    simp only [coe_zeroSumAction_apply, sub_vecMul, single_vecMul_wordMatrix,
      LinearMap.zero_apply, ZeroMemClass.coe_zero, Pi.zero_apply, Pi.sub_apply] at h0
    simp [Ne.symm hq] at h0

/-- **Subadditivity.** If `v` maps the zero-sum space into `W` and `u` kills `W`, then `v ++ u`
is synchronizing. No invariance of `W` is needed. -/
theorem isSynchronizingWord_append_of_vecMul_mem [Nonempty σ] {W : Submodule K (σ → K)}
    {u v : List α} (hv : ∀ x ∈ zeroSum K σ, x ᵥ* M.wordMatrix K v ∈ W)
    (hu : ∀ x ∈ W, x ᵥ* M.wordMatrix K u = 0) : M.IsSynchronizingWord (v ++ u) := by
  rw [M.isSynchronizingWord_iff_zeroSumAction_eq_zero K]
  ext x : 2
  simp [wordMatrix_append, ← vecMul_vecMul, hu _ (hv _ x.2)]

/-- The span of the restricted word actions in `End(H)`. -/
def wordSpan : Submodule K (Module.End K (zeroSum K σ)) :=
  Submodule.span K (Set.range (M.zeroSumAction K))

/-- The word maps span all of `End(H)`: `dim wordSpan = (n - 1)²`. Over `ℂ` this is equivalent
to `DFA.IsZeroSumIrreducible` by Burnside's theorem. Only the direction
`DFA.HasFullWordSpan.isZeroSumIrreducible` is proved here; Burnside's theorem is not in Mathlib
and is not assumed. -/
def HasFullWordSpan : Prop :=
  finrank K (M.wordSpan K) = (Fintype.card σ - 1) ^ 2

variable {M K}

theorem HasFullWordSpan.wordSpan_eq_top [Nonempty σ] (h : M.HasFullWordSpan K) :
    M.wordSpan K = ⊤ := by
  refine Submodule.eq_top_of_finrank_eq (K := K) (V := Module.End K (zeroSum K σ)) ?_
  rw [show finrank K (M.wordSpan K) = _ from h, Module.finrank_linearMap, finrank_zeroSum, sq]

/-- With full word span, a subspace of the zero-sum space invariant under every word is `0` or
the whole zero-sum space. -/
theorem HasFullWordSpan.eq_bot_or_eq_zeroSum [Nonempty σ] (h : M.HasFullWordSpan K)
    (p : Submodule K (σ → K)) (hp : p ≤ zeroSum K σ)
    (hinv : ∀ w : List α, p ≤ p.comap (M.wordMatrix K w).vecMulLinear) :
    p = ⊥ ∨ p = zeroSum K σ := by
  set q := p.comap (zeroSum K σ).subtype
  -- every element of the word span preserves `q`
  have hS : ∀ f ∈ M.wordSpan K, ∀ x ∈ q, f x ∈ q := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨w, rfl⟩ := hf
      intro x hx
      exact hinv w hx
    | zero => intro x _; simp [q]
    | add f g _ _ hf hg => intro x hx; exact q.add_mem (hf x hx) (hg x hx)
    | smul c f _ hf => intro x hx; exact q.smul_mem c (hf x hx)
  rw [h.wordSpan_eq_top] at hS
  by_cases hq : q = ⊥
  · left
    rw [eq_bot_iff]
    intro x hx
    have : (⟨x, hp hx⟩ : zeroSum K σ) ∈ q := hx
    rw [hq, Submodule.mem_bot] at this
    simpa using congrArg Subtype.val this
  · right
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hq
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hx0
    refine le_antisymm hp fun y hy => ?_
    have := hS (φ.smulRight ⟨y, hy⟩) Submodule.mem_top x hx
    simpa [q, hφ] using this

/-- Over `ℂ`, full word span implies zero-sum irreducibility. -/
theorem HasFullWordSpan.isZeroSumIrreducible [Nonempty σ] (h : M.HasFullWordSpan ℂ) :
    M.IsZeroSumIrreducible :=
  h.eq_bot_or_eq_zeroSum

end Field

end DFA
