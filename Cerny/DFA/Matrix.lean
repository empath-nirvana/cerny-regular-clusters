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

public import Cerny.DFA
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Basic.Complex.Basic

@[expose] public section

/-!
# Transition matrices of a DFA

For a finite alphabet, the **transition count matrix** of a DFA `M` has entry `(x, y)` equal to the
number of letters `a` with `M.step x a = y`. It is the sum of the 0/1 matrices of the letters.

## Main definitions

* `DFA.letterMatrix`: the 0/1 matrix of the transformation induced by a letter.
* `DFA.wordMatrix`: the 0/1 matrix of a word, the product of its letter matrices.
* `DFA.transitionCountMatrix`: the sum of the letter matrices.
* `DFA.zeroSum`, `DFA.IsZeroSumIrreducible`: the zero-sum space, invariant under the row action
  of every word (`DFA.zeroSum_le_comap_vecMulLinear`), and its irreducibility over `ℂ`.

## Main results

* `DFA.isIrreducible_transitionCountMatrix_iff`: for a nonempty finite alphabet, the transition
  count matrix is irreducible (`Matrix.IsIrreducible`) if and only if the DFA is strongly
  connected.
-/

namespace DFA

open Matrix

variable {α σ : Type*} (M : DFA α σ) (R : Type*)

section Defs

variable [DecidableEq σ] [Zero R] [One R]

/-- The 0/1 matrix of the transformation induced by a letter: entry `(x, y)` is `1` if
`M.step x a = y`, and `0` otherwise. -/
def letterMatrix (a : α) : Matrix σ σ R := (1 : Matrix σ σ R).submatrix (M.step · a) id

@[simp]
theorem letterMatrix_apply (a : α) (x y : σ) :
    M.letterMatrix R a x y = if M.step x a = y then 1 else 0 := by
  simp [letterMatrix, Matrix.one_apply]

end Defs

section Word

variable [Fintype σ] [DecidableEq σ]

/-- The 0/1 matrix of the transformation induced by a word: the product of its letter matrices.
Entry `(x, y)` is `1` if `M.evalFrom x w = y`, and `0` otherwise. -/
def wordMatrix [Semiring R] (w : List α) : Matrix σ σ R := (w.map (M.letterMatrix R)).prod

@[simp]
theorem wordMatrix_nil [Semiring R] : M.wordMatrix R [] = 1 := rfl

theorem wordMatrix_cons [Semiring R] (a : α) (w : List α) :
    M.wordMatrix R (a :: w) = M.letterMatrix R a * M.wordMatrix R w := by
  simp [wordMatrix]

/-- Reading `u` and then `v`: $P_{uv} = P_u P_v$. -/
theorem wordMatrix_append [Semiring R] (u v : List α) :
    M.wordMatrix R (u ++ v) = M.wordMatrix R u * M.wordMatrix R v := by
  simp [wordMatrix]

@[simp]
theorem wordMatrix_apply [Semiring R] (w : List α) (x y : σ) :
    M.wordMatrix R w x y = if M.evalFrom x w = y then 1 else 0 := by
  induction w generalizing x with
  | nil => by_cases h : x = y <;> simp [h]
  | cons a w ih =>
    rw [wordMatrix_cons, Matrix.mul_apply, Finset.sum_eq_single (M.step x a)]
    · by_cases h : M.evalFrom (M.step x a) w = y <;> simp [ih, h]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp

/-- Applying $P_w$ to a function pulls it back along `w`: $(P_w g)(x) = g(x \cdot w)$. -/
theorem wordMatrix_mulVec [Semiring R] (w : List α) (g : σ → R) (x : σ) :
    (M.wordMatrix R w *ᵥ g) x = g (M.evalFrom x w) := by
  simp [mulVec, dotProduct, ite_mul]

/-- The pairing $\mathbf{1}^T P_w [S]$ counts the preimage: it equals $|S w^{-1}|$. -/
theorem one_vecMul_wordMatrix_dotProduct [CommSemiring R] (w : List α) (S : Set σ) :
    (fun _ => (1 : R)) ᵥ* M.wordMatrix R w ⬝ᵥ S.indicator 1 =
      ((M.wordPreimage w S).ncard : R) := by
  classical
  rw [← dotProduct_mulVec]
  simp only [dotProduct, one_mul, wordMatrix_mulVec, Set.indicator_apply, Pi.one_apply]
  rw [Finset.sum_boole, Set.ncard_eq_toFinset_card']
  congr 2
  ext x
  simp

end Word

section Count

variable [Fintype α] [DecidableEq σ] [AddCommMonoidWithOne R]

/-- The transition count matrix: entry `(x, y)` counts the letters `a` with `M.step x a = y`. -/
def transitionCountMatrix : Matrix σ σ R := ∑ a, M.letterMatrix R a

theorem transitionCountMatrix_apply (x y : σ) :
    M.transitionCountMatrix R x y = ((Finset.univ.filter fun a => M.step x a = y).card : R) := by
  simp [transitionCountMatrix, Matrix.sum_apply, Finset.sum_boole]

end Count

section Irreducible

variable [Fintype α] [DecidableEq σ] [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

theorem transitionCountMatrix_nonneg (x y : σ) : 0 ≤ M.transitionCountMatrix R x y := by
  rw [transitionCountMatrix_apply]
  exact Nat.cast_nonneg _

theorem transitionCountMatrix_pos_iff {x y : σ} :
    0 < M.transitionCountMatrix R x y ↔ ∃ a, M.step x a = y := by
  rw [transitionCountMatrix_apply, Nat.cast_pos, Finset.card_pos]
  simp [Finset.Nonempty]

/-- Every word gives a path of the same length in the quiver of the transition count matrix. -/
theorem exists_path_length_eq {s t : σ} {w : List α} (h : M.evalFrom s w = t) :
    letI := toQuiver (M.transitionCountMatrix R)
    ∃ p : Quiver.Path s t, p.length = w.length := by
  let := toQuiver (M.transitionCountMatrix R)
  subst h
  induction w using List.reverseRecOn with
  | nil => exact ⟨Quiver.Path.nil, rfl⟩
  | append_singleton w a ih =>
    obtain ⟨p, hp⟩ := ih
    rw [M.evalFrom_append_singleton]
    exact ⟨p.cons ⟨(M.transitionCountMatrix_pos_iff R).2 ⟨a, rfl⟩⟩, by simp [hp]⟩

/-- Every path in the quiver of the transition count matrix is read by some word. -/
theorem exists_evalFrom_eq_of_path {s t : σ}
    (p : @Quiver.Path σ (toQuiver (M.transitionCountMatrix R)) s t) :
    ∃ w : List α, M.evalFrom s w = t := by
  let := toQuiver (M.transitionCountMatrix R)
  induction p with
  | nil => exact ⟨[], rfl⟩
  | cons _ e ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨a, ha⟩ := (M.transitionCountMatrix_pos_iff R).1 e.down
    exact ⟨w ++ [a], by rw [M.evalFrom_append_singleton, hw, ha]⟩

/-- For a nonempty finite alphabet, the transition count matrix is irreducible if and only if
the DFA is strongly connected. -/
theorem isIrreducible_transitionCountMatrix_iff [Nonempty α] :
    (M.transitionCountMatrix R).IsIrreducible ↔ M.IsStronglyConnected := by
  let := toQuiver (M.transitionCountMatrix R)
  constructor
  · intro h s t
    obtain ⟨p, -⟩ := h.connected s t
    exact M.exists_evalFrom_eq_of_path R p
  · intro h
    refine ⟨M.transitionCountMatrix_nonneg R, fun s t => ?_⟩
    obtain ⟨a⟩ := ‹Nonempty α›
    obtain ⟨w, hw⟩ := h (M.step s a) t
    obtain ⟨p, hp⟩ := M.exists_path_length_eq R (s := s) (w := a :: w) hw
    exact ⟨p, by simp [hp]⟩

end Irreducible

section ZeroSum

/-- The **zero-sum space** `{v : σ → K | Σ v = 0}`, the augmentation module of the state set. -/
def zeroSum (K σ : Type*) [Fintype σ] [CommRing K] : Submodule K (σ → K) :=
  LinearMap.ker (∑ q : σ, LinearMap.proj (R := K) (φ := fun _ : σ => K) q)

@[simp]
theorem mem_zeroSum {K : Type*} [Fintype σ] [CommRing K] {v : σ → K} :
    v ∈ zeroSum K σ ↔ ∑ x, v x = 0 := by
  simp [zeroSum, LinearMap.sum_apply]

variable [Fintype σ] [DecidableEq σ]

/-- The row action of a word preserves the coordinate sum: word matrices have row sums `1`. -/
theorem sum_vecMul_wordMatrix {K : Type*} [CommRing K] (w : List α) (v : σ → K) :
    ∑ y, (v ᵥ* M.wordMatrix K w) y = ∑ x, v x := by
  simp only [vecMul, dotProduct, wordMatrix_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp

/-- The zero-sum space is invariant under the row action `v ↦ v P_w` of every word. -/
theorem zeroSum_le_comap_vecMulLinear {K : Type*} [CommRing K] (w : List α) :
    zeroSum K σ ≤ (zeroSum K σ).comap (M.wordMatrix K w).vecMulLinear := by
  intro v hv
  rw [Submodule.mem_comap, mem_zeroSum, vecMulLinear_apply, sum_vecMul_wordMatrix]
  exact mem_zeroSum.mp hv

/-- `M` is **zero-sum irreducible**: over `ℂ`, the only subspaces of the zero-sum space invariant
under the row action of every word are `0` and the whole zero-sum space. Over the algebraically
closed `ℂ` this is absolute irreducibility of the augmentation module. -/
def IsZeroSumIrreducible : Prop :=
  ∀ p : Submodule ℂ (σ → ℂ), p ≤ zeroSum ℂ σ →
    (∀ w : List α, p ≤ p.comap (M.wordMatrix ℂ w).vecMulLinear) → p = ⊥ ∨ p = zeroSum ℂ σ

end ZeroSum

end DFA
