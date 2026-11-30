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
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

/-!
# Standard classes of DFAs in the theory of synchronizing automata

## Main definitions

* `DFA.IsPermutationLetter`: a letter that acts as a permutation of the states.
* `DFA.IsCyclicLetter`, `DFA.IsCircular`: a letter that acts as a cyclic permutation of all
  states, and a DFA with such a letter.
* `DFA.IsOneClusterLetter`, `DFA.IsOneCluster`: a letter whose functional graph has exactly one
  cycle, and a DFA with such a letter.
* `DFA.IsSimpleIdempotentLetter`: a letter that moves exactly one state.
* `DFA.IsEulerian`: a strongly connected DFA over a finite alphabet in which every state has
  in-degree equal to the size of the alphabet.
* `DFA.cerny`: the Černý automaton `C_n` on `Fin n`.

## References

* J. Černý, *Poznámka k homogénnym experimentom s konečnými automatmi*,
  Matematicko-fyzikálny časopis 14 (1964), 208–216.
* J. Kari, *Synchronizing finite automata on Eulerian digraphs*,
  Theoret. Comput. Sci. 295 (2003), 223–232.
* L. Dubuc, *Sur les automates circulaires et la conjecture de Černý*,
  RAIRO Inform. Théor. Appl. 32 (1998), 21–34.
* B. Steinberg, *The averaging trick and the Černý conjecture*,
  Internat. J. Found. Comput. Sci. 22 (2011), 1697–1706.
-/

namespace DFA

variable {α σ : Type*} (M : DFA α σ)

/-- A letter is a **permutation letter** if it acts bijectively on the states. -/
def IsPermutationLetter (a : α) : Prop := Function.Bijective (M.step · a)

/-- A letter is **cyclic** if it acts as a permutation of the states with a single orbit. On a
single state this holds trivially. -/
def IsCyclicLetter (a : α) : Prop :=
  ∃ f : Equiv.Perm σ, ⇑f = (M.step · a) ∧ ∀ x y, f.SameCycle x y

/-- A DFA is **circular** if some letter acts as a cyclic permutation of all states. -/
def IsCircular : Prop := ∃ a, M.IsCyclicLetter a

theorem IsCyclicLetter.isPermutationLetter {a : α} (h : M.IsCyclicLetter a) :
    M.IsPermutationLetter a := by
  obtain ⟨f, hf, -⟩ := h
  rw [IsPermutationLetter, ← hf]
  exact f.bijective

/-- With at least two states, a letter is cyclic if and only if it acts as a permutation which
is a cycle (`Equiv.Perm.IsCycle`) without fixed points. -/
theorem isCyclicLetter_iff_isCycle [Nontrivial σ] (a : α) :
    M.IsCyclicLetter a ↔
      ∃ f : Equiv.Perm σ, ⇑f = (M.step · a) ∧ f.IsCycle ∧ ∀ x, f x ≠ x := by
  constructor
  · rintro ⟨f, hf, hc⟩
    have hmove (x : σ) : f x ≠ x := by
      intro hx
      obtain ⟨y, hy⟩ := exists_ne x
      exact hy ((hc x y).eq_of_left hx).symm
    obtain ⟨x⟩ := ‹Nontrivial σ›.to_nonempty
    exact ⟨f, hf, ⟨x, hmove x, fun y _ => hc x y⟩, hmove⟩
  · rintro ⟨f, hf, hc, hmove⟩
    exact ⟨f, hf, fun x y => hc.sameCycle (hmove x) (hmove y)⟩

/-- A letter is **one-cluster** if the periodic points of its transformation form a single
cycle, that is, its functional graph has exactly one cycle. -/
def IsOneClusterLetter (a : α) : Prop :=
  ∀ x ∈ Function.periodicPts (M.step · a), ∀ y ∈ Function.periodicPts (M.step · a),
    ∃ k : ℕ, (M.step · a)^[k] x = y

/-- A DFA is **one-cluster** if some letter is one-cluster. -/
def IsOneCluster : Prop := ∃ a, M.IsOneClusterLetter a

/-- A cyclic letter is one-cluster. -/
theorem IsCyclicLetter.isOneClusterLetter [Finite σ] {a : α} (h : M.IsCyclicLetter a) :
    M.IsOneClusterLetter a := by
  obtain ⟨f, hf, hc⟩ := h
  intro x _ y _
  obtain ⟨k, hk⟩ := (hc x y).exists_nat_pow_eq
  exact ⟨k, by rw [← hf, ← Equiv.Perm.coe_pow, hk]⟩

theorem IsCircular.isOneCluster [Finite σ] (h : M.IsCircular) : M.IsOneCluster := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, ha.isOneClusterLetter⟩

/-- A letter is a **simple idempotent** if it moves exactly one state `p` to another state `q`
and fixes every other state. -/
def IsSimpleIdempotentLetter (a : α) : Prop :=
  ∃ p q : σ, p ≠ q ∧ M.step p a = q ∧ ∀ x, x ≠ p → M.step x a = x

/-- A simple idempotent letter acts as an idempotent transformation. -/
theorem IsSimpleIdempotentLetter.step_step {a : α} (h : M.IsSimpleIdempotentLetter a) (x : σ) :
    M.step (M.step x a) a = M.step x a := by
  obtain ⟨p, q, hpq, hp, hx⟩ := h
  by_cases h : x = p
  · subst h
    rw [hp]
    exact hx q hpq.symm
  · rw [hx x h, hx x h]

/-- A DFA over a finite alphabet is **Eulerian** if it is strongly connected and every state has
in-degree equal to the size of the alphabet. Every state has out-degree equal to the size of the
alphabet, so its underlying multigraph is an Eulerian digraph. -/
def IsEulerian [Finite α] : Prop :=
  M.IsStronglyConnected ∧ ∀ q : σ, Nat.card {x : σ × α // M.step x.1 x.2 = q} = Nat.card α

/-! ### The Černý automata -/

section Cerny

variable (n : ℕ) [NeZero n]

/-- The **Černý automaton** `C_n` on the states `Fin n`. Letter `0` rotates the states by
`finRotate n`, which sends `i` to `i + 1` modulo `n`. Letter `1` sends state `0` to state `1` and
fixes all other states. Its shortest synchronizing words have length `(n - 1) ^ 2`. -/
def cerny : DFA (Fin 2) (Fin n) where
  step x a := if a = 0 then finRotate n x else if x = 0 then 1 else x
  start := 0
  accept := ∅

@[simp]
theorem cerny_step_zero (x : Fin n) : (cerny n).step x 0 = finRotate n x := rfl

@[simp]
theorem cerny_step_one (x : Fin n) : (cerny n).step x 1 = if x = 0 then 1 else x := rfl

/-- Letter `0` of the Černý automaton is cyclic. -/
theorem isCyclicLetter_cerny_zero : (cerny n).IsCyclicLetter 0 := by
  refine ⟨finRotate n, rfl, fun x y => ?_⟩
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 (by omega)
    rw [Subsingleton.elim x y]
  · have hsupp := support_finRotate_of_le hn
    exact (isCycle_finRotate_of_le hn).sameCycle
      (Equiv.Perm.mem_support.1 (hsupp ▸ Finset.mem_univ x))
      (Equiv.Perm.mem_support.1 (hsupp ▸ Finset.mem_univ y))

theorem isCircular_cerny : (cerny n).IsCircular := ⟨0, isCyclicLetter_cerny_zero n⟩

/-- For `n ≥ 2`, letter `1` of the Černý automaton is a simple idempotent. -/
theorem isSimpleIdempotentLetter_cerny_one (hn : 2 ≤ n) : (cerny n).IsSimpleIdempotentLetter 1 := by
  refine ⟨0, 1, ?_, by simp, fun x hx => by simp [hx]⟩
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega)] at this
  omega

end Cerny

end DFA
