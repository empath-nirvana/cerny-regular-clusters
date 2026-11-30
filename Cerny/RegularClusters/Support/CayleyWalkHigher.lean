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

public import Cerny.RegularClusters.Support.CayleyWalkPositivity

@[expose] public section

/-!
# Cayley-walk positivity at higher index

`G` is a finite group of order `m`, `w : G → ℕ` are generator weights, `A(x,y) = w(x⁻¹y)`,
`d = ∑_a w a`, and `R_h(t) = ∑_j [h]A^j t^j`. For any index `N` put

  `K_{r,N}(g_0, …, g_r) = [t^N] det(I - tA)/(1 - dt) · ∏_i R_{g_i}(t)`   (`KN`),

so the kernel `K` of `CayleyWalkPositivity` is `K_{r, m-1-r}` (`KN_top`).

## Main results

* `KN_nonneg`: `K_{r,N}(g) ≥ 0` whenever `N + r + 1 ≥ m`, for any weights.
* `KN_pos`: suppose the support of `w` generates `G` and some weight is positive. If
  `N + r + 1 ≥ m` and each `g_i` is the product of a word `l_i` over the support of `w` with
  `∑_i |l_i| ≤ N`, then `K_{r,N}(g) > 0`. With shortest words: `∑_i dist(e, g_i) ≤ N`.
* `exists_words_of_KN_ne_zero`, `KN_pos_iff`: conversely `K_{r,N}(g) ≠ 0` forces such words
  (the walk series `R_{g_i}` vanish below degree `dist(e, g_i)`), so under the hypotheses of
  `KN_pos` the criterion `∑_i dist(e, g_i) ≤ N` is an iff.
* `KN_shift_nonneg`, `KN_shift_pos`: for `n ≥ m` and `t ≤ n - m`, the same statements for
  `N = n - 1 - r - t` (positivity when `r + t + ∑_i |l_i| ≤ n - 1`).

The hypothesis that some weight is positive is needed only for the trivial group: there
`w = 0` is allowed by the generation hypothesis, and then `K_{r,N} = [t^N] 1 = 0` for `N > 0`.
For a nontrivial group it follows from generation (`exists_pos_weight`).

## Proof

Nonnegativity is `Ψ_nonneg` applied through the decomposition `K_{r,N} = ∑_h Ψ(G, g ++ [h], N)`
(`KN_eq_sum`); its potential condition `|G| + 1 ≤ N + (r + 2)` is exactly `N + r + 1 ≥ m`.

For strictness, `pos_aux_ge` runs the deletion recursion of `pos_aux` along simple paths of
the words, with the exact bookkeeping `k + |ls| = |V|` relaxed to `|V| ≤ k + |ls|` and the
length condition replaced by `∑ |l| ≤ k`. Both are preserved by the path step (`k`, `∑|l|`
and `|V|` drop by `|l|`, `|l|`, `|l| + 1`, and `|ls|` by one) and by the exit step (`k`,
`∑|l|`, `|V|` drop by `|l₁| + 1`, `|l₁| + 1`, `|l₁| + 1`). When only the free factor `∑_h R_h`
is left and `V` is a nonempty proper subset, an exit edge is used as before. The new terminal
case is `V = ∅` with words possibly left over: there `Ψ(∅, ls ++ [h], k)` is the coefficient
of a product of walk series, which is bounded below by the product of the word weights times
the weight of a walk of the remaining length `k - ∑|l|` along a positive-weight letter `b`
(`h = b^{k - ∑|l|}`). These are the branches that the degree bound kills at the top index.
-/

open Matrix Finset

namespace Cerny.Multiscale.CayleyWalk

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
set_option linter.unusedSectionVars false

variable (w : G → ℕ)

/-- `K_{r,N}(g) = [t^N] det(I - tA)/(1 - dt) · ∏_i R_{g_i}(t)`. -/
noncomputable def KN (r N : ℕ) (g : Fin (r + 1) → G) : ℤ :=
  PowerSeries.coeff N
    ((charpolyRev (cayleyMat w) : PowerSeries ℤ) * geomSer (∑ a, (w a : ℤ)) *
      ∏ i, R w (g i))

lemma KN_top (r : ℕ) (g : Fin (r + 1) → G) : KN w r (Fintype.card G - 1 - r) g = K w r g :=
  rfl

lemma KN_eq_sum (r N : ℕ) (g : Fin (r + 1) → G) :
    KN w r N g = ∑ h, Ψ w Finset.univ (List.ofFn g ++ [h]) N := by
  rw [KN, ← Pser_univ, ← sum_R]
  simp only [Ψ]
  rw [← map_sum]
  congr 1
  simp only [List.map_append, List.prod_append, List.map_ofFn, List.prod_ofFn,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Function.comp_apply,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  ring

/-- **Nonnegativity at higher index.** `K_{r,N}(g) ≥ 0` whenever `N ≥ m - 1 - r`. -/
theorem KN_nonneg (r N : ℕ) (g : Fin (r + 1) → G) (hN : Fintype.card G ≤ N + r + 1) :
    0 ≤ KN w r N g := by
  rw [KN_eq_sum]
  exact Finset.sum_nonneg fun h _ => Ψ_nonneg w (by simp; omega)

/-! ## Walks with no vertex constraint -/

lemma coeff_R_word_pos (l : List G) (hl : ∀ a ∈ l, 0 < w a) :
    0 < PowerSeries.coeff l.length (R w l.prod) := by
  simp only [R, PowerSeries.coeff_mk]
  induction l with
  | nil => simp
  | cons a l ih =>
    have hl' : ∀ b ∈ l, 0 < w b := fun b hb => hl b (List.mem_cons_of_mem _ hb)
    have ha : (0 : ℤ) < w a := by exact_mod_cast hl a List.mem_cons_self
    rw [List.length_cons, pow_succ', Matrix.mul_apply, List.prod_cons]
    have hterm : ∀ z, 0 ≤ cayleyMat w 1 z * (cayleyMat w ^ l.length) z (a * l.prod) :=
      fun z => mul_nonneg (cayleyMat_nonneg w _ _) (pow_apply_nonneg (cayleyMat_nonneg w) _ _ _)
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun z _ => hterm z) (Finset.mem_univ a))
    rw [cayleyMat_pow_apply w l.length a, inv_mul_cancel_left]
    have h1 : cayleyMat w 1 a = (w a : ℤ) := by simp [cayleyMat]
    rw [h1]
    exact mul_pos ha (ih hl')

lemma coeff_mul_ge {f g : PowerSeries ℤ} (hf : ∀ j, 0 ≤ PowerSeries.coeff j f)
    (hg : ∀ j, 0 ≤ PowerSeries.coeff j g) (i j : ℕ) :
    PowerSeries.coeff i f * PowerSeries.coeff j g ≤ PowerSeries.coeff (i + j) (f * g) := by
  rw [PowerSeries.coeff_mul]
  exact Finset.single_le_sum (f := fun p : ℕ × ℕ => PowerSeries.coeff p.1 f *
      PowerSeries.coeff p.2 g) (fun p _ => mul_nonneg (hf _) (hg _))
    (Finset.HasAntidiagonal.mem_antidiagonal (A := ℕ) (n := i + j) (a := (i, j)) |>.2 rfl)

/-- On `V = ∅`: if the words have total length at most `k` and some weight is positive, some
`h` makes `[t^k] ∏_l R_{prod l} · R_h` positive. -/
lemma empty_pos {b : G} (hb : 0 < w b) : ∀ (ls : List (List G)) (k : ℕ),
    (∀ l ∈ ls, ∀ a ∈ l, 0 < w a) → (ls.map List.length).sum ≤ k →
    ∃ h, 0 < Ψ w ∅ (ls.map List.prod ++ [h]) k := by
  intro ls
  induction ls with
  | nil =>
    intro k _ _
    refine ⟨(List.replicate k b).prod, ?_⟩
    have := coeff_R_word_pos w (List.replicate k b) (fun a ha => by
      rw [List.eq_of_mem_replicate ha]; exact hb)
    rw [List.length_replicate] at this
    simpa [Ψ, Pser_empty] using this
  | cons l rest ih =>
    intro k hls hk
    simp only [List.map_cons, List.sum_cons] at hk
    obtain ⟨h, hpos⟩ := ih (k - l.length) (fun l' hl' => hls l' (List.mem_cons_of_mem _ hl'))
      (by omega)
    refine ⟨h, ?_⟩
    have hl := coeff_R_word_pos w l (hls l List.mem_cons_self)
    simp only [Ψ, Pser_empty, one_mul] at hpos ⊢
    simp only [List.map_cons, List.cons_append, List.prod_cons]
    have hge := coeff_mul_ge (coeff_R_nonneg w l.prod)
      (coeff_prod_R_nonneg w (rest.map List.prod ++ [h])) l.length (k - l.length)
    rw [show l.length + (k - l.length) = k by omega] at hge
    exact lt_of_lt_of_le (mul_pos hl hpos) hge

/-! ## Strict positivity -/

/-- The positivity induction at higher index: as `pos_aux`, but with `|V| ≤ k + |ls|` and
`∑ |l| ≤ k` in place of `k + |ls| = |V|` and `|ls| + ∑ |l| ≤ |V|`. -/
theorem pos_aux_ge (hgen : ∀ V : Finset G, V.Nonempty → V ≠ Finset.univ →
      ∃ z ∈ V, ∃ u ∉ V, 0 < w (z⁻¹ * u)) {b : G} (hb : 0 < w b) (m : ℕ) :
    ∀ (V : Finset G), V.card = m → ∀ (ls : List (List G)) (k : ℕ),
      (∀ l ∈ ls, (pos 1 l).Nodup ∧ ∀ a ∈ l, 0 < w a) →
      V.card ≤ k + ls.length → (ls.map List.length).sum ≤ k →
      (ls ≠ [] ∨ V ≠ Finset.univ) → ∃ h, 0 < Ψ w V (ls.map List.prod ++ [h]) k := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro V hV ls k hls hk hsum hne
  rcases V.eq_empty_or_nonempty with hVe | hVne
  · subst hVe
    exact empty_pos w hb ls k (fun l hl => (hls l hl).2) hsum
  rcases ls with _ | ⟨l, rest⟩
  · simp only [List.length_nil, add_zero] at hk
    simp only [List.map_nil, List.nil_append]
    have hVu : V ≠ Finset.univ := by simpa using hne
    obtain ⟨z, hz, u, hu, hwu⟩ := hgen V hVne hVu
    have hcard := Finset.card_erase_add_one hz
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := hVne.card_pos; omega⟩
    have hzu : V.erase z ≠ Finset.univ := fun h => by
      have := Finset.mem_univ z
      rw [← h] at this
      simp at this
    obtain ⟨h', hpos⟩ := ih (V.erase z).card (by omega) (V.erase z) rfl [] k'
      (by simp) (by simp; omega) (by simp) (Or.inr hzu)
    simp only [List.map_nil, List.nil_append] at hpos
    refine ⟨z⁻¹ * u * h', ?_⟩
    have e : u⁻¹ * (z * (z⁻¹ * u * h')) = h' := by group
    have h1 := exit_le w V hz (z⁻¹ * u * h') [] k' hz hu (by simp; omega)
    rw [e] at h1
    have h2 := stay2_le w V hz [h'] k' (by simp; omega)
    have hA : 0 < cayleyMat w z u := by simp [cayleyMat]; exact hwu
    calc 0 < cayleyMat w z u * Ψ w (V.erase z) [h'] k' := mul_pos hA hpos
      _ ≤ cayleyMat w z u * Ψ' w V z z [h'] k' := mul_le_mul_of_nonneg_left h2 hA.le
      _ ≤ _ := h1
  · simp only [List.length_cons, List.map_cons, List.sum_cons] at hk hsum
    obtain ⟨hl_nd, hl_pos⟩ := hls l List.mem_cons_self
    have hrest : ∀ l' ∈ rest, (pos 1 l').Nodup ∧ ∀ a ∈ l', 0 < w a :=
      fun l' hl' => hls l' (List.mem_cons_of_mem _ hl')
    obtain ⟨x, hx⟩ := hVne
    have hndx : (pos x l).Nodup := (nodup_pos_iff x l).2 hl_nd
    simp only [List.map_cons, List.cons_append]
    rcases first_exit V l x hx with hall | ⟨l1, a, l2, rfl, h1, h2⟩
    · -- the whole path stays in `V`
      have hsub : (pos x l).toFinset ⊆ V := fun p hp => hall p (List.mem_toFinset.1 hp)
      have hcardsub : (pos x l).toFinset.card = l.length + 1 := by
        rw [List.toFinset_card_of_nodup hndx, pos_length]
      have hle := Finset.card_le_card hsub
      have hcardV' : (V \ (pos x l).toFinset).card = V.card - (l.length + 1) := by
        rw [Finset.card_sdiff_of_subset hsub, hcardsub]
      have hV'u : V \ (pos x l).toFinset ≠ Finset.univ := fun h => by
        have := Finset.mem_univ x
        rw [← h] at this
        simp only [Finset.mem_sdiff, List.mem_toFinset] at this
        exact this.2 (head_mem_pos x l)
      obtain ⟨h, hpos⟩ := ih (V \ (pos x l).toFinset).card (by omega) (V \ (pos x l).toFinset)
        rfl rest (k - l.length) hrest (by omega) (by omega) (Or.inr hV'u)
      refine ⟨h, ?_⟩
      have hP := path_le w l V x (rest.map List.prod ++ [h]) k hndx hall
        (by simp; omega) (by omega)
      have hS := stay_le w V hx l.prod (rest.map List.prod ++ [h]) k (by simp; omega)
      have hw : 0 < (l.map fun a => (w a : ℤ)).prod := List.prod_pos (by
        intro b hb
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
        exact_mod_cast hl_pos a ha)
      calc 0 < (l.map fun a => (w a : ℤ)).prod *
            Ψ w (V \ (pos x l).toFinset) (rest.map List.prod ++ [h]) (k - l.length) :=
            mul_pos hw hpos
        _ ≤ _ := hP
        _ ≤ _ := hS
    · -- the path leaves `V` along the edge `x l1 → x l1 a`
      have hsplit := pos_append_cons x l1 a l2
      rw [hsplit, List.nodup_append] at hndx
      have hnd1 : (pos x l1).Nodup := hndx.1
      have hnd2 : (pos 1 l2).Nodup := (nodup_pos_iff _ l2).1 hndx.2.1
      have hz : x * l1.prod ∈ V := h1 _ (mem_pos_end x l1)
      have hsub : (pos x l1).toFinset ⊆ V := fun p hp => h1 p (List.mem_toFinset.1 hp)
      have hcardsub : (pos x l1).toFinset.card = l1.length + 1 := by
        rw [List.toFinset_card_of_nodup hnd1, pos_length]
      have hle := Finset.card_le_card hsub
      have hcardV' : (V \ (pos x l1).toFinset).card = V.card - (l1.length + 1) := by
        rw [Finset.card_sdiff_of_subset hsub, hcardsub]
      simp only [List.length_append, List.length_cons] at hsum
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hls' : ∀ l' ∈ l2 :: rest, (pos 1 l').Nodup ∧ ∀ a ∈ l', 0 < w a := by
        intro l' hl'
        simp only [List.mem_cons] at hl'
        rcases hl' with rfl | hl'
        · exact ⟨hnd2, fun b hb => hl_pos b (by simp [hb])⟩
        · exact hrest l' hl'
      obtain ⟨h, hpos⟩ := ih (V \ (pos x l1).toFinset).card (by omega)
        (V \ (pos x l1).toFinset) rfl (l2 :: rest) (k' - l1.length) hls'
        (by simp; omega) (by simp; omega) (Or.inl (List.cons_ne_nil _ _))
      simp only [List.map_cons, List.cons_append] at hpos
      refine ⟨h, ?_⟩
      have hP := path_le w l1 V x (l2.prod :: (rest.map List.prod ++ [h])) k' hnd1 h1
        (by simp; omega) (by omega)
      have hE := exit_le w V hx (l1 ++ a :: l2).prod (rest.map List.prod ++ [h]) k' hz h2
        (by simp; omega)
      have e : (x * l1.prod * a)⁻¹ * (x * (l1 ++ a :: l2).prod) = l2.prod := by
        simp only [List.prod_append, List.prod_cons]; group
      rw [e] at hE
      have hA : cayleyMat w (x * l1.prod) (x * l1.prod * a) = (w a : ℤ) := by
        simp [cayleyMat, mul_assoc]
      rw [hA] at hE
      have hwa : (0 : ℤ) < w a := by exact_mod_cast hl_pos a (by simp)
      have hw : 0 < (l1.map fun a => (w a : ℤ)).prod := List.prod_pos (by
        intro b hb
        obtain ⟨a', ha', rfl⟩ := List.mem_map.1 hb
        exact_mod_cast hl_pos a' (by simp [ha']))
      calc (0 : ℤ) < (w a : ℤ) * ((l1.map fun a => (w a : ℤ)).prod *
            Ψ w (V \ (pos x l1).toFinset) (l2.prod :: (rest.map List.prod ++ [h]))
              (k' - l1.length)) := mul_pos hwa (mul_pos hw hpos)
        _ ≤ (w a : ℤ) * Ψ' w V x (x * l1.prod) (l2.prod :: (rest.map List.prod ++ [h])) k' :=
            mul_le_mul_of_nonneg_left hP hwa.le
        _ ≤ _ := hE

/-- In a nontrivial group, a generating support is nonempty. -/
lemma exists_pos_weight [Nontrivial G] (hS : Subgroup.closure {a : G | 0 < w a} = ⊤) :
    ∃ b, 0 < w b := by
  by_contra hcon
  push Not at hcon
  have hempty : {a : G | 0 < w a} = ∅ := by
    ext a; simpa using hcon a
  rw [hempty, Subgroup.closure_empty] at hS
  exact bot_ne_top hS

/-- **Strict positivity at higher index.** Suppose the support of `w` generates `G` and
`w b > 0` for some `b`. If `N + r + 1 ≥ m` and each `g_i` is the product of a word `l_i` over
the support of `w` with `∑_i |l_i| ≤ N`, then `K_{r,N}(g) > 0`. With shortest words this is
`∑_i dist(e, g_i) ≤ N`. -/
theorem KN_pos (hS : Subgroup.closure {a : G | 0 < w a} = ⊤) {b : G} (hb : 0 < w b)
    (r N : ℕ) (g : Fin (r + 1) → G) (hN : Fintype.card G ≤ N + r + 1)
    (l : Fin (r + 1) → List G) (hl : ∀ i, (∀ a ∈ l i, 0 < w a) ∧ (l i).prod = g i)
    (hlen : ∑ i, (l i).length ≤ N) : 0 < KN w r N g := by
  choose l' hl'nd hl'prod hl'len hl'mem using fun i => exists_simple (l i) 1
  have hgls : List.ofFn g = (List.ofFn l').map List.prod := by
    rw [List.map_ofFn]
    congr 1
    funext i
    simp [hl'prod, (hl i).2]
  have hsum_le : ((List.ofFn l').map List.length).sum ≤ ∑ i, (l i).length := by
    rw [List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_le_sum fun i _ => hl'len i
  obtain ⟨h, hpos⟩ := pos_aux_ge w (exists_exit w hS) hb _ Finset.univ rfl (List.ofFn l') N
    (by
      intro l0 hl0
      rw [List.mem_ofFn] at hl0
      obtain ⟨i, rfl⟩ := hl0
      exact ⟨hl'nd i, fun a ha => (hl i).1 a (hl'mem i a ha)⟩)
    (by simp only [List.length_ofFn, Finset.card_univ]; omega)
    (by omega)
    (Or.inl (by simp))
  rw [KN_eq_sum]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun h' _ => Ψ_nonneg w (by simp; omega))
    (Finset.mem_univ h))
  rw [hgls]
  exact hpos

/-- Version of `KN_pos` for a nontrivial group (the positive weight comes from generation). -/
theorem KN_pos_of_nontrivial [Nontrivial G] (hS : Subgroup.closure {a : G | 0 < w a} = ⊤)
    (r N : ℕ) (g : Fin (r + 1) → G) (hN : Fintype.card G ≤ N + r + 1)
    (l : Fin (r + 1) → List G) (hl : ∀ i, (∀ a ∈ l i, 0 < w a) ∧ (l i).prod = g i)
    (hlen : ∑ i, (l i).length ≤ N) : 0 < KN w r N g :=
  (exists_pos_weight w hS).elim fun _ hb => KN_pos w hS hb r N g hN l hl hlen

/-! ## Shifted indices (regular clusters) -/

/-- For `n ≥ m` and `t ≤ n - m`: `K_{r, n-1-r-t}(g) ≥ 0`. -/
theorem KN_shift_nonneg (n t r : ℕ) (hn : Fintype.card G ≤ n) (ht : t ≤ n - Fintype.card G)
    (g : Fin (r + 1) → G) : 0 ≤ KN w r (n - 1 - r - t) g :=
  KN_nonneg w r _ g (by omega)

/-- For `n ≥ m` and `t ≤ n - m`: `K_{r, n-1-r-t}(g) > 0` when the support of `w` generates
`G`, some weight is positive, and `g_i = prod l_i` for words over the support with
`r + t + ∑_i |l_i| ≤ n - 1`. -/
theorem KN_shift_pos (hS : Subgroup.closure {a : G | 0 < w a} = ⊤) {b : G} (hb : 0 < w b)
    (n t r : ℕ) (hn : Fintype.card G ≤ n) (ht : t ≤ n - Fintype.card G)
    (g : Fin (r + 1) → G) (l : Fin (r + 1) → List G)
    (hl : ∀ i, (∀ a ∈ l i, 0 < w a) ∧ (l i).prod = g i)
    (hlen : r + t + ∑ i, (l i).length ≤ n - 1) : 0 < KN w r (n - 1 - r - t) g :=
  KN_pos w hS hb r _ g (by omega) l hl (by omega)

/-! ## The converse: the support criterion is exact -/

/-- A nonzero coefficient `[t^j] R_g` comes from a word of length `j` over the support with
product `g`. -/
lemma word_of_coeff_ne_zero : ∀ (j : ℕ) (g : G), PowerSeries.coeff j (R w g) ≠ 0 →
    ∃ l : List G, (∀ a ∈ l, 0 < w a) ∧ l.prod = g ∧ l.length = j := by
  intro j
  induction j with
  | zero =>
    intro g hg
    simp only [R, PowerSeries.coeff_mk, pow_zero, Matrix.one_apply] at hg
    split_ifs at hg with h1
    · exact ⟨[], by simp, by simp [h1], rfl⟩
    · exact absurd rfl hg
  | succ j ih =>
    intro g hg
    simp only [R, PowerSeries.coeff_mk, pow_succ', Matrix.mul_apply] at hg
    obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
    have hz1 : cayleyMat w 1 z ≠ 0 := left_ne_zero_of_mul hz
    have hz2 : (cayleyMat w ^ j) z g ≠ 0 := right_ne_zero_of_mul hz
    rw [cayleyMat_pow_apply] at hz2
    obtain ⟨l, hl, hprod, hlen⟩ := ih (z⁻¹ * g) (by simpa [R] using hz2)
    have hwz : 0 < w z := by
      simp only [cayleyMat, inv_one, one_mul, ne_eq, Nat.cast_eq_zero] at hz1
      omega
    refine ⟨z :: l, ?_, ?_, by simp [hlen]⟩
    · intro a ha
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact hwz
      · exact hl a ha
    · simp [hprod]

/-- **Converse.** If `K_{r,N}(g) ≠ 0` then the `g_i` are products of words over the support of
`w` of total length at most `N` (no generation or index hypothesis). Equivalently, if
`∑_i dist(e, g_i) > N` then `K_{r,N}(g) = 0`: the walk series `R_{g_i}` vanish below degree
`dist(e, g_i)`. -/
theorem exists_words_of_KN_ne_zero (r N : ℕ) (g : Fin (r + 1) → G) (hK : KN w r N g ≠ 0) :
    ∃ l : Fin (r + 1) → List G, (∀ i, (∀ a ∈ l i, 0 < w a) ∧ (l i).prod = g i) ∧
      ∑ i, (l i).length ≤ N := by
  by_cases hz : ∃ i, ∀ j, PowerSeries.coeff j (R w (g i)) = 0
  · obtain ⟨i, hi⟩ := hz
    have h0 : R w (g i) = 0 := PowerSeries.ext fun j => by simpa using hi j
    exact absurd (by rw [KN, Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero, map_zero])
      hK
  push Not at hz
  classical
  let D : Fin (r + 1) → ℕ := fun i => Nat.find (hz i)
  have hword : ∀ i, ∃ l : List G, (∀ a ∈ l, 0 < w a) ∧ l.prod = g i ∧ l.length = D i :=
    fun i => word_of_coeff_ne_zero w (D i) (g i) (Nat.find_spec (hz i))
  choose l hl hprod hlen using hword
  refine ⟨l, fun i => ⟨hl i, hprod i⟩, ?_⟩
  by_contra hN
  push Not at hN
  apply hK
  have hdvd : ∀ i, (PowerSeries.X : PowerSeries ℤ) ^ D i ∣ R w (g i) := fun i =>
    PowerSeries.X_pow_dvd_iff.2 fun j hj => by
      by_contra hne
      exact Nat.find_min (hz i) hj hne
  have hprodvd : (PowerSeries.X : PowerSeries ℤ) ^ (∑ i, D i) ∣ ∏ i, R w (g i) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => hdvd i
  obtain ⟨Q, hQ⟩ := hprodvd
  have hS : ∑ i, D i = ∑ i, (l i).length := Finset.sum_congr rfl fun i _ => (hlen i).symm
  rw [KN, hQ, mul_left_comm, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]

/-- **The support criterion is exact.** If the support of `w` generates `G`, some weight is
positive and `N + r + 1 ≥ m`, then `K_{r,N}(g) > 0` iff the `g_i` are products of words over
the support with total length at most `N`, i.e. iff `∑_i dist(e, g_i) ≤ N`; otherwise
`K_{r,N}(g) = 0`. -/
theorem KN_pos_iff (hS : Subgroup.closure {a : G | 0 < w a} = ⊤) {b : G} (hb : 0 < w b)
    (r N : ℕ) (g : Fin (r + 1) → G) (hN : Fintype.card G ≤ N + r + 1) :
    0 < KN w r N g ↔ ∃ l : Fin (r + 1) → List G,
      (∀ i, (∀ a ∈ l i, 0 < w a) ∧ (l i).prod = g i) ∧ ∑ i, (l i).length ≤ N := by
  constructor
  · intro h; exact exists_words_of_KN_ne_zero w r N g h.ne'
  · rintro ⟨l, hl, hlen⟩; exact KN_pos w hS hb r N g hN l hl hlen

end Cerny.Multiscale.CayleyWalk
