import Mathlib

/-!
# Finite regularization for the weighted planar projection argument

Adapted from the unaccepted o016 branch x0048, file
Submission/Lib/BR3ProjectionRegularization.lean, commit 1f70d96.
These helpers will be imported from lib once that contribution is accepted.

Choosing maximal scores in occupied cells retains weighted graph mass without
random sampling. Low-degree pruning gives fibers of one common cardinality.
Geometric weight levels with a scale-dependent ratio cost only a small power
of the geometric scale. All results here are finite inequalities.
-/

namespace Submission.Obl.br3_weighted_projection_of_ren_wang

open scoped BigOperators

/-- Choosing a maximal score in each occupied cell can only increase a weighted
average. This is the finite averaging step used after grid discretization. -/
theorem select_fiber_representatives {X I : Type*} [Fintype I] [DecidableEq I]
    (S : Finset X) (cell : X → I) (w score : X → ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x)
    (hne : ∀ i, (S.filter (fun x => cell x = i)).Nonempty) :
    ∃ f : I → X, (∀ i, f i ∈ S ∧ cell (f i) = i) ∧
      ∑ x ∈ S, w x * score x ≤
        ∑ i, (∑ x ∈ S.filter (fun x => cell x = i), w x) * score (f i) := by
  classical
  have hmax (i : I) : ∃ x ∈ S.filter (fun x => cell x = i),
      ∀ y ∈ S.filter (fun x => cell x = i), score y ≤ score x :=
    Finset.exists_max_image _ score (hne i)
  choose f hf hmax using hmax
  refine ⟨f, fun i => Finset.mem_filter.mp (hf i), ?_⟩
  calc
    ∑ x ∈ S, w x * score x =
        ∑ i, ∑ x ∈ S.filter (fun x => cell x = i), w x * score x := by
      symm
      exact Finset.sum_fiberwise _ _ _
    _ ≤ ∑ i, (∑ x ∈ S.filter (fun x => cell x = i), w x) * score (f i) := by
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun x hx =>
        mul_le_mul_of_nonneg_left (hmax i x hx) (hw x (Finset.mem_filter.mp hx).1)

/-- Representatives can be selected on both sides of a weighted graph while
retaining its total edge mass, with each cell carrying its original mass. -/
theorem select_bipartite_representatives {X Y I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (S : Finset X) (T : Finset Y) (cellX : X → I) (cellY : Y → J)
    (w : X → ℝ) (u : Y → ℝ) (H : X → Y → ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hu : ∀ y ∈ T, 0 ≤ u y)
    (hneX : ∀ i, (S.filter (fun x => cellX x = i)).Nonempty)
    (hneY : ∀ j, (T.filter (fun y => cellY y = j)).Nonempty) :
    ∃ (f : I → X) (g : J → Y),
      (∀ i, f i ∈ S ∧ cellX (f i) = i) ∧
      (∀ j, g j ∈ T ∧ cellY (g j) = j) ∧
      ∑ x ∈ S, ∑ y ∈ T, w x * u y * H x y ≤
        ∑ i, ∑ j,
          (∑ x ∈ S.filter (fun x => cellX x = i), w x) *
          (∑ y ∈ T.filter (fun y => cellY y = j), u y) * H (f i) (g j) := by
  classical
  let W (i : I) : ℝ := ∑ x ∈ S.filter (fun x => cellX x = i), w x
  have hW (i : I) : 0 ≤ W i :=
    Finset.sum_nonneg fun x hx => hw x (Finset.mem_filter.mp hx).1
  obtain ⟨f, hf, hleft⟩ := select_fiber_representatives S cellX w
    (fun x => ∑ y ∈ T, u y * H x y) hw hneX
  obtain ⟨g, hg, hright⟩ := select_fiber_representatives T cellY u
    (fun y => ∑ i, W i * H (f i) y) hu hneY
  refine ⟨f, g, hf, hg, ?_⟩
  calc
    ∑ x ∈ S, ∑ y ∈ T, w x * u y * H x y =
        ∑ x ∈ S, w x * ∑ y ∈ T, u y * H x y := by
      simp_rw [Finset.mul_sum, mul_assoc]
    _ ≤ ∑ i, W i * ∑ y ∈ T, u y * H (f i) y := hleft
    _ = ∑ y ∈ T, u y * ∑ i, W i * H (f i) y := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ j, (∑ y ∈ T.filter (fun y => cellY y = j), u y) *
        ∑ i, W i * H (f i) (g j) := hright
    _ = _ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp [W]
      rw [← Finset.mul_sum]
      ring

/-- Delete low-degree point vertices, then select exactly the same number of
neighbors at each remaining point. All constants are explicit. -/
theorem prune_to_common_degree {X Y : Type*} (P : Finset X) (B : Finset Y)
    (R : X → Y → Prop) [∀ x y, Decidable (R x y)] {q : ℝ}
    (hq : 0 < q) (hP : P.Nonempty) (hB : B.Nonempty)
    (hE : q * (P.card : ℝ) * B.card ≤
      ∑ x ∈ P, ((B.filter (R x)).card : ℝ)) :
    ∃ (P' : Finset X) (m : ℕ) (T : X → Finset Y),
      P' ⊆ P ∧ P'.Nonempty ∧
      (q / 2) * P.card ≤ (P'.card : ℝ) ∧
      (q / 2) * B.card ≤ (m : ℝ) ∧
      ∀ x ∈ P', T x ⊆ B.filter (R x) ∧ (T x).card = m := by
  classical
  let t : ℝ := (q / 2) * B.card
  let P' : Finset X := P.filter (fun x => t ≤ ((B.filter (R x)).card : ℝ))
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hBpos : 0 < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hPpos : 0 < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
  have hcard (x : X) : ((B.filter (R x)).card : ℝ) ≤ B.card := by
    exact_mod_cast Finset.card_filter_le B (R x)
  have hsum : (∑ x ∈ P, ((B.filter (R x)).card : ℝ)) ≤
      (P.card : ℝ) * t + (P'.card : ℝ) * B.card := by
    calc
      _ ≤ ∑ x ∈ P, (t + if t ≤ ((B.filter (R x)).card : ℝ) then (B.card : ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro x hx
        split_ifs with hd
        · linarith [hcard x]
        · linarith [le_of_not_ge hd]
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul, P']
  have hsize : (q / 2) * P.card ≤ (P'.card : ℝ) := by
    have hh := hE.trans hsum
    dsimp [t] at hh
    nlinarith
  have hP' : P'.Nonempty := by
    apply Finset.card_pos.mp
    have hh : 0 < (P'.card : ℝ) := (by positivity : 0 < (q / 2) * P.card).trans_le hsize
    exact_mod_cast hh
  let m : ℕ := ⌈t⌉₊
  have hm : t ≤ (m : ℝ) := Nat.le_ceil t
  have hex (x : X) : ∃ U : Finset Y,
      x ∈ P' → U ⊆ B.filter (R x) ∧ U.card = m := by
    by_cases hx : x ∈ P'
    · have htcard : t ≤ ((B.filter (R x)).card : ℝ) := (Finset.mem_filter.mp hx).2
      have hmcard : m ≤ (B.filter (R x)).card := Nat.ceil_le.mpr htcard
      obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hmcard
      exact ⟨U, fun _ => ⟨hUsub, hUcard⟩⟩
    · exact ⟨∅, fun hx' => False.elim (hx hx')⟩
  choose T hT using hex
  exact ⟨P', m, T, Finset.filter_subset _ _, hP', hsize, hm, hT⟩

/-- Weights above the cutoff `a^N` belong to one of the first `N` geometric
levels. -/
theorem exists_weight_level_index {a w : ℝ} {N : ℕ}
    (ha : 0 < a) (ha1 : a < 1) (hw : a ^ N < w) (hw1 : w ≤ 1) :
    ∃ n : Fin N, a ^ (n.val + 1) < w ∧ w ≤ a ^ n.val := by
  obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near_of_lt_one
    ((pow_pos ha N).trans hw) hw1 ha ha1
  have hn : n < N := by
    by_contra h
    have hh : a ^ n ≤ a ^ N := pow_le_pow_of_le_one ha.le ha1.le (Nat.le_of_not_gt h)
    exact (not_le_of_gt hw) (hhi.trans hh)
  exact ⟨⟨n, hn⟩, hlo, hhi⟩

/-- One geometric weight level retains at least `1/N` of any
score. The weights and the score may be different functions. -/
theorem select_weight_level {X : Type*} (S : Finset X) (w score : X → ℝ)
    {a : ℝ} {N : ℕ} (ha : 0 < a) (ha1 : a < 1) (hN : 0 < N)
    (hw : ∀ x ∈ S, a ^ N < w x ∧ w x ≤ 1) :
    ∃ (n : Fin N) (U : Finset X), U ⊆ S ∧
      (∀ x ∈ U, a ^ (n.val + 1) < w x ∧ w x ≤ a ^ n.val) ∧
      ∑ x ∈ S, score x ≤ (N : ℝ) * ∑ x ∈ U, score x := by
  classical
  let k (x : X) : Fin N := if hx : x ∈ S then
    (exists_weight_level_index ha ha1 (hw x hx).1 (hw x hx).2).choose
    else ⟨0, hN⟩
  have hk (x : X) (hx : x ∈ S) :
      a ^ ((k x).val + 1) < w x ∧ w x ≤ a ^ (k x).val := by
    simpa only [k, dite_eq_left hx] using
      (exists_weight_level_index ha ha1 (hw x hx).1 (hw x hx).2).choose_spec
  have hNreal : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have havg : ∑ _n : Fin N, ((∑ x ∈ S, score x) / N) = ∑ x ∈ S, score x := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hpart : ∑ n : Fin N, ∑ x ∈ S.filter (fun x => k x = n), score x =
      ∑ x ∈ S, score x := Finset.sum_fiberwise _ _ _
  have hnon : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  obtain ⟨n, _, hn⟩ := Finset.exists_le_of_sum_le hnon (le_of_eq (havg.trans hpart.symm))
  refine ⟨n, S.filter (fun x => k x = n), Finset.filter_subset _ _, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxS, hxn⟩ := Finset.mem_filter.mp hx
    simpa only [hxn] using hk x hxS
  · exact (div_le_iff₀ (Nat.cast_pos.mpr hN)).mp hn |>.trans_eq (mul_comm _ _)

/-- Select weight levels on both sides of a finite graph, losing at most the
square of the number of levels in total weighted edge mass. -/
theorem select_bipartite_weight_levels {X Y : Type*} (S : Finset X) (T : Finset Y)
    (w : X → ℝ) (u : Y → ℝ) (H : X → Y → ℝ)
    {a : ℝ} {N : ℕ} (ha : 0 < a) (ha1 : a < 1) (hN : 0 < N)
    (hw : ∀ x ∈ S, a ^ N < w x ∧ w x ≤ 1)
    (hu : ∀ y ∈ T, a ^ N < u y ∧ u y ≤ 1) :
    ∃ (i j : Fin N) (U : Finset X) (V : Finset Y), U ⊆ S ∧ V ⊆ T ∧
      (∀ x ∈ U, a ^ (i.val + 1) < w x ∧ w x ≤ a ^ i.val) ∧
      (∀ y ∈ V, a ^ (j.val + 1) < u y ∧ u y ≤ a ^ j.val) ∧
      (∑ x ∈ S, ∑ y ∈ T, w x * u y * H x y) ≤
        (N : ℝ) ^ 2 * ∑ x ∈ U, ∑ y ∈ V, w x * u y * H x y := by
  classical
  obtain ⟨i, U, hUS, hUw, hU⟩ := select_weight_level S w
    (fun x => w x * ∑ y ∈ T, u y * H x y) ha ha1 hN hw
  obtain ⟨j, V, hVT, hVu, hV⟩ := select_weight_level T u
    (fun y => u y * ∑ x ∈ U, w x * H x y) ha ha1 hN hu
  refine ⟨i, j, U, V, hUS, hVT, hUw, hVu, ?_⟩
  have hswap (Q : Finset Y) :
      (∑ x ∈ U, w x * ∑ y ∈ Q, u y * H x y) =
        ∑ y ∈ Q, u y * ∑ x ∈ U, w x * H x y := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro x _
    ring
  calc
    _ = ∑ x ∈ S, w x * ∑ y ∈ T, u y * H x y := by
      simp_rw [Finset.mul_sum, mul_assoc]
    _ ≤ (N : ℝ) * ∑ x ∈ U, w x * ∑ y ∈ T, u y * H x y := hU
    _ = (N : ℝ) * ∑ y ∈ T, u y * ∑ x ∈ U, w x * H x y := by rw [hswap]
    _ ≤ (N : ℝ) * ((N : ℝ) * ∑ y ∈ V, u y * ∑ x ∈ U, w x * H x y) :=
      mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg _)
    _ = (N : ℝ) ^ 2 * ∑ x ∈ U, ∑ y ∈ V, w x * u y * H x y := by
      rw [← hswap]
      simp_rw [Finset.mul_sum, mul_assoc]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring


end Submission.Obl.br3_weighted_projection_of_ren_wang
