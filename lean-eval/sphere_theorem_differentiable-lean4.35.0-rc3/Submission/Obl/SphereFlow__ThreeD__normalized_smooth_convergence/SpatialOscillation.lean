import Mathlib

/-!
# Turning local scalar oscillation estimates into a global estimate

A continuous real function on a connected space whose oscillation on each of
`n` covering sets is at most `B` has total oscillation at most `n * B`.
Compactness then makes local estimates for a family uniform in the space variable.
No Riemannian distance or diameter comparison is needed.
-/

open Set Filter
open scoped Topology

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

section FiniteCover

variable {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
  {ι : Type*} [Fintype ι]

/-- A finite cover controls the total oscillation of a continuous real function
on a connected space. The intermediate value theorem and the pigeonhole principle
replace a choice of chains through overlapping covering sets. -/
lemma sub_le_card_mul_of_local_oscillation (f : X → ℝ) (hf : Continuous f)
    (U : ι → Set X) (hcover : ∀ x, ∃ i, x ∈ U i) {B : ℝ} (hB : 0 ≤ B)
    (hlocal : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, |f x - f y| ≤ B) (x y : X) :
    f y - f x ≤ (Fintype.card ι : ℝ) * B := by
  classical
  by_contra! hbad
  obtain ⟨i₀, _⟩ := hcover x
  have : Nonempty ι := ⟨i₀⟩
  let n := Fintype.card ι
  have hn : 0 < n := Fintype.card_pos
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let d := (f y - f x) / n
  have hdB : B < d := by
    apply (lt_div_iff₀ hnR).mpr
    simpa [mul_comm, n] using hbad
  have hd : 0 < d := hB.trans_lt hdB
  have hnd : (n : ℝ) * d = f y - f x := by dsimp [d]; field_simp
  have hex : ∀ j : Fin (n + 1), ∃ z : X, f z = f x + (j : ℕ) * d := by
    intro j
    apply intermediate_value_univ x y hf
    constructor
    · have : 0 ≤ (j : ℕ) * d := mul_nonneg (Nat.cast_nonneg _) hd.le
      linarith
    · have hj : ((j : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ j.isLt
      have := mul_le_mul_of_nonneg_right hj hd.le
      linarith
  choose z hz using hex
  choose idx hidx using fun j : Fin (n + 1) => hcover (z j)
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt idx (by simp [n])
  have hsep : ∀ i j : Fin (n + 1), i < j → idx i = idx j → False := by
    intro i j hij heq
    have hloc := hlocal (idx i) (z j) (by rw [heq]; exact hidx j) (z i) (hidx i)
    have hle := (le_abs_self (f (z j) - f (z i))).trans hloc
    rw [hz i, hz j] at hle
    have hstep : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by
      exact_mod_cast (show (i : ℕ) + 1 ≤ j from Nat.succ_le_of_lt hij)
    have := mul_le_mul_of_nonneg_right hstep hd.le
    nlinarith
  rcases lt_or_gt_of_ne hij with h | h
  · exact hsep i j h heq
  · exact hsep j i h heq.symm

lemma abs_sub_le_card_mul_of_local_oscillation (f : X → ℝ) (hf : Continuous f)
    (U : ι → Set X) (hcover : ∀ x, ∃ i, x ∈ U i) {B : ℝ} (hB : 0 ≤ B)
    (hlocal : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, |f x - f y| ≤ B) (x y : X) :
    |f x - f y| ≤ (Fintype.card ι : ℝ) * B := by
  rw [abs_le]
  constructor
  · have := sub_le_card_mul_of_local_oscillation f hf U hcover hB hlocal x y
    linarith
  · exact sub_le_card_mul_of_local_oscillation f hf U hcover hB hlocal y x

end FiniteCover

section Compact

variable {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] [CompactSpace X]
  {J : Type*}

/-- On a compact connected space, local estimates with a common time modulus
give a global estimate with that same modulus. -/
theorem exists_global_oscillation_constant (f : J → X → ℝ) (w : J → ℝ) (D : Set J)
    (hf : ∀ t ∈ D, Continuous (f t)) (hw : ∀ t ∈ D, 0 ≤ w t)
    (hloc : ∀ x : X, ∃ U ∈ 𝓝 x, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ D, ∀ y ∈ U, ∀ z ∈ U, |f t y - f t z| ≤ C * w t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ D, ∀ x y, |f t x - f t y| ≤ C * w t := by
  classical
  choose U hU C hC hlocal using hloc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : X => interior (U x))
    (fun _ => isOpen_interior) (fun x _ => mem_iUnion.mpr
      ⟨x, mem_interior_iff_mem_nhds.mpr (hU x)⟩)
  let B : ℝ := ∑ i ∈ s, C i
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => hC i
  have hBC (i : s) : C i ≤ B :=
    Finset.single_le_sum (fun j _ => hC j) i.property
  have hcover : ∀ x : X, ∃ i : s, x ∈ U i := by
    intro x
    have h := hs (mem_univ x)
    simp only [mem_iUnion] at h
    obtain ⟨i, hi, hx⟩ := h
    exact ⟨⟨i, hi⟩, interior_subset hx⟩
  refine ⟨(s.card : ℝ) * B, mul_nonneg (Nat.cast_nonneg _) hB, ?_⟩
  intro t ht x y
  have hbound : ∀ i : s, ∀ x ∈ U i, ∀ y ∈ U i, |f t x - f t y| ≤ B * w t := by
    intro i x hx y hy
    exact (hlocal i t ht x hx y hy).trans (mul_le_mul_of_nonneg_right (hBC i) (hw t ht))
  have h := abs_sub_le_card_mul_of_local_oscillation (f t) (hf t ht)
    (fun i : s => U i) hcover (mul_nonneg hB (hw t ht)) hbound x y
  simpa only [Fintype.card_coe, mul_assoc] using h

end Compact

section Manifold

open Metric
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ModelWithCorners.Boundaryless I] [PreconnectedSpace M] [CompactSpace M]
  {J : Type*}

/-- Local coordinate gradient estimates on a compact connected manifold imply
global oscillation estimates with the same time modulus. -/
theorem exists_global_oscillation_constant_of_chart_derivatives
    (f : J → M → ℝ) (w : J → ℝ) (D : Set J)
    (hf : ∀ t ∈ D, ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ (f t))
    (hw : ∀ t ∈ D, 0 ≤ w t)
    (hgrad : ∀ x : M, ∃ U ∈ 𝓝 (extChartAt I x x), ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ D, ∀ z ∈ U,
        ‖fderiv ℝ (fun y => f t ((extChartAt I x).symm y)) z‖ ≤ C * w t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ D, ∀ x y, |f t x - f t y| ≤ C * w t := by
  apply exists_global_oscillation_constant f w D (fun t ht => (hf t ht).continuous) hw
  intro x
  obtain ⟨U, hU, C, hC, hgrad⟩ := hgrad x
  have htarget := isOpen_extChartAt_target (I := I) x
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hU (htarget.mem_nhds (mem_extChartAt_target x)))
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  have hball : closedBall (extChartAt I x x) r ⊆ U ∩ (extChartAt I x).target :=
    (closedBall_subset_ball (half_lt_self hε)).trans hεU
  let V : Set M := (extChartAt I x).source ∩
    (extChartAt I x) ⁻¹' ball (extChartAt I x x) r
  have hV : V ∈ 𝓝 x := inter_mem
    ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x))
    ((continuousAt_extChartAt x).preimage_mem_nhds (ball_mem_nhds _ hr))
  refine ⟨V, hV, 2 * r * C, by positivity, ?_⟩
  intro t ht y hy z hz
  have hs : ContDiffOn ℝ ∞ (fun y => f t ((extChartAt I x).symm y))
      (extChartAt I x).target :=
    contMDiffOn_iff_contDiffOn.mp ((hf t ht).comp_contMDiffOn (contMDiffOn_extChartAt_symm x))
  have hdiff : ∀ p ∈ closedBall (extChartAt I x x) r,
      HasFDerivWithinAt (fun y => f t ((extChartAt I x).symm y))
        (fderiv ℝ (fun y => f t ((extChartAt I x).symm y)) p)
        (closedBall (extChartAt I x x) r) p := by
    intro p hp
    exact ((hs.contDiffAt (htarget.mem_nhds (hball hp).2)).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hyp : extChartAt I x y ∈ closedBall (extChartAt I x x) r := ball_subset_closedBall hy.2
  have hzp : extChartAt I x z ∈ closedBall (extChartAt I x x) r := ball_subset_closedBall hz.2
  have h := (convex_closedBall (extChartAt I x x) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hdiff (fun p hp => hgrad t ht p (hball hp).1) hzp hyp
  rw [(extChartAt I x).left_inv hy.1, (extChartAt I x).left_inv hz.1,
    Real.norm_eq_abs] at h
  have hd : ‖extChartAt I x y - extChartAt I x z‖ ≤ 2 * r := by
    rw [← dist_eq_norm]
    calc
      _ ≤ dist (extChartAt I x y) (extChartAt I x x) +
        dist (extChartAt I x x) (extChartAt I x z) := dist_triangle _ _ _
      _ ≤ r + r := add_le_add hyp (by simpa only [mem_closedBall, dist_comm] using hzp)
      _ = 2 * r := by ring
  calc
    _ ≤ (C * w t) * ‖extChartAt I x y - extChartAt I x z‖ := h
    _ ≤ (C * w t) * (2 * r) := mul_le_mul_of_nonneg_left hd (mul_nonneg hC (hw t ht))
    _ = (2 * r * C) * w t := by ring

end Manifold

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
