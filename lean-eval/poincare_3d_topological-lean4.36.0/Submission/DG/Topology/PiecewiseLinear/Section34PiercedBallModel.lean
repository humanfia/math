-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercedBallFrontiers.lean, DifferentialGeometry/Topology/PiecewiseLinear/SignedHeightCrossing.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingMarkerRoutes.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercedBallRoof.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercedBallModel.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IntermediateValue
import Submission.DG.Topology.PiecewiseLinear.Section34PiercedBallHeightMove
import Submission.DG.Topology.PiecewiseLinear.ConvexPolytope

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercedBallFrontiers.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem frontier_inter_signed_height_balls {E : Type*} [TopologicalSpace E]
    {P : Set E} (hP : IsClosed P) {g : E → ℝ} (hg : Continuous g)
    (hgb : ∀ x ∈ P, |g x| < 1) (hgfront : ∀ x ∈ frontier P, g x < 0) :
    frontier {y : E × ℝ | y.1 ∈ P ∧ -1 ≤ y.2 ∧ y.2 ≤ g y.1} ∩
      frontier {y : E × ℝ | y.1 ∈ P ∧ -g y.1 ≤ y.2 ∧ y.2 ≤ 1} =
      {x | x ∈ P ∧ g x = 0} ×ˢ {(0 : ℝ)} := by
  let A : Set (E × ℝ) := {y | y.1 ∈ P ∧ -1 ≤ y.2 ∧ y.2 ≤ g y.1}
  let B : Set (E × ℝ) := {y | y.1 ∈ P ∧ -g y.1 ≤ y.2 ∧ y.2 ≤ 1}
  have hAc : IsClosed A := (hP.preimage continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd (hg.comp continuous_fst)))
  have hBc : IsClosed B := (hP.preimage continuous_fst).inter
    ((isClosed_le (hg.neg.comp continuous_fst) continuous_snd).inter
      (isClosed_le continuous_snd continuous_const))
  have hAo : IsOpen {y : E × ℝ | y.1 ∈ interior P ∧ -1 < y.2 ∧ y.2 < g y.1} :=
    ((isOpen_interior (s := P)).preimage continuous_fst).inter
      ((isOpen_lt (continuous_const (y := (-1 : ℝ))) continuous_snd).inter
        (isOpen_lt continuous_snd (hg.comp continuous_fst)))
  have hBo : IsOpen {y : E × ℝ | y.1 ∈ interior P ∧ -g y.1 < y.2 ∧ y.2 < 1} :=
    (isOpen_interior.preimage continuous_fst).inter
      ((isOpen_lt (hg.neg.comp continuous_fst) continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const))
  have hAi : {y : E × ℝ | y.1 ∈ interior P ∧ -1 < y.2 ∧ y.2 < g y.1} ⊆ interior A :=
    interior_maximal (fun _ hy => ⟨interior_subset hy.1, hy.2.1.le, hy.2.2.le⟩) hAo
  have hBi : {y : E × ℝ | y.1 ∈ interior P ∧ -g y.1 < y.2 ∧ y.2 < 1} ⊆ interior B :=
    interior_maximal (fun _ hy => ⟨interior_subset hy.1, hy.2.1.le, hy.2.2.le⟩) hBo
  change frontier A ∩ frontier B = _
  ext y
  constructor
  · intro hy
    have hyA := hAc.frontier_subset hy.1
    have hyB := hBc.frontier_subset hy.2
    have hb := (abs_lt.mp (hgb y.1 hyA.1)).2
    have hgpos : 0 ≤ g y.1 := by linarith [hyA.2.2, hyB.2.1]
    have hyP : y.1 ∈ interior P := by
      by_contra hn
      have hneg := hgfront y.1 ⟨subset_closure hyA.1, hn⟩
      linarith
    have htop : y.2 = g y.1 := by
      apply le_antisymm hyA.2.2
      by_contra hn
      have hyint := hAi ⟨hyP, by linarith [hyB.2.1], lt_of_not_ge hn⟩
      exact hy.1.2 hyint
    have hbottom : -g y.1 = y.2 := by
      apply le_antisymm hyB.2.1
      by_contra hn
      have hyint := hBi ⟨hyP, lt_of_not_ge hn, by linarith [hyA.2.2]⟩
      exact hy.2.2 hyint
    exact ⟨⟨hyA.1, by linarith⟩, by change y.2 = 0; linarith⟩
  · rintro ⟨⟨hyP, hyg⟩, hyzero⟩
    have hz : y.2 = 0 := hyzero
    have hv : Continuous (fun t : ℝ => (y.1, t)) := continuous_const.prodMk continuous_id
    have hnotA : y ∉ interior A := by
      intro hyA
      have hn : A ∈ 𝓝 (y.1, (0 : ℝ)) := by
        simpa only [← hz, Prod.eta] using mem_interior_iff_mem_nhds.mp hyA
      have hpre := hv.continuousAt.preimage_mem_nhds hn
      have hI : Iic (0 : ℝ) ∈ 𝓝 (0 : ℝ) := Filter.mem_of_superset hpre fun t ht => by
        change t ≤ 0
        simpa only [hyg] using ht.2.2
      have hm := mem_interior_iff_mem_nhds.mpr hI
      simp only [interior_Iic, mem_Iio, lt_self_iff_false] at hm
    have hnotB : y ∉ interior B := by
      intro hyB
      have hn : B ∈ 𝓝 (y.1, (0 : ℝ)) := by
        simpa only [← hz, Prod.eta] using mem_interior_iff_mem_nhds.mp hyB
      have hpre := hv.continuousAt.preimage_mem_nhds hn
      have hI : Ici (0 : ℝ) ∈ 𝓝 (0 : ℝ) := Filter.mem_of_superset hpre fun t ht => by
        change 0 ≤ t
        simpa only [hyg, neg_zero] using ht.2.1
      have hm := mem_interior_iff_mem_nhds.mpr hI
      simp only [interior_Ici, mem_Ioi, lt_self_iff_false] at hm
    exact ⟨⟨subset_closure ⟨hyP, by linarith, by linarith⟩, hnotA⟩,
      ⟨subset_closure ⟨hyP, by linarith, by linarith⟩, hnotB⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercedBallFrontiers.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SignedHeightCrossing.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem graph_mem_frontier_lower_height_region {E : Type*} [TopologicalSpace E]
    {P : Set E} {g : E → ℝ} {a : ℝ} {x : E} (hx : x ∈ P) (hax : a ≤ g x) :
    (x, g x) ∈ frontier {y : E × ℝ | y.1 ∈ P ∧ a ≤ y.2 ∧ y.2 ≤ g y.1} := by
  refine ⟨subset_closure ⟨hx, hax, le_rfl⟩, ?_⟩
  intro hi
  have hv : Continuous (fun t : ℝ => (x, t)) := continuous_const.prodMk continuous_id
  have hn := hv.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hi)
  have hI : Iic (g x) ∈ 𝓝 (g x) := Filter.mem_of_superset hn fun _ ht => ht.2.2
  have hm := mem_interior_iff_mem_nhds.mpr hI
  simp only [interior_Iic, mem_Iio, lt_self_iff_false] at hm

theorem graph_mem_frontier_upper_height_region {E : Type*} [TopologicalSpace E]
    {P : Set E} {g : E → ℝ} {b : ℝ} {x : E} (hx : x ∈ P) (hxb : g x ≤ b) :
    (x, g x) ∈ frontier {y : E × ℝ | y.1 ∈ P ∧ g y.1 ≤ y.2 ∧ y.2 ≤ b} := by
  refine ⟨subset_closure ⟨hx, le_rfl, hxb⟩, ?_⟩
  intro hi
  have hv : Continuous (fun t : ℝ => (x, t)) := continuous_const.prodMk continuous_id
  have hn := hv.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hi)
  have hI : Ici (g x) ∈ 𝓝 (g x) := Filter.mem_of_superset hn fun _ ht => ht.2.1
  have hm := mem_interior_iff_mem_nhds.mpr hI
  simp only [interior_Ici, mem_Ioi, lt_self_iff_false] at hm

theorem signed_height_regions_cross_along_zero_set {E : Type*} [TopologicalSpace E]
    {P : Set E} {g : E → ℝ} (hg : Continuous g) (hgb : ∀ x ∈ P, |g x| < 1)
    (hpos : {x | x ∈ P ∧ g x = 0} ⊆ closure (interior P ∩ {x | 0 < g x}))
    (hneg : {x | x ∈ P ∧ g x = 0} ⊆ closure (interior P ∩ {x | g x < 0})) :
    let A : Set (E × ℝ) := {y | y.1 ∈ P ∧ -1 ≤ y.2 ∧ y.2 ≤ g y.1}
    let B : Set (E × ℝ) := {y | y.1 ∈ P ∧ -g y.1 ≤ y.2 ∧ y.2 ≤ 1}
    let C := {x | x ∈ P ∧ g x = 0} ×ˢ {(0 : ℝ)}
    C ⊆ closure (frontier A ∩ interior B) ∧ C ⊆ closure (frontier A \ B) ∧
      C ⊆ closure (frontier B ∩ interior A) ∧ C ⊆ closure (frontier B \ A) := by
  intro A B C
  have hAi : {y : E × ℝ | y.1 ∈ interior P ∧ -1 < y.2 ∧ y.2 < g y.1} ⊆ interior A := by
    apply interior_maximal
    · exact fun _ hy => ⟨interior_subset hy.1, hy.2.1.le, hy.2.2.le⟩
    · exact ((isOpen_interior (s := P)).preimage continuous_fst).inter
        ((isOpen_lt (continuous_const (y := (-1 : ℝ))) continuous_snd).inter
          (isOpen_lt continuous_snd (hg.comp continuous_fst)))
  have hBi : {y : E × ℝ | y.1 ∈ interior P ∧ -g y.1 < y.2 ∧ y.2 < 1} ⊆ interior B := by
    apply interior_maximal
    · exact fun _ hy => ⟨interior_subset hy.1, hy.2.1.le, hy.2.2.le⟩
    · exact (isOpen_interior.preimage continuous_fst).inter
        ((isOpen_lt (hg.neg.comp continuous_fst) continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const))
  have hAgraph (x) (hx : x ∈ interior P) : (x, g x) ∈ frontier A :=
    graph_mem_frontier_lower_height_region (interior_subset hx)
      (abs_lt.mp (hgb x (interior_subset hx))).1.le
  have hBgraph (x) (hx : x ∈ interior P) : (x, -g x) ∈ frontier B :=
    graph_mem_frontier_upper_height_region (g := fun x => -g x) (b := 1) (interior_subset hx)
      (by have hb := (abs_lt.mp (hgb x (interior_subset hx))).1; linarith)
  have htransfer (q : E → ℝ) (hq : Continuous q) (J : Set E) (V : Set (E × ℝ))
      (hCJ : {x | x ∈ P ∧ g x = 0} ⊆ closure J)
      (hqzero : ∀ x, g x = 0 → q x = 0) (hJV : ∀ x ∈ J, (x, q x) ∈ V) : C ⊆ closure V := by
    rintro y ⟨hy, hyzero⟩
    have he : (y.1, q y.1) = y := Prod.ext rfl ((hqzero y.1 hy.2).trans hyzero.symm)
    rw [← he]
    exact (closure_mono (image_subset_iff.mpr hJV))
      (image_closure_subset_closure_image (continuous_id.prodMk hq) ⟨y.1, hCJ hy, rfl⟩)
  refine ⟨htransfer g hg _ _ hpos (fun _ hx => hx) ?_,
    htransfer g hg _ _ hneg (fun _ hx => hx) ?_,
    htransfer (fun x => -g x) hg.neg _ _ hpos (fun _ hx => by rw [hx, neg_zero]) ?_,
    htransfer (fun x => -g x) hg.neg _ _ hneg (fun _ hx => by rw [hx, neg_zero]) ?_⟩
  · rintro x ⟨hx, hgx⟩
    change 0 < g x at hgx
    exact ⟨hAgraph x hx, hBi ⟨hx, by change -g x < g x; linarith,
      (abs_lt.mp (hgb x (interior_subset hx))).2⟩⟩
  · rintro x ⟨hx, hgx⟩
    change g x < 0 at hgx
    refine ⟨hAgraph x hx, fun hb => ?_⟩
    have hh : -g x ≤ g x := hb.2.1
    linarith
  · rintro x ⟨hx, hgx⟩
    change 0 < g x at hgx
    exact ⟨hBgraph x hx, hAi ⟨hx,
      by have hb := (abs_lt.mp (hgb x (interior_subset hx))).2; change -1 < -g x; linarith,
      by change -g x < g x; linarith⟩⟩
  · rintro x ⟨hx, hgx⟩
    change g x < 0 at hgx
    refine ⟨hBgraph x hx, fun ha => ?_⟩
    have hh : -g x ≤ g x := ha.2.2
    linarith

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SignedHeightCrossing.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingMarkerRoutes.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_disjoint_piercing_marker_routes {E : Type*} [TopologicalSpace E]
    {P : Set E} {g : E → ℝ} (hg : Continuous g) {a : ℝ} (ha1 : a ≤ 1)
    {p₀ p₁ : E × ℝ} (hp₀P : p₀.1 ∈ interior P) (hp₁P : p₁.1 ∈ interior P)
    (hp₀t : -a / 2 ≤ p₀.2 ∧ p₀.2 ≤ 0) (hp₁t : 0 ≤ p₁.2 ∧ p₁.2 ≤ a / 2)
    (hg₀ : 0 < g p₀.1 ∧ g p₀.1 ≤ a / 2) (hg₁ : 0 < g p₁.1 ∧ g p₁.1 ≤ a / 2)
    (hne : p₀ ≠ p₁) :
    ∃ (K₀ K₁ : Set (E × ℝ)) (q₀ q₁ : E × ℝ),
      IsCompact K₀ ∧ IsCompact K₁ ∧ IsConnected K₀ ∧ IsConnected K₁ ∧ Disjoint K₀ K₁ ∧
      p₀ ∈ K₀ ∧ q₀ ∈ K₀ ∧ p₁ ∈ K₁ ∧ q₁ ∈ K₁ ∧
      K₀ ⊆ interior {y : E × ℝ | y.1 ∈ P ∧ -1 ≤ y.2 ∧ y.2 ≤ g y.1} ∩
        (univ ×ˢ Ioo (-a) a) ∧
      K₁ ⊆ interior {y : E × ℝ | y.1 ∈ P ∧ -g y.1 ≤ y.2 ∧ y.2 ≤ 1} ∩
        (univ ×ˢ Ioo (-a) a) ∧
      q₀ ∉ {y : E × ℝ | y.1 ∈ P ∧ -g y.1 ≤ y.2 ∧ y.2 ≤ 1} ∧
      q₁ ∉ {y : E × ℝ | y.1 ∈ P ∧ -1 ≤ y.2 ∧ y.2 ≤ g y.1} := by
  let K₀ := {p₀.1} ×ˢ Icc (-3 * a / 4) p₀.2
  let K₁ := {p₁.1} ×ˢ Icc p₁.2 (3 * a / 4)
  have hlo : -3 * a / 4 ≤ p₀.2 := by linarith [hp₀t.1]
  have hhi : p₁.2 ≤ 3 * a / 4 := by linarith [hp₁t.2]
  have hAi : {y : E × ℝ | y.1 ∈ interior P ∧ -1 < y.2 ∧ y.2 < g y.1} ⊆
      interior {y : E × ℝ | y.1 ∈ P ∧ -1 ≤ y.2 ∧ y.2 ≤ g y.1} := by
    refine interior_maximal ?_ ?_
    · exact fun _ hy => ⟨interior_subset hy.1, hy.2.1.le, hy.2.2.le⟩
    exact ((isOpen_interior (s := P)).preimage continuous_fst).inter
      ((isOpen_lt (continuous_const (y := (-1 : ℝ))) continuous_snd).inter
        (isOpen_lt continuous_snd (hg.comp continuous_fst)))
  have hBi : {y : E × ℝ | y.1 ∈ interior P ∧ -g y.1 < y.2 ∧ y.2 < 1} ⊆
      interior {y : E × ℝ | y.1 ∈ P ∧ -g y.1 ≤ y.2 ∧ y.2 ≤ 1} := by
    refine interior_maximal ?_ ?_
    · exact fun _ hy => ⟨interior_subset hy.1, hy.2.1.le, hy.2.2.le⟩
    exact (isOpen_interior.preimage continuous_fst).inter
      ((isOpen_lt (hg.neg.comp continuous_fst) continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const))
  refine ⟨K₀, K₁, (p₀.1, -3 * a / 4), (p₁.1, 3 * a / 4),
    isCompact_singleton.prod isCompact_Icc, isCompact_singleton.prod isCompact_Icc,
    isConnected_singleton.prod (isConnected_Icc hlo),
    isConnected_singleton.prod (isConnected_Icc hhi), ?_,
    ⟨rfl, hlo, le_rfl⟩, ⟨rfl, le_rfl, hlo⟩, ⟨rfl, le_rfl, hhi⟩,
    ⟨rfl, hhi, le_rfl⟩, ?_, ?_, ?_, ?_⟩
  · apply Set.disjoint_left.mpr
    intro x hx₀ hx₁
    have he₀ : x.1 = p₀.1 := hx₀.1
    have he₁ : x.1 = p₁.1 := hx₁.1
    apply hne (Prod.ext (he₀.symm.trans he₁) _)
    linarith [hx₀.2.2, hx₁.2.1, hp₀t.2, hp₁t.1]
  · intro x hx
    have he : x.1 = p₀.1 := hx.1
    refine ⟨hAi ⟨he.symm ▸ hp₀P, ?_, ?_⟩, mem_univ _, ?_, ?_⟩
    · linarith [hx.2.1]
    · rw [he]
      linarith [hx.2.2, hp₀t.2, hg₀.1]
    · linarith [hx.2.1]
    · linarith [hx.2.2, hp₀t.2]
  · intro x hx
    have he : x.1 = p₁.1 := hx.1
    refine ⟨hBi ⟨he.symm ▸ hp₁P, ?_, ?_⟩, mem_univ _, ?_, ?_⟩
    · rw [he]
      linarith [hx.2.1, hp₁t.1, hg₁.1]
    · linarith [hx.2.2]
    · linarith [hx.2.1, hp₁t.1]
    · linarith [hx.2.2]
  · intro hq
    have hq' : -g p₀.1 ≤ -3 * a / 4 := hq.2.1
    linarith [hg₀.2]
  · intro hq
    have hq' : 3 * a / 4 ≤ g p₁.1 := hq.2.2
    linarith [hg₁.2]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingMarkerRoutes.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercedBallRoof.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem square_closedBall_eq (r : ℝ) :
    Metric.closedBall (0 : ℝ × ℝ) r = Icc (-r) r ×ˢ Icc (-r) r := by
  ext x
  simp only [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, max_le_iff,
    abs_le, mem_prod, mem_Icc]

private theorem square_closedBall_isHPolytope (r : ℝ) :
    IsHPolytope (Metric.closedBall (0 : ℝ × ℝ) r) := by
  rw [square_closedBall_eq]
  exact isHPolytope_Icc.prod isHPolytope_Icc

theorem isPLBall_square_closedBall {r : ℝ} (hr : 0 < r) :
    IsPLBall 2 (Metric.closedBall (0 : ℝ × ℝ) r) := by
  have hinter : (interior (Metric.closedBall (0 : ℝ × ℝ) r)).Nonempty := by
    rw [interior_closedBall _ hr.ne']
    exact ⟨0, Metric.mem_ball_self hr⟩
  simpa only [Module.finrank_prod, Module.finrank_self, Nat.reduceAdd] using
    (square_closedBall_isHPolytope r).isPLBall hinter

theorem exists_piercing_square_roof_with_sign_closures {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKP : K ⊆ interior (Metric.closedBall (0 : ℝ × ℝ) 1)) {a : ℝ} (ha : 0 < a) :
    ∃ g : (ℝ × ℝ) → ℝ, IsPiecewiseAffineOn g univ ∧
      (∀ x ∈ Metric.closedBall (0 : ℝ × ℝ) 1, |g x| ≤ a / 2) ∧
      (∀ x ∈ frontier (Metric.closedBall (0 : ℝ × ℝ) 1), g x < 0) ∧
      (∀ x ∈ K, 0 < g x) ∧
      IsPLSphere 1 {x | x ∈ Metric.closedBall (0 : ℝ × ℝ) 1 ∧ g x = 0} ∧
      ({x | x ∈ Metric.closedBall (0 : ℝ × ℝ) 1 ∧ g x = 0} ⊆
        closure (interior (Metric.closedBall (0 : ℝ × ℝ) 1) ∩ {x | 0 < g x})) ∧
      {x | x ∈ Metric.closedBall (0 : ℝ × ℝ) 1 ∧ g x = 0} ⊆
        closure (interior (Metric.closedBall (0 : ℝ × ℝ) 1) ∩ {x | g x < 0}) := by
  have hKnorm (x) (hx : x ∈ K) : ‖x‖ < 1 := by
    have hm := hKP hx
    rwa [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at hm
  obtain ⟨r, hr, hr1, hKr⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ x ∈ K, ‖x‖ < r := by
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
      simp only [hKe, mem_empty_iff_false, false_implies, implies_true]
    · obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
      refine ⟨(‖x‖ + 1) / 2, by positivity, by linarith [hKnorm x hx], ?_⟩
      intro y hy
      exact (hmax hy).trans_lt (by linarith [hKnorm x hx])
  let c := a / 4
  have hc : 0 < c := by dsimp [c]; positivity
  let g : (ℝ × ℝ) → ℝ := fun x => c * (r - ‖x‖)
  have hnorm : IsPiecewiseAffineOn (norm : (ℝ × ℝ) → ℝ) univ := by
    have hfst : IsPiecewiseAffineOn (Prod.fst : ℝ × ℝ → ℝ) univ :=
      isPiecewiseAffineOn_of_affine (LinearMap.fst ℝ ℝ ℝ).toAffineMap isOpen_univ
    have hsnd : IsPiecewiseAffineOn (Prod.snd : ℝ × ℝ → ℝ) univ :=
      isPiecewiseAffineOn_of_affine (LinearMap.snd ℝ ℝ ℝ).toAffineMap isOpen_univ
    convert hfst.abs.max hsnd.abs using 1
  have hg : IsPiecewiseAffineOn g univ := by
    let A : ℝ →ᵃ[ℝ] ℝ := (-c) • AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ (c * r)
    have hcomp := (isPiecewiseAffineOn_of_affine A isOpen_univ).comp hnorm
    simp only [preimage_univ, inter_univ] at hcomp
    convert hcomp using 1
    ext x
    change c * (r - ‖x‖) = -c * ‖x‖ + c * r
    ring
  have hzero : {x | x ∈ Metric.closedBall (0 : ℝ × ℝ) 1 ∧ g x = 0} =
      Metric.sphere (0 : ℝ × ℝ) r := by
    ext x
    simp only [mem_ofPred_eq, mem_closedBall_zero_iff, mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨-, hx⟩
      have hx' : r - ‖x‖ = 0 := (mul_eq_zero.mp hx).resolve_left hc.ne'
      linarith
    · intro hx
      exact ⟨hx ▸ hr1.le, by dsimp [g]; rw [hx, sub_self, mul_zero]⟩
  refine ⟨g, hg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hn := mem_closedBall_zero_iff.mp hx
    have hnonneg := norm_nonneg x
    dsimp [g, c]
    apply abs_le.mpr
    constructor <;> nlinarith
  · intro x hx
    rw [frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm] at hx
    dsimp [g]
    rw [hx]
    exact mul_neg_of_pos_of_neg hc (sub_neg.mpr hr1)
  · intro x hx
    exact mul_pos hc (sub_pos.mpr (hKr x hx))
  · rw [hzero, ← frontier_closedBall _ hr.ne']
    exact (square_closedBall_isHPolytope r).isPLSphere_frontier
      (by simp only [Module.finrank_prod, Module.finrank_self, Nat.reduceAdd])
      (by rw [interior_closedBall _ hr.ne']; exact ⟨0, Metric.mem_ball_self hr⟩)
  · rw [hzero]
    have he : interior (Metric.closedBall (0 : ℝ × ℝ) 1) ∩ {x | 0 < g x} =
        Metric.ball (0 : ℝ × ℝ) r := by
      ext x
      rw [interior_closedBall _ one_ne_zero]
      simp only [mem_inter_iff, mem_ball_zero_iff, mem_ofPred_eq]
      change (‖x‖ < 1 ∧ 0 < c * (r - ‖x‖)) ↔ ‖x‖ < r
      rw [mul_pos_iff_of_pos_left hc, sub_pos]
      exact ⟨And.right, fun hx => ⟨hx.trans hr1, hx⟩⟩
    rw [he, closure_ball _ hr.ne']
    exact Metric.sphere_subset_closedBall
  · rw [hzero]
    have he : interior (Metric.closedBall (0 : ℝ × ℝ) 1) ∩ {x | g x < 0} =
        Metric.ball (0 : ℝ × ℝ) 1 ∩ (Metric.closedBall (0 : ℝ × ℝ) r)ᶜ := by
      ext x
      rw [interior_closedBall _ one_ne_zero]
      simp only [mem_inter_iff, mem_ball_zero_iff, mem_compl_iff, mem_closedBall_zero_iff,
        mem_ofPred_eq, not_le]
      change (‖x‖ < 1 ∧ c * (r - ‖x‖) < 0) ↔ (‖x‖ < 1 ∧ r < ‖x‖)
      constructor
      · rintro ⟨hx, hgx⟩
        exact ⟨hx, by nlinarith⟩
      · rintro ⟨hx, hgx⟩
        exact ⟨hx, mul_neg_of_pos_of_neg hc (sub_neg.mpr hgx)⟩
    rw [he]
    intro x hx
    have hxnorm : ‖x‖ = r := mem_sphere_zero_iff_norm.mp hx
    apply Metric.isOpen_ball.inter_closure
    refine ⟨mem_ball_zero_iff.mpr (hxnorm ▸ hr1), ?_⟩
    have hxfront : x ∈ frontier (Metric.closedBall (0 : ℝ × ℝ) r) := by
      rwa [frontier_closedBall _ hr.ne']
    rw [frontier_eq_closure_inter_closure] at hxfront
    exact hxfront.2

theorem exists_piercing_square_roof {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKP : K ⊆ interior (Metric.closedBall (0 : ℝ × ℝ) 1)) {a : ℝ} (ha : 0 < a) :
    ∃ g : (ℝ × ℝ) → ℝ, IsPiecewiseAffineOn g univ ∧
      (∀ x ∈ Metric.closedBall (0 : ℝ × ℝ) 1, |g x| ≤ a / 2) ∧
      (∀ x ∈ frontier (Metric.closedBall (0 : ℝ × ℝ) 1), g x < 0) ∧
      (∀ x ∈ K, 0 < g x) ∧
      IsPLSphere 1 {x | x ∈ Metric.closedBall (0 : ℝ × ℝ) 1 ∧ g x = 0} := by
  obtain ⟨g, hg, hga, hgf, hgK, hzero, -⟩ :=
    exists_piercing_square_roof_with_sign_closures hK hKP ha
  exact ⟨g, hg, hga, hgf, hgK, hzero⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercedBallRoof.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercedBallModel.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_crossing_pierced_square_ball_pair {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKP : K ⊆ interior (Metric.closedBall (0 : ℝ × ℝ) 1))
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ (A B : Set ((ℝ × ℝ) × ℝ)) (f₀ f₁ : ((ℝ × ℝ) × ℝ) → (ℝ × ℝ) × ℝ),
      IsPLBall 3 A ∧ IsPLBall 3 B ∧
      IsPLHomeomorphOn f₀ (Metric.closedBall (0 : ℝ × ℝ) 1 ×ˢ Icc (-1 : ℝ) 0) A ∧
      IsPLHomeomorphOn f₁ (Metric.closedBall (0 : ℝ × ℝ) 1 ×ˢ Icc (0 : ℝ) 1) B ∧
      IsPLHomeomorphOn f₀ (Metric.closedBall (0 : ℝ × ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
        (Metric.closedBall (0 : ℝ × ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∧
      IsPLHomeomorphOn f₁ (Metric.closedBall (0 : ℝ × ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
        (Metric.closedBall (0 : ℝ × ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∧
      EqOn f₀ id (univ ×ˢ Ioo (-a) a)ᶜ ∧ EqOn f₁ id (univ ×ˢ Ioo (-a) a)ᶜ ∧
      (interior A ∩ interior B).Nonempty ∧ IsPLSphere 1 (frontier A ∩ frontier B) ∧
      frontier A ∩ frontier B ⊆ Metric.closedBall (0 : ℝ × ℝ) 1 ×ˢ {(0 : ℝ)} ∧
      A ∩ B ⊆ interior (Metric.closedBall (0 : ℝ × ℝ) 1) ×ˢ Icc (-a / 2) (a / 2) ∧
      A ∪ B ⊆ Metric.closedBall (0 : ℝ × ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∧
      K ×ˢ Ioo (-1 : ℝ) 1 ⊆ interior A ∪ interior B ∧
      A \ (univ ×ˢ Ioo (-a) a) =
        (Metric.closedBall (0 : ℝ × ℝ) 1 ×ˢ Icc (-1 : ℝ) 0) \ (univ ×ˢ Ioo (-a) a) ∧
      B \ (univ ×ˢ Ioo (-a) a) =
        (Metric.closedBall (0 : ℝ × ℝ) 1 ×ˢ Icc (0 : ℝ) 1) \ (univ ×ˢ Ioo (-a) a) ∧
      (frontier A ∩ frontier B ⊆ closure (frontier A ∩ interior B)) ∧
      (frontier A ∩ frontier B ⊆ closure (frontier A \ B)) ∧
      (frontier A ∩ frontier B ⊆ closure (frontier B ∩ interior A)) ∧
      (frontier A ∩ frontier B ⊆ closure (frontier B \ A)) ∧
      ∀ p₀ ∈ K ×ˢ {(0 : ℝ)}, ∀ p₁ ∈ K ×ˢ {(0 : ℝ)}, p₀ ≠ p₁ →
        ∃ (L₀ L₁ : Set ((ℝ × ℝ) × ℝ)) (q₀ q₁ : (ℝ × ℝ) × ℝ),
          IsCompact L₀ ∧ IsCompact L₁ ∧ IsConnected L₀ ∧ IsConnected L₁ ∧
          Disjoint L₀ L₁ ∧ p₀ ∈ L₀ ∧ q₀ ∈ L₀ ∧ p₁ ∈ L₁ ∧ q₁ ∈ L₁ ∧
          L₀ ⊆ interior A ∩ (univ ×ˢ Ioo (-a) a) ∧
          L₁ ⊆ interior B ∩ (univ ×ˢ Ioo (-a) a) ∧ q₀ ∉ B ∧ q₁ ∉ A := by
  have h0 : (0 : ℝ × ℝ) ∈ interior (Metric.closedBall (0 : ℝ × ℝ) 1) := by
    rw [interior_closedBall _ one_ne_zero]
    exact Metric.mem_ball_self zero_lt_one
  obtain ⟨g, hg, hga, hgfront, hgK', hzero, hpos, hnegzero⟩ :=
    exists_piercing_square_roof_with_sign_closures
    (hK.union isCompact_singleton) (union_subset hKP (singleton_subset_iff.mpr h0)) ha
  have hgK (x) (hx : x ∈ K) : 0 < g x := hgK' x (Or.inl hx)
  have hg0 : 0 < g 0 := hgK' 0 (Or.inr rfl)
  have hP : IsPLBall 2 (Metric.closedBall (0 : ℝ × ℝ) 1) :=
    isPLBall_square_closedBall zero_lt_one
  obtain ⟨A, B, hA, hB, hAe, hBe, hAB, hcover⟩ :=
    exists_pierced_prism_ball_pair hg ha ha1 hP hga
  have hbound (x) (hx : x ∈ Metric.closedBall (0 : ℝ × ℝ) 1) : |g x| < 1 := by
    exact (hga x hx).trans_lt (by linarith)
  have hfront : frontier A ∩ frontier B =
      {x | x ∈ Metric.closedBall (0 : ℝ × ℝ) 1 ∧ g x = 0} ×ˢ {(0 : ℝ)} := by
    rw [hAe, hBe]
    exact frontier_inter_signed_height_balls Metric.isClosed_closedBall
      (continuousOn_univ.mp hg.continuousOn) hbound hgfront
  have hcross : (frontier A ∩ frontier B ⊆ closure (frontier A ∩ interior B)) ∧
      (frontier A ∩ frontier B ⊆ closure (frontier A \ B)) ∧
      (frontier A ∩ frontier B ⊆ closure (frontier B ∩ interior A)) ∧
      (frontier A ∩ frontier B ⊆ closure (frontier B \ A)) := by
    rw [hfront, hAe, hBe]
    exact signed_height_regions_cross_along_zero_set
      (continuousOn_univ.mp hg.continuousOn) hbound hpos hnegzero
  have hneg : IsPiecewiseAffineOn (fun x => -g x) univ := by
    have hn : IsPiecewiseAffineOn (fun t : ℝ => -t) univ :=
      isPiecewiseAffineOn_of_affine (-(AffineMap.id ℝ ℝ)) isOpen_univ
    simpa only [preimage_univ, inter_univ, Function.comp_def] using hn.comp hg
  have hnga : ∀ x ∈ Metric.closedBall (0 : ℝ × ℝ) 1, |(-g x)| ≤ a / 2 := by
    simpa only [abs_neg] using hga
  have hfix (f : (ℝ × ℝ) → ℝ) : EqOn (piercingHeightMove f a) id
      (univ ×ˢ Ioo (-a) a)ᶜ := by
    intro x hx
    apply piercingHeightMove_eq_self
    by_cases hxl : x.2 ≤ -a
    · exact Or.inl hxl
    · exact Or.inr (le_of_not_gt fun hxu => hx ⟨mem_univ _, lt_of_not_ge hxl, hxu⟩)
  refine ⟨A, B, piercingHeightMove g a, piercingHeightMove (fun x => -g x) a,
    hA, hB, ?_, ?_, isPLHomeomorphOn_piercingHeightMove_self hg ha1 hP.isPolyhedron,
    isPLHomeomorphOn_piercingHeightMove_self hneg ha1 hP.isPolyhedron,
    hfix _, hfix _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hcross.1, hcross.2.1, hcross.2.2.1, hcross.2.2.2, ?_⟩
  · have hp := isPLHomeomorphOn_piercingHeightMove hg a hP.isPolyhedron (-1) 0
    rwa [piercingHeightMove_image_lower ha ha1 hga, ← hAe] at hp
  · have hp := isPLHomeomorphOn_piercingHeightMove hneg a hP.isPolyhedron 0 1
    rwa [piercingHeightMove_image_upper ha ha1 hnga, ← hBe] at hp
  · have hO : IsOpen {y : (ℝ × ℝ) × ℝ |
        y.1 ∈ interior (Metric.closedBall (0 : ℝ × ℝ) 1) ∧ |y.2| < g y.1} :=
      (isOpen_interior.preimage continuous_fst).inter
        (isOpen_lt continuous_snd.abs
          ((continuousOn_univ.mp hg.continuousOn).comp continuous_fst))
    have hsub : {y : (ℝ × ℝ) × ℝ |
        y.1 ∈ interior (Metric.closedBall (0 : ℝ × ℝ) 1) ∧ |y.2| < g y.1} ⊆ A ∩ B := by
      rw [hAB]
      exact fun _ hy => ⟨interior_subset hy.1, hy.2.le⟩
    have hi := interior_maximal hsub hO
    rw [interior_inter] at hi
    exact ⟨(0, 0), hi ⟨h0, by simpa only [abs_zero] using hg0⟩⟩
  · rw [hfront]
    exact hzero.of_isPLHomeomorphOn (hzero.isPolyhedron.isPLHomeomorphOn_prod_const 0)
  · rw [hfront]
    exact prod_mono (fun _ hx => hx.1) Subset.rfl
  · rw [hAB]
    intro y hy
    have hypos : 0 ≤ g y.1 := (abs_nonneg y.2).trans hy.2
    have hyint : y.1 ∈ interior (Metric.closedBall (0 : ℝ × ℝ) 1) := by
      by_contra hn
      exact (not_lt_of_ge hypos) (hgfront y.1 ⟨subset_closure hy.1, hn⟩)
    have hz : |y.2| ≤ a / 2 :=
      hy.2.trans ((le_abs_self (g y.1)).trans (hga y.1 hy.1))
    exact ⟨hyint, by simpa only [mem_Icc, neg_div] using abs_le.mp hz⟩
  · rw [hAe, hBe]
    rintro y (hy | hy)
    · have hb := (abs_lt.mp (hbound y.1 hy.1)).2
      exact ⟨hy.1, hy.2.1, hy.2.2.trans hb.le⟩
    · have hb := (abs_lt.mp (hbound y.1 hy.1)).2
      exact ⟨hy.1, (by linarith : (-1 : ℝ) ≤ -g y.1).trans hy.2.1, hy.2.2⟩
  · have hbase : K ⊆ interior (Metric.closedBall (0 : ℝ × ℝ) 1) ∩ {x | 0 < g x} :=
      fun x hx => ⟨hKP hx, hgK x hx⟩
    exact (prod_mono hbase Subset.rfl).trans hcover
  · rw [hAe, ← piercingHeightMove_image_lower ha ha1 hga]
    exact piercingHeightMove_image_diff_slab g a _
  · rw [hBe, ← piercingHeightMove_image_upper ha ha1
      hnga]
    exact piercingHeightMove_image_diff_slab (fun x => -g x) a _
  · intro p₀ hp₀ p₁ hp₁ hne
    have ht₀ : p₀.2 = 0 := hp₀.2
    have ht₁ : p₁.2 = 0 := hp₁.2
    have hg₀ := (le_abs_self (g p₀.1)).trans (hga p₀.1 (interior_subset (hKP hp₀.1)))
    have hg₁ := (le_abs_self (g p₁.1)).trans (hga p₁.1 (interior_subset (hKP hp₁.1)))
    rw [hAe, hBe]
    exact exists_disjoint_piercing_marker_routes (continuousOn_univ.mp hg.continuousOn) ha1
      (hKP hp₀.1) (hKP hp₁.1) (by rw [ht₀]; constructor <;> linarith)
      (by rw [ht₁]; constructor <;> linarith) ⟨hgK _ hp₀.1, hg₀⟩ ⟨hgK _ hp₁.1, hg₁⟩ hne

theorem exists_pierced_square_ball_pair {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKP : K ⊆ interior (Metric.closedBall (0 : ℝ × ℝ) 1))
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ (A B : Set ((ℝ × ℝ) × ℝ)) (f₀ f₁ : ((ℝ × ℝ) × ℝ) → (ℝ × ℝ) × ℝ),
      IsPLBall 3 A ∧ IsPLBall 3 B ∧
      IsPLHomeomorphOn f₀ (Metric.closedBall (0 : ℝ × ℝ) 1 ×ˢ Icc (-1 : ℝ) 0) A ∧
      IsPLHomeomorphOn f₁ (Metric.closedBall (0 : ℝ × ℝ) 1 ×ˢ Icc (0 : ℝ) 1) B ∧
      IsPLHomeomorphOn f₀ (Metric.closedBall (0 : ℝ × ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
        (Metric.closedBall (0 : ℝ × ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∧
      IsPLHomeomorphOn f₁ (Metric.closedBall (0 : ℝ × ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
        (Metric.closedBall (0 : ℝ × ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∧
      EqOn f₀ id (univ ×ˢ Ioo (-a) a)ᶜ ∧ EqOn f₁ id (univ ×ˢ Ioo (-a) a)ᶜ ∧
      (interior A ∩ interior B).Nonempty ∧ IsPLSphere 1 (frontier A ∩ frontier B) ∧
      frontier A ∩ frontier B ⊆ Metric.closedBall (0 : ℝ × ℝ) 1 ×ˢ {(0 : ℝ)} ∧
      A ∩ B ⊆ interior (Metric.closedBall (0 : ℝ × ℝ) 1) ×ˢ Icc (-a / 2) (a / 2) ∧
      A ∪ B ⊆ Metric.closedBall (0 : ℝ × ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∧
      K ×ˢ Ioo (-1 : ℝ) 1 ⊆ interior A ∪ interior B ∧
      A \ (univ ×ˢ Ioo (-a) a) =
        (Metric.closedBall (0 : ℝ × ℝ) 1 ×ˢ Icc (-1 : ℝ) 0) \ (univ ×ˢ Ioo (-a) a) ∧
      B \ (univ ×ˢ Ioo (-a) a) =
        (Metric.closedBall (0 : ℝ × ℝ) 1 ×ˢ Icc (0 : ℝ) 1) \ (univ ×ˢ Ioo (-a) a) ∧
      ∀ p₀ ∈ K ×ˢ {(0 : ℝ)}, ∀ p₁ ∈ K ×ˢ {(0 : ℝ)}, p₀ ≠ p₁ →
        ∃ (L₀ L₁ : Set ((ℝ × ℝ) × ℝ)) (q₀ q₁ : (ℝ × ℝ) × ℝ),
          IsCompact L₀ ∧ IsCompact L₁ ∧ IsConnected L₀ ∧ IsConnected L₁ ∧
          Disjoint L₀ L₁ ∧ p₀ ∈ L₀ ∧ q₀ ∈ L₀ ∧ p₁ ∈ L₁ ∧ q₁ ∈ L₁ ∧
          L₀ ⊆ interior A ∩ (univ ×ˢ Ioo (-a) a) ∧
          L₁ ⊆ interior B ∩ (univ ×ˢ Ioo (-a) a) ∧ q₀ ∉ B ∧ q₁ ∉ A := by
  obtain ⟨A, B, f₀, f₁, hA, hB, hf₀, hf₁, hs₀, hs₁, hfix₀, hfix₁, hint,
    hcircle, hsub, hlens, hU, hcover, hAdiff, hBdiff, -, -, -, -, hroutes⟩ :=
    exists_crossing_pierced_square_ball_pair hK hKP ha ha1
  exact ⟨A, B, f₀, f₁, hA, hB, hf₀, hf₁, hs₀, hs₁, hfix₀, hfix₁, hint,
    hcircle, hsub, hlens, hU, hcover, hAdiff, hBdiff, hroutes⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercedBallModel.lean ======
