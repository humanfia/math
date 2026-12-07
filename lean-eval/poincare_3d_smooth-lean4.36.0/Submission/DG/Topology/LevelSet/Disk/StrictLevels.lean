-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Connected/BallInterior.lean, DifferentialGeometry/Topology/Connected/MaximumPrinciple.lean, DifferentialGeometry/Topology/LevelSet/Disk/StrictLevels.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Order.Compact
import Submission.DG.Topology.Connected.ComponentIn
import Submission.DG.Topology.Connected.CircleCaps

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Connected/BallInterior.lean ======
section


section

noncomputable section

open Set Metric

namespace DifferentialGeometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem joinedIn_ball_inter_of_isPreconnected_closedBall_inter
    {R : ℝ} (hR : 0 < R) {U : Set E} (hU : IsOpen U)
    (hconn : IsPreconnected (closedBall (0 : E) R ∩ U))
    {x y : E} (hx : x ∈ ball (0 : E) R ∩ U) (hy : y ∈ ball (0 : E) R ∩ U) :
    JoinedIn (ball (0 : E) R ∩ U) x y := by
  let D := closedBall (0 : E) R
  let : LocallyPathConnectedSpace D := (convex_closedBall (0 : E) R).locallyPathConnectedSpace
  let S : Set D := Subtype.val ⁻¹' U
  have hS : IsOpen S := hU.preimage continuous_subtype_val
  have himage : Subtype.val '' S = closedBall (0 : E) R ∩ U := by
    ext z
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.property, hz⟩
    · rintro ⟨hzD, hzU⟩
      exact ⟨⟨z, hzD⟩, hzU, rfl⟩
  have hSc : IsPreconnected S :=
    Topology.IsInducing.subtypeVal.isPreconnected_image.mp (himage.symm ▸ hconn)
  let xD : D := ⟨x, ball_subset_closedBall hx.1⟩
  let yD : D := ⟨y, ball_subset_closedBall hy.1⟩
  have hpath := hS.isConnected_iff_isPathConnected.mp ⟨⟨xD, hx.2⟩, hSc⟩
  obtain ⟨γ, hγ⟩ := hpath.joinedIn xD hx.2 yD hy.2
  let γE : Path x y := γ.map continuous_subtype_val
  have hγD (t : unitInterval) : γE t ∈ closedBall (0 : E) R := (γ t).property
  have hγU (t : unitInterval) : γE t ∈ U := hγ t
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_range γE.continuous).exists_thickening_subset_open
    hU (range_subset_iff.mpr hγU)
  let θ := min (1 / 2 : ℝ) (δ / (2 * R))
  have hθ : 0 < θ := lt_min (by norm_num) (div_pos hδ (by positivity))
  have hθhalf : θ ≤ 1 / 2 := min_le_left _ _
  have hθδ : θ * R < δ := by
    have hle : θ ≤ δ / (2 * R) := min_le_right _ _
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * R)).mp hle
    nlinarith
  let kappa := 1 - θ
  have hkappa : 0 < kappa := by dsimp only [kappa]; linarith
  have hkappa1 : kappa < 1 := by dsimp only [kappa]; linarith
  have hdist (z : E) (hz : z ∈ closedBall (0 : E) R) : dist (kappa • z) z < δ := by
    rw [dist_eq_norm, show kappa • z - z = (kappa - 1) • z by
      simp only [sub_smul, one_smul], norm_smul, Real.norm_eq_abs]
    have habs : |kappa - 1| = θ := by rw [abs_of_neg (by linarith)]; dsimp only [kappa]; ring
    rw [habs]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) hθ.le).trans_lt hθδ
  have hshrink (z : E) (hz : z ∈ closedBall (0 : E) R) : kappa • z ∈ ball (0 : E) R := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hkappa]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) hkappa.le).trans_lt
      (by nlinarith)
  have hkappaU (t : unitInterval) : kappa • γE t ∈ U :=
    hthick ((ball_subset_thickening (show γE t ∈ range γE from ⟨t, rfl⟩) δ) (hdist _ (hγD t)))
  have hkappapath : JoinedIn (ball (0 : E) R ∩ U) (kappa • x) (kappa • y) := by
    refine ⟨γE.map (continuous_const.smul continuous_id), ?_⟩
    intro t
    exact ⟨hshrink _ (hγD t), hkappaU t⟩
  have hjoin (z : E) (hz : z ∈ ball (0 : E) R ∩ U) (hzrange : z ∈ range γE) :
      JoinedIn (ball (0 : E) R ∩ U) z (kappa • z) := by
    apply JoinedIn.of_segment_subset
    exact subset_inter
      ((convex_ball (0 : E) R).segment_subset hz.1 (hshrink z (ball_subset_closedBall hz.1)))
      (((convex_ball z δ).segment_subset (mem_ball_self hδ)
        (hdist z (ball_subset_closedBall hz.1))).trans
          ((ball_subset_thickening hzrange δ).trans hthick))
  exact (hjoin x hx ⟨0, γE.source⟩).trans
    (hkappapath.trans (hjoin y hy ⟨1, γE.target⟩).symm)

theorem isPreconnected_ball_inter_of_isPreconnected_closedBall_inter
    {R : ℝ} (hR : 0 < R) {U : Set E} (hU : IsOpen U)
    (hconn : IsPreconnected (closedBall (0 : E) R ∩ U)) :
    IsPreconnected (ball (0 : E) R ∩ U) := by
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  obtain ⟨γ, hγ⟩ := joinedIn_ball_inter_of_isPreconnected_closedBall_inter hR hU hconn hx hy
  exact ⟨range γ, range_subset_iff.mpr hγ, ⟨0, γ.source⟩, ⟨1, γ.target⟩,
    (isConnected_range γ.continuous).isPreconnected⟩


end DifferentialGeometry.Topology

open DifferentialGeometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem ContinuousOn.isPreconnected_ball_gt_of_closedBall
    {R : ℝ} (hR : 0 < R) {f : E → ℝ}
    (hf : ContinuousOn f (closedBall (0 : E) R)) {a : ℝ}
    (hconn : IsPreconnected (closedBall (0 : E) R ∩ {x | a < f x})) :
    IsPreconnected (ball (0 : E) R ∩ {x | a < f x}) := by
  let D := closedBall (0 : E) R
  have hopen : IsOpen {x : D | a < f x} :=
    isOpen_lt continuous_const (hf.domRestrict)
  obtain ⟨U, hU, hUS⟩ := _root_.Topology.IsInducing.subtypeVal.isOpen_iff.mp hopen
  have heq (x : E) (hx : x ∈ closedBall (0 : E) R) : x ∈ U ↔ a < f x := by
    exact Set.ext_iff.mp hUS ⟨x, hx⟩
  have hc : closedBall (0 : E) R ∩ U = closedBall (0 : E) R ∩ {x | a < f x} := by
    ext x
    exact and_congr_right (heq x)
  have ho : ball (0 : E) R ∩ U = ball (0 : E) R ∩ {x | a < f x} := by
    ext x
    exact and_congr_right (fun hx => heq x (ball_subset_closedBall hx))
  rw [← ho]
  exact isPreconnected_ball_inter_of_isPreconnected_closedBall_inter hR hU (hc.symm ▸ hconn)

theorem ContinuousOn.isPreconnected_ball_lt_of_closedBall
    {R : ℝ} (hR : 0 < R) {f : E → ℝ}
    (hf : ContinuousOn f (closedBall (0 : E) R)) {a : ℝ}
    (hconn : IsPreconnected (closedBall (0 : E) R ∩ {x | f x < a})) :
    IsPreconnected (ball (0 : E) R ∩ {x | f x < a}) := by
  have h := hf.neg.isPreconnected_ball_gt_of_closedBall hR (a := -a)
  simpa only [Pi.neg_apply, neg_lt_neg_iff] using
    h (by simpa only [Pi.neg_apply, neg_lt_neg_iff] using hconn)

end

end
end
-- ====== end DifferentialGeometry/Topology/Connected/BallInterior.lean ======

-- ====== begin DifferentialGeometry/Topology/Connected/MaximumPrinciple.lean ======
section


section

open Set

variable {X α : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
  [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α]

theorem Continuous.connectedComponentIn_gt_inter_nonempty_of_maximum_principle
    {f : X → α} (hf : Continuous f) {a : α} (ha : IsCompact {x | a ≤ f x})
    {B : Set X}
    (hmax : ∀ Ω : Set X, IsOpen Ω → IsCompact (closure Ω) → Ω ⊆ Bᶜ →
      ∀ c : α, (∀ x ∈ frontier Ω, f x ≤ c) → ∀ x ∈ Ω, f x ≤ c)
    {x : X} (hx : a < f x) :
    (connectedComponentIn {y | a < f y} x ∩ B).Nonempty := by
  let U := {y | a < f y}
  let C := connectedComponentIn U x
  have hU : IsOpen U := isOpen_lt continuous_const hf
  have hC : IsOpen C := hU.connectedComponentIn
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hcompact : IsCompact (closure C) := ha.of_isClosed_subset isClosed_closure
    (closure_minimal (fun y hy => (show a < f y from connectedComponentIn_subset U x hy).le)
      (isClosed_le continuous_const hf))
  by_contra hne
  have hCB : C ⊆ Bᶜ := fun y hy hB => hne ⟨y, hy, hB⟩
  have hboundary (y : X) (hy : y ∈ frontier C) : f y ≤ a := by
    apply le_of_not_gt
    intro hyU
    have hyC : y ∈ C := (closure_connectedComponentIn_inter U x).subset ⟨hy.1, hyU⟩
    exact hy.2 (hC.interior_eq.symm ▸ hyC)
  exact (not_le_of_gt hx) (hmax C hC hcompact hCB a hboundary x hxC)

theorem Continuous.isPreconnected_gt_of_maximum_principle
    {f : X → α} (hf : Continuous f) {a : α} (ha : IsCompact {x | a ≤ f x})
    {B : Set X}
    (hmax : ∀ Ω : Set X, IsOpen Ω → IsCompact (closure Ω) → Ω ⊆ Bᶜ →
      ∀ c : α, (∀ x ∈ frontier Ω, f x ≤ c) → ∀ x ∈ Ω, f x ≤ c)
    (hB : IsPreconnected (B ∩ {x | a < f x})) : IsPreconnected {x | a < f x} := by
  by_cases hne : ({x | a < f x} : Set X).Nonempty
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨p, hpC, hpB⟩ := hf.connectedComponentIn_gt_inter_nonempty_of_maximum_principle
      ha hmax hx
    have hpU : a < f p := connectedComponentIn_subset {y | a < f y} x hpC
    have hcap : B ∩ {y | a < f y} ⊆ connectedComponentIn {y | a < f y} p :=
      hB.subset_connectedComponentIn ⟨hpB, hpU⟩ inter_subset_right
    have heq : connectedComponentIn {y | a < f y} x = {y | a < f y} := by
      apply Subset.antisymm (connectedComponentIn_subset _ _)
      intro y hy
      obtain ⟨q, hqC, hqB⟩ := hf.connectedComponentIn_gt_inter_nonempty_of_maximum_principle
        ha hmax hy
      have hqU : a < f q := connectedComponentIn_subset {z | a < f z} y hqC
      have hqCx : q ∈ connectedComponentIn {z | a < f z} x := by
        rw [connectedComponentIn_eq hpC]
        exact hcap ⟨hqB, hqU⟩
      rw [(connectedComponentIn_eq hqCx).trans (connectedComponentIn_eq hqC).symm]
      exact mem_connectedComponentIn hy
    rw [← heq]
    exact isPreconnected_connectedComponentIn
  · rw [not_nonempty_iff_eq_empty.mp hne]
    exact isPreconnected_empty

theorem Continuous.connectedComponentIn_lt_inter_nonempty_of_minimum_principle
    {f : X → α} (hf : Continuous f) {a : α} (ha : IsCompact {x | f x ≤ a})
    {B : Set X}
    (hmin : ∀ Ω : Set X, IsOpen Ω → IsCompact (closure Ω) → Ω ⊆ Bᶜ →
      ∀ c : α, (∀ x ∈ frontier Ω, c ≤ f x) → ∀ x ∈ Ω, c ≤ f x)
    {x : X} (hx : f x < a) :
    (connectedComponentIn {y | f y < a} x ∩ B).Nonempty :=
  Continuous.connectedComponentIn_gt_inter_nonempty_of_maximum_principle
    (α := OrderDual α) hf ha hmin hx

theorem Continuous.isPreconnected_lt_of_minimum_principle
    {f : X → α} (hf : Continuous f) {a : α} (ha : IsCompact {x | f x ≤ a})
    {B : Set X}
    (hmin : ∀ Ω : Set X, IsOpen Ω → IsCompact (closure Ω) → Ω ⊆ Bᶜ →
      ∀ c : α, (∀ x ∈ frontier Ω, c ≤ f x) → ∀ x ∈ Ω, c ≤ f x)
    (hB : IsPreconnected (B ∩ {x | f x < a})) : IsPreconnected {x | f x < a} :=
  Continuous.isPreconnected_gt_of_maximum_principle (α := OrderDual α) hf ha hmin hB

end
end
-- ====== end DifferentialGeometry/Topology/Connected/MaximumPrinciple.lean ======

-- ====== begin DifferentialGeometry/Topology/LevelSet/Disk/StrictLevels.lean ======
section


section

noncomputable section

open Set Metric

namespace DifferentialGeometry.Topology

local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem isPreconnected_ball_superlevel_of_maximum_principle
    {R : ℝ} (hR : 0 < R) {f : V → ℝ}
    (hf : ContinuousOn f (closedBall (0 : V) R))
    (hboundary : ∀ x ∈ sphere (0 : V) R, f x = x 0)
    (hmax : ∀ Ω : Set (closedBall (0 : V) R), IsOpen Ω → IsCompact (closure Ω) →
      Ω ⊆ {x | ‖(x : V)‖ = R}ᶜ → ∀ c : ℝ,
        (∀ x ∈ frontier Ω, f x ≤ c) → ∀ x ∈ Ω, f x ≤ c) (a : ℝ) :
    IsPreconnected (ball (0 : V) R ∩ {x | a < f x}) := by
  let D := closedBall (0 : V) R
  let : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : V) R)
  let : LocallyPathConnectedSpace D := (convex_closedBall (0 : V) R).locallyPathConnectedSpace
  let B : Set D := {x | ‖(x : V)‖ = R}
  have hfc : Continuous (fun x : D => f x) := hf.domRestrict
  have hcompact : IsCompact {x : D | a ≤ f x} :=
    (isClosed_le continuous_const hfc).isCompact
  have hcap : IsPreconnected (B ∩ {x : D | a < f x}) := by
    apply _root_.Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    have heq : Subtype.val '' (B ∩ {x : D | a < f x}) =
        sphere (0 : V) R ∩ {x | a < x 0} := by
      ext x
      constructor
      · rintro ⟨y, ⟨hyR, hya⟩, rfl⟩
        have hy : (y : V) ∈ sphere (0 : V) R := mem_sphere_zero_iff_norm.mpr hyR
        exact ⟨hy, by simpa only [mem_ofPred_eq, hboundary y hy] using hya⟩
      · rintro ⟨hxR, hxa⟩
        exact ⟨⟨x, sphere_subset_closedBall hxR⟩,
          ⟨mem_sphere_zero_iff_norm.mp hxR, by
            simpa only [mem_ofPred_eq, hboundary x hxR] using hxa⟩, rfl⟩
    rw [heq]
    exact isPreconnected_sphere_inter_coordinate_gt hR.le a
  have hc := hfc.isPreconnected_gt_of_maximum_principle hcompact hmax hcap
  have himage : Subtype.val '' {x : D | a < f x} =
      closedBall (0 : V) R ∩ {x | a < f x} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hxD, hxa⟩
      exact ⟨⟨x, hxD⟩, hxa, rfl⟩
  exact hf.isPreconnected_ball_gt_of_closedBall hR
    (himage ▸ hc.image Subtype.val continuous_subtype_val.continuousOn)

theorem isPreconnected_ball_sublevel_of_minimum_principle
    {R : ℝ} (hR : 0 < R) {f : V → ℝ}
    (hf : ContinuousOn f (closedBall (0 : V) R))
    (hboundary : ∀ x ∈ sphere (0 : V) R, f x = x 0)
    (hmin : ∀ Ω : Set (closedBall (0 : V) R), IsOpen Ω → IsCompact (closure Ω) →
      Ω ⊆ {x | ‖(x : V)‖ = R}ᶜ → ∀ c : ℝ,
        (∀ x ∈ frontier Ω, c ≤ f x) → ∀ x ∈ Ω, c ≤ f x) (a : ℝ) :
    IsPreconnected (ball (0 : V) R ∩ {x | f x < a}) := by
  let D := closedBall (0 : V) R
  let : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : V) R)
  let : LocallyPathConnectedSpace D := (convex_closedBall (0 : V) R).locallyPathConnectedSpace
  let B : Set D := {x | ‖(x : V)‖ = R}
  have hfc : Continuous (fun x : D => f x) := hf.domRestrict
  have hcompact : IsCompact {x : D | f x ≤ a} :=
    (isClosed_le hfc continuous_const).isCompact
  have hcap : IsPreconnected (B ∩ {x : D | f x < a}) := by
    apply _root_.Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    have heq : Subtype.val '' (B ∩ {x : D | f x < a}) =
        sphere (0 : V) R ∩ {x | x 0 < a} := by
      ext x
      constructor
      · rintro ⟨y, ⟨hyR, hya⟩, rfl⟩
        have hy : (y : V) ∈ sphere (0 : V) R := mem_sphere_zero_iff_norm.mpr hyR
        exact ⟨hy, by simpa only [mem_ofPred_eq, hboundary y hy] using hya⟩
      · rintro ⟨hxR, hxa⟩
        exact ⟨⟨x, sphere_subset_closedBall hxR⟩,
          ⟨mem_sphere_zero_iff_norm.mp hxR, by
            simpa only [mem_ofPred_eq, hboundary x hxR] using hxa⟩, rfl⟩
    rw [heq]
    exact isPreconnected_sphere_inter_coordinate_lt hR.le a
  have hc := hfc.isPreconnected_lt_of_minimum_principle hcompact hmin hcap
  have himage : Subtype.val '' {x : D | f x < a} =
      closedBall (0 : V) R ∩ {x | f x < a} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hxD, hxa⟩
      exact ⟨⟨x, hxD⟩, hxa, rfl⟩
  exact hf.isPreconnected_ball_lt_of_closedBall hR
    (himage ▸ hc.image Subtype.val continuous_subtype_val.continuousOn)

end DifferentialGeometry.Topology

end

end
end
-- ====== end DifferentialGeometry/Topology/LevelSet/Disk/StrictLevels.lean ======
