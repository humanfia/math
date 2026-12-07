-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/ThreeManifold/SelfAttachment/Sphere/Antipodal.lean, DifferentialGeometry/Topology/ThreeManifold/SelfAttachment/AngularTransport.lean, DifferentialGeometry/Topology/ThreeManifold/SelfAttachment/Sphere/PositiveModel.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.ThreeManifold.SelfAttachment.Sphere.Oriented
import Submission.DG.Topology.ThreeManifold.SelfAttachment.Transport
import Submission.DG.Geometry.Metric.Sphere.Isometry.OrthogonalAction
import Submission.DG.Topology.ThreeManifold.ConnectedSum.StereographicBallChartOrientation
import Submission.DG.Topology.Manifold.ClosedOrientedPullback

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/SelfAttachment/Sphere/Antipodal.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev S2 := Metric.sphere (0 : E3) 1
private abbrev S3 := Metric.sphere (0 : E4) 1
private abbrev IC := (𝓡 2).prod 𝓘(ℝ, ℝ)
private local instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
private local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

abbrev antipodalAttachment : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 :=
  sphereAntipodalDiffeomorph (E := E3) (n := 2)

theorem sphereSelfAttachmentMonodromy_antipodal :
    sphereSelfAttachmentMonodromy antipodalAttachment = Diffeomorph.refl (𝓡 2) S2 ∞ := by
  apply Diffeomorph.ext
  intro z
  exact neg_neg z

theorem sphereMappingTorusIsotopyRefl_target :
    sphereMappingTorusIsotopyRefl.target = sphereSelfAttachmentMonodromy antipodalAttachment :=
  sphereSelfAttachmentMonodromy_antipodal.symm

variable (P : S3) (a : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2)
  (D : ℝ ≃ₘ[ℝ] ℝ) (hI : D '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1)
  (h0 : D 0 = 0) (h1 : D 1 = 1)
  (J : SphereMappingTorusIsotopy) (hJtarget : J.target = sphereSelfAttachmentMonodromy a)

def sphereSelfAttachmentManifold
    (O : let _ := sphereSelfAttachmentStandardCharts P a D hI h0 h1 J hJtarget
      ManifoldOrientation (𝓡 3) (SphereSelfAttachment P a) 3) : ConnectedClosedOrientedManifold 3 := by
  let _ := sphereSelfAttachmentStandardCharts P a D hI h0 h1 J hJtarget
  let H := sphereSelfAttachmentStandardHomeomorph P a D hI h0 h1 J hJtarget
  exact
    { Carrier := SphereSelfAttachment P a
      topology := inferInstance
      charts := sphereSelfAttachmentStandardCharts P a D hI h0 h1 J hJtarget
      smooth := sphereSelfAttachmentStandard_isManifold P a D hI h0 h1 J hJtarget
      hausdorff := inferInstance
      compact := inferInstance
      orientation := O
      connected := H.connectedSpace_iff.mpr inferInstance }

omit a D hI h0 h1 J hJtarget in
theorem exists_antipodalSelfAttachment_oriented_model :
    ∃ (D : ℝ ≃ₘ[ℝ] ℝ) (hI : D '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1)
      (h0 : D 0 = 0) (h1 : D 1 = 1),
      (D : ℝ → ℝ) =ᶠ[𝓝 0] (fun t => t / 15) ∧
      (D : ℝ → ℝ) =ᶠ[𝓝 1] (fun t => (16 / (2 - t) - 1) / 15) ∧
      let _ := sphereSelfAttachmentStandardCharts P antipodalAttachment D hI h0 h1
        sphereMappingTorusIsotopyRefl sphereMappingTorusIsotopyRefl_target
      let hc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (sphereSelfAttachmentCoreMap P antipodalAttachment D hI) :=
        sphereSelfAttachmentStandard_core_isLocalDiffeomorph P antipodalAttachment D hI h0 h1
          sphereMappingTorusIsotopyRefl sphereMappingTorusIsotopyRefl_target contMDiff_fst contMDiff_fst
      ∃ O : ManifoldOrientation (𝓡 3) (SphereSelfAttachment P antipodalAttachment) 3,
        (∀ x, Orientation.map (Fin 3) (hc.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
          (standardThreeSphere.orientation.orientation x.val) =
          O.orientation (sphereSelfAttachmentCoreMap P antipodalAttachment D hI x)) ∧
        ∃ F : ClosedOrientedManifold.OrientedDiffeomorph
          (sphereSelfAttachmentManifold P antipodalAttachment D hI h0 h1 sphereMappingTorusIsotopyRefl
            sphereMappingTorusIsotopyRefl_target O).toClosedOrientedManifold sphereTwoTimesCircleLift.toClosedOrientedManifold,
          ∀ c : OrientedBallChart standardThreeSphere.toClosedOrientedManifold,
            (∀ x ∈ Metric.closedBall (0 : E3) 2,
              c.chart x ∉ (stereographicSmallBallChart P).chart '' Metric.closedBall 0 1 ∪
                (oppositeStereographicSmallBallChart P).chart '' Metric.closedBall 0 1) →
            ∃ c' : OrientedBallChart sphereTwoTimesCircleLift.toClosedOrientedManifold,
              ∀ x ∈ Metric.closedBall (0 : E3) 2,
                ∃ hx : c.chart x ∈ sphereDoublePuncturedInteriorImage P D hI,
                  c'.chart x = F.val (sphereSelfAttachmentCoreMap P antipodalAttachment D hI ⟨c.chart x, hx⟩) := by
  obtain ⟨D, _, hI, hlow, hupp⟩ := exists_stereographic_cylinder_reparametrization
  have h0 : D 0 = 0 := by simpa using hlow.self_of_nhds
  have h1 : D 1 = 1 := by
    have h := hupp.self_of_nhds
    norm_num at h
    exact h
  refine ⟨D, hI, h0, h1, hlow, hupp, ?_⟩
  let _ := sphereSelfAttachmentStandardCharts P antipodalAttachment D hI h0 h1
    sphereMappingTorusIsotopyRefl sphereMappingTorusIsotopyRefl_target
  obtain ⟨_, O, hcore, F, hF, _, hmark⟩ := exists_sphereSelfAttachment_oriented_diffeomorph
    P antipodalAttachment D hI h0 h1 sphereMappingTorusIsotopyRefl sphereMappingTorusIsotopyRefl_target
    contMDiff_fst contMDiff_fst
  exact ⟨O, hcore, ⟨F, hF⟩, hmark⟩

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/SelfAttachment/Sphere/Antipodal.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/SelfAttachment/AngularTransport.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SelfAttachment

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private local instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
  (c d c' d' : BallChart 3 (𝓡 3) M)
  (hcd : Disjoint (c.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2))
  (hcd' : Disjoint (c'.chart '' Metric.closedBall 0 2) (d'.chart '' Metric.closedBall 0 2))
  (B : E3 ≃ₗᵢ[ℝ] E3)
  (hc : ∀ x ∈ Metric.closedBall (0 : E3) 2, c'.chart x = c.chart (B x))
  (hd : ∀ x ∈ Metric.closedBall (0 : E3) 2, d'.chart x = d.chart (B x))

private theorem chart_ball_image_of_isometry
    (e e' : BallChart 3 (𝓡 3) M)
    (he : ∀ x ∈ Metric.closedBall (0 : E3) 2, e'.chart x = e.chart (B x)) :
    e'.chart '' Metric.ball 0 1 = e.chart '' Metric.ball 0 1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx2 : x ∈ Metric.closedBall (0 : E3) 2 :=
      Metric.closedBall_subset_closedBall (by norm_num) (Metric.ball_subset_closedBall hx)
    exact ⟨B x, by simpa only [Metric.mem_ball, dist_zero_right, B.norm_map] using hx, (he x hx2).symm⟩
  · rintro ⟨x, hx, rfl⟩
    have hy : B.symm x ∈ Metric.ball (0 : E3) 1 := by
      simpa only [Metric.mem_ball, dist_zero_right, B.symm.norm_map] using hx
    refine ⟨B.symm x, hy, ?_⟩
    rw [he _ (Metric.closedBall_subset_closedBall (by norm_num) (Metric.ball_subset_closedBall hy)), B.apply_symm_apply]

def angularCoreHomeomorph : c'.DoublePunctured d' ≃ₜ c.DoublePunctured d :=
  Homeomorph.setCongr (by
    rw [chart_ball_image_of_isometry B c c' hc, chart_ball_image_of_isometry B d d' hd])

variable (a : Sphere (n := 3) ≃ₜ Sphere (n := 3))
  (ha : ∀ z : Sphere (n := 3),
    DifferentialGeometry.Geometry.sphereDiffeo (n := 2) B (a z) =
      a (DifferentialGeometry.Geometry.sphereDiffeo (n := 2) B z))

def homeomorphOfAngularTransport : Quotient c' d' hcd' a ≃ₜ Quotient c d hcd a := by
  let b := (DifferentialGeometry.Geometry.sphereDiffeo (n := 2) B).toHomeomorph
  apply adjunctionSpaceHomeomorphOfHomeomorph boundaryInclusion (attachingMap c' d' hcd' a)
    boundaryInclusion (attachingMap c d hcd a)
    ((Homeomorph.refl Bool).prodCongr b) (b.prodCongr (Homeomorph.refl (Icc (0 : ℝ) 1)))
    (angularCoreHomeomorph c d c' d' B hc hd)
  · rintro ⟨q, z⟩
    cases q <;> rfl
  · rintro ⟨q, z⟩
    cases q
    · apply Subtype.ext
      exact hc z (by rw [Metric.mem_closedBall, Metric.mem_sphere.mp z.property]; norm_num)
    · apply Subtype.ext
      change d'.chart (a z).val = d.chart (a (b z)).val
      rw [hd _ (by rw [Metric.mem_closedBall, Metric.mem_sphere.mp (a z).property]; norm_num)]
      exact congrArg d.chart (congrArg Subtype.val (ha z))

theorem homeomorphOfAngularTransport_core (x : c'.DoublePunctured d') :
    homeomorphOfAngularTransport c d c' d' hcd hcd' B hc hd a ha (coreInclusion c' d' hcd' a x) =
      coreInclusion c d hcd a (angularCoreHomeomorph c d c' d' B hc hd x) := rfl

theorem homeomorphOfAngularTransport_band (x : Band (n := 3)) :
    homeomorphOfAngularTransport c d c' d' hcd hcd' B hc hd a ha (bandInclusion c' d' hcd' a x) =
      bandInclusion c d hcd a (DifferentialGeometry.Geometry.sphereDiffeo (n := 2) B x.1, x.2) := rfl


private theorem angularCoreHomeomorph_firstRadial (z : Sphere (n := 3)) (r : ℝ) (hr : r ∈ Icc 1 2) :
    angularCoreHomeomorph c d c' d' B hc hd (c'.firstRadialMap d' hcd' z r hr) =
      c.firstRadialMap d hcd (DifferentialGeometry.Geometry.sphereDiffeo (n := 2) B z) r hr := by
  apply Subtype.ext
  change c'.chart (r • z.val) = c.chart (r • B z.val)
  rw [hc _ (by
    rw [Metric.mem_closedBall, dist_zero_right, BallChart.norm_radial z (by linarith [hr.1])]
    exact hr.2), map_smul]

private def angularCollar (p : CollarDomain) : CollarDomain :=
  (DifferentialGeometry.Geometry.sphereDiffeo (n := 2) B p.1, p.2)

theorem homeomorphOfAngularTransport_lowerCollar (p : CollarDomain) :
    homeomorphOfAngularTransport c d c' d' hcd hcd' B hc hd a ha (lowerCollar c' d' hcd' a p) =
      lowerCollar c d hcd a (angularCollar B p) := by
  by_cases ht : p.2.val ≤ 0
  · rw [lowerCollar_of_nonpos c' d' hcd' a p ht,
      lowerCollar_of_nonpos c d hcd a (angularCollar B p) ht, homeomorphOfAngularTransport_core]
    exact congrArg (coreInclusion c d hcd a)
      (angularCoreHomeomorph_firstRadial c d c' d' hcd hcd' B hc hd p.1 (1 - p.2.val) _)
  · rw [lowerCollar_of_pos c' d' hcd' a p (not_le.mp ht),
      lowerCollar_of_pos c d hcd a (angularCollar B p) (not_le.mp ht), homeomorphOfAngularTransport_band]
    rfl

theorem homeomorphOfAngularTransport_upperCollar (p : CollarDomain) :
    homeomorphOfAngularTransport c d c' d' hcd hcd' B hc hd a ha (upperCollar c' d' hcd' a p) =
      upperCollar c d hcd a (angularCollar B p) := by
  by_cases ht : 0 ≤ p.2.val
  · rw [upperCollar_of_nonneg c' d' hcd' a p ht,
      upperCollar_of_nonneg c d hcd a (angularCollar B p) ht, homeomorphOfAngularTransport_core]
    apply congrArg (coreInclusion c d hcd a)
    apply Subtype.ext
    change d'.chart ((1 + p.2.val) • (a p.1).val) =
      d.chart ((1 + p.2.val) • (a (DifferentialGeometry.Geometry.sphereDiffeo (n := 2) B p.1)).val)
    rw [hd _ (by
      rw [Metric.mem_closedBall, dist_zero_right, BallChart.norm_radial (a p.1) (by linarith)]
      linarith [p.2.property.2]), map_smul]
    exact congrArg (fun z : Sphere (n := 3) => d.chart ((1 + p.2.val) • z.val)) (ha p.1)
  · rw [upperCollar_of_neg c' d' hcd' a p (not_le.mp ht),
      upperCollar_of_neg c d hcd a (angularCollar B p) (not_le.mp ht), homeomorphOfAngularTransport_band]
    rfl

end DifferentialGeometry.Topology.SelfAttachment
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/SelfAttachment/AngularTransport.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/SelfAttachment/Sphere/PositiveModel.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

open DifferentialGeometry.Topology.Manifold

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev S2 := Metric.sphere (0 : E3) 1
private abbrev S3 := Metric.sphere (0 : E4) 1
private local instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
private local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

private theorem chart_closedBall_image_of_common_isometry
    (B : E3 ≃ₗᵢ[ℝ] E3) (c c' : BallChart 3 (𝓡 3) S3)
    (h : ∀ x, c'.chart x = c.chart (B x)) :
    c'.chart '' Metric.closedBall 0 1 = c.chart '' Metric.closedBall 0 1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨B x, by simpa only [Metric.mem_closedBall, dist_zero_right, B.norm_map] using hx, (h x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨B.symm x, by simpa only [Metric.mem_closedBall, dist_zero_right, B.symm.norm_map] using hx, ?_⟩
    rw [h, B.apply_symm_apply]

private theorem sphereIsometry_comm_antipodal (B : E3 ≃ₗᵢ[ℝ] E3) (z : S2) :
    Geometry.sphereDiffeo (n := 2) B (antipodalAttachment z) =
      antipodalAttachment (Geometry.sphereDiffeo (n := 2) B z) := by
  apply Subtype.ext
  exact map_neg B z.val

def positiveSphereAttachmentHomeomorph (P : S3)
    (c d : OrientedBallChart standardThreeSphere.toClosedOrientedManifold)
    (hcd : Disjoint (c.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2))
    (B : E3 ≃ₗᵢ[ℝ] E3)
    (hc : ∀ x, c.chart x = (stereographicSmallBallChart P).chart (B x))
    (hd : ∀ x, d.chart x = (oppositeStereographicSmallBallChart P).chart (B x)) :
    SelfAttachment.Quotient c.toBallChart d.toBallChart hcd antipodalAttachment.toHomeomorph ≃ₜ
      SphereSelfAttachment P antipodalAttachment :=
  SelfAttachment.homeomorphOfAngularTransport (stereographicSmallBallChart P)
    (oppositeStereographicSmallBallChart P) c.toBallChart d.toBallChart
    (stereographicSmallBallChart_disjoint P) hcd B (fun x _ => hc x) (fun x _ => hd x)
    antipodalAttachment.toHomeomorph (sphereIsometry_comm_antipodal B)

theorem exists_positive_sphere_selfAttachment_model (P : S3) :
    ∃ (c d : OrientedBallChart standardThreeSphere.toClosedOrientedManifold)
      (hcd : Disjoint (c.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2)),
      ∃ (D : ℝ ≃ₘ[ℝ] ℝ) (hI : D '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1)
        (h0 : D 0 = 0) (h1 : D 1 = 1),
      ∃ B : E3 ≃ₗᵢ[ℝ] E3,
      ∃ hc : ∀ x, c.chart x = (stereographicSmallBallChart P).chart (B x),
      ∃ hd : ∀ x, d.chart x = (oppositeStereographicSmallBallChart P).chart (B x),
      let _ := sphereSelfAttachmentStandardCharts P antipodalAttachment D hI h0 h1
        sphereMappingTorusIsotopyRefl sphereMappingTorusIsotopyRefl_target
      ∃ O : ManifoldOrientation (𝓡 3) (SphereSelfAttachment P antipodalAttachment) 3,
      let Q := sphereSelfAttachmentManifold P antipodalAttachment D hI h0 h1 sphereMappingTorusIsotopyRefl
        sphereMappingTorusIsotopyRefl_target O
      let H := positiveSphereAttachmentHomeomorph P c d hcd B hc hd
      ∃ F : ClosedOrientedManifold.OrientedDiffeomorph (Q.pullback H).toClosedOrientedManifold
        sphereTwoTimesCircleLift.toClosedOrientedManifold,
        ∀ e : OrientedBallChart standardThreeSphere.toClosedOrientedManifold,
          (∀ x ∈ Metric.closedBall (0 : E3) 2,
            e.chart x ∉ c.chart '' Metric.closedBall 0 1 ∪ d.chart '' Metric.closedBall 0 1) →
          ∃ e' : OrientedBallChart sphereTwoTimesCircleLift.toClosedOrientedManifold,
            ∀ x ∈ Metric.closedBall (0 : E3) 2,
              ∃ hx : e.chart x ∈ (c.chart '' Metric.ball 0 1 ∪ d.chart '' Metric.ball 0 1)ᶜ,
                e'.chart x = F.val (SelfAttachment.coreInclusion c.toBallChart d.toBallChart hcd
                  antipodalAttachment.toHomeomorph ⟨e.chart x, hx⟩) := by
  obtain ⟨B, _, c, d, hc, hd, _, hcd⟩ := exists_oriented_stereographic_small_ballCharts P
  obtain ⟨D, hI, h0, h1, _, _, O, _, F₀, hmark⟩ := exists_antipodalSelfAttachment_oriented_model P
  refine ⟨c, d, hcd, D, hI, h0, h1, B, hc, hd, O, ?_⟩
  let Q := sphereSelfAttachmentManifold P antipodalAttachment D hI h0 h1 sphereMappingTorusIsotopyRefl
    sphereMappingTorusIsotopyRefl_target O
  let H := positiveSphereAttachmentHomeomorph P c d hcd B hc hd
  let F := (Q.pullbackOrientedDiffeomorph H).trans F₀
  refine ⟨F, ?_⟩
  intro e he
  have heRaw : ∀ x ∈ Metric.closedBall (0 : E3) 2,
      e.chart x ∉ (stereographicSmallBallChart P).chart '' Metric.closedBall 0 1 ∪
        (oppositeStereographicSmallBallChart P).chart '' Metric.closedBall 0 1 := by
    intro x hx
    rw [← chart_closedBall_image_of_common_isometry B (stereographicSmallBallChart P) c.toBallChart hc,
      ← chart_closedBall_image_of_common_isometry B (oppositeStereographicSmallBallChart P) d.toBallChart hd]
    exact he x hx
  obtain ⟨e', he'⟩ := hmark e heRaw
  refine ⟨e', ?_⟩
  intro x hx
  obtain ⟨hcore, hval⟩ := he' x hx
  have hxK : e.chart x ∈ (c.chart '' Metric.ball 0 1 ∪ d.chart '' Metric.ball 0 1)ᶜ := by
    rintro (h | h)
    · exact he x hx (Or.inl (Set.image_mono Metric.ball_subset_closedBall h))
    · exact he x hx (Or.inr (Set.image_mono Metric.ball_subset_closedBall h))
  refine ⟨hxK, hval.trans ?_⟩
  change F₀.val (sphereSelfAttachmentCoreMap P antipodalAttachment D hI ⟨e.chart x, hcore⟩) =
    F₀.val (H (SelfAttachment.coreInclusion c.toBallChart d.toBallChart hcd
      antipodalAttachment.toHomeomorph ⟨e.chart x, hxK⟩))
  apply congrArg F₀.val
  obtain ⟨hraw, hmap⟩ := sphereSelfAttachmentCoreMap_eq P antipodalAttachment D hI ⟨e.chart x, hcore⟩
  rw [hmap]
  rfl

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/SelfAttachment/Sphere/PositiveModel.lean ======
