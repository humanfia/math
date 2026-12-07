-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Diffeomorph/IntervalGerm.lean, DifferentialGeometry/Topology/ThreeManifold/PuncturedCappingReparametrization.lean, DifferentialGeometry/Topology/ThreeManifold/PuncturedUncapping.lean, DifferentialGeometry/Topology/ThreeManifold/UncappingReparametrization.lean, DifferentialGeometry/Topology/ThreeManifold/UncappingProjection.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Submission.DG.Topology.Diffeomorph.Translation
import Submission.DG.Analysis.Calculus.Derivative.Coordinates.JacobianSign
import Mathlib.Topology.Homeomorph.Quotient
import Submission.DG.Topology.ThreeManifold.PuncturedCapping
import Submission.DG.Topology.ThreeManifold.CappedCoreCylinderGluing

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Diffeomorph/IntervalGerm.lean ======
section


noncomputable section

open Set
open scoped Manifold ContDiff

namespace Diffeomorph

private def translateReal (c : ℝ) : ℝ ≃ₘ[ℝ] ℝ where
  toFun x := x + c
  invFun x := x - c
  left_inv x := add_sub_cancel_right x c
  right_inv x := sub_add_cancel x c
  contMDiff_toFun := contMDiff_id.add contMDiff_const
  contMDiff_invFun := contMDiff_id.sub contMDiff_const

theorem exists_interval_diffeomorph_eq_translation_near_endpoints
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    ∃ F : ℝ ≃ₘ[ℝ] ℝ,
      F a = c ∧ F b = d ∧ (∀ r, 0 < deriv F r) ∧
      F '' Icc a b = Icc c d ∧
      ∃ ε₀ ε₁ : ℝ, 0 < ε₀ ∧ 0 < ε₁ ∧
        (∀ r, |r - a| ≤ ε₀ → F r = r - a + c) ∧
        ∀ r, b - ε₁ ≤ r → F r = r - b + d := by
  let x := a - b + d
  let u := (max x c + d) / 2
  have hxd : x < d := by dsimp [x]; linarith
  have hu : max x c < u ∧ u < d := by dsimp [u]; constructor <;> linarith [max_lt hxd hcd]
  have hxu : x < u := (le_max_left x c).trans_lt hu.1
  have hcu : c < u := (le_max_right x c).trans_lt hu.1
  let δ := (u - max x c) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith [hu.1]
  have hxδ : x + δ < u := by dsimp [δ]; linarith [le_max_left x c, hu.1]
  have hcδ : c + δ < u := by dsimp [δ]; linarith [le_max_right x c, hu.1]
  obtain ⟨H, _, _, _, hmove, _, K, hK, hKu, hfix⟩ :=
    exists_isotopy_translation_in_open (isCompact_closedBall x δ) isOpen_Iio (c - x) (by
      intro t ht y hy
      have hy' : |y - x| ≤ δ := by simpa only [Metric.mem_closedBall, Real.dist_eq] using hy
      change y + t * (c - x) < u
      have hyu : y < u := by linarith [(abs_le.mp hy').2]
      have hycu : y + (c - x) < u := by linarith [(abs_le.mp hy').2]
      have hm := (convex_Iio u) hyu hycu (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      change (1 - t) * y + t * (y + (c - x)) < u at hm
      nlinarith)
  let F := (translateReal (d - b)).trans (H 1)
  have hF (r : ℝ) : F r = H 1 (r - b + d) := by change H 1 (r + (d - b)) = _; congr 1; ring
  have ha : F a = c := by
    rw [hF]
    exact (hmove 1 ⟨zero_le_one, le_rfl⟩ x (Metric.mem_closedBall_self hδ.le)).trans (by simp)
  have heq (r : ℝ) (hr : b - (d - u) ≤ r) : F r = r - b + d := by
    rw [hF]
    exact (hfix 1).1 (fun hk => (not_lt_of_ge (by linarith : u ≤ r - b + d)) (hKu hk))
  have hb : F b = d := (heq b (by linarith [hu.2])).trans (by ring)
  have hp (r : ℝ) : 0 < deriv F r := by
    have hpos := (H 1).det_fderiv_pos_of_eqOn_compl_isCompact hK (hfix 1).1 (r - b + d)
    have hder : deriv F r = deriv (H 1) (r - b + d) := by
      have h := ((H 1).contDiff.differentiable (by simp) (r - b + d)).hasDerivAt.comp r
        (((hasDerivAt_id r).sub_const b).add_const d)
      have he : (F : ℝ → ℝ) = (fun y => H 1 (y - b + d)) := funext hF
      rw [he]
      simpa only [one_mul, mul_one, Function.comp_def, id_eq] using h.deriv
    rw [hder]
    simpa only [LinearMap.det_ring, ContinuousLinearMap.coe_coe, fderiv_eq_smul_deriv, one_smul] using hpos
  refine ⟨F, ha, hb, hp, ?_, δ, d - u, hδ, sub_pos.mpr hu.2, ?_, heq⟩
  · rw [F.continuous.image_Icc_of_strictMono (strictMono_of_deriv_pos hp), ha, hb]
  · intro r hr
    rw [hF]
    have hmem : r - b + d ∈ Metric.closedBall x δ := by
      rw [Metric.mem_closedBall, Real.dist_eq]
      have he : r - b + d - x = r - a := by dsimp [x]; ring
      rwa [he]
    have h := hmove 1 ⟨zero_le_one, le_rfl⟩ (r - b + d) hmem
    exact h.trans (by change r - b + d + 1 * (c - (a - b + d)) = r - a + c; ring)

end Diffeomorph
end
end
-- ====== end DifferentialGeometry/Topology/Diffeomorph/IntervalGerm.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/PuncturedCappingReparametrization.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Metric Function

namespace DifferentialGeometry.Topology.SphericalCapping

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Sphere" => Metric.sphere (0 : E3) 1
local notation "Annulus" => Sphere × Icc (1 / 4 : ℝ) 1

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)
  (B : T.Boundary → ClosedCell 3 ≃ₜ ClosedCell 3)
  (hsmall : ∀ b (x : ClosedCell 3), ‖x.val‖ ≤ 1 / 4 → B b x = x)
  (hboundary : ∀ b (z : Sphere), B b (sphereToClosedCell z) = sphereToClosedCell z)

private def capAnnuliReparametrization : (Σ _b : T.Boundary, Annulus) ≃ₜ
    (Σ _b : T.Boundary, Annulus) where
  toFun q := ⟨q.1, C.capAnnulusHomeomorph q.1 (B q.1) (hsmall q.1) q.2⟩
  invFun q := ⟨q.1, (C.capAnnulusHomeomorph q.1 (B q.1) (hsmall q.1)).symm q.2⟩
  left_inv q := by
    cases q with
    | mk b q =>
      exact congrArg (Sigma.mk b) ((C.capAnnulusHomeomorph b (B b) (hsmall b)).symm_apply_apply q)
  right_inv q := by
    cases q with
    | mk b q =>
      exact congrArg (Sigma.mk b) ((C.capAnnulusHomeomorph b (B b) (hsmall b)).apply_symm_apply q)
  continuous_toFun := continuous_sigma fun b =>
    continuous_sigmaMk.comp (C.capAnnulusHomeomorph b (B b) (hsmall b)).continuous
  continuous_invFun := continuous_sigma fun b =>
    continuous_sigmaMk.comp (C.capAnnulusHomeomorph b (B b) (hsmall b)).symm.continuous

include hboundary in
private theorem capAnnuliReparametrization_boundary (q : Σ _b : T.Boundary, Sphere) :
    C.capAnnuliReparametrization B hsmall (capAnnuliBoundaryInclusion q) =
      capAnnuliBoundaryInclusion q := by
  cases q with
  | mk b z =>
    change (⟨b, C.capAnnulusHomeomorph b (B b) (hsmall b) (z, ⟨1, by norm_num⟩)⟩ :
      Σ _b : T.Boundary, Annulus) = ⟨b, z, ⟨1, by norm_num⟩⟩
    rw [C.capAnnulusHomeomorph_outer b (B b) (hsmall b) (hboundary b) z]

include hboundary in
private theorem capAnnuliReparametrization_rel
    (x y : (Σ _b : T.Boundary, Annulus) ⊕ range C.coreInclusion) :
    adjunctionRel (capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap x y ↔
      adjunctionRel (capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap
        (((C.capAnnuliReparametrization B hsmall).sumCongr (Homeomorph.refl _)) x)
        (((C.capAnnuliReparametrization B hsmall).sumCongr (Homeomorph.refl _)) y) := by
  let e := (C.capAnnuliReparametrization B hsmall).sumCongr
    (Homeomorph.refl (range C.coreInclusion))
  have hc (a : Σ _b : T.Boundary, Sphere) :
      e (Sum.inl (capAnnuliBoundaryInclusion a)) = Sum.inl (capAnnuliBoundaryInclusion a) :=
    congrArg Sum.inl (C.capAnnuliReparametrization_boundary B hsmall hboundary a)
  have hl (a : Σ _b : T.Boundary, Sphere) :
      e (Sum.inr (C.capAnnuliAttachingMap a)) = Sum.inr (C.capAnnuliAttachingMap a) := rfl
  constructor
  · rintro ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨a, Or.inl ⟨hc a, hl a⟩⟩
    · exact ⟨a, Or.inr ⟨hc a, hl a⟩⟩
  · rintro ⟨a, h | h⟩
    · exact ⟨a, Or.inl ⟨e.injective (h.1.trans (hc a).symm),
        e.injective (h.2.trans (hl a).symm)⟩⟩
    · exact ⟨a, Or.inr ⟨e.injective (h.1.trans (hc a).symm),
        e.injective (h.2.trans (hl a).symm)⟩⟩

def puncturedCappingReparametrization : C.PuncturedCapping ≃ₜ C.PuncturedCapping :=
  Homeomorph.Quot.congr
    ((C.capAnnuliReparametrization B hsmall).sumCongr (Homeomorph.refl _))
    (C.capAnnuliReparametrization_rel B hsmall hboundary)

@[simp] theorem puncturedCappingReparametrization_core (x : range C.coreInclusion) :
    C.puncturedCappingReparametrization B hsmall hboundary
      (adjunctionLower (i := capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap x) =
      adjunctionLower (i := capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap x := rfl

@[simp] theorem puncturedCappingReparametrization_annulus (b : T.Boundary) (q : Annulus) :
    C.puncturedCappingReparametrization B hsmall hboundary
      (adjunctionCell (capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap ⟨b, q⟩) =
      adjunctionCell (capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap
        ⟨b, C.capAnnulusHomeomorph b (B b) (hsmall b) q⟩ := rfl

@[simp] theorem puncturedCappingReparametrization_symm_core (x : range C.coreInclusion) :
    (C.puncturedCappingReparametrization B hsmall hboundary).symm
      (adjunctionLower (i := capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap x) =
      adjunctionLower (i := capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap x := rfl

@[simp] theorem puncturedCappingReparametrization_symm_annulus (b : T.Boundary) (q : Annulus) :
    (C.puncturedCappingReparametrization B hsmall hboundary).symm
      (adjunctionCell (capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap ⟨b, q⟩) =
      adjunctionCell (capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap
        ⟨b, (C.capAnnulusHomeomorph b (B b) (hsmall b)).symm q⟩ := rfl

theorem puncturedCappingReparametrization_inner (b : T.Boundary) (z : Sphere) :
    C.puncturedCappingReparametrization B hsmall hboundary
      (adjunctionCell (capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap
        ⟨b, z, ⟨1 / 4, by norm_num⟩⟩) =
      adjunctionCell (capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap
        ⟨b, z, ⟨1 / 4, by norm_num⟩⟩ := by
  rw [C.puncturedCappingReparametrization_annulus,
    C.capAnnulusHomeomorph_inner b (B b) (hsmall b) z]

theorem puncturedCappingReparametrization_outer (b : T.Boundary) (z : Sphere) :
    C.puncturedCappingReparametrization B hsmall hboundary
      (adjunctionCell (capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap
        ⟨b, z, ⟨1, by norm_num⟩⟩) =
      adjunctionLower (i := capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap
        (C.capAnnuliAttachingMap ⟨b, z⟩) := by
  rw [C.puncturedCappingReparametrization_annulus,
    C.capAnnulusHomeomorph_outer b (B b) (hsmall b) (hboundary b) z]
  exact adjunction_coherence (capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap ⟨b, z⟩

def puncturedCappingComplementReparametrization :
    ((⋃ b, (C.capBallChart b).chart '' Metric.ball (0 : E3) 1)ᶜ : Set N.Carrier) ≃ₜ
      ((⋃ b, (C.capBallChart b).chart '' Metric.ball (0 : E3) 1)ᶜ : Set N.Carrier) :=
  C.puncturedCappingHomeomorph.symm.trans
    ((C.puncturedCappingReparametrization B hsmall hboundary).trans C.puncturedCappingHomeomorph)

theorem puncturedCappingComplementReparametrization_homeomorph (x : C.PuncturedCapping) :
    C.puncturedCappingComplementReparametrization B hsmall hboundary
      (C.puncturedCappingHomeomorph x) =
      C.puncturedCappingHomeomorph (C.puncturedCappingReparametrization B hsmall hboundary x) := by
  simp only [puncturedCappingComplementReparametrization, Homeomorph.trans_apply,
    Homeomorph.symm_apply_apply]

theorem puncturedCappingComplementReparametrization_core (x : range C.coreInclusion) :
    C.puncturedCappingComplementReparametrization B hsmall hboundary
      (C.puncturedCappingHomeomorph (adjunctionLower
        (i := capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap x)) =
      C.puncturedCappingHomeomorph (adjunctionLower
        (i := capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap x) := by
  rw [C.puncturedCappingComplementReparametrization_homeomorph,
    C.puncturedCappingReparametrization_core]

theorem puncturedCappingComplementReparametrization_annulus (b : T.Boundary) (q : Annulus) :
    (C.puncturedCappingComplementReparametrization B hsmall hboundary
      (C.puncturedCappingHomeomorph (adjunctionCell (capAnnuliBoundaryInclusion (T := T))
        C.capAnnuliAttachingMap ⟨b, q⟩))).val =
      C.capAnnulusMap b (C.capAnnulusHomeomorph b (B b) (hsmall b) q) := by
  rw [C.puncturedCappingComplementReparametrization_homeomorph,
    C.puncturedCappingReparametrization_annulus, C.puncturedCappingHomeomorph_annulus]

theorem puncturedCappingComplementReparametrization_eq_self_of_mem_core
    (x : ((⋃ b, (C.capBallChart b).chart '' Metric.ball (0 : E3) 1)ᶜ : Set N.Carrier))
    (hx : x.val ∈ range C.coreInclusion) :
    C.puncturedCappingComplementReparametrization B hsmall hboundary x = x := by
  have heq : C.puncturedCappingHomeomorph (adjunctionLower
      (i := capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap ⟨x.val, hx⟩) = x :=
    Subtype.ext rfl
  rw [← heq, C.puncturedCappingComplementReparametrization_core]

theorem puncturedCappingComplementReparametrization_apply_of_eq_capAnnulusMap
    (b : T.Boundary) (q : Annulus)
    (x : ((⋃ b, (C.capBallChart b).chart '' Metric.ball (0 : E3) 1)ᶜ : Set N.Carrier))
    (hx : x.val = C.capAnnulusMap b q) :
    (C.puncturedCappingComplementReparametrization B hsmall hboundary x).val =
      C.cap b (B b ⟨q.2.val • q.1.val, by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [q.2.property.1]),
          norm_eq_of_mem_sphere, mul_one]
        exact q.2.property.2⟩) := by
  have heq : C.puncturedCappingHomeomorph (adjunctionCell
      (capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap ⟨b, q⟩) = x :=
    Subtype.ext hx.symm
  rw [← heq, C.puncturedCappingComplementReparametrization_annulus]
  exact C.capAnnulusHomeomorph_apply b (B b) (hsmall b) q

theorem puncturedCappingComplementReparametrization_inner (b : T.Boundary) (z : Sphere) :
    C.puncturedCappingComplementReparametrization B hsmall hboundary
      (C.puncturedCappingHomeomorph (adjunctionCell (capAnnuliBoundaryInclusion (T := T))
        C.capAnnuliAttachingMap ⟨b, z, ⟨1 / 4, by norm_num⟩⟩)) =
      C.puncturedCappingHomeomorph (adjunctionCell (capAnnuliBoundaryInclusion (T := T))
        C.capAnnuliAttachingMap ⟨b, z, ⟨1 / 4, by norm_num⟩⟩) := by
  rw [C.puncturedCappingComplementReparametrization_homeomorph,
    C.puncturedCappingReparametrization_inner]

end DifferentialGeometry.Topology.SphericalCapping
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/PuncturedCappingReparametrization.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/PuncturedUncapping.lean ======
section


noncomputable section

open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCapping

universe u
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1
local notation "Annulus" => S2 × Icc (1 / 4 : ℝ) 1
local notation "CI" => ModelWithCorners.prod (𝓡 2) (𝓡∂ 1)
local notation "Cylinder" => S2 × unitInterval

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)

private def annulusParameter (ρ : ℝ ≃ₘ[ℝ] ℝ)
    (hρ : MapsTo ρ (Icc (1 / 4 : ℝ) 1) (Icc (0 : ℝ) 1)) (side : Bool)
    (r : Icc (1 / 4 : ℝ) 1) : unitInterval :=
  ⟨(1 + (if side then ρ r.val else -ρ r.val)) / 2, by
    have h := hρ r.property
    cases side <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> constructor <;> linarith [h.1,h.2]⟩

private def uncappingAnnulusMap
    (Ψ : T.Index → Cylinder ≃ₘ⟮CI, CI⟯ Cylinder)
    (ρ : ℝ ≃ₘ[ℝ] ℝ) (hρ : MapsTo ρ (Icc (1 / 4 : ℝ) 1) (Icc (0 : ℝ) 1)) :
    C((Σ _b : T.Boundary, Annulus), M.Carrier) where
  toFun q := T.cylinderMap q.1.1 (Ψ q.1.1 (q.2.1, annulusParameter ρ hρ q.1.2 q.2.2))
  continuous_toFun := continuous_sigma fun b => (T.cylinderMap b.1).continuous.comp
    ((Ψ b.1).continuous.comp (continuous_fst.prodMk (by
      apply Continuous.subtype_mk
      change Continuous (fun q : Annulus => (1 + (if b.2 then ρ q.2.val else -ρ q.2.val)) / 2)
      cases b.2 <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop)))

private theorem cylinderMap_end (a : T.Index) (side : Bool) (z : S2) :
    T.cylinderMap a (z, if side then 1 else 0) = T.boundarySphere (a, side) z := by
  change T.tube a (z, _) = T.tube a (z, _)
  apply congrArg (T.tube a)
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    cases side <;> norm_num [SphericalTubeSystem.boundaryLevel]

private theorem uncappingAnnulusMap_outer
    (Ψ : T.Index → Cylinder ≃ₘ⟮CI, CI⟯ Cylinder)
    (hΨ : ∀ a side z, Ψ a (z, if side then 1 else 0) = (C.attaching (a, side) z, if side then 1 else 0))
    (ρ : ℝ ≃ₘ[ℝ] ℝ) (hρ : MapsTo ρ (Icc (1 / 4 : ℝ) 1) (Icc (0 : ℝ) 1))
    (hone : ρ 1 = 1) (b : T.Boundary) (z : S2) :
    uncappingAnnulusMap (T := T) Ψ ρ hρ ⟨b, z, ⟨1, by norm_num⟩⟩ =
      T.boundarySphere b (C.attaching b z) := by
  have ht : annulusParameter ρ hρ b.2 ⟨1, by norm_num⟩ = if b.2 then 1 else 0 := by
    apply Subtype.ext
    cases b.2 <;> simp [annulusParameter, hone]
  change T.cylinderMap b.1 (Ψ b.1 (z, annulusParameter ρ hρ b.2 _)) = _
  rw [ht, hΨ, cylinderMap_end]

private def puncturedUncappingMap
    (Ψ : T.Index → Cylinder ≃ₘ⟮CI, CI⟯ Cylinder)
    (hΨ : ∀ a side z, Ψ a (z, if side then 1 else 0) = (C.attaching (a, side) z, if side then 1 else 0))
    (ρ : ℝ ≃ₘ[ℝ] ℝ) (hρ : MapsTo ρ (Icc (1 / 4 : ℝ) 1) (Icc (0 : ℝ) 1))
    (hone : ρ 1 = 1) : C(C.PuncturedCapping, M.Carrier) := by
  let f : (Σ _b : T.Boundary, Annulus) ⊕ range C.coreInclusion → M.Carrier :=
    Sum.elim (uncappingAnnulusMap Ψ ρ hρ) (fun x => (C.coreImageHomeomorph.symm x).val)
  have hf : ∀ x y, adjunctionRel (capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap x y → f x = f y := by
    rintro x y ⟨q, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · change uncappingAnnulusMap Ψ ρ hρ ⟨q.1, q.2, ⟨1, by norm_num⟩⟩ = _
      rw [uncappingAnnulusMap_outer C Ψ hΨ ρ hρ hone]
      change _ = (C.coreImageHomeomorph.symm (C.coreImageHomeomorph
        (T.coreBoundarySphere q.1 (C.attaching q.1 q.2)))).val
      rw [C.coreImageHomeomorph.symm_apply_apply]
      rfl
    · change _ = uncappingAnnulusMap Ψ ρ hρ ⟨q.1, q.2, ⟨1, by norm_num⟩⟩
      rw [uncappingAnnulusMap_outer C Ψ hΨ ρ hρ hone]
      change (C.coreImageHomeomorph.symm (C.coreImageHomeomorph
        (T.coreBoundarySphere q.1 (C.attaching q.1 q.2)))).val = _
      rw [C.coreImageHomeomorph.symm_apply_apply]
      rfl
  exact ⟨Quot.lift f hf, continuous_adjunction_lift _ _ hf
    ((uncappingAnnulusMap Ψ ρ hρ).continuous.sumElim
      (continuous_subtype_val.comp C.coreImageHomeomorph.symm.continuous))⟩

private theorem puncturedUncappingMap_core
    (Ψ : T.Index → Cylinder ≃ₘ⟮CI, CI⟯ Cylinder)
    (hΨ : ∀ a side z, Ψ a (z, if side then 1 else 0) = (C.attaching (a, side) z, if side then 1 else 0))
    (ρ : ℝ ≃ₘ[ℝ] ℝ) (hρ : MapsTo ρ (Icc (1 / 4 : ℝ) 1) (Icc (0 : ℝ) 1))
    (hone : ρ 1 = 1) (x : T.core) :
    C.puncturedUncappingMap Ψ hΨ ρ hρ hone
      (adjunctionLower (i := capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap
        (C.coreImageHomeomorph x)) = x.val := by
  change (C.coreImageHomeomorph.symm (C.coreImageHomeomorph x)).val = x.val
  rw [C.coreImageHomeomorph.symm_apply_apply]

private theorem puncturedUncappingMap_inner
    (Ψ : T.Index → Cylinder ≃ₘ⟮CI, CI⟯ Cylinder)
    (hΨ : ∀ a side z, Ψ a (z, if side then 1 else 0) = (C.attaching (a, side) z, if side then 1 else 0))
    (ρ : ℝ ≃ₘ[ℝ] ℝ) (hρ : MapsTo ρ (Icc (1 / 4 : ℝ) 1) (Icc (0 : ℝ) 1))
    (hone : ρ 1 = 1) (hzero : ρ (1 / 4) = 0) (a : T.Index) (z : S2) :
    C.puncturedUncappingMap Ψ hΨ ρ hρ hone
      (adjunctionCell (capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap
        ⟨(a, false), z, ⟨1 / 4, by norm_num⟩⟩) =
    C.puncturedUncappingMap Ψ hΨ ρ hρ hone
      (adjunctionCell (capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap
        ⟨(a, true), z, ⟨1 / 4, by norm_num⟩⟩) := by
  change T.cylinderMap a (Ψ a (z, annulusParameter ρ hρ false _)) =
    T.cylinderMap a (Ψ a (z, annulusParameter ρ hρ true _))
  apply congrArg (fun t : unitInterval => T.cylinderMap a (Ψ a (z,t)))
  apply Subtype.ext
  change (1 + -ρ (1 / 4)) / 2 = (1 + ρ (1 / 4)) / 2
  rw [hzero]
  norm_num

private theorem puncturedUncappingMap_core_annulus
    (Ψ : T.Index → Cylinder ≃ₘ⟮CI, CI⟯ Cylinder)
    (hΨ : ∀ a side z, Ψ a (z, if side then 1 else 0) = (C.attaching (a, side) z, if side then 1 else 0))
    (htime : ∀ a p, (Ψ a p).2 = p.2)
    (ρ : ℝ ≃ₘ[ℝ] ℝ) (hρ : MapsTo ρ (Icc (1 / 4 : ℝ) 1) (Icc (0 : ℝ) 1))
    (hone : ρ 1 = 1) (x : T.core) (q : Σ _b : T.Boundary, Annulus)
    (heq : (C.puncturedUncappingMap Ψ hΨ ρ hρ hone)
      (adjunctionLower (i := capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap
        (C.coreImageHomeomorph x)) =
      (C.puncturedUncappingMap Ψ hΨ ρ hρ hone)
        (adjunctionCell (capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap q)) :
    adjunctionLower (i := capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap
      (C.coreImageHomeomorph x) =
      adjunctionCell (capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap q := by
  rw [C.puncturedUncappingMap_core] at heq
  change x.val = T.cylinderMap q.1.1 (Ψ q.1.1 (q.2.1, annulusParameter ρ hρ q.1.2 q.2.2)) at heq
  let p := Ψ q.1.1 (q.2.1, annulusParameter ρ hρ q.1.2 q.2.2)
  let t : Icc (-2 : ℝ) 2 := ⟨2 * p.2.val - 1, by constructor <;> linarith [p.2.property.1,p.2.property.2]⟩
  have hcore : T.tube q.1.1 (p.1,t) ∈ T.core := heq ▸ x.property
  have hband : -1 ≤ t.val ∧ t.val ≤ 1 := by dsimp [t]; constructor <;> linarith [p.2.property.1,p.2.property.2]
  have hend := T.eq_boundaryLevel_of_mem_band_of_mem_core hband hcore
  have hparam : p.2 = annulusParameter ρ hρ q.1.2 q.2.2 := htime _ _
  have hr : q.2.2.val = 1 := by
    apply ρ.injective
    change ρ q.2.2.val = ρ 1
    rw [hone]
    have hbound := hρ q.2.2.property
    have htval : t.val = if q.1.2 then ρ q.2.2.val else -ρ q.2.2.val := by
      change 2 * p.2.val - 1 = _
      rw [hparam]
      change 2 * ((1 + (if q.1.2 then ρ q.2.2.val else -ρ q.2.2.val))/2) - 1 = _
      ring
    change t.val = -1 ∨ t.val = 1 at hend
    rw [htval] at hend
    rcases hend with h | h <;>
      cases hs : q.1.2 <;> simp only [hs, Bool.false_eq_true, ite_false, ite_true] at h <;> linarith [hbound.1,hbound.2]
  have htone : q.2.2 = (⟨1,by norm_num⟩ : Icc (1 / 4 : ℝ) 1) := Subtype.ext hr
  have hq : q = ⟨q.1,q.2.1,⟨1,by norm_num⟩⟩ :=
    congrArg (fun r : Icc (1 / 4 : ℝ) 1 => (⟨q.1,q.2.1,r⟩ : Σ _b : T.Boundary,Annulus)) htone
  rw [hq] at heq ⊢
  have hx : x = T.coreBoundarySphere q.1 (C.attaching q.1 q.2.1) := by
    apply Subtype.ext
    exact heq.trans (uncappingAnnulusMap_outer C Ψ hΨ ρ hρ hone q.1 q.2.1)
  rw [hx]
  exact (adjunction_coherence (capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap
    ⟨q.1,q.2.1⟩).symm

private theorem signed_annulus_parameter_eq_iff
    (ρ : ℝ ≃ₘ[ℝ] ℝ)
    (hρ : MapsTo ρ (Icc (1 / 4 : ℝ) 1) (Icc (0 : ℝ) 1))
    (hzero : ρ (1 / 4) = 0) (s t : Bool) (r r' : Icc (1 / 4 : ℝ) 1) :
    (1 + (if s then ρ r.val else -ρ r.val)) / 2 =
        (1 + (if t then ρ r'.val else -ρ r'.val)) / 2 ↔
      (s = t ∧ r = r') ∨ (r.val = 1 / 4 ∧ r'.val = 1 / 4) := by
  have hr : 0 ≤ ρ r.val := (hρ r.property).1
  have hr' : 0 ≤ ρ r'.val := (hρ r'.property).1
  constructor
  · intro h
    by_cases hst : s = t
    · refine Or.inl ⟨hst, ?_⟩
      apply Subtype.ext
      apply ρ.injective
      change ρ r.val = ρ r'.val
      subst t
      cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h <;> linarith
    · have hs : ρ r.val = 0 ∧ ρ r'.val = 0 := by
        cases s <;> cases t <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h <;>
          first | exact False.elim (hst rfl) | constructor <;> linarith
      exact Or.inr ⟨ρ.injective (hs.1.trans hzero.symm), ρ.injective (hs.2.trans hzero.symm)⟩
  · rintro (⟨hst, hrr⟩ | ⟨hr0, hr0'⟩)
    · rw [hst, hrr]
    · rw [hr0, hr0', hzero]
      simp only [neg_zero, ite_self]

private theorem uncappingAnnulusMap_eq_iff
    (Ψ : T.Index → Cylinder ≃ₘ⟮CI, CI⟯ Cylinder)
    (ρ : ℝ ≃ₘ[ℝ] ℝ) (hρ : MapsTo ρ (Icc (1 / 4 : ℝ) 1) (Icc (0 : ℝ) 1))
    (hzero : ρ (1 / 4) = 0) (q q' : Σ _b : T.Boundary, Annulus) :
    uncappingAnnulusMap (T := T) Ψ ρ hρ q = uncappingAnnulusMap Ψ ρ hρ q' ↔
      q = q' ∨ (q.1.1 = q'.1.1 ∧ q.2.1 = q'.2.1 ∧
        q.2.2.val = 1 / 4 ∧ q'.2.2.val = 1 / 4) := by
  constructor
  · intro h
    let p := Ψ q.1.1 (q.2.1,annulusParameter ρ hρ q.1.2 q.2.2)
    let p' := Ψ q'.1.1 (q'.2.1,annulusParameter ρ hρ q'.1.2 q'.2.2)
    have ha : q.1.1 = q'.1.1 := by
      by_contra hne
      exact Set.disjoint_left.mp (T.disjoint hne)
        ⟨_,rfl⟩ ⟨_,h.symm⟩
    have hpp : p = p' := by
      have h' : T.cylinderMap q.1.1 p = T.cylinderMap q.1.1 p' := by
        change T.cylinderMap q.1.1 p = T.cylinderMap q'.1.1 p' at h
        simpa only [ha] using h
      exact T.cylinderMap_injective q.1.1 h'
    have hinput : (q.2.1,annulusParameter ρ hρ q.1.2 q.2.2) =
        (q'.2.1,annulusParameter ρ hρ q'.1.2 q'.2.2) := by
      apply (Ψ q.1.1).injective
      change p = Ψ q.1.1 (q'.2.1,annulusParameter ρ hρ q'.1.2 q'.2.2)
      rw [ha]
      exact hpp
    have hz := congrArg (fun p : Cylinder => p.1) hinput
    have hs := congrArg (fun p : Cylinder => p.2.val) hinput
    rcases (signed_annulus_parameter_eq_iff ρ hρ hzero q.1.2 q'.1.2 q.2.2 q'.2.2).mp hs with
      ⟨hside,hr⟩ | ⟨hr,hr'⟩
    · left
      have hb : q.1 = q'.1 := Prod.ext ha hside
      have hq : q.2 = q'.2 := Prod.ext hz hr
      exact Sigma.ext hb (heq_of_eq hq)
    · exact Or.inr ⟨ha,hz,hr,hr'⟩
  · rintro (rfl | ⟨ha,hz,hr,hr'⟩)
    · rfl
    · change T.cylinderMap q.1.1 (Ψ q.1.1 (q.2.1,annulusParameter ρ hρ q.1.2 q.2.2)) =
        T.cylinderMap q'.1.1 (Ψ q'.1.1 (q'.2.1,annulusParameter ρ hρ q'.1.2 q'.2.2))
      rw [ha,hz]
      apply congrArg (fun t : unitInterval => T.cylinderMap q'.1.1 (Ψ q'.1.1 (q'.2.1,t)))
      apply Subtype.ext
      exact (signed_annulus_parameter_eq_iff ρ hρ hzero q.1.2 q'.1.2 q.2.2 q'.2.2).mpr
        (Or.inr ⟨hr,hr'⟩)

private theorem puncturedUncappingMap_surjective
    (Ψ : T.Index → Cylinder ≃ₘ⟮CI, CI⟯ Cylinder)
    (hΨ : ∀ a side z, Ψ a (z, if side then 1 else 0) = (C.attaching (a, side) z, if side then 1 else 0))
    (ρ : ℝ ≃ₘ[ℝ] ℝ) (hρ : MapsTo ρ (Icc (1 / 4 : ℝ) 1) (Icc (0 : ℝ) 1))
    (hone : ρ 1 = 1) (himage : ρ '' Icc (1 / 4 : ℝ) 1 = Icc (0 : ℝ) 1) :
    Function.Surjective (C.puncturedUncappingMap Ψ hΨ ρ hρ hone) := by
  intro x
  have hx : x ∈ T.core ∪ T.bandRange := T.core_union_bandRange ▸ mem_univ x
  rcases hx with hx | hx
  · exact ⟨adjunctionLower (i := capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap
      (C.coreImageHomeomorph ⟨x,hx⟩), C.puncturedUncappingMap_core Ψ hΨ ρ hρ hone ⟨x,hx⟩⟩
  · obtain ⟨a, q, hq, hqx⟩ := mem_iUnion.mp hx
    let t : unitInterval := ⟨(q.2.val + 1) / 2, by constructor <;> linarith [hq.1,hq.2]⟩
    let p := (Ψ a).symm (q.1,t)
    have hcx : T.cylinderMap a (Ψ a p) = x := by
      rw [(Ψ a).apply_symm_apply]
      change T.tube a (q.1, _) = x
      have htq : (⟨2 * t.val - 1, by constructor <;> linarith [t.property.1,t.property.2]⟩ : Icc (-2 : ℝ) 2) = q.2 :=
        Subtype.ext (by dsimp [t]; ring)
      rw [htq]
      exact hqx
    by_cases hside : 1 / 2 ≤ p.2.val
    · have hmem : 2 * p.2.val - 1 ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith [p.2.property.2]
      rw [← himage] at hmem
      obtain ⟨r,hr,hrr⟩ := hmem
      refine ⟨adjunctionCell (capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap
        ⟨(a,true),p.1,⟨r,hr⟩⟩, ?_⟩
      change T.cylinderMap a (Ψ a (p.1,annulusParameter ρ hρ true ⟨r,hr⟩)) = x
      have heq : annulusParameter ρ hρ true ⟨r,hr⟩ = p.2 := by
        apply Subtype.ext
        change (1 + ρ r) / 2 = p.2.val
        rw [hrr]
        ring
      rw [heq]
      exact hcx
    · have hmem : 1 - 2 * p.2.val ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith [p.2.property.1]
      rw [← himage] at hmem
      obtain ⟨r,hr,hrr⟩ := hmem
      refine ⟨adjunctionCell (capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap
        ⟨(a,false),p.1,⟨r,hr⟩⟩, ?_⟩
      change T.cylinderMap a (Ψ a (p.1,annulusParameter ρ hρ false ⟨r,hr⟩)) = x
      have heq : annulusParameter ρ hρ false ⟨r,hr⟩ = p.2 := by
        apply Subtype.ext
        change (1 + -ρ r) / 2 = p.2.val
        rw [hrr]
        ring
      rw [heq]
      exact hcx

def innerCapBoundary (a : T.Index) (side : Bool) (z : S2) : C.PuncturedCapping :=
  adjunctionCell (capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap
    ⟨(a,side),z,⟨1 / 4,by norm_num⟩⟩

def innerCapRelation (x y : C.PuncturedCapping) : Prop :=
  ∃ a z, (x = C.innerCapBoundary a false z ∧ y = C.innerCapBoundary a true z) ∨
    (y = C.innerCapBoundary a false z ∧ x = C.innerCapBoundary a true z)

abbrev UncappingQuotient := Quot C.innerCapRelation

private theorem puncturedUncappingMap_eq_quotient
    (Ψ : T.Index → Cylinder ≃ₘ⟮CI, CI⟯ Cylinder)
    (hΨ : ∀ a side z, Ψ a (z, if side then 1 else 0) = (C.attaching (a, side) z, if side then 1 else 0))
    (htime : ∀ a p, (Ψ a p).2 = p.2)
    (ρ : ℝ ≃ₘ[ℝ] ℝ) (hρ : MapsTo ρ (Icc (1 / 4 : ℝ) 1) (Icc (0 : ℝ) 1))
    (hone : ρ 1 = 1) (hzero : ρ (1 / 4) = 0)
    (p q : C.PuncturedCapping)
    (heq : C.puncturedUncappingMap Ψ hΨ ρ hρ hone p = C.puncturedUncappingMap Ψ hΨ ρ hρ hone q) :
    Quot.mk C.innerCapRelation p = Quot.mk C.innerCapRelation q := by
  induction p using Quot.inductionOn with
  | h p =>
    induction q using Quot.inductionOn with
    | h q =>
      cases p with
      | inr x =>
        obtain ⟨x,rfl⟩ := C.coreImageHomeomorph.surjective x
        cases q with
        | inr y =>
          obtain ⟨y,rfl⟩ := C.coreImageHomeomorph.surjective y
          have hxy : x.val = y.val := by
            change (C.coreImageHomeomorph.symm (C.coreImageHomeomorph x)).val =
              (C.coreImageHomeomorph.symm (C.coreImageHomeomorph y)).val at heq
            simpa only [C.coreImageHomeomorph.symm_apply_apply] using heq
          have hh : x = y := Subtype.ext hxy
          subst y
          rfl
        | inl q =>
          exact congrArg (Quot.mk C.innerCapRelation)
            (C.puncturedUncappingMap_core_annulus Ψ hΨ htime ρ hρ hone x q heq)
      | inl p =>
        cases q with
        | inr y =>
          obtain ⟨y,rfl⟩ := C.coreImageHomeomorph.surjective y
          exact congrArg (Quot.mk C.innerCapRelation)
            (C.puncturedUncappingMap_core_annulus Ψ hΨ htime ρ hρ hone y p heq.symm).symm
        | inl q =>
          change uncappingAnnulusMap Ψ ρ hρ p = uncappingAnnulusMap Ψ ρ hρ q at heq
          rcases (uncappingAnnulusMap_eq_iff Ψ ρ hρ hzero p q).mp heq with hpq | ⟨ha,hz,hr,hr'⟩
          · subst q
            rfl
          · have hp : p = ⟨(p.1.1,p.1.2),p.2.1,⟨1 / 4,by norm_num⟩⟩ :=
              congrArg (fun r : Icc (1 / 4 : ℝ) 1 => (⟨p.1,p.2.1,r⟩ : Σ _b : T.Boundary,Annulus))
                (show p.2.2 = ⟨1 / 4,by norm_num⟩ from Subtype.ext hr)
            have hq : q = ⟨(p.1.1,q.1.2),p.2.1,⟨1 / 4,by norm_num⟩⟩ := by
              rw [ha,hz]
              exact congrArg (fun r : Icc (1 / 4 : ℝ) 1 => (⟨q.1,q.2.1,r⟩ : Σ _b : T.Boundary,Annulus))
                (show q.2.2 = ⟨1 / 4,by norm_num⟩ from Subtype.ext hr')
            change Quot.mk C.innerCapRelation (adjunctionCell (capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap p) =
              Quot.mk C.innerCapRelation (adjunctionCell (capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap q)
            rw [hp,hq]
            cases p.1.2 <;> cases q.1.2
            · rfl
            · exact Quot.sound ⟨p.1.1,p.2.1,Or.inl ⟨rfl,rfl⟩⟩
            · exact Quot.sound ⟨p.1.1,p.2.1,Or.inr ⟨rfl,rfl⟩⟩
            · rfl

private def uncappingQuotientHomeomorph
    (Ψ : T.Index → Cylinder ≃ₘ⟮CI, CI⟯ Cylinder)
    (hΨ : ∀ a side z, Ψ a (z, if side then 1 else 0) = (C.attaching (a, side) z, if side then 1 else 0))
    (htime : ∀ a p, (Ψ a p).2 = p.2)
    (ρ : ℝ ≃ₘ[ℝ] ℝ) (hρ : MapsTo ρ (Icc (1 / 4 : ℝ) 1) (Icc (0 : ℝ) 1))
    (hone : ρ 1 = 1) (hzero : ρ (1 / 4) = 0)
    (himage : ρ '' Icc (1 / 4 : ℝ) 1 = Icc (0 : ℝ) 1) :
    C.UncappingQuotient ≃ₜ M.Carrier := by
  let F := C.puncturedUncappingMap Ψ hΨ ρ hρ hone
  have hrel : ∀ p q, C.innerCapRelation p q → F p = F q := by
    rintro p q ⟨a,z,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact C.puncturedUncappingMap_inner Ψ hΨ ρ hρ hone hzero a z
    · exact (C.puncturedUncappingMap_inner Ψ hΨ ρ hρ hone hzero a z).symm
  let G : C.UncappingQuotient → M.Carrier := Quot.lift F hrel
  have hG : Continuous G := continuous_quot_lift hrel F.continuous
  have hinj : Function.Injective G := by
    intro p q h
    induction p using Quot.inductionOn with
    | h p =>
      induction q using Quot.inductionOn with
      | h q => exact C.puncturedUncappingMap_eq_quotient Ψ hΨ htime ρ hρ hone hzero p q h
  have hsurj : Function.Surjective G := by
    intro y
    obtain ⟨p,hp⟩ := C.puncturedUncappingMap_surjective Ψ hΨ ρ hρ hone himage y
    exact ⟨Quot.mk _ p,hp⟩
  let _ : CompactSpace T.core := isCompact_iff_compactSpace.mp C.core_compact
  let _ : CompactSpace (range C.coreInclusion) :=
    isCompact_iff_compactSpace.mp (isCompact_range C.coreInclusion.continuous)
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G ⟨hinj,hsurj⟩) hG

private theorem uncappingQuotientHomeomorph_mk
    (Ψ : T.Index → Cylinder ≃ₘ⟮CI, CI⟯ Cylinder)
    (hΨ : ∀ a side z, Ψ a (z, if side then 1 else 0) = (C.attaching (a, side) z, if side then 1 else 0))
    (htime : ∀ a p, (Ψ a p).2 = p.2)
    (ρ : ℝ ≃ₘ[ℝ] ℝ) (hρ : MapsTo ρ (Icc (1 / 4 : ℝ) 1) (Icc (0 : ℝ) 1))
    (hone : ρ 1 = 1) (hzero : ρ (1 / 4) = 0)
    (himage : ρ '' Icc (1 / 4 : ℝ) 1 = Icc (0 : ℝ) 1) (p : C.PuncturedCapping) :
    C.uncappingQuotientHomeomorph Ψ hΨ htime ρ hρ hone hzero himage (Quot.mk _ p) =
      C.puncturedUncappingMap Ψ hΨ ρ hρ hone p := rfl

theorem exists_uncapping_homeomorph :
    ∃ (Ψ : T.Index → Cylinder ≃ₘ⟮CI, CI⟯ Cylinder) (ρ : ℝ ≃ₘ[ℝ] ℝ)
      (hρ : MapsTo ρ (Icc (1 / 4 : ℝ) 1) (Icc (0 : ℝ) 1)),
      ρ (1 / 4) = 0 ∧ ρ 1 = 1 ∧ (∀ r, 0 < deriv ρ r) ∧
      (∃ ε₀ ε₁ : ℝ, 0 < ε₀ ∧ 0 < ε₁ ∧
        (∀ r, |r - 1 / 4| ≤ ε₀ → ρ r = r - 1 / 4) ∧
        ∀ r, 1 - ε₁ ≤ r → ρ r = r) ∧
      (∀ a p, (Ψ a p).2 = p.2) ∧
      (∀ a (t : unitInterval), t.val ≤ 1 / 3 → ∀ z, Ψ a (z,t) = (C.attaching (a,false) z,t)) ∧
      (∀ a (t : unitInterval), 2 / 3 ≤ t.val → ∀ z, Ψ a (z,t) = (C.attaching (a,true) z,t)) ∧
      ∃ F : C(C.PuncturedCapping, M.Carrier), Function.Surjective F ∧
        (∀ x : T.core, F (adjunctionLower (i := capAnnuliBoundaryInclusion (T := T))
          C.capAnnuliAttachingMap (C.coreImageHomeomorph x)) = x.val) ∧
        (∀ q : Σ _b : T.Boundary, Annulus,
          F (adjunctionCell (capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap q) =
            T.cylinderMap q.1.1 (Ψ q.1.1 (q.2.1,
              ⟨(1 + (if q.1.2 then ρ q.2.2.val else -ρ q.2.2.val)) / 2, by
                have h := hρ q.2.2.property
                cases q.1.2 <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
                  constructor <;> linarith [h.1,h.2]⟩))) ∧
        (∀ a z, F (adjunctionCell (capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap
            ⟨(a,false),z,⟨1 / 4,by norm_num⟩⟩) =
          F (adjunctionCell (capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap
            ⟨(a,true),z,⟨1 / 4,by norm_num⟩⟩)) ∧
        ∃ H : C.UncappingQuotient ≃ₜ M.Carrier, ∀ p, H (Quot.mk C.innerCapRelation p) = F p := by
  choose Ψ hp hlo hhi using C.exists_cylinder_diffeomorph_attaching
  have hΨ (a : T.Index) (side : Bool) (z : S2) :
      Ψ a (z, if side then 1 else 0) = (C.attaching (a,side) z, if side then 1 else 0) := by
    cases side with
    | false => exact hlo a 0 (by norm_num) z
    | true => exact hhi a 1 (by norm_num) z
  obtain ⟨ρ, hzero, hone, hpos, himage, ε₀, ε₁, hε₀, hε₁, hloρ, hhiρ⟩ :=
    Diffeomorph.exists_interval_diffeomorph_eq_translation_near_endpoints
      (by norm_num : (1 / 4 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
  have hρ : MapsTo ρ (Icc (1 / 4 : ℝ) 1) (Icc (0 : ℝ) 1) := by
    intro r hr
    rw [← himage]
    exact ⟨r,hr,rfl⟩
  refine ⟨Ψ, ρ, hρ, hzero, hone, hpos, ?_, hp, hlo, hhi,
    C.puncturedUncappingMap Ψ hΨ ρ hρ hone,
    C.puncturedUncappingMap_surjective Ψ hΨ ρ hρ hone himage,
    C.puncturedUncappingMap_core Ψ hΨ ρ hρ hone, fun _ => rfl,
    C.puncturedUncappingMap_inner Ψ hΨ ρ hρ hone hzero,
    C.uncappingQuotientHomeomorph Ψ hΨ hp ρ hρ hone hzero himage,
    C.uncappingQuotientHomeomorph_mk Ψ hΨ hp ρ hρ hone hzero himage⟩
  exact ⟨ε₀, ε₁, hε₀, hε₁, fun r hr => (hloρ r hr).trans (by ring),
    fun r hr => (hhiρ r hr).trans (by ring)⟩

end DifferentialGeometry.Topology.SphericalCapping
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/PuncturedUncapping.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/UncappingReparametrization.lean ======
section


set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Topology.SphericalCapping

universe u

local notation "Sphere" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "Annulus" => Sphere × Icc (1 / 4 : ℝ) 1

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)
  (B : T.Boundary → ClosedCell 3 ≃ₜ ClosedCell 3)
  (hsmall : ∀ b (x : ClosedCell 3), ‖x.val‖ ≤ 1 / 4 → B b x = x)
  (hboundary : ∀ b (z : Sphere), B b (sphereToClosedCell z) = sphereToClosedCell z)

theorem puncturedCappingReparametrization_innerCapBoundary
    (a : T.Index) (side : Bool) (z : Sphere) :
    C.puncturedCappingReparametrization B hsmall hboundary (C.innerCapBoundary a side z) =
      C.innerCapBoundary a side z :=
  C.puncturedCappingReparametrization_inner B hsmall hboundary (a, side) z

theorem puncturedCappingReparametrization_innerCapRelation_iff (x y : C.PuncturedCapping) :
    C.innerCapRelation (C.puncturedCappingReparametrization B hsmall hboundary x)
        (C.puncturedCappingReparametrization B hsmall hboundary y) ↔
      C.innerCapRelation x y := by
  let H := C.puncturedCappingReparametrization B hsmall hboundary
  have hf (a : T.Index) (side : Bool) (z : Sphere) :
      H (C.innerCapBoundary a side z) = C.innerCapBoundary a side z :=
    C.puncturedCappingReparametrization_innerCapBoundary B hsmall hboundary a side z
  constructor
  · rintro ⟨a, z, h | h⟩
    · exact ⟨a, z, Or.inl ⟨H.injective (h.1.trans (hf a false z).symm),
        H.injective (h.2.trans (hf a true z).symm)⟩⟩
    · exact ⟨a, z, Or.inr ⟨H.injective (h.1.trans (hf a false z).symm),
        H.injective (h.2.trans (hf a true z).symm)⟩⟩
  · rintro ⟨a, z, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨a, z, Or.inl ⟨hf a false z, hf a true z⟩⟩
    · exact ⟨a, z, Or.inr ⟨hf a false z, hf a true z⟩⟩

def uncappingQuotientReparametrization : C.UncappingQuotient ≃ₜ C.UncappingQuotient :=
  Homeomorph.Quot.congr (C.puncturedCappingReparametrization B hsmall hboundary)
    (fun x y => (C.puncturedCappingReparametrization_innerCapRelation_iff B hsmall hboundary x y).symm)

@[simp] theorem uncappingQuotientReparametrization_mk (x : C.PuncturedCapping) :
    C.uncappingQuotientReparametrization B hsmall hboundary (Quot.mk C.innerCapRelation x) =
      Quot.mk C.innerCapRelation (C.puncturedCappingReparametrization B hsmall hboundary x) := rfl

@[simp] theorem uncappingQuotientReparametrization_symm_mk (x : C.PuncturedCapping) :
    (C.uncappingQuotientReparametrization B hsmall hboundary).symm (Quot.mk C.innerCapRelation x) =
      Quot.mk C.innerCapRelation ((C.puncturedCappingReparametrization B hsmall hboundary).symm x) := rfl

theorem uncappingQuotientReparametrization_core (x : range C.coreInclusion) :
    C.uncappingQuotientReparametrization B hsmall hboundary
      (Quot.mk C.innerCapRelation (adjunctionLower (i := capAnnuliBoundaryInclusion (T := T))
        C.capAnnuliAttachingMap x)) =
      Quot.mk C.innerCapRelation (adjunctionLower (i := capAnnuliBoundaryInclusion (T := T))
        C.capAnnuliAttachingMap x) := rfl

theorem uncappingQuotientReparametrization_symm_core (x : range C.coreInclusion) :
    (C.uncappingQuotientReparametrization B hsmall hboundary).symm
      (Quot.mk C.innerCapRelation (adjunctionLower (i := capAnnuliBoundaryInclusion (T := T))
        C.capAnnuliAttachingMap x)) =
      Quot.mk C.innerCapRelation (adjunctionLower (i := capAnnuliBoundaryInclusion (T := T))
        C.capAnnuliAttachingMap x) := rfl

theorem uncappingQuotientReparametrization_annulus (b : T.Boundary) (q : Annulus) :
    C.uncappingQuotientReparametrization B hsmall hboundary
      (Quot.mk C.innerCapRelation (adjunctionCell (capAnnuliBoundaryInclusion (T := T))
        C.capAnnuliAttachingMap ⟨b, q⟩)) =
      Quot.mk C.innerCapRelation (adjunctionCell (capAnnuliBoundaryInclusion (T := T))
        C.capAnnuliAttachingMap ⟨b, C.capAnnulusHomeomorph b (B b) (hsmall b) q⟩) := rfl

theorem uncappingQuotientReparametrization_inner (a : T.Index) (side : Bool) (z : Sphere) :
    C.uncappingQuotientReparametrization B hsmall hboundary
      (Quot.mk C.innerCapRelation (C.innerCapBoundary a side z)) =
      Quot.mk C.innerCapRelation (C.innerCapBoundary a side z) := by
  rw [C.uncappingQuotientReparametrization_mk,
    C.puncturedCappingReparametrization_innerCapBoundary]

theorem uncappingQuotientReparametrization_symm_inner (a : T.Index) (side : Bool) (z : Sphere) :
    (C.uncappingQuotientReparametrization B hsmall hboundary).symm
      (Quot.mk C.innerCapRelation (C.innerCapBoundary a side z)) =
      Quot.mk C.innerCapRelation (C.innerCapBoundary a side z) := by
  apply (C.uncappingQuotientReparametrization B hsmall hboundary).injective
  rw [Homeomorph.apply_symm_apply, C.uncappingQuotientReparametrization_inner]

end DifferentialGeometry.Topology.SphericalCapping
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/UncappingReparametrization.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/UncappingProjection.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Metric

namespace DifferentialGeometry.Topology.SphericalCapping

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Sphere" => Metric.sphere (0 : E3) 1
local notation "Annulus" => Sphere × Icc (1 / 4 : ℝ) 1

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)

def uncappingProjection :
    C(((⋃ b, (C.capBallChart b).chart '' Metric.ball (0 : E3) 1)ᶜ : Set N.Carrier),
      C.UncappingQuotient) where
  toFun x := Quot.mk C.innerCapRelation (C.puncturedCappingHomeomorph.symm x)
  continuous_toFun := continuous_quot_mk.comp C.puncturedCappingHomeomorph.symm.continuous

@[simp] theorem uncappingProjection_homeomorph (x : C.PuncturedCapping) :
    C.uncappingProjection (C.puncturedCappingHomeomorph x) = Quot.mk C.innerCapRelation x := by
  change Quot.mk C.innerCapRelation (C.puncturedCappingHomeomorph.symm
    (C.puncturedCappingHomeomorph x)) = _
  rw [Homeomorph.symm_apply_apply]

theorem uncappingProjection_core (x : T.core) :
    C.uncappingProjection (C.puncturedCappingHomeomorph (adjunctionLower
      (i := capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap
        (C.coreImageHomeomorph x))) =
      Quot.mk C.innerCapRelation (adjunctionLower
        (i := capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap
          (C.coreImageHomeomorph x)) :=
  C.uncappingProjection_homeomorph _

theorem uncappingProjection_of_eq_coreInclusion (x : T.core)
    (y : ((⋃ b, (C.capBallChart b).chart '' Metric.ball (0 : E3) 1)ᶜ : Set N.Carrier))
    (hy : y.val = C.coreInclusion x) :
    C.uncappingProjection y = Quot.mk C.innerCapRelation (adjunctionLower
      (i := capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap
        (C.coreImageHomeomorph x)) := by
  have heq : C.puncturedCappingHomeomorph (adjunctionLower
      (i := capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap
        (C.coreImageHomeomorph x)) = y := Subtype.ext hy.symm
  rw [← heq, C.uncappingProjection_core]

theorem uncappingProjection_annulus (b : T.Boundary) (q : Annulus)
    (x : ((⋃ b, (C.capBallChart b).chart '' Metric.ball (0 : E3) 1)ᶜ : Set N.Carrier))
    (hx : x.val = C.capAnnulusMap b q) :
    C.uncappingProjection x = Quot.mk C.innerCapRelation (adjunctionCell
      (capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap ⟨b, q⟩) := by
  have heq : C.puncturedCappingHomeomorph (adjunctionCell
      (capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap ⟨b, q⟩) = x :=
    Subtype.ext hx.symm
  rw [← heq, C.uncappingProjection_homeomorph]

def puncturedCapBoundary (b : T.Boundary) (z : Sphere) :
    ((⋃ b, (C.capBallChart b).chart '' Metric.ball (0 : E3) 1)ᶜ : Set N.Carrier) :=
  C.puncturedCappingHomeomorph (C.innerCapBoundary b.1 b.2 (if b.2 then z else -z))

theorem puncturedCapBoundary_val (b : T.Boundary) (z : Sphere) :
    (C.puncturedCapBoundary b z).val = ((C.capBallChart b).toBallChart.boundaryMap z).val := by
  change C.capAnnulusMap b ((if b.2 then z else -z), ⟨1 / 4, by norm_num⟩) = _
  rw [C.capAnnulusMap_inner]
  cases b.2 <;> simp

theorem uncappingProjection_boundary (b : T.Boundary) (z : Sphere) :
    C.uncappingProjection (C.puncturedCapBoundary b z) =
      Quot.mk C.innerCapRelation (C.innerCapBoundary b.1 b.2 (if b.2 then z else -z)) :=
  C.uncappingProjection_homeomorph _

theorem uncappingProjection_boundary_antipodal (a : T.Index) (z : Sphere) :
    C.uncappingProjection (C.puncturedCapBoundary (a, false) z) =
      C.uncappingProjection (C.puncturedCapBoundary (a, true) (-z)) := by
  rw [C.uncappingProjection_boundary, C.uncappingProjection_boundary]
  exact Quot.sound ⟨a, -z, Or.inl ⟨rfl, rfl⟩⟩

variable (B : T.Boundary → ClosedCell 3 ≃ₜ ClosedCell 3)
  (hsmall : ∀ b (x : ClosedCell 3), ‖x.val‖ ≤ 1 / 4 → B b x = x)
  (hboundary : ∀ b (z : Sphere), B b (sphereToClosedCell z) = sphereToClosedCell z)

theorem uncappingProjection_reparametrization
    (x : ((⋃ b, (C.capBallChart b).chart '' Metric.ball (0 : E3) 1)ᶜ : Set N.Carrier)) :
    C.uncappingProjection (C.puncturedCappingComplementReparametrization B hsmall hboundary x) =
      C.uncappingQuotientReparametrization B hsmall hboundary (C.uncappingProjection x) := by
  obtain ⟨y, rfl⟩ := C.puncturedCappingHomeomorph.surjective x
  rw [C.puncturedCappingComplementReparametrization_homeomorph,
    C.uncappingProjection_homeomorph, C.uncappingProjection_homeomorph,
    C.uncappingQuotientReparametrization_mk]

theorem uncappingProjection_cap_reparametrization (b : T.Boundary) (q : Annulus)
    (x : ((⋃ b, (C.capBallChart b).chart '' Metric.ball (0 : E3) 1)ᶜ : Set N.Carrier))
    (hx : x.val = C.cap b (B b ⟨q.2.val • q.1.val, by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [q.2.property.1]),
        norm_eq_of_mem_sphere, mul_one]
      exact q.2.property.2⟩)) :
    C.uncappingProjection x = C.uncappingQuotientReparametrization B hsmall hboundary
      (Quot.mk C.innerCapRelation (adjunctionCell (capAnnuliBoundaryInclusion (T := T))
        C.capAnnuliAttachingMap ⟨b, q⟩)) := by
  have hx' : x.val = C.capAnnulusMap b (C.capAnnulusHomeomorph b (B b) (hsmall b) q) :=
    hx.trans (C.capAnnulusHomeomorph_apply b (B b) (hsmall b) q).symm
  rw [C.uncappingProjection_annulus b _ x hx', C.uncappingQuotientReparametrization_annulus]

end DifferentialGeometry.Topology.SphericalCapping
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/UncappingProjection.lean ======
