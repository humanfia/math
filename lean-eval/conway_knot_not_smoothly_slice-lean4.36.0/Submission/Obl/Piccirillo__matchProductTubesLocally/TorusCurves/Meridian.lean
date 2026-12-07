-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/Meridian.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Cylinder
import Submission.Obl.Piccirillo__slideAcrossTubeBoundaryProduct.GlueBands

/-! Reassemble the torus cylinder once the cut surface is a longitude times a plane curve. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves

open Set Metric Topology Function Submission.Lib.SquareTubeGeometry Submission.Lib.TorusRegions
open Submission.Obl.Piccirillo__slideAcrossTubeBoundaryProduct

abbrev MeridianAnnulus := unitInterval × Square
abbrev meridianDisk (r : ℝ) := closedBall (0 : Plane) r

/-- The annular meridian section with inner radius one and outer radius two. -/
def meridianPoint (p : MeridianAnnulus) : Plane := (1 + (p.1 : ℝ)) • p.2.val

theorem norm_meridianPoint (p : MeridianAnnulus) : ‖meridianPoint p‖ = 1 + (p.1 : ℝ) := by
  rw [meridianPoint, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [p.1.2.1]),
    mem_sphere_zero_iff_norm.mp p.2.2, mul_one]

theorem meridianPoint_injective : Injective meridianPoint := by
  rintro ⟨t,a⟩ ⟨s,b⟩ hh
  have h := congrArg norm hh
  rw [norm_meridianPoint, norm_meridianPoint] at h
  have he : t = s := Subtype.ext (add_left_cancel h)
  subst s
  exact Prod.ext rfl <| Subtype.ext <| (smul_right_inj (show 1 + (t : ℝ) ≠ 0 by linarith [t.2.1])).mp hh

theorem range_meridianPoint :
    range meridianPoint = meridianDisk 2 \ interior (meridianDisk 1) := by
  rw [interior_closedBall _ one_ne_zero]
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    rw [mem_sdiff,mem_closedBall_zero_iff,mem_ball_zero_iff,norm_meridianPoint]
    constructor <;> linarith [p.1.2.1,p.1.2.2]
  · rintro ⟨hx,hn⟩
    have hl := le_of_not_gt (not_congr mem_ball_zero_iff |>.mp hn)
    have hu := mem_closedBall_zero_iff.mp hx
    have hp : 0 < ‖x‖ := by linarith
    let a : Square := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne'])⟩
    let t : unitInterval := ⟨‖x‖-1,by constructor <;> linarith⟩
    exact ⟨(t,a), show (1 + (‖x‖-1)) • (‖x‖⁻¹ • x) = x by
      rw [show 1 + (‖x‖-1) = ‖x‖ by ring,smul_inv_smul₀ hp.ne']⟩

theorem continuous_meridianPoint : Continuous meridianPoint := (continuous_const.add
  (continuous_subtype_val.comp continuous_fst)).smul (continuous_subtype_val.comp continuous_snd)

def meridianParam : MeridianAnnulus ≃ₜ ↥(meridianDisk 2 \ interior (meridianDisk 1)) :=
  (continuous_meridianPoint.isClosedEmbedding meridianPoint_injective).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr range_meridianPoint)

private def exchange : Cylinder ≃ₜ Square × MeridianAnnulus :=
  (Homeomorph.prodAssoc unitInterval Square Square).symm.trans <|
    ((Homeomorph.prodComm unitInterval Square).prodCongr (Homeomorph.refl Square)).trans
    (Homeomorph.prodAssoc Square unitInterval Square)

/-- The longitude product of a meridian curve. -/
def longitudeSurface (J : Set Plane) : Set Cylinder :=
  {p | meridianPoint (p.1,p.2.2) ∈ J}

/-- A marked product in the meridian annulus acts on each longitude section with
the same coordinates. It preserves the two ends and the first angle pointwise. -/
theorem cylinder_of_meridian_band
    (total : Band (frontier (meridianDisk 1)) Plane 0 1 (meridianDisk 1) (meridianDisk 2)) :
    ∃ g : Cylinder ≃ₜ Cylinder, g '' face 0 = face 0 ∧ g '' face 1 = face 1 ∧
      (∀ p, (g p).2.1 = p.2.1) ∧ ∀ t : unitInterval,
        g '' face t = longitudeSurface (range (fun a => total.f ((t:ℝ),a))) := by
  let src : Square ≃ₜ frontier (meridianDisk 1) := Homeomorph.setCongr
    (frontier_closedBall (0 : Plane) one_ne_zero).symm
  let F (p : MeridianAnnulus) := total.f ((p.1:ℝ), src p.2)
  have hcF : Continuous F := total.cont.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (src.continuous.comp continuous_snd))
  have hinj : Injective F := by
    rintro ⟨t,a⟩ ⟨s,b⟩ he
    have hh := total.bij.injOn (x₁ := ((t:ℝ),src a)) (x₂ := ((s:ℝ),src b))
      ⟨t.2,trivial⟩ ⟨s.2,trivial⟩ he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hh)) (src.injective (congrArg Prod.snd hh))
  have hr : range F = meridianDisk 2 \ interior (meridianDisk 1) := by
    ext x
    constructor
    · rintro ⟨⟨t,a⟩,rfl⟩
      exact total.bij.mapsTo (x := ((t:ℝ),src a)) ⟨t.2,trivial⟩
    · intro hx
      obtain ⟨⟨t,a⟩,ht,he⟩ := total.bij.surjOn hx
      refine ⟨(⟨t,ht.1⟩,src.symm a),?_⟩
      change total.f (t,src (src.symm a)) = _
      rwa [src.apply_symm_apply]
  let P := (hcF.isClosedEmbedding hinj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)
  let m : MeridianAnnulus ≃ₜ MeridianAnnulus := P.trans meridianParam.symm
  let g := (exchange.trans ((Homeomorph.refl Square).prodCongr m)).trans exchange.symm
  have hv (p : MeridianAnnulus) : meridianPoint (m p) = F p :=
    congrArg Subtype.val (meridianParam.apply_symm_apply (P p))
  have rface (t : unitInterval) : range (fun a => F (t,a)) =
      range (fun a => total.f ((t:ℝ),a)) := src.surjective.range_comp (fun a => total.f ((t:ℝ),a))
  have line (t : unitInterval) (J : Set Plane) (hJ : range (fun a => F (t,a)) = J) :
      g '' face t = longitudeSurface J := by
    ext p
    constructor
    · rintro ⟨_,⟨⟨z,a⟩,rfl⟩,rfl⟩
      change meridianPoint (m (t,a)) ∈ J
      rw [hv,← hJ]
      exact mem_range_self _
    · intro hp
      obtain ⟨a,ha⟩ := hJ ▸ hp
      have hh : m (t,a) = (p.1,p.2.2) := meridianPoint_injective ((hv _).trans ha)
      refine ⟨(t,(p.2.1,a)),mem_range_self _,?_⟩
      change ((m (t,a)).1,p.2.1,(m (t,a)).2) = p
      rw [hh]
  have round (t : unitInterval) : longitudeSurface (sphere 0 (1+(t:ℝ))) = face t := by
    ext p
    change meridianPoint (p.1,p.2.2) ∈ sphere 0 (1+(t:ℝ)) ↔ _
    rw [mem_sphere_zero_iff_norm,norm_meridianPoint,add_right_inj]
    constructor
    · intro ht
      exact ⟨p.2, Prod.ext (Subtype.ext ht).symm rfl⟩
    · rintro ⟨a,rfl⟩
      rfl
  refine ⟨g,?_,?_,fun _ => rfl,fun t => line t _ (rface t)⟩
  · apply (line 0 (frontier (meridianDisk 1)) ((rface 0).trans total.lo)).trans
    simpa only [frontier_closedBall _ one_ne_zero,show ((0 : unitInterval) : ℝ) = 0 by rfl,add_zero] using round 0
  · apply (line 1 (frontier (meridianDisk 2)) ((rface 1).trans total.hi)).trans
    simpa only [frontier_closedBall _ (by norm_num : (2:ℝ) ≠ 0),show ((1 : unitInterval) : ℝ) = 1 by rfl,one_add_one_eq_two]
      using round 1

/-- Two annular parametrizations in the meridian plane give the ambient
straightening of the longitude times their common boundary. Their boundary
parametrizations may traverse the common curve differently. -/
theorem straighten_longitude {D : Set Plane} (hD : IsClosed D)
    (h₁ : meridianDisk 1 ⊆ interior D) (h₂ : D ⊆ meridianDisk 2)
    (hin : HasBoundaryProduct (meridianDisk 1) D) (hout : HasBoundaryProduct D (meridianDisk 2)) :
    ∃ (g : Cylinder ≃ₜ Cylinder) (c : unitInterval), 0 < c ∧ c < 1 ∧
      g '' face 0 = face 0 ∧ g '' face 1 = face 1 ∧
      g '' face c = longitudeSurface (frontier D) := by
  let c : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
  have hc₀ : (0 : ℝ) < c := by norm_num [c]
  have hc₁ : (c : ℝ) < 1 := by norm_num [c]
  let : CompactSpace (frontier (meridianDisk 1)) := isCompact_iff_compactSpace.mp
    ((isCompact_closedBall (0 : Plane) 1).of_isClosed_subset isClosed_frontier isClosed_closedBall.frontier_subset)
  let : CompactSpace (frontier D) := isCompact_iff_compactSpace.mp
    ((isCompact_closedBall (0 : Plane) 2).of_isClosed_subset isClosed_frontier (hD.frontier_subset.trans h₂))
  let left := (Band.ofProduct hin hc₀).some
  let right := (Band.ofProduct hout hc₁).some
  obtain ⟨total,hl,_⟩ := left.paste right hc₀ hc₁ h₁ h₂ hD
  obtain ⟨g,h₀,h₁',_,lev⟩ := cylinder_of_meridian_band total
  have hh : (fun a => total.f ((c:ℝ),a)) = fun a => left.f ((c:ℝ),a) :=
    funext fun a => hl _ le_rfl
  refine ⟨g,c,hc₀,hc₁,h₀,h₁',?_⟩
  rw [lev,hh,left.hi]

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves
