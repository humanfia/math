-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CompressionDisk.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.RegularCompression

/-! Euclidean disk coordinates for the singular longitudinal compression.
The radial coordinate is preserved on every circle, including its boundary. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Metric Topology LeanEval.KnotTheory
open Submission.Obl.Piccirillo__fillModelSolidTorusBoundary
open Submission.Lib.RoundTubeGeometry (squareAngle)
open scoped ContDiff

abbrev RoundDisk := closedBall (0 : ℂ) 1

def roundRim (u : Circle) : RoundDisk := ⟨u.val,sphere_subset_closedBall u.property⟩

/-- Extend a prescribed homeomorphism of the two rims radially to the full closed disks. -/
theorem roundDisk_chart_of_rim (angle : Square ≃ₜ Circle) :
    ∃ e : Disk ≃ₜ RoundDisk, (∀ w, ‖(e w).val‖ = ‖w.val‖) ∧
      ∀ z, e (includeSquare z) = roundRim (angle z) := by
  let g (p : unitInterval × Square) := (p.1 : ℝ) • (angle p.2 : ℂ)
  have normG (p : unitInterval × Square) : ‖g p‖ = (p.1 : ℝ) := by
    simp [g,Real.norm_of_nonneg p.1.property.1]
  let G : C(unitInterval × Square,RoundDisk) :=
    ⟨fun p => ⟨g p,mem_closedBall_zero_iff.mpr ((normG p).trans_le p.1.property.2)⟩,
      Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp (angle.continuous.comp continuous_snd))) _⟩
  obtain ⟨f,hf⟩ := disk_of_cone G (fun a b => Subtype.ext (by simp [G,g]))
  have rad (w : Disk) : ‖(f w).val‖ = ‖w.val‖ := by
    obtain ⟨⟨s,z⟩,rfl⟩ := radialDisk_surjective w
    rw [hf,radialDisk_norm]
    exact normG (s,z)
  have inj : Injective f := by
    rintro x y h
    obtain ⟨⟨s,a⟩,rfl⟩ := radialDisk_surjective x
    obtain ⟨⟨t,b⟩,rfl⟩ := radialDisk_surjective y
    have st : s = t := by
      apply Subtype.ext
      rw [← radialDisk_norm s a,← radialDisk_norm t b,← rad,← rad,h]
    subst t
    by_cases hs : s = 0
    · subst s
      exact Subtype.ext ((radialDisk_zero a).trans (radialDisk_zero b).symm)
    · rw [hf,hf] at h
      have e : (s:ℝ) • (angle a : ℂ) = (s:ℝ) • (angle b : ℂ) := congrArg Subtype.val h
      obtain rfl : a = b := angle.injective (Subtype.ext
        ((smul_right_injective _ (unitInterval.coe_ne_zero.mpr hs)) e))
      rfl
  have onto : Surjective f := by
    intro w
    by_cases hw : w.val = 0
    · refine ⟨radialDisk (0,angle.symm 1),?_⟩
      rw [hf]
      exact Subtype.ext (by simp [G,g,hw])
    · let t : unitInterval := ⟨‖w.val‖,norm_nonneg _,mem_closedBall_zero_iff.mp w.property⟩
      let u : Circle := ⟨‖w.val‖⁻¹ • w.val,mem_sphere_zero_iff_norm.mpr
        (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)])⟩
      refine ⟨radialDisk (t,angle.symm u),?_⟩
      rw [hf]
      apply Subtype.ext
      change ‖w.val‖ • ((angle (angle.symm u)) : ℂ) = w.val
      rw [angle.apply_symm_apply]
      exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hw) _
  let e := f.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨inj,onto⟩)
  refine ⟨e,rad,?_⟩
  intro z
  change f (includeSquare z) = _
  rw [← radialDisk_one z,hf]
  exact Subtype.ext (one_smul ℝ _)

/-- The two closed disks have compatible full radial coordinates and angular boundaries. -/
theorem roundDisk_chart :
    ∃ e : Disk ≃ₜ RoundDisk, (∀ w, ‖(e w).val‖ = ‖w.val‖) ∧
      ∀ z, e (includeSquare z) = roundRim (squareAngle z) :=
  roundDisk_chart_of_rim squareAngle

/-- A regular smooth level and a round singular disk. The full torus lies in
the original open set while the smaller open set meets it just in the
longitudinal annulus. -/
theorem round_compression_in_frame {J : Knot} {t : Submission.Lib.MeridianModels.Tube}
    (ht : Submission.Lib.KnotTrace.IsZeroFraming J t) {U : Set R3} (openU : IsOpen U)
    (d : C(Disk,R3)) (hd : Injective d) (hu : range d ⊆ U)
    (hm : range (fun z : Square => d (includeSquare z)) = range J.curve)
    {δ : ℝ} (hδ : 0 < δ) (hπ : δ ≤ Real.pi) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∃ (ρ : R3 → ℝ) (O : Set R3) (f : C(RoundDisk,R3)) (A : C(Circle × Ioo (-δ) δ,R3)),
      ContDiff ℝ ∞ ρ ∧ (∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0) ∧ {x | ρ x = 0} ⊆ U ∧
      IsOpen O ∧ O ⊆ U ∧ range f ⊆ O ∧ IsEmbedding A ∧ O ∩ {x | ρ x = 0} = range A ∧
      (∀ p : Circle × Ioo (-δ) δ, ∃ w : ℂ, ‖w‖ = a ∧ A p = framedEval t ((p.1:ℂ),w)) ∧
      (∀ u, f (roundRim u) = A (u,⟨0,neg_lt_zero.mpr hδ,hδ⟩)) ∧
      (∀ w, ρ (f w) = 0 ↔ ‖w.val‖ = 1) ∧
      ¬ ∃ c : C(RoundDisk,{x | ρ x = 0}), ∀ w, ‖w.val‖ = 1 → (c w).val = f w := by
  obtain ⟨a,ha,h1,ρ,O,g,B,smooth,reg,Ssub,op,sub,gr,emb,win,coords,rim,contact,ess⟩ :=
    regular_compression_in_frame ht openU d hd hu hm hδ hπ
  obtain ⟨e,radii,edge⟩ := roundDisk_chart
  let f := g.comp (⟨e.symm,e.symm.continuous⟩ : C(RoundDisk,Disk))
  let p := squareAngle.symm.prodCongr (Homeomorph.refl (Ioo (-δ) δ))
  let A := B.comp (⟨p,p.continuous⟩ : C(Circle × Ioo (-δ) δ,Square × Ioo (-δ) δ))
  have fw (w : Disk) : f (e w) = g w := congrArg g (e.symm_apply_apply w)
  have cover : range B = range A := by
    rw [show range A = range (B ∘ p) from rfl,p.surjective.range_comp]
  refine ⟨a,ha,h1,ρ,O,f,A,smooth,reg,Ssub,op,sub,range_subset_iff.mpr (fun w => gr (mem_range_self _)),
    emb.comp p.isEmbedding,win.trans cover,?_,?_,?_,?_⟩
  · intro z
    obtain ⟨w,nw,ew⟩ := coords (p z)
    refine ⟨w,nw,ew.trans (congrArg (fun u : Circle => framedEval t ((u:ℂ),w)) (squareAngle.apply_symm_apply z.1))⟩
  · intro u
    have atU := edge (squareAngle.symm u)
    rw [squareAngle.apply_symm_apply] at atU
    rw [← atU,fw]
    exact rim _
  · intro w
    obtain ⟨v,rfl⟩ := e.surjective w
    rw [fw,radii,contact]
  · rintro ⟨c,hc⟩
    refine ess ⟨c.comp (⟨e,e.continuous⟩ : C(Disk,RoundDisk)),fun z => ?_⟩
    exact (hc _ ((radii _).trans (mem_sphere_zero_iff_norm.mp z.property))).trans (fw _)

theorem round_regular_compression {J : Knot} {U : Set R3} (openU : IsOpen U)
    (d : C(Disk,R3)) (hd : Injective d) (hu : range d ⊆ U)
    (hm : range (fun z : Square => d (includeSquare z)) = range J.curve)
    {δ : ℝ} (hδ : 0 < δ) (hπ : δ ≤ Real.pi) :
    ∃ (ρ : R3 → ℝ) (O : Set R3) (f : C(RoundDisk,R3)) (A : C(Circle × Ioo (-δ) δ,R3)),
      ContDiff ℝ ∞ ρ ∧ (∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0) ∧ {x | ρ x = 0} ⊆ U ∧
      IsOpen O ∧ O ⊆ U ∧ range f ⊆ O ∧ IsEmbedding A ∧ O ∩ {x | ρ x = 0} = range A ∧
      (∀ u, f (roundRim u) = A (u,⟨0,neg_lt_zero.mpr hδ,hδ⟩)) ∧
      (∀ w, ρ (f w) = 0 ↔ ‖w.val‖ = 1) ∧
      ¬ ∃ c : C(RoundDisk,{x | ρ x = 0}), ∀ w, ‖w.val‖ = 1 → (c w).val = f w := by
  obtain ⟨t,ht⟩ := Submission.Piccirillo.existsZeroFraming J
  obtain ⟨_,_,_,ρ,O,f,A,smooth,regular,levelU,op,sub,fr,emb,win,_,rim,contact,ess⟩ :=
    round_compression_in_frame ht openU d hd hu hm hδ hπ
  exact ⟨ρ,O,f,A,smooth,regular,levelU,op,sub,fr,emb,win,rim,contact,ess⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
