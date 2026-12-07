import Submission.Obl.Piccirillo__traceOfKirbyReductions.RelativeMollification
import Submission.Obl.Piccirillo__traceOfKirbyReductions.RationalMotion
import Submission.Obl.Piccirillo__traceOfKirbyReductions.RoundMeridian
import Submission.Obl.Piccirillo__traceOfKirbyReductions.Piercing

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Metric Filter Function LeanEval.KnotTheory
open Submission.Lib.KirbyBands Submission.Lib.MarkedHandles Submission.Lib.KirbyMeridians
open Submission.Lib.ProjectedCurveSmoothing
open scoped Topology

noncomputable section

/-- The original pierced triangle has an affine chart in which the crossing
edge alone traverses an open neighborhood of the origin. -/
theorem pierced_triangle_frame {r b g : Loop} (m : MeridianDisk r b g) :
    ∃ (F : (ℂ × ℝ) ≃ᵃ[ℝ] R3) (s t : ℝ), 0 < s ∧ 0 < t ∧ s+t < 1 ∧ F 0 = m.center ∧
      F '' triangleRim s t = loopImage r ∧
      ∀ᶠ x in 𝓝 (0 : ℂ × ℝ), (F x ∈ loopImage b ↔ x.1 = 0) ∧ F x ∉ loopImage g := by
  obtain ⟨A,s,t,z,hs,ht,hst,hz,h0,ha,hb,hc,hu,hv⟩ := meridian_affine_frame m
  let F := meridianCoordinates.toAffineEquiv.trans A
  have hF0 : F 0 = m.center := by change A (meridianCoordinates 0) = _; rwa [map_zero]
  have imageSeg (x y : ℂ × ℝ) : F '' segment ℝ x y = segment ℝ (F x) (F y) :=
    image_segment ℝ F.toAffineMap x y
  refine ⟨F,s,t,hs,ht,hst,hF0,?_,?_⟩
  · rw [m.red]
    simp only [triangleRim,image_union,imageSeg]
    rw [show F (horizontalPoint (-s) (-t)) = m.a from ha,
      show F (horizontalPoint (1-s) (-t)) = m.b from hb,
      show F (horizontalPoint (-s) (1-t)) = m.c from hc]
  · have cl : IsClosed (m.rest ∪ loopImage g) := m.closed_rest.union (by
      rw [Submission.Lib.KirbyIsotopy.loopImage_closure]; exact isClosed_closure)
    have hD : m.center ∈ convexHull ℝ ({m.a,m.b,m.c} : Set R3) :=
      ((m.disk_inter_killed ▸ mem_singleton m.center) :
        m.center ∈ convexHull ℝ ({m.a,m.b,m.c} : Set R3) ∩ loopImage b).1
    have near := (cl.isOpen_compl.preimage F.toContinuousAffineEquiv.continuous).mem_nhds
      (show (0 : ℂ × ℝ) ∈ F ⁻¹' (m.rest ∪ loopImage g)ᶜ by
        change F 0 ∉ m.rest ∪ loopImage g
        rw [hF0]; exact Set.disjoint_left.mp m.clearance hD)
    have height : ∀ᶠ x in 𝓝 (0 : ℂ × ℝ), x.2+z ∈ Ioo (0 : ℝ) 1 :=
      (continuous_snd.add continuous_const).continuousAt (isOpen_Ioo.mem_nhds (by simpa using hz))
    filter_upwards [near,height] with x away h
    refine ⟨?_,fun mem => away (Or.inr mem)⟩
    rw [m.killed_eq,← show F (0,-z) = m.u from hu,← show F (0,1-z) = m.v from hv,← imageSeg]
    constructor
    · rintro (⟨y,seg,eq⟩ | rest)
      · obtain rfl := F.injective eq
        obtain ⟨a,b,_,_,_,eq⟩ := seg
        rw [← eq]; simp
      · exact False.elim (away (Or.inl rest))
    · intro hx
      left
      refine ⟨x,?_,rfl⟩
      rw [segment_eq_image_lineMap]
      refine ⟨x.2+z,⟨h.1.le,h.2.le⟩,?_⟩
      rw [AffineMap.lineMap_apply_module']
      apply Prod.ext
      · simp [hx]
      · change (x.2+z)*((1-z)- -z) + -z = x.2
        ring

/-- Away from its original vertices a rational loop keeps its exact local
image under sufficiently small convolution of its standard edge clock. -/
theorem loop_mollify_germ {p : Loop} (simple : Simple p) (c : R3) (off : c ∉ p.map realPoint) :
    ∃ ε > 0, ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ ε →
      ∀ x ∈ ball c ε, x ∈ range (mollify φ (loopClock p)) ↔ x ∈ loopImage p := by
  let P : PLKnot := ⟨p.map realPoint,by simpa using simple.1⟩
  have hP := (Submission.Lib.KirbyRealization.simple_iff_rationalSimple (P := P) rfl).mpr simple
  have eq : loopClock p = Submission.Lib.KnotMotion.parameter P := by
    funext a; simp [loopClock,Submission.Lib.KnotMotion.parameter,P,period]
  rw [eq,loopImage_eq (P := P) rfl]
  exact polygon_mollify_germ P hP c off

/-- A single physical meridian frame and a single spatial ball work for every
sufficiently small common mollification of the two attaching polygons. -/
theorem rounded_piercing_frame {r b g : Loop} (valid : Diagram.Valid ⟨r,b,g⟩)
    (cancel : Cancels r b g) (m : MeridianDisk r b g) :
    ∃ (F : (ℂ × ℝ) ≃ᵃ[ℝ] R3) (s t : ℝ), 0 < s ∧ 0 < t ∧ s+t < 1 ∧ F 0 = m.center ∧
      F '' triangleRim s t = loopImage r ∧ ∃ ρ > 0, ∃ δ > 0,
      ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ δ → ∀ x ∈ ball (0 : ℂ × ℝ) ρ,
        (F x ∈ range (mollify φ (loopClock b)) ↔ x.1 = 0) ∧
        F x ∉ range (mollify φ (loopClock g)) := by
  obtain ⟨F,s,t,hs,ht,hst,center,rim,axis⟩ := pierced_triangle_frame m
  obtain ⟨offB,offG⟩ := piercing_off_vertices m cancel
  obtain ⟨d,hd,B⟩ := loop_mollify_germ valid.2.1 m.center offB
  obtain ⟨e,he,G⟩ := loop_mollify_germ valid.2.2.1 m.center offG
  let δ := min d e
  have hδ := lt_min hd he
  have room : F ⁻¹' ball m.center δ ∈ 𝓝 (0 : ℂ × ℝ) :=
    F.toContinuousAffineEquiv.continuous.continuousAt.preimage_mem_nhds
      (center ▸ ball_mem_nhds m.center hδ)
  obtain ⟨ρ,hρ,covered⟩ := Metric.mem_nhds_iff.mp (inter_mem axis room)
  refine ⟨F,s,t,hs,ht,hst,center,rim,ρ,hρ,δ,hδ,?_⟩
  intro φ hφ x hx
  obtain ⟨hit,near⟩ := covered hx
  exact ⟨(B φ (hφ.trans (min_le_left ..)) (F x) (ball_subset_ball (min_le_left ..) near)).trans hit.1,
    fun y => hit.2 ((G φ (hφ.trans (min_le_right ..)) (F x) (ball_subset_ball (min_le_right ..) near)).mp y)⟩

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
