-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/TriangulatedSurfaceSpheres/RadialDisk.lean.
-- Adapted from: here:o022
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.PlaneFacts
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.GlueDiskArcs

open Submission.Lib.LiftedPolyhedra Submission.Lib.LiftedPolyhedra.MarkedWeights

open Set Function Topology Metric
open LeanEval.Topology.ClassificationOfSurfaces

open Submission.Lib
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.DiskRegions

private theorem scaled_circle_eq {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) {a b : Circle} :
    r • (a:ℂ) = s • (b:ℂ) ↔ r = s ∧ (r = 0 ∨ a = b) := by
  constructor
  · intro h
    have eq : r = s := by
      simpa [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,abs_of_nonneg hs] using congrArg norm h
    subst s
    exact ⟨rfl,or_iff_not_imp_left.mpr (fun hn => Circle.ext (smul_right_injective ℂ hn h))⟩
  · rintro ⟨rfl,rfl | rfl⟩ <;> simp

private theorem polar_exists (x : ℂ) : ∃ a : Circle, ‖x‖ • (a:ℂ) = x := by
  by_cases h : x = 0
  · exact ⟨1,by simp [h]⟩
  · refine ⟨Circle.direction x h,?_⟩
    rw [Complex.real_smul,Circle.coe_direction,mul_div_cancel₀ x (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))]

/-- The polar parametrization characterizes a closed disk in any Hausdorff
space. At radius zero the entire circle of directions represents one point. -/
theorem disk_of_polar {X : Type} [TopologicalSpace X] [T2Space X] (F : unitInterval × Circle → X)
    (cf : Continuous F)
    (fib : ∀ a b : unitInterval × Circle, F a = F b ↔ a.1 = b.1 ∧ (a.1 = 0 ∨ a.2 = b.2)) :
    IsDiskRegion (range F) := by
  let p (z : unitInterval × Circle) : ModelDisk := ⟨(z.1:ℝ) • (z.2:ℂ),by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg z.1.property.1]
    simpa using z.1.property.2⟩
  have cp : Continuous p := ((continuous_subtype_val.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  have sp : Surjective p := by
    intro z
    obtain ⟨a,ha⟩ := polar_exists z.val
    have hz : ‖z.val‖ ≤ 1 := by simpa only [dist_zero_right] using (show dist z.val 0 ≤ 1 from z.property)
    exact ⟨(⟨‖z.val‖,norm_nonneg _,hz⟩,a),Subtype.ext ha⟩
  obtain ⟨e,_⟩ := common_quotient p (rangeFactorization F) cp cf.rangeFactorization sp
    rangeFactorization_surjective (fun a b => by
      rw [Subtype.ext_iff,Subtype.ext_iff]
      change ((a.1:ℝ) • (a.2:ℂ) = (b.1:ℝ) • (b.2:ℂ)) ↔ F a = F b
      rw [scaled_circle_eq a.1.property.1 b.1.property.1, fib a b]
      simp only [Subtype.ext_iff]; rfl)
  exact ⟨e⟩

/-- The unit sublevel of a continuous, positive, positively homogeneous
function on the plane is an embedded disk. Convexity is unnecessary. -/
theorem disk_of_homogeneous (q : ℂ → ℝ) (cq : Continuous q) (pos : ∀ z : Circle, 0 < q z)
    (scale : ∀ (r : ℝ) (z : ℂ), 0 ≤ r → q (r • z) = r * q z) :
    IsDiskRegion {z | q z ≤ 1} := by
  let radial (z : unitInterval × Circle) : ℂ := ((z.1:ℝ)/q z.2) • (z.2:ℂ)
  have cr : Continuous radial := ((continuous_subtype_val.comp continuous_fst).div
    (cq.comp (continuous_subtype_val.comp continuous_snd)) (fun z => (pos z.2).ne')).smul
      (continuous_subtype_val.comp continuous_snd)
  have law (z : unitInterval × Circle) : q (radial z) = z.1 := by
    change q (((z.1:ℝ)/q z.2) • (z.2:ℂ)) = (z.1:ℝ)
    rw [scale _ _ (div_nonneg z.1.property.1 (pos _).le),div_mul_cancel₀ _ (pos _).ne']
  have eq : range radial = {z | q z ≤ 1} := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact (law z).trans_le z.1.property.2
    · intro hx
      obtain ⟨a,ha⟩ := polar_exists x
      have hh := scale ‖x‖ (a:ℂ) (norm_nonneg _)
      rw [ha] at hh
      let t : unitInterval := ⟨q x,hh ▸ mul_nonneg (norm_nonneg _) (pos _).le,hx⟩
      refine ⟨(t,a),?_⟩
      change (q x/q a) • (a:ℂ) = x
      rwa [hh,mul_div_cancel_right₀ _ (pos _).ne']
  rw [← eq]
  apply disk_of_polar radial cr
  intro a b
  constructor
  · intro h
    have t : a.1 = b.1 := Subtype.ext ((law a).symm.trans ((congrArg q h).trans (law b)))
    refine ⟨t,or_iff_not_imp_left.mpr (fun hn => ?_)⟩
    have ne : (a.1:ℝ) ≠ 0 := fun he => hn (Subtype.ext he)
    exact ((scaled_circle_eq (div_nonneg a.1.property.1 (pos _).le)
      (div_nonneg b.1.property.1 (pos _).le)).mp h).2.resolve_left (div_ne_zero ne (pos _).ne')
  · rintro ⟨ht,hz|ha⟩
    · have hz' : b.1 = 0 := ht.symm.trans hz
      simp [radial,hz,hz']
    · exact congrArg radial (Prod.ext ht ha)

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.DiskRegions
