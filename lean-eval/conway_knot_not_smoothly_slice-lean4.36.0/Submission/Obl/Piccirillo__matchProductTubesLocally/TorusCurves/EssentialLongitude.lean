-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/EssentialLongitude.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.JordanDisks
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.EssentialMeridian

/-! Straighten the longitude product of an essential embedded meridian loop. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves

open Set Metric Function Topology Submission.Lib.SquareTubeGeometry Submission.Lib.TorusRegions

theorem double_disk :
    (Homeomorph.smulOfNeZero (2 : ℝ) (by norm_num) : Plane ≃ₜ Plane) '' closedBall 0 1 =
      closedBall 0 2 := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    rw [mem_closedBall_zero_iff] at hz ⊢
    change ‖(2 : ℝ) • z‖ ≤ 2
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  · intro hx
    rw [mem_closedBall_zero_iff] at hx
    refine ⟨(1 / 2 : ℝ) • x,mem_closedBall_zero_iff.mpr ?_,?_⟩
    · rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      linarith
    · change (2 : ℝ) • ((1/2 : ℝ) • x) = x
      norm_num [smul_smul]

/-- Nested planar disk products suffice to straighten an arbitrary simple essential
meridian loop times the longitude, preserving both ends of the cylinder. -/
theorem straighten_essential_longitude_of_products
    (products : ∀ p n : Plane ≃ₜ Plane, p '' closedBall 0 1 ⊆ interior (n '' closedBall 0 1) →
      HasBoundaryProduct (p '' closedBall 0 1) (n '' closedBall 0 1))
    (w : C(Square,MeridianAnnulus)) (wi : Injective w) (wn : ¬ w.Nullhomotopic)
    (wh : ∀ z, (w z).1.val ∈ Ioo (0 : ℝ) 1) :
    ∃ (g : Cylinder ≃ₜ Cylinder) (c : unitInterval), 0 < c ∧ c < 1 ∧
      g '' face 0 = face 0 ∧ g '' face 1 = face 1 ∧
      g '' face c = longitudeSurface (range (fun z => meridianPoint (w z))) := by
  let f : C(Square,Plane) := ⟨fun z => meridianPoint (w z),continuous_meridianPoint.comp w.continuous⟩
  obtain ⟨e,he⟩ := planar_jordan f (meridianPoint_injective.comp wi)
  let D := e '' closedBall (0:Plane) 1
  have inner : meridianDisk 1 ⊆ interior D := (essential_meridian_bounds w wn wh e he).1
  have outer : D ⊆ ball 0 2 := (essential_meridian_bounds w wn wh e he).2
  have pin := products (Homeomorph.refl Plane) e (by simpa using inner)
  have pout := products e (Homeomorph.smulOfNeZero (2:ℝ) (by norm_num)) (by
    rw [double_disk,interior_closedBall _ (by norm_num)]
    exact outer)
  rw [double_disk] at pout
  have fr : frontier D = range f := by
    rw [show D = e '' closedBall 0 1 from rfl,←e.image_frontier,frontier_closedBall _ one_ne_zero,he]
  exact fr ▸ straighten_longitude ((isCompact_closedBall _ _).image e.continuous).isClosed
    inner (outer.trans ball_subset_closedBall) (by simpa using pin) pout

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves
