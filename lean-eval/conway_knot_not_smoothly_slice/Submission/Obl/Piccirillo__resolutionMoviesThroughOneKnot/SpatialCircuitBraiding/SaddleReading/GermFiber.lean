-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/SaddleReading/GermFiber.lean.
-- Adapted from o004/x0003 ce9c957, Submission/Obl/Piccirillo__rankOneOfSliceBraid/SaddleReading/GermFiber.lean.
-- From this LOT tree, o011/x0019, GermFiber.lean at ae59e0d (x0085).
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.ProjectiveStar
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.GermPages
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleTransfer

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleGerm

open Set Function LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open SaddleSites (FiberChart)
open scoped unitInterval
noncomputable section

private theorem mkc {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun p => (⟨f p,g p⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)

private def compose (D G : FiberChart) : FiberChart where
  move s t z := G.move s t (D.move s t z)
  cont := G.cont.comp (continuous_fst.prodMk D.cont)
  inj s t := (G.inj s t).comp (D.inj s t)
  start t z := by rw [D.start,G.start]

private def stretch (q h : ℝ) := Real.sqrt (1+(slope q h)^2)

private theorem stretch_pos (q h : ℝ) : 0 < stretch q h := by unfold stretch; positivity

private theorem coeff_pos {D : ℝ} (s : I) (hd : 0 < D) : 0 < 1-(s:ℝ)+s/D := by
  by_cases hs : (s:ℝ) = 0
  · simp [hs]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr s.2.2) (div_pos (s.2.1.lt_of_ne (Ne.symm hs)) hd)

private def cartesianChart (q ε : ℝ) (he : 0 < ε) : FiberChart where
  move s t z :=
    ⟨(1-s+s/(ε*stretch q t))*z.re+s*(2/stretch q t),
     (1-s+s/ε)*z.im⟩
  cont := by
    have hc : Continuous (fun p : (I × I) × ℂ => stretch q p.1.2) := by unfold stretch slope; fun_prop
    apply mkc <;> fun_prop (disch := first | exact fun p => (stretch_pos q p.1.2).ne' |
      exact fun p => (mul_pos he (stretch_pos q p.1.2)).ne' | exact he.ne')
  inj s t := by
    intro x y eq
    have re := add_right_cancel (congrArg Complex.re eq)
    have im := congrArg Complex.im eq
    exact Complex.ext (mul_left_cancel₀ (coeff_pos s (mul_pos he (stretch_pos q t))).ne' re)
      (mul_left_cancel₀ (coeff_pos s he).ne' im)
  start t z := by apply Complex.ext <;> simp

private def reverseProjective : FiberChart where
  move s _ z := unproject s z
  cont := by
    let f (p : (I × I) × ℂ) : ℝ × ℂ := ((p.1.1:ℝ),p.2)
    have c : Continuous f := by unfold f; fun_prop
    have pulled := unproject_cont.comp c
    exact pulled
  inj s _ := unproject_injective s
  start _ := unproject_zero

private def normalizedChart (q : ℝ) (hq : 0 < q) : FiberChart where
  move s t z := deform q s t z
  cont := by
    let f (p : (I × I) × ℂ) : I × ℝ × ℂ := (p.1.1,(p.1.2:ℝ),p.2)
    have c : Continuous f := by unfold f; fun_prop
    have pulled := (deform_cont hq).comp c
    exact pulled
  inj s t := deform_injective hq s t
  start t z := deform_zero q t z

/-- A single injective deformation of each original round torus fiber.
It removes disk compression, undoes the star projectivity, and normalizes
the two chords to the stationary pair and the standard exchange. -/
def physicalChart (q ε : ℝ) (hq : 0 < q) (he : 0 < ε) : FiberChart :=
  compose (compose (cartesianChart q ε he) reverseProjective) (normalizedChart q hq)

/-- The usual radial displacement and height, after common disk compression. -/
def physicalFiber (ε : ℝ) (p : R3) : ℂ :=
  ⟨ε*(‖(⟨p 0,p 1⟩ : ℂ)‖-2),ε*p 2⟩

private theorem radial_eq {p : R3} {q h : ℝ} (hp : 0 ≤ p 0) (hy : p 1 = p 0*slope q h) :
    ‖(⟨p 0,p 1⟩ : ℂ)‖ = p 0 * stretch q h := by
  have sq := Complex.sq_norm (⟨p 0,p 1⟩ : ℂ)
  rw [Complex.normSq_apply] at sq
  have sr : (stretch q h)^2 = 1+(slope q h)^2 := Real.sq_sqrt (by positivity)
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hp (stretch_pos _ _).le)).mp
  rw [sq,mul_pow,sr]
  change p 0 * p 0 + p 1 * p 1 = _
  rw [hy]; ring

private theorem cartesian_end {q ε h : ℝ} (he : 0 < ε) (t : I) (ht : (t:ℝ) = h) (p : R3)
    (hp : 0 ≤ p 0) (hy : p 1 = p 0*slope q h) :
    (cartesianChart q ε he).move 1 t (physicalFiber ε p) = cart p := by
  subst h
  apply Complex.ext <;> simp [cartesianChart,physicalFiber,cart,radial_eq hp hy] <;>
    field_simp [he.ne',(stretch_pos q t).ne']
  ring

theorem physical_read {q ε : ℝ} (hq : 0 < q) (he : 0 < ε) (t : I) (p : R3)
    (hp : 0 ≤ p 0) (hy : p 1 = p 0*slope q t) :
    (physicalChart q ε hq he).move 1 t (physicalFiber ε (projectiveTurn.H 1 p)) =
      flat q t (cart p) := by
  obtain ⟨w,hw,eq⟩ := projective_dilation 1 p
  have pos : 0 ≤ (projectiveTurn.H 1 p) 0 := by rw [eq]; exact mul_nonneg hw.le hp
  have yy : (projectiveTurn.H 1 p) 1 = (projectiveTurn.H 1 p) 0 * slope q t := by
    rw [eq]; change w * p 1 = w * p 0 * _; rw [hy]; ring
  change deform q 1 t (unproject 1 ((cartesianChart q ε he).move 1 t _)) = _
  rw [cartesian_end he t rfl _ pos yy,deform_one hq,show unproject 1 (cart (projectiveTurn.H 1 p)) = cart p
    from unproject_projective 1 p]

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleGerm
