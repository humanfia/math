import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CutoffDomain

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, CutoffIntegrable.lean. -/

/-!
# Absolute integrability of each Cartesian cutoff error

On the compact regular core the error is the derivative of the smooth
scalar cutoff contracted against the continuous graph coefficients. Off
that core one cutoff factor is locally zero.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels

open Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder
open Submission.Lib.CubicalGraphStokes Submission.Lib.GraphCutoffFlux
open CylinderSector Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

def cutoffErrorDensity {n : ℕ} (A : Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ)
    (χ : ℕ → Coord (n+1) → ℝ) (m : ℕ) (x : Coord (n+1)) : ℝ :=
  extDeriv (fun y ↦ χ m y • A y) x coordinateFrame

theorem integralCutoffError_eq {n : ℕ} (D : Set (Coord (n+1)))
    (A : Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ) (χ : ℕ → Coord (n+1) → ℝ) (m : ℕ) :
    integralCutoffError D A χ m = ∫ x in D, |cutoffErrorDensity A χ m x| := rfl

theorem cutoffErrorDensity_eq_flux {n : ℕ} {A : Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ}
    {χ : ℕ → Coord (n+1) → ℝ} {m : ℕ} {x : Coord (n+1)} (hχ : DifferentiableAt ℝ (χ m) x)
    (hA : DifferentiableAt ℝ A x) (hz : extDeriv A x = 0) :
    cutoffErrorDensity A χ m x = normalFlux (χ m) (normalCoefficients A) x := by
  simp [cutoffErrorDensity,extDeriv_cutoff_apply hχ hA,hz]

theorem cutoffErrorDensity_zero {n : ℕ} {A : Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ}
    {χ : ℕ → Coord (n+1) → ℝ} {m : ℕ} {x : Coord (n+1)} (hχ : DifferentiableAt ℝ (χ m) x)
    (hA : DifferentiableAt ℝ A x) (hz : extDeriv A x = 0) (he : A x = 0) : cutoffErrorDensity A χ m x = 0 := by
  rw [cutoffErrorDensity_eq_flux hχ hA hz]
  simp [normalFlux,normalCoefficients,he]

private theorem flux_continuousAt {n : ℕ} {χ : Coord (n+1) → ℝ}
    {A : Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ} {x : Coord (n+1)}
    (hχ : ContDiffAt ℝ ∞ χ x) (hA : ContinuousAt A x) : ContinuousAt (normalFlux χ (normalCoefficients A)) x := by
  unfold normalFlux
  apply tendsto_finsetSum
  intro i _
  exact (((hχ.fderiv_right (m := ∞) (by simp)).continuousAt.clm_apply continuousAt_const).mul
    (continuousAt_const.mul ((ContinuousAlternatingMap.apply ℝ _ ℝ (i.removeNth coordinateFrame)).continuous.continuousAt.comp hA)))

variable {p q : SmoothLoop} {H : SmoothFamily p q} {u : Propagator p} {v : Propagator q}

theorem closed_cylinderGraph_of_regular {A : ThreeForm (ℝ × PolarChart)} (hA : PolarFormSmooth A)
    (hc : PairFormClosed A) {x : Coord 19} (hx : x ∈ closedCylinder) :
    DifferentiableAt ℝ (cylinderGraphForm A cylinderEdge) x ∧ extDeriv (cylinderGraphForm A cylinderEdge) x = 0 :=
  graphForm_closed_of_regular hA hc cylinderEdge (fun e ↦ (smooth_cylinderEdge e).contDiffAt)
    (fun e ↦ ⟨hx.1,hx.2.1,hx.2.2.ne (endpoints_distinct e)⟩)

theorem closed_cylinderGraph (w : Extension H u v) {x : Coord 19} (hx : x ∈ closedCylinder) :
    DifferentiableAt ℝ (cylinderGraphForm w.form cylinderEdge) x ∧ extDeriv (cylinderGraphForm w.form cylinderEdge) x = 0 :=
  closed_cylinderGraph_of_regular w.smooth w.closed hx

/-- The absolute integral of the error exists for each member of the
sequence, including arbitrary global cutoffs with the specified values
on distinct physical configurations. -/
theorem integrableOn_signedCutoffError_of_regular {η : ThreeForm (ℝ × PolarChart)} (hη : PolarFormSmooth η)
    (hc : PairFormClosed η) {χ : ℕ → Coord 19 → ℝ}
    (hχ : CylinderCutoffSpec χ) (m : ℕ) :
    IntegrableOn (cutoffErrorDensity (n := 18) (cylinderGraphForm η cylinderEdge) χ m) openCylinder := by
  let A := cylinderGraphForm η cylinderEdge
  let g (x : Coord 19) := normalFlux (plainCutoff m) (normalCoefficients A) x
  obtain ⟨K,hK,hreg,hcover⟩ := exists_regular_core _ (Real.exp_pos (-(m:ℝ)))
  have hg : ContinuousOn g K := fun x hx ↦
    (flux_continuousAt (smoothAt_plainCutoff m (hreg hx)) (closed_cylinderGraph_of_regular hη hc (hreg hx)).1.continuousAt).continuousWithinAt
  have hi := ((hg.integrableOn_compact (μ := volume) hK).integrable_indicator hK.measurableSet).integrableOn (s := openCylinder)
  apply hi.congr_fun _ isOpen_openCylinder.measurableSet
  intro x hx
  have hadm := openCylinder_subset hx
  have hA := closed_cylinderGraph_of_regular hη hc hadm
  change K.indicator g x = cutoffErrorDensity (n := 18) A χ m x
  rw [cutoffErrorDensity_eq_flux (n := 18) (A := A) (hχ.differentiable m x hx) hA.1 hA.2]
  by_cases hxin : x ∈ K
  · rw [indicator_of_mem hxin]
    dsimp only [g,normalFlux]
    rw [(cutoff_eventually_plain hχ m hx).fderiv_eq]
  · rw [indicator_of_notMem hxin]
    have hnot : ¬ ∀ j, Real.exp (-(m:ℝ)) ≤ cylinderScale j x := fun hh ↦ hxin (hcover x hx hh)
    push Not at hnot
    obtain ⟨j,hj⟩ := hnot
    have he := (cutoff_eventually_zero hχ m hx j hj).fderiv_eq (𝕜 := ℝ)
    simp [normalFlux,he]

theorem integrableOn_cutoffErrorDensity_of_regular {η : ThreeForm (ℝ × PolarChart)} (hη : PolarFormSmooth η)
    (hc : PairFormClosed η) {χ : ℕ → Coord 19 → ℝ}
    (hχ : CylinderCutoffSpec χ) (m : ℕ) :
    IntegrableOn (fun x ↦ |cutoffErrorDensity (n := 18) (cylinderGraphForm η cylinderEdge) χ m x|) openCylinder :=
  (integrableOn_signedCutoffError_of_regular hη hc hχ m).abs

theorem integrableOn_cutoffErrorDensity (w : Extension H u v) {χ : ℕ → Coord 19 → ℝ}
    (hχ : CylinderCutoffSpec χ) (m : ℕ) :
    IntegrableOn (fun x ↦ |cutoffErrorDensity (n := 18) (cylinderGraphForm w.form cylinderEdge) χ m x|) openCylinder :=
  integrableOn_cutoffErrorDensity_of_regular w.smooth w.closed hχ m

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
