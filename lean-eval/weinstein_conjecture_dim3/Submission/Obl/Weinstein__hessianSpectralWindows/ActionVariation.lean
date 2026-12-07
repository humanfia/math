-- Adapted from this LOT tree, o008/x0023 at cdadef8, ActionVariation.lean.
import Submission.Obl.Weinstein__hessianSpectralWindows.FramedEnergy
import Submission.Obl.Weinstein__hessianSpectralWindows.HessianPath
import Submission.Obl.Weinstein__framedPrimitivePairing.Stokes

/-! # The connection first variation of the framed critical action -/

namespace Submission.Obl.Weinstein__hessianSpectralWindows

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Obl.Weinstein__framedPrimitivePairing (framePair_continuous framed_stokes)
open MeasureTheory
open scoped Manifold ContDiff

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

/-- The exterior derivative of a one-form in the orthonormal frame is its curl. -/
theorem frame_magnetic_of_exterior (f : Frame I M) {P : OneForm I (M := M)}
    {F : TwoForm I (M := M)} (hP : IsExteriorDerivative I P F) (x : M) (j : Fin 3) :
    f.magnetic F x j = f.curl (f.components P) x j := by
  have hb := f.expand x (VectorField.mlieBracket I (⇑(f.vec (j + 1))) (⇑(f.vec (j + 2))) x)
  have h := congrArg (P x) hb
  simp only [map_sum, map_smul, smul_eq_mul] at h
  unfold Frame.magnetic Frame.curl Frame.bracket Frame.deriv Frame.components
  rw [hP, h]

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) [IsFiniteMeasure g.vol]

private abbrev density (P : OneForm I (M := M)) (F : TwoForm I (M := M)) (x : M) :=
  ∑ j, g.frame.components P x j * g.frame.magnetic F x j

private theorem density_integrable (P : OneForm I (M := M)) (F : TwoForm I (M := M)) :
    Integrable (density g P F) g.vol :=
  (framePair_continuous g.frame P F).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Real bilinearity of the pairing against a connection and its curvature. -/
theorem pairing_variation_left (P W : OneForm I (M := M)) (F : TwoForm I (M := M)) (t : ℝ) :
    pairing g (P + t • W) F = pairing g P F + t * pairing g W F := by
  have heq (x : M) : density g (P + t • W) F x = density g P F x + t * density g W F x := by
    unfold density Frame.components
    simp [add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  change (∫ x, density g (P + t • W) F x ∂g.vol) = _
  simp_rw [heq]
  rw [integral_add (density_integrable g P F) ((density_integrable g W F).const_mul t), integral_const_mul]
  rfl

theorem pairing_variation_right (P : OneForm I (M := M)) (F G : TwoForm I (M := M)) (t : ℝ) :
    pairing g P (F + t • G) = pairing g P F + t * pairing g P G := by
  have heq (x : M) : density g P (F + t • G) x = density g P F x + t * density g P G x := by
    unfold density Frame.magnetic
    simp [mul_add, mul_left_comm, Finset.sum_add_distrib, Finset.mul_sum]
  change (∫ x, density g P (F + t • G) x ∂g.vol) = _
  simp_rw [heq]
  rw [integral_add (density_integrable g P F) ((density_integrable g P G).const_mul t), integral_const_mul]
  rfl

/-- Coupling of a test connection to the three spinor moments. -/
def spinorMomentPair (W : OneForm I (M := M)) (u : Configuration I M) : ℝ :=
  ∫ x, ∑ j, g.frame.components W x j * moment j (u.spinor x) ∂g.vol

/-- The magnetic equation and the contact normalization cancel the contact terms
in the first variation of charge minus r times energy. -/
theorem critical_magnetic_variation [FiniteDimensional ℝ E] [T2Space M]
    {da H₁ G : TwoForm I (M := M)} {h W : OneForm I (M := M)} {u : Configuration I M} {r : ℝ}
    (ha : IsExteriorDerivative I a da) (hh : IsExteriorDerivative I h H₁)
    (hW : IsExteriorDerivative I W G) (hu : Solves g h r u) :
    pairing g W u.curvature + pairing g u.potential G - 2 * pairing g h G + r * pairing g a G =
      2 * r * spinorMomentPair g W u := by
  rw [framed_stokes g hu.2.1 hW, framed_stokes g hh hW, framed_stokes g ha hW]
  let X := density g W u.curvature
  let Y := density g W H₁
  let Z := density g W da
  have hpoint (x : M) : 2 * (X x - Y x) + r * Z x =
      2 * r * ∑ j, g.frame.components W x j * moment j (u.spinor x) := by
    dsimp only [X, Y, Z, density]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hu.2.2.2 x j, frame_magnetic_of_exterior _ hh, frame_magnetic_of_exterior _ ha, g.adapted]
    ring
  have hX : Integrable X g.vol := density_integrable g W u.curvature
  have hY : Integrable Y g.vol := density_integrable g W H₁
  have hZ : Integrable Z g.vol := density_integrable g W da
  calc
    _ = 2 * ((∫ x, X x ∂g.vol) - ∫ x, Y x ∂g.vol) + r * ∫ x, Z x ∂g.vol := by
      change _ + _ - 2 * _ + r * _ = 2 * (pairing g W u.curvature - pairing g W H₁) + r * pairing g W da
      ring
    _ = ∫ x, 2 * (X x - Y x) + r * Z x ∂g.vol := by
      rw [integral_add (f := fun x => 2 * (X x - Y x)) ((hX.sub hY).const_mul 2) (hZ.const_mul r), integral_const_mul,
        integral_const_mul, integral_sub hX hY]
    _ = _ := by simp_rw [hpoint]; rw [integral_const_mul]; rfl

/-- An affine variation of the connection by the test one-form W with dW = G. -/
def varyConnection (u : Configuration I M) (W : OneForm I (M := M)) (G : TwoForm I (M := M))
    (t : ℝ) : Configuration I M :=
  ⟨u.potential + t • W, u.curvature + t • G, u.spinor⟩

/-- First variation with respect to the connection, with the spinor held fixed. -/
theorem critical_charge_energy_derivative [FiniteDimensional ℝ E] [T2Space M]
    {da H₁ G : TwoForm I (M := M)} {h W : OneForm I (M := M)} {u : Configuration I M} {r : ℝ}
    (ha : IsExteriorDerivative I a da) (hh : IsExteriorDerivative I h H₁)
    (hW : IsExteriorDerivative I W G) (hu : Solves g h r u) (b : ℝ) :
    HasDerivAt (fun t => (charge g h (varyConnection u W G t) - r * energy g b (varyConnection u W G t)) / 2)
      (r * spinorMomentPair g W u) 0 := by
  have hc := critical_magnetic_variation g ha hh hW hu
  let A := (charge g h u - r * energy g b u) / 2
  let D := r * spinorMomentPair g W u
  let Q := pairing g W G / 2
  have heq (t : ℝ) : (charge g h (varyConnection u W G t) - r * energy g b (varyConnection u W G t)) / 2 =
      A + t * D + t ^ 2 * Q := by
    simp only [A, D, Q, varyConnection, charge, energy, pairing_variation_right, pairing_variation_left]
    linear_combination t / 2 * hc
  simp_rw [heq]
  simpa [D, Pi.add_def] using (((hasDerivAt_const (0 : ℝ) A).add ((hasDerivAt_id 0).mul_const D)).add
    (((hasDerivAt_id 0).pow 2).mul_const Q))

private theorem dirac_moment_identity (z s : Spinor) (B : Fin 3 → ℝ) (t : ℝ) :
    realPair (z + t • ∑ j, B j • (Complex.I • cliff j s)) s =
      realPair z s - t * ∑ j, B j * moment j s := by
  norm_num [moment, cliff, realPair, Fin.sum_univ_succ, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, smul_eq_mul]
  ring

omit [BorelSpace M] [CompactSpace M] [IsFiniteMeasure g.vol] in
/-- The terms coupling the spinor to a varied connection are precisely its three moments. -/
theorem dirac_integral_on_connection_line {h : OneForm I (M := M)} {u : Configuration I M} {r : ℝ}
    (hu : Solves g h r u) (W : OneForm I (M := M)) (G : TwoForm I (M := M)) (t : ℝ) :
    (∫ x, realPair (g.frame.dirac (g.frame.components (varyConnection u W G t).potential)
      u.spinor x) (u.spinor x) ∂g.vol) = -t * spinorMomentPair g W u := by
  have heq (x : M) : realPair (g.frame.dirac
      (g.frame.components (varyConnection u W G t).potential) u.spinor x) (u.spinor x) =
      -t * ∑ j, g.frame.components W x j * moment j (u.spinor x) := by
    change realPair (g.frame.dirac (fun y j => g.frame.components u.potential y j +
      t * g.frame.components W y j) u.spinor x) (u.spinor x) = _
    rw [frame_dirac_perturb, dirac_moment_identity, hu.2.2.1 x]
    simp [realPair]
  simp_rw [heq]
  rw [integral_const_mul]
  rfl

/-- The Chern–Simons–Dirac functional with the contact energy normalization used in the family. -/
def framedAction (h : OneForm I (M := M)) (b r : ℝ) (u : Configuration I M) : ℝ :=
  (charge g h u - r * energy g b u) / 2 + r * ∫ x,
    realPair (g.frame.dirac (g.frame.components u.potential) u.spinor x) (u.spinor x) ∂g.vol

/-- Every framed solution is stationary in every smooth connection direction. -/
theorem framed_action_connection_stationary [FiniteDimensional ℝ E] [T2Space M]
    {da H₁ G : TwoForm I (M := M)} {h W : OneForm I (M := M)} {u : Configuration I M} {r : ℝ}
    (ha : IsExteriorDerivative I a da) (hh : IsExteriorDerivative I h H₁)
    (hW : IsExteriorDerivative I W G) (hu : Solves g h r u) (b : ℝ) :
    HasDerivAt (fun t => framedAction g h b r (varyConnection u W G t)) 0 0 := by
  have h₁ := critical_charge_energy_derivative g ha hh hW hu b
  have h₂ := (((hasDerivAt_id (0 : ℝ)).neg.mul_const (spinorMomentPair g W u)).const_mul r)
  have hv (t : ℝ) : framedAction g h b r (varyConnection u W G t) =
      (charge g h (varyConnection u W G t) - r * energy g b (varyConnection u W G t)) / 2 +
        r * (-t * spinorMomentPair g W u) := by
    unfold framedAction
    rw [show (varyConnection u W G t).spinor = u.spinor from rfl, dirac_integral_on_connection_line g hu W G t]
  simp_rw [hv]
  simpa [Pi.add_def] using h₁.add h₂

end

end Submission.Obl.Weinstein__hessianSpectralWindows
