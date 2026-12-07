import Mathlib
import ChallengeDeps
import Submission.Lib.ContactMonopole
import Submission.Lib.FramedMonopole
import Submission.Lib.MonopoleVortices
import Submission.Obl.Weinstein__hessianSpectralWindows
import Submission.Obl.Weinstein__framedPrimitivePairing.Stokes
import Submission.Obl.Weinstein__chargeBoundInFixedGrading.BoundedPotential
import Submission.Obl.Weinstein__chargeBoundInFixedGrading.GaugeTransport
import Submission.Obl.Weinstein__spinorCouplingGradingDifference
import Submission.Obl.Weinstein__abelianDiracGradingAsymptotic

/-! # The adjusted Chern–Simons charge at a fixed Hessian grading -/

open Submission.Lib.FramedMonopole
open Submission.Obl.Weinstein__chargeBoundInFixedGrading
open Submission.Obl.Weinstein__framedPrimitivePairing (framed_volume_finite pairing_primitive_eq)

private theorem abs_le_of_approx {x y δ : ℝ} (h : |x-y| ≤ δ) : |x| ≤ δ + |y| :=
  calc
    |x| = |x-y+y| := by rw [sub_add_cancel]
    _ ≤ |x-y| + |y| := abs_add_le ..
    _ ≤ δ + |y| := add_le_add_left h _

theorem Submission.Weinstein.chargeBoundInFixedGrading : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ENat) : WithTop ENat) M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] (a : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (c : Submission.Lib.ContactMonopole.BoxCover I M) (g : Submission.Lib.FramedMonopole.Background a c) (h : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (L D : ℝ) (d : ℤ), 1 ≤ L → ∃ T K p : ℝ, p < 2 ∧ ∀ (r : ℝ) (u : Submission.Lib.FramedMonopole.Configuration I M), T ≤ r → 1 ≤ r → Submission.Lib.FramedMonopole.Solves g h r u → Submission.Lib.FramedMonopole.Pointwise g L r u → Submission.Lib.FramedMonopole.HasGrading g r u d → (∀ (i : Fin c.size) (j : Fin 3) (x : Submission.Lib.MonopoleVortices.BoxSpace), x ∈ Submission.Lib.MonopoleVortices.box → ∀ v : Submission.Lib.MonopoleVortices.BoxSpace, |fderiv ℝ (fun y => Submission.Lib.FramedMonopole.moment j (u.spinor (c.chart i y))) x v| ≤ D * Real.sqrt r * ‖v‖) → |Submission.Lib.FramedMonopole.charge g h u| ≤ K * r ^ p := by
  intro E _ _ _ H _ I M _ _ _ _ _ _ _ _ _ _ a c g h L D d hL
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let : MeasureTheory.IsFiniteMeasure g.vol := framed_volume_finite g
  obtain ⟨B,hB,hfield⟩ := magnetic_and_perturbation_bounds g h hL
  obtain ⟨J,hJ,hderiv⟩ := magnetic_derivative_bound g h D
  obtain ⟨U,hU,hgauge⟩ := bounded_potential_of_magnetic c g.frame (zero_le_one.trans hB)
  obtain ⟨S,hS,hcoupling⟩ := Submission.Weinstein.spinorCouplingGradingDifference E H I M a c g h L hL
  obtain ⟨T,b,C,q,_,hC,hq,hasymp⟩ := Submission.Weinstein.abelianDiracGradingAsymptotic
    E H I M a c g U B J hU (zero_le_one.trans hB) hJ
  let p := max (3 / 2 : ℝ) q
  refine ⟨T, B + C + |b| * (S + |(d : ℝ)|), p, max_lt (by norm_num) hq, ?_⟩
  intro r u ht hr hsol hpoint hd hmom
  obtain ⟨hmag,hpert⟩ := hfield r u hr hsol hpoint
  obtain ⟨k,hk⟩ := exists_zero_spinor_grading g r u.potential u.curvature
  have hdiff := hcoupling r u d k hr hsol hpoint hd hk
  obtain ⟨P,z,hz,hPF,hP⟩ := hgauge r u.potential u.curvature hr hsol.2.1 hmag
  have hkP := zero_spinor_grading_of_gauge g r hz hk
  have hcs := hasymp r P u.curvature k ht hr hPF hP hmag (hderiv r u hr hsol hmom) hkP
  rw [pairing_primitive_eq g hsol.2.1 hPF] at hpert
  have hlinear : r ≤ r ^ p := by
    have hp₁ : 1 ≤ p := (by norm_num : (1 : ℝ) ≤ 3 / 2).trans (le_max_left ..)
    simpa using Real.rpow_le_rpow_of_exponent_le hr hp₁
  have hthree : r ^ (3 / 2 : ℝ) ≤ r ^ p := Real.rpow_le_rpow_of_exponent_le hr (le_max_left ..)
  have hqpow : r ^ q ≤ r ^ p := Real.rpow_le_rpow_of_exponent_le hr (le_max_right ..)
  have hkbound : |(k : ℝ)| ≤ (S + |(d : ℝ)|) * r ^ p := calc
    _ ≤ S * r ^ (3 / 2 : ℝ) + |(d : ℝ)| := abs_le_of_approx hdiff
    _ ≤ S * r ^ p + |(d : ℝ)| * r ^ p := add_le_add (mul_le_mul_of_nonneg_left hthree hS)
      (le_mul_of_one_le_right (abs_nonneg _) (hr.trans hlinear))
    _ = _ := (add_mul ..).symm
  have hraw := abs_le_of_approx hcs
  rw [abs_mul] at hraw
  calc
    |charge g h u| ≤ B * r + (C * r ^ q + |b| * |(k : ℝ)|) :=
      (abs_le_of_approx hpert).trans (add_le_add_right hraw _)
    _ ≤ B * r ^ p + (C * r ^ p + |b| * ((S + |(d : ℝ)|) * r ^ p)) :=
      add_le_add (mul_le_mul_of_nonneg_left hlinear (zero_le_one.trans hB))
        (add_le_add (mul_le_mul_of_nonneg_left hqpow hC)
          (mul_le_mul_of_nonneg_left hkbound (abs_nonneg _)))
    _ = _ := by ring
