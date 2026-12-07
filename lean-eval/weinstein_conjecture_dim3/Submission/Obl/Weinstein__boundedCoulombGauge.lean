import Mathlib
import ChallengeDeps
import Submission.Lib.ContactMonopole
import Submission.Lib.FramedMonopole
import Submission.Lib.MonopoleCoulomb
import Submission.Obl.Weinstein__boundedCoulombGauge.CoulombEstimate
import Submission.Obl.Weinstein__boundedCoulombGauge.FrameBounds
import Submission.Obl.Weinstein__boundedCoulombGauge.Phase


/-! # A uniformly bounded Coulomb representative

The first phase reduces the chart potentials using local gauges with compatible
integral periods. A second, globally exact correction removes the divergence.
Orthogonality to exact forms makes the squared norm decrease at this step.
-/

open Submission.Obl.Weinstein__boundedCoulombGauge
open MeasureTheory Set
open scoped Manifold ContDiff

theorem Submission.Weinstein.boundedCoulombGauge : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ENat) : WithTop ENat) M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] (a : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (c : Submission.Lib.ContactMonopole.BoxCover I M) (g : Submission.Lib.FramedMonopole.Background a c) (R : ℝ), ∃ A : ℝ, ∀ w : Submission.Lib.FramedMonopole.Configuration I M, LeanEval.Geometry.WeinsteinConjecture3DProblem.IsExteriorDerivative I w.potential w.curvature → (∀ x j, |g.frame.magnetic w.curvature x j| ≤ R) → ∃ v : Submission.Lib.FramedMonopole.Configuration I M, Submission.Lib.MonopoleCoulomb.PhaseRelated w v ∧ (∀ x, g.frame.divergence (g.frame.components v.potential) x = 0) ∧ MeasureTheory.integral g.vol (fun x => ∑ j : Fin 3, (g.frame.components v.potential x j) ^ 2) ≤ A := by
  intro E _ _ _ H _ I M _ _ _ _ _ _ _ _ _ _ a c g R
  obtain ⟨B,hB,J,hJ,hcurv⟩ := chart_curvature_bounds c g.frame R
  obtain ⟨C,hC,hgauge⟩ := exists_bounded_unitary_gauge c
  obtain ⟨K,hK,hcomp⟩ := primitive_components_bound c g.frame
  let L := C * (1 + B^(2/3:ℝ) * J^(1/3:ℝ))
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let _ := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  refine ⟨g.vol.real univ * (3 * (L*K)^2), ?_⟩
  intro w hw hmag
  obtain ⟨Q,z,hlog,_,hQ⟩ := hgauge w.potential w.curvature B J hB hJ hw (hcurv _ _ hw hmag)
  have bound := hcomp Q L hL hQ
  have energy : CoulombGauge.formEnergy g (g.frame.components Q) ≤
      g.vol.real univ * (3 * (L*K)^2) := by
    calc
      _ ≤ ∫ _ : M, 3 * (L*K)^2 ∂g.vol := by
        apply integral_mono_of_nonneg (.of_forall fun x => Finset.sum_nonneg fun j _ => sq_nonneg _)
          (integrable_const _)
        apply Filter.Eventually.of_forall
        intro x
        calc
          _ ≤ ∑ _ : Fin 3, (L*K)^2 := Finset.sum_le_sum fun j _ =>
            sq_le_sq.mpr ((bound x j).trans (le_abs_self _))
          _ = _ := by simp
      _ = _ := by rw [integral_const, smul_eq_mul]
  obtain ⟨φ,hφ,hd⟩ := CoulombGauge.coulomb_potential g Q
  obtain ⟨v,hv,hpot⟩ := configuration_of_logs w _ (hlog.add_exact hφ)
  have eq (x : M) (j : Fin 3) :
      g.frame.components v.potential x j = g.frame.components Q x j + g.frame.deriv j φ x := by
    rw [hpot]
    rfl
  have div (x : M) : g.frame.divergence (g.frame.components v.potential) x = 0 := by
    rw [funext fun y => funext (eq y)]
    exact hd x
  refine ⟨v,hv,div,?_⟩
  have horth := CoulombGauge.energy_identity g
    (fun j => Submission.Lib.ReebFlow.contMDiff_oneForm_apply v.potential (g.frame.vec j)) div hφ eq
  apply le_trans _ energy
  rw [horth]
  exact le_add_of_nonneg_right (integral_nonneg fun x => Finset.sum_nonneg fun j _ => sq_nonneg _)
