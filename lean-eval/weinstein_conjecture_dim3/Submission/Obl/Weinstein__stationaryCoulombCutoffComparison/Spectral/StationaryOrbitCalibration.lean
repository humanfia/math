-- Adapted from this LOT tree, o060/x0158 at c53a4e5, StationaryOrbitCalibration.lean.
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialOrbitBand
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.DegenerateOrbitBand
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.ReducibleOrbitBand

/-! # Stationary grading comparisons for all raw trials near one gauge orbit -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialGauge

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.CoulombTrialData
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.EndpointGrade (coefficientDistance)
open VariationHilbert CoulombNullity TrialColumns
open Filter
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  [ConnectedSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {h : OneForm I (M := M)} {r : ℝ} {u : Configuration I M} (sol : Solves g h r u)

/-- Positive spinor mass excludes zero-spinor trials on an entire
coefficient neighborhood of an irreducible gauge orbit. -/
theorem irreducible_neighborhood (hr : 0 < r) (irr : ∃ x, u.spinor x ≠ 0) :
    ∃ ε > (0:ℝ), ∀ {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (_unit : ∀ x, q x * star (q x) = 1)
      {w : Configuration I M} (hw : ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor) (s : ℝ),
      coefficientDistance g (smooth hq sol.1) r hw s ≤ ε → w.spinor ≠ 0 := by
  let ψ := CoulombNullity.phase g h sol
  have hψ : 0 < ‖ψ‖ := norm_pos_iff.mpr (phase_ne_zero g h sol hr irr)
  obtain ⟨C,hC,cmp⟩ := phase_distance g
  have cx : 0 < C := zero_lt_one.trans_le hC
  let ε := ‖ψ‖/(2*C)
  have half : C*ε = ‖ψ‖/2 := by dsimp only [ε]; field_simp
  refine ⟨ε,div_pos hψ (by positivity),?_⟩
  intro q hq unit w hw s near zero
  let e := tests g hq unit
  have base : ‖Real.sqrt (2*r) • rawPhase g (smooth hq sol.1)‖ = ‖ψ‖ := by
    rw [phase g hq unit sol.1,← map_smul,e.norm_map,← scaled_phase g sol]
  have rawzero : rawPhase g hw = 0 := by
    apply field_injective g
    funext y
    change ((0:Fin 3 → ℝ),Complex.I • w.spinor y,(0:ℝ)) = (0,0,0)
    rw [zero]; simp
  have estimate := (cmp (smooth hq sol.1) r hw s).trans (mul_le_mul_of_nonneg_left near cx.le)
  rw [rawzero,smul_zero,zero_sub,norm_neg,base,half] at estimate
  exact (not_le_of_gt (half_lt_self hψ)) estimate

/-- The three grading clauses in the frozen stationary comparison, with
one radius chosen before all smooth gauges and all nearby raw trials. -/
theorem stationary_grade_band (hr : 0 < r) {j : ℤ} (grade : HasGrading g r u j)
    (window : ∃ κ > (0:ℝ), FullIndexWindow g sol κ (j-(windowRank g r u 1 1 : ℤ)) j) :
    ∃ ε > (0:ℝ), ∀ {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (_unit : ∀ x, q x * star (q x) = 1),
      ∀ᶠ k : ℕ in atTop, ∀ {w : Configuration I M} (hw : ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor) (s : ℝ),
        0 < s → coefficientDistance g (smooth hq sol.1) r hw s ≤ ε → ∀ δ : ℝ, 0 < δ → δ ≤ ε →
        ∀ z : ℤ, degreeBand g s w k δ z →
          (w.spinor = 0 → u.spinor = 0) ∧ |z-j| ≤ (windowRank g r u 1 1 : ℤ)+2 ∧
          (u.spinor ≠ 0 → inGap g r u 1 0 → z = j) := by
  obtain ⟨κ,hκ,full⟩ := window
  have nn : (0:ℤ) ≤ (windowRank g r u 1 1 : ℤ) := by positivity
  by_cases red : u.spinor = 0
  · obtain ⟨ε,hε,all⟩ := reducible_band_of_full g sol red hκ full
    refine ⟨ε,hε,?_⟩
    intro q hq unit
    filter_upwards [all hq unit] with k near w hw s _ close δ hδ small z band
    obtain ⟨lo,hi⟩ := near hw s close δ hδ small z band
    exact ⟨fun _ => red,abs_le.mpr (by omega),fun hne => (hne red).elim⟩
  have irr : ∃ x, u.spinor x ≠ 0 := by
    by_contra! zero
    exact red (funext zero)
  obtain ⟨ρ,hρ,detect⟩ := irreducible_neighborhood g sol hr irr
  by_cases reg : inGap g r u 1 0
  · obtain ⟨ε,hε,all⟩ := regular_band g sol hr irr reg grade
    refine ⟨min ρ ε,lt_min hρ hε,?_⟩
    intro q hq unit
    filter_upwards [all hq unit] with k near w hw s hs close δ hδ small z band
    have zero := detect hq unit hw s (close.trans (min_le_left ..))
    have eq := (near hw s hs (close.trans (min_le_right ..)) δ hδ (small.trans (min_le_right ..)) z).mp band
    exact ⟨fun hw0 => (zero hw0).elim,abs_le.mpr (by omega),fun _ _ => eq⟩
  · obtain ⟨ε,hε,all⟩ := irreducible_band_of_full g sol hr irr hκ full
    refine ⟨min ρ ε,lt_min hρ hε,?_⟩
    intro q hq unit
    filter_upwards [all hq unit] with k near w hw s _ close δ hδ small z band
    have zero := detect hq unit hw s (close.trans (min_le_left ..))
    obtain ⟨lo,hi⟩ := near hw s (close.trans (min_le_right ..)) δ hδ (small.trans (min_le_right ..)) z band
    exact ⟨fun hw0 => (zero hw0).elim,abs_le.mpr (by omega),fun _ hg => (reg hg).elim⟩

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialGauge
