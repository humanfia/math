-- Adapted from this LOT tree, o060 at f6e9829, TrialColumns.lean.
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.PhysicalCoulombGrading
import Submission.Lib.CoulombTrialData

/-! # Physical representatives of the frozen trial columns and the phase slice -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialColumns

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.CoulombTrialData
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction
  (onSmooth scalarBlock referenceConfig reference_solves)
open VariationHilbert HessianGradient MorseIndex GaugeInertia CoulombGrading
open Set Module MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock

/-- The start of the grading path is independent of the trial configuration. -/
theorem reference_eq (r : ℝ) : operator g hu r 0 = (D).op := by
  ext1 v
  apply field_injective g
  funext x
  change field g (operator g hu r 0 v) x = field g (operator g (reference_solves g 0).1 0 1 v) x
  rw [operator_field,operator_field,hessian_of_coefficients,hessian_of_coefficients]
  have hz : g.frame.components (0 : OneForm I (M := M)) x = 0 := funext fun _ => rfl
  simp [coefficients,referenceConfig,hz]

omit [FiniteDimensional ℝ E] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless] in
private theorem scalar_zero (v : Domain g) : S v = 0 ↔ ∀ x, (field g v x).2.2 = 0 := by
  constructor
  · intro h x
    exact congrArg (fun w : Domain g => (field g w x).2.2) h
  · intro h
    apply field_injective g
    funext x
    change ((0 : Fin 3 → ℝ),(0 : Spinor),(field g v x).2.2) = (0,0,0)
    rw [h]

private theorem divergence_zero (v : Domain g) :
    S ((D).op v) = 0 ↔ ∀ x, g.frame.divergence (fun y => (field g v y).1) x = 0 := by
  rw [scalar_zero]
  change (∀ x, (field g (operator g (reference_solves g 0).1 0 1 v) x).2.2 = 0) ↔ _
  simp only [CoulombAction.reference_rows]

include hu in
/-- The pointwise smooth spectral span with zero scalar and divergence
is exactly the image of the ordinary finite spatial Coulomb window. -/
theorem columns_image (r : ℝ) (k : ℕ) :
    ((spatialSpace D S k).map (field g) : Set (M → Variation)) = columns g r u k := by
  let J : Set ℝ := {z | |z| ≤ k}
  have bandEq : (space D k).map (field g) = SpectralBands.band g r u 0 J := by
    rw [← VariationHilbert.band_map g hu,reference_eq g hu]
    rfl
  ext f
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨hb,hs,hd⟩ := (mem_spatialSpace D S k v).mp hv
    refine ⟨?_,(scalar_zero g v).mp hs,(divergence_zero g v).mp hd⟩
    change field g v ∈ SpectralBands.band g r u 0 J
    rw [← bandEq]
    exact ⟨v,hb,rfl⟩
  · rintro ⟨hb,hs,hd⟩
    change f ∈ SpectralBands.band g r u 0 J at hb
    rw [← bandEq] at hb
    obtain ⟨v,hv,rfl⟩ := hb
    exact ⟨v,(mem_spatialSpace D S k v).mpr ⟨hv,(scalar_zero g v).mpr hs,(divergence_zero g v).mpr hd⟩,rfl⟩

/-- The infinitesimal scalar action before any physical rescaling of the spinor. -/
def rawPhase : Domain g := by
  let L : Spinor →L[ℝ] Spinor := Complex.I • ContinuousLinearMap.id ℝ Spinor
  have hi : ContMDiff I 𝓘(ℝ,Spinor) ∞ (fun x => Complex.I • u.spinor x) := L.contDiff.contMDiff.comp hu
  exact ofSmooth g ((contMDiff_const (c := (0 : Fin 3 → ℝ))).prodMk_space
    (hi.prodMk_space (contMDiff_const (c := (0 : ℝ)))))

omit [T2Space M] [I.Boundaryless] in
theorem phase_pair (v : Domain g) :
    ⟪v,rawPhase g hu⟫ = ∫ x, realPair (Complex.I • u.spinor x) (field g v x).2.1 ∂g.vol := by
  rw [real_inner_comm,inner_eq]
  apply integral_congr_ae (.of_forall fun x => ?_)
  rw [SpectralBands.fiberPair_apply]
  change variationPair ((0 : Fin 3 → ℝ),Complex.I • u.spinor x,(0 : ℝ)) (field g v x) = _
  simp [variationPair]

/-- The phase equation written as a physical integral cuts out precisely
the finite transverse window inside the field representatives. -/
theorem transverse_image (r : ℝ) (k : ℕ) :
    ((transverseSpace D S (rawPhase g hu) k).map (field g) : Set (M → Variation)) =
      {v ∈ columns g r u k | (∫ x, realPair (Complex.I • u.spinor x) (v x).2.1 ∂g.vol) = 0} := by
  ext f
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨hs,hp⟩ := (mem_transverseSpace D S _ k v).mp hv
    refine ⟨?_,(phase_pair g hu v) ▸ hp⟩
    rw [← columns_image g hu]
    exact ⟨v,hs,rfl⟩
  · rintro ⟨hs,hp⟩
    rw [← columns_image g hu] at hs
    obtain ⟨v,hv,rfl⟩ := hs
    exact ⟨v,(mem_transverseSpace D S _ k v).mpr ⟨hv,(phase_pair g hu v).trans hp⟩,rfl⟩

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialColumns
