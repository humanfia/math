-- Adapted from this LOT tree, o060/x0158 at 0829e7d, ReducibleOrbitBand.lean.
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialGaugeStability
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.ReducibleSpatialReplacement
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.PhaseInterlacing

/-! # Raw trial gradings in a neighborhood of a reducible gauge orbit -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialGauge

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.CoulombTrialData
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction
  (onSmooth scalarBlock reference_solves)
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.EndpointGrade (coefficientDistance)
open VariationHilbert CoulombGrading CoulombNullity GaugeInertia MorseIndex TrialColumns TrialForms
open Module Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace Classical
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  [ConnectedSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {h : OneForm I (M := M)} {r : ℝ} {u : Configuration I M} (sol : Solves g h r u)

local notation "D" => reference g
local notation "S" => onSmooth g scalarBlock

/-- Transfer a signed full-Hessian index estimate to the actual degree band
on ordinary Coulomb trial columns. The field, its constant phase, and the
defect thresholds may vary. The one radius works for every smooth gauge. -/
theorem reducible_band_of_full (red : u.spinor = 0) {lo hi : ℤ} {κ : ℝ} (hκ : 0 < κ)
    (full : ∀ {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (_unit : ∀ x, q x * star (q x) = 1),
      let B := operator g (smooth hq sol.1) r 1
      ∀ᶠ k : ℕ in atTop, ∀ L : End ℝ (space D k), L.IsSymmetric →
        (∀ v, ‖L v-compress D k B v‖ ≤ κ*(‖v‖+‖compress D k B v‖)) →
        lo ≤ below (compress D k (D).op) 0 - below L 0 ∧ below (compress D k (D).op) 0 - below L 0 ≤ hi) :
    ∃ ε > (0:ℝ), ∀ {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (_unit : ∀ x, q x * star (q x) = 1),
      ∀ᶠ k : ℕ in atTop, ∀ {w : Configuration I M} (hw : ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor) (s : ℝ),
        coefficientDistance g (smooth hq sol.1) r hw s ≤ ε → ∀ δ : ℝ, 0 < δ → δ ≤ ε →
        ∀ z : ℤ, degreeBand g s w k δ z → lo-1 ≤ z ∧ z ≤ hi+1 := by
  obtain ⟨K,hK,changeH⟩ := raw_graph_bound g sol.1 r
  have k₀ : 0 ≤ K := zero_le_one.trans hK
  have pos : 0 < 2*(K+1) := by positivity
  let ε := κ/(2*(K+1))
  have hε : 0 < ε := div_pos hκ pos
  have tol : 2*((K+1)*ε) = κ := by dsimp only [ε]; field_simp
  refine ⟨ε,hε,?_⟩
  intro q hq unit
  let sq := solves_gaugeChange g hq unit sol
  let B := operator g sq.1 r 1
  have hb : B.IsSymmetric := operator_symmetric g sq.1 r 1
  have redq : (gaugeChange hq u).spinor = 0 := by
    funext x
    change q x • u.spinor x = 0
    rw [congrFun red x]
    exact smul_zero _
  have scalarCol := reducible_scalar_column g sq redq
  have refCol := GaugeModes.scalar_orth g (reference_solves g 0)
  have square := GaugeModes.scalar_square g sq
  obtain ⟨M₀,hM,bound⟩ := path_bound g sq
  have graph := replaceSpatial_graph D S B (CoulombAction.scalar_symm g) hb (CoulombAction.scalar_idem g)
    scalarCol square (zero_le_one.trans hM) (bound 1 ⟨zero_le_one,le_rfl⟩) (ref_invariant g)
  filter_upwards [full hq unit,graph] with k indices replace w hw s close δ hδ small z band
  let C := spatialSpace D S k
  let T := transverseSpace D S (rawPhase g hw) k
  let b := below (compression (D).op C) 0
  let m := (finrank ℝ ((D).op.comp (scalarSpace D S k).subtype).range : ℤ)
  have refCount : below (compress D k (D).op) 0 = b+m :=
    reducible_index_range D S (D).op (D).symmetric (CoulombAction.scalar_symm g) (CoulombAction.scalar_idem g)
      refCol k (ref_invariant g k) (fun _ _ => rfl) (GaugeModes.scalar_square g (reference_solves g 0))
  let H := operator g hw s 1
  have near (v : Domain g) : ‖H v-B v‖ ≤ K*ε*(‖v‖+‖B v‖) :=
    (changeH hq unit hw s v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left close k₀)
      (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  have counts (σ : ℝ) (shift : |σ| ≤ ε) :
      let J := shiftedOperator g hw s 1 σ
      lo ≤ b - below (compression J T) 0 ∧ b - below (compression J T) 0 ≤ hi+1 := by
    let J := shiftedOperator g hw s 1 σ
    have hj : J.IsSymmetric := shifted_symmetric g hw s 1 σ
    let R := replaceSpatial C B J
    have smallR (v : space D k) : ‖compress D k R v-compress D k B v‖ ≤ κ*(‖v‖+‖compress D k B v‖) := by
      rw [← tol]
      exact replace J (by positivity) (shifted_change B H hε.le shift near) v
    have ic := indices (compress D k R) (symmetric_compress D k (replaceSpatial_symmetric C hb hj)) smallR
    have exactCount : below (compress D k R) 0 = below (compression J C) 0 + m :=
      reducible_replacement_count D S B (CoulombAction.scalar_symm g) hb (CoulombAction.scalar_idem g)
        scalarCol square refCol k (ref_invariant g k) J hj
    rw [refCount,exactCount] at ic
    obtain ⟨le₁,le₂⟩ := transverse_interlacing D S J hj (rawPhase g hw) k
    change below (compression J T) 0 ≤ below (compression J C) 0 at le₁
    change below (compression J C) 0 ≤ below (compression J T) 0+1 at le₂
    change lo ≤ b-below (compression J T) 0 ∧ b-below (compression J T) 0 ≤ hi+1
    omega
  have minus := counts (-δ) (by simpa [abs_of_pos hδ] using small)
  have plus := counts δ (by simpa [abs_of_pos hδ] using small)
  have hz := (degree_band_iff g hw s δ k z).mp band
  change b-(if w.spinor = 0 then 0 else 1)-below (compression (shiftedOperator g hw s 1 (-δ)) T) 0 ≤ z ∧
    z ≤ b-(if w.spinor = 0 then 0 else 1)-below (compression (shiftedOperator g hw s 1 δ) T) 0 at hz
  dsimp only at minus plus
  split at hz <;> omega

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialGauge
