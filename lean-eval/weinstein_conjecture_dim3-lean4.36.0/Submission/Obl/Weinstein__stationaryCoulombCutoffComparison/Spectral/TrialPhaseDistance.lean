-- Adapted from this LOT tree, o060 at f6e9829, TrialPhaseDistance.lean.
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialNearbyPhase

/-! # The coefficient neighborhood controls the moving transverse phase -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialColumns

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.CoulombTrialData
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
  (displacement displacement_smooth smoothAsL4 smoothAsL4_ae)
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.EndpointGrade (coefficientDistance)
open VariationHilbert HessianGradient MeasureTheory Filter
open scoped ENNReal NNReal Manifold ContDiff Topology
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple 4 4 2 where
  inv_add_inv_eq_inv := by
    change ((4:ℝ≥0):ℝ≥0∞)⁻¹ + ((4:ℝ≥0):ℝ≥0∞)⁻¹ = ((2:ℝ≥0):ℝ≥0∞)⁻¹
    rw [← ENNReal.coe_inv (by norm_num : (4:ℝ≥0) ≠ 0),← ENNReal.coe_inv (by norm_num : (2:ℝ≥0) ≠ 0),
      ← ENNReal.coe_add]
    norm_num

omit [T2Space M] in
/-- The rotated spinor displacement is a bounded map from the physical
coefficient L⁴ space to the physical phase L² space on a compact manifold. -/
theorem phase_distance : ∃ C ≥ (1:ℝ), ∀ {u w : Configuration I M}
    (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r : ℝ)
    (hw : ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor) (s : ℝ),
    ‖Real.sqrt (2*s) • rawPhase g hw - Real.sqrt (2*r) • rawPhase g hu‖ ≤
      C * coefficientDistance g hu r hw s := by
  let _ : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  let imaginary : Spinor →L[ℝ] Spinor := Complex.I • ContinuousLinearMap.id ℝ Spinor
  let rotated : Variation →L[ℝ] Variation :=
    (0 : Variation →L[ℝ] (Fin 3 → ℝ)).prod ((imaginary.comp spinPart).prod 0)
  let P := fiberEquiv.toContinuousLinearMap.comp rotated
  let m := (ContinuousLinearMap.smulRightL ℝ ℝ Fiber (ContinuousLinearMap.id ℝ ℝ)).comp P
  let one := ContinuousMap.const M (1:ℝ)
  let t := ContinuousMap.toLp 4 g.vol ℝ one
  let L := (m.holderL g.vol 4 4 2).flip t
  refine ⟨max 1 ‖L‖,le_max_left ..,?_⟩
  intro u w hu r hw s
  let ξ := ofSmooth g (displacement_smooth g hu hw (r := r) (s := s))
  let y := Real.sqrt (2*s) • rawPhase g hw - Real.sqrt (2*r) • rawPhase g hu
  have eq : smoothAsLp g y = L (smoothAsL4 g ξ) := by
    apply Lp.ext
    filter_upwards [smoothAsLp_ae g y,m.coeFn_holder (r := 2) (smoothAsL4 g ξ) t,
      smoothAsL4_ae g ξ,ContinuousMap.coeFn_toLp g.vol one (p := 4) (𝕜 := ℝ)] with x hy hl hξ ht
    apply hy.trans
    apply Eq.trans _ hl.symm
    rw [hξ,ht]
    change fiberEquiv (Real.sqrt (2*s) • ((0 : Fin 3 → ℝ),Complex.I • w.spinor x,(0:ℝ)) -
      Real.sqrt (2*r) • ((0 : Fin 3 → ℝ),Complex.I • u.spinor x,(0:ℝ))) =
      (1:ℝ) • fiberEquiv ((0 : Fin 3 → ℝ),
        Complex.I • (Real.sqrt (2*s) • w.spinor x - Real.sqrt (2*r) • u.spinor x),(0:ℝ))
    rw [one_smul]
    apply congrArg fiberEquiv
    apply Prod.ext
    · change _ • (0 : Fin 3 → ℝ) - _ • 0 = 0
      simp
    · apply Prod.ext
      · change _ • (Complex.I • _) - _ • (Complex.I • _) = Complex.I • (_ • _ - _ • _)
        rw [smul_sub,smul_comm (Real.sqrt (2*s)) Complex.I,smul_comm (Real.sqrt (2*r)) Complex.I]
      · change _ • (0:ℝ) - _ • 0 = 0
        simp
  change ‖y‖ ≤ max 1 ‖L‖ * ‖smoothAsL4 g ξ‖
  rw [← norm_smoothAsLp g y,eq]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))

/-- A single physical L⁴ neighborhood and cutoff threshold guarantee that every
nearby trial selects exactly the regular irreducible endpoint grading. -/
theorem coefficient_regular_band [I.Boundaryless] [ConnectedSpace M] {h : OneForm I (M := M)}
    {u : Configuration I M} {r : ℝ} (sol : Solves g h r u) (hr : 0 < r) (irr : u.spinor ≠ 0)
    (reg : inGap g r u 1 0) {j : ℤ} (grade : HasGrading g r u j) :
    ∃ ε > (0:ℝ), ∀ᶠ k : ℕ in atTop, ∀ {w : Configuration I M}
      (hw : ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor) (s : ℝ), 0 < s →
      coefficientDistance g sol.1 r hw s ≤ ε →
      ∀ δ : ℝ, 0 < δ → δ ≤ ε → ∀ z : ℤ, degreeBand g s w k δ z ↔ z = j := by
  have nz : ∃ x, u.spinor x ≠ 0 := by
    by_contra! hz
    exact irr (funext hz)
  obtain ⟨η,hη,large⟩ := nearby_regular_band g sol hr nz reg grade
  obtain ⟨C,hC,control⟩ := phase_distance g
  have pos : 0 < C := zero_lt_one.trans_le hC
  refine ⟨min η (η/C),lt_min hη (div_pos hη pos),?_⟩
  filter_upwards [large] with k hk
  intro w hw s hs close δ hδ hδε z
  apply hk hw s hs (close.trans (min_le_left ..)) _ δ hδ (hδε.trans (min_le_left ..)) z
  rw [scaled_phase g sol]
  refine (control sol.1 r hw s).trans ?_
  rw [mul_comm]
  exact (le_div_iff₀ pos).mp (close.trans (min_le_right ..))

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialColumns
