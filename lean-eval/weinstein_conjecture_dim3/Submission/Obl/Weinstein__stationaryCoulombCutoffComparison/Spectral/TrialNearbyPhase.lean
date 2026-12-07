-- Adapted from this LOT tree, o060 at f6e9829, TrialNearbyPhase.lean.
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialRegularBand
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MovingPhase

/-! # A regular endpoint controls the raw grading interval on moving phase slices -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialColumns

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.CoulombTrialData
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.EndpointGrade (coefficientDistance endpoint_graph_bound)
open VariationHilbert CoulombGrading CoulombNullity GaugeInertia MorseIndex TrialForms Set Module Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace Classical
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {h : OneForm I (M := M)} {r : ℝ} {u : Configuration I M} (sol : Solves g h r u)

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "ψ" => CoulombNullity.phase g h sol
local notation "T" => transverseSpace D S ψ

private theorem transverse_vector (hr : 0 < r) (irr : ∃ x, u.spinor x ≠ 0) :
    ∃ z : Domain g, ⟪ψ,z⟫ ≠ 0 ∧ ∀ᶠ k : ℕ in atTop, z ∈ spatialSpace D S k := by
  have nψ := phase_ne_zero g h sol hr irr
  obtain ⟨k,hk⟩ := (phase_lower D ψ nψ).exists
  let z := (space D k).starProjection ψ
  have smooth := (mem_slice g 0 ψ).mpr ((mem_slice g h _).mp (phase_mem_slice g h sol))
  change S ψ = 0 ∧ S ((D).op ψ) = 0 at smooth
  have hz := proj_spatial D S k (ref_invariant g k) (CoulombAction.scalar_symm g) smooth.1 smooth.2
  have nz : 0 < ‖z‖ := (half_pos (norm_pos_iff.mpr nψ)).trans_le hk
  have inner : ⟪ψ,z⟫ = ‖z‖^2 := by
    rw [real_inner_comm]
    exact (space D k).re_inner_starProjection_eq_normSq ψ
  refine ⟨z,inner ▸ (pow_pos nz 2).ne',?_⟩
  obtain ⟨hb,sc,sd⟩ := (mem_spatialSpace D S k z).mp hz
  filter_upwards [eventually_ge_atTop k] with n hn
  refine (mem_spatialSpace D S n z).mpr ⟨?_,sc,sd⟩
  suffices incl : space D k ≤ space D n from incl hb
  apply Submodule.span_mono
  rintro v ⟨e,he,hv⟩
  change |e| ≤ (k:ℝ) at he
  exact ⟨e,he.trans (Nat.cast_le.mpr hn : (k:ℝ) ≤ n),hv⟩

private theorem bound_on_test (w₀ : Domain g) :
    ∃ L ≥ (0:ℝ), ∀ {w : Configuration I M} (hw : ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor) (s σ : ℝ),
      coefficientDistance g sol.1 r hw s ≤ 1 → |σ| ≤ 1 → ‖shiftedOperator g hw s 1 σ w₀‖ ≤ L := by
  let A := operator g sol.1 r 1
  obtain ⟨K,hK,compare⟩ := endpoint_graph_bound g sol.1 r
  refine ⟨K*(‖w₀‖+‖A w₀‖)+‖A w₀‖+‖w₀‖,by positivity,?_⟩
  intro w hw s σ hc hs
  have h := (compare hw s w₀).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (zero_le_one.trans hK)) (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  change ‖operator g hw s 1 w₀ + σ • w₀‖ ≤ _
  have b := norm_le_norm_sub_add (operator g hw s 1 w₀) (A w₀)
  have c := norm_add_le (operator g hw s 1 w₀) (σ • w₀)
  rw [norm_smul,Real.norm_eq_abs] at c
  have d := mul_le_mul_of_nonneg_right hs (norm_nonneg w₀)
  dsimp only [A] at *
  linarith only [h,b,c,d]

omit [T2Space M] [I.Boundaryless] in
theorem rescaled_phase_count {K : Submodule ℝ (Domain g)} [FiniteDimensional ℝ K] (q : Domain g)
    (c : ℝ) (nz : c ≠ 0) (A : End ℝ (Domain g)) (s : ℝ) :
    let P := K ⊓ ((innerₛₗ ℝ) q).ker
    let P' := K ⊓ ((innerₛₗ ℝ) (c • q)).ker
    let _ : FiniteDimensional ℝ P := Submodule.finiteDimensional_of_le (show P ≤ K from inf_le_left)
    let _ : FiniteDimensional ℝ P' := Submodule.finiteDimensional_of_le (show P' ≤ K from inf_le_left)
    below (compression A P) s = below (compression A P') s := by
  let P := K ⊓ ((innerₛₗ ℝ) q).ker
  let P' := K ⊓ ((innerₛₗ ℝ) (c • q)).ker
  have eq : P = P' := by
    ext v
    change (v ∈ K ∧ ⟪q,v⟫ = 0) ↔ v ∈ K ∧ ⟪c • q,v⟫ = 0
    rw [real_inner_smul_left]
    simp only [mul_eq_zero,nz,false_or]
  let _ : FiniteDimensional ℝ P := Submodule.finiteDimensional_of_le (show P ≤ K from inf_le_left)
  let _ : FiniteDimensional ℝ P' := Submodule.finiteDimensional_of_le (show P' ≤ K from inf_le_left)
  have same (W W' : Submodule ℝ (Domain g)) [FiniteDimensional ℝ W] [FiniteDimensional ℝ W']
      (e : W = W') : below (compression A W) s = below (compression A W') s := by subst W'; rfl
  exact same P P' eq

/-- Uniform local calibration with both the coefficients and the phase allowed
to vary. The cutoff threshold and the neighborhood are independent of the trial. -/
theorem nearby_regular_band [ConnectedSpace M] (hr : 0 < r) (irr : ∃ x, u.spinor x ≠ 0)
    (reg : inGap g r u 1 0) {j : ℤ} (grade : HasGrading g r u j) :
    ∃ ε > (0:ℝ), ∀ᶠ k : ℕ in atTop, ∀ {w : Configuration I M}
      (hw : ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor) (s : ℝ), 0 < s →
      coefficientDistance g sol.1 r hw s ≤ ε →
      ‖Real.sqrt (2*s) • rawPhase g hw - ψ‖ ≤ ε →
      ∀ δ : ℝ, 0 < δ → δ ≤ ε → ∀ z : ℤ, degreeBand g s w k δ z ↔ z = j := by
  obtain ⟨z₀,hz₀,windows⟩ := transverse_vector g sol hr irr
  obtain ⟨L,hL,at_test⟩ := bound_on_test g sol z₀
  obtain ⟨κ,hκ,G,hG,stable⟩ := nearby_coulomb_index g sol hr irr reg
  have pos : 0 < G := zero_lt_one.trans_le hG
  obtain ⟨ρ,hρ,near⟩ := Metric.eventually_nhds_iff.mp
    (MovingPhase.nearby ψ z₀ hz₀ (1/G) L (by positivity) hL)
  have nψ := norm_pos_iff.mpr (phase_ne_zero g h sol hr irr)
  let ε := min (min κ 1) (min (ρ/2) (‖ψ‖/2))
  have hε : 0 < ε := lt_min (lt_min hκ zero_lt_one) (lt_min (half_pos hρ) (half_pos nψ))
  have eκ : ε ≤ κ := (min_le_left ..).trans (min_le_left ..)
  have e1 : ε ≤ 1 := (min_le_left ..).trans (min_le_right ..)
  have eρ : ε < ρ := lt_of_le_of_lt ((min_le_right ..).trans (min_le_left ..)) (half_lt_self hρ)
  have eψ : ε < ‖ψ‖ := lt_of_le_of_lt ((min_le_right ..).trans (min_le_right ..)) (half_lt_self nψ)
  refine ⟨ε,hε,?_⟩
  filter_upwards [windows,stable,normalized_grading g sol hr irr reg grade] with k hk hstable grade'
  intro w hw s hs close angle δ hδ hδε z
  let p := Real.sqrt (2*s) • rawPhase g hw
  let K := spatialSpace D S k
  let U := transverseSpace D S (rawPhase g hw) k
  have hp : dist p ψ < ρ := by rw [dist_eq_norm]; exact angle.trans_lt eρ
  have free : w.spinor ≠ 0 := by
    intro zero
    have rz : rawPhase g hw = 0 := by
      apply field_injective g
      funext y
      change ((0 : Fin 3 → ℝ), Complex.I • w.spinor y,(0 : ℝ)) = (0,0,0)
      rw [zero]; simp
    rw [rz,smul_zero,zero_sub,norm_neg] at angle
    exact (not_le_of_gt eψ) angle
  have count (σ : ℝ) (hσ : |σ| ≤ ε) : below (compression (shiftedOperator g hw s 1 σ) U) 0 =
      below (compression (operator g sol.1 r 1) (T k)) 0 := by
    let A := shiftedOperator g hw s 1 σ
    have hsym := shifted_symmetric g hw s 1 σ
    have hAw := at_test hw s σ (close.trans e1) (hσ.trans e1)
    have approx (v : T k) : ‖compression A (T k) v - compression (operator g hw s 1) (T k) v‖ ≤
        κ*(‖(v:Domain g)‖+‖(D).op v‖) := by
      rw [show compression A (T k) = _ from compression_shift (operator g hw s 1) σ (T k)]
      change ‖compression (operator g hw s 1) (T k) v + σ • v - compression (operator g hw s 1) (T k) v‖ ≤ _
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (hσ.trans eκ) (norm_nonneg v)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hκ.le)
    obtain ⟨center,inverse⟩ := hstable hw s (close.trans eκ) (compression A (T k))
      (compression_symmetric A _ hsym) approx
    have bound (v : T k) : (1/G)*‖v‖ ≤ ‖compression A (T k) v‖ := by
      rw [one_div,← div_eq_inv_mul]
      apply (div_le_iff₀ pos).mpr
      rw [mul_comm]
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans (inverse v)
    have tilt := near hp K hk A hsym hAw bound
    exact (rescaled_phase_count g (rawPhase g hw) (Real.sqrt (2*s)) (Real.sqrt_pos.mpr (by positivity)).ne' A 0).trans
      (tilt.trans center)
  have test := degree_band_iff g hw s δ k z
  dsimp only at test
  rw [ite_eq_right free,count δ (by rwa [abs_of_pos hδ]),count (-δ) (by rwa [abs_neg,abs_of_pos hδ])] at test
  rw [test]
  omega

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialColumns
