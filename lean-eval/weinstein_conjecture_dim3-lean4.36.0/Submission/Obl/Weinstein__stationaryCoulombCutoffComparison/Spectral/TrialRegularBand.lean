-- Adapted from this LOT tree, o060 at f6e9829, TrialRegularBand.lean.
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialSpectralCounts
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.PerturbedCoulombGrading

/-! # The raw grading interval at an exact regular irreducible solution -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialColumns

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.CoulombTrialData
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.InfinitesimalGauge
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open VariationHilbert GaugeInertia MorseIndex HessianGradient Set Module Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace Classical
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

/-- A lower norm bound excludes every eigenvalue in the corresponding open
interval, so the strict count at any interior threshold equals the count at zero. -/
theorem below_in_gap {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (A : End ℝ V) {η s : ℝ} (bound : ∀ v, η*‖v‖ ≤ ‖A v‖) (hs : |s| < η) : below A s = below A 0 := by
  have cmp {v : V} (nv : v ≠ 0) {e : ℝ} (ev : A v = e • v) : e < s ↔ e < 0 := by
    have h := bound v
    rw [ev,norm_smul,Real.norm_eq_abs] at h
    have le := le_of_mul_le_mul_right h (norm_pos_iff.mpr nv)
    have ha := abs_lt.mp hs
    by_cases hn : e < 0
    · rw [abs_of_neg hn] at le
      exact iff_of_true (by linarith) hn
    · rw [abs_of_nonneg (le_of_not_gt hn)] at le
      exact iff_of_false (by linarith) hn
  apply congrArg (fun K : Submodule ℝ V => (finrank ℝ K : ℤ))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨e,he,ev⟩
    by_cases nv : v = 0
    · exact nv ▸ Submodule.zero_mem _
    · exact Submodule.subset_span ⟨e,(cmp nv ev).mp he,ev⟩
  · apply Submodule.span_le.mpr
    rintro v ⟨e,he,ev⟩
    by_cases nv : v = 0
    · exact nv ▸ Submodule.zero_mem _
    · exact Submodule.subset_span ⟨e,(cmp nv ev).mpr he,ev⟩

private theorem count_congr {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : End ℝ V) {K T : Submodule ℝ V} [FiniteDimensional ℝ K] [FiniteDimensional ℝ T] (h : K = T) (s : ℝ) :
    below (compression A K) s = below (compression A T) s := by subst T; rfl

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {h : OneForm I (M := M)} {r : ℝ} {u : Configuration I M} (sol : Solves g h r u)

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock

/-- The scalar-generated gauge phase differs from the raw trial phase by the
positive normalization of the physical spinor. -/
theorem scaled_phase : CoulombNullity.phase g h sol = Real.sqrt (2*r) • rawPhase g sol.1 := by
  let one := CoulombNullity.scalarTest g (contMDiff_const (c := (1 : ℝ)))
  have ph : field g (CoulombNullity.phase g h sol) = gauge g.frame (scaledSpinor r u) (fun _ => 1) :=
    GaugeModes.scalar_image g sol one
  apply field_injective g
  rw [ph,map_smul]
  funext x
  apply Prod.ext
  · funext j
    change -g.frame.deriv j (fun _ => (1:ℝ)) x = Real.sqrt (2*r) * 0
    simp [Frame.deriv,mfderiv_const]
    exact neg_zero
  · apply Prod.ext
    · change (1:ℝ) • (Complex.I • (Real.sqrt (2*r) • u.spinor x)) =
        Real.sqrt (2*r) • (Complex.I • u.spinor x)
      rw [one_smul,smul_comm]
    · change (0 : ℝ) = Real.sqrt (2*r) * 0
      rw [mul_zero]

theorem phase_slice_at_solution (hr : 0 < r) (k : ℕ) :
    transverseSpace D S (rawPhase g sol.1) k = transverseSpace D S (CoulombNullity.phase g h sol) k := by
  rw [scaled_phase g sol]
  ext v
  rw [mem_transverseSpace,mem_transverseSpace,real_inner_smul_right]
  have ne : Real.sqrt (2*r) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [mul_eq_zero,ne,false_or]

include sol in
/-- At an exact regular irreducible solution, all sufficiently large cutoffs
and all sufficiently small defect thresholds select precisely its frozen grading. -/
theorem exact_regular_band [ConnectedSpace M] (hr : 0 < r) (irr : u.spinor ≠ 0) (reg : inGap g r u 1 0)
    {j : ℤ} (grade : HasGrading g r u j) :
    ∃ ε > (0:ℝ), ∀ᶠ k : ℕ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ ε → ∀ z : ℤ,
      degreeBand g r u k δ z ↔ z = j := by
  have point : ∃ x, u.spinor x ≠ 0 := by
    by_contra! zero
    exact irr (funext zero)
  obtain ⟨η,hη,large⟩ := CoulombGrading.uniform_coulomb_gap g sol hr point reg
  refine ⟨η/2,half_pos hη,?_⟩
  filter_upwards [large,CoulombGrading.normalized_grading g sol hr point reg grade] with k hgap hj
  intro δ hδ hδε z
  have p : |δ| < η := by rw [abs_of_pos hδ]; linarith
  have m : |-δ| < η := by rwa [abs_neg]
  have test := degree_band_thresholds g sol.1 r δ k z
  dsimp only at test
  have agree := count_congr (operator g sol.1 r 1) (phase_slice_at_solution g sol hr k)
  rw [ite_eq_right irr,agree δ,agree (-δ),below_in_gap _ hgap p,below_in_gap _ hgap m] at test
  rw [test]
  omega

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialColumns
