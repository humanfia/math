import Submission.Obl.Weinstein__rationalFloerSpectralLevels.ReducibleBounds
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.BandCounting
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Geometry

/-! The endpoint rank and the quadratic lower bound for all reducible primitives. -/

noncomputable section

namespace Submission.Obl.Weinstein__rationalFloerSpectralLevels

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.MonopoleVortices
open Submission.Obl.Weinstein__framedPrimitivePairing (framed_stokes)
open Submission.Obl.Weinstein__hessianSpectralWindows (frameExterior)
open Submission.Obl.Weinstein__spinorCouplingGradingDifference (background_data)
open Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.BandCounting (low_band_dimension)
open MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M]
    [T2Space M] [CompactSpace M] [BorelSpace M]
    {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- The linear and constant terms in the exact Stokes formula can be absorbed
uniformly at large scales. The primitive may be chosen after the threshold. -/
theorem reducible_pairing_lower [Nonempty M] (h : OneForm I (M := M)) {da : TwoForm I (M := M)}
    (ha : IsExteriorDerivative I a da) :
    ∃ A T : ℝ, 0 < A ∧ ∀ r (u : Configuration I M), T ≤ r → 1 ≤ r →
      Solves g h r u → u.spinor = 0 → ∀ P : OneForm I (M := M),
      IsExteriorDerivative I P u.curvature → A*r^2 ≤ pairing g P u.curvature := by
  let : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  let V := g.vol.real univ
  let dh := frameExterior g.frame h
  let X := pairing g a dh
  let Y := pairing g h dh
  have hV : 0 < V := framed_volume_pos g
  refine ⟨V/4, 4*(|X|+|Y|)/V, by positivity, ?_⟩
  intro r u hT hr hu hz P hP
  have hr₀ := zero_le_one.trans hr
  have hlead := (div_le_iff₀ hV).mp hT
  have hcoeff : |X|+|Y| ≤ V*r/4 := by linarith only [hlead]
  have hboth := mul_le_mul_of_nonneg_right hcoeff hr₀
  have h₁ := mul_le_mul_of_nonneg_left (le_abs_self X) hr₀
  have h₀ := mul_le_mul_of_nonneg_left hr (abs_nonneg Y)
  have heq := (framed_stokes g hP hu.2.1).trans (reducible_pairing_eq g h ha hu hz)
  change pairing g P u.curvature = r^2/2*V-r*X+Y at heq
  rw [heq]
  nlinarith only [hboth,h₁,h₀,neg_le_abs Y]

/-- The positive endpoint window on a reducible has rank at most O(r^(3/2)). -/
theorem reducible_window_bound [I.Boundaryless] (h : OneForm I (M := M)) :
    ∃ D ≥ (0:ℝ), ∀ r (u : Configuration I M), 1 ≤ r → Solves g h r u →
      u.spinor = 0 → (windowRank g r u 1 1 : ℝ) ≤ D*r^(3/2:ℝ) := by
  let _ := background_data g
  obtain ⟨D,hD,hband⟩ := low_band_dimension g h 1 1 le_rfl
  refine ⟨D,zero_le_one.trans hD,?_⟩
  intro r u hr hu hz
  have hr₀ := zero_lt_one.trans_le hr
  have hp : Pointwise g 1 r u := by
    intro x
    simp [alpha,beta,hz,realPair,moment]
    constructor <;> positivity
  have he := (hband r u 1 hr (right_mem_Icc.mpr zero_le_one) hu hp (Ico 0 1)
    (fun e he => by rw [abs_of_nonneg he.1,one_mul]; exact he.2.le.trans (Real.one_le_sqrt.mpr hr))).2
  calc
    _ ≤ _ := he
    _ = _ := by
      rw [show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add hr₀,Real.rpow_one,← Real.sqrt_eq_rpow]
      ring

/-- A bounded representative in the same grade supplies all the inputs to the
abelian spectral asymptotic, including the boundary window at degeneracies. -/
theorem reducible_data_of_normalization [Nonempty M] [I.Boundaryless] (h : OneForm I (M := M))
    {da : TwoForm I (M := M)} (ha : IsExteriorDerivative I a da)
    {U : ℝ} (hU : 0 ≤ U) (normalize : ∀ r (u : Configuration I M) (j : ℤ), 1 ≤ r →
      Solves g h r u → u.spinor = 0 → HasGrading g r u j →
      ∃ P : OneForm I (M := M), IsExteriorDerivative I P u.curvature ∧
        PrimitiveBound I c P (U*r) ∧ HasGrading g r ⟨P,u.curvature,0⟩ j) :
    ∃ U B J A D T : ℝ, 0 ≤ U ∧ 0 ≤ B ∧ 0 ≤ J ∧ 0 < A ∧ 0 ≤ D ∧
      ∀ r (u : Configuration I M) (j : ℤ), T ≤ r → 1 ≤ r →
      Solves g h r u → u.spinor = 0 → HasGrading g r u j →
      (windowRank g r u 1 1 : ℝ) ≤ D*r^(3/2:ℝ) ∧
      ∃ P : OneForm I (M := M), IsExteriorDerivative I P u.curvature ∧ PrimitiveBound I c P (U*r) ∧
        (∀ x l, |g.frame.magnetic u.curvature x l| ≤ B*r) ∧
        (∀ i l x, x ∈ box → ‖fderiv ℝ (fun y => g.frame.magnetic u.curvature (c.chart i y) l) x‖
          ≤ J*r*Real.sqrt r) ∧ A*r^2 ≤ pairing g P u.curvature ∧ HasGrading g r ⟨P,u.curvature,0⟩ j := by
  obtain ⟨B,J,hB,hJ,hmag⟩ := reducible_magnetic_bounds g h
  obtain ⟨A,T,hA,hpair⟩ := reducible_pairing_lower g h ha
  obtain ⟨D,hD,hband⟩ := reducible_window_bound g h
  refine ⟨U,B,J,A,D,T,hU,hB,hJ,hA,hD,?_⟩
  intro r u j hT hr hu hz hj
  obtain ⟨P,hP,hbound,hgrad⟩ := normalize r u j hr hu hz hj
  obtain ⟨hF,hdF⟩ := hmag r u hr hu hz
  exact ⟨hband r u hr hu hz,P,hP,hbound,hF,
    fun i l x hx => (hdF i l x hx).trans (le_mul_of_one_le_right
      (mul_nonneg hJ (zero_le_one.trans hr)) (Real.one_le_sqrt.mpr hr)),
    hpair r u hT hr hu hz P hP,hgrad⟩

end Submission.Obl.Weinstein__rationalFloerSpectralLevels
