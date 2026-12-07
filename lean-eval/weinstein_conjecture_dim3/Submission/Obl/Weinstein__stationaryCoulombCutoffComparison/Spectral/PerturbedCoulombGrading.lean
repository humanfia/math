-- Adapted from this LOT tree, o060 at f6e9829, PerturbedCoulombGrading.lean.
-- Adapted from this LOT tree, o058/x0147 at 45f5aa8, PerturbedCoulombGrading.lean.
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.UniformCoulombInverse
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.NormalizedCoulombGrading
import Submission.Obl.Weinstein__stationaryWindowActionConcentration.HessianDisplacement

/-! The physical Coulomb degree persists throughout an L⁴ neighborhood of
a regular irreducible monopole, with room for a finite regularizing Hessian. -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.CoulombGrading

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.EndpointGrade
  (coefficientDistance endpoint_graph_bound)
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open Set Module Filter DiscreteSpectral MorseIndex CoulombAction CoulombNullity GaugeInertia HessianGradient
open scoped Topology RealInnerProductSpace Manifold ContDiff
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  [ConnectedSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {h : OneForm I (M := M)} {r : ℝ} {u : Configuration I M} (hu : Solves g h r u)
  (hr : 0 < r) (irr : ∃ x, u.spinor x ≠ 0) (regular : inGap g r u 1 0)

local notation "S" => onSmooth g scalarBlock
local notation "A" => operator g (And.left hu) r 1
local notation "D" => reference g
local notation "T" => transverseSpace D S (phase g h hu)

include hr irr regular

/-- One L⁴ coefficient radius works on every large reference window.
The additional finite Hessian error is measured relative to the graph
norm and can vary independently in each window. -/
theorem nearby_coulomb_index :
    ∃ ε > (0:ℝ), ∃ G ≥ (1:ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ {w : Configuration I M} (hw : ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor) (s : ℝ),
      coefficientDistance g hu.1 r hw s ≤ ε →
      ∀ B : End ℝ (T n), B.IsSymmetric →
      (∀ v : T n, ‖B v-compression (operator g hw s 1) (T n) v‖ ≤
        ε*(‖(v:Domain g)‖+‖(D).op v‖)) →
      below B 0 = below (compression A (T n)) 0 ∧
      ∀ v : T n, ‖(v:Domain g)‖+‖(D).op v‖ ≤ G*‖B v‖ := by
  obtain ⟨C,hC,inverse⟩ := uniform_coulomb_graph_inverse g hu hr irr regular
  obtain ⟨L,hL,path⟩ := path_bound g hu
  obtain ⟨K,hK,changeH⟩ := endpoint_graph_bound g hu.1 r
  let F := 1+K*(1+L)
  have hF : 0 < F := by dsimp only [F]; positivity
  have hC₀ := zero_lt_one.trans_le hC
  let ε := 1/(2*F*C)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have total : ε*F*C = 1/2 := by dsimp only [ε]; field_simp
  refine ⟨ε,hε,2*C,by linarith,?_⟩
  filter_upwards [inverse] with n hinv
  intro w hw s close B hB extra
  let H₀ := compression A (T n)
  let H₁ := compression (operator g hw s 1) (T n)
  have bound (v : T n) : ‖B v-H₀ v‖ ≤ ‖H₀ v‖/2 := by
    let Gv := ‖(v:Domain g)‖+‖(D).op v‖
    have hg : 0 ≤ Gv := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have av := norm_le_norm_sub_add (A v) ((D).op v)
    have lv := path 1 ⟨zero_le_one,le_rfl⟩ (v:Domain g)
    have center : ‖(v:Domain g)‖+‖A v‖ ≤ (1+L)*Gv := by
      dsimp only [Gv]
      nlinarith only [av,lv,mul_nonneg (zero_le_one.trans hL) (norm_nonneg ((D).op v))]
    have proj := (T n).norm_starProjection_apply_le (operator g hw s 1 v-A v)
    rw [map_sub] at proj
    change ‖H₁ v-H₀ v‖ ≤ ‖operator g hw s 1 v-A v‖ at proj
    have change := changeH hw s (v:Domain g)
    have compare : ‖H₁ v-H₀ v‖ ≤ K*ε*((1+L)*Gv) :=
      (proj.trans change).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left close (zero_le_one.trans hK)) center
        (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity))
    have triangle := norm_add_le (B v-H₁ v) (H₁ v-H₀ v)
    rw [sub_add_sub_cancel] at triangle
    calc
      _ ≤ ε*Gv + K*ε*((1+L)*Gv) := triangle.trans (add_le_add (extra v) compare)
      _ = (ε*F)*Gv := by dsimp only [F]; ring
      _ ≤ (ε*F)*(C*‖H₀ v‖) := mul_le_mul_of_nonneg_left (hinv v) (by positivity)
      _ = _ := by rw [← mul_assoc,total]; ring
  have gap : Gap H₀ 0 := by
    intro v hv
    have iv := hinv v
    change ‖(v:Domain g)‖+‖(D).op v‖ ≤ C*‖H₀ v‖ at iv
    rw [hv,zero_smul,norm_zero,mul_zero] at iv
    exact Subtype.ext (norm_eq_zero.mp (by linarith only [iv,norm_nonneg ((D).op v),norm_nonneg (v:Domain g)]))
  refine ⟨(below_zero_of_relative (compression_symmetric A (T n) (operator_symmetric g hu.1 r 1))
    hB gap bound).symm,?_⟩
  intro v
  have t := norm_le_norm_sub_add (H₀ v) (B v)
  rw [norm_sub_rev (H₀ v) (B v)] at t
  have lower : ‖H₀ v‖ ≤ 2*‖B v‖ := by linarith only [t,bound v]
  exact (hinv v).trans ((mul_le_mul_of_nonneg_left lower hC₀.le).trans_eq (by ring))

/-- At a regular endpoint with frozen grading, all these nearby finite
Hessians have precisely the normalized grading of that endpoint. -/
theorem nearby_coulomb_grading {d : ℤ} (grade : HasGrading g r u d) :
    ∃ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ {w : Configuration I M} (hw : ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor) (s : ℝ),
      coefficientDistance g hu.1 r hw s ≤ ε →
      ∀ B : End ℝ (T n), B.IsSymmetric →
      (∀ v : T n, ‖B v-compression (operator g hw s 1) (T n) v‖ ≤
        ε*(‖(v:Domain g)‖+‖(D).op v‖)) →
      d = below (compression (D).op (spatialSpace D S n)) 0 - below B 0 - 1 := by
  obtain ⟨ε,hε,G,hG,near⟩ := nearby_coulomb_index g hu hr irr regular
  refine ⟨ε,hε,?_⟩
  filter_upwards [near,normalized_grading g hu hr irr regular grade] with n hn d₀
  intro w hw s close B hB extra
  rw [(hn hw s close B hB extra).1]
  exact d₀

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.CoulombGrading
