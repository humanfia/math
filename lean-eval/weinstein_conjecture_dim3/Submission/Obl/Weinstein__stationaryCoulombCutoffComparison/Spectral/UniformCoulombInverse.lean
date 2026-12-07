-- Adapted from this LOT tree, o060 at f6e9829, UniformCoulombInverse.lean.
-- Adapted from this LOT tree, o058/x0147 at 45f5aa8, UniformCoulombInverse.lean.
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.PhysicalCoulombGrading
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.CoulombGap
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TransverseGraph

/-! Uniform inverse estimates in the smooth reference graph norm on
the ordinary finite Coulomb slice transverse to the constant phase. -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.CoulombGrading

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.InfinitesimalGauge
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (reference_solves onSmooth scalarBlock)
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
local notation "ψ" => phase g h hu
local notation "T" => transverseSpace D S ψ

include hr irr regular

/-- One positive spectral gap works simultaneously on the phase-reduced
Galerkin Hessians at every sufficiently large cutoff. -/
theorem uniform_coulomb_gap :
    ∃ η > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ v : T n, η*‖v‖ ≤ ‖compression A (T n) v‖ := by
  obtain ⟨η,hη,stable⟩ := stationary_stable_signature g hu hr irr regular
  refine ⟨η,hη,?_⟩
  filter_upwards [stable] with n hn
  let B := compression A (T n)
  have energyB : energy B = (energy A).restrict (T n) := by
    ext1 v
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right v (A v)
  have center := hn 0 (fun v => by change |(0:ℝ)| ≤ _; rw [abs_zero]; positivity)
  rw [add_zero] at center
  apply CoulombGap.lower_of_signature_ball B (compression_symmetric A (T n) (operator_symmetric g hu.1 r 1)) hη
  intro J hj
  have cmp := (hn J hj).symm.trans center
  rw [energyB]
  exact Int.ofNat_inj.mp (add_right_cancel cmp)

/-- A regular irreducible extension of the linearized operator on the
phase-reduced Coulomb slice has uniformly graph-bounded Galerkin inverses. -/
theorem uniform_coulomb_graph_inverse :
    ∃ C ≥ (1:ℝ), ∀ᶠ n : ℕ in atTop, ∀ v : T n,
      ‖(v:Domain g)‖ + ‖(D).op v‖ ≤ C*‖compression A (T n) v‖ := by
  obtain ⟨η,hη,low⟩ := uniform_coulomb_gap g hu hr irr regular
  obtain ⟨L,hL,bound⟩ := path_bound g hu
  let m := ‖ψ‖/2
  have hm : 0 < m := half_pos (norm_pos_iff.mpr (phase_ne_zero g h hu hr irr))
  let B := 1+L+‖(D).op ψ‖/m
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨1+B/η,by linarith only [div_nonneg hB hη.le],?_⟩
  filter_upwards [low, phase_lower D ψ (phase_ne_zero g h hu hr irr)] with n gap ph
  let K := spatialSpace D S n
  have smooth : ψ ∈ slice g 0 := (mem_slice g 0 _).mpr ((mem_slice g h _).mp (phase_mem_slice g h hu))
  change S ψ = 0 ∧ S ((D).op ψ) = 0 at smooth
  have projected : K.starProjection ψ = (space D n).starProjection ψ := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (proj_spatial D S n (ref_invariant g n) (scalar_symm g) smooth.1 smooth.2)
    exact fun w hw => (space D n).starProjection_inner_eq_zero _ w (((mem_spatialSpace D S n _).mp hw).1)
  have sq := GaugeModes.square_commutes (scalar_symm g) (D).symmetric
    (GaugeModes.scalar_square g (reference_solves g 0))
  have inv (v : Domain g) (hv : v ∈ K) : (D).op v ∈ K := by
    obtain ⟨hw,hs,hd⟩ := (mem_spatialSpace D S n _).mp hv
    exact (mem_spatialSpace D S n _).mpr ⟨preserves_band _ _ hw,hd,by rw [← sq,hs,map_zero,map_zero]⟩
  intro v
  have dv := CoulombGap.transverse_graph_bound (D).op A (D).symmetric ψ K (T n) inv
    (mem_transverseSpace D S ψ n) (bound 1 ⟨zero_le_one,le_rfl⟩) hm (projected.symm ▸ ph) v
  have small : ‖(v:Domain g)‖ ≤ ‖compression A (T n) v‖/η := by
    apply (le_div_iff₀ hη).mpr
    rw [mul_comm]
    exact gap v
  have bnd := mul_le_mul_of_nonneg_left small hB
  change ‖(D).op v‖ ≤ ‖compression A (T n) v‖ + (L+‖(D).op ψ‖/m)*‖(v:Domain g)‖ at dv
  calc
    _ ≤ ‖compression A (T n) v‖ + B*‖(v:Domain g)‖ := by
      dsimp only [B]
      linarith only [dv]
    _ ≤ ‖compression A (T n) v‖ + B*(‖compression A (T n) v‖/η) :=
      add_le_add (le_refl _) bnd
    _ = _ := by ring

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.CoulombGrading
