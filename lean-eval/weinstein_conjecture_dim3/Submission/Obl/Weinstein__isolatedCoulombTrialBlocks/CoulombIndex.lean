-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, CoulombIndex.lean.
-- Adapted from this LOT tree, o060/x0156 at 5f01301, CoulombIndex.lean.
-- Adapted from this LOT tree, o058/x0147 at fa0fbc4, CoulombIndex.lean.
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.FiniteSpectralInertia
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CoulombNullity

/-! The negative spectral count of a finite phase-reduced Coulomb Hessian. -/

noncomputable section
namespace Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.GaugeInertia

open Module
open scoped RealInnerProductSpace

section Compression
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (A : V →ₗ[ℝ] V) (K : Submodule ℝ V) [FiniteDimensional ℝ K]

def compression : K →ₗ[ℝ] K := K.orthogonalProjectionOnto.toLinearMap.comp (A.comp K.subtype)

theorem compression_symmetric (ha : A.IsSymmetric) : (compression A K).IsSymmetric := by
  intro x y
  change ⟪K.orthogonalProjectionOnto (A x),y⟫ = ⟪x,K.orthogonalProjectionOnto (A y)⟫
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,ha]

theorem compression_count (ha : A.IsSymmetric) :
    MorseIndex.below (compression A K) 0 = (sigNeg ((energy A).restrict K) : ℤ) := by
  have eqn : energy (compression A K) = (energy A).restrict K := by
    ext x
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right x (A x)
  rw [← eqn,signature_eq_below (compression_symmetric A K ha)]

end Compression

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.InfinitesimalGauge
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open CoulombAction CoulombNullity HessianGradient
open scoped Manifold ContDiff
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  [ConnectedSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {h : OneForm I (M := M)} {r : ℝ} {u : Configuration I M} (hu : Solves g h r u)
  (hr : 0 < r) (hirr : ∃ x, u.spinor x ≠ 0)

local notation "A" => operator g (And.left hu) r 1
local notation "S" => onSmooth g scalarBlock

include hr hirr

private theorem gauge_injective (Z : Submodule ℝ (Domain g)) (scalar : ∀ z : Z, S z = z) :
    Function.Injective ((A).comp Z.subtype) := by
  intro f k eqn
  have hf : (f:Domain g) - k ∈ GaugeModes.vertical A S :=
    Submodule.mem_sup_left ⟨(f:Domain g)-k,by rw [map_sub,scalar,scalar]⟩
  have hz : A ((f:Domain g) - k) = 0 := ((A).map_sub ..).trans (sub_eq_zero.mpr eqn)
  exact Subtype.ext (sub_eq_zero.mp (GaugeModes.vertical_kernel_trivial g hu hr hirr hf hz))

private theorem lift_injective (C Z : Submodule ℝ (Domain g)) (inSlice : C ≤ slice g h)
    (transverse : ∀ v : C, ⟪(v:Domain g),phase g h hu⟫ = 0) (scalar : ∀ z : Z, S z = z) :
    Function.Injective (adaptedLift A C Z) := by
  let L := adaptedLift A C Z
  have zero (w : C × Z × Z) (hw : L w = 0) : w = 0 := by
    obtain ⟨v,f,z⟩ := w
    change (v:Domain g) + A f + z = 0 at hw
    have sv := ((mem_slice g h _).mp (inSlice v.property)).1
    have sf : S (A f) = 0 := by simpa only [scalar f] using GaugeModes.scalar_orth g hu f
    have sz := congrArg S hw
    rw [map_add,map_add,sv,sf,scalar z,map_zero,zero_add,zero_add] at sz
    have z₀ : z = 0 := Subtype.ext sz
    rw [sz,add_zero] at hw
    have eqf : A f = -(v:Domain g) := eq_neg_of_add_eq_zero_left ((add_comm ..).trans hw)
    have mem : A f ∈ C := eqf ▸ C.neg_mem v.property
    have norm : ⟪A f,phase g h hu⟫ = 0 := transverse ⟨_,mem⟩
    have hz : A (S f) ∈ slice g h := by rw [scalar f]; exact inSlice mem
    obtain ⟨t,ht⟩ := gauge_mem_slice g h hu f hz
    have phasef : A f = t • phase g h hu := by
      rw [← scalar f,ht,map_smul]
      rfl
    have af₀ : A f = 0 := inner_self_eq_zero.mp (calc
      ⟪A f,A f⟫ = ⟪A f,t • phase g h hu⟫ := congrArg (fun y => ⟪A f,y⟫) phasef
      _ = 0 := by rw [real_inner_smul_right,norm,mul_zero])
    have f₀ : f = 0 := gauge_injective g hu hr hirr Z scalar
      (show A f = A (Z.subtype 0) by rw [af₀,Z.subtype.map_zero,map_zero])
    have v₀ : v = 0 := Subtype.ext (by
      change (v:Domain g) = 0
      simpa only [af₀,add_zero] using hw)
    rw [v₀,f₀,z₀]
    rfl
  exact fun x y eqn => sub_eq_zero.mp (zero (x-y) ((L.map_sub x y).trans (sub_eq_zero.mpr eqn)))

/-- For finite spatial tests in the ordinary Coulomb slice transverse to the
phase orbit, adding the actual gauge and scalar directions increases the
strict negative spectral count by the number of scalar tests. -/
theorem stationary_index (C Z : Submodule ℝ (Domain g)) [FiniteDimensional ℝ C] [FiniteDimensional ℝ Z]
    (inSlice : C ≤ slice g h) (transverse : ∀ v : C, ⟪(v:Domain g),phase g h hu⟫ = 0)
    (scalar : ∀ z : Z, S z = z) :
    MorseIndex.below (compression A (adaptedLift A C Z).range) 0 =
      MorseIndex.below (compression A C) 0 + (finrank ℝ Z : ℤ) := by
  have ha := operator_symmetric g hu.1 r 1
  let L := adaptedLift A C Z
  have eqv : ((energy A).comp L).Equivalent ((energy A).restrict L.range) :=
    ⟨{toLinearEquiv := LinearEquiv.ofInjective L (lift_injective g hu hr hirr C Z inSlice transverse scalar)
      map_app' := fun _ => rfl}⟩
  have rank := adapted_index A S ha (scalar_symm g) (GaugeModes.scalar_orth g hu)
    (GaugeModes.scalar_square g hu) C Z (fun v => ((mem_slice g h _).mp (inSlice v.property)).1) scalar
    (gauge_injective g hu hr hirr Z scalar)
  rw [compression_count _ _ ha,compression_count _ _ ha]
  exact_mod_cast eqv.sigNeg_eq.symm.trans rank

end Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.GaugeInertia
