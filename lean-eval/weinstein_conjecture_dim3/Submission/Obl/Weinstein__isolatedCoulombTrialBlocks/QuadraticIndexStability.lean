-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, QuadraticIndexStability.lean.
-- Adapted from this LOT tree, o060/x0156 at 39b6574, QuadraticIndexStability.lean.
-- Adapted from this LOT tree, o058/x0147 at ccc446a, QuadraticIndexStability.lean.
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CoulombIndex

/-! Comparing two finite Hessians on linearly equivalent trial spaces by
their quadratic values in the physical metric. -/

noncomputable section
namespace Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.MorseIndex

open Module Set
open GaugeInertia
open Submission.Obl.Weinstein__hessianSpectralWindows.DiscreteSpectral
open scoped RealInnerProductSpace

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem norm_of_quadratic_bound {T : End ℝ V} (ht : T.IsSymmetric) {M : ℝ} (hM : 0 ≤ M)
    (quad : ∀ v, |⟪T v,v⟫| ≤ M * ‖v‖ ^ 2) (v : V) : ‖T v‖ ≤ M * ‖v‖ := by
  let b := (finite_resolution ht).some
  have hv : v ∈ band T univ := by
    rw [← (ht.eigenvectorBasis rfl).sum_repr v]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨_,mem_univ _,ht.apply_eigenvectorBasis rfl i⟩)
  have h := b.band_upper ht (c := 0) hv hM (fun i _ => by
    have e := quad (b.vector i)
    rw [b.eigen i,real_inner_smul_left,real_inner_self_eq_norm_sq,b.norm_vector i] at e
    simpa only [one_pow,mul_one,sub_zero] using e)
  simpa only [zero_smul,sub_zero] using h

/-- Negative spectral count transfers under an arbitrary linear equivalence
when the discrepancy of Euler quadratic forms is smaller than the spectral
gap in the source metric. -/
theorem below_of_quadratic_close {A : End ℝ V} {B : End ℝ W}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (e : V ≃ₗ[ℝ] W) {δ : ℝ} (hδ : 0 < δ)
    (lower : ∀ x, δ * ‖x‖ ≤ ‖A x‖)
    (close : ∀ x, |⟪B (e x),e x⟫-⟪A x,x⟫| ≤ (δ/2) * ‖x‖^2) :
    below B 0 = below A 0 := by
  let L := e.toLinearMap.toContinuousLinearMap
  let T : End ℝ V := (L.adjoint.comp ((LinearMap.toContinuousLinearMap B).comp L)).toLinearMap
  have pair (x y : V) : ⟪T x,y⟫ = ⟪B (e x),e y⟫ := L.adjoint_inner_left _ _
  have ht : T.IsSymmetric := by
    intro x y
    calc
      _ = ⟪B (e x),e y⟫ := pair x y
      _ = ⟪e x,B (e y)⟫ := hB _ _
      _ = ⟪B (e y),e x⟫ := real_inner_comm _ _
      _ = ⟪T y,x⟫ := (pair y x).symm
      _ = ⟪x,T y⟫ := real_inner_comm _ _
  have eqv : (energy T).Equivalent (energy B) :=
    ⟨{toLinearEquiv := e, map_app' := fun x => (pair x x).symm}⟩
  have gap : Gap A 0 := by
    intro v hv
    have q := lower v
    rw [hv,zero_smul,norm_zero] at q
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right q hδ) (norm_nonneg _))
  have diff : ∀ v, ‖T v-A v‖ ≤ ‖A v‖/2 := by
    intro v
    have b := norm_of_quadratic_bound (ht.sub hA) (half_pos hδ).le (fun w => by
      rw [LinearMap.sub_apply,inner_sub_left,pair]
      exact close w) v
    change ‖T v - A v‖ ≤ (δ/2)*‖v‖ at b
    linarith only [b,lower v]
  calc
    below B 0 = (sigNeg (energy B) : ℤ) := (signature_eq_below hB).symm
    _ = (sigNeg (energy T) : ℤ) := congrArg (fun k : ℕ => (k : ℤ)) eqv.sigNeg_eq.symm
    _ = below T 0 := signature_eq_below ht
    _ = below A 0 := (below_zero_of_relative hA ht gap diff).symm


/-- If a possibly non-orthogonal trial map projects bijectively onto a
gapped reference space, a small discrepancy of the two quadratic values
preserves their exact negative signatures. -/
theorem projected_signature {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (A : End ℝ H) (hA : A.IsSymmetric) (K : Submodule ℝ H) [FiniteDimensional ℝ K]
    (L : X →ₗ[ℝ] H) (bij : Function.Bijective (K.orthogonalProjectionOnto.toLinearMap.comp L))
    {δ : ℝ} (hδ : 0 < δ) (lower : ∀ v : K, δ*‖v‖ ≤ ‖compression A K v‖)
    (close : ∀ a, let y := L a; let x := K.starProjection y
      |⟪A y,y⟫-⟪A x,x⟫| ≤ (δ/2)*‖x‖^2) :
    sigNeg ((energy A).comp L) = sigNeg ((energy A).restrict K) := by
  let F := K.orthogonalProjectionOnto.toLinearMap.comp L
  have inj : Function.Injective L := fun x y he => bij.1 (show F x = F y from congrArg K.orthogonalProjectionOnto he)
  let U := L.range
  let e₁ : X ≃ₗ[ℝ] K := LinearEquiv.ofBijective F bij
  let e₂ : X ≃ₗ[ℝ] U := LinearEquiv.ofInjective L inj
  let e := e₁.symm.trans e₂
  have small (v : K) : |⟪compression A U (e v),e v⟫-⟪compression A K v,v⟫| ≤ (δ/2)*‖v‖^2 := by
    obtain ⟨a,rfl⟩ := bij.2 v
    have ev : (e (F a) : H) = L a := by
      change (e₂ (e₁.symm (e₁ a)) : H) = L a
      rw [e₁.symm_apply_apply]
      rfl
    change |⟪U.orthogonalProjectionOnto (A (e (F a))),e (F a)⟫ -
      ⟪K.orthogonalProjectionOnto (A (F a)),F a⟫| ≤ _
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,ev]
    exact close a
  have same := below_of_quadratic_close (compression_symmetric A K hA)
    (compression_symmetric A U hA) e hδ lower small
  have iso : ((energy A).comp L).Equivalent ((energy A).restrict U) :=
    ⟨{ toLinearEquiv := e₂, map_app' := fun _ => rfl }⟩
  rw [compression_count A U hA,compression_count A K hA] at same
  exact iso.sigNeg_eq.trans (Int.ofNat_inj.mp same)

end Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.MorseIndex
