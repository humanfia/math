-- Adapted from this LOT tree, o064/x0160 at 021555a, SpinorSpectrum.lean.
-- Adapted from this LOT tree, o060/x0158 at 1236e5e, SpinorSpectrum.lean.
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Tactic

/-! # Complex spectral coordinates of a circle-invariant real symmetric form -/

noncomputable section
namespace Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.SpinorSpectrum

open Module Function
open scoped ComplexConjugate InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]

/-- A real symmetric form invariant under the quarter turn is the real
part of a Hermitian operator for the complex inner product. -/
theorem hermitian (B : V →L[ℝ] V →L[ℝ] ℝ) (sym : ∀ x y, B x y = B y x)
    (quarter : ∀ x y, B (Complex.I • x) (Complex.I • y) = B x y) :
    ∃ T : V →ₗ[ℂ] V, T.IsSymmetric ∧ ∀ x y, (inner ℂ (T x) y).re = B x y := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  let S (x : V) := (InnerProductSpace.toDual ℂ V).symm (StrongDual.extendRCLike (𝕜 := ℂ) (B x))
  have real_form (x y : V) : (inner ℂ (S x) y).re = B x y := by
    rw [← InnerProductSpace.toDual_apply_apply]
    change (((InnerProductSpace.toDual ℂ V) ((InnerProductSpace.toDual ℂ V).symm _)) y).re = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact StrongDual.re_extendRCLike_apply (𝕜 := ℂ) (B x) y
  have imag_form (x y : V) : (inner ℂ (S x) y).im = -B x (Complex.I • y) := by
    have h := real_form x (Complex.I • y)
    rw [inner_smul_right] at h
    simpa using congrArg Neg.neg h
  have skew (x y : V) : B (Complex.I • x) y = -B x (Complex.I • y) := by
    have h := quarter x (Complex.I • y)
    simpa [smul_smul] using congrArg Neg.neg h
  have hS (x y : V) : inner ℂ (S x) y = inner ℂ x (S y) := by
    rw [← inner_conj_symm x (S y)]
    apply Complex.ext
    · simpa only [Complex.conj_re,real_form] using sym x y
    · simp only [Complex.conj_im,imag_form,neg_neg]
      rw [← skew,sym]
  let T : V →ₗ[ℂ] V := {
    toFun := S
    map_add' := fun x y => by
      apply ext_inner_right ℂ
      intro w
      simp only [hS,inner_add_left]
    map_smul' := fun a x => by
      apply ext_inner_right ℂ
      intro w
      simp only [RingHom.id_apply, hS,inner_smul_left] }
  exact ⟨T,hS,real_form⟩

/-- Complex orthonormal coordinates diagonalize the real form with one
real coefficient for each complex direction. Nonsingularity rules out zero
coefficients. These coordinates commute with every spinor phase. -/
theorem diagonalize (B : V →L[ℝ] V →L[ℝ] ℝ) (sym : ∀ x y, B x y = B y x)
    (quarter : ∀ x y, B (Complex.I • x) (Complex.I • y) = B x y)
    {n : ℕ} (dim : finrank ℂ V = n) :
    ∃ (e : V ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) (a : Fin n → ℝ),
      (∀ x, B x x = ∑ i, a i * ‖e x i‖^2) ∧ (Injective B → ∀ i, a i ≠ 0) := by
  obtain ⟨T,hs,form⟩ := hermitian B sym quarter
  let b := hs.eigenvectorBasis dim
  let w := hs.eigenvalues dim
  refine ⟨b.repr,w,?_,?_⟩
  · intro x
    rw [← form,← b.repr.inner_map_map (T x) x, PiLp.inner_apply,Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show b.repr (T x) i = (w i : ℂ) * b.repr x i from hs.eigenvectorBasis_apply_self_apply dim x i]
    change ((b.repr x i) * conj ((w i : ℂ) * b.repr x i)).re = _
    rw [map_mul, Complex.conj_ofReal, mul_left_comm, Complex.mul_conj]
    rw [← Complex.ofReal_mul,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  · intro hi i zero
    have h := hs.apply_eigenvectorBasis dim i
    change T (b i) = (w i : ℂ) • b i at h
    rw [zero,Complex.ofReal_zero,zero_smul] at h
    have hb : B (b i) = 0 := by
      ext y
      rw [← form,h,inner_zero_left]
      rfl
    exact (b.orthonormal.ne_zero i) (hi (hb.trans (map_zero _).symm))

end Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.SpinorSpectrum
