-- Adapted from this LOT tree, o008/x0023 at cdadef8, DiscreteSpectral.lean.
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Spectral band estimates on a dense inner product domain -/

noncomputable section

namespace Submission.Obl.Weinstein__hessianSpectralWindows.DiscreteSpectral

open Set Module UniformSpace
open scoped RealInnerProductSpace Topology

universe u

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A complete eigensection expansion, with its vectors in the operator domain
and only finitely many basis vectors in every bounded spectral interval. -/
structure Resolution (A : V →ₗ[ℝ] V) where
  Index : Type u
  basis : HilbertBasis Index ℝ (Completion V)
  vector : Index → V
  value : Index → ℝ
  included : ∀ i, (Completion.toComplₗᵢ (𝕜 := ℝ) (vector i)) = basis i
  eigen : ∀ i, A (vector i) = value i • vector i
  finite : ∀ R : ℝ, {i | |value i| ≤ R}.Finite

/-- Algebraic span on the smooth domain of the eigenspaces in a given set. -/
def band (A : V →ₗ[ℝ] V) (J : Set ℝ) : Submodule ℝ V :=
  Submodule.span ℝ {v | ∃ e ∈ J, A v = e • v}

/-- A real spectral parameter with no nonzero eigenvector on the domain. -/
def Gap (A : V →ₗ[ℝ] V) (e : ℝ) : Prop := ∀ v, A v = e • v → v = 0

variable {A : V →ₗ[ℝ] V} (b : Resolution A)

lemma Resolution.norm_vector (i : b.Index) : ‖b.vector i‖ = 1 := by
  rw [← (Completion.toComplₗᵢ (𝕜 := ℝ)).norm_map (b.vector i), b.included]
  exact b.basis.orthonormal.norm_eq_one i

theorem Resolution.parseval (v : V) :
    HasSum (fun i => (inner ℝ (b.vector i) v)^2) (‖v‖^2) := by
  let T := Completion.toComplₗᵢ (𝕜 := ℝ) (E := V)
  have h := b.basis.hasSum_inner_mul_inner (T v) (T v)
  rw [real_inner_self_eq_norm_sq,T.norm_map] at h
  apply h.congr_fun
  intro i
  simp only [← b.included i, show Completion.toComplₗᵢ (𝕜 := ℝ) (E := V) = T from rfl,
    T.inner_map_map, real_inner_comm v (b.vector i),sq]

theorem Resolution.shift_coefficient (hA : A.IsSymmetric) (c : ℝ) (v : V) (i : b.Index) :
    inner ℝ (b.vector i) (A v - c • v) = (b.value i-c) * inner ℝ (b.vector i) v := by
  rw [inner_sub_right, ← hA (b.vector i) v,b.eigen,real_inner_smul_left,real_inner_smul_right]
  ring

lemma Resolution.orthogonal_eigen (hA : A.IsSymmetric) {v : V} {e : ℝ}
    (hv : A v = e • v) {i : b.Index} (hi : b.value i ≠ e) : inner ℝ (b.vector i) v = 0 := by
  have h := hA (b.vector i) v
  rw [b.eigen,hv,real_inner_smul_left,real_inner_smul_right] at h
  exact (mul_eq_zero.mp (show (b.value i-e)*inner ℝ (b.vector i) v = 0 by linarith only [h])).resolve_left
    (sub_ne_zero.mpr hi)

lemma Resolution.band_coefficient (hA : A.IsSymmetric) {J : Set ℝ} {v : V}
    (hv : v ∈ band A J) {i : b.Index} (hi : b.value i ∉ J) : inner ℝ (b.vector i) v = 0 := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨e,he,ev⟩ := hv
    exact b.orthogonal_eigen hA ev (fun h => hi (h ▸ he))
  | zero => exact inner_zero_right _
  | add x y _ _ hx hy => simp [inner_add_right,hx,hy]
  | smul k x _ hx => simp [real_inner_smul_right,hx]

lemma Resolution.mem_band {J : Set ℝ} {i : b.Index} (hi : b.value i ∈ J) : b.vector i ∈ band A J :=
  Submodule.subset_span ⟨_,hi,b.eigen i⟩

lemma Resolution.orthogonal_coefficient {J : Set ℝ} {v : V} (hv : v ∈ (band A J)ᗮ)
    {i : b.Index} (hi : b.value i ∈ J) : inner ℝ (b.vector i) v = 0 :=
  (Submodule.mem_orthogonal _ _).mp hv _ (b.mem_band hi)

/-- Spectral weight outside the band vanishes and the interval controls the norm
of the shifted operator on its algebraic spectral span. -/
theorem Resolution.band_upper (hA : A.IsSymmetric) {J : Set ℝ} {v : V}
    (hv : v ∈ band A J) {c D : ℝ} (hD : 0 ≤ D)
    (h : ∀ i, b.value i ∈ J → |b.value i-c| ≤ D) :
    ‖A v-c•v‖ ≤ D*‖v‖ := by
  have l := b.parseval (A v-c•v)
  have r := (b.parseval v).mul_left (D^2)
  apply le_of_sq_le_sq _ (mul_nonneg hD (norm_nonneg _))
  rw [mul_pow]
  apply hasSum_le _ l r
  intro i
  rw [b.shift_coefficient hA, mul_pow]
  by_cases hi : b.value i ∈ J
  · have d := (sq_le_sq₀ (abs_nonneg _) hD).mpr (h i hi)
    rw [sq_abs] at d
    exact mul_le_mul_of_nonneg_right d (sq_nonneg _)
  · simp [b.band_coefficient hA hv hi]

/-- The shifted operator has a lower bound on the orthogonal complement of a band. -/
theorem Resolution.band_lower (hA : A.IsSymmetric) {J : Set ℝ} {v : V}
    (hv : v ∈ (band A J)ᗮ) {c D : ℝ} (hD : 0 ≤ D)
    (h : ∀ i, b.value i ∉ J → D ≤ |b.value i-c|) :
    D*‖v‖ ≤ ‖A v-c•v‖ := by
  have l := (b.parseval v).mul_left (D^2)
  have r := b.parseval (A v-c•v)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow]
  apply hasSum_le _ l r
  intro i
  rw [b.shift_coefficient hA, mul_pow]
  by_cases hi : b.value i ∈ J
  · simp [b.orthogonal_coefficient hv hi]
  · have d := (sq_le_sq₀ hD (abs_nonneg _)).mpr (h i hi)
    rw [sq_abs] at d
    exact mul_le_mul_of_nonneg_right d (sq_nonneg _)

include b in
/-- Discreteness of the resolution implies finite-dimensionality for the frozen
algebraic spans, including when they are computed on the original smooth domain. -/
theorem Resolution.finite_band (hA : A.IsSymmetric) {J : Set ℝ} {R : ℝ}
    (hJ : ∀ e ∈ J, |e| ≤ R) : FiniteDimensional ℝ (band A J) := by
  classical
  let s := (b.finite R).toFinset
  let coords : band A J →ₗ[ℝ] ((i : ↥s) → ℝ) :=
    LinearMap.pi fun i => (((innerSL ℝ (b.vector i.val)).toLinearMap).comp (band A J).subtype)
  apply FiniteDimensional.of_injective coords
  apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro v hv
  have hz (i : b.Index) : inner ℝ (b.vector i) (v : V) = 0 := by
    by_cases hi : i ∈ s
    · exact congrFun hv ⟨i,hi⟩
    · apply b.band_coefficient hA v.property
      exact fun he => hi ((b.finite R).mem_toFinset.mpr (hJ _ he))
  have h := (b.parseval (v : V)).tsum_eq
  simp only [hz,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,tsum_zero] at h
  exact Subtype.ext ((norm_eq_zero.mp (eq_zero_of_pow_eq_zero h.symm)) : (v : V) = 0)

end Submission.Obl.Weinstein__hessianSpectralWindows.DiscreteSpectral
