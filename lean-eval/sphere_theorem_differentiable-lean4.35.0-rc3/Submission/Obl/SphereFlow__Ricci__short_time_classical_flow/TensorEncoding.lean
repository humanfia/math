import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.FiniteFrame
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.PullbackRegularity

/-! Encoding covariant two-tensors by a finite smooth spanning frame. -/

open Bundle Set
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
namespace SystemGeometry

open Submission.Obl.SphereFlow__quarter_pinched_pic2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
  {κ : Type} [Fintype κ]

noncomputable local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  inferInstanceAs (NormedAddCommGroup E)

noncomputable local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  inferInstanceAs (NormedSpace ℝ E)

namespace SmoothSpanningFrame

noncomputable section

variable (F : SmoothSpanningFrame (I := I) (M := M) κ)

/-- Evaluation of a coefficient vector in the spanning family. -/
def synthesis (x : M) : (κ → ℝ) →ₗ[ℝ] TangentSpace I x where
  toFun v := ∑ a, v a • F.field a x
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum, smul_smul]

@[simp] lemma synthesis_coefficients (x : M) (v : TangentSpace I x) :
    F.synthesis x (F.coefficients x v) = v := F.reconstruct x v

lemma coefficients_injective (x : M) : Function.Injective (F.coefficients x) :=
  Function.LeftInverse.injective (F.synthesis_coefficients x)

/-- The projection onto the coefficient vectors representing tangent vectors. -/
def projection (x : M) : (κ → ℝ) →ₗ[ℝ] (κ → ℝ) :=
  (F.coefficients x).comp (F.synthesis x)

@[simp] lemma projection_coefficients (x : M) (v : TangentSpace I x) :
    F.projection x (F.coefficients x v) = F.coefficients x v := by
  simp [projection]

@[simp] lemma synthesis_projection (x : M) (v : κ → ℝ) :
    F.synthesis x (F.projection x v) = F.synthesis x v := by
  simp [projection]

@[simp] lemma projection_idempotent (x : M) (v : κ → ℝ) :
    F.projection x (F.projection x v) = F.projection x v := by
  simp [projection]

/-- Record the values of a two-tensor on pairs from the spanning family. -/
def encode (x : M) (B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) :
    κ → κ → ℝ := fun a b => B (F.field a x) (F.field b x)

/-- Reconstruct a two-tensor from a matrix of scalar unknowns. -/
def decode (x : M) (U : κ → κ → ℝ) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ where
  toFun v := {
    toFun := fun w => ∑ a, ∑ b, U a b * F.coefficients x v a * F.coefficients x w b
    map_add' w z := by
      simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' c w := by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring }
  map_add' v w := by
    ext z
    simp only [map_add, Pi.add_apply, LinearMap.coe_mk, LinearMap.add_apply,
      mul_add, add_mul, Finset.sum_add_distrib, AddHom.coe_mk]
  map_smul' c v := by
    ext w
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring

@[simp] lemma decode_apply (x : M) (U : κ → κ → ℝ) (v w : TangentSpace I x) :
    F.decode x U v w = ∑ a, ∑ b, U a b * F.coefficients x v a * F.coefficients x w b := rfl

@[simp] lemma decode_encode (x : M)
    (B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) :
    F.decode x (F.encode x B) = B := by
  ext v w
  conv_rhs => rw [← F.reconstruct x v, ← F.reconstruct x w]
  simp only [decode_apply, encode, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

@[simp] lemma decode_add (x : M) (U V : κ → κ → ℝ) :
    F.decode x (U + V) = F.decode x U + F.decode x V := by
  ext v w
  simp [decode, add_mul, Finset.sum_add_distrib]

@[simp] lemma decode_sub (x : M) (U V : κ → κ → ℝ) :
    F.decode x (U - V) = F.decode x U - F.decode x V := by
  ext v w
  simp [decode, sub_mul, Finset.sum_sub_distrib]

@[simp] lemma decode_smul (x : M) (c : ℝ) (U : κ → κ → ℝ) :
    F.decode x (c • U) = c • F.decode x U := by
  ext v w
  simp only [decode_apply, Pi.smul_apply, smul_eq_mul, LinearMap.smul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- The complement diffusion does not alter the reconstructed tensor equation. -/
lemma decode_complement (x : M)
    (B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) (Q : κ → κ → ℝ) :
    F.decode x (F.encode x B + Q - F.encode x (F.decode x Q)) = B := by
  simp only [decode_sub, decode_add, decode_encode]
  abel

lemma decode_symm (x : M) {U : κ → κ → ℝ} (hU : ∀ a b, U a b = U b a)
    (v w : TangentSpace I x) : F.decode x U v w = F.decode x U w v := by
  rw [decode_apply, decode_apply, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [hU b a]
  ring

/-- The reconstructed bilinear form is continuous by finite dimensionality. -/
noncomputable def decodeContinuous (x : M) (U : κ → κ → ℝ) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp (F.decode x U)).toContinuousLinearMap

@[simp] lemma decodeContinuous_apply (x : M) (U : κ → κ → ℝ) (v w : TangentSpace I x) :
    F.decodeContinuous x U v w = F.decode x U v w := rfl

lemma decode_pair_smooth {U : M → κ → κ → ℝ}
    (hU : ∀ a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => U x a b)) (X Y : Fields I M) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => F.decode x (U x) (X x) (Y x)) := by
  apply ContMDiff.sum
  intro a _
  apply ContMDiff.sum
  intro b _
  exact ((hU a b).mul (F.smooth_coefficients a X)).mul (F.smooth_coefficients b Y)

lemma decode_pair_jointlySmooth {D : Set ℝ} {U : ℝ → M → κ → κ → ℝ}
    (hU : ∀ a b, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => U p.1 p.2 a b) (D ×ˢ univ)) (X Y : Fields I M) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => F.decode p.2 (U p.1 p.2) (X p.2) (Y p.2)) (D ×ˢ univ) := by
  intro p hp
  apply ContMDiffWithinAt.sum
  intro a _
  apply ContMDiffWithinAt.sum
  intro b _
  exact ((hU a b p hp).mul
    ((F.smooth_coefficients a X).comp contMDiff_snd).contMDiffAt.contMDiffWithinAt).mul
    ((F.smooth_coefficients b Y).comp contMDiff_snd).contMDiffAt.contMDiffWithinAt


/-- Symmetrization avoids imposing an algebraic constraint on the PDE unknowns. -/
def symmetrize (U : κ → κ → ℝ) : κ → κ → ℝ :=
  fun a b => (U a b + U b a) / 2

lemma symmetrize_symm (U : κ → κ → ℝ) (a b : κ) :
    symmetrize U a b = symmetrize U b a := by simp [symmetrize, add_comm]

lemma symmetrize_eq {U : κ → κ → ℝ} (hU : ∀ a b, U a b = U b a) :
    symmetrize U = U := by
  ext a b
  dsimp [symmetrize]
  rw [hU b a]
  ring

lemma decode_symmetrize (x : M) (U : κ → κ → ℝ) (v w : TangentSpace I x) :
    F.decode x (symmetrize U) v w = (F.decode x U v w + F.decode x U w v) / 2 := by
  have hswap : F.decode x U w v =
      ∑ a, ∑ b, U b a * F.coefficients x v a * F.coefficients x w b := by
    rw [decode_apply, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [hswap, decode_apply, decode_apply, ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b _
  dsimp [symmetrize]
  ring

lemma decode_symmetrize_encode (x : M)
    (B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (hB : ∀ v w, B v w = B w v) :
    F.decode x (symmetrize (F.encode x B)) = B := by
  rw [symmetrize_eq (U := F.encode x B) (fun a b => hB _ _), decode_encode]

lemma decode_symmetrize_complement (x : M)
    (B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (hB : ∀ v w, B v w = B w v) (Q : κ → κ → ℝ) :
    F.decode x (symmetrize (F.encode x B + Q - F.encode x (F.decode x Q))) = B := by
  ext v w
  rw [decode_symmetrize, decode_complement, hB w v]
  ring

lemma decode_hasDerivWithinAt {U : ℝ → κ → κ → ℝ} {U' : κ → κ → ℝ}
    {t : ℝ} {D : Set ℝ} (hU : ∀ a b, HasDerivWithinAt (fun s => U s a b) (U' a b) D t)
    (x : M) (v w : TangentSpace I x) :
    HasDerivWithinAt (fun s => F.decode x (U s) v w) (F.decode x U' v w) D t := by
  apply HasDerivWithinAt.fun_sum
  intro a _
  apply HasDerivWithinAt.fun_sum
  intro b _
  exact ((hU a b).mul_const _).mul_const _

lemma decode_symmetrize_hasDerivWithinAt {U : ℝ → κ → κ → ℝ} {U' : κ → κ → ℝ}
    {t : ℝ} {D : Set ℝ} (hU : ∀ a b, HasDerivWithinAt (fun s => U s a b) (U' a b) D t)
    (x : M) (v w : TangentSpace I x) :
    HasDerivWithinAt (fun s => F.decode x (symmetrize (U s)) v w)
      (F.decode x (symmetrize U') v w) D t :=
  F.decode_hasDerivWithinAt (fun a b => ((hU a b).add (hU b a)).div_const 2) x v w

end

end SmoothSpanningFrame
end SystemGeometry
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
