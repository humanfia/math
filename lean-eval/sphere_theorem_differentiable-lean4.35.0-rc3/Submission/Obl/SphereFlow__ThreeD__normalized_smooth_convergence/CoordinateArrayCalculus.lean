import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.CoordinateJetCalculus
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.IteratedCovariant

/-! Continuous linear reconstruction of finite coordinate derivative arrays. -/

open Finset

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (b : Module.Basis (Fin n) ℝ E)

noncomputable def basisDerivativeReconstruction
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    (Fin n → F) →L[ℝ] (E →L[ℝ] F) :=
  ((b.constr ℝ).trans LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap

lemma basisDerivativeReconstruction_apply_basis
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (v : Fin n → F) (i : Fin n) : basisDerivativeReconstruction b v (b i) = v i :=
  b.constr_basis ℝ v i

variable {κ : Type*} [Fintype κ]

noncomputable def coordinateArrayDerivative : (Fin n × κ → ℝ) →L[ℝ] (E →L[ℝ] (κ → ℝ)) :=
  (basisDerivativeReconstruction b).comp
    (LinearMap.toContinuousLinearMap {
      toFun := fun v i p => v (i,p)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl })

lemma coordinateArrayDerivative_apply_basis (v : Fin n × κ → ℝ) (i : Fin n) (p : κ) :
    coordinateArrayDerivative b v (b i) p = v (i,p) := by
  change basisDerivativeReconstruction b (fun i p => v (i,p)) (b i) p = _
  rw [basisDerivativeReconstruction_apply_basis]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

noncomputable def coordinateConnectionAction (C : W →ₗ[ℝ] (Fin n → κ → κ → ℝ)) :
    W →ₗ[ℝ] (κ → ℝ) →ₗ[ℝ] (Fin n → κ → ℝ) where
  toFun Γ := {
    toFun := fun u i p => -∑ q, C Γ i p q * u q
    map_add' := by
      intro u v
      ext i p
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, neg_add_rev]
      ring
    map_smul' := by
      intro r u
      ext i p
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm, mul_assoc,
        mul_neg, RingHom.id_apply] }
  map_add' := by
    intro Γ Δ
    ext u i p
    change -(∑ q, C (Γ+Δ) i p q * u q) =
      -(∑ q, C Γ i p q * u q) + -(∑ q, C Δ i p q * u q)
    simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, neg_add_rev]
    ring
  map_smul' := by
    intro r Γ
    ext u i p
    change -(∑ q, C (r • Γ) i p q * u q) = r * -(∑ q, C Γ i p q * u q)
    simp only [map_smul, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc, mul_neg]

noncomputable def coordinateConnectionCorrection (C : W →ₗ[ℝ] (Fin n → κ → κ → ℝ)) :
    W →L[ℝ] (κ → ℝ) →L[ℝ] (E →L[ℝ] (κ → ℝ)) :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp
    ((coordinateConnectionAction C).compr₂ (basisDerivativeReconstruction b).toLinearMap)).toContinuousLinearMap

lemma coordinateConnectionCorrection_apply_basis (C : W →ₗ[ℝ] (Fin n → κ → κ → ℝ))
    (Γ : W) (u : κ → ℝ) (i : Fin n) (p : κ) :
    coordinateConnectionCorrection b C Γ u (b i) p = -∑ q, C Γ i p q * u q := by
  change basisDerivativeReconstruction b (fun i p => -∑ q, C Γ i p q * u q) (b i) p = _
  rw [basisDerivativeReconstruction_apply_basis]

lemma array_fderiv_eq_of_basis (C : W →ₗ[ℝ] (Fin n → κ → κ → ℝ))
    (q : E → κ → ℝ) (x : E) (Γ : W) (v : Fin n × κ → ℝ)
    (hd : ∀ i p, fderiv ℝ q x (b i) p = v (i,p) - ∑ r, C Γ i p r * q x r) :
    fderiv ℝ q x = coordinateArrayDerivative b v + coordinateConnectionCorrection b C Γ (q x) := by
  have he : (fderiv ℝ q x).toLinearMap =
      (coordinateArrayDerivative b v + coordinateConnectionCorrection b C Γ (q x)).toLinearMap := by
    apply b.ext
    intro i
    funext p
    change fderiv ℝ q x (b i) p =
      coordinateArrayDerivative b v (b i) p + coordinateConnectionCorrection b C Γ (q x) (b i) p
    rw [coordinateArrayDerivative_apply_basis, coordinateConnectionCorrection_apply_basis, hd]
    rfl
  exact ContinuousLinearMap.ext fun w => DFunLike.congr_fun he w

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
