import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.AlgebraAtPoint
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Germ

open Set Filter Finset
open scoped Topology ContDiff Matrix

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.LocAlg
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.BianchiAux
open TensorConnection

section Formulas
variable {A A' : Type*} [CommRing A] [Algebra ℝ A] [CommRing A'] [Algebra ℝ A']
    {n : ℕ}

/-- The coordinate covariant derivative, written for ordinary differentiation operators. -/
def fourDerivative (d : A → A) (B : Matrix (Fin n) (Fin n) A)
    (R : Four (Fin n) A) : Four (Fin n) A := fun i j k l =>
  d (R i j k l) - ∑ q, (B q i * R q j k l + B q j * R i q k l +
    B q k * R i j q l + B q l * R i j k q)

/-- The coordinate Hessian, including the covariant derivative of its direction slot. -/
def fourHessian (d : Fin n → A → A) (B : Fin n → Matrix (Fin n) (Fin n) A)
    (R : Four (Fin n) A) (a b : Fin n) : Four (Fin n) A := fun i j k l =>
  fourDerivative (d a) (B a) (fourDerivative (d b) (B b) R) i j k l -
    ∑ q, B a q b * fourDerivative (d q) (B q) R i j k l

theorem fourDerivative_map (φ : A →ₐ[ℝ] A') (d : A → A) (d' : A' → A')
    (hd : ∀ f, φ (d f) = d' (φ f)) (B : Matrix (Fin n) (Fin n) A)
    (R : Four (Fin n) A) (i j k l : Fin n) :
    φ (fourDerivative d B R i j k l) =
      fourDerivative d' (B.map φ) (fun i j k l => φ (R i j k l)) i j k l := by
  simp only [fourDerivative, map_sub, map_sum, map_add, map_mul, hd, Matrix.map_apply]

theorem fourHessian_map (φ : A →ₐ[ℝ] A') (d : Fin n → A → A)
    (d' : Fin n → A' → A') (hd : ∀ a f, φ (d a f) = d' a (φ f))
    (B : Fin n → Matrix (Fin n) (Fin n) A) (R : Four (Fin n) A)
    (a b i j k l : Fin n) :
    φ (fourHessian d B R a b i j k l) =
      fourHessian d' (fun a => (B a).map φ) (fun i j k l => φ (R i j k l)) a b i j k l := by
  simp only [fourHessian, map_sub, map_sum, map_mul, fourDerivative_map φ _ _ (hd _),
    Matrix.map_apply]

/-- Ordinary formulas for the curvature Hessian. -/
noncomputable def curvatureHessian (d : Fin n → A → A) (g P : Fin n → Fin n → A)
    (a b : Fin n) : Four (Fin n) A :=
  fourHessian d (fun a q i => christ d g P q a i)
    (fun i j k l => riemLow d g P i j l k) a b

theorem curvatureHessian_map (φ : A →ₐ[ℝ] A') (d : Fin n → A → A)
    (d' : Fin n → A' → A') (hd : ∀ a f, φ (d a f) = d' a (φ f))
    (g P : Fin n → Fin n → A) (a b i j k l : Fin n) :
    φ (curvatureHessian d g P a b i j k l) =
      curvatureHessian d' (fun i j => φ (g i j)) (fun i j => φ (P i j)) a b i j k l := by
  unfold curvatureHessian
  rw [fourHessian_map φ d d' hd]
  simp only [riemLow_map φ d d' hd]
  congr 2
  funext a q r
  exact christ_map φ d d' hd g P q a r

end Formulas

section Local
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {U s : Set (ℝ × E)} {g : Fin n → Fin n → ℝ × E → ℝ}

theorem val_riemLow_loc (hU : IsOpen U) (hUs : U ⊆ s)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (g i j) U)
    (hdet : ∀ p ∈ U, (Matrix.of fun a c => g a c p).det ≠ 0)
    (b : Fin n → E) (i j k l : Fin n) :
    (smoothAlg U).val
        (riemLow (fun a => ⇑(dDer hU (0, b a))) (gLoc hg) (PLoc hg hdet) i j k l) =
      resU U (riemLow (fun a => pd s (0, b a)) g (invMat g) i j k l) := by
  rw [riemLow_map _ _ (fun a => dU U (0, b a)) (fun _ _ => val_dDer hU _ _),
    riemLow_map _ _ (fun a => dU U (0, b a)) (fun _ f => resU_pd hU hUs _ f)]
  rfl

theorem val_curvatureHessian_loc (hU : IsOpen U) (hUs : U ⊆ s)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (g i j) U)
    (hdet : ∀ p ∈ U, (Matrix.of fun a c => g a c p).det ≠ 0)
    (b : Fin n → E) (a c i j k l : Fin n) :
    (smoothAlg U).val
        (curvatureHessian (fun a => ⇑(dDer hU (0, b a)))
          (gLoc hg) (PLoc hg hdet) a c i j k l) =
      resU U (curvatureHessian (fun a => pd s (0, b a)) g (invMat g) a c i j k l) := by
  rw [curvatureHessian_map _ _ (fun a => dU U (0, b a)) (fun _ _ => val_dDer hU _ _),
    curvatureHessian_map _ _ (fun a => dU U (0, b a)) (fun _ f => resU_pd hU hUs _ f)]
  rfl

/-- Hamilton's full curvature evolution for actual smooth coordinate functions,
expressed in a coordinate basis orthonormal at the point of evaluation. -/
theorem local_curvature_evolution (s : Set (ℝ × E)) (p₀ : ℝ × E) (hs : s ∈ 𝓝 p₀)
    (b : Fin n → E) (g : Fin n → Fin n → ℝ × E → ℝ)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (g i j) s)
    (hsymm : ∀ i j, ∀ p ∈ s, g i j p = g j i p)
    (hdet : ∀ p ∈ s, (Matrix.of fun a c => g a c p).det ≠ 0)
    (hflow : ∀ p ∈ interior s, ∀ i j, pd s ((1 : ℝ), (0 : E)) (g i j) p =
      -2 * ricci (fun a => pd s (0, b a)) g (invMat g) i j p)
    (horth : ∀ i j, g i j p₀ = if i = j then 1 else 0) :
    let d := fun a => pd s ((0 : ℝ), b a)
    let R := fun i j k l => riemLow d g (invMat g) i j l k
    let T : CurvatureArray (Fin n) := fun i j k l => R i j k l p₀
    (fun i j k l => pd s ((1 : ℝ), (0 : E)) (R i j k l) p₀) + ricciAction T =
      roughLaplacian (fun a c i j k l => curvatureHessian d g (invMat g) a c i j k l p₀) +
        reaction T := by
  let U := interior s
  have hU : IsOpen U := isOpen_interior
  have hUs : U ⊆ s := interior_subset
  have hp₀ : p₀ ∈ U := mem_interior_iff_mem_nhds.mpr hs
  have hgU : ∀ i j, ContDiffOn ℝ ∞ (g i j) U := fun i j => (hg i j).mono hUs
  have hdetU : ∀ p ∈ U, (Matrix.of fun a c => g a c p).det ≠ 0 :=
    fun p hp => hdet p (hUs hp)
  have hsymmU : ∀ i j, ∀ p ∈ U, g i j p = g j i p :=
    fun i j p hp => hsymm i j p (hUs hp)
  let φ : smoothAlg U →ₐ[ℝ] ℝ :=
    (Pi.evalAlgHom ℝ (fun _ : U => ℝ) ⟨p₀, hp₀⟩).comp (smoothAlg U).val
  have hflowA : ∀ i j, dDer hU (1, (0 : E)) (gLoc hgU i j) =
      (-2 : ℝ) • ricci (fun a => ⇑(dDer hU (0, b a))) (gLoc hgU) (PLoc hgU hdetU) i j := by
    intro i j
    apply eq_of_val_eq
    rw [AlgHom.map_smul_of_tower, val_ricci_loc hU hUs, val_dDer, val_gLoc, ← resU_pd hU hUs]
    funext q
    exact hflow q q.2 i j
  have horthA : ∀ i j, φ (gLoc hgU i j) = if i = j then 1 else 0 := horth
  have h := curvature_evolution_at_orthonormal_point φ
    (fun a => dDer hU (0, b a)) (dDer hU (1, (0 : E)))
    (fun _ _ f => dDer_comm hU _ _ f) (fun _ f => dDer_comm hU _ _ f)
    (gLoc hgU) (PLoc hgU hdetU) (gLoc_symm hgU hsymmU) (PLoc_symm hgU hdetU hsymmU)
    (gLoc_mul_PLoc hgU hdetU) (PLoc_mul_gLoc hgU hdetU) hflowA horthA
  have hR (i j k l : Fin n) : φ (riemLow (fun a => ⇑(dDer hU (0, b a)))
      (gLoc hgU) (PLoc hgU hdetU) i j l k) =
      riemLow (fun a => pd s (0, b a)) g (invMat g) i j l k p₀ :=
    congrFun (val_riemLow_loc hU hUs hgU hdetU b i j l k) ⟨p₀, hp₀⟩
  have htR (i j k l : Fin n) : φ (dDer hU (1, (0 : E))
      (riemLow (fun a => ⇑(dDer hU (0, b a))) (gLoc hgU) (PLoc hgU hdetU) i j l k)) =
      pd s (1, (0 : E)) (riemLow (fun a => pd s (0, b a)) g (invMat g) i j l k) p₀ := by
    dsimp only [φ, AlgHom.comp_apply, Pi.evalAlgHom_apply]
    rw [val_dDer, val_riemLow_loc hU hUs, ← resU_pd hU hUs]
    rfl
  have hH (a c i j k l : Fin n) : φ (hessianFour (fun a => dDer hU (0, b a))
      (bAM (fun a => dDer hU (0, b a)) (gLoc hgU) (PLoc hgU hdetU))
      (fun i j k l => riemLow (fun a => ⇑(dDer hU (0, b a)))
        (gLoc hgU) (PLoc hgU hdetU) i j l k) a c i j k l) =
      curvatureHessian (fun a => pd s (0, b a)) g (invMat g) a c i j k l p₀ :=
    congrFun (val_curvatureHessian_loc hU hUs hgU hdetU b a c i j k l) ⟨p₀, hp₀⟩
  simpa only [hR, htR, hH] using h

end Local
end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
