import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.LocalScalarCalculus
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.TracefreeEnergy

/-! Restrictions of tensor differential-algebra expressions to coordinate functions. -/

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

/-- Tracefree part of the coordinate Ricci tensor in dimension three. -/
noncomputable def tracefreeTwo {A : Type*} [CommRing A] [Algebra ℝ A] {n : ℕ}
    (d : Fin n → A → A) (G P : Fin n → Fin n → A) (i j : Fin n) : A :=
  ricci d G P i j - (1 / 3 : ℝ) • (scal d G P * G i j)

lemma tracefreeTwo_map {A B : Type*} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {n : ℕ} (φ : A →ₐ[ℝ] B) (d : Fin n → A → A) (d' : Fin n → B → B)
    (hφ : ∀ k f, φ (d k f) = d' k (φ f)) (G P : Fin n → Fin n → A) (i j : Fin n) :
    φ (tracefreeTwo d G P i j) = tracefreeTwo d' (fun a b => φ (G a b)) (fun a b => φ (P a b)) i j := by
  simp only [tracefreeTwo, map_sub, map_smul, map_mul,
    LocAlg.ricci_map φ d d' hφ, LocAlg.scal_map φ d d' hφ]

namespace ScalarChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U s : Set (ℝ × E)} (hU : IsOpen U) (hUs : U ⊆ s)
  {n : ℕ} (b : Fin n → E) {G : Fin n → Fin n → ℝ × E → ℝ}
  (hG : ∀ i j, ContDiffOn ℝ ∞ (G i j) U)
  (hdet : ∀ p ∈ U, (Matrix.of fun i j => G i j p).det ≠ 0)

include hUs in
/-- The local Christoffel symbols represent the ordinary coordinate formula. -/
lemma val_christ_loc (k i j : Fin n) :
    (LocAlg.smoothAlg U).val
      (christ (fun a => ⇑(LocAlg.dDer hU ((0 : ℝ), b a))) (LocAlg.gLoc hG) (LocAlg.PLoc hG hdet) k i j) =
      LocAlg.resU U (christ (fun a => pd s ((0 : ℝ), b a)) G (invMat G) k i j) := by
  rw [LocAlg.christ_map _ _ (fun a => LocAlg.dU U ((0 : ℝ), b a))
    (fun _ _ => LocAlg.val_dDer hU _ _),
    LocAlg.christ_map _ _ (fun a => LocAlg.dU U ((0 : ℝ), b a))
      (fun _ f => LocAlg.resU_pd hU hUs _ f)]
  rfl

include hUs in
/-- The tracefree local tensor represents the ordinary coordinate formula. -/
lemma val_tracefree_loc (i j : Fin n) :
    (LocAlg.smoothAlg U).val
      (tracefreeTwo (fun a => ⇑(LocAlg.dDer hU ((0 : ℝ), b a))) (LocAlg.gLoc hG) (LocAlg.PLoc hG hdet) i j) =
      LocAlg.resU U (tracefreeTwo (fun a => pd s ((0 : ℝ), b a)) G (invMat G) i j) := by
  rw [tracefreeTwo_map _ _ (fun a => LocAlg.dU U ((0 : ℝ), b a))
    (fun _ _ => LocAlg.val_dDer hU _ _),
    tracefreeTwo_map _ _ (fun a => LocAlg.dU U ((0 : ℝ), b a))
      (fun _ f => LocAlg.resU_pd hU hUs _ f)]
  rfl

include hUs in
/-- Covariant differentiation respects local coordinate representatives. -/
lemma val_covDerivativeTwo_of_eq
    (Γ : Fin n → Fin n → Fin n → LocAlg.smoothAlg U)
    (A : Fin n → Fin n → LocAlg.smoothAlg U)
    (Γf : Fin n → Fin n → Fin n → ℝ × E → ℝ) (Af : Fin n → Fin n → ℝ × E → ℝ)
    (hΓ : ∀ k i j, (LocAlg.smoothAlg U).val (Γ k i j) = LocAlg.resU U (Γf k i j))
    (hA : ∀ i j, (LocAlg.smoothAlg U).val (A i j) = LocAlg.resU U (Af i j)) (i j k : Fin n) :
    (LocAlg.smoothAlg U).val
      (covDerivativeTwo (fun a => LocAlg.dDer hU ((0 : ℝ), b a)) Γ A i j k) =
      LocAlg.resU U (fun p => pd s ((0 : ℝ), b i) (Af j k) p -
        (∑ a, Γf a i j p * Af a k p) - ∑ a, Γf a i k p * Af j a p) := by
  simp only [covDerivativeTwo, map_sub, map_sum, map_mul, hΓ, hA,
    val_derivative_of_eq hU hUs _ _ (hA _ _) ((0 : ℝ), b i)]
  ext p
  simp only [Pi.sub_apply, Pi.mul_apply, Finset.sum_apply, LocAlg.resU_apply]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {V : Set X}
  {ι : Type*} [Fintype ι]

lemma val_bundlePair_of_eq
    (G : ι → ι → LocAlg.smoothAlg V) (u v : ι → LocAlg.smoothAlg V)
    (Gf : ι → ι → X → ℝ) (uf vf : ι → X → ℝ)
    (hG : ∀ i j, (LocAlg.smoothAlg V).val (G i j) = LocAlg.resU V (Gf i j))
    (hu : ∀ i, (LocAlg.smoothAlg V).val (u i) = LocAlg.resU V (uf i))
    (hv : ∀ i, (LocAlg.smoothAlg V).val (v i) = LocAlg.resU V (vf i)) :
    (LocAlg.smoothAlg V).val (bundlePair G u v) = LocAlg.resU V (bundlePair Gf uf vf) := by
  simp only [bundlePair, map_sum, map_mul, hG, hu, hv]

lemma val_tensorSquareNorm_of_eq
    (P A : ι → ι → LocAlg.smoothAlg V) (Pf Af : ι → ι → X → ℝ)
    (hP : ∀ i j, (LocAlg.smoothAlg V).val (P i j) = LocAlg.resU V (Pf i j))
    (hA : ∀ i j, (LocAlg.smoothAlg V).val (A i j) = LocAlg.resU V (Af i j)) :
    (LocAlg.smoothAlg V).val (tensorSquareNorm P A) = LocAlg.resU V (tensorSquareNorm Pf Af) := by
  apply val_bundlePair_of_eq
  · intro i j
    simp only [prolongedMetric, map_mul, hP]
  · intro i; exact hA i.1 i.2
  · intro i; exact hA i.1 i.2

lemma val_tensorGradientSquare_of_eq
    (Γ : Fin 3 → Fin 3 → Fin 3 → LocAlg.smoothAlg U)
    (P A : Fin 3 → Fin 3 → LocAlg.smoothAlg U)
    (Pf : Fin 3 → Fin 3 → ℝ × E → ℝ) (DAf : Fin 3 → Fin 3 → Fin 3 → ℝ × E → ℝ)
    (b : Fin 3 → E)
    (hP : ∀ i j, (LocAlg.smoothAlg U).val (P i j) = LocAlg.resU U (Pf i j))
    (hDA : ∀ i j k, (LocAlg.smoothAlg U).val
      (covDerivativeTwo (fun a => LocAlg.dDer hU ((0 : ℝ), b a)) Γ A i j k) = LocAlg.resU U (DAf i j k)) :
    (LocAlg.smoothAlg U).val
      (tensorGradientSquare (fun a => LocAlg.dDer hU ((0 : ℝ), b a)) Γ P A) =
      LocAlg.resU U (bundlePair (prolongedMetric Pf (prolongedMetric Pf Pf))
        (fun p : Fin 3 × (Fin 3 × Fin 3) => DAf p.1 p.2.1 p.2.2)
        (fun p : Fin 3 × (Fin 3 × Fin 3) => DAf p.1 p.2.1 p.2.2)) := by
  apply val_bundlePair_of_eq
  · intro i j
    simp only [prolongedMetric, map_mul, hP]
  · intro i
    rw [← covDerivativeTwo_eq]
    exact hDA _ _ _
  · intro i
    rw [← covDerivativeTwo_eq]
    exact hDA _ _ _

end ScalarChart
end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
