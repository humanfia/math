import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.CommutatorOperations

/-! The differentiated heat reaction as four parallel quadratic operations. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

universe u

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {ι κ : Type u} [Fintype ι] [Fintype κ]

theorem jetReaction_succ_operations
    (d : ι → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (hdt : ∀ i f, dt (d i f) = d i (dt f))
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (hΓ : ∀ k i j, Γ k i j = Γ k j i) (P : ι → ι → R)
    (hPs : ∀ i j, P i j = P j i)
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (good : (R →ₐ[ℝ] ℝ) → Prop) (hP0 : ∀ φ, good φ → ∀ i j, |φ (P i j)| ≤ 1)
    (u : κ → R) (k : ℕ) :
    let Ak := jetConnection A Γ k
    let uk := jetSection d A Γ u k
    let U := jetSection d A Γ u (k+1)
    jetReaction d dt A Γ P u (k+1) =
      (fun p => bundleD d Ak p.1 (jetReaction d dt A Γ P u k) p.2) +
        arrayBilinear (variationActionOperation d Ak Γ good).coeff (variationSection dt Ak) uk -
        arrayBilinear (curvatureGradientOperation d Ak Γ P hP good hP0).coeff (curvatureSection d Ak) U -
        arrayBilinear (prolongedCurvatureOperation d Ak Γ P hP good hP0).coeff
          (curvatureSection d (jetConnection A Γ (k+1))) U -
        arrayBilinear (curvatureDerivativeOperation d Ak Γ P hP good hP0).coeff
          (jetSection d (jetConnection (endomorphismConnection Ak) Γ 2) Γ (curvatureSection d Ak) 1) uk := by
  dsimp only
  funext ⟨m,a⟩
  rw [jetReaction_succ d dt hd hdt A Γ hΓ P hPs hP]
  simp only [Pi.add_apply, Pi.sub_apply, variationActionOperation_apply,
    curvatureGradientOperation_apply d _ Γ P hPs hP good hP0,
    prolongedCurvatureOperation_apply, curvatureDerivativeOperation_apply]
  simp only [variationSection, curvatureSection]
  have hcurv (i j : ι) :
      (∑ q, bundleCurvature d (jetConnection A Γ (k+1)) i m (j,a) q *
        jetSection d A Γ u (k+1) q) =
      (∑ b, bundleCurvature d (jetConnection A Γ k) i m a b *
        bundleD d (jetConnection A Γ k) j (jetSection d A Γ u k) b) -
        ∑ l, baseCurvature d Γ l i m j *
          bundleD d (jetConnection A Γ k) l (jetSection d A Γ u k) a :=
    prolonged_curvature_action d hd (jetConnection A Γ k) Γ (jetSection d A Γ u (k+1)) i m j a
  rw [show (fun i => ∑ j, P i j * ∑ q, bundleCurvature d (jetConnection A Γ (k+1)) i m (j,a) q *
      jetSection d A Γ u (k+1) q) =
    (fun i => ∑ j, P i j * ((∑ b, bundleCurvature d (jetConnection A Γ k) i m a b *
      bundleD d (jetConnection A Γ k) j (jetSection d A Γ u k) b) -
      ∑ l, baseCurvature d Γ l i m j * bundleD d (jetConnection A Γ k) l (jetSection d A Γ u k) a)) by
        funext i; exact sum_congr rfl fun j _ => congrArg (P i j * ·) (hcurv i j)]
  have hder (i j : ι) (b : JetIndex ι κ k) :
      bundleD d (jetConnection (jetConnection (endomorphismConnection (jetConnection A Γ k)) Γ 2) Γ 0)
        i (curvatureSection d (jetConnection A Γ k)) (j,(m,(a,b))) =
      bundleEnd2D d (jetConnection A Γ k) Γ i (bundleCurvature d (jetConnection A Γ k)) j m a b :=
    bundleD_curvatureSection d (jetConnection A Γ k) Γ i j m a b
  simp only [hder, jetSection, mul_add, mul_sub, mul_sum, sum_add_distrib, sum_sub_distrib, two_mul]
  ring

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
