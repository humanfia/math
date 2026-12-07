import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.InducedConnection
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.JetComponents
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.TensorContractions

/-! Curvature and time variation as sections of induced tensor bundles. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

universe u

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {ι κ : Type u} [Fintype ι] [Fintype κ]

noncomputable def curvatureSection (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R)
    (p : ι × (ι × (κ × κ))) : R := bundleCurvature d A p.1 p.2.1 p.2.2.1 p.2.2.2

def variationSection (dt : Derivation ℝ R R) (A : ι → κ → κ → R)
    (p : ι × (κ × κ)) : R := dt (A p.1 p.2.1 p.2.2)

theorem bundleD_curvatureSection (d : ι → Derivation ℝ R R)
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R) (m i j : ι) (a b : κ) :
    bundleD d (jetConnection (endomorphismConnection A) Γ 2) m (curvatureSection d A)
      (i,(j,(a,b))) = bundleEnd2D d A Γ m (bundleCurvature d A) i j a b := by
  change bundleD d (prolongedConnection (prolongedConnection (endomorphismConnection A) Γ) Γ)
    m (curvatureSection d A) (i,(j,(a,b))) = _
  rw [bundleD_twice_prolonged]
  simp only [bundleD2, bundleEnd2D_eq_endomorphismD, Pi.sub_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, curvatureSection, bundleD_endomorphism]

namespace InducedConnectionRepresentation

variable {d : ι → Derivation ℝ R R} {dt : Derivation ℝ R R}
  {Γ : ι → ι → ι → R} {A : ι → κ → κ → R} {good : (R →ₐ[ℝ] ℝ) → Prop}

theorem curvatureSection_eq (T : InducedConnectionRepresentation d dt Γ A good) :
    curvatureSection d A = arrayLinear (linearJetCoeff (ι := ι) T.operation.coeff 2)
      (curvatureSection d (fun m a b => Γ a m b)) := by
  funext ⟨i,j,a,b⟩
  simp only [linearJetCoeff, linearLift_apply, curvatureSection]
  exact T.curvature_eq i j a b

theorem variationSection_eq (T : InducedConnectionRepresentation d dt Γ A good) :
    variationSection dt A = arrayLinear (linearJetCoeff (ι := ι) T.operation.coeff 1)
      (variationSection dt (fun m a b => Γ a m b)) := by
  funext ⟨i,a,b⟩
  simp only [linearJetCoeff, linearLift_apply, variationSection]
  exact T.variation_eq i a b

theorem higher_curvature_bound (T : InducedConnectionRepresentation d dt Γ A good)
    (φ : R →ₐ[ℝ] ℝ) (hφ : good φ) (n : ℕ) {B : ℝ}
    (hB : ∀ p, |φ (jetSection d
      (jetConnection (endomorphismConnection (fun m a b => Γ a m b)) Γ 2) Γ
      (curvatureSection d (fun m a b => Γ a m b)) n p)| ≤ B)
    (p : JetIndex ι (ι × (ι × (κ × κ))) n) :
    |φ (jetSection d (jetConnection (endomorphismConnection A) Γ 2) Γ
      (curvatureSection d A) n p)| ≤
      Fintype.card (ι × (ι × (ι × ι))) * (T.operation.bound * B) := by
  rw [T.curvatureSection_eq]
  exact abs_parallelLinear_jet_le (T.operation.parallel.jet Γ 2) Γ _ φ
    T.operation.bound_nonneg (linearJetCoeff_bound _ φ T.operation.bound_nonneg
      (T.operation.coeff_bound φ hφ) 2) n hB p

theorem higher_variation_bound (T : InducedConnectionRepresentation d dt Γ A good)
    (φ : R →ₐ[ℝ] ℝ) (hφ : good φ) (n : ℕ) {B : ℝ}
    (hB : ∀ p, |φ (jetSection d
      (jetConnection (endomorphismConnection (fun m a b => Γ a m b)) Γ 1) Γ
      (variationSection dt (fun m a b => Γ a m b)) n p)| ≤ B)
    (p : JetIndex ι (ι × (κ × κ)) n) :
    |φ (jetSection d (jetConnection (endomorphismConnection A) Γ 1) Γ
      (variationSection dt A) n p)| ≤
      Fintype.card (ι × (ι × ι)) * (T.operation.bound * B) := by
  rw [T.variationSection_eq]
  exact abs_parallelLinear_jet_le (T.operation.parallel.jet Γ 1) Γ _ φ
    T.operation.bound_nonneg (linearJetCoeff_bound _ φ T.operation.bound_nonneg
      (T.operation.coeff_bound φ hφ) 1) n hB p

end InducedConnectionRepresentation

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
