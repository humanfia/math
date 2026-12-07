import Submission.Obl.Root.WeakEqualityBridge
import Submission.Obl.Root.OneDimensional
import Submission.Obl.Root.SimplexEquality

/-! Both frozen geometric conclusions from the weak normalized remainder. -/

open SimplexIsotropic

namespace Submission.Obl.Root

open WeakEntropyBridge

/-- The weak normalized remainder suffices for the simplex inequality. -/
theorem simplex_inequality_of_weak_remainder
    (hrem : ∀ m : ℕ, 1 ≤ m → HasNormalizedRemainder m)
    (n : ℕ) (hn : 1 ≤ n) (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsConvexBody K) :
    isotropicConstant K ≤ simplexBound n := by
  by_cases hdim : n=1
  · subst n
    exact (simplex_inequality_one hK).1
  obtain ⟨_,_,hnonneg,hupper,hconcave,hint,hmass,hsecond,hent,_,_⟩ :=
    Submission.Cone.moments n hn K hK (coneDensity K) rfl
      (densityMean (coneDensity K)) rfl (densityCov (coneDensity K)) rfl
      (densityEntropy (coneDensity K)) rfl
  have hbound := WeakEntropyBridge.lower_bound (by omega : 1 ≤ n+1)
    (hrem (n+1) (by omega)) hnonneg hupper hconcave hint hmass hsecond hent
  exact (isotropicConstant_le_iff_cone_entropy_bound n hn K hK).mpr hbound

/-- Equality in the simplex inequality follows from weak transport compactness
and the accepted linear-Jacobian rigidity theorem. -/
theorem simplex_equality_of_weak_remainder
    (hrem : ∀ m : ℕ, 1 ≤ m → HasNormalizedRemainder m)
    (n : ℕ) (hn : 1 ≤ n) (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsConvexBody K) :
    isotropicConstant K=simplexBound n ↔ IsSimplex K := by
  by_cases hdim : n=1
  · subst n
    exact (simplex_inequality_one hK).2
  constructor
  · intro heq
    obtain ⟨_,_,hnonneg,hupper,hconcave,hint,hmass,hsecond,hent,_,_⟩ :=
      Submission.Cone.moments n hn K hK (coneDensity K) rfl
        (densityMean (coneDensity K)) rfl (densityCov (coneDensity K)) rfl
        (densityEntropy (coneDensity K)) rfl
    have hprod := WeakEqualityBridge.equality_implies_product (by omega : 1 ≤ n+1)
      (hrem (n+1) (by omega)) hnonneg hupper hconcave hint hmass hsecond hent
      ((isotropicConstant_eq_iff_cone_entropy_eq n hn K hK).mp heq)
    exact (Submission.Cone.simplex_iff_product n hn K hK (coneDensity K) rfl).mp hprod
  · exact simplex_attains_bound n hn K hK

end Submission.Obl.Root
