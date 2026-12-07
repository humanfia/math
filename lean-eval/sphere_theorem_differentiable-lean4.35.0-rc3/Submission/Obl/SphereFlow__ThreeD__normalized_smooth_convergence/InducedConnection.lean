import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.EndomorphismLifts

/-! Curvature and time variation of all induced covariant tensor connections. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

universe u

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {ι κ : Type u} [Fintype ι] [Fintype κ]

open Classical in
noncomputable def cotangentEndCoeff (p q : ι × ι) : R :=
  if q = (p.2,p.1) then -1 else 0

theorem cotangentEndCoeff_apply (M : (ι × ι) → R) (a b : ι) :
    arrayLinear (cotangentEndCoeff (R := R)) M (a,b) = -M (b,a) := by
  classical
  simp [arrayLinear, cotangentEndCoeff]

theorem cotangentEndCoeff_parallel
    (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R) :
    IsParallelLinear d (endomorphismConnection (fun i a b => Γ a i b))
      (endomorphismConnection (cotangentConnection Γ)) (cotangentEndCoeff (R := R)) := by
  intro m M
  have he : arrayLinear (cotangentEndCoeff (R := R)) M = (fun p => -M (p.2,p.1)) := by
    funext ⟨a,b⟩
    exact cotangentEndCoeff_apply M a b
  funext ⟨a,b⟩
  rw [he, bundleD_endomorphism, endomorphismD_cotangent, cotangentEndCoeff_apply,
    bundleD_endomorphism]

noncomputable def cotangentEndOperation
    (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R) (good : (R →ₐ[ℝ] ℝ) → Prop) :
    BoundedParallelLinear d (endomorphismConnection (fun i a b => Γ a i b))
      (endomorphismConnection (cotangentConnection Γ)) good where
  coeff := cotangentEndCoeff
  parallel := cotangentEndCoeff_parallel d Γ
  bound := 1
  bound_nonneg := by norm_num
  coeff_bound φ hφ p q := by
    classical
    simp only [cotangentEndCoeff]
    split_ifs <;> simp

/-- A single parallel linear representation simultaneously describes the
connection's curvature and its variation in time. -/
structure InducedConnectionRepresentation
    (d : ι → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (Γ : ι → ι → ι → R) (A : ι → κ → κ → R) (good : (R →ₐ[ℝ] ℝ) → Prop) where
  operation : BoundedParallelLinear d (endomorphismConnection (fun i a b => Γ a i b))
    (endomorphismConnection A) good
  curvature_eq : ∀ i j a b, bundleCurvature d A i j a b =
    arrayLinear operation.coeff (fun p => baseCurvature d Γ p.1 i j p.2) (a,b)
  variation_eq : ∀ i a b, dt (A i a b) =
    arrayLinear operation.coeff (fun p => dt (Γ p.1 i p.2)) (a,b)

noncomputable def cotangentConnectionRepresentation
    (d : ι → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (Γ : ι → ι → ι → R) (good : (R →ₐ[ℝ] ℝ) → Prop) :
    InducedConnectionRepresentation d dt Γ (cotangentConnection Γ) good where
  operation := cotangentEndOperation d Γ good
  curvature_eq i j a b := by
    change bundleCurvature d (cotangentConnection Γ) i j a b =
      arrayLinear cotangentEndCoeff (fun p => baseCurvature d Γ p.1 i j p.2) (a,b)
    rw [cotangent_curvature, cotangentEndCoeff_apply]
  variation_eq i a b := by
    change dt (-Γ b i a) = arrayLinear cotangentEndCoeff (fun p => dt (Γ p.1 i p.2)) (a,b)
    rw [map_neg, cotangentEndCoeff_apply]

theorem liftEndomorphism_separate (F : κ → κ → R) (K : ι → ι → R) (p q : ι × κ) :
    liftEndomorphism F (fun _ _ => 0) p q + liftEndomorphism (fun _ _ => 0) K p q =
      liftEndomorphism F K p q := by
  classical
  simp only [liftEndomorphism, ite_self, sub_zero, zero_sub, sub_eq_add_neg, neg_zero, add_zero, zero_add]

noncomputable def InducedConnectionRepresentation.prolong
    {d : ι → Derivation ℝ R R} {dt : Derivation ℝ R R}
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    {Γ : ι → ι → ι → R} {A : ι → κ → κ → R} {good : (R →ₐ[ℝ] ℝ) → Prop}
    (T : InducedConnectionRepresentation d dt Γ A good) :
    InducedConnectionRepresentation d dt Γ (prolongedConnection A Γ) good where
  operation := ((endomorphismOldOperation d A Γ good).comp T.operation).add
    (endomorphismBaseOperation d A Γ good)
  curvature_eq i j a b := by
    change bundleCurvature d (prolongedConnection A Γ) i j a b =
      arrayLinear ((fun p q => ∑ r, endomorphismOldCoeff p r * T.operation.coeff r q) +
        endomorphismBaseCoeff) (fun p => baseCurvature d Γ p.1 i j p.2) (a,b)
    rw [arrayLinear_coeff_add, arrayLinear_comp]
    simp only [Pi.add_apply, endomorphismOldCoeff_apply, endomorphismBaseCoeff_apply,
      ← T.curvature_eq, liftEndomorphism_separate]
    exact bundleCurvature_prolonged d hd A Γ i j a b
  variation_eq i a b := by
    change dt (prolongedConnection A Γ i a b) =
      arrayLinear ((fun p q => ∑ r, endomorphismOldCoeff p r * T.operation.coeff r q) +
        endomorphismBaseCoeff) (fun p => dt (Γ p.1 i p.2)) (a,b)
    rw [arrayLinear_coeff_add, arrayLinear_comp]
    simp only [Pi.add_apply, endomorphismOldCoeff_apply, endomorphismBaseCoeff_apply,
      ← T.variation_eq, liftEndomorphism_separate]
    classical
    simp only [prolongedConnection, liftEndomorphism, map_sub]
    congr 1 <;> split_ifs <;> simp

noncomputable def covTwoConnectionRepresentation
    (d : ι → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (Γ : ι → ι → ι → R) (good : (R →ₐ[ℝ] ℝ) → Prop) :
    InducedConnectionRepresentation d dt Γ (covTwoConnection Γ) good :=
  (cotangentConnectionRepresentation d dt Γ good).prolong hd

noncomputable def covariantJetConnectionRepresentation
    (d : ι → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (Γ : ι → ι → ι → R) (good : (R →ₐ[ℝ] ℝ) → Prop) :
    (k : ℕ) → InducedConnectionRepresentation d dt Γ (jetConnection (covTwoConnection Γ) Γ k) good
  | 0 => covTwoConnectionRepresentation d dt hd Γ good
  | k+1 => (covariantJetConnectionRepresentation d dt hd Γ good k).prolong hd

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
