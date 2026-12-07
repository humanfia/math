import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.RelativePolynomialFamilies
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.RelativeSourceGeometry

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

noncomputable section

/-- Flatten source and parameter monomials without specializing either. -/
def flattenSourceCoefficient {κ : Type} (n : ℕ) :
    MvPolynomial (Fin n) (MvPolynomial κ ℝ) →+* MvPolynomial (Fin n ⊕ κ) ℝ :=
  (MvPolynomial.sumAlgEquiv ℝ (Fin n) κ).symm.toRingHom

theorem eval_flattenSourceCoefficient {κ : Type} {n : ℕ}
    (p : MvPolynomial (Fin n) (MvPolynomial κ ℝ)) (x : Fin n → ℝ) (v : κ → ℝ) :
    MvPolynomial.eval (Sum.elim x v) (flattenSourceCoefficient n p) =
      MvPolynomial.eval₂ (MvPolynomial.eval v) x p := by
  change MvPolynomial.eval (Sum.elim x v)
    ((MvPolynomial.sumAlgEquiv ℝ (Fin n) κ).symm p) = _
  simpa only [sourcePolynomialCore, AlgEquiv.apply_symm_apply] using
      (sourcePolynomialCore_eval ((MvPolynomial.sumAlgEquiv ℝ (Fin n) κ).symm p) x v).symm

theorem eval₂_finSuccEquiv {R : Type} [CommSemiring R] {n : ℕ}
    (φ : R →+* ℝ) (x : Fin n → ℝ) (t : ℝ)
    (p : MvPolynomial (Fin (n + 1)) R) :
    Polynomial.eval₂ (MvPolynomial.eval₂Hom φ x) t (MvPolynomial.finSuccEquiv R n p) =
      MvPolynomial.eval₂ φ (Fin.cons t x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [MvPolynomial.finSuccEquiv_X_zero, hp]
    · simp [MvPolynomial.finSuccEquiv_X_succ, hp]

/-- Separate the first source coordinate and flatten all other coordinates. -/
def verticalPolynomialOfSource {κ : Type} {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) (MvPolynomial κ ℝ)) :
    Polynomial (MvPolynomial (Fin n ⊕ κ) ℝ) :=
  (MvPolynomial.finSuccEquiv (MvPolynomial κ ℝ) n p).map (flattenSourceCoefficient n)

theorem verticalPolynomialOfSource_eval {κ : Type} {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) (MvPolynomial κ ℝ))
    (x : Fin n → ℝ) (v : κ → ℝ) (t : ℝ) :
    Polynomial.eval₂ (MvPolynomial.eval (Sum.elim x v)) t (verticalPolynomialOfSource p) =
      MvPolynomial.eval₂ (MvPolynomial.eval v) (Fin.cons t x) p := by
  unfold verticalPolynomialOfSource
  rw [Polynomial.eval₂_map]
  have hφ : (MvPolynomial.eval (Sum.elim x v)).comp (flattenSourceCoefficient n) =
      MvPolynomial.eval₂Hom (MvPolynomial.eval v) x := by
    apply RingHom.ext
    intro h
    exact eval_flattenSourceCoefficient h x v
  rw [hφ, eval₂_finSuccEquiv]

/-- A literal polynomial in the first normalized source coordinate. -/
def normalizedVerticalPolynomial {κ : Type} {n : ℕ}
    (q : MvPolynomial (Fin (n + 1)) (MvPolynomial κ ℝ)) :
    Polynomial (MvPolynomial (Fin n ⊕ κ) ℝ) :=
  verticalPolynomialOfSource (NoetherShears.equivalence q q)

theorem normalizedVerticalPolynomial_natDegree {κ : Type} {n : ℕ}
    (q : MvPolynomial (Fin (n + 1)) (MvPolynomial κ ℝ)) :
    (normalizedVerticalPolynomial q).natDegree =
      (MvPolynomial.finSuccEquiv (MvPolynomial κ ℝ) n
        (NoetherShears.equivalence q q)).natDegree := by
  exact Polynomial.natDegree_map_eq_of_injective
    (MvPolynomial.sumAlgEquiv ℝ (Fin n) κ).symm.injective _

theorem normalizedVerticalPolynomial_map {κ : Type} {n : ℕ}
    (q : MvPolynomial (Fin (n + 1)) (MvPolynomial κ ℝ))
    (x : Fin n → ℝ) (v : κ → ℝ) :
    (normalizedVerticalPolynomial q).map (MvPolynomial.eval (Sum.elim x v)) =
      (MvPolynomial.finSuccEquiv (MvPolynomial κ ℝ) n
        (NoetherShears.equivalence q q)).map (MvPolynomial.eval₂Hom (MvPolynomial.eval v) x) := by
  unfold normalizedVerticalPolynomial verticalPolynomialOfSource
  rw [Polynomial.map_map]
  congr 1
  apply RingHom.ext
  intro h
  exact eval_flattenSourceCoefficient h x v

/-- The normalized vertical degree is fixed at every relative parameter and
every remaining source coordinate, even on lower-dimensional parameter images. -/
theorem normalizedVerticalPolynomial_fixed_degree
    {B κ : Type} {n : ℕ} [TopologicalSpace B]
    (q : MvPolynomial (Fin (n + 1)) (MvPolynomial κ ℝ))
    (a : MvPolynomial κ ℝ) (u : B → (κ → ℝ))
    (hlead : (MvPolynomial.finSuccEquiv (MvPolynomial κ ℝ) n
      (NoetherShears.equivalence q q)).leadingCoeff = MvPolynomial.C a)
    (ha : ∀ b : B, MvPolynomial.eval (u b) a ≠ 0) (b : B) (x : Fin n → ℝ) :
    ((normalizedVerticalPolynomial q).map (MvPolynomial.eval (Sum.elim x (u b)))).natDegree =
      (normalizedVerticalPolynomial q).natDegree ∧
    (normalizedVerticalPolynomial q).map (MvPolynomial.eval (Sum.elim x (u b))) ≠ 0 := by
  rw [normalizedVerticalPolynomial_map, normalizedVerticalPolynomial_natDegree]
  exact relative_source_specialization_fixed_degree n q a u hlead ha b x

theorem continuous_source_parameter_coordinates {B κ : Type} {n : ℕ}
    [TopologicalSpace B] (u : B → (κ → ℝ)) (hu : Continuous u) :
    Continuous (fun z : B × (Fin n → ℝ) => Sum.elim z.2 (u z.1)) := by
  apply continuous_pi
  intro i
  cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop

/-- Evaluation agrees with the original source polynomial after the actual
triangular source homeomorphism, including trimmed coefficients. -/
theorem normalizedVerticalPolynomial_eval {κ : Type} {n : ℕ}
    (p q : MvPolynomial (Fin (n + 1)) (MvPolynomial κ ℝ))
    (v : κ → ℝ)
    (hqp : MvPolynomial.map (MvPolynomial.eval v) q =
      MvPolynomial.map (MvPolynomial.eval v) p)
    (x : Fin n → ℝ) (t : ℝ) :
    Polynomial.eval₂ (MvPolynomial.eval (Sum.elim x v)) t (normalizedVerticalPolynomial q) =
      MvPolynomial.eval₂ (MvPolynomial.eval v)
        (SourceShear.homeomorph (fun i => (2 + q.totalDegree) ^ i.val) 1 (Fin.cons t x)) p := by
  rw [normalizedVerticalPolynomial, verticalPolynomialOfSource_eval]
  exact SourceShear.eval_normalized p q (MvPolynomial.eval v) hqp (Fin.cons t x)

theorem normalizedVerticalPolynomial_family_roots
    {I κ : Type} {n : ℕ} (p : I → MvPolynomial (Fin (n + 1)) (MvPolynomial κ ℝ))
    (s : Finset I) (q : MvPolynomial (Fin (n + 1)) (MvPolynomial κ ℝ))
    (v : κ → ℝ)
    (hqp : MvPolynomial.map (MvPolynomial.eval v) q =
      MvPolynomial.map (MvPolynomial.eval v) (∏ i ∈ s, p i))
    (x : Fin n → ℝ) (t : ℝ) :
    Polynomial.eval₂ (MvPolynomial.eval (Sum.elim x v)) t (normalizedVerticalPolynomial q) = 0 ↔
      ∃ i ∈ s, MvPolynomial.eval₂ (MvPolynomial.eval v)
        (SourceShear.homeomorph (fun j => (2 + q.totalDegree) ^ j.val) 1 (Fin.cons t x)) (p i) = 0 := by
  rw [normalizedVerticalPolynomial_eval _ _ _ hqp]
  change (MvPolynomial.eval₂Hom (MvPolynomial.eval v) _) (∏ i ∈ s, p i) = 0 ↔ _
  rw [map_prod, Finset.prod_eq_zero_iff]
  rfl

end
end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
