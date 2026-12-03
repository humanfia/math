import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.RelativeNoetherShears

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

noncomputable section

namespace SourceShear

variable {n : ℕ}

def transform (r : Fin (n + 1) → ℕ) (c : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun i => if i = 0 then x 0 else x i + c * x 0 ^ r i

theorem continuous_transform (r : Fin (n + 1) → ℕ) (c : ℝ) :
    Continuous (transform r c) := by
  apply continuous_pi
  intro i
  by_cases hi : i = 0 <;> simp only [transform, hi, ite_true, ite_false] <;> fun_prop

theorem transform_neg_inverse (r : Fin (n + 1) → ℕ) (c : ℝ) (x : Fin (n + 1) → ℝ) :
    transform r (-c) (transform r c x) = x := by
  funext i
  by_cases hi : i = 0 <;> simp [transform, hi]

/-- The triangular source shear, independent of every parameter coordinate. -/
def homeomorph (r : Fin (n + 1) → ℕ) (c : ℝ) :
    (Fin (n + 1) → ℝ) ≃ₜ (Fin (n + 1) → ℝ) where
  toFun := transform r c
  invFun := transform r (-c)
  left_inv := transform_neg_inverse r c
  right_inv x := by simpa only [neg_neg] using transform_neg_inverse r (-c) x
  continuous_toFun := continuous_transform r c
  continuous_invFun := continuous_transform r (-c)

/-- Apply one source shear over an arbitrary unchanged parameter space. -/
def relativeHomeomorph (B : Type*) [TopologicalSpace B]
    (r : Fin (n + 1) → ℕ) (c : ℝ) :
    (B × (Fin (n + 1) → ℝ)) ≃ₜ (B × (Fin (n + 1) → ℝ)) :=
  (Homeomorph.refl B).prodCongr (homeomorph r c)

theorem relativeHomeomorph_fst {B : Type*} [TopologicalSpace B]
    (r : Fin (n + 1) → ℕ) (c : ℝ) (z : B × (Fin (n + 1) → ℝ)) :
    (relativeHomeomorph B r c z).1 = z.1 := rfl

theorem transform_abs_le (r : Fin (n + 1) → ℕ) (c M : ℝ)
    (x : Fin (n + 1) → ℝ) (hx : ∀ i, |x i| ≤ M) (i : Fin (n + 1)) :
    |transform r c x i| ≤ max 1 M + |c| * ∑ j, (max 1 M) ^ r j := by
  let A := max 1 M
  have hA : 0 ≤ A := le_trans (by norm_num) (le_max_left _ _)
  have hxA (j : Fin (n + 1)) : |x j| ≤ A := (hx j).trans (le_max_right _ _)
  have hsum : 0 ≤ ∑ j, A ^ r j := Finset.sum_nonneg (fun j _ => pow_nonneg hA _)
  by_cases hi : i = 0
  · simp only [transform, hi, ite_true]
    exact (hxA 0).trans (le_add_of_nonneg_right (mul_nonneg (abs_nonneg c) hsum))
  · simp only [transform, hi, ite_false]
    have hp : |x 0| ^ r i ≤ A ^ r i := pow_le_pow_left₀ (abs_nonneg _) (hxA 0) _
    have hpi : A ^ r i ≤ ∑ j, A ^ r j :=
      Finset.single_le_sum (fun j _ => pow_nonneg hA _) (Finset.mem_univ i)
    calc
      |x i + c * x 0 ^ r i| ≤ |x i| + |c| * |x 0| ^ r i := by
        simpa only [abs_mul, abs_pow] using abs_add_le (x i) (c * x 0 ^ r i)
      _ ≤ A + |c| * ∑ j, A ^ r j :=
        add_le_add (hxA i) (mul_le_mul_of_nonneg_left (hp.trans hpi) (abs_nonneg c))

/-- Both directions of a fixed source shear preserve uniform source bounds. -/
theorem exists_uniform_bound (r : Fin (n + 1) → ℕ) (c M : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x : Fin (n + 1) → ℝ,
      (∀ i, |x i| ≤ M) →
      (∀ i, |homeomorph r c x i| ≤ R) ∧ (∀ i, |(homeomorph r c).symm x i| ≤ R) := by
  refine ⟨max 1 M + |c| * ∑ j, (max 1 M) ^ r j, ?_, ?_⟩
  · positivity
  · intro x hx
    exact ⟨fun i => transform_abs_le r c M x hx i,
      fun i => by
        change |transform r (-c) x i| ≤ _
        simpa only [abs_neg] using transform_abs_le r (-c) M x hx i⟩

/-- Image and preimage of a uniformly source-bounded family are uniformly
source-bounded, without compactness assumptions on the parameter space. -/
theorem exists_uniform_bound_image_preimage {B : Type*} [TopologicalSpace B]
    (r : Fin (n + 1) → ℕ) (c M : ℝ) (S : Set (B × (Fin (n + 1) → ℝ)))
    (hS : ∀ z ∈ S, ∀ i, |z.2 i| ≤ M) :
    ∃ R : ℝ, 0 ≤ R ∧
      (∀ z ∈ relativeHomeomorph B r c '' S, ∀ i, |z.2 i| ≤ R) ∧
      (∀ z ∈ relativeHomeomorph B r c ⁻¹' S, ∀ i, |z.2 i| ≤ R) := by
  obtain ⟨R, hR, hbound⟩ := exists_uniform_bound r c M
  refine ⟨R, hR, ?_, ?_⟩
  · rintro z ⟨w, hw, rfl⟩ i
    exact (hbound w.2 (hS w hw)).1 i
  · intro z hz i
    have hh := (hbound (homeomorph r c z.2) (hS (relativeHomeomorph B r c z) hz)).2 i
    simpa only [Homeomorph.symm_apply_apply] using hh

/-- The algebraic normalization is evaluation after the actual source
homeomorphism, including when the retained polynomial differs symbolically. -/
theorem eval_normalized {R : Type} [CommRing R] [IsDomain R]
    (p q : MvPolynomial (Fin (n + 1)) R) (spec : R →+* ℝ)
    (hqp : MvPolynomial.map spec q = MvPolynomial.map spec p)
    (x : Fin (n + 1) → ℝ) :
    MvPolynomial.eval₂ spec x (NoetherShears.equivalence q q) =
      MvPolynomial.eval₂ spec
        (homeomorph (fun i => (2 + q.totalDegree) ^ i.val) 1 x) p := by
  rw [NoetherShears.eval₂_equivalence]
  change MvPolynomial.eval₂ spec _ q =
    MvPolynomial.eval₂ spec (fun i => if i = 0 then x 0 else
      x i + 1 * x 0 ^ ((2 + q.totalDegree) ^ i.val)) p
  simp only [one_mul, MvPolynomial.eval₂_eq_eval_map, hqp]

end SourceShear

end
end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
