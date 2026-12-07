import Mathlib
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
open MvPolynomial
open scoped BigOperators
noncomputable section
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → A)
variable (T : Type*) [CommRing T] [Algebra R T]
variable (R) in
/-- Coefficients of the images of elements of `A` in the basis given by `b`. -/
structure Point where
  coeff : A →ₗ[R] (ι → T)
  basis (j i : ι) : coeff (b j) i = if j = i then 1 else 0
  product (a d : A) (i : ι) :
    coeff (a * d) i = ∑ j, coeff d j * coeff (a * b j) i
variable {T}
variable {U : Type*} [CommRing U] [Algebra R U]
/-- Apply a scalar homomorphism to the quotient coefficients. -/
def Point.map (h : T →ₐ[R] U) (p : Point R b T) : Point R b U where
  coeff :=
    { toFun := fun a i => h (p.coeff a i)
      map_add' := by intro a d; ext i; simp
      map_smul' := by intro r a; ext i; simp }
  basis j i := by dsimp; rw [p.basis]; split <;> simp
  product a d i := by
    dsimp
    simpa only [map_sum, map_mul] using congrArg h (p.product a d i)
variable (R) in
/-- Defining equations for the coefficient functions. -/
inductive Equation : MvPolynomial (A × ι) R → Prop where
  | add (a d : A) (i : ι) : Equation (X (a + d, i) - (X (a, i) + X (d, i)))
  | smul (r : R) (a : A) (i : ι) : Equation (X (r • a, i) - C r * X (a, i))
  | basis (j i : ι) : Equation (X (b j, i) - (if j = i then 1 else 0))
  | product (a d : A) (i : ι) :
      Equation (X (a * d, i) - ∑ j, X (d, j) * X (a * b j, i))
variable (R) in
abbrev chartIdeal := Ideal.span {f | Equation R b f}
variable (R) in
/-- The coordinate ring of the chart with basis `b`. -/
abbrev CoordinateRing := MvPolynomial (A × ι) R ⧸ chartIdeal R b
private abbrev coord (a : A) (i : ι) : CoordinateRing R b :=
  Ideal.Quotient.mk _ (X (a, i))
private theorem relation {f : MvPolynomial (A × ι) R} (hf : Equation R b f) :
    Ideal.Quotient.mk (chartIdeal R b) f = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hf)
/-- Coefficients in the universal quotient. -/
def universal : Point R b (CoordinateRing R b) where
  coeff :=
    { toFun := coord b
      map_add' := by
        intro a d
        ext i
        have h := relation (R := R) b (.add a d i)
        rw [map_sub, map_add] at h
        exact sub_eq_zero.mp h
      map_smul' := by
        intro r a
        ext i
        simp only [RingHom.id_apply, Pi.smul_apply, Algebra.smul_def r (coord b a i)]
        have h := relation (R := R) b (.smul r a i)
        rw [map_sub, map_mul] at h
        exact sub_eq_zero.mp h }
  basis j i := by
    have h := relation (R := R) b (.basis j i)
    rw [map_sub] at h
    have h' := sub_eq_zero.mp h
    split <;> rename_i he
    · rwa [ite_eq_left he, map_one] at h'
    · rwa [ite_eq_right he, map_zero] at h'
  product a d i := by
    have h := relation (R := R) b (.product a d i)
    simp only [map_sub, map_sum, map_mul] at h
    exact sub_eq_zero.mp h
variable {b}
/-- The map on coordinate rings corresponding to a point of the chart. -/
def classify (p : Point R b T) : CoordinateRing R b →ₐ[R] T :=
  Ideal.Quotient.liftₐ _ (aeval (fun s : A × ι => p.coeff s.1 s.2)) <| by
    change chartIdeal R b ≤ RingHom.ker (aeval (fun s : A × ι => p.coeff s.1 s.2)).toRingHom
    apply Ideal.span_le.mpr
    rintro f hf
    change aeval (fun s : A × ι => p.coeff s.1 s.2) f = 0
    cases hf with
    | add a d i => simp
    | smul r a i => simp [Algebra.smul_def r (p.coeff a i)]
    | basis j i => by_cases h : j = i <;> simp [p.basis, h]
    | product a d i => simp [p.product a d i]
@[simp] theorem classify_coord (p : Point R b T) (a : A) (i : ι) :
    classify p (coord b a i) = p.coeff a i := by
  exact aeval_X _ _
@[ext] theorem Point.ext {p q : Point R b T} (h : ∀ a i, p.coeff a i = q.coeff a i) : p = q := by
  cases p
  cases q
  congr 1
  ext a i
  exact h _ _
/-- The affine chart represents coefficient systems over arbitrary base algebras. -/
def homEquiv : (CoordinateRing R b →ₐ[R] T) ≃ Point R b T where
  toFun f := (universal b).map b f
  invFun := classify
  left_inv f := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro x
    exact classify_coord _ _ _
  right_inv p := by
    ext a i
    exact classify_coord _ _ _
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
