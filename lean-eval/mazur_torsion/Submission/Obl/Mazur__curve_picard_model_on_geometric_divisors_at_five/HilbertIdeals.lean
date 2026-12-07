import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
open scoped TensorProduct
open Module
noncomputable section
variable {R A T : Type*} [CommRing R] [CommRing A] [CommRing T] [Algebra R A] [Algebra R T]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ι → A}
/-- The linear combination of the chosen elements with coefficients in the base ring. -/
def expand (b : ι → A) (x : ι → T) : T ⊗[R] A := ∑ j, x j ⊗ₜ b j
namespace Point
variable (p : Point R b T)
abbrev project : T ⊗[R] A →ₗ[T] (ι → T) := p.coeff.liftBaseChange T
theorem project_expand (x : ι → T) : p.project (expand b x) = x := by
  ext i
  simp [expand, project, Finset.sum_apply, p.basis]
theorem project_mul (z w : T ⊗[R] A) (i : ι) :
    p.project (z * w) i = ∑ j, p.project w j * p.project (z * (1 ⊗ₜ b j)) i := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp [add_mul, Pi.add_apply, hx, hy, mul_add, Finset.sum_add_distrib]
  | tmul s a =>
    induction w using TensorProduct.inductionOn with
    | add x y hx hy => simp [mul_add, Pi.add_apply, hx, hy, add_mul, Finset.sum_add_distrib]
    | tmul t d =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, project,
        LinearMap.liftBaseChange_tmul, Pi.smul_apply, smul_eq_mul]
      rw [p.product a d i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
/-- The kernel is an ideal because multiplication in the quotient is
determined by multiplying the elements of the fixed basis. -/
def ideal : Ideal (T ⊗[R] A) where
  __ := (LinearMap.ker p.project).toAddSubmonoid
  smul_mem' z w hw := by
    change p.project w = 0 at hw
    change p.project (z * w) = 0
    ext i
    rw [p.project_mul, hw]
    simp
/-- The tautological trivialization of the quotient by the chart ideal. -/
def coordinates : ((T ⊗[R] A) ⧸ p.ideal) ≃ₗ[T] (ι → T) :=
  p.project.quotKerEquivOfSurjective fun x => ⟨expand b x, p.project_expand x⟩
theorem coordinates_mk (z : T ⊗[R] A) : p.coordinates (Ideal.Quotient.mk _ z) = p.project z :=
  rfl
end Point
variable (R T b) in
/-- A finite free quotient in which the given elements constitute a basis. -/
abbrev BasedIdeal := {I : Ideal (T ⊗[R] A) //
  ∃ e : ((T ⊗[R] A) ⧸ I) ≃ₗ[T] (ι → T),
    ∀ j i, e (Ideal.Quotient.mk I (1 ⊗ₜ b j)) i = if j = i then 1 else 0}
def Point.basedIdeal (p : Point R b T) : BasedIdeal R T b :=
  ⟨p.ideal, p.coordinates, fun j i => by
    rw [p.coordinates_mk, LinearMap.liftBaseChange_one_tmul, p.basis]⟩
namespace BasedIdeal
variable (I : BasedIdeal R T b)
def coordinates := I.property.choose
omit [Fintype ι] in
theorem coordinates_basis (j i : ι) :
    I.coordinates (Ideal.Quotient.mk _ (1 ⊗ₜ b j)) i = if j = i then 1 else 0 :=
  I.property.choose_spec j i
theorem coordinates_expand (x : ι → T) :
    I.coordinates (Ideal.Quotient.mk _ (expand b x)) = x := by
  have aux (t : T) (a : A) : t ⊗ₜ[R] a = t • (1 ⊗ₜ a) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  ext i
  change I.coordinates (Ideal.Quotient.mkₐ T I.val (expand b x)) i = x i
  simp only [expand, map_sum, Finset.sum_apply]
  simp_rw [fun j => aux (x j) (b j), map_smul, Pi.smul_apply]
  simp [I.coordinates_basis]
private def fromA : A →ₐ[R] ((T ⊗[R] A) ⧸ I.val) :=
  (Ideal.Quotient.mkₐ R I.val).comp Algebra.TensorProduct.includeRight
private theorem coordinates_product (a d : A) (i : ι) :
    I.coordinates (I.fromA (a * d)) i =
      ∑ j, I.coordinates (I.fromA d) j * I.coordinates (I.fromA (a * b j)) i := by
  have hreconstruct (x : (T ⊗[R] A) ⧸ I.val) :
      x = ∑ j, I.coordinates x j • I.fromA (b j) := by
    apply I.coordinates.injective
    ext i
    simp [Finset.sum_apply, fromA, I.coordinates_basis]
  conv_lhs => rw [map_mul, hreconstruct (I.fromA d), Finset.mul_sum, map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_smul_comm, map_smul, Pi.smul_apply, smul_eq_mul, map_mul I.fromA]
def point : Point R b T where
  coeff := (I.coordinates.toLinearMap.restrictScalars R).comp I.fromA.toLinearMap
  basis := I.coordinates_basis
  product := I.coordinates_product
theorem point_project (z : T ⊗[R] A) :
    I.point.project z = I.coordinates (Ideal.Quotient.mk _ z) := by
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp [hz, hw]
  | tmul t a =>
    rw [LinearMap.liftBaseChange_tmul, show t ⊗ₜ[R] a = t • (1 ⊗ₜ a) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
    exact ((I.coordinates.toLinearMap.comp (Ideal.Quotient.mkₐ T I.val).toLinearMap).map_smul t _).symm
theorem basedIdeal_point : I.point.basedIdeal = I := by
  apply Subtype.ext
  ext z
  change I.point.project z = 0 ↔ _
  rw [I.point_project, EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
end BasedIdeal
theorem Point.point_basedIdeal (p : Point R b T) : p.basedIdeal.point = p := by
  ext a i
  have h : Ideal.Quotient.mk p.ideal (expand b (p.coeff a)) =
      Ideal.Quotient.mk p.ideal (1 ⊗ₜ a) := by
    apply p.coordinates.injective
    simp [p.coordinates_mk, p.project_expand, Point.project]
  exact congrFun ((congrArg p.basedIdeal.coordinates h).symm.trans
    (p.basedIdeal.coordinates_expand (p.coeff a))) i
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
