import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap
import Mathlib.Tactic
namespace Submission.Lib.TorsionAbscissas
open WeierstrassCurve WeierstrassCurve.Affine.Point
noncomputable section
variable {R : Type*} [CommRing R]
def middle (x z y w : R) := x*w+z*y
def firstForm (b₄ b₆ b₈ x z y w : R) :=
  (x*y)^2 - b₄*(x*y)*(z*w) - b₆*(middle x z y w)*(z*w) - b₈*(z*w)^2
def middleForm (b₂ b₄ b₆ x z y w : R) :=
  2*(middle x z y w)*(x*y) + b₂*(x*y)*(z*w) + b₄*(middle x z y w)*(z*w) + b₆*(z*w)^2
/-- The cross-product of the first two symmetric coordinates vanishes. -/
def Relation (b₂ b₄ b₆ b₈ x z y w u v s t : R) : Prop :=
  middle u v s t * firstForm b₄ b₆ b₈ x z y w =
    (u*s) * middleForm b₂ b₄ b₆ x z y w
theorem Relation.map {S : Type*} [CommRing S] {a b c e x z y w u v s t : R}
    (h : Relation a b c e x z y w u v s t) (f : R →+* S) :
    Relation (f a) (f b) (f c) (f e) (f x) (f z) (f y) (f w) (f u) (f v) (f s) (f t) := by
  simpa only [Relation, middle, firstForm, middleForm, map_mul, map_add, map_sub, map_pow,
    map_ofNat] using congrArg f h
/-- Rescale all abscissas by d and choose arbitrary homogeneous representatives. -/
theorem Relation.scale {a b c e x z y w u v s t : R}
    (h : Relation a b c e x z y w u v s t) (d i j k l : R) :
    Relation (d*a) (d^2*b) (d^3*c) (d^4*e) (i*d*x) (i*z) (j*d*y) (j*w)
      (k*d*u) (k*v) (l*d*s) (l*t) := by
  unfold Relation firstForm middleForm middle at h ⊢
  linear_combination (d^5*i^2*j^2*k*l)*h
variable {K : Type*} [Field K] [DecidableEq K] {E : WeierstrassCurve K}
theorem point_relation (P Q : E.toAffine.Point) :
    Relation E.b₂ E.b₄ E.b₆ E.b₈ (P.xRep 0) (P.xRep 1) (Q.xRep 0) (Q.xRep 1)
      ((P+Q).xRep 0) ((P+Q).xRep 1) ((P-Q).xRep 0) ((P-Q).xRep 1) := by
  obtain ⟨c,hc,h⟩ := sym2x_add_sub_eq_addSubMap_sym2x P Q
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  simp only [sym2x_eq, WeierstrassCurve.addSubMap, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply, smul_eq_mul,
    MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_sub, MvPolynomial.eval_X,
    MvPolynomial.eval_C, MvPolynomial.eval_pow] at h₀ h₁
  change c * ((P+Q).xRep 0 * (P-Q).xRep 0) =
    firstForm E.b₄ E.b₆ E.b₈ _ _ _ _ at h₀
  change c * middle ((P+Q).xRep 0) ((P+Q).xRep 1) ((P-Q).xRep 0) ((P-Q).xRep 1) =
    middleForm E.b₂ E.b₄ E.b₆ _ _ _ _ at h₁
  unfold Relation
  rw [← h₀,← h₁]
  ring
omit [DecidableEq K] in
/-- On the cuspidal limiting cubic, the inverse abscissa of nP is
n² times the inverse abscissa of P. The polynomial form includes infinity. -/
theorem cusp_progression (X Z : ℕ → K)
    (hprim : ∀ n, X n = 0 → Z n ≠ 0) (h₀ : X 0 ≠ 0) (hZ : Z 0 = 0) (h₁ : X 1 ≠ 0)
    (h : ∀ n, Relation 0 0 0 0 (X (n+1)) (Z (n+1)) (X 1) (Z 1)
      (X (n+2)) (Z (n+2)) (X n) (Z n)) :
    ∀ n, X n ≠ 0 ∧ Z n / X n = (n:K)^2 * (Z 1 / X 1) := by
  have step (n : ℕ) (hn : X n ≠ 0) (hn' : X (n+1) ≠ 0) :
      X (n+2) ≠ 0 ∧ Z (n+2) / X (n+2) + Z n / X n =
        2*(Z (n+1)/X (n+1) + Z 1/X 1) := by
    have hr := h n
    simp only [Relation,firstForm,middleForm,middle,zero_mul,sub_zero,add_zero] at hr
    have hn₂ : X (n+2) ≠ 0 := by
      intro he
      simp only [he,zero_mul,zero_add] at hr
      exact (mul_ne_zero (mul_ne_zero (hprim _ he) hn) (pow_ne_zero _ (mul_ne_zero hn' h₁))) hr
    refine ⟨hn₂,?_⟩
    field_simp [hn,hn',hn₂,h₁]
    apply (mul_right_cancel₀ (mul_ne_zero hn' h₁))
    linear_combination hr
  intro n
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨h₀,by simp [hZ]⟩
  | one => exact ⟨h₁,by simp⟩
  | more n ih jh =>
    obtain ⟨hn,he⟩ := step n ih.1 jh.1
    rw [ih.2,jh.2] at he
    refine ⟨hn,?_⟩
    push_cast at he ⊢
    linear_combination he
end
end Submission.Lib.TorsionAbscissas
