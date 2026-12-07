import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.Reaction

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization

open Finset

variable {ι : Type*} [Fintype ι]

/-- The action of curvature on the four covariant slots of a tensor. -/
def curvatureAction (R : CurvatureArray ι) (a b i j k l : ι) : ℝ :=
  ∑ q, (R a b q i * R q j k l + R a b q j * R i q k l +
    R a b q k * R i j q l + R a b q l * R i j k q)

/-- The trace of the second covariant derivative in an orthonormal frame. -/
def roughLaplacian (A : ι → ι → CurvatureArray ι) : CurvatureArray ι :=
  fun i j k l => ∑ p, A p p i j k l

/-- The four Ricci endomorphisms acting on a covariant curvature tensor. -/
def ricciAction (R : CurvatureArray ι) : CurvatureArray ι :=
  fun i j k l => ∑ q,
    (ricciArray R i q * R q j k l + ricciArray R j q * R i q k l +
     ricciArray R k q * R i j q l + ricciArray R l q * R i j k q)

/-- The alternating Hessian of Ricci which arises in the variation formula. -/
def ricciHessian (A : ι → ι → CurvatureArray ι) : CurvatureArray ι :=
  fun i j k l => ricciArray (A i k) j l - ricciArray (A i l) j k -
    ricciArray (A j k) i l + ricciArray (A j l) i k

variable (R : CurvatureArray ι)
  (hfirst : ∀ i j k l, R i j k l = -R j i k l)
  (hpair : ∀ i j k l, R i j k l = R k l i j)
  (hcyc : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)
  (A : ι → ι → CurvatureArray ι)
  (hAf : ∀ a b i j k l, A a b i j k l = -A a b j i k l)
  (hAp : ∀ a b i j k l, A a b i j k l = A a b k l i j)
  (hB : ∀ a b i j k l, A a b i j k l + A a i j b k l + A a j b i k l = 0)
  (hcomm : ∀ a b i j k l,
    A a b i j k l - A b a i j k l = -curvatureAction R a b i j k l)

include hAf hAp hB in
/-- Differentiating the contracted second Bianchi identity identifies the
contracted curvature Hessian with the alternating Ricci Hessian. -/
theorem contracted_second_bianchi (a j k l : ι) :
    (∑ p, A a p p j k l) = ricciArray (A a k) j l - ricciArray (A a l) j k := by
  unfold ricciArray
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  have h := hB a p k l p j
  rw [hAp a p k l p j, hAp a k l p p j,
    array_last_skew (A a k) (hAf a k) (hAp a k) p j l p,
    hAp a l p k p j] at h
  linarith

include hAf hAp hB hcomm in
/-- Commuting derivatives in the second Bianchi identity gives the Laplacian
as the Ricci Hessian minus the curvature commutators. -/
theorem roughLaplacian_eq_hessian_sub_commutator (i j k l : ι) :
    roughLaplacian A i j k l = ricciHessian A i j k l -
      ∑ p, (curvatureAction R p i p j k l - curvatureAction R p j p i k l) := by
  have hpoint (p : ι) : A p p i j k l =
      A i p p j k l - A j p p i k l -
      (curvatureAction R p i p j k l - curvatureAction R p j p i k l) := by
    have hb := hB p p i j k l
    rw [hAf p i j p k l] at hb
    linarith [hcomm p i p j k l, hcomm p j p i k l]
  unfold roughLaplacian
  simp_rw [hpoint]
  simp only [sum_sub_distrib]
  rw [contracted_second_bianchi A hAf hAp hB i j k l,
    contracted_second_bianchi A hAf hAp hB j i k l]
  unfold ricciHessian
  ring

include hfirst hpair hcyc in
/-- The contraction of the curvature action is the reaction minus the two
Ricci actions in the first pair of slots. -/
theorem contraction_curvatureAction (i j k l : ι) :
    (∑ p, (curvatureAction R p i p j k l - curvatureAction R p j p i k l)) =
      reaction R i j k l - ∑ q, ricciArray R i q * R q j k l -
        ∑ q, ricciArray R j q * R i q k l := by
  rw [← contracted_commutator R hfirst hpair hcyc i j k l]
  unfold curvatureAction
  apply sum_congr rfl
  intro p _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro q _
  ring

include hfirst hpair hcyc hAf hAp hB hcomm in
/-- The tensor part of Uhlenbeck's calculation: the variation formula, Bianchi,
and covariant-derivative commutation imply exactly `Laplacian + Q` after the
four moving-frame Ricci terms are added. -/
theorem moving_frame_evolution_algebra
    (V : CurvatureArray ι)
    (hV : ∀ i j k l, V i j k l = ricciHessian A i j k l -
      ∑ q, (ricciArray R k q * R i j q l + ricciArray R l q * R i j k q)) :
    V + ricciAction R = roughLaplacian A + reaction R := by
  funext i j k l
  have hl := roughLaplacian_eq_hessian_sub_commutator R A hAf hAp hB hcomm i j k l
  rw [contraction_curvatureAction R hfirst hpair hcyc] at hl
  simp only [Pi.add_apply, ricciAction, sum_add_distrib, hV]
  linarith

end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
