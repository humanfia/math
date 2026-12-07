import Mathlib

open Finset Function

namespace Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization

section DifferentialModule

variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [Fintype ι] [DecidableEq ι]

/-- Differentiating a multilinear tensor with a connection produces a tensor again. -/
def tensorDerivative (d : R →+ R) (D : V →+ V)
    (hd : ∀ a b, d (a * b) = d a * b + a * d b)
    (hD : ∀ a v, D (a • v) = d a • v + a • D v)
    (T : MultilinearMap (RingHom.id R) (fun _ : ι => V) R) :
    MultilinearMap (RingHom.id R) (fun _ : ι => V) R :=
  MultilinearMap.mk' (fun w => d (T w) - ∑ i, T (update w i (D (w i)))) (by
    intro w i x y
    have hc (j : ι) :
        T (update (update w i (x + y)) j (D (update w i (x + y) j))) =
        T (update (update w i x) j (D (update w i x j))) +
        T (update (update w i y) j (D (update w i y j))) := by
      by_cases h : j = i
      · subst j
        simp only [update_self, update_idem, map_add, T.map_update_add]
      · have hij : i ≠ j := Ne.symm h
        simp only [update_of_ne h]
        rw [update_comm hij, update_comm hij, update_comm hij, T.map_update_add]
    simp only [T.map_update_add, map_add, hc, sum_add_distrib]
    abel) (by
    intro w i a x
    have hc (j : ι) :
        T (update (update w i (a • x)) j (D (update w i (a • x) j))) =
        (if j = i then d a * T (update w i x) else 0) +
        a * T (update (update w i x) j (D (update w i x j))) := by
      by_cases h : j = i
      · subst j
        simp only [update_self, update_idem, hD, T.map_update_add, T.map_update_smul,
          RingHom.id_apply, smul_eq_mul, ite_true]
      · have hij : i ≠ j := Ne.symm h
        simp only [update_of_ne h, ite_eq_right h, zero_add]
        rw [update_comm hij, update_comm hij, T.map_update_smul, RingHom.id_apply, smul_eq_mul]
    simp only [T.map_update_smul, RingHom.id_apply, smul_eq_mul, hd, hc, sum_add_distrib,
      sum_ite_eq', mem_univ, ite_true, ← mul_sum]
    ring)

@[simp] lemma tensorDerivative_apply (d : R →+ R) (D : V →+ V)
    (hd : ∀ a b, d (a * b) = d a * b + a * d b)
    (hD : ∀ a v, D (a • v) = d a • v + a • D v)
    (T : MultilinearMap (RingHom.id R) (fun _ : ι => V) R) (w : ι → V) :
    tensorDerivative d D hd hD T w = d (T w) - ∑ i, T (update w i (D (w i))) := rfl

/-- Tensor differentiation is linear over the scalar ring in its direction. -/
def tensorConnection (d : V →ₗ[R] (R →+ R)) (D : V →ₗ[R] (V →+ V))
    (hd : ∀ u a b, d u (a * b) = d u a * b + a * d u b)
    (hD : ∀ u a v, D u (a • v) = d u a • v + a • D u v)
    (T : MultilinearMap (RingHom.id R) (fun _ : ι => V) R) :
    V →ₗ[R] MultilinearMap (RingHom.id R) (fun _ : ι => V) R where
  toFun u := tensorDerivative (d u) (D u) (hd u) (hD u) T
  map_add' u v := by
    ext w
    simp only [tensorDerivative_apply, map_add, AddMonoidHom.add_apply,
      T.map_update_add, sum_add_distrib, MultilinearMap.add_apply]
    abel
  map_smul' a u := by
    ext w
    simp only [tensorDerivative_apply, map_smul, AddMonoidHom.smul_apply,
      T.map_update_smul, RingHom.id_apply, smul_eq_mul, ← mul_sum, MultilinearMap.smul_apply,
      RingHom.id_apply]
    ring

lemma tensorDerivative_add (d : R →+ R) (D : V →+ V)
    (hd : ∀ a b, d (a * b) = d a * b + a * d b)
    (hD : ∀ a v, D (a • v) = d a • v + a • D v)
    (S T : MultilinearMap (RingHom.id R) (fun _ : ι => V) R) :
    tensorDerivative d D hd hD (S + T) =
      tensorDerivative d D hd hD S + tensorDerivative d D hd hD T := by
  ext w
  simp only [tensorDerivative_apply, MultilinearMap.add_apply, map_add, sum_add_distrib]
  abel

lemma tensorDerivative_smul (d : R →+ R) (D : V →+ V)
    (hd : ∀ a b, d (a * b) = d a * b + a * d b)
    (hD : ∀ a v, D (a • v) = d a • v + a • D v)
    (a : R) (T : MultilinearMap (RingHom.id R) (fun _ : ι => V) R) :
    tensorDerivative d D hd hD (a • T) =
      d a • T + a • tensorDerivative d D hd hD T := by
  ext w
  simp only [tensorDerivative_apply, MultilinearMap.add_apply,
    MultilinearMap.smul_apply, smul_eq_mul, hd, ← mul_sum]
  ring

end DifferentialModule

end Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization
