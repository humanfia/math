import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.RoundAlgebra
import Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.Convert

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

open Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.Shi

variable {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ}

/-- The Ricci gradient as a contraction of the first curvature derivative. -/
def ricciGradientArray (P : Fin n → Fin n → R) (N : Ten R n 5) (v i j : Fin n) : R :=
  ∑ a, ∑ b, P a b*N (Fin.cons v ((Fin.cons a (Fin.cons b ![i,j]) : Fin 4 → Fin n) ∘ perm0231))

lemma normalized_inverse_derivative (A : NormalizedRFData R n)
    (q r : R) (hqr : r*q=1) (hq : ∀ i, A.d i q=0) (hqt : A.dt q = -2*A.ρ*q)
    (m i j : Fin n) :
    A.d m (A.P i j) = -∑ a, (A.P i a*A.Γ j m a+A.Γ i m a*A.P a j) := by
  let B := A.rescale q r hqr hq hqt
  have h := B.dP m i j
  dsimp only [B] at h
  rw [A.rescale_Γ] at h
  change A.d m (r*A.P i j) =
    -∑ a, ((r*A.P i a)*A.Γ j m a+A.Γ i m a*(r*A.P a j)) at h
  rw [deriv_mul_of_constant _ (deriv_inverse_of_constant (A.d m) hqr (hq m))] at h
  have h' := congrArg (fun z => q*z) h
  have hqr' : q*r=1 := by rw [mul_comm]; exact hqr
  rw [← mul_assoc,hqr',one_mul,mul_neg,Finset.mul_sum] at h'
  refine h'.trans (congrArg Neg.neg (Finset.sum_congr rfl (fun a _ => ?_)))
  calc q*((r*A.P i a)*A.Γ j m a+A.Γ i m a*(r*A.P a j)) =
      (q*r)*(A.P i a*A.Γ j m a+A.Γ i m a*A.P a j) := by ring
    _ = _ := by rw [hqr',one_mul]

/-- The normalizing scalar contributes no spatial connection variation. -/
lemma normalized_connection_derivative (A : NormalizedRFData R n)
    (q r : R) (hqr : r*q=1) (hq : ∀ i, A.d i q=0) (hqt : A.dt q = -2*A.ρ*q)
    (p i j : Fin n) :
    A.dt (A.Γ p i j) = -∑ x, A.P p x*
      (ricciGradientArray A.P (A.N 1) i j x + ricciGradientArray A.P (A.N 1) j i x -
        ricciGradientArray A.P (A.N 1) x i j) := by
  let B := A.rescale q r hqr hq hqt
  have hcv (u v w : Fin n) : B.cv B.ric ![u,v,w] = ricciGradientArray A.P (A.N 1) u v w := by
    change B.cv B.ric (Fin.cons u ![v,w]) = _
    rw [B.cvt_cv_ric]
    change (∑ a, ∑ b, (r*A.P a b)*
      (A.rescale q r hqr hq hqt).N 1
        (Fin.cons u ((Fin.cons a (Fin.cons b ![v,w]) : Fin 4 → Fin n) ∘ perm0231))) = _
    rw [A.rescale_N]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    change (r*A.P a b)*(q*A.N 1 _) = A.P a b*A.N 1 _
    calc (r*A.P a b)*(q*A.N 1 _) = (r*q)*(A.P a b*A.N 1 _) := by ring
      _ = _ := by rw [hqr,one_mul]
  have h := B.dt_Γ p i j
  simp_rw [hcv] at h
  change r*A.dt (B.Γ p i j) = -∑ x, (r*A.P p x)*_ at h
  dsimp only [B] at h
  rw [A.rescale_Γ] at h
  have h' := congrArg (fun z => q*z) h
  have hqr' : q*r=1 := by rw [mul_comm]; exact hqr
  rw [← mul_assoc,hqr',one_mul,mul_neg,Finset.mul_sum] at h'
  refine h'.trans (congrArg Neg.neg (Finset.sum_congr rfl (fun x _ => ?_)))
  rw [← mul_assoc,← mul_assoc,hqr',one_mul]

/-- Ordinary differentiation of a covariant curvature jet adds its next jet
and the connection correction in each slot. -/
lemma normalized_curvature_derivative (A : NormalizedRFData R n)
    (m : ℕ) (a : Fin n) (J : Fin (m+4) → Fin n) :
    A.d a (A.N m J) = A.N (m+1) (Fin.cons a J) +
      ∑ l, ∑ p, A.Γ p a (J l)*A.N m (Function.update J l p) := by
  change A.d a (A.N m J) = cov (fun a => ⇑(A.d a)) A.Γ (A.N m) (Fin.cons a J) + _
  simp only [cov,Fin.cons_zero,Fin.tail_cons,Fin.cons_succ]
  ring

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
