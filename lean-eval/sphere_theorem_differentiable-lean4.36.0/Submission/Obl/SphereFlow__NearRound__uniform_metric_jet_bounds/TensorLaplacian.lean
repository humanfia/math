import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.NormalizedEnergy

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

open Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
open Shi

variable {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ}

lemma tensor_inner_symmetric (P : Fin n → Fin n → R) (hP : ∀ i j, P i j=P j i)
    {k : ℕ} (S T : Ten R n k) : Shi.inner P S T = Shi.inner P T S := by
  unfold Shi.inner
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have hp : (∏ i, P (b i) (a i)) = ∏ i, P (a i) (b i) :=
    Finset.prod_congr rfl (fun i _ => hP _ _)
  rw [hp]
  ring

lemma tensor_inner_time_derivative (P : Fin n → Fin n → R) (hP : ∀ i j, P i j=P j i)
    (δ : Derivation ℝ R R) {k : ℕ} (S : Ten R n k) :
    δ (Shi.inner P S S) =
      (∑ a, ∑ b, δ (∏ i, P (a i) (b i))*S a*S b) + 2*Shi.inner P S (dtT δ S) := by
  have he : δ (Shi.inner P S S) =
      (∑ a, ∑ b, δ (∏ i, P (a i) (b i))*S a*S b) +
        Shi.inner P (dtT δ S) S + Shi.inner P S (dtT δ S) := by
    simp only [Shi.inner, dtT, map_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    simp only [Derivation.leibniz, smul_eq_mul]
    ring
  rw [he, tensor_inner_symmetric P hP (dtT δ S) S]
  ring

/-- Recover the spatial norm identity from the accepted norm-evolution identity
by cancellation of all time-derivative terms. -/
lemma tensor_laplacian_identity (D : RFData R n) {k : ℕ} (S : Ten R n k) :
    D.lap0 (Shi.inner D.P S S) =
      2*Shi.inner D.P (D.cv S) (D.cv S) + 2*Shi.inner D.P S (D.lp S) := by
  have he := D.inner_evolution S
  have hh : Shi.inner D.P S (D.heat S) =
      Shi.inner D.P S (dtT D.dt S) - Shi.inner D.P S (D.lp S) := by
    simp only [Shi.inner, RFData.heat, dtT, mul_sub, Finset.sum_sub_distrib]
  rw [tensor_inner_time_derivative D.P D.hP D.dt S, hh] at he
  linear_combination -he

/-- The same spatial identity at a centered normalized-flow evaluation point. -/
lemma normalized_tensor_laplacian (A : NormalizedRFData R n) (q r : R) (hqr : r*q=1)
    (hq : ∀ i, A.d i q=0) (hqt : A.dt q = -2*A.ρ*q) (ev : R →ₐ[ℝ] ℝ)
    (heq : ev q=1) {k : ℕ} (S : Ten R n k) :
    ev (A.lap0 (Shi.inner A.P S S)) =
      2*ev (Shi.inner A.P (A.cv S) (A.cv S)) + 2*ev (Shi.inner A.P S (A.lp S)) := by
  let B := A.rescale q r hqr hq hqt
  have he := congrArg ev (tensor_laplacian_identity B (fun J => q*S J))
  dsimp only [B] at he
  rw [map_add, map_mul, map_mul, map_ofNat, A.energy_lap_rescale q r hqr hq hqt ev heq,
    A.energy_cv_rescale q r hqr hq hqt ev heq] at he
  have hin : ev (Shi.inner B.P (fun J => q*S J) (B.lp (fun J => q*S J))) =
      ev (Shi.inner A.P S (A.lp S)) := by
    have hlp : B.lp (fun J => q*S J) = A.lp S := by
      rw [A.rescale_lp]
      have hl := lapT_const_mul A.d A.Γ A.P q hq S
      change A.lp (fun J => q*S J) = (fun J => q*A.lp S J) at hl
      rw [hl]
      funext J
      rw [← mul_assoc, hqr, one_mul]
    rw [hlp]
    have her : ev r=1 := NormalizedRFData.eval_inverse q r hqr ev heq
    change ev (Shi.inner (fun i j => r*A.P i j) (fun J => q*S J) (A.lp S)) = _
    have hid : A.lp S = fun J => (1 : R)*A.lp S J := by simp
    conv_lhs => rw [hid]
    rw [inner_rescale]
    simp only [map_mul, map_pow, map_one, her, heq, one_pow, one_mul]
  rw [hin] at he
  exact he

/-- A crude contraction bound sufficient for compact elliptic interpolation. -/
lemma tensor_laplacian_pair_bound (A : NormalizedRFData R n) (ev : R →ₐ[ℝ] ℝ)
    {k : ℕ} (S : Ten R n k) {BS BT : ℝ} (hBS : 0 ≤ BS)
    (hP : ∀ i j, |ev (A.P i j)| ≤ 1)
    (hS : ∀ a, |ev (S a)| ≤ BS)
    (hT : ∀ a, |ev (A.cv (A.cv S) a)| ≤ BT) :
    |ev (Shi.inner A.P S (A.lp S))| ≤ (n : ℝ)^k*(n : ℝ)^k*(BS*((n : ℝ)*n*BT)) := by
  have hl (a : Fin k → Fin n) : |ev (A.lp S a)| ≤ (n : ℝ)*n*BT := by
    change |ev (∑ i, ∑ j, A.P i j*A.cv (A.cv S) (Fin.cons i (Fin.cons j a)))| ≤ _
    simp only [map_sum, map_mul]
    have hb := sb_abs_sum2_le
      (fun i j : Fin n => ev (A.P i j)*ev (A.cv (A.cv S) (Fin.cons i (Fin.cons j a)))) BT
      (fun i j => by
        rw [abs_mul]
        exact (mul_le_mul (hP i j) (hT _) (abs_nonneg _) zero_le_one).trans_eq (one_mul BT))
    simpa only [Fintype.card_fin] using hb
  rw [sb_ev_inner]
  simpa only [one_pow, one_mul] using
    sb_abs_inner_le (fun i j => ev (A.P i j)) (fun a => ev (S a)) (fun a => ev (A.lp S a))
      1 BS ((n : ℝ)*n*BT) zero_le_one hBS hP hS hl

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
