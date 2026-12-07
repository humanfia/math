import Submission.Obl.Root.GaussianWeakGradient
import Submission.Obl.Entropy__transport_covariance_completion.Completion

open MeasureTheory ProbabilityTheory
open scoped BigOperators ContDiff

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.GaussianH1Duality

open Submission.Obl.Entropy__transport_covariance_completion

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ
local notation "γ" => stdGaussian E

/-- Matrix covariance completion admits bounded distributionally H1 test fields;
no continuous derivative of the multiplier is assumed. -/
theorem pairing_weak_testing (P : Mat) {H k : E → Mat} {v K : Fin m → E → Mat}
    (hH : ∀ i j, MemLp (fun x => H x i j) 2 γ)
    (hv : ∀ r i j, MemLp (fun x => v r x i j) 2 γ)
    (hk : ∀ i j, MemLp (fun x => k x i j) ⊤ γ)
    (hK : ∀ r i j, MemLp (fun x => K r x i j) 2 γ)
    (hweak : ∀ i j z, ContDiff ℝ ∞ z → HasCompactSupport z →
      (∫ x, H x i j * z x ∂γ) = ∑ r, ∫ x, v r x i j *
        fderiv ℝ z x (PiLp.single 2 r (1 : ℝ)) ∂γ)
    (hkweak : ∀ i j, HasWeakGradient (fun x => k x i j) (fun r x => K r x i j)) :
    pairing (μ := γ) P H k = ∑ r, pairing (μ := γ) P (v r) (K r) := by
  have he (i j l : Fin m) : (∫ x, H x l i * k x j i ∂γ) =
      ∑ r, ∫ x, v r x l i * K r x j i ∂γ :=
    weak_h1_testing_bounded (hH l i) (fun r => hv r l i) (hk j i)
      (fun r => hK r j i) (hweak l i) (hkweak j i)
  simp only [pairing, he, Finset.mul_sum]
  calc
    _ = ∑ i, ∑ j, ∑ r, ∑ l, P l j * ∫ x, v r x l i * K r x j i ∂γ :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i, ∑ r, ∑ j, ∑ l, P l j * ∫ x, v r x l i * K r x j i ∂γ :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

end Submission.Obl.Root.GaussianH1Duality
