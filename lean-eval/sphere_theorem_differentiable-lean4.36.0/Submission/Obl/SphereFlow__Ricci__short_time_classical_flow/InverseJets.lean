import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDFRegularity
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.ScalarJets

/-! The exact directional derivative of inverse-metric coefficients. -/

open Set
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDFRegularity

open ScalarJet

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X} {d : ℕ}

lemma inv_D (hU : IsOpen U) (H : X → Fin d → Fin d → ℝ)
    (hH : ∀ i j, ContDiffOn ℝ ∞ (fun x => H x i j) U)
    (hdet : ∀ x ∈ U, (Matrix.of (H x)).det ≠ 0)
    (v : X) {x : X} (hx : x ∈ U) (i j : Fin d) :
    D v (fun y => RDF.inv (H y) i j) x =
      -∑ a, ∑ b, RDF.inv (H x) i a * D v (fun y => H y a b) x * RDF.inv (H x) b j := by
  let P : X → Matrix (Fin d) (Fin d) ℝ := fun y => RDF.inv (H y)
  let G : Matrix (Fin d) (Fin d) ℝ := H x
  let DP : Matrix (Fin d) (Fin d) ℝ := fun a b => D v (fun y => P y a b) x
  let DG : Matrix (Fin d) (Fin d) ℝ := fun a b => D v (fun y => H y a b) x
  have hP (a b : Fin d) : ContDiffOn ℝ ∞ (fun y => P y a b) U :=
    inv_contDiffOn H hH hdet a b
  have hPG (y : X) (hy : y ∈ U) : P y * Matrix.of (H y) = 1 :=
    Matrix.nonsing_inv_mul (Matrix.of (H y)) (isUnit_iff_ne_zero.mpr (hdet y hy))
  have hGP : G * P x = 1 :=
    Matrix.mul_nonsing_inv (Matrix.of (H x)) (isUnit_iff_ne_zero.mpr (hdet x hx))
  have hdiff : DP * G + P x * DG = 0 := by
    ext a b
    have heq : EqOn (fun y => ∑ k, P y a k * H y k b)
        (fun _ => (1 : Matrix (Fin d) (Fin d) ℝ) a b) U := by
      intro y hy
      exact congrArg (fun A : Matrix (Fin d) (Fin d) ℝ => A a b) (hPG y hy)
    have hd := D_congr hU heq v hx
    have hz : D v (fun _ : X => (1 : Matrix (Fin d) (Fin d) ℝ) a b) x = 0 := by
      simp [D]
    rw [hz, D_sum hU _ (fun k => (hP a k).mul (hH k b)) v hx] at hd
    dsimp only at hd
    have heach (k : Fin d) : D v (fun y => P y a k * H y k b) x =
        DP a k * G k b + P x a k * DG k b :=
      D_mul hU (hP a k) (hH k b) v hx
    simp_rw [heach] at hd
    simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply,
      Finset.sum_add_distrib] using hd
  have hsolve : DP = -(P x * DG * P x) := by
    calc
      DP = DP * (G * P x) := by rw [hGP, mul_one]
      _ = (DP * G + P x * DG) * P x - P x * DG * P x := by noncomm_ring
      _ = -(P x * DG * P x) := by rw [hdiff, zero_mul, zero_sub]
  have hh := congrArg (fun A : Matrix (Fin d) (Fin d) ℝ => A i j) hsolve
  refine hh.trans ?_
  simp only [Matrix.neg_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDFRegularity
