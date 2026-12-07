import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.NormalizedConnection
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.FilteredJets

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

open Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.Shi

variable {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ}

/-- The connection bootstrap uses decay only in the curvature derivatives.
Bounded inverse metric coefficients suffice for the other factors. -/
theorem normalized_connection_jet_bootstrap (A : NormalizedRFData R n)
    (q r : R) (hqr : r*q=1) (hq : ∀ i, A.d i q=0) (hqt : A.dt q = -2*A.ρ*q)
    (B : Subalgebra ℝ R) (Z : Submodule ℝ R)
    (hBZ : ∀ f ∈ B, ∀ g ∈ Z, f*g ∈ Z)
    (hTI : ∀ f, A.dt f ∈ Z → f ∈ B)
    (hP : ∀ i j, A.P i j ∈ B) (hN : ∀ m J, A.N (m+1) J ∈ Z) :
    ∀ k, (∀ i j, A.P i j ∈ boundedJetAlg A.d B k) ∧
      (∀ m J, A.N (m+1) J ∈ decayingJetModule A.d Z k) ∧
      (∀ p i j, A.Γ p i j ∈ boundedJetAlg A.d B k) := by
  have hg (k : ℕ) (hPk : ∀ i j, A.P i j ∈ boundedJetAlg A.d B k)
      (hNk : ∀ m J, A.N (m+1) J ∈ decayingJetModule A.d Z k)
      (p i j : Fin n) : A.Γ p i j ∈ boundedJetAlg A.d B k := by
    apply boundedJet_of_decaying_time A.d A.dt B Z A.hdt hTI k
    rw [normalized_connection_derivative A q r hqr hq hqt]
    have hrc (u v w : Fin n) : ricciGradientArray A.P (A.N 1) u v w ∈ decayingJetModule A.d Z k :=
      Submodule.sum_mem _ (fun a _ => Submodule.sum_mem _ (fun c _ =>
        decayingJet_mul A.d B Z hBZ k (hPk a c) (hNk 0 _)))
    exact neg_mem (Submodule.sum_mem _ (fun x _ =>
      decayingJet_mul A.d B Z hBZ k (hPk p x)
        (sub_mem (add_mem (hrc i j x) (hrc j i x)) (hrc x i j))))
  intro k
  induction k with
  | zero => exact ⟨hP,hN,hg 0 hP hN⟩
  | succ k ih =>
    obtain ⟨hPk,hNk,hΓk⟩ := ih
    have hPk' (i j : Fin n) : A.P i j ∈ boundedJetAlg A.d B (k+1) := by
      refine ⟨hPk i j,fun a => ?_⟩
      rw [normalized_inverse_derivative A q r hqr hq hqt]
      exact neg_mem (Subalgebra.sum_mem _ (fun c _ =>
        add_mem (mul_mem (hPk i c) (hΓk j a c)) (mul_mem (hΓk i a c) (hPk c j))))
    have hNk' (m : ℕ) (J : Fin (m+1+4) → Fin n) : A.N (m+1) J ∈ decayingJetModule A.d Z (k+1) := by
      refine ⟨hNk m J,fun a => ?_⟩
      rw [normalized_curvature_derivative]
      exact add_mem (hNk (m+1) _) (Submodule.sum_mem _ (fun l _ =>
        Submodule.sum_mem _ (fun p _ =>
          decayingJet_mul A.d B Z hBZ k (hΓk p a (J l)) (hNk m _))))
    exact ⟨hPk',hNk',hg (k+1) hPk' hNk'⟩

/-- Metric compatibility turns bounded connection jets and bounded metric
coefficients into bounded metric jets of every order. -/
theorem normalized_metric_jet_bootstrap (A : NormalizedRFData R n)
    (q r : R) (hqr : r*q=1) (hq : ∀ i, A.d i q=0) (hqt : A.dt q = -2*A.ρ*q)
    (B : Subalgebra ℝ R) (Z : Submodule ℝ R)
    (hBZ : ∀ f ∈ B, ∀ g ∈ Z, f*g ∈ Z)
    (hTI : ∀ f, A.dt f ∈ Z → f ∈ B)
    (hP : ∀ i j, A.P i j ∈ B) (hN : ∀ m J, A.N (m+1) J ∈ Z)
    (hG : ∀ i j, A.g i j ∈ B) :
    ∀ k i j, A.g i j ∈ boundedJetAlg A.d B k := by
  have hΓ := normalized_connection_jet_bootstrap A q r hqr hq hqt B Z hBZ hTI hP hN
  intro k
  induction k with
  | zero => exact hG
  | succ k ih =>
    intro i j
    refine ⟨ih i j,fun a => ?_⟩
    rw [normalized_metric_derivative A q r hqr hq hqt]
    exact Subalgebra.sum_mem _ (fun c _ =>
      add_mem (mul_mem ((hΓ k).2.2 c a i) (ih c j))
        (mul_mem ((hΓ k).2.2 c a j) (ih i c)))

lemma boundedJet_iter_mem {ι : Type*} (d : ι → Derivation ℝ R R) (B : Subalgebra ℝ R)
    (β : List ι) {k : ℕ} {f : R} (hf : f ∈ boundedJetAlg d B (k+β.length)) :
    cvtIter d β f ∈ boundedJetAlg d B k := by
  induction β generalizing k with
  | nil => exact hf
  | cons a β ih =>
    have hh : f ∈ boundedJetAlg d B ((k+1)+β.length) := by
      simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hf
    exact (ih hh).2 a

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
