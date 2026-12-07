import Mathlib
import Submission.Lib.ForrelationSupport.GaussianProduct

/-!
Finite path rearrangement and independent-link factorization for the Gaussian signal.
-/

namespace Submission.Obl.Forrelation__gaussian_chain_signal

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable def gaussian (I : Type*) [Fintype I] : Measure (I → ℝ) :=
  Measure.pi (fun _ : I => gaussianReal 0 1)

scoped instance gaussian_isProbabilityMeasure (I : Type*) [Fintype I] :
    IsProbabilityMeasure (gaussian I) := by
  unfold gaussian
  infer_instance

noncomputable def chainMeans {n : ℕ} (k : ℕ) (H : Fin n → Fin n → ℝ)
    (g : ℝ → ℝ) (G : Fin (k + 1) × Fin n → ℝ) (hj : Fin (k + 2) × Fin n) : ℝ :=
  (if hj.1.val = k + 1 then 1 else g (G (Fin.ofNat (k + 1) hj.1.val, hj.2))) *
  (if hj.1.val = 0 then 1 else
    g (∑ i : Fin n, H i hj.2 * G (Fin.ofNat (k + 1) (hj.1.val - 1), i)))

noncomputable def linkIntegrand {n : ℕ} (H : Fin n → Fin n → ℝ) (g : ℝ → ℝ)
    (i j : Fin n) (X : Fin n → ℝ) : ℝ :=
  g (X i) * g (∑ l : Fin n, H l j * X l)

noncomputable def linkMoment {n : ℕ} (H : Fin n → Fin n → ℝ) (g : ℝ → ℝ)
    (i j : Fin n) : ℝ :=
  ∫ X, linkIntegrand H g i j X ∂gaussian (Fin n)

lemma chainMeans_prod {n : ℕ} (k : ℕ) (H : Fin n → Fin n → ℝ) (g : ℝ → ℝ)
    (G : Fin (k + 1) × Fin n → ℝ) (p : Fin (k + 2) → Fin n) :
    (∏ h : Fin (k + 2), chainMeans k H g G (h, p h)) =
      ∏ h : Fin (k + 1), linkIntegrand H g (p h.castSucc) (p h.succ)
        (fun i => G (h, i)) := by
  classical
  calc
    _ = (∏ h : Fin (k + 1), g (G (h, p h.castSucc))) *
        (∏ h : Fin (k + 1), g (∑ i : Fin n, H i (p h.succ) * G (h, i))) := by
      simp only [chainMeans, Finset.prod_mul_distrib]
      congr 1
      · rw [Fin.prod_univ_castSucc]
        simp only [Fin.val_last, ↓reduceIte, mul_one]
        apply Finset.prod_congr rfl
        intro h _
        have he : h.val ≠ k + 1 := ne_of_lt h.isLt
        simp only [Fin.val_castSucc, he, ↓reduceIte]
        have ho : Fin.ofNat (k + 1) h.val = h := by
          apply Fin.ext
          simp
        rw [ho]
      · rw [Fin.prod_univ_succ]
        simp only [Fin.val_zero, ↓reduceIte, one_mul]
        apply Finset.prod_congr rfl
        intro h _
        simp only [Fin.val_succ, Nat.add_sub_cancel, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, ↓reduceIte]
        have ho : Fin.ofNat (k + 1) h.val = h := by
          apply Fin.ext
          simp
        rw [ho]
    _ = _ := by simp only [linkIntegrand, Finset.prod_mul_distrib]

lemma gaussian_map_curry (I J : Type*) [Fintype I] [Fintype J] :
    (gaussian (I × J)).map (MeasurableEquiv.curry I J ℝ) =
      Measure.pi (fun _ : I => gaussian J) := by
  exact (Submission.Lib.ForrelationSupport.measurePreserving_curry_pi
    (fun (_ : I) (_ : J) => gaussianReal 0 1)).map_eq

lemma integral_gaussian_blocks (I J : Type*) [Fintype I] [Fintype J]
    (f : I → (J → ℝ) → ℝ) :
    (∫ G : I × J → ℝ, ∏ h : I, f h (fun i => G (h, i)) ∂gaussian (I × J)) =
      ∏ h : I, ∫ X, f h X ∂gaussian J :=
  Submission.Lib.ForrelationSupport.integral_prod_rows f

lemma integral_chainMeans_prod {n : ℕ} (k : ℕ) (H : Fin n → Fin n → ℝ)
    (g : ℝ → ℝ) (p : Fin (k + 2) → Fin n) :
    (∫ G, (∏ h : Fin (k + 2), chainMeans k H g G (h, p h))
      ∂gaussian (Fin (k + 1) × Fin n)) =
      ∏ h : Fin (k + 1), linkMoment H g (p h.castSucc) (p h.succ) := by
  simp_rw [chainMeans_prod]
  exact integral_gaussian_blocks (Fin (k + 1)) (Fin n)
    (fun h => linkIntegrand H g (p h.castSucc) (p h.succ))

end Submission.Obl.Forrelation__gaussian_chain_signal
