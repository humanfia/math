import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.NormalizedRing

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

open Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.Shi

/-- The constant-sectional-curvature model tensor of a bilinear form. -/
def roundMultilinear {V : Type*} [AddCommGroup V] [Module ℝ V]
    (G : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 => V) ℝ where
  toFun v := G (v 1) (v 2)*G (v 0) (v 3)-G (v 0) (v 2)*G (v 1) (v 3)
  map_update_add' v i x y := by
    fin_cases i <;> simp [Fin.ext_iff] <;> ring
  map_update_smul' v i a x := by
    fin_cases i <;> simp [Fin.ext_iff] <;> ring

variable {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ}

def roundArray (G : Fin n → Fin n → R) : Ten R n 4 :=
  fun a => G (a 1) (a 2)*G (a 0) (a 3)-G (a 0) (a 2)*G (a 1) (a 3)

lemma normalized_metric_derivative (A : NormalizedRFData R n)
    (q r : R) (hqr : r*q=1) (hq : ∀ i, A.d i q=0) (hqt : A.dt q = -2*A.ρ*q)
    (m a b : Fin n) :
    A.d m (A.g a b) = ∑ c, (A.Γ c m a*A.g c b+A.Γ c m b*A.g a c) := by
  let B := A.rescale q r hqr hq hqt
  have h := B.dg m a b
  change A.d m (q*A.g a b) =
    ∑ c, (B.Γ c m a*(q*A.g c b)+B.Γ c m b*(q*A.g a c)) at h
  dsimp only [B] at h
  rw [A.rescale_Γ] at h
  simp only [Derivation.leibniz, smul_eq_mul, hq, mul_zero, add_zero] at h
  have h' := congrArg (fun z => r*z) h
  rw [← mul_assoc, hqr, one_mul, Finset.mul_sum] at h'
  refine h'.trans (Finset.sum_congr rfl (fun c _ => ?_))
  calc r*(A.Γ c m a*(q*A.g c b)+A.Γ c m b*(q*A.g a c)) =
      (r*q)*(A.Γ c m a*A.g c b+A.Γ c m b*A.g a c) := by ring
    _ = _ := by rw [hqr, one_mul]

/-- The constant-curvature model is parallel for the metric connection. -/
lemma roundArray_parallel (A : NormalizedRFData R n)
    (hdg : ∀ m a b, A.d m (A.g a b) =
      ∑ c, (A.Γ c m a*A.g c b+A.Γ c m b*A.g a c)) :
    A.cv (roundArray A.g) = 0 := by
  classical
  funext a
  simp only [NormalizedRFData.cv, cov, roundArray, map_sub, Derivation.leibniz,
    smul_eq_mul, hdg, Pi.zero_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.tail,
    Function.update, Fin.isValue, ↓reduceIte, Fin.succ_zero_eq_one,
    Fin.reduceSucc, Fin.zero_eta, Fin.mk_one, Fin.mk_zero]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro i _
  norm_num
  ring

lemma normalized_cv_sub (A : NormalizedRFData R n) {k : ℕ} (S T : Ten R n k) :
    A.cv (S-T) = A.cv S-A.cv T := by
  funext a
  simp only [NormalizedRFData.cv, cov, Pi.sub_apply, map_sub, mul_sub, Finset.sum_sub_distrib]
  ring

lemma normalized_cv_smul (A : NormalizedRFData R n) {k : ℕ} (c : ℝ) (S : Ten R n k) :
    A.cv (c • S) = c • A.cv S := by
  funext a
  simp only [NormalizedRFData.cv, cov, Pi.smul_apply, Derivation.map_smul,
    mul_smul_comm, ← Finset.smul_sum, smul_sub]

lemma normalized_cv_defect (A : NormalizedRFData R n) (κ : ℝ)
    (hdg : ∀ m a b, A.d m (A.g a b) =
      ∑ c, (A.Γ c m a*A.g c b+A.Γ c m b*A.g a c)) :
    A.cv (A.N 0-κ • roundArray A.g) = A.N 1 := by
  rw [normalized_cv_sub, normalized_cv_smul, roundArray_parallel A hdg, smul_zero, sub_zero]
  rfl

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
