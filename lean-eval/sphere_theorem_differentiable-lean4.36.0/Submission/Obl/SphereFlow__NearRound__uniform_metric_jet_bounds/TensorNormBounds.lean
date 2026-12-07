/- Adapted from the same proof tree, o084/x0245 at f32046e90a3ff8a7d45f4e1f0b86209debe219ba. -/
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.ChartOrthonormal

/-! Pointwise evaluations of arbitrary covariant tensors are controlled by their metric norm. -/

open Finset

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma tensor_evaluation_sq_le {n : ℕ} (hn : Module.finrank ℝ E = n)
    (b : Module.Basis (Fin n) ℝ E) (G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hGs : ∀ v w, G v w = G w v) (hGp : ∀ v, v ≠ 0 → 0 < G v v)
    (k : ℕ) (A : TensorNorm.Covariant (E := E) k) (v : Fin k → E) :
    (A v)^2 ≤ TensorNorm.pair b G k A A * ∏ i, G (v i) (v i) := by
  classical
  obtain ⟨e,he⟩ := exists_orthonormal_basis_of_posDef hn G hGs hGp
  have hG0 (w : E) : 0 ≤ G w w := by
    by_cases hw : w = 0
    · simp [hw]
    · exact (hGp w hw).le
  induction k with
  | zero =>
    have hv : v = Fin.elim0 := Subsingleton.elim _ _
    simp only [TensorNorm.pair_zero, hv, Fin.prod_univ_zero, mul_one, pow_two, le_refl]
  | succ k ih =>
    let a : Fin n → ℝ := e.repr (v 0)
    let w : Fin k → E := fun i => v i.succ
    have hv : Fin.cons (v 0) w = v := by
      funext i
      cases i using Fin.cases <;> rfl
    have hfirst : A.curryLeft (v 0) = ∑ j, a j • A.curryLeft (e j) := by
      conv_lhs => rw [← e.sum_repr (v 0)]
      simp only [map_sum, map_smul, a]
    have hexp : A v = ∑ j, a j * A.curryLeft (e j) w := by
      have hh := congrArg (fun B : TensorNorm.Covariant (E := E) k => B w) hfirst
      simpa only [MultilinearMap.curryLeft_apply, hv, MultilinearMap.sum_apply,
        MultilinearMap.smul_apply, smul_eq_mul] using hh
    have hcoord : (∑ j, a j^2) = G (v 0) (v 0) := by
      have hm : G (∑ j, a j • e j) (∑ j, a j • e j) = ∑ j, a j^2 := by
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
          smul_eq_mul, he, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, pow_two]
      have ha : (∑ j, a j • e j) = v 0 := e.sum_repr (v 0)
      rw [ha] at hm
      exact hm.symm
    have hs : (∑ j, (A.curryLeft (e j) w)^2) ≤
        (∑ j, TensorNorm.pair b G k (A.curryLeft (e j)) (A.curryLeft (e j))) * ∏ i, G (w i) (w i) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => ih (A.curryLeft (e j)) w
    rw [← TensorNorm.pair_succ_orthonormal hn b G hGs e he k A A] at hs
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun j => A.curryLeft (e j) w)
    rw [← hexp, hcoord] at hcs
    have hout := hcs.trans (mul_le_mul_of_nonneg_left hs (hG0 (v 0)))
    rw [Fin.prod_univ_succ]
    simpa only [w, mul_assoc, mul_left_comm, mul_comm] using hout


lemma tensor_evaluation_sq_le_of_bounds {n : ℕ} (hn : Module.finrank ℝ E = n)
    (b : Module.Basis (Fin n) ℝ E) (G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hGs : ∀ v w, G v w = G w v) (hGp : ∀ v, v ≠ 0 → 0 < G v v)
    (k : ℕ) (A : TensorNorm.Covariant (E := E) k) (v : Fin k → E)
    {B D : ℝ} (hB : 0 ≤ B) (hA : TensorNorm.pair b G k A A ≤ B)
    (hV : ∀ i, G (v i) (v i) ≤ D) : (A v)^2 ≤ B * D^k := by
  have hG0 (w : E) : 0 ≤ G w w := by
    by_cases hw : w = 0
    · simp [hw]
    · exact (hGp w hw).le
  have hp : (∏ i, G (v i) (v i)) ≤ D^k := by
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => hG0 (v i)) (fun i _ => hV i)
  exact (tensor_evaluation_sq_le hn b G hGs hGp k A v).trans
    (mul_le_mul hA hp (Finset.prod_nonneg fun i _ => hG0 (v i)) hB)

lemma tensor_evaluation_power_bound {n : ℕ} (hn : Module.finrank ℝ E = n)
    (b : Module.Basis (Fin n) ℝ E) (G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hGs : ∀ v w, G v w = G w v) (hGp : ∀ v, v ≠ 0 → 0 < G v v)
    (k : ℕ) (A : TensorNorm.Covariant (E := E) k) (v : Fin k → E)
    {B D β r : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) (hr : 0 < r)
    (hA : TensorNorm.pair b G k A A ≤ B * r^(β-(k:ℝ)))
    (hV : ∀ i, G (v i) (v i) ≤ D*r) :
    |A v| ≤ Real.sqrt (B*D^k) * r^(β/2) := by
  have hs := tensor_evaluation_sq_le_of_bounds hn b G hGs hGp k A v
    (mul_nonneg hB (Real.rpow_nonneg hr.le _)) hA hV
  have he : B * r^(β-(k:ℝ)) * (D*r)^k = B*D^k*r^β := by
    rw [mul_pow, ← Real.rpow_natCast r k]
    calc
      _ = B*D^k * (r^(β-(k:ℝ)) * r^(k:ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hr, sub_add_cancel]
  rw [he] at hs
  have hsqrt : (Real.sqrt (B*D^k) * r^(β/2))^2 = B*D^k*r^β := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hB (pow_nonneg hD _)),
      ← Real.rpow_natCast (r^(β/2)) 2, ← Real.rpow_mul hr.le]
    norm_num
  apply abs_le_of_sq_le_sq
  · rw [hsqrt]
    exact hs
  · positivity


lemma basis_coordinate_sq_le {n : ℕ} (hn : Module.finrank ℝ E = n)
    (b : Module.Basis (Fin n) ℝ E) (G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hGs : ∀ v w, G v w = G w v) (hGp : ∀ v, v ≠ 0 → 0 < G v v)
    (i : Fin n) (v : E) :
    (b.repr v i)^2 ≤ (Matrix.of fun a c => G (b a) (b c))⁻¹ i i * G v v := by
  classical
  let A : TensorNorm.Covariant (E := E) 1 :=
    (MultilinearMap.ofSubsingletonₗ ℝ (RingHom.id ℝ) E ℝ (0 : Fin 1)) (b.coord i)
  have hA (w : Fin 1 → E) : A w = b.repr (w 0) i := rfl
  have hp : TensorNorm.pair b G 1 A A = (Matrix.of fun a c => G (b a) (b c))⁻¹ i i := by
    simp only [TensorNorm.pair_succ, TensorNorm.pair_zero, traceForm,
      MultilinearMap.curryLeft_apply, hA, Fin.cons_zero, b.repr_self_apply]
    simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have hh := tensor_evaluation_sq_le hn b G hGs hGp 1 A (fun _ => v)
  simpa only [hA, hp, Fin.prod_univ_one] using hh

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
