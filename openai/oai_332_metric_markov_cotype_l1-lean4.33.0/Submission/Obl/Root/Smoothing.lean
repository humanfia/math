import Submission.Obl.Root.Average
import Submission.Obl.Root.Resolvent

set_option autoImplicit false

namespace Submission.Obl.Root

open Finset Matrix

noncomputable section

variable {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B]

lemma sum_action (a : I → ℝ) (M : Matrix I I ℝ) (f : I → ℝ) :
    (∑ i, a i * ∑ j, M i j*f j) = ∑ j, (∑ i, a i*M i j)*f j := by
  simp only [mul_sum]
  rw [sum_comm]
  simp only [← mul_assoc, ← sum_mul]

lemma geom_left_matrix {A : Matrix I I ℝ} (hA : A ∈ rowStochastic ℝ I) (t : ℕ) :
    geom A t = kill t • (1 : Matrix I I ℝ) + survive t • (A*geom A t) := by
  ext i j
  simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] using geom_left hA t i j

lemma geom_right_matrix {A : Matrix I I ℝ} (hA : A ∈ rowStochastic ℝ I) (t : ℕ) :
    geom A t = kill t • (1 : Matrix I I ℝ) + survive t • (geom A t*A) := by
  ext i j
  simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] using geom_right hA t i j

def harmonic (A : Matrix I I ℝ) (t : ℕ) (z : I → B → ℝ) (i : I) (b : B) : ℝ :=
  ∑ j, geom A t i j*z j b

lemma harmonic_bounds {A : Matrix I I ℝ} (hA : A ∈ rowStochastic ℝ I)
    (t : ℕ) (z : I → B → ℝ) (hz : ∀ i b, z i b ∈ Set.Icc 0 1) (i : I) (b : B) :
    harmonic A t z i b ∈ Set.Icc 0 1 := by
  constructor
  · exact sum_nonneg fun j _ => mul_nonneg (geom_nonneg hA t i j) (hz j b).1
  · calc
      _ ≤ ∑ j, geom A t i j*1 := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hz j b).2 (geom_nonneg hA t i j)
      _ = 1 := by simpa using sum_row_of_mem_rowStochastic (geom_stochastic hA t) i

lemma harmonic_identity {A : Matrix I I ℝ} (hA : A ∈ rowStochastic ℝ I)
    (t : ℕ) (z : I → B → ℝ) (i : I) (b : B) :
    harmonic A t z i b = kill t*z i b+survive t*∑ j, A i j*harmonic A t z j b := by
  have h := congrArg (fun M : Matrix I I ℝ => M *ᵥ (fun j => z j b))
    (geom_left_matrix hA t)
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec] at h
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, harmonic]
    using congrFun h i

/-- Telescoping the quartic potential along the killed walk (finite resolvent form). -/
lemma geom_telescope {A : Matrix I I ℝ} (hA : A ∈ rowStochastic ℝ I)
    (t : ℕ) (f g : I → ℝ) (k : I) :
    (∑ i, geom A t k i*(kill t*f i+survive t*(∑ j, A i j*g j)-g i)) =
      kill t*((∑ i, geom A t k i*f i)-g k) := by
  have h := congrArg (fun M : Matrix I I ℝ => M *ᵥ g) (geom_right_matrix hA t)
  have h' : (∑ i, geom A t k i*g i) = kill t*g k+
      survive t*(∑ i, geom A t k i*(∑ j, A i j*g j)) := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec] at h
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      using congrFun h k
  have heq : (∑ i, geom A t k i*(kill t*f i+survive t*(∑ j, A i j*g j)-g i)) =
      kill t*(∑ i, geom A t k i*f i)+
        survive t*(∑ i, geom A t k i*(∑ j, A i j*g j))-(∑ i, geom A t k i*g i) := by
    calc
      _ = ∑ i, (kill t*(geom A t k i*f i)+
          survive t*(geom A t k i*(∑ j, A i j*g j))-geom A t k i*g i) := by
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]

  rw [heq, h']
  ring

lemma killed_step {A : Matrix I I ℝ} (hA : A ∈ rowStochastic ℝ I)
    (t : ℕ) {w : B → ℝ} (hw : ∀ b, 0 ≤ w b) (z : I → B → ℝ)
    (hz : ∀ i b, z i b = 0 ∨ z i b = 1) (e : B → ℝ)
    (he : ∀ b, e b = 0 ∨ e b = 1) (i : I) :
    kill t*wnorm w (fun b => cubic (z i b)-cubic (harmonic A t z i b))^2+
      survive t*(∑ j, A i j*wnorm w
        (fun b => cubic (harmonic A t z j b)-cubic (harmonic A t z i b))^2) ≤
      108*(kill t*potential w e (z i)+
        survive t*(∑ j, A i j*potential w e (harmonic A t z j))-
        potential w e (harmonic A t z i)) := by
  let a : Option I → ℝ := fun j => match j with
    | none => kill t
    | some j => survive t*A i j
  let v : Option I → B → ℝ := fun j => match j with
    | none => z i
    | some j => harmonic A t z j
  have hzb : ∀ j b, z j b ∈ Set.Icc 0 1 := by
    intro j b
    rcases hz j b with h|h <;> simp [h]
  have ha : ∀ j, 0 ≤ a j := by
    intro j
    cases j with
    | none => exact kill_nonneg t
    | some j => exact mul_nonneg (survive_nonneg t) (nonneg_of_mem_rowStochastic hA)
  have hasum : ∑ j, a j = 1 := by
    simp only [Fintype.sum_option, a, ← mul_sum, sum_row_of_mem_rowStochastic hA i,
      mul_one, kill_add_survive]
  have hv : ∀ j b, v j b ∈ Set.Icc 0 1 := by
    intro j b
    cases j with
    | none => exact hzb i b
    | some j => exact harmonic_bounds hA t z hzb j b
  have hmean : ∀ b, ∑ j, a j*v j b = harmonic A t z i b := by
    intro b
    simp only [Fintype.sum_option, a, v, mul_assoc, ← mul_sum]
    exact (harmonic_identity hA t z i b).symm
  have h := flat_average hw a ha hasum (harmonic A t z i) v e
    (harmonic_bounds hA t z hzb i) hv he hmean
  simpa only [Fintype.sum_option, a, v, mul_assoc, ← mul_sum] using h

/-- The stopped-walk energy bound, equations (5.4)--(5.5). -/
lemma smoothing_energy {A : Matrix I I ℝ} (hA : A ∈ rowStochastic ℝ I)
    (t : ℕ) (π : I → ℝ) (hπ : ∀ i, 0 ≤ π i)
    (hstat : ∀ j, ∑ i, π i*A i j = π j)
    {w : B → ℝ} (hw : ∀ b, 0 ≤ w b) (z : I → B → ℝ)
    (hz : ∀ i b, z i b = 0 ∨ z i b = 1) :
    (∑ i, π i*wnorm w (fun b => cubic (z i b)-cubic (harmonic A t z i b))^2)+
      (t : ℝ)*(∑ i, ∑ j, π i*A i j*wnorm w
        (fun b => cubic (harmonic A t z j b)-cubic (harmonic A t z i b))^2) ≤
      108*(∑ k, ∑ i, π k*geom A t k i*potential w (z k) (z i)) := by
  let c : I → ℝ := fun i =>
    kill t*wnorm w (fun b => cubic (z i b)-cubic (harmonic A t z i b))^2+
      survive t*(∑ j, A i j*wnorm w
        (fun b => cubic (harmonic A t z j b)-cubic (harmonic A t z i b))^2)
  have hk : ∀ k, (∑ i, geom A t k i*c i) ≤
      108*kill t*(∑ i, geom A t k i*potential w (z k) (z i)) := by
    intro k
    have h := sum_le_sum fun i (_ : i ∈ (univ : Finset I)) =>
      mul_le_mul_of_nonneg_left (killed_step hA t hw z hz (z k) (hz k) i)
        (geom_nonneg hA t k i)
    have heq : (∑ i, geom A t k i*(108*(kill t*potential w (z k) (z i)+
        survive t*(∑ j, A i j*potential w (z k) (harmonic A t z j))-
        potential w (z k) (harmonic A t z i)))) =
      108*kill t*((∑ i, geom A t k i*potential w (z k) (z i))-
        potential w (z k) (harmonic A t z k)) := by
      simp_rw [show ∀ i, geom A t k i*(108*(kill t*potential w (z k) (z i)+
          survive t*(∑ j, A i j*potential w (z k) (harmonic A t z j))-
          potential w (z k) (harmonic A t z i))) =
          108*(geom A t k i*(kill t*potential w (z k) (z i)+
          survive t*(∑ j, A i j*potential w (z k) (harmonic A t z j))-
          potential w (z k) (harmonic A t z i))) by intro i; ring]
      rw [← mul_sum, geom_telescope hA]
      ring
    rw [heq] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (sub_le_self _ (sq_nonneg _)) (mul_nonneg (by norm_num) (kill_nonneg t)))
  have htotal := sum_le_sum fun k (_ : k ∈ (univ : Finset I)) =>
    mul_le_mul_of_nonneg_left (hk k) (hπ k)
  have hl : (∑ k, π k*∑ i, geom A t k i*c i) = ∑ i, π i*c i := by
    rw [sum_action]
    simp_rw [geom_stationary hA t hstat]
  rw [hl] at htotal
  have hr : (∑ k, π k*(108*kill t*(∑ i, geom A t k i*potential w (z k) (z i)))) =
      kill t*(108*(∑ k, ∑ i, π k*geom A t k i*potential w (z k) (z i))) := by
    simp only [mul_sum]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro i _
    ring
  rw [hr] at htotal
  have hc : (∑ i, π i*c i) = kill t*((∑ i, π i*wnorm w
      (fun b => cubic (z i b)-cubic (harmonic A t z i b))^2)+
      (t : ℝ)*(∑ i, ∑ j, π i*A i j*wnorm w
        (fun b => cubic (harmonic A t z j b)-cubic (harmonic A t z i b))^2)) := by
    dsimp [c]
    rw [survive_eq]
    simp only [mul_add, sum_add_distrib, mul_sum]
    congr 1
    · apply sum_congr rfl
      intro i _
      ring
    · apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
  rw [hc] at htotal
  exact le_of_mul_le_mul_left htotal (kill_pos t)

end
end Submission.Obl.Root
