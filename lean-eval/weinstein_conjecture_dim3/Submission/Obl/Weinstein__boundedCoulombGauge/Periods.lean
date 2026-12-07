-- Adapted from this LOT tree, o020/x0036 at 2177ad6, Periods.lean.
import Mathlib

/-! # Integral periods on finite chart overlaps -/

namespace Submission.Obl.Weinstein__boundedCoulombGauge

open Set Metric

/-- Rounding a real vector in the kernel of an integral linear map only
produces finitely many possible defects. Subtracting representatives for
these defects gives integral vectors in the kernel at uniformly bounded distance. -/
theorem integral_kernel_approximation {ι τ : Type*} [Fintype ι] [Fintype τ]
    (L : (ι → ℤ) →+ (τ → ℤ)) (A : (ι → ℝ) →L[ℝ] (τ → ℝ))
    (hA : ∀ z : ι → ℤ, ∀ j, A (fun i ↦ (z i : ℝ)) j = (L z j : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ι → ℝ, A x = 0 → ∃ z : ι → ℤ, L z = 0 ∧
      ∀ i, |x i - (z i : ℝ)| ≤ C := by
  classical
  let S := closedBall (0 : τ → ℤ) ‖A‖ ∩ range L
  have hfin : S.Finite := ((isCompact_closedBall (0 : τ → ℤ) ‖A‖).finite
    DiscreteTopology.isDiscrete).subset inter_subset_left
  let rep (q : S) := q.property.2.choose
  let _ : Finite S := hfin.to_subtype
  obtain ⟨K, hK⟩ := Finite.bddAbove_range fun q : S ↦ ‖rep q‖
  refine ⟨1 + max 0 K, by positivity, ?_⟩
  intro x hx
  let n (i : ι) := round (x i)
  let y (i : ι) := (n i : ℝ)
  have hnear (i) : |x i - y i| ≤ 1 := (abs_sub_round (x i)).trans (by norm_num)
  have hnorm : ‖y-x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦
    (abs_sub_comm (y i) (x i)).le.trans (hnear i)
  have hAy : ‖A y‖ ≤ ‖A‖ := calc
    _ = ‖A (y-x)‖ := by rw [map_sub, hx, sub_zero]
    _ ≤ ‖A‖ * ‖y-x‖ := A.le_opNorm _
    _ ≤ ‖A‖ := mul_le_of_le_one_right (norm_nonneg _) hnorm
  have hq : L n ∈ S := by
    refine ⟨mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg (norm_nonneg A)).mpr ?_),
      mem_range_self n⟩
    intro j
    rw [← Int.norm_cast_real, ← hA]
    exact (norm_le_pi_norm (A y) j).trans hAy
  let q : S := ⟨L n, hq⟩
  have hrep : L (rep q) = L n := q.property.2.choose_spec
  refine ⟨n-rep q, by rw [map_sub,hrep,sub_self], ?_⟩
  intro i
  have hr := (norm_le_pi_norm (rep q) i).trans (hK (mem_range_self q))
  simp only [Pi.sub_apply,Int.cast_sub]
  calc
    _ = |(x i-y i) + ((rep q) i : ℝ)| := by dsimp only [y]; congr 1; ring
    _ ≤ |x i-y i| + |((rep q) i : ℝ)| := abs_add_le ..
    _ ≤ _ := add_le_add (hnear i) ((Int.norm_eq_abs _).ge.trans (hr.trans (le_max_right ..)))

/-- Adjust a compatible array of real transition constants by uniformly
bounded amounts to multiples of 2π satisfying the same overlap equations. -/
theorem compatible_periods {κ ι : Type*} [Fintype κ] [Fintype ι]
    (overlap : κ → κ → ι → ι → Prop) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : κ → ι → ℝ,
      (∀ k l i j, overlap k l i j → b k i - b k j = b l i - b l j) →
      ∃ n : κ → ι → ℤ,
        (∀ k l i j, overlap k l i j → n k i - n k j = n l i - n l j) ∧
        ∀ k i, |b k i - (2 * Real.pi) * (n k i : ℝ)| ≤ C := by
  classical
  let τ := {p : (κ × κ) × (ι × ι) // overlap p.1.1 p.1.2 p.2.1 p.2.2}
  let defect {R : Type} [AddCommGroup R] (v : κ × ι → R) (p : τ) :=
    v (p.1.1.1,p.1.2.1) - v (p.1.1.1,p.1.2.2) -
      (v (p.1.1.2,p.1.2.1) - v (p.1.1.2,p.1.2.2))
  let L : (κ × ι → ℤ) →+ (τ → ℤ) := {
    toFun := defect
    map_zero' := by ext; simp [defect]
    map_add' := by intros; ext; simp [defect]; abel }
  let F : (κ × ι → ℝ) →ₗ[ℝ] (τ → ℝ) := {
    toFun := defect
    map_add' := by intros; ext; simp [defect]; abel
    map_smul' := by intros; ext; simp [defect]; ring }
  obtain ⟨C,hC,happrox⟩ := integral_kernel_approximation L F.toContinuousLinearMap
    (fun z j ↦ by change defect (fun i ↦ (z i : ℝ)) j = ((defect z j : ℤ) : ℝ); simp [defect])
  let μ := 2 * Real.pi
  have hμ : 0 < μ := by dsimp [μ]; positivity
  refine ⟨μ*C, mul_nonneg hμ.le hC, ?_⟩
  intro b hb
  let x (p : κ × ι) := b p.1 p.2 / μ
  have hx : F.toContinuousLinearMap x = 0 := by
    ext p
    change defect x p = 0
    dsimp only [defect,x]
    rw [← sub_div, ← sub_div, hb _ _ _ _ p.property, sub_self]
  obtain ⟨n,hn,hnear⟩ := happrox x hx
  refine ⟨fun k i ↦ n (k,i), fun k l i j h ↦
    sub_eq_zero.mp (congrFun hn (⟨((k,l),(i,j)),h⟩ : τ)), ?_⟩
  intro k i
  calc
    _ = μ * |x (k,i) - (n (k,i) : ℝ)| := by
      rw [← abs_of_pos hμ, ← abs_mul]
      congr 1
      dsimp only [x]
      field_simp
      dsimp [μ]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hnear _) hμ.le

end Submission.Obl.Weinstein__boundedCoulombGauge
