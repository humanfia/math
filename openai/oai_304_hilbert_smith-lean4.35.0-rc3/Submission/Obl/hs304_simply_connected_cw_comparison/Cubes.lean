import Mathlib
import Submission.Obl.hs304_simply_connected_cw_comparison.Interface

/-!
# The unit cubes `I^n`, `I × I^n` and the sup-norm cube `[-1,1]^n`

Homeomorphisms of pairs between Mathlib's cube `Fin n → I` (with
`Cube.boundary`), the cylinder `I × (Fin n → I)` (with its boundary) and the
sup-norm cube `Disk n` (with `Bdry n`).
-/

namespace Submission.Obl.hs304_simply_connected_cw_comparison

open scoped unitInterval

/-- A point of `[-1,1]^m` lies on the boundary iff one of its coordinates is `±1`. -/
theorem mem_bdry_iff {m : ℕ} (x : Fin m → ℝ) (hx : ‖x‖ ≤ 1) :
    x ∈ Bdry m ↔ ∃ i, |x i| = 1 := by
  rw [mem_sphere_zero_iff_norm]
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have hlt : ‖x‖ < 1 := by
      rw [pi_norm_lt_iff one_pos]
      intro i
      rw [Real.norm_eq_abs]
      exact lt_of_le_of_ne ((Real.norm_eq_abs _).symm ▸ (norm_le_pi_norm x i).trans hx) (hne i)
    exact absurd h hlt.ne
  · rintro ⟨i, hi⟩
    apply le_antisymm hx
    rw [← hi, ← Real.norm_eq_abs]
    exact norm_le_pi_norm x i

theorem abs_two_mul_sub_one_le (t : I) : |2 * (t : ℝ) - 1| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [t.2.1, t.2.2]

theorem abs_two_mul_sub_one_eq_one_iff (t : I) : |2 * (t : ℝ) - 1| = 1 ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro h
    rcases abs_eq (zero_le_one) |>.mp h with h | h
    · right; ext; simp only [Set.Icc.coe_one]; linarith
    · left; ext; simp only [Set.Icc.coe_zero]; linarith
  · rintro (rfl | rfl) <;> norm_num

/-- `I^n ≃ₜ [-1,1]^n`, coordinatewise `t ↦ 2t - 1`. -/
noncomputable def cubeDisk (n : ℕ) : (Fin n → I) ≃ₜ Disk n where
  toFun t := ⟨fun i => 2 * (t i : ℝ) - 1, by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; rw [Real.norm_eq_abs]; exact abs_two_mul_sub_one_le (t i)⟩
  invFun x i := ⟨(x.1 i + 1) / 2, by
    have h := (norm_le_pi_norm x.1 i).trans (mem_closedBall_zero_iff.mp x.2)
    rw [Real.norm_eq_abs, abs_le] at h
    constructor <;> linarith [h.1, h.2]⟩
  left_inv t := by funext i; ext; simp
  right_inv x := by ext i; simp; ring
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => (continuous_const.mul
      (continuous_subtype_val.comp (continuous_apply i))).sub continuous_const
  continuous_invFun := by
    apply continuous_pi; intro i
    apply Continuous.subtype_mk
    exact ((continuous_apply i).comp continuous_subtype_val).add continuous_const |>.div_const _

@[simp] theorem cubeDisk_apply (n : ℕ) (t : Fin n → I) (i : Fin n) :
    ((cubeDisk n t : Disk n) : Fin n → ℝ) i = 2 * (t i : ℝ) - 1 := rfl

theorem cubeDisk_mem_bdry_iff (n : ℕ) (t : Fin n → I) :
    ((cubeDisk n t : Disk n) : Fin n → ℝ) ∈ Bdry n ↔ t ∈ Cube.boundary (Fin n) := by
  rw [mem_bdry_iff _ (mem_closedBall_zero_iff.mp (cubeDisk n t).2)]
  simp only [cubeDisk_apply, abs_two_mul_sub_one_eq_one_iff]
  rfl

theorem cubeDisk_symm_mem_boundary_iff (n : ℕ) (x : Disk n) :
    (cubeDisk n).symm x ∈ Cube.boundary (Fin n) ↔ (x : Fin n → ℝ) ∈ Bdry n := by
  rw [← cubeDisk_mem_bdry_iff, Homeomorph.apply_symm_apply]

/-- `I × I^n ≃ₜ I^(n+1)` by `Fin.cons`. -/
def consCube (n : ℕ) : (I × (Fin n → I)) ≃ₜ (Fin (n + 1) → I) where
  toEquiv := Fin.consEquiv (fun _ : Fin (n + 1) => I)
  continuous_toFun := by
    apply continuous_pi; intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.consEquiv, Fin.cons_zero]; fun_prop
    · simp only [Fin.consEquiv, Fin.cons_succ]; fun_prop
  continuous_invFun := by
    simp only [Fin.consEquiv]
    exact (continuous_apply 0).prodMk (continuous_pi fun j => continuous_apply j.succ)

/-- `I × I^n ≃ₜ [-1,1]^(n+1)`: the first coordinate is the cylinder coordinate. -/
noncomputable def cylDisk (n : ℕ) : (I × (Fin n → I)) ≃ₜ Disk (n + 1) :=
  (consCube n).trans (cubeDisk (n + 1))

theorem cylDisk_apply_zero (n : ℕ) (t : I) (y : Fin n → I) :
    ((cylDisk n (t, y) : Disk (n + 1)) : Fin (n + 1) → ℝ) 0 = 2 * (t : ℝ) - 1 := by
  simp [cylDisk, consCube, Fin.consEquiv]

theorem cylDisk_apply_succ (n : ℕ) (t : I) (y : Fin n → I) (i : Fin n) :
    ((cylDisk n (t, y) : Disk (n + 1)) : Fin (n + 1) → ℝ) i.succ = 2 * (y i : ℝ) - 1 := by
  simp [cylDisk, consCube, Fin.consEquiv]

theorem cylDisk_mem_bdry_iff (n : ℕ) (t : I) (y : Fin n → I) :
    ((cylDisk n (t, y) : Disk (n + 1)) : Fin (n + 1) → ℝ) ∈ Bdry (n + 1) ↔
      (t = 0 ∨ t = 1) ∨ y ∈ Cube.boundary (Fin n) := by
  rw [mem_bdry_iff _ (mem_closedBall_zero_iff.mp (cylDisk n (t, y)).2), Fin.exists_fin_succ,
    cylDisk_apply_zero, abs_two_mul_sub_one_eq_one_iff]
  simp only [cylDisk_apply_succ, abs_two_mul_sub_one_eq_one_iff]
  rfl

end Submission.Obl.hs304_simply_connected_cw_comparison
