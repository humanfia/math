import Submission.Obl.SphereFlow__PIC2__bw_active_constraints_euler.Basic

namespace Submission.Obl.SphereFlow__PIC2__bw_active_constraints_euler

open Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder
open Submission.Obl.SphereFlow__PIC2__strict_pic2_margin
open Set
open scoped BigOperators

noncomputable section

abbrev FrameTests (n : ℕ) := {e : Frame n // IsFrame e} ×
  (Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1)

scoped instance compactFrames (n : ℕ) : CompactSpace {e : Frame n // IsFrame e} :=
  isCompact_iff_compactSpace.mp (isCompact_frames n)

abbrev UnitVec (n : ℕ) := {v : Vec n // (∑ i, v i * v i) = 1}

lemma compact_unitVec (n : ℕ) : IsCompact {v : Vec n | (∑ i, v i * v i) = 1} := by
  apply (isCompact_univ_pi (fun _ : Fin n => (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1)))).of_isClosed_subset
  · exact isClosed_eq (by fun_prop) continuous_const
  · intro v hv i hi
    have hb : v i * v i ≤ ∑ j, v j * v j :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
    change (∑ j, v j * v j) = 1 at hv
    rw [hv] at hb
    constructor <;> nlinarith [sq_nonneg (v i + 1), sq_nonneg (v i - 1)]

scoped instance compactUnitVec (n : ℕ) : CompactSpace (UnitVec n) :=
  isCompact_iff_compactSpace.mp (compact_unitVec n)

lemma gap_smul_vec {n : ℕ} (s : ℝ) (R : Tensor n) (c : ℝ) (v : Vec n) :
    gap s R (c • v) = c ^ 2 * gap s R v := by
  have h1 : (∑ i, ∑ j, ric R i j * (c * v i) * (c * v j)) =
      c ^ 2 * (∑ i, ∑ j, ric R i j * v i * v j) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h2 : (∑ i, (c * v i) * (c * v i)) = c ^ 2 * (∑ i, v i * v i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [gap, Pi.smul_apply, smul_eq_mul, h1, h2]
  ring

lemma pinch_iff_unit {n : ℕ} (s : ℝ) (R : Tensor n) :
    Pinch s R ↔ ∀ v : UnitVec n, 0 ≤ gap s R v := by
  constructor
  · intro h v
    exact sub_nonneg.mpr (h v)
  · intro h v
    apply sub_nonneg.mp
    change 0 ≤ gap s R v
    by_cases hv : dot v v = 0
    · rw [dot_self_zero hv]
      simp [gap]
    have hvpos : 0 < dot v v := (dot_self_nonneg v).lt_of_ne' hv
    let c : ℝ := (Real.sqrt (dot v v))⁻¹
    have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hvpos)
    have he : c ^ 2 * dot v v = 1 := by
      dsimp [c]
      rw [inv_pow, Real.sq_sqrt hvpos.le, inv_mul_cancel₀ hvpos.ne']
    have hu : (∑ i, (c • v) i * (c • v) i) = 1 := by
      change dot (c • v) (c • v) = 1
      simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul, sq, mul_assoc] using he
    have hh := h ⟨c • v, hu⟩
    change 0 ≤ gap s R (c • v) at hh
    rw [gap_smul_vec] at hh
    exact nonneg_of_mul_nonneg_right hh (sq_pos_of_pos hc)

lemma cone_iff {n : ℕ} (hL : LinearFacts n) {s : ℝ} (hs : 0 < s) (R : Tensor n) :
    R ∈ Cone s ↔ Algebraic R ∧ PIC (undo s R) ∧ Pinch s (undo s R) := by
  constructor
  · rintro ⟨T, hT, hp, rfl⟩
    have hi := hL.1 s hs T hT.1
    rw [hi.2.2.1]
    exact ⟨hi.1, hT, hp⟩
  · rintro ⟨ha, hpic, hp⟩
    exact ⟨undo s R, hpic, hp, (hL.1 s hs R ha).2.2.2.symm⟩

lemma undo_ne_zero {n : ℕ} (hL : LinearFacts n) {s : ℝ} (hs : 0 < s)
    {R : Tensor n} (ha : Algebraic R) (hn : ‖R‖ = 1) : undo s R ≠ 0 := by
  intro hz
  have he := (hL.1 s hs R ha).2.2.2
  rw [hz, deform_zero] at he
  have : ‖R‖ = 0 := by rw [← he, norm_zero]
  linarith

/-- PIC2 tests pulled back to the deformed tensor coordinates. -/
def picPull {n : ℕ} (s : ℝ) (z : FrameTests n) : Tensor n →ₗ[ℝ] ℝ :=
  (testLinear z.1.val z.2.1.val z.2.2.val).comp (undoLinear s)

/-- Unit Ricci tests pulled back to the deformed tensor coordinates. -/
def ricPull {n : ℕ} (s : ℝ) (v : UnitVec n) : Tensor n →ₗ[ℝ] ℝ :=
  (gapLinear s v.val).comp (undoLinear s)

lemma pic_iff_tests {n : ℕ} (R : Tensor n) :
    PIC R ↔ Algebraic R ∧ ∀ z : FrameTests n, 0 ≤ test R z.1.val z.2.1.val z.2.2.val := by
  constructor
  · intro h
    exact ⟨h.1, fun z => h.2 z.1.val z.1.property z.2.1.val z.2.2.val
      z.2.1.property z.2.2.property⟩
  · rintro ⟨h, hz⟩
    refine ⟨h, ?_⟩
    intro e he x y hx hy
    exact hz (⟨e, he⟩, ⟨x, hx⟩, ⟨y, hy⟩)

end
end Submission.Obl.SphereFlow__PIC2__bw_active_constraints_euler
