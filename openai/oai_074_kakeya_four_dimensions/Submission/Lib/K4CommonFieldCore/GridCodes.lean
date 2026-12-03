/- Adapted from: here:o250
Session x0877; original source Submission/Obl/k4_horizontal_wide_interval_return/GridCodes.lean. -/
import Submission.Lib.K4MovingMeshBoxes.Geometry

namespace Submission.Lib.K4CommonFieldCore

open MeasureTheory Set Finset
open scoped Classical

/-- A bounded integer grid includes a default zero index, covers all
snapped points in the box, and has controlled size and coordinates. -/
theorem exists_bounded_integer_grid {B ω : ℝ} (hB : 0 < B) (hω : 0 < ω) (hωB : ω ≤ B) :
    ∃ F : Finset ℤ, 0 ∈ F ∧ (F.card : ℝ)*ω ≤ 7*B ∧
      (∀ j ∈ F, |ω*(j : ℝ)| ≤ B+ω) ∧
      ∀ r : ℝ, |r| ≤ B → ⌊r/ω⌋ ∈ F := by
  obtain ⟨S,hS,hcover⟩ := Submission.Lib.K4MovingMeshBoxes.interval_mesh_cover hω hB.le 0
  let F := insert 0 (S.filter (fun j : ℤ => |ω*(j : ℝ)| ≤ B+ω))
  have hcard : (F.card : ℝ) ≤ S.card+1 := by
    have hh : F.card ≤ S.card+1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_filter_le _ _) 1)
    exact_mod_cast hh
  refine ⟨F,Finset.mem_insert_self _ _,?_,?_,?_⟩
  · calc (F.card : ℝ)*ω ≤ ((S.card : ℝ)+1)*ω := mul_le_mul_of_nonneg_right hcard hω.le
      _ ≤ (4*B/ω+2+1)*ω := mul_le_mul_of_nonneg_right (by linarith) hω.le
      _ = 4*B+3*ω := by field_simp; ring
      _ ≤ 7*B := by linarith
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simp only [Int.cast_zero,mul_zero,abs_zero]
      positivity
    · exact (Finset.mem_filter.mp hj).2
  · intro r hr
    apply Finset.mem_insert_of_mem
    refine Finset.mem_filter.mpr ⟨hcover r (by simpa only [sub_zero] using hr),?_⟩
    have hlo := Int.floor_le (r/ω)
    have hhi := Int.lt_floor_add_one (r/ω)
    rw [le_div_iff₀ hω] at hlo
    rw [div_lt_iff₀ hω] at hhi
    rw [abs_le] at hr ⊢
    constructor <;> nlinarith [hr.1,hr.2]

/-- Snapping a function of the old state produces a finite observation
with the correct one-dimensional size, including unused zero states. -/
theorem exists_snapped_state_code {Ω Q : Type*} [MeasurableSpace Ω]
    (state : SimpleFunc Ω Q) (keep : Q → Prop) (r : Q → ℝ) {B ω : ℝ}
    (hB : 0 ≤ B) (hω : 0 < ω)
    (hbound : ∀ q ∈ state.range, keep q → |r q| ≤ B) :
    ∃ code : SimpleFunc Ω ℤ,
      (∀ p, code p=if keep (state p) then ⌊r (state p)/ω⌋ else 0) ∧
      (code.range.card : ℝ)*ω ≤ 4*B+2*ω ∧
      ∀ j ∈ code.range, |ω*(j : ℝ)| ≤ B+ω := by
  classical
  let r' (q : Q) : ℝ := if keep q then r q else 0
  let code := state.map (fun q => ⌊r' q/ω⌋)
  have hr (p : Ω) : |r' (state p)| ≤ B := by
    by_cases hp : keep (state p)
    · simpa only [r',ite_eq_left hp] using hbound (state p) (state.mem_range_self p) hp
    · simpa only [r',ite_eq_right hp,abs_zero] using hB
  obtain ⟨F,hF,hcover⟩ := Submission.Lib.K4MovingMeshBoxes.interval_mesh_cover hω hB 0
  have hsub : code.range ⊆ F := by
    intro j hj
    obtain ⟨p,hp⟩ := SimpleFunc.mem_range.mp hj
    rw [← hp]
    apply hcover
    simpa only [sub_zero] using hr p
  refine ⟨code,?_,?_,?_⟩
  · intro p
    by_cases hp : keep (state p) <;> simp [code,r',hp]
  · calc (code.range.card : ℝ)*ω ≤ (F.card : ℝ)*ω :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hω.le
      _ ≤ (4*B/ω+2)*ω := mul_le_mul_of_nonneg_right hF hω.le
      _ = 4*B+2*ω := by field_simp
  · intro j hj
    obtain ⟨p,hp⟩ := SimpleFunc.mem_range.mp hj
    have hfloor : ⌊r' (state p)/ω⌋=j := hp
    have hlo := Int.floor_le (r' (state p)/ω)
    have hhi := Int.lt_floor_add_one (r' (state p)/ω)
    rw [hfloor,le_div_iff₀ hω] at hlo
    rw [hfloor,div_lt_iff₀ hω] at hhi
    have hrp := abs_le.mp (hr p)
    rw [abs_le]
    constructor <;> nlinarith [hrp.1,hrp.2]

/-- Distinct integer grid positions have the required uniform bound on
the number of neighbors inside any real interval. -/
theorem integer_grid_near_card {ι : Type*} [Fintype ι]
    (n : ι → ℤ) (hinj : Function.Injective n) {ω ζ : ℝ}
    (hω : 0 < ω) (hζ : 0 ≤ ζ) (x : ℝ) :
    ((Finset.univ.filter (fun i => |ω*(n i : ℝ)-x| < ζ)).card : ℝ) ≤ 4*ζ/ω+2 := by
  classical
  obtain ⟨F,hF,hcover⟩ := Submission.Lib.K4MovingMeshBoxes.interval_mesh_cover hω hζ x
  let S := Finset.univ.filter (fun i => |ω*(n i : ℝ)-x| < ζ)
  have hsub : S.image n ⊆ F := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    have hnear := (Finset.mem_filter.mp hi).2
    have hfloor : ⌊(ω*(n i : ℝ))/ω⌋=n i := by
      rw [show ω*(n i : ℝ)/ω=(n i : ℝ) by field_simp]
      simp only [Int.floor_intCast]
    rw [← hfloor]
    exact hcover _ hnear.le
  calc (S.card : ℝ) = ((S.image n).card : ℝ) := by
        rw [Finset.card_image_of_injective S hinj]
    _ ≤ (F.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ _ := hF

end Submission.Lib.K4CommonFieldCore
