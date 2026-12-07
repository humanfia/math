import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PhysicalWeight
import Submission.Lib.OrderedGapStokes

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, PhysicalBoxes.lean. -/

/-!
# Spatial truncation of the weighted Cartesian graph

The radius of a raw box exceeds the norm of every vertex on the support
of its weight. All sixteen pairs of spatial faces therefore contribute
zero. Tangential traces handle the four sides of the parameter square.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels

open Submission.Lib.TetrahedronIntegral Submission.Lib.CubicalGraphStokes
open Submission.Lib.GraphCutoffFlux Submission.Lib.OrderedGapStokes
open CylinderSector MeasureTheory Set Filter Function Topology
open scoped ContDiff

noncomputable section

def physicalRadius (m : ℕ) : ℝ := (Real.exp (-(m:ℝ)))⁻¹ + 1

def physicalLower (m : ℕ) (i : Fin 19) : ℝ := if i.val < 3 then 0 else -physicalRadius m

def physicalUpper (m : ℕ) (i : Fin 19) : ℝ := if i.val < 3 then 1 else physicalRadius m

theorem physicalRadius_pos (m : ℕ) : 0 < physicalRadius m := by unfold physicalRadius; positivity

theorem physicalLower_le_upper (m : ℕ) : physicalLower m ≤ physicalUpper m := by
  intro i
  by_cases hi : i.val < 3
  · simp [physicalLower,physicalUpper,hi]
  · simp [physicalLower,physicalUpper,hi,(physicalRadius_pos m).le]

theorem physicalBox_subset (m : ℕ) : Icc (physicalLower m) (physicalUpper m) ⊆ cylinderSlab := by
  intro x hx
  have h (i : Fin 19) (hi : i.val < 3) : x i ∈ Icc 0 1 :=
    ⟨by simpa only [physicalLower,ite_eq_left hi] using hx.1 i,
      by simpa only [physicalUpper,ite_eq_left hi] using hx.2 i⟩
  exact ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide)⟩

theorem physicalOpen_subset (m : ℕ) : openBox (physicalLower m) (physicalUpper m) ⊆ cylinderSlab :=
  fun _ hx ↦ physicalBox_subset m ⟨fun i ↦ (hx i trivial).1.le,fun i ↦ (hx i trivial).2.le⟩

theorem spatial_coordinate (i : Fin 19) (hi : 3 ≤ i.val) : ∃ k j : Fin 4, ∀ x : Coord 19, x i = cylinderVertex k x j := by
  let k : Fin 4 := ⟨(i.val-3)/4,by omega⟩
  let j : Fin 4 := ⟨(i.val-3)%4,by omega⟩
  refine ⟨k,j,fun x ↦ congrArg x (Fin.ext ?_)⟩
  change i.val = (2 + 4*k.val + j.val) + 1
  dsimp [k,j]
  omega

theorem weight_spatial_lt (m : ℕ) {x : Coord 19} (hx : physicalWeight m x ≠ 0) (i : Fin 19) (hi : 3 ≤ i.val) :
    |x i| < physicalRadius m := by
  obtain ⟨k,j,h⟩ := spatial_coordinate i hi
  have hr : Real.exp (-(m:ℝ)) ≤ cylinderScale (Fin.natAdd 6 k) x := by
    by_contra! hlt
    exact hx ((weight_zero_near_small m hlt).self_of_nhds)
  have hb := vertex_bound_of_scale (Real.exp_pos (-(m:ℝ))) (cylinderVertex k x) (by simpa only [cylinderScale,Fin.addCases_right,cylinderVertex] using hr)
  rw [h x,← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le (cylinderVertex k x) j).trans_lt (lt_of_le_of_lt hb (lt_add_one _))

theorem weight_mem_physicalBox (m : ℕ) {x : Coord 19} (hx : x ∈ cylinderSlab) (hn : physicalWeight m x ≠ 0) :
    x ∈ Icc (physicalLower m) (physicalUpper m) := by
  have H (i : Fin 19) : x i ∈ Icc (physicalLower m i) (physicalUpper m i) := by
    by_cases hi : i.val < 3
    · simp only [physicalLower,physicalUpper,ite_eq_left hi]
      have he : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases he with rfl|rfl|rfl
      · exact hx.1
      · exact hx.2.1
      · exact hx.2.2
    · have hh := abs_lt.mp (weight_spatial_lt m hn i (by omega))
      simpa only [physicalLower,physicalUpper,ite_eq_right hi] using (show x i ∈ Icc (-physicalRadius m) (physicalRadius m) from ⟨hh.1.le,hh.2.le⟩)
  exact ⟨fun i ↦ (H i).1,fun i ↦ (H i).2⟩

def weightedField {n : ℕ} (χ : Coord (n+1) → ℝ) (A : Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ) :=
  fun x ↦ χ x • A x

private theorem coefficient_zero_of_normal {n : ℕ} {A : Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ} {i : Fin (n+1)} {x}
    (h : normalCoefficients A i x = 0) : A x (i.removeNth coordinateFrame) = 0 :=
  (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0))

private theorem eval_weighted {n : ℕ} (χ : Coord (n+1) → ℝ) (A : Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ) (x) (v) :
    weightedField χ A x v = χ x * A x v := rfl

theorem side_weightedValue (A : Field) (hA : ZeroSides A) (m : ℕ) {x : Coord 19}
    (hx : x ∈ Icc (physicalLower m) (physicalUpper m)) {i : Fin 19} (hi : i ≠ 0)
    (hc : x i = physicalLower m i ∨ x i = physicalUpper m i) :
    weightedField (n := 18) (physicalWeight m) A x (i.removeNth coordinateFrame) = 0 := by
  rw [eval_weighted]
  by_cases hw : physicalWeight m x = 0
  · rw [hw,zero_mul]
  by_cases h : i.val < 3
  · have hi' : i = 1 ∨ i = 2 := by omega
    have hslab := physicalBox_subset m hx
    have hsep : Injective (vertex (cylinderSpace x)) := by
      by_contra hh
      exact hw ((weight_zero_near_collision m hh).self_of_nhds)
    apply mul_eq_zero_of_right
    exact coefficient_zero_of_normal (hA x hslab.1 ⟨hslab.2,hsep⟩ i hi' (by
      simpa only [physicalLower,physicalUpper,ite_eq_left h] using hc))
  · exfalso
    have hh := abs_lt.mp (weight_spatial_lt m hw i (by omega))
    simp only [physicalLower,physicalUpper,ite_eq_right h] at hc
    rcases hc with hc|hc <;> linarith [hh.1,hh.2]

theorem side_faceIntegral_zero (A : Field) (hA : ZeroSides A) (m : ℕ) (i : Fin 19) (hi : i ≠ 0) (c : ℝ)
    (hc : c = physicalLower m i ∨ c = physicalUpper m i) :
    faceIntegral (physicalLower m) (physicalUpper m) (weightedField (n := 18) (physicalWeight m) A) i c = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  apply side_weightedValue A hA m _ hi
  · simpa only [Fin.insertNth_apply_same] using hc
  · refine Fin.insertNth_mem_Icc.mpr ⟨?_,hy⟩
    rcases hc with rfl|rfl
    · exact ⟨le_rfl,physicalLower_le_upper m i⟩
    · exact ⟨physicalLower_le_upper m i,le_rfl⟩

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
