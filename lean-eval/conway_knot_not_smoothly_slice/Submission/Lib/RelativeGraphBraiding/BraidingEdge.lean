-- Adapted from: here:o004
import Submission.Lib.RelativeGraphBraiding.TriangleVisibility
import Submission.Lib.RelativeGraphBraiding.Projection

namespace Submission.Lib.RelativeGraphBraiding

open LeanEval.KnotTheory Set Function AffineMap
open Submission.Lib.KnotTrace (Plane)
open TriangleVisibility

noncomputable section

/-- Signed determinant of the two projected radius vectors. Its sign is the
direction in which the affine edge runs through the pages about the axis. -/
def turn (a : Plane) : Plane →ₗ[ℝ] ℝ :=
  a.1 • LinearMap.snd ℝ ℝ ℝ - a.2 • LinearMap.fst ℝ ℝ ℝ

theorem turn_apply (a b : Plane) : turn a b = a.1 * b.2 - a.2 * b.1 := rfl

theorem turn_self (a : Plane) : turn a a = 0 := by rw [turn_apply]; ring

theorem turn_swap (a b : Plane) : turn a b = -turn b a := by simp only [turn_apply]; ring

theorem turn_lineMap (a b : Plane) (s t : ℝ) :
    turn (lineMap a b s) (lineMap a b t) = (t-s) * turn a b := by
  simp [turn_apply, lineMap_apply_module, smul_eq_mul]
  ring

/-- The projected apex for the two positive replacement edges can be chosen in
an open set, leaving freedom to avoid the other vertices and their lines. -/
theorem apex_region {a b : Plane} (h : turn a b < 0) :
    IsOpen {q : Plane | 0 < turn a q ∧ 0 < turn q b} ∧
      {q : Plane | 0 < turn a q ∧ 0 < turn q b}.Nonempty := by
  constructor
  · change IsOpen ({q : Plane | 0 < turn a q} ∩ {q : Plane | 0 < turn q b})
    apply IsOpen.inter
    · exact isOpen_lt continuous_const (turn a).continuous_of_finiteDimensional
    · exact isOpen_lt continuous_const (show Continuous (fun q : Plane => turn q b) by
        simp only [turn_apply]; fun_prop)
  · refine ⟨-(a+b), ?_, ?_⟩
    · simpa [turn_self] using neg_pos.mpr h
    · rw [turn_swap, map_neg, map_add, turn_self, turn_swap b a]
      linarith

private theorem noncollinear {a b q : Plane} (hab : turn a b < 0) (ha : 0 < turn a q)
    (hb : 0 < turn q b) : turn (b-a) (q-a) ≠ 0 := by
  have eq : turn (b-a) (q-a) = turn a b - turn a q - turn q b := by
    simp only [turn_apply, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [eq]
  linarith

private def apexWeight (a b q : Plane) : Plane →ᵃ[ℝ] ℝ :=
  (turn (b-a) (q-a))⁻¹ •
    ((turn (b-a)).toAffineMap - AffineMap.const ℝ Plane (turn (b-a) a))

private theorem apexWeight_apply (a b q x : Plane) :
    apexWeight a b q x = turn (b-a) (x-a) / turn (b-a) (q-a) := by
  change (turn (b-a) (q-a))⁻¹ * (turn (b-a) x - turn (b-a) a) = _
  simp only [map_sub, div_eq_inv_mul]

private def baseLevel (a b : Plane) (r s : ℝ) : Plane →ᵃ[ℝ] ℝ :=
  ((-r/turn a b) • turn b + (s/turn a b) • turn a).toAffineMap

private theorem baseLevel_left {a b : Plane} (h : turn a b ≠ 0) (r s : ℝ) :
    baseLevel a b r s a = r := by
  change -r / turn a b * turn b a + s / turn a b * turn a a = _
  rw [turn_self, turn_swap b a]
  field_simp
  ring

private theorem baseLevel_right {a b : Plane} (h : turn a b ≠ 0) (r s : ℝ) :
    baseLevel a b r s b = s := by
  change -r / turn a b * turn b b + s / turn a b * turn a b = _
  rw [turn_self, mul_zero,zero_add,div_mul_cancel₀ _ h]

/-- A negative polygon edge with all projected crossings on one side swings
across an empty triangle to two positive edges. Taking the sign negative
places the apex below every crossing. The remaining edges are fixed. -/
theorem positive_replacement {ι : Type*} [Finite ι] (first last : ι → R3)
    {a b : R3} (negative : turn (horizontal a) (horizontal b) < 0)
    (sign : ℝ) (sign_ne : sign ≠ 0)
    (above : ∀ i x, x ∈ segment ℝ (first i) (last i) → ∀ y ∈ segment ℝ a b,
      horizontal x = horizontal y → sign * x 2 ≤ sign * y 2)
    {q : Plane} (ha : 0 < turn (horizontal a) q) (hb : 0 < turn q (horizontal b)) :
    ∃ c : R3, horizontal c = q ∧ 0 < turn (horizontal a) (horizontal c) ∧
      0 < turn (horizontal c) (horizontal b) ∧ ∀ i,
      segment ℝ (first i) (last i) ∩ convexHull ℝ ({a,b,c} : Set R3) ⊆ segment ℝ a b := by
  let p := horizontal.toLinearMap.toAffineMap
  let z : R3 →ᵃ[ℝ] ℝ := sign • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).toLinearMap.toAffineMap
  let w := apexWeight (p a) (p b) q
  let f := baseLevel (p a) (p b) (z a) (z b)
  have reg := noncollinear negative ha hb
  have wa : w (p a) = 0 := by simp [w, apexWeight_apply]
  have wb : w (p b) = 0 := by simp [w, apexWeight_apply, turn_self]
  have wq : w q = 1 := div_self reg |>.symm ▸ apexWeight_apply (p a) (p b) q q
  have fa : f (p a) = z a := baseLevel_left negative.ne _ _
  have fb : f (p b) = z b := baseLevel_right negative.ne _ _
  obtain ⟨H,hH⟩ := clear_triangle first last p z a b q w f wa wb wq fa fb (by
    intro i x hx hproj
    obtain ⟨y,hy,ey⟩ := (image_segment ℝ p a b) ▸ hproj
    have bound := above i x hx y hy ey.symm
    obtain ⟨t,_,rfl⟩ := segment_eq_image_lineMap ℝ a b ▸ hy
    rw [← ey, p.apply_lineMap, f.apply_lineMap, fa, fb, ← z.apply_lineMap]
    exact bound)
  let c : R3 := BraidClosure.mkR3 q.1 q.2 (H / sign)
  have pc : p c = q := rfl
  have zc : z c = H := by change sign * (H / sign) = H; field_simp
  exact ⟨c,pc,pc.symm ▸ ha,pc.symm ▸ hb,hH c pc zc.ge⟩

end
end Submission.Lib.RelativeGraphBraiding
