-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/NormalScale.lean.
import Mathlib

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Nearest-point coordinates on a closed convex set. The variational inequality
controls the projection and the displacement normal to the set at the same time. -/
structure NormalProjection (C : Set E) where
  proj : E → E
  mem : ∀ x, proj x ∈ C
  normal : ∀ x z, z ∈ C → inner ℝ (x - proj x) (z - proj x) ≤ 0

namespace NormalProjection

variable {C : Set E}

theorem exists_of_complete (ne : C.Nonempty) (complete : IsComplete C) (conv : Convex ℝ C) :
    Nonempty (NormalProjection C) := by
  choose p hp hn using exists_norm_eq_iInf_of_complete_convex ne complete conv
  exact ⟨⟨p, hp, fun x => (norm_eq_iInf_iff_real_inner_le_zero conv (hp x)).mp (hn x)⟩⟩

private theorem bounds {x y p q : E}
    (hx : inner ℝ (x - p) (q - p) ≤ 0) (hy : inner ℝ (y - q) (p - q) ≤ 0) :
    dist p q ≤ dist x y ∧ dist (x-p) (y-q) ≤ dist x y := by
  have cross : 0 ≤ inner ℝ (p-q) ((x-p)-(y-q)) := by
    rw [← neg_sub p q, inner_neg_right] at hx
    rw [inner_sub_right,real_inner_comm (x-p),real_inner_comm (y-q)]
    linarith
  have sq := norm_add_sq_real (p-q) ((x-p)-(y-q))
  rw [show p - q + ((x-p)-(y-q)) = x-y by abel] at sq
  simp only [dist_eq_norm]
  constructor <;> apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  · linarith [sq_nonneg ‖(x-p)-(y-q)‖]
  · linarith [sq_nonneg ‖p-q‖]

variable (P : NormalProjection C)

theorem lipschitz : LipschitzWith 1 P.proj := LipschitzWith.mk_one fun x y =>
  (bounds (P.normal x _ (P.mem y)) (P.normal y _ (P.mem x))).1

theorem normal_lipschitz : LipschitzWith 1 (fun x => x - P.proj x) := LipschitzWith.mk_one fun x y =>
  (bounds (P.normal x _ (P.mem y)) (P.normal y _ (P.mem x))).2

theorem unique {x p : E} (hp : p ∈ C) (n : ∀ z ∈ C, inner ℝ (x-p) (z-p) ≤ 0) :
    P.proj x = p := by
  simpa using (bounds (P.normal x p hp) (n _ (P.mem x))).1

theorem fixes {x : E} (hx : x ∈ C) : P.proj x = x :=
  P.unique hx (by simp)

/-- Multiply the distance along each outward normal ray by the same factor. -/
def scale (t : ℝ) (x : E) : E := P.proj x + t • (x - P.proj x)

theorem scale_fixes {x : E} (hx : x ∈ C) (t : ℝ) : P.scale t x = x := by
  simp [scale, P.fixes hx]

theorem proj_scale {t : ℝ} (ht : 0 ≤ t) (x : E) : P.proj (P.scale t x) = P.proj x := by
  apply P.unique (P.mem x)
  intro z hz
  rw [scale,add_sub_cancel_left,real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos ht (P.normal x z hz)

theorem scale_scale (u : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    P.scale u (P.scale t x) = P.scale (u*t) x := by
  rw [scale, P.proj_scale ht, scale, add_sub_cancel_left, smul_smul]
  rfl

theorem scale_one (x : E) : P.scale 1 x = x := by simp [scale]

theorem continuous_scale (t : ℝ) : Continuous (P.scale t) :=
  P.lipschitz.continuous.add (continuous_const.smul P.normal_lipschitz.continuous)

theorem contraction {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    LipschitzWith 1 (P.scale t) := by
  apply LipschitzWith.mk_one
  intro x y
  have val (z : E) : P.scale t z = (1-t) • P.proj z + t • z := by unfold scale; module
  rw [val,val]
  refine (dist_add_add_le ..).trans ?_
  simp only [dist_smul₀, Real.norm_of_nonneg ht, Real.norm_of_nonneg (sub_nonneg.mpr ht')]
  have bound := P.lipschitz.dist_le_mul x y
  simp only [NNReal.coe_one,one_mul] at bound
  nlinarith [mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr ht')]

theorem expansion {t : ℝ} (ht : 1 ≤ t) (x y : E) :
    dist (P.scale t x) (P.scale t y) ≤ t * dist x y := by
  have val (z : E) : P.scale t z = z + (t-1) • (z - P.proj z) := by unfold scale; module
  rw [val,val]
  refine (dist_add_add_le ..).trans ?_
  rw [dist_smul₀, Real.norm_of_nonneg (sub_nonneg.mpr ht)]
  have bound := P.normal_lipschitz.dist_le_mul x y
  simp only [NNReal.coe_one,one_mul] at bound
  nlinarith [mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr ht)]

/-- This ambient change fixes the convex set pointwise, including its boundary. -/
noncomputable def homeo (t : ℝ) (ht : 0 < t) : E ≃ₜ E where
  toFun := P.scale t
  invFun := P.scale t⁻¹
  left_inv x := by rw [P.scale_scale _ ht.le, inv_mul_cancel₀ ht.ne', P.scale_one]
  right_inv x := by rw [P.scale_scale _ (inv_nonneg.mpr ht.le), mul_inv_cancel₀ ht.ne', P.scale_one]
  continuous_toFun := P.continuous_scale t
  continuous_invFun := P.continuous_scale t⁻¹

end NormalProjection

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
