-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, GaugeCutoffComparison.lean.
-- Adapted from this LOT tree, o060/x0156 at 5f01301, GaugeCutoffComparison.lean.
-- Adapted from this LOT tree, o058/x0147, GaugeCutoffComparison.lean.
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.IndexCutoff

/-! Error made by projecting the stationary gauge test space into the
original Galerkin window. The derivative on its discarded tail cancels. -/

noncomputable section
namespace Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.MorseIndex

open Submission.Obl.Weinstein__hessianSpectralWindows.DiscreteSpectral
open Module Set Filter
open scoped Topology RealInnerProductSpace
open scoped Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.MorseIndex

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (D : Reference V)

/-- A bounded multiplication operator has uniformly small spectral tails
on the entire reference graph unit ball. -/
theorem graph_tail (K : End ℝ V) {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε)
    (bound : ∀ v, ‖K v‖ ≤ M * ‖v‖) :
    ∀ᶠ n : ℕ in atTop, ∀ v, ‖K v - (space D n).starProjection (K v)‖ ≤ ε * (‖v‖ + ‖D.op v‖) := by
  filter_upwards [perturbation_tail D K hM bound (C := M/ε) hε] with n cut v
  by_cases hv : ‖D.op v‖ ≤ (M/ε) * ‖v‖
  · exact (cut v hv).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hε.le)
  · have small : M * ‖v‖ ≤ ε * ‖D.op v‖ := by
      have hh := mul_le_mul_of_nonneg_left (le_of_not_ge hv) hε.le
      rwa [← mul_assoc,show ε * (M/ε) = M by field_simp] at hh
    calc
      _ ≤ ‖K v‖ := by
        rw [← Submodule.starProjection_orthogonal_val]
        exact (space D n)ᗮ.norm_starProjection_apply_le _
      _ ≤ M * ‖v‖ := bound _
      _ ≤ ε * ‖D.op v‖ := small
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) hε.le

/-- A symmetric map preserving a finite window commutes with its projection. -/
theorem project_preserving {S : End ℝ V} (hs : S.IsSymmetric) (n : ℕ)
    (inv : ∀ v ∈ space D n, S v ∈ space D n) (v : V) : (space D n).starProjection (S v) = S ((space D n).starProjection v) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (inv _ ((space D n).starProjection_apply_mem v))
  intro w hw
  rw [← map_sub,hs]
  exact (space D n).starProjection_inner_eq_zero _ _ (inv w hw)

private theorem high_orth (n : ℕ) (w v : V) (hw : w ∈ space D n) : ⟪w,v - (space D n).starProjection v⟫ = 0 :=
  (real_inner_comm _ _).trans ((space D n).starProjection_inner_eq_zero v w hw)

/-- The difference of the two quadratic values contains only the bounded
part of the Hessian. The second derivative of the gauge parameter cancels
by stationarity. -/
theorem projected_quadratic (n : ℕ) (A S : End ℝ V) (ha : A.IsSymmetric) (hs : S.IsSymmetric)
    (inv : ∀ v ∈ space D n, S v ∈ space D n) {b f : V} (hb : b ∈ space D n)
    (gauge : S (A f) = 0) (square : A (A f) = S (A (A f))) :
    let y := b + A f
    let x := (space D n).starProjection y
    ⟪A y,y⟫ - ⟪A x,x⟫ = ⟪(A-D.op) (b+x), y-x⟫ := by
  dsimp only
  let y := b + A f
  let x := (space D n).starProjection y
  let t := y-x
  have hx : x ∈ space D n := (space D n).starProjection_apply_mem y
  have pt : t = A f - (space D n).starProjection (A f) := by
    change b + A f - (space D n).starProjection (b + A f) = _
    rw [map_add,Submodule.starProjection_eq_self_iff.mpr hb]
    abel
  have st : S t = 0 := by rw [pt,map_sub,← project_preserving D hs n inv,gauge,map_zero,sub_zero]
  have gg : ⟪A (A f),t⟫ = 0 := by
    calc
      _ = ⟪S (A (A f)),t⟫ := congrArg (fun z => ⟪z,t⟫) square
      _ = 0 := by rw [hs,st,inner_zero_right]
  have vanish {v : V} (hv : v ∈ space D n) : ⟪D.op v,t⟫ = 0 :=
    high_orth D n _ y (preserves_band _ _ hv)
  have eqy : ⟪A y,t⟫ = ⟪A b,t⟫ := by
    change ⟪A (b+A f),t⟫ = _
    rw [map_add,inner_add_left,gg,add_zero]
  have pol : ⟪A y,y⟫ - ⟪A x,x⟫ = ⟪A y,t⟫ + ⟪A x,t⟫ := by
    change _ = ⟪A y,y-x⟫ + ⟪A x,y-x⟫
    rw [inner_sub_right,inner_sub_right,ha y x,real_inner_comm y (A x)]
    ring
  change ⟪A y,y⟫ - ⟪A x,x⟫ = ⟪(A-D.op) (b+x),t⟫
  rw [pol,eqy,map_add,inner_add_left,LinearMap.sub_apply,LinearMap.sub_apply,
    inner_sub_left,inner_sub_left,vanish hb,vanish hx,sub_zero,sub_zero]

/-- Uniform estimate in ordinary norm for projected augmented trial spaces.
Only the scalar graph norm occurs on the right. -/
theorem eventual_quadratic_error (A S : End ℝ V) (ha : A.IsSymmetric) (hs : S.IsSymmetric)
    (inv : ∀ n v, v ∈ space D n → S v ∈ space D n)
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) (bound : ∀ v, ‖A v - D.op v‖ ≤ M * ‖v‖) :
    ∀ᶠ n : ℕ in atTop, ∀ b ∈ space D n, ∀ f ∈ space D n,
      S (A f) = 0 → A (A f) = S (A (A f)) →
      let y := b + A f
      let x := (space D n).starProjection y
      |⟪A y,y⟫ - ⟪A x,x⟫| ≤ M * (‖b‖+‖x‖) * (ε * (‖f‖+‖D.op f‖)) := by
  let K := A-D.op
  filter_upwards [graph_tail D K hM hε bound] with n cut b hb f hf gauge sq
  let y := b + A f
  let x := (space D n).starProjection y
  have dmem : D.op f ∈ space D n := preserves_band D.op _ hf
  have tail : y - x = K f - (space D n).starProjection (K f) := by
    change b + A f - (space D n).starProjection (b+A f) = A f - D.op f - (space D n).starProjection (A f - D.op f)
    rw [map_add,map_sub,Submodule.starProjection_eq_self_iff.mpr hb,
      Submodule.starProjection_eq_self_iff.mpr dmem]
    abel
  change |⟪A y,y⟫ - ⟪A x,x⟫| ≤ _
  rw [projected_quadratic D n A S ha hs (inv n) hb gauge sq]
  change |⟪K (b+x),y-x⟫| ≤ _
  apply (abs_real_inner_le_norm _ _).trans
  rw [tail]
  exact mul_le_mul ((bound (b+x)).trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) hM))
    (cut f) (norm_nonneg _) (mul_nonneg hM (add_nonneg (norm_nonneg _) (norm_nonneg _)))

end Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.MorseIndex
