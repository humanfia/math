-- Adapted from o003/x0014, e516273, Submission/Obl/Disk__nontrivialFundamentalGroup/RelativeApproximation.lean.
import Submission.Obl.Disk__smoothFramedLoopRepresentative
import Submission.Lib.ClutchingCylinder

/-!
# Finite smooth approximation on the square of a homotopy

The compact-domain interpolation from the smooth representative theorem
allows an extra homotopy parameter. Its finite samples have one common
strict collar, and the displacement and residual frame approximations each
preserve all the zeros of the input.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.RelativeApproximation

open Set Filter Topology Function
open Submission.Lib Submission.Lib.TetrahedronIntegral
open Submission.Obl.Disk__smoothFramedLoopRepresentative
open scoped ContDiff unitInterval Distributions

noncomputable section

abbrev Times := I × I
abbrev FrameTimes := I × Parameters
abbrev FrameChart := ℝ × Base × E

def timesPoint (z : Times) : ℝ × ℝ := (z.1,z.2)
def framePoint (z : FrameTimes) : FrameChart := (z.1,chartPoint z.2)

theorem continuous_timesPoint : Continuous timesPoint :=
  continuous_fst.subtype_val.prodMk continuous_snd.subtype_val

theorem injective_timesPoint : Injective timesPoint := fun _ _ h ↦
  Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

theorem continuous_framePoint : Continuous framePoint :=
  continuous_fst.subtype_val.prodMk (continuous_chartPoint.comp continuous_snd)

theorem injective_framePoint : Injective framePoint := by
  intro v w h
  refine Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact Subtype.ext (congrArg (fun z : FrameChart ↦ z.2.1.2) h)
  · exact Subtype.ext (congrArg (fun z : FrameChart ↦ z.2.1.1) h)
  · exact Subtype.ext (congrArg (fun z : FrameChart ↦ z.2.2) h)

theorem radiusBound {J : Type*} [Fintype J] (r : J → ℝ) (hr : ∀ i, r i < 1) :
    ∃ c < (1:ℝ), ∀ i, r i ≤ c := by
  classical
  let T := insert (0:ℝ) (Finset.univ.image r)
  have hT : T.Nonempty := ⟨0,Finset.mem_insert_self ..⟩
  have h (x : ℝ) (hx : x ∈ T) : x < 1 := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · norm_num
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact hr i
  exact ⟨T.max' hT,h _ (T.max'_mem hT),fun i ↦ T.le_max' _ (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩))⟩

theorem approximate_motion (d : Times → DiskDisplacement) (hd : Continuous d)
    (hc : ∀ t, ∃ r < (1:ℝ), ∀ x : E, r < ‖x‖ → d t x = 0)
    {W : Set DiskDisplacement} (hW : W ∈ 𝓝 0) (cv : Convex ℝ W) :
    ∃ g : Base → DiskDisplacement, Continuous g ∧ ContDiff ℝ ∞ (fun z : Base × E ↦ g z.1 z.2) ∧
      (∀ t, d t = 0 → g (timesPoint t) = 0) ∧ (∀ t, g (timesPoint t)-d t ∈ W) ∧
      ∃ r < (1:ℝ), ∀ t x, r < ‖x‖ → g t x = 0 := by
  classical
  obtain ⟨T,w,hs,_,hz,he⟩ := finiteApproximation timesPoint continuous_timesPoint injective_timesPoint
    d hd hW cv (fun _ ↦ univ) (fun _ ↦ isOpen_univ) (fun _ ↦ trivial)
  let g (t : Base) := ∑ i : T, w i t • d i
  have hg (t : Base) (x : E) : g t x = ∑ i : T, w i t • d i x := by simp [g]
  refine ⟨g,continuous_finsetSum _ (fun i _ ↦ (hs i).continuous.smul continuous_const),?_,hz,he,?_⟩
  · simp_rw [hg]
    exact ContDiff.sum fun i _ ↦ ((hs i).comp contDiff_fst).smul ((d i).contDiff.comp contDiff_snd)
  · choose r hr h using fun i : T ↦ hc i
    obtain ⟨b,hb,hb'⟩ := radiusBound r hr
    refine ⟨b,hb,fun t x hx ↦ ?_⟩
    rw [hg]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [h i x ((hb' i).trans_lt hx),smul_zero]

theorem approximate_residual (f : FrameTimes → MatrixSpace) (hf : Continuous f)
    (hb : ∀ z, ‖(z.2.2.2 : E)‖ = 1 → f z = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : FrameChart → MatrixSpace, ContDiff ℝ ∞ g ∧
      (∀ z, f z = 0 → g (framePoint z) = 0) ∧ (∀ z, ‖g (framePoint z)-f z‖ < ε) ∧
      ∃ r < (1:ℝ), ∀ a b x, r < ‖x‖ → g (a,b,x) = 0 := by
  classical
  let r (z : FrameTimes) : ℝ := if f z = 0 then 0 else (1 + ‖(z.2.2.2 : E)‖)/2
  have hl (z : FrameTimes) (h : f z ≠ 0) : ‖(z.2.2.2 : E)‖ < 1 := by
    have hu : ‖(z.2.2.2 : E)‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using
        (show (z.2.2.2:E) ∈ Metric.closedBall 0 1 from z.2.2.2.property)
    exact lt_of_le_of_ne hu (mt (hb z) h)
  have hR (z : FrameTimes) : r z < 1 := by
    dsimp only [r]
    split_ifs with h
    · norm_num
    · linarith [hl z h]
  let U (z : FrameTimes) : Set FrameChart := {y | f z = 0 ∨ ‖y.2.2‖ < r z}
  have ho (z : FrameTimes) : IsOpen (U z) := by
    by_cases h : f z = 0
    · simp [U,h]
    · simpa [U,h] using isOpen_lt (continuous_snd.comp continuous_snd).norm (continuous_const (y := r z))
  have hm (z : FrameTimes) : framePoint z ∈ U z := by
    by_cases h : f z = 0
    · exact Or.inl h
    · right
      change ‖(z.2.2.2:E)‖ < r z
      simp only [r,h,ite_false]
      linarith [hl z h]
  obtain ⟨T,w,hs,hw,hz,hclose⟩ := finiteApproximation framePoint continuous_framePoint injective_framePoint
    f hf (Metric.ball_mem_nhds 0 hε) (convex_ball _ _) U ho hm
  let g (y : FrameChart) := ∑ i : T, w i y • f i
  refine ⟨g,ContDiff.sum fun i _ ↦ (hs i).smul contDiff_const,hz,?_,?_⟩
  · simpa only [Metric.mem_ball,dist_zero_right] using hclose
  · obtain ⟨c,hr,hc⟩ := radiusBound (fun i : T ↦ r i) (fun i ↦ hR i)
    refine ⟨c,hr,fun a b x hx ↦ Finset.sum_eq_zero fun i _ ↦ ?_⟩
    by_cases he : w i (a,b,x) = 0
    · rw [he,zero_smul ℝ (f i)]
    · rcases hw i _ he with h | h
      · rw [h,smul_zero (A := MatrixSpace) (w i (a,b,x))]
      · exact False.elim ((not_lt_of_ge ((hc i).trans hx.le)) h)

/-- Subtract the two approximation errors by affine interpolation in time. -/
def correct {V : Type*} [AddCommGroup V] [Module ℝ V] (a : ℝ) (g p g₀ q g₁ : V) : V :=
  g + (1-a) • (p-g₀) + a • (q-g₁)

theorem correct_zero {V : Type*} [AddCommGroup V] [Module ℝ V] (p g₀ q g₁ : V) :
    correct 0 g₀ p g₀ q g₁ = p := by simp [correct]

theorem correct_one {V : Type*} [AddCommGroup V] [Module ℝ V] (g₁ p g₀ q : V) :
    correct 1 g₁ p g₀ q g₁ = q := by simp [correct]

theorem correct_error {V : Type*} [AddCommGroup V] [Module ℝ V] {W O : Set V} (cv : Convex ℝ W)
    (h : ∀ x ∈ W, ∀ y ∈ W, x-y ∈ O) (a : I) (g f p g₀ q g₁ : V)
    (hg : g-f ∈ W) (hp : g₀-p ∈ W) (hq : g₁-q ∈ W) :
    correct a g p g₀ q g₁ - f ∈ O := by
  have hc := convex_iff_add_mem.mp cv hp hq (sub_nonneg.mpr a.property.2) a.property.1 (sub_add_cancel 1 (a:ℝ))
  convert h _ hg _ hc using 1
  unfold correct
  module

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.RelativeApproximation
