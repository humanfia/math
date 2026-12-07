-- Adapted from this LOT tree, o011/x0328 at 6b9377e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Caps/Diameter.lean.
-- Adapted from o108/x0322, Diameter.lean at ec54978.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.Caps.BoundaryArcs

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands.Caps

open Set Function Filter Topology Metric LeanEval.KnotTheory
open Submission.Lib.RibbonSurface
open scoped unitInterval ContDiff

noncomputable section

/-- A round disk and its two semicircles, using a given injective clock along its diameter. -/
structure Diameter (v : C(I,ℝ)) where
  chart : Plane ≃ₜ Plane
  smooth : ContDiff ℝ ∞ chart
  regular : ∀ p, Injective (fderiv ℝ chart p)
  leftSide : C(I,Plane)
  rightSide : C(I,Plane)
  ordinates : ∀ t, (leftSide t).2 = v t ∧ (rightSide t).2 = v t
  atZero : leftSide 0 = (0,v 0) ∧ rightSide 0 = (0,v 0)
  atOne : leftSide 1 = (0,v 1) ∧ rightSide 1 = (0,v 1)
  signs : ∀ t, t ≠ 0 → t ≠ 1 → (leftSide t).1 < 0 ∧ 0 < (rightSide t).1
  circle : range leftSide ∪ range rightSide = chart '' circle1
  diameter : ∀ t, (0,v t) ∈ chart '' disk2
  small : ∀ {R : ℝ}, |v 0| < R → |v 1| < R → chart '' disk2 ⊆ ball 0 (2*R)

theorem make_diameter (v : C(I,ℝ)) (iv : Injective v) : Nonempty (Diameter v) := by
  let m := (v 0 + v 1)/2
  let b := (v 1 - v 0)/2
  have nz : b ≠ 0 := by
    intro h
    exact zero_ne_one (iv (by dsimp [b] at h; linarith))
  let C : Plane ≃ₜ Plane := {
    toFun := fun p => (|b| * p.1, m+b*p.2)
    invFun := fun p => (p.1 / |b|, (p.2-m)/b)
    left_inv := by rintro ⟨x,y⟩; dsimp; congr 1 <;> field_simp; ring
    right_inv := by rintro ⟨x,y⟩; dsimp; congr 1 <;> field_simp; ring
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  have cs : ContDiff ℝ ∞ C := by change ContDiff ℝ ∞ (fun p : Plane => (|b| * p.1, m+b*p.2)); fun_prop
  have di : Differentiable ℝ C.symm := by
    change Differentiable ℝ (fun p : Plane => (p.1 / |b|, (p.2-m)/b))
    fun_prop
  have reg (p : Plane) : Injective (fderiv ℝ C p) := by
    apply Injective.of_comp (f := fderiv ℝ C.symm (C p))
    change Injective ((fderiv ℝ C.symm (C p)).comp (fderiv ℝ C p))
    rw [← fderiv_comp p (di _) (cs.differentiable (by decide) _),C.symm_comp_self]
    simpa using (injective_id : Injective (id : Plane → Plane))
  let w : C(I,ℝ) := ⟨fun t => (v t-m)/b,by fun_prop⟩
  have ord (t : I) : m + b*w t = v t := by change m+b*((v t-m)/b)=_; field_simp; ring
  have wi : Injective w := fun t u h => iv (by rw [← ord t,← ord u,h])
  have w0 : w 0 = -1 := by change (v 0-m)/b = -1; field_simp; dsimp [m,b]; ring
  have w1 : w 1 = 1 := by change (v 1-m)/b = 1; field_simp; dsimp [m,b]; ring
  have wm : StrictMono w := w.continuous.strictMono_of_inj_boundedOrder
    (by change w 0 ≤ w 1; rw [w0,w1]; norm_num) wi
  have bound (t : I) : -1 ≤ w t ∧ w t ≤ 1 :=
    ⟨w0 ▸ wm.monotone (show (0:I) ≤ t from bot_le), w1 ▸ wm.monotone (show t ≤ (1:I) from le_top)⟩
  have cover {y : ℝ} (h : y ∈ Icc (-1:ℝ) 1) : ∃ t, w t = y := by
    obtain ⟨t,_,ht⟩ := intermediate_value_Icc (show (0:I) ≤ 1 from bot_le) w.continuous.continuousOn
      (show y ∈ Icc (w 0) (w 1) from by rwa [w0,w1])
    exact ⟨t,ht⟩
  let x (t : I) := Real.sqrt (1 - (w t)^2)
  have x2 (t : I) : (x t)^2 = 1 - (w t)^2 :=
    Real.sq_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr (bound t).2) (show 0 ≤ 1+w t by linarith [(bound t).1])])
  have xpos (t : I) (h0 : t ≠ 0) (h1 : t ≠ 1) : 0 < x t := by
    have l : -1 < w t := w0 ▸ wm (bot_lt_iff_ne_bot.mpr h0)
    have r : w t < 1 := w1 ▸ wm (lt_top_iff_ne_top.mpr h1)
    exact Real.sqrt_pos.mpr (by nlinarith [mul_pos (sub_pos.mpr r) (show 0 < 1+w t by linarith)])
  let L : C(I,Plane) := ⟨fun t => C (-x t,w t),C.continuous.comp (by dsimp [x]; fun_prop)⟩
  let U : C(I,Plane) := ⟨fun t => C (x t,w t),C.continuous.comp (by dsimp [x]; fun_prop)⟩
  refine ⟨⟨C,cs,reg,L,U,fun t => ⟨ord t,ord t⟩,?_,?_,?_,?_,?_,?_⟩⟩
  · apply And.intro <;> apply Prod.ext
    · simp [L,C,x,w0]
    · exact ord 0
    · simp [U,C,x,w0]
    · exact ord 0
  · apply And.intro <;> apply Prod.ext
    · simp [L,C,x,w1]
    · exact ord 1
    · simp [U,C,x,w1]
    · exact ord 1
  · intro t h0 h1
    exact ⟨mul_neg_of_pos_of_neg (abs_pos.mpr nz) (neg_lt_zero.mpr (xpos t h0 h1)),
      mul_pos (abs_pos.mpr nz) (xpos t h0 h1)⟩
  · ext p
    constructor
    · rintro (⟨t,rfl⟩ | ⟨t,rfl⟩)
      · exact ⟨(-x t,w t),by change (-x t)^2+(w t)^2=1; nlinarith [x2 t],rfl⟩
      · exact ⟨(x t,w t),by change (x t)^2+(w t)^2=1; linarith [x2 t],rfl⟩
    · rintro ⟨⟨a,y⟩,ha,rfl⟩
      change a^2+y^2=1 at ha
      obtain ⟨t,ht⟩ := cover (y := y) ⟨by nlinarith [sq_nonneg a,sq_nonneg (y+1)],
        by nlinarith [sq_nonneg a,sq_nonneg (y-1)]⟩
      have he := x2 t
      rw [ht] at he
      have hs : x t = a ∨ x t = -a := sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)
      rcases hs with eq | eq
      · exact Or.inr ⟨t,congrArg C (Prod.ext eq ht)⟩
      · exact Or.inl ⟨t,congrArg C (Prod.ext (by dsimp; linarith) ht)⟩
  · intro t
    exact ⟨(0,w t),by change (0:ℝ)^2+(w t)^2≤1; nlinarith [sq_nonneg (x t),x2 t],
      Prod.ext (mul_zero _) (ord t)⟩
  · intro R h0 h1 p hp
    obtain ⟨q,hq,rfl⟩ := hp
    change q.1^2+q.2^2 ≤ 1 at hq
    have boundq (a b : ℝ) (h : a^2+b^2 ≤ 1) : |a| ≤ 1 := abs_le.mpr
      ⟨by nlinarith [sq_nonneg b,sq_nonneg (a+1)],by nlinarith [sq_nonneg b,sq_nonneg (a-1)]⟩
    have bm : |m| < R := abs_lt.mpr (by dsimp [m]; obtain ⟨_,_⟩ := abs_lt.mp h0; obtain ⟨_,_⟩ := abs_lt.mp h1; constructor <;> linarith)
    have bb : |b| < R := abs_lt.mpr (by dsimp [b]; obtain ⟨_,_⟩ := abs_lt.mp h0; obtain ⟨_,_⟩ := abs_lt.mp h1; constructor <;> linarith)
    rw [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff]
    change ‖|b| * q.1‖ < 2*R ∧ ‖m+b*q.2‖ < 2*R
    simp only [Real.norm_eq_abs,abs_mul,abs_abs]
    have l := mul_le_of_le_one_right (abs_nonneg b) (boundq q.1 q.2 hq)
    have r := mul_le_of_le_one_right (abs_nonneg b) (boundq q.2 q.1 (by linarith))
    rw [← abs_mul] at r
    exact ⟨by linarith [abs_nonneg m], by linarith [abs_add_le m (b*q.2)]⟩

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands.Caps
