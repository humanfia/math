import Mathlib
import ChallengeDeps
import Submission.Seed.Quadrisecant.ChordArc
import Submission.Seed.Quadrisecant.C1Family

open LeanEval.KnotTheory.Quadrisecant
open Submission.Seed.Quadrisecant

namespace Submission.Obl.qsec_upper_polygon_isotopy

/-- An ordered increment estimate on an interval. -/
def IncrementBound (f : ℝ → Space) (C l u : ℝ) : Prop :=
  ∀ x ∈ Set.Icc l u, ∀ y ∈ Set.Icc l u, x ≤ y → ‖f y - f x‖ ≤ C * (y - x)

lemma IncrementBound.mono {f : ℝ → Space} {C l u l' u' : ℝ}
    (h : IncrementBound f C l u) (hl : l ≤ l') (hu : u' ≤ u) :
    IncrementBound f C l' u' := by
  intro x hx y hy hxy
  exact h x ⟨hl.trans hx.1, hx.2.trans hu⟩ y ⟨hl.trans hy.1, hy.2.trans hu⟩ hxy

lemma IncrementBound.glue {f : ℝ → Space} {C l m u : ℝ}
    (hlm : l ≤ m) (hmu : m ≤ u)
    (h₁ : IncrementBound f C l m) (h₂ : IncrementBound f C m u) :
    IncrementBound f C l u := by
  intro x hx y hy hxy
  by_cases hym : y ≤ m
  · exact h₁ x ⟨hx.1, hxy.trans hym⟩ y ⟨hy.1, hym⟩ hxy
  by_cases hmx : m ≤ x
  · exact h₂ x ⟨hmx, hx.2⟩ y ⟨hmx.trans hxy, hy.2⟩ hxy
  have hxm : x ≤ m := le_of_not_ge hmx
  have hmy : m ≤ y := le_of_not_ge hym
  calc
    ‖f y - f x‖ ≤ ‖f y - f m‖ + ‖f m - f x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C * (y - m) + C * (m - x) := add_le_add
      (h₂ m ⟨le_rfl, hmu⟩ y ⟨hmy, hy.2⟩ hmy)
      (h₁ x ⟨hx.1, hxm⟩ m ⟨hlm, le_rfl⟩ hxm)
    _ = C * (y - x) := by ring

lemma periodic_increment_bound {f : ℝ → Space} {T C : ℝ}
    (hT : 0 < T) (hC : 0 ≤ C) (hp : Function.Periodic f T)
    (hb : IncrementBound f C 0 T) :
    ∀ x y : ℝ, ‖f y - f x‖ ≤ C * |y - x| := by
  have ordered : ∀ x y : ℝ, x ≤ y → ‖f y - f x‖ ≤ C * (y - x) := by
    intro x y hxy
    let nx : ℤ := ⌊x / T⌋
    let ny : ℤ := ⌊y / T⌋
    let qx : ℝ := x - (nx : ℝ) * T
    let qy : ℝ := y - (ny : ℝ) * T
    have hx : qx ∈ Set.Icc 0 T :=
      ⟨Int.sub_floor_div_mul_nonneg x hT, (Int.sub_floor_div_mul_lt x hT).le⟩
    have hy : qy ∈ Set.Icc 0 T :=
      ⟨Int.sub_floor_div_mul_nonneg y hT, (Int.sub_floor_div_mul_lt y hT).le⟩
    have hfx : f qx = f x := (hp.int_mul nx).sub_eq x
    have hfy : f qy = f y := (hp.int_mul ny).sub_eq y
    have hn : nx ≤ ny := Int.floor_mono (div_le_div_of_nonneg_right hxy hT.le)
    rw [← hfx, ← hfy]
    by_cases he : nx = ny
    · have heq : qy - qx = y - x := by dsimp [qx, qy]; rw [he]; ring
      have hq : qx ≤ qy := by linarith
      exact (hb qx hx qy hy hq).trans_eq (congrArg (C * ·) heq)
    · have hn' : nx + 1 ≤ ny := by omega
      have hnR : (nx : ℝ) + 1 ≤ (ny : ℝ) := by exact_mod_cast hn'
      have hT0 : f T = f 0 := by simpa using hp 0
      calc
        ‖f qy - f qx‖ ≤ ‖f qy - f 0‖ + ‖f 0 - f qx‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ C * (qy - 0) + C * (T - qx) := by
          rw [← hT0] at ⊢
          exact add_le_add (by simpa only [hT0] using hb 0 ⟨le_rfl, hT.le⟩ qy hy hy.1)
            (hb qx hx T ⟨hT.le, le_rfl⟩ hx.2)
        _ = C * (T - qx + qy) := by ring
        _ ≤ C * (y - x) := by
          apply mul_le_mul_of_nonneg_left _ hC
          dsimp [qx, qy]
          nlinarith
  intro x y
  rcases le_total x y with hxy | hyx
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hxy)] using ordered x y hxy
  · simpa only [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hyx), neg_sub] using ordered y x hyx

lemma continuous_of_increment_bound {f : ℝ → Space} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x y : ℝ, ‖f y - f x‖ ≤ C * |y - x|) : Continuous f := by
  apply (LipschitzWith.of_dist_le_mul (f := f) (K := ⟨C, hC⟩) ?_).continuous
  intro x y
  change ‖f x - f y‖ ≤ C * |x - y|
  exact h y x

lemma norm_secant_sub_deriv {r : ℝ → Space} (hr : Differentiable ℝ r)
    {M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ x y : ℝ, ‖deriv r y - deriv r x‖ ≤ M * |y - x|)
    {l u t : ℝ} (hlu : l < u) (ht : t ∈ Set.Icc l u) :
    ‖(u - l)⁻¹ • (r u - r l) - deriv r t‖ ≤ M * (u - l) := by
  have hbound : ‖(r u - u • deriv r t) - (r l - l • deriv r t)‖ ≤
      (M * (u - l)) * |u - l| := by
    apply (convex_Icc l u).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x : ℝ => r x - x • deriv r t)
      (f' := fun x => deriv r x - deriv r t)
      (fun x _ => by
        convert ((hr x).hasDerivAt.sub
          ((hasDerivAt_id x).smul_const (deriv r t))).hasDerivWithinAt using 1 <;> first | rfl | simp)
      (fun x hx => (hd t x).trans ?_) ⟨le_rfl, hlu.le⟩ ⟨hlu.le, le_rfl⟩
    apply mul_le_mul_of_nonneg_left _ hM
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, ht.1, ht.2]
  have heq : (u - l)⁻¹ • ((r u - u • deriv r t) - (r l - l • deriv r t)) =
      (u - l)⁻¹ • (r u - r l) - deriv r t := by
    have hne : u - l ≠ 0 := sub_ne_zero.mpr hlu.ne'
    rw [show (r u - u • deriv r t) - (r l - l • deriv r t) =
      r u - r l - (u - l) • deriv r t by rw [sub_smul]; abel,
      smul_sub, smul_smul, inv_mul_cancel₀ hne, one_smul]
  rw [← heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hlu.le))]
  calc
    (u - l)⁻¹ * ‖(r u - u • deriv r t) - (r l - l • deriv r t)‖ ≤
        (u - l)⁻¹ * ((M * (u - l)) * |u - l|) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = M * (u - l) := by rw [abs_of_pos (sub_pos.mpr hlu)]; field_simp

lemma exists_deriv_lipschitz {r : ℝ → Space} (hr : IsSmoothKnot r) :
    ∃ M : ℝ, 0 < M ∧ ∀ x y : ℝ, ‖deriv r y - deriv r x‖ ≤ M * |y - x| := by
  have hc : Continuous (deriv (deriv r)) :=
    (Knot.contDiff_deriv hr ⊤).continuous_deriv (by simp)
  have hp : Function.Periodic (deriv (deriv r)) period :=
    deriv_periodic_of_periodic (Knot.deriv_periodic hr)
  obtain ⟨M, hM, hb⟩ := (hp.isBounded_of_continuous period_pos.ne' hc).exists_pos_norm_le
  refine ⟨M, hM, fun x y => ?_⟩
  have hd : Differentiable ℝ (deriv r) := (Knot.contDiff_deriv hr 1).differentiable_one
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => hd z) (fun z _ => hb _ ⟨z, rfl⟩) (Set.mem_univ x) (Set.mem_univ y)

noncomputable def chord (r : ℝ → Space) (l u t : ℝ) : Space :=
  r l + ((t - l) / (u - l)) • (r u - r l)

lemma chord_left (r : ℝ → Space) (l u : ℝ) : chord r l u l = r l := by
  simp [chord]

lemma chord_right (r : ℝ → Space) {l u : ℝ} (h : l ≠ u) : chord r l u u = r u := by
  simp [chord, sub_ne_zero.mpr h.symm]

lemma chord_hasDerivAt (r : ℝ → Space) (l u t : ℝ) :
    HasDerivAt (chord r l u) ((u - l)⁻¹ • (r u - r l)) t := by
  unfold chord
  simpa only [one_div, id_eq] using
    ((((hasDerivAt_id t).sub_const l).div_const (u - l)).smul_const (r u - r l)).const_add (r l)

lemma chord_error_bound {r : ℝ → Space} (hr : Differentiable ℝ r)
    {M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ x y : ℝ, ‖deriv r y - deriv r x‖ ≤ M * |y - x|)
    {l u : ℝ} (hlu : l < u) :
    IncrementBound (fun t => chord r l u t - r t) (M * (u - l)) l u := by
  intro x hx y hy hxy
  have hm := (convex_Icc l u).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => ((chord_hasDerivAt r l u t).sub (hr t).hasDerivAt).hasDerivWithinAt)
    (fun t ht => norm_secant_sub_deriv hr hM hd hlu ht) hx hy
  simpa only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] using hm

lemma IncrementBound.weaken {f : ℝ → Space} {C D l u : ℝ}
    (h : IncrementBound f C l u) (hCD : C ≤ D) : IncrementBound f D l u := by
  intro x hx y hy hxy
  exact (h x hx y hy hxy).trans (mul_le_mul_of_nonneg_right hCD (sub_nonneg.mpr hxy))

lemma IncrementBound.congr {f g : ℝ → Space} {C l u : ℝ}
    (h : IncrementBound f C l u) (he : ∀ t ∈ Set.Icc l u, g t = f t) :
    IncrementBound g C l u := by
  intro x hx y hy hxy
  rw [he x hx, he y hy]
  exact h x hx y hy hxy

end Submission.Obl.qsec_upper_polygon_isotopy
