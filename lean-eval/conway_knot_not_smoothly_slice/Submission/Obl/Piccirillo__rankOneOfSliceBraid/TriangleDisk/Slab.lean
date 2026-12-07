-- Adapted from this LOT tree, o156/c951742, Submission/Obl/Piccirillo__straightenTriangleRelativeToRim/Slab.lean.
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Germs
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Bend

open Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall (Germ germ_of_formulas)

open Set Filter Topology Function
open Submission.Obl.Piccirillo__collarTriangulatedRegion (Plane Coordinates Formulas)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.TriangleDisk
namespace Slab

noncomputable section

abbrev Space := Coordinates

/-- Collapse a vertical interval to its midpoint, interpolating to the identity
at twice its height. The same formula handles a zero-height interval. -/
def pinch (a t : ℝ) : ℝ :=
  max 0 (min t (2*(t-a))) - max 0 (min (-t) (2*(-t-a)))

def offset (a t : ℝ) : ℝ := max 0 (a - |t| / 2)

variable {a t : ℝ}

theorem pinch_middle (_ha : 0 ≤ a) (h : |t| ≤ a) : pinch a t = 0 := by
  unfold pinch; grind [abs_le]

theorem pinch_eq_zero_iff (ha : 0 ≤ a) : pinch a t = 0 ↔ |t| ≤ a := by
  unfold pinch; grind [abs_le]

theorem sign_pinch (ha : 0 ≤ a) :
    (0 < pinch a t ↔ a < t) ∧ (pinch a t < 0 ↔ t < -a) := by
  unfold pinch; grind

theorem top_inverse (ha : 0 ≤ a) (h : a ≤ t) :
    pinch a t + offset a (pinch a t) = t := by
  unfold pinch offset; grind [abs_eq_max_neg]

theorem bottom_inverse (ha : 0 ≤ a) (h : t ≤ -a) :
    pinch a t - offset a (pinch a t) = t := by
  unfold pinch offset; grind [abs_eq_max_neg]

theorem top_lift (ha : 0 ≤ a) (h : 0 ≤ t) :
    a ≤ t + offset a t ∧ pinch a (t + offset a t) = t := by
  unfold pinch offset; grind [abs_eq_max_neg]

theorem bottom_lift (ha : 0 ≤ a) (h : t ≤ 0) :
    t - offset a t ≤ -a ∧ pinch a (t - offset a t) = t := by
  unfold pinch offset; grind [abs_eq_max_neg]

theorem no_offset {t a : ℝ} (h : 2*a ≤ |t|) : offset a t = 0 := by
  unfold offset; grind

theorem pinch_outside (ha : 0 ≤ a) (h : 2*a ≤ |t|) : pinch a t = t := by
  unfold pinch; grind [abs_eq_max_neg]

variable (b : Plane → ℝ)

def collapse (x : Space) : Space := (x.1, pinch (b x.1) x.2)

def upper (x : Space) : Space := (x.1, x.2 + offset (b x.1) x.2)
def lower (x : Space) : Space := (x.1, x.2 - offset (b x.1) x.2)

theorem continuous_collapse (hb : Continuous b) : Continuous (collapse b) := by
  unfold collapse pinch; fun_prop

theorem continuous_upper (hb : Continuous b) : Continuous (upper b) := by
  unfold upper offset; fun_prop

theorem continuous_lower (hb : Continuous b) : Continuous (lower b) := by
  unfold lower offset; fun_prop

theorem formulas_collapse (hb : Formulas b) : Formulas (collapse b) := by
  have u := (@Formulas.id Space _ _).fst
  have z := (@Formulas.id Space _ _).snd
  have a := hb.comp u
  have n : Formulas (fun x : Space => -x.2) := by
    simpa only [zero_sub, id_eq] using (Formulas.const 0).sub z
  have hp := (z.sub a).smul 2
  have hn := (n.sub a).smul 2
  exact u.pair (((Formulas.const 0).max (z.min hp)).sub ((Formulas.const 0).max (n.min hn)))

private theorem formulas_offset (hb : Formulas b) : Formulas (fun x : Space => offset (b x.1) x.2) := by
  have z := (@Formulas.id Space _ _).snd
  have hz : Formulas (fun x : Space => |x.2| / 2) := by
    simpa only [id_eq, div_eq_inv_mul, smul_eq_mul] using z.abs.smul (2:ℝ)⁻¹
  exact (Formulas.const 0).max ((hb.comp Formulas.id.fst).sub hz)

theorem formulas_upper (hb : Formulas b) : Formulas (upper b) :=
  Formulas.id.fst.pair (Formulas.id.snd.add (formulas_offset b hb))

theorem formulas_lower (hb : Formulas b) : Formulas (lower b) :=
  Formulas.id.fst.pair (Formulas.id.snd.sub (formulas_offset b hb))

def active : Set Space := {p | |p.2| < 2*b p.1}

/-- On the part of either chart affected by the vertical motion the map fixes
the dividing plane and respects its two local sides. -/
def Compatible (f : Space ≃ₜ Space) : Prop :=
  ∀ x, x ∈ active b ∨ f x ∈ active b →
    (0 ≤ x.2 ↔ 0 ≤ (f x).2) ∧ (x.2 ≤ 0 ↔ (f x).2 ≤ 0) ∧ (x.2 = 0 → f x = x)

theorem Compatible.inv {f : Space ≃ₜ Space} (h : Compatible b f) : Compatible b f.symm := by
  intro y hy
  obtain ⟨u,v,w⟩ := h (f.symm y) (by simpa using hy.symm)
  rw [f.apply_symm_apply] at u v w
  refine ⟨u.symm,v.symm,fun h0 => ?_⟩
  exact (w (le_antisymm (v.mpr h0.le) (u.mpr h0.ge))).symm

variable (f : Space ≃ₜ Space)

def middle (x : Space) : Space := let y := f (collapse b x); (y.1, y.2 + x.2)

/-- In the middle layer the map retains the fiber parameter. On either side
it is the original map in the coordinates of the collapsed half-space. -/
def liftMap (x : Space) : Space :=
  if x.2 ≤ -(b x.1) then lower b (f (collapse b x))
  else if b x.1 ≤ x.2 then upper b (f (collapse b x)) else middle b f x

theorem continuous_middle (hb : Continuous b) : Continuous (middle b f) := by
  have hy := f.continuous.comp (continuous_collapse b hb)
  exact hy.fst.prodMk (hy.snd.add continuous_snd)

private theorem offset_at_base {x : Space} (hn : ∀ w, 0 ≤ b w) (h : Compatible b f)
    (hx : x.2 = 0) : offset (b (f x).1) (f x).2 = b x.1 := by
  by_cases ho : x ∈ active b ∨ f x ∈ active b
  · rw [(h x ho).2.2 hx, hx]
    simp [offset,hn]
  · have h₁ : |x.2| ≥ 2*b x.1 := le_of_not_gt (fun he => ho (Or.inl he))
    have h₂ : |(f x).2| ≥ 2*b (f x).1 := le_of_not_gt (fun he => ho (Or.inr he))
    rw [no_offset h₂]
    simp only [hx,abs_zero] at h₁
    linarith [hn x.1]

variable {b f}

private theorem top_seam (hn : ∀ w, 0 ≤ b w) (h : Compatible b f) {x : Space}
    (hx : b x.1 = x.2) : upper b (f (collapse b x)) = middle b f x := by
  have h0 : (collapse b x).2 = 0 := pinch_middle (hn _) (by rw [← hx,abs_of_nonneg (hn _)])
  exact Prod.ext rfl (congrArg ((f (collapse b x)).2 + ·) ((offset_at_base b f hn h h0).trans hx))

private theorem bottom_seam (hn : ∀ w, 0 ≤ b w) (h : Compatible b f) {x : Space}
    (hx : x.2 = -b x.1) : lower b (f (collapse b x)) = middle b f x := by
  have h0 : (collapse b x).2 = 0 := pinch_middle (hn _) (by rw [hx,abs_neg,abs_of_nonneg (hn _)])
  refine Prod.ext rfl ?_
  change _ - offset _ _ = _ + x.2
  rw [offset_at_base b f hn h h0, hx, sub_eq_add_neg]; rfl

theorem continuous_lift (hb : Continuous b) (hn : ∀ w, 0 ≤ b w) (h : Compatible b f) :
    Continuous (liftMap b f) := by
  have hy := f.continuous.comp (continuous_collapse b hb)
  have hi := ((continuous_upper b hb).comp hy).if_le (continuous_middle b f hb)
    (hb.comp continuous_fst) continuous_snd (fun x hx => top_seam hn h hx)
  apply ((continuous_lower b hb).comp hy).if_le hi continuous_snd (hb.comp continuous_fst).neg
  intro x hx
  change x.2 = -b x.1 at hx
  change lower b (f (collapse b x)) = _
  rw [bottom_seam hn h hx]
  split_ifs with htop
  · change b x.1 ≤ x.2 at htop
    exact (top_seam hn h (by linarith [hn x.1])).symm
  · rfl

private theorem collapse_upper_of_side (hn : ∀ w, 0 ≤ b w) {y : Space}
    (hy : y ∈ active b → 0 ≤ y.2) : collapse b (upper b y) = y := by
  refine Prod.ext rfl ?_
  change pinch (b y.1) (y.2 + offset (b y.1) y.2) = y.2
  by_cases ha : y ∈ active b
  · exact (top_lift (hn _) (hy ha)).2
  · have hl : 2 * b y.1 ≤ |y.2| := le_of_not_gt ha
    rw [no_offset hl, add_zero, pinch_outside (hn _) hl]

private theorem collapse_lower_of_side (hn : ∀ w, 0 ≤ b w) {y : Space}
    (hy : y ∈ active b → y.2 ≤ 0) : collapse b (lower b y) = y := by
  refine Prod.ext rfl ?_
  change pinch (b y.1) (y.2 - offset (b y.1) y.2) = y.2
  by_cases ha : y ∈ active b
  · exact (bottom_lift (hn _) (hy ha)).2
  · have hl : 2 * b y.1 ≤ |y.2| := le_of_not_gt ha
    rw [no_offset hl, sub_zero, pinch_outside (hn _) hl]

private theorem middle_fixed (h : Compatible b f) {x : Space}
    (hb : 0 < b x.1) (hz : |x.2| ≤ b x.1) : middle b f x = x := by
  have hc : collapse b x = (x.1,0) := Prod.ext rfl (pinch_middle hb.le hz)
  have ha : (x.1, (0:ℝ)) ∈ active b := by change |(0:ℝ)| < 2*b x.1; simpa using hb
  dsimp only [middle]
  rw [hc, (h _ (Or.inl ha)).2.2 rfl]
  exact Prod.ext rfl (zero_add _)

theorem collapse_lift (hn : ∀ w, 0 ≤ b w) (h : Compatible b f) (x : Space) :
    collapse b (liftMap b f x) = f (collapse b x) := by
  unfold liftMap
  split_ifs with hbottom htop
  · apply collapse_lower_of_side hn
    intro hy
    apply (h _ (Or.inr hy)).2.1.mp
    exact le_of_not_gt fun ht => (not_lt_of_ge (hn x.1)) (by linarith [((sign_pinch (hn _)).1.mp ht)])
  · apply collapse_upper_of_side hn
    intro hy
    apply (h _ (Or.inr hy)).1.mp
    exact le_of_not_gt fun ht => (not_lt_of_ge (hn x.1)) (by linarith [((sign_pinch (hn _)).2.mp ht)])
  · have hb : 0 < b x.1 := by linarith
    have hz : |x.2| ≤ b x.1 := abs_le.mpr ⟨by linarith,by linarith⟩
    have h0 : (collapse b x).2 = 0 := pinch_middle hb.le hz
    have ha : collapse b x ∈ active b := by change |(collapse b x).2| < 2*b x.1; rw [h0,abs_zero]; linarith
    rw [middle_fixed h hb hz, (h _ (Or.inl ha)).2.2 h0]

theorem lift_fixes_slab (hn : ∀ w, 0 ≤ b w) (h : Compatible b f) {x : Space}
    (hb : 0 < b x.1) (hz : |x.2| ≤ b x.1) : liftMap b f x = x := by
  have hm := middle_fixed h hb hz
  obtain ⟨hlo,hhi⟩ := abs_le.mp hz
  unfold liftMap
  split_ifs with h₁ h₂
  · exact (bottom_seam hn h (le_antisymm h₁ hlo)).trans hm
  · exact (top_seam hn h (le_antisymm h₂ hhi)).trans hm
  · exact hm

private theorem collapse_fiber {x y : Space} (hn : ∀ w, 0 ≤ b w)
    (e : collapse b y = collapse b x) :
    y = x ∨ (0 < b x.1 ∧ |x.2| ≤ b x.1) := by
  obtain ⟨w,t⟩ := x
  obtain ⟨w',t'⟩ := y
  obtain rfl : w' = w := congrArg Prod.fst e
  have ht : pinch (b w') t' = pinch (b w') t := congrArg Prod.snd e
  by_cases h0 : pinch (b w') t = 0
  · have e₁ := (pinch_eq_zero_iff (hn _)).mp h0
    have e₂ := (pinch_eq_zero_iff (hn _)).mp (ht.trans h0)
    by_cases hpos : 0 < b w'
    · exact Or.inr ⟨hpos,e₁⟩
    · left; congr 1; grind [abs_le]
  · left
    refine Prod.ext rfl ?_
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · have h' := ((sign_pinch (hn _)).2.mp (ht ▸ hneg : pinch (b w') t' < 0)).le
      rw [← bottom_inverse (hn _) h',ht,bottom_inverse (hn _) ((sign_pinch (hn _)).2.mp hneg).le]
    · have h' := ((sign_pinch (hn _)).1.mp (ht ▸ hpos : 0 < pinch (b w') t')).le
      rw [← top_inverse (hn _) h',ht,top_inverse (hn _) ((sign_pinch (hn _)).1.mp hpos).le]

theorem inverse_lift (hn : ∀ w, 0 ≤ b w) (h : Compatible b f) :
    LeftInverse (liftMap b f.symm) (liftMap b f) := by
  intro x
  have e : collapse b (liftMap b f.symm (liftMap b f x)) = collapse b x := by
    rw [collapse_lift hn (h.inv b),collapse_lift hn h,f.symm_apply_apply]
  rcases collapse_fiber hn e with eq | ⟨hp,hz⟩
  · exact eq
  · rw [lift_fixes_slab hn h hp hz, lift_fixes_slab hn (h.inv b) hp hz]

/-- Insert a fixed slab over the part of the plane of positive height. -/
def lift (hb : Continuous b) (hn : ∀ w, 0 ≤ b w) (h : Compatible b f) : Space ≃ₜ Space where
  toFun := liftMap b f
  invFun := liftMap b f.symm
  left_inv := inverse_lift hn h
  right_inv := inverse_lift hn (h.inv b)
  continuous_toFun := continuous_lift hb hn h
  continuous_invFun := continuous_lift hb hn (h.inv b)

theorem lift_off_support (hn : ∀ w, 0 ≤ b w) {x : Space}
    (hout : x ∉ active b) (hout' : f x ∉ active b) : liftMap b f x = f x := by
  have hx : 2*b x.1 ≤ |x.2| := le_of_not_gt hout
  have hc : collapse b x = x := Prod.ext rfl (pinch_outside (hn _) hx)
  have hof := no_offset (le_of_not_gt hout')
  unfold liftMap lower upper middle
  rw [hc]
  split_ifs with h₁ h₂
  · exact Prod.ext rfl (by dsimp; rw [hof, sub_zero])
  · exact Prod.ext rfl (by dsimp; rw [hof, add_zero])
  · exfalso; grind [abs_eq_max_neg]

theorem germ_lift {x : Space} (hb : Continuous b) (hn : ∀ w, 0 ≤ b w) (hp : Formulas b)
    (h : Compatible b f) (hz : x.2 = 0) (hf : Germ f x ∨ 0 < b x.1) : Germ (liftMap b f) x := by
  by_cases hpos : 0 < b x.1
  · apply (germ_of_formulas Formulas.id x).congr
    have he : |x.2| < b x.1 := by simpa [hz] using hpos
    filter_upwards [(isOpen_lt continuous_snd.abs (hb.comp continuous_fst)).mem_nhds he] with y hy
    exact (lift_fixes_slab hn h ((abs_nonneg _).trans_lt hy) hy.le).symm
  · have he : collapse b x = x := Prod.ext rfl (by
      change pinch (b x.1) x.2 = x.2
      rw [hz]; exact pinch_middle (hn _) (by simpa using hn x.1))
    have hy := (show Germ f (collapse b x) from he.symm ▸ hf.resolve_right hpos).comp
      (germ_of_formulas (formulas_collapse b hp) x) (continuous_collapse b hb).continuousAt
    have hu := (germ_of_formulas (formulas_upper b hp) _).comp hy
      (f.continuous.comp (continuous_collapse b hb)).continuousAt
    have hl := (germ_of_formulas (formulas_lower b hp) _).comp hy
      (f.continuous.comp (continuous_collapse b hb)).continuousAt
    let k (y : Space) := if b y.1 ≤ y.2 then upper b (f (collapse b y)) else y
    have hk : Germ k x := hu.select (germ_of_formulas Formulas.id _) (.of_forall fun y => by
      dsimp only [k, Function.comp_apply, id_eq]; split <;> simp_all only [true_or,or_true])
    exact hl.select hk (.of_forall fun y => by
      unfold liftMap
      split_ifs with h₁ h₂
      · exact Or.inl rfl
      · exact Or.inr (by simp [k,h₂])
      · have hby : 0 < b y.1 := by linarith
        have hz' : |y.2| ≤ b y.1 := abs_le.mpr ⟨by linarith,by linarith⟩
        exact Or.inr (by simpa [k,h₂] using middle_fixed h hby hz'))

end
end Slab
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.TriangleDisk
