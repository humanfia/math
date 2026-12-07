-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/TwoSheetPrism.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/TwoSheetPrism.lean.
-- Adapted from LOT o011, branch x0254, d94b553, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/TwoSheetPrism.lean.
import Submission.Lib.PolygonProductTube.Cell
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Formulas

/-! A PL product chart respecting both crossing sheets along a double edge. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Set Function
open Lib.PolygonProductTube (bend bend_rescale bend_sub_le abs_bend_le abs_sub_bend_le
  bend_zero_time bend_zero_width bend_one_time)
open Piccirillo__collarTriangulatedRegion (Formulas)

noncomputable section

/-- The two transverse sizes and the two longitudinal shears of the
terminal plane, in the frame of the initial plane. -/
structure EdgeFrame where
  a : ℝ
  b : ℝ
  l : ℝ
  m : ℝ
  posA : 0 < a
  posB : 0 < b

namespace EdgeFrame

variable (F : EdgeFrame)

/-- The longitudinal coordinate is last. Both coordinate half-planes are
preserved as sets even when both terminal frame vectors change. -/
def prism (ε : ℝ) (p : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  let u := bend ε p.2 p.1.1
  let v := bend ε p.2 p.1.2
  ((p.1.1 + (F.a-1)*u, p.1.2 + (F.b-1)*v), p.2 + F.l*u + F.m*v)

theorem prism_start (ε u v : ℝ) : F.prism ε ((u,v),0) = ((u,v),0) := by
  simp [prism,bend_zero_time]

theorem prism_end {ε u v : ℝ} (hu : |u| ≤ ε) (hv : |v| ≤ ε) :
    F.prism ε ((u,v),1) = ((F.a*u,F.b*v),1+F.l*u+F.m*v) := by
  simp only [prism,bend_one_time hu,bend_one_time hv]
  congr 2 <;> ring

theorem prism_core (ε t : ℝ) (pos : 0 ≤ ε*t) : F.prism ε ((0,0),t) = ((0,0),t) := by
  simp [prism,bend_zero_width ε t pos]

theorem continuous_prism : Continuous (fun p : ℝ × ((ℝ × ℝ) × ℝ) => F.prism p.1 p.2) := by
  dsimp [prism,bend]
  fun_prop

theorem prism_formulas (ε : ℝ) : Formulas (F.prism ε) := by
  let u : (ℝ × ℝ) × ℝ → ℝ := fun p => p.1.1
  let v : (ℝ × ℝ) × ℝ → ℝ := fun p => p.1.2
  let t : (ℝ × ℝ) × ℝ → ℝ := Prod.snd
  have fu : Formulas u := Formulas.id.fst.fst
  have fv : Formulas v := Formulas.id.fst.snd
  have ft : Formulas t := Formulas.id.snd
  have et := ft.smul ε
  have net := (Formulas.const 0).sub et
  have formB {w : (ℝ × ℝ) × ℝ → ℝ} (fw : Formulas w) : Formulas (fun p => bend ε (t p) (w p)) := by
    simpa only [bend,smul_eq_mul,zero_sub] using net.max (et.min fw)
  have bu := formB fu
  have bv := formB fv
  exact ((fu.add (bu.smul (F.a-1))).pair (fv.add (bv.smul (F.b-1)))).pair
    ((ft.add (bu.smul F.l)).add (bv.smul F.m))

/-- Equal measured transverse coordinates bound the change of the saturated
displacement purely by the change in longitudinal parameter. -/
private theorem bend_control {ε k t s u z : ℝ} (hε : 0 ≤ ε) (hk : 0 < k)
    (ht : 0 ≤ t) (hs : 0 ≤ s)
    (eq : u+(k-1)*bend ε t u = z+(k-1)*bend ε s z) :
    |bend ε t u - bend ε s z| ≤ ε*|t-s| := by
  let y := (u+(k-1)*bend ε t u)/k
  have e₁ : bend ε t y = bend ε t u := bend_rescale (mul_nonneg hε ht) hk u
  have e₂ : bend ε s y = bend ε s z := by
    dsimp [y]
    rw [eq]
    exact bend_rescale (mul_nonneg hε hs) hk z
  rw [← e₁,← e₂]
  exact bend_sub_le hε t s y

private theorem shear_bound (l m u v B : ℝ) (hu : |u| ≤ B) (hv : |v| ≤ B) :
    |l*u+m*v| ≤ (|l|+|m|)*B := by
  calc
    _ ≤ |l*u|+|m*v| := abs_add_le ..
    _ = |l| * |u| + |m| * |v| := by rw [abs_mul,abs_mul]
    _ ≤ |l| * B + |m| * B := add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hv (abs_nonneg _))
    _ = _ := by ring

/-- Equality in the two transverse coordinates controls both shears, so the
third coordinate recovers time. -/
theorem prism_injective {ε : ℝ} (hε : 0 ≤ ε) (small : (|F.l|+|F.m|)*ε < 1) :
    InjOn (F.prism ε) {p | 0 ≤ p.2} := by
  rintro ⟨⟨u,v⟩,t⟩ ht ⟨⟨z,w⟩,s⟩ hs eq
  obtain ⟨xy,time⟩ := Prod.mk.inj eq
  obtain ⟨ex,ey⟩ := Prod.mk.inj xy
  have bu := bend_control hε F.posA ht hs ex
  have bv := bend_control hε F.posB ht hs ey
  have zt : t-s = -(F.l*(bend ε t u-bend ε s z)+F.m*(bend ε t v-bend ε s w)) := by
    change t+F.l*bend ε t u+F.m*bend ε t v = s+F.l*bend ε s z+F.m*bend ε s w at time
    linarith
  have est := shear_bound F.l F.m _ _ _ bu bv
  have limit : |t-s| ≤ ((|F.l|+|F.m|)*ε)*|t-s| := by
    calc
      |t-s| = |F.l*(bend ε t u-bend ε s z)+F.m*(bend ε t v-bend ε s w)| := by
        conv_lhs => rw [zt,abs_neg]
      _ ≤ _ := by simpa only [mul_assoc] using est
  have same : t = s := by
    by_contra ne
    have pos := abs_pos.mpr (sub_ne_zero.mpr ne)
    exact (not_lt_of_ge limit) (by nlinarith [mul_lt_mul_of_pos_right small pos])
  subst s
  have eb : bend ε t u = bend ε t z := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by simpa using bu) (abs_nonneg _)))
  have ec : bend ε t v = bend ε t w := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by simpa using bv) (abs_nonneg _)))
  exact Prod.ext (Prod.ext (add_right_cancel (eb ▸ ex)) (add_right_cancel (ec ▸ ey))) rfl

private theorem transverse_zero {k ε t u : ℝ} (hk : 0 < k) (ht : 0 ≤ ε*t) :
    u+(k-1)*bend ε t u = 0 ↔ u = 0 := by
  constructor
  · intro eq
    have h := bend_rescale ht hk u
    rw [eq,zero_div,bend_zero_width ε t ht] at h
    simpa only [← h,mul_zero,add_zero] using eq
  · rintro rfl
    simp [bend_zero_width ε t ht]

private theorem transverse_nonneg {k ε t u : ℝ} (hk : 0 < k) (ht : 0 ≤ ε*t) :
    0 ≤ u+(k-1)*bend ε t u ↔ 0 ≤ u := by
  constructor
  · intro h
    by_contra neg
    have hu := lt_of_not_ge neg
    have hb : bend ε t u ≤ 0 := max_le (neg_nonpos.mpr ht) ((min_le_right ..).trans hu.le)
    have ub : u ≤ bend ε t u := by
      unfold bend
      rw [min_eq_right (hu.le.trans ht)]
      exact le_max_right ..
    have eq : u+(k-1)*bend ε t u = 0 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos hk.le hb]
    exact hu.ne ((transverse_zero hk ht).mp eq)
  · intro h
    have hb : 0 ≤ bend ε t u := (le_min ht h).trans (le_max_right ..)
    have bu : bend ε t u ≤ u := max_le ((neg_nonpos.mpr ht).trans h) (min_le_right ..)
    nlinarith [mul_nonneg hk.le hb]

theorem prism_axes {ε t : ℝ} (ht : 0 ≤ ε*t) (u v : ℝ) :
    ((F.prism ε ((u,v),t)).1.1 = 0 ↔ u = 0) ∧ ((F.prism ε ((u,v),t)).1.2 = 0 ↔ v = 0) ∧
    (0 ≤ (F.prism ε ((u,v),t)).1.1 ↔ 0 ≤ u) ∧ (0 ≤ (F.prism ε ((u,v),t)).1.2 ↔ 0 ≤ v) :=
  ⟨transverse_zero F.posA ht,transverse_zero F.posB ht,transverse_nonneg F.posA ht,transverse_nonneg F.posB ht⟩

/-- Normalize the terminal slice to have value one. The other boundary
functional is the third coordinate in the initial frame. -/
def terminalLevel (p : (ℝ × ℝ) × ℝ) : ℝ := p.2 - (F.l/F.a)*p.1.1 - (F.m/F.b)*p.1.2

theorem prism_after_start {ε t : ℝ} (hε : 0 ≤ ε) (pos : 0 < t)
    (small : (|F.l|+|F.m|)*ε < 1) (u v : ℝ) : 0 < (F.prism ε ((u,v),t)).2 := by
  have ht := mul_nonneg hε pos.le
  have bound := shear_bound F.l F.m _ _ _ (abs_bend_le ht u) (abs_bend_le ht v)
  change 0 < t+F.l*bend ε t u+F.m*bend ε t v
  have lo := (abs_le.mp bound).1
  nlinarith [mul_lt_mul_of_pos_right small pos]

theorem prism_before_end {ε t u v : ℝ} (hε : 0 ≤ ε) (ht : t ∈ Ico 0 1)
    (hu : |u| ≤ ε) (hv : |v| ≤ ε) (small : (|F.l/F.a|+|F.m/F.b|)*ε < 1) :
    F.terminalLevel (F.prism ε ((u,v),t)) < 1 := by
  have h₁ := abs_sub_bend_le hε ⟨ht.1,ht.2.le⟩ hu
  have h₂ := abs_sub_bend_le hε ⟨ht.1,ht.2.le⟩ hv
  have bound := shear_bound (F.l/F.a) (F.m/F.b) _ _ _ h₁ h₂
  have eq : F.terminalLevel (F.prism ε ((u,v),t)) =
      t-((F.l/F.a)*(u-bend ε t u)+(F.m/F.b)*(v-bend ε t v)) := by
    dsimp [prism,terminalLevel]
    field_simp [F.posA.ne',F.posB.ne']
    ring
  rw [eq]
  have lo := (abs_le.mp bound).1
  nlinarith [mul_lt_mul_of_pos_right small (sub_pos.mpr ht.2)]

end EdgeFrame
end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
