import Submission.Lib.CliffordGaussianLower.Cell
import Submission.Lib.CliffordGaussianLower.Route
import Submission.Lib.CliffordSlice

/-! # Assembly of the rational radial multipliers -/

open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordSlice
open Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordGaussianLower.Road

theorem join {x : Cell} {xs : List Cell} (hs : follows x xs) :
    let b := (xs.getLast?.getD x).b
    x.check ∧ x.a < b ∧ ∃ g : ℝ → ℝ, ContinuousOn g (Icc x.a b) ∧ g x.a = x.mult x.a ∧
      ∀ r ∈ Ico x.a b, ∃ c ∈ x :: xs, c.check ∧ r ∈ Ico c.a c.b ∧ g r = c.mult r ∧
        HasDerivWithinAt g (c.rate r) (Ici r) r := by
  induction xs generalizing x with
  | nil =>
    rw [follows] at hs
    exact ⟨hs,Cell.width hs, x.mult,Cell.mult_cont hs,rfl,
      fun r hr => ⟨x,by simp,hs,hr,rfl,(Cell.mult_deriv hs hr).hasDerivWithinAt⟩⟩
  | cons y ys ih =>
    simp only [follows,Bool.and_eq_true] at hs
    obtain ⟨⟨hx,hxy⟩,hy⟩ := hs
    obtain ⟨hy',hb,g,hg,ha,hd⟩ := ih hy
    simp only [linked,Bool.and_eq_true,decide_eq_true_eq] at hxy
    obtain ⟨⟨h1,h2⟩,h3⟩ := hxy
    have hx' := Cell.width hx
    have he : x.b = y.a := by rw [Cell.b,h1,Cell.a]
    have hj : x.mult x.b = g x.b := by
      rw [Cell.mult_b hx,h2,h3,he,ha,Cell.mult_a hy']
    rw [← he] at hb hg hd
    let G (r : ℝ) := if r < x.b then x.mult r else g r
    have hL (r : ℝ) (hr : r ≤ x.b) : G r = x.mult r := by
      rcases hr.eq_or_lt with e|e
      · subst r
        exact (ite_eq_right (lt_irrefl _)).trans hj.symm
      · exact ite_eq_left e
    have hR (r : ℝ) (hr : x.b ≤ r) : G r = g r := ite_eq_right hr.not_gt
    simp only [List.getLast?_cons,Option.getD_some]
    refine ⟨hx,hx'.trans hb,G,?_,hL _ hx'.le,?_⟩
    · rw [← Icc_union_Icc_eq_Icc hx'.le hb.le]
      exact ((Cell.mult_cont hx).congr (fun _ hr => hL _ hr.2)).union_of_isClosed
        (hg.congr (fun _ hr => hR _ hr.1)) isClosed_Icc isClosed_Icc
    intro r hr
    rcases lt_or_ge r x.b with h|h
    · have hh : r ∈ Ico x.a x.b := ⟨hr.1,h⟩
      refine ⟨x,by simp,hx,hh,hL _ h.le,?_⟩
      apply HasDerivAt.hasDerivWithinAt
      apply (Cell.mult_deriv hx hh).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds h] with s hs
      exact hL _ (le_of_lt hs)
    · obtain ⟨c,hc,hc',hr',he',hd'⟩ := hd r ⟨h,hr.2⟩
      refine ⟨c,List.mem_cons_of_mem _ hc,hc',hr',(hR _ h).trans he',?_⟩
      apply hd'.congr_of_eventuallyEq_of_mem _ (self_mem_Ici)
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hR _ (h.trans hs)

theorem multiplier {xs : List Cell} {i j : ℤ} (hs : supports i j xs)
    {a b : ℝ} (ha : a = (i:ℝ)/55000) (hb : b = (j:ℝ)/55000) (hu : b ≤ 1) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc a b) ∧
      ∀ r ∈ Ioo a b, ∃ c ∈ xs, r ∈ Ico c.a c.b ∧ ∃ d : ℝ,
        HasDerivWithinAt g d (Ici r) r ∧
        2*r*(1-r)*d + (4-r/(1-r))*g r ≤
          c.read c.W r + 2*c.read c.G r*g r - c.read c.J r*(g r)^2 := by
  cases xs with
  | nil => simp [supports] at hs
  | cons x xs =>
    simp only [supports,Bool.and_eq_true,decide_eq_true_eq] at hs
    obtain ⟨⟨hi,hj⟩,hs⟩ := hs
    obtain ⟨_,_,g,hg,_,hd⟩ := join hs
    have he : x.a = a := by rw [Cell.a,hi,ha]
    have he' : (xs.getLast?.getD x).b = b := by rw [Cell.b,hj,hb]
    rw [he,he'] at hg hd
    refine ⟨g,hg,?_⟩
    intro r hr
    obtain ⟨c,hc,hc',hr',heq,hd'⟩ := hd r ⟨hr.1.le,hr.2⟩
    exact ⟨c,hc,hr',_,hd',by rw [heq]; exact Cell.bound hc' hr' (hr.2.trans_le hu)⟩

def Target (A : Function2) (c : Cell) (r : ℝ) : Prop :=
  ∀ (v n : ℝ → ℝ) (t : ℝ), ContDiff ℝ ∞ v → Continuous n →
    let m := moment r v
    let L := c.read c.W r*m^2 + 2*c.read c.G r*m*t - c.read c.J r*t^2
    L ≤ slice A r v n - 2*t*transport r v n ∧
      (slice A r v n - 2*t*transport r v n ≤ L → ∀ z ∈ Ioo (0:ℝ) 1, v z = 0)

def Targets (A : Function2) (xs : List Cell) : Prop :=
  ∀ c ∈ xs, ∀ r ∈ Ico c.a c.b, 0 < r → r < 1 → Target A c r

variable {A : Function2}

theorem sufficient {xs : List Cell} {i j : ℤ} (hs : supports i j xs)
    {a b : ℝ} (ha : a = (i:ℝ)/55000) (hb : b = (j:ℝ)/55000) (hl : 0 ≤ a) (hu : b ≤ 1)
    (ht : Targets A xs) : Certificate A a b := by
  obtain ⟨g,hg,hd⟩ := multiplier hs ha hb hu
  refine ⟨g,hg,?_⟩
  intro r hr
  obtain ⟨c,hc,hr',d,hd',he⟩ := hd r hr
  refine ⟨d,hd',?_⟩
  intro v n hv hn
  have h := ht c hc r hr' (hl.trans_lt hr.1) (hr.2.trans_le hu) v n (g r*moment r v) hv hn
  dsimp only at h
  have hi := mul_le_mul_of_nonneg_right he (sq_nonneg (moment r v))
  delta lower
  constructor
  · linarith only [hi,h.1]
  · intro hh
    apply h.2
    linarith only [hi,hh]

theorem first (h : Targets A inner) : Certificate A 0 (79/200) :=
  sufficient inner_checked (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

theorem second (h : Targets A middle) : Certificate A (79/200) (39/50) :=
  sufficient middle_checked (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

theorem third (h : Targets A outer) : Certificate A (39/50) 1 :=
  sufficient outer_checked (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

end Submission.Lib.CliffordGaussianLower.Road
