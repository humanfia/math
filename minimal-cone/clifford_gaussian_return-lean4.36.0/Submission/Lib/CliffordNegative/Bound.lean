import Submission.Lib.CliffordNegative.Cached

/-! # Quadratic form bounds for the two integrations -/

open Submission.Lib.CliffordRanges
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordNegative

def quadratic (h g m x y : ℝ) := h*x^2 + 2*g*(x*y) + m*y^2

def Q.high (q : Q) (x y : ℝ) :=
  quadratic (q.h.mid + q.h.rad) q.g.mid (q.m.mid + q.m.rad) x y + 2*q.g.rad*|x*y|

theorem Q.bound {q : Q} {h g m : ℝ} (hh : q.h.Has h) (hg : q.g.Has g) (hm : q.m.Has m)
    (x y : ℝ) : quadratic h g m x y ≤ q.high x y := by
  have hx := mul_le_mul_of_nonneg_right (Box.Has.iff.mp hh).2 (sq_nonneg x)
  have hy := mul_le_mul_of_nonneg_right (Box.Has.iff.mp hm).2 (sq_nonneg y)
  have he : (g-q.g.mid)*(x*y) ≤ q.g.rad*|x*y| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hg (abs_nonneg _))
  delta Q.high quadratic
  linarith only [hx,hy,he]

theorem Q.attain (q : Q) (x y : ℝ) :
    ∃ g, q.g.Has g ∧ q.high x y =
      quadratic (q.h.mid + q.h.rad) g (q.m.mid + q.m.rad) x y := by
  have := q.g.rad_nonneg
  rcases le_total 0 (x*y) with h|h
  · refine ⟨q.g.mid+q.g.rad, Box.Has.iff.mpr ⟨by linarith, le_rfl⟩, ?_⟩
    rw [Q.high,abs_of_nonneg h]
    delta quadratic
    ring
  · refine ⟨q.g.mid-q.g.rad, Box.Has.iff.mpr ⟨le_rfl, by linarith⟩, ?_⟩
    rw [Q.high,abs_of_nonpos h]
    delta quadratic
    ring

theorem Q.mul_high (q : Q) {w : ℝ} {a : Box} (ha : a.Has w) (x y : ℝ) :
    w * q.high x y ≤ (q.mul a).high x y := by
  obtain ⟨g,hg,he⟩ := q.attain x y
  have hb (b : Box) : b.Has (b.mid+b.rad) :=
    Box.Has.iff.mpr ⟨by linarith [b.rad_nonneg],le_rfl⟩
  rw [he]
  refine le_trans ?_ (Q.bound (q := q.mul a)
    ((hb q.h).mul ha) (hg.mul ha) ((hb q.m).mul ha) x y)
  delta quadratic
  exact le_of_eq (by ring)

theorem Q.add_high (p q : Q) (x y : ℝ) : (p.add q).high x y = p.high x y + q.high x y := by
  simp only [Q.high,quadratic,Q.add,Box.add,Box.rad,Box.mid,Nat.cast_add]
  ring

theorem errBox_has (a : Box) : (errBox a).Has a.rad := by
  simp [errBox,Box.Has,Box.mid,Box.rad]

theorem Q.diagonal (q : Q) (x y : ℝ) :
    q.high x y ≤ quadratic (q.h.mid+q.h.rad+q.g.rad*3) q.g.mid
      (q.m.mid+q.m.rad+q.g.rad/3) x y := by
  delta Q.high quadratic
  rw [abs_mul]
  have h : 0 ≤ q.g.rad * (3*|x|-|y|)^2 := mul_nonneg q.g.rad_nonneg (sq_nonneg _)
  rw [sub_sq,mul_pow,sq_abs,sq_abs] at h
  linarith only [h]

theorem coeff_change (h g m a b u x y : ℝ) :
    quadratic h g m (x+u*y) (a*x+u*b*y) =
    quadratic (h+g*a*2+m*a^2) (u*(h+g*(a+b)+m*(a*b))) (u^2*(h+g*b*2+m*b^2)) x y := by
  delta quadratic
  ring

theorem sq_has {x : ℝ} {a : Box} (ha : a.Has x) : (sqB a).Has (x^2) := by
  rw [sq]
  exact ha.mul ha

theorem pull_high (q : Q) {r : ℝ} {R : Box} (hr : R.Has r) (hr' : 0 ≤ r) (x y : ℝ) :
    r * q.high (x+(1-r)^3*y) ((1-r)*x+(1-r)^3*((1-r)-r*6)*y) ≤ (pull q R).high x y := by
  have hh := q.h.upper_eq.add ((errBox_has q.g).times 3)
  have hg := q.g.central_has
  have hm := q.m.upper_eq.add ((errBox_has q.g).byNat (show 0 < 3 by decide))
  have ha := Box.one_has.sub hr
  have hb := ha.sub (hr.times 6)
  have hu := (sq_has ha).mul ha
  have b₁ := hr.mul ((hh.add ((hg.mul ha).times 2)).add (hm.mul (sq_has ha)))
  have b₂ := (hr.mul hu).mul ((hh.add (hg.mul (ha.add hb))).add (hm.mul (ha.mul hb)))
  have b₃ := (hr.mul (sq_has hu)).mul ((hh.add ((hg.mul hb).times 2)).add (hm.mul (sq_has hb)))
  refine (mul_le_mul_of_nonneg_left (q.diagonal _ _) hr').trans ?_
  rw [coeff_change]
  refine le_trans ?_ (Q.bound (q := pull q R) b₁ b₂ b₃ x y)
  delta quadratic
  push_cast
  exact le_of_eq (by ring)

theorem verified {q : Q}
    (h : Cap.valid ⟨-2887603308385611,-104843447269106,-93336157804280,-4520099593391⟩ q)
    (x y : ℝ) (hne : x ≠ 0 ∨ y ≠ 0) : q.high x y < 0 := by
  simp only [Cap.valid, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩
  have hh : q.h.mid + q.h.rad ≤ -28/10 := by
    have he : (q.h.p:ℝ)+q.h.e ≤ q.h.n + (-2887603308385611:ℝ) := by exact_mod_cast h₁
    delta Box.mid Box.rad K
    push_cast
    linarith
  have hm : q.m.mid + q.m.rad ≤ -44/10000 := by
    have he : (q.m.p:ℝ)+q.m.e ≤ q.m.n + (-4520099593391:ℝ) := by exact_mod_cast h₄
    delta Box.mid Box.rad K
    push_cast
    linarith
  obtain ⟨g,hg,he⟩ := q.attain x y
  have hb : |g| ≤ 105/1000 := by
    have hl : (q.g.p:ℝ) ≥ q.g.n + (q.g.e:ℝ) + (-104843447269106:ℝ) := by exact_mod_cast h₂
    have hu : (q.g.p:ℝ)+q.g.e ≤ q.g.n + (-93336157804280:ℝ) := by exact_mod_cast h₃
    rw [Box.Has.iff] at hg
    delta Box.mid Box.rad K at hg
    push_cast at hg
    rw [abs_le]
    constructor <;> linarith
  have he' : g*(x*y) ≤ (105/1000)*|x*y| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hb (abs_nonneg _))
  rw [abs_mul] at he'
  have hsq := sq_nonneg (25*|x|-|y|)
  rw [sub_sq,mul_pow,sq_abs,sq_abs] at hsq
  have hpos : 0 < x^2+y^2 := by
    rcases hne with h|h <;> positivity
  rw [he,quadratic]
  linarith only [he',hsq,hpos,mul_le_mul_of_nonneg_right hh (sq_nonneg x),
    mul_le_mul_of_nonneg_right hm (sq_nonneg y),sq_nonneg x]

end Submission.Lib.CliffordNegative

