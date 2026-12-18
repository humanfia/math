-- Adapted from LOT o022, x0063 commit 1a55911, Clifford__angularGaussian/Taylor/Domain.lean
import Submission.Obl.Clifford__triangleSliceInner.Triple
import Submission.Lib.CliffordPacked
import Submission.Lib.CliffordRanges

/-! # Rectangular covers of one cell in transformed coordinates

The radial coordinate is t = √(8r/(1+7r)). We partition t, then z
independently inside each resulting band. All endpoints lie on a dyadic
grid. The same checker also allows overlaps at the ends of the cell. -/

open Set
open Submission.Lib.CliffordRanges (arg argBox)
open Submission.Lib.CliffordPacked
open Submission.Lib.CliffordWindowBounds (coord)
open Submission.Obl.Clifford__triangleSliceInner.Road (Cell)
set_option autoImplicit false
noncomputable section

namespace Submission.Obl.Clifford__triangleSliceInner.Taylor

def D : ℕ := 1073741824
def atCoord (l : ℕ) : ℝ := (l:ℝ)/D
theorem D_pos : (0:ℝ) < D := by norm_num [D]

structure Piece (α : Type) where
  last : ℕ
  payload : α

def strips {α : Type} (f : ℕ → ℕ → α → Bool) (u : ℕ) : ℕ → List (Piece α) → Bool
  | l, [] => decide (u ≤ l)
  | l, q::qs => f l q.last q.payload && strips f u q.last qs

theorem strips_cover {α : Type} {f : ℕ → ℕ → α → Bool} {l u : ℕ}
    {L : List (Piece α)} (h : strips f u l L) {t : ℝ} (ht : t ∈ Ico (atCoord l) (atCoord u)) :
    ∃ i j a, f i j a ∧ t ∈ Ico (atCoord i) (atCoord j) := by
  induction L generalizing l with
  | nil =>
    simp only [strips,decide_eq_true_eq] at h
    have hm : atCoord u ≤ atCoord l :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr h) D_pos.le
    exact False.elim ((ht.1.trans_lt ht.2).not_ge hm)
  | cons q qs ih =>
    simp only [strips,Bool.and_eq_true] at h
    by_cases ht' : t < atCoord q.last
    · exact ⟨_,_,_,h.1,ht.1,ht'⟩
    · exact ih h.2 ⟨le_of_not_gt ht',ht.2⟩

def covers (c : Cell) (l u : ℕ) : Bool :=
  let R := argBox c.i.toNat c.j.toNat 55000
  let Q := Submission.Lib.CliffordRanges.K
  decide (0 ≤ c.i) && decide (0 ≤ c.j) &&
    (decide (l = 0) || decide (l*Q+(R.n+R.e)*D ≤ R.p*D)) &&
    decide ((R.p+R.e)*D < u*Q + R.n*D)

theorem covers_spec {c : Cell} {l u : ℕ} (h : covers c l u)
    {r : ℝ} (hr : r ∈ Ico c.a c.b) : arg r ∈ Ico (atCoord l) (atCoord u) := by
  simp only [covers,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hi,hj⟩,hl⟩,hu⟩ := h
  let R := argBox c.i.toNat c.j.toNat 55000
  let Q := Submission.Lib.CliffordRanges.K
  have he : R.Has (arg r) := by
    apply Submission.Lib.CliffordRanges.argBox_has (by decide)
    · rw [← Int.cast_natCast,Int.toNat_of_nonneg hi]
      norm_num
      exact hr.1
    · rw [← Int.cast_natCast,Int.toNat_of_nonneg hj]
      norm_num
      exact hr.2.le
  rw [Submission.Lib.CliffordRanges.Box.Has.iff] at he
  have hq : (0:ℝ) < Q := Submission.Lib.CliffordRanges.K_real
  have hd := D_pos
  have ha : (R.p:ℝ)-R.n-R.e ≤ arg r*Q := by
    apply (div_le_iff₀ hq).mp
    rw [sub_div]
    exact he.1
  have hb : arg r*Q ≤ (R.p:ℝ)-R.n+R.e := by
    apply (le_div_iff₀ hq).mp
    rw [add_div]
    exact he.2
  constructor
  · rcases hl with rfl | hl
    · simp only [atCoord,Nat.cast_zero,zero_div,arg]
      exact Real.sqrt_nonneg _
    · have h' : (l:ℝ)*Q+(R.n+(R.e:ℝ))*D ≤ R.p*(D:ℝ) := by exact_mod_cast hl
      apply (div_le_iff₀ hd).mpr
      apply le_of_mul_le_mul_right _ hq
      linarith only [h',mul_le_mul_of_nonneg_right ha hd.le]
  · have h' : ((R.p:ℝ)+R.e)*D < u*(Q:ℝ) + R.n*(D:ℝ) := by exact_mod_cast hu
    apply (lt_div_iff₀ hd).mpr
    apply lt_of_mul_lt_mul_right _ hq.le
    linarith only [h',mul_le_mul_of_nonneg_right hb hd.le]

def affine (l u : ℕ) (x : ℝ) :=
  ((l:ℝ)+u)/(2*D) + ((u:ℝ)-l)/(2*D)*x

theorem affine_cover {l u : ℕ} {t : ℝ} (ht : t ∈ Ico (atCoord l) (atCoord u)) :
    ∃ x : ℝ, |x| ≤ 1 ∧ t = affine l u x := by
  have hl := (div_le_iff₀ D_pos).mp ht.1
  have hu := (lt_div_iff₀ D_pos).mp ht.2
  have hd := sub_pos.mpr (hl.trans_lt hu)
  refine ⟨(2*t*D-(l+u : ℝ))/(u-l:ℝ),abs_le.mpr
    ⟨(le_div_iff₀ hd).mpr (by linarith),(div_le_iff₀ hd).mpr (by linarith)⟩,?_⟩
  have := D_pos
  unfold affine
  field_simp
  ring

abbrev grid : Grid := ⟨7,7⟩
abbrev M := Model grid

def param (l u : ℕ) (v : M) :=
  (Model.frac grid (l+u) 0 (2*D)).add ((Model.frac grid u l (2*D)).mul v)

theorem param_spec (l u : ℕ) {v : M} {P : Point} {x : ℝ} (hv : v.Has P x) :
    (param l u v).Has P (affine l u x) := by
  simpa only [param,affine,Nat.cast_zero,sub_zero,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add] using
    (Model.frac_has grid P (l+u) 0 (show 0 < 2*D by decide)).add
      ((Model.frac_has grid P u l (show 0 < 2*D by decide)).mul hv)

def radial (l u : ℕ) := param l u (Model.X grid)
def height (l u : ℕ) := param l u (Model.Y grid)

theorem point_of_mem {l u i j : ℕ} {t z : ℝ} (ht : t ∈ Ico (atCoord l) (atCoord u))
    (hz : z ∈ Ico (atCoord i) (atCoord j)) :
    ∃ P : Point, (radial l u).Has P t ∧ (height i j).Has P z := by
  obtain ⟨x,hx,rfl⟩ := affine_cover ht
  obtain ⟨y,hy,rfl⟩ := affine_cover hz
  let P : Point := ⟨x,y,hx,hy⟩
  exact ⟨P,param_spec _ _ (Model.X_has P (by decide : 0 < grid.m)),
    param_spec _ _ (Model.Y_has P (by decide : 0 < grid.n))⟩

def nat (n : ℕ) : M := Model.atom grid (n*K) 0 0
def rat (i : ℤ) (d : ℕ) : M := Model.frac grid i.toNat (-i).toNat d
def sq (t : M) := t.mul t

theorem nat_has (P : Point) (n : ℕ) : (nat n).Has P n :=
  Model.atom_has _ _ (by simp)

theorem rat_has (P : Point) (i : ℤ) {d : ℕ} (hd : 0 < d) :
    (rat i d).Has P ((i:ℝ)/d) := by
  have he : (i.toNat:ℝ) - ((-i).toNat:ℝ) = i := by
    exact_mod_cast (show (i.toNat:ℤ) - ((-i).toNat:ℤ) = i by omega)
  rw [← he]
  exact Model.frac_has _ _ _ _ hd

theorem sq_has {P : Point} {t : M} {x : ℝ} (h : t.Has P x) : (sq t).Has P (x^2) := h.sq

def recover (t : M) :=
  let z := sq t
  z.mul (((nat 8).sub (z.times 7)).inv 4 K)

theorem recover_has {P : Point} {t : M} {r : ℝ} (ht : t.Has P (arg r))
    (hr : r ∈ Icc (0:ℝ) 1) : (recover t).Has P r := by
  have hn := hr.1
  have hc : 0 ≤ coord r := by delta coord; positivity
  have ht2 : (sq t).Has P (coord r) := by
    simpa only [arg,Real.sq_sqrt hc] using sq_has ht
  have hz : ((nat 8).sub ((sq t).times 7)).Has P (8-7*coord r) := by
    simpa only [Nat.cast_ofNat] using (nat_has P 8).sub (ht2.times_left 7)
  have hv : 1 ≤ 8-7*coord r := by
    linarith only [(Submission.Lib.CliffordWindowBounds.coord_mem hr).2]
  have hi := hz.inv 4 (show 0 < K by decide) (le_mul_of_one_le_left Model.K_pos.le hv)
  have he : coord r * (8-7*coord r)⁻¹ = r := by
    rw [← div_eq_mul_inv,div_eq_iff (by linarith)]
    delta coord
    field_simp
    ring
  rw [← he]
  exact ht2.mul hi

def axisModel (c : Cell) (r : M) :=
  let d := (c.j-c.i).toNat
  ((rat 110000 d).mul r).sub (rat (c.i+c.j) d)

theorem axis_has {P : Point} {r : ℝ} {s : M} (hs : s.Has P r) {c : Cell}
    (hr : r ∈ Ico c.a c.b) : (axisModel c s).Has P (Road.axis c r) := by
  have hp := hr.1.trans_lt hr.2
  have hd : (0:ℝ) < (c.j:ℝ)-c.i := by
    unfold Road.Cell.a Road.Cell.b at hp
    linarith
  have hh : (0:ℤ) < c.j-c.i := by exact_mod_cast hd
  have hm : 0 < (c.j-c.i).toNat := by omega
  have he := ((rat_has P 110000 hm).mul hs).sub (rat_has P (c.i+c.j) hm)
  rw [← Int.cast_natCast,Int.toNat_of_nonneg hh.le,Int.cast_sub,Int.cast_add,Int.cast_ofNat] at he
  unfold axisModel
  convert he using 1
  unfold Road.axis
  unfold Road.Cell.a Road.Cell.b
  field_simp
  ring

end Submission.Obl.Clifford__triangleSliceInner.Taylor
