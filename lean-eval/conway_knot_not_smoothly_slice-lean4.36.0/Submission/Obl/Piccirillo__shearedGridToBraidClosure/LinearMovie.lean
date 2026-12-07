-- Adapted from o134, session x0290, e963bbf, LinearMovie.lean.
import Submission.Obl.Piccirillo__reducesOfPolygonalPictures.Motion

/-! Parallel linear motions of the vertices between rational frames. A separating
direction may depend on the pair of moving edges. Its separating level may vary
with time, so distant layers of a braid need only be ordered at the two endpoints. -/

namespace Submission.Obl.Piccirillo__shearedGridToBraidClosure

open Set AffineMap LeanEval.KnotTheory
open Submission.Lib KirbyBands KirbyPictures MarkedHandles
open Submission.Obl.Piccirillo__reducesOfPolygonalPictures

abbrev Steps := Relation.ReflTransGen (fun p q : Loop => IsotopyStep p q ∅ ∧ Simple q)

theorem steps_of_motion {p q : Loop} (hp : Simple p) (hq : Simple q)
    (m : Motion (fun _ : Fin 1 => p) (fun _ => q)) : Steps p q := by
  have valid (l : Loop) (hs : Simple l) : LinkValid (fun _ : Fin 1 => l) :=
    ⟨fun _ => hs, fun i j h => (h (Subsingleton.elim i j)).elim⟩
  have project {a b : Fin 1 → Loop} (h : Movie a b) : Steps (a 0) (b 0) := by
    induction h with
    | refl => exact .refl
    | tail _ h ih =>
      obtain ⟨_, hb, i, _, hs⟩ := h
      obtain rfl := Subsingleton.elim i 0
      have empty (a : Fin 1 → Loop) : obstacle a 0 = ∅ := by
        ext z
        delta obstacle
        simp
      exact ih.tail ⟨by simpa [empty] using hs, hb.1 0⟩
  exact project (movie_of_motion (valid p hp) (valid q hq) m)

namespace LinearMovie

abbrev Track := Point × Point
abbrev Tracks (n : ℕ) := Fin n → Track

def dot (d p : Point) := d 0 * p 0 + d 1 * p 1 + d 2 * p 2

/-- Strict ordering of the included endpoints and weak ordering at the omitted endpoints. -/
def Before (d a b c e : Point) : Prop :=
  dot d a < dot d c ∧ dot d a ≤ dot d e ∧ dot d b ≤ dot d c ∧ dot d b ≤ dot d e

scoped instance instDecidableBefore (d a b c e : Point) : Decidable (Before d a b c e) := by
  unfold Before
  infer_instance

def BothBefore (d : Point) (a b c e : Track) : Prop :=
  Before d a.1 b.1 c.1 e.1 ∧ Before d a.2 b.2 c.2 e.2

scoped instance instDecidableBothBefore (d : Point) (a b c e : Track) : Decidable (BothBefore d a b c e) := by
  unfold BothBefore
  infer_instance

/-- Finite inputs to the uniform separation argument. -/
structure Certificate {n : ℕ} [NeZero n] (v : Tracks n) : Prop where
  length : 3 ≤ n
  regular : ∀ i, ∃ d, dot d (v i).1 < dot d (v (i+1)).1 ∧ dot d (v i).2 < dot d (v (i+1)).2
  separated : ∀ i j, i < j → ∃ d,
    BothBefore d (v i) (v (i+1)) (v j) (v (j+1)) ∨ BothBefore d (v j) (v (j+1)) (v i) (v (i+1))

private noncomputable def level (d : Point) (x : R3) : ℝ :=
  (d 0 : ℝ) * x 0 + (d 1 : ℝ) * x 1 + (d 2 : ℝ) * x 2

private theorem level_cast (d a : Point) : level d (realPoint a) = (dot d a : ℝ) := by
  delta realPoint
  simp [level, dot]

private def blend (t a b : ℝ) := (1-t)*a+t*b

private theorem level_line (d : Point) (x y : R3) (t : ℝ) :
    level d (lineMap x y t) = blend t (level d x) (level d y) := by
  simp [lineMap_apply_module, level, PiLp.add_apply, PiLp.smul_apply, blend]
  ring

private theorem blend_le {t a b c e : ℝ} (ht : t ∈ Icc 0 1) (ha : a ≤ c) (hb : b ≤ e) :
    blend t a b ≤ blend t c e :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hb ht.1)

private theorem blend_lt {t a b c e : ℝ} (ht : t ∈ Icc 0 1) (ha : a < c) (hb : b < e) :
    blend t a b < blend t c e := by
  rcases ht.2.lt_or_eq with h | rfl
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ha (sub_pos.mpr h))
      (mul_le_mul_of_nonneg_left hb.le ht.1)
  · simpa [blend] using hb

private noncomputable def moving (v : Track) (t : ℝ) :=
  lineMap (realPoint v.1) (realPoint v.2) t

private theorem sweep_separated {d : Point} {a b c e : Track} (h : BothBefore d a b c e)
    {t u v : ℝ} (ht : t ∈ Icc 0 1) (hu : u ∈ Ico 0 1) (hv : v ∈ Ico 0 1) :
    lineMap (moving a t) (moving b t) u ≠ lineMap (moving c t) (moving e t) v := by
  obtain ⟨⟨ac,ae,bc,be⟩,⟨ac',ae',bc',be'⟩⟩ := h
  intro eq
  have eq' := congrArg (level d) eq
  simp only [moving, level_line, level_cast] at eq'
  have acT := blend_lt ht (show (dot d a.1 : ℝ) < dot d c.1 by exact_mod_cast ac)
    (show (dot d a.2 : ℝ) < dot d c.2 by exact_mod_cast ac')
  have lift {x z : Track} (a₁ : dot d x.1 ≤ dot d z.1) (a₂ : dot d x.2 ≤ dot d z.2) :=
    blend_le ht (show (dot d x.1 : ℝ) ≤ dot d z.1 by exact_mod_cast a₁)
      (show (dot d x.2 : ℝ) ≤ dot d z.2 by exact_mod_cast a₂)
  have aeT := lift (x := a) (z := e) ae ae'
  have bcT := lift (x := b) (z := c) bc bc'
  have beT := lift (x := b) (z := e) be be'
  have left {A B C D : ℝ} (ac : A < C) (ad : A ≤ D) (bc : B ≤ C) (bd : B ≤ D) :
      blend u A B < blend v C D := by
    have hc : blend u A B < C := by
      dsimp [blend]
      nlinarith only [mul_pos (sub_pos.mpr hu.2) (sub_pos.mpr ac),
        mul_nonneg hu.1 (sub_nonneg.mpr bc)]
    have hg : blend u A B ≤ D := by
      dsimp [blend]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hu.2.le) (sub_nonneg.mpr ad),
        mul_nonneg hu.1 (sub_nonneg.mpr bd)]
    dsimp only [blend] at *
    nlinarith only [mul_pos (sub_pos.mpr hv.2) (sub_pos.mpr hc),
      mul_nonneg hv.1 (sub_nonneg.mpr hg)]
  exact (left acT aeT bcT beT).ne eq'

private noncomputable def polygon {n : ℕ} (v : Tracks n) (hn : 3 ≤ n) (t : ℝ) : PLKnot :=
  ⟨List.ofFn (fun i => moving (v i) t), by simpa using hn⟩

private theorem coord_polygon {n : ℕ} (v : Tracks n) (hn : 3 ≤ n) (t : ℝ) (i : Fin n) :
    coord (polygon v hn t) i = moving (v i) t := by
  simp [coord,polygon,List.getD_eq_getElem?_getD,i.isLt]

private theorem simple {n : ℕ} [NeZero n] {v : Tracks n} (cert : Certificate v)
    {t : ℝ} (ht : t ∈ Icc 0 1) : (polygon v cert.length t).IsSimple := by
  let P := polygon v cert.length t
  have len : P.vertices.length = n := List.length_ofFn
  intro x y hx hy eq
  rw [len] at hx hy
  let i : Fin n := ⟨⌊x⌋₊,(Nat.floor_lt hx.1).mpr hx.2⟩
  let j : Fin n := ⟨⌊y⌋₊,(Nat.floor_lt hy.1).mpr hy.2⟩
  let u := x-i.val
  let w := y-j.val
  have hu : u ∈ Ico 0 1 := ⟨sub_nonneg.mpr (Nat.floor_le hx.1),by dsimp [u,i]; linarith [Nat.lt_floor_add_one x]⟩
  have hw : w ∈ Ico 0 1 := ⟨sub_nonneg.mpr (Nat.floor_le hy.1),by dsimp [w,j]; linarith [Nat.lt_floor_add_one y]⟩
  have H := ((clock_edge len i ⟨hu.1,hu.2.le⟩).symm.trans
    (show plCurve P.vertices (i.val+u) = plCurve P.vertices (j.val+w) by simpa [u,w] using eq)).trans
      (clock_edge len j ⟨hw.1,hw.2.le⟩)
  simp only [P,coord_polygon] at H
  obtain hij | hij | hij := lt_trichotomy i j
  · obtain ⟨d,sep|sep⟩ := cert.separated i j hij
    · exact (sweep_separated sep ht hu hw H).elim
    · exact (sweep_separated sep ht hw hu H.symm).elim
  · obtain ⟨d,h0,h1⟩ := cert.regular i
    rw [← hij] at H
    have h := congrArg (level d) H
    simp only [moving,level_line,level_cast] at h
    have lt := blend_lt ht (show (dot d (v i).1 : ℝ) < dot d (v (i+1)).1 by exact_mod_cast h0)
      (show (dot d (v i).2 : ℝ) < dot d (v (i+1)).2 by exact_mod_cast h1)
    have uw : u = w := by
      dsimp only [blend] at h lt
      rcases lt_trichotomy u w with h'|h'|h'
      · nlinarith only [mul_pos (sub_pos.mpr h') (sub_pos.mpr lt),h]
      · exact h'
      · nlinarith only [mul_pos (sub_pos.mpr h') (sub_pos.mpr lt),h]
    dsimp only [u,w] at uw
    rw [← hij] at uw
    linarith
  · obtain ⟨d,sep|sep⟩ := cert.separated j i hij
    · exact (sweep_separated sep ht hw hu H.symm).elim
    · exact (sweep_separated sep ht hu hw H).elim

def startLoop {n : ℕ} (v : Tracks n) := List.ofFn fun i => (v i).1
def endLoop {n : ℕ} (v : Tracks n) := List.ofFn fun i => (v i).2

theorem start_simple {n : ℕ} [NeZero n] {v : Tracks n} (cert : Certificate v) :
    Simple (startLoop v) := by
  apply (KirbyRealization.simple_iff_rationalSimple (P := polygon v cert.length 0) ?_).mp
    (simple cert (by simp))
  simp [polygon,moving,startLoop,List.map_ofFn,Function.comp_def]

theorem end_simple {n : ℕ} [NeZero n] {v : Tracks n} (cert : Certificate v) :
    Simple (endLoop v) := by
  apply (KirbyRealization.simple_iff_rationalSimple (P := polygon v cert.length 1) ?_).mp
    (simple cert (by simp))
  simp [polygon,moving,endLoop,List.map_ofFn,Function.comp_def]

theorem movie {n : ℕ} [NeZero n] {v : Tracks n} (cert : Certificate v) :
    Steps (startLoop v) (endLoop v) := by
  let P := polygon v cert.length
  have h0 : (P 0).vertices = (startLoop v).map realPoint := by
    simp [P,polygon,moving,startLoop,List.map_ofFn,Function.comp_def]
  have h1 : (P 1).vertices = (endLoop v).map realPoint := by
    simp [P,polygon,moving,endLoop,List.map_ofFn,Function.comp_def]
  apply steps_of_motion (start_simple cert) (end_simple cert)
  refine ⟨fun t _ => P t.val,fun _ => ⟨(loopImage_eq (P := P 0) h0.symm).symm, (loopImage_eq (P := P 1) h1.symm).symm⟩,?_,?_,?_⟩
  · exact fun t _ => ⟨simple cert t.property,by simp [P,polygon]⟩
  · intro t i j h
    exact (h (Subsingleton.elim i j)).elim
  · intro i k
    have hk : k.val < n := by simpa [P,polygon] using k.isLt
    change Continuous (fun t : unitInterval => (P t.val).vertices.getD k.val 0)
    have he (t : unitInterval) : (P t.val).vertices.getD k.val 0 =
        moving (v ⟨k.val,hk⟩) t.val := coord_polygon v cert.length t ⟨k.val,hk⟩
    simp_rw [he]
    unfold moving
    fun_prop

end LinearMovie
end Submission.Obl.Piccirillo__shearedGridToBraidClosure
