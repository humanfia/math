import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SectionHeights

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.GridAxes

open LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure Set AffineMap
open Submission.Lib.RectangularDiagrams

variable (G : Grid)

abbrev Label := G.Slot ⊕ G.Slot

def next : Equiv.Perm (Label G) where
  toFun
    | .inl r => .inr (G.oRow.symm r)
    | .inr c => .inl (G.xRow c)
  invFun
    | .inl r => .inr (G.xRow.symm r)
    | .inr c => .inl (G.oRow c)
  left_inv v := by cases v <;> simp
  right_inv v := by cases v <;> simp

private theorem next_long (v : Label G) : next G (next G v) ≠ v := by
  cases v with
  | inl r =>
    intro eq
    have h : G.xRow (G.oRow.symm r) = r := Sum.inl.inj eq
    exact G.separate _ (h.trans (G.oRow.apply_symm_apply r).symm)
  | inr c =>
    intro eq
    have h : G.oRow.symm (G.xRow c) = c := Sum.inr.inj eq
    exact G.separate c (G.oRow.symm_apply_eq.mp h)

/-- Rows and columns on two skew lines. An oriented mark is the straight
segment between its row vertex and its column vertex. -/
noncomputable def corner : Label G → R3
  | .inl r => mkR3 r.val 0 0
  | .inr c => mkR3 0 (-1) (-(c.val:ℝ))

private noncomputable def height : R3 →L[ℝ] ℝ := -EuclideanSpace.proj 1

theorem coordinates (r c : G.Slot) (s : ℝ) :
    lineMap (corner G (.inl r)) (corner G (.inr c)) s =
      mkR3 ((1-s)*r.val) (-s) (-(s*c.val)) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [lineMap_apply_module,corner,mkR3,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]

theorem coordinates_rev (c r : G.Slot) (s : ℝ) :
    lineMap (corner G (.inr c)) (corner G (.inl r)) s =
      mkR3 ((1-(1-s))*r.val) (-(1-s)) (-((1-s)*c.val)) := by
  rw [← lineMap_apply_one_sub,coordinates]

private theorem mixed_ne (r c : G.Slot) {u v : ℝ} (hu : u ∈ Ico 0 1) (hv : v ∈ Ico 0 1) :
    lineMap (corner G (.inl r)) (corner G (next G (.inl r))) u ≠
      lineMap (corner G (.inr c)) (corner G (next G (.inr c))) v := by
  change lineMap (corner G (.inl r)) (corner G (.inr _)) u ≠
    lineMap (corner G (.inr c)) (corner G (.inl (G.xRow c))) v
  rw [coordinates,coordinates_rev]
  intro eq
  have y := congrArg (fun p : R3 => p 1) eq
  change -u = -(1-v) at y
  have uv : u = 1-v := neg_injective y
  have ux : 1-u ≠ 0 := sub_ne_zero.mpr hu.2.ne'
  have uz : u ≠ 0 := by linarith [hv.2]
  have x := congrArg (fun p : R3 => p 0) eq
  have z := congrArg (fun p : R3 => p 2) eq
  change (1-u)*r.val = (1-(1-v))*(G.xRow c).val at x
  change -(u*(G.oRow.symm r).val) = -((1-v)*c.val) at z
  rw [← uv] at x z
  have row : r = G.xRow c := Fin.ext (by exact_mod_cast mul_left_cancel₀ ux x)
  have col : G.oRow.symm r = c := Fin.ext (by exact_mod_cast mul_left_cancel₀ uz (neg_injective z))
  exact G.separate c (row.symm.trans (G.oRow.symm_apply_eq.mp col))

private theorem distinct : Function.Injective (fun p : Label G × Ico (0:ℝ) 1 =>
    lineMap (corner G p.1) (corner G (next G p.1)) p.2.val) := by
  rintro ⟨r|c,⟨u,hu⟩⟩ ⟨s|d,⟨v,hv⟩⟩ eq
  · change lineMap _ (corner G (.inr _)) u = lineMap _ (corner G (.inr _)) v at eq
    rw [coordinates,coordinates] at eq
    have ht : -u = -v := congrArg (fun p : R3 => p 1) eq
    obtain rfl := neg_injective ht
    have h : (1-u)*r.val = (1-u)*s.val := congrArg (fun p : R3 => p 0) eq
    obtain rfl : r=s := Fin.ext (by exact_mod_cast mul_left_cancel₀ (sub_ne_zero.mpr hu.2.ne') h)
    rfl
  · exact (mixed_ne G r d hu hv eq).elim
  · exact (mixed_ne G s c hv hu eq.symm).elim
  · change lineMap (corner G (.inr c)) (corner G (.inl _)) u =
      lineMap (corner G (.inr d)) (corner G (.inl _)) v at eq
    rw [coordinates_rev,coordinates_rev] at eq
    have ht : -(1-u) = -(1-v) := congrArg (fun p : R3 => p 1) eq
    obtain rfl : u=v := by linarith
    have h : -((1-u)*c.val) = -((1-u)*d.val) := congrArg (fun p : R3 => p 2) eq
    obtain rfl : c=d := Fin.ext (by exact_mod_cast mul_left_cancel₀ (sub_ne_zero.mpr hu.2.ne') (neg_injective h))
    rfl

noncomputable def model : CycleMovie (Label G) where
  next := next G
  next_long := next_long G
  point _ := corner G
  continuous_point _ := continuous_const
  distinct _ := distinct G
  height := height
  transverse := by change (-1:ℝ) ≠ 0; norm_num
  stationary _ _ := rfl
  sloped v := by cases v <;> norm_num [next,corner,mkR3,height]

noncomputable def ruler : HeightRuler (model G) where
  number
    | .inl _ => 0
    | .inr _ => 1
  height n := n
  increasing := Nat.strictMono_cast
  vertex_height v := by cases v <;> norm_num [model,corner,mkR3,height]

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.GridAxes
