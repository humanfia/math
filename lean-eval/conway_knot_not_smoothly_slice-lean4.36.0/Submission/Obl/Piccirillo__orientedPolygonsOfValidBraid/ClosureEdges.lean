import Submission.Obl.Piccirillo__orientedPolygonsOfValidBraid.Slabs

namespace Submission.Obl.Piccirillo__orientedPolygonsOfValidBraid

open LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Submission.Lib.BraidLee

/-- Labels for the crossing and return edges of every component. The slot of a return
edge is the position at the bottom of its pass. -/
inductive ClosureEdge
  | slab (level : ℕ) (letter : ℤ) (slot : ℕ) (part : SlabPiece)
  | bottom (slot : ℕ)
  | back (slot : ℕ)
  | top (slot : ℕ)
  deriving DecidableEq

namespace ClosureEdge

def Valid (w : List ℤ) : ClosureEdge → Prop
  | .slab k g p l => w[k]? = some g ∧ l ∈ pieces g p
  | _ => True

noncomputable def point (m : ℕ) : ClosureEdge → ℝ → R3
  | .slab k g p l, u => slabPoint g k p l u
  | .bottom p, u => mkR3 p (100*u) (-m)
  | .back p, u => mkR3 p 100 (-(m:ℝ)*(1-u))
  | .top p, u => mkR3 p (100*(1-u)) 0

private inductive Level | slab (k : ℕ) | bottom | back | top deriving DecidableEq

private def level : ClosureEdge → Level
  | .slab k _ _ _ => .slab k
  | .bottom _ => .bottom
  | .back _ => .back
  | .top _ => .top

private noncomputable def locate (m : ℕ) (x : R3) : Level :=
  if x 2 = 0 ∧ 0 < x 1 then .top else if x 1 = 100 then .back else
  if x 2 = -(m : ℝ) then .bottom else .slab ⌊-(x 2)⌋₊

private theorem depth_zero_y (l : SlabPiece) {u : ℝ} (hu : u ∈ Set.Ico 0 1)
    (h : l.depth u = 0) : l.liftY u = 0 := by
  cases l <;> simp_all [SlabPiece.depth, SlabPiece.liftY] <;> linarith [hu.1]

private theorem locate_point (w : List ℤ) (hw : 0 < w.length) (a : ClosureEdge) (ha : a.Valid w)
    {u : ℝ} (hu : u ∈ Set.Ico 0 1) : locate w.length (a.point w.length u) = a.level := by
  have hm : (0:ℝ) < w.length := Nat.cast_pos.mpr hw
  cases a with
  | slab k g p l =>
    obtain ⟨hk, _⟩ := ha
    have hk' : k < w.length := List.getElem?_eq_some_iff.mp hk |>.choose
    have hn : (k:ℝ) + 1 ≤ w.length := by exact_mod_cast hk'
    have hy : l.liftY u ≤ 1 := by cases l <;> simp [SlabPiece.liftY] <;> linarith [hu.1, hu.2]
    have hd := l.depth_mem hu
    have htop : ¬ (-(k:ℝ) - l.depth u = 0 ∧ 0 < l.liftY u) := by
      rintro ⟨e, he⟩
      have : l.depth u = 0 := by linarith [hd.1, Nat.cast_nonneg (α := ℝ) k]
      exact he.ne' (depth_zero_y l hu this)
    have hbot : -(k:ℝ) - l.depth u ≠ -(w.length:ℝ) := by linarith [hd.2]
    have hfloor : ⌊-(-(k:ℝ) - l.depth u)⌋₊ = k :=
      Nat.floor_eq_on_Ico k _ ⟨by linarith [hd.1], by linarith [hd.2]⟩
    change (if -(k:ℝ) - l.depth u = 0 ∧ 0 < l.liftY u then _ else if l.liftY u = 100 then _
      else if -(k:ℝ) - l.depth u = -(w.length:ℝ) then _ else Level.slab _) = Level.slab k
    rw [ite_eq_right htop, ite_eq_right (by linarith : l.liftY u ≠ 100), ite_eq_right hbot]
    exact congrArg Level.slab hfloor
  | bottom p =>
    change (if -(w.length:ℝ) = 0 ∧ 0 < 100*u then _ else if 100*u = 100 then _ else
      if -(w.length:ℝ) = -w.length then _ else _) = Level.bottom
    simp [hm.ne', show 100*u ≠ 100 by linarith [hu.2]]
  | back p =>
    have hneg : -(w.length:ℝ)*(1-u) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith [hu.2])
    change (if -(w.length:ℝ)*(1-u) = 0 ∧ (0:ℝ) < 100 then Level.top else if (100:ℝ) = 100 then Level.back else _) = Level.back
    simp only [hneg.ne, false_and, ↓reduceIte]
  | top p =>
    change (if (0:ℝ) = 0 ∧ 0 < 100*(1-u) then _ else _) = Level.top
    rw [ite_eq_left (by constructor <;> linarith [hu.2])]

/-- Edge labels and half-open parameters are recovered from the spatial point whenever the
level and letter agree with the input word. This covers the three return edges too. -/
theorem point_injective {w : List ℤ} (hw : 0 < w.length) {a b : ClosureEdge}
    (ha : a.Valid w) (hb : b.Valid w) {u v : ℝ} (hu : u ∈ Set.Ico 0 1) (hv : v ∈ Set.Ico 0 1)
    (h : a.point w.length u = b.point w.length v) : a = b ∧ u = v := by
  have he := congrArg (locate w.length) h
  rw [locate_point w hw a ha hu, locate_point w hw b hb hv] at he
  have hm : (0:ℝ) < w.length := Nat.cast_pos.mpr hw
  cases a <;> cases b <;> cases he
  case slab.slab k g p l f q r =>
    obtain ⟨hg, hl⟩ := ha
    obtain ⟨hf, hr⟩ := hb
    obtain rfl : g = f := Option.some.inj (hg.symm.trans hf)
    obtain ⟨rfl, rfl, rfl⟩ := slabPoint_injective (k := k) hl hr hu hv h
    exact ⟨rfl, rfl⟩
  case bottom.bottom p q =>
    have hp : (p:ℝ) = q := congrArg (fun x : R3 => x 0) h
    obtain rfl := Nat.cast_injective (R := ℝ) hp
    have hy : 100*u = 100*v := congrArg (fun x : R3 => x 1) h
    exact ⟨rfl, by linarith⟩
  case back.back p q =>
    have hp : (p:ℝ) = q := congrArg (fun x : R3 => x 0) h
    obtain rfl := Nat.cast_injective (R := ℝ) hp
    have hz : -(w.length:ℝ)*(1-u) = -(w.length:ℝ)*(1-v) := congrArg (fun x : R3 => x 2) h
    have := mul_left_cancel₀ (neg_ne_zero.mpr hm.ne') hz
    exact ⟨rfl, by linarith⟩
  case top.top p q =>
    have hp : (p:ℝ) = q := congrArg (fun x : R3 => x 0) h
    obtain rfl := Nat.cast_injective (R := ℝ) hp
    have hy : 100*(1-u) = 100*(1-v) := congrArg (fun x : R3 => x 1) h
    exact ⟨rfl, by linarith⟩

private theorem mkR3_eq (x y z : ℝ) :
    mkR3 x y z = WithLp.toLp 2 (fun i : Fin 3 =>
      if i.val = 0 then x else if i.val = 1 then y else z) := rfl

theorem point_segment (m : ℕ) (a : ClosureEdge) (u : ℝ) :
    a.point m u = (1-u) • a.point m 0 + u • a.point m 1 := by
  cases a with
  | slab k g p l => exact slabPoint_segment g k p l u
  | _ =>
    ext j
    fin_cases j <;> norm_num [point, mkR3_eq, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] <;> ring

end ClosureEdge

end Submission.Obl.Piccirillo__orientedPolygonsOfValidBraid
