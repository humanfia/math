import Submission.Lib.RibbonBoundary.Closure

namespace Submission.Obl.Piccirillo__orientedPolygonsOfValidBraid

open LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Submission.Lib.BraidLee

/-- An undercrossing or a spectator has one edge. The overcrossing has three. -/
inductive SlabPiece | ground | rise | bridge | fall deriving DecidableEq

def overSlot (g : ℤ) : ℕ := if 0 < g then g.natAbs else g.natAbs + 1

def pieces (g : ℤ) (p : ℕ) : List SlabPiece :=
  if p = overSlot g then [.rise, .bridge, .fall] else [.ground]

namespace SlabPiece

noncomputable def depth : SlabPiece → ℝ → ℝ
  | .ground, u => u
  | .rise, u => u / 4
  | .bridge, u => 1 / 4 + u / 2
  | .fall, u => 3 / 4 + u / 4

def across : SlabPiece → ℝ → ℝ
  | .ground, u | .bridge, u => u
  | .rise, _ => 0
  | .fall, _ => 1

def liftY : SlabPiece → ℝ → ℝ
  | .ground, _ => 0
  | .rise, u => u
  | .bridge, _ => 1
  | .fall, u => 1 - u

theorem depth_mem (l : SlabPiece) {u : ℝ} (hu : u ∈ Set.Ico (0:ℝ) 1) :
    l.depth u ∈ Set.Ico (0:ℝ) 1 := by
  cases l <;> simp only [depth, Set.mem_Ico] <;> constructor <;> linarith [hu.1, hu.2]

/-- The three elevated edges traverse successive half-open depth intervals. -/
theorem raised_injective {l m : SlabPiece} (hl : l ≠ .ground) (hm : m ≠ .ground)
    {u v : ℝ} (hu : u ∈ Set.Ico (0:ℝ) 1) (hv : v ∈ Set.Ico (0:ℝ) 1)
    (hz : l.depth u = m.depth v) : l = m ∧ u = v := by
  cases l <;> cases m <;> simp_all only [depth, ne_eq, not_true_eq_false, not_false_eq_true,
    reduceCtorEq, true_and, false_and] <;> linarith [hu.1, hu.2, hv.1, hv.2]

theorem lift_eq_zero_at_start {l : SlabPiece} (hl : l ≠ .ground)
    {u : ℝ} (hu : u ∈ Set.Ico (0:ℝ) 1) (hy : l.liftY u = 0) : l = .rise ∧ u = 0 := by
  cases l <;> simp_all [liftY]
  linarith [hu.2]

end SlabPiece

/-- Parametrize the actual straight edge of the crossing slab. Its terminal endpoint belongs
to the next edge when using the half-open parameter convention. -/
noncomputable def slabPoint (g : ℤ) (k p : ℕ) (l : SlabPiece) (u : ℝ) : R3 :=
  mkR3 ((1 - l.across u) * p + l.across u * endPos [g] p) (l.liftY u) (-(k : ℝ) - l.depth u)

private theorem x_slab (g : ℤ) (k p : ℕ) (l : SlabPiece) (u : ℝ) :
    slabPoint g k p l u 0 = (1-l.across u) * p + l.across u * endPos [g] p := rfl
private theorem y_slab (g : ℤ) (k p : ℕ) (l : SlabPiece) (u : ℝ) :
    slabPoint g k p l u 1 = l.liftY u := rfl
private theorem z_slab (g : ℤ) (k p : ℕ) (l : SlabPiece) (u : ℝ) :
    slabPoint g k p l u 2 = -(k:ℝ) - l.depth u := rfl

private theorem endPos_order {g : ℤ} {p q : ℕ} (hp : p ≠ overSlot g) (hq : q ≠ overSlot g)
    (hlt : p < q) : endPos [g] p < endPos [g] q := by
  delta endPos overSlot at *
  simp only [List.foldl_cons, List.foldl_nil] at *
  split_ifs at * <;> omega

private theorem grounded_interpolation {g : ℤ} {p q : ℕ} (hp : p ≠ overSlot g) (hq : q ≠ overSlot g)
    (hlt : p < q) (u : ℝ) (hu : u ∈ Set.Ico 0 1) :
    (1-u)*p + u*endPos [g] p < (1-u)*q + u*endPos [g] q := by
  have h : (p : ℝ) < q := by exact_mod_cast hlt
  have h' : (endPos [g] p : ℝ) < endPos [g] q := by exact_mod_cast endPos_order hp hq hlt
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h (sub_pos.mpr hu.2))
    (mul_le_mul_of_nonneg_left h'.le hu.1)

private theorem slab_rise_ne_ground {g : ℤ} {k p q : ℕ} {l : SlabPiece}
    (hl : l ≠ .ground) (hpq : p ≠ q) {u v : ℝ} (hu : u ∈ Set.Ico 0 1)
    (h : slabPoint g k p l u = slabPoint g k q .ground v) : False := by
  obtain ⟨rfl, rfl⟩ := SlabPiece.lift_eq_zero_at_start hl hu (congrArg (fun y : R3 => y 1) h)
  have hz := congrArg (fun x : R3 => x 2) h
  change -(k:ℝ) - 0 / 4 = -k - v at hz
  have he : v = 0 := by linarith
  subst v
  have hx := congrArg (fun x : R3 => x 0) h
  simp only [x_slab, SlabPiece.across, sub_zero, one_mul, zero_mul, add_zero] at hx
  exact hpq (Nat.cast_injective (R := ℝ) hx)

theorem slabPoint_injective {g : ℤ} {k p q : ℕ} {l m : SlabPiece}
    (hl : l ∈ pieces g p) (hm : m ∈ pieces g q)
    {u v : ℝ} (hu : u ∈ Set.Ico 0 1) (hv : v ∈ Set.Ico 0 1)
    (h : slabPoint g k p l u = slabPoint g k q m v) : p = q ∧ l = m ∧ u = v := by
  have hz : l.depth u = m.depth v := by
    have e := congrArg (fun x : R3 => x 2) h
    change -(k:ℝ) - l.depth u = -k - m.depth v at e
    linarith
  by_cases hp : p = overSlot g <;> by_cases hq : q = overSlot g
  · have raised {a : SlabPiece} (hh : a ∈ [.rise, .bridge, .fall]) : a ≠ .ground := by
      rintro rfl
      simp at hh
    exact ⟨hp.trans hq.symm, SlabPiece.raised_injective (raised (by simpa [pieces, hp] using hl))
      (raised (by simpa [pieces, hq] using hm)) hu hv hz⟩
  · have he : m = .ground := by simpa [pieces, hq] using hm
    subst m
    exact (slab_rise_ne_ground (by rintro rfl; simp [pieces, hp] at hl)
      (fun (e : p = q) => hq (e.symm.trans hp)) hu h).elim
  · have he : l = .ground := by simpa [pieces, hp] using hl
    subst l
    exact (slab_rise_ne_ground (by rintro rfl; simp [pieces, hq] at hm)
      (fun (e : q = p) => hp (e.symm.trans hq)) hv h.symm).elim
  · obtain rfl : l = .ground := by simpa [pieces, hp] using hl
    obtain rfl : m = .ground := by simpa [pieces, hq] using hm
    change u = v at hz
    subst v
    have hx := congrArg (fun x : R3 => x 0) h
    change (1-u)*p + u*endPos [g] p = (1-u)*q + u*endPos [g] q at hx
    refine ⟨le_antisymm (le_of_not_gt ?_) (le_of_not_gt ?_), rfl, rfl⟩
    · exact fun e => (grounded_interpolation hq hp e u hu).ne hx.symm
    · exact fun e => (grounded_interpolation hp hq e u hu).ne hx

/-- A crossing appends exactly the terminal vertices of its one or three pieces. -/
theorem crossing_vertices (s : State) (g : ℤ) (k : ℕ) :
    (applyCrossing s g (-(k:ℝ)) (-((k:ℝ)+1))).vertices =
      s.vertices ++ (pieces g s.pos).map (fun a => slabPoint g k s.pos a 1) := by
  obtain ⟨p, vs⟩ := s
  delta applyCrossing pieces overSlot slabPoint endPos
  dsimp only [List.foldl_cons, List.foldl_nil]
  by_cases hp : p = g.natAbs <;> by_cases hq : p = g.natAbs + 1 <;> by_cases hg : 0 < g <;>
    first | (exfalso; omega) | (norm_num [hp, hq, hg, SlabPiece.depth, SlabPiece.across,
      SlabPiece.liftY])

  all_goals (try apply And.intro) <;> apply congrArg (mkR3 _ _) <;> ring

private theorem mkR3_eq (x y z : ℝ) :
    mkR3 x y z = WithLp.toLp 2 (fun i : Fin 3 =>
      if i.val = 0 then x else if i.val = 1 then y else z) := rfl

theorem slabPoint_segment (g : ℤ) (k p : ℕ) (a : SlabPiece) (u : ℝ) :
    slabPoint g k p a u = (1-u) • slabPoint g k p a 0 + u • slabPoint g k p a 1 := by
  ext j
  fin_cases j <;> cases a <;>
    norm_num [slabPoint, mkR3_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      SlabPiece.depth, SlabPiece.across, SlabPiece.liftY] <;> ring

end Submission.Obl.Piccirillo__orientedPolygonsOfValidBraid
