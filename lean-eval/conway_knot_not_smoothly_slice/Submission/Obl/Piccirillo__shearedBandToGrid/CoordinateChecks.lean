import Submission.Lib.IntegralPolygonMoves

namespace Submission.Obl.Piccirillo__shearedBandToGrid.CoordinateChecks

open Submission.Lib.KirbyBands Submission.Lib.IntegralPolygonMoves

/-- Homogeneous coordinates keep the movie lattice denominators out of rational reductions. -/
abbrev Fractions := Fin 3 → ℤ × ℕ

def rational (p : Point) : Fractions := fun i => ((p i).num, (p i).den)

def lattice (d : ℕ) (v : Vertex) : Fractions := fun i => (![v.x, v.y, v.z] i, d)

def point (a : Fractions) : Point := fun i => (a i).1 / ((a i).2 : ℚ)

private theorem point_rational (p : Point) : point (rational p) = p :=
  funext fun i => (p i).num_div_den

private theorem point_lattice (d : ℕ) (v : Vertex) :
    point (lattice d v) = v.point (1 / (d : ℚ)) := by
  funext i
  fin_cases i <;> simp [point, lattice, Vertex.point, Vertex.vector, div_eq_mul_inv, mul_comm]

def same (a b : Fractions) : Bool :=
  decide (∀ i, 0 < (a i).2 ∧ 0 < (b i).2 ∧ (a i).1 * (b i).2 = (b i).1 * (a i).2)

private theorem same_point {a b : Fractions} (h : same a b = true) : point a = point b := by
  funext i
  obtain ⟨ha, hb, hc⟩ := of_decide_eq_true h i
  apply (div_eq_div_iff (Nat.cast_ne_zero.mpr ha.ne') (Nat.cast_ne_zero.mpr hb.ne')).mpr
  exact_mod_cast hc

theorem mapped {xs ys : List Fractions} (h : xs.isEqv ys same = true) :
    xs.map point = ys.map point := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons b ys =>
      obtain ⟨hh, ht⟩ := Bool.and_eq_true_iff.mp (List.isEqv_cons_cons .. ▸ h)
      simp [same_point hh, ih ht]

theorem rational_lattice (p : Loop) (d : ℕ) (q : Polygon)
    (h : (p.map rational).isEqv (q.map (lattice d)) same = true) :
    p = realize (1 / (d : ℚ)) q := by
  simpa [List.map_map, Function.comp_def, point_rational, point_lattice, realize] using mapped h

theorem lattice_lattice (d e : ℕ) (p q : Polygon)
    (h : (p.map (lattice d)).isEqv (q.map (lattice e)) same = true) :
    realize (1 / (d : ℚ)) p = realize (1 / (e : ℚ)) q := by
  simpa [List.map_map, Function.comp_def, point_lattice, realize] using mapped h

end Submission.Obl.Piccirillo__shearedBandToGrid.CoordinateChecks
