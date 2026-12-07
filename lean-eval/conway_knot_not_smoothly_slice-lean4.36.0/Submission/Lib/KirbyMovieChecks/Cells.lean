-- Adapted from: here:o018
import Submission.Lib.KirbyBands
import Submission.Lib.KirbyMovieChecks.Feasibility

namespace Submission.Lib.KirbyMovieChecks

open Set Submission.Lib.KirbyBands

/-- A simplex with a sign test on each barycentric weight. Strict tests omit faces. -/
structure Cell (d n : ℕ) where
  vertex : Fin n → Fin d → ℚ
  test : Fin n → SignTest

namespace Cell

variable {d n m : ℕ}

def points (a : Cell d n) : Set (Fin d → ℚ) :=
  {p | ∃ w : Fin n → ℚ, (∀ i, (a.test i).holds (w i)) ∧
    ∑ i, w i = 1 ∧ ∑ i, w i • a.vertex i = p}

def closed (v : Fin n → Fin d → ℚ) : Cell d n := ⟨v, fun _ => .nonnegative⟩

/-- Use one weight per listed vertex, even when the list has repetitions. -/
theorem hull_weights {V : Type*} [AddCommGroup V] [Module ℚ V] (v : Fin n → V) (p : V) :
    p ∈ convexHull ℚ (range v) ↔
    ∃ w : Fin n → ℚ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = p := by
  constructor
  · rw [convexHull_range_eq_exists_affineCombination]
    rintro ⟨s, w, hw, hs, he⟩
    refine ⟨fun i => if i ∈ s then w i else 0, fun i => ?_, ?_, ?_⟩
    · change 0 ≤ if i ∈ s then w i else 0
      split <;> simp_all
    · simpa using hs
    · rw [s.affineCombination_eq_linear_combination v w hs] at he
      simpa [ite_smul] using he
  · rintro ⟨w, hw, hsum, he⟩
    exact mem_convexHull_of_exists_fintype w v hw hsum (mem_range_self ·) he

theorem closed_points (v : Fin n → Fin d → ℚ) :
    (closed v).points = convexHull ℚ (range v) :=
  Set.ext fun p => (hull_weights v p).symm

private def normLeft (n m : ℕ) : Constraint (n+m) :=
  ⟨.zero, -1, Fin.append (fun _ : Fin n => 1) (fun _ : Fin m => 0)⟩

private def normRight (n m : ℕ) : Constraint (n+m) :=
  ⟨.zero, -1, Fin.append (fun _ : Fin n => 0) (fun _ : Fin m => 1)⟩

private def coordinate (a : Cell d n) (b : Cell d m) (k : Fin d) : Constraint (n+m) :=
  ⟨.zero, 0, Fin.append (fun i => a.vertex i k) (fun i => -b.vertex i k)⟩

private def weight {l : ℕ} (s : Fin l → SignTest) (i : Fin l) : Constraint l :=
  ⟨s i, 0, fun j => if j = i then 1 else 0⟩

/-- Equal coordinates, unit sums on both simplices, and the signs of the weights. -/
def constraints (a : Cell d n) (b : Cell d m) : List (Constraint (n+m)) :=
  normLeft n m :: normRight n m ::
    (List.finRange d).map (coordinate a b) ++
    (List.finRange (n+m)).map (weight (Fin.append a.test b.test))

def misses (a : Cell d n) (b : Cell d m) := Constraint.refutes (constraints a b)

theorem constraints_hold {a : Cell d n} {b : Cell d m} {p : Fin d → ℚ} {u : Fin n → ℚ}
    {v : Fin m → ℚ} (hu : ∀ i, (a.test i).holds (u i)) (hsu : ∑ i, u i = 1)
    (heu : ∑ i, u i • a.vertex i = p) (hv : ∀ i, (b.test i).holds (v i)) (hsv : ∑ i, v i = 1)
    (hev : ∑ i, v i • b.vertex i = p) :
    ∀ r ∈ constraints a b, r.Holds (Fin.append u v) := by
  intro r hr
  simp only [constraints, List.mem_cons, List.mem_append, List.mem_map,
    List.mem_finRange, true_and] at hr
  rcases hr with (rfl | rfl | ⟨k, rfl⟩) | ⟨i, rfl⟩
  · simp [normLeft, Constraint.Holds, Constraint.value, SignTest.holds, Fin.sum_univ_add, hsu]
  · simp [normRight, Constraint.Holds, Constraint.value, SignTest.holds, Fin.sum_univ_add, hsv]
  · have he := congrFun (heu.trans hev.symm) k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at he
    simp [coordinate, Constraint.Holds, Constraint.value, SignTest.holds,
      Fin.sum_univ_add, mul_comm, ← he]
  · simp only [weight, Constraint.Holds, Constraint.value, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, zero_add]
    exact Fin.addCases (fun j => by simpa using hu j) (fun j => by simpa using hv j) i

theorem disjoint_of_misses {a : Cell d n} {b : Cell d m} (h : misses a b = true) :
    Disjoint a.points b.points := by
  rw [Set.disjoint_left]
  rintro p ⟨u, hu, hsu, heu⟩ ⟨v, hv, hsv, hev⟩
  exact Constraint.refutes_sound _ h (Fin.append u v)
    (constraints_hold (a := a) (b := b) hu hsu heu hv hsv hev)

def edge (e : Edge) : Cell 3 2 := closed ![e.1, e.2]

def halfEdge (e : Edge) : Cell 3 2 := ⟨![e.1, e.2], ![.positive, .nonnegative]⟩

def triangle (a b c : Point) : Cell 3 3 := closed ![a,b,c]

theorem edge_points (e : Edge) : (edge e).points = segment ℚ e.1 e.2 := by
  simp only [edge, closed_points, Matrix.range_cons_cons_empty, convexHull_pair]

theorem triangle_points (a b c : Point) :
    (triangle a b c).points = convexHull ℚ ({a,b,c} : Set Point) := by
  simp only [triangle, closed_points, Matrix.range_cons, Matrix.range_empty, singleton_union, insert_empty_eq]

theorem halfEdge_mem (e : Edge) {s : ℚ} (hs : s ∈ Ico 0 1) :
    (1-s) • e.1 + s • e.2 ∈ (halfEdge e).points := by
  refine ⟨![1-s,s], ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact sub_pos.mpr hs.2
    · exact hs.1
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two, halfEdge]

end Cell
end Submission.Lib.KirbyMovieChecks
