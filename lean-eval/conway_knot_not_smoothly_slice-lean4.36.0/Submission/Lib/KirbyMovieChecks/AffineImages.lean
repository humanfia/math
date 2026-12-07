-- Adapted from: here:o018
import Submission.Lib.KirbyMovieChecks.Polyhedra
import Submission.Lib.KirbyMovieChecks.Cells

namespace Submission.Lib.KirbyMovieChecks

open Set

variable {d n m : ℕ}

/-- The map from weights to the corresponding linear combination of a vertex table. -/
def weighted (v : Fin n → Fin d → ℚ) (w : Fin n → ℚ) : Fin d → ℚ :=
  ∑ i, w i • v i

def Constraint.pull (r : Constraint d) (v : Fin n → Fin d → ℚ) : Constraint n :=
  ⟨r.test, r.offset, fun i => ∑ j, r.coeff j * v i j⟩

theorem Constraint.pull_holds (r : Constraint d) (v : Fin n → Fin d → ℚ) (w : Fin n → ℚ) :
    (r.pull v).Holds w ↔ r.Holds (weighted v w) := by
  suffices (r.pull v).value w = r.value (weighted v w) by
    change r.test.holds ((r.pull v).value _) ↔ _
    rw [this]
    rfl
  simp only [pull, value, weighted, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, add_right_inj]
  rw [Finset.sum_comm]
  congr 1
  ext j
  exact Finset.sum_congr rfl (fun i _ => by ring)

namespace Polyhedron

def preimage (v : Fin n → Fin d → ℚ) (p : Polyhedron d) : Polyhedron n := p.map (·.pull v)

theorem preimage_points (v : Fin n → Fin d → ℚ) (p : Polyhedron d) :
    points (preimage v p) = weighted v ⁻¹' points p := by
  ext x
  simp [preimage, points, Constraint.pull_holds]

private def appendCoeffs (a : Fin n → ℚ) (b : Fin d → ℚ) (i : Fin (d+n)) : ℚ :=
  Fin.append a b (i.cast (Nat.add_comm _ _))

private theorem appendCoeffs_tail (a : Fin n → ℚ) (b : Fin d → ℚ) (i : Fin d) :
    appendCoeffs a b (i.addNat n) = b i := by
  unfold appendCoeffs
  have he : Fin.cast (Nat.add_comm d n) (i.addNat n) = Fin.natAdd n i := Fin.ext (by simp)
  rw [he, Fin.append_right]

private def prefixCoords (y : Fin (d+n) → ℚ) (i : Fin n) :=
  y ((i.castAdd d).cast (Nat.add_comm _ _))

private def suffixCoords (y : Fin (d+n) → ℚ) (i : Fin d) := y (i.addNat n)

private theorem sum_appendCoeffs (a : Fin n → ℚ) (b : Fin d → ℚ) (y : Fin (d+n) → ℚ) :
    ∑ i, appendCoeffs a b i * y i =
      (∑ i, a i * prefixCoords y i) + ∑ j, b j * suffixCoords y j := by
  rw [← Equiv.sum_comp (finCongr (Nat.add_comm n d))]
  simp only [Fin.sum_univ_add, appendCoeffs, finCongr_apply, Fin.cast_cast, Fin.cast_refl, id_eq,
    Fin.append_left, Fin.append_right, prefixCoords, suffixCoords]
  simp

private def liftRow {d : ℕ} (r : Constraint n) : Constraint (d+n) :=
  ⟨r.test, r.offset, appendCoeffs r.coeff (fun _ => 0)⟩

private def imageRow (v : Fin n → Fin d → ℚ) (j : Fin d) : Constraint (d+n) :=
  ⟨.zero, 0, appendCoeffs (fun i => v i j) (fun k => if k = j then -1 else 0)⟩

/-- Eliminate the weights in the graph of the map restricted to p. The projection
succeeds when the equations determine the weights from the ambient coordinates. -/
def imagePoly (v : Fin n → Fin d → ℚ) (p : Polyhedron n) : Option (Polyhedron d) :=
  projectCoords d n ((List.finRange d).map (imageRow v) ++ p.map liftRow)

theorem imagePoly_correct {v : Fin n → Fin d → ℚ} {p : Polyhedron n} {q : Polyhedron d}
    (h : imagePoly v p = some q) : points q = weighted v '' points p := by
  have hrow (y : Fin (d+n) → ℚ) :
      y ∈ points ((List.finRange d).map (imageRow v) ++ p.map liftRow) ↔
      weighted v (prefixCoords y) = suffixCoords y ∧ prefixCoords y ∈ points p := by
    rw [points_append]
    simp only [mem_inter_iff, points, mem_ofPred_eq, List.forall_mem_map, List.mem_finRange, true_implies]
    congr! 1
    · rw [funext_iff]
      apply forall_congr'
      intro j
      simp only [imageRow, Constraint.Holds, SignTest.holds, Constraint.value, sum_appendCoeffs,
        weighted, ite_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, zero_add, zero_mul, neg_one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp [mul_comm, add_neg_eq_zero]
    · simp [liftRow, Constraint.Holds, Constraint.value, sum_appendCoeffs]
  ext x
  rw [projectCoords_correct h x]
  constructor
  · rintro ⟨y, hy, he⟩
    obtain ⟨hey, hpy⟩ := (hrow y).mp hy
    exact ⟨prefixCoords y, hpy, hey.trans (funext he)⟩
  · rintro ⟨w, hw, rfl⟩
    let y := appendCoeffs w (weighted v w)
    have hy : prefixCoords y = w := by
      ext i
      simp [prefixCoords, y, appendCoeffs]
    have he (i : Fin d) : suffixCoords y i = weighted v w i := appendCoeffs_tail _ _ _
    exact ⟨y, (hrow y).mpr ⟨by rw [hy, funext he], hy ▸ hw⟩, he⟩

end Polyhedron

namespace Cell

def weights (a : Cell d n) : Polyhedron n :=
  ⟨.zero, -1, fun _ => 1⟩ ::
    (List.finRange n).map (fun i => ⟨a.test i, 0, fun j => if j = i then 1 else 0⟩)

theorem weights_spec (a : Cell d n) (w : Fin n → ℚ) :
    w ∈ Polyhedron.points a.weights ↔ (∀ i, (a.test i).holds (w i)) ∧ ∑ i, w i = 1 := by
  simp [Polyhedron.points, weights, Constraint.Holds, Constraint.value, SignTest.holds, ite_mul,
    add_comm (-1 : ℚ), ← sub_eq_add_neg, sub_eq_zero, and_comm]

def poly (a : Cell d n) := Polyhedron.imagePoly a.vertex a.weights

theorem poly_correct {a : Cell d n} {p : Polyhedron d} (hp : a.poly = some p) :
    Polyhedron.points p = a.points := by
  rw [Polyhedron.imagePoly_correct hp]
  ext x
  simp [points, weights_spec, weighted, and_assoc]

end Cell

abbrev Region (d : ℕ) := List (Polyhedron d)

namespace Region

def points (r : Region d) : Set (Fin d → ℚ) := {x | ∃ p ∈ r, x ∈ Polyhedron.points p}

def subsetTest (r s : Region d) := r.all fun p => Polyhedron.covered p s

theorem subset_of_test {r s : Region d} (h : subsetTest r s = true) : points r ⊆ points s := by
  rintro x ⟨p, hp, hx⟩
  exact Polyhedron.covered_sound (List.all_eq_true.mp h p hp) hx

def equalTest (r s : Region d) := subsetTest r s && subsetTest s r

theorem eq_of_test {r s : Region d} (h : equalTest r s = true) : points r = points s := by
  have h' : subsetTest r s = true ∧ subsetTest s r = true := by simpa [equalTest] using h
  exact Set.Subset.antisymm (subset_of_test h'.1) (subset_of_test h'.2)

end Region
end Submission.Lib.KirbyMovieChecks
