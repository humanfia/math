-- Adapted from: here:o018
import Submission.Lib.KirbyMovieChecks.Feasibility

namespace Submission.Lib.KirbyMovieChecks

open Set

abbrev Polyhedron (n : ℕ) := List (Constraint n)

namespace Polyhedron

variable {n : ℕ}

def points (p : Polyhedron n) : Set (Fin n → ℚ) := {x | ∀ r ∈ p, r.Holds x}

theorem points_append (p q : Polyhedron n) : points (p ++ q) = points p ∩ points q := by
  ext x
  simp [points, or_imp, forall_and]

/-- Project one variable using an equation with nonzero pivot. The equation
recovers the omitted coordinate, so every point in the computed projection lifts. -/
def projectEq (p : Polyhedron (n+1)) : Option (Polyhedron n) := do
  let r ← p.find? (fun r => decide (r.test = .zero ∧ r.coeff 0 ≠ 0))
  return p.map (fun s => s.eliminateUsing r)

theorem projectEq_correct {p : Polyhedron (n+1)} {q : Polyhedron n} (he : projectEq p = some q)
    (x : Fin n → ℚ) : x ∈ points q ↔ ∃ t, Fin.cons t x ∈ points p := by
  unfold projectEq at he
  cases hp : p.find? (fun r => decide (r.test = .zero ∧ r.coeff 0 ≠ 0)) with
  | none => rw [hp] at he; contradiction
  | some r =>
    rw [hp] at he
    change some _ = some q at he
    replace he := Option.some.inj he
    subst q
    have hr : r.test = .zero ∧ r.coeff 0 ≠ 0 := by simpa using List.find?_some hp
    have hm := List.mem_of_find?_eq_some hp
    constructor
    · intro hx
      let t := -r.tail.value x / r.coeff 0
      refine ⟨t, fun s hs => ?_⟩
      have h := hx (s.eliminateUsing r) (List.mem_map_of_mem hs)
      have hv : (s.eliminateUsing r).value x = s.value (Fin.cons t x) := by
        rw [Constraint.split_value]
        simp only [Constraint.value, Constraint.eliminateUsing, Constraint.tail,
          sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum,
          Fin.cons_zero, Fin.cons_succ, t]
        ring
      change s.test.holds _ at h ⊢
      rwa [← hv]
    · rintro ⟨t, ht⟩ _ hs
      obtain ⟨s, hsp, rfl⟩ := List.mem_map.mp hs
      have hz : r.value (Fin.cons t x) = 0 := by
        simpa [Constraint.Holds, hr.1, SignTest.holds] using ht r hm
      exact Constraint.eliminateUsing_holds hz hr.2 (ht s hsp)

/-- Project out the leading coordinates when their values are uniquely
determined by the equalities in the input. -/
def projectCoords (n : ℕ) : (k : ℕ) → Polyhedron (n+k) → Option (Polyhedron n)
  | 0, p => some p
  | k+1, p => (projectEq p).bind (projectCoords n k)

theorem projectCoords_correct {k : ℕ} {p : Polyhedron (n+k)} {q : Polyhedron n}
    (h : projectCoords n k p = some q) (x : Fin n → ℚ) :
    x ∈ points q ↔ ∃ y ∈ points p, ∀ i : Fin n, y (i.addNat k) = x i := by
  induction k with
  | zero =>
    have hp : p = q := Option.some.inj h
    subst p
    have hi (i : Fin n) : i.addNat 0 = i := Fin.ext (by simp)
    simp only [hi] 
    constructor
    · intro hx
      exact ⟨x, hx, fun i => rfl⟩
    · rintro ⟨y, hy, he⟩
      convert hy using 1
      exact funext fun i => (he i).symm
  | succ k ih =>
    obtain ⟨u, hpu, huq⟩ := Option.bind_eq_some_iff.mp h
    rw [ih huq]
    constructor
    · rintro ⟨y, hy, he⟩
      obtain ⟨t, ht⟩ := (projectEq_correct hpu y).mp hy
      refine ⟨Fin.cons t y, ht, fun i => ?_⟩
      have hi : i.addNat (k+1) = (i.addNat k).succ := Fin.ext (by simp [Nat.add_assoc])
      rw [hi, Fin.cons_succ, he]
    · rintro ⟨y, hy, he⟩
      refine ⟨fun i => y i.succ, (projectEq_correct hpu _).mpr ⟨y 0, ?_⟩, fun i => ?_⟩
      · change Fin.cons (y 0) (Fin.tail y) ∈ points p
        rwa [Fin.cons_self_tail]
      · exact he i

private def signed {n : ℕ} (r : Constraint n) (s : SignTest) (k : ℚ) : Constraint n :=
  ⟨s, k*r.offset, fun i => k*r.coeff i⟩

/-- The complement of a test is a union of one or two half-spaces. -/
def failures (r : Constraint n) : List (Constraint n) :=
  match r.test with
  | .positive => [signed r .nonnegative (-1)]
  | .nonnegative => [signed r .positive (-1)]
  | .zero => [signed r .positive 1, signed r .positive (-1)]

theorem failures_correct (r : Constraint n) (x : Fin n → ℚ) :
    (∃ s ∈ failures r, s.Holds x) ↔ ¬r.Holds x := by
  cases h : r.test <;>
    simp [failures, h, signed, Constraint.Holds, Constraint.value,
      SignTest.holds, Finset.sum_neg_distrib] <;> grind

/-- Partition the part of p that fails at least one row of q, stopping at
the first failed row. -/
def subtract (p : Polyhedron n) : Polyhedron n → List (Polyhedron n)
  | [] => []
  | r :: rs => (failures r).map (· :: p) ++ subtract (r :: p) rs

theorem subtract_correct (p q : Polyhedron n) (x : Fin n → ℚ) :
    (∃ v ∈ subtract p q, x ∈ points v) ↔ x ∈ points p ∧ x ∉ points q := by
  induction q generalizing p with
  | nil => simp [subtract, points]
  | cons r rs ih =>
    simp only [subtract, List.mem_append, List.mem_map, or_and_right,
      exists_or]
    simp only [← exists_and_right, ih]
    have h := failures_correct r x
    simp only [points, Set.mem_ofPred_eq, List.mem_cons, forall_eq_or_imp] at *
    grind

/-- Certify coverage of a rational polyhedron by a finite union, clipping only
against pieces that still meet it. -/
def covered (p : Polyhedron n) : List (Polyhedron n) → Bool
  | [] => Constraint.refutes p
  | q :: qs => Constraint.refutes p ||
      (if Constraint.refutes (p ++ q) then covered p qs
       else (subtract p q).all fun v => covered v qs)

theorem covered_sound {p : Polyhedron n} {qs : List (Polyhedron n)} (h : covered p qs = true)
    {x : Fin n → ℚ} (hx : x ∈ points p) : ∃ q ∈ qs, x ∈ points q := by
  induction qs generalizing p with
  | nil => exact False.elim (Constraint.refutes_sound p h x hx)
  | cons q qs ih =>
    simp only [covered, Bool.or_eq_true] at h
    rcases h with h | h
    · exact False.elim (Constraint.refutes_sound p h x hx)
    split at h
    next =>
      obtain ⟨u, hu, hxu⟩ := ih h hx
      exact ⟨u, List.mem_cons_of_mem _ hu, hxu⟩
    next =>
      by_cases hq : x ∈ points q
      · exact ⟨q, List.mem_cons_self, hq⟩
      obtain ⟨v, hv, hxv⟩ := (subtract_correct p q x).mpr ⟨hx, hq⟩
      obtain ⟨u, hu, hxu⟩ := ih (List.all_eq_true.mp h v hv) hxv
      exact ⟨u, List.mem_cons_of_mem _ hu, hxu⟩

end Polyhedron
end Submission.Lib.KirbyMovieChecks
