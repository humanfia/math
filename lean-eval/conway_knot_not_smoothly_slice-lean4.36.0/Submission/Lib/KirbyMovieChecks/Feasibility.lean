-- Adapted from: here:o018
import Mathlib

namespace Submission.Lib.KirbyMovieChecks

/-- Relations on rational affine forms, with zero on the right. -/
inductive SignTest | zero | nonnegative | positive
  deriving DecidableEq

def SignTest.holds : SignTest → ℚ → Prop
  | .zero, y => y = 0
  | .nonnegative, y => 0 ≤ y
  | .positive, y => 0 < y

scoped instance (s : SignTest) (y : ℚ) : Decidable (s.holds y) := by
  cases s <;> unfold SignTest.holds <;> infer_instance

structure Constraint (n : ℕ) where
  test : SignTest
  offset : ℚ
  coeff : Fin n → ℚ

namespace Constraint

def value {n : ℕ} (r : Constraint n) (x : Fin n → ℚ) : ℚ :=
  r.offset + ∑ i, r.coeff i * x i

def Holds {n : ℕ} (r : Constraint n) (x : Fin n → ℚ) : Prop := r.test.holds (r.value x)

def tail {n : ℕ} (r : Constraint (n+1)) : Constraint n := ⟨r.test, r.offset, fun i => r.coeff i.succ⟩

theorem split_value {n : ℕ} (r : Constraint (n+1)) (x : Fin (n+1) → ℚ) :
    r.value x = r.coeff 0 * x 0 + r.tail.value (fun i => x i.succ) := by
  simp [value, tail, Fin.sum_univ_succ, add_left_comm]

/-- When the pivot vanishes, subtracting a multiple of it preserves each test. -/
def eliminateUsing {n : ℕ} (r p : Constraint (n+1)) : Constraint n :=
  let k := r.coeff 0 / p.coeff 0
  ⟨r.test, r.offset - k * p.offset, fun i => r.coeff i.succ - k * p.coeff i.succ⟩

theorem eliminateUsing_holds {n : ℕ} {r p : Constraint (n+1)} {x : Fin (n+1) → ℚ}
    (hp : p.value x = 0) (hc : p.coeff 0 ≠ 0) (hr : r.Holds x) :
    (r.eliminateUsing p).Holds (fun i => x i.succ) := by
  have hv : (r.eliminateUsing p).value (fun i => x i.succ) = r.value x := by
    rw [split_value p] at hp
    rw [split_value r]
    simp only [eliminateUsing, value, tail, sub_mul, Finset.sum_sub_distrib, mul_assoc,
      ← Finset.mul_sum] at hp ⊢
    field_simp [hc]
    linear_combination -r.coeff 0 * hp
  change r.test.holds ((r.eliminateUsing p).value _)
  rwa [hv]

private def boundTest (a b : SignTest) :=
  if a = .positive ∨ b = .positive then SignTest.positive else SignTest.nonnegative

/-- Combine a lower and an upper bound, using positive factors to cancel the first variable. -/
def combine {n : ℕ} (lo hi : Constraint (n+1)) : Constraint n :=
  ⟨boundTest lo.test hi.test,
   -hi.coeff 0 * lo.offset + lo.coeff 0 * hi.offset,
   fun i => -hi.coeff 0 * lo.coeff i.succ + lo.coeff 0 * hi.coeff i.succ⟩

theorem combine_holds {n : ℕ} {lo hi : Constraint (n+1)} {x : Fin (n+1) → ℚ}
    (hl : 0 < lo.coeff 0) (hh : hi.coeff 0 < 0) (hlo : lo.Holds x) (hhi : hi.Holds x) :
    (lo.combine hi).Holds (fun i => x i.succ) := by
  have hv : (lo.combine hi).value (fun i => x i.succ) =
      -(hi.coeff 0) * lo.value x + lo.coeff 0 * hi.value x := by
    rw [split_value lo, split_value hi]
    simp only [combine, value, tail, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  simp only [Holds] at hlo hhi ⊢
  rw [hv]
  cases hs : lo.test <;> cases ht : hi.test <;>
    simp_all [combine, boundTest, SignTest.holds, neg_mul] <;> nlinarith

/-- Project linear equalities and inequalities along the first coordinate. -/
def project {n : ℕ} (rs : List (Constraint (n+1))) : List (Constraint n) :=
  match rs.find? (fun p => decide (p.test = .zero ∧ p.coeff 0 ≠ 0)) with
  | some p => rs.map (fun r => r.eliminateUsing p)
  | none =>
    ((rs.filter (fun r => decide (r.coeff 0 = 0))).map tail) ++
    (rs.filter (fun r => decide (0 < r.coeff 0))).flatMap (fun lo =>
      (rs.filter (fun r => decide (r.coeff 0 < 0))).map (fun hi => lo.combine hi))

theorem project_holds {n : ℕ} {rs : List (Constraint (n+1))} {x : Fin (n+1) → ℚ}
    (hx : ∀ r ∈ rs, r.Holds x) : ∀ t ∈ project rs, t.Holds (fun i => x i.succ) := by
  intro t ht
  unfold project at ht
  split at ht
  next p hp =>
    have ha : p.test = .zero ∧ p.coeff 0 ≠ 0 := by
      simpa using List.find?_some hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
    apply eliminateUsing_holds (p := p) ?_ ha.2 (hx r hr)
    have h := hx p (List.mem_of_find?_eq_some hp)
    simpa [Holds, ha.1, SignTest.holds] using h
  next =>
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
      obtain ⟨hm, hc⟩ := List.mem_filter.mp hr
      have hv := split_value r x
      simpa [Holds, hv, of_decide_eq_true hc, tail] using hx r hm
    · obtain ⟨lo, hlo, h⟩ := List.mem_flatMap.mp ht
      obtain ⟨hi, hhi, rfl⟩ := List.mem_map.mp h
      obtain ⟨hm, hc⟩ := List.mem_filter.mp hlo
      obtain ⟨hm', hc'⟩ := List.mem_filter.mp hhi
      exact combine_holds (of_decide_eq_true hc) (of_decide_eq_true hc') (hx lo hm) (hx hi hm')

/-- A successful refutation excludes all rational assignments, including boundary points
when all input inequalities are weak. -/
def refutes : {n : ℕ} → List (Constraint n) → Bool
  | 0, rs => rs.any fun r => !decide (r.test.holds r.offset)
  | _+1, rs => refutes (project rs)

theorem refutes_sound {n : ℕ} (rs : List (Constraint n)) (hr : refutes rs = true)
    (x : Fin n → ℚ) (hx : ∀ r ∈ rs, r.Holds x) : False := by
  induction n with
  | zero =>
    obtain ⟨r, h, hf⟩ := List.any_eq_true.mp hr
    have := hx r h
    simp only [Holds, value, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at this
    simp [this] at hf
  | succ n ih => exact ih (project rs) hr (fun i => x i.succ) (project_holds hx)

end Constraint
end Submission.Lib.KirbyMovieChecks
