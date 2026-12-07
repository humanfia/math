import Mathlib

namespace Submission.Obl.RankMarkedCut

variable {D : Type*}

/-- The first `k` darts encountered from `a` in the successor order. -/
def orbit (ρ : Equiv.Perm D) (a : D) (k : ℕ) : List D :=
  (List.range k).map (fun j => (ρ ^ j) a)

@[simp] theorem length_orbit (ρ : Equiv.Perm D) (a : D) (k : ℕ) :
    (orbit ρ a k).length = k := by simp [orbit]

@[simp] theorem getElem_orbit (ρ : Equiv.Perm D) (a : D) (k j : ℕ) (hj : j < k) :
    (orbit ρ a k)[j]'(by simpa using hj) = (ρ ^ j) a := by simp [orbit]

/-- The one-step port identity determines all cyclic advances. -/
theorem rotate_eq_map_pow (L : List D) (ρ : Equiv.Perm D)
    (hs : L.rotate 1 = L.map ρ) (j : ℕ) :
    L.rotate j = L.map (ρ ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← List.rotate_rotate L j 1, ih, ← List.map_rotate, hs, List.map_map]
    congr 1

/-- In a port list starting at `a`, the `j`th entry is the `j`th successor. -/
theorem getElem_eq_pow_of_head (L : List D) (ρ : Equiv.Perm D)
    (hs : L.rotate 1 = L.map ρ) (a : D) (ha : L.head? = some a)
    (j : ℕ) (hj : j < L.length) : L[j] = (ρ ^ j) a := by
  have hh := congrArg List.head? (rotate_eq_map_pow L ρ hs j)
  simpa [List.head?_rotate hj, List.head?_map, ha, List.getElem?_eq_getElem hj] using hh

/-- A rotation retains the successor order. -/
theorem rotate_successor (L : List D) (ρ : Equiv.Perm D)
    (hs : L.rotate 1 = L.map ρ) (j : ℕ) :
    (L.rotate j).rotate 1 = (L.rotate j).map ρ := by
  rw [List.rotate_rotate, Nat.add_comm j 1, ← List.rotate_rotate, hs, ← List.map_rotate]

/-- Every port gives a cyclic enumeration of the entire port list. -/
theorem orbit_eq_rotate (L : List D) (ρ : Equiv.Perm D)
    (hs : L.rotate 1 = L.map ρ) {a : D} (ha : a ∈ L) :
    ∃ j, j < L.length ∧ orbit ρ a L.length = L.rotate j := by
  obtain ⟨j, hj, hja⟩ := List.mem_iff_getElem.mp ha
  refine ⟨j, hj, ?_⟩
  have hh : (L.rotate j).head? = some a := by
    rw [List.head?_rotate hj, List.getElem?_eq_getElem hj, hja]
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    rw [getElem_orbit ρ a L.length i (by simpa using hi)]
    exact (getElem_eq_pow_of_head (L.rotate j) ρ (rotate_successor L ρ hs j) a hh i hi').symm

/-- Advancing the initial dart removes the first entry from an orbit. -/
theorem orbit_succ (ρ : Equiv.Perm D) (a : D) (k : ℕ) :
    orbit ρ a (k + 1) = a :: orbit ρ (ρ a) k := by
  simp [orbit, List.range_succ_eq_map, List.map_map, Function.comp_def,
    pow_succ, Equiv.Perm.mul_apply]

/-- A successor of a port still belongs to the same port list. -/
theorem successor_mem (L : List D) (ρ : Equiv.Perm D)
    (hs : L.rotate 1 = L.map ρ) {a : D} (ha : a ∈ L) : ρ a ∈ L := by
  have hm : ρ a ∈ L.map ρ := List.mem_map.mpr ⟨a, ha, rfl⟩
  rw [← hs] at hm
  exact List.mem_rotate.mp hm

end Submission.Obl.RankMarkedCut
