import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.CoefficientClasses
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.RetainedClassTest
import Submission.Obl.br3_forced_root_gap_rate_improvement.Model

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut

open scoped BigOperators Classical

namespace GreedyCoefficientClasses

variable {n nm ng : ℕ} {V X : Fin n → E2} {co : Fin n → ℂ}
  {ε ℓ γ H ξ : ℝ}
  (M : GreedyCoefficientClasses V X co Finset.univ ε ℓ γ H ξ nm ng)

/-- The assigned mesh depths lie in the original finite depth range. -/
theorem assignment_depths (i : Fin n) :
    (M.assignment (M.massTag i) i).2.1 ≤ (M.assignment (M.massTag i) i).2.2 ∧
      (M.assignment (M.massTag i) i).2.2 ≤ ⌊H / ξ⌋₊ := by
  have hm := (M.menu (M.massTag i) i (by simp)).1
  simp only [meshMenu, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hm
  exact ⟨hm.2.1, by omega⟩

/-- Assigned depths and the alignment mark have a fixed alphabet before
any numerical fiber subdivision or coefficient winner is selected. -/
noncomputable def assignedGeometryTag {Hbar : ℝ} (hHbar : H ≤ Hbar) (hξ : 0 < ξ)
    (far : Fin n → Bool) (i : Fin n) :
    (Fin (⌊Hbar / ξ⌋₊ + 1) × Fin (⌊Hbar / ξ⌋₊ + 1)) × Bool :=
  let hi := M.assignment_depths i
  let hbound := hi.2.trans (Nat.floor_mono (div_le_div_of_nonneg_right hHbar hξ.le))
  ((⟨(M.assignment (M.massTag i) i).2.1, Nat.lt_succ_of_le (hi.1.trans hbound)⟩,
    ⟨(M.assignment (M.massTag i) i).2.2, Nat.lt_succ_of_le hbound⟩), far i)

/-- Actual assigned apertures are chosen once per original coefficient
mass class. The optional label completes the map outside that class,
including empty classes, before any winner or retained subset is chosen. -/
theorem exists_assignment_apertures (hH : 0 ≤ H) (hξ : 0 < ξ) (a : Fin nm) :
    ∃ (k : ℕ) (assign : Fin n → Option (Fin k)) (cap : Option (Fin k) → Aperture),
      (∀ j, 0 ≤ (cap j).b ∧ (cap j).b ≤ (cap j).a ∧ (cap j).a ≤ H) ∧
      (∀ i, M.massTag i = a →
        (cap (assign i)).b = (((M.assignment a i).2.1 : ℕ) : ℝ) * ξ ∧
        (cap (assign i)).a = (((M.assignment a i).2.2 : ℕ) : ℝ) * ξ ∧
        InRect (cap (assign i)).U (cap (assign i)).z
          (ε ^ (cap (assign i)).b) (ε ^ (cap (assign i)).a) (V i) ∧
        InRect (cap (assign i)).U (cap (assign i)).w
          (ε ^ (cap (assign i)).b) (ε ^ (cap (assign i)).a) (X i)) ∧
      (∀ i i', M.massTag i = a → M.massTag i' = a →
        (assign i = assign i' ↔ M.assignment a i = M.assignment a i')) := by
  let pop := Finset.univ.filter (fun i => M.massTag i = a)
  obtain ⟨k, key, U, z, w, b, d, hinj, hcover, hshape, hgeom, hweight⟩ :=
    exists_geometric_key_family hH hξ pop pop (M.assignment a)
      (fun i hi => M.menu a i hi)
  let assign : Fin n → Option (Fin k) := fun i =>
    if h : ∃ j, key j = M.assignment a i then some (Classical.choose h) else none
  let cap : Option (Fin k) → Aperture := fun j => match j with
    | none => ⟨0, LinearIsometry.id, 0, 0, 0, 0⟩
    | some j => ⟨0, U j, z j, w j, b j, d j⟩
  have hindex (i : Fin n) (hi : M.massTag i = a) :
      ∃ j, assign i = some j ∧ key j = M.assignment a i := by
    have he := hcover i (by simp [pop, hi])
    exact ⟨Classical.choose he, dif_pos he, Classical.choose_spec he⟩
  refine ⟨k, assign, cap, ?_, ?_, ?_⟩
  · intro j
    cases j with
    | none => exact ⟨le_rfl, le_rfl, hH⟩
    | some j => exact hshape j
  · intro i hi
    obtain ⟨j, hij, hkey⟩ := hindex i hi
    rw [hij]
    have hw0 := hweight 0 j
    have hw1 := hweight 1 j
    have hb : b j = (((key j).2.1 : ℕ) : ℝ) * ξ := by
      dsimp only [apWeight, keyWeight] at hw1
      linarith
    have hd : d j = (((key j).2.2 : ℕ) : ℝ) * ξ := by
      dsimp only [apWeight, keyWeight] at hw0
      rw [hb] at hw0
      linarith
    refine ⟨?_, ?_, ?_⟩
    · change b j = _
      rw [hb, hkey]
    · change d j = _
      rw [hd, hkey]
    · exact hgeom i (by simp [pop, hi]) j hkey.symm
  · intro i i' hi hi'
    obtain ⟨j, hj, hkey⟩ := hindex i hi
    obtain ⟨j', hj', hkey'⟩ := hindex i' hi'
    rw [hj, hj', Option.some.injEq]
    constructor
    · intro h
      rw [← hkey, ← hkey', h]
    · intro h
      apply hinj
      exact hkey.trans (h.trans hkey'.symm)

/-- An encoded assigned fiber of a whole greedy class is exactly the
ORIGINAL mass-class assigned fiber, including every member removed by
later geometric marks or numerical preparation. -/
theorem whole_assignment_fiber_eq {k : ℕ} (assign : Fin n → Option (Fin k))
    (a : Fin nm)
    (hassign : ∀ i i', M.massTag i = a → M.massTag i' = a →
      (assign i = assign i' ↔ M.assignment a i = M.assignment a i'))
    (b : Fin ng) (i : Fin n) (hi : i ∈ M.whole (a, b)) :
    (M.whole (a, b)).filter (fun i' => assign i' = assign i) =
      (M.source (a, b)).filter (fun i' => M.assignment a i' = M.assignment a i) := by
  have hia : M.massTag i = a := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
  have hfib := (M.fiber a b i hi).1
  ext i'
  constructor
  · intro h
    obtain ⟨hwhole, hidx⟩ := Finset.mem_filter.mp h
    have hs := (Finset.mem_filter.mp hwhole).1
    exact Finset.mem_filter.mpr ⟨hs,
      (hassign i' i (Finset.mem_filter.mp hs).2 hia).mp hidx⟩
  · intro h
    obtain ⟨hs, hkey⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨hfib (Finset.mem_filter.mpr ⟨hs, hkey⟩),
      (hassign i' i (Finset.mem_filter.mp hs).2 hia).mpr hkey⟩

end GreedyCoefficientClasses

end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut
