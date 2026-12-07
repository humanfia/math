import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Seed.Mandelbar.SecondIterate

-- v4.36 port: noncomputable section
noncomputable section


open Set Filter Topology Function
open LeanEval.ComplexAnalysis

namespace Submission.Obl.parabolic_basin_jordan_boundary

/-- The only new points in the closure of a sequence converging in finitely many
phases are the limits of those phases. -/
lemma closure_range_of_phase_tendsto {X : Type*} [TopologicalSpace X] [T2Space X]
    {p : ℕ} (hp : 0 < p) (u : ℕ → X) (a : Fin p → X)
    (ha : ∀ i : Fin p, Tendsto (fun n : ℕ => u (p * n + i)) atTop (𝓝 (a i))) :
    closure (range u) = range u ∪ range a := by
  let K : Set X := ⋃ i : Fin p, insert (a i) (range (fun n : ℕ => u (p * n + i)))
  have hK : IsCompact K := isCompact_iUnion fun i => (ha i).isCompact_insert_range
  have huK : range u ⊆ K := by
    rintro _ ⟨n, rfl⟩
    refine mem_iUnion.mpr ⟨⟨n % p, Nat.mod_lt n hp⟩, Or.inr ?_⟩
    exact ⟨n / p, congrArg u (Nat.div_add_mod n p)⟩
  apply Subset.antisymm
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (closure_minimal huK hK.isClosed hx)
    rcases hi with rfl | ⟨n, rfl⟩
    · exact Or.inr (mem_range_self i)
    · exact Or.inl (mem_range_self _)
  · rintro x (hx | ⟨i, rfl⟩)
    · exact subset_closure hx
    · exact mem_closure_of_tendsto (ha i) (Eventually.of_forall fun n => mem_range_self _)

/-- The marked five-cycle, without requiring that the period is exact. -/
def markedCycle (c z : ℂ) : Set ℂ := range (fun i : Fin 5 => (Tantibar c)^[i.val] z)

/-- The forward critical-value orbit. -/
def criticalTail (c : ℂ) : Set ℂ := range (fun n : ℕ => (Tantibar c)^[n] c)

lemma continuous_tantibar (c : ℂ) : Continuous (Tantibar c) :=
  (Complex.continuous_conj.pow 2).add continuous_const

lemma critical_tail_phase_tendsto {c z : ℂ}
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) (j : ℕ) :
    Tendsto (fun n : ℕ => (Tantibar c)^[5 * n + j] c) atTop
      (𝓝 ((Tantibar c)^[j] z)) := by
  convert (((continuous_tantibar c).iterate j).tendsto z).comp ht using 1
  ext n
  rw [Nat.add_comm, Function.iterate_add_apply]
  rfl

lemma closure_criticalTail {c z : ℂ}
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    closure (criticalTail c) = criticalTail c ∪ markedCycle c z :=
  closure_range_of_phase_tendsto (by norm_num : 0 < 5)
    (fun n : ℕ => (Tantibar c)^[n] c) (fun i : Fin 5 => (Tantibar c)^[i.val] z)
    (fun i => critical_tail_phase_tendsto ht i.val)

lemma isCompact_closure_criticalTail {c z : ℂ}
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    IsCompact (closure (criticalTail c)) := by
  let K : Set ℂ := ⋃ i : Fin 5,
    insert ((Tantibar c)^[i.val] z) (range (fun n : ℕ => (Tantibar c)^[5 * n + i.val] c))
  have hK : IsCompact K := isCompact_iUnion fun i =>
    (critical_tail_phase_tendsto ht i.val).isCompact_insert_range
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal ?_ hK.isClosed
  rintro _ ⟨n, rfl⟩
  refine mem_iUnion.mpr ⟨⟨n % 5, Nat.mod_lt n (by norm_num)⟩, Or.inr ?_⟩
  exact ⟨n / 5, congrArg (fun k => (Tantibar c)^[k] c) (Nat.div_add_mod n 5)⟩

lemma mem_mandelbar_of_critical_tail_tendsto {c z : ℂ}
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    c ∈ Mandelbar := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
    (isCompact_closure_criticalTail ht).isBounded
  refine ⟨max 0 M, ?_⟩
  intro n
  cases n with
  | zero => simp
  | succ n =>
      rw [Function.iterate_succ_apply]
      have hc : Tantibar c 0 = c := by simp [Tantibar]
      rw [hc]
      exact (hM _ (subset_closure (mem_range_self n))).trans (le_max_right _ _)

lemma norm_critical_orbit_le_two {c z : ℂ}
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) (n : ℕ) :
    ‖(Tantibar c)^[n] 0‖ ≤ 2 :=
  (Submission.Seed.Mandelbar.mem_mandelbar_iff c).mp
    (mem_mandelbar_of_critical_tail_tendsto ht) n

end Submission.Obl.parabolic_basin_jordan_boundary
