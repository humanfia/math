import Submission.Obl.k4_matched_pair_representative_realization.FormatOps
import Submission.Lib.K4RepresentativeAssembly.SourceAssignments

/-!
Source sections frozen at a common time in each world and block. The selected
bin is a constant of the old source, so taking these sections introduces no
analytic predicate into the final trajectory assignment.
-/

namespace Submission.Obl.k4_matched_pair_representative_realization

open Set MeasureTheory
open Submission.Obl.k4_quadratic_atlas_normalization

variable {X K β : Type*} {m : ℕ}

noncomputable def frozenSources (S : Fin m → Set (X × ℝ))
    (packet : Fin m → K) (time : K → ℝ) (tag : Fin m → Option β) (b : β) : Set X := by
  classical
  exact ⋃ s, if tag s = some b then {l | (l, time (packet s)) ∈ S s} else ∅

lemma mem_frozenSources (S : Fin m → Set (X × ℝ))
    (packet : Fin m → K) (time : K → ℝ) (tag : Fin m → Option β) (b : β) (l : X) :
    l ∈ frozenSources S packet time tag b ↔
      ∃ s, tag s = some b ∧ (l, time (packet s)) ∈ S s := by
  classical
  simp [frozenSources]

lemma measurableSet_frozenSources [MeasurableSpace X]
    (S : Fin m → Set (X × ℝ)) (hS : ∀ s, MeasurableSet (S s))
    (packet : Fin m → K) (time : K → ℝ) (tag : Fin m → Option β) (b : β) :
    MeasurableSet (frozenSources S packet time tag b) := by
  classical
  apply MeasurableSet.iUnion
  intro s
  split_ifs
  · exact (hS s).preimage (measurable_id.prodMk measurable_const)
  · exact MeasurableSet.empty

/-- All labels in the same world and block use the same source time, including
labels with different frames. Original source disjointness therefore persists. -/
lemma frozenSources_disjoint (S : Fin m → Set (X × ℝ))
    (packet : Fin m → K) (time : K → ℝ) (tag : Fin m → Option β)
    (outPacket : β → K)
    (htag : ∀ s b, tag s = some b → packet s = outPacket b)
    (hS : ∀ s t, s ≠ t → packet s = packet t → Disjoint (S s) (S t))
    {b b' : β} (hne : b ≠ b') (hpacket : outPacket b = outPacket b') :
    Disjoint (frozenSources S packet time tag b) (frozenSources S packet time tag b') := by
  classical
  apply Set.disjoint_left.mpr
  intro l hl hl'
  obtain ⟨s, hs, hls⟩ := (mem_frozenSources S packet time tag b l).mp hl
  obtain ⟨t, ht, hlt⟩ := (mem_frozenSources S packet time tag b' l).mp hl'
  have hp : packet s = packet t := (htag s b hs).trans (hpacket.trans (htag t b' ht).symm)
  by_cases hst : s = t
  · subst t
    exact hne (Option.some.inj (hs.symm.trans ht))
  · rw [← hp] at hlt
    exact Set.disjoint_left.mp (hS s t hst hp) hls hlt

/-- The only atoms of a frozen union are those of the original source sections. -/
lemma fmt_frozenSources {H : ℝ} {D : ℕ}
    (S : Fin m → Set ((ℕ × (Fin 6 → ℝ)) × ℝ))
    (packet : Fin m → K) (time : K → ℝ) (tag : Fin m → Option β)
    (hH : 0 ≤ H)
    (hS : ∀ s i, fmt 7 H D
      {r : Fin 7 → ℝ | ((i, fun z : Fin 6 => r z.castSucc), r 6) ∈ S s})
    (b : β) (i : ℕ) :
    fmt 6 ((m : ℝ) * H) D
      {r : Fin 6 → ℝ | (i, r) ∈ frozenSources S packet time tag b} := by
  classical
  let S' : Fin m → Set (Fin 6 → ℝ) :=
    fun s => {r | ((i, r), time (packet s)) ∈ S s}
  have hS' (s : Fin m) : fmt 6 H D (S' s) := by
    have h := fmt_section (hS s i) (time (packet s))
    simpa only [S', Set.mem_setOf_eq, Fin.snoc_castSucc,
      show (6 : Fin 7) = Fin.last 6 from rfl, Fin.snoc_last] using h
  have hh := Submission.Lib.K4RepresentativeAssembly.fmt_selected_iUnion
    S' tag (some b) hH hS'
  have heq : {r : Fin 6 → ℝ | (i, r) ∈ frozenSources S packet time tag b} =
      ⋃ s, if tag s = some b then S' s else ∅ := by
    ext r
    simp [frozenSources, S']
  rw [heq]
  exact hh

end Submission.Obl.k4_matched_pair_representative_realization
