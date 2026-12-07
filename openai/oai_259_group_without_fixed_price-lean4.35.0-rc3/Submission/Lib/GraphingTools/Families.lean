/-
Adapted from: here:o002

Original graphing infrastructure developed in this workspace.
-/

import Submission.Lib.GraphingTools.Partial

/-! Countable graphing families and measurable partitions of their domains. -/

namespace Submission.Lib.GraphingTools

open MeasureTheory Set
open scoped ENNReal

namespace Families

variable {X I : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Pad a family along an injection into the natural numbers. -/
noncomputable def reindex (e : I ↪ ℕ) (E : I → FixedPrice.PartialPMPBij μ) :
    FixedPrice.Graphing μ :=
  Function.extend e E (fun _ => Partial.empty μ)

@[simp] theorem reindex_apply (e : I ↪ ℕ) (E : I → FixedPrice.PartialPMPBij μ) (i : I) :
    reindex e E (e i) = E i :=
  e.injective.extend_apply _ _ _

theorem reindex_apply_of_not_mem (e : I ↪ ℕ) (E : I → FixedPrice.PartialPMPBij μ)
    {n : ℕ} (hn : ¬∃ i, e i = n) : reindex e E n = Partial.empty μ :=
  Function.extend_apply' _ _ _ hn

theorem step_reindex (e : I ↪ ℕ) (E : I → FixedPrice.PartialPMPBij μ) (x y : X) :
    FixedPrice.Graphing.Step (reindex e E) x y ↔
      ∃ i : I, x ∈ (E i).dom ∧ (E i).toFun x = y := by
  constructor
  · rintro ⟨n, hn, hxy⟩
    by_cases he : ∃ i, e i = n
    · rcases he with ⟨i, rfl⟩
      exact ⟨i, by simpa using hn, by simpa using hxy⟩
    · rw [reindex_apply_of_not_mem e E he] at hn
      exact False.elim hn
  · rintro ⟨i, hi, hxy⟩
    exact ⟨e i, by simpa using hi, by simpa using hxy⟩

theorem cost_reindex (e : I ↪ ℕ) (E : I → FixedPrice.PartialPMPBij μ) :
    FixedPrice.Graphing.cost (reindex e E) = ∑' i, μ (E i).dom := by
  unfold FixedPrice.Graphing.cost
  calc
    (∑' n, μ (reindex e E n).dom) =
        ∑' n, Function.extend e (fun i => μ (E i).dom) 0 n := by
      apply tsum_congr
      intro n
      by_cases he : ∃ i, e i = n
      · rcases he with ⟨i, rfl⟩
        rw [reindex_apply, e.injective.extend_apply]
      · rw [reindex_apply_of_not_mem e E he, Function.extend_apply' _ _ _ he]
        simp
    _ = ∑' i, μ (E i).dom := tsum_extend_zero e.injective _

/-- Turn any countable family into a graphing. -/
noncomputable def ofCountable [Countable I] (E : I → FixedPrice.PartialPMPBij μ) :
    FixedPrice.Graphing μ := by
  letI := Encodable.ofCountable I
  exact reindex ⟨Encodable.encode, Encodable.encode_injective⟩ E

theorem step_ofCountable [Countable I] (E : I → FixedPrice.PartialPMPBij μ) (x y : X) :
    FixedPrice.Graphing.Step (ofCountable E) x y ↔
      ∃ i : I, x ∈ (E i).dom ∧ (E i).toFun x = y := by
  exact step_reindex _ _ _ _

theorem cost_ofCountable [Countable I] (E : I → FixedPrice.PartialPMPBij μ) :
    FixedPrice.Graphing.cost (ofCountable E) = ∑' i, μ (E i).dom := by
  exact cost_reindex _ _

theorem forall_reindex (e : I ↪ ℕ) (E : I → FixedPrice.PartialPMPBij μ)
    (P : FixedPrice.PartialPMPBij μ → Prop) (hE : ∀ i, P (E i))
    (hEmpty : P (Partial.empty μ)) (n : ℕ) : P (reindex e E n) := by
  by_cases he : ∃ i, e i = n
  · obtain ⟨i, rfl⟩ := he
    rw [reindex_apply]
    exact hE i
  · rw [reindex_apply_of_not_mem e E he]
    exact hEmpty

theorem forall_ofCountable [Countable I] (E : I → FixedPrice.PartialPMPBij μ)
    (P : FixedPrice.PartialPMPBij μ → Prop) (hE : ∀ i, P (E i))
    (hEmpty : P (Partial.empty μ)) (n : ℕ) : P (ofCountable E n) :=
  forall_reindex _ _ P hE hEmpty n

/-- Split the domain of each edge map into a countable measurable family. -/
noncomputable def split [Countable I] (E : FixedPrice.Graphing μ)
    (s : ℕ → I → Set X) (hs : ∀ n i, MeasurableSet (s n i)) : FixedPrice.Graphing μ :=
  ofCountable (fun p : ℕ × I => Partial.restrict (E p.1) (s p.1 p.2) (hs p.1 p.2))

theorem step_split [Countable I] (E : FixedPrice.Graphing μ)
    (s : ℕ → I → Set X) (hs : ∀ n i, MeasurableSet (s n i))
    (hcover : ∀ n, (E n).dom ⊆ ⋃ i, s n i) (x y : X) :
    FixedPrice.Graphing.Step (split E s hs) x y ↔ FixedPrice.Graphing.Step E x y := by
  rw [split, step_ofCountable]
  constructor
  · rintro ⟨⟨n, i⟩, hx, hxy⟩
    exact ⟨n, hx.1, hxy⟩
  · rintro ⟨n, hx, hxy⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover n hx)
    exact ⟨(n, i), ⟨hx, hi⟩, hxy⟩

theorem cost_split [Countable I] (E : FixedPrice.Graphing μ)
    (s : ℕ → I → Set X) (hs : ∀ n i, MeasurableSet (s n i))
    (hdisj : ∀ n, Pairwise (fun i j => Disjoint (s n i) (s n j)))
    (hcover : ∀ n, (E n).dom ⊆ ⋃ i, s n i) :
    FixedPrice.Graphing.cost (split E s hs) = FixedPrice.Graphing.cost E := by
  rw [split, cost_ofCountable, ENNReal.tsum_prod']
  unfold FixedPrice.Graphing.cost
  apply tsum_congr
  intro n
  have hd : Pairwise (fun i j => Disjoint ((E n).dom ∩ s n i)
      ((E n).dom ∩ s n j)) := by
    intro i j hij
    exact (hdisj n hij).mono inter_subset_right inter_subset_right
  have hu : (⋃ i, (E n).dom ∩ s n i) = (E n).dom := by
    ext x
    simp only [mem_iUnion, mem_inter_iff]
    exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover n hx)
      exact ⟨i, hx, hi⟩⟩
  simpa only [Partial.restrict_dom, hu] using
    (measure_iUnion hd (fun i => (E n).measurableSet_dom.inter (hs n i))).symm

end Families

end Submission.Lib.GraphingTools
