import Mathlib

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Set Filter Topology

noncomputable section

/-- The size of a finite real fibre is the length of any strictly ordered
exhaustive list of its points. -/
theorem ncard_of_ordered_exhaustive_list {s : Set ℝ} {n : ℕ}
    (r : Fin n → ℝ) (hr : StrictMono r)
    (hs : ∀ t, t ∈ s ↔ ∃ i, r i = t) : s.ncard = n := by
  have heq : s = Set.range r := by
    ext t
    exact hs t
  rw [heq, Set.ncard_range_of_injective hr.injective]
  simp

/-- Locally exhaustive finite real sheets have a locally constant number of
points, without any connectedness assumption on the parameter space. -/
theorem locally_constant_ncard_of_local_ordered_sheets
    {B : Type} [TopologicalSpace B] (R : B → Set ℝ)
    (hR : ∀ b : B, ∃ U : TopologicalSpace.Opens B, b ∈ U ∧
      ∃ (n : ℕ) (r : Fin n → C(U, ℝ)),
        (∀ u : U, StrictMono (fun i => r i u)) ∧
        ∀ (u : U) (t : ℝ), t ∈ R u.val ↔ ∃ i, r i u = t) :
    IsLocallyConstant (fun b => (R b).ncard) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro b
  obtain ⟨U, hb, n, r, hr, hroot⟩ := hR b
  refine ⟨U, U.isOpen, hb, ?_⟩
  intro c hc
  exact (ncard_of_ordered_exhaustive_list _ (hr ⟨c, hc⟩) (hroot ⟨c, hc⟩)).trans
    (ncard_of_ordered_exhaustive_list _ (hr ⟨b, hb⟩) (hroot ⟨b, hb⟩)).symm

/-- Ordering eliminates the possible permutations between local real sheets.
Consequently, on a preconnected parameter space the local finite ordered
descriptions glue to one global list of continuous ordered sections. Empty
fibres and an empty parameter space are included. -/
theorem exists_global_ordered_sheets_of_local
    {B : Type} [TopologicalSpace B] [PreconnectedSpace B] (R : B → Set ℝ)
    (hR : ∀ b : B, ∃ U : TopologicalSpace.Opens B, b ∈ U ∧
      ∃ (n : ℕ) (r : Fin n → C(U, ℝ)),
        (∀ u : U, StrictMono (fun i => r i u)) ∧
        ∀ (u : U) (t : ℝ), t ∈ R u.val ↔ ∃ i, r i u = t) :
    ∃ (n : ℕ) (r : Fin n → C(B, ℝ)),
      (∀ b : B, StrictMono (fun i => r i b)) ∧
      ∀ (b : B) (t : ℝ), t ∈ R b ↔ ∃ i, r i b = t := by
  classical
  by_cases hB : Nonempty B
  · let b₀ : B := Classical.choice hB
    let n : ℕ := (R b₀).ncard
    have hcard (b : B) : (R b).ncard = n :=
      (locally_constant_ncard_of_local_ordered_sheets R hR).apply_eq_of_preconnectedSpace b b₀
    have henum (b : B) : ∃ r : Fin n → ℝ,
        StrictMono r ∧ ∀ t, t ∈ R b ↔ ∃ i, r i = t := by
      obtain ⟨U, hb, k, r, hr, hroot⟩ := hR b
      have hk : k = n :=
        (ncard_of_ordered_exhaustive_list _ (hr ⟨b, hb⟩) (hroot ⟨b, hb⟩)).symm.trans
          (hcard b)
      subst k
      exact ⟨fun i => r i ⟨b, hb⟩, hr ⟨b, hb⟩, hroot ⟨b, hb⟩⟩
    choose g hg hroot using henum
    have hcontinuous (i : Fin n) : Continuous (fun b => g b i) := by
      rw [continuous_iff_continuousAt]
      intro b
      obtain ⟨U, hb, k, r, hr, hlocal⟩ := hR b
      have hk : k = n :=
        (ncard_of_ordered_exhaustive_list _ (hr ⟨b, hb⟩) (hlocal ⟨b, hb⟩)).symm.trans
          (hcard b)
      subst k
      have hmatch (u : U) : g u.val = fun j => r j u := by
        apply (hg u.val).eq_of_range_eq (hr u)
        ext t
        exact (hroot u.val t).symm.trans (hlocal u t)
      have hcont : Continuous (fun u : U => g u.val i) := by
        convert (r i).continuous using 1
        funext u
        exact congrFun (hmatch u) i
      exact (continuousOn_iff_continuous_domRestrict.mpr hcont).continuousAt
        (U.isOpen.mem_nhds hb)
    exact ⟨n, fun i => ⟨fun b => g b i, hcontinuous i⟩, hg, hroot⟩
  · have : IsEmpty B := not_nonempty_iff.mp hB
    exact ⟨0, fun i => Fin.elim0 i, fun b => isEmptyElim b, fun b => isEmptyElim b⟩

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
