import Submission.Port.RealIrreducible
import Mathlib.Topology.Maps.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Filter.Finite

open Set Filter Function Topology

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

/-- An open lift of a finite-to-one ambient map is finite-to-one when
coincident ambient branches separate away from the central fiber.
The hypothesis counts source branches, including distinct branches with
the same ambient base point. -/
theorem finite_valence_of_open_lift
    {X Y A B : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X → Y) (p : X → A) (q : Y → B) (T : A → B) (D : ℕ)
    (hopen : IsOpenMap h) (hcomm : ∀ x, T (p x) = q (h x))
    (hfinite : ∀ b (K : Finset A), (∀ a ∈ K, T a = b) → K.card ≤ D)
    (hsep : ∀ x x', x ≠ x' → h x = h x' →
      ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x',
        ∀ u ∈ U, ∀ v ∈ V, p u = p v → T (p u) = q (h x))
    (hvar : ∀ y (W : Set Y), W ∈ 𝓝 y → ∃ v ∈ W, q v ≠ q y) :
    ∀ y (K : Finset X), (∀ x ∈ K, h x = y) → K.card ≤ D := by
  classical
  intro y K hK
  let I := {x // x ∈ K}
  have hpair (i j : I) : ∃ U ∈ 𝓝 (i : X), ∃ V ∈ 𝓝 (j : X),
      i ≠ j → ∀ u ∈ U, ∀ v ∈ V, p u = p v → T (p u) = q y := by
    by_cases hij : i = j
    · exact ⟨univ, univ_mem, univ, univ_mem, fun hn => (hn hij).elim⟩
    obtain ⟨U, hU, V, hV, hUV⟩ := hsep i j
      (fun he => hij (Subtype.ext he)) ((hK i i.property).trans (hK j j.property).symm)
    exact ⟨U, hU, V, hV, fun _ u hu v hv he => by
      simpa only [hK i i.property] using hUV u hu v hv he⟩
  choose P hP Q hQ hPQ using hpair
  let U : I → Set X := fun i => (⋂ j, P i j) ∩ (⋂ j, Q j i)
  have hU (i : I) : U i ∈ 𝓝 (i : X) :=
    inter_mem (Filter.iInter_mem.mpr (fun j => hP i j))
      (Filter.iInter_mem.mpr (fun j => hQ j i))
  let W : Set Y := ⋂ i, h '' U i
  have hW : W ∈ 𝓝 y := Filter.iInter_mem.mpr (fun i => by
    simpa only [hK i i.property] using hopen.image_mem_nhds (hU i))
  obtain ⟨v, hv, hqv⟩ := hvar y W hW
  have hpre (i : I) : ∃ u ∈ U i, h u = v := mem_iInter.mp hv i
  choose u hu hhu using hpre
  have hpu : Injective (fun i => p (u i)) := by
    intro i j he
    by_contra hij
    have hi : u i ∈ P i j := mem_iInter.mp (hu i).1 j
    have hj : u j ∈ Q i j := mem_iInter.mp (hu j).2 i
    have heq := hPQ i j hij (u i) hi (u j) hj he
    rw [hcomm, hhu] at heq
    exact hqv heq
  have hbound := hfinite (q v) (Finset.univ.image (fun i : I => p (u i))) (by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    rw [hcomm, hhu])
  rw [Finset.card_image_of_injective _ hpu] at hbound
  simpa only [Finset.card_univ, I, Fintype.card_coe] using hbound

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
