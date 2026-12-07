import Submission.Lib.OrientedBraidClosure

namespace Submission.Lib.ArtinMarkov

open LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Submission.Lib.RibbonPresentation Submission.Lib.OrientedBraidClosure
open Set

theorem image_range_of_carries {f : R3 → R3} {u v : ℝ → R3} (h : Carries f u v) :
    f '' range u = range v := by
  obtain ⟨s, _, e⟩ := h
  rw [← range_comp, show f ∘ u = v ∘ s from funext e, s.surjective.range_comp]

/-- The strands of a single component may give several parametrizations of the same image. -/
noncomputable def componentImages (a : Diagram) : Set (Set R3) := range (fun i => range (component a i))

theorem image_components_of_isotopic {a z : Diagram} (h : Isotopic a z) :
    ∃ H : TopAmbientIsotopy, image (H.H 1) '' componentImages a = componentImages z := by
  obtain ⟨H, hf, hb⟩ := h
  refine ⟨H, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    obtain ⟨j, hj⟩ := hf i
    exact ⟨j, (image_range_of_carries hj).symm⟩
  · rintro _ ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := hb j
    exact ⟨_, ⟨i, rfl⟩, image_range_of_carries hi⟩

theorem ncard_componentImages_of_isotopic {a z : Diagram} (h : Isotopic a z) :
    (componentImages a).ncard = (componentImages z).ncard := by
  obtain ⟨H, e⟩ := image_components_of_isotopic h
  have hi : Function.Injective (H.H 1) := Function.LeftInverse.injective (H.inv_left 1)
  rw [← e, ncard_image_of_injective _ (image_injective.mpr hi)]

private theorem plCurve_const_x (v : List R3) (hne : v.length ≠ 0) (x : ℝ)
    (hx : ∀ y ∈ v, y 0 = x) (t : ℝ) : plCurve v t 0 = x := by
  delta plCurve
  rw [dite_eq_right hne]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx _ (List.getElem_mem _)]
  ring

theorem empty_component_x (n : ℕ) (i : Fin n) (t : ℝ) :
    component ⟨n, []⟩ i t 0 = (i.val + 1 : ℕ) := by
  apply plCurve_const_x
  · exact (by decide : 4 ≠ 0)
  · intro y hy
    let x : ℝ := (i.val + 1 : ℕ)
    change y ∈ [mkR3 x 0 0, mkR3 x 0 (-1), mkR3 x 100 (-1), mkR3 x 100 0] at hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> rfl

theorem ncard_empty_componentImages (n : ℕ) :
    (componentImages ⟨n, []⟩).ncard = n := by
  have hi : Function.Injective (fun i : Fin n => range (component ⟨n, []⟩ i)) := by
    intro i j h
    change range (component ⟨n, []⟩ i) = range (component ⟨n, []⟩ j) at h
    have hx : component ⟨n, []⟩ i 0 ∈ range (component ⟨n, []⟩ j) := h ▸ mem_range_self _
    obtain ⟨t, ht⟩ := hx
    have e := congrArg (fun p : R3 => p 0) ht
    change component ⟨n, []⟩ j t 0 = component ⟨n, []⟩ i 0 0 at e
    simp only [empty_component_x] at e
    exact Fin.ext (Nat.succ.inj (Nat.cast_injective (R := ℝ) e.symm))
  simpa [componentImages] using ncard_range_of_injective hi

theorem crossingless_movie {n m : ℕ} (hn : 0 < n) (h : Isotopic ⟨n, []⟩ ⟨m, []⟩) :
    Movie ⟨n, []⟩ ⟨m, []⟩ 0 := by
  have he := ncard_componentImages_of_isotopic h
  simp only [ncard_empty_componentImages] at he
  subst m
  exact Movie.refl _ ⟨hn, by simp⟩

end Submission.Lib.ArtinMarkov
