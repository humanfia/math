import Mathlib
import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304CompactSourceFunctors.TestTopology
import Submission.Obl.hs304_test_map_compactifications.Models
import Submission.Obl.hs304_test_map_compactifications.Pullback
import Submission.Obl.hs304_test_map_compactifications.Proper
import Submission.Obl.hs304_test_map_compactifications.GraphBoundary

/-!
Common proper refinements. Two open/proper factorizations `p₁ ∘ a₁ = p₂ ∘ a₂` are refined by
the closure `W` of the diagonal copy `x ↦ (a₁ x, a₂ x)` of `X` in `W₁ × W₂`: it lies in the
closed fibre product over `Y`, both projections are proper, and over the open copy of `X` in
either `Wᵢ` the closure adds no points, which makes both refinement squares pullbacks.
-/

namespace Submission.Obl.hs304_test_map_compactifications

open CategoryTheory CategoryTheory.Limits Topology Set Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304CompactSourceFunctors

theorem exists_refinement (X Y W₁ W₂ : TestSpace) (a₁ : C(X.top, W₁.top))
    (p₁ : C(W₁.top, Y.top)) (a₂ : C(X.top, W₂.top)) (p₂ : C(W₂.top, Y.top))
    (ha₁ : IsOpenEmbedding a₁) (hp₁ : IsProperMap p₁) (ha₂ : IsOpenEmbedding a₂)
    (hp₂ : IsProperMap p₂) (h : p₁.comp a₁ = p₂.comp a₂) :
    ∃ (W : TestSpace) (a : C(X.top, W.top)) (r : C(W.top, W₁.top)) (s : C(W.top, W₂.top)),
      IsOpenEmbedding a ∧ IsProperMap r ∧ IsProperMap s ∧ p₁.comp r = p₂.comp s ∧
      IsPullback (TopCat.ofHom a) (TopCat.ofHom (ContinuousMap.id X.top)) (TopCat.ofHom r)
        (TopCat.ofHom a₁) ∧
      IsPullback (TopCat.ofHom a) (TopCat.ofHom (ContinuousMap.id X.top)) (TopCat.ofHom s)
        (TopCat.ofHom a₂) := by
  have := testSpace_t2 W₁
  have := testSpace_t2 W₂
  have := testSpace_t2 Y
  let δ : X.top → W₁.top × W₂.top := fun x => (a₁ x, a₂ x)
  let S : Set (W₁.top × W₂.top) := closure (range δ)
  have hS : IsClosed S := isClosed_closure
  have hrel : ∀ z ∈ S, p₁ z.1 = p₂ z.2 := by
    have hcl : IsClosed {z : W₁.top × W₂.top | p₁ z.1 = p₂ z.2} :=
      isClosed_eq (p₁.continuous.comp continuous_fst) (p₂.continuous.comp continuous_snd)
    have hsub : range δ ⊆ {z : W₁.top × W₂.top | p₁ z.1 = p₂ z.2} := by
      rintro _ ⟨x, rfl⟩
      exact DFunLike.congr_fun h x
    exact fun z hz => hcl.closure_subset_iff.2 hsub hz
  let W := testSubspace (testProd W₁ W₂) S hS.isLocallyClosed
  let a : C(X.top, W.top) :=
    ⟨fun x => ⟨δ x, subset_closure (mem_range_self x)⟩,
      (a₁.continuous.prodMk a₂.continuous).subtype_mk _⟩
  let r : C(W.top, W₁.top) := ⟨fun z => z.val.1, continuous_fst.comp continuous_subtype_val⟩
  let s : C(W.top, W₂.top) := ⟨fun z => z.val.2, continuous_snd.comp continuous_subtype_val⟩
  -- the closure adds no points over the open copy of `X` in `W₁`
  have h₁ : ∀ (z : S) (x : X.top), z.val.1 = a₁ x → z = ⟨δ x, subset_closure (mem_range_self x)⟩ := by
    intro z x hx
    have hz : (a₁ x, z.val.2) ∈ closure (range fun t => (a₁ t, a₂ t)) := by
      have : z.val = (a₁ x, z.val.2) := Prod.ext hx rfl
      rw [← this]
      exact z.property
    have := eq_of_mem_closure_range_pair ha₁ a₂.continuous hz
    exact Subtype.ext (Prod.ext hx this.symm)
  -- and none over the open copy of `X` in `W₂`
  have h₂ : ∀ (z : S) (x : X.top), z.val.2 = a₂ x → z = ⟨δ x, subset_closure (mem_range_self x)⟩ := by
    intro z x hx
    have hz : (a₂ x, z.val.1) ∈ closure (range fun t => (a₂ t, a₁ t)) := by
      have hmap : MapsTo Prod.swap (range δ) (range fun t => (a₂ t, a₁ t)) := by
        rintro _ ⟨t, rfl⟩
        exact ⟨t, rfl⟩
      have := map_mem_closure continuous_swap z.property hmap
      have he : Prod.swap z.val = (a₂ x, z.val.1) := Prod.ext hx rfl
      rwa [he] at this
    have := eq_of_mem_closure_range_pair ha₂ a₁.continuous hz
    exact Subtype.ext (Prod.ext this.symm hx)
  have hemb : IsEmbedding a :=
    ⟨IsInducing.of_comp a.continuous r.continuous ha₁.isInducing, fun x y hxy =>
      ha₁.injective (congrArg (fun z : S => z.val.1) hxy)⟩
  have hsub₁ : r ⁻¹' range a₁ ⊆ range a := by
    rintro z ⟨x, hx⟩
    exact ⟨x, (h₁ z x hx.symm).symm⟩
  have hsub₂ : s ⁻¹' range a₂ ⊆ range a := by
    rintro z ⟨x, hx⟩
    exact ⟨x, (h₂ z x hx.symm).symm⟩
  have hrange : range a = r ⁻¹' range a₁ := by
    refine Subset.antisymm ?_ hsub₁
    rintro _ ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  refine ⟨W, a, r, s, ⟨hemb, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrange]
    exact ha₁.isOpen_range.preimage r.continuous
  · exact proper_fst_of_closed_relation p₁.continuous hp₂ hS hrel
  · exact proper_snd_of_closed_relation hp₁ p₂.continuous hS hrel
  · ext z
    exact hrel z.val z.property
  · exact isPullback_of_isEmbedding a (ContinuousMap.id _) r a₁ rfl hemb ha₁.injective hsub₁
  · exact isPullback_of_isEmbedding a (ContinuousMap.id _) s a₂ rfl hemb ha₂.injective hsub₂

end Submission.Obl.hs304_test_map_compactifications
