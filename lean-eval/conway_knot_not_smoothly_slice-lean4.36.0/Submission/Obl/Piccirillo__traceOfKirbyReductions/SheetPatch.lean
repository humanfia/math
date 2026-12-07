import Submission.Obl.Piccirillo__traceOfKirbyReductions.SheetTriangles
import Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants.Patch

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Function Set LeanEval.KnotTheory
open Submission.Lib.KirbyPants
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL (Independent disk)
open Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants
  (floorMap toPlane tri edge PlanarIndependent)

noncomputable section

structure SheetExchanges (f : RealPlane → R3) (U : Set RealPlane) : Prop where
  injective : InjOn f U
  continuous : ContinuousOn f U
  triangle : ∀ a b c, tri a b c ⊆ U → PlanarIndependent a b c →
    ∀ Q : Set R3, IsClosed Q → (∀ p ∈ tri a b c, f p ∈ Q → p = a ∨ p = b) →
      ArcExchanges Q (f '' edge a b) (f '' edge a c ∪ f '' edge c b)

theorem pants_sheet_exchanges {D X Y Z : Set R3} (E : EmbeddedPants D X Y Z) :
    SheetExchanges E.f realPants := by
  refine ⟨injOn_iff_injective.mpr E.embedding.injective,
    continuousOn_iff_continuous_domRestrict.mpr E.embedding.continuous,?_⟩
  intro a b c sub ind Q cl clear
  let A := floorMap.toAffineMap
  have triangle : A '' tri a b c = disk (A a) (A b) (A c) := by simp [tri,disk,A.image_convexHull]
  have inds : Independent (A a) (A b) (A c) := by
    intro u v w
    obtain ⟨L,hL⟩ := ind u v w
    exact ⟨L.comp toPlane.toAffineMap,hL⟩
  have inside : disk (A a) (A b) (A c) ⊆ floorMap '' realPants := triangle ▸ image_mono sub
  have step := sheet_triangle_exchanges E inside inds Q cl (by
    rw [← triangle]
    rintro _ ⟨p,hp,rfl⟩ hq
    exact (clear p hp hq).imp (congrArg A) (congrArg A))
  change ArcExchanges Q ((E.f ∘ toPlane) '' segment ℝ (A a) (A b))
    (((E.f ∘ toPlane) '' segment ℝ (A a) (A c)) ∪ ((E.f ∘ toPlane) '' segment ℝ (A c) (A b))) at step
  simp only [← image_segment ℝ A,image_image] at step
  exact step

theorem SheetExchanges.pull {f : RealPlane → R3} {U : Set RealPlane} (h : SheetExchanges f U)
    (m : RealPlane ≃ᵃ[ℝ] RealPlane) : SheetExchanges (f ∘ m) (m ⁻¹' U) := by
  let A := m.toAffineMap
  refine ⟨h.injective.comp m.injective.injOn (fun _ z => z),
    h.continuous.comp A.continuous_of_finiteDimensional.continuousOn (fun _ z => z),?_⟩
  intro a b c sub ind Q cl clear
  have triangle : A '' tri a b c = tri (A a) (A b) (A c) := by simp [tri,A.image_convexHull]
  have inds : PlanarIndependent (A a) (A b) (A c) := by
    intro u v w
    obtain ⟨L,la,lb,lc⟩ := ind u v w
    exact ⟨L.comp m.symm.toAffineMap,by simpa [A],by simpa [A],by simpa [A]⟩
  have inside : tri (A a) (A b) (A c) ⊆ U := triangle ▸ mapsTo_iff_image_subset.mp sub
  have step := h.triangle _ _ _ inside inds Q cl (by
    rw [← triangle]
    rintro _ ⟨p,hp,rfl⟩ hq
    exact (clear p hp hq).imp (congrArg A) (congrArg A))
  simp only [edge,← image_segment ℝ A,image_image] at step
  exact step

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
