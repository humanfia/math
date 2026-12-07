import Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants.Sweeps

namespace Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants

open Set Function LeanEval.KnotTheory
open Submission.Lib.KirbyPants Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL

noncomputable section

abbrev tri (a b c : RealPlane) := convexHull ℝ ({a,b,c} : Set RealPlane)
abbrev edge (a b : RealPlane) := segment ℝ a b

def PlanarIndependent (a b c : RealPlane) : Prop :=
  ∀ u v w : ℝ, ∃ L : RealPlane →ᵃ[ℝ] ℝ, L a = u ∧ L b = v ∧ L c = w

/-- Triangle motions on a parameter domain, with freedom to keep any closed
ambient set fixed if it meets the patch only at the two endpoints. -/
structure SheetPatch (f : RealPlane → R3) (U : Set RealPlane) : Prop where
  inj : InjOn f U
  cont : ContinuousOn f U
  sweep : ∀ a b c, tri a b c ⊆ U → PlanarIndependent a b c →
    ∀ Q : Set R3, IsClosed Q → (∀ x ∈ tri a b c, f x ∈ Q → x = a ∨ x = b) →
      Moves f Q (edge a b) (edge a c ∪ edge c b)

private theorem hull_image {V : Type*} [AddCommGroup V] [Module ℝ V]
    (M : RealPlane →ᵃ[ℝ] V) (a b c : RealPlane) :
    M '' tri a b c = convexHull ℝ ({M a,M b,M c} : Set V) := by
  simp [tri,M.image_convexHull]

theorem pants_patch {D X Y Z : Set R3} (E : EmbeddedPants D X Y Z) : SheetPatch E.f realPants := by
  refine ⟨injOn_iff_injective.mpr E.embedding.injective,
    continuousOn_iff_continuous_domRestrict.mpr E.embedding.continuous,?_⟩
  intro a b c sub hind Q hQ clear
  let M := floorMap.toAffineMap
  have hull : M '' tri a b c = disk (M a) (M b) (M c) := hull_image ..
  have ind : Independent (M a) (M b) (M c) := by
    intro u v w
    obtain ⟨L,la,lb,lc⟩ := hind u v w
    exact ⟨L.comp toPlane.toAffineMap,la,lb,lc⟩
  have h := sheet_sweep E (hull ▸ image_mono (f := M) sub) ind Q hQ (by
    rw [← hull]
    rintro _ ⟨x,hx,rfl⟩ hy
    exact (clear x hx hy).imp (congrArg M) (congrArg M))
  obtain ⟨H,hH,e⟩ := h
  refine ⟨H,hH,?_⟩
  change H.H 1 '' ((E.f ∘ toPlane) '' segment ℝ (M a) (M b)) =
    (E.f ∘ toPlane) '' (segment ℝ (M a) (M c) ∪ segment ℝ (M c) (M b)) at e
  rw [← image_segment ℝ M,← image_segment ℝ M,← image_segment ℝ M,← image_union] at e
  simp only [← image_comp (E.f ∘ toPlane) M] at e
  exact e

theorem SheetPatch.pull {f : RealPlane → R3} {U V : Set RealPlane} (h : SheetPatch f U)
    (m : RealPlane ≃ᵃ[ℝ] RealPlane) (mv : MapsTo m V U) : SheetPatch (f ∘ m) V := by
  let A := m.toAffineMap
  refine ⟨h.inj.comp m.injective.injOn mv, h.cont.comp A.continuous_of_finiteDimensional.continuousOn mv,?_⟩
  intro a b c sub hind Q hQ clear
  have hull : A '' tri a b c = tri (A a) (A b) (A c) := hull_image A a b c
  have hs : tri (A a) (A b) (A c) ⊆ U := hull ▸ (mv.mono_left sub).image_subset
  have ind : PlanarIndependent (A a) (A b) (A c) := by
    intro u v w
    obtain ⟨L,la,lb,lc⟩ := hind u v w
    exact ⟨L.comp m.symm.toAffineMap,by simpa [A],by simpa [A],by simpa [A]⟩
  obtain ⟨H,hH,e⟩ := h.sweep _ _ _ hs ind Q hQ (by
    rw [show tri (A a) (A b) (A c) = _ from hull.symm]
    rintro _ ⟨x,hx,rfl⟩ hy
    exact (clear x hx hy).imp (congrArg A) (congrArg A))
  refine ⟨H,hH,?_⟩
  change H.H 1 '' (f '' segment ℝ (A a) (A b)) =
    f '' (segment ℝ (A a) (A c) ∪ segment ℝ (A c) (A b)) at e
  rw [← image_segment ℝ A,← image_segment ℝ A,← image_segment ℝ A,← image_union] at e
  simp only [← image_comp f A] at e
  exact e

theorem SheetPatch.mono {f : RealPlane → R3} {U V : Set RealPlane} (h : SheetPatch f U)
    (sub : V ⊆ U) : SheetPatch f V :=
  ⟨h.inj.mono sub,h.cont.mono sub,fun a b c ht => h.sweep a b c (ht.trans sub)⟩

theorem Moves.of_comp_image {f : RealPlane → R3} {m : RealPlane → RealPlane} {Q S T}
    (h : Moves (f ∘ m) Q S T) : Moves f Q (m '' S) (m '' T) := by
  obtain ⟨H,fix,he⟩ := h
  exact ⟨H,fix,by simpa only [image_comp] using he⟩

end
end Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants
