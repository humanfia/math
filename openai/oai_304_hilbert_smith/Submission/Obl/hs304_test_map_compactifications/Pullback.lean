import Mathlib

/-!
A criterion for a commutative square of continuous maps to be a pullback in `TopCat`:
the top map is an embedding, the bottom map is injective, and every point of the right-hand
corner lying over the image of the bottom map lies in the image of the top map.
-/

namespace Submission.Obl.hs304_test_map_compactifications

open CategoryTheory CategoryTheory.Limits Topology Set

/-- A commutative square
```
P --fst--> X
|          |
snd        f
v          v
Y ---g---> Z
```
of continuous maps is a pullback in `TopCat` when `fst` is an embedding, `g` is injective and
`f ⁻¹' range g ⊆ range fst`. -/
theorem isPullback_of_isEmbedding {P X Y Z : Type} [TopologicalSpace P] [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z]
    (fst : C(P, X)) (snd : C(P, Y)) (f : C(X, Z)) (g : C(Y, Z))
    (comm : f.comp fst = g.comp snd) (hfst : IsEmbedding fst) (hg : Function.Injective g)
    (hsub : f ⁻¹' range g ⊆ range fst) :
    IsPullback (TopCat.ofHom fst) (TopCat.ofHom snd) (TopCat.ofHom f) (TopCat.ofHom g) := by
  have w : CommSq (TopCat.ofHom fst) (TopCat.ofHom snd) (TopCat.ofHom f) (TopCat.ofHom g) :=
    ⟨by
      ext x
      exact DFunLike.congr_fun comm x⟩
  refine IsPullback.of_isLimit' w ?_
  -- the point of `X` given by a cone lies in the range of `fst`
  have mem : ∀ (s : PullbackCone (TopCat.ofHom f) (TopCat.ofHom g)) (t : s.pt),
      s.fst t ∈ range fst := fun s t =>
    hsub ⟨s.snd t, (ConcreteCategory.congr_hom s.condition t).symm⟩
  let lift : ∀ s : PullbackCone (TopCat.ofHom f) (TopCat.ofHom g), s.pt ⟶ TopCat.of P :=
    fun s => TopCat.ofHom
      { toFun := fun t => hfst.toHomeomorph.symm ⟨s.fst t, mem s t⟩
        continuous_toFun := hfst.toHomeomorph.symm.continuous.comp
          ((s.fst.hom.continuous).subtype_mk _) }
  have lift_fst : ∀ (s : PullbackCone (TopCat.ofHom f) (TopCat.ofHom g)) (t : s.pt),
      fst (lift s t) = s.fst t := fun s t => by
    have := hfst.toHomeomorph.apply_symm_apply ⟨s.fst t, mem s t⟩
    exact congrArg Subtype.val this
  refine PullbackCone.IsLimit.mk w.w lift ?_ ?_ ?_
  · intro s
    ext t
    exact lift_fst s t
  · intro s
    ext t
    apply hg
    have h1 := DFunLike.congr_fun comm (lift s t)
    have h2 := ConcreteCategory.congr_hom s.condition t
    simp only [ContinuousMap.comp_apply] at h1
    change g (snd (lift s t)) = g (s.snd t)
    rw [← h1, lift_fst s t]
    exact h2
  · intro s m hm _
    ext t
    apply hfst.injective
    rw [lift_fst s t]
    exact ConcreteCategory.congr_hom hm t

end Submission.Obl.hs304_test_map_compactifications
