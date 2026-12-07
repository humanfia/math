import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.Topology.TietzeExtension

/-!
Closed embeddings in the adjunction spaces used to construct realization
skeleta.  These facts concern the actual colimit topology on TopCat pushouts.
-/

open CategoryTheory CategoryTheory.Limits

namespace Submission.Obl.hs304_simply_connected_cw_comparison

/-- Gluing along a closed embedding leaves the other space closed embedded. -/
theorem pushout_inr_isClosedEmbedding {A B X : TopCat.{0}}
    (i : A ⟶ B) (f : A ⟶ X) (hi : Topology.IsClosedEmbedding i) :
    Topology.IsClosedEmbedding (pushout.inr i f) := by
  have hp := (IsPushout.of_hasPushout i f).map (forget TopCat)
  have hj : Function.Injective (pushout.inr i f) :=
    Types.pushoutCocone_inr_injective_of_isColimit hp.isColimit hi.injective
  apply Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (pushout.inr i f).hom.continuous hj
  intro S hS
  have hpre : (pushout.inl i f) ⁻¹' ((pushout.inr i f) '' S) = i '' (f ⁻¹' S) := by
    ext b
    constructor
    · rintro ⟨x, hx, hxb⟩
      obtain ⟨a, ha, hax⟩ :=
        (Types.pushoutCocone_inl_eq_inr_iff_of_isColimit hp.isColimit
          hi.injective b x).mp hxb.symm
      refine ⟨a, ?_, ha⟩
      change f a ∈ S
      change f a = x at hax
      rwa [hax]
    · rintro ⟨a, ha, rfl⟩
      refine ⟨f a, ha, ?_⟩
      exact (ConcreteCategory.congr_hom (pushout.condition (f := i) (g := f)) a).symm
  apply (TopCat.isClosed_iff_of_isColimit _ (pushoutIsPushout i f) _).mpr
  intro j
  rcases j with _ | (_ | _)
  ·
    change IsClosed (i ⁻¹' ((pushout.inl i f) ⁻¹' ((pushout.inr i f) '' S)))
    rw [hpre]
    exact (hi.isClosedMap _ (hS.preimage f.hom.continuous)).preimage i.hom.continuous
  ·
    change IsClosed ((pushout.inl i f) ⁻¹' ((pushout.inr i f) '' S))
    rw [hpre]
    exact hi.isClosedMap _ (hS.preimage f.hom.continuous)
  ·
    change IsClosed ((pushout.inr i f) ⁻¹' ((pushout.inr i f) '' S))
    rwa [Set.preimage_image_eq _ hj]

/-- The structure maps to a sequential colimit of closed embeddings are closed
embeddings.  The colimit is taken in all topological spaces. -/
theorem sequentialCocone_isClosedEmbedding (F : ℕ ⥤ TopCat.{0})
    (c : Cocone F) (hc : IsColimit c)
    (hF : ∀ (n m : ℕ) (u : n ⟶ m), Topology.IsClosedEmbedding (F.map u)) (n : ℕ) :
    Topology.IsClosedEmbedding (c.ι.app n) := by
  have hι (m : ℕ) : Function.Injective (c.ι.app m) := by
    intro a b hab
    obtain ⟨k, u, hu⟩ := (Types.FilteredColimit.isColimit_eq_iff'
      (isColimitOfPreserves (forget TopCat) hc) a b).mp hab
    exact (hF m k u).injective hu
  have hw (i j : ℕ) (u : i ⟶ j) (a : F.obj i) :
      c.ι.app j (F.map u a) = c.ι.app i a :=
    ConcreteCategory.congr_hom (c.w u) a
  apply Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (c.ι.app n).hom.continuous (hι n)
  intro S hS
  apply (TopCat.isClosed_iff_of_isColimit c hc _).mpr
  intro m
  rcases le_total m n with hmn | hnm
  · have hpre : (c.ι.app m) ⁻¹' ((c.ι.app n) '' S) =
        (F.map (homOfLE hmn)) ⁻¹' S := by
      ext y
      constructor
      · rintro ⟨x, hx, hxy⟩
        have he := hι n (hxy.trans (hw m n (homOfLE hmn) y).symm)
        change F.map (homOfLE hmn) y ∈ S
        rwa [← he]
      · intro hy
        exact ⟨F.map (homOfLE hmn) y, hy, hw m n (homOfLE hmn) y⟩
    rw [hpre]
    exact hS.preimage (F.map (homOfLE hmn)).hom.continuous
  · have hpre : (c.ι.app m) ⁻¹' ((c.ι.app n) '' S) =
        (F.map (homOfLE hnm)) '' S := by
      ext y
      constructor
      · rintro ⟨x, hx, hxy⟩
        exact ⟨x, hx, hι m ((hw n m (homOfLE hnm) x).trans hxy)⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, (hw n m (homOfLE hnm) x).symm⟩
    rw [hpre]
    exact (hF n m (homOfLE hnm)).isClosedMap S hS

/-- A finite diagram of closed maps carries the final topology as soon as its
underlying cocone is a colimit of sets. -/
noncomputable def isColimit_of_finite_closedMaps {J : Type} [Category J] [Finite J]
    {F : J ⥤ TopCat.{0}} (c : Cocone F)
    (hc : IsColimit ((forget TopCat).mapCocone c))
    (hclosed : ∀ j : J, IsClosedMap (c.ι.app j)) : IsColimit c := by
  have htop (S : Set c.pt) (hS : ∀ j, IsClosed ((c.ι.app j) ⁻¹' S)) : IsClosed S := by
    have heq : S = ⋃ j, (c.ι.app j) '' ((c.ι.app j) ⁻¹' S) := by
      ext x
      constructor
      · intro hx
        obtain ⟨j, a, rfl⟩ := Types.jointly_surjective_of_isColimit hc x
        exact Set.mem_iUnion.mpr ⟨j, a, hx, rfl⟩
      · intro hx
        obtain ⟨j, a, ha, rfl⟩ := Set.mem_iUnion.mp hx
        exact ha
    rw [heq]
    exact isClosed_iUnion_of_finite (fun j ↦ hclosed j _ (hS j))
  refine IsColimit.ofFaithful (forget TopCat) (ht := hc)
    (fun s ↦ TopCat.ofHom (ContinuousMap.mk (hc.desc ((forget TopCat).mapCocone s)) ?_))
    (fun _ ↦ rfl)
  apply continuous_iff_isClosed.mpr
  intro S hS
  apply htop
  intro j
  have hcomp : (hc.desc ((forget TopCat).mapCocone s)) ∘ (c.ι.app j) = s.ι.app j :=
    funext (fun x ↦ ConcreteCategory.congr_hom (hc.fac ((forget TopCat).mapCocone s) j) x)
  change IsClosed (((hc.desc ((forget TopCat).mapCocone s)) ∘ (c.ι.app j)) ⁻¹' S)
  rw [hcomp]
  exact hS.preimage (s.ι.app j).hom.continuous

/-- Real-valued continuous functions extend across an attaching pushout with
normal cell domain. -/
theorem pushout_extend_continuous {A B X : TopCat.{0}} [NormalSpace B]
    (i : A ⟶ B) (f : A ⟶ X) (hi : Topology.IsClosedEmbedding i) (h : C(X, ℝ)) :
    ∃ H : C((pushout i f : TopCat.{0}), ℝ), H.comp (pushout.inr i f).hom = h := by
  obtain ⟨g, hg⟩ := (h.comp f.hom).exists_extension hi
  have hw : i ≫ TopCat.ofHom g = f ≫ TopCat.ofHom h := by
    ext a
    exact ContinuousMap.congr_fun hg a
  refine ⟨(pushout.desc (TopCat.ofHom g) (TopCat.ofHom h) hw).hom, ?_⟩
  change (pushout.inr i f ≫ pushout.desc (TopCat.ofHom g) (TopCat.ofHom h) hw).hom = h
  rw [pushout.inr_desc]
  rfl

/-- A function supported off the attaching locus descends to the pushout. -/
theorem pushout_bump {A B X : TopCat.{0}} [NormalSpace B] [T1Space B]
    (i : A ⟶ B) (f : A ⟶ X) (S : Set B) (hS : IsClosed S)
    (hattach : Set.range i ⊆ S) (b : B) (hb : b ∉ S) :
    ∃ H : C((pushout i f : TopCat.{0}), ℝ),
      H (pushout.inl i f b) = 1 ∧ (∀ x : X, H (pushout.inr i f x) = 0) ∧
        ∀ b' ∈ S, H (pushout.inl i f b') = 0 := by
  obtain ⟨g, hg₀, hg₁, _⟩ := exists_continuous_zero_one_of_isClosed hS
    (isClosed_singleton (x := b)) (Set.disjoint_singleton_right.mpr hb)
  let z : C(X, ℝ) := ContinuousMap.const X 0
  have hw : i ≫ TopCat.ofHom g = f ≫ TopCat.ofHom z := by
    ext a
    change g (i a) = 0
    exact hg₀ (hattach ⟨a, rfl⟩)
  let H : pushout i f ⟶ TopCat.of ℝ := pushout.desc (TopCat.ofHom g) (TopCat.ofHom z) hw
  have hl (b' : B) : H (pushout.inl i f b') = g b' :=
    ConcreteCategory.congr_hom (pushout.inl_desc (TopCat.ofHom g) (TopCat.ofHom z) hw) b'
  have hr (x : X) : H (pushout.inr i f x) = 0 :=
    ConcreteCategory.congr_hom (pushout.inr_desc (TopCat.ofHom g) (TopCat.ofHom z) hw) x
  exact ⟨H.hom, (hl b).trans (hg₁ (by simp)), hr, fun b' hb' ↦ (hl b').trans (hg₀ hb')⟩

/-- Attaching normal Hausdorff cells preserves separation by continuous
real-valued functions. -/
theorem pushout_separates_continuous_real {A B X : TopCat.{0}}
    [NormalSpace B] [T1Space B] (i : A ⟶ B) (f : A ⟶ X)
    (hi : Topology.IsClosedEmbedding i)
    (hX : Set.SeparatesPoints {h : X → ℝ | Continuous h}) :
    Set.SeparatesPoints {h : ↑(pushout i f : TopCat.{0}) → ℝ | Continuous h} := by
  have hp := (IsPushout.of_hasPushout i f).map (forget TopCat)
  intro p q hpq
  rcases Types.eq_or_eq_of_isPushout' hp.flip p with ⟨x, rfl⟩ | ⟨b, rfl, hb⟩
  · rcases Types.eq_or_eq_of_isPushout' hp.flip q with ⟨x', rfl⟩ | ⟨b', rfl, hb'⟩
    · obtain ⟨h, hc, hh⟩ := hX (fun he ↦ hpq (congrArg (pushout.inr i f) he))
      obtain ⟨H, hH⟩ := pushout_extend_continuous i f hi ⟨h, hc⟩
      refine ⟨H, H.continuous, ?_⟩
      have hx := ContinuousMap.congr_fun hH x
      have hx' := ContinuousMap.congr_fun hH x'
      change H (pushout.inr i f x) = h x at hx
      change H (pushout.inr i f x') = h x' at hx'
      change H (pushout.inr i f x) ≠ H (pushout.inr i f x')
      rwa [hx, hx']
    · obtain ⟨H, h₁, h₀, _⟩ := pushout_bump i f (Set.range i) hi.isClosed_range
        (Set.Subset.refl _) b' hb'
      refine ⟨H, H.continuous, ?_⟩
      change H (pushout.inr i f x) ≠ H (pushout.inl i f b')
      rw [h₀ x, h₁]
      exact zero_ne_one
  · rcases Types.eq_or_eq_of_isPushout' hp.flip q with ⟨x', rfl⟩ | ⟨b', rfl, hb'⟩
    · obtain ⟨H, h₁, h₀, _⟩ := pushout_bump i f (Set.range i) hi.isClosed_range
        (Set.Subset.refl _) b hb
      refine ⟨H, H.continuous, ?_⟩
      change H (pushout.inl i f b) ≠ H (pushout.inr i f x')
      rw [h₁, h₀ x']
      exact one_ne_zero
    · have hbb' : b ≠ b' := fun he ↦ hpq (congrArg (pushout.inl i f) he)
      obtain ⟨H, h₁, _, h₀⟩ := pushout_bump i f (Set.range i ∪ {b'})
        (hi.isClosed_range.union isClosed_singleton) Set.subset_union_left b
        (by simp only [Set.mem_union, Set.mem_singleton_iff, not_or]; exact ⟨hb, hbb'⟩)
      refine ⟨H, H.continuous, ?_⟩
      change H (pushout.inl i f b) ≠ H (pushout.inl i f b')
      rw [h₁, h₀ b' (by simp)]
      exact one_ne_zero

/-- Separation by continuous real functions in particular implies Hausdorffness. -/
theorem t2Space_of_separates_continuous_real {X : Type} [TopologicalSpace X]
    (hX : Set.SeparatesPoints {h : X → ℝ | Continuous h}) : T2Space X := by
  constructor
  intro x y hxy
  obtain ⟨h, hc, hh⟩ := hX hxy
  exact separated_by_continuous hc hh

end Submission.Obl.hs304_simply_connected_cw_comparison
