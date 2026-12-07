import Mathlib
import ChallengeDeps

/-! Separation properties of topological pushouts along closed embeddings. -/

namespace Submission.Obl.hs304_high_class_disk_attachment

open CategoryTheory CategoryTheory.Limits Topology

noncomputable section

variable {A B C D : TopCat.{0}} {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}

/-- A pushout along an injection has the expected inverse image of the old subspace. -/
theorem pushout_preimage_image (h : IsPushout f g i j) (hg : Function.Injective g)
    (s : Set B) : j ⁻¹' (i '' s) = g '' (f ⁻¹' s) := by
  have hT := IsPushout.map (forget TopCat) h.flip
  have he (c : C) (b : B) : j c = i b ↔ ∃ a : A, g a = c ∧ f a = b :=
    Types.pushoutCocone_inl_eq_inr_iff_of_isColimit hT.isColimit hg c b
  ext c
  constructor
  · rintro ⟨b, hb, hbc⟩
    obtain ⟨a, hac, hab⟩ := (he c b).mp hbc.symm
    exact ⟨a, by change f a ∈ s; rw [hab]; exact hb, hac⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨f a, ha, ((he (g a) (f a)).mpr ⟨a, rfl, rfl⟩).symm⟩

/-- Closed embeddings are preserved under topological pushout. -/
theorem pushout_isClosedEmbedding (h : IsPushout f g i j) (hg : IsClosedEmbedding g) :
    IsClosedEmbedding i := by
  have hT := IsPushout.map (forget TopCat) h.flip
  have hi : Function.Injective i :=
    Types.pushoutCocone_inr_injective_of_isColimit hT.isColimit hg.injective
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap i.hom.continuous hi
  intro s hs
  apply (TopCat.isClosed_iff_of_isColimit h.cocone h.isColimit (i '' s)).mpr
  intro a
  rcases a with _ | (_ | _)
  ·
    change IsClosed (f ⁻¹' (i ⁻¹' (i '' s)))
    rw [Set.preimage_image_eq _ hi]
    exact hs.preimage f.hom.continuous
  ·
    change IsClosed (i ⁻¹' (i '' s))
    simpa only [Set.preimage_image_eq _ hi] using hs
  ·
    change IsClosed (j ⁻¹' (i '' s))
    rw [pushout_preimage_image h hg.injective]
    exact hg.isClosedMap _ (hs.preimage f.hom.continuous)


/-- A point outside the gluing locus has a singleton fiber in its summand. -/
theorem pushout_new_point_fiber (h : IsPushout f g i j) (hg : Function.Injective g)
    {c : C} (hc : c ∉ Set.range g) {a : C} (ha : j a = j c) : a = c := by
  let F := (forget TopCat).map g
  let G := (forget TopCat).map f
  have hT := IsPushout.map (forget TopCat) h.flip
  let k := hT.desc (Types.Pushout.inl F G) (Types.Pushout.inr F G)
    (Types.Pushout.condition F G)
  have hk (z : C) : k (j z) = Types.Pushout.inl F G z :=
    ConcreteCategory.congr_hom
      (hT.inl_desc (Types.Pushout.inl F G) (Types.Pushout.inr F G)
        (Types.Pushout.condition F G)) z
  have hh : Types.Pushout.inl F G a = Types.Pushout.inl F G c :=
    (hk a).symm.trans ((congrArg k ha).trans (hk c))
  let : Mono F := (mono_iff_injective F).mpr hg
  have hr := (Types.Pushout.quot_mk_eq_iff F G (Sum.inl a) (Sum.inl c)).mp hh
  rcases (Types.Pushout.inl_rel'_inl_iff F G a c).mp hr with hac | ⟨u, v, huv, hau, hcv⟩
  · exact hac
  · exact False.elim (hc ⟨v, hcv.symm⟩)


/-- A pushout of T1 spaces along a closed embedding is T1. -/
theorem pushout_t1Space [T1Space B] [T1Space C]
    (h : IsPushout f g i j) (hg : IsClosedEmbedding g) : T1Space D := by
  classical
  constructor
  intro y
  have hT := IsPushout.map (forget TopCat) h
  obtain (⟨b, rfl⟩ | ⟨c, rfl, hc⟩) := Types.eq_or_eq_of_isPushout' hT y
  · change IsClosed ({i b} : Set D)
    simpa only [Set.image_singleton] using
      (pushout_isClosedEmbedding h hg).isClosedMap {b} isClosed_singleton
  · have hi : i ⁻¹' ({j c} : Set D) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro b hb
      have hbc : i b = j c := hb
      obtain ⟨a, ha, hab⟩ :=
        (Types.pushoutCocone_inl_eq_inr_iff_of_isColimit hT.flip.isColimit
          hg.injective c b).mp hbc.symm
      exact hc ⟨a, ha⟩
    have hj : j ⁻¹' ({j c} : Set D) = {c} := by
      ext a
      change j a = j c ↔ a = c
      exact ⟨fun ha => pushout_new_point_fiber h hg.injective hc ha, congrArg j⟩
    apply (TopCat.isClosed_iff_of_isColimit h.cocone h.isColimit {j c}).mpr
    rintro (_ | (_ | _))
    · change IsClosed (f ⁻¹' (i ⁻¹' ({j c} : Set D)))
      rw [hi, Set.preimage_empty]
      exact isClosed_empty
    · change IsClosed (i ⁻¹' ({j c} : Set D))
      rw [hi]
      exact isClosed_empty
    · change IsClosed (j ⁻¹' ({j c} : Set D))
      rw [hj]
      exact isClosed_singleton

end

end Submission.Obl.hs304_high_class_disk_attachment
