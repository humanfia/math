-- Adapted from o003, x0033 commit 0f19d57.
import Submission.Obl.dsol_m_condensed_cell_attachment_exact.CompactDescent
import Submission.Seed.LeanCondensed.Projects.FreeCondensed.LocalInjectivity

set_option linter.style.haveILetI false

noncomputable section

namespace Submission.Obl.dsol_m_condensed_cell_attachment_exact

open CategoryTheory CategoryTheory.Limits Opposite Topology

/-- A finite cover by compact metrizable spaces gives local lifts of every
section to a presheaf receiving maps from all members of the cover. -/
theorem locallySurjective_of_compact_cover {I : Type} [Finite I]
    (X : I → TopCat.{0}) [∀ i, CompactSpace (X i)]
    [∀ i, TopologicalSpace.MetrizableSpace (X i)]
    (Y : TopCat.{0}) [T2Space Y] (p : ∀ i, X i ⟶ Y)
    (hp : ∀ y : Y, ∃ i, ∃ x : X i, p i x = y)
    (F : LightProfinite.{0}ᵒᵖ ⥤ Type) (q : F ⟶ Y.toLightCondSet.obj)
    (l : ∀ i, (X i).toLightCondSet.obj ⟶ F)
    (hl : ∀ i, l i ≫ q = (topCatToLightCondSet.map (p i)).hom) :
    Presheaf.IsLocallySurjective (coherentTopology LightProfinite) q := by
  classical
  constructor
  intro S y
  change C(S, Y) at y
  have hc (i : I) := exists_lightProfinite_pullback_cover (p i) S y
  choose T φ x hw hφ using hc
  have hsurj : ∀ s : S, ∃ i, ∃ t : T i, φ i t = s := by
    intro s
    obtain ⟨i, a, ha⟩ := hp (y s)
    obtain ⟨t, ht⟩ := hφ i a s ha
    exact ⟨i, t, ht⟩
  have hepi := LightCondAb.effectiveEpiFamily_of_jointly_surjective T φ hsurj
  apply coherentTopology.mem_sieves_of_hasEffectiveEpiFamily
  refine ⟨I, inferInstance, T, φ, hepi, ?_⟩
  intro i
  change ∃ a : F.obj (op (T i)), q.app _ a = _
  refine ⟨(l i).app _ (x i), ?_⟩
  have hh := congrArg (fun a ↦ a.app (op (T i))) (hl i)
  have hh' := ConcreteCategory.congr_hom hh (x i)
  change q.app _ ((l i).app _ (x i)) = _ at hh'
  rw [hh']
  apply ContinuousMap.ext
  exact hw i

/-- The presheaf comparison attached to a topological pushout square. -/
abbrev pushoutPresheafMap {A B C X : TopCat.{0}} {f : A ⟶ B} {g : A ⟶ C}
    {i : B ⟶ X} {j : C ⟶ X} (h : IsPushout f g i j) :
    pushout (topCatToLightCondSet.map f).hom (topCatToLightCondSet.map g).hom ⟶
      X.toLightCondSet.obj :=
  pushout.desc (topCatToLightCondSet.map i).hom (topCatToLightCondSet.map j).hom
    (congrArg (fun a : A.toLightCondSet ⟶ X.toLightCondSet ↦ a.hom)
      ((topCatToLightCondSet.map_comp f i).symm.trans
        ((congrArg topCatToLightCondSet.map h.w).trans (topCatToLightCondSet.map_comp g j))))

/-- The comparison from a presheaf pushout is locally surjective. -/
theorem pushoutPresheafMap_locallySurjective {A B C X : TopCat.{0}}
    [CompactSpace B] [TopologicalSpace.MetrizableSpace B]
    [CompactSpace C] [TopologicalSpace.MetrizableSpace C] [T2Space X]
    {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ X} {j : C ⟶ X}
    (h : IsPushout f g i j) :
    Presheaf.IsLocallySurjective (coherentTopology LightProfinite) (pushoutPresheafMap h) := by
  let K : Bool → TopCat := fun b ↦ if b then C else B
  let p : ∀ b, K b ⟶ X := fun b ↦ by
    cases b
    · exact i
    · exact j
  haveI : ∀ b, CompactSpace (K b) := by intro b; cases b <;> dsimp [K] <;> infer_instance
  haveI : ∀ b, TopologicalSpace.MetrizableSpace (K b) := by
    intro b; cases b <;> dsimp [K] <;> infer_instance
  let P := pushout (topCatToLightCondSet.map f).hom (topCatToLightCondSet.map g).hom
  let l : ∀ b, (K b).toLightCondSet.obj ⟶ P := fun b ↦ by
    cases b
    · exact pushout.inl _ _
    · exact pushout.inr _ _
  refine locallySurjective_of_compact_cover K X p ?_ P (pushoutPresheafMap h) l ?_
  · intro x
    obtain ⟨b, hb⟩ | ⟨c, hc⟩ := Types.eq_or_eq_of_isPushout (h.map (forget TopCat)) x
    · exact ⟨false, b, hb⟩
    · exact ⟨true, c, hc⟩
  · intro b
    cases b
    · exact pushout.inl_desc _ _ _
    · exact pushout.inr_desc _ _ _

/-- In a pushout along an injection, identifications on its target are
either equalities or identifications through the gluing locus. -/
theorem pushout_inl_eq_inl {A B C X : Type} {f : A ⟶ B} {g : A ⟶ C}
    {i : B ⟶ X} {j : C ⟶ X} (h : IsPushout f g i j) [Mono f]
    {b b' : B} (hb : i b = i b') :
    b = b' ∨ ∃ a a', g a = g a' ∧ b = f a ∧ b' = f a' := by
  let hm := IsPushout.of_isColimit (Types.Pushout.isColimitCocone f g)
  let e := h.isoIsPushout _ _ hm
  have he (z : B) : e.hom (i z) = Types.Pushout.inl f g z :=
    ConcreteCategory.congr_hom (h.inl_isoIsPushout_hom _ _ hm) z
  have hh : Types.Pushout.inl f g b = Types.Pushout.inl f g b' := by
    rw [← he, ← he, hb]
  obtain heq | ⟨a, a', haa', hba, hba'⟩ := (Types.Pushout.inl_rel'_inl_iff f g b b').mp
    ((Types.Pushout.quot_mk_eq_iff f g (Sum.inl b) (Sum.inl b')).mp hh)
  · exact Or.inl heq
  · exact Or.inr ⟨a, a', haa', hba, hba'⟩

/-- A continuous map whose image is in an embedded subspace has a continuous lift. -/
theorem exists_continuousMap_lift {A B S : Type} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace S] (g : C(A, B)) (hg : IsEmbedding g)
    (u : C(S, B)) (hu : ∀ s, u s ∈ Set.range g) :
    ∃ a : C(S, A), ∀ s, g (a s) = u s := by
  classical
  choose a ha using hu
  refine ⟨⟨a, hg.continuous_iff.mpr ?_⟩, ha⟩
  convert u.continuous using 1
  exact funext ha

section Gluing

variable {A B C X : TopCat.{0}} {f : A ⟶ B} {g : A ⟶ C}
  {i : B ⟶ X} {j : C ⟶ X} (h : IsPushout f g i j)
  (hg : IsEmbedding g)
  {F : LightProfinite.{0}ᵒᵖ ⥤ Type}
  (lB : B.toLightCondSet.obj ⟶ F) (lC : C.toLightCondSet.obj ⟶ F)
  (hl : (topCatToLightCondSet.map f).hom ≫ lB =
    (topCatToLightCondSet.map g).hom ≫ lC)

include hl in
/-- The gluing relation can be applied to every continuous family in the boundary. -/
lemma gluing_eq {S : LightProfinite.{0}} (a : C(S, A)) :
    lB.app (op S) (f.hom.comp a) = lC.app (op S) (g.hom.comp a) :=
  congrArg (fun z : A.toLightCondSet.obj ⟶ F ↦ z.app (op S) a) hl

include h hg hl in
/-- A cross-identification in a closed attachment lifts continuously to the boundary. -/
lemma gluing_cross_eq {S : LightProfinite.{0}} (u : C(S, B)) (v : C(S, C))
    (huv : ∀ s, i (u s) = j (v s)) :
    lB.app (op S) u = lC.app (op S) v := by
  have hc (s : S) : ∃ a : A, g a = v s ∧ f a = u s :=
    (Types.pushoutCocone_inl_eq_inr_iff_of_isColimit
      (h.flip.map (forget TopCat)).isColimit hg.injective (v s) (u s)).mp (huv s).symm
  obtain ⟨a, ha⟩ := exists_continuousMap_lift g.hom hg v
    (fun s ↦ let ⟨a, ha, _⟩ := hc s; ⟨a, ha⟩)
  have hfa : f.hom.comp a = u := by
    ext s
    obtain ⟨b, hgb, hfb⟩ := hc s
    have hab := hg.injective ((ha s).trans hgb.symm)
    change f (a s) = u s
    rw [hab, hfb]
  have hga : g.hom.comp a = v := ContinuousMap.ext ha
  rw [← hfa, ← hga]
  exact gluing_eq lB lC hl a

end Gluing

/-- Finite closed light-profinite covers can be used to test local equality
of sections of an arbitrary presheaf of sets. -/
theorem equalizerSieve_mem_of_finite_closed_cover {I : Type} [Finite I]
    {F : LightProfinite.{0}ᵒᵖ ⥤ Type} {S : LightProfinite.{0}}
    (x y : F.obj (op S)) (K : I → Set S) (hK : ∀ i, IsClosed (K i))
    (hcover : ∀ s : S, ∃ i, s ∈ K i)
    (heq : ∀ i, F.map (LightCondAb.closedSubLightProfiniteι (K i) (hK i)).op x =
      F.map (LightCondAb.closedSubLightProfiniteι (K i) (hK i)).op y) :
    Presheaf.equalizerSieve (F := F) x y ∈ (coherentTopology LightProfinite) S := by
  let T := fun i ↦ LightCondAb.closedSubLightProfinite (K i) (hK i)
  let π := fun i ↦ LightCondAb.closedSubLightProfiniteι (K i) (hK i)
  have hjoint : ∀ s : S, ∃ i, ∃ t : T i, π i t = s := by
    intro s
    obtain ⟨i, hi⟩ := hcover s
    exact ⟨i, ⟨s, hi⟩, rfl⟩
  have hepi := LightCondAb.effectiveEpiFamily_of_jointly_surjective T π hjoint
  apply coherentTopology.mem_sieves_of_hasEffectiveEpiFamily
  exact ⟨I, inferInstance, T, π, hepi, heq⟩

/-- Identifications between disk sections in an attachment hold locally in
any presheaf that satisfies its gluing relation. -/
theorem gluing_same_eq_locally {A B C X : TopCat.{0}} [T2Space C]
    {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ X} {j : C ⟶ X}
    (h : IsPushout f g i j) (hg : IsClosedEmbedding g)
    {F : LightProfinite.{0}ᵒᵖ ⥤ Type}
    (lB : B.toLightCondSet.obj ⟶ F) (lC : C.toLightCondSet.obj ⟶ F)
    (hl : (topCatToLightCondSet.map f).hom ≫ lB =
      (topCatToLightCondSet.map g).hom ≫ lC)
    {S : LightProfinite.{0}} (u v : C(S, C)) (huv : ∀ s, j (u s) = j (v s)) :
    Presheaf.equalizerSieve (F := F) (lC.app (op S) u) (lC.app (op S) v) ∈
      (coherentTopology LightProfinite) S := by
  let K : Bool → Set S := fun b ↦ if b then u ⁻¹' Set.range g else {s | u s = v s}
  have hK : ∀ b, IsClosed (K b) := by
    intro b
    cases b
    · exact isClosed_eq u.continuous v.continuous
    · exact hg.isClosed_range.preimage u.continuous
  have hcover : ∀ s : S, ∃ b, s ∈ K b := by
    intro s
    haveI : Mono ((forget TopCat).map g) :=
      (CategoryTheory.mono_iff_injective _).mpr hg.injective
    obtain heq | ⟨a, a', haa', ha, ha'⟩ :=
      pushout_inl_eq_inl (h.flip.map (forget TopCat)) (huv s)
    · exact ⟨false, heq⟩
    · exact ⟨true, a, ha.symm⟩
  apply equalizerSieve_mem_of_finite_closed_cover _ _ K hK hcover
  intro b
  let T := LightCondAb.closedSubLightProfinite (K b) (hK b)
  let π := LightCondAb.closedSubLightProfiniteι (K b) (hK b)
  rw [← lC.naturality_apply π.op u, ← lC.naturality_apply π.op v]
  let ur : C(T, C) := u.comp π.hom.hom
  let vr : C(T, C) := v.comp π.hom.hom
  change lC.app (op T) ur = lC.app (op T) vr
  cases b
  · have hur : ur = vr := by
      ext t
      exact t.2
    rw [hur]
  · obtain ⟨a, ha⟩ := exists_continuousMap_lift g.hom hg.isEmbedding ur (fun t ↦ t.2)
    have hga : g.hom.comp a = ur := ContinuousMap.ext ha
    calc
      lC.app (op T) ur = lB.app (op T) (f.hom.comp a) := by
        rw [← hga]
        exact (gluing_eq lB lC hl a).symm
      _ = lC.app (op T) vr := gluing_cross_eq h hg.isEmbedding lB lC hl _ _ (fun t ↦ by
        change i (f (a t)) = j (v (π t))
        calc
          i (f (a t)) = j (g (a t)) := ConcreteCategory.congr_hom h.w (a t)
          _ = j (ur t) := congrArg j (ha t)
          _ = j (v (π t)) := huv (π t))

/-- The presheaf pushout comparison is locally injective for a closed attachment. -/
theorem pushoutPresheafMap_locallyInjective {A B C X : TopCat.{0}} [T2Space C]
    {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ X} {j : C ⟶ X}
    (h : IsPushout f g i j) (hg : IsClosedEmbedding g) :
    Presheaf.IsLocallyInjective (coherentTopology LightProfinite) (pushoutPresheafMap h) := by
  let fP := (topCatToLightCondSet.map f).hom
  let gP := (topCatToLightCondSet.map g).hom
  let P := pushout fP gP
  let lB : B.toLightCondSet.obj ⟶ P := pushout.inl _ _
  let lC : C.toLightCondSet.obj ⟶ P := pushout.inr _ _
  have hqB (S : LightProfinite.{0}) (u : C(S, B)) :
      (pushoutPresheafMap h).app (op S) (lB.app (op S) u) = i.hom.comp u :=
    congrArg (fun z : B.toLightCondSet.obj ⟶ X.toLightCondSet.obj ↦ z.app (op S) u)
      (pushout.inl_desc _ _ _)
  have hqC (S : LightProfinite.{0}) (u : C(S, C)) :
      (pushoutPresheafMap h).app (op S) (lC.app (op S) u) = j.hom.comp u :=
    congrArg (fun z : C.toLightCondSet.obj ⟶ X.toLightCondSet.obj ↦ z.app (op S) u)
      (pushout.inr_desc _ _ _)
  have hi : Function.Injective i :=
    Types.pushoutCocone_inr_injective_of_isColimit
      (h.flip.map (forget TopCat)).isColimit hg.injective
  constructor
  rintro ⟨S⟩ x y hxy
  let hs := (IsPushout.of_hasPushout fP gP).map ((evaluation _ _).obj (op S))
  obtain ⟨u, rfl⟩ | ⟨u, rfl⟩ := Types.eq_or_eq_of_isPushout hs x <;>
    obtain ⟨v, rfl⟩ | ⟨v, rfl⟩ := Types.eq_or_eq_of_isPushout hs y
  · change (pushoutPresheafMap h).app (op S) (lB.app (op S) u) =
      (pushoutPresheafMap h).app (op S) (lB.app (op S) v) at hxy
    change Presheaf.equalizerSieve (F := P) (lB.app (op S) u) (lB.app (op S) v) ∈
      (coherentTopology LightProfinite) S
    rw [hqB S u, hqB S v] at hxy
    have huv : u = v := by
      apply ContinuousMap.ext
      intro s
      exact hi (congrArg (fun z : C(S, X) ↦ z s) hxy)
    rw [huv, Presheaf.equalizerSieve_self_eq_top]
    exact (coherentTopology LightProfinite).top_mem _
  · change (pushoutPresheafMap h).app (op S) (lB.app (op S) u) =
      (pushoutPresheafMap h).app (op S) (lC.app (op S) v) at hxy
    change Presheaf.equalizerSieve (F := P) (lB.app (op S) u) (lC.app (op S) v) ∈
      (coherentTopology LightProfinite) S
    rw [hqB S u, hqC S v] at hxy
    have heq := gluing_cross_eq h hg.isEmbedding lB lC (pushout.condition (f := fP) (g := gP)) u v
      (fun s ↦ congrArg (fun z : C(S, X) ↦ z s) hxy)
    rw [heq, Presheaf.equalizerSieve_self_eq_top]
    exact (coherentTopology LightProfinite).top_mem _
  · change (pushoutPresheafMap h).app (op S) (lC.app (op S) u) =
      (pushoutPresheafMap h).app (op S) (lB.app (op S) v) at hxy
    change Presheaf.equalizerSieve (F := P) (lC.app (op S) u) (lB.app (op S) v) ∈
      (coherentTopology LightProfinite) S
    rw [hqC S u, hqB S v] at hxy
    have heq := gluing_cross_eq h hg.isEmbedding lB lC (pushout.condition (f := fP) (g := gP)) v u
      (fun s ↦ (congrArg (fun z : C(S, X) ↦ z s) hxy).symm)
    rw [heq, Presheaf.equalizerSieve_self_eq_top]
    exact (coherentTopology LightProfinite).top_mem _
  · change (pushoutPresheafMap h).app (op S) (lC.app (op S) u) =
      (pushoutPresheafMap h).app (op S) (lC.app (op S) v) at hxy
    change Presheaf.equalizerSieve (F := P) (lC.app (op S) u) (lC.app (op S) v) ∈
      (coherentTopology LightProfinite) S
    rw [hqC S u, hqC S v] at hxy
    exact gluing_same_eq_locally h hg lB lC (pushout.condition (f := fP) (g := gP)) u v
      (fun s ↦ congrArg (fun z : C(S, X) ↦ z s) hxy)

/-- Light condensed sets preserve compact metrizable attachments along closed embeddings. -/
theorem toLightCondSet_isPushout {A B C X : TopCat.{0}}
    [CompactSpace B] [TopologicalSpace.MetrizableSpace B]
    [CompactSpace C] [TopologicalSpace.MetrizableSpace C] [T2Space C] [T2Space X]
    {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ X} {j : C ⟶ X}
    (h : IsPushout f g i j) (hg : IsClosedEmbedding g) :
    IsPushout (topCatToLightCondSet.map f) (topCatToLightCondSet.map g)
      (topCatToLightCondSet.map i) (topCatToLightCondSet.map j) := by
  let J := coherentTopology LightProfinite.{0}
  let H := presheafToSheaf J (Type 0)
  let adj := sheafificationAdjunction J (Type 0)
  have hq : J.W (pushoutPresheafMap h) :=
    (J.W_iff_isLocallyBijective _).mpr
      ⟨pushoutPresheafMap_locallyInjective h hg, pushoutPresheafMap_locallySurjective h⟩
  haveI : IsIso (H.map (pushoutPresheafMap h)) := (J.W_iff _).mp hq
  let e (Y : LightCondSet.{0}) : H.obj Y.obj ≅ Y := asIso (adj.counit.app Y)
  let hp := (IsPushout.of_hasPushout
    (topCatToLightCondSet.map f).hom (topCatToLightCondSet.map g).hom).map H
  refine hp.of_iso (e A.toLightCondSet) (e B.toLightCondSet) (e C.toLightCondSet)
    (asIso (H.map (pushoutPresheafMap h)) ≪≫ e X.toLightCondSet) ?_ ?_ ?_ ?_
  · exact adj.counit.naturality (topCatToLightCondSet.map f)
  · exact adj.counit.naturality (topCatToLightCondSet.map g)
  · change H.map (pushout.inl _ _) ≫ H.map (pushoutPresheafMap h) ≫ _ = _
    erw [← H.map_comp_assoc, pushout.inl_desc]
    exact adj.counit.naturality (topCatToLightCondSet.map i)
  · change H.map (pushout.inr _ _) ≫ H.map (pushoutPresheafMap h) ≫ _ = _
    erw [← H.map_comp_assoc, pushout.inr_desc]
    exact adj.counit.naturality (topCatToLightCondSet.map j)

end Submission.Obl.dsol_m_condensed_cell_attachment_exact
