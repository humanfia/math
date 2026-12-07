import Submission.ClosedImmersionHigherDirectImage
import Mathlib.Topology.Sheaves.LocallySurjective

open CategoryTheory Opposite TopologicalSpace

namespace Submission.ClosedPushforwardLocallyBijective

noncomputable section

universe u

variable {X Y : TopCat.{u}} (f : X ⟶ Y)
  (hf : Topology.IsClosedEmbedding (f : X → Y))
variable {F G : X.Presheaf AddCommGrpCat.{u}} (α : F ⟶ G)

private lemma preimage_inf_eq
    {U : Opens Y} {W : Opens X} (hWU : W ≤ (Opens.map f).obj U)
    {T : Opens Y} (hT : (Opens.map f).obj T = W) :
    (Opens.map f).obj (U ⊓ T) = W := by
  ext x
  constructor
  · rintro ⟨hxU, hxT⟩
    change x ∈ (Opens.map f).obj T at hxT
    rw [hT] at hxT
    exact hxT
  · intro hxW
    have hxU : x ∈ (Opens.map f).obj U := hWU hxW
    have hxT : x ∈ (Opens.map f).obj T := by
      rw [hT]
      exact hxW
    exact ⟨hxU, hxT⟩

private lemma preimage_compl_range_eq_bot :
    (Opens.map f).obj
      (⟨(Set.range f)ᶜ,
        (Topology.IsClosedEmbedding.isClosed_range hf).isOpen_compl⟩ :
          Opens Y) = ⊥ := by
  ext x
  constructor
  · intro hx
    exact (hx ⟨x, rfl⟩).elim
  · intro hx
    exact hx.elim

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
include hf in
theorem pushforward_isLocallyInjective
    [Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) α]
    [Subsingleton (F.obj (.op (⊥ : Opens X)))] :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y)
      ((TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).map α) := by
  let β := (TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).map α
  change Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) β
  constructor
  intro U s t h y hy
  by_cases hyr : y ∈ Set.range f
  · obtain ⟨x, rfl⟩ := hyr
    change f x ∈ U.unop at hy
    change α.app _ s = α.app _ t at h
    obtain ⟨W, k, hst, hxW⟩ :=
      Presheaf.equalizerSieve_mem
        (Opens.grothendieckTopology X) α s t h x hy
    obtain ⟨T, hTop, hT⟩ :=
      (Topology.IsInducing.isOpen_iff
        (Topology.IsClosedEmbedding.isInducing hf)).mp W.2
    let T' : Opens Y := ⟨T, hTop⟩
    have hpreT : (Opens.map f).obj T' = W := by
      ext z
      exact Set.ext_iff.mp hT z
    let V := U.unop ⊓ T'
    have hVU : V ≤ U.unop := inf_le_left
    have hpreV : (Opens.map f).obj V = W :=
      preimage_inf_eq f k.le hpreT
    have hyT : f x ∈ T' := by
      change x ∈ (Opens.map f).obj T'
      rw [hpreT]
      exact hxW
    refine ⟨V, homOfLE hVU, ?_, ⟨hy, hyT⟩⟩
    change F.map (((Opens.map f).map (homOfLE hVU)).op) s =
      F.map (((Opens.map f).map (homOfLE hVU)).op) t
    have hk :
        (Opens.map f).map (homOfLE hVU) =
          eqToHom hpreV ≫ k := by
      apply Subsingleton.elim
    have hk' :
        ((Opens.map f).map (homOfLE hVU)).op =
          k.op ≫ (eqToHom hpreV).op := by
      rw [hk]
      rfl
    rw [hk']
    simp only [Functor.map_comp]
    simp only [ConcreteCategory.comp_apply]
    change F.map k.op s = F.map k.op t at hst
    exact congrArg (fun q => F.map (eqToHom hpreV).op q) hst
  · let C : Opens Y :=
      ⟨(Set.range f)ᶜ,
        (Topology.IsClosedEmbedding.isClosed_range hf).isOpen_compl⟩
    let V := U.unop ⊓ C
    have hVU : V ≤ U.unop := inf_le_left
    have hpreV : (Opens.map f).obj V = ⊥ := by
      ext x
      constructor
      · rintro ⟨_, hxC⟩
        exact (hxC ⟨x, rfl⟩).elim
      · intro hx
        exact hx.elim
    refine ⟨V, homOfLE hVU, ?_, ⟨hy, hyr⟩⟩
    change F.map (((Opens.map f).map (homOfLE hVU)).op) s =
      F.map (((Opens.map f).map (homOfLE hVU)).op) t
    letI : Subsingleton (F.obj (.op ((Opens.map f).obj V))) := by
      rw [hpreV]
      infer_instance
    apply Subsingleton.elim

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
include hf in
theorem pushforward_isLocallySurjective
    [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) α]
    [Subsingleton (G.obj (.op (⊥ : Opens X)))] :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y)
      ((TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).map α) := by
  let β := (TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).map α
  change TopCat.Presheaf.IsLocallySurjective β
  rw [TopCat.Presheaf.isLocallySurjective_iff β]
  intro U t y hy
  by_cases hyr : y ∈ Set.range f
  · obtain ⟨x, rfl⟩ := hyr
    change f x ∈ U at hy
    have hα : TopCat.Presheaf.IsLocallySurjective α := by
      change Presheaf.IsLocallySurjective
        (Opens.grothendieckTopology X) α
      infer_instance
    obtain ⟨W, hWU, ⟨s, hs⟩, hxW⟩ :=
      (TopCat.Presheaf.isLocallySurjective_iff α).mp hα
        ((Opens.map f).obj U) t x hy
    change α.app (.op W) s =
      G.map (homOfLE hWU).op t at hs
    obtain ⟨T, hTop, hT⟩ :=
      (Topology.IsInducing.isOpen_iff
        (Topology.IsClosedEmbedding.isInducing hf)).mp W.2
    let T' : Opens Y := ⟨T, hTop⟩
    have hpreT : (Opens.map f).obj T' = W := by
      ext z
      exact Set.ext_iff.mp hT z
    let V := U ⊓ T'
    have hVU : V ≤ U := inf_le_left
    have hpreV : (Opens.map f).obj V = W :=
      preimage_inf_eq f hWU hpreT
    have hyT : f x ∈ T' := by
      change x ∈ (Opens.map f).obj T'
      rw [hpreT]
      exact hxW
    let e : (Opens.map f).obj V ⟶ W := eqToHom hpreV
    let sV : F.obj (.op ((Opens.map f).obj V)) := F.map e.op s
    refine ⟨V, hVU, ⟨sV, ?_⟩, ⟨hy, hyT⟩⟩
    let k : W ⟶ (Opens.map f).obj U := homOfLE hWU
    have hk :
        (Opens.map f).map (homOfLE hVU) = e ≫ k := by
      apply Subsingleton.elim
    change α.app _ sV =
      G.map (((Opens.map f).map (homOfLE hVU)).op) t
    calc
      α.app _ sV =
          G.map e.op (α.app (.op W) s) := by
            exact congrArg (fun q => q s) (α.naturality e.op)
      _ = G.map e.op (G.map k.op t) := by
            rw [hs]
      _ = G.map (k.op ≫ e.op) t := by
            rw [Functor.map_comp, ConcreteCategory.comp_apply]
      _ = G.map (((Opens.map f).map (homOfLE hVU)).op) t := by
            rw [hk]
            rfl
  · let C : Opens Y :=
      ⟨(Set.range f)ᶜ,
        (Topology.IsClosedEmbedding.isClosed_range hf).isOpen_compl⟩
    let V := U ⊓ C
    have hVU : V ≤ U := inf_le_left
    have hpreV : (Opens.map f).obj V = ⊥ := by
      ext x
      constructor
      · rintro ⟨_, hxC⟩
        exact (hxC ⟨x, rfl⟩).elim
      · intro hx
        exact hx.elim
    letI : Subsingleton (G.obj (.op ((Opens.map f).obj V))) := by
      rw [hpreV]
      infer_instance
    letI : Subsingleton
        (((TopCat.Presheaf.pushforward AddCommGrpCat.{u} f).obj G).obj
          (.op V)) := by
      change Subsingleton (G.obj (.op ((Opens.map f).obj V)))
      infer_instance
    refine ⟨V, hVU, ⟨0, ?_⟩, ⟨hy, hyr⟩⟩
    apply Subsingleton.elim

end

end Submission.ClosedPushforwardLocallyBijective
