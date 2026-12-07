import Submission.CohomologyRestriction
import Mathlib.CategoryTheory.Generator.Presheaf
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Topology.Sheaves.Flasque

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace Submission.Cech

universe v u

noncomputable section

variable {C : Type u} [Category.{v} C]

noncomputable instance sheafToPresheaf_preservesInjectives
    (J : GrothendieckTopology C) :
    (sheafToPresheaf J AddCommGrpCat.{max u v}).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (sheafificationAdjunction J AddCommGrpCat.{max u v})

namespace FlasqueBridge

noncomputable def freeAbelianYonedaMap {X Y : C} (f : X ⟶ Y) :
    yoneda.obj X ⋙ AddCommGrpCat.free ⟶ yoneda.obj Y ⋙ AddCommGrpCat.free :=
  Functor.whiskerRight (yoneda.map f) AddCommGrpCat.free

instance freeAbelianYonedaMap_mono {X Y : C} (f : X ⟶ Y) [Mono f] :
    Mono (freeAbelianYonedaMap f) := by
  dsimp only [freeAbelianYonedaMap]
  infer_instance

lemma freeYonedaAddEquiv_precomp {X Y : C} (f : X ⟶ Y)
    (P : Cᵒᵖ ⥤ AddCommGrpCat.{v})
    (h : yoneda.obj Y ⋙ AddCommGrpCat.free ⟶ P) :
    Submission.Probe.freeYonedaAddEquiv P X (freeAbelianYonedaMap f ≫ h) =
      P.map f.op (Submission.Probe.freeYonedaAddEquiv P Y h) := by
  let adj := (AddCommGrpCat.adj).whiskerRight Cᵒᵖ
  let L : (Cᵒᵖ ⥤ Type v) ⥤ (Cᵒᵖ ⥤ AddCommGrpCat.{v}) :=
    (Functor.whiskeringRight Cᵒᵖ (Type v) AddCommGrpCat.{v}).obj AddCommGrpCat.free
  change yonedaEquiv (adj.homEquiv (yoneda.obj X) P
      (freeAbelianYonedaMap f ≫ h)) =
    (P ⋙ forget AddCommGrpCat).map f.op
      (yonedaEquiv (adj.homEquiv (yoneda.obj Y) P h))
  change yonedaEquiv (adj.homEquiv (yoneda.obj X) P
      (L.map (yoneda.map f) ≫ h)) = _
  rw [adj.homEquiv_naturality_left]
  exact (yonedaEquiv_naturality _ f).symm

lemma restriction_epi_of_injective {T : Type u} [TopologicalSpace T]
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) [Injective F]
    {U V : (Opens T)ᵒᵖ} (i : U ⟶ V) : Epi (F.obj.map i) := by
  let P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u} := F.obj
  haveI : Injective P := by
    dsimp only [P]
    exact Functor.injective_obj
      (sheafToPresheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) F
  rw [AddCommGrpCat.epi_iff_surjective]
  intro y
  let g : yoneda.obj V.unop ⋙ AddCommGrpCat.free ⟶ P :=
    (Submission.Probe.freeYonedaAddEquiv P V.unop).symm y
  let m : yoneda.obj V.unop ⋙ AddCommGrpCat.free ⟶
      yoneda.obj U.unop ⋙ AddCommGrpCat.free :=
    freeAbelianYonedaMap i.unop
  let h : yoneda.obj U.unop ⋙ AddCommGrpCat.free ⟶ P :=
    Injective.factorThru g m
  refine ⟨Submission.Probe.freeYonedaAddEquiv P U.unop h, ?_⟩
  change P.map i (Submission.Probe.freeYonedaAddEquiv P U.unop h) = y
  rw [show i = i.unop.op by rfl]
  rw [← freeYonedaAddEquiv_precomp]
  change Submission.Probe.freeYonedaAddEquiv P V.unop (m ≫ h) = y
  rw [Injective.comp_factorThru]
  exact (Submission.Probe.freeYonedaAddEquiv P V.unop).apply_symm_apply y

end FlasqueBridge

noncomputable instance isFlasque_of_injective {T : Type u} [TopologicalSpace T]
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) [Injective F] :
    TopCat.Presheaf.IsFlasque (X := TopCat.of T) F.obj where
  epi i := FlasqueBridge.restriction_epi_of_injective F i

end

end Submission.Cech
