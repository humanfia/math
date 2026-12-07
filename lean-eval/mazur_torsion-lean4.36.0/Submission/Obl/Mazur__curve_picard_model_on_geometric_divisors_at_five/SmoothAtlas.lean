import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.OpenChart
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.PicardSheaf
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open TotalPresheaf Scheme.LocalRepresentability
universe u
noncomputable section
variable {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u} {ι : Type u}
    (H : ι → OpenChart F) (cover : ∀ (T : Over S) (a : F.obj (op T)) (x : T.left),
      ∃ i, x ∈ (H i).locus a)
namespace OpenChart
include cover in
theorem locallySurjective : Presheaf.IsLocallySurjective Scheme.zariskiTopology
    (Sigma.desc (fun i => (H i).map)) := by
  constructor
  rintro Y (a : Element F Y)
  let U (i) : Y.Opens := (H i).locus a.value
  have hU : IsOpenCover U := .mk (top_unique fun x _ => Opens.mem_iSup.mpr (cover _ a.value x))
  let 𝒰 := Scheme.openCoverOfIsOpenCover Y U hU
  apply Scheme.mem_grothendieckTopology_iff.mpr
  refine ⟨𝒰, ?_⟩
  rintro _ _ ⟨i⟩
  obtain ⟨f, hf⟩ := ((H i).restrict_factors (U i).ι a).mpr (by simp [U])
  refine ⟨(Sigma.ι (fun i => yoneda.obj (H i).space.left) i).app (op (U i : Scheme)) f, ?_⟩
  change (Sigma.ι _ i ≫ Sigma.desc (fun i => (H i).map)).app _ f = _
  rw [Sigma.ι_comp_desc]
  exact hf
include cover in
/-- Glue the atlas and compute smoothness on its open charts. -/
theorem smooth_representation (hF : Presheaf.IsSheaf Scheme.zariskiTopology (TotalPresheaf.functor F))
    (hs : ∀ i, Smooth (H i).space.hom) :
    ∃ P : Over S, Smooth P.hom ∧ Nonempty (F.RepresentableBy P) := by
  let G : Sheaf Scheme.zariskiTopology (Type u) := ⟨_,hF⟩
  let f (i) : yoneda.obj (H i).space.left ⟶ G.1 := (H i).map
  have hf (i) : IsOpenImmersion.presheaf (f i) := (H i).isOpenImmersion
  have : Presheaf.IsLocallySurjective Scheme.zariskiTopology (Sigma.desc f) :=
    locallySurjective H cover
  let r : (TotalPresheaf.functor F).RepresentableBy (glueData hf).glued := representableBy hf
  refine ⟨Over.mk (structureMap r), ?_, ⟨relative r⟩⟩
  have : IsZariskiLocalAtSource (@Smooth.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth) (Q := RingHom.Smooth)
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth) (glueData hf).openCover).mpr
  intro i
  change Smooth (toGlued hf i ≫ structureMap r)
  rw [← base_homEquiv]
  have he : r.homEquiv (toGlued hf i) = (H i).universal :=
    (yonedaGluedToSheaf_app_toGlued hf).trans (yonedaEquiv.apply_symm_apply _)
  rw [he]
  exact hs i
end OpenChart
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
