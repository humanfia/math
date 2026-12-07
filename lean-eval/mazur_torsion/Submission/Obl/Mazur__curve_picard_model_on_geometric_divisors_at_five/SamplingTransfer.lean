import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.GeometricSampling
import Submission.Lib.GroupHomExtension.Descent
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace GeometricSampling
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
universe u
noncomputable section
variable {S : Scheme.{u}} {V W : Over S}
theorem Samples.of_dense_range (f : V ⟶ W) (h : Samples V)
    (dense : ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S), DenseRange (((Over.pullback t).map f).left)) :
    Samples W := by
  intro ι _ K _ _ t U hU
  let j i := ((Over.pullback (t i)).map f).left
  obtain ⟨B,hfin,het,hs,b,hb⟩ := h K t (fun i => j i ⁻¹ᵁ U i)
    (fun i => (dense _ _).exists_mem_open (U i).isOpen (hU i))
  refine ⟨B,hfin,het,hs,b ≫ f,fun i z => ?_⟩
  rw [← Category.assoc,← fiberLift_natural]
  exact hb i z
theorem Samples.of_iso (e : V ≅ W) (h : Samples V) : Samples W :=
  h.of_dense_range e.hom fun _K _ _ t => (((Over.forget _).mapIso ((Over.pullback t).mapIso e)).hom).homeomorph.surjective.denseRange
theorem eq_of_finite_generic {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyQuasiFinite f] [IrreducibleSpace X]
    {z : X} (hz : f z = f (genericPoint X)) : z = genericPoint X := by
  let D := f ⁻¹' {f (genericPoint X)}
  have : DiscreteTopology D := isDiscrete_iff_discreteTopology.mp (f.isDiscrete_preimage_singleton _)
  let a : D := ⟨genericPoint X,rfl⟩
  let b : D := ⟨z,hz⟩
  have sp : a ⤳ b := Topology.IsInducing.subtypeVal.specializes_iff.mp (genericPoint_specializes z)
  exact (congrArg Subtype.val (specializes_iff_eq.mp sp)).symm
theorem open_of_finite {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] [IrreducibleSpace X]
    (U : X.Opens) (h : U.1.Nonempty) : ∃ V : Y.Opens, V.1.Nonempty ∧ f ⁻¹ᵁ V ≤ U := by
  let V : Y.Opens := ⟨(f '' U.1ᶜ)ᶜ,(f.isClosedMap _ U.isOpen.isClosed_compl).isOpen_compl⟩
  have hg : genericPoint X ∈ U := (genericPoint_specializes h.choose).mem_open U.isOpen h.choose_spec
  refine ⟨V,⟨f (genericPoint X),?_⟩,?_⟩
  · rintro ⟨z,hz,e⟩
    exact hz ((eq_of_finite_generic f e) ▸ hg)
  · intro z hz
    by_contra hn
    exact hz ⟨z,hn,rfl⟩
theorem Samples.finite_etale (f : V ⟶ W) [IsFinite f.left] [Etale f.left] [Surjective f.left]
    (h : Samples W) (irr : ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S),
      IrreducibleSpace ↥(pullback V.hom t)) : Samples V := by
  intro ι _ K _ _ t U hU
  let j i := ((Over.pullback (t i)).map f).left
  have fi (i : ι) : IsFinite (j i) := MorphismProperty.of_isPullback (P := @IsFinite)
    (Submission.Lib.GroupHomExtension.base_change_square (t i) f).flip inferInstance
  have ir (i : ι) : IrreducibleSpace ((Over.pullback (t i)).obj V).left := irr (K i) (t i)
  choose O hO pre using fun i => open_of_finite (j i) (U i) (hU i)
  obtain ⟨B,hfin,het,sur,b,hb⟩ := h K t O hO
  let P := pullback f b
  let u := pullback.fst f b
  let v := pullback.snd f b
  have sq : IsPullback u.left v.left f.left b.left := (IsPullback.of_hasPullback f b).map (Over.forget S)
  have : IsFinite v.left := MorphismProperty.of_isPullback (P := @IsFinite) sq inferInstance
  have : Etale v.left := MorphismProperty.of_isPullback (P := @Etale) sq inferInstance
  have : Surjective v.left := MorphismProperty.of_isPullback (P := @Surjective) sq inferInstance
  have fin : IsFinite P.hom := v.w ▸ inferInstanceAs (IsFinite (v.left ≫ B.hom))
  have et : Etale P.hom := v.w ▸ inferInstanceAs (Etale (v.left ≫ B.hom))
  have sur' : Surjective P.hom := v.w ▸ inferInstanceAs (Surjective (v.left ≫ B.hom))
  refine ⟨P,fin,et,sur',u,fun i z => pre i ?_⟩
  change (fiberLift (z ≫ u) ≫ j i) (IsLocalRing.closedPoint (K i)) ∈ O i
  rw [fiberLift_natural,Category.assoc,show u ≫ f = v ≫ b from pullback.condition,← Category.assoc]
  exact hb i (z ≫ v)
end
end GeometricSampling
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
