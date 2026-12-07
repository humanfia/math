/-
Adapted from the accepted proof of the *different* benchmark
`golod_shafarevich_inequality` in lean-eval-solutions, commit
9bc2f37dccb7417d333327218ba9abf73d838a38.  Its trusted
`Solution.lean` was not inspected.  The proof has been relocated under
`Submission.FiniteGS` and is compiled against this workspace's pinned Mathlib.
-/

import Submission.FiniteGS.Defs

namespace Submission.FiniteGS.CohomologyComparison

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open CategoryTheory
open ContinuousCohomology
open TopRep

variable (p : ℕ) [Fact p.Prime] (G : Type) [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G]

noncomputable abbrev topRep : TopRep (ZMod p) G :=
  Submission.FiniteGS.Defs.trivialZModpRep p G

noncomputable abbrev homogeneous : CochainComplex (TopModuleCat (ZMod p)) ℕ :=
  homogeneousCochains (topRep p G)

noncomputable abbrev ordinaryRep : Rep (ZMod p) G :=
  Rep.trivial (ZMod p) G (ZMod p)

noncomputable abbrev homogeneousTermOne : TopModuleCat (ZMod p) :=
  (topRep p G).coind₁.coind₁.invariants

noncomputable abbrev homogeneousTermTwo : TopModuleCat (ZMod p) :=
  (topRep p G).coind₁.coind₁.coind₁.invariants

noncomputable abbrev homogeneousTermThree : TopModuleCat (ZMod p) :=
  (topRep p G).coind₁.coind₁.coind₁.coind₁.invariants

noncomputable def evalOnePair :
    homogeneousTermOne p G →ₗ[ZMod p] (G → ZMod p) where
  toFun F g := F.1 1 g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def ofInhomogeneousOne :
    (G → ZMod p) →ₗ[ZMod p] homogeneousTermOne p G where
  toFun f := by
    refine ⟨⟨fun a ↦ ⟨fun b ↦ f (a⁻¹ * b), continuous_of_discreteTopology⟩,
      continuous_of_discreteTopology⟩, ?_⟩
    intro g
    apply ContinuousMap.ext
    intro a
    apply ContinuousMap.ext
    intro b
    change f ((g⁻¹ * a)⁻¹ * (g⁻¹ * b)) = f (a⁻¹ * b)
    apply congrArg f
    group
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def homogeneousOneEquiv :
    homogeneousTermOne p G ≃ₗ[ZMod p] (G → ZMod p) where
  toLinearMap := evalOnePair p G
  invFun := ofInhomogeneousOne p G
  left_inv F := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro a
    apply ContinuousMap.ext
    intro b
    dsimp only [ofInhomogeneousOne, evalOnePair, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [ContinuousMap.coe_mk]
    change F.1 1 (a⁻¹ * b) = F.1 a b
    have h := F.2 a
    have h' := congrArg (fun x ↦ x a b) h
    change F.1 (a⁻¹ * a) (a⁻¹ * b) = F.1 a b at h'
    simpa only [inv_mul_cancel, inv_one, one_mul] using h'
  right_inv f := by
    ext g
    simp [evalOnePair, ofInhomogeneousOne]

noncomputable def evalOneTriple :
    homogeneousTermTwo p G →ₗ[ZMod p] (G × G → ZMod p) where
  toFun F gh := F.1 1 gh.1 (gh.1 * gh.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def ofInhomogeneousTwo :
    (G × G → ZMod p) →ₗ[ZMod p] homogeneousTermTwo p G where
  toFun f := by
    refine ⟨⟨fun a ↦ ⟨fun b ↦ ⟨fun c ↦ f (a⁻¹ * b, b⁻¹ * c),
      continuous_of_discreteTopology⟩, continuous_of_discreteTopology⟩,
      continuous_of_discreteTopology⟩, ?_⟩
    intro g
    apply ContinuousMap.ext
    intro a
    apply ContinuousMap.ext
    intro b
    apply ContinuousMap.ext
    intro c
    change f ((g⁻¹ * a)⁻¹ * (g⁻¹ * b), (g⁻¹ * b)⁻¹ * (g⁻¹ * c)) =
      f (a⁻¹ * b, b⁻¹ * c)
    apply congrArg f
    ext <;> group
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def homogeneousTwoEquiv :
    homogeneousTermTwo p G ≃ₗ[ZMod p] (G × G → ZMod p) where
  toLinearMap := evalOneTriple p G
  invFun := ofInhomogeneousTwo p G
  left_inv F := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro a
    apply ContinuousMap.ext
    intro b
    apply ContinuousMap.ext
    intro c
    change F.1 1 (a⁻¹ * b) ((a⁻¹ * b) * (b⁻¹ * c)) = F.1 a b c
    rw [show (a⁻¹ * b) * (b⁻¹ * c) = a⁻¹ * c by group]
    have h := F.2 a
    have h' := congrArg (fun x ↦ x a b c) h
    change F.1 (a⁻¹ * a) (a⁻¹ * b) (a⁻¹ * c) = F.1 a b c at h'
    simpa only [inv_mul_cancel] using h'
  right_inv f := by
    ext gh
    simp [evalOneTriple, ofInhomogeneousTwo]

noncomputable def evalOneQuadruple :
    homogeneousTermThree p G →ₗ[ZMod p] (G × G × G → ZMod p) where
  toFun F ghk := F.1 1 ghk.1 (ghk.1 * ghk.2.1)
    (ghk.1 * ghk.2.1 * ghk.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def ofInhomogeneousThree :
    (G × G × G → ZMod p) →ₗ[ZMod p] homogeneousTermThree p G where
  toFun f := by
    refine ⟨⟨fun a ↦ ⟨fun b ↦ ⟨fun c ↦ ⟨fun d ↦
      f (a⁻¹ * b, b⁻¹ * c, c⁻¹ * d), continuous_of_discreteTopology⟩,
      continuous_of_discreteTopology⟩, continuous_of_discreteTopology⟩,
      continuous_of_discreteTopology⟩, ?_⟩
    intro g
    apply ContinuousMap.ext
    intro a
    apply ContinuousMap.ext
    intro b
    apply ContinuousMap.ext
    intro c
    apply ContinuousMap.ext
    intro d
    change f ((g⁻¹ * a)⁻¹ * (g⁻¹ * b), (g⁻¹ * b)⁻¹ * (g⁻¹ * c),
      (g⁻¹ * c)⁻¹ * (g⁻¹ * d)) = f (a⁻¹ * b, b⁻¹ * c, c⁻¹ * d)
    apply congrArg f
    ext <;> group
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def homogeneousThreeEquiv :
    homogeneousTermThree p G ≃ₗ[ZMod p] (G × G × G → ZMod p) where
  toLinearMap := evalOneQuadruple p G
  invFun := ofInhomogeneousThree p G
  left_inv F := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro a
    apply ContinuousMap.ext
    intro b
    apply ContinuousMap.ext
    intro c
    apply ContinuousMap.ext
    intro d
    change F.1 1 (a⁻¹ * b) ((a⁻¹ * b) * (b⁻¹ * c))
      ((a⁻¹ * b) * (b⁻¹ * c) * (c⁻¹ * d)) = F.1 a b c d
    rw [show (a⁻¹ * b) * (b⁻¹ * c) = a⁻¹ * c by group,
      show a⁻¹ * c * (c⁻¹ * d) = a⁻¹ * d by group]
    have h := F.2 a
    have h' := congrArg (fun x ↦ x a b c d) h
    change F.1 (a⁻¹ * a) (a⁻¹ * b) (a⁻¹ * c) (a⁻¹ * d) = F.1 a b c d at h'
    simpa only [inv_mul_cancel] using h'
  right_inv f := by
    ext ghk
    rcases ghk with ⟨g, h, k⟩
    dsimp [evalOneQuadruple, ofInhomogeneousThree]
    apply congrArg f
    ext <;> group

noncomputable def termOneIso :
    (forget₂ (TopModuleCat (ZMod p)) (ModuleCat (ZMod p))).obj
        ((homogeneous p G).X 1) ≅ ModuleCat.of (ZMod p) (G → ZMod p) := by
  change ModuleCat.of (ZMod p) (homogeneousTermOne p G) ≅ _
  exact (homogeneousOneEquiv p G).toModuleIso

noncomputable def termTwoIso :
    (forget₂ (TopModuleCat (ZMod p)) (ModuleCat (ZMod p))).obj
        ((homogeneous p G).X 2) ≅ ModuleCat.of (ZMod p) (G × G → ZMod p) := by
  change ModuleCat.of (ZMod p) (homogeneousTermTwo p G) ≅ _
  exact (homogeneousTwoEquiv p G).toModuleIso

noncomputable def termThreeIso :
    (forget₂ (TopModuleCat (ZMod p)) (ModuleCat (ZMod p))).obj
        ((homogeneous p G).X 3) ≅ ModuleCat.of (ZMod p) (G × G × G → ZMod p) := by
  change ModuleCat.of (ZMod p) (homogeneousTermThree p G) ≅ _
  exact (homogeneousThreeEquiv p G).toModuleIso

noncomputable abbrev forgetTopology :
    TopModuleCat (ZMod p) ⥤ ModuleCat (ZMod p) :=
  forget₂ (TopModuleCat (ZMod p)) (ModuleCat (ZMod p))

noncomputable abbrev mappedHomogeneousShort : ShortComplex (ModuleCat (ZMod p)) :=
  ((homogeneous p G).sc 2).map (forgetTopology p)

/-- The same short complex with the neighboring degrees explicitly fixed as
`1`, `2`, and `3`.  This avoids relying on definitional reduction of the
predecessor and successor chosen by `HomologicalComplex.sc`. -/
noncomputable abbrev mappedHomogeneousExplicit : ShortComplex (ModuleCat (ZMod p)) :=
  ((homogeneous p G).sc' 1 2 3).map (forgetTopology p)

noncomputable def shortTermOneIso :
    (mappedHomogeneousExplicit p G).X₁ ≅
      (groupCohomology.shortComplexH2 (ordinaryRep p G)).X₁ := by
  change (forgetTopology p).obj ((homogeneous p G).X 1) ≅
    ModuleCat.of (ZMod p) (G → ZMod p)
  exact termOneIso p G

noncomputable def shortTermTwoIso :
    (mappedHomogeneousExplicit p G).X₂ ≅
      (groupCohomology.shortComplexH2 (ordinaryRep p G)).X₂ := by
  change (forgetTopology p).obj ((homogeneous p G).X 2) ≅
    ModuleCat.of (ZMod p) (G × G → ZMod p)
  exact termTwoIso p G

noncomputable def shortTermThreeIso :
    (mappedHomogeneousExplicit p G).X₃ ≅
      (groupCohomology.shortComplexH2 (ordinaryRep p G)).X₃ := by
  change (forgetTopology p).obj ((homogeneous p G).X 3) ≅
    ModuleCat.of (ZMod p) (G × G × G → ZMod p)
  exact termThreeIso p G

set_option backward.isDefEq.respectTransparency false in
theorem homogeneous_d_one_apply
    (F : (homogeneous p G).X 1) (g h : G) :
    (((homogeneous p G).d 1 2).hom F).1 1 g (g * h) =
      F.1 1 h - F.1 1 (g * h) + F.1 1 g := by
  rw [TopRep.homogeneousCochains.d_apply]
  rw [TopRep.d_succ, TopRep.hom_sub, ContIntertwiningMap.sub_apply]
  rw [TopRep.hom_ofHom, ContRepresentation.coind₁ι_toFun]
  change F.1 g (g * h) -
      ((TopRep.d (topRep p G) 1).hom (F.1 1)) g (g * h) =
    F.1 1 h - F.1 1 (g * h) + F.1 1 g
  rw [TopRep.d_succ, TopRep.hom_sub, ContIntertwiningMap.sub_apply]
  rw [TopRep.hom_ofHom, ContRepresentation.coind₁ι_toFun]
  change F.1 g (g * h) -
      (F.1 1 (g * h) -
        ((TopRep.d (topRep p G) 0).hom (F.1 1 g)) (g * h)) =
    F.1 1 h - F.1 1 (g * h) + F.1 1 g
  rw [TopRep.d_zero, TopRep.hom_ofHom, ContRepresentation.coind₁ι_toFun]
  have hi := congrArg (fun x ↦ x g (g * h)) (F.2 g)
  change F.1 (g⁻¹ * g) (g⁻¹ * (g * h)) = F.1 g (g * h) at hi
  rw [← hi]
  simp only [inv_mul_cancel, inv_mul_cancel_left]
  abel

set_option backward.isDefEq.respectTransparency false in
theorem homogeneous_d_two_apply
    (F : (homogeneous p G).X 2) (g h k : G) :
    (((homogeneous p G).d 2 3).hom F).1 1 g (g * h) (g * h * k) =
      F.1 1 h (h * k) - F.1 1 (g * h) (g * h * k) +
        F.1 1 g (g * (h * k)) - F.1 1 g (g * h) := by
  rw [TopRep.homogeneousCochains.d_apply]
  rw [TopRep.d_succ, TopRep.hom_sub, ContIntertwiningMap.sub_apply]
  rw [TopRep.hom_ofHom, ContRepresentation.coind₁ι_toFun]
  change F.1 g (g * h) (g * h * k) -
      ((TopRep.d (topRep p G) 2).hom (F.1 1)) g (g * h) (g * h * k) = _
  rw [TopRep.d_succ, TopRep.hom_sub, ContIntertwiningMap.sub_apply]
  rw [TopRep.hom_ofHom, ContRepresentation.coind₁ι_toFun]
  change F.1 g (g * h) (g * h * k) -
      (F.1 1 (g * h) (g * h * k) -
        ((TopRep.d (topRep p G) 1).hom (F.1 1 g)) (g * h) (g * h * k)) = _
  rw [TopRep.d_succ, TopRep.hom_sub, ContIntertwiningMap.sub_apply]
  rw [TopRep.hom_ofHom, ContRepresentation.coind₁ι_toFun]
  change F.1 g (g * h) (g * h * k) -
      (F.1 1 (g * h) (g * h * k) -
        (F.1 1 g (g * h * k) -
          ((TopRep.d (topRep p G) 0).hom (F.1 1 g (g * h))) (g * h * k))) = _
  rw [TopRep.d_zero, TopRep.hom_ofHom, ContRepresentation.coind₁ι_toFun]
  have hi := congrArg (fun x ↦ x g (g * h) (g * h * k)) (F.2 g)
  change F.1 (g⁻¹ * g) (g⁻¹ * (g * h)) (g⁻¹ * (g * h * k)) =
    F.1 g (g * h) (g * h * k) at hi
  rw [← hi]
  simp only [inv_mul_cancel, inv_mul_cancel_left, mul_assoc]
  abel

set_option backward.isDefEq.respectTransparency false in
theorem comm_dOne :
    (shortTermOneIso p G).hom ≫ (groupCohomology.shortComplexH2
      (ordinaryRep p G)).f =
      (mappedHomogeneousExplicit p G).f ≫ (shortTermTwoIso p G).hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro F
  change homogeneousTermOne p G at F
  funext gh
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  dsimp [shortTermOneIso, shortTermTwoIso, termOneIso, termTwoIso,
    homogeneousOneEquiv, homogeneousTwoEquiv, evalOnePair, evalOneTriple,
    mappedHomogeneousExplicit, forgetTopology, homogeneous,
    groupCohomology.shortComplexH2, groupCohomology.d₁₂]
  simp only [LinearEquiv.toModuleIso_hom]
  dsimp [ShortComplex.map, HomologicalComplex.sc',
    HomologicalComplex.shortComplexFunctor']
  change F.1 1 gh.2 - F.1 1 (gh.1 * gh.2) + F.1 1 gh.1 =
    (((homogeneous p G).d 1 2).hom F).1 1 gh.1 (gh.1 * gh.2)
  exact (homogeneous_d_one_apply p G F gh.1 gh.2).symm

set_option backward.isDefEq.respectTransparency false in
theorem comm_dTwo :
    (shortTermTwoIso p G).hom ≫ (groupCohomology.shortComplexH2
      (ordinaryRep p G)).g =
      (mappedHomogeneousExplicit p G).g ≫ (shortTermThreeIso p G).hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro F
  change homogeneousTermTwo p G at F
  funext ghk
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  dsimp [shortTermTwoIso, shortTermThreeIso, termTwoIso, termThreeIso,
    homogeneousTwoEquiv, homogeneousThreeEquiv, evalOneTriple, evalOneQuadruple,
    mappedHomogeneousExplicit, forgetTopology, homogeneous,
    groupCohomology.shortComplexH2, groupCohomology.d₂₃]
  simp only [LinearEquiv.toModuleIso_hom]
  dsimp [ShortComplex.map, HomologicalComplex.sc',
    HomologicalComplex.shortComplexFunctor']
  change F.1 1 ghk.2.1 (ghk.2.1 * ghk.2.2) -
        F.1 1 (ghk.1 * ghk.2.1) (ghk.1 * ghk.2.1 * ghk.2.2) +
        F.1 1 ghk.1 (ghk.1 * (ghk.2.1 * ghk.2.2)) -
        F.1 1 ghk.1 (ghk.1 * ghk.2.1) =
    (((homogeneous p G).d 2 3).hom F).1
      1 ghk.1 (ghk.1 * ghk.2.1) (ghk.1 * ghk.2.1 * ghk.2.2)
  exact (homogeneous_d_two_apply p G F ghk.1 ghk.2.1 ghk.2.2).symm

noncomputable def explicitShortComplexIso :
    mappedHomogeneousExplicit p G ≅
      groupCohomology.shortComplexH2 (ordinaryRep p G) :=
  ShortComplex.isoMk (shortTermOneIso p G) (shortTermTwoIso p G) (shortTermThreeIso p G)
    (comm_dOne p G) (comm_dTwo p G)

noncomputable def normalizeMappedShortIso :
    mappedHomogeneousShort p G ≅ mappedHomogeneousExplicit p G :=
  (forgetTopology p).mapShortComplex.mapIso
    ((homogeneous p G).isoSc' 1 2 3 (by simp) (by simp))

noncomputable def shortComplexIso :
    mappedHomogeneousShort p G ≅
      groupCohomology.shortComplexH2 (ordinaryRep p G) :=
  normalizeMappedShortIso p G ≪≫ explicitShortComplexIso p G

/-- For a discrete group, degree-two continuous cohomology agrees with the
usual inhomogeneous group cohomology. -/
noncomputable def groupH2ContinuousIso :
    groupCohomology.H2 (ordinaryRep p G) ≅
      (forgetTopology p).obj
        (continuousCohomology 2 (topRep p G)) := by
  change groupCohomology.H2 (ordinaryRep p G) ≅
    (forgetTopology p).obj ((homogeneous p G).homology 2)
  exact groupCohomology.H2Iso (ordinaryRep p G) ≪≫
    (groupCohomology.shortComplexH2
      (ordinaryRep p G)).moduleCatLeftHomologyData.homologyIso.symm ≪≫
    (ShortComplex.homologyMapIso (shortComplexIso p G)).symm ≪≫
    ((homogeneous p G).sc 2).mapHomologyIso (forgetTopology p)

noncomputable def groupH2ContinuousLinearEquiv :
    groupCohomology.H2 (ordinaryRep p G) ≃ₗ[ZMod p]
      continuousCohomology 2 (topRep p G) :=
  LinearEquiv.ofBijective (groupH2ContinuousIso p G).hom.hom
    (ConcreteCategory.bijective_of_isIso (groupH2ContinuousIso p G).hom)

end Submission.FiniteGS.CohomologyComparison
