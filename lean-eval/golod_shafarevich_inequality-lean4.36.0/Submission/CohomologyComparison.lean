import ChallengeDeps

namespace Submission.CohomologyComparison

open CategoryTheory

variable (p : ℕ) [Fact p.Prime] (G : Type) [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G]

noncomputable abbrev topRep : TopRep (ZMod p) G :=
  LeanEval.GroupTheory.trivialZModpRep p G

noncomputable abbrev homogeneous : CochainComplex (TopModuleCat (ZMod p)) ℕ :=
  TopRep.homogeneousCochains (topRep p G)

noncomputable abbrev ordinaryRep : Rep (ZMod p) G :=
  Rep.trivial (ZMod p) G (ZMod p)

noncomputable abbrev rep0 : ContRepresentation (ZMod p) G (ZMod p) :=
  ContRepresentation.trivial (ZMod p) G (ZMod p)

noncomputable abbrev rep1 : ContRepresentation (ZMod p) G C(G, ZMod p) :=
  (rep0 p G).coind₁

noncomputable abbrev rep2 : ContRepresentation (ZMod p) G C(G, C(G, ZMod p)) :=
  (rep1 p G).coind₁

noncomputable abbrev rep3 : ContRepresentation (ZMod p) G C(G, C(G, C(G, ZMod p))) :=
  (rep2 p G).coind₁

noncomputable abbrev rep4 :
    ContRepresentation (ZMod p) G C(G, C(G, C(G, C(G, ZMod p)))) :=
  (rep3 p G).coind₁

noncomputable abbrev homogeneousTermOne : Submodule (ZMod p) C(G, C(G, ZMod p)) :=
  (rep2 p G).invariants

noncomputable abbrev homogeneousTermTwo :
    Submodule (ZMod p) C(G, C(G, C(G, ZMod p))) :=
  (rep3 p G).invariants

noncomputable abbrev homogeneousTermThree :
    Submodule (ZMod p) C(G, C(G, C(G, C(G, ZMod p)))) :=
  (rep4 p G).invariants

/-! Explicit forms of the differentials of the resolution. -/

noncomputable def d0fun (v : ZMod p) : C(G, ZMod p) :=
  (TopRep.d (topRep p G) 0).hom v

noncomputable def d1fun (F : C(G, ZMod p)) : C(G, C(G, ZMod p)) :=
  (TopRep.d (topRep p G) 1).hom F

noncomputable def d2fun (F : C(G, C(G, ZMod p))) : C(G, C(G, C(G, ZMod p))) :=
  (TopRep.d (topRep p G) 2).hom F

noncomputable def d3fun (F : C(G, C(G, C(G, ZMod p)))) :
    C(G, C(G, C(G, C(G, ZMod p)))) :=
  (TopRep.d (topRep p G) 3).hom F

theorem d0fun_apply (v : ZMod p) (a : G) : d0fun p G v a = v := rfl

theorem d1fun_apply (F : C(G, ZMod p)) (a : G) :
    d1fun p G F a = F - d0fun p G (F a) := rfl

theorem d2fun_apply (F : C(G, C(G, ZMod p))) (a : G) :
    d2fun p G F a = F - d1fun p G (F a) := rfl

theorem d3fun_apply (F : C(G, C(G, C(G, ZMod p)))) (a : G) :
    d3fun p G F a = F - d2fun p G (F a) := rfl

theorem mem_termOne (F : homogeneousTermOne p G) (g a b : G) :
    F.1 (g⁻¹ * a) (g⁻¹ * b) = F.1 a b := by
  have h := congrArg (fun x : C(G, C(G, ZMod p)) ↦ x a b)
    ((ContRepresentation.mem_invariants _).1 F.2 g)
  exact h

theorem mem_termTwo (F : homogeneousTermTwo p G) (g a b c : G) :
    F.1 (g⁻¹ * a) (g⁻¹ * b) (g⁻¹ * c) = F.1 a b c := by
  have h := congrArg (fun x : C(G, C(G, C(G, ZMod p))) ↦ x a b c)
    ((ContRepresentation.mem_invariants _).1 F.2 g)
  exact h

theorem mem_termThree (F : homogeneousTermThree p G) (g a b c d : G) :
    F.1 (g⁻¹ * a) (g⁻¹ * b) (g⁻¹ * c) (g⁻¹ * d) = F.1 a b c d := by
  have h := congrArg (fun x : C(G, C(G, C(G, C(G, ZMod p)))) ↦ x a b c d)
    ((ContRepresentation.mem_invariants _).1 F.2 g)
  exact h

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
    rw [ContRepresentation.mem_invariants]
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
    change F.1 1 (a⁻¹ * b) = F.1 a b
    have h' := mem_termOne p G F a a b
    simpa only [inv_mul_cancel] using h'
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
    rw [ContRepresentation.mem_invariants]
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
    have h' := mem_termTwo p G F a a b c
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
    rw [ContRepresentation.mem_invariants]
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
    have h' := mem_termThree p G F a a b c d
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

theorem comm_dOne :
    (shortTermOneIso p G).hom ≫ (groupCohomology.shortComplexH2
      (ordinaryRep p G)).f =
      (mappedHomogeneousExplicit p G).f ≫ (shortTermTwoIso p G).hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro F
  change homogeneousTermOne p G at F
  funext gh
  change (ordinaryRep p G).ρ gh.1 (F.1 1 gh.2) - F.1 1 (gh.1 * gh.2) + F.1 1 gh.1 =
    d2fun p G F.1 1 gh.1 (gh.1 * gh.2)
  rw [Rep.trivial_ρ_apply]
  simp only [d2fun_apply, d1fun_apply, d0fun_apply, ContinuousMap.sub_apply]
  have hfirst : F.1 1 gh.2 = F.1 gh.1 (gh.1 * gh.2) := by
    have h' := mem_termOne p G F gh.1 gh.1 (gh.1 * gh.2)
    simpa only [inv_mul_cancel, inv_mul_cancel_left] using h'
  rw [hfirst]
  abel

theorem comm_dTwo :
    (shortTermTwoIso p G).hom ≫ (groupCohomology.shortComplexH2
      (ordinaryRep p G)).g =
      (mappedHomogeneousExplicit p G).g ≫ (shortTermThreeIso p G).hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro F
  change homogeneousTermTwo p G at F
  funext ghk
  change (ordinaryRep p G).ρ ghk.1 (F.1 1 ghk.2.1 (ghk.2.1 * ghk.2.2)) -
        F.1 1 (ghk.1 * ghk.2.1) (ghk.1 * ghk.2.1 * ghk.2.2) +
        F.1 1 ghk.1 (ghk.1 * (ghk.2.1 * ghk.2.2)) -
        F.1 1 ghk.1 (ghk.1 * ghk.2.1) =
    d3fun p G F.1 1 ghk.1 (ghk.1 * ghk.2.1) (ghk.1 * ghk.2.1 * ghk.2.2)
  rw [Rep.trivial_ρ_apply]
  simp only [d3fun_apply, d2fun_apply, d1fun_apply, d0fun_apply, ContinuousMap.sub_apply]
  have hfirst : F.1 1 ghk.2.1 (ghk.2.1 * ghk.2.2) =
      F.1 ghk.1 (ghk.1 * ghk.2.1) (ghk.1 * ghk.2.1 * ghk.2.2) := by
    have h' := mem_termTwo p G F ghk.1 ghk.1 (ghk.1 * ghk.2.1)
      (ghk.1 * ghk.2.1 * ghk.2.2)
    simpa only [inv_mul_cancel, inv_mul_cancel_left, mul_assoc] using h'
  rw [hfirst]
  simp only [mul_assoc]
  abel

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
      (forgetTopology p).obj (continuousCohomology 2 (topRep p G)) := by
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

end Submission.CohomologyComparison
