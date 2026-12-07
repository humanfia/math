import Mathlib
import ChallengeDeps
import Submission.Obl.dsol_m_cube_projection_isIso.TreeDescent
import Submission.Obl.dsol_m_cube_projection_isIso.Dyadic

/-!
# The dyadic action on `ℤ[Z]` for a contractible `Z`

Given a contraction `h : I × Z → Z` (`h 1 = id`, `h 0 = const z₀`), the map
`ℤ[T] ⊗ ℤ[Z] ⟶ ℤ[Z]`, `[t] ⊗ [y] ↦ [h(b t, y)] - [h(a t, y)]` (`[a t, b t]` the dyadic interval of
the tree point `t`), vanishes on the ends, descends to `ℤ[T]/ℤ[ends]`, and through
`treeDesc : ℤ[ℕ∪∞] ⟶ ℤ[T]/ℤ[ends]` gives `P ⊗ ℤ[Z] ⟶ ℤ[Z]`, `[n] ⊗ [y] ↦ [h(bₙ, y)] - [h(aₙ, y)]`.
Its zeroth slice is `𝟙 - ℤ[const z₀]` and it is invariant under the dyadic split map: a
`DyadicAction` (`contractionDyadicAction`).
-/

open CategoryTheory Limits MonoidalCategory OnePoint LightProfinite LightCondensed
  LightCondensed.Solid LightCondensed.Solid.ProjectiveGeneratorProof

namespace Submission.Obl.dsol_m_cube_projection_isIso

section Contraction

variable {Z : Type} [TopologicalSpace Z] (h : C(unitInterval × Z, Z))

/-- The function on sections underlying `contractMap`. -/
noncomputable def contractFun (g : C(tree, unitInterval)) (S : LightProfinite.{0})
    (t : S ⟶ tree) (y : C(S.toTop, Z)) : C(S.toTop, Z) :=
  ⟨fun s => h (g (t s), y s),
    h.continuous.comp ((g.continuous.comp t.hom.hom.continuous).prodMk y.continuous)⟩

/-- The map `T ⊗ Y ⟶ Y`, `(t, y) ↦ h (g t, y)`, of light condensed sets. -/
noncomputable def contractMap (g : C(tree, unitInterval)) :
    tree.toCondensed ⊗ (TopCat.of Z).toLightCondSet ⟶ (TopCat.of Z).toLightCondSet where
  hom := {
    app S := ↾(fun p : (S.unop ⟶ tree) × C(S.unop.toTop, Z) => contractFun h g S.unop p.1 p.2)
    naturality := by
      intro S T f
      rfl }

lemma contractMap_app (g : C(tree, unitInterval)) (S : LightProfinite.{0}) (t : S ⟶ tree)
    (y : C(S.toTop, Z)) : (contractMap h g).hom.app ⟨S⟩ (t, y) = contractFun h g S t y := rfl

lemma contract_precomp_eq {V : LightProfinite.{0}} (φ : V ⟶ tree) (g g' : C(tree, unitInterval))
    (hgg : ∀ v, g (φ v) = g' (φ v)) :
    (lightProfiniteToLightCondSet.map φ ▷ (TopCat.of Z).toLightCondSet) ≫ contractMap h g =
      (lightProfiniteToLightCondSet.map φ ▷ (TopCat.of Z).toLightCondSet) ≫ contractMap h g' := by
  ext S p
  obtain ⟨t, y⟩ := p
  let t' : S.unop ⟶ V := t
  let y' : C(S.unop.toTop, Z) := y
  change contractFun h g S.unop (t' ≫ φ) y' = contractFun h g' S.unop (t' ≫ φ) y'
  apply ContinuousMap.ext
  intro s
  change h (g (φ (t' s)), y' s) = h (g' (φ (t' s)), y' s)
  rw [hgg]

lemma contract_precomp (φ : tree ⟶ tree) (g : C(tree, unitInterval)) :
    (lightProfiniteToLightCondSet.map φ ▷ (TopCat.of Z).toLightCondSet) ≫ contractMap h g =
      contractMap h (g.comp φ.hom.hom) := by
  ext S ⟨t, y⟩
  rfl

lemma contract_root (ψ : 𝟙_ LightCondSet.{0} ⟶ ptLP.toCondensed) (g : C(tree, unitInterval))
    (k : C(Z, Z)) (hk : ∀ x y, h (g (treeRoot x), y) = k y) :
    (λ_ (TopCat.of Z).toLightCondSet).inv ≫ ((ψ ≫ lightProfiniteToLightCondSet.map treeRoot) ▷
      (TopCat.of Z).toLightCondSet) ≫ contractMap h g = topCatToLightCondSet.map (TopCat.ofHom k) := by
  ext S y
  let y' : C(S.unop.toTop, Z) := y
  let u : S.unop ⟶ ptLP := ψ.hom.app S PUnit.unit
  change contractFun h g S.unop (u ≫ treeRoot) y' = k.comp y'
  apply ContinuousMap.ext
  intro s
  exact hk (u s) (y' s)

end Contraction

section Action

variable {Z : Type} [TopologicalSpace Z] (h : C(unitInterval × Z, Z))

/-- The left endpoint, as a map to the unit interval. -/
noncomputable def gA : C(tree, unitInterval) :=
  ⟨fun p => ⟨treeA p, treeA_mem p⟩, continuous_treeA.subtype_mk _⟩

/-- The right endpoint, as a map to the unit interval. -/
noncomputable def gB : C(tree, unitInterval) :=
  ⟨fun p => ⟨treeB p, treeB_mem p⟩, continuous_treeB.subtype_mk _⟩

/-- `ℤ[T] ⊗ ℤ[Y] ⟶ ℤ[Y]`: `[t] ⊗ [y] ↦ [h(b t, y)] - [h(a t, y)]`. -/
noncomputable def treeAct :
    freeLP.obj tree ⊗ (free ℤ).obj (TopCat.of Z).toLightCondSet ⟶ (free ℤ).obj (TopCat.of Z).toLightCondSet :=
  Functor.LaxMonoidal.μ (free ℤ) tree.toCondensed (TopCat.of Z).toLightCondSet ≫
    ((free ℤ).map (contractMap h gB) - (free ℤ).map (contractMap h gA))

lemma whisker_treeAct {V : LightProfinite.{0}} (φ : V ⟶ tree) :
    (freeLP.map φ ▷ (free ℤ).obj (TopCat.of Z).toLightCondSet) ≫ treeAct h =
      Functor.LaxMonoidal.μ (free ℤ) V.toCondensed (TopCat.of Z).toLightCondSet ≫
        ((free ℤ).map ((lightProfiniteToLightCondSet.map φ ▷ (TopCat.of Z).toLightCondSet) ≫ contractMap h gB) -
          (free ℤ).map ((lightProfiniteToLightCondSet.map φ ▷ (TopCat.of Z).toLightCondSet) ≫
            contractMap h gA)) := by
  have := Functor.LaxMonoidal.μ_natural_left (free ℤ) (lightProfiniteToLightCondSet.map φ)
    (TopCat.of Z).toLightCondSet
  simp only [treeAct, freeLP, Functor.comp_map]
  rw [reassoc_of% this, Preadditive.comp_sub, Preadditive.comp_sub, Functor.map_comp,
    Functor.map_comp, Preadditive.comp_sub]

lemma cantorIncl_treeAct :
    (freeLP.map cantorIncl ▷ (free ℤ).obj (TopCat.of Z).toLightCondSet) ≫ treeAct h = 0 := by
  rw [whisker_treeAct, contract_precomp_eq h cantorIncl gB gA
    (fun c => Subtype.ext (treeA_cantorIncl c).symm), sub_self, comp_zero]

/-- `treeAct` descends to `ℤ[T]/ℤ[ends] ⊗ ℤ[Y]`. -/
noncomputable def quotAct : treeQuot ⊗ (free ℤ).obj (TopCat.of Z).toLightCondSet ⟶ (free ℤ).obj (TopCat.of Z).toLightCondSet :=
  (PreservesCoequalizer.iso (tensorRight ((free ℤ).obj (TopCat.of Z).toLightCondSet))
    (freeLP.map cantorIncl) 0).inv ≫ coequalizer.desc (treeAct h) (by
      change (freeLP.map cantorIncl ▷ (free ℤ).obj (TopCat.of Z).toLightCondSet) ≫ treeAct h =
        ((0 : freeLP.obj cantor ⟶ freeLP.obj tree) ▷ (free ℤ).obj (TopCat.of Z).toLightCondSet) ≫ treeAct h
      rw [cantorIncl_treeAct, MonoidalPreadditive.zero_whiskerRight, zero_comp])

lemma treeQuotπ_quotAct :
    (treeQuotπ ▷ (free ℤ).obj (TopCat.of Z).toLightCondSet) ≫ quotAct h = treeAct h := by
  dsimp [quotAct, treeQuotπ, treeQuot]
  simpa using (map_π_preserves_coequalizer_inv_desc (G := tensorRight ((free ℤ).obj (TopCat.of Z).toLightCondSet))
    (f := freeLP.map cantorIncl) (g := 0) (k := treeAct h) _)

end Action


section PAction

variable {Z : Type} [TopologicalSpace Z] (h : C(unitInterval × Z, Z))

/-- The numerator `ℤ[ℕ∪∞] ⊗ ℤ[Y] ⟶ ℤ[Y]` of the dyadic action. -/
noncomputable def numerAct :
    freeLP.obj ℕ∪{∞} ⊗ (free ℤ).obj (TopCat.of Z).toLightCondSet ⟶ (free ℤ).obj (TopCat.of Z).toLightCondSet :=
  (treeDesc ▷ _) ≫ quotAct h

lemma numerAct_kills : (P_map ▷ (free ℤ).obj (TopCat.of Z).toLightCondSet) ≫ numerAct h = 0 := by
  rw [numerAct, ← comp_whiskerRight_assoc, P_map_treeDesc, MonoidalPreadditive.zero_whiskerRight,
    zero_comp]

/-- The dyadic action `P ⊗ ℤ[Y] ⟶ ℤ[Y]` attached to the contraction `h`. -/
noncomputable def pAct : P ⊗ (free ℤ).obj (TopCat.of Z).toLightCondSet ⟶ (free ℤ).obj (TopCat.of Z).toLightCondSet :=
  pTensorDesc _ _ (numerAct h) (numerAct_kills h)

lemma freePointIsoUnit_inv' : freePointIsoUnit.inv =
    Functor.LaxMonoidal.ε (free ℤ) ≫ (free ℤ).map (Functor.LaxMonoidal.ε lightProfiniteToLightCondSet) := by
  simp [freePointIsoUnit]

lemma freeNatBasis_zero_treeDesc :
    freeNatBasis 0 ≫ treeDesc = (freePointIsoUnit.inv ≫ freeLP.map treeRoot) ≫ treeQuotπ := by
  have h1 := treeProj_treeDesc
  simp only [freeLP, Functor.comp_map] at h1 ⊢
  rw [freeNatBasis, ← treeRoot_proj, Functor.map_comp, Functor.map_comp, Category.assoc,
    Category.assoc, Category.assoc, h1]

lemma pAct_firstSlice (y₀ : Z) (h1 : ∀ y, h (1, y) = y) (h0 : ∀ y, h (0, y) = y₀) :
    pBasisTensorSlice ((free ℤ).obj (TopCat.of Z).toLightCondSet) 0 ≫ pAct h =
      𝟙 _ - (free ℤ).map (topCatToLightCondSet.map
        (TopCat.ofHom (ContinuousMap.const Z y₀))) := by
  rw [pAct, pBasisTensorSlice, pTensorDesc_slice, numeratorSlice, numerAct,
    ← comp_whiskerRight_assoc, freeNatBasis_zero_treeDesc, comp_whiskerRight_assoc,
    treeQuotπ_quotAct, comp_whiskerRight_assoc, whisker_treeAct, freePointIsoUnit_inv',
    comp_whiskerRight_assoc]
  erw [Functor.LaxMonoidal.μ_natural_left_assoc]
  rw [Functor.LaxMonoidal.left_unitality_inv_assoc]
  simp only [Preadditive.comp_sub, ← Functor.map_comp, ← comp_whiskerRight_assoc]
  rw [contract_root h _ gB (ContinuousMap.id Z) (fun x y => by
      rw [show gB (treeRoot x) = 1 from Subtype.ext (treeB_root x)]; exact h1 y),
    contract_root h _ gA (ContinuousMap.const Z y₀) (fun x y => by
      rw [show gA (treeRoot x) = 0 from Subtype.ext (treeA_root x)]; exact h0 y)]
  rw [show TopCat.ofHom (ContinuousMap.id Z) = 𝟙 (TopCat.of Z) from rfl, CategoryTheory.Functor.map_id]
  congr 1
  exact CategoryTheory.Functor.map_id _ _

lemma gB_left : gB.comp treeLeft.hom.hom = gA.comp treeRight.hom.hom := by
  ext p
  exact treeB_left p

lemma gA_left : gA.comp treeLeft.hom.hom = gA := by
  ext p
  exact treeA_left p

lemma gB_right : gB.comp treeRight.hom.hom = gB := by
  ext p
  exact treeB_right p

lemma epi_freeLP_treeProj : Epi (freeLP.map treeProj) := by
  haveI : Epi treeProj := (LightProfinite.epi_iff_surjective _).mpr treeProj_surjective
  infer_instance

lemma treeProj_freeOddMap : freeLP.map treeProj ≫ freeOddMap = freeLP.map treeLeft ≫ freeLP.map treeProj := by
  rw [freeOddMap, ← Functor.map_comp, ← Functor.map_comp, treeLeft_proj]

lemma treeProj_freeEvenMap :
    freeLP.map treeProj ≫ freeEvenMap = freeLP.map treeRight ≫ freeLP.map treeProj := by
  rw [freeEvenMap, ← Functor.map_comp, ← Functor.map_comp, treeRight_proj]

lemma treeDesc_split :
    freeLP.map treeProj ≫ (freeOddMap + freeEvenMap) ≫ treeDesc =
      freeLP.map treeLeft ≫ treeQuotπ + freeLP.map treeRight ≫ treeQuotπ := by
  have e1 : freeLP.map treeProj ≫ freeOddMap ≫ treeDesc = freeLP.map treeLeft ≫ treeQuotπ := by
    rw [← Category.assoc, treeProj_freeOddMap, Category.assoc, treeProj_treeDesc]
  have e2 : freeLP.map treeProj ≫ freeEvenMap ≫ treeDesc = freeLP.map treeRight ≫ treeQuotπ := by
    rw [← Category.assoc, treeProj_freeEvenMap, Category.assoc, treeProj_treeDesc]
  rw [Preadditive.add_comp, Preadditive.comp_add, e1, e2]

lemma numerAct_split :
    ((freeOddMap + freeEvenMap) ▷ (free ℤ).obj (TopCat.of Z).toLightCondSet) ≫ numerAct h =
      numerAct h := by
  haveI : Epi (freeLP.map treeProj) := epi_freeLP_treeProj
  haveI : Epi (freeLP.map treeProj ▷ (free ℤ).obj (TopCat.of Z).toLightCondSet) := by
    change Epi ((tensorRight ((free ℤ).obj (TopCat.of Z).toLightCondSet)).map (freeLP.map treeProj))
    infer_instance
  apply (cancel_epi (freeLP.map treeProj ▷ (free ℤ).obj (TopCat.of Z).toLightCondSet)).1
  rw [numerAct, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
    Category.assoc, treeDesc_split, treeProj_treeDesc, treeQuotπ_quotAct,
    MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, comp_whiskerRight_assoc,
    comp_whiskerRight_assoc, treeQuotπ_quotAct, whisker_treeAct, whisker_treeAct,
    contract_precomp, contract_precomp, contract_precomp, contract_precomp, gB_left, gA_left,
    gB_right, treeAct]
  rw [← Preadditive.comp_add]
  congr 1
  abel

lemma pAct_split :
    (pSplitMap ▷ (free ℤ).obj (TopCat.of Z).toLightCondSet) ≫ pAct h = pAct h := by
  haveI : Epi (P_proj ▷ (free ℤ).obj (TopCat.of Z).toLightCondSet) := epi_P_proj_tensor _
  apply (cancel_epi (P_proj ▷ (free ℤ).obj (TopCat.of Z).toLightCondSet)).1
  rw [← comp_whiskerRight_assoc, P_proj_comp_pSplitMap, comp_whiskerRight_assoc, pAct,
    pTensorDesc_comp_proj, numerAct_split]

/-- The dyadic action attached to a contraction `h` of `Z` onto `z₀`. -/
noncomputable def contractionDyadicAction (z₀ : Z) (h1 : ∀ y, h (1, y) = y)
    (h0 : ∀ y, h (0, y) = z₀) :
    DyadicAction ((free ℤ).obj (TopCat.of Z).toLightCondSet)
      (𝟙 _ - (free ℤ).map (topCatToLightCondSet.map (TopCat.ofHom (ContinuousMap.const Z z₀)))) where
  action := pAct h
  firstSlice := pAct_firstSlice h z₀ h1 h0
  split_action := pAct_split h

end PAction

end Submission.Obl.dsol_m_cube_projection_isIso
