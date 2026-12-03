import Mathlib
import Submission.Obl.hs304_doldkan_bar_delooping_comparison.RationalComplexes

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-!
Chain homotopies of normalized Moore maps induce homotopies after forgetting
the additive structure.  The cylinder is a degreewise copower by the simplicial
interval.  The proof uses Dold--Kan fullness to extend a chain homotopy across
this cylinder.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive Opposite
open AlgebraicTopology
open scoped Simplicial

namespace Submission.Obl.hs304_doldkan_bar_delooping_comparison

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{0} C]

/-- A simplicial object tensored with a simplicial set using copowers. -/
@[implicit_reducible]
def copower (A : SimplicialObject C) (I : SSet.{0}) : SimplicialObject C where
  obj Δ := ∐ fun _ : I.obj Δ => A.obj Δ
  map φ := Sigma.map' (I.map φ) (fun _ => A.map φ)
  map_id Δ := by
    apply Sigma.hom_ext
    intro i
    simp
  map_comp φ ψ := by
    apply Sigma.hom_ext
    intro i
    simp [Functor.map_comp]

@[reassoc (attr := simp)]
lemma copower_ι_map (A : SimplicialObject C) (I : SSet.{0})
    {Δ Δ' : SimplexCategoryᵒᵖ} (φ : Δ ⟶ Δ') (i : I.obj Δ) :
    Sigma.ι (fun _ : I.obj Δ => A.obj Δ) i ≫ (copower A I).map φ =
      A.map φ ≫ Sigma.ι (fun _ : I.obj Δ' => A.obj Δ') (I.map φ i) := by
  simp [copower]

/-- Collapse the indexing set of the copower. -/
def copowerProjection (A : SimplicialObject C) (I : SSet.{0}) : copower A I ⟶ A where
  app Δ := Sigma.desc fun _ : I.obj Δ => 𝟙 (A.obj Δ)
  naturality Δ Δ' φ := by
    apply Sigma.hom_ext
    intro i
    simp [copower]

/-- The copy of `A` over a vertex of the interval. -/
def cylinderEndpoint (A : SimplicialObject C) (e : Fin 2) : A ⟶ copower A Δ[1] where
  app Δ := Sigma.ι (fun _ : (Δ[1] : SSet.{0}).obj Δ => A.obj Δ)
    (SSet.stdSimplex.const 1 e Δ)
  naturality Δ Δ' φ := by
    simp only [copower_ι_map]
    congr 1

@[reassoc (attr := simp)]
lemma cylinderEndpoint_projection (A : SimplicialObject C) (e : Fin 2) :
    cylinderEndpoint A e ≫ copowerProjection A Δ[1] = 𝟙 A := by
  ext Δ
  simp [cylinderEndpoint, copowerProjection]

private lemma interval_endpoints_ne (Δ : SimplexCategoryᵒᵖ) :
    SSet.stdSimplex.const.{0} 1 (0 : Fin 2) Δ ≠
      SSet.stdSimplex.const.{0} 1 (1 : Fin 2) Δ := by
  intro h
  have h' : (0 : Fin 2) = 1 :=
    congrArg (fun t : (Δ[1] : SSet.{0}).obj Δ =>
      (SSet.stdSimplex.objEquiv t).toOrderHom 0) h
  exact (by decide : (0 : Fin 2) ≠ 1) h'

variable {A B : SimplicialObject C} {f g : A ⟶ B}

/-- An arbitrary extension of the components of a chain homotopy to the cylinder.
Only its values on the two endpoint copies will be used. -/
def cylinderHomotopyFamily
    (H : _root_.Homotopy ((alternatingFaceMapComplex C).map f)
      ((alternatingFaceMapComplex C).map g))
    (i j : ℕ) : ((alternatingFaceMapComplex C).obj (copower A Δ[1])).X i ⟶
      ((alternatingFaceMapComplex C).obj B).X j :=
  Sigma.desc fun t : (Δ[1] : SSet.{0}) _⦋i⦌ =>
    if t = SSet.stdSimplex.const 1 1 (op ⦋i⦌) then H.hom i j else 0

@[reassoc (attr := simp)]
lemma cylinderEndpoint_zero_family
    (H : _root_.Homotopy ((alternatingFaceMapComplex C).map f)
      ((alternatingFaceMapComplex C).map g)) (i j : ℕ) :
    ((alternatingFaceMapComplex C).map (cylinderEndpoint A 0)).f i ≫
      cylinderHomotopyFamily H i j = 0 := by
  simp [cylinderHomotopyFamily, cylinderEndpoint, interval_endpoints_ne]

@[reassoc (attr := simp)]
lemma cylinderEndpoint_one_family
    (H : _root_.Homotopy ((alternatingFaceMapComplex C).map f)
      ((alternatingFaceMapComplex C).map g)) (i j : ℕ) :
    ((alternatingFaceMapComplex C).map (cylinderEndpoint A 1)).f i ≫
      cylinderHomotopyFamily H i j = H.hom i j := by
  simp [cylinderHomotopyFamily, cylinderEndpoint]

/-- A chain map on the alternating complex of the cylinder with the given
endpoint values. -/
def cylinderChainMap
    (H : _root_.Homotopy ((alternatingFaceMapComplex C).map f)
      ((alternatingFaceMapComplex C).map g)) :
    (alternatingFaceMapComplex C).obj (copower A Δ[1]) ⟶
      (alternatingFaceMapComplex C).obj B :=
  (alternatingFaceMapComplex C).map (copowerProjection A Δ[1] ≫ f) -
    _root_.Homotopy.nullHomotopicMap (cylinderHomotopyFamily H)

@[reassoc (attr := simp)]
lemma cylinderEndpoint_zero_chainMap
    (H : _root_.Homotopy ((alternatingFaceMapComplex C).map f)
      ((alternatingFaceMapComplex C).map g)) :
    (alternatingFaceMapComplex C).map (cylinderEndpoint A 0) ≫
      cylinderChainMap H = (alternatingFaceMapComplex C).map f := by
  rw [cylinderChainMap, comp_sub, _root_.Homotopy.comp_nullHomotopicMap]
  simp only [cylinderEndpoint_zero_family]
  have hz : (_root_.Homotopy.nullHomotopicMap (fun i j =>
      (0 : ((alternatingFaceMapComplex C).obj A).X i ⟶
        ((alternatingFaceMapComplex C).obj B).X j))) = 0 := by
    ext i
    simp [_root_.Homotopy.nullHomotopicMap, _root_.dNext, _root_.prevD]
  rw [hz, sub_zero, ← Functor.map_comp]
  simp

@[reassoc (attr := simp)]
lemma cylinderEndpoint_one_chainMap
    (H : _root_.Homotopy ((alternatingFaceMapComplex C).map f)
      ((alternatingFaceMapComplex C).map g)) :
    (alternatingFaceMapComplex C).map (cylinderEndpoint A 1) ≫
      cylinderChainMap H = (alternatingFaceMapComplex C).map g := by
  rw [cylinderChainMap, comp_sub, _root_.Homotopy.comp_nullHomotopicMap]
  simp only [cylinderEndpoint_one_family]
  rw [← Functor.map_comp]
  simp only [cylinderEndpoint_projection_assoc]
  ext i
  dsimp [_root_.Homotopy.nullHomotopicMap]
  have h := H.comm i
  dsimp at h
  rw [h]
  abel

local instance normalizedFull : (normalizedMooreComplex C).Full := by
  change (CategoryTheory.Abelian.DoldKan.equivalence (A := C)).functor.Full
  infer_instance

local instance normalizedFaithful : (normalizedMooreComplex C).Faithful := by
  change (CategoryTheory.Abelian.DoldKan.equivalence (A := C)).functor.Faithful
  infer_instance

/-- The normalized chain map induced by the extension across the cylinder. -/
def normalizedCylinderMap
    (H : _root_.Homotopy ((alternatingFaceMapComplex C).map f)
      ((alternatingFaceMapComplex C).map g)) :
    (normalizedMooreComplex C).obj (copower A Δ[1]) ⟶
      (normalizedMooreComplex C).obj B :=
  inclusionOfMooreComplexMap _ ≫ cylinderChainMap H ≫
    DoldKan.PInftyToNormalizedMooreComplex B

@[reassoc (attr := simp)]
lemma cylinderEndpoint_zero_normalizedMap
    (H : _root_.Homotopy ((alternatingFaceMapComplex C).map f)
      ((alternatingFaceMapComplex C).map g)) :
    (normalizedMooreComplex C).map (cylinderEndpoint A 0) ≫
      normalizedCylinderMap H = (normalizedMooreComplex C).map f := by
  have hi : (normalizedMooreComplex C).map (cylinderEndpoint A 0) ≫
      inclusionOfMooreComplexMap (copower A Δ[1]) =
      inclusionOfMooreComplexMap A ≫
        (alternatingFaceMapComplex C).map (cylinderEndpoint A 0) :=
    (inclusionOfMooreComplex C).naturality _
  have hp : (alternatingFaceMapComplex C).map f ≫
      DoldKan.PInftyToNormalizedMooreComplex B =
      DoldKan.PInftyToNormalizedMooreComplex A ≫ (normalizedMooreComplex C).map f :=
    DoldKan.PInftyToNormalizedMooreComplex_naturality f
  rw [normalizedCylinderMap, ← Category.assoc, hi]
  simp only [Category.assoc, cylinderEndpoint_zero_chainMap_assoc]
  rw [hp]
  simpa only [← Category.assoc, inclusionOfMooreComplex_app, Category.id_comp,
    DoldKan.splitMonoInclusionOfMooreComplexMap] using
    congrArg (fun k => k ≫ (normalizedMooreComplex C).map f)
      (DoldKan.splitMonoInclusionOfMooreComplexMap A).id

@[reassoc (attr := simp)]
lemma cylinderEndpoint_one_normalizedMap
    (H : _root_.Homotopy ((alternatingFaceMapComplex C).map f)
      ((alternatingFaceMapComplex C).map g)) :
    (normalizedMooreComplex C).map (cylinderEndpoint A 1) ≫
      normalizedCylinderMap H = (normalizedMooreComplex C).map g := by
  have hi : (normalizedMooreComplex C).map (cylinderEndpoint A 1) ≫
      inclusionOfMooreComplexMap (copower A Δ[1]) =
      inclusionOfMooreComplexMap A ≫
        (alternatingFaceMapComplex C).map (cylinderEndpoint A 1) :=
    (inclusionOfMooreComplex C).naturality _
  have hp : (alternatingFaceMapComplex C).map g ≫
      DoldKan.PInftyToNormalizedMooreComplex B =
      DoldKan.PInftyToNormalizedMooreComplex A ≫ (normalizedMooreComplex C).map g :=
    DoldKan.PInftyToNormalizedMooreComplex_naturality g
  rw [normalizedCylinderMap, ← Category.assoc, hi]
  simp only [Category.assoc, cylinderEndpoint_one_chainMap_assoc]
  rw [hp]
  simpa only [← Category.assoc, inclusionOfMooreComplex_app, Category.id_comp,
    DoldKan.splitMonoInclusionOfMooreComplexMap] using
    congrArg (fun k => k ≫ (normalizedMooreComplex C).map g)
      (DoldKan.splitMonoInclusionOfMooreComplexMap A).id

/-- Dold--Kan fullness realizes the extension as a simplicial map. -/
def simplicialCylinderMap
    (H : _root_.Homotopy ((alternatingFaceMapComplex C).map f)
      ((alternatingFaceMapComplex C).map g)) : copower A Δ[1] ⟶ B :=
  (normalizedMooreComplex C).preimage (normalizedCylinderMap H)

@[reassoc (attr := simp)]
lemma cylinderEndpoint_zero_simplicialMap
    (H : _root_.Homotopy ((alternatingFaceMapComplex C).map f)
      ((alternatingFaceMapComplex C).map g)) :
    cylinderEndpoint A 0 ≫ simplicialCylinderMap H = f := by
  apply (normalizedMooreComplex C).map_injective
  rw [Functor.map_comp, simplicialCylinderMap, Functor.map_preimage,
    cylinderEndpoint_zero_normalizedMap]

@[reassoc (attr := simp)]
lemma cylinderEndpoint_one_simplicialMap
    (H : _root_.Homotopy ((alternatingFaceMapComplex C).map f)
      ((alternatingFaceMapComplex C).map g)) :
    cylinderEndpoint A 1 ≫ simplicialCylinderMap H = g := by
  apply (normalizedMooreComplex C).map_injective
  rw [Functor.map_comp, simplicialCylinderMap, Functor.map_preimage,
    cylinderEndpoint_one_normalizedMap]

/-- A homotopy of normalized Moore maps extends to a homotopy of alternating
face maps using the natural deformation retraction onto normalized chains. -/
def normalizedHomotopyToAlternating
    (H : _root_.Homotopy ((normalizedMooreComplex C).map f)
      ((normalizedMooreComplex C).map g)) :
    _root_.Homotopy ((alternatingFaceMapComplex C).map f)
      ((alternatingFaceMapComplex C).map g) := by
  let h := (H.compLeft (DoldKan.PInftyToNormalizedMooreComplex A)).compRight
    (inclusionOfMooreComplexMap B)
  have hf : (normalizedMooreComplex C).map f ≫ inclusionOfMooreComplexMap B =
      inclusionOfMooreComplexMap A ≫ (alternatingFaceMapComplex C).map f :=
    (inclusionOfMooreComplex C).naturality f
  have hg : (normalizedMooreComplex C).map g ≫ inclusionOfMooreComplexMap B =
      inclusionOfMooreComplexMap A ≫ (alternatingFaceMapComplex C).map g :=
    (inclusionOfMooreComplex C).naturality g
  have h' : _root_.Homotopy
      (DoldKan.PInfty ≫ (alternatingFaceMapComplex C).map f)
      (DoldKan.PInfty ≫ (alternatingFaceMapComplex C).map g) := by
    rw [Category.assoc, Category.assoc, hf, hg] at h
    simpa only [← Category.assoc,
      DoldKan.PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap] using h
  exact (((DoldKan.homotopyPInftyToId A).compRightId
    ((alternatingFaceMapComplex C).map f)).symm.trans h').trans
      ((DoldKan.homotopyPInftyToId A).compRightId
        ((alternatingFaceMapComplex C).map g))

section Modules

variable {R : Type} [Ring R]

open MonoidalCategory

/-- The evident map from the underlying simplicial cylinder to the copower
cylinder, sending a pair to the corresponding coproduct summand. -/
def moduleCylinderUnit (X : SimplicialObject (ModuleCat.{0} R)) :
    (X ⋙ forget (ModuleCat.{0} R)) ⊗ Δ[1] ⟶
      copower X Δ[1] ⋙ forget (ModuleCat.{0} R) where
  app Δ := ↾fun x => (Sigma.ι (fun _ : (Δ[1] : SSet.{0}).obj Δ => X.obj Δ) x.2) x.1
  naturality Δ Δ' φ := by
    ext ⟨x, t⟩
    exact (ConcreteCategory.congr_hom (copower_ι_map X Δ[1] φ t) x).symm

@[reassoc (attr := simp)]
lemma moduleCylinderUnit_zero (X : SimplicialObject (ModuleCat.{0} R)) :
    SSet.ι₀ ≫ moduleCylinderUnit X =
      CategoryTheory.Functor.whiskerRight (cylinderEndpoint X 0) (forget (ModuleCat.{0} R)) := by
  ext Δ x
  rfl

@[reassoc (attr := simp)]
lemma moduleCylinderUnit_one (X : SimplicialObject (ModuleCat.{0} R)) :
    SSet.ι₁ ≫ moduleCylinderUnit X =
      CategoryTheory.Functor.whiskerRight (cylinderEndpoint X 1) (forget (ModuleCat.{0} R)) := by
  ext Δ x
  rfl

/-- A chain homotopy on alternating face maps yields a homotopy of underlying
simplicial sets. -/
def underlyingHomotopyOfAlternating
    {X Y : SimplicialObject (ModuleCat.{0} R)} {a b : X ⟶ Y}
    (H : _root_.Homotopy ((alternatingFaceMapComplex (ModuleCat R)).map a)
      ((alternatingFaceMapComplex (ModuleCat R)).map b)) :
    SSet.Homotopy (CategoryTheory.Functor.whiskerRight a (forget (ModuleCat R)))
      (CategoryTheory.Functor.whiskerRight b (forget (ModuleCat R))) where
  h := moduleCylinderUnit X ≫
    CategoryTheory.Functor.whiskerRight (simplicialCylinderMap H) (forget (ModuleCat R))
  h₀ := by
    rw [← Category.assoc, moduleCylinderUnit_zero, ← CategoryTheory.Functor.whiskerRight_comp,
      cylinderEndpoint_zero_simplicialMap]
    rfl
  h₁ := by
    rw [← Category.assoc, moduleCylinderUnit_one, ← CategoryTheory.Functor.whiskerRight_comp,
      cylinderEndpoint_one_simplicialMap]
    rfl
  rel := by
    ext Δ ⟨x, t⟩
    exact False.elim x.property

/-- A chain homotopy on normalized Moore maps yields a homotopy of underlying
simplicial sets. -/
def underlyingHomotopyOfNormalized
    {X Y : SimplicialObject (ModuleCat.{0} R)} {a b : X ⟶ Y}
    (H : _root_.Homotopy ((normalizedMooreComplex (ModuleCat R)).map a)
      ((normalizedMooreComplex (ModuleCat R)).map b)) :
    SSet.Homotopy (CategoryTheory.Functor.whiskerRight a (forget (ModuleCat R)))
      (CategoryTheory.Functor.whiskerRight b (forget (ModuleCat R))) :=
  underlyingHomotopyOfAlternating (normalizedHomotopyToAlternating H)

/-- A normalized Moore homotopy equivalence gives a homotopy equivalence on
the free rational chains of the underlying simplicial sets. -/
def freeChainsEquivOfNormalized
    {X Y : SimplicialObject (ModuleCat.{0} R)}
    (e : _root_.HomotopyEquiv
      ((normalizedMooreComplex (ModuleCat R)).obj X)
      ((normalizedMooreComplex (ModuleCat R)).obj Y)) :
    _root_.HomotopyEquiv
      (SSet.chainComplex (X ⋙ forget (ModuleCat R)) (ModuleCat.of ℚ ℚ))
      (SSet.chainComplex (Y ⋙ forget (ModuleCat R)) (ModuleCat.of ℚ ℚ)) := by
  let N := normalizedMooreComplex (ModuleCat.{0} R)
  let a : X ⟶ Y := N.preimage e.hom
  let b : Y ⟶ X := N.preimage e.inv
  refine
    { hom := SSet.chainComplexMap (CategoryTheory.Functor.whiskerRight a
        (forget (ModuleCat R))) (ModuleCat.of ℚ ℚ)
      inv := SSet.chainComplexMap (CategoryTheory.Functor.whiskerRight b
        (forget (ModuleCat R))) (ModuleCat.of ℚ ℚ)
      homotopyHomInvId := ?_
      homotopyInvHomId := ?_ }
  · have H : _root_.Homotopy (N.map (a ≫ b)) (N.map (𝟙 X)) := by
      rw [N.map_comp, show N.map a = e.hom from N.map_preimage e.hom,
        show N.map b = e.inv from N.map_preimage e.inv, N.map_id X]
      exact e.homotopyHomInvId
    simpa only [Functor.whiskerRight_comp, Functor.whiskerRight_id',
      SSet.chainComplexMap, Functor.map_comp, CategoryTheory.Functor.map_id] using
      (underlyingHomotopyOfNormalized H).chainComplexMap (ModuleCat.of ℚ ℚ)
  · have H : _root_.Homotopy (N.map (b ≫ a)) (N.map (𝟙 Y)) := by
      rw [N.map_comp, show N.map a = e.hom from N.map_preimage e.hom,
        show N.map b = e.inv from N.map_preimage e.inv, N.map_id Y]
      exact e.homotopyInvHomId
    simpa only [Functor.whiskerRight_comp, Functor.whiskerRight_id',
      SSet.chainComplexMap, Functor.map_comp, CategoryTheory.Functor.map_id] using
      (underlyingHomotopyOfNormalized H).chainComplexMap (ModuleCat.of ℚ ℚ)

/-- The homology consequence of the free-chain homotopy equivalence. -/
def freeHomologyEquivOfNormalized
    {X Y : SimplicialObject (ModuleCat.{0} R)}
    (e : _root_.HomotopyEquiv
      ((normalizedMooreComplex (ModuleCat R)).obj X)
      ((normalizedMooreComplex (ModuleCat R)).obj Y)) (q : ℕ) :
    SSet.homology (C := ModuleCat.{0} ℚ) (X ⋙ forget (ModuleCat R)) (ModuleCat.of ℚ ℚ) q ≃ₗ[ℚ]
      SSet.homology (C := ModuleCat.{0} ℚ) (Y ⋙ forget (ModuleCat R)) (ModuleCat.of ℚ ℚ) q :=
  ((freeChainsEquivOfNormalized e).toHomologyIso q).toLinearEquiv

end Modules

/-- An equivalence of graded normalized Moore homology of rational simplicial
modules induces an equivalence on free rational simplicial homology. -/
def freeHomologyEquivOfMooreHomology
    (X Y : SimplicialObject (ModuleCat.{0} ℚ))
    (h : ∀ k : ℕ, Nonempty
      (((normalizedMooreComplex (ModuleCat ℚ)).obj X).homology k ≃ₗ[ℚ]
        ((normalizedMooreComplex (ModuleCat ℚ)).obj Y).homology k)) (q : ℕ) :
    SSet.homology (C := ModuleCat.{0} ℚ) (X ⋙ forget (ModuleCat ℚ))
      (ModuleCat.of ℚ ℚ) q ≃ₗ[ℚ]
    SSet.homology (C := ModuleCat.{0} ℚ) (Y ⋙ forget (ModuleCat ℚ))
      (ModuleCat.of ℚ ℚ) q :=
  freeHomologyEquivOfNormalized (rationalComplexEquivOfHomology _ _ h) q

/-- The same transport can start from the alternating face map complexes. -/
def freeHomologyEquivOfAlternatingHomology
    (X Y : SimplicialObject (ModuleCat.{0} ℚ))
    (h : ∀ k : ℕ, Nonempty
      (((alternatingFaceMapComplex (ModuleCat ℚ)).obj X).homology k ≃ₗ[ℚ]
        ((alternatingFaceMapComplex (ModuleCat ℚ)).obj Y).homology k)) (q : ℕ) :
    SSet.homology (C := ModuleCat.{0} ℚ) (X ⋙ forget (ModuleCat ℚ))
      (ModuleCat.of ℚ ℚ) q ≃ₗ[ℚ]
    SSet.homology (C := ModuleCat.{0} ℚ) (Y ⋙ forget (ModuleCat ℚ))
      (ModuleCat.of ℚ ℚ) q := by
  let ex := DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex (Y := X)
  let ey := DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex (Y := Y)
  exact freeHomologyEquivOfMooreHomology X Y (fun k =>
    ⟨(ex.toHomologyIso k).toLinearEquiv.trans
      ((h k).some.trans (ey.toHomologyIso k).toLinearEquiv.symm)⟩) q

end Submission.Obl.hs304_doldkan_bar_delooping_comparison
