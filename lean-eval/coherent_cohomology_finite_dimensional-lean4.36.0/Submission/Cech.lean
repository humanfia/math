import Submission.AffineAcyclicity
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
import Mathlib.Algebra.Homology.TotalComplexSymmetry
import Mathlib.CategoryTheory.Generator.Presheaf
import Mathlib.CategoryTheory.Limits.MonoCoprod
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Topology.Sheaves.Flasque
import Mathlib.Topology.Sheaves.SheafCondition.EqualizerProducts

open CategoryTheory CategoryTheory.Limits
open Opposite Simplicial
open TopologicalSpace
open AlgebraicGeometry

namespace Submission.Cech

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

universe w v v' u u'

noncomputable section

variable {C : Type u} [Category.{v} C]
variable {A : Type u'} [Category.{v'} A] [HasProducts.{w} A]
variable [HasFiniteProducts C] [Preadditive A]
variable {ι : Type w}

noncomputable def complex (U : ι → C) (F : Cᵒᵖ ⥤ A) : CochainComplex A ℕ :=
  (CategoryTheory.cechComplexFunctor U).obj F

lemma piMap_zero {β : Type u} (f g : β → AddCommGrpCat.{u})
    [HasProduct f] [HasProduct g] :
    Limits.Pi.map (fun i => (0 : f i ⟶ g i)) = 0 := by
  apply Pi.hom_ext _ _ fun i => ?_
  rw [Pi.map_π]
  simp

abbrev sheafCechFunctor {T : Type u} [TopologicalSpace T]
    {κ : Type u} (U : κ → Opens T) :
    Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u} ⥤
      CochainComplex AddCommGrpCat.{u} ℕ :=
  sheafToPresheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u} ⋙
    CategoryTheory.cechComplexFunctor U

noncomputable instance sheafCechFunctor_preservesZeroMorphisms
    {T : Type u} [TopologicalSpace T] {κ : Type u} (U : κ → Opens T) :
    (sheafCechFunctor U).PreservesZeroMorphisms where
  map_zero := by
    intro X Y
    apply HomologicalComplex.Hom.ext
    funext n
    apply Pi.hom_ext _ _ fun i => ?_
    simp [sheafCechFunctor, CategoryTheory.cechComplexFunctor,
      FormalCoproduct.cochainComplexFunctor,
      FormalCoproduct.cosimplicialObjectFunctor,
      Limits.FormalCoproduct.evalOp]

noncomputable def formalCoproductFromTerminal (F : Cᵒᵖ ⥤ A) (T : C)
    (hT : IsTerminal T) (X : FormalCoproduct.{w} C) :
    F.obj (op T) ⟶ ∏ᶜ fun i => F.obj (op (X.obj i)) :=
  Pi.lift fun i => F.map (hT.from (X.obj i)).op

omit [HasFiniteProducts C] [Preadditive A] in
lemma formalCoproductFromTerminal_naturality (F : Cᵒᵖ ⥤ A) (T : C)
    (hT : IsTerminal T) {X Y : FormalCoproduct.{w} C} (f : X ⟶ Y) :
    formalCoproductFromTerminal F T hT Y ≫
        Pi.lift (fun i => Pi.π (fun j => F.obj (op (Y.obj j))) (f.f i) ≫
          F.map (f.φ i).op) =
      formalCoproductFromTerminal F T hT X := by
  apply Pi.hom_ext _ _ fun i => ?_
  simp only [formalCoproductFromTerminal, Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π_assoc]
  rw [← F.map_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  exact hT.hom_ext _ _

noncomputable def augmentationOfIsTerminal [HasZeroObject A]
    (U : ι → C) (F : Cᵒᵖ ⥤ A) (T : C) (hT : IsTerminal T) :
    (CochainComplex.single₀ A).obj (F.obj (op T)) ⟶ complex U F := by
  let E := (FormalCoproduct.mk ι U).cech
  let G := (FormalCoproduct.cosimplicialObjectFunctor E).obj F
  let a : F.obj (op T) ⟶ G.obj ⦋0⦌ :=
    formalCoproductFromTerminal F T hT (E.obj (op ⦋0⦌))
  refine (CochainComplex.fromSingle₀Equiv (complex U F) (F.obj (op T))).symm ⟨a, ?_⟩
  change a ≫ ((FormalCoproduct.cochainComplexFunctor E).obj F).d 0 1 = 0
  change a ≫ (AlgebraicTopology.AlternatingCofaceMapComplex.obj G).d 0 1 = 0
  dsimp only [AlgebraicTopology.AlternatingCofaceMapComplex.obj]
  conv_lhs =>
    enter [2]
    change CochainComplex.of.d (fun n => G.obj ⦋n⦌)
      (AlgebraicTopology.AlternatingCofaceMapComplex.objD G) 0 (0 + 1)
  rw [CochainComplex.of_d]
  rw [AlgebraicTopology.AlternatingCofaceMapComplex.objD, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_zsmul,
    Preadditive.comp_add, Preadditive.comp_neg]
  have h (i : Fin 2) : a ≫ G.δ i =
      formalCoproductFromTerminal F T hT (E.obj (op ⦋1⦌)) := by
    dsimp only [a, G, CosimplicialObject.δ]
    rw [FormalCoproduct.cosimplicialObjectFunctor_obj_map]
    exact formalCoproductFromTerminal_naturality F T hT
      (E.map (SimplexCategory.δ i).op)
  rw [h 0, h 1]
  simp

noncomputable def augmentation {T : Type u} [TopologicalSpace T]
    [HasZeroObject A] (U : ι → Opens T) (F : (Opens T)ᵒᵖ ⥤ A) :
    (CochainComplex.single₀ A).obj (F.obj (op ⊤)) ⟶ complex U F :=
  augmentationOfIsTerminal U F ⊤ isTerminalTop

noncomputable def cechIntersection {T : Type u} [TopologicalSpace T]
    {κ : Type w} (U : κ → Opens T) {n : ℕ}
    (f : Fin (n + 1) → κ) : Opens T :=
  ⨅ a, U (f a)

noncomputable def cechIntersectionIso {T : Type u} [TopologicalSpace T]
    {κ : Type w} (U : κ → Opens T) {n : ℕ} (f : Fin (n + 1) → κ) :
    ∏ᶜ (U ∘ f) ≅ cechIntersection U f where
  hom := homOfLE (le_iInf fun a => leOfHom (Pi.π (U ∘ f) a))
  inv := Pi.lift fun a => homOfLE (iInf_le (fun a => U (f a)) a)
  hom_inv_id := Subsingleton.elim _ _
  inv_hom_id := Subsingleton.elim _ _

noncomputable def formalCechDegreeIso {T : Type u} [TopologicalSpace T]
    {κ : Type w} (U : κ → Opens T) (n : ℕ) :
    ((FormalCoproduct.mk κ U).cech).obj (op ⦋n⦌) ≅
      FormalCoproduct.mk (Fin (n + 1) → κ) (cechIntersection U) := by
  let e : ((((FormalCoproduct.mk κ U).cech).obj (op ⦋n⦌)).I) ≃
      (Fin (n + 1) → κ) := by
    change (Fin (n + 1) → κ) ≃ (Fin (n + 1) → κ)
    exact Equiv.refl _
  apply FormalCoproduct.isoOfComponents e
  intro f
  exact cechIntersectionIso U f

noncomputable def cechXDegreeIso {T : Type u} [TopologicalSpace T]
    {κ : Type w} [UnivLE.{w, u}] (U : κ → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) (n : ℕ) :
    (complex U P).X n ≅
      ∏ᶜ fun f : Fin (n + 1) → κ => P.obj (op (cechIntersection U f)) := by
  change ((FormalCoproduct.evalOp (Opens T) AddCommGrpCat.{u}).obj P).obj
      (op (((FormalCoproduct.mk κ U).cech).obj (op ⦋n⦌))) ≅
    ((FormalCoproduct.evalOp (Opens T) AddCommGrpCat.{u}).obj P).obj
      (op (FormalCoproduct.mk (Fin (n + 1) → κ) (cechIntersection U)))
  exact (((FormalCoproduct.evalOp (Opens T) AddCommGrpCat.{u}).obj P).mapIso
    (formalCechDegreeIso U n).op).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 0 in
theorem isZero_sheafH_intersection
    {X : Scheme.{0}} [IsLocallyNoetherian X]
    (M : X.Modules) [M.IsQuasicoherent]
    {κ : Type} (U : κ → X.Opens) {q : ℕ} (i : Fin (q + 1) → κ)
    (hW : IsAffineOpen (cechIntersection U i)) (n : ℕ) :
    IsZero (AddCommGrpCat.of
      ((M.sheaf.over (cechIntersection U i)).H (n + 1))) := by
  let W : X.Opens := cechIntersection U i
  change IsZero (AddCommGrpCat.of ((M.sheaf.over W).H (n + 1)))
  letI : IsAffine (W : Scheme) := hW
  let MW := M.restrict W.ι
  letI : MW.IsQuasicoherent := by
    dsimp [MW]
    infer_instance
  have hMW := AffineAcyclicity.isZero_sheafH (W : Scheme) MW n
  rw [AddCommGrpCat.isZero_iff_subsingleton] at hMW
  letI : Subsingleton (MW.sheaf.H (n + 1)) := hMW
  let e : W.sheafEquivOver.functor.obj (M.sheaf.over W) ≅ MW.sheaf :=
    AffineAcyclicity.overSheafEquivRestrict W M
  let eCoh := AffineAcyclicity.sheafHCongr e (n + 1)
  letI : Subsingleton
      ((W.sheafEquivOver.functor.obj (M.sheaf.over W)).H (n + 1)) :=
    ⟨fun x y => eCoh.injective (hMW.elim _ _)⟩
  rw [AddCommGrpCat.isZero_iff_subsingleton]
  change Subsingleton ((M.sheaf.over W).H (n + 1))
  refine ⟨fun x y => ?_⟩
  apply (AffineAcyclicity.openImmersionPushforwardAddEquiv
    W (M.sheaf.over W) (n + 1)).injective
  exact Subsingleton.elim _ _

lemma cochain_exactAt_succ_iff
    (K : CochainComplex AddCommGrpCat.{u} ℕ) (q : ℕ) :
    K.ExactAt (q + 1) ↔
      ∀ z : K.X (q + 1), K.d (q + 1) (q + 2) z = 0 →
        ∃ b : K.X q, K.d q (q + 1) b = z := by
  rw [K.exactAt_iff' q (q + 1) (q + 2)
    (CochainComplex.prev_nat_succ q)
    (CochainComplex.next ℕ (q + 1)),
    ShortComplex.ab_exact_iff]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma complex_d_comp_π
    {T : Type u} [TopologicalSpace T]
    {m : ℕ} (U : Fin m → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (p : ℕ)
    (x : (((FormalCoproduct.mk (Fin m) U).cech).obj (op ⦋p + 1⦌)).I) :
    (complex U P).d p (p + 1) ≫
        Pi.π
          (fun y :
              (((FormalCoproduct.mk (Fin m) U).cech).obj
                (op ⦋p + 1⦌)).I =>
            P.obj
              (op
                ((((FormalCoproduct.mk (Fin m) U).cech).obj
                  (op ⦋p + 1⦌)).obj y)))
          x =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
        (Pi.π
            (fun y :
                (((FormalCoproduct.mk (Fin m) U).cech).obj
                  (op ⦋p⦌)).I =>
              P.obj
                (op
                  ((((FormalCoproduct.mk (Fin m) U).cech).obj
                    (op ⦋p⦌)).obj y)))
            ((((FormalCoproduct.mk (Fin m) U).cech).map
              (SimplexCategory.δ i).op).f x) ≫
          P.map
            (((((FormalCoproduct.mk (Fin m) U).cech).map
              (SimplexCategory.δ i).op).φ x)).op) := by
  let E := (FormalCoproduct.mk (Fin m) U).cech
  let G := (FormalCoproduct.cosimplicialObjectFunctor E).obj P
  change
    ((FormalCoproduct.cochainComplexFunctor E).obj P).d p (p + 1) ≫ _ = _
  change
    (AlgebraicTopology.AlternatingCofaceMapComplex.obj G).d
      p (p + 1) ≫ _ = _
  dsimp only [AlgebraicTopology.AlternatingCofaceMapComplex.obj]
  conv_lhs =>
    enter [1]
    change
      CochainComplex.of.d
        (fun n => G.obj ⦋n⦌)
        (AlgebraicTopology.AlternatingCofaceMapComplex.objD G)
        p (p + 1)
  rw [CochainComplex.of_d]
  rw [AlgebraicTopology.AlternatingCofaceMapComplex.objD,
    CategoryTheory.Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Preadditive.zsmul_comp]
  congr 1
  dsimp only [G, CosimplicialObject.δ]
  rw [FormalCoproduct.cosimplicialObjectFunctor_obj_map, Pi.lift_comp_π]

lemma finTuple_old_or_last {m n : ℕ} (x : Fin n → Fin (m + 1)) :
    (∃ y : Fin n → Fin m, x = Fin.castSucc ∘ y) ∨
      ∃ a, x a = Fin.last m := by
  classical
  by_cases h : ∃ a, x a = Fin.last m
  · exact Or.inr h
  · left
    let y : Fin n → Fin m := fun a =>
      (x a).castPred (by
        intro ha
        exact h ⟨a, ha⟩)
    refine ⟨y, ?_⟩
    funext a
    simp only [Function.comp_apply, y, Fin.castSucc_castPred]

lemma finSnoc_face_castSucc {α : Type u} {p : ℕ}
    (x : Fin (p + 2) → α) (a : α) (j : Fin (p + 2)) :
    Fin.snoc x a ∘ (SimplexCategory.δ j.castSucc).toOrderHom =
      Fin.snoc (x ∘ (SimplexCategory.δ j).toOrderHom) a := by
  funext k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simp [SimplexCategory.δ]
  · simp [SimplexCategory.δ, Fin.castSucc_succAbove_castSucc]

lemma finSnoc_face_last {α : Type u} {p : ℕ}
    (x : Fin (p + 2) → α) (a : α) :
    Fin.snoc x a ∘
        (SimplexCategory.δ (Fin.last (p + 2))).toOrderHom = x := by
  funext k
  simp [SimplexCategory.δ, Fin.succAbove_last_apply]

lemma complex_exactAt_succ_fin_zero
    {T : Type u} [TopologicalSpace T]
    (U : Fin 0 → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) (q : ℕ) :
    (complex U P).ExactAt (q + 1) := by
  rw [cochain_exactAt_succ_iff]
  intro z hz
  refine ⟨0, ?_⟩
  rw [map_zero]
  let E := (FormalCoproduct.mk (Fin 0) U).cech
  change ((FormalCoproduct.evalOp (Opens T) AddCommGrpCat.{u}).obj P).obj
      (op (E.obj (op ⦋q + 1⦌))) at z
  apply (Limits.Concrete.productEquiv
    (fun x : (E.obj (op ⦋q + 1⦌)).I =>
      P.obj (op ((E.obj (op ⦋q + 1⦌)).obj x)))).injective
  funext x
  exact Fin.elim0 (x 0)

noncomputable def finCechZeroTuple {T : Type u} [TopologicalSpace T]
    {m : ℕ} (U : Fin m → Opens T) (i : Fin m) :
    (((FormalCoproduct.mk (Fin m) U).cech).obj (op ⦋0⦌)).I :=
  fun _ => i

noncomputable def finCechZeroIntersectionLift {T : Type u} [TopologicalSpace T]
    {m : ℕ} (U : Fin m → Opens T) (i : Fin m) :
    U i ⟶ (((FormalCoproduct.mk (Fin m) U).cech).obj
      (op ⦋0⦌)).obj (finCechZeroTuple U i) := by
  letI : Unique (ToType (unop (op ⦋0⦌))) := by
    change Unique (Fin 1)
    infer_instance
  change U i ⟶ ∏ᶜ U ∘ finCechZeroTuple U i
  exact eqToHom (by rfl) ≫
    (productUniqueIso (U ∘ finCechZeroTuple U i)).inv

noncomputable def finDegreeZeroComparison {T : Type u} [TopologicalSpace T]
    {m : ℕ} (U : Fin m → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (complex U P).X 0 ⟶ ∏ᶜ fun i => P.obj (op (U i)) := by
  let E := (FormalCoproduct.mk (Fin m) U).cech
  change (∏ᶜ fun f : (E.obj (op ⦋0⦌)).I =>
      P.obj (op ((E.obj (op ⦋0⦌)).obj f))) ⟶
    ∏ᶜ fun i => P.obj (op (U i))
  exact Pi.lift fun i =>
    Pi.π _ (finCechZeroTuple U i) ≫
      P.map (finCechZeroIntersectionLift U i).op

lemma finDegreeZeroComparison_π {T : Type u} [TopologicalSpace T]
    {m : ℕ} (U : Fin m → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) (i : Fin m) :
    finDegreeZeroComparison U P ≫ Pi.π (fun i => P.obj (op (U i))) i =
      Pi.π (fun f : (((FormalCoproduct.mk (Fin m) U).cech).obj
          (op ⦋0⦌)).I =>
        P.obj (op ((((FormalCoproduct.mk (Fin m) U).cech).obj
          (op ⦋0⦌)).obj f))) (finCechZeroTuple U i) ≫
        P.map (finCechZeroIntersectionLift U i).op := by
  apply Pi.lift_comp_π

noncomputable def finFormalCechZeroIso {T : Type u} [TopologicalSpace T]
    {m : ℕ} (U : Fin m → Opens T) :
    ((FormalCoproduct.mk (Fin m) U).cech).obj (op ⦋0⦌) ≅
      FormalCoproduct.mk (Fin m) U := by
  letI : Unique (ToType (unop (op ⦋0⦌))) := by
    change Unique (Fin 1)
    infer_instance
  let e : ((((FormalCoproduct.mk (Fin m) U).cech).obj
      (op ⦋0⦌)).I) ≃ Fin m := Equiv.funUnique _ _
  apply FormalCoproduct.isoOfComponents e
  intro f
  exact productUniqueIso (U ∘ f)

noncomputable def finCechXZeroIso {T : Type u} [TopologicalSpace T]
    {m : ℕ} (U : Fin m → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (complex U P).X 0 ≅ ∏ᶜ fun i => P.obj (op (U i)) := by
  change ((FormalCoproduct.evalOp (Opens T) AddCommGrpCat.{u}).obj P).obj
      (op (((FormalCoproduct.mk (Fin m) U).cech).obj (op ⦋0⦌))) ≅
    ((FormalCoproduct.evalOp (Opens T) AddCommGrpCat.{u}).obj P).obj
      (op (FormalCoproduct.mk (Fin m) U))
  exact (((FormalCoproduct.evalOp (Opens T) AddCommGrpCat.{u}).obj P).mapIso
    (finFormalCechZeroIso U).op).symm

lemma finDegreeZeroComparison_eq_finCechXZeroIso_hom
    {T : Type u} [TopologicalSpace T] {m : ℕ} (U : Fin m → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    finDegreeZeroComparison U P = (finCechXZeroIso U P).hom := by
  rfl

lemma finAugmentation_f_zero {T : Type u} [TopologicalSpace T]
    {m : ℕ} (U : Fin m → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (augmentation U P).f 0 =
      formalCoproductFromTerminal P ⊤ isTerminalTop
        (((FormalCoproduct.mk (Fin m) U).cech).obj (op ⦋0⦌)) := by
  apply CochainComplex.fromSingle₀Equiv_symm_apply_f_zero

noncomputable def finGlobalRes {T : Type u} [TopologicalSpace T]
    {m : ℕ} (U : Fin m → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    P.obj (op ⊤) ⟶ ∏ᶜ fun i => P.obj (op (U i)) :=
  Pi.lift fun _ => P.map (homOfLE le_top).op

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma finAugmentation_degreeZeroComparison
    {T : Type u} [TopologicalSpace T] {m : ℕ} (U : Fin m → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (augmentation U P).f 0 ≫ finDegreeZeroComparison U P =
      finGlobalRes U P := by
  apply Pi.hom_ext _ _ fun i => ?_
  rw [Category.assoc, finDegreeZeroComparison_π]
  rw [finAugmentation_f_zero]
  dsimp [formalCoproductFromTerminal, finGlobalRes]
  rw [Pi.lift_comp_π_assoc, Pi.lift_comp_π]
  rw [← P.map_comp]
  congr 1

noncomputable def finCechOneTuple {T : Type u} [TopologicalSpace T]
    {m : ℕ} (U : Fin m → Opens T) (p : Fin m × Fin m) :
    (((FormalCoproduct.mk (Fin m) U).cech).obj (op ⦋1⦌)).I :=
  (finTwoArrowEquiv (Fin m)).symm p

noncomputable def finCechOneIntersectionLift {T : Type u} [TopologicalSpace T]
    {m : ℕ} (U : Fin m → Opens T) (p : Fin m × Fin m) :
    U p.1 ⊓ U p.2 ⟶
      (((FormalCoproduct.mk (Fin m) U).cech).obj
        (op ⦋1⦌)).obj (finCechOneTuple U p) := by
  change U p.1 ⊓ U p.2 ⟶ ∏ᶜ U ∘ finCechOneTuple U p
  apply Pi.lift
  intro a
  change Fin 2 at a
  refine Fin.cases (homOfLE inf_le_left) (fun j => ?_) a
  exact Fin.cases (homOfLE inf_le_right) (fun j => Fin.elim0 j) j

noncomputable def finCechOneIntersectionIso {T : Type u} [TopologicalSpace T]
    {m : ℕ} (U : Fin m → Opens T)
    (f : (((FormalCoproduct.mk (Fin m) U).cech).obj (op ⦋1⦌)).I) :
    (((FormalCoproduct.mk (Fin m) U).cech).obj (op ⦋1⦌)).obj f ≅
      U (f 0) ⊓ U (f 1) where
  hom := homOfLE (le_inf
    (leOfHom (Pi.π (U ∘ f) 0)) (leOfHom (Pi.π (U ∘ f) 1)))
  inv := by
    change U (f 0) ⊓ U (f 1) ⟶ ∏ᶜ U ∘ f
    apply Pi.lift
    intro a
    change Fin 2 at a
    refine Fin.cases (homOfLE inf_le_left) (fun j => ?_) a
    exact Fin.cases (homOfLE inf_le_right) (fun j => Fin.elim0 j) j
  hom_inv_id := Subsingleton.elim _ _
  inv_hom_id := Subsingleton.elim _ _

noncomputable def finFormalCechOneIso {T : Type u} [TopologicalSpace T]
    {m : ℕ} (U : Fin m → Opens T) :
    ((FormalCoproduct.mk (Fin m) U).cech).obj (op ⦋1⦌) ≅
      FormalCoproduct.mk (Fin m × Fin m) (fun p => U p.1 ⊓ U p.2) := by
  let e : ((((FormalCoproduct.mk (Fin m) U).cech).obj
      (op ⦋1⦌)).I) ≃ Fin m × Fin m := finTwoArrowEquiv (Fin m)
  apply FormalCoproduct.isoOfComponents e
  intro f
  exact finCechOneIntersectionIso U f

noncomputable def finCechXOneIso {T : Type u} [TopologicalSpace T]
    {m : ℕ} (U : Fin m → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (complex U P).X 1 ≅
      ∏ᶜ fun p : Fin m × Fin m => P.obj (op (U p.1 ⊓ U p.2)) := by
  change ((FormalCoproduct.evalOp (Opens T) AddCommGrpCat.{u}).obj P).obj
      (op (((FormalCoproduct.mk (Fin m) U).cech).obj (op ⦋1⦌))) ≅
    ((FormalCoproduct.evalOp (Opens T) AddCommGrpCat.{u}).obj P).obj
      (op (FormalCoproduct.mk (Fin m × Fin m) (fun p => U p.1 ⊓ U p.2)))
  exact (((FormalCoproduct.evalOp (Opens T) AddCommGrpCat.{u}).obj P).mapIso
    (finFormalCechOneIso U).op).symm

noncomputable def finDegreeOneComparison {T : Type u} [TopologicalSpace T]
    {m : ℕ} (U : Fin m → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (complex U P).X 1 ⟶
      ∏ᶜ fun p : Fin m × Fin m => P.obj (op (U p.1 ⊓ U p.2)) := by
  let E := (FormalCoproduct.mk (Fin m) U).cech
  change (∏ᶜ fun f : (E.obj (op ⦋1⦌)).I =>
      P.obj (op ((E.obj (op ⦋1⦌)).obj f))) ⟶
    ∏ᶜ fun p : Fin m × Fin m => P.obj (op (U p.1 ⊓ U p.2))
  exact Pi.lift fun p =>
    Pi.π _ (finCechOneTuple U p) ≫ P.map (finCechOneIntersectionLift U p).op

lemma finDegreeOneComparison_π {T : Type u} [TopologicalSpace T]
    {m : ℕ} (U : Fin m → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) (p : Fin m × Fin m) :
    finDegreeOneComparison U P ≫
        Pi.π (fun p : Fin m × Fin m =>
          P.obj (op (U p.1 ⊓ U p.2))) p =
      Pi.π (fun f : (((FormalCoproduct.mk (Fin m) U).cech).obj
          (op ⦋1⦌)).I =>
        P.obj (op ((((FormalCoproduct.mk (Fin m) U).cech).obj
          (op ⦋1⦌)).obj f))) (finCechOneTuple U p) ≫
        P.map (finCechOneIntersectionLift U p).op := by
  apply Pi.lift_comp_π

lemma finDegreeOneComparison_eq_finCechXOneIso_hom
    {T : Type u} [TopologicalSpace T] {m : ℕ} (U : Fin m → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    finDegreeOneComparison U P = (finCechXOneIso U P).hom := by
  rfl

noncomputable def finLeftRes {T : Type u} [TopologicalSpace T]
    {m : ℕ} (U : Fin m → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (∏ᶜ fun i => P.obj (op (U i))) ⟶
      ∏ᶜ fun p : Fin m × Fin m => P.obj (op (U p.1 ⊓ U p.2)) :=
  Pi.lift fun p => Pi.π (fun i => P.obj (op (U i))) p.1 ≫
    P.map (homOfLE inf_le_left).op

noncomputable def finRightRes {T : Type u} [TopologicalSpace T]
    {m : ℕ} (U : Fin m → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (∏ᶜ fun i => P.obj (op (U i))) ⟶
      ∏ᶜ fun p : Fin m × Fin m => P.obj (op (U p.1 ⊓ U p.2)) :=
  Pi.lift fun p => Pi.π (fun i => P.obj (op (U i))) p.2 ≫
    P.map (homOfLE inf_le_right).op

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma finDifferential_degreeOneComparison
    {T : Type u} [TopologicalSpace T] {m : ℕ} (U : Fin m → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (complex U P).d 0 1 ≫ finDegreeOneComparison U P =
      finDegreeZeroComparison U P ≫ (finRightRes U P - finLeftRes U P) := by
  let E := (FormalCoproduct.mk (Fin m) U).cech
  apply Pi.hom_ext _ _ fun p => ?_
  conv_rhs =>
    rw [Category.assoc, Preadditive.sub_comp, Preadditive.comp_sub]
    dsimp [finLeftRes, finRightRes]
    rw [Pi.lift_comp_π, Pi.lift_comp_π]
    dsimp [finDegreeZeroComparison]
    rw [Pi.lift_comp_π_assoc, Pi.lift_comp_π_assoc]
  rw [Category.assoc, finDegreeOneComparison_π]
  change (AlgebraicTopology.AlternatingCofaceMapComplex.obj
      ((FormalCoproduct.cosimplicialObjectFunctor E).obj P)).d 0 1 ≫
        Pi.π (fun f => P.obj (op ((E.obj (op ⦋1⦌)).obj f)))
          (finCechOneTuple U p) ≫ P.map (finCechOneIntersectionLift U p).op = _
  dsimp only [AlgebraicTopology.AlternatingCofaceMapComplex.obj]
  conv_lhs =>
    enter [1]
    change CochainComplex.of.d
      (fun n => ((FormalCoproduct.cosimplicialObjectFunctor E).obj P).obj ⦋n⦌)
      (AlgebraicTopology.AlternatingCofaceMapComplex.objD
        ((FormalCoproduct.cosimplicialObjectFunctor E).obj P)) 0 (0 + 1)
  rw [CochainComplex.of_d]
  rw [AlgebraicTopology.AlternatingCofaceMapComplex.objD, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_zsmul,
    Preadditive.add_comp, Preadditive.neg_comp]
  dsimp only [CosimplicialObject.δ]
  rw [FormalCoproduct.cosimplicialObjectFunctor_obj_map,
    FormalCoproduct.cosimplicialObjectFunctor_obj_map]
  simp only [Category.assoc, Pi.lift_comp_π_assoc]
  rw [← P.map_comp, ← P.map_comp, ← P.map_comp, ← P.map_comp]
  rw [sub_eq_add_neg]
  have hδ0 :
      (SimplexCategory.Hom.toOrderHom (SimplexCategory.δ 0).op.unop).toFun =
        (fun _ : Fin 1 => (1 : Fin 2)) := by
    funext a
    obtain rfl := Fin.eq_zero a
    rfl
  have hδ1 :
      (SimplexCategory.Hom.toOrderHom (SimplexCategory.δ 1).op.unop).toFun =
        (fun _ : Fin 1 => (0 : Fin 2)) := by
    funext a
    obtain rfl := Fin.eq_zero a
    rfl
  simp only [E, FormalCoproduct.cech_map, FormalCoproduct.mapPower_f,
    FormalCoproduct.mapPower_φ, finCechOneTuple, finTwoArrowEquiv_symm_apply]
  rw [hδ0, hδ1]
  simp only
  congr 1

noncomputable def cechZeroTuple {T : Type u} [TopologicalSpace T]
    {κ : Type u} (U : κ → Opens T) (i : κ) :
    (((FormalCoproduct.mk κ U).cech).obj (op ⦋0⦌)).I :=
  fun _ => i

noncomputable def cechZeroIntersectionLift {T : Type u} [TopologicalSpace T]
    {κ : Type u} (U : κ → Opens T) (i : κ) :
    U i ⟶ (((FormalCoproduct.mk κ U).cech).obj (op ⦋0⦌)).obj (cechZeroTuple U i) := by
  letI : Unique (ToType (unop (op ⦋0⦌))) := by
    change Unique (Fin 1)
    infer_instance
  change U i ⟶ ∏ᶜ U ∘ cechZeroTuple U i
  exact eqToHom (by rfl) ≫ (productUniqueIso (U ∘ cechZeroTuple U i)).inv

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def degreeZeroComparison {T : Type u} [TopologicalSpace T]
    {κ : Type u} (U : κ → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (complex U P).X 0 ⟶
      TopCat.Presheaf.SheafConditionEqualizerProducts.piOpens
        (X := TopCat.of T) P U := by
  let E := (FormalCoproduct.mk κ U).cech
  change (∏ᶜ fun f : (E.obj (op ⦋0⦌)).I =>
      P.obj (op ((E.obj (op ⦋0⦌)).obj f))) ⟶
    ∏ᶜ fun i => P.obj (op (U i))
  exact Pi.lift fun i =>
    Pi.π (fun f : (E.obj (op ⦋0⦌)).I =>
      P.obj (op ((E.obj (op ⦋0⦌)).obj f))) (cechZeroTuple U i) ≫
        P.map (cechZeroIntersectionLift U i).op

noncomputable def formalCechZeroIso {T : Type u} [TopologicalSpace T]
    {κ : Type u} (U : κ → Opens T) :
    ((FormalCoproduct.mk κ U).cech).obj (op ⦋0⦌) ≅ FormalCoproduct.mk κ U := by
  letI : Unique (ToType (unop (op ⦋0⦌))) := by
    change Unique (Fin 1)
    infer_instance
  let e : ((((FormalCoproduct.mk κ U).cech).obj (op ⦋0⦌)).I) ≃ κ :=
    Equiv.funUnique _ _
  apply FormalCoproduct.isoOfComponents e
  intro f
  exact productUniqueIso (U ∘ f)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def cechXZeroIso {T : Type u} [TopologicalSpace T]
    {κ : Type u} (U : κ → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (complex U P).X 0 ≅
      TopCat.Presheaf.SheafConditionEqualizerProducts.piOpens
        (X := TopCat.of T) P U := by
  change ((FormalCoproduct.evalOp (Opens T) AddCommGrpCat.{u}).obj P).obj
      (op (((FormalCoproduct.mk κ U).cech).obj (op ⦋0⦌))) ≅
    ((FormalCoproduct.evalOp (Opens T) AddCommGrpCat.{u}).obj P).obj
      (op (FormalCoproduct.mk κ U))
  exact (((FormalCoproduct.evalOp (Opens T) AddCommGrpCat.{u}).obj P).mapIso
    (formalCechZeroIso U).op).symm

noncomputable def cechOneTuple {T : Type u} [TopologicalSpace T]
    {κ : Type u} (U : κ → Opens T) (p : κ × κ) :
    (((FormalCoproduct.mk κ U).cech).obj (op ⦋1⦌)).I :=
  (finTwoArrowEquiv κ).symm p

noncomputable def cechOneIntersectionLift {T : Type u} [TopologicalSpace T]
    {κ : Type u} (U : κ → Opens T) (p : κ × κ) :
    U p.1 ⊓ U p.2 ⟶
      (((FormalCoproduct.mk κ U).cech).obj (op ⦋1⦌)).obj (cechOneTuple U p) := by
  change U p.1 ⊓ U p.2 ⟶ ∏ᶜ U ∘ cechOneTuple U p
  apply Pi.lift
  intro a
  change Fin 2 at a
  refine Fin.cases (homOfLE inf_le_left) (fun j => ?_) a
  exact Fin.cases (homOfLE inf_le_right) (fun j => Fin.elim0 j) j

noncomputable def cechOneIntersectionIso {T : Type u} [TopologicalSpace T]
    {κ : Type u} (U : κ → Opens T)
    (f : (((FormalCoproduct.mk κ U).cech).obj (op ⦋1⦌)).I) :
    (((FormalCoproduct.mk κ U).cech).obj (op ⦋1⦌)).obj f ≅
      U (f 0) ⊓ U (f 1) where
  hom := homOfLE (le_inf
    (leOfHom (Pi.π (U ∘ f) 0)) (leOfHom (Pi.π (U ∘ f) 1)))
  inv := by
    change U (f 0) ⊓ U (f 1) ⟶ ∏ᶜ U ∘ f
    apply Pi.lift
    intro a
    change Fin 2 at a
    refine Fin.cases (homOfLE inf_le_left) (fun j => ?_) a
    exact Fin.cases (homOfLE inf_le_right) (fun j => Fin.elim0 j) j
  hom_inv_id := Subsingleton.elim _ _
  inv_hom_id := Subsingleton.elim _ _

noncomputable def formalCechOneIso {T : Type u} [TopologicalSpace T]
    {κ : Type u} (U : κ → Opens T) :
    ((FormalCoproduct.mk κ U).cech).obj (op ⦋1⦌) ≅
      FormalCoproduct.mk (κ × κ) (fun p => U p.1 ⊓ U p.2) := by
  let e : ((((FormalCoproduct.mk κ U).cech).obj (op ⦋1⦌)).I) ≃ κ × κ :=
    finTwoArrowEquiv κ
  apply FormalCoproduct.isoOfComponents e
  intro f
  exact cechOneIntersectionIso U f

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def cechXOneIso {T : Type u} [TopologicalSpace T]
    {κ : Type u} (U : κ → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (complex U P).X 1 ≅
      TopCat.Presheaf.SheafConditionEqualizerProducts.piInters
        (X := TopCat.of T) P U := by
  change ((FormalCoproduct.evalOp (Opens T) AddCommGrpCat.{u}).obj P).obj
      (op (((FormalCoproduct.mk κ U).cech).obj (op ⦋1⦌))) ≅
    ((FormalCoproduct.evalOp (Opens T) AddCommGrpCat.{u}).obj P).obj
      (op (FormalCoproduct.mk (κ × κ) (fun p => U p.1 ⊓ U p.2)))
  exact (((FormalCoproduct.evalOp (Opens T) AddCommGrpCat.{u}).obj P).mapIso
    (formalCechOneIso U).op).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def degreeOneComparison {T : Type u} [TopologicalSpace T]
    {κ : Type u} (U : κ → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (complex U P).X 1 ⟶
      TopCat.Presheaf.SheafConditionEqualizerProducts.piInters
        (X := TopCat.of T) P U := by
  let E := (FormalCoproduct.mk κ U).cech
  change (∏ᶜ fun f : (E.obj (op ⦋1⦌)).I =>
      P.obj (op ((E.obj (op ⦋1⦌)).obj f))) ⟶
    ∏ᶜ fun p : κ × κ => P.obj (op (U p.1 ⊓ U p.2))
  exact Pi.lift fun p =>
    Pi.π (fun f : (E.obj (op ⦋1⦌)).I =>
      P.obj (op ((E.obj (op ⦋1⦌)).obj f))) (cechOneTuple U p) ≫
        P.map (cechOneIntersectionLift U p).op

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma degreeOneComparison_π {T : Type u} [TopologicalSpace T]
    {κ : Type u} (U : κ → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) (p : κ × κ) :
    degreeOneComparison U P ≫
        Pi.π (fun p : κ × κ => P.obj (op (U p.1 ⊓ U p.2))) p =
      Pi.π (fun f : (((FormalCoproduct.mk κ U).cech).obj (op ⦋1⦌)).I =>
        P.obj (op ((((FormalCoproduct.mk κ U).cech).obj (op ⦋1⦌)).obj f)))
          (cechOneTuple U p) ≫ P.map (cechOneIntersectionLift U p).op := by
  apply Pi.lift_comp_π

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma degreeOneComparison_eq_cechXOneIso_hom
    {T : Type u} [TopologicalSpace T] {κ : Type u} (U : κ → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    degreeOneComparison U P = (cechXOneIso U P).hom := by
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma degreeZeroComparison_eq_cechXZeroIso_hom
    {T : Type u} [TopologicalSpace T] {κ : Type u} (U : κ → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    degreeZeroComparison U P = (cechXZeroIso U P).hom := by
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma degreeZeroComparison_π {T : Type u} [TopologicalSpace T]
    {κ : Type u} (U : κ → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) (i : κ) :
    degreeZeroComparison U P ≫ Pi.π (fun i => P.obj (op (U i))) i =
      Pi.π (fun f : (((FormalCoproduct.mk κ U).cech).obj (op ⦋0⦌)).I =>
        P.obj (op ((((FormalCoproduct.mk κ U).cech).obj (op ⦋0⦌)).obj f)))
          (cechZeroTuple U i) ≫ P.map (cechZeroIntersectionLift U i).op := by
  apply Pi.lift_comp_π

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma differential_degreeOneComparison {T : Type u} [TopologicalSpace T]
    {κ : Type u} (U : κ → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (complex U P).d 0 1 ≫ degreeOneComparison U P =
      degreeZeroComparison U P ≫
        (TopCat.Presheaf.SheafConditionEqualizerProducts.rightRes
          (X := TopCat.of T) P U -
        TopCat.Presheaf.SheafConditionEqualizerProducts.leftRes
          (X := TopCat.of T) P U) := by
  let E := (FormalCoproduct.mk κ U).cech
  apply Pi.hom_ext _ _ fun p => ?_
  conv_rhs =>
    rw [Category.assoc, Preadditive.sub_comp, Preadditive.comp_sub]
    dsimp [TopCat.Presheaf.SheafConditionEqualizerProducts.leftRes,
      TopCat.Presheaf.SheafConditionEqualizerProducts.rightRes]
    rw [Pi.lift_comp_π, Pi.lift_comp_π]
    dsimp [degreeZeroComparison]
    rw [Pi.lift_comp_π_assoc, Pi.lift_comp_π_assoc]
  rw [Category.assoc, degreeOneComparison_π]
  change (AlgebraicTopology.AlternatingCofaceMapComplex.obj
      ((FormalCoproduct.cosimplicialObjectFunctor E).obj P)).d 0 1 ≫
        Pi.π (fun f => P.obj (op ((E.obj (op ⦋1⦌)).obj f)))
          (cechOneTuple U p) ≫ P.map (cechOneIntersectionLift U p).op = _
  dsimp only [AlgebraicTopology.AlternatingCofaceMapComplex.obj]
  conv_lhs =>
    enter [1]
    change CochainComplex.of.d
      (fun n => ((FormalCoproduct.cosimplicialObjectFunctor E).obj P).obj ⦋n⦌)
      (AlgebraicTopology.AlternatingCofaceMapComplex.objD
        ((FormalCoproduct.cosimplicialObjectFunctor E).obj P)) 0 (0 + 1)
  rw [CochainComplex.of_d]
  rw [AlgebraicTopology.AlternatingCofaceMapComplex.objD, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_zsmul,
    Preadditive.add_comp, Preadditive.neg_comp]
  dsimp only [CosimplicialObject.δ]
  rw [FormalCoproduct.cosimplicialObjectFunctor_obj_map,
    FormalCoproduct.cosimplicialObjectFunctor_obj_map]
  simp only [Category.assoc, Pi.lift_comp_π_assoc]
  rw [← P.map_comp, ← P.map_comp, ← P.map_comp, ← P.map_comp]
  rw [sub_eq_add_neg]
  have hδ0 :
      (SimplexCategory.Hom.toOrderHom (SimplexCategory.δ 0).op.unop).toFun =
        (fun _ : Fin 1 => (1 : Fin 2)) := by
    funext a
    obtain rfl := Fin.eq_zero a
    rfl
  have hδ1 :
      (SimplexCategory.Hom.toOrderHom (SimplexCategory.δ 1).op.unop).toFun =
        (fun _ : Fin 1 => (0 : Fin 2)) := by
    funext a
    obtain rfl := Fin.eq_zero a
    rfl
  simp only [E, FormalCoproduct.cech_map, FormalCoproduct.mapPower_f,
    FormalCoproduct.mapPower_φ, cechOneTuple, finTwoArrowEquiv_symm_apply]
  rw [hδ0, hδ1]
  simp only
  congr 1


set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma augmentation_f_zero {T : Type u} [TopologicalSpace T]
    {κ : Type u} (U : κ → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (augmentation U P).f 0 =
      formalCoproductFromTerminal P ⊤ isTerminalTop
        (((FormalCoproduct.mk κ U).cech).obj (op ⦋0⦌)) := by
  apply CochainComplex.fromSingle₀Equiv_symm_apply_f_zero

noncomputable def coverSourceIso {T : Type u} [TopologicalSpace T]
    {κ : Type u} (U : κ → Opens T) (hU : iSup U = ⊤)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    P.obj (op ⊤) ≅ P.obj (op (iSup U)) :=
  P.mapIso (eqToIso hU).op

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma augmentation_degreeZeroComparison {T : Type u} [TopologicalSpace T]
    {κ : Type u} (U : κ → Opens T) (hU : iSup U = ⊤)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (augmentation U P).f 0 ≫ degreeZeroComparison U P =
      (coverSourceIso U hU P).hom ≫
        TopCat.Presheaf.SheafConditionEqualizerProducts.res
          (X := TopCat.of T) P U := by
  apply Pi.hom_ext _ _ fun i => ?_
  rw [Category.assoc, degreeZeroComparison_π]
  rw [augmentation_f_zero]
  rw [Category.assoc]
  rw [TopCat.Presheaf.SheafConditionEqualizerProducts.res_π]
  dsimp [formalCoproductFromTerminal, coverSourceIso]
  rw [Pi.lift_comp_π_assoc]
  rw [← P.map_comp]
  rw [← P.map_comp]
  congr 1

theorem augmentation_mono_sameUniverse
    {T : Type u} [TopologicalSpace T] {κ : Type u}
    (U : κ → Opens T)
    (hU : iSup U = ⊤)
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) :
    Mono ((augmentation U F.obj).f 0) := by
  have hSheaf :=
    (TopCat.Presheaf.isSheaf_iff_isSheafEqualizerProducts
      (X := TopCat.of T) F.obj).1 F.property
  let hLimit := (hSheaf (ι := κ) U).some
  letI : Mono
      (TopCat.Presheaf.SheafConditionEqualizerProducts.res
        (X := TopCat.of T) F.obj U) :=
    Fork.IsLimit.mono hLimit
  letI : Mono (coverSourceIso U hU F.obj).hom := inferInstance
  let hQ : Mono ((coverSourceIso U hU F.obj).hom ≫
      TopCat.Presheaf.SheafConditionEqualizerProducts.res
        (X := TopCat.of T) F.obj U) :=
    ⟨fun g h eq => by
      apply (cancel_mono (coverSourceIso U hU F.obj).hom).mp
      apply (cancel_mono
        (TopCat.Presheaf.SheafConditionEqualizerProducts.res
          (X := TopCat.of T) F.obj U)).mp
      simpa only [Category.assoc] using eq⟩
  letI : Mono ((augmentation U F.obj).f 0 ≫ degreeZeroComparison U F.obj) := by
    rw [augmentation_degreeZeroComparison U hU F.obj]
    exact hQ
  exact mono_of_mono_fac
    (f := degreeZeroComparison U F.obj)
    (g := (augmentation U F.obj).f 0)
    (h := (augmentation U F.obj).f 0 ≫ degreeZeroComparison U F.obj) rfl

noncomputable def finLiftCover {T : Type u} [TopologicalSpace T]
    {m : ℕ} (U : Fin m → Opens T) : ULift.{u} (Fin m) → Opens T :=
  fun i => U i.down

lemma iSup_finLiftCover {T : Type u} [TopologicalSpace T]
    {m : ℕ} (U : Fin m → Opens T) : iSup (finLiftCover U) = iSup U := by
  apply le_antisymm
  · exact iSup_le fun j => le_iSup U j.down
  · exact iSup_le fun i => le_iSup (finLiftCover U) (ULift.up i)

noncomputable def finPairEquiv (m : ℕ) :
    ULift.{u} (Fin m) × ULift.{u} (Fin m) ≃ Fin m × Fin m :=
  Equiv.prodCongr Equiv.ulift Equiv.ulift

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma finLift_resDifference_reindex
    {T : Type u} [TopologicalSpace T] {m : ℕ}
    (U : Fin m → Opens T) (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (TopCat.Presheaf.SheafConditionEqualizerProducts.leftRes
        (X := TopCat.of T) P (finLiftCover U) -
      TopCat.Presheaf.SheafConditionEqualizerProducts.rightRes
        (X := TopCat.of T) P (finLiftCover U)) ≫
      (Pi.reindex (finPairEquiv m)
        (fun p : Fin m × Fin m => P.obj (op (U p.1 ⊓ U p.2)))).hom =
    (Pi.reindex Equiv.ulift (fun i : Fin m => P.obj (op (U i)))).hom ≫
      (finLeftRes U P - finRightRes U P) := by
  apply Pi.hom_ext _ _ fun p => ?_
  simp only [Preadditive.sub_comp, Preadditive.comp_sub]
  rw [show p = finPairEquiv m (ULift.up p.1, ULift.up p.2) by rfl]
  simp only [Category.assoc]
  rw [Pi.reindex_hom_π]
  change
    TopCat.Presheaf.SheafConditionEqualizerProducts.leftRes
        (X := TopCat.of T) P (finLiftCover U) ≫
        Pi.π (fun q : ULift.{u} (Fin m) × ULift.{u} (Fin m) =>
          P.obj (op (finLiftCover U q.1 ⊓ finLiftCover U q.2)))
          (ULift.up p.1, ULift.up p.2) -
      TopCat.Presheaf.SheafConditionEqualizerProducts.rightRes
        (X := TopCat.of T) P (finLiftCover U) ≫
        Pi.π (fun q : ULift.{u} (Fin m) × ULift.{u} (Fin m) =>
          P.obj (op (finLiftCover U q.1 ⊓ finLiftCover U q.2)))
          (ULift.up p.1, ULift.up p.2) =
    (Pi.reindex Equiv.ulift (fun i : Fin m => P.obj (op (U i)))).hom ≫
        finLeftRes U P ≫
          Pi.π (fun q : Fin m × Fin m =>
            P.obj (op (U q.1 ⊓ U q.2))) p -
      (Pi.reindex Equiv.ulift (fun i : Fin m => P.obj (op (U i)))).hom ≫
        finRightRes U P ≫
          Pi.π (fun q : Fin m × Fin m =>
            P.obj (op (U q.1 ⊓ U q.2))) p
  dsimp [TopCat.Presheaf.SheafConditionEqualizerProducts.leftRes,
    TopCat.Presheaf.SheafConditionEqualizerProducts.rightRes,
    finLeftRes, finRightRes]
  rw [Pi.lift_comp_π, Pi.lift_comp_π, Pi.lift_comp_π, Pi.lift_comp_π]
  dsimp [finLiftCover, finPairEquiv]
  congr 1
  · let hleft : U p.1 ⊓ U p.2 ⟶ U p.1 := homOfLE inf_le_left
    have hre := Pi.reindex_hom_π Equiv.ulift
      (fun i : Fin m => P.obj (op (U i))) (ULift.up p.1)
    exact congrArg (fun k => k ≫ P.map hleft.op) hre.symm
  · let hright : U p.1 ⊓ U p.2 ⟶ U p.2 := homOfLE inf_le_right
    have hre := Pi.reindex_hom_π Equiv.ulift
      (fun i : Fin m => P.obj (op (U i))) (ULift.up p.2)
    exact congrArg (fun k => k ≫ P.map hright.op) hre.symm

noncomputable def finSheafEqualizerShortComplex
    {T : Type u} [TopologicalSpace T] {m : ℕ}
    (U : Fin m → Opens T) (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    ShortComplex AddCommGrpCat.{u} :=
  ShortComplex.mk (finGlobalRes U P) (finLeftRes U P - finRightRes U P) (by
    apply Pi.hom_ext _ _ fun p => ?_
    simp only [Preadditive.comp_sub, Preadditive.sub_comp, zero_comp]
    apply sub_eq_zero.mpr
    rw [Category.assoc, Category.assoc]
    dsimp [finLeftRes, finRightRes]
    rw [Pi.lift_comp_π, Pi.lift_comp_π]
    dsimp [finGlobalRes]
    rw [Pi.lift_comp_π_assoc, Pi.lift_comp_π_assoc]
    rw [← P.map_comp, ← P.map_comp]
    congr 1)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma finGlobalRes_eq
    {T : Type u} [TopologicalSpace T] {m : ℕ}
    (U : Fin m → Opens T) (hU : iSup U = ⊤)
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) :
    ((coverSourceIso (finLiftCover U) ((iSup_finLiftCover U).trans hU) F.obj).hom ≫
      TopCat.Presheaf.SheafConditionEqualizerProducts.res
        (X := TopCat.of T) F.obj (finLiftCover U)) ≫
      (Pi.reindex Equiv.ulift (fun i => F.obj.obj (op (U i)))).hom =
        finGlobalRes U F.obj := by
  apply Pi.hom_ext _ _ fun i => ?_
  rw [Category.assoc]
  rw [show i = Equiv.ulift (ULift.up i) by rfl]
  rw [Pi.reindex_hom_π]
  rw [Category.assoc]
  change (coverSourceIso (finLiftCover U)
      ((iSup_finLiftCover U).trans hU) F.obj).hom ≫
    TopCat.Presheaf.SheafConditionEqualizerProducts.res
      (X := TopCat.of T) F.obj (finLiftCover U) ≫
    Pi.π (fun j : ULift.{u} (Fin m) =>
      F.obj.obj (op (finLiftCover U j))) (ULift.up i) = _
  rw [TopCat.Presheaf.SheafConditionEqualizerProducts.res_π]
  dsimp [coverSourceIso, finGlobalRes, finLiftCover]
  rw [Pi.lift_comp_π]
  rw [← F.obj.map_comp]
  congr 1

set_option maxHeartbeats 800000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem augmentation_exact_source_of_isFlasque_fin
    {T : Type u} [TopologicalSpace T] {m : ℕ}
    (U : Fin m → Opens T) (hU : iSup U = ⊤)
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})
    [TopCat.Presheaf.IsFlasque (X := TopCat.of T) F.obj] :
    Mono ((augmentation U F.obj).f 0) := by
  let V := finLiftCover U
  have hV : iSup V = ⊤ := (iSup_finLiftCover U).trans hU
  let r := Pi.reindex Equiv.ulift (fun i => F.obj.obj (op (U i)))
  letI : Mono ((augmentation V F.obj).f 0) :=
    augmentation_mono_sameUniverse V hV F
  letI : Mono (degreeZeroComparison V F.obj) := by
    rw [degreeZeroComparison_eq_cechXZeroIso_hom]
    infer_instance
  letI : Mono ((augmentation V F.obj).f 0 ≫ degreeZeroComparison V F.obj) :=
    inferInstance
  letI : Mono ((coverSourceIso V hV F.obj).hom ≫
      TopCat.Presheaf.SheafConditionEqualizerProducts.res
        (X := TopCat.of T) F.obj V) := by
    rw [← augmentation_degreeZeroComparison V hV F.obj]
    infer_instance
  letI : Mono r.hom := inferInstance
  letI : Mono (finGlobalRes U F.obj) := by
    rw [← finGlobalRes_eq U hU F]
    infer_instance
  letI : Mono (finDegreeZeroComparison U F.obj) := by
    rw [finDegreeZeroComparison_eq_finCechXZeroIso_hom]
    infer_instance
  letI : Mono
      ((augmentation U F.obj).f 0 ≫ finDegreeZeroComparison U F.obj) := by
    rw [finAugmentation_degreeZeroComparison]
    infer_instance
  exact mono_of_mono_fac
    (f := finDegreeZeroComparison U F.obj)
    (g := (augmentation U F.obj).f 0)
    (h := (augmentation U F.obj).f 0 ≫ finDegreeZeroComparison U F.obj) rfl

noncomputable def augmentationShortComplex {T : Type u} [TopologicalSpace T]
    {κ : Type w} [UnivLE.{w, u}] (U : κ → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
  ShortComplex AddCommGrpCat.{u} :=
  ShortComplex.mk ((augmentation U P).f 0) ((complex U P).d 0 1) (by
    rw [(augmentation U P).comm 0 1]
    rfl)

noncomputable def sheafEqualizerShortComplex {T : Type u} [TopologicalSpace T]
    {κ : Type u} (U : κ → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    ShortComplex AddCommGrpCat.{u} :=
  ShortComplex.mk
    (TopCat.Presheaf.SheafConditionEqualizerProducts.res
      (X := TopCat.of T) P U)
    (TopCat.Presheaf.SheafConditionEqualizerProducts.leftRes
      (X := TopCat.of T) P U -
      TopCat.Presheaf.SheafConditionEqualizerProducts.rightRes
        (X := TopCat.of T) P U)
    (by rw [Preadditive.comp_sub,
      TopCat.Presheaf.SheafConditionEqualizerProducts.w, sub_self])

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem sheafEqualizerShortComplex_exact
    {T : Type u} [TopologicalSpace T] {κ : Type u} (U : κ → Opens T)
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) :
    (sheafEqualizerShortComplex U F.obj).Exact := by
  have hSheaf :=
    (TopCat.Presheaf.isSheaf_iff_isSheafEqualizerProducts
      (X := TopCat.of T) F.obj).1 F.property
  let hLimit := (hSheaf (ι := κ) U).some
  apply ShortComplex.exact_of_f_is_kernel
  let hKernel := CategoryTheory.Preadditive.isLimitKernelForkOfFork hLimit
  apply hKernel.ofIsoLimit
  apply Fork.ext (Iso.refl _)

noncomputable def negIso (X : AddCommGrpCat.{u}) : X ≅ X where
  hom := -𝟙 X
  inv := -𝟙 X
  hom_inv_id := by simp
  inv_hom_id := by simp

lemma sub_comp_neg_id {X Y : AddCommGrpCat.{u}} (f g : X ⟶ Y) :
    (f - g) ≫ (-𝟙 Y) = g - f := by
  simp only [Preadditive.comp_neg, Category.comp_id]
  abel

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def augmentationShortComplexIsoSheafEqualizer
    {T : Type u} [TopologicalSpace T] {κ : Type u} (U : κ → Opens T)
    (hU : iSup U = ⊤) (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    augmentationShortComplex (κ := κ) U P ≅ sheafEqualizerShortComplex U P := by
  refine ShortComplex.isoMk (coverSourceIso U hU P) (cechXZeroIso U P)
    (cechXOneIso U P ≪≫ negIso _) (comm₁₂ := ?_) (comm₂₃ := ?_)
  · rw [← degreeZeroComparison_eq_cechXZeroIso_hom]
    exact (augmentation_degreeZeroComparison U hU P).symm
  · change (cechXZeroIso U P).hom ≫
        (TopCat.Presheaf.SheafConditionEqualizerProducts.leftRes
          (X := TopCat.of T) P U -
        TopCat.Presheaf.SheafConditionEqualizerProducts.rightRes
          (X := TopCat.of T) P U) =
      (complex U P).d 0 1 ≫ (cechXOneIso U P).hom ≫ (-𝟙 _)
    rw [← degreeZeroComparison_eq_cechXZeroIso_hom,
      ← degreeOneComparison_eq_cechXOneIso_hom]
    rw [← Category.assoc, differential_degreeOneComparison, Category.assoc,
      sub_comp_neg_id]

theorem augmentation_exact_zero_sameUniverse
    {T : Type u} [TopologicalSpace T] {κ : Type u}
    (U : κ → Opens T) (hU : iSup U = ⊤)
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) :
    (augmentationShortComplex (κ := κ) U F.obj).Exact := by
  exact ShortComplex.exact_of_iso
    (augmentationShortComplexIsoSheafEqualizer U hU F.obj).symm
    (sheafEqualizerShortComplex_exact U F)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def sheafEqualizerLiftIsoFin
    {T : Type u} [TopologicalSpace T] {m : ℕ}
    (U : Fin m → Opens T) (hU : iSup U = ⊤)
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) :
    sheafEqualizerShortComplex (finLiftCover U) F.obj ≅
      finSheafEqualizerShortComplex U F.obj := by
  let V := finLiftCover U
  have hV : iSup V = ⊤ := (iSup_finLiftCover U).trans hU
  let r₀ := Pi.reindex Equiv.ulift
    (fun i : Fin m => F.obj.obj (op (U i)))
  let r₁ := Pi.reindex (finPairEquiv m)
    (fun p : Fin m × Fin m => F.obj.obj (op (U p.1 ⊓ U p.2)))
  refine ShortComplex.isoMk (coverSourceIso V hV F.obj).symm r₀ r₁
    (comm₁₂ := ?_) (comm₂₃ := ?_)
  · change (coverSourceIso V hV F.obj).inv ≫ finGlobalRes U F.obj =
      TopCat.Presheaf.SheafConditionEqualizerProducts.res
        (X := TopCat.of T) F.obj V ≫ r₀.hom
    apply (cancel_epi (coverSourceIso V hV F.obj).hom).mp
    rw [Iso.hom_inv_id_assoc]
    rw [← Category.assoc]
    exact (finGlobalRes_eq U hU F).symm
  · exact (finLift_resDifference_reindex U F.obj).symm

theorem finSheafEqualizerShortComplex_exact
    {T : Type u} [TopologicalSpace T] {m : ℕ}
    (U : Fin m → Opens T) (hU : iSup U = ⊤)
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) :
    (finSheafEqualizerShortComplex U F.obj).Exact :=
  ShortComplex.exact_of_iso (sheafEqualizerLiftIsoFin U hU F)
    (sheafEqualizerShortComplex_exact (finLiftCover U) F)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def finAugmentationShortComplexIsoSheafEqualizer
    {T : Type u} [TopologicalSpace T] {m : ℕ}
    (U : Fin m → Opens T) (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    augmentationShortComplex (κ := Fin m) U P ≅ finSheafEqualizerShortComplex U P := by
  refine ShortComplex.isoMk (Iso.refl _) (finCechXZeroIso U P)
    (finCechXOneIso U P ≪≫ negIso _) (comm₁₂ := ?_) (comm₂₃ := ?_)
  · rw [← finDegreeZeroComparison_eq_finCechXZeroIso_hom]
    exact (finAugmentation_degreeZeroComparison U P).symm
  · change (finCechXZeroIso U P).hom ≫ (finLeftRes U P - finRightRes U P) =
      (complex U P).d 0 1 ≫ (finCechXOneIso U P).hom ≫ (-𝟙 _)
    rw [← finDegreeZeroComparison_eq_finCechXZeroIso_hom,
      ← finDegreeOneComparison_eq_finCechXOneIso_hom]
    rw [← Category.assoc, finDifferential_degreeOneComparison, Category.assoc,
      sub_comp_neg_id]

theorem augmentation_exact_zero_of_isFlasque_fin
    {T : Type u} [TopologicalSpace T] {m : ℕ}
    (U : Fin m → Opens T) (hU : iSup U = ⊤)
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})
    [TopCat.Presheaf.IsFlasque (X := TopCat.of T) F.obj] :
    (augmentationShortComplex (κ := Fin m) U F.obj).Exact :=
  ShortComplex.exact_of_iso
    (finAugmentationShortComplexIsoSheafEqualizer U F.obj).symm
    (finSheafEqualizerShortComplex_exact U hU F)

omit [HasFiniteProducts C] in
lemma sigmaMap_mono_of_mono {β : Type v} {M N : AddCommGrpCat.{max u' v}}
    (f : M ⟶ N) [Mono f] : Mono (Limits.Sigma.map (fun _ : β => f)) := by
  letI : AB4OfSize.{v} AddCommGrpCat.{max u' v} :=
    AB4OfSize_shrink.{v, u'} AddCommGrpCat.{max u' v}
  let F : Discrete β ⥤ AddCommGrpCat.{max u' v} := Discrete.functor (fun _ => M)
  let G : Discrete β ⥤ AddCommGrpCat.{max u' v} := Discrete.functor (fun _ => N)
  let p : F ⟶ G := Discrete.natTrans (fun _ => f)
  change Mono ((colim (J := Discrete β) (C := AddCommGrpCat.{max u' v})).map p)
  letI : Mono p := by
    rw [NatTrans.mono_iff_mono_app' AddCommGrpCat.{max u' v}]
    intro
    change Mono f
    infer_instance
  letI := preservesMonomorphisms_of_preservesLimitsOfShape
    (colim (J := Discrete β) (C := AddCommGrpCat.{max u' v}))
  exact Functor.map_mono _ p

omit [HasFiniteProducts C] in
noncomputable instance evaluationLeftAdjoint_preservesMonomorphisms (X : C) :
      (evaluationLeftAdjoint AddCommGrpCat.{max u' v} X).PreservesMonomorphisms where
  preserves {M N} f _ := by
    rw [NatTrans.mono_iff_mono_app' AddCommGrpCat.{max u' v}]
    intro Y
    rw [show ((evaluationLeftAdjoint AddCommGrpCat.{max u' v} X).map f).app Y =
      Limits.Sigma.map (fun _ : X ⟶ Y => f) by
        change Limits.Sigma.desc (fun g : X ⟶ Y =>
          f ≫ Limits.Sigma.ι (fun _ : X ⟶ Y => N) g) = _
        apply Limits.Sigma.hom_ext
        intro g
        rw [Limits.Sigma.ι_comp_desc, Limits.Sigma.ι_map]]
    exact sigmaMap_mono_of_mono f

omit [HasFiniteProducts C] in
noncomputable instance evaluation_preservesInjectives (X : C) :
    ((evaluation C AddCommGrpCat.{max u' v}).obj X).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (evaluationAdjunctionRight AddCommGrpCat.{max u' v} X)

omit [HasFiniteProducts C] in
theorem injective_presheaf_obj
    (P : Cᵒᵖ ⥤ AddCommGrpCat.{max u v w}) [Injective P] (X : Cᵒᵖ) :
    Injective (P.obj X) := by
  letI : ((evaluation Cᵒᵖ AddCommGrpCat.{max u v w}).obj X).PreservesInjectiveObjects :=
    @evaluation_preservesInjectives.{v, u, max u w} Cᵒᵖ inferInstance X
  exact Functor.injective_obj
    ((evaluation Cᵒᵖ AddCommGrpCat.{max u v w}).obj X) P

theorem injective_complex_X (U : ι → C)
    (P : Cᵒᵖ ⥤ AddCommGrpCat.{max u v w}) [Injective P] (n : ℕ) :
    Injective ((complex U P).X n) := by
  let E := (FormalCoproduct.mk ι U).cech
  change Injective (((FormalCoproduct.cochainComplexFunctor E).obj P).X n)
  rw [FormalCoproduct.cochainComplexFunctor_obj_X]
  letI (i : (E.obj (op ⦋n⦌)).I) :
      Injective (P.obj (op ((E.obj (op ⦋n⦌)).obj i))) :=
    injective_presheaf_obj P _
  infer_instance

omit [HasFiniteProducts C] in
theorem injective_augmentation_X
    (P : Cᵒᵖ ⥤ AddCommGrpCat.{max u v w}) [Injective P] (T : C) :
    Injective (P.obj (op T)) :=
  injective_presheaf_obj P _

noncomputable def freeAbelianYonedaMap {X Y : C} (f : X ⟶ Y) :
    yoneda.obj X ⋙ AddCommGrpCat.free ⟶ yoneda.obj Y ⋙ AddCommGrpCat.free :=
  Functor.whiskerRight (yoneda.map f) AddCommGrpCat.free

instance freeAbelianYonedaMap_mono {X Y : C} (f : X ⟶ Y) [Mono f] :
    Mono (freeAbelianYonedaMap f) := by
  dsimp only [freeAbelianYonedaMap]
  infer_instance

omit [HasFiniteProducts C] in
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

noncomputable def freeYonedaMap {X Y : C} (f : X ⟶ Y)
    (M : AddCommGrpCat.{max u v}) :
    Presheaf.freeYoneda X M ⟶ Presheaf.freeYoneda Y M where
  app Z := Sigma.map' (fun g => g ≫ f) (fun _ => 𝟙 M)
  naturality Z Z' g := by
    apply Sigma.hom_ext
    intro h
    simp [Presheaf.freeYoneda, Category.assoc]

instance freeYonedaMap_mono {X Y : C} (f : X ⟶ Y) [Mono f]
    (M : AddCommGrpCat.{max u v}) : Mono (freeYonedaMap f M) := by
  rw [NatTrans.mono_iff_mono_app]
  intro Z
  dsimp only [freeYonedaMap, Presheaf.freeYoneda]
  exact MonoCoprod.mono_map'_of_injective
    (fun _ : Z.unop ⟶ Y => M) (fun g => g ≫ f)
    (fun _ _ e => (cancel_mono f).1 e)

omit [HasFiniteProducts C] in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma freeYonedaHomEquiv_map {X Y : C} (f : X ⟶ Y)
    (M : AddCommGrpCat.{max u v}) :
    Presheaf.freeYonedaHomEquiv (freeYonedaMap f M) =
      Sigma.ι (fun (_ : X ⟶ Y) => M) f := by
  dsimp only [Presheaf.freeYonedaHomEquiv]
  change Sigma.ι (fun (_ : X ⟶ X) => M) (𝟙 X) ≫
      (freeYonedaMap f M).app (op X) = _
  dsimp only [freeYonedaMap]
  rw [Sigma.ι_comp_map']
  simp

omit [HasFiniteProducts C] in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma freeYonedaHomEquiv_precomp {X Y : C} (f : X ⟶ Y)
    (M : AddCommGrpCat.{max u v}) (P : Cᵒᵖ ⥤ AddCommGrpCat.{max u v})
    (h : Presheaf.freeYoneda Y M ⟶ P) :
    Presheaf.freeYonedaHomEquiv (freeYonedaMap f M ≫ h) =
      Presheaf.freeYonedaHomEquiv h ≫ P.map f.op := by
  rw [Presheaf.freeYonedaHomEquiv_comp, freeYonedaHomEquiv_map]
  change Sigma.ι (fun (_ : X ⟶ Y) => M) f ≫ h.app (op X) =
    (Sigma.ι (fun (_ : Y ⟶ Y) => M) (𝟙 Y) ≫ h.app (op Y)) ≫ P.map f.op
  rw [Category.assoc, ← h.naturality f.op, ← Category.assoc]
  dsimp only [Presheaf.freeYoneda]
  rw [Sigma.ι_comp_map']
  simp

noncomputable def presheafRestrictionSectionOfInjective
    (P : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) [Injective P]
    {X Y : C} (f : X ⟶ Y) [Mono f] : P.obj (op X) ⟶ P.obj (op Y) := by
  let M := P.obj (op X)
  let g : Presheaf.freeYoneda X M ⟶ P :=
    Presheaf.freeYonedaHomEquiv.symm (𝟙 M)
  let m : Presheaf.freeYoneda X M ⟶ Presheaf.freeYoneda Y M :=
    freeYonedaMap f M
  let h : Presheaf.freeYoneda Y M ⟶ P := Injective.factorThru g m
  exact Presheaf.freeYonedaHomEquiv h

omit [HasFiniteProducts C] in
lemma presheafRestrictionSectionOfInjective_comp
    (P : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) [Injective P]
    {X Y : C} (f : X ⟶ Y) [Mono f] :
    presheafRestrictionSectionOfInjective P f ≫ P.map f.op = 𝟙 _ := by
  dsimp only [presheafRestrictionSectionOfInjective]
  rw [← freeYonedaHomEquiv_precomp]
  rw [Injective.comp_factorThru]
  exact Presheaf.freeYonedaHomEquiv.apply_symm_apply _

noncomputable def presheafRestrictionSectionPiOfInjective
    (P : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) [Injective P]
    {β : Type w} (X Y : β → C) (f : ∀ j, X j ⟶ Y j) [∀ j, Mono (f j)]
    [HasProduct (fun j => P.obj (op (X j)))]
    [HasProduct (fun j => P.obj (op (Y j)))] :
    (∏ᶜ fun j => P.obj (op (X j))) ⟶ ∏ᶜ fun j => P.obj (op (Y j)) :=
  Limits.Pi.map fun j => presheafRestrictionSectionOfInjective P (f j)

omit [HasFiniteProducts C] in
lemma presheafRestrictionSectionPiOfInjective_comp
    (P : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) [Injective P]
    {β : Type w} (X Y : β → C) (f : ∀ j, X j ⟶ Y j) [∀ j, Mono (f j)]
    [HasProduct (fun j => P.obj (op (X j)))]
    [HasProduct (fun j => P.obj (op (Y j)))] :
    presheafRestrictionSectionPiOfInjective P X Y f ≫
        Limits.Pi.map (fun j => P.map (f j).op) = 𝟙 _ := by
  apply Pi.hom_ext _ _ fun j => ?_
  simp [presheafRestrictionSectionPiOfInjective,
    presheafRestrictionSectionOfInjective_comp]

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

noncomputable def restrictionSectionOfInjective {T : Type u} [TopologicalSpace T]
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) [Injective F]
    {U V : (Opens T)ᵒᵖ} (i : U ⟶ V) : F.obj.obj V ⟶ F.obj.obj U := by
  let P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u} := F.obj
  letI : Injective P := Functor.injective_obj
    (sheafToPresheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) F
  exact presheafRestrictionSectionOfInjective P i.unop

lemma restrictionSectionOfInjective_comp {T : Type u} [TopologicalSpace T]
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) [Injective F]
    {U V : (Opens T)ᵒᵖ} (i : U ⟶ V) :
    restrictionSectionOfInjective F i ≫ F.obj.map i = 𝟙 _ := by
  let P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u} := F.obj
  letI : Injective P := Functor.injective_obj
    (sheafToPresheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) F
  exact presheafRestrictionSectionOfInjective_comp P i.unop

lemma restriction_epi_of_injective_section {T : Type u} [TopologicalSpace T]
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) [Injective F]
    {U V : (Opens T)ᵒᵖ} (i : U ⟶ V) : Epi (F.obj.map i) :=
  epi_of_epi_fac (restrictionSectionOfInjective_comp F i)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable instance upNatTensorSigns :
    ComplexShape.TensorSigns (ComplexShape.up ℕ) where
  ε' := MonoidHom.mk' (fun (n : ℕ) => (-1 : ℤˣ) ^ n) (pow_add (-1 : ℤˣ))
  rel_add p q r (hpq : p + 1 = q) := by dsimp; omega
  add_rel p q r (hpq : p + 1 = q) := by dsimp; omega
  ε'_succ := by
    rintro p _ rfl
    dsimp
    rw [pow_succ]
    simp

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable instance upNatTotalComplexShapeSymmetry :
    TotalComplexShapeSymmetry (ComplexShape.up ℕ) (ComplexShape.up ℕ)
      (ComplexShape.up ℕ) where
  symm p q := add_comm q p
  σ p q := (-1 : ℤˣ) ^ (p * q)
  σ_ε₁ := by
    rintro p _ rfl q
    have heps (n : ℕ) :
        (ComplexShape.up ℕ).ε n = (-1 : ℤˣ) ^ n := rfl
    have hpow (n : ℕ) :
        ((-1 : ℤˣ) ^ n) * ((-1 : ℤˣ) ^ n) = 1 := by
      rw [← pow_add, ← two_mul n, pow_mul]
      norm_num
    dsimp
    rw [heps]
    rw [mul_one, ← pow_add, add_comm q, Nat.add_mul, one_mul, pow_add,
      pow_add, mul_assoc, hpow, mul_one]
  σ_ε₂ := by
    rintro p q _ rfl
    have heps (n : ℕ) :
        (ComplexShape.up ℕ).ε n = (-1 : ℤˣ) ^ n := rfl
    dsimp
    rw [heps]
    rw [one_mul, ← pow_add, Nat.mul_add, Nat.mul_one]

noncomputable def homologyFiniteProductIso {α : Type u} [Finite α]
    (K : α → CochainComplex AddCommGrpCat.{u} ℕ) (n : ℕ) :
    (∏ᶜ K).homology n ≅ ∏ᶜ fun a => (K a).homology n := by
  let H := HomologicalComplex.homologyFunctor AddCommGrpCat.{u}
    (ComplexShape.up ℕ) n
  let D := Discrete.functor K
  exact H.mapIso (Pi.isoLimit D) ≪≫
    preservesLimitIso H D ≪≫
    (Pi.isoLimit (D ⋙ H)).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma homologyFiniteProductIso_hom_π {α : Type u} [Finite α]
    (K : α → CochainComplex AddCommGrpCat.{u} ℕ) (n : ℕ) (a : α) :
    (homologyFiniteProductIso K n).hom ≫
        Pi.π (fun a => (K a).homology n) a =
      HomologicalComplex.homologyMap (Pi.π K a) n := by
  change HomologicalComplex.homologyMap (Pi.isoLimit (Discrete.functor K)).hom n ≫
      (preservesLimitIso
        (HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.up ℕ) n)
        (Discrete.functor K)).hom ≫
      (Pi.isoLimit ((Discrete.functor K) ⋙
        HomologicalComplex.homologyFunctor AddCommGrpCat.{u}
          (ComplexShape.up ℕ) n)).inv ≫ Pi.π _ a =
    HomologicalComplex.homologyMap (Pi.π K a) n
  simp only [Pi.isoLimit_inv_π]
  rw [preservesLimitIso_hom_π]
  let H := HomologicalComplex.homologyFunctor AddCommGrpCat.{u}
    (ComplexShape.up ℕ) n
  change H.map (Pi.isoLimit (Discrete.functor K)).hom ≫
      H.map (limit.π (Discrete.functor K) (Discrete.mk a)) =
    H.map (Pi.π K a)
  rw [← H.map_comp]
  exact congrArg H.map
    (Pi.isoLimit_hom_π (Discrete.functor K) a)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma homologyFiniteProductIso_naturality {α : Type u} [Finite α]
    {K L : α → CochainComplex AddCommGrpCat.{u} ℕ}
    (f : ∀ a, K a ⟶ L a) (n : ℕ) :
    HomologicalComplex.homologyMap (Limits.Pi.map f) n ≫
        (homologyFiniteProductIso L n).hom =
      (homologyFiniteProductIso K n).hom ≫
        Limits.Pi.map (fun a => HomologicalComplex.homologyMap (f a) n) := by
  apply Pi.hom_ext _ _ fun a => ?_
  simp only [Category.assoc, Limits.Pi.map_π,
    homologyFiniteProductIso_hom_π,
    homologyFiniteProductIso_hom_π_assoc]
  rw [← HomologicalComplex.homologyMap_comp,
    Limits.Pi.map_π, HomologicalComplex.homologyMap_comp]

noncomputable def extendUpNat {D : Type*} [Category* D] [HasZeroObject D] [HasZeroMorphisms D] :
    CochainComplex D ℕ ⥤ CochainComplex D ℤ :=
  ComplexShape.embeddingUpNat.extendFunctor D

variable {D : Type*} [Category* D] [Abelian D] [HasZeroObject D]

noncomputable def extendUpNatHomologyIso (K : CochainComplex D ℕ) (n : ℕ)
    [K.HasHomology n] [((extendUpNat).obj K).HasHomology (n : ℤ)] :
    ((extendUpNat).obj K).homology (n : ℤ) ≅ K.homology n := by
  change (K.extend ComplexShape.embeddingUpNat).homology (n : ℤ) ≅ K.homology n
  exact K.extendHomologyIso ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) (by rfl)

lemma extendUpNatHomologyIso_naturality {K L : CochainComplex D ℕ} (f : K ⟶ L)
    (n : ℕ) [K.HasHomology n] [L.HasHomology n]
    [((extendUpNat).obj K).HasHomology (n : ℤ)]
    [((extendUpNat).obj L).HasHomology (n : ℤ)] :
    HomologicalComplex.homologyMap ((extendUpNat).map f) (n : ℤ) ≫
        (extendUpNatHomologyIso L n).hom =
      (extendUpNatHomologyIso K n).hom ≫ HomologicalComplex.homologyMap f n := by
  change HomologicalComplex.homologyMap (HomologicalComplex.extendMap f ComplexShape.embeddingUpNat) (n : ℤ) ≫
      (L.extendHomologyIso ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) (by rfl)).hom =
    (K.extendHomologyIso ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) (by rfl)).hom ≫
      HomologicalComplex.homologyMap f n
  exact HomologicalComplex.extendHomologyIso_hom_naturality f
    ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) (by rfl)

abbrev sheafCohomologyUnit {T : Type u} [TopologicalSpace T] :
    Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u} :=
  (constantSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (ULift.{u} ℤ))

abbrev sheafGlobalSectionsComplex {T : Type u} [TopologicalSpace T]
    {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}}
    (R : InjectiveResolution F) : CochainComplex AddCommGrpCat.{u} ℕ :=
  (((preadditiveCoyoneda.obj (.op (sheafCohomologyUnit (T := T)))).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj R.cocomplex)

abbrev sheafHomComplex {T : Type u} [TopologicalSpace T]
    {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}}
    (R : InjectiveResolution F) : CochainComplex AddCommGrpCat.{u} ℤ :=
  ((CochainComplex.singleFunctor
    (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) 0).obj
      (sheafCohomologyUnit (T := T))).HomComplex R.cochainComplex

section GlobalSectionsHomComplex

variable {T : Type u} [TopologicalSpace T]
variable {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}}
variable (R : InjectiveResolution F)

noncomputable def homEquivSections (G : Sheaf
    (Opens.grothendieckTopology T) AddCommGrpCat.{u}) :
    (sheafCohomologyUnit (T := T) ⟶ G) ≃+ G.obj.obj (.op ⊤) :=
  ((constantSheafAdj (Opens.grothendieckTopology T) AddCommGrpCat
    isTerminalTop).homAddEquiv _ G).trans
      (AddCommGrpCat.uliftZMultiplesAddEquiv _)

noncomputable def homPostcompIso {C : Type*} [Category* C] [Preadditive C]
    (X : C) {Y Z : C} (e : Y ≅ Z) : (X ⟶ Y) ≃+ (X ⟶ Z) where
  toFun f := f ≫ e.hom
  invFun f := f ≫ e.inv
  left_inv f := by simp
  right_inv f := by simp
  map_add' f g := by simp

noncomputable def globalSectionsComplexIsoHomComplexX (n : ℤ) :
    ((sheafGlobalSectionsComplex R).extend ComplexShape.embeddingUpNat).X n ≅
      (sheafHomComplex R).X n := by
  by_cases hn : 0 ≤ n
  · let k := n.toNat
    have hk : (k : ℤ) = n := Int.toNat_of_nonneg hn
    exact HomologicalComplex.extendXIso (sheafGlobalSectionsComplex R)
        ComplexShape.embeddingUpNat (i := k) hk ≪≫
      ((homPostcompIso (sheafCohomologyUnit (T := T))
        (R.cochainComplexXIso n k hk).symm).trans
          (CochainComplex.HomComplex.Cochain.fromSingleEquiv
            (show (0 : ℤ) + n = n by simp)).symm).toAddCommGrpIso
  · exact IsZero.iso
      ((sheafGlobalSectionsComplex R).isZero_extend_X
        ComplexShape.embeddingUpNat n (by
          intro i hi
          have hfi : (0 : ℤ) ≤ ComplexShape.embeddingUpNat.f i := by simp
          omega))
      (by
        rw [AddCommGrpCat.isZero_iff_subsingleton]
        refine ⟨fun x y => ?_⟩
        apply (CochainComplex.HomComplex.Cochain.fromSingleEquiv
          (show (0 : ℤ) + n = n by simp)).injective
        exact (CochainComplex.isZero_of_isStrictlyGE R.cochainComplex 0 n
          (by omega)).eq_of_tgt _ _)

lemma globalSectionsComplexIsoHomComplexX_nat (k : ℕ) :
    globalSectionsComplexIsoHomComplexX R (k : ℤ) =
      (HomologicalComplex.extendXIso (sheafGlobalSectionsComplex R)
        ComplexShape.embeddingUpNat (i := k) rfl ≪≫
      ((homPostcompIso (sheafCohomologyUnit (T := T))
        (R.cochainComplexXIso (k : ℤ) k rfl).symm).trans
          (CochainComplex.HomComplex.Cochain.fromSingleEquiv
            (show (0 : ℤ) + k = k by simp)).symm).toAddCommGrpIso) := by
  unfold globalSectionsComplexIsoHomComplexX
  rw [dif_pos (show (0 : ℤ) ≤ k by simp)]
  apply Iso.ext
  rfl

lemma globalSectionsComplexIsoHomComplexX_hom_apply_nat (k : ℕ)
    (x : ((sheafGlobalSectionsComplex R).extend
      ComplexShape.embeddingUpNat).X (k : ℤ)) :
    (globalSectionsComplexIsoHomComplexX R (k : ℤ)).hom x =
      CochainComplex.HomComplex.Cochain.fromSingleMk
        (((HomologicalComplex.extendXIso
          (sheafGlobalSectionsComplex R) ComplexShape.embeddingUpNat
            (i := k) rfl).hom x) ≫
          (R.cochainComplexXIso (k : ℤ) k rfl).inv)
        (show (0 : ℤ) + k = k by simp) := by
  rw [globalSectionsComplexIsoHomComplexX_nat]
  rfl

lemma sheafHomComplex_d_apply (i j : ℤ)
    (a : CochainComplex.HomComplex.Cochain
      ((CochainComplex.singleFunctor
        (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) 0).obj
          (sheafCohomologyUnit (T := T))) R.cochainComplex i) :
    (sheafHomComplex R).d i j a =
      CochainComplex.HomComplex.δ i j a :=
  CochainComplex.HomComplex_d_hom_apply _ _ _ _ _

lemma globalSectionsExtendXIso_inv_hom_apply_nat (k : ℕ)
    (x : (sheafGlobalSectionsComplex R).X k) :
    (HomologicalComplex.extendXIso
      (sheafGlobalSectionsComplex R) ComplexShape.embeddingUpNat
        (i' := (k : ℤ)) (i := k) rfl).hom
      ((HomologicalComplex.extendXIso
        (sheafGlobalSectionsComplex R) ComplexShape.embeddingUpNat
          (i' := (k : ℤ)) (i := k) rfl).inv x) = x :=
  CategoryTheory.Iso.inv_hom_id_apply _ x

lemma globalSectionsComplexIsoHomComplex_d_nat (k : ℕ)
    (x : ((sheafGlobalSectionsComplex R).extend
      ComplexShape.embeddingUpNat).X
        (ComplexShape.embeddingUpNat.f k)) :
    (((HomologicalComplex.extendXIso
        (sheafGlobalSectionsComplex R) ComplexShape.embeddingUpNat
          (i := k) rfl).hom x) ≫
      (R.cochainComplexXIso (k : ℤ) k rfl).inv) ≫
        R.cochainComplex.d (k : ℤ) ((k + 1 : ℕ) : ℤ) =
      ((HomologicalComplex.extendXIso
        (sheafGlobalSectionsComplex R) ComplexShape.embeddingUpNat
          (i := k + 1) rfl).hom
        (((sheafGlobalSectionsComplex R).extend
          ComplexShape.embeddingUpNat).d
            (ComplexShape.embeddingUpNat.f k)
            (ComplexShape.embeddingUpNat.f (k + 1)) x)) ≫
      (R.cochainComplexXIso
        ((k + 1 : ℕ) : ℤ) (k + 1) rfl).inv := by
  rw [R.cochainComplex_d (k : ℤ) ((k + 1 : ℕ) : ℤ)
    k (k + 1) rfl rfl]
  rw [HomologicalComplex.extend_d_eq
    (sheafGlobalSectionsComplex R) ComplexShape.embeddingUpNat
    (i' := ComplexShape.embeddingUpNat.f k)
    (j' := ComplexShape.embeddingUpNat.f (k + 1))
    (i := k) (j := k + 1) rfl rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc,
    ConcreteCategory.comp_apply, CategoryTheory.Iso.inv_hom_id_apply]
  rfl

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
noncomputable def globalSectionsComplexIsoHomComplex :
    (extendUpNat).obj (sheafGlobalSectionsComplex R) ≅ sheafHomComplex R :=
  HomologicalComplex.Hom.isoOfComponents
    (globalSectionsComplexIsoHomComplexX R) (by
      intro i j hij
      obtain rfl := (ComplexShape.up ℤ).next_eq' hij
      rw [CochainComplex.next]
      change (globalSectionsComplexIsoHomComplexX R i).hom ≫
          (sheafHomComplex R).d i (i + 1) =
        ((sheafGlobalSectionsComplex R).extend
          ComplexShape.embeddingUpNat).d i (i + 1) ≫
          (globalSectionsComplexIsoHomComplexX R (i + 1)).hom
      by_cases hi : 0 ≤ i
      · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi
        rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega]
        ext x
        simp only [ConcreteCategory.comp_apply]
        rw [globalSectionsComplexIsoHomComplexX_hom_apply_nat R k,
          globalSectionsComplexIsoHomComplexX_hom_apply_nat R (k + 1)]
        let e₀ := HomologicalComplex.extendXIso
          (sheafGlobalSectionsComplex R) ComplexShape.embeddingUpNat
            (i := k) rfl
        let e₁ := HomologicalComplex.extendXIso
          (sheafGlobalSectionsComplex R) ComplexShape.embeddingUpNat
            (i := k + 1) rfl
        let t₀ := R.cochainComplexXIso (k : ℤ) k rfl
        let t₁ := R.cochainComplexXIso
          ((k + 1 : ℕ) : ℤ) (k + 1) rfl
        let dΓ := ((sheafGlobalSectionsComplex R).extend
          ComplexShape.embeddingUpNat).d
            (k : ℤ) ((k + 1 : ℕ) : ℤ)
        rw [sheafHomComplex_d_apply]
        rw [CochainComplex.HomComplex.Cochain.δ_fromSingleMk
          (e₀.hom x ≫ t₀.inv) (show (0 : ℤ) + k = k by simp)
          ((k + 1 : ℕ) : ℤ) ((k + 1 : ℕ) : ℤ) (by simp)]
        apply (CochainComplex.HomComplex.Cochain.fromSingleEquiv
          (show (0 : ℤ) + ((k : ℤ) + 1) = (k : ℤ) + 1 by simp)).injective
        simp only [CochainComplex.HomComplex.Cochain.fromSingleEquiv_fromSingleMk]
        exact globalSectionsComplexIsoHomComplex_d_nat R k x
      · exact ((sheafGlobalSectionsComplex R).isZero_extend_X
          ComplexShape.embeddingUpNat i (by
            intro k hk
            have hki : (0 : ℤ) ≤ ComplexShape.embeddingUpNat.f k := by simp
            omega)).eq_of_src _ _)

lemma globalSectionsComplexIsoHomComplex_hom_f (n : ℤ) :
    (globalSectionsComplexIsoHomComplex R).hom.f n =
      (globalSectionsComplexIsoHomComplexX R n).hom := by
  unfold globalSectionsComplexIsoHomComplex
  rfl

lemma globalSectionsComplexIsoHomComplex_hom_f_apply_nat (k : ℕ)
    (x : ((extendUpNat).obj
      (sheafGlobalSectionsComplex R)).X (k : ℤ)) :
    (globalSectionsComplexIsoHomComplex R).hom.f (k : ℤ) x =
      CochainComplex.HomComplex.Cochain.fromSingleMk
        (((HomologicalComplex.extendXIso
          (sheafGlobalSectionsComplex R) ComplexShape.embeddingUpNat
            (i := k) rfl).hom x) ≫
          (R.cochainComplexXIso (k : ℤ) k rfl).inv)
        (show (0 : ℤ) + k = k by simp) := by
  change ((sheafGlobalSectionsComplex R).extend
    ComplexShape.embeddingUpNat).X (k : ℤ) at x
  rw [globalSectionsComplexIsoHomComplex_hom_f]
  exact globalSectionsComplexIsoHomComplexX_hom_apply_nat R k x

noncomputable def sheafGlobalSectionsComplexMap
    {F' : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}}
    {R' : InjectiveResolution F'} {f : F ⟶ F'}
    (φ : InjectiveResolution.Hom R R' f) :
    sheafGlobalSectionsComplex R ⟶ sheafGlobalSectionsComplex R' :=
  ((preadditiveCoyoneda.obj (.op (sheafCohomologyUnit (T := T)))).mapHomologicalComplex
    (ComplexShape.up ℕ)).map φ.hom

lemma sheafGlobalSectionsComplexMap_f_apply
    {F' : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}}
    {R' : InjectiveResolution F'} {f : F ⟶ F'}
    (φ : InjectiveResolution.Hom R R' f) (k : ℕ)
    (x : (sheafGlobalSectionsComplex R).X k) :
    (sheafGlobalSectionsComplexMap R φ).f k x = x ≫ φ.hom.f k := rfl

lemma extendUpNat_map_f_nat
    {F' : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}}
    {R' : InjectiveResolution F'} {f : F ⟶ F'}
    (φ : InjectiveResolution.Hom R R' f) (k : ℕ) :
    ((extendUpNat).map (sheafGlobalSectionsComplexMap R φ)).f (k : ℤ) =
      (HomologicalComplex.extendXIso
        (sheafGlobalSectionsComplex R) ComplexShape.embeddingUpNat
          (i := k) rfl).hom ≫
      (sheafGlobalSectionsComplexMap R φ).f k ≫
      (HomologicalComplex.extendXIso
        (sheafGlobalSectionsComplex R') ComplexShape.embeddingUpNat
          (i := k) rfl).inv := by
  change (HomologicalComplex.extendMap (sheafGlobalSectionsComplexMap R φ)
    ComplexShape.embeddingUpNat).f (k : ℤ) = _
  exact HomologicalComplex.extendMap_f
    (sheafGlobalSectionsComplexMap R φ) ComplexShape.embeddingUpNat rfl

lemma globalSectionsExtendMap_apply_nat
    {F' : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}}
    {R' : InjectiveResolution F'} {f : F ⟶ F'}
    (φ : InjectiveResolution.Hom R R' f) (k : ℕ)
    (x : ((sheafGlobalSectionsComplex R).extend
      ComplexShape.embeddingUpNat).X
        (ComplexShape.embeddingUpNat.f k)) :
    (HomologicalComplex.extendXIso
      (sheafGlobalSectionsComplex R') ComplexShape.embeddingUpNat
        (i := k) rfl).hom
      ((HomologicalComplex.extendMap (sheafGlobalSectionsComplexMap R φ)
        ComplexShape.embeddingUpNat).f
          (ComplexShape.embeddingUpNat.f k) x) =
      (HomologicalComplex.extendXIso
        (sheafGlobalSectionsComplex R) ComplexShape.embeddingUpNat
          (i := k) rfl).hom x ≫ φ.hom.f k := by
  have h : (HomologicalComplex.extendMap (sheafGlobalSectionsComplexMap R φ)
        ComplexShape.embeddingUpNat).f
          (ComplexShape.embeddingUpNat.f k) ≫
        (HomologicalComplex.extendXIso
          (sheafGlobalSectionsComplex R') ComplexShape.embeddingUpNat
            (i := k) rfl).hom =
      (HomologicalComplex.extendXIso
        (sheafGlobalSectionsComplex R) ComplexShape.embeddingUpNat
          (i := k) rfl).hom ≫
        (sheafGlobalSectionsComplexMap R φ).f k := by
    rw [HomologicalComplex.extendMap_f
      (sheafGlobalSectionsComplexMap R φ) ComplexShape.embeddingUpNat rfl]
    simp
  have hx := congrArg (fun g => g x) h
  simpa only [ConcreteCategory.comp_apply,
    sheafGlobalSectionsComplexMap_f_apply] using hx

noncomputable def sheafHomComplexMap
    {F' : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}}
    {R' : InjectiveResolution F'} {f : F ⟶ F'}
    (φ : InjectiveResolution.Hom R R' f) :
    sheafHomComplex R ⟶ sheafHomComplex R' :=
  HomologicalComplex.Hom.mk (fun n => AddCommGrpCat.ofHom
    { toFun := fun z => z.comp
        (CochainComplex.HomComplex.Cochain.ofHom φ.hom') (add_zero n)
      map_zero' := by simp
      map_add' := by
        intro z z'
        exact CochainComplex.HomComplex.Cochain.add_comp _ _ _ _ }) (by
    intro i j hij
    ext z
    simp only [ConcreteCategory.comp_apply, sheafHomComplex_d_apply]
    exact CochainComplex.HomComplex.δ_comp_ofHom z φ.hom' j)

lemma sheafHomComplexMap_f_apply
    {F' : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}}
    {R' : InjectiveResolution F'} {f : F ⟶ F'}
    (φ : InjectiveResolution.Hom R R' f) (n : ℤ)
    (z : (sheafHomComplex R).X n) :
    (sheafHomComplexMap R φ).f n z = z.comp
      (CochainComplex.HomComplex.Cochain.ofHom φ.hom') (add_zero n) := rfl

lemma globalSectionsComplexIsoHomComplex_naturality_nat
    {F' : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}}
    {R' : InjectiveResolution F'} {f : F ⟶ F'}
    (φ : InjectiveResolution.Hom R R' f) (k : ℕ)
    (x : ((sheafGlobalSectionsComplex R).extend
      ComplexShape.embeddingUpNat).X
        (ComplexShape.embeddingUpNat.f k)) :
    (HomologicalComplex.extendXIso
      (sheafGlobalSectionsComplex R') ComplexShape.embeddingUpNat
        (i := k) rfl).hom
      ((HomologicalComplex.extendMap (sheafGlobalSectionsComplexMap R φ)
        ComplexShape.embeddingUpNat).f
          (ComplexShape.embeddingUpNat.f k) x) ≫
        (R'.cochainComplexXIso (k : ℤ) k rfl).inv =
      (((HomologicalComplex.extendXIso
        (sheafGlobalSectionsComplex R) ComplexShape.embeddingUpNat
          (i := k) rfl).hom x) ≫
        (R.cochainComplexXIso (k : ℤ) k rfl).inv) ≫ φ.hom'.f (k : ℤ) := by
  rw [globalSectionsExtendMap_apply_nat]
  rw [InjectiveResolution.Hom.hom'_f φ (k : ℤ) k rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
theorem globalSectionsComplexIsoHomComplex_naturality
    {F' : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}}
    {R' : InjectiveResolution F'} {f : F ⟶ F'}
    (φ : InjectiveResolution.Hom R R' f) :
    (extendUpNat).map (sheafGlobalSectionsComplexMap R φ) ≫
        (globalSectionsComplexIsoHomComplex R').hom =
      (globalSectionsComplexIsoHomComplex R).hom ≫ sheafHomComplexMap R φ := by
  apply HomologicalComplex.Hom.ext
  funext n
  by_cases hn : 0 ≤ n
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    ext x
    simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply]
    rw [globalSectionsComplexIsoHomComplex_hom_f_apply_nat R' k,
      globalSectionsComplexIsoHomComplex_hom_f_apply_nat R k,
      sheafHomComplexMap_f_apply]
    rw [← CochainComplex.HomComplex.Cochain.fromSingleMk_postcomp]
    apply (CochainComplex.HomComplex.Cochain.fromSingleEquiv
      (show (0 : ℤ) + k = k by simp)).injective
    simp only [CochainComplex.HomComplex.Cochain.fromSingleEquiv_fromSingleMk]
    change ((sheafGlobalSectionsComplex R).extend
      ComplexShape.embeddingUpNat).X
        (ComplexShape.embeddingUpNat.f k) at x
    exact globalSectionsComplexIsoHomComplex_naturality_nat R φ k x
  · exact ((sheafGlobalSectionsComplex R).isZero_extend_X
      ComplexShape.embeddingUpNat n (by
        intro k hk
        have hki : (0 : ℤ) ≤ ComplexShape.embeddingUpNat.f k := by simp
        omega)).eq_of_src _ _

end GlobalSectionsHomComplex

noncomputable def augmentationCofiber {T : Type u} [TopologicalSpace T]
    {κ : Type u} (U : κ → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    CochainComplex AddCommGrpCat.{u} ℤ :=
  HomologicalComplex.homotopyCofiber
    ((extendUpNat).map (augmentation U P))

structure AugmentationContractionData {T : Type u} [TopologicalSpace T]
    {κ : Type u} [Finite κ] (U : κ → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) [Injective P] where
  cover : iSup U = ⊤
  restrictionSection : ∀ {X Y : Opens T} (f : X ⟶ Y) [Mono f],
    P.obj (.op X) ⟶ P.obj (.op Y)
  restrictionSection_comp : ∀ {X Y : Opens T} (f : X ⟶ Y) [Mono f],
    restrictionSection f ≫ P.map f.op = 𝟙 _
  cofiberAcyclic : iSup U = ⊤ →
    (∀ {X Y : Opens T} (f : X ⟶ Y) [Mono f],
      restrictionSection f ≫ P.map f.op = 𝟙 _) →
    (augmentationCofiber U P).Acyclic
  cofiberStrictlyGE : (augmentationCofiber U P).IsStrictlyGE (-1)
  cofiberInjective : ∀ n : ℤ, Injective ((augmentationCofiber U P).X n)

noncomputable def augmentationContractionDataOfAcyclic
    {T : Type u} [TopologicalSpace T]
    {κ : Type u} [Finite κ] (U : κ → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) [Injective P]
    (hU : iSup U = ⊤)
    (hAcyclic : iSup U = ⊤ →
      (∀ {X Y : Opens T} (f : X ⟶ Y) [Mono f],
        presheafRestrictionSectionOfInjective P f ≫ P.map f.op = 𝟙 _) →
      (augmentationCofiber U P).Acyclic)
    (hStrictlyGE : (augmentationCofiber U P).IsStrictlyGE (-1))
    (hInjective : ∀ n : ℤ, Injective ((augmentationCofiber U P).X n)) :
    AugmentationContractionData U P where
  cover := hU
  restrictionSection := fun f => presheafRestrictionSectionOfInjective P f
  restrictionSection_comp := fun f =>
    presheafRestrictionSectionOfInjective_comp P f
  cofiberAcyclic := hAcyclic
  cofiberStrictlyGE := hStrictlyGE
  cofiberInjective := hInjective

noncomputable def augmentationHomotopy {T : Type u} [TopologicalSpace T]
    {κ : Type u} [Finite κ] {U : κ → Opens T}
    {P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}} [Injective P]
    (d : AugmentationContractionData U P) :
    Homotopy (𝟙 (augmentationCofiber U P)) 0 := by
  let hAcyclic : (augmentationCofiber U P).Acyclic :=
    d.cofiberAcyclic d.cover d.restrictionSection_comp
  letI : (augmentationCofiber U P).IsStrictlyGE (-1) := d.cofiberStrictlyGE
  letI (n : ℤ) : Injective ((augmentationCofiber U P).X n) := d.cofiberInjective n
  letI : (augmentationCofiber U P).IsKInjective :=
    CochainComplex.isKInjective_of_injective _ (-1)
  exact CochainComplex.IsKInjective.homotopyZero (𝟙 _) hAcyclic

noncomputable def resolutionCechBicomplex {T : Type u} [TopologicalSpace T]
    {κ : Type u} (U : κ → Opens T)
    {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}}
    (R : InjectiveResolution F) :
    HomologicalComplex₂ AddCommGrpCat.{u} (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  HomologicalComplex₂.flip
    (((sheafCechFunctor U).mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex)

noncomputable def globalSectionsBicomplex {T : Type u} [TopologicalSpace T]
    {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}}
    (R : InjectiveResolution F) :
    HomologicalComplex₂ AddCommGrpCat.{u} (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  (CochainComplex.single₀ (CochainComplex AddCommGrpCat.{u} ℕ)).obj
    (sheafGlobalSectionsComplex R)

noncomputable def coefficientCechBicomplex {T : Type u} [TopologicalSpace T]
    {κ : Type u} (U : κ → Opens T)
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) :
    HomologicalComplex₂ AddCommGrpCat.{u} (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  ((CochainComplex.single₀ AddCommGrpCat.{u}).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj (complex U F.obj)

abbrev leftSingleBicomplex (K : CochainComplex AddCommGrpCat.{u} ℕ) :
    HomologicalComplex₂ AddCommGrpCat.{u} (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  (CochainComplex.single₀ (CochainComplex AddCommGrpCat.{u} ℕ)).obj K

noncomputable def leftTotalXHom (K : CochainComplex AddCommGrpCat.{u} ℕ) (n : ℕ) :
    ((leftSingleBicomplex K).total (ComplexShape.up ℕ)).X n ⟶ K.X n :=
  (leftSingleBicomplex K).totalDesc fun p q hpq => by
    by_cases hp : p = 0
    · subst p
      exact (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 K).hom.f q ≫
        (K.XIsoOfEq (by simpa using hpq)).hom
    · exact ((HomologicalComplex.eval _ _ q).map_isZero
        (HomologicalComplex.isZero_single_obj_X
          (ComplexShape.up ℕ) 0 K p hp)).to_ _

@[reassoc]
lemma ιTotal_leftTotalXHom (K : CochainComplex AddCommGrpCat.{u} ℕ) (n : ℕ) :
    (leftSingleBicomplex K).ιTotal (ComplexShape.up ℕ) 0 n n (by simp) ≫
        leftTotalXHom K n =
      (HomologicalComplex.singleObjXSelf
        (ComplexShape.up ℕ) 0 K).hom.f n := by
  rw [leftTotalXHom, HomologicalComplex₂.ι_totalDesc]
  simp

noncomputable def leftTotalXIso (K : CochainComplex AddCommGrpCat.{u} ℕ) (n : ℕ) :
    ((leftSingleBicomplex K).total (ComplexShape.up ℕ)).X n ≅ K.X n where
  hom := leftTotalXHom K n
  inv := (HomologicalComplex.singleObjXSelf
      (ComplexShape.up ℕ) 0 K).inv.f n ≫
    (leftSingleBicomplex K).ιTotal (ComplexShape.up ℕ) 0 n n (by simp)
  hom_inv_id := by
    apply HomologicalComplex₂.total.hom_ext
    intro p q hpq
    by_cases hp : p = 0
    · subst p
      have hq : q = n := by simpa using hpq
      subst q
      simp only [Category.comp_id]
      rw [← Category.assoc, ιTotal_leftTotalXHom]
      simp
    · exact ((HomologicalComplex.eval _ _ q).map_isZero
        (HomologicalComplex.isZero_single_obj_X
          (ComplexShape.up ℕ) 0 K p hp)).eq_of_src _ _
  inv_hom_id := by
    rw [Category.assoc, ιTotal_leftTotalXHom]
    simp

set_option backward.isDefEq.respectTransparency false in
lemma left_ιTotal_d (K : CochainComplex AddCommGrpCat.{u} ℕ)
    (p q n : ℕ) (hpq : p + q = n) :
    (leftSingleBicomplex K).ιTotal (ComplexShape.up ℕ) p q n hpq ≫
        ((leftSingleBicomplex K).total (ComplexShape.up ℕ)).d n (n + 1) =
      (leftSingleBicomplex K).d₁ (ComplexShape.up ℕ) p q (n + 1) +
        (leftSingleBicomplex K).d₂ (ComplexShape.up ℕ) p q (n + 1) := by
  rw [HomologicalComplex₂.total_d, Preadditive.comp_add,
    HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
noncomputable def leftTotalIso (K : CochainComplex AddCommGrpCat.{u} ℕ) :
    (leftSingleBicomplex K).total (ComplexShape.up ℕ) ≅ K :=
  HomologicalComplex.Hom.isoOfComponents (leftTotalXIso K) (by
    intro n m hnm
    obtain rfl := (ComplexShape.up ℕ).next_eq' hnm
    rw [CochainComplex.next]
    apply HomologicalComplex₂.total.hom_ext
    intro p q hpq
    by_cases hp : p = 0
    · subst p
      have hq : q = n := by simpa using hpq
      subst q
      change (leftSingleBicomplex K).ιTotal (ComplexShape.up ℕ)
          0 n n hpq ≫ leftTotalXHom K n ≫ K.d n (n + 1) =
        (leftSingleBicomplex K).ιTotal (ComplexShape.up ℕ)
          0 n n hpq ≫
            ((leftSingleBicomplex K).total (ComplexShape.up ℕ)).d n (n + 1) ≫
              leftTotalXHom K (n + 1)
      rw [← Category.assoc, ιTotal_leftTotalXHom]
      rw [← Category.assoc, left_ιTotal_d]
      rw [Preadditive.add_comp]
      rw [HomologicalComplex₂.d₁_eq (leftSingleBicomplex K)
        (ComplexShape.up ℕ) (show (ComplexShape.up ℕ).Rel 0 1 by simp)
        n (n + 1) (by change 1 + n = n + 1; omega)]
      rw [HomologicalComplex₂.d₂_eq (leftSingleBicomplex K)
        (ComplexShape.up ℕ) 0
        (show (ComplexShape.up ℕ).Rel n (n + 1) by simp)
        (n + 1) (by simp)]
      simp [leftSingleBicomplex, leftTotalXHom]
    · exact ((HomologicalComplex.eval _ _ q).map_isZero
        (HomologicalComplex.isZero_single_obj_X
          (ComplexShape.up ℕ) 0 K p hp)).eq_of_src _ _)

abbrev rightSingleBicomplex (K : CochainComplex AddCommGrpCat.{u} ℕ) :
    HomologicalComplex₂ AddCommGrpCat.{u} (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  ((CochainComplex.single₀ AddCommGrpCat.{u}).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj K

noncomputable def rightSingleXIso (K : CochainComplex AddCommGrpCat.{u} ℕ) (n : ℕ) :
    ((rightSingleBicomplex K).X n).X 0 ≅ K.X n :=
  eqToIso (by
    change ((CochainComplex.single₀ AddCommGrpCat).obj (K.X n)).X 0 = K.X n
    rfl)

lemma rightSingleXIso_naturality (K : CochainComplex AddCommGrpCat.{u} ℕ) (n : ℕ) :
    (rightSingleXIso K n).hom ≫ K.d n (n + 1) =
      ((rightSingleBicomplex K).d n (n + 1)).f 0 ≫
        (rightSingleXIso K (n + 1)).hom := by
  rfl

noncomputable def rightTotalXHom (K : CochainComplex AddCommGrpCat.{u} ℕ) (n : ℕ) :
    ((rightSingleBicomplex K).total (ComplexShape.up ℕ)).X n ⟶ K.X n :=
  (rightSingleBicomplex K).totalDesc fun p q hpq => by
    by_cases hq : q = 0
    · subst q
      exact (rightSingleXIso K p).hom ≫
        (K.XIsoOfEq (by simpa using hpq)).hom
    · exact (HomologicalComplex.isZero_single_obj_X
        (ComplexShape.up ℕ) 0 (K.X p) q hq).to_ _

@[reassoc]
lemma ιTotal_rightTotalXHom (K : CochainComplex AddCommGrpCat.{u} ℕ) (n : ℕ) :
    (rightSingleBicomplex K).ιTotal (ComplexShape.up ℕ) n 0 n (by simp) ≫
        rightTotalXHom K n =
      (rightSingleXIso K n).hom := by
  rw [rightTotalXHom, HomologicalComplex₂.ι_totalDesc]
  simp

set_option backward.isDefEq.respectTransparency false in
noncomputable def rightTotalXIso (K : CochainComplex AddCommGrpCat.{u} ℕ) (n : ℕ) :
    ((rightSingleBicomplex K).total (ComplexShape.up ℕ)).X n ≅ K.X n where
  hom := rightTotalXHom K n
  inv := (rightSingleXIso K n).inv ≫
    (rightSingleBicomplex K).ιTotal (ComplexShape.up ℕ) n 0 n (by simp)
  hom_inv_id := by
    apply HomologicalComplex₂.total.hom_ext
    intro p q hpq
    by_cases hq : q = 0
    · subst q
      have hp : p = n := by simpa using hpq
      subst p
      simp only [Category.comp_id]
      rw [← Category.assoc, ιTotal_rightTotalXHom]
      simp only [Iso.hom_inv_id_assoc]
    · exact (HomologicalComplex.isZero_single_obj_X
        (ComplexShape.up ℕ) 0 (K.X p) q hq).eq_of_src _ _
  inv_hom_id := by
    rw [Category.assoc, ιTotal_rightTotalXHom]
    simp

set_option backward.isDefEq.respectTransparency false in
lemma right_ιTotal_d (K : CochainComplex AddCommGrpCat.{u} ℕ)
    (p q n : ℕ) (hpq : p + q = n) :
    (rightSingleBicomplex K).ιTotal (ComplexShape.up ℕ) p q n hpq ≫
        ((rightSingleBicomplex K).total (ComplexShape.up ℕ)).d n (n + 1) =
      (rightSingleBicomplex K).d₁ (ComplexShape.up ℕ) p q (n + 1) +
        (rightSingleBicomplex K).d₂ (ComplexShape.up ℕ) p q (n + 1) := by
  rw [HomologicalComplex₂.total_d, Preadditive.comp_add,
    HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
noncomputable def rightTotalIso (K : CochainComplex AddCommGrpCat.{u} ℕ) :
    (rightSingleBicomplex K).total (ComplexShape.up ℕ) ≅ K :=
  HomologicalComplex.Hom.isoOfComponents (rightTotalXIso K) (by
    intro n m hnm
    obtain rfl := (ComplexShape.up ℕ).next_eq' hnm
    rw [CochainComplex.next]
    apply HomologicalComplex₂.total.hom_ext
    intro p q hpq
    by_cases hq : q = 0
    · subst q
      have hp : p = n := by simpa using hpq
      subst p
      change (rightSingleBicomplex K).ιTotal (ComplexShape.up ℕ)
          n 0 n hpq ≫ rightTotalXHom K n ≫ K.d n (n + 1) =
        (rightSingleBicomplex K).ιTotal (ComplexShape.up ℕ)
          n 0 n hpq ≫
            ((rightSingleBicomplex K).total (ComplexShape.up ℕ)).d n (n + 1) ≫
              rightTotalXHom K (n + 1)
      rw [← Category.assoc, ιTotal_rightTotalXHom]
      rw [← Category.assoc, right_ιTotal_d]
      rw [Preadditive.add_comp]
      rw [HomologicalComplex₂.d₁_eq (rightSingleBicomplex K)
        (ComplexShape.up ℕ) (show (ComplexShape.up ℕ).Rel n (n + 1) by simp)
        0 (n + 1) (by simp)]
      rw [HomologicalComplex₂.d₂_eq (rightSingleBicomplex K)
        (ComplexShape.up ℕ) n
        (show (ComplexShape.up ℕ).Rel 0 1 by simp)
        (n + 1) (by change n + 1 = n + 1; rfl)]
      have hd : ((rightSingleBicomplex K).X n).d 0 1 = 0 := by
        change ((CochainComplex.single₀ AddCommGrpCat).obj (K.X n)).d 0 1 = 0
        rfl
      rw [hd]
      simp only [zero_comp, smul_zero, add_zero]
      rw [Linear.units_smul_comp, Category.assoc, ιTotal_rightTotalXHom]
      simpa using rightSingleXIso_naturality K n
    · exact (HomologicalComplex.isZero_single_obj_X
        (ComplexShape.up ℕ) 0 (K.X p) q hq).eq_of_src _ _)

noncomputable def globalSectionsBicomplexTotalIso {T : Type u} [TopologicalSpace T]
    {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}}
    (R : InjectiveResolution F) :
    (globalSectionsBicomplex R).total (ComplexShape.up ℕ) ≅
      sheafGlobalSectionsComplex R :=
  leftTotalIso (sheafGlobalSectionsComplex R)

noncomputable def coefficientCechBicomplexTotalIso {T : Type u} [TopologicalSpace T]
    {κ : Type u} (U : κ → Opens T)
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) :
    (coefficientCechBicomplex U F).total (ComplexShape.up ℕ) ≅ complex U F.obj :=
  rightTotalIso (complex U F.obj)

noncomputable def resolutionCechTotal {T : Type u} [TopologicalSpace T]
    {κ : Type u} (U : κ → Opens T)
    {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}}
    (R : InjectiveResolution F) : CochainComplex AddCommGrpCat.{u} ℕ :=
  (resolutionCechBicomplex U R).total (ComplexShape.up ℕ)

structure ComparisonSkeletonData {T : Type u} [TopologicalSpace T]
    {κ : Type u} (U : κ → Opens T)
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) (n : ℕ) where
  resolution : InjectiveResolution F
  globalSectionsToResolutionCech :
    globalSectionsBicomplex resolution ⟶ resolutionCechBicomplex U resolution
  coefficientCechToResolutionCech :
    coefficientCechBicomplex U F ⟶ resolutionCechBicomplex U resolution
  row_homology_isIso : IsIso (HomologicalComplex.homologyMap
    ((globalSectionsBicomplexTotalIso resolution).inv ≫
      HomologicalComplex₂.total.map globalSectionsToResolutionCech
        (ComplexShape.up ℕ)) n)
  column_homology_isIso : IsIso (HomologicalComplex.homologyMap
    ((coefficientCechBicomplexTotalIso U F).inv ≫
      HomologicalComplex₂.total.map coefficientCechToResolutionCech
        (ComplexShape.up ℕ)) n)

noncomputable def comparisonSkeletonGlobalSectionsToTotal
    {T : Type u} [TopologicalSpace T]
    {κ : Type u} {U : κ → Opens T}
    {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}} {n : ℕ}
    (d : ComparisonSkeletonData U F n) :
    sheafGlobalSectionsComplex d.resolution ⟶ resolutionCechTotal U d.resolution :=
  (globalSectionsBicomplexTotalIso d.resolution).inv ≫
    HomologicalComplex₂.total.map d.globalSectionsToResolutionCech
      (ComplexShape.up ℕ)

noncomputable def comparisonSkeletonCechToTotal
    {T : Type u} [TopologicalSpace T]
    {κ : Type u} {U : κ → Opens T}
    {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}} {n : ℕ}
    (d : ComparisonSkeletonData U F n) :
    complex U F.obj ⟶ resolutionCechTotal U d.resolution :=
  (coefficientCechBicomplexTotalIso U F).inv ≫
    HomologicalComplex₂.total.map d.coefficientCechToResolutionCech
      (ComplexShape.up ℕ)

noncomputable def comparisonSkeletonColumnEquiv {T : Type u} [TopologicalSpace T]
    {κ : Type u} {U : κ → Opens T}
    {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}} {n : ℕ}
    (d : ComparisonSkeletonData U F n) :
    ((complex U F.obj).homology n : AddCommGrpCat.{u}) ≃+
      (resolutionCechTotal U d.resolution).homology n := by
  letI : IsIso (HomologicalComplex.homologyMap
      (comparisonSkeletonCechToTotal d) n) :=
    d.column_homology_isIso
  exact (asIso (HomologicalComplex.homologyMap
    (comparisonSkeletonCechToTotal d) n)).addCommGroupIsoToAddEquiv

noncomputable def comparisonSkeletonRowEquiv {T : Type u} [TopologicalSpace T]
    {κ : Type u} {U : κ → Opens T}
    {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}} {n : ℕ}
    (d : ComparisonSkeletonData U F n) :
    ((resolutionCechTotal U d.resolution).homology n : AddCommGrpCat.{u}) ≃+
      (sheafGlobalSectionsComplex d.resolution).homology n := by
  letI : IsIso (HomologicalComplex.homologyMap
      (comparisonSkeletonGlobalSectionsToTotal d) n) :=
    d.row_homology_isIso
  exact (asIso
    (HomologicalComplex.homologyMap
      (comparisonSkeletonGlobalSectionsToTotal d) n)).symm.addCommGroupIsoToAddEquiv

noncomputable def comparisonSkeletonExtensionEquiv {T : Type u} [TopologicalSpace T]
    {κ : Type u} {U : κ → Opens T}
    {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}} {n : ℕ}
    (d : ComparisonSkeletonData U F n) :
    ((sheafGlobalSectionsComplex d.resolution).homology n : AddCommGrpCat.{u}) ≃+
      ((extendUpNat).obj
        (sheafGlobalSectionsComplex d.resolution)).homology (n : ℤ) :=
  (extendUpNatHomologyIso
    (sheafGlobalSectionsComplex d.resolution) n).symm.addCommGroupIsoToAddEquiv

noncomputable def comparisonSkeletonHomComplexEquiv {T : Type u} [TopologicalSpace T]
    {κ : Type u} {U : κ → Opens T}
    {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}} {n : ℕ}
    (d : ComparisonSkeletonData U F n) :
    (((extendUpNat).obj
      (sheafGlobalSectionsComplex d.resolution)).homology (n : ℤ) : AddCommGrpCat.{u}) ≃+
      (sheafHomComplex d.resolution).homology (n : ℤ) :=
  ((HomologicalComplex.homologyFunctor AddCommGrpCat.{u}
    (ComplexShape.up ℤ) (n : ℤ)).mapIso
      (globalSectionsComplexIsoHomComplex
        d.resolution)).addCommGroupIsoToAddEquiv

noncomputable def comparisonSkeletonExtEquiv {T : Type u} [TopologicalSpace T]
    {κ : Type u} {U : κ → Opens T}
    {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}} {n : ℕ}
    (d : ComparisonSkeletonData U F n) :
    ((sheafHomComplex d.resolution).homology (n : ℤ) : AddCommGrpCat.{u}) ≃+ F.H n :=
  (CochainComplex.HomComplex.homologyAddEquiv
    ((CochainComplex.singleFunctor
      (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) 0).obj
        (sheafCohomologyUnit (T := T)))
    d.resolution.cochainComplex (n : ℤ)).trans
      d.resolution.extAddEquivCohomologyClass.symm

noncomputable def comparisonSkeletonAddEquiv {T : Type u} [TopologicalSpace T]
    {κ : Type u} {U : κ → Opens T}
    {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}} {n : ℕ}
    (d : ComparisonSkeletonData U F n) :
    ((complex U F.obj).homology n : AddCommGrpCat.{u}) ≃+ F.H n :=
  (comparisonSkeletonColumnEquiv d).trans
    ((comparisonSkeletonRowEquiv d).trans
      ((comparisonSkeletonExtensionEquiv d).trans
        ((comparisonSkeletonHomComplexEquiv d).trans
          (comparisonSkeletonExtEquiv d))))

noncomputable def complexMap {T : Type u} [TopologicalSpace T]
    {κ : Type u} (U : κ → Opens T)
    {F G : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}} (g : F ⟶ G) :
    complex U F.obj ⟶ complex U G.obj :=
  (CategoryTheory.cechComplexFunctor U).map g.hom

structure ComparisonSkeletonNaturalityData {T : Type u} [TopologicalSpace T]
    {κ : Type u} {U : κ → Opens T}
    {F G : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}} (g : F ⟶ G)
    {n : ℕ} (dF : ComparisonSkeletonData U F n)
    (dG : ComparisonSkeletonData U G n) where
  globalSectionsMap : sheafGlobalSectionsComplex dF.resolution ⟶
    sheafGlobalSectionsComplex dG.resolution
  resolutionCechMap : resolutionCechBicomplex U dF.resolution ⟶
    resolutionCechBicomplex U dG.resolution
  homComplexMap : sheafHomComplex dF.resolution ⟶ sheafHomComplex dG.resolution
  column_naturality : ∀ x, comparisonSkeletonColumnEquiv dG
      (HomologicalComplex.homologyMap (complexMap U g) n x) =
    HomologicalComplex.homologyMap
      (HomologicalComplex₂.total.map resolutionCechMap (ComplexShape.up ℕ)) n
        (comparisonSkeletonColumnEquiv dF x)
  row_naturality : ∀ x, comparisonSkeletonRowEquiv dG
      (HomologicalComplex.homologyMap
        (HomologicalComplex₂.total.map resolutionCechMap (ComplexShape.up ℕ)) n x) =
    HomologicalComplex.homologyMap globalSectionsMap n (comparisonSkeletonRowEquiv dF x)
  extension_naturality : ∀ x, comparisonSkeletonExtensionEquiv dG
      (HomologicalComplex.homologyMap globalSectionsMap n x) =
    HomologicalComplex.homologyMap
      ((extendUpNat).map globalSectionsMap) (n : ℤ)
        (comparisonSkeletonExtensionEquiv dF x)
  homComplex_naturality : ∀ x, comparisonSkeletonHomComplexEquiv dG
      (HomologicalComplex.homologyMap
        ((extendUpNat).map globalSectionsMap) (n : ℤ) x) =
    HomologicalComplex.homologyMap homComplexMap (n : ℤ)
      (comparisonSkeletonHomComplexEquiv dF x)
  ext_naturality : ∀ x, comparisonSkeletonExtEquiv dG
      (HomologicalComplex.homologyMap homComplexMap (n : ℤ) x) =
    Sheaf.H.map g n (comparisonSkeletonExtEquiv dF x)

theorem comparisonSkeletonAddEquiv_naturality {T : Type u} [TopologicalSpace T]
    {κ : Type u} {U : κ → Opens T}
    {F G : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}} (g : F ⟶ G)
    {n : ℕ} (dF : ComparisonSkeletonData U F n)
    (dG : ComparisonSkeletonData U G n)
    (h : ComparisonSkeletonNaturalityData g dF dG)
    (x : (complex U F.obj).homology n) :
    comparisonSkeletonAddEquiv dG
        (HomologicalComplex.homologyMap (complexMap U g) n x) =
      Sheaf.H.map g n (comparisonSkeletonAddEquiv dF x) := by
  change comparisonSkeletonExtEquiv dG
      (comparisonSkeletonHomComplexEquiv dG
        (comparisonSkeletonExtensionEquiv dG
          (comparisonSkeletonRowEquiv dG
            (comparisonSkeletonColumnEquiv dG
              (HomologicalComplex.homologyMap (complexMap U g) n x))))) =
    Sheaf.H.map g n
      (comparisonSkeletonExtEquiv dF
        (comparisonSkeletonHomComplexEquiv dF
          (comparisonSkeletonExtensionEquiv dF
            (comparisonSkeletonRowEquiv dF
              (comparisonSkeletonColumnEquiv dF x)))))
  rw [h.column_naturality, h.row_naturality, h.extension_naturality,
    h.homComplex_naturality, h.ext_naturality]

end

end Submission.Cech

namespace Submission.Cech

section FocusedExamples

universe w₁ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Category.{v₁} B] [HasFiniteProducts B]
variable {E : Type u₂} [Category.{v₂} E] [HasProducts.{w₁} E] [Preadditive E]
variable {κ : Type w₁}

noncomputable example (U : κ → B) (F : Bᵒᵖ ⥤ E) :
    complex U F = (CategoryTheory.cechComplexFunctor U).obj F := rfl

variable [HasZeroObject E]

noncomputable example {T : Type u₁} [TopologicalSpace T]
    (U : κ → Opens T) (F : (Opens T)ᵒᵖ ⥤ E) :
    (CochainComplex.single₀ E).obj (F.obj (.op ⊤)) ⟶ complex U F :=
  augmentation U F

noncomputable example (K : GrothendieckTopology B) :
    (sheafToPresheaf K AddCommGrpCat.{max u₁ v₁}).PreservesInjectiveObjects :=
  inferInstance

noncomputable example (X : Bᵒᵖ) :
    ((evaluation Bᵒᵖ AddCommGrpCat.{max u₁ v₁}).obj X).PreservesInjectiveObjects :=
  inferInstance

noncomputable example (P : Bᵒᵖ ⥤ AddCommGrpCat.{max u₁ v₁}) [Injective P]
    {X Y : B} (f : X ⟶ Y) [Mono f] :
    presheafRestrictionSectionOfInjective P f ≫ P.map f.op = 𝟙 _ :=
  presheafRestrictionSectionOfInjective_comp P f

noncomputable example (U : κ → B)
    (P : Bᵒᵖ ⥤ AddCommGrpCat.{max u₁ v₁ w₁}) [Injective P] (n : ℕ) :
    Injective ((complex U P).X n) :=
  injective_complex_X U P n

noncomputable example (P : Bᵒᵖ ⥤ AddCommGrpCat.{max u₁ v₁ w₁}) [Injective P]
    (T : B) : Injective (P.obj (.op T)) :=
  injective_augmentation_X P T

noncomputable example {T : Type u₁} [TopologicalSpace T]
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u₁}) [Injective F]
    {U V : (Opens T)ᵒᵖ} (i : U ⟶ V) : Epi (F.obj.map i) :=
  restriction_epi_of_injective F i

noncomputable example {T : Type u₁} [TopologicalSpace T]
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u₁}) [Injective F]
    {U V : (Opens T)ᵒᵖ} (i : U ⟶ V) :
    restrictionSectionOfInjective F i ≫ F.obj.map i = 𝟙 _ :=
  restrictionSectionOfInjective_comp F i

noncomputable example {T : Type u₁} [TopologicalSpace T]
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u₁}) [Injective F] :
    TopCat.Presheaf.IsFlasque (X := TopCat.of T) F.obj := inferInstance

variable {D : Type u₁} [Category.{v₁} D] [Abelian D] [HasZeroObject D]

noncomputable example : ComplexShape.TensorSigns (ComplexShape.up ℕ) := inferInstance

noncomputable example : TotalComplexShapeSymmetry (ComplexShape.up ℕ) (ComplexShape.up ℕ)
    (ComplexShape.up ℕ) := inferInstance

noncomputable example {K L : CochainComplex D ℕ} (f : K ⟶ L) :
    (extendUpNat).map f =
      HomologicalComplex.extendMap f ComplexShape.embeddingUpNat := rfl

noncomputable example (K : CochainComplex D ℕ) (n : ℕ) [K.HasHomology n]
    [((extendUpNat).obj K).HasHomology (n : ℤ)] :
    ((extendUpNat).obj K).homology (n : ℤ) ≅ K.homology n :=
  extendUpNatHomologyIso K n

noncomputable example {K L : CochainComplex D ℕ} (f : K ⟶ L)
    (n : ℕ) [K.HasHomology n] [L.HasHomology n]
    [((extendUpNat).obj K).HasHomology (n : ℤ)]
    [((extendUpNat).obj L).HasHomology (n : ℤ)] :
    HomologicalComplex.homologyMap ((extendUpNat).map f) (n : ℤ) ≫
        (extendUpNatHomologyIso L n).hom =
      (extendUpNatHomologyIso K n).hom ≫ HomologicalComplex.homologyMap f n :=
  extendUpNatHomologyIso_naturality f n

noncomputable example {T : Type u₁} [TopologicalSpace T]
    {κ₁ : Type u₁} [Finite κ₁] {U : κ₁ → Opens T}
    {P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u₁}} [Injective P]
    (d : AugmentationContractionData U P) :
    Homotopy (𝟙 (augmentationCofiber U P)) 0 :=
  augmentationHomotopy d

noncomputable example {T : Type u₁} [TopologicalSpace T]
    {κ₁ : Type u₁} (U : κ₁ → Opens T)
    {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u₁}}
    (R : InjectiveResolution F) :
    HomologicalComplex₂ AddCommGrpCat.{u₁} (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  resolutionCechBicomplex U R

noncomputable example {T : Type u₁} [TopologicalSpace T]
    {κ₁ : Type u₁} (U : κ₁ → Opens T)
    {F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u₁}}
    (R : InjectiveResolution F) : CochainComplex AddCommGrpCat.{u₁} ℕ :=
  resolutionCechTotal U R

end FocusedExamples

end Submission.Cech

open CategoryTheory CategoryTheory.Limits
open Opposite Simplicial
open TopologicalSpace

namespace Submission.Cech

universe u w

noncomputable section

noncomputable def cechFaceHom {T : Type u} [TopologicalSpace T]
    {m p : ℕ} (U : Fin m → Opens T)
    (x : Fin (p + 2) → Fin m) (i : Fin (p + 2)) :
    cechIntersection U x ⟶ cechIntersection U
      (x ∘ (SimplexCategory.δ i).toOrderHom) :=
  homOfLE (le_iInf fun a => iInf_le _ ((SimplexCategory.δ i).toOrderHom a))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma cechXDegreeIso_hom_π
    {T : Type u} [TopologicalSpace T]
    {m : ℕ} (U : Fin m → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (p : ℕ) (x : Fin (p + 1) → Fin m) :
    (cechXDegreeIso U P p).hom ≫
      Pi.π (fun x : Fin (p + 1) → Fin m =>
        P.obj (op (cechIntersection U x))) x =
      Pi.π (fun x : Fin (p + 1) → Fin m =>
        P.obj (op (∏ᶜ (U ∘ x)))) x ≫
        P.map (cechIntersectionIso U x).inv.op := by
  change
    Pi.lift (fun y : Fin (p + 1) → Fin m =>
      Pi.π (fun x : Fin (p + 1) → Fin m =>
        P.obj (op (∏ᶜ (U ∘ x)))) y ≫
        P.map (cechIntersectionIso U y).inv.op) ≫ _ = _
  rw [Pi.lift_comp_π]



noncomputable def cechCochainEquiv
    {T : Type u} [TopologicalSpace T] {m : ℕ}
    (U : Fin m → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) (p : ℕ) :
    (complex U P).X p ≃
      ((x : Fin (p + 1) → Fin m) → P.obj (op (cechIntersection U x))) :=
  (cechXDegreeIso U P p).addCommGroupIsoToAddEquiv.toEquiv.trans
    (Limits.Concrete.productEquiv fun x : Fin (p + 1) → Fin m =>
      P.obj (op (cechIntersection U x)))

lemma cechCochainEquiv_apply
    {T : Type u} [TopologicalSpace T] {m : ℕ}
    (U : Fin m → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) (p : ℕ)
    (b : (complex U P).X p) (x : Fin (p + 1) → Fin m) :
    cechCochainEquiv U P p b x =
      Pi.π (fun y : Fin (p + 1) → Fin m =>
        P.obj (op (cechIntersection U y))) x
        ((cechXDegreeIso U P p).hom b) := by
  simp [cechCochainEquiv, Limits.Concrete.productEquiv_apply_apply]

@[simp]
lemma cechCochainEquiv_zero
    {T : Type u} [TopologicalSpace T] {m : ℕ}
    (U : Fin m → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) (p : ℕ) :
    cechCochainEquiv U P p 0 = 0 := by
  ext x
  rw [cechCochainEquiv_apply]
  simp

@[simp]
lemma cechCochainEquiv_sub
    {T : Type u} [TopologicalSpace T] {m : ℕ}
    (U : Fin m → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) (p : ℕ)
    (a b : (complex U P).X p) :
    cechCochainEquiv U P p (a - b) =
      cechCochainEquiv U P p a - cechCochainEquiv U P p b := by
  funext x
  change cechCochainEquiv U P p (a - b) x =
    cechCochainEquiv U P p a x - cechCochainEquiv U P p b x
  rw [cechCochainEquiv_apply, cechCochainEquiv_apply,
    cechCochainEquiv_apply]
  simp


lemma cechCochainEquiv_congr
    {T : Type u} [TopologicalSpace T] {m p : ℕ}
    (U : Fin m → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (z : (complex U P).X p)
    {x y : Fin (p + 1) → Fin m} (h : x = y) :
    P.map (eqToHom (congrArg (cechIntersection U) h).symm).op
        (cechCochainEquiv U P p z x) =
      cechCochainEquiv U P p z y := by
  subst y
  change P.map (𝟙 _) _ = _
  simp

lemma addCommGrp_sum_apply {β : Type*} [Fintype β]
    {X Y : AddCommGrpCat.{u}} (f : β → (X ⟶ Y)) (x : X) :
    (∑ i, f i) x = ∑ i, f i x := by
  classical
  have hs (s : Finset β) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          AddCommGrpCat.hom_add_apply]
        rw [ih]
  simpa using hs Finset.univ

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
lemma complex_d_comp_cech_π
    {T : Type u} [TopologicalSpace T]
    {m : ℕ} (U : Fin m → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (p : ℕ) (x : Fin (p + 2) → Fin m) :
    (complex U P).d p (p + 1) ≫
      (cechXDegreeIso U P (p + 1)).hom ≫
      Pi.π (fun x : Fin (p + 2) → Fin m =>
        P.obj (op (cechIntersection U x))) x =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
        ((cechXDegreeIso U P p).hom ≫
          Pi.π (fun y : Fin (p + 1) → Fin m =>
            P.obj (op (cechIntersection U y)))
            (x ∘ (SimplexCategory.δ i).toOrderHom) ≫
          P.map (cechFaceHom U x i).op) := by
  slice_lhs 2 3 => rw [cechXDegreeIso_hom_π]
  slice_lhs 1 2 =>
    change (complex U P).d p (p + 1) ≫
      Pi.π
        (fun y :
            (((FormalCoproduct.mk (Fin m) U).cech).obj
              (op ⦋p + 1⦌)).I =>
          P.obj
            (op
              ((((FormalCoproduct.mk (Fin m) U).cech).obj
                (op ⦋p + 1⦌)).obj y)))
        x
    rw [complex_d_comp_π]
  rw [Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Preadditive.zsmul_comp]
  congr 1
  slice_rhs 1 2 => rw [cechXDegreeIso_hom_π]
  slice_lhs 2 3 => rw [← P.map_comp]
  slice_rhs 2 3 => rw [← P.map_comp]
  congr 1

lemma complex_d_apply
    {T : Type u} [TopologicalSpace T]
    {m : ℕ} (U : Fin m → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (p : ℕ) (b : (complex U P).X p)
    (x : Fin (p + 2) → Fin m) :
    Pi.π (fun x : Fin (p + 2) → Fin m =>
      P.obj (op (cechIntersection U x))) x
      ((cechXDegreeIso U P (p + 1)).hom ((complex U P).d p (p + 1) b)) =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
        P.map (cechFaceHom U x i).op
          (Pi.π (fun y : Fin (p + 1) → Fin m =>
            P.obj (op (cechIntersection U y)))
            (x ∘ (SimplexCategory.δ i).toOrderHom)
            ((cechXDegreeIso U P p).hom b)) := by
  have h := complex_d_comp_cech_π U P p x
  calc
    _ = (∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
        ((cechXDegreeIso U P p).hom ≫
          Pi.π (fun y : Fin (p + 1) → Fin m =>
            P.obj (op (cechIntersection U y)))
            (x ∘ (SimplexCategory.δ i).toOrderHom) ≫
          P.map (cechFaceHom U x i).op)) b :=
      ConcreteCategory.congr_hom h b
    _ = _ := by
      rw [addCommGrp_sum_apply]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [AddCommGrpCat.hom_zsmul]
      rfl



noncomputable def finDropLast {m n : ℕ} (x : Fin n → Fin (m + 1))
    (h : ∀ a, x a ≠ Fin.last m) : Fin n → Fin m :=
  fun a => (x a).castPred (h a)

lemma finCastSucc_dropLast {m n : ℕ} (x : Fin n → Fin (m + 1))
    (h : ∀ a, x a ≠ Fin.last m) :
    Fin.castSucc ∘ finDropLast x h = x := by
  funext a
  simp [finDropLast]


lemma finDropLast_castSucc {m n : ℕ} (x : Fin n → Fin m)
    (h : ∀ a, (Fin.castSucc ∘ x) a ≠ Fin.last m) :
    finDropLast (Fin.castSucc ∘ x) h = x := by
  funext a
  simp [finDropLast]



noncomputable def cechIntersectionHomOfLE
    {T : Type u} [TopologicalSpace T] {m p : ℕ}
    {V W : Fin m → Opens T} (h : ∀ i, W i ≤ V i)
    (x : Fin (p + 1) → Fin m) :
    cechIntersection W x ⟶ cechIntersection V x :=
  homOfLE (le_iInf fun a => le_trans (iInf_le _ a) (h (x a)))

noncomputable def finCoverRestrict
    {T : Type u} [TopologicalSpace T] {m : ℕ}
    (V W : Fin m → Opens T) (h : ∀ i, W i ≤ V i)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) (p : ℕ)
    (z : (complex V P).X p) : (complex W P).X p :=
  (cechCochainEquiv W P p).symm fun x =>
    P.map (cechIntersectionHomOfLE h x).op (cechCochainEquiv V P p z x)

@[simp]
lemma finCoverRestrict_components
    {T : Type u} [TopologicalSpace T] {m : ℕ}
    (V W : Fin m → Opens T) (h : ∀ i, W i ≤ V i)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) (p : ℕ)
    (z : (complex V P).X p) (x : Fin (p + 1) → Fin m) :
    cechCochainEquiv W P p (finCoverRestrict V W h P p z) x =
      P.map (cechIntersectionHomOfLE h x).op
        (cechCochainEquiv V P p z x) := by
  rw [finCoverRestrict, Equiv.apply_symm_apply]




noncomputable def flasqueLift
    {T : Type u} [TopologicalSpace T]
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})
    [TopCat.Presheaf.IsFlasque (X := TopCat.of T) F.obj]
    {X Y : Opens T} (f : X ⟶ Y) (s : F.obj.obj (op X)) :
    F.obj.obj (op Y) := by
  letI : Epi (F.obj.map f.op) :=
    TopCat.Presheaf.IsFlasque.epi (X := TopCat.of T) (F := F.obj) f.op
  exact Classical.choose
    ((AddCommGrpCat.epi_iff_surjective (F.obj.map f.op)).mp inferInstance s)

@[simp]
lemma flasqueLift_restrict
    {T : Type u} [TopologicalSpace T]
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})
    [TopCat.Presheaf.IsFlasque (X := TopCat.of T) F.obj]
    {X Y : Opens T} (f : X ⟶ Y) (s : F.obj.obj (op X)) :
    F.obj.map f.op (flasqueLift F f s) = s := by
  letI : Epi (F.obj.map f.op) :=
    TopCat.Presheaf.IsFlasque.epi (X := TopCat.of T) (F := F.obj) f.op
  exact Classical.choose_spec
    ((AddCommGrpCat.epi_iff_surjective (F.obj.map f.op)).mp inferInstance s)

noncomputable def finCoverLift
    {T : Type u} [TopologicalSpace T] {m : ℕ}
    (V W : Fin m → Opens T) (h : ∀ i, W i ≤ V i)
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})
    [TopCat.Presheaf.IsFlasque (X := TopCat.of T) F.obj]
    (p : ℕ) (a : (complex W F.obj).X p) : (complex V F.obj).X p :=
  (cechCochainEquiv V F.obj p).symm fun x =>
    flasqueLift F (cechIntersectionHomOfLE h x)
      (cechCochainEquiv W F.obj p a x)

@[simp]
lemma finCoverLift_restrict_components
    {T : Type u} [TopologicalSpace T] {m : ℕ}
    (V W : Fin m → Opens T) (h : ∀ i, W i ≤ V i)
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})
    [TopCat.Presheaf.IsFlasque (X := TopCat.of T) F.obj]
    (p : ℕ) (a : (complex W F.obj).X p)
    (x : Fin (p + 1) → Fin m) :
    F.obj.map (cechIntersectionHomOfLE h x).op
        (cechCochainEquiv V F.obj p (finCoverLift V W h F p a) x) =
      cechCochainEquiv W F.obj p a x := by
  rw [finCoverLift, Equiv.apply_symm_apply]
  exact flasqueLift_restrict F (cechIntersectionHomOfLE h x)
    (cechCochainEquiv W F.obj p a x)

lemma interCover_le_old
    {T : Type u} [TopologicalSpace T] {m : ℕ}
    (U : Fin (m + 1) → Opens T) (i : Fin m) :
    U i.castSucc ⊓ U (Fin.last m) ≤ U i.castSucc := inf_le_left

noncomputable def finRestrictOld
    {T : Type u} [TopologicalSpace T] {m : ℕ}
    (U : Fin (m + 1) → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) (p : ℕ)
    (z : (complex U P).X p) :
    (complex (fun i : Fin m => U i.castSucc) P).X p :=
  (cechCochainEquiv (fun i : Fin m => U i.castSucc) P p).symm
    (fun x => cechCochainEquiv U P p z (Fin.castSucc ∘ x))

@[simp]
lemma finRestrictOld_components
    {T : Type u} [TopologicalSpace T] {m : ℕ}
    (U : Fin (m + 1) → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) (p : ℕ)
    (z : (complex U P).X p) (x : Fin (p + 1) → Fin m) :
    cechCochainEquiv (fun i : Fin m => U i.castSucc) P p
        (finRestrictOld U P p z) x =
      cechCochainEquiv U P p z (Fin.castSucc ∘ x) := by
  unfold finRestrictOld
  exact congrFun
    ((cechCochainEquiv (fun i : Fin m => U i.castSucc) P p).apply_symm_apply
      (fun y => cechCochainEquiv U P p z (Fin.castSucc ∘ y))) x

noncomputable def finExtendByZeroComponents
    {T : Type u} [TopologicalSpace T] {m p : ℕ}
    (U : Fin (m + 1) → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (c : (x : Fin (p + 1) → Fin m) →
      P.obj (op (cechIntersection (fun i : Fin m => U i.castSucc) x))) :
    (x : Fin (p + 1) → Fin (m + 1)) →
      P.obj (op (cechIntersection U x)) :=
  fun x => dite (∀ a, x a ≠ Fin.last m)
    (fun h => by
      let y := finDropLast x h
      have hy : Fin.castSucc ∘ y = x := finCastSucc_dropLast x h
      have hopen :
          cechIntersection (fun i : Fin m => U i.castSucc) y =
            cechIntersection U x := by
        rw [← hy]
        rfl
      exact P.map (eqToHom hopen.symm).op (c y))
    (fun _ => 0)

set_option maxHeartbeats 800000 in
@[simp]
lemma finExtendByZeroComponents_castSucc
    {T : Type u} [TopologicalSpace T] {m p : ℕ}
    (U : Fin (m + 1) → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (c : (x : Fin (p + 1) → Fin m) →
      P.obj (op (cechIntersection (fun i : Fin m => U i.castSucc) x)))
    (x : Fin (p + 1) → Fin m) :
    finExtendByZeroComponents U P c (Fin.castSucc ∘ x) = c x := by
  have h : ∀ a, (Fin.castSucc ∘ x) a ≠ Fin.last m := by
    intro a ha
    exact Fin.ne_last_of_lt (Fin.castSucc_lt_last (x a)) ha
  rw [finExtendByZeroComponents, dif_pos h]
  dsimp only
  cases finDropLast_castSucc x h
  change P.map (𝟙 _) (c x) = c x
  simp



noncomputable def finExtendByZero
    {T : Type u} [TopologicalSpace T] {m : ℕ}
    (U : Fin (m + 1) → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) (p : ℕ)
    (b : (complex (fun i : Fin m => U i.castSucc) P).X p) :
    (complex U P).X p :=
  (cechCochainEquiv U P p).symm
    (finExtendByZeroComponents U P
      (cechCochainEquiv (fun i : Fin m => U i.castSucc) P p b))

@[simp]
lemma finExtendByZero_components_castSucc
    {T : Type u} [TopologicalSpace T] {m : ℕ}
    (U : Fin (m + 1) → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) (p : ℕ)
    (b : (complex (fun i : Fin m => U i.castSucc) P).X p)
    (x : Fin (p + 1) → Fin m) :
    cechCochainEquiv U P p (finExtendByZero U P p b) (Fin.castSucc ∘ x) =
      cechCochainEquiv (fun i : Fin m => U i.castSucc) P p b x := by
  rw [finExtendByZero, Equiv.apply_symm_apply]
  exact finExtendByZeroComponents_castSucc U P _ x

lemma complex_d_components
    {T : Type u} [TopologicalSpace T]
    {m : ℕ} (U : Fin m → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (p : ℕ) (b : (complex U P).X p)
    (x : Fin (p + 2) → Fin m) :
    cechCochainEquiv U P (p + 1) ((complex U P).d p (p + 1) b) x =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
        P.map (cechFaceHom U x i).op
          (cechCochainEquiv U P p b
            (x ∘ (SimplexCategory.δ i).toOrderHom)) := by
  simpa only [cechCochainEquiv_apply] using complex_d_apply U P p b x


set_option maxHeartbeats 800000 in
lemma finCoverRestrict_d_components
    {T : Type u} [TopologicalSpace T] {m : ℕ}
    (V W : Fin m → Opens T) (h : ∀ i, W i ≤ V i)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) (p : ℕ)
    (z : (complex V P).X p) (x : Fin (p + 2) → Fin m) :
    cechCochainEquiv W P (p + 1)
        ((complex W P).d p (p + 1) (finCoverRestrict V W h P p z)) x =
      P.map (cechIntersectionHomOfLE h x).op
        (cechCochainEquiv V P (p + 1)
          ((complex V P).d p (p + 1) z) x) := by
  rw [complex_d_components, complex_d_components, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_zsmul]
  congr 1
  rw [finCoverRestrict_components]
  rw [← CategoryTheory.comp_apply, ← P.map_comp]
  rw [← CategoryTheory.comp_apply, ← P.map_comp]
  congr 1


set_option maxHeartbeats 800000 in
lemma finExtendByZero_d_components_castSucc
    {T : Type u} [TopologicalSpace T] {m : ℕ}
    (U : Fin (m + 1) → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) (p : ℕ)
    (b : (complex (fun i : Fin m => U i.castSucc) P).X p)
    (x : Fin (p + 2) → Fin m) :
    cechCochainEquiv U P (p + 1)
        ((complex U P).d p (p + 1) (finExtendByZero U P p b))
        (Fin.castSucc ∘ x) =
      cechCochainEquiv (fun i : Fin m => U i.castSucc) P (p + 1)
        ((complex (fun i : Fin m => U i.castSucc) P).d p (p + 1) b) x := by
  rw [complex_d_components, complex_d_components]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  change
    P.map _
      (cechCochainEquiv U P p (finExtendByZero U P p b)
        (Fin.castSucc ∘ (x ∘ (SimplexCategory.δ i).toOrderHom))) =
      P.map _
        (cechCochainEquiv (fun i : Fin m => U i.castSucc) P p b
          (x ∘ (SimplexCategory.δ i).toOrderHom))
  rw [finExtendByZero_components_castSucc]
  congr 1


set_option maxHeartbeats 800000 in
lemma finRestrictOld_d_components
    {T : Type u} [TopologicalSpace T] {m : ℕ}
    (U : Fin (m + 1) → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) (p : ℕ)
    (z : (complex U P).X p) (x : Fin (p + 2) → Fin m) :
    cechCochainEquiv (fun i : Fin m => U i.castSucc) P (p + 1)
        ((complex (fun i : Fin m => U i.castSucc) P).d p (p + 1)
          (finRestrictOld U P p z)) x =
      cechCochainEquiv U P (p + 1)
        ((complex U P).d p (p + 1) z) (Fin.castSucc ∘ x) := by
  rw [complex_d_components, complex_d_components]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  change
    P.map _
      (cechCochainEquiv (fun i : Fin m => U i.castSucc) P p
        (finRestrictOld U P p z)
        (x ∘ (SimplexCategory.δ i).toOrderHom)) =
      P.map _
        (cechCochainEquiv U P p z
          (Fin.castSucc ∘ (x ∘ (SimplexCategory.δ i).toOrderHom)))
  rw [finRestrictOld_components]
  congr 1


lemma cechIntersection_castSucc
    {T : Type u} [TopologicalSpace T] {m n : ℕ}
    (U : Fin (m + 1) → Opens T) (x : Fin (n + 1) → Fin m) :
    cechIntersection (fun i : Fin m => U i.castSucc) x =
      cechIntersection U (Fin.castSucc ∘ x) := by
  rfl

lemma cechIntersection_snoc_last
    {T : Type u} [TopologicalSpace T] {m n : ℕ}
    (U : Fin (m + 1) → Opens T) (x : Fin (n + 1) → Fin m) :
    cechIntersection (fun i : Fin m => U i.castSucc ⊓ U (Fin.last m)) x =
      cechIntersection U (Fin.snoc (Fin.castSucc ∘ x) (Fin.last m)) := by
  ext t
  simp only [cechIntersection, Opens.coe_iInf, Set.mem_iInter]
  change
    (∀ a : Fin (n + 1), t ∈ U (x a).castSucc ∧ t ∈ U (Fin.last m)) ↔
      ∀ a : Fin (n + 2),
        t ∈ U (Fin.snoc (α := fun _ : Fin (n + 2) => Fin (m + 1))
          (fun b : Fin (n + 1) => (x b).castSucc) (Fin.last m) a)
  conv_rhs => rw [Fin.forall_fin_succ']
  simp only [Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · intro h
    exact ⟨fun a => (h a).1, (h 0).2⟩
  · rintro ⟨h, hlast⟩ a
    exact ⟨h a, hlast⟩


noncomputable def finLastCochain
    {T : Type u} [TopologicalSpace T] {m : ℕ}
    (U : Fin (m + 1) → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) (q : ℕ)
    (z : (complex U P).X (q + 1)) :
    (complex (fun i : Fin m => U i.castSucc ⊓ U (Fin.last m)) P).X q :=
  (cechCochainEquiv
    (fun i : Fin m => U i.castSucc ⊓ U (Fin.last m)) P q).symm fun x =>
      (-1 : ℤ) ^ (q + 1) •
        P.map (eqToHom (cechIntersection_snoc_last U x)).op
          (cechCochainEquiv U P (q + 1) z
            (Fin.snoc (Fin.castSucc ∘ x) (Fin.last m)))

@[simp]
lemma finLastCochain_components
    {T : Type u} [TopologicalSpace T] {m : ℕ}
    (U : Fin (m + 1) → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) (q : ℕ)
    (z : (complex U P).X (q + 1)) (x : Fin (q + 1) → Fin m) :
    cechCochainEquiv
        (fun i : Fin m => U i.castSucc ⊓ U (Fin.last m)) P q
        (finLastCochain U P q z) x =
      (-1 : ℤ) ^ (q + 1) •
        P.map (eqToHom (cechIntersection_snoc_last U x)).op
          (cechCochainEquiv U P (q + 1) z
            (Fin.snoc (Fin.castSucc ∘ x) (Fin.last m))) := by
  rw [finLastCochain, Equiv.apply_symm_apply]


set_option maxHeartbeats 1600000 in
lemma finLastCochain_cycle
    {T : Type u} [TopologicalSpace T] {m q : ℕ}
    (U : Fin (m + 1) → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (z : (complex U P).X (q + 1))
    (hz : (complex U P).d (q + 1) (q + 2) z = 0)
    (hOld : ∀ x : Fin (q + 2) → Fin m,
      cechCochainEquiv U P (q + 1) z (Fin.castSucc ∘ x) = 0) :
    (complex (fun i : Fin m => U i.castSucc ⊓ U (Fin.last m)) P).d
        q (q + 1) (finLastCochain U P q z) = 0 := by
  let W := fun i : Fin m => U i.castSucc ⊓ U (Fin.last m)
  apply (cechCochainEquiv W P (q + 1)).injective
  funext y
  rw [complex_d_components]
  change _ = (cechCochainEquiv W P (q + 1) 0) y
  rw [cechCochainEquiv_zero]
  change _ = 0
  have hfull :
      ∑ i : Fin (q + 3), (-1 : ℤ) ^ (i : ℕ) •
        P.map (cechFaceHom U
          (Fin.snoc (Fin.castSucc ∘ y) (Fin.last m)) i).op
          (cechCochainEquiv U P (q + 1) z
            (Fin.snoc (Fin.castSucc ∘ y) (Fin.last m) ∘
              (SimplexCategory.δ i).toOrderHom)) = 0 := by
    rw [← complex_d_components]
    rw [hz, cechCochainEquiv_zero]
    rfl
  rw [Fin.sum_univ_castSucc] at hfull
  have hzface :
      cechCochainEquiv U P (q + 1) z
          (Fin.snoc (Fin.castSucc ∘ y) (Fin.last m) ∘
            (SimplexCategory.δ (Fin.last (q + 2))).toOrderHom) = 0 := by
    rw [finSnoc_face_last]
    exact hOld y
  have hlast :
      (-1 : ℤ) ^ ((Fin.last (q + 2) : Fin (q + 3)) : ℕ) •
        P.map (cechFaceHom U
          (Fin.snoc (Fin.castSucc ∘ y) (Fin.last m)) (Fin.last (q + 2))).op
          (cechCochainEquiv U P (q + 1) z
            (Fin.snoc (Fin.castSucc ∘ y) (Fin.last m) ∘
              (SimplexCategory.δ (Fin.last (q + 2))).toOrderHom)) = 0 := by
    rw [hzface, map_zero, smul_zero]
  rw [hlast, add_zero] at hfull
  dsimp only [W]
  simp_rw [finLastCochain_components]
  simp only [map_zsmul, smul_smul]
  have hfullW := congrArg
    (P.map (eqToHom (cechIntersection_snoc_last U y)).op) hfull
  rw [map_sum, map_zero] at hfullW
  have hterm (i : Fin (q + 2)) :
      P.map (cechFaceHom
          (fun i : Fin m => U i.castSucc ⊓ U (Fin.last m)) y i).op
        (P.map (eqToHom (cechIntersection_snoc_last U
          (y ∘ (SimplexCategory.δ i).toOrderHom))).op
          (cechCochainEquiv U P (q + 1) z
            (Fin.snoc
              (Fin.castSucc ∘ (y ∘ (SimplexCategory.δ i).toOrderHom))
              (Fin.last m)))) =
        P.map (eqToHom (cechIntersection_snoc_last U y)).op
          (P.map (cechFaceHom U
            (Fin.snoc (Fin.castSucc ∘ y) (Fin.last m)) i.castSucc).op
            (cechCochainEquiv U P (q + 1) z
              (Fin.snoc (Fin.castSucc ∘ y) (Fin.last m) ∘
                (SimplexCategory.δ i.castSucc).toOrderHom))) := by
    have hassoc :
        (Fin.castSucc ∘ y) ∘ (SimplexCategory.δ i).toOrderHom =
          Fin.castSucc ∘ (y ∘ (SimplexCategory.δ i).toOrderHom) := by
      rfl
    let hface := (finSnoc_face_castSucc
      (Fin.castSucc ∘ y) (Fin.last m) i).trans
        (congrArg (fun f : Fin (q + 1) → Fin (m + 1) => Fin.snoc (α := fun _ : Fin (q + 2) => Fin (m + 1)) f (Fin.last m)) hassoc)
    have hcongr :
        P.map (eqToHom (congrArg (cechIntersection U) hface).symm).op
            (cechCochainEquiv U P (q + 1) z
              (Fin.snoc (Fin.castSucc ∘ y) (Fin.last m) ∘
                (SimplexCategory.δ i.castSucc).toOrderHom)) =
          cechCochainEquiv U P (q + 1) z
            (Fin.snoc
              (Fin.castSucc ∘ (y ∘ (SimplexCategory.δ i).toOrderHom))
              (Fin.last m)) :=
      cechCochainEquiv_congr U P z hface
    rw [← hcongr]
    let transport :=
      (eqToHom (congrArg (cechIntersection U) hface).symm).op
    let eqFace := (eqToHom (cechIntersection_snoc_last U
      (y ∘ (SimplexCategory.δ i).toOrderHom))).op
    let faceW := (cechFaceHom
      (fun i : Fin m => U i.castSucc ⊓ U (Fin.last m)) y i).op
    let faceU := (cechFaceHom U
      (Fin.snoc (Fin.castSucc ∘ y) (Fin.last m)) i.castSucc).op
    let eqY := (eqToHom (cechIntersection_snoc_last U y)).op
    have hmaps :
        P.map transport ≫ P.map eqFace ≫ P.map faceW =
          P.map faceU ≫ P.map eqY := by
      rw [← P.map_comp, ← P.map_comp, ← P.map_comp]
      congr 1
    exact ConcreteCategory.congr_hom hmaps
      (cechCochainEquiv U P (q + 1) z
        (Fin.snoc (Fin.castSucc ∘ y) (Fin.last m) ∘
          (SimplexCategory.δ i.castSucc).toOrderHom))

  simp only [map_zsmul] at hfullW
  have hfullW' :
      ∑ i : Fin (q + 2), (-1 : ℤ) ^ (i : ℕ) •
        P.map (eqToHom (cechIntersection_snoc_last U y)).op
          (P.map (cechFaceHom U
            (Fin.snoc (Fin.castSucc ∘ y) (Fin.last m)) i.castSucc).op
            (cechCochainEquiv U P (q + 1) z
              (Fin.snoc (Fin.castSucc ∘ y) (Fin.last m) ∘
                (SimplexCategory.δ i.castSucc).toOrderHom))) = 0 := by
    simpa using hfullW
  simp_rw [hterm]
  calc
    _ = (-1 : ℤ) ^ (q + 1) •
        ∑ i : Fin (q + 2), (-1 : ℤ) ^ (i : ℕ) •
          P.map (eqToHom (cechIntersection_snoc_last U y)).op
            (P.map (cechFaceHom U
              (Fin.snoc (Fin.castSucc ∘ y) (Fin.last m)) i.castSucc).op
              (cechCochainEquiv U P (q + 1) z
                (Fin.snoc (Fin.castSucc ∘ y) (Fin.last m) ∘
                  (SimplexCategory.δ i.castSucc).toOrderHom))) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [smul_smul, mul_comm]
    _ = 0 := by rw [hfullW', smul_zero]


lemma cechIntersection_snoc_eq_of_last
    {T : Type u} [TopologicalSpace T] {m q : ℕ}
    (U : Fin (m + 1) → Opens T) (x : Fin (q + 1) → Fin (m + 1))
    (h : ∃ a, x a = Fin.last m) :
    cechIntersection U (Fin.snoc x (Fin.last m)) = cechIntersection U x := by
  ext t
  simp only [cechIntersection, Opens.coe_iInf, Set.mem_iInter]
  conv_lhs => rw [Fin.forall_fin_succ']
  simp only [Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · exact fun h => h.1
  · intro hx
    exact ⟨hx, by obtain ⟨a, ha⟩ := h; simpa [← ha] using hx a⟩

noncomputable def finCorrectionComponents
    {T : Type u} [TopologicalSpace T] {m q : ℕ}
    (U : Fin (m + 1) → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (z : (complex U P).X (q + 1))
    (bOld : (complex (fun i : Fin m => U i.castSucc) P).X q) :
    (x : Fin (q + 1) → Fin (m + 1)) → P.obj (op (cechIntersection U x)) :=
  fun x => dite (∀ a, x a ≠ Fin.last m)
    (fun h => finExtendByZeroComponents U P
      (cechCochainEquiv (fun i : Fin m => U i.castSucc) P q bOld) x)
    (fun h =>
      let hx : ∃ a, x a = Fin.last m := by
        simpa only [not_ne_iff] using not_forall.mp h
      (-1 : ℤ) ^ (q + 1) •
        P.map (eqToHom (cechIntersection_snoc_eq_of_last U x hx).symm).op
          (cechCochainEquiv U P (q + 1) z
            (Fin.snoc x (Fin.last m))))

noncomputable def finCorrection
    {T : Type u} [TopologicalSpace T] {m q : ℕ}
    (U : Fin (m + 1) → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (z : (complex U P).X (q + 1))
    (bOld : (complex (fun i : Fin m => U i.castSucc) P).X q) :
    (complex U P).X q :=
  (cechCochainEquiv U P q).symm (finCorrectionComponents U P z bOld)

@[simp]
lemma finCorrection_components_old
    {T : Type u} [TopologicalSpace T] {m q : ℕ}
    (U : Fin (m + 1) → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (z : (complex U P).X (q + 1))
    (bOld : (complex (fun i : Fin m => U i.castSucc) P).X q)
    (x : Fin (q + 1) → Fin m) :
    cechCochainEquiv U P q (finCorrection U P z bOld) (Fin.castSucc ∘ x) =
      cechCochainEquiv (fun i : Fin m => U i.castSucc) P q bOld x := by
  rw [finCorrection, Equiv.apply_symm_apply, finCorrectionComponents, dif_pos]
  · exact finExtendByZeroComponents_castSucc U P _ x
  · intro a ha
    exact Fin.ne_last_of_lt (Fin.castSucc_lt_last (x a)) ha

@[simp]
lemma finCorrection_components_last
    {T : Type u} [TopologicalSpace T] {m q : ℕ}
    (U : Fin (m + 1) → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (z : (complex U P).X (q + 1))
    (bOld : (complex (fun i : Fin m => U i.castSucc) P).X q)
    (x : Fin (q + 1) → Fin (m + 1)) (h : ∃ a, x a = Fin.last m) :
    cechCochainEquiv U P q (finCorrection U P z bOld) x =
      (-1 : ℤ) ^ (q + 1) •
        P.map (eqToHom (cechIntersection_snoc_eq_of_last U x h).symm).op
          (cechCochainEquiv U P (q + 1) z (Fin.snoc x (Fin.last m))) := by
  have hn : ¬ ∀ a, x a ≠ Fin.last m := by
    intro hall
    obtain ⟨a, ha⟩ := h
    exact hall a ha
  rw [finCorrection, Equiv.apply_symm_apply, finCorrectionComponents, dif_neg hn]


noncomputable def cechLastHom
    {T : Type u} [TopologicalSpace T] {m q : ℕ}
    (U : Fin (m + 1) → Opens T) (x : Fin (q + 1) → Fin (m + 1)) :
    cechIntersection U (Fin.snoc x (Fin.last m)) ⟶ cechIntersection U x :=
  homOfLE (by
    change (⨅ b : Fin (q + 2),
      U (Fin.snoc (α := fun _ : Fin (q + 2) => Fin (m + 1))
        x (Fin.last m) b)) ≤ ⨅ a, U (x a)
    exact le_iInf fun a => by
      simpa only [Fin.snoc_castSucc] using
        (iInf_le (fun b : Fin (q + 2) =>
          U (Fin.snoc (α := fun _ : Fin (q + 2) => Fin (m + 1))
            x (Fin.last m) b)) a.castSucc))

set_option maxHeartbeats 1600000 in
lemma finCorrection_restrict_last
    {T : Type u} [TopologicalSpace T] {m q : ℕ}
    (U : Fin (m + 1) → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (z : (complex U P).X (q + 1))
    (bOld : (complex (fun i : Fin m => U i.castSucc) P).X q)
    (hbOld : finCoverRestrict
      (fun i : Fin m => U i.castSucc)
      (fun i : Fin m => U i.castSucc ⊓ U (Fin.last m))
      (interCover_le_old U) P q bOld = finLastCochain U P q z)
    (x : Fin (q + 1) → Fin (m + 1)) :
    P.map (cechLastHom U x).op
        (cechCochainEquiv U P q (finCorrection U P z bOld) x) =
      (-1 : ℤ) ^ (q + 1) •
        cechCochainEquiv U P (q + 1) z (Fin.snoc x (Fin.last m)) := by
  rcases finTuple_old_or_last x with ⟨y, rfl⟩ | h
  · rw [finCorrection_components_old]
    have hbcomp := congrArg
      (fun b => cechCochainEquiv
        (fun i : Fin m => U i.castSucc ⊓ U (Fin.last m)) P q b y) hbOld
    rw [finCoverRestrict_components, finLastCochain_components] at hbcomp
    have hEq := cechIntersection_snoc_last U y
    have hmaps :
        P.map (cechLastHom U (Fin.castSucc ∘ y)).op =
          P.map (cechIntersectionHomOfLE (interCover_le_old U) y).op ≫
            P.map (eqToHom hEq.symm).op := by
      rw [← P.map_comp]
      congr 1
    rw [hmaps]
    change P.map (eqToHom hEq.symm).op
      (P.map (cechIntersectionHomOfLE (interCover_le_old U) y).op
        (cechCochainEquiv (fun i : Fin m => U i.castSucc) P q bOld y)) = _
    rw [hbcomp, map_zsmul]
    rw [← CategoryTheory.comp_apply, ← P.map_comp]
    congr 1
    change P.map (𝟙 _) _ = _
    simp
  · rw [finCorrection_components_last U P z bOld x h, map_zsmul]
    rw [← CategoryTheory.comp_apply, ← P.map_comp]
    congr 1
    change P.map (𝟙 _) _ = _
    simp


set_option maxHeartbeats 800000 in
lemma finCorrection_d_components_old
    {T : Type u} [TopologicalSpace T] {m q : ℕ}
    (U : Fin (m + 1) → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (z : (complex U P).X (q + 1))
    (bOld : (complex (fun i : Fin m => U i.castSucc) P).X q)
    (x : Fin (q + 2) → Fin m) :
    cechCochainEquiv U P (q + 1)
        ((complex U P).d q (q + 1) (finCorrection U P z bOld))
        (Fin.castSucc ∘ x) =
      cechCochainEquiv (fun i : Fin m => U i.castSucc) P (q + 1)
        ((complex (fun i : Fin m => U i.castSucc) P).d q (q + 1) bOld) x := by
  rw [complex_d_components, complex_d_components]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  change
    P.map _
      (cechCochainEquiv U P q (finCorrection U P z bOld)
        (Fin.castSucc ∘ (x ∘ (SimplexCategory.δ i).toOrderHom))) =
      P.map _
        (cechCochainEquiv (fun i : Fin m => U i.castSucc) P q bOld
          (x ∘ (SimplexCategory.δ i).toOrderHom))
  rw [finCorrection_components_old]
  congr 1


noncomputable def cechFaceLastHom
    {T : Type u} [TopologicalSpace T] {m q : ℕ}
    (U : Fin (m + 1) → Opens T) (y : Fin (q + 2) → Fin (m + 1))
    (i : Fin (q + 2)) (h : ∃ a, y a = Fin.last m) :
    cechIntersection U y ⟶
      cechIntersection U
        (Fin.snoc (y ∘ (SimplexCategory.δ i).toOrderHom) (Fin.last m)) :=
  homOfLE (by
    change (⨅ a : Fin (q + 2), U (y a)) ≤
      ⨅ b : Fin (q + 2), U (Fin.snoc
        (α := fun _ : Fin (q + 2) => Fin (m + 1))
        (y ∘ (SimplexCategory.δ i).toOrderHom) (Fin.last m) b)
    rw [le_iInf_iff]
    intro b
    refine Fin.lastCases ?_ (fun a => ?_) b
    · obtain ⟨a, ha⟩ := h
      simpa only [Fin.snoc_last, ← ha] using
        (iInf_le (fun c : Fin (q + 2) => U (y c)) a)
    · simpa only [Fin.snoc_castSucc, Function.comp_apply] using
        (iInf_le (fun c : Fin (q + 2) => U (y c))
          ((SimplexCategory.δ i).toOrderHom a)))

set_option maxHeartbeats 2400000 in
lemma finCorrection_d_eq
    {T : Type u} [TopologicalSpace T] {m q : ℕ}
    (U : Fin (m + 1) → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (z : (complex U P).X (q + 1))
    (hz : (complex U P).d (q + 1) (q + 2) z = 0)
    (hOld : ∀ x : Fin (q + 2) → Fin m,
      cechCochainEquiv U P (q + 1) z (Fin.castSucc ∘ x) = 0)
    (bOld : (complex (fun i : Fin m => U i.castSucc) P).X q)
    (hbOldCycle :
      (complex (fun i : Fin m => U i.castSucc) P).d q (q + 1) bOld = 0)
    (hbOld : finCoverRestrict
      (fun i : Fin m => U i.castSucc)
      (fun i : Fin m => U i.castSucc ⊓ U (Fin.last m))
      (interCover_le_old U) P q bOld = finLastCochain U P q z) :
    (complex U P).d q (q + 1) (finCorrection U P z bOld) = z := by
  apply (cechCochainEquiv U P (q + 1)).injective
  funext y
  rcases finTuple_old_or_last y with ⟨x, rfl⟩ | h
  · rw [finCorrection_d_components_old, hbOldCycle,
      cechCochainEquiv_zero, hOld]
    rfl
  · rw [complex_d_components]
    have hfull :
        ∑ i : Fin (q + 3), (-1 : ℤ) ^ (i : ℕ) •
          P.map (cechFaceHom U (Fin.snoc y (Fin.last m)) i).op
            (cechCochainEquiv U P (q + 1) z
              (Fin.snoc y (Fin.last m) ∘
                (SimplexCategory.δ i).toOrderHom)) = 0 := by
      rw [← complex_d_components]
      rw [hz, cechCochainEquiv_zero]
      rfl
    rw [Fin.sum_univ_castSucc] at hfull
    let hEqY := cechIntersection_snoc_eq_of_last U y h
    have hfullY := congrArg (P.map (eqToHom hEqY.symm).op) hfull
    rw [map_add, map_sum, map_zsmul, map_zero] at hfullY
    simp only [map_zsmul] at hfullY
    have hterm (i : Fin (q + 2)) :
        P.map (cechFaceHom U y i).op
            (cechCochainEquiv U P q (finCorrection U P z bOld)
              (y ∘ (SimplexCategory.δ i).toOrderHom)) =
          (-1 : ℤ) ^ (q + 1) •
            P.map (eqToHom hEqY.symm).op
              (P.map (cechFaceHom U (Fin.snoc y (Fin.last m)) i.castSucc).op
                (cechCochainEquiv U P (q + 1) z
                  (Fin.snoc y (Fin.last m) ∘
                    (SimplexCategory.δ i.castSucc).toOrderHom))) := by
      let face := y ∘ (SimplexCategory.δ i).toOrderHom
      have hrestrict := finCorrection_restrict_last U P z bOld hbOld face
      have hfactor :
          P.map (cechFaceHom U y i).op =
            P.map (cechLastHom U face).op ≫
              P.map (cechFaceLastHom U y i h).op := by
        rw [← P.map_comp]
        congr 1
      rw [hfactor, CategoryTheory.comp_apply, hrestrict, map_zsmul]
      have hassoc :
          y ∘ (SimplexCategory.δ i).toOrderHom = face := rfl
      let hface := (finSnoc_face_castSucc y (Fin.last m) i).trans
        (congrArg (fun f : Fin (q + 1) → Fin (m + 1) =>
          Fin.snoc (α := fun _ : Fin (q + 2) => Fin (m + 1))
            f (Fin.last m)) hassoc)
      have hcongr := cechCochainEquiv_congr U P z hface
      rw [← hcongr]
      congr 1
      let transport :=
        (eqToHom (congrArg (cechIntersection U) hface).symm).op
      let outer := (cechFaceLastHom U y i h).op
      let faceSnoc := (cechFaceHom U (Fin.snoc y (Fin.last m)) i.castSucc).op
      let eqY := (eqToHom hEqY.symm).op
      have hmaps : P.map transport ≫ P.map outer =
          P.map faceSnoc ≫ P.map eqY := by
        rw [← P.map_comp, ← P.map_comp]
        congr 1
      exact ConcreteCategory.congr_hom hmaps
        (cechCochainEquiv U P (q + 1) z
          (Fin.snoc y (Fin.last m) ∘
            (SimplexCategory.δ i.castSucc).toOrderHom))
    simp_rw [hterm]
    let hfaceLast := finSnoc_face_last y (Fin.last m)
    have hcongrLast := cechCochainEquiv_congr U P z hfaceLast
    have hlastMap :
        P.map (eqToHom hEqY.symm).op
          (P.map (cechFaceHom U (Fin.snoc y (Fin.last m))
            (Fin.last (q + 2))).op
            (cechCochainEquiv U P (q + 1) z
              (Fin.snoc y (Fin.last m) ∘
                (SimplexCategory.δ (Fin.last (q + 2))).toOrderHom))) =
          cechCochainEquiv U P (q + 1) z y := by
      calc
        _ = P.map (eqToHom
              (congrArg (cechIntersection U) hfaceLast).symm).op
            (cechCochainEquiv U P (q + 1) z
              (Fin.snoc y (Fin.last m) ∘
                (SimplexCategory.δ (Fin.last (q + 2))).toOrderHom)) := by
          rw [← CategoryTheory.comp_apply]
          apply ConcreteCategory.congr_hom
          rw [← P.map_comp]
          congr 1
        _ = _ := hcongrLast
    rw [hlastMap] at hfullY
    have hsign :
        (-1 : ℤ) ^ (q + 2) = -((-1 : ℤ) ^ (q + 1)) := by
      rw [pow_succ]
      ring
    rw [Fin.val_last, hsign, neg_smul] at hfullY
    have hfirst :
        ∑ i : Fin (q + 2), (-1 : ℤ) ^ (i : ℕ) •
          P.map (eqToHom hEqY.symm).op
            (P.map (cechFaceHom U (Fin.snoc y (Fin.last m)) i.castSucc).op
              (cechCochainEquiv U P (q + 1) z
                (Fin.snoc y (Fin.last m) ∘
                  (SimplexCategory.δ i.castSucc).toOrderHom))) =
          (-1 : ℤ) ^ (q + 1) • cechCochainEquiv U P (q + 1) z y := by
      have hfullY' :
          (∑ i : Fin (q + 2), (-1 : ℤ) ^ (i : ℕ) •
            P.map (eqToHom hEqY.symm).op
              (P.map (cechFaceHom U (Fin.snoc y (Fin.last m)) i.castSucc).op
                (cechCochainEquiv U P (q + 1) z
                  (Fin.snoc y (Fin.last m) ∘
                    (SimplexCategory.δ i.castSucc).toOrderHom))) -
            (-1 : ℤ) ^ (q + 1) • cechCochainEquiv U P (q + 1) z y) = 0 := by
        simpa only [Fin.val_castSucc, sub_eq_add_neg] using hfullY
      exact sub_eq_zero.mp hfullY'
    have hsquare :
        ((-1 : ℤ) ^ (q + 1)) * ((-1 : ℤ) ^ (q + 1)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    calc
      _ = (-1 : ℤ) ^ (q + 1) •
          ∑ i : Fin (q + 2), (-1 : ℤ) ^ (i : ℕ) •
            P.map (eqToHom hEqY.symm).op
              (P.map (cechFaceHom U (Fin.snoc y (Fin.last m)) i.castSucc).op
                (cechCochainEquiv U P (q + 1) z
                  (Fin.snoc y (Fin.last m) ∘
                    (SimplexCategory.δ i.castSucc).toOrderHom))) := by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [smul_smul, smul_smul, mul_comm]
      _ = (-1 : ℤ) ^ (q + 1) •
          ((-1 : ℤ) ^ (q + 1) • cechCochainEquiv U P (q + 1) z y) := by
        rw [hfirst]
      _ = _ := by rw [smul_smul, hsquare, one_smul]


noncomputable def finZeroFamily
    {T : Type u} [TopologicalSpace T] {m : ℕ}
    (U : Fin m → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (s : (complex U P).X 0) (i : Fin m) : P.obj (op (U i)) :=
  Pi.π (fun i : Fin m => P.obj (op (U i))) i ((finCechXZeroIso U P).hom s)

set_option maxHeartbeats 800000 in
lemma finZeroFamily_compatible
    {T : Type u} [TopologicalSpace T] {m : ℕ}
    (U : Fin m → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (s : (complex U P).X 0)
    (hs : (complex U P).d 0 1 s = 0) :
    TopCat.Presheaf.IsCompatible (X := TopCat.of T) P U (finZeroFamily U P s) := by
  have hdiff :
      (finRightRes U P - finLeftRes U P) ((finCechXZeroIso U P).hom s) = 0 := by
    have hmap := ConcreteCategory.congr_hom
      (finDifferential_degreeOneComparison U P) s
    simp only [CategoryTheory.comp_apply] at hmap
    rw [hs, map_zero] at hmap
    change 0 = (finRightRes U P - finLeftRes U P)
      ((finCechXZeroIso U P).hom s) at hmap
    exact hmap.symm
  change (finRightRes U P) ((finCechXZeroIso U P).hom s) -
    (finLeftRes U P) ((finCechXZeroIso U P).hom s) = 0 at hdiff
  intro i j
  let v := (finCechXZeroIso U P).hom s
  have hright :
      Pi.π (fun p : Fin m × Fin m => P.obj (op (U p.1 ⊓ U p.2))) (i, j)
          ((finRightRes U P) v) =
        P.map (homOfLE inf_le_right).op (finZeroFamily U P s j) := by
    change ((finRightRes U P ≫
      Pi.π (fun p : Fin m × Fin m => P.obj (op (U p.1 ⊓ U p.2))) (i, j)) v) = _
    dsimp only [finRightRes]
    rw [Pi.lift_comp_π]
    rfl
  have hleft :
      Pi.π (fun p : Fin m × Fin m => P.obj (op (U p.1 ⊓ U p.2))) (i, j)
          ((finLeftRes U P) v) =
        P.map (homOfLE inf_le_left).op (finZeroFamily U P s i) := by
    change ((finLeftRes U P ≫
      Pi.π (fun p : Fin m × Fin m => P.obj (op (U p.1 ⊓ U p.2))) (i, j)) v) = _
    dsimp only [finLeftRes]
    rw [Pi.lift_comp_π]
    rfl
  have hp := congrArg
    (fun t => Pi.π
      (fun p : Fin m × Fin m => P.obj (op (U p.1 ⊓ U p.2))) (i, j) t) hdiff
  simp only [map_sub, map_zero] at hp
  rw [hright, hleft] at hp
  rw [sub_eq_zero] at hp
  exact hp.symm

lemma cechIntersection_fin_one
    {T : Type u} [TopologicalSpace T] {m : ℕ}
    (U : Fin m → Opens T) (x : Fin 1 → Fin m) :
    cechIntersection U x = U (x 0) := by
  apply le_antisymm
  · exact iInf_le _ 0
  · apply le_iInf
    intro a
    rw [Fin.eq_zero a]

noncomputable def finZeroOfSection
    {T : Type u} [TopologicalSpace T] {m : ℕ}
    (U : Fin m → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (s : P.obj (op (iSup U))) : (complex U P).X 0 :=
  (finCechXZeroIso U P).inv
    (Pi.lift (fun i => P.map (homOfLE (le_iSup U i)).op) s)

@[simp]
lemma finZeroFamily_finZeroOfSection
    {T : Type u} [TopologicalSpace T] {m : ℕ}
    (U : Fin m → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (s : P.obj (op (iSup U))) (i : Fin m) :
    finZeroFamily U P (finZeroOfSection U P s) i =
      P.map (homOfLE (le_iSup U i)).op s := by
  change Pi.π (fun i : Fin m => P.obj (op (U i))) i
      ((finCechXZeroIso U P).hom
        ((finCechXZeroIso U P).inv
          (Pi.lift (fun i => P.map (homOfLE (le_iSup U i)).op) s))) = _
  rw [Iso.inv_hom_id_apply]
  change (Pi.lift (fun i => P.map (homOfLE (le_iSup U i)).op) ≫
    Pi.π (fun i : Fin m => P.obj (op (U i))) i) s = _
  rw [Pi.lift_comp_π]

lemma cechCochainEquiv_zero_eq_finZeroFamily
    {T : Type u} [TopologicalSpace T] {m : ℕ}
    (U : Fin m → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (b : (complex U P).X 0) (x : Fin 1 → Fin m) :
    cechCochainEquiv U P 0 b x =
      P.map (homOfLE (iInf_le (fun a : Fin 1 => U (x a)) 0)).op
        (finZeroFamily U P b (x 0)) := by
  let i := x 0
  have hx : x = finCechZeroTuple U i := by
    funext a
    simp only [finCechZeroTuple]
    rw [Fin.eq_zero a]
  have hLeft :
      cechCochainEquiv U P 0 b x =
        (Pi.π (fun y : Fin 1 → Fin m =>
            P.obj (op (∏ᶜ (U ∘ y)))) x ≫
          P.map (cechIntersectionIso U x).inv.op) b := by
    calc
      _ = Pi.π (fun y : Fin 1 → Fin m =>
          P.obj (op (cechIntersection U y))) x
          ((cechXDegreeIso U P 0).hom b) :=
        cechCochainEquiv_apply U P 0 b x
      _ = ((cechXDegreeIso U P 0).hom ≫
          Pi.π (fun y : Fin 1 → Fin m =>
            P.obj (op (cechIntersection U y))) x) b :=
        (CategoryTheory.comp_apply _ _ b).symm
      _ = _ := ConcreteCategory.congr_hom
        (cechXDegreeIso_hom_π U P 0 x) b
  have hRight :
      P.map (homOfLE (iInf_le (fun a : Fin 1 => U (x a)) 0)).op
          (finZeroFamily U P b (x 0)) =
        ((finDegreeZeroComparison U P ≫
            Pi.π (fun j : Fin m => P.obj (op (U j))) (x 0)) ≫
          P.map (homOfLE (iInf_le (fun a : Fin 1 => U (x a)) 0)).op) b := by
    dsimp only [finZeroFamily]
    rw [← finDegreeZeroComparison_eq_finCechXZeroIso_hom]
    calc
      _ = (Pi.π (fun j : Fin m => P.obj (op (U j))) (x 0) ≫
          P.map (homOfLE (iInf_le (fun a : Fin 1 => U (x a)) 0)).op)
          (finDegreeZeroComparison U P b) :=
        (CategoryTheory.comp_apply _ _ _).symm
      _ = (finDegreeZeroComparison U P ≫
          (Pi.π (fun j : Fin m => P.obj (op (U j))) (x 0) ≫
            P.map (homOfLE (iInf_le (fun a : Fin 1 => U (x a)) 0)).op)) b :=
        (CategoryTheory.comp_apply _ _ _).symm
      _ = _ := ConcreteCategory.congr_hom
        (Category.assoc (finDegreeZeroComparison U P)
          (Pi.π (fun j : Fin m => P.obj (op (U j))) (x 0))
          (P.map (homOfLE
            (iInf_le (fun a : Fin 1 => U (x a)) 0)).op)).symm b
  have hMorph :
      Pi.π (fun y : Fin 1 → Fin m => P.obj (op (∏ᶜ (U ∘ y)))) x ≫
          P.map (cechIntersectionIso U x).inv.op =
        (finDegreeZeroComparison U P ≫
            Pi.π (fun j : Fin m => P.obj (op (U j))) (x 0)) ≫
          P.map (homOfLE (iInf_le (fun a : Fin 1 => U (x a)) 0)).op := by
    have hMaps :
        P.map (cechIntersectionIso U (fun _ : Fin 1 => i)).inv.op =
          P.map (finCechZeroIntersectionLift U i).op ≫
            P.map (homOfLE
              (iInf_le (fun _ : Fin 1 => U i) 0)).op := by
      rw [← P.map_comp]
      congr 1
    have hCore :
        Pi.π (fun y : Fin 1 → Fin m => P.obj (op (∏ᶜ (U ∘ y))))
              (fun _ => i) ≫
            P.map (cechIntersectionIso U (fun _ : Fin 1 => i)).inv.op =
          (Pi.π
                (fun f : (((FormalCoproduct.mk (Fin m) U).cech).obj
                    (op ⦋0⦌)).I =>
                  P.obj (op ((((FormalCoproduct.mk (Fin m) U).cech).obj
                    (op ⦋0⦌)).obj f)))
                (finCechZeroTuple U i) ≫
              P.map (finCechZeroIntersectionLift U i).op) ≫
            P.map (homOfLE
              (iInf_le (fun _ : Fin 1 => U i) 0)).op := by
      calc
        _ = Pi.π (fun y : Fin 1 → Fin m => P.obj (op (∏ᶜ (U ∘ y))))
              (fun _ => i) ≫
            (P.map (finCechZeroIntersectionLift U i).op ≫
              P.map (homOfLE
                (iInf_le (fun _ : Fin 1 => U i) 0)).op) :=
          congrArg _ hMaps
        _ = (Pi.π (fun y : Fin 1 → Fin m => P.obj (op (∏ᶜ (U ∘ y))))
                (fun _ => i) ≫
              P.map (finCechZeroIntersectionLift U i).op) ≫
            P.map (homOfLE
              (iInf_le (fun _ : Fin 1 => U i) 0)).op :=
          (Category.assoc _ _ _).symm
        _ = _ := rfl
    have hπ := finDegreeZeroComparison_π U P i
    rw [hx]
    exact hCore.trans (congrArg
      (fun f => f ≫
        P.map (homOfLE (iInf_le (fun _ : Fin 1 => U i) 0)).op) hπ.symm)
  exact hLeft.trans ((ConcreteCategory.congr_hom hMorph b).trans hRight.symm)

lemma finZeroOfSection_cycle
    {T : Type u} [TopologicalSpace T] {m : ℕ}
    (U : Fin m → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (s : P.obj (op (iSup U))) :
    (complex U P).d 0 1 (finZeroOfSection U P s) = 0 := by
  let b := finZeroOfSection U P s
  have hb : TopCat.Presheaf.IsCompatible (X := TopCat.of T) P U
      (finZeroFamily U P b) := by
    intro i j
    rw [finZeroFamily_finZeroOfSection, finZeroFamily_finZeroOfSection]
    rw [← CategoryTheory.comp_apply, ← P.map_comp]
    rw [← CategoryTheory.comp_apply, ← P.map_comp]
    congr 1
  have hres : (finRightRes U P - finLeftRes U P)
      ((finCechXZeroIso U P).hom b) = 0 := by
    apply (Limits.Concrete.productEquiv
      (fun p : Fin m × Fin m => P.obj (op (U p.1 ⊓ U p.2)))).injective
    funext p
    rw [Limits.Concrete.productEquiv_apply_apply,
      Limits.Concrete.productEquiv_apply_apply]
    rw [map_zero, ← CategoryTheory.comp_apply]
    rw [Preadditive.sub_comp]
    dsimp only [finRightRes, finLeftRes]
    rw [Pi.lift_comp_π, Pi.lift_comp_π]
    change P.map (homOfLE inf_le_right).op (finZeroFamily U P b p.2) -
      P.map (homOfLE inf_le_left).op (finZeroFamily U P b p.1) = 0
    exact sub_eq_zero.mpr (hb p.1 p.2).symm
  apply (finCechXOneIso U P).addCommGroupIsoToAddEquiv.injective
  have hdiff := ConcreteCategory.congr_hom
    (finDifferential_degreeOneComparison U P) b
  rw [finDegreeOneComparison_eq_finCechXOneIso_hom,
    finDegreeZeroComparison_eq_finCechXZeroIso_hom] at hdiff
  change ((complex U P).d 0 1 ≫ (finCechXOneIso U P).hom) b =
    (finCechXOneIso U P).hom 0
  rw [hdiff, CategoryTheory.comp_apply, hres, map_zero]

noncomputable def interLastCover
    {T : Type u} [TopologicalSpace T] {m : ℕ}
    (U : Fin (m + 1) → Opens T) : Fin m → Opens T :=
  fun i => U i.castSucc ⊓ U (Fin.last m)

lemma exists_finZeroCorrection
    {T : Type u} [TopologicalSpace T] {m : ℕ}
    (U : Fin (m + 1) → Opens T)
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})
    [TopCat.Presheaf.IsFlasque (X := TopCat.of T) F.obj]
    (s : (complex (interLastCover U) F.obj).X 0)
    (hs : (complex (interLastCover U) F.obj).d 0 1 s = 0) :
    ∃ bOld : (complex (fun i : Fin m => U i.castSucc) F.obj).X 0,
      (complex (fun i : Fin m => U i.castSucc) F.obj).d 0 1 bOld = 0 ∧
      finCoverRestrict
        (fun i : Fin m => U i.castSucc) (interLastCover U)
        (interCover_le_old U) F.obj 0 bOld = s := by
  let W := interLastCover U
  have hsCompatible : TopCat.Presheaf.IsCompatible
      (X := TopCat.of T) F.obj W (finZeroFamily W F.obj s) :=
    finZeroFamily_compatible W F.obj s hs
  let Ft : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of T) := F
  obtain ⟨gW, hgW, -⟩ :=
    TopCat.Sheaf.existsUnique_gluing Ft W (finZeroFamily W F.obj s) hsCompatible
  dsimp only [Ft] at hgW
  have hWO : iSup W ≤ iSup (fun i : Fin m => U i.castSucc) := by
    apply iSup_le
    intro i
    exact le_trans inf_le_left (le_iSup (fun i : Fin m => U i.castSucc) i)
  let gOld := flasqueLift F (homOfLE hWO) gW
  let bOld := finZeroOfSection (fun i : Fin m => U i.castSucc) F.obj gOld
  refine ⟨bOld, finZeroOfSection_cycle _ _ _, ?_⟩
  apply (cechCochainEquiv W F.obj 0).injective
  funext x
  dsimp only [W, interLastCover]
  rw [finCoverRestrict_components
    (fun i : Fin m => U i.castSucc) (interLastCover U)
    (interCover_le_old U) F.obj 0 bOld x]
  rw [cechCochainEquiv_zero_eq_finZeroFamily,
    cechCochainEquiv_zero_eq_finZeroFamily]
  rw [show finZeroFamily (fun i : Fin m => U i.castSucc) F.obj bOld (x 0) =
      F.obj.map (homOfLE
        (le_iSup (fun i : Fin m => U i.castSucc) (x 0))).op gOld by
    exact finZeroFamily_finZeroOfSection _ _ _ _]
  rw [← hgW (x 0)]
  let oldAt : cechIntersection (fun i : Fin m => U i.castSucc) x ⟶
      U (x 0).castSucc := homOfLE (iInf_le _ 0)
  let oldSup : U (x 0).castSucc ⟶ iSup (fun i : Fin m => U i.castSucc) :=
    homOfLE (le_iSup (fun i : Fin m => U i.castSucc) (x 0))
  let wAt : cechIntersection W x ⟶ W (x 0) := homOfLE (iInf_le _ 0)
  let wSup : W (x 0) ⟶ iSup W := homOfLE (le_iSup W (x 0))
  let r : cechIntersection W x ⟶
      cechIntersection (fun i : Fin m => U i.castSucc) x :=
    cechIntersectionHomOfLE (interCover_le_old U) x
  change F.obj.map r.op (F.obj.map oldAt.op (F.obj.map oldSup.op gOld)) =
    F.obj.map wAt.op (F.obj.map wSup.op gW)
  have hmaps :
      F.obj.map oldSup.op ≫ F.obj.map oldAt.op ≫ F.obj.map r.op =
        F.obj.map (homOfLE hWO).op ≫ F.obj.map wSup.op ≫ F.obj.map wAt.op := by
    rw [← F.obj.map_comp, ← F.obj.map_comp,
      ← F.obj.map_comp, ← F.obj.map_comp]
    congr 1
  calc
    _ = (F.obj.map oldSup.op ≫ F.obj.map oldAt.op ≫ F.obj.map r.op) gOld := rfl
    _ = (F.obj.map (homOfLE hWO).op ≫ F.obj.map wSup.op ≫ F.obj.map wAt.op)
        gOld := ConcreteCategory.congr_hom hmaps gOld
    _ = _ := by
      simp only [CategoryTheory.comp_apply]
      rw [flasqueLift_restrict F (homOfLE hWO) gW]

set_option maxHeartbeats 4800000 in
theorem complex_exactAt_succ_fin_of_isFlasque
    {T : Type u} [TopologicalSpace T] (m : ℕ)
    (U : Fin m → Opens T)
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})
    [TopCat.Presheaf.IsFlasque (X := TopCat.of T) F.obj]
    (q : ℕ) : (complex U F.obj).ExactAt (q + 1) := by
  induction m generalizing q with
  | zero => exact complex_exactAt_succ_fin_zero U F.obj q
  | succ m ih =>
      rw [cochain_exactAt_succ_iff]
      intro z hz
      let oldU : Fin m → Opens T := fun i => U i.castSucc
      let zOld := finRestrictOld U F.obj (q + 1) z
      have hzOld : (complex oldU F.obj).d (q + 1) (q + 2) zOld = 0 := by
        apply (cechCochainEquiv oldU F.obj (q + 2)).injective
        funext x
        rw [finRestrictOld_d_components]
        simp only [hz, cechCochainEquiv_zero]
        simp
        rfl
      obtain ⟨aOld, haOld⟩ :=
        (cochain_exactAt_succ_iff (complex oldU F.obj) q).mp
          (ih oldU q) zOld hzOld
      let aExt := finExtendByZero U F.obj q aOld
      let residual := z - (complex U F.obj).d q (q + 1) aExt
      have hResidualCycle :
          (complex U F.obj).d (q + 1) (q + 2) residual = 0 := by
        dsimp only [residual]
        rw [map_sub, hz]
        change 0 - (((complex U F.obj).d q (q + 1) ≫
          (complex U F.obj).d (q + 1) (q + 2)) aExt) = 0
        rw [HomologicalComplex.d_comp_d]
        simp
      have hResidualOld (x : Fin (q + 2) → Fin m) :
          cechCochainEquiv U F.obj (q + 1) residual (Fin.castSucc ∘ x) = 0 := by
        dsimp only [residual, aExt]
        rw [cechCochainEquiv_sub]
        change cechCochainEquiv U F.obj (q + 1) z (Fin.castSucc ∘ x) -
          cechCochainEquiv U F.obj (q + 1)
            ((complex U F.obj).d q (q + 1)
              (finExtendByZero U F.obj q aOld)) (Fin.castSucc ∘ x) = 0
        rw [finExtendByZero_d_components_castSucc,
          haOld, finRestrictOld_components, sub_self]
      let s := finLastCochain U F.obj q residual
      have hs :
          (complex (interLastCover U) F.obj).d q (q + 1) s = 0 := by
        exact finLastCochain_cycle U F.obj residual hResidualCycle hResidualOld
      obtain ⟨bOld, hbOldCycle, hbOld⟩ :
          ∃ bOld : (complex oldU F.obj).X q,
            (complex oldU F.obj).d q (q + 1) bOld = 0 ∧
            finCoverRestrict oldU (interLastCover U)
              (interCover_le_old U) F.obj q bOld = s := by
        cases q with
        | zero => exact exists_finZeroCorrection U F s hs
        | succ q =>
            obtain ⟨c, hc⟩ :=
              (cochain_exactAt_succ_iff
                (complex (interLastCover U) F.obj) q).mp
                (ih (interLastCover U) q) s hs
            let cLift := finCoverLift oldU (interLastCover U)
              (interCover_le_old U) F q c
            have hLift : finCoverRestrict oldU (interLastCover U)
                (interCover_le_old U) F.obj q cLift = c := by
              apply (cechCochainEquiv (interLastCover U) F.obj q).injective
              funext x
              dsimp only [oldU, interLastCover]
              rw [finCoverRestrict_components
                (fun i : Fin m => U i.castSucc) (interLastCover U)
                (interCover_le_old U) F.obj q cLift x]
              exact finCoverLift_restrict_components oldU (interLastCover U)
                (interCover_le_old U) F q c x
            refine ⟨(complex oldU F.obj).d q (q + 1) cLift, ?_, ?_⟩
            · change (((complex oldU F.obj).d q (q + 1) ≫
                (complex oldU F.obj).d (q + 1) (q + 2)) cLift) = 0
              rw [HomologicalComplex.d_comp_d]
              simp
            · apply (cechCochainEquiv (interLastCover U) F.obj (q + 1)).injective
              funext x
              dsimp only [oldU, interLastCover]
              rw [finCoverRestrict_components
                (fun i : Fin m => U i.castSucc) (interLastCover U)
                (interCover_le_old U) F.obj (q + 1)
                ((complex oldU F.obj).d q (q + 1) cLift) x]
              rw [← finCoverRestrict_d_components
                (fun i : Fin m => U i.castSucc) (interLastCover U)
                (interCover_le_old U) F.obj q cLift x]
              rw [hLift, hc]
      let correction := finCorrection U F.obj residual bOld
      have hCorrection :
          (complex U F.obj).d q (q + 1) correction = residual := by
        exact finCorrection_d_eq U F.obj residual hResidualCycle hResidualOld
          bOld hbOldCycle hbOld
      refine ⟨aExt + correction, ?_⟩
      rw [map_add, hCorrection]
      dsimp only [residual]
      abel

theorem augmentation_exact_positive_of_isFlasque_fin
    {T : Type u} [TopologicalSpace T] {m : ℕ}
    (U : Fin m → Opens T) (_hU : iSup U = ⊤)
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})
    [TopCat.Presheaf.IsFlasque (X := TopCat.of T) F.obj]
    (q : ℕ) : (complex U F.obj).ExactAt (q + 1) :=
  complex_exactAt_succ_fin_of_isFlasque m U F q

noncomputable def formalCoproductReindexIso
    {T : Type u} [TopologicalSpace T] {κ ι : Type u}
    (e : κ ≃ ι) (U : ι → Opens T) :
    FormalCoproduct.mk κ (U ∘ e) ≅ FormalCoproduct.mk ι U :=
  FormalCoproduct.isoOfComponents e (fun _ => Iso.refl _)

noncomputable def cechRightOpReindexIso
    {T : Type u} [TopologicalSpace T] {κ ι : Type u}
    (e : κ ≃ ι) (U : ι → Opens T) :
    ((FormalCoproduct.mk ι U).cech).rightOp ≅
      ((FormalCoproduct.mk κ (U ∘ e)).cech).rightOp := by
  let α := FormalCoproduct.cechFunctor.mapIso (formalCoproductReindexIso e U)
  exact
    { hom := α.hom.rightOp
      inv := α.inv.rightOp
      hom_inv_id := by
        apply NatTrans.ext
        funext X
        change (α.hom.app (op X)).op ≫ (α.inv.app (op X)).op = 𝟙 _
        rw [← op_comp, Iso.inv_hom_id_app, op_id]
      inv_hom_id := by
        apply NatTrans.ext
        funext X
        change (α.inv.app (op X)).op ≫ (α.hom.app (op X)).op = 𝟙 _
        rw [← op_comp, Iso.hom_inv_id_app, op_id] }

noncomputable def cechCosimplicialReindexIso
    {T : Type u} [TopologicalSpace T] {κ ι : Type u}
    (e : κ ≃ ι) (U : ι → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (FormalCoproduct.cosimplicialObjectFunctor
      (FormalCoproduct.mk ι U).cech).obj P ≅
      (FormalCoproduct.cosimplicialObjectFunctor
        (FormalCoproduct.mk κ (U ∘ e)).cech).obj P :=
  Functor.isoWhiskerRight (cechRightOpReindexIso e U)
    ((FormalCoproduct.evalOp (Opens T) AddCommGrpCat.{u}).obj P)

noncomputable def complexReindexIsoSameUniverse
    {T : Type u} [TopologicalSpace T] {κ ι : Type u}
    (e : κ ≃ ι) (U : ι → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    complex (U ∘ e) P ≅ complex U P :=
  ((AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{u}).mapIso
    (cechCosimplicialReindexIso e U P)).symm

set_option pp.universes false in
set_option pp.all false in
lemma complexReindexIsoSameUniverse_augmentation
    {T : Type u} [TopologicalSpace T] {κ ι : Type u}
    (e : κ ≃ ι) (U : ι → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    augmentation (U ∘ e) P ≫ (complexReindexIsoSameUniverse e U P).hom =
      augmentation U P := by
  apply HomologicalComplex.Hom.ext
  funext n
  cases n with
  | zero =>
      rw [HomologicalComplex.comp_f, augmentation_f_zero, augmentation_f_zero]
      let f := (FormalCoproduct.cechFunctor.mapIso
        (formalCoproductReindexIso e U)).inv.app (op ⦋0⦌)
      change formalCoproductFromTerminal P ⊤ isTerminalTop
          (((FormalCoproduct.mk κ (U ∘ e)).cech).obj (op ⦋0⦌)) ≫
          Pi.lift (fun i =>
            Pi.π (fun j => P.obj (op
              ((((FormalCoproduct.mk κ (U ∘ e)).cech).obj
                (op ⦋0⦌)).obj j))) (f.f i) ≫ P.map (f.φ i).op) =
        formalCoproductFromTerminal P ⊤ isTerminalTop
          (((FormalCoproduct.mk ι U).cech).obj (op ⦋0⦌))
      exact formalCoproductFromTerminal_naturality P ⊤ isTerminalTop f
  | succ n =>
      exact (HomologicalComplex.isZero_single_obj_X
        (ComplexShape.up ℕ) 0 (P.obj (op ⊤)) (n + 1) (by omega)).eq_of_src _ _

noncomputable def augmentationShortComplexReindexIsoSameUniverse
    {T : Type u} [TopologicalSpace T] {κ ι : Type u}
    (e : κ ≃ ι) (U : ι → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    augmentationShortComplex (κ := κ) (U ∘ e) P ≅
      augmentationShortComplex (κ := ι) U P := by
  let E := complexReindexIsoSameUniverse e U P
  refine ShortComplex.isoMk (Iso.refl _) (HomologicalComplex.Hom.isoApp E 0)
    (HomologicalComplex.Hom.isoApp E 1) (comm₁₂ := ?_) (comm₂₃ := ?_)
  · simp only [Iso.refl_hom]
    exact (Category.id_comp ((augmentation U P).f 0)).trans
      (congrArg (fun f => f.f 0)
        (complexReindexIsoSameUniverse_augmentation e U P)).symm
  · exact E.hom.comm 0 1

lemma iSup_comp_equiv
    {T : Type u} [TopologicalSpace T] {κ ι : Type u}
    (e : κ ≃ ι) (U : ι → Opens T) : iSup (U ∘ e) = iSup U := by
  apply le_antisymm
  · exact iSup_le fun j => le_iSup U (e j)
  · apply iSup_le
    intro i
    simpa using le_iSup (U ∘ e) (e.symm i)

structure AugmentationExactness
    {T : Type u} [TopologicalSpace T] {ι : Type u}
    (U : ι → Opens T)
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) : Prop where
  source_mono : Mono ((augmentation U F.obj).f 0)
  degree_zero : (augmentationShortComplex U F.obj).Exact
  positive : ∀ q : ℕ, (complex U F.obj).ExactAt (q + 1)

noncomputable def cechFaceHomReindex
    {T : Type u} [TopologicalSpace T] {κ : Type u} {p : ℕ}
    (U : κ → Opens T) (x : Fin (p + 2) → κ) (i : Fin (p + 2)) :
    cechIntersection U x ⟶ cechIntersection U
      (x ∘ (SimplexCategory.δ i).toOrderHom) :=
  homOfLE (le_iInf fun a => iInf_le _ ((SimplexCategory.δ i).toOrderHom a))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma cechXDegreeIso_hom_π_reindex
    {T : Type u} [TopologicalSpace T] {κ : Type u}
    (U : κ → Opens T) (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (p : ℕ) (x : Fin (p + 1) → κ) :
    (cechXDegreeIso U P p).hom ≫
      Pi.π (fun x : Fin (p + 1) → κ =>
        P.obj (op (cechIntersection U x))) x =
      Pi.π (fun x : Fin (p + 1) → κ =>
        P.obj (op (∏ᶜ (U ∘ x)))) x ≫
        P.map (cechIntersectionIso U x).inv.op := by
  change Pi.lift (fun y : Fin (p + 1) → κ =>
    Pi.π (fun x : Fin (p + 1) → κ =>
      P.obj (op (∏ᶜ (U ∘ x)))) y ≫
      P.map (cechIntersectionIso U y).inv.op) ≫ _ = _
  rw [Pi.lift_comp_π]

noncomputable def cechCochainEquivReindex
    {T : Type u} [TopologicalSpace T] {κ : Type u}
    (U : κ → Opens T) (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) (p : ℕ) :
    (complex U P).X p ≃
      ((x : Fin (p + 1) → κ) → P.obj (op (cechIntersection U x))) :=
  (cechXDegreeIso U P p).addCommGroupIsoToAddEquiv.toEquiv.trans
    (Limits.Concrete.productEquiv
      (fun x : Fin (p + 1) → κ =>
        P.obj (op (cechIntersection U x))))

lemma cechCochainEquivReindex_apply
    {T : Type u} [TopologicalSpace T] {κ : Type u}
    (U : κ → Opens T) (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) (p : ℕ)
    (b : (complex U P).X p) (x : Fin (p + 1) → κ) :
    cechCochainEquivReindex U P p b x =
      Pi.π (fun y : Fin (p + 1) → κ =>
        P.obj (op (cechIntersection U y))) x
        ((cechXDegreeIso U P p).hom b) := by
  simp [cechCochainEquivReindex, Limits.Concrete.productEquiv_apply_apply]

@[simp]
lemma cechCochainEquivReindex_zero
    {T : Type u} [TopologicalSpace T] {κ : Type u}
    (U : κ → Opens T) (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) (p : ℕ) :
    cechCochainEquivReindex U P p 0 = 0 := by
  ext x
  rw [cechCochainEquivReindex_apply]
  simp

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma complex_d_comp_π_reindex
    {T : Type u} [TopologicalSpace T] {κ : Type u}
    (U : κ → Opens T) (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (p : ℕ)
    (x : (((FormalCoproduct.mk κ U).cech).obj (op ⦋p + 1⦌)).I) :
    (complex U P).d p (p + 1) ≫
        Pi.π (fun y : (((FormalCoproduct.mk κ U).cech).obj
              (op ⦋p + 1⦌)).I =>
            P.obj (op ((((FormalCoproduct.mk κ U).cech).obj
              (op ⦋p + 1⦌)).obj y))) x =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
        (Pi.π (fun y : (((FormalCoproduct.mk κ U).cech).obj
                (op ⦋p⦌)).I =>
              P.obj (op ((((FormalCoproduct.mk κ U).cech).obj
                (op ⦋p⦌)).obj y)))
            ((((FormalCoproduct.mk κ U).cech).map
              (SimplexCategory.δ i).op).f x) ≫
          P.map (((((FormalCoproduct.mk κ U).cech).map
            (SimplexCategory.δ i).op).φ x)).op) := by
  let E := (FormalCoproduct.mk κ U).cech
  let G := (FormalCoproduct.cosimplicialObjectFunctor E).obj P
  change ((FormalCoproduct.cochainComplexFunctor E).obj P).d p (p + 1) ≫ _ = _
  change (AlgebraicTopology.AlternatingCofaceMapComplex.obj G).d p (p + 1) ≫ _ = _
  dsimp only [AlgebraicTopology.AlternatingCofaceMapComplex.obj]
  conv_lhs =>
    enter [1]
    change CochainComplex.of.d (fun n => G.obj ⦋n⦌)
      (AlgebraicTopology.AlternatingCofaceMapComplex.objD G) p (p + 1)
  rw [CochainComplex.of_d]
  rw [AlgebraicTopology.AlternatingCofaceMapComplex.objD,
    CategoryTheory.Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Preadditive.zsmul_comp]
  congr 1
  dsimp only [G, CosimplicialObject.δ]
  rw [FormalCoproduct.cosimplicialObjectFunctor_obj_map, Pi.lift_comp_π]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
lemma complex_d_comp_cech_π_reindex
    {T : Type u} [TopologicalSpace T] {κ : Type u}
    (U : κ → Opens T) (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (p : ℕ) (x : Fin (p + 2) → κ) :
    (complex U P).d p (p + 1) ≫ (cechXDegreeIso U P (p + 1)).hom ≫
      Pi.π (fun x : Fin (p + 2) → κ =>
        P.obj (op (cechIntersection U x))) x =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
        ((cechXDegreeIso U P p).hom ≫
          Pi.π (fun y : Fin (p + 1) → κ =>
            P.obj (op (cechIntersection U y)))
            (x ∘ (SimplexCategory.δ i).toOrderHom) ≫
          P.map (cechFaceHomReindex U x i).op) := by
  slice_lhs 2 3 => rw [cechXDegreeIso_hom_π_reindex]
  slice_lhs 1 2 =>
    change (complex U P).d p (p + 1) ≫
      Pi.π (fun y : (((FormalCoproduct.mk κ U).cech).obj
          (op ⦋p + 1⦌)).I =>
        P.obj (op ((((FormalCoproduct.mk κ U).cech).obj
          (op ⦋p + 1⦌)).obj y))) x
    rw [complex_d_comp_π_reindex]
  rw [Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Preadditive.zsmul_comp]
  congr 1
  slice_rhs 1 2 => rw [cechXDegreeIso_hom_π_reindex]
  slice_lhs 2 3 => rw [← P.map_comp]
  slice_rhs 2 3 => rw [← P.map_comp]
  congr 1

lemma complex_d_components_reindex
    {T : Type u} [TopologicalSpace T] {κ : Type u}
    (U : κ → Opens T) (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (p : ℕ) (b : (complex U P).X p) (x : Fin (p + 2) → κ) :
    cechCochainEquivReindex U P (p + 1) ((complex U P).d p (p + 1) b) x =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
        P.map (cechFaceHomReindex U x i).op
          (cechCochainEquivReindex U P p b
            (x ∘ (SimplexCategory.δ i).toOrderHom)) := by
  rw [cechCochainEquivReindex_apply]
  have h := complex_d_comp_cech_π_reindex U P p x
  calc
    _ = (∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
        ((cechXDegreeIso U P p).hom ≫
          Pi.π (fun y : Fin (p + 1) → κ =>
            P.obj (op (cechIntersection U y)))
            (x ∘ (SimplexCategory.δ i).toOrderHom) ≫
          P.map (cechFaceHomReindex U x i).op)) b :=
      ConcreteCategory.congr_hom h b
    _ = _ := by
      rw [addCommGrp_sum_apply]
      apply Finset.sum_congr rfl
      intro i hi
      rw [cechCochainEquivReindex_apply]
      simp only [AddCommGrpCat.hom_zsmul]
      rfl

noncomputable def finTupleReindexEquiv {ι : Type u} {m n : ℕ}
    (e : Fin m ≃ ι) : (Fin n → Fin m) ≃ (Fin n → ι) where
  toFun x := e ∘ x
  invFun y := e.symm ∘ y
  left_inv x := by
    funext a
    simp
  right_inv y := by
    funext a
    simp

noncomputable def complexReindexXIso
    {T : Type u} [TopologicalSpace T] {ι : Type u} {m : ℕ}
    (e : Fin m ≃ ι) (U : ι → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) (p : ℕ) :
    (complex (U ∘ e) P).X p ≅ (complex U P).X p :=
  cechXDegreeIso (U ∘ e) P p ≪≫
    Pi.reindex (finTupleReindexEquiv e)
      (fun x : Fin (p + 1) → ι => P.obj (op (cechIntersection U x))) ≪≫
    (cechXDegreeIso U P p).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
lemma complexReindexXIso_hom_components
    {T : Type u} [TopologicalSpace T] {ι : Type u} {m : ℕ}
    (e : Fin m ≃ ι) (U : ι → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) (p : ℕ)
    (b : (complex (U ∘ e) P).X p) (x : Fin (p + 1) → Fin m) :
    cechCochainEquivReindex U P p ((complexReindexXIso e U P p).hom b)
        (e ∘ x) =
      cechCochainEquiv (U ∘ e) P p b x := by
  rw [cechCochainEquivReindex_apply, cechCochainEquiv_apply]
  dsimp only [complexReindexXIso, Iso.trans_hom]
  simp only [CategoryTheory.comp_apply]
  rw [show (cechXDegreeIso U P p).symm.hom =
    (cechXDegreeIso U P p).inv by rfl]
  rw [Iso.inv_hom_id_apply]
  change (Pi.π
      (fun y : Fin (p + 1) → ι => P.obj (op (cechIntersection U y))) (e ∘ x))
      ((Pi.reindex (finTupleReindexEquiv e)
        (fun y : Fin (p + 1) → ι => P.obj (op (cechIntersection U y)))).hom
        ((cechXDegreeIso (U ∘ e) P p).hom b)) = _
  rw [← CategoryTheory.comp_apply]
  exact ConcreteCategory.congr_hom
    (Pi.reindex_hom_π (finTupleReindexEquiv e)
      (fun y : Fin (p + 1) → ι => P.obj (op (cechIntersection U y))) x)
    ((cechXDegreeIso (U ∘ e) P p).hom b)

set_option maxHeartbeats 1600000 in
noncomputable def complexReindexIso
    {T : Type u} [TopologicalSpace T] {ι : Type u} {m : ℕ}
    (e : Fin m ≃ ι) (U : ι → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    complex (U ∘ e) P ≅ complex U P := by
  refine HomologicalComplex.Hom.isoOfComponents (complexReindexXIso e U P) ?_
  intro p q hpq
  simp only [ComplexShape.up_Rel] at hpq
  subst q
  apply ConcreteCategory.hom_ext
  intro b
  apply (cechCochainEquivReindex U P (p + 1)).injective
  funext y
  let x : Fin (p + 2) → Fin m := e.symm ∘ y
  have hy : e ∘ x = y := by
    funext a
    simp [x]
  rw [← hy]
  change cechCochainEquivReindex U P (p + 1)
      ((complex U P).d p (p + 1) ((complexReindexXIso e U P p).hom b))
        (e ∘ x) =
    cechCochainEquivReindex U P (p + 1)
      ((complexReindexXIso e U P (p + 1)).hom
        ((complex (U ∘ e) P).d p (p + 1) b)) (e ∘ x)
  rw [complex_d_components_reindex,
    complexReindexXIso_hom_components, complex_d_components]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  change P.map _
      (cechCochainEquivReindex U P p ((complexReindexXIso e U P p).hom b)
        (e ∘ (x ∘ (SimplexCategory.δ i).toOrderHom))) = _
  rw [complexReindexXIso_hom_components]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma augmentation_zero_components_reindex
    {T : Type u} [TopologicalSpace T] {ι : Type u}
    (U : ι → Opens T) (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (s : P.obj (op ⊤)) (x : Fin 1 → ι) :
    cechCochainEquivReindex U P 0 ((augmentation U P).f 0 s) x =
      P.map (homOfLE le_top : cechIntersection U x ⟶ ⊤).op s := by
  rw [cechCochainEquivReindex_apply]
  have hX := ConcreteCategory.congr_hom
    (cechXDegreeIso_hom_π_reindex U P 0 x) ((augmentation U P).f 0 s)
  simp only [CategoryTheory.comp_apply] at hX
  rw [hX]
  have hAug := ConcreteCategory.congr_hom
    (augmentation_f_zero (κ := ι) U P) s
  rw [hAug]
  let E := (FormalCoproduct.mk ι U).cech
  change P.map (cechIntersectionIso U x).inv.op
      (Pi.π (fun i => P.obj (op ((E.obj (op ⦋0⦌)).obj i))) x
        (formalCoproductFromTerminal P ⊤ isTerminalTop (E.obj (op ⦋0⦌)) s)) = _
  have hπ : formalCoproductFromTerminal P ⊤ isTerminalTop (E.obj (op ⦋0⦌)) ≫
      Pi.π (fun i => P.obj (op ((E.obj (op ⦋0⦌)).obj i))) x =
      P.map (isTerminalTop.from ((E.obj (op ⦋0⦌)).obj x)).op := by
    dsimp only [formalCoproductFromTerminal]
    rw [Pi.lift_comp_π]
  rw [← CategoryTheory.comp_apply, hπ]
  have hmaps :
      P.map (isTerminalTop.from ((E.obj (op ⦋0⦌)).obj x)).op ≫
          P.map (cechIntersectionIso U x).inv.op =
        P.map (homOfLE le_top : cechIntersection U x ⟶ ⊤).op := by
    rw [← P.map_comp]
    congr 1
  exact ConcreteCategory.congr_hom hmaps s

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma augmentation_zero_components_fin
    {T : Type u} [TopologicalSpace T] {m : ℕ}
    (U : Fin m → Opens T) (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (s : P.obj (op ⊤)) (x : Fin 1 → Fin m) :
    cechCochainEquiv U P 0 ((augmentation U P).f 0 s) x =
      P.map (homOfLE le_top : cechIntersection U x ⟶ ⊤).op s := by
  rw [cechCochainEquiv_apply]
  have hX := ConcreteCategory.congr_hom
    (cechXDegreeIso_hom_π U P 0 x) ((augmentation U P).f 0 s)
  simp only [CategoryTheory.comp_apply] at hX
  rw [hX]
  have hAug := ConcreteCategory.congr_hom
    (finAugmentation_f_zero U P) s
  rw [hAug]
  let E := (FormalCoproduct.mk (Fin m) U).cech
  change P.map (cechIntersectionIso U x).inv.op
      (Pi.π (fun i => P.obj (op ((E.obj (op ⦋0⦌)).obj i))) x
        (formalCoproductFromTerminal P ⊤ isTerminalTop (E.obj (op ⦋0⦌)) s)) = _
  have hπ : formalCoproductFromTerminal P ⊤ isTerminalTop (E.obj (op ⦋0⦌)) ≫
      Pi.π (fun i => P.obj (op ((E.obj (op ⦋0⦌)).obj i))) x =
      P.map (isTerminalTop.from ((E.obj (op ⦋0⦌)).obj x)).op := by
    dsimp only [formalCoproductFromTerminal]
    rw [Pi.lift_comp_π]
  rw [← CategoryTheory.comp_apply, hπ]
  have hmaps :
      P.map (isTerminalTop.from ((E.obj (op ⦋0⦌)).obj x)).op ≫
          P.map (cechIntersectionIso U x).inv.op =
        P.map (homOfLE le_top : cechIntersection U x ⟶ ⊤).op := by
    rw [← P.map_comp]
    congr 1
  exact ConcreteCategory.congr_hom hmaps s

set_option maxHeartbeats 800000 in
lemma complexReindexIso_augmentation
    {T : Type u} [TopologicalSpace T] {ι : Type u} {m : ℕ}
    (e : Fin m ≃ ι) (U : ι → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    augmentation (U ∘ e) P ≫ (complexReindexIso e U P).hom =
      augmentation U P := by
  apply HomologicalComplex.Hom.ext
  funext n
  cases n with
  | zero =>
      rw [HomologicalComplex.comp_f]
      apply ConcreteCategory.hom_ext
      intro s
      apply (cechCochainEquivReindex U P 0).injective
      funext y
      let x : Fin 1 → Fin m := e.symm ∘ y
      have hy : e ∘ x = y := by
        funext a
        simp [x]
      rw [← hy]
      change cechCochainEquivReindex U P 0
          ((complexReindexXIso e U P 0).hom ((augmentation (U ∘ e) P).f 0 s))
            (e ∘ x) =
        cechCochainEquivReindex U P 0 ((augmentation U P).f 0 s) (e ∘ x)
      rw [complexReindexXIso_hom_components]
      exact (augmentation_zero_components_fin (U ∘ e) P s x).trans
        (augmentation_zero_components_reindex U P s (e ∘ x)).symm
  | succ n =>
      exact (HomologicalComplex.isZero_single_obj_X
        (ComplexShape.up ℕ) 0 (P.obj (op ⊤)) (n + 1) (by omega)).eq_of_src _ _

noncomputable def augmentationShortComplexReindexIso
    {T : Type u} [TopologicalSpace T] {ι : Type u} {m : ℕ}
    (e : Fin m ≃ ι) (U : ι → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    augmentationShortComplex (κ := Fin m) (U ∘ e) P ≅
      augmentationShortComplex (κ := ι) U P := by
  let E := complexReindexIso e U P
  refine ShortComplex.isoMk (Iso.refl _) (HomologicalComplex.Hom.isoApp E 0)
    (HomologicalComplex.Hom.isoApp E 1) (comm₁₂ := ?_) (comm₂₃ := ?_)
  · simp only [Iso.refl_hom]
    exact (Category.id_comp ((augmentation U P).f 0)).trans
      (congrArg (fun f => f.f 0) (complexReindexIso_augmentation e U P)).symm
  · exact E.hom.comm 0 1

set_option maxHeartbeats 1600000 in
theorem augmentation_exact_of_isFlasque
    {T : Type u} [TopologicalSpace T] {ι : Type u} [Finite ι]
    (U : ι → Opens T) (hU : iSup U = ⊤)
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})
    [TopCat.Presheaf.IsFlasque (X := TopCat.of T) F.obj] :
    AugmentationExactness U F := by
  letI := Fintype.ofFinite ι
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let V : Fin (Fintype.card ι) → Opens T := U ∘ e
  have hV : iSup V = ⊤ := by
    rw [← hU]
    apply le_antisymm
    · exact iSup_le fun j => le_iSup U (e j)
    · apply iSup_le
      intro i
      simpa only [V, Function.comp_apply, Equiv.apply_symm_apply] using
        le_iSup V (e.symm i)
  have hSourceFin := augmentation_exact_source_of_isFlasque_fin V hV F
  have hZeroFin := augmentation_exact_zero_of_isFlasque_fin V hV F
  have hPositiveFin (q : ℕ) :=
    augmentation_exact_positive_of_isFlasque_fin V hV F q
  have hAug := congrArg (fun f => f.f 0)
    (complexReindexIso_augmentation e U F.obj)
  rw [HomologicalComplex.comp_f] at hAug
  refine ⟨?_, ?_, ?_⟩
  · letI : Mono ((augmentation V F.obj).f 0) := hSourceFin
    letI : Mono ((complexReindexIso e U F.obj).hom.f 0) := inferInstance
    letI : Mono ((augmentation V F.obj).f 0 ≫
        (complexReindexIso e U F.obj).hom.f 0) := inferInstance
    rw [← hAug]
    infer_instance
  · exact ShortComplex.exact_of_iso
      (augmentationShortComplexReindexIso e U F.obj) hZeroFin
  · intro q
    exact (hPositiveFin q).of_iso (complexReindexIso e U F.obj)

lemma cochain_int_exactAt_iff
    (K : CochainComplex AddCommGrpCat.{u} ℤ) (n : ℤ) :
    K.ExactAt n ↔
      ∀ z : K.X n, K.d n (n + 1) z = 0 →
        ∃ b : K.X (n - 1), K.d (n - 1) n b = z := by
  rw [K.exactAt_iff' (n - 1) n (n + 1)
    (CochainComplex.prev ℤ n) (CochainComplex.next ℤ n),
    ShortComplex.ab_exact_iff]
  rfl

lemma augmentationCofiber_isStrictlyGE
    {T : Type u} [TopologicalSpace T] {κ : Type u}
    (U : κ → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (augmentationCofiber U P).IsStrictlyGE (-1) := by
  let φ := (extendUpNat).map (augmentation U P)
  rw [CochainComplex.isStrictlyGE_iff]
  intro n hn
  change IsZero ((HomologicalComplex.homotopyCofiber φ).X n)
  apply HomologicalComplex.homotopyCofiber.isZero_X φ n
  · exact (complex U P).isZero_extend_X ComplexShape.embeddingUpNat n
      (fun q hq => by
        change (q : ℤ) = n at hq
        omega)
  · intro j hj
    simp only [ComplexShape.up_Rel] at hj
    exact ((CochainComplex.single₀ AddCommGrpCat.{u}).obj
      (P.obj (op ⊤))).isZero_extend_X ComplexShape.embeddingUpNat j
        (fun q hq => by
          change (q : ℤ) = j at hq
          omega)

lemma injective_augmentation_source_X
    {T : Type u} [TopologicalSpace T]
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) [Injective P] (n : ℕ) :
    Injective (((CochainComplex.single₀ AddCommGrpCat.{u}).obj
      (P.obj (op ⊤))).X n) := by
  by_cases hn : n = 0
  · subst n
    exact injective_augmentation_X P ⊤
  · exact (HomologicalComplex.isZero_single_obj_X
      (ComplexShape.up ℕ) 0 (P.obj (op ⊤)) n hn).injective

lemma injective_extendUpNat_X
    {D : Type*} [Category* D] [HasZeroObject D] [HasZeroMorphisms D]
    (K : CochainComplex D ℕ) (hK : ∀ q : ℕ, Injective (K.X q)) (n : ℤ) :
    Injective (((extendUpNat).obj K).X n) := by
  by_cases hn : ∃ q : ℕ, (q : ℤ) = n
  · obtain ⟨q, hq⟩ := hn
    exact Injective.of_iso
      (K.extendXIso ComplexShape.embeddingUpNat hq).symm (hK q)
  · exact (K.isZero_extend_X ComplexShape.embeddingUpNat n
      (fun q hq => hn ⟨q, by simpa using hq⟩)).injective

lemma augmentationCofiber_injective
    {T : Type u} [TopologicalSpace T] {κ : Type u}
    (U : κ → Opens T)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) [Injective P] (n : ℤ) :
    Injective ((augmentationCofiber U P).X n) := by
  let φ := (extendUpNat).map (augmentation U P)
  letI : Injective (((extendUpNat).obj
      ((CochainComplex.single₀ AddCommGrpCat.{u}).obj
        (P.obj (op ⊤)))).X (n + 1)) :=
    injective_extendUpNat_X _ (injective_augmentation_source_X P) _
  letI : Injective (((extendUpNat).obj (complex U P)).X n) :=
    injective_extendUpNat_X _ (injective_complex_X U P) _
  change Injective ((HomologicalComplex.homotopyCofiber φ).X n)
  exact Injective.of_iso
    (HomologicalComplex.homotopyCofiber.XIsoBiprod φ n (n + 1) rfl).symm
    inferInstance

lemma homotopyCofiber_exactAt_of_exactAt
    {F G : CochainComplex AddCommGrpCat.{u} ℤ} (φ : F ⟶ G) (n : ℤ)
    (hF : IsZero (F.X (n + 1))) (hG : G.ExactAt n) :
    (HomologicalComplex.homotopyCofiber φ).ExactAt n := by
  rw [cochain_int_exactAt_iff] at hG ⊢
  intro z hz
  change HomologicalComplex.homotopyCofiber.d φ n (n + 1) z = 0 at hz
  have hz' := congrArg
    (HomologicalComplex.homotopyCofiber.sndX φ (n + 1)) hz
  rw [map_zero] at hz'
  have hz'' : (HomologicalComplex.homotopyCofiber.d φ n (n + 1) ≫
      HomologicalComplex.homotopyCofiber.sndX φ (n + 1)) z = 0 := by
    simpa only [CategoryTheory.comp_apply] using hz'
  rw [HomologicalComplex.homotopyCofiber.d_sndX φ n (n + 1) rfl] at hz''
  have hfst : HomologicalComplex.homotopyCofiber.fstX φ n (n + 1) rfl = 0 :=
    hF.eq_of_tgt _ _
  rw [hfst, zero_comp, zero_add] at hz''
  have hzG : G.d n (n + 1)
      (HomologicalComplex.homotopyCofiber.sndX φ n z) = 0 := by
    simpa only [CategoryTheory.comp_apply, AddMonoidHom.zero_apply] using hz''
  obtain ⟨b, hb⟩ := hG _ hzG
  refine ⟨HomologicalComplex.homotopyCofiber.inrX φ (n - 1) b, ?_⟩
  change HomologicalComplex.homotopyCofiber.d φ (n - 1) n
      (HomologicalComplex.homotopyCofiber.inrX φ (n - 1) b) = z
  rw [← ConcreteCategory.comp_apply,
    HomologicalComplex.homotopyCofiber.inrX_d, CategoryTheory.comp_apply, hb]
  have hretract :
      HomologicalComplex.homotopyCofiber.sndX φ n ≫
          HomologicalComplex.homotopyCofiber.inrX φ n = 𝟙 _ := by
    apply HomologicalComplex.homotopyCofiber.ext_from_X φ (n + 1) n rfl
    · exact hF.eq_of_src _ _
    · simp
  change (HomologicalComplex.homotopyCofiber.sndX φ n ≫
      HomologicalComplex.homotopyCofiber.inrX φ n) z = z
  rw [hretract]
  rfl

lemma augmentationCofiber_exactAt_positive
    {T : Type u} [TopologicalSpace T] {κ : Type u}
    (U : κ → Opens T)
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})
    (h : AugmentationExactness U F) (q : ℕ) :
    (augmentationCofiber U F.obj).ExactAt ((q + 1 : ℕ) : ℤ) := by
  let S₀ := (CochainComplex.single₀ AddCommGrpCat.{u}).obj (F.obj.obj (op ⊤))
  let φ := (extendUpNat).map (augmentation U F.obj)
  have hS₀ : IsZero (S₀.X (q + 2)) :=
    HomologicalComplex.isZero_single_obj_X
      (ComplexShape.up ℕ) 0 (F.obj.obj (op ⊤)) (q + 2) (by omega)
  have hS : IsZero (((extendUpNat).obj S₀).X (((q + 1 : ℕ) : ℤ) + 1)) :=
    hS₀.of_iso (S₀.extendXIso ComplexShape.embeddingUpNat (by
      change ((q + 2 : ℕ) : ℤ) = ((q + 1 : ℕ) : ℤ) + 1
      omega))
  have hK : ((extendUpNat).obj (complex U F.obj)).ExactAt
      ((q + 1 : ℕ) : ℤ) :=
    (HomologicalComplex.extend_exactAt_iff
      (K := complex U F.obj) (e := ComplexShape.embeddingUpNat)
      (j := q + 1) (j' := ((q + 1 : ℕ) : ℤ)) rfl).2 (h.positive q)
  exact homotopyCofiber_exactAt_of_exactAt φ _ hS hK

lemma augmentationCofiber_exactAt_zero
    {T : Type u} [TopologicalSpace T] {κ : Type u}
    (U : κ → Opens T)
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})
    (h : AugmentationExactness U F) :
    (augmentationCofiber U F.obj).ExactAt 0 := by
  let S₀ := (CochainComplex.single₀ AddCommGrpCat.{u}).obj (F.obj.obj (op ⊤))
  let K₀ := complex U F.obj
  let S := (extendUpNat).obj S₀
  let K := (extendUpNat).obj K₀
  let φ := (extendUpNat).map (augmentation U F.obj)
  have hS₀ : IsZero (S₀.X 1) :=
    HomologicalComplex.isZero_single_obj_X
      (ComplexShape.up ℕ) 0 (F.obj.obj (op ⊤)) 1 one_ne_zero
  have hS : IsZero (S.X 1) :=
    hS₀.of_iso (S₀.extendXIso ComplexShape.embeddingUpNat rfl)
  rw [cochain_int_exactAt_iff]
  intro z hz
  change HomologicalComplex.homotopyCofiber.d φ 0 1 z = 0 at hz
  have hz' := congrArg (HomologicalComplex.homotopyCofiber.sndX φ 1) hz
  rw [map_zero] at hz'
  have hz'' : (HomologicalComplex.homotopyCofiber.d φ 0 1 ≫
      HomologicalComplex.homotopyCofiber.sndX φ 1) z = 0 := by
    change HomologicalComplex.homotopyCofiber.sndX φ 1
      (HomologicalComplex.homotopyCofiber.d φ 0 1 z) = 0
    exact hz'
  rw [HomologicalComplex.homotopyCofiber.d_sndX φ 0 1 rfl] at hz''
  have hfst : HomologicalComplex.homotopyCofiber.fstX φ 0 1 rfl = 0 :=
    hS.eq_of_tgt _ _
  rw [hfst, zero_comp, zero_add] at hz''
  have hzK : K.d 0 1 (HomologicalComplex.homotopyCofiber.sndX φ 0 z) = 0 := by
    change K.d 0 1 (HomologicalComplex.homotopyCofiber.sndX φ 0 z) = 0 at hz''
    exact hz''
  let e₀ := K₀.extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl
  let e₁ := K₀.extendXIso ComplexShape.embeddingUpNat (i := 1) (i' := 1) rfl
  let z₀ : K₀.X 0 := e₀.hom (HomologicalComplex.homotopyCofiber.sndX φ 0 z)
  have hz₀ : K₀.d 0 1 z₀ = 0 := by
    rw [show K.d 0 1 = e₀.hom ≫ K₀.d 0 1 ≫ e₁.inv by
      exact K₀.extend_d_eq ComplexShape.embeddingUpNat rfl rfl] at hzK
    change e₁.inv (K₀.d 0 1 z₀) = 0 at hzK
    apply (AddCommGrpCat.mono_iff_injective e₁.inv).mp inferInstance
    simpa only [map_zero] using hzK
  have hExact := h.degree_zero
  rw [ShortComplex.ab_exact_iff] at hExact
  obtain ⟨s, hs⟩ := hExact z₀ hz₀
  change (augmentation U F.obj).f 0 s = z₀ at hs
  let eS := S₀.extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl
  let sE : S.X 0 := eS.inv s
  have hφ : φ.f 0 sE = HomologicalComplex.homotopyCofiber.sndX φ 0 z := by
    rw [show φ.f 0 = eS.hom ≫ (augmentation U F.obj).f 0 ≫ e₀.inv by
      exact HomologicalComplex.extendMap_f (augmentation U F.obj)
        ComplexShape.embeddingUpNat rfl]
    change (eS.inv ≫ eS.hom ≫ (augmentation U F.obj).f 0 ≫ e₀.inv) s = _
    rw [Iso.inv_hom_id_assoc]
    change e₀.inv ((augmentation U F.obj).f 0 s) = _
    rw [hs]
    change (e₀.hom ≫ e₀.inv)
      (HomologicalComplex.homotopyCofiber.sndX φ 0 z) = _
    rw [Iso.hom_inv_id]
    rfl
  have hneg : (ComplexShape.up ℤ).Rel (-1) 0 := by
    change (-1 : ℤ) + 1 = 0
    omega
  have hzero : (ComplexShape.up ℤ).Rel 0 1 := by
    change (0 : ℤ) + 1 = 1
    omega
  refine ⟨HomologicalComplex.homotopyCofiber.inlX φ 0 (-1) hneg sE, ?_⟩
  change HomologicalComplex.homotopyCofiber.d φ (-1) 0
      (HomologicalComplex.homotopyCofiber.inlX φ 0 (-1) hneg sE) = z
  rw [← ConcreteCategory.comp_apply,
    HomologicalComplex.homotopyCofiber.inlX_d φ (-1) 0 1 hneg hzero]
  have hdS : S.d 0 1 = 0 := hS.eq_of_tgt _ _
  rw [hdS]
  simp only [neg_zero, zero_comp, zero_add, CategoryTheory.comp_apply]
  rw [hφ]
  have hretract :
      HomologicalComplex.homotopyCofiber.sndX φ 0 ≫
          HomologicalComplex.homotopyCofiber.inrX φ 0 = 𝟙 _ := by
    apply HomologicalComplex.homotopyCofiber.ext_from_X φ 1 0 rfl
    · exact hS.eq_of_src _ _
    · simp
  change (HomologicalComplex.homotopyCofiber.sndX φ 0 ≫
      HomologicalComplex.homotopyCofiber.inrX φ 0) z = z
  rw [hretract]
  rfl

lemma augmentationCofiber_exactAt_neg_one
    {T : Type u} [TopologicalSpace T] {κ : Type u}
    (U : κ → Opens T)
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})
    (h : AugmentationExactness U F) :
    (augmentationCofiber U F.obj).ExactAt (-1) := by
  let S₀ := (CochainComplex.single₀ AddCommGrpCat.{u}).obj (F.obj.obj (op ⊤))
  let K₀ := complex U F.obj
  let K := (extendUpNat).obj K₀
  let φ := (extendUpNat).map (augmentation U F.obj)
  have hKneg : IsZero (K.X (-1)) :=
    K₀.isZero_extend_X ComplexShape.embeddingUpNat (-1) (fun q hq => by
      change (q : ℤ) = -1 at hq
      omega)
  let eS := S₀.extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl
  let eK := K₀.extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl
  letI : Mono ((augmentation U F.obj).f 0) := h.source_mono
  letI : Mono eS.hom := inferInstance
  letI : Mono eK.inv := inferInstance
  have hφeq : φ.f 0 = eS.hom ≫ (augmentation U F.obj).f 0 ≫ eK.inv :=
    HomologicalComplex.extendMap_f (augmentation U F.obj)
      ComplexShape.embeddingUpNat rfl
  have hneg : (ComplexShape.up ℤ).Rel (-1) 0 := by
    change (-1 : ℤ) + 1 = 0
    omega
  rw [cochain_int_exactAt_iff]
  intro z hz
  change HomologicalComplex.homotopyCofiber.d φ (-1) 0 z = 0 at hz
  have hz' := congrArg (HomologicalComplex.homotopyCofiber.sndX φ 0) hz
  rw [map_zero] at hz'
  have hz'' : (HomologicalComplex.homotopyCofiber.d φ (-1) 0 ≫
      HomologicalComplex.homotopyCofiber.sndX φ 0) z = 0 := by
    change HomologicalComplex.homotopyCofiber.sndX φ 0
      (HomologicalComplex.homotopyCofiber.d φ (-1) 0 z) = 0
    exact hz'
  rw [HomologicalComplex.homotopyCofiber.d_sndX φ (-1) 0 hneg] at hz''
  have hsnd : HomologicalComplex.homotopyCofiber.sndX φ (-1) = 0 :=
    hKneg.eq_of_tgt _ _
  rw [hsnd, zero_comp, add_zero] at hz''
  have hfstφ : φ.f 0
      (HomologicalComplex.homotopyCofiber.fstX φ (-1) 0 hneg z) = 0 := by
    change φ.f 0
      (HomologicalComplex.homotopyCofiber.fstX φ (-1) 0 hneg z) = 0 at hz''
    exact hz''
  have hfst : HomologicalComplex.homotopyCofiber.fstX φ (-1) 0 hneg z = 0 := by
    rw [hφeq] at hfstφ
    change eK.inv ((augmentation U F.obj).f 0
      (eS.hom (HomologicalComplex.homotopyCofiber.fstX φ (-1) 0 hneg z))) = 0 at hfstφ
    have h₁ : (augmentation U F.obj).f 0
        (eS.hom (HomologicalComplex.homotopyCofiber.fstX φ (-1) 0 hneg z)) = 0 := by
      exact (AddCommGrpCat.mono_iff_injective eK.inv).mp inferInstance
        (by simpa only [map_zero] using hfstφ)
    have h₂ : eS.hom
        (HomologicalComplex.homotopyCofiber.fstX φ (-1) 0 hneg z) = 0 := by
      exact (AddCommGrpCat.mono_iff_injective ((augmentation U F.obj).f 0)).mp
        inferInstance (by simpa only [map_zero] using h₁)
    exact (AddCommGrpCat.mono_iff_injective eS.hom).mp inferInstance
      (h₂.trans (map_zero eS.hom.hom).symm)
  have hdecomp :
      HomologicalComplex.homotopyCofiber.fstX φ (-1) 0 hneg ≫
          HomologicalComplex.homotopyCofiber.inlX φ 0 (-1) hneg = 𝟙 _ := by
    apply HomologicalComplex.homotopyCofiber.ext_from_X φ 0 (-1) hneg
    · simp
    · exact hKneg.eq_of_src _ _
  have hzzero : z = 0 := by
    have hzid := ConcreteCategory.congr_hom hdecomp z
    change HomologicalComplex.homotopyCofiber.inlX φ 0 (-1) hneg
      (HomologicalComplex.homotopyCofiber.fstX φ (-1) 0 hneg z) = z at hzid
    rw [hfst, map_zero] at hzid
    exact hzid.symm
  refine ⟨0, ?_⟩
  rw [map_zero, hzzero]

lemma augmentationCofiber_acyclic
    {T : Type u} [TopologicalSpace T] {κ : Type u}
    (U : κ → Opens T)
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})
    (h : AugmentationExactness U F) :
    (augmentationCofiber U F.obj).Acyclic := by
  intro n
  by_cases hn : n < -1
  · exact HomologicalComplex.ExactAt.of_isZero
      ((CochainComplex.isStrictlyGE_iff
        (K := augmentationCofiber U F.obj) (-1)).mp
        (augmentationCofiber_isStrictlyGE U F.obj) n hn)
  by_cases hnneg : n = -1
  · subst n
    exact augmentationCofiber_exactAt_neg_one U F h
  by_cases hnzero : n = 0
  · subst n
    exact augmentationCofiber_exactAt_zero U F h
  have hnpos : 0 < n := by omega
  obtain ⟨q, hq⟩ : ∃ q : ℕ, n = ((q + 1 : ℕ) : ℤ) := by
    use (n - 1).toNat
    omega
  rw [hq]
  exact augmentationCofiber_exactAt_positive U F h q

noncomputable def augmentationContractionDataOfInjective
    {T : Type u} [TopologicalSpace T] {κ : Type u} [Finite κ]
    (U : κ → Opens T) (hU : iSup U = ⊤)
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) [Injective F] :
    @AugmentationContractionData T _ κ _ U F.obj
      (Functor.injective_obj
        (sheafToPresheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) F) := by
  letI : Injective F.obj := Functor.injective_obj
    (sheafToPresheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) F
  let hExact := augmentation_exact_of_isFlasque U hU F
  exact
    { cover := hU
      restrictionSection := fun f => presheafRestrictionSectionOfInjective F.obj f
      restrictionSection_comp := fun f =>
        presheafRestrictionSectionOfInjective_comp F.obj f
      cofiberAcyclic := fun _ _ => augmentationCofiber_acyclic U F hExact
      cofiberStrictlyGE := augmentationCofiber_isStrictlyGE U F.obj
      cofiberInjective := augmentationCofiber_injective U F.obj }

noncomputable def augmentationHomotopyOfInjective
    {T : Type u} [TopologicalSpace T] {κ : Type u} [Finite κ]
    (U : κ → Opens T) (hU : iSup U = ⊤)
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) [Injective F] :
    Homotopy (𝟙 (augmentationCofiber U F.obj)) 0 := by
  letI : Injective F.obj := Functor.injective_obj
    (sheafToPresheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) F
  exact augmentationHomotopy (augmentationContractionDataOfInjective U hU F)

theorem augmentation_quasiIso_of_exactness
    {T : Type u} [TopologicalSpace T] {κ : Type u}
    (U : κ → Opens T)
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})
    (h : AugmentationExactness U F) :
    QuasiIso (augmentation U F.obj) := by
  rw [quasiIso_iff]
  intro n
  cases n with
  | zero =>
      rw [quasiIsoAt_iff]
      let S₁ := (HomologicalComplex.shortComplexFunctor AddCommGrpCat.{u}
        (ComplexShape.up ℕ) 0).obj
          ((CochainComplex.single₀ AddCommGrpCat.{u}).obj (F.obj.obj (op ⊤)))
      let S₂ := (HomologicalComplex.shortComplexFunctor AddCommGrpCat.{u}
        (ComplexShape.up ℕ) 0).obj (complex U F.obj)
      let α := (HomologicalComplex.shortComplexFunctor AddCommGrpCat.{u}
        (ComplexShape.up ℕ) 0).map (augmentation U F.obj)
      have hf₁ : S₁.f = 0 := by rfl
      have hg₁ : S₁.g = 0 := by rfl
      have hf₂ : S₂.f = 0 := by rfl
      rw [ShortComplex.quasiIso_iff_isIso_liftCycles α hf₁ hg₁ hf₂]
      have haug : (augmentation U F.obj).f 0 ≫ (complex U F.obj).d 0 1 = 0 := by
        rw [(augmentation U F.obj).comm 0 1]
        rfl
      change IsIso ((complex U F.obj).liftCycles
        ((augmentation U F.obj).f 0) 1 (by simp) haug)
      apply (CochainComplex.isIso_liftCycles_iff
        (complex U F.obj) ((augmentation U F.obj).f 0) haug).2
      exact ⟨h.degree_zero, h.source_mono⟩
  | succ q =>
      have hSource :
          ((CochainComplex.single₀ AddCommGrpCat.{u}).obj
            (F.obj.obj (op ⊤))).ExactAt (q + 1) :=
        HomologicalComplex.ExactAt.of_isZero
          (HomologicalComplex.isZero_single_obj_X
            (ComplexShape.up ℕ) 0 (F.obj.obj (op ⊤)) (q + 1) (by omega))
      exact (quasiIsoAt_iff_exactAt
        (augmentation U F.obj) (q + 1) hSource).2 (h.positive q)

theorem augmentation_quasiIso_of_injective
    {T : Type u} [TopologicalSpace T] {κ : Type u} [Finite κ]
    (U : κ → Opens T) (hU : iSup U = ⊤)
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) [Injective F] :
    QuasiIso (augmentation U F.obj) :=
  augmentation_quasiIso_of_exactness U F (augmentation_exact_of_isFlasque U hU F)

noncomputable example
    {T : Type u} [TopologicalSpace T] {κ : Type u} [Finite κ]
    (U : κ → Opens T) (hU : iSup U = ⊤)
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) [Injective F] :
    QuasiIso (augmentation U F.obj) :=
  augmentation_quasiIso_of_injective U hU F


end

end Submission.Cech
