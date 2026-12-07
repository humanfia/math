import Submission.ProjectiveProjectionFormulaChartBijective
import Submission.ModuleBeckChevalley
import Submission.MateProbe

open CategoryTheory AlgebraicGeometry MonoidalCategory TopologicalSpace Opposite
open scoped TensorProduct

namespace Submission.ProjectiveProjectionFormula.LocalTransfer

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable (R : Type) [CommRing R] (N : ℕ)
variable {X : Scheme.{0}}
variable (i : X ⟶ Submission.ProjectiveSpace.scheme R N)
variable (M : X.Modules) (d : ℤ) (j : Fin (N + 1))

local instance (Z : Scheme.{0}) (V : Z.Opens) :
    CommRing (Z.ringCatSheaf.obj.obj (.op V)) := by
  change CommRing (Z.sheaf.obj.obj (.op V))
  infer_instance

private abbrev Y := Submission.ProjectiveSpace.scheme R N
private abbrev U := Submission.ProjectiveSpace.standardOpen R N j
private abbrev P := i ⁻¹ᵁ U R N j
private abbrev f :
    (P R N i j : Scheme) ⟶ (U R N j : Scheme) :=
  Submission.ProjectiveProjectionFormulaLocal.chartMap R N i j
private abbrev O : (Y R N).Modules :=
  Submission.ProjectiveSpace.twist R N d
private abbrev MU : (P R N i j : Scheme).Modules :=
  (Scheme.Modules.restrictFunctor (P R N i j).ι).obj M

private abbrev W (V : (U R N j : Scheme).Opens) : (Y R N).Opens :=
  (U R N j).ι ''ᵁ V

private abbrev Z (V : (U R N j : Scheme).Opens) :
    (P R N i j : Scheme).Opens :=
  (f R N i j) ⁻¹ᵁ V

private noncomputable def chartRingEquiv
    (V : (U R N j : Scheme).Opens) :
    Γ(Y R N, W R N j V) ≃+* Γ((U R N j : Scheme), V) :=
  ((U R N j).ι.appIso V).commRingCatIsoToRingEquiv

private noncomputable def targetRingIso
    (V : (U R N j : Scheme).Opens) :
    Γ(X, i ⁻¹ᵁ W R N j V) ≅ Γ((P R N i j : Scheme), Z R N i j V) :=
  X.presheaf.mapIso
      (eqToIso (congrArg Opposite.op
        (image_morphismRestrict_preimage i (U R N j) V).symm)) ≪≫
    (P R N i j).ι.appIso (Z R N i j V)

private noncomputable def targetRingEquiv
    (V : (U R N j : Scheme).Opens) :
    Γ(X, i ⁻¹ᵁ W R N j V) ≃+* Γ((P R N i j : Scheme), Z R N i j V) :=
  (targetRingIso R N i j V).commRingCatIsoToRingEquiv

noncomputable def sourceFirstMap
    (V : (U R N j : Scheme).Opens) :
    ((Scheme.Modules.pushforward i).obj M).val.obj (.op (W R N j V)) →ₛₗ[
      (chartRingEquiv R N j V).toRingHom]
      ((Scheme.Modules.pushforward (f R N i j)).obj
        (MU R N i M j)).val.obj (.op V) := by
  let eS := Scheme.Modules.restrictAppIso (U R N j).ι
    ((Scheme.Modules.pushforward i).obj M) V
  let eB := (Submission.ModuleBeckChevalley.pushforwardRestrictIso
    i (U R N j)).app M
  exact
    { toFun := fun x =>
        (ConcreteCategory.hom (eB.hom.app V))
          ((ConcreteCategory.hom eS.inv) x)
      map_add' := by
        intro x y
        calc
          _ = (ConcreteCategory.hom (eB.hom.app V))
              ((ConcreteCategory.hom eS.inv) x +
                (ConcreteCategory.hom eS.inv) y) :=
            congrArg (ConcreteCategory.hom (eB.hom.app V))
              (map_add (ConcreteCategory.hom eS.inv) x y)
          _ = _ := map_add (ConcreteCategory.hom (eB.hom.app V)) _ _
      map_smul' := by
        intro r x
        let r' : Γ((U R N j : Scheme), V) :=
          (chartRingEquiv R N j V) r
        have hS :
            (ConcreteCategory.hom eS.inv) (r • x) =
              r' • (ConcreteCategory.hom eS.inv) x := by
          exact Scheme.Modules.smul_restrictAppIso_inv_apply
            (U R N j).ι ((Scheme.Modules.pushforward i).obj M) V r x
        change
          (ConcreteCategory.hom (eB.hom.app V))
              ((ConcreteCategory.hom eS.inv) (r • x)) =
            r' • (ConcreteCategory.hom (eB.hom.app V))
              ((ConcreteCategory.hom eS.inv) x)
        calc
          _ = (ConcreteCategory.hom (eB.hom.app V))
              (r' • (ConcreteCategory.hom eS.inv) x) :=
            congrArg (ConcreteCategory.hom (eB.hom.app V)) hS
          _ = _ := Scheme.Modules.Hom.app_smul eB.hom r' _ }

theorem sourceFirstMap_bijective
    (V : (U R N j : Scheme).Opens) :
    Function.Bijective (sourceFirstMap R N i M j V) := by
  let eS := Scheme.Modules.restrictAppIso (U R N j).ι
    ((Scheme.Modules.pushforward i).obj M) V
  let eB := (Submission.ModuleBeckChevalley.pushforwardRestrictIso
    i (U R N j)).app M
  exact Function.Bijective.comp
    (ConcreteCategory.bijective_of_isIso (eB.hom.app V))
    (ConcreteCategory.bijective_of_isIso eS.inv)

noncomputable def sourceSecondMap
    (V : (U R N j : Scheme).Opens) :
    (O R N d).val.obj (.op (W R N j V)) →ₛₗ[
      (chartRingEquiv R N j V).toRingHom]
      ((O R N d).restrict (U R N j).ι).val.obj (.op V) := by
  let e := Scheme.Modules.restrictAppIso (U R N j).ι (O R N d) V
  exact
    { toFun := ConcreteCategory.hom e.inv
      map_add' := map_add (ConcreteCategory.hom e.inv)
      map_smul' := by
        intro r x
        exact Scheme.Modules.smul_restrictAppIso_inv_apply
          (U R N j).ι (O R N d) V r x }

theorem sourceSecondMap_bijective
    (V : (U R N j : Scheme).Opens) :
    Function.Bijective (sourceSecondMap R N d j V) := by
  let e := Scheme.Modules.restrictAppIso (U R N j).ι (O R N d) V
  exact ConcreteCategory.bijective_of_isIso e.inv

noncomputable def sourceMap
    (V : (U R N j : Scheme).Opens) :
    ((((Scheme.Modules.pushforward i).obj M).val.obj (.op (W R N j V))) ⊗[
        Γ(Y R N, W R N j V)]
      ((O R N d).val.obj (.op (W R N j V)))) →ₛₗ[
      (chartRingEquiv R N j V).toRingHom]
      ((((Scheme.Modules.pushforward (f R N i j)).obj
          (MU R N i M j)).val.obj (.op V)) ⊗[
            Γ((U R N j : Scheme), V)]
        (((O R N d).restrict (U R N j).ι).val.obj (.op V))) :=
  TensorProduct.map
    (sourceFirstMap R N i M j V)
    (sourceSecondMap R N d j V)

theorem sourceMap_bijective
    (V : (U R N j : Scheme).Opens) :
    Function.Bijective (sourceMap R N i M d j V) := by
  let e := chartRingEquiv R N j V
  letI : RingHomInvPair e.toRingHom e.symm.toRingHom :=
    RingHomInvPair.of_ringEquiv e
  letI : RingHomInvPair e.symm.toRingHom e.toRingHom :=
    RingHomInvPair.of_ringEquiv e.symm
  let e₁ := LinearEquiv.ofBijective
    (sourceFirstMap R N i M j V)
    (sourceFirstMap_bijective R N i M j V)
  let e₂ := LinearEquiv.ofBijective
    (sourceSecondMap R N d j V)
    (sourceSecondMap_bijective R N d j V)
  exact (TensorProduct.congr e₁ e₂).bijective

noncomputable def targetFirstMap
    (V : (U R N j : Scheme).Opens) :
    M.val.obj (.op (i ⁻¹ᵁ W R N j V)) →ₛₗ[
      (targetRingEquiv R N i j V).toRingHom]
      (MU R N i M j).val.obj (.op (Z R N i j V)) := by
  let k := eqToHom (congrArg Opposite.op
    (image_morphismRestrict_preimage i (U R N j) V).symm)
  let eM := M.val.presheaf.mapIso (asIso k)
  let eT := Scheme.Modules.restrictAppIso (P R N i j).ι M (Z R N i j V)
  exact
    { toFun := fun x =>
        (ConcreteCategory.hom eT.inv) ((ConcreteCategory.hom eM.hom) x)
      map_add' := by
        intro x y
        calc
          _ = (ConcreteCategory.hom eT.inv)
              ((ConcreteCategory.hom eM.hom) x +
                (ConcreteCategory.hom eM.hom) y) :=
            congrArg (ConcreteCategory.hom eT.inv)
              (map_add (ConcreteCategory.hom eM.hom) x y)
          _ = _ := map_add (ConcreteCategory.hom eT.inv) _ _
      map_smul' := by
        intro r x
        let rX : Γ(X, (P R N i j).ι ''ᵁ Z R N i j V) :=
          ConcreteCategory.hom (X.ringCatSheaf.obj.map k) r
        let rP : Γ((P R N i j : Scheme), Z R N i j V) :=
          ConcreteCategory.hom
            ((P R N i j).ι.appIso (Z R N i j V)).hom rX
        let y : M.val.obj (.op ((P R N i j).ι ''ᵁ Z R N i j V)) :=
          (ConcreteCategory.hom eM.hom) x
        have hM :
            (ConcreteCategory.hom eM.hom) (r • x) =
              rX • y := by
          exact M.val.map_smul k r x
        have hT :
            (ConcreteCategory.hom eT.inv)
                (rX • y) =
              rP • (ConcreteCategory.hom eT.inv)
                y := by
          exact Scheme.Modules.smul_restrictAppIso_inv_apply
            (P R N i j).ι M (Z R N i j V) rX
              y
        have hrP :
            (targetRingEquiv R N i j V).toRingHom r = rP := rfl
        change
          (ConcreteCategory.hom eT.inv)
              ((ConcreteCategory.hom eM.hom) (r • x)) =
            (targetRingEquiv R N i j V).toRingHom r •
              (ConcreteCategory.hom eT.inv)
                ((ConcreteCategory.hom eM.hom) x)
        rw [hM, hrP]
        exact hT }

theorem targetFirstMap_bijective
    (V : (U R N j : Scheme).Opens) :
    Function.Bijective (targetFirstMap R N i M j V) := by
  let k := eqToHom (congrArg Opposite.op
    (image_morphismRestrict_preimage i (U R N j) V).symm)
  let eM := M.val.presheaf.mapIso (asIso k)
  let eT := Scheme.Modules.restrictAppIso (P R N i j).ι M (Z R N i j V)
  change Function.Bijective
    (fun x => (ConcreteCategory.hom eT.inv)
      ((ConcreteCategory.hom eM.hom) x))
  exact Function.Bijective.comp
    (ConcreteCategory.bijective_of_isIso eT.inv)
    (ConcreteCategory.bijective_of_isIso eM.hom)

noncomputable def targetSecondMap
    (V : (U R N j : Scheme).Opens) :
    (((Scheme.Modules.pullback i).obj (O R N d)).val.obj
      (.op (i ⁻¹ᵁ W R N j V))) →ₛₗ[
        (targetRingEquiv R N i j V).toRingHom]
      (((Scheme.Modules.pullback (f R N i j)).obj
        ((O R N d).restrict (U R N j).ι)).val.obj
          (.op (Z R N i j V))) := by
  let eL :=
    Submission.ProjectiveProjectionFormulaLocal.pullbackRestrictIso
      R N i d j
  let h := targetFirstMap R N i
    ((Scheme.Modules.pullback i).obj (O R N d)) j V
  let g := Scheme.Modules.Hom.app eL.inv (Z R N i j V)
  exact
    { toFun := fun x =>
        (ConcreteCategory.hom g) (h x)
      map_add' := by
        intro x y
        calc
          _ = (ConcreteCategory.hom g)
              (h x + h y) :=
            congrArg (ConcreteCategory.hom g)
              (map_add h x y)
          _ = _ :=
            map_add (ConcreteCategory.hom g) _ _
      map_smul' := by
        intro r x
        calc
          _ = (ConcreteCategory.hom g)
              ((targetRingEquiv R N i j V).toRingHom r • h x) :=
            congrArg (ConcreteCategory.hom g)
              (LinearMap.map_smulₛₗ h r x)
          _ = _ := Scheme.Modules.Hom.app_smul eL.inv _ _ }

theorem targetSecondMap_bijective
    (V : (U R N j : Scheme).Opens) :
    Function.Bijective (targetSecondMap R N i d j V) := by
  let eL :=
    Submission.ProjectiveProjectionFormulaLocal.pullbackRestrictIso
      R N i d j
  let h := targetFirstMap R N i
    ((Scheme.Modules.pullback i).obj (O R N d)) j V
  change Function.Bijective
    (fun x => Scheme.Modules.Hom.app eL.inv (Z R N i j V) (h x))
  exact Function.Bijective.comp
    (ConcreteCategory.bijective_of_isIso
      (Scheme.Modules.Hom.app eL.inv (Z R N i j V)))
    (targetFirstMap_bijective R N i
      ((Scheme.Modules.pullback i).obj (O R N d)) j V)

noncomputable def targetMap
    (V : (U R N j : Scheme).Opens) :
    (M.val.obj (.op (i ⁻¹ᵁ W R N j V)) ⊗[
        Γ(X, i ⁻¹ᵁ W R N j V)]
      ((Scheme.Modules.pullback i).obj (O R N d)).val.obj
        (.op (i ⁻¹ᵁ W R N j V))) →ₛₗ[
          (targetRingEquiv R N i j V).toRingHom]
      ((MU R N i M j).val.obj (.op (Z R N i j V)) ⊗[
        Γ((P R N i j : Scheme), Z R N i j V)]
      ((Scheme.Modules.pullback (f R N i j)).obj
        ((O R N d).restrict (U R N j).ι)).val.obj
          (.op (Z R N i j V))) :=
  TensorProduct.map
    (targetFirstMap R N i M j V)
    (targetSecondMap R N i d j V)

theorem targetMap_bijective
    (V : (U R N j : Scheme).Opens) :
    Function.Bijective (targetMap R N i M d j V) := by
  let e := targetRingEquiv R N i j V
  letI : RingHomInvPair e.toRingHom e.symm.toRingHom :=
    RingHomInvPair.of_ringEquiv e
  letI : RingHomInvPair e.symm.toRingHom e.toRingHom :=
    RingHomInvPair.of_ringEquiv e.symm
  let e₁ := LinearEquiv.ofBijective
    (targetFirstMap R N i M j V)
    (targetFirstMap_bijective R N i M j V)
  let e₂ := LinearEquiv.ofBijective
    (targetSecondMap R N i d j V)
    (targetSecondMap_bijective R N i d j V)
  exact (TensorProduct.congr e₁ e₂).bijective

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma pullbackRestrict_unit :
    (Scheme.Modules.restrictFunctor (U R N j).ι).map
          ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
            (O R N d)) ≫
        (Submission.ModuleBeckChevalley.pushforwardRestrictIso
          i (U R N j)).hom.app
            ((Scheme.Modules.pullback i).obj (O R N d)) ≫
        (Scheme.Modules.pushforward (f R N i j)).map
          (Submission.ProjectiveProjectionFormulaLocal.pullbackRestrictIso
            R N i d j).inv =
      (Scheme.Modules.pullbackPushforwardAdjunction
        (f R N i j)).unit.app
          ((Scheme.Modules.restrictFunctor (U R N j).ι).obj (O R N d)) := by
  let e :=
    Submission.ProjectiveProjectionFormulaLocal.pullbackRestrictIso
      R N i d j
  have h :=
    Submission.MateProbe.leftSquare_unit R N i d j
  have hsquare :=
    Submission.MateProbe.leftSquare_eq_explicit R N i j
  have happ :
      (Submission.MateProbe.leftSquare R N i j).app (O R N d) =
        e.hom := by
    rw [hsquare]
    exact Submission.MateProbe.explicitIso_app R N i d j
  calc
    (Scheme.Modules.restrictFunctor (U R N j).ι).map
          ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
            (O R N d)) ≫
        (Submission.ModuleBeckChevalley.pushforwardRestrictIso
          i (U R N j)).hom.app
            ((Scheme.Modules.pullback i).obj (O R N d)) ≫
        (Scheme.Modules.pushforward (f R N i j)).map e.inv =
      ((Scheme.Modules.pullbackPushforwardAdjunction
          (f R N i j)).unit.app
            ((Scheme.Modules.restrictFunctor (U R N j).ι).obj (O R N d)) ≫
        (Scheme.Modules.pushforward (f R N i j)).map e.hom) ≫
          (Scheme.Modules.pushforward (f R N i j)).map e.inv := by
            rw [← Category.assoc, h, happ]
    _ = (Scheme.Modules.pullbackPushforwardAdjunction
        (f R N i j)).unit.app
          ((Scheme.Modules.restrictFunctor (U R N j).ι).obj (O R N d)) := by
      rw [Category.assoc, ← Functor.map_comp]
      simp

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma targetSecondMap_unit
    (V : (U R N j : Scheme).Opens)
    (t : (O R N d).val.obj (.op (W R N j V))) :
    targetSecondMap R N i d j V
        ((Scheme.Modules.Hom.app
          ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
            (O R N d))
          (W R N j V)).hom t) =
      (Scheme.Modules.Hom.app
        ((Scheme.Modules.pullbackPushforwardAdjunction (f R N i j)).unit.app
        ((O R N d).restrict (U R N j).ι))
        V).hom (sourceSecondMap R N d j V t) := by
  have h := pullbackRestrict_unit R N i d j
  have hV := congrArg (fun q => Scheme.Modules.Hom.app q V) h
  have ht := ConcreteCategory.congr_hom hV
    (sourceSecondMap R N d j V t)
  have hleft :
      (ConcreteCategory.hom
        (Scheme.Modules.Hom.app
          ((Scheme.Modules.restrictFunctor (U R N j).ι).map
              ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
                (O R N d)) ≫
            (Submission.ModuleBeckChevalley.pushforwardRestrictIso
              i (U R N j)).hom.app
                ((Scheme.Modules.pullback i).obj (O R N d)) ≫
            (Scheme.Modules.pushforward (f R N i j)).map
              (Submission.ProjectiveProjectionFormulaLocal.pullbackRestrictIso
                R N i d j).inv)
          V))
        (sourceSecondMap R N d j V t) =
      targetSecondMap R N i d j V
        ((Scheme.Modules.Hom.app
          ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
            (O R N d))
          (W R N j V)).hom t) := by
    rfl
  exact hleft.symm.trans ht

lemma targetMap_tensorFactorApp_tmul
    (V : (U R N j : Scheme).Opens)
    (m : ((Scheme.Modules.pushforward i).obj M).val.obj
      (.op (W R N j V)))
    (t : (O R N d).val.obj (.op (W R N j V))) :
    targetMap R N i M d j V
        ((Submission.ProjectiveProjectionFormulaFactors.tensorFactorApp
          i M (O R N d) (W R N j V)).hom (m ⊗ₜ t)) =
      (Submission.ProjectiveProjectionFormulaFactors.tensorFactorApp
        (f R N i j) (MU R N i M j)
        ((O R N d).restrict (U R N j).ι) V).hom
          (sourceMap R N i M d j V (m ⊗ₜ t)) := by
  simp only [
    Submission.ProjectiveProjectionFormulaFactors.tensorFactorApp_tmul,
    targetMap, sourceMap, TensorProduct.map_tmul]
  have ht := targetSecondMap_unit R N i d j V t
  exact congrArg₂ (fun a b => a ⊗ₜ b) rfl ht

theorem tensorFactorApp_bijective_on_chart
    (V : (U R N j : Scheme).Opens) :
    Function.Bijective
      (Submission.ProjectiveProjectionFormulaFactors.tensorFactorApp
        i M (O R N d) (W R N j V)).hom := by
  let g :=
    (Submission.ProjectiveProjectionFormulaFactors.tensorFactorApp
      i M (O R N d) (W R N j V)).hom
  let gChart :=
    (Submission.ProjectiveProjectionFormulaFactors.tensorFactorApp
      (f R N i j) (MU R N i M j)
      ((O R N d).restrict (U R N j).ι) V).hom
  let s := sourceMap R N i M d j V
  let t := targetMap R N i M d j V
  have hcomm : ∀ x, t (g x) = gChart (s x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero =>
        calc
          t (g 0) = t 0 := congrArg t (map_zero g)
          _ = 0 := map_zero t
          _ = gChart 0 := (map_zero gChart).symm
          _ = gChart (s 0) := congrArg gChart (map_zero s).symm
    | tmul m u =>
        exact targetMap_tensorFactorApp_tmul R N i M d j V m u
    | add x y hx hy =>
        calc
          t (g (x + y)) = t (g x + g y) :=
            congrArg t (map_add g x y)
          _ = t (g x) + t (g y) := map_add t _ _
          _ = gChart (s x) + gChart (s y) :=
            congrArg₂ (· + ·) hx hy
          _ = gChart (s x + s y) := (map_add gChart _ _).symm
          _ = gChart (s (x + y)) :=
            congrArg gChart (map_add s x y).symm
  have hs := sourceMap_bijective R N i M d j V
  have ht := targetMap_bijective R N i M d j V
  have hg :=
    Submission.ProjectiveProjectionFormula.ChartBijective.tensorFactorApp_bijective
      R N i d j (MU R N i M j) V
  constructor
  · intro x y hxy
    apply hs.1
    apply hg.1
    rw [← hcomm x, ← hcomm y, hxy]
  · intro y
    let yChart := t y
    obtain ⟨xChart, hxChart⟩ := hg.2 yChart
    obtain ⟨x, hx⟩ := hs.2 xChart
    refine ⟨x, ht.1 ?_⟩
    rw [hcomm, hx, hxChart]

end

end Submission.ProjectiveProjectionFormula.LocalTransfer
