import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.IntegralDescent
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.PrimitiveLattice
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
open AlgebraicGeometry CategoryTheory MonObj GrpObj Limits
open scoped TensorProduct CategoryTheory.Obj
universe u
noncomputable section
variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]
variable {X Y : Over (Spec (.of R))} [GrpObj X] [GrpObj Y] (h : X ⟶ Y) [IsMonHom h]
variable {D E : Type u} [CommRing D] [CommRing E] [Algebra R D] [Algebra R E]
private def fiberOneEquiv : fiberPoints h 1 D ≃ (testGroupMap h D).ker where
  toFun x := ⟨x.val, x.prop.trans (comp_one _)⟩
  invFun x := ⟨x.val, (MonoidHom.mem_ker.mp x.prop).trans (comp_one _).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
variable {h} (H : FiberPresentation h 1)
/-- Evaluation of a kernel scheme's affine coordinate algebra on a test ring. -/
def kernelPoint (D : Type u) [CommRing D] [Algebra R D] :
    (H.ring →ₐ[R] D) ≃ (testGroupMap h D).ker :=
  (H.pointsEquiv D).trans (fiberOneEquiv h)
theorem kernelPoint_natural (f : D →ₐ[R] E) (z : H.ring →ₐ[R] D) :
    (kernelPoint H E (f.comp z)).val = testMap f ≫ (kernelPoint H D z).val :=
  congrArg Subtype.val (H.pointsEquiv_natural f z)
omit [GrpObj X] [GrpObj Y] [IsMonHom h] in
theorem FiberPresentation.finite {b : Over.mk (𝟙 (Spec (.of R))) ⟶ Y}
    (P : FiberPresentation h b) [AlgebraicGeometry.IsFinite h.left] : Module.Finite R P.ring := by
  have hfin := MorphismProperty.of_isPullback (P := @AlgebraicGeometry.IsFinite)
    P.square (inferInstance : AlgebraicGeometry.IsFinite h.left)
  exact RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp hfin)
private abbrev inl (C : Type u) [CommRing C] [Algebra R C] : C →ₐ[R] C ⊗[R] C :=
  Algebra.TensorProduct.includeLeft
private abbrev inr (C : Type u) [CommRing C] [Algebra R C] : C →ₐ[R] C ⊗[R] C :=
  Algebra.TensorProduct.includeRight
/-- Multiplication of the two universal kernel points. -/
private def kernelProduct : H.ring →ₐ[R] H.ring ⊗[R] H.ring :=
  (kernelPoint H _).symm (kernelPoint H _ (inl _) * kernelPoint H _ (inr _))
private theorem kernelProduct_spec : kernelPoint H _ (kernelProduct H) =
    kernelPoint H _ (inl _) * kernelPoint H _ (inr _) :=
  (kernelPoint H _).apply_symm_apply _
private theorem kernelProduct_natural (f : H.ring ⊗[R] H.ring →ₐ[R] D) :
    kernelPoint H D (f.comp (kernelProduct H)) =
      kernelPoint H D (f.comp (inl _)) * kernelPoint H D (f.comp (inr _)) := by
  apply Subtype.ext
  rw [Subgroup.coe_mul, kernelPoint_natural H f (kernelProduct H),
    kernelPoint_natural H f (inl _), kernelPoint_natural H f (inr _), kernelProduct_spec H,
    Subgroup.coe_mul, MonObj.comp_mul]
variable [Algebra K D] [IsScalarTower R K D] [Algebra K E] [IsScalarTower R K E]
private theorem test_tower : (test K D).hom ≫ (test R K).hom = (test R D).hom := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq R K D).symm)
def viewTest (X : Over (Spec (.of R))) [GrpObj X] (D : Type u) [CommRing D]
    [Algebra R D] [Algebra K D] [IsScalarTower R K D] :
    (test K D ⟶ (generic K).obj X) ≃* (test R D ⟶ X) :=
  projectedGroup (test R K).hom _ _ test_tower X
private theorem viewTest_post (x : test K D ⟶ (generic K).obj X) :
    viewTest (K := K) Y D (testGroupMap ((generic K).map h) D x) =
      testGroupMap h D (viewTest (K := K) X D x) := by
  apply Over.OverMorphism.ext
  change (x.left ≫ ((generic K).map h).left) ≫ pullback.fst _ _ =
    (x.left ≫ pullback.fst _ _) ≫ h.left
  simp [generic]
theorem viewTest_natural (f : D →ₐ[K] E) (x : test K D ⟶ (generic K).obj X) :
    viewTest (K := K) X E (testMap f ≫ x) =
      testMap (f.restrictScalars R) ≫ viewTest (K := K) X D x :=
  Over.OverMorphism.ext (Category.assoc ..)
variable (h) in
def viewKernelTest (D : Type u) [CommRing D] [Algebra R D] [Algebra K D] [IsScalarTower R K D] :
    (testGroupMap ((generic K).map h) D).ker ≃* (testGroupMap h D).ker where
  toFun k := ⟨viewTest (K := K) X D k.val, by
    rw [MonoidHom.mem_ker, ← viewTest_post (h := h) k.val, MonoidHom.mem_ker.mp k.prop, map_one]⟩
  invFun k := ⟨(viewTest (K := K) X D).symm k.val, by
    rw [MonoidHom.mem_ker]
    apply (viewTest (K := K) Y D).injective
    rw [viewTest_post (K := K) (h := h), MulEquiv.apply_symm_apply,
      MonoidHom.mem_ker.mp k.prop, map_one]⟩
  left_inv k := Subtype.ext ((viewTest (K := K) X D).symm_apply_apply k.val)
  right_inv k := Subtype.ext ((viewTest (K := K) X D).apply_symm_apply k.val)
  map_mul' x y := Subtype.ext (map_mul (viewTest (K := K) X D) x.val y.val)
variable {n : ℕ} (κ : CyclotomicKernel ((generic K).map h) n)
/-- The generic character evaluated on an integral group scheme's test point
with coefficients in a K-algebra. -/
def genericValue (D : Type u) [CommRing D] [Algebra R D] [Algebra K D] [IsScalarTower R K D] :
    (testGroupMap h D).ker ≃* rootsOfUnity n D :=
  (viewKernelTest (K := K) h D).symm.trans (κ.root D).symm
theorem genericValue_natural (f : D →ₐ[K] E) (x : (testGroupMap h D).ker)
    (y : (testGroupMap h E).ker) (eq : testMap (f.restrictScalars R) ≫ x.val = y.val) :
    restrictRootsOfUnity f n (genericValue κ D x) = genericValue κ E y := by
  apply (κ.root E).injective
  apply (viewKernelTest (K := K) h E).injective
  apply Subtype.ext
  change viewTest (K := K) X E ((κ.root E (restrictRootsOfUnity f n _)).val) =
    ((viewKernelTest h E) ((κ.root E) ((κ.root E).symm _))).val
  rw [← κ.natural, viewTest_natural, MulEquiv.apply_symm_apply]
  change testMap (f.restrictScalars R) ≫ viewTest (K := K) X D ((κ.root D ((κ.root D).symm _)).val) =
    ((viewKernelTest (K := K) h E) ((viewKernelTest (K := K) h E).symm y)).val
  rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  exact (congrArg (testMap (f.restrictScalars R) ≫ ·) (congrArg Subtype.val
    ((viewKernelTest (K := K) h D).apply_symm_apply x))).trans eq
variable (K) in
private abbrev basePoint (C : Type u) [CommRing C] [Algebra R C] : C →ₐ[R] K ⊗[R] C :=
  Algebra.TensorProduct.includeRight
variable (K) in
private abbrev spread {C F : Type u} [CommRing C] [Algebra R C] [CommRing F] [Algebra R F]
    (φ : C →ₐ[R] F) : K ⊗[R] C →ₐ[K] K ⊗[R] F :=
  Algebra.TensorProduct.map (AlgHom.id K K) φ
omit [Algebra K D] [Algebra K E] [IsScalarTower R K D] [IsScalarTower R K E] in
private theorem spread_base (φ : D →ₐ[R] E) :
    ((spread K φ).restrictScalars R).comp (basePoint K D) = (basePoint K E).comp φ := by
  apply AlgHom.ext
  intro a
  exact Algebra.TensorProduct.map_tmul _ _ 1 a
/-- The generic character as a function on the affine kernel scheme. -/
private def characterElement : K ⊗[R] H.ring :=
  (genericValue κ _ (kernelPoint H _ (basePoint K H.ring))).val.val
omit [Algebra K D] [IsScalarTower R K D] in
private theorem characterElement_map (φ : H.ring →ₐ[R] D) :
    spread K φ (characterElement H κ) =
      (genericValue κ _ (kernelPoint H _ ((basePoint K D).comp φ))).val.val := by
  apply congrArg (fun t : rootsOfUnity n (K ⊗[R] D) ↦ t.val.val)
    (genericValue_natural κ (spread K φ) _ _ ?_)
  rw [← kernelPoint_natural, spread_base]
private theorem characterElement_groupLike :
    spread K (kernelProduct H) (characterElement H κ) =
      spread K (inl H.ring) (characterElement H κ) * spread K (inr H.ring) (characterElement H κ) := by
  let l := inl (R := R) H.ring
  let r := inr (R := R) H.ring
  let f := basePoint (R := R) K (H.ring ⊗[R] H.ring)
  let D := K ⊗[R] (H.ring ⊗[R] H.ring)
  let val : (testGroupMap h D).ker →* D := (Units.coeHom D).comp
    ((rootsOfUnity n D).subtype.comp (genericValue κ D).toMonoidHom)
  have hm := congrArg val (kernelProduct_natural H f)
  refine (characterElement_map H κ (kernelProduct H)).trans (hm.trans ?_)
  exact (val.map_mul _ _).trans (congrArg₂ (· * ·)
    (characterElement_map H κ l).symm (characterElement_map H κ r).symm)
variable (K) in
def genericSection (b : Over.mk (𝟙 (Spec (.of R))) ⟶ Y) :=
  (viewRational (K := K) Y).symm (sectionAt b K)
variable (b : Over.mk (𝟙 (Spec (.of R))) ⟶ Y)
private theorem viewTest_section :
    viewTest (K := K) Y D (sectionAt (genericSection K b) D) = sectionAt b D := by
  apply Over.OverMorphism.ext
  change ((test K D).hom ≫ (genericSection K b).left) ≫ pullback.fst _ _ =
    (test R D).hom ≫ b.left
  have eq : (genericSection K b).left ≫ pullback.fst _ _ = (test R K).hom ≫ b.left :=
    congrArg Over.Hom.left ((viewRational (K := K) Y).apply_symm_apply (sectionAt b K))
  rw [Category.assoc, eq, ← Category.assoc, test_tower]
private def genericFiberPoint (x : fiberPoints h b D) :
    fiberPoints ((generic K).map h) (genericSection K b) D :=
  ⟨(viewTest (K := K) X D).symm x.val, by
    apply (viewTest (K := K) Y D).injective
    rw [viewTest_section]
    exact (viewTest_post (h := h) _).trans (congrArg (testGroupMap h D)
      ((viewTest (K := K) X D).apply_symm_apply _)) |>.trans x.prop⟩
private theorem genericFiberPoint_natural (f : D →ₐ[K] E) (x : fiberPoints h b D) :
    fiberPoints.map _ _ f (genericFiberPoint (K := K) b x) =
      genericFiberPoint b (fiberPoints.map h b (f.restrictScalars R) x) := by
  apply Subtype.ext
  apply (viewTest (K := K) X E).injective
  change viewTest (K := K) X E (testMap f ≫ (viewTest X D).symm x.val) =
    viewTest (K := K) X E ((viewTest X E).symm _)
  rw [viewTest_natural, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  rfl
private theorem root_view (z : (testGroupMap h D).ker) :
    viewTest (K := K) X D (κ.root D (genericValue κ D z)).val = z.val := by
  change ((viewKernelTest (K := K) h D) ((κ.root D) ((κ.root D).symm _))).val = _
  rw [MulEquiv.apply_symm_apply]
  exact congrArg Subtype.val ((viewKernelTest (K := K) h D).apply_symm_apply z)
private theorem genericFiberPoint_translate (x y : fiberPoints h b D) (z : (testGroupMap h D).ker)
    (hz : x.val * z.val = y.val) :
    κ.translate (genericFiberPoint (K := K) b x) (genericValue κ D z) = genericFiberPoint b y := by
  apply Subtype.ext
  apply (viewTest (K := K) X D).injective
  change viewTest (K := K) X D ((viewTest X D).symm x.val * (κ.root D (genericValue κ D z)).val) =
    viewTest (K := K) X D ((viewTest X D).symm y.val)
  rw [map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, root_view, hz]
variable {b} (P : FiberPresentation h b) (W : κ.FiberCoordinate (genericSection K b))
private def fiberRatio : H.ring →ₐ[R] P.ring ⊗[R] P.ring :=
  let x := P.pointsEquiv _ (inl _)
  let y := P.pointsEquiv _ (inr _)
  (kernelPoint H _).symm ⟨x.val⁻¹ * y.val, by
    rw [MonoidHom.mem_ker, map_mul, map_inv]
    change (x.val ≫ h)⁻¹ * (y.val ≫ h) = 1
    rw [x.prop, y.prop, inv_mul_cancel]⟩
private theorem fiberRatio_spec :
    (P.pointsEquiv _ (inl _)).val * (kernelPoint H _ (fiberRatio H P)).val =
      (P.pointsEquiv _ (inr _)).val := by
  rw [fiberRatio, Equiv.apply_symm_apply]
  exact mul_inv_cancel_left _ _
omit [Algebra K D] [IsScalarTower R K D] in
private theorem fiberRatio_natural (f : P.ring ⊗[R] P.ring →ₐ[R] D) :
    (P.pointsEquiv D (f.comp (inl _))).val * (kernelPoint H D (f.comp (fiberRatio H P))).val =
      (P.pointsEquiv D (f.comp (inr _))).val := by
  rw [P.pointsEquiv_natural, P.pointsEquiv_natural, kernelPoint_natural]
  exact (MonObj.comp_mul ..).symm.trans (congrArg (testMap f ≫ ·) (fiberRatio_spec H P))
private def functionValue (f : P.ring →ₐ[R] D) : Dˣ :=
  W.value (genericFiberPoint b (P.pointsEquiv D f))
private theorem functionValue_natural (f : D →ₐ[K] E) (x : P.ring →ₐ[R] D) :
    functionValue κ P W ((f.restrictScalars R).comp x) =
      Units.map f.toMonoidHom (functionValue κ P W x) := by
  change W.value (genericFiberPoint b (P.pointsEquiv _ _)) = _
  rw [P.pointsEquiv_natural, ← genericFiberPoint_natural]
  exact W.natural _ _
private def genericFunction : (K ⊗[R] P.ring)ˣ := functionValue κ P W (basePoint K P.ring)
omit [Algebra K D] [IsScalarTower R K D] in
private theorem genericFunction_map (f : P.ring →ₐ[R] D) :
    spread K f (genericFunction κ P W).val = (functionValue κ P W ((basePoint K D).comp f)).val := by
  have hn := functionValue_natural κ P W (spread K f) (basePoint K P.ring)
  rw [spread_base] at hn
  exact congrArg Units.val hn.symm
private theorem genericFunction_power :
    (genericFunction κ P W).val^n = W.scalar.val ⊗ₜ[R] (1 : P.ring) :=
  (Units.val_pow_eq_pow_val ..).symm.trans (congrArg Units.val (W.power _))
private theorem genericFunction_ratio :
    spread K (inr P.ring) (genericFunction κ P W).val =
      spread K (inl P.ring) (genericFunction κ P W).val *
        spread K (fiberRatio H P) (characterElement H κ) := by
  let f := basePoint (R := R) K (P.ring ⊗[R] P.ring)
  let x := P.pointsEquiv _ (f.comp (inl _))
  let y := P.pointsEquiv _ (f.comp (inr _))
  let z := kernelPoint H _ (f.comp (fiberRatio H P))
  have ht := genericFiberPoint_translate κ b x y z (fiberRatio_natural H P f)
  have he := (congrArg W.value ht.symm).trans (W.eigen (genericFiberPoint b x) (genericValue κ _ z))
  refine (genericFunction_map κ P W (inr _)).trans ((congrArg Units.val he).trans ?_)
  exact congrArg₂ (· * ·) (genericFunction_map κ P W (inl _)).symm
    (characterElement_map H κ (fiberRatio H P)).symm
section
variable {V : ValuationSubring K} {X Y : Over (Spec (.of V))} [GrpObj X] [GrpObj Y]
  {h : X ⟶ Y} [IsMonHom h] (H : FiberPresentation h 1)
  (κ : CyclotomicKernel ((generic K).map h) n)
private theorem extends_character [AlgebraicGeometry.IsFinite h.left] :
    ∃ g : H.ring, characterElement H κ = basePoint K H.ring g := by
  have := H.flat
  have := H.finite
  have : Module.Free V H.ring := Module.free_of_flat_of_isLocalRing
  exact integral_of_groupLike V (kernelProduct H) (characterElement H κ) (characterElement_groupLike H κ)
/-- A nontrivial geometric value of the generic cyclotomic character forces
a nontrivial n-th root in the algebra of the integral kernel itself. -/
theorem exists_integral_root_of_generic [AlgebraicGeometry.IsFinite h.left]
    (κ₀ : CyclotomicKernel ((generic K).map h) n)
    {L : Type u} [Field L] [Algebra K L] [Algebra V L] [IsScalarTower V K L]
    (t : rootsOfUnity n L) (ht : t ≠ 1) : ∃ g : H.ring, g^n = 1 ∧ g ≠ 1 := by
  have := H.flat
  have := H.finite
  have : Module.Free V H.ring := Module.free_of_flat_of_isLocalRing
  let u := kernelPoint H _ (basePoint K H.ring)
  let c := genericValue κ₀ _ u
  obtain ⟨g, hg⟩ := extends_character H κ₀
  have hv : c.val.val = basePoint K H.ring g := hg
  refine ⟨g, tmul_one_injective V (M := H.ring) ?_, ?_⟩
  · change basePoint K H.ring (g^n) = basePoint K H.ring 1
    rw [map_pow, map_one, ← hv]
    exact (Units.val_pow_eq_pow_val ..).symm.trans (congrArg Units.val c.prop)
  · intro hgone
    let z := (genericValue κ₀ L).symm t
    let b := (kernelPoint H L).symm z
    let ev : K ⊗[V] H.ring →ₐ[K] L := Algebra.TensorProduct.lift (Algebra.ofId K L) b (fun _ _ ↦ Commute.all ..)
    have heb : (ev.restrictScalars V).comp (basePoint K H.ring) = b := by
      ext w
      change ev ((1 : K) ⊗ₜ[V] w) = b w
      simp [ev]
    have he : testMap (ev.restrictScalars V) ≫ u.val = z.val := by
      rw [← kernelPoint_natural, heb]
      exact congrArg Subtype.val ((kernelPoint H L).apply_symm_apply z)
    have hnat := genericValue_natural κ₀ ev u z he
    have et : (genericValue κ₀ L z) = t := (genericValue κ₀ L).apply_symm_apply t
    apply ht
    apply Subtype.ext
    apply Units.ext
    change t.val.val = 1
    calc
      _ = (genericValue κ₀ L z).val.val := congrArg (fun w : rootsOfUnity n L ↦ w.val.val) et.symm
      _ = ev c.val.val := (congrArg (fun w : rootsOfUnity n L ↦ w.val.val) hnat).symm
      _ = 1 := by rw [hv, hgone, map_one, map_one]
/-- The generic cyclotomic torsor of an integral fiber has a unit power
class over the valuation ring, including at residue primes dividing n. -/
theorem generic_scalar_unit_class (H₀ : FiberPresentation h 1) [AlgebraicGeometry.IsFinite h.left]
    {b : Over.mk (𝟙 (Spec (.of V))) ⟶ Y} (P : FiberPresentation h b)
    (W : κ.FiberCoordinate (genericSection K b)) :
    ∃ (s : Kˣ) (u : Vˣ), W.scalar = s^n * Units.map (algebraMap V K).toMonoidHom u := by
  have := P.flat
  have := P.finite
  have : Module.Free V P.ring := Module.free_of_flat_of_isLocalRing
  obtain ⟨g, hg⟩ := extends_character H₀ κ
  apply scalar_power_unit_class V (genericFunction κ P W) n W.scalar
    (genericFunction_power κ P W) (fiberRatio H₀ P g)
  have eq := genericFunction_ratio H₀ κ P W
  rw [hg] at eq
  exact eq
end
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
