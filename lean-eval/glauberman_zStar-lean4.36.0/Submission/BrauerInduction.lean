import Submission.BrauerBlocks
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

namespace Submission

open scoped Classical IsMulCommutative

private theorem odd_orderOf_of_odd_card
    {H : Type*} [Group H] [Finite H] (hodd : Odd (Nat.card H)) (x : H) :
    Odd (orderOf x) :=
  Odd.of_dvd_nat hodd (orderOf_dvd_natCard x)

private noncomputable def monoidHomValueRoot
    {H : Type*} [Group H] [Finite H]
    (θ : H →* BrauerFieldˣ) (x : H) :
    rootsOfUnity (orderOf x) BrauerField :=
  ⟨θ x, by
    change (θ x) ^ orderOf x = 1
    rw [← map_pow, pow_orderOf_eq_one, map_one]⟩

private noncomputable def liftedEvaluation
    {H : Type*} [Group H] [Finite H] (hodd : Odd (Nat.card H)) (x : H) :
    (H →* BrauerFieldˣ) →* ℂˣ where
  toFun θ := brauerLift (orderOf x) (odd_orderOf_of_odd_card hodd x)
    (monoidHomValueRoot θ x)
  map_one' := by
    change brauerLift (orderOf x) (odd_orderOf_of_odd_card hodd x)
      (monoidHomValueRoot 1 x) = 1
    rw [show monoidHomValueRoot (1 : H →* BrauerFieldˣ) x = 1 by
      apply Subtype.ext
      rfl, map_one]
  map_mul' θ ψ := by
    rw [← map_mul]
    congr

private theorem coe_eq_of_brauerLift_eq_of_order_eq
    {m n : ℕ} (hm : Odd m) (hn : Odd n) (horder : m = n)
    (u : rootsOfUnity m BrauerField) (v : rootsOfUnity n BrauerField)
    (h : brauerLift m hm u = brauerLift n hn v) :
    ((u : BrauerFieldˣ) : BrauerField) =
      ((v : BrauerFieldˣ) : BrauerField) := by
  subst n
  have hodd : hm = hn := Subsingleton.elim _ _
  subst hn
  exact congrArg (fun z : rootsOfUnity m BrauerField ↦
    ((z : BrauerFieldˣ) : BrauerField)) ((brauerLift_injective m hm) h)

private theorem orderOf_liftedEvaluation
    {H : Type*} [Group H] [Finite H] [IsCyclic H]
    (hodd : Odd (Nat.card H)) (x : H) :
    orderOf (liftedEvaluation hodd x) = orderOf x := by
  letI : CommGroup H := inferInstance
  letI : NeZero (Monoid.exponent H : ZMod 2) :=
    ⟨ZMod.natCast_ne_zero_iff_odd.mpr
      (Odd.of_dvd_nat hodd Group.exponent_dvd_nat_card)⟩
  rw [orderOf_eq_orderOf_iff]
  intro n
  constructor
  · intro hpow
    apply (CommGroup.forall_apply_eq_apply_iff
      (G := H) (M := BrauerField)).mp
    intro θ
    have hθ : (liftedEvaluation hodd x θ) ^ n = 1 :=
      DFunLike.congr_fun hpow θ
    change (brauerLift (orderOf x) (odd_orderOf_of_odd_card hodd x)
      (monoidHomValueRoot θ x)) ^ n = 1 at hθ
    rw [← map_pow] at hθ
    have hroot : (monoidHomValueRoot θ x) ^ n = 1 := by
      apply (brauerLift_injective (orderOf x)
        (odd_orderOf_of_odd_card hodd x))
      simpa using hθ
    simpa [monoidHomValueRoot, ← map_pow] using congrArg Subtype.val hroot
  · intro hpow
    apply DFunLike.ext _ _
    intro θ
    change (brauerLift (orderOf x) (odd_orderOf_of_odd_card hodd x)
      (monoidHomValueRoot θ x)) ^ n = 1
    rw [← map_pow]
    have hrootpow : (monoidHomValueRoot θ x) ^ n = 1 := by
      apply Subtype.ext
      simp [monoidHomValueRoot, ← map_pow, hpow]
    rw [hrootpow, map_one]

private theorem liftedEvaluation_injective
    {H : Type*} [Group H] [Finite H] [IsCyclic H]
    (hodd : Odd (Nat.card H)) :
    Function.Injective (liftedEvaluation hodd) := by
  letI : CommGroup H := inferInstance
  letI : NeZero (Monoid.exponent H : ZMod 2) :=
    ⟨ZMod.natCast_ne_zero_iff_odd.mpr
      (Odd.of_dvd_nat hodd Group.exponent_dvd_nat_card)⟩
  intro x y hxy
  have hord : orderOf x = orderOf y := by
    rw [← orderOf_liftedEvaluation hodd x,
      ← orderOf_liftedEvaluation hodd y, hxy]
  apply (CommGroup.forall_apply_eq_apply_iff
    (G := H) (M := BrauerField)).mp
  intro θ
  have hθ := DFunLike.congr_fun hxy θ
  change brauerLift (orderOf x) (odd_orderOf_of_odd_card hodd x)
      (monoidHomValueRoot θ x) =
    brauerLift (orderOf y) (odd_orderOf_of_odd_card hodd y)
      (monoidHomValueRoot θ y) at hθ
  apply Units.ext
  exact coe_eq_of_brauerLift_eq_of_order_eq
    (odd_orderOf_of_odd_card hodd x) (odd_orderOf_of_odd_card hodd y)
    hord (monoidHomValueRoot θ x) (monoidHomValueRoot θ y) hθ

private noncomputable def liftedEvaluationAddChar
    {H : Type*} [Group H] [Finite H] (hodd : Odd (Nat.card H)) (x : H) :
    AddChar (Additive (H →* BrauerFieldˣ)) ℂ :=
  AddChar.toMonoidHomEquiv.symm <|
    (Units.coeHom ℂ).comp (liftedEvaluation hodd x)

private theorem liftedEvaluationAddChar_injective
    {H : Type*} [Group H] [Finite H] [IsCyclic H]
    (hodd : Odd (Nat.card H)) :
    Function.Injective (liftedEvaluationAddChar hodd) := by
  intro x y hxy
  apply liftedEvaluation_injective hodd
  ext θ
  exact DFunLike.congr_fun hxy (Additive.ofMul θ)

private theorem liftedEvaluation_rows_linearIndependent
    {H : Type*} [Group H] [Finite H] [IsCyclic H]
    (hodd : Odd (Nat.card H)) :
    LinearIndependent ℂ (fun θ : H →* BrauerFieldˣ ↦
      fun x : H ↦ ((liftedEvaluation hodd x θ : ℂˣ) : ℂ)) := by
  classical
  letI : CommGroup H := inferInstance
  letI : Fintype H := Fintype.ofFinite H
  letI : NeZero (Monoid.exponent H : ZMod 2) :=
    ⟨ZMod.natCast_ne_zero_iff_odd.mpr
      (Odd.of_dvd_nat hodd Group.exponent_dvd_nat_card)⟩
  let dualEquiv : (H →* BrauerFieldˣ) ≃* H :=
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity
      H BrauerField).some
  letI : Fintype (H →* BrauerFieldˣ) :=
    Fintype.ofEquiv H dualEquiv.symm.toEquiv
  letI : Fintype (AddChar (Additive (H →* BrauerFieldˣ)) ℂ) :=
    AddChar.instFintype (Additive (H →* BrauerFieldˣ)) ℂ
  have hcardDual : Fintype.card (H →* BrauerFieldˣ) = Fintype.card H :=
    Fintype.card_congr dualEquiv.toEquiv
  have hEvalBijective : Function.Bijective (liftedEvaluationAddChar hodd) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨liftedEvaluationAddChar_injective hodd, ?_⟩
    calc
      Fintype.card H = Fintype.card (H →* BrauerFieldˣ) := hcardDual.symm
      _ = Fintype.card (Additive (H →* BrauerFieldˣ)) := by
        rw [Fintype.card_additive]
      _ = Fintype.card (AddChar (Additive (H →* BrauerFieldˣ)) ℂ) :=
        (AddChar.card_eq (α := Additive (H →* BrauerFieldˣ))).symm
  let evalEquiv : H ≃ AddChar (Additive (H →* BrauerFieldˣ)) ℂ :=
    Equiv.ofBijective (liftedEvaluationAddChar hodd) hEvalBijective
  let B : Module.Basis H ℂ (Additive (H →* BrauerFieldˣ) → ℂ) :=
    (AddChar.complexBasis (Additive (H →* BrauerFieldˣ))).reindex
      evalEquiv.symm
  have hB (x : H) (θ : Additive (H →* BrauerFieldˣ)) :
      B x θ = ((liftedEvaluation hodd x θ.toMul : ℂˣ) : ℂ) := by
    simp [B, evalEquiv, liftedEvaluationAddChar]
    rfl
  let indexEquiv : Additive (H →* BrauerFieldˣ) ≃ H :=
    { toFun := fun θ ↦ dualEquiv θ.toMul
      invFun := fun x ↦ Additive.ofMul (dualEquiv.symm x)
      left_inv := fun θ ↦ by simp
      right_inv := fun x ↦ by simp }
  let reindexFunctions :
      (Additive (H →* BrauerFieldˣ) → ℂ) ≃ₗ[ℂ] (H → ℂ) :=
    LinearEquiv.piCongrLeft' ℂ
      (fun _ : Additive (H →* BrauerFieldˣ) ↦ ℂ) indexEquiv
  let table : Matrix H H ℂ := fun i x ↦
    ((liftedEvaluation hodd x (indexEquiv.symm i).toMul : ℂˣ) : ℂ)
  have hcolumns : LinearIndependent ℂ table.col := by
    have hmapped := B.linearIndependent.map' reindexFunctions.toLinearMap
      reindexFunctions.ker
    change LinearIndependent ℂ
      (fun x : H ↦ reindexFunctions (B x)) at hmapped
    have hfamily : (fun x : H ↦ reindexFunctions (B x)) = table.col := by
      funext x i
      change B x (indexEquiv.symm i) =
        ((liftedEvaluation hodd x (indexEquiv.symm i).toMul : ℂˣ) : ℂ)
      exact hB x (indexEquiv.symm i)
    rw [← hfamily]
    exact hmapped
  have hrows : LinearIndependent ℂ table.row :=
    Matrix.linearIndependent_rows_iff_isUnit.mpr
      (Matrix.linearIndependent_cols_iff_isUnit.mp hcolumns)
  have hreindexed := hrows.comp
    (fun θ : H →* BrauerFieldˣ ↦ dualEquiv θ) dualEquiv.injective
  have hfamily :
      (table.row ∘ fun θ : H →* BrauerFieldˣ ↦ dualEquiv θ) =
        (fun θ : H →* BrauerFieldˣ ↦ fun x : H ↦
          ((liftedEvaluation hodd x θ : ℂˣ) : ℂ)) := by
    funext θ x
    change ((liftedEvaluation hodd x
      (indexEquiv.symm (dualEquiv θ)).toMul : ℂˣ) : ℂ) = _
    congr
    simp [indexEquiv]
  rw [← hfamily]
  exact hreindexed

noncomputable def linearBrauerRawRepresentation
    {H : Type*} [Group H] (θ : H →* BrauerFieldˣ) :
    Representation BrauerField H BrauerField where
  toFun x := ((θ x : BrauerFieldˣ) : BrauerField) •
    (LinearMap.id : Module.End BrauerField BrauerField)
  map_one' := by
    apply LinearMap.ext
    intro z
    simp
  map_mul' := by
    intro x y
    apply LinearMap.ext
    intro z
    simp [mul_smul]
    ring

noncomputable def linearBrauerRepresentation
    {H : Type*} [Group H] (θ : H →* BrauerFieldˣ) :
    FDRep BrauerField H :=
  FDRep.of (linearBrauerRawRepresentation θ)

private theorem charpoly_smul_id_brauerField (a : BrauerField) :
    (a • (LinearMap.id : Module.End BrauerField BrauerField)).charpoly =
      Polynomial.X - Polynomial.C a := by
  have h := LinearMap.charpoly_sub_smul
    (0 : Module.End BrauerField BrauerField) (-a)
  calc
    (a • (LinearMap.id : Module.End BrauerField BrauerField)).charpoly =
        (0 - (-a) • (1 : Module.End BrauerField BrauerField)).charpoly := by
          congr 1
          apply LinearMap.ext
          intro z
          simp
    _ = Polynomial.X - Polynomial.C a := by
      simpa only [LinearMap.charpoly_zero, Module.finrank_self, pow_one,
        Polynomial.X_comp, Polynomial.C_neg, sub_eq_add_neg] using h

theorem linearBrauerRepresentation_character
    {H : Type*} [Group H] [Finite H] (hodd : Odd (Nat.card H))
    (θ : H →* BrauerFieldˣ) (x : H) :
    brauerCharacter (linearBrauerRepresentation θ)
      ⟨x, odd_orderOf_of_odd_card hodd x⟩ =
      ((liftedEvaluation hodd x θ : ℂˣ) : ℂ) := by
  rw [brauerCharacter, modularEigenvalues]
  change ((FDRep.ρ (linearBrauerRepresentation θ) x).charpoly.roots.map
    (brauerLiftValue ⟨orderOf x,
      odd_orderOf_of_odd_card hodd x⟩)).sum = _
  change (((linearBrauerRawRepresentation θ) x).charpoly.roots.map
    (brauerLiftValue ⟨orderOf x,
      odd_orderOf_of_odd_card hodd x⟩)).sum = _
  change ((((θ x : BrauerFieldˣ) : BrauerField) •
    (LinearMap.id : Module.End BrauerField BrauerField)).charpoly.roots.map
      (brauerLiftValue ⟨orderOf x,
        odd_orderOf_of_odd_card hodd x⟩)).sum = _
  rw [charpoly_smul_id_brauerField, Polynomial.roots_X_sub_C]
  simp only [Multiset.map_singleton, Multiset.sum_singleton]
  rw [show ((θ x : BrauerFieldˣ) : BrauerField) =
      (((monoidHomValueRoot θ x : rootsOfUnity (orderOf x) BrauerField) :
        BrauerFieldˣ) : BrauerField) by rfl,
    brauerLiftValue_of_root]
  rfl

private abbrev BrauerRightCosets {G : Type*} [Group G] (H : Subgroup G) :=
  Quotient (QuotientGroup.rightRel H)

private noncomputable def rightCosetCoordinateCount
    {G : Type*} [Group G] [Finite G] (H : Subgroup G) : ℕ :=
  Classical.choose (Finite.exists_equiv_fin (BrauerRightCosets H))

private noncomputable def rightCosetCoordinateEquiv
    {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    BrauerRightCosets H ≃ Fin (rightCosetCoordinateCount H) :=
  Classical.choice (Classical.choose_spec
    (Finite.exists_equiv_fin (BrauerRightCosets H)))

private def rightCosetAction
    {G : Type*} [Group G] (H : Subgroup G)
    (q : BrauerRightCosets H) (g : G) : BrauerRightCosets H :=
  Quotient.map (fun x ↦ x * g) (fun x y hxy ↦ by
    apply QuotientGroup.rightRel_apply.mpr
    have hxy' := QuotientGroup.rightRel_apply.mp hxy
    simpa [mul_inv_rev, mul_assoc] using hxy') q

@[simp]
private theorem rightCosetAction_mk
    {G : Type*} [Group G] (H : Subgroup G) (x g : G) :
    rightCosetAction H (Quotient.mk (QuotientGroup.rightRel H) x) g =
      Quotient.mk (QuotientGroup.rightRel H) (x * g) :=
  rfl

@[simp]
private theorem rightCosetAction_one
    {G : Type*} [Group G] (H : Subgroup G) (q : BrauerRightCosets H) :
    rightCosetAction H q 1 = q := by
  induction q using Quotient.inductionOn
  simp

@[simp]
private theorem rightCosetAction_mul
    {G : Type*} [Group G] (H : Subgroup G)
    (q : BrauerRightCosets H) (g h : G) :
    rightCosetAction H q (g * h) =
      rightCosetAction H (rightCosetAction H q g) h := by
  induction q using Quotient.inductionOn
  simp [mul_assoc]

private noncomputable def rightCosetCorrection
    {G : Type*} [Group G] (H : Subgroup G)
    (q : BrauerRightCosets H) (g : G) : H :=
  ⟨Quotient.out q * g * (Quotient.out (rightCosetAction H q g))⁻¹, by
    rw [← QuotientGroup.rightRel_apply]
    apply Quotient.exact
    rw [Quotient.out_eq, ← rightCosetAction_mk, Quotient.out_eq]⟩

@[simp]
private theorem rightCosetCorrection_one
    {G : Type*} [Group G] (H : Subgroup G) (q : BrauerRightCosets H) :
    rightCosetCorrection H q 1 = 1 := by
  apply Subtype.ext
  simp [rightCosetCorrection]

private theorem rightCosetCorrection_mul
    {G : Type*} [Group G] (H : Subgroup G)
    (q : BrauerRightCosets H) (g h : G) :
    rightCosetCorrection H q (g * h) =
      rightCosetCorrection H q g *
        rightCosetCorrection H (rightCosetAction H q g) h := by
  apply Subtype.ext
  simp only [rightCosetCorrection, Subgroup.coe_mul, rightCosetAction_mul]
  group

private noncomputable def inducedLinearBrauerRawRepresentation
    {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (θ : H →* BrauerFieldˣ) :
    Representation BrauerField G
      (Fin (rightCosetCoordinateCount H) → BrauerField) where
  toFun g :=
    { toFun := fun f i ↦
        (θ (rightCosetCorrection H
          ((rightCosetCoordinateEquiv H).symm i) g) : BrauerField) *
          f (rightCosetCoordinateEquiv H
            (rightCosetAction H ((rightCosetCoordinateEquiv H).symm i) g))
      map_add' := by intros; funext; simp [mul_add]
      map_smul' := by intros; funext; dsimp; ring }
  map_one' := by
    apply LinearMap.ext
    intro f
    funext i
    simp
  map_mul' := by
    intro g h
    apply LinearMap.ext
    intro f
    funext i
    simp only [LinearMap.coe_mk, AddHom.coe_mk,
      rightCosetCorrection_mul, map_mul, Units.val_mul]
    rw [rightCosetAction_mul]
    simp
    ring

noncomputable def inducedLinearBrauerRepresentation
    {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (θ : H →* BrauerFieldˣ) : FDRep BrauerField G :=
  FDRep.of (inducedLinearBrauerRawRepresentation H θ)

private noncomputable def monomialEnd {I : Type*} [Fintype I] [DecidableEq I]
    (σ : Equiv.Perm I) (w : I → BrauerFieldˣ) :
    Module.End BrauerField (I → BrauerField) where
  toFun f i := (w i : BrauerField) * f (σ i)
  map_add' := by intros; funext; simp [mul_add]
  map_smul' := by intros; funext; dsimp; ring

private noncomputable def cycleWeight {I : Type*} (σ : Equiv.Perm I)
    (w : I → BrauerFieldˣ) (m : ℕ) (i : I) : BrauerFieldˣ :=
  ∏ k ∈ Finset.range m, w ((σ ^ k) i)

private theorem monomialEnd_pow_apply {I : Type*} [Fintype I] [DecidableEq I]
    (σ : Equiv.Perm I) (w : I → BrauerFieldˣ)
    (m : ℕ) (f : I → BrauerField) (i : I) :
    (monomialEnd σ w ^ m) f i =
      (cycleWeight σ w m i : BrauerField) * f ((σ ^ m) i) := by
  induction m generalizing i with
  | zero => simp [cycleWeight]
  | succ m ih =>
      rw [pow_succ']
      change (w i : BrauerField) * ((monomialEnd σ w ^ m) f) (σ i) = _
      rw [ih]
      rw [show (σ ^ (m + 1)) i = (σ ^ m) (σ i) by
        rw [pow_succ']
        simpa only [Equiv.Perm.mul_apply] using
          congrArg (fun τ : Equiv.Perm I => τ i) (Commute.self_pow σ m).eq]
      have hprod :
          (∏ k ∈ Finset.range m, w ((σ ^ k) (σ i))) =
            ∏ k ∈ Finset.range m, w ((σ ^ (k + 1)) i) := by
        apply Finset.prod_congr rfl
        intro k hk
        apply congrArg w
        rw [pow_succ, Equiv.Perm.mul_apply]
      simp only [cycleWeight]
      rw [hprod, Finset.prod_range_succ']
      simp only [pow_zero, Equiv.Perm.one_apply, Units.val_mul]
      ring

private noncomputable def cyclePowEquiv {I : Type*} [Fintype I] [DecidableEq I]
    (σ : Equiv.Perm I) (hcycle : σ.IsCycleOn Set.univ) (i : I) :
    Fin (Fintype.card I) ≃ I := by
  let hcycleInv : (σ⁻¹).IsCycleOn (Finset.univ : Finset I) := by
    simpa using hcycle.inv
  apply Equiv.ofBijective (fun k : Fin (Fintype.card I) => (σ⁻¹ ^ (k : ℕ)) i)
  constructor
  · intro k m hkm
    apply Fin.ext
    exact Nat.ModEq.eq_of_lt_of_lt
      ((hcycleInv.pow_apply_eq_pow_apply (Finset.mem_univ i)).mp hkm)
      k.isLt m.isLt
  · intro y
    obtain ⟨k, hk, hky⟩ := hcycleInv.exists_pow_eq
      (Finset.mem_univ i) (Finset.mem_univ y)
    exact ⟨⟨k, hk⟩, hky⟩


@[simp]
private theorem cyclePowEquiv_apply {I : Type*} [Fintype I] [DecidableEq I]
    (σ : Equiv.Perm I) (hcycle : σ.IsCycleOn Set.univ) (i : I)
    (k : Fin (Fintype.card I)) :
    cyclePowEquiv σ hcycle i k = (σ⁻¹ ^ (k : ℕ)) i :=
  rfl

private theorem monomialEnd_pow_single_eq {I : Type*} [Fintype I] [DecidableEq I]
    (σ : Equiv.Perm I) (w : I → BrauerFieldˣ)
    (hcycle : σ.IsCycleOn Set.univ) (i : I) (k : Fin (Fintype.card I)) :
    (monomialEnd σ w ^ (k : ℕ)) (Pi.single i 1) =
      (cycleWeight σ w (k : ℕ) ((cyclePowEquiv σ hcycle i) k) : BrauerField) •
        (Pi.basisFun BrauerField I) ((cyclePowEquiv σ hcycle i) k) := by
  apply funext
  intro j
  rw [monomialEnd_pow_apply]
  simp only [Pi.basisFun_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hj : j = (cyclePowEquiv σ hcycle i) k
  · subst j
    rw [cyclePowEquiv_apply]
    simp
  · have hne : (σ ^ (k : ℕ)) j ≠ i := by
      intro hji
      have hj' : j = (σ⁻¹ ^ (k : ℕ)) i := by
        have := congrArg (σ ^ (k : ℕ)).symm hji
        rw [show (σ⁻¹ ^ (k : ℕ)) = (σ ^ (k : ℕ))⁻¹ by
          exact inv_pow σ (k : ℕ), Equiv.Perm.inv_def]
        simpa only [Equiv.symm_apply_apply] using this
      exact hj (by rw [cyclePowEquiv_apply]; exact hj')
    have hjsymm : j ≠ (σ ^ (k : ℕ)).symm i := by
      intro hjs
      apply hj
      rw [cyclePowEquiv_apply, inv_pow, Equiv.Perm.inv_def]
      exact hjs
    simp [hne, hjsymm]

private noncomputable def monomialCyclicBasis
    {I : Type*} [Fintype I] [DecidableEq I]
    (σ : Equiv.Perm I) (w : I → BrauerFieldˣ)
    (hcycle : σ.IsCycleOn Set.univ) (i : I) :
    Module.Basis (Fin (Fintype.card I)) BrauerField (I → BrauerField) :=
  ((Pi.basisFun BrauerField I).reindex (cyclePowEquiv σ hcycle i).symm).unitsSMul
    (fun k => cycleWeight σ w (k : ℕ) ((cyclePowEquiv σ hcycle i) k))

private theorem monomialCyclicBasis_apply
    {I : Type*} [Fintype I] [DecidableEq I]
    (σ : Equiv.Perm I) (w : I → BrauerFieldˣ)
    (hcycle : σ.IsCycleOn Set.univ) (i : I) (k : Fin (Fintype.card I)) :
    monomialCyclicBasis σ w hcycle i k =
      (monomialEnd σ w ^ (k : ℕ)) (Pi.single i 1) := by
  rw [monomialCyclicBasis, Module.Basis.unitsSMul_apply,
    Module.Basis.reindex_apply]
  exact (monomialEnd_pow_single_eq σ w hcycle i k).symm


private theorem cycleWeight_card_eq_prod
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (σ : Equiv.Perm I) (w : I → BrauerFieldˣ)
    (hcycle : σ.IsCycleOn Set.univ) (i : I) :
    cycleWeight σ w (Fintype.card I) i = ∏ j, w j := by
  rw [cycleWeight, ← Fin.prod_univ_eq_prod_range]
  let e := cyclePowEquiv (σ⁻¹) hcycle.inv i
  calc
    (∏ k : Fin (Fintype.card I), w ((σ ^ (k : ℕ)) i)) =
        ∏ k : Fin (Fintype.card I), w (e k) := by
          apply Finset.prod_congr rfl
          intro k hk
          congr 2
    _ = ∏ j, w j := Equiv.prod_comp e w

private theorem monomialEnd_pow_card
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (σ : Equiv.Perm I) (w : I → BrauerFieldˣ)
    (hcycle : σ.IsCycleOn Set.univ) :
    monomialEnd σ w ^ Fintype.card I =
      ((∏ j, w j : BrauerFieldˣ) : BrauerField) •
        (LinearMap.id : Module.End BrauerField (I → BrauerField)) := by
  apply LinearMap.ext
  intro f
  funext i
  rw [monomialEnd_pow_apply, cycleWeight_card_eq_prod σ w hcycle i]
  have hcycleFin : σ.IsCycleOn (Finset.univ : Finset I) := by simpa using hcycle
  have hpow : (σ ^ Fintype.card I) i = i := by
    simpa only [Finset.card_univ] using
      hcycleFin.pow_card_apply (Finset.mem_univ i)
  rw [hpow]
  simp

private theorem monomialEnd_charpoly_of_isCycleOn_univ
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (σ : Equiv.Perm I) (w : I → BrauerFieldˣ)
    (hcycle : σ.IsCycleOn Set.univ) :
    (monomialEnd σ w).charpoly =
      Polynomial.X ^ Fintype.card I -
        Polynomial.C (((∏ j, w j : BrauerFieldˣ) : BrauerField)) := by
  let T := monomialEnd σ w
  let c : BrauerField := ((∏ j, w j : BrauerFieldˣ) : BrauerField)
  let p : Polynomial BrauerField := Polynomial.X ^ Fintype.card I - Polynomial.C c
  have hpann : Polynomial.aeval T p = 0 := by
    simp only [p, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    rw [monomialEnd_pow_card σ w hcycle,
      Algebra.algebraMap_eq_smul_one]
    change c • (LinearMap.id : Module.End BrauerField (I → BrauerField)) -
      c • (LinearMap.id : Module.End BrauerField (I → BrauerField)) = 0
    exact sub_self _
  have hminDvd : minpoly BrauerField T ∣ p := minpoly.dvd _ _ hpann
  have hdegree : Fintype.card I ≤ (minpoly BrauerField T).natDegree := by
    by_contra hnot
    have hlt : (minpoly BrauerField T).natDegree < Fintype.card I := by omega
    let B := monomialCyclicBasis σ w hcycle (Classical.arbitrary I)
    have hminzero : Polynomial.aeval T (minpoly BrauerField T) = 0 :=
      minpoly.aeval BrauerField T
    rw [Polynomial.aeval_eq_sum_range' hlt] at hminzero
    have happ := congrArg (fun L : Module.End BrauerField (I → BrauerField) =>
      L (Pi.single (Classical.arbitrary I) 1)) hminzero
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply] at happ
    have hsum :
        (∑ k : Fin (Fintype.card I),
          (minpoly BrauerField T).coeff (k : ℕ) • B k) = 0 := by
      calc
        _ = ∑ k : Fin (Fintype.card I),
            (minpoly BrauerField T).coeff (k : ℕ) •
              (T ^ (k : ℕ)) (Pi.single (Classical.arbitrary I) 1) := by
                apply Finset.sum_congr rfl
                intro k hk
                change _ • monomialCyclicBasis σ w hcycle
                  (Classical.arbitrary I) k = _
                rw [monomialCyclicBasis_apply]
        _ = ∑ k ∈ Finset.range (Fintype.card I),
            (minpoly BrauerField T).coeff k •
              (T ^ k) (Pi.single (Classical.arbitrary I) 1) :=
                Fin.sum_univ_eq_sum_range
                  (fun k : ℕ => (minpoly BrauerField T).coeff k •
                    (T ^ k) (Pi.single (Classical.arbitrary I) 1))
                  (Fintype.card I)
        _ = 0 := happ
    have hcoeff := (Fintype.linearIndependent_iff.mp B.linearIndependent
      (fun k : Fin (Fintype.card I) =>
        (minpoly BrauerField T).coeff (k : ℕ)) hsum)
    let d : Fin (Fintype.card I) :=
      ⟨(minpoly BrauerField T).natDegree, hlt⟩
    have hd := hcoeff d
    have hmonic : (minpoly BrauerField T).Monic :=
      minpoly.monic (Algebra.IsIntegral.isIntegral T)
    have hlead := hmonic.coeff_natDegree
    change (minpoly BrauerField T).coeff
      (minpoly BrauerField T).natDegree = 0 at hd
    rw [hlead] at hd
    exact one_ne_zero hd
  have hpmonic : p.Monic := by
    exact Polynomial.monic_X_pow_sub_C c (Fintype.card_ne_zero)
  have hminmonic : (minpoly BrauerField T).Monic :=
    minpoly.monic (Algebra.IsIntegral.isIntegral T)
  have hmineqp : minpoly BrauerField T = p := by
    symm
    apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le hminmonic hpmonic hminDvd
    simpa [p] using hdegree
  have hminChar := LinearMap.minpoly_dvd_charpoly T
  rw [hmineqp] at hminChar
  have hcharMonic := LinearMap.charpoly_monic T
  have hcharDegree : T.charpoly.natDegree = Fintype.card I := by
    rw [LinearMap.charpoly_natDegree, Module.finrank_pi]
  have hpDegree : p.natDegree = Fintype.card I := by simp [p]
  have := Polynomial.eq_of_monic_of_dvd_of_natDegree_le hpmonic hcharMonic
    hminChar (by omega)
  simpa [T, p, c] using this


private noncomputable def piSubtypeSplit
    {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → Prop) [DecidablePred p] :
    (({i // p i} → BrauerField) × ({i // ¬p i} → BrauerField)) ≃ₗ[BrauerField]
      (I → BrauerField) where
  toFun x i := if hi : p i then x.1 ⟨i, hi⟩ else x.2 ⟨i, hi⟩
  invFun f := (fun i => f i, fun i => f i)
  map_add' := by
    intro x y
    funext i
    by_cases hi : p i <;> simp [hi]
  map_smul' := by
    intro a x
    funext i
    by_cases hi : p i <;> simp [hi]
  left_inv x := by
    apply Prod.ext
    · funext i
      simp [i.property]
    · funext i
      simp [i.property]
  right_inv f := by
    funext i
    by_cases hi : p i <;> simp [hi]

private theorem monomialEnd_split_conj
    {I : Type*} [Fintype I] [DecidableEq I]
    (σ : Equiv.Perm I) (w : I → BrauerFieldˣ)
    (p : I → Prop) [DecidablePred p]
    (hp : ∀ i, p (σ i) ↔ p i) :
    (piSubtypeSplit p).conj
      ((monomialEnd (σ.subtypePerm hp) (fun i => w i)).prodMap
        (monomialEnd (σ.subtypePerm (fun i => not_congr (hp i)))
          (fun i => w i))) = monomialEnd σ w := by
  apply LinearMap.ext
  intro f
  funext i
  by_cases hi : p i
  · simp [LinearEquiv.conj_apply, piSubtypeSplit, monomialEnd, hi]
  · simp [LinearEquiv.conj_apply, piSubtypeSplit, monomialEnd, hi]

private theorem prodMap_pow
    {M N : Type*} [AddCommGroup M] [Module BrauerField M]
    [AddCommGroup N] [Module BrauerField N]
    (f : Module.End BrauerField M) (g : Module.End BrauerField N) (n : ℕ) :
    (f.prodMap g) ^ n = (f ^ n).prodMap (g ^ n) := by
  induction n with
  | zero => simp [LinearMap.prodMap_one]
  | succ n ih =>
      rw [pow_succ', pow_succ', pow_succ', ih, LinearMap.prodMap_mul]

private theorem split_component_pow_eq_one
    {I : Type*} [Fintype I] [DecidableEq I]
    (σ : Equiv.Perm I) (w : I → BrauerFieldˣ)
    (p : I → Prop) [DecidablePred p]
    (hp : ∀ i, p (σ i) ↔ p i) (n : ℕ)
    (hpow : monomialEnd σ w ^ n = 1) :
    monomialEnd (σ.subtypePerm hp) (fun i => w i) ^ n = 1 := by
  let f := monomialEnd (σ.subtypePerm hp) (fun i => w i)
  let g := monomialEnd (σ.subtypePerm (fun i => not_congr (hp i)))
    (fun i : {i // ¬p i} => w i.1)
  let e := piSubtypeSplit p
  have hconj : e.conj (f.prodMap g) = monomialEnd σ w :=
    monomialEnd_split_conj σ w p hp
  have hprod : (f.prodMap g) ^ n = 1 := by
    apply (e.conjAlgEquiv BrauerField).injective
    rw [map_pow, map_one]
    change (e.conj (f.prodMap g)) ^ n = 1
    rw [hconj, hpow]
  rw [prodMap_pow] at hprod
  apply LinearMap.ext
  intro x
  have hx := congrArg (fun L : Module.End BrauerField
      (({i // p i} → BrauerField) × ({i // ¬p i} → BrauerField)) =>
    (L (x, 0)).1) hprod
  simpa [f] using hx


private theorem test_sum_brauerLiftValue_roots_X_pow_sub_C
    (n l : ℕ) (hn : Odd n) (hl : Odd l) (hlpos : 0 < l)
    (c : rootsOfUnity n BrauerField)
    (hroots : ∀ z ∈ (Polynomial.X ^ l -
      Polynomial.C (((c : BrauerFieldˣ) : BrauerField))).roots,
      z ^ n = 1) :
    (((Polynomial.X ^ l -
      Polynomial.C (((c : BrauerFieldˣ) : BrauerField))).roots.map
        (brauerLiftValue ⟨n, hn⟩)).sum) =
      if l = 1 then ((brauerLift n hn c : ℂˣ) : ℂ) else 0 := by
  classical
  let p : Polynomial BrauerField := Polynomial.X ^ l -
    Polynomial.C (((c : BrauerFieldˣ) : BrauerField))
  let liftRoot (z : BrauerField) (hz : z ∈ p.roots) :
      rootsOfUnity n BrauerField := by
    have hzpow : z ^ n = 1 := hroots z hz
    have hzne : z ≠ 0 := by
      intro hzero
      rw [hzero] at hzpow
      simp [hn.pos.ne'] at hzpow
    exact ⟨Units.mk0 z hzne, by
      apply Units.ext
      simpa using hzpow⟩
  let f : BrauerField → ℂ := fun z =>
    if hz : z ∈ p.roots then
      ((brauerLift n hn (liftRoot z hz) : ℂˣ) : ℂ)
    else 0
  have hf (z : BrauerField) (hz : z ∈ p.roots) :
      f z = brauerLiftValue ⟨n, hn⟩ z := by
    dsimp only [f]
    rw [dif_pos hz]
    have hzval : (((liftRoot z hz : rootsOfUnity n BrauerField) :
        BrauerFieldˣ) : BrauerField) = z := rfl
    conv_rhs => rw [← hzval]
    exact (brauerLiftValue_of_root ⟨n, hn⟩ (liftRoot z hz)).symm
  let d : ℂ := ((brauerLift n hn c : ℂˣ) : ℂ)
  let q : Polynomial ℂ := Polynomial.X ^ l - Polynomial.C d
  have hpsep : p.Separable := by
    apply Polynomial.separable_X_pow_sub_C
    · exact (CharP.cast_eq_zero_iff BrauerField 2 l).not.mpr hl.not_two_dvd_nat
    · exact (c : BrauerFieldˣ).ne_zero
  have hqsep : q.Separable := by
    apply Polynomial.separable_X_pow_sub_C
    · exact_mod_cast hlpos.ne'
    · exact (brauerLift n hn c).ne_zero
  have hpNodup : p.roots.Nodup := Polynomial.nodup_roots hpsep
  have hqNodup : q.roots.Nodup := Polynomial.nodup_roots hqsep
  have hfInj : ∀ x ∈ p.roots, ∀ y ∈ p.roots, f x = f y → x = y := by
    intro x hx y hy hxy
    rw [hf x hx, hf y hy] at hxy
    rw [show x = (((liftRoot x hx : rootsOfUnity n BrauerField) :
      BrauerFieldˣ) : BrauerField) by rfl,
      show y = (((liftRoot y hy : rootsOfUnity n BrauerField) :
      BrauerFieldˣ) : BrauerField) by rfl,
      brauerLiftValue_of_root, brauerLiftValue_of_root] at hxy
    have hroot : liftRoot x hx = liftRoot y hy := by
      apply brauerLift_injective n hn
      apply Units.ext
      exact hxy
    exact congrArg (fun z : rootsOfUnity n BrauerField =>
      ((z : BrauerFieldˣ) : BrauerField)) hroot
  have hmapNodup : (p.roots.map f).Nodup := hpNodup.map_on hfInj
  have hmapSub : p.roots.map f ⊆ q.roots := by
    intro z hz
    rw [Multiset.mem_map] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    have hpx : x ^ l = ((c : BrauerFieldˣ) : BrauerField) := by
      have := (Polynomial.mem_roots
        (Polynomial.X_pow_sub_C_ne_zero hlpos
          (((c : BrauerFieldˣ) : BrauerField)))).mp hx
      exact sub_eq_zero.mp (by simpa [p, Polynomial.IsRoot.def] using this)
    have hrootpow : (liftRoot x hx) ^ l = c := by
      apply Subtype.ext
      apply Units.ext
      exact hpx
    apply (Polynomial.mem_roots
      (Polynomial.X_pow_sub_C_ne_zero hlpos d)).mpr
    rw [Polynomial.IsRoot.def]
    rw [hf x hx]
    rw [show x = (((liftRoot x hx : rootsOfUnity n BrauerField) :
      BrauerFieldˣ) : BrauerField) by rfl, brauerLiftValue_of_root]
    simp only [Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    change (((brauerLift n hn (liftRoot x hx) : ℂˣ) : ℂ) ^ l) - d = 0
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hrootpow]
    simp [d]
  have hmapLe : p.roots.map f ≤ q.roots :=
    (Multiset.le_iff_subset hmapNodup).mpr hmapSub
  have hpCard : p.roots.card = l := by
    rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]
    exact Polynomial.natDegree_X_pow_sub_C _
  have hqCard : q.roots.card = l := by
    rw [← (IsAlgClosed.splits q).natDegree_eq_card_roots]
    exact Polynomial.natDegree_X_pow_sub_C _
  have hmaps : p.roots.map f = q.roots := by
    apply Multiset.eq_of_le_of_card_le hmapLe
    simp [hpCard, hqCard]
  have hsum : q.roots.sum = if l = 1 then d else 0 := by
    have hnext := (IsAlgClosed.splits q).nextCoeff_eq_neg_sum_roots_of_monic
      (Polynomial.monic_X_pow_sub_C d hlpos.ne')
    by_cases hl1 : l = 1
    · simp only [q, hl1, pow_one, Polynomial.roots_X_sub_C,
        Multiset.sum_singleton, if_true]
    · have hl2 : 2 ≤ l := by omega
      have hnextZero : q.nextCoeff = 0 := by
        rw [Polynomial.nextCoeff_eq_zero]
        right
        constructor
        · simpa [q] using hlpos
        · have hsubne : l - 1 ≠ l := by omega
          have hsubpos : l - 1 ≠ 0 := by omega
          simp [q, hsubne, hsubpos, Polynomial.coeff_C]
      rw [hnextZero] at hnext
      have hsumzero : q.roots.sum = 0 := neg_eq_zero.mp hnext.symm
      simp [hl1, hsumzero]
  have hmapsf : p.roots.map (brauerLiftValue ⟨n, hn⟩) =
      p.roots.map f :=
    Multiset.map_congr rfl fun z hz => (hf z hz).symm
  rw [← hsum, ← hmaps, ← hmapsf]


private theorem root_pow_eq_one_of_end_pow_eq_one
    {V : Type*} [AddCommGroup V] [Module BrauerField V]
    [Module.Finite BrauerField V] [Module.Free BrauerField V]
    (T : Module.End BrauerField V) (n : ℕ) (hpow : T ^ n = 1)
    (z : BrauerField) (hz : z ∈ T.charpoly.roots) : z ^ n = 1 := by
  have hroot : T.charpoly.IsRoot z :=
    (Polynomial.mem_roots (LinearMap.charpoly_monic T).ne_zero).mp hz
  have heigen : T.HasEigenvalue z :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).2 hroot
  obtain ⟨v, hv⟩ := heigen.exists_hasEigenvector
  have hvpow : (T ^ n) v = z ^ n • v := hv.pow_apply n
  have hveq : v = z ^ n • v := by simpa [hpow] using hvpow
  have hsmul : (1 - z ^ n) • v = 0 := by
    rw [sub_smul, one_smul, ← hveq, sub_self]
  rcases smul_eq_zero.mp hsmul with hzero | hzero
  · exact (sub_eq_zero.mp hzero).symm
  · exact (hv.2 hzero).elim

private theorem monomialCycle_brauer_sum
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (n : ℕ) (hn : Odd n) (σ : Equiv.Perm I) (w : I → BrauerFieldˣ)
    (hcycle : σ.IsCycleOn Set.univ) (hσpow : σ ^ n = 1)
    (hpow : monomialEnd σ w ^ n = 1) :
    (((monomialEnd σ w).charpoly.roots.map
      (brauerLiftValue ⟨n, hn⟩)).sum) =
      if Fintype.card I = 1 then
        brauerLiftValue ⟨n, hn⟩
          (((∏ i, w i : BrauerFieldˣ) : BrauerField))
      else 0 := by
  let l := Fintype.card I
  have hlDvd : l ∣ n := by
    let i := Classical.arbitrary I
    have hcycleFin : σ.IsCycleOn (Finset.univ : Finset I) := by simpa using hcycle
    apply (hcycleFin.pow_apply_eq (Finset.mem_univ i)).mp
    simpa [l] using DFunLike.congr_fun hσpow i
  have hlOdd : Odd l := Odd.of_dvd_nat hn hlDvd
  let c : rootsOfUnity n BrauerField :=
    ⟨∏ i, w i, by
      change (∏ i, w i) ^ n = 1
      have hchar := monomialEnd_charpoly_of_isCycleOn_univ σ w hcycle
      let p : Polynomial BrauerField := Polynomial.X ^ l -
        Polynomial.C (((∏ i, w i : BrauerFieldˣ) : BrauerField))
      have hpCard : p.roots.card = l := by
        rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]
        exact Polynomial.natDegree_X_pow_sub_C _
      have hpNe : p.roots ≠ 0 := Multiset.card_pos.mp (by
        rw [hpCard]
        exact Fintype.card_pos)
      obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hpNe
      have hzpow : z ^ n = 1 := by
        apply root_pow_eq_one_of_end_pow_eq_one (monomialEnd σ w) n hpow z
        rw [hchar]
        simpa [p, l] using hz
      have hzl : z ^ l =
          ((∏ i, w i : BrauerFieldˣ) : BrauerField) := by
        have hzroot := (Polynomial.mem_roots
          (Polynomial.X_pow_sub_C_ne_zero (show 0 < l by
            exact Fintype.card_pos)
            (((∏ i, w i : BrauerFieldˣ) : BrauerField)))).mp
              (by simpa [p] using hz)
        rw [Polynomial.IsRoot.def] at hzroot
        simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C] at hzroot
        exact sub_eq_zero.mp hzroot
      apply Units.ext
      change (((∏ i, w i : BrauerFieldˣ) : BrauerField) ^ n) = 1
      rw [← hzl, ← pow_mul, mul_comm, pow_mul, hzpow, one_pow]⟩
  rw [monomialEnd_charpoly_of_isCycleOn_univ σ w hcycle]
  have hroots : ∀ z ∈ (Polynomial.X ^ l -
      Polynomial.C (((c : BrauerFieldˣ) : BrauerField))).roots,
      z ^ n = 1 := by
    intro z hz
    apply root_pow_eq_one_of_end_pow_eq_one (monomialEnd σ w) n hpow z
    rw [monomialEnd_charpoly_of_isCycleOn_univ σ w hcycle]
    simpa [c, l] using hz
  have hsum := test_sum_brauerLiftValue_roots_X_pow_sub_C
    n l hn hlOdd Fintype.card_pos c hroots
  have hcval : brauerLiftValue ⟨n, hn⟩
      (((∏ i, w i : BrauerFieldˣ) : BrauerField)) =
      ((brauerLift n hn c : ℂˣ) : ℂ) := by
    rw [show (((∏ i, w i : BrauerFieldˣ) : BrauerField)) =
      ((c : BrauerFieldˣ) : BrauerField) by rfl,
      brauerLiftValue_of_root]
    rfl
  rw [hcval]
  simpa [l, c] using hsum


private theorem cycle_fixed_sum
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (n : ℕ) (hn : Odd n) (σ : Equiv.Perm I) (w : I → BrauerFieldˣ)
    (hcycle : σ.IsCycleOn Set.univ) :
    (if Fintype.card I = 1 then
      brauerLiftValue ⟨n, hn⟩ (((∏ i, w i : BrauerFieldˣ) : BrauerField))
    else 0) =
      ∑ i, if σ i = i then
        brauerLiftValue ⟨n, hn⟩ ((w i : BrauerFieldˣ) : BrauerField)
      else 0 := by
  classical
  by_cases hcard : Fintype.card I = 1
  · obtain ⟨a, ha⟩ := Fintype.card_eq_one_iff.mp hcard
    have huniv : (Finset.univ : Finset I) = {a} := by
      ext x
      simp [ha x]
    have hfix : σ a = a := ha (σ a)
    simp only [hcard, if_pos]
    rw [show (∏ i, w i) = w a by rw [huniv]; simp,
      show (∑ i, if σ i = i then
          brauerLiftValue ⟨n, hn⟩ ((w i : BrauerFieldˣ) : BrauerField)
        else 0) = brauerLiftValue ⟨n, hn⟩
          ((w a : BrauerFieldˣ) : BrauerField) by rw [huniv]; simp [hfix]]
  · have hcardgt : 1 < Fintype.card I := by
      have := Fintype.card_pos (α := I)
      omega
    letI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp hcardgt
    simp [hcard, hcycle.apply_ne Set.nontrivial_univ]


private theorem monomial_brauer_sum
    {I : Type*} [Fintype I] [DecidableEq I]
    (n : ℕ) (hn : Odd n) (σ : Equiv.Perm I) (w : I → BrauerFieldˣ)
    (hσpow : σ ^ n = 1) (hpow : monomialEnd σ w ^ n = 1) :
    (((monomialEnd σ w).charpoly.roots.map
      (brauerLiftValue ⟨n, hn⟩)).sum) =
      ∑ i, if σ i = i then
        brauerLiftValue ⟨n, hn⟩ ((w i : BrauerFieldˣ) : BrauerField)
      else 0 := by
  classical
  generalize hm : Fintype.card I = m
  revert I
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      intro I instFintype instDecidable σ w hσpow hpow hm
      letI : Fintype I := instFintype
      letI : DecidableEq I := instDecidable
      cases isEmpty_or_nonempty I with
      | inl hempty =>
          letI : IsEmpty I := hempty
          have hzero : monomialEnd σ w = 0 := by
            apply LinearMap.ext
            intro f
            funext i
            exact isEmptyElim i
          rw [hzero, LinearMap.charpoly_zero, Module.finrank_pi]
          simp
      | inr hnonempty =>
          letI : Nonempty I := hnonempty
          let a := Classical.arbitrary I
          have split_for_cycle
              (p : I → Prop) [DecidablePred p]
              (hp : ∀ i, p (σ i) ↔ p i)
              (hpNonempty : Nonempty {i // p i})
              (hcycle : (σ.subtypePerm hp).IsCycleOn Set.univ) :
              (((monomialEnd σ w).charpoly.roots.map
                (brauerLiftValue ⟨n, hn⟩)).sum) =
                ∑ i, if σ i = i then
                  brauerLiftValue ⟨n, hn⟩ ((w i : BrauerFieldˣ) : BrauerField)
                else 0 := by
            let σp := σ.subtypePerm hp
            let wp : {i // p i} → BrauerFieldˣ := fun i => w i
            let σc : Equiv.Perm {i // ¬p i} :=
              σ.subtypePerm (fun i => not_congr (hp i))
            let wc : {i // ¬p i} → BrauerFieldˣ := fun i => w i
            let Tp := monomialEnd σp wp
            let Tc := monomialEnd σc wc
            let e := piSubtypeSplit p
            have hconj : e.conj (Tp.prodMap Tc) = monomialEnd σ w :=
              monomialEnd_split_conj σ w p hp
            have hchar : (monomialEnd σ w).charpoly = Tp.charpoly * Tc.charpoly := by
              rw [← hconj, e.charpoly_conj, LinearMap.charpoly_prodMap]
            have hσpPow : σp ^ n = 1 := by
              change (σ.subtypePerm hp) ^ n = 1
              rw [Equiv.Perm.subtypePerm_pow]
              apply Equiv.ext
              intro i
              apply Subtype.ext
              exact DFunLike.congr_fun hσpow i.1
            have hσcPow : σc ^ n = 1 := by
              change (σ.subtypePerm (fun i => not_congr (hp i))) ^ n = 1
              rw [Equiv.Perm.subtypePerm_pow]
              apply Equiv.ext
              intro i
              apply Subtype.ext
              exact DFunLike.congr_fun hσpow i.1
            have hTpPow : Tp ^ n = 1 :=
              split_component_pow_eq_one σ w p hp n hpow
            have hTcPow : Tc ^ n = 1 :=
              split_component_pow_eq_one σ w (fun i => ¬p i)
                (fun i => not_congr (hp i)) n hpow
            have hcycleSum := monomialCycle_brauer_sum n hn σp wp hcycle
              hσpPow hTpPow
            rw [cycle_fixed_sum n hn σp wp hcycle] at hcycleSum
            have hpCardPos : 0 < Fintype.card {i // p i} :=
              Fintype.card_pos
            have hcCardLt : Fintype.card {i // ¬p i} < m := by
              calc
                Fintype.card {i // ¬p i} =
                    Fintype.card I - Fintype.card {i // p i} :=
                  Fintype.card_subtype_compl p
                _ < Fintype.card I := Nat.sub_lt Fintype.card_pos hpCardPos
                _ = m := hm
            have hcompSum := ih _ hcCardLt σc wc hσcPow hTcPow rfl
            rw [hchar, Polynomial.roots_mul, Multiset.map_add, Multiset.sum_add,
              hcycleSum, hcompSum]
            · symm
              calc
                (∑ i, if σ i = i then
                    brauerLiftValue ⟨n, hn⟩ ((w i : BrauerFieldˣ) : BrauerField)
                  else 0) =
                    (∑ i ∈ Finset.univ.filter p, if σ i = i then
                      brauerLiftValue ⟨n, hn⟩ ((w i : BrauerFieldˣ) : BrauerField)
                    else 0) +
                    (∑ i ∈ Finset.univ.filter (fun i => ¬p i), if σ i = i then
                      brauerLiftValue ⟨n, hn⟩ ((w i : BrauerFieldˣ) : BrauerField)
                    else 0) :=
                      (Finset.sum_filter_add_sum_filter_not Finset.univ p _).symm
                _ = (∑ i : {i // p i}, if σp i = i then
                      brauerLiftValue ⟨n, hn⟩ ((wp i : BrauerFieldˣ) : BrauerField)
                    else 0) +
                    ∑ i : {i // ¬p i}, if σc i = i then
                      brauerLiftValue ⟨n, hn⟩ ((wc i : BrauerFieldˣ) : BrauerField)
                    else 0 := by
                      congr 1
                      · rw [Finset.sum_subtype (p := p)
                          (Finset.univ.filter p) (by simp)]
                        apply Finset.sum_congr rfl
                        intro i hi
                        by_cases hσi : σ i.1 = i.1
                        · have hσpi : σp i = i := Subtype.ext hσi
                          rw [if_pos hσi, if_pos hσpi]
                        · have hσpi : σp i ≠ i := fun h =>
                            hσi (congrArg Subtype.val h)
                          rw [if_neg hσi, if_neg hσpi]
                      · rw [Finset.sum_subtype
                          (p := fun i => ¬p i)
                          (Finset.univ.filter (fun i => ¬p i)) (by simp)]
                        apply Finset.sum_congr rfl
                        intro i hi
                        by_cases hσi : σ i.1 = i.1
                        · have hσci : σc i = i := Subtype.ext hσi
                          rw [if_pos hσi, if_pos hσci]
                        · have hσci : σc i ≠ i := fun h =>
                            hσi (congrArg Subtype.val h)
                          rw [if_neg hσi, if_neg hσci]
            · exact mul_ne_zero (LinearMap.charpoly_monic Tp).ne_zero
                (LinearMap.charpoly_monic Tc).ne_zero
          by_cases hfix : σ a = a
          · let p : I → Prop := fun i => i = a
            have hp : ∀ i, p (σ i) ↔ p i := by
              intro i
              constructor
              · intro hi
                apply σ.injective
                simp [p, hi, hfix]
              · intro hi
                simp [p, hi, hfix]
            have hpNonempty : Nonempty {i // p i} := ⟨⟨a, rfl⟩⟩
            haveI : Subsingleton {i // p i} :=
              ⟨fun x y => Subtype.ext (x.property.trans y.property.symm)⟩
            exact split_for_cycle p hp hpNonempty
              (Equiv.Perm.isCycleOn_of_subsingleton _ _)
          · let p : I → Prop := fun i => i ∈ (σ.cycleOf a).support
            have hcycleSet := Equiv.Perm.isCycleOn_support_cycleOf σ a
            have hp : ∀ i, p (σ i) ↔ p i := fun i => hcycleSet.apply_mem_iff
            have hpNonempty : Nonempty {i // p i} := by
              exact ⟨⟨a, (Equiv.Perm.mem_support_cycleOf_iff' hfix).2
                (Equiv.Perm.SameCycle.refl σ a)⟩⟩
            exact split_for_cycle p hp hpNonempty hcycleSet.subtypePerm

private noncomputable def rightCosetPermutation
    {G : Type*} [Group G] [Finite G] (H : Subgroup G) (g : G) :
    Equiv.Perm (Fin (rightCosetCoordinateCount H)) where
  toFun i := rightCosetCoordinateEquiv H
    (rightCosetAction H ((rightCosetCoordinateEquiv H).symm i) g)
  invFun i := rightCosetCoordinateEquiv H
    (rightCosetAction H ((rightCosetCoordinateEquiv H).symm i) g⁻¹)
  left_inv i := by
    change rightCosetCoordinateEquiv H
      (rightCosetAction H
        ((rightCosetCoordinateEquiv H).symm
          (rightCosetCoordinateEquiv H
            (rightCosetAction H ((rightCosetCoordinateEquiv H).symm i) g)))
        g⁻¹) = i
    rw [Equiv.symm_apply_apply]
    rw [← rightCosetAction_mul]
    simp
  right_inv i := by
    change rightCosetCoordinateEquiv H
      (rightCosetAction H
        ((rightCosetCoordinateEquiv H).symm
          (rightCosetCoordinateEquiv H
            (rightCosetAction H ((rightCosetCoordinateEquiv H).symm i) g⁻¹)))
        g) = i
    rw [Equiv.symm_apply_apply]
    rw [← rightCosetAction_mul]
    simp

private theorem rightCosetPermutation_pow_apply
    {G : Type*} [Group G] [Finite G] (H : Subgroup G) (g : G)
    (n : ℕ) (i : Fin (rightCosetCoordinateCount H)) :
    (rightCosetPermutation H g ^ n) i =
      rightCosetCoordinateEquiv H
        (rightCosetAction H ((rightCosetCoordinateEquiv H).symm i) (g ^ n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      simp only [rightCosetPermutation, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
      rw [← rightCosetAction_mul, pow_succ']
      exact congrArg (fun x ↦ rightCosetCoordinateEquiv H
        (rightCosetAction H ((rightCosetCoordinateEquiv H).symm i) x))
        (Commute.self_pow g n).eq.symm

private noncomputable def rightCosetWeight
    {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (θ : H →* BrauerFieldˣ) (g : G) :
    Fin (rightCosetCoordinateCount H) → BrauerFieldˣ :=
  fun i ↦ θ (rightCosetCorrection H ((rightCosetCoordinateEquiv H).symm i) g)

private theorem inducedLinearBrauerRawRepresentation_apply
    {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (θ : H →* BrauerFieldˣ) (g : G) :
    inducedLinearBrauerRawRepresentation H θ g =
      monomialEnd (rightCosetPermutation H g) (rightCosetWeight H θ g) :=
  rfl

private theorem rightCosetPermutation_pow_orderOf
    {G : Type*} [Group G] [Finite G] (H : Subgroup G) (g : G) :
    rightCosetPermutation H g ^ orderOf g = 1 := by
  apply Equiv.ext
  intro i
  rw [rightCosetPermutation_pow_apply, pow_orderOf_eq_one]
  simp

private theorem inducedLinearBrauerRawRepresentation_pow_orderOf
    {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (θ : H →* BrauerFieldˣ) (g : G) :
    (inducedLinearBrauerRawRepresentation H θ g) ^ orderOf g = 1 := by
  rw [← map_pow, pow_orderOf_eq_one, map_one]

theorem inducedLinearBrauerRepresentation_character
    {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (θ : H →* BrauerFieldˣ) (g : TwoRegularElements G) :
    brauerCharacter (inducedLinearBrauerRepresentation H θ) g =
      ∑ i : Fin (rightCosetCoordinateCount H),
        if rightCosetPermutation H (g : G) i = i then
          brauerLiftValue (twoRegularOrder g)
            ((rightCosetWeight H θ (g : G) i : BrauerFieldˣ) : BrauerField)
        else 0 := by
  rw [brauerCharacter, modularEigenvalues]
  change ((inducedLinearBrauerRawRepresentation H θ (g : G)).charpoly.roots.map
    (brauerLiftValue (twoRegularOrder g))).sum = _
  rw [inducedLinearBrauerRawRepresentation_apply]
  exact monomial_brauer_sum (orderOf (g : G)) g.property
    (rightCosetPermutation H (g : G)) (rightCosetWeight H θ (g : G))
    (rightCosetPermutation_pow_orderOf H (g : G))
    (inducedLinearBrauerRawRepresentation_apply H θ (g : G) ▸
      inducedLinearBrauerRawRepresentation_pow_orderOf H θ (g : G))

private noncomputable def linearBrauerCharacterEquiv
    {H : Type*} [Group H] [Finite H] [IsCyclic H]
    (hodd : Odd (Nat.card H)) : (H →* BrauerFieldˣ) ≃* H := by
  letI : CommGroup H := inferInstance
  letI : NeZero (Monoid.exponent H : ZMod 2) :=
    ⟨ZMod.natCast_ne_zero_iff_odd.mpr
      (Odd.of_dvd_nat hodd Group.exponent_dvd_nat_card)⟩
  exact (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity
    H BrauerField).some

private noncomputable def liftedEvaluationBasis
    {H : Type*} [Group H] [Finite H] [IsCyclic H]
    (hodd : Odd (Nat.card H)) :
    Module.Basis (H →* BrauerFieldˣ) ℂ (H → ℂ) := by
  letI : Fintype H := Fintype.ofFinite H
  letI : Fintype (H →* BrauerFieldˣ) :=
    Fintype.ofEquiv H (linearBrauerCharacterEquiv hodd).symm.toEquiv
  let family : (H →* BrauerFieldˣ) → H → ℂ :=
    fun θ x ↦ ((liftedEvaluation hodd x θ : ℂˣ) : ℂ)
  apply basisOfLinearIndependentOfCardEqFinrank
    (liftedEvaluation_rows_linearIndependent hodd)
  calc
    Fintype.card (H →* BrauerFieldˣ) = Fintype.card H :=
      Fintype.card_congr (linearBrauerCharacterEquiv hodd).toEquiv
    _ = Module.finrank ℂ (H → ℂ) :=
      (Module.finrank_fintype_fun_eq_card ℂ).symm

@[simp]
private theorem liftedEvaluationBasis_apply
    {H : Type*} [Group H] [Finite H] [IsCyclic H]
    (hodd : Odd (Nat.card H)) (θ : H →* BrauerFieldˣ) (x : H) :
    liftedEvaluationBasis hodd θ x =
      ((liftedEvaluation hodd x θ : ℂˣ) : ℂ) := by
  letI : Fintype H := Fintype.ofFinite H
  letI : Fintype (H →* BrauerFieldˣ) :=
    Fintype.ofEquiv H (linearBrauerCharacterEquiv hodd).symm.toEquiv
  change (liftedEvaluationBasis hodd :
    (H →* BrauerFieldˣ) → H → ℂ) θ x = _
  rw [liftedEvaluationBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

private theorem liftedEvaluation_sum_repr_apply
    {H : Type*} [Group H] [Finite H] [IsCyclic H]
    (hodd : Odd (Nat.card H)) (f : H → ℂ) (x : H) :
    ((liftedEvaluationBasis hodd).repr f).sum (fun θ c ↦
      c * ((liftedEvaluation hodd x θ : ℂˣ) : ℂ)) = f x := by
  letI : Fintype H := Fintype.ofFinite H
  letI : Fintype (H →* BrauerFieldˣ) :=
    Fintype.ofEquiv H (linearBrauerCharacterEquiv hodd).symm.toEquiv
  have hrepr := congrFun ((liftedEvaluationBasis hodd).sum_repr f) x
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simpa [smul_eq_mul] using hrepr

private theorem brauerLiftValue_monoidHom_eq_liftedEvaluation
    {H : Type*} [Group H] [Finite H] (hodd : Odd (Nat.card H))
    (θ : H →* BrauerFieldˣ) (x : H) :
    brauerLiftValue ⟨orderOf x, odd_orderOf_of_odd_card hodd x⟩
        ((θ x : BrauerFieldˣ) : BrauerField) =
      ((liftedEvaluation hodd x θ : ℂˣ) : ℂ) := by
  rw [show ((θ x : BrauerFieldˣ) : BrauerField) =
      (((monoidHomValueRoot θ x : rootsOfUnity (orderOf x) BrauerField) :
        BrauerFieldˣ) : BrauerField) by rfl,
    brauerLiftValue_of_root]
  rfl

private theorem odd_natCard_zpowers
    {G : Type*} [Group G] [Finite G] (g : TwoRegularElements G) :
    Odd (Nat.card (Subgroup.zpowers (g : G))) := by
  rw [Nat.card_zpowers]
  exact g.property

private noncomputable def cyclicConjugacyIndicator
    {G : Type*} [Group G] [Finite G] (g : TwoRegularElements G) :
    Subgroup.zpowers (g : G) → ℂ := by
  classical
  exact fun y ↦ if IsConj (y : G) (g : G) then 1 else 0

private noncomputable def cyclicConjugacyCoefficients
    {G : Type*} [Group G] [Finite G] (g : TwoRegularElements G) :
    (Subgroup.zpowers (g : G) →* BrauerFieldˣ) →₀ ℂ :=
  (liftedEvaluationBasis (odd_natCard_zpowers g)).repr
    (cyclicConjugacyIndicator g)

private noncomputable def inducedConjugacyIndicatorCombination
    {G : Type*} [Group G] [Finite G] (g : TwoRegularElements G) :
    BrauerClassFunctions G :=
  ∑ θ ∈ (cyclicConjugacyCoefficients g).support,
    cyclicConjugacyCoefficients g θ •
      brauerClassFunctionOfRep
        (inducedLinearBrauerRepresentation (Subgroup.zpowers (g : G)) θ)

private theorem inducedConjugacyIndicatorCombination_mem_span
    {G : Type*} [Group G] [Finite G] (g : TwoRegularElements G) :
    inducedConjugacyIndicatorCombination g ∈
      Submodule.span ℂ (Set.range (brauerIrrepClassFunction (G := G))) := by
  classical
  unfold inducedConjugacyIndicatorCombination
  apply Submodule.sum_smul_mem
  intro θ hθ
  exact brauerClassFunctionOfRep_mem_span _

private theorem rightCosetCorrection_isConj_of_fixed
    {G : Type*} [Group G] [Finite G] (H : Subgroup G) (x : G)
    (i : Fin (rightCosetCoordinateCount H))
    (hfix : rightCosetPermutation H x i = i) :
    IsConj
      ((rightCosetCorrection H ((rightCosetCoordinateEquiv H).symm i) x : H) : G)
      x := by
  let q := (rightCosetCoordinateEquiv H).symm i
  have haction : rightCosetAction H q x = q := by
    apply (rightCosetCoordinateEquiv H).injective
    simpa [q, rightCosetPermutation] using hfix
  change IsConj
    (Quotient.out q * x * (Quotient.out (rightCosetAction H q x))⁻¹) x
  rw [haction]
  exact (isConj_iff.mpr ⟨Quotient.out q, rfl⟩).symm

private theorem rightCosetWeight_brauerLiftValue_eq_liftedEvaluation
    {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (hodd : Odd (Nat.card H)) (θ : H →* BrauerFieldˣ)
    (g : TwoRegularElements G) (i : Fin (rightCosetCoordinateCount H))
    (hfix : rightCosetPermutation H (g : G) i = i) :
    brauerLiftValue (twoRegularOrder g)
        ((rightCosetWeight H θ (g : G) i : BrauerFieldˣ) : BrauerField) =
      ((liftedEvaluation hodd
        (rightCosetCorrection H ((rightCosetCoordinateEquiv H).symm i) (g : G)) θ :
          ℂˣ) : ℂ) := by
  let y := rightCosetCorrection H
    ((rightCosetCoordinateEquiv H).symm i) (g : G)
  have hyconj := rightCosetCorrection_isConj_of_fixed H (g : G) i hfix
  obtain ⟨a, ha⟩ := isConj_iff.mp hyconj
  have horder : orderOf (y : G) = orderOf (g : G) := by
    rw [← ha]
    exact (SemiconjBy.conj_mk a (y : G)).orderOf_eq a
  have hoddOrder : Odd (orderOf y) := odd_orderOf_of_odd_card hodd y
  have hindex : twoRegularOrder g = (⟨orderOf y, hoddOrder⟩ : OddOrder) := by
    apply Subtype.ext
    exact horder.symm.trans (Subgroup.orderOf_coe y)
  change brauerLiftValue (twoRegularOrder g)
      ((θ y : BrauerFieldˣ) : BrauerField) = _
  rw [hindex]
  exact brauerLiftValue_monoidHom_eq_liftedEvaluation hodd θ y

private theorem inducedConjugacyIndicatorCombination_apply
    {G : Type*} [Group G] [Finite G]
    (g x : TwoRegularElements G) :
    (inducedConjugacyIndicatorCombination g).1 x =
      ∑ i : Fin (rightCosetCoordinateCount (Subgroup.zpowers (g : G))),
        if rightCosetPermutation (Subgroup.zpowers (g : G)) (x : G) i = i then
          cyclicConjugacyIndicator g
            (rightCosetCorrection (Subgroup.zpowers (g : G))
              ((rightCosetCoordinateEquiv (Subgroup.zpowers (g : G))).symm i)
              (x : G))
        else 0 := by
  classical
  change (∑ θ ∈ (cyclicConjugacyCoefficients g).support,
    cyclicConjugacyCoefficients g θ •
      brauerClassFunctionOfRep
        (inducedLinearBrauerRepresentation (Subgroup.zpowers (g : G)) θ)).1 x = _
  rw [Submodule.coe_sum]
  simp only [Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
    smul_eq_mul, brauerClassFunctionOfRep]
  simp_rw [inducedLinearBrauerRepresentation_character, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hfix :
      rightCosetPermutation (Subgroup.zpowers (g : G)) (x : G) i = i
  · simp only [hfix, if_true]
    simp_rw [rightCosetWeight_brauerLiftValue_eq_liftedEvaluation
      (Subgroup.zpowers (g : G)) (odd_natCard_zpowers g) _ x i hfix]
    exact liftedEvaluation_sum_repr_apply (odd_natCard_zpowers g)
      (cyclicConjugacyIndicator g)
      (rightCosetCorrection (Subgroup.zpowers (g : G))
        ((rightCosetCoordinateEquiv (Subgroup.zpowers (g : G))).symm i)
        (x : G))
  · simp [hfix]

private noncomputable def rightCosetFixedCoordinateCount
    {G : Type*} [Group G] [Finite G] (H : Subgroup G) (x : G) : ℕ :=
  (Finset.univ.filter fun i : Fin (rightCosetCoordinateCount H) ↦
    rightCosetPermutation H x i = i).card

private theorem cyclicConjugacyIndicator_correction_of_fixed
    {G : Type*} [Group G] [Finite G]
    (g x : TwoRegularElements G)
    (i : Fin (rightCosetCoordinateCount (Subgroup.zpowers (g : G))))
    (hfix : rightCosetPermutation (Subgroup.zpowers (g : G)) (x : G) i = i) :
    cyclicConjugacyIndicator g
        (rightCosetCorrection (Subgroup.zpowers (g : G))
          ((rightCosetCoordinateEquiv (Subgroup.zpowers (g : G))).symm i)
          (x : G)) =
      if IsConj (x : G) (g : G) then 1 else 0 := by
  classical
  let y := rightCosetCorrection (Subgroup.zpowers (g : G))
    ((rightCosetCoordinateEquiv (Subgroup.zpowers (g : G))).symm i) (x : G)
  have hyx : IsConj (y : G) (x : G) :=
    rightCosetCorrection_isConj_of_fixed (Subgroup.zpowers (g : G))
      (x : G) i hfix
  by_cases hxg : IsConj (x : G) (g : G)
  · have hyg : IsConj (y : G) (g : G) := hyx.trans hxg
    change (if IsConj (y : G) (g : G) then 1 else 0) =
      if IsConj (x : G) (g : G) then 1 else 0
    rw [if_pos hyg, if_pos hxg]
  · have hyg : ¬IsConj (y : G) (g : G) := fun h ↦
      hxg (hyx.symm.trans h)
    change (if IsConj (y : G) (g : G) then 1 else 0) =
      if IsConj (x : G) (g : G) then 1 else 0
    rw [if_neg hyg, if_neg hxg]

private theorem inducedConjugacyIndicatorCombination_apply_eq_if
    {G : Type*} [Group G] [Finite G]
    (g x : TwoRegularElements G) :
    (inducedConjugacyIndicatorCombination g).1 x =
      if IsConj (x : G) (g : G) then
        (rightCosetFixedCoordinateCount (Subgroup.zpowers (g : G)) (x : G) : ℂ)
      else 0 := by
  classical
  rw [inducedConjugacyIndicatorCombination_apply]
  by_cases hxg : IsConj (x : G) (g : G)
  · rw [if_pos hxg]
    calc
      (∑ i : Fin (rightCosetCoordinateCount (Subgroup.zpowers (g : G))),
          if rightCosetPermutation (Subgroup.zpowers (g : G)) (x : G) i = i then
            cyclicConjugacyIndicator g
              (rightCosetCorrection (Subgroup.zpowers (g : G))
                ((rightCosetCoordinateEquiv (Subgroup.zpowers (g : G))).symm i)
                (x : G))
          else 0) =
          ∑ i : Fin (rightCosetCoordinateCount (Subgroup.zpowers (g : G))),
            if rightCosetPermutation (Subgroup.zpowers (g : G)) (x : G) i = i then
              1
            else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        by_cases hfix :
            rightCosetPermutation (Subgroup.zpowers (g : G)) (x : G) i = i
        · rw [if_pos hfix, if_pos hfix,
            cyclicConjugacyIndicator_correction_of_fixed g x i hfix,
            if_pos hxg]
        · rw [if_neg hfix, if_neg hfix]
      _ = (rightCosetFixedCoordinateCount
          (Subgroup.zpowers (g : G)) (x : G) : ℂ) := by
        rw [← Finset.sum_filter]
        simp [rightCosetFixedCoordinateCount]
  · rw [if_neg hxg]
    apply Finset.sum_eq_zero
    intro i hi
    by_cases hfix :
        rightCosetPermutation (Subgroup.zpowers (g : G)) (x : G) i = i
    · rw [if_pos hfix,
        cyclicConjugacyIndicator_correction_of_fixed g x i hfix,
        if_neg hxg]
    · rw [if_neg hfix]

private theorem rightCosetFixedCoordinateCount_zpowers_pos
    {G : Type*} [Group G] [Finite G] (g : TwoRegularElements G) :
    0 < rightCosetFixedCoordinateCount (Subgroup.zpowers (g : G)) (g : G) := by
  classical
  let H := Subgroup.zpowers (g : G)
  let q : BrauerRightCosets H := Quotient.mk (QuotientGroup.rightRel H) (1 : G)
  let i := rightCosetCoordinateEquiv H q
  have haction : rightCosetAction H q (g : G) = q := by
    change Quotient.mk (QuotientGroup.rightRel H) (1 * (g : G)) =
      Quotient.mk (QuotientGroup.rightRel H) 1
    apply Quotient.sound
    change QuotientGroup.rightRel H (1 * (g : G)) 1
    exact QuotientGroup.rightRel_apply.mpr (by simp [H])
  have hfix : rightCosetPermutation H (g : G) i = i := by
    change rightCosetCoordinateEquiv H
      (rightCosetAction H
        ((rightCosetCoordinateEquiv H).symm (rightCosetCoordinateEquiv H q))
        (g : G)) = rightCosetCoordinateEquiv H q
    rw [Equiv.symm_apply_apply]
    rw [haction]
  apply Finset.card_pos.mpr
  refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
  exact hfix

private noncomputable def brauerConjugacyIndicator
    {G : Type*} [Group G] [Finite G] (g : TwoRegularElements G) :
    BrauerClassFunctions G := by
  classical
  refine ⟨fun x ↦ if IsConj (x : G) (g : G) then 1 else 0, ?_⟩
  intro a x
  have hconj : IsConj (x : G) (a * (x : G) * a⁻¹) :=
    isConj_iff.mpr ⟨a, rfl⟩
  by_cases hxg : IsConj (x : G) (g : G)
  · have hc : IsConj (a * (x : G) * a⁻¹) (g : G) := hconj.symm.trans hxg
    change (if IsConj (a * (x : G) * a⁻¹) (g : G) then 1 else 0) =
      if IsConj (x : G) (g : G) then 1 else 0
    rw [if_pos hc, if_pos hxg]
  · have hc : ¬IsConj (a * (x : G) * a⁻¹) (g : G) := fun h ↦
      hxg (hconj.trans h)
    change (if IsConj (a * (x : G) * a⁻¹) (g : G) then 1 else 0) =
      if IsConj (x : G) (g : G) then 1 else 0
    rw [if_neg hc, if_neg hxg]

private theorem inducedConjugacyIndicatorCombination_eq_smul
    {G : Type*} [Group G] [Finite G] (g : TwoRegularElements G) :
    inducedConjugacyIndicatorCombination g =
      (rightCosetFixedCoordinateCount (Subgroup.zpowers (g : G)) (g : G) : ℂ) •
        brauerConjugacyIndicator g := by
  classical
  apply Subtype.ext
  funext x
  rw [Submodule.coe_smul, Pi.smul_apply]
  change (inducedConjugacyIndicatorCombination g).1 x =
    (rightCosetFixedCoordinateCount (Subgroup.zpowers (g : G)) (g : G) : ℂ) *
      (if IsConj (x : G) (g : G) then 1 else 0)
  by_cases hxg : IsConj (x : G) (g : G)
  · obtain ⟨a, ha⟩ := isConj_iff.mp hxg
    have hclass := (inducedConjugacyIndicatorCombination g).2 a x
    have hxvalue : (inducedConjugacyIndicatorCombination g).1 x =
        (inducedConjugacyIndicatorCombination g).1 g := by
      calc
        _ = (inducedConjugacyIndicatorCombination g).1
            ⟨a * (x : G) * a⁻¹, (isTwoRegular_conj_iff a x).2 x.property⟩ :=
          hclass.symm
        _ = _ := congrArg (inducedConjugacyIndicatorCombination g).1
          (Subtype.ext ha)
    rw [hxvalue, inducedConjugacyIndicatorCombination_apply_eq_if]
    rw [if_pos (IsConj.refl (g : G)), if_pos hxg]
    ring
  · rw [inducedConjugacyIndicatorCombination_apply_eq_if, if_neg hxg]
    rw [if_neg hxg]
    ring

private theorem brauerConjugacyIndicator_mem_span
    {G : Type*} [Group G] [Finite G] (g : TwoRegularElements G) :
    brauerConjugacyIndicator g ∈
      Submodule.span ℂ (Set.range (brauerIrrepClassFunction (G := G))) := by
  let c : ℂ :=
    rightCosetFixedCoordinateCount (Subgroup.zpowers (g : G)) (g : G)
  have hc : c ≠ 0 := by
    change (rightCosetFixedCoordinateCount
      (Subgroup.zpowers (g : G)) (g : G) : ℂ) ≠ 0
    exact_mod_cast (Nat.ne_of_gt (rightCosetFixedCoordinateCount_zpowers_pos g))
  have hmem := inducedConjugacyIndicatorCombination_mem_span g
  rw [inducedConjugacyIndicatorCombination_eq_smul] at hmem
  have hscaled := (Submodule.span ℂ
    (Set.range (brauerIrrepClassFunction (G := G)))).smul_mem (c⁻¹) hmem
  simpa [c, hc] using hscaled

private noncomputable def brauerConjClassFunctionBasis
    (G : Type*) [Group G] [Finite G] :
    Module.Basis (TwoRegularConjClasses G) ℂ (BrauerClassFunctions G) :=
  (Pi.basisFun ℂ (TwoRegularConjClasses G)).map
    (brauerClassFunctionsEquivConjClasses G)

private theorem brauerConjClassFunctionBasis_eq_indicator
    (G : Type*) [Group G] [Finite G] (c : TwoRegularConjClasses G) :
    brauerConjClassFunctionBasis G c =
      brauerConjugacyIndicator (Quotient.out c) := by
  classical
  apply Subtype.ext
  funext x
  rw [brauerConjClassFunctionBasis, Module.Basis.map_apply]
  change (Pi.basisFun ℂ (TwoRegularConjClasses G) c)
      (Quotient.mk (twoRegularIsConjSetoid G) x) =
    if IsConj (x : G) ((Quotient.out c : TwoRegularElements G) : G) then 1 else 0
  rw [Pi.basisFun_apply]
  have hiff :
      Quotient.mk (twoRegularIsConjSetoid G) x = c ↔
        IsConj (x : G) ((Quotient.out c : TwoRegularElements G) : G) := by
    constructor
    · intro h
      exact Quotient.exact (h.trans (Quotient.out_eq c).symm)
    · intro h
      exact (Quotient.sound h).trans (Quotient.out_eq c)
  by_cases hxc : Quotient.mk (twoRegularIsConjSetoid G) x = c
  · have hconj := hiff.mp hxc
    rw [Pi.single_apply, if_pos hxc, if_pos hconj]
  · have hconj : ¬IsConj (x : G)
        ((Quotient.out c : TwoRegularElements G) : G) := fun h ↦ hxc (hiff.mpr h)
    rw [Pi.single_apply, if_neg hxc, if_neg hconj]

theorem brauerIrrep_span_eq_top
    (G : Type*) [Group G] [Finite G] :
    Submodule.span ℂ
      (Set.range (brauerIrrepClassFunction (G := G))) = ⊤ := by
  classical
  apply top_unique
  rw [← (brauerConjClassFunctionBasis G).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨c, rfl⟩
  rw [brauerConjClassFunctionBasis_eq_indicator]
  exact brauerConjugacyIndicator_mem_span (Quotient.out c)

theorem brauerIrrep_linearIndependent
    (G : Type*) [Group G] [Finite G] :
    LinearIndependent ℂ (brauerIrrepClassFunction (G := G)) := by
  classical
  have hirrepLe : Fintype.card (BrauerIrrep G) ≤
      Fintype.card (TwoRegularConjClasses G) :=
    (card_brauerIrrep_le_card_semisimple_components G).trans
      (card_semisimple_components_le_card_twoRegularConjClasses G)
  have hclassLe : Fintype.card (TwoRegularConjClasses G) ≤
      Fintype.card (BrauerIrrep G) := by
    rw [← finrank_brauerClassFunctions_eq_card_conjClasses]
    exact finrank_le_of_span_eq_top (brauerIrrep_span_eq_top G)
  have hcard : Fintype.card (BrauerIrrep G) =
      Module.finrank ℂ (BrauerClassFunctions G) := by
    rw [finrank_brauerClassFunctions_eq_card_conjClasses]
    exact le_antisymm hirrepLe hclassLe
  exact linearIndependent_of_top_le_span_of_card_eq_finrank
    (brauerIrrep_span_eq_top G).ge hcard

end Submission
