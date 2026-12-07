import Submission.TrefoilGeometry

open scoped unitInterval ContinuousMap
open CategoryTheory Topology

namespace Submission.TrefoilFundamentalGroup

open Submission.Unknot
open Submission.TrefoilGeometry
open Submission.VanKampen

noncomputable section

def circlePowerMap (n : ℕ) : C(Circle, Circle) :=
  ⟨fun u => u ^ n, continuous_id.pow n⟩

@[simp]
theorem circlePowerMap_apply (n : ℕ) (u : Circle) : circlePowerMap n u = u ^ n := rfl

theorem realToPuncturedCircle_zero_value :
    (realToPuncturedCircle 0).1 = (-1 : Circle) := by
  apply Circle.coe_injective
  apply Complex.ext <;> norm_num [realToPuncturedCircle, realToPuncturedCircleValue]

def circleBasepoint : Circle := 1

@[simp]
theorem circlePowerMap_basepoint (n : ℕ) :
    circlePowerMap n circleBasepoint = circleBasepoint := by
  simp [circleBasepoint]

def overlapBasepoint : TrefoilOverlap := overlapFromCircleMap circleBasepoint

def trefoilSphereBasepoint : SphereTorusComplement := overlapBasepoint.1

theorem trefoilSphereBasepoint_mem :
    trefoilSphereBasepoint ∈ trefoilCover 0 ∧ trefoilSphereBasepoint ∈ trefoilCover 1 :=
  overlapBasepoint.property

@[simp]
theorem overlapBasepoint_tau : overlapToCircleMap overlapBasepoint = circleBasepoint :=
  overlapToFrom circleBasepoint

abbrev trefoilOverlapToPiece (i : Fin 2) : C(TrefoilOverlap, TrefoilPiece i) :=
  overlapToPiece trefoilCover i

abbrev trefoilPieceToSphere (i : Fin 2) : C(TrefoilPiece i, SphereTorusComplement) :=
  pieceToSpace trefoilCover i

theorem pieceZero_overlapFromCircle (u : Circle) :
    pieceZeroToCircleMap (trefoilOverlapToPiece 0 (overlapFromCircleMap u)) = u ^ 2 := by
  let p : TrefoilOverlap := overlapFromCircleMap u
  have hphase := overlapFromCoordinates_first_phase (overlapCoreCoordinates u)
  change -(overlapFirstPhase p) = u ^ 2
  rw [show overlapFirstPhase p = overlapCoordinateFirstPhase (overlapCoreCoordinates u) by
    exact hphase]
  rw [overlapCoordinateFirstPhase, overlapCoreCoordinates, realToPuncturedCircle_zero_value]
  simp

theorem pieceOne_overlapFromCircle (u : Circle) :
    pieceOneToCircleMap (trefoilOverlapToPiece 1 (overlapFromCircleMap u)) = u ^ 3 := by
  let p : TrefoilOverlap := overlapFromCircleMap u
  have hphase := overlapFromCoordinates_second_phase (overlapCoreCoordinates u)
  change -(overlapSecondPhase p) = u ^ 3
  rw [show overlapSecondPhase p = overlapCoordinateSecondPhase (overlapCoreCoordinates u) by
    exact hphase]
  rw [overlapCoordinateSecondPhase, overlapCoreCoordinates, realToPuncturedCircle_zero_value]
  simp

def pieceZeroOverlapCircleMap : C(TrefoilOverlap, Circle) :=
  pieceZeroToCircleMap.comp (trefoilOverlapToPiece 0)

def pieceOneOverlapCircleMap : C(TrefoilOverlap, Circle) :=
  pieceOneToCircleMap.comp (trefoilOverlapToPiece 1)

private theorem pieceZero_power_start :
    pieceZeroOverlapCircleMap.comp
        (overlapFromCircleMap.comp overlapToCircleMap) =
      (circlePowerMap 2).comp overlapToCircleMap := by
  ext p
  simpa [pieceZeroOverlapCircleMap, circlePowerMap] using congrArg
    (fun u : Circle => (u : ℂ)) (pieceZero_overlapFromCircle (overlapToCircleMap p))

private theorem pieceOne_power_start :
    pieceOneOverlapCircleMap.comp
        (overlapFromCircleMap.comp overlapToCircleMap) =
      (circlePowerMap 3).comp overlapToCircleMap := by
  ext p
  simpa [pieceOneOverlapCircleMap, circlePowerMap] using congrArg
    (fun u : Circle => (u : ℂ)) (pieceOne_overlapFromCircle (overlapToCircleMap p))

private theorem pieceZero_power_end :
    pieceZeroOverlapCircleMap.comp (ContinuousMap.id TrefoilOverlap) =
      pieceZeroOverlapCircleMap := by
  ext p
  rfl

private theorem pieceOne_power_end :
    pieceOneOverlapCircleMap.comp (ContinuousMap.id TrefoilOverlap) =
      pieceOneOverlapCircleMap := by
  ext p
  rfl

def pieceZeroPowerHomotopy :
    ((circlePowerMap 2).comp overlapToCircleMap).Homotopy pieceZeroOverlapCircleMap :=
  (ContinuousMap.Homotopy.comp (ContinuousMap.Homotopy.refl pieceZeroOverlapCircleMap)
      overlapRadialHomotopy).cast pieceZero_power_start pieceZero_power_end

def pieceOnePowerHomotopy :
    ((circlePowerMap 3).comp overlapToCircleMap).Homotopy pieceOneOverlapCircleMap :=
  (ContinuousMap.Homotopy.comp (ContinuousMap.Homotopy.refl pieceOneOverlapCircleMap)
      overlapRadialHomotopy).cast pieceOne_power_start pieceOne_power_end

theorem pathConnectedSpace_of_circle_homotopyEquiv {X : Type*} [TopologicalSpace X]
    (e : X ≃ₕ Circle) : PathConnectedSpace X := by
  constructor
  · exact ⟨e.invFun 1⟩
  · intro x y
    let px : Path (e.invFun (e.toFun x)) x := e.left_inv.some.evalAt x
    let py : Path (e.invFun (e.toFun y)) y := e.left_inv.some.evalAt y
    let middleCircle : Path (e.toFun x) (e.toFun y) :=
      PathConnectedSpace.somePath (e.toFun x) (e.toFun y)
    let middle : Path (e.invFun (e.toFun x)) (e.invFun (e.toFun y)) :=
      middleCircle.map e.invFun.continuous
    exact ⟨px.symm.trans (middle.trans py)⟩

instance : PathConnectedSpace (TrefoilPiece 0) :=
  pathConnectedSpace_of_circle_homotopyEquiv pieceZeroCircleHomotopyEquiv

instance : PathConnectedSpace (TrefoilPiece 1) :=
  pathConnectedSpace_of_circle_homotopyEquiv pieceOneCircleHomotopyEquiv

instance (i : Fin 2) : PathConnectedSpace (TrefoilPiece i) := by
  exact match i with
    | 0 => pathConnectedSpace_of_circle_homotopyEquiv pieceZeroCircleHomotopyEquiv
    | 1 => pathConnectedSpace_of_circle_homotopyEquiv pieceOneCircleHomotopyEquiv

instance : PathConnectedSpace TrefoilOverlap :=
  pathConnectedSpace_of_circle_homotopyEquiv overlapCircleHomotopyEquiv

def circleOneFiber : Circle.exp ⁻¹' ({circleBasepoint} : Set Circle) :=
  ⟨0, by simp [circleBasepoint]⟩

noncomputable def circleOneFundamentalGroupEquiv :
    FundamentalGroup Circle circleBasepoint ≃* Multiplicative ℤ :=
  (Circle.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv circleOneFiber).trans
    MulOpposite.opMulEquiv.symm |>.trans
      (AddEquiv.toMultiplicative intPeriodEquiv.symm)

def realNatScaleMap (n : ℕ) : C(ℝ, ℝ) :=
  ⟨fun x => n • x, continuous_const_smul n⟩

def circlePowerEndpoint (n : ℕ) (gamma : FundamentalGroup Circle circleBasepoint) :
    Circle.exp ⁻¹' ({circleBasepoint} : Set Circle) :=
  ⟨n • (Circle.isCoveringMap_exp.monodromy gamma circleOneFiber : ℝ), by
    change Circle.exp (n • (Circle.isCoveringMap_exp.monodromy gamma circleOneFiber : ℝ)) =
      circleBasepoint
    rw [Circle.exp_nsmul, (Circle.isCoveringMap_exp.monodromy gamma circleOneFiber).property]
    exact circlePowerMap_basepoint n⟩

theorem quotientMap_heq_of_pointwise {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x y : X} (gamma : Path.Homotopic.Quotient x y) (f g : C(X, Y))
    (h : ∀ z, f z = g z) : HEq (gamma.map f) (gamma.map g) := by
  induction gamma using Path.Homotopic.Quotient.ind with
  | mk path =>
      exact Path.Homotopic.hpath_hext (fun t => h (path t))

theorem quotientMapMap_heq_of_pointwise
    {X Y Y' Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Y'] [TopologicalSpace Z]
    {x y : X} (gamma : Path.Homotopic.Quotient x y)
    (f : C(X, Y)) (g : C(Y, Z)) (f' : C(X, Y')) (g' : C(Y', Z))
    (h : ∀ z, g (f z) = g' (f' z)) :
    HEq ((gamma.map f).map g) ((gamma.map f').map g') := by
  induction gamma using Path.Homotopic.Quotient.ind with
  | mk path =>
      exact Path.Homotopic.hpath_hext (fun t => h (path t))

theorem circlePower_monodromy (n : ℕ)
    (gamma : FundamentalGroup Circle circleBasepoint) :
    Circle.isCoveringMap_exp.monodromy
        (FundamentalGroup.mapOfEq (circlePowerMap n) (circlePowerMap_basepoint n) gamma)
          circleOneFiber =
      circlePowerEndpoint n gamma := by
  let lifted := Circle.isCoveringMap_exp.liftPathQuotient gamma circleOneFiber
  let scaledLift : Path.Homotopic.Quotient (circleOneFiber : ℝ)
      (circlePowerEndpoint n gamma : ℝ) :=
    (lifted.map (realNatScaleMap n)).cast (by simp [realNatScaleMap, circleOneFiber]) rfl
  apply Circle.isCoveringMap_exp.monodromy_eq_of_map_eq scaledLift
  let expMap : C(ℝ, Circle) := ⟨Circle.exp, Circle.exp.continuous⟩
  have hpointwise : ∀ x, (expMap.comp (realNatScaleMap n)) x =
      ((circlePowerMap n).comp expMap) x := fun x => Circle.exp_nsmul x n
  apply eq_of_heq
  have hscaled : HEq (scaledLift.map expMap)
      ((lifted.map (realNatScaleMap n)).map expMap) := by
    have hx : (circleOneFiber : ℝ) = realNatScaleMap n circleOneFiber := by
      simp [realNatScaleMap, circleOneFiber]
    rw [show scaledLift = (lifted.map (realNatScaleMap n)).cast hx rfl by rfl]
    have hcast := Path.Homotopic.Quotient.map_cast
      (lifted.map (realNatScaleMap n)) (x' := (circleOneFiber : ℝ))
        (y' := (circlePowerEndpoint n gamma : ℝ)) (hx := hx) (hy := rfl) (f := expMap)
    exact (heq_of_eq hcast).trans (Path.Homotopic.Quotient.cast_heq _ _)
  have hpower : HEq ((lifted.map (realNatScaleMap n)).map expMap)
      ((lifted.map expMap).map (circlePowerMap n)) :=
    quotientMapMap_heq_of_pointwise lifted (realNatScaleMap n) expMap expMap
      (circlePowerMap n) hpointwise
  have hlift : HEq ((lifted.map expMap).map (circlePowerMap n))
      (Path.Homotopic.Quotient.map
        (Path.Homotopic.Quotient.cast gamma circleOneFiber.property
          (Circle.isCoveringMap_exp.monodromy gamma circleOneFiber).property)
        (circlePowerMap n)) := by
    have hbase : lifted.map expMap =
        Path.Homotopic.Quotient.cast gamma circleOneFiber.property
          (Circle.isCoveringMap_exp.monodromy gamma circleOneFiber).property := by
      exact Circle.isCoveringMap_exp.map_liftPathQuotient gamma circleOneFiber
    exact heq_of_eq (congrArg (fun path => path.map (circlePowerMap n)) hbase)
  have hmap : HEq
      (Path.Homotopic.Quotient.map
        (Path.Homotopic.Quotient.cast gamma circleOneFiber.property
          (Circle.isCoveringMap_exp.monodromy gamma circleOneFiber).property)
        (circlePowerMap n))
      (Path.Homotopic.Quotient.cast
        (Path.Homotopic.Quotient.map gamma (circlePowerMap n)) _ _) :=
    heq_of_eq (Path.Homotopic.Quotient.map_cast gamma
      (x' := Circle.exp circleOneFiber)
      (y' := Circle.exp (Circle.isCoveringMap_exp.monodromy gamma circleOneFiber))
      (hx := circleOneFiber.property)
      (hy := (Circle.isCoveringMap_exp.monodromy gamma circleOneFiber).property)
      (f := circlePowerMap n))
  have hleftRaw : HEq (scaledLift.map expMap)
      (Path.Homotopic.Quotient.map gamma (circlePowerMap n)) :=
    hscaled.trans (hpower.trans (hlift.trans (hmap.trans
      (Path.Homotopic.Quotient.cast_heq _ _))))
  let mappedGamma : FundamentalGroup Circle circleBasepoint :=
    FundamentalGroup.mapOfEq (circlePowerMap n) (circlePowerMap_basepoint n) gamma
  have hmappedRaw : HEq mappedGamma
      (Path.Homotopic.Quotient.map gamma (circlePowerMap n)) := by
    have hmapped : mappedGamma =
        (Path.Homotopic.Quotient.map gamma (circlePowerMap n)).cast
          (circlePowerMap_basepoint n).symm (circlePowerMap_basepoint n).symm := by
      exact FundamentalGroup.mapOfEq_apply (circlePowerMap n)
        (circlePowerMap_basepoint n) gamma
    exact (heq_of_eq hmapped).trans (Path.Homotopic.Quotient.cast_heq _ _)
  have hrightRaw : HEq
      (Path.Homotopic.Quotient.cast mappedGamma circleOneFiber.property
        (circlePowerEndpoint n gamma).property)
      (Path.Homotopic.Quotient.map gamma (circlePowerMap n)) :=
    (Path.Homotopic.Quotient.cast_heq _ _).trans hmappedRaw
  exact hleftRaw.trans hrightRaw.symm

theorem circlePower_fundamentalGroupToMulOpposite (n : ℕ)
    (gamma : FundamentalGroup Circle circleBasepoint) :
    Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite circleOneFiber
        (FundamentalGroup.mapOfEq (circlePowerMap n) (circlePowerMap_basepoint n) gamma) =
      (Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite
        circleOneFiber gamma) ^ n := by
  rw [Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite_apply_eq_Iff]
  rw [circlePower_monodromy]
  have hmono :=
    Circle.isAddQuotientCoveringMap_exp.unop_fundamentalGroupToMulOpposite_smul
      (e := circleOneFiber) (γ := gamma)
  let g := Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite
    circleOneFiber gamma
  change ((g.unop.toAdd : periodSubgroup) : ℝ) + (circleOneFiber : ℝ) =
    (Circle.isCoveringMap_exp.monodromy gamma circleOneFiber : ℝ) at hmono
  simp only [circleOneFiber, add_zero] at hmono
  change ((((g ^ n).unop.toAdd : periodSubgroup) : ℝ)) + (circleOneFiber : ℝ) =
    n • (Circle.isCoveringMap_exp.monodromy gamma circleOneFiber : ℝ)
  rw [circleOneFiber, add_zero, MulOpposite.unop_pow, toAdd_pow]
  rw [AddSubgroup.coe_nsmul]
  exact congrArg (fun x : ℝ => n • x) hmono

theorem circleOneFundamentalGroupEquiv_power (n : ℕ)
    (gamma : FundamentalGroup Circle circleBasepoint) :
    circleOneFundamentalGroupEquiv
        (FundamentalGroup.mapOfEq (circlePowerMap n) (circlePowerMap_basepoint n) gamma) =
      circleOneFundamentalGroupEquiv gamma ^ n := by
  change (AddEquiv.toMultiplicative intPeriodEquiv.symm)
      (MulOpposite.opMulEquiv.symm
        (Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite
          circleOneFiber
          (FundamentalGroup.mapOfEq (circlePowerMap n)
            (circlePowerMap_basepoint n) gamma))) = _
  rw [circlePower_fundamentalGroupToMulOpposite]
  simp only [map_pow]
  rfl

theorem integerMultipleHom_nat_apply (n : ℕ) (z : Multiplicative ℤ) :
    TrefoilPushout.integerMultipleHom (n : ℤ) z = z ^ n := by
  change (Multiplicative.ofAdd ((n : ℤ) * z.toAdd) : Multiplicative ℤ) =
    (Multiplicative.ofAdd z.toAdd : Multiplicative ℤ) ^ n
  rw [← ofAdd_nsmul, Int.nsmul_eq_mul]

theorem circleOneFundamentalGroupEquiv_power_hom (n : ℕ) :
    circleOneFundamentalGroupEquiv.toMonoidHom.comp
        (FundamentalGroup.mapOfEq (circlePowerMap n) (circlePowerMap_basepoint n)) =
      (TrefoilPushout.integerMultipleHom (n : ℤ)).comp
        circleOneFundamentalGroupEquiv.toMonoidHom := by
  apply MonoidHom.ext
  intro gamma
  change circleOneFundamentalGroupEquiv
      (FundamentalGroup.mapOfEq (circlePowerMap n) _ gamma) =
    TrefoilPushout.integerMultipleHom (n : ℤ) (circleOneFundamentalGroupEquiv gamma)
  rw [circleOneFundamentalGroupEquiv_power, integerMultipleHom_nat_apply]

theorem fundamentalGroup_typeCast_eq_pathCast
    {Y : Type*} [TopologicalSpace Y] {u v : Y} (h : u = v)
    (gamma : FundamentalGroup Y u) :
    MulEquiv.cast (M := fun y : Y => FundamentalGroup Y y)
        (congrArg (fun y : Y => y) h) gamma =
      Path.Homotopic.Quotient.cast gamma h.symm h.symm := by
  cases h
  simp

theorem fundamentalGroupMulEquivOfHomotopyEquiv_apply
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (x : X) (gamma : FundamentalGroup X x) :
    fundamentalGroupMulEquivOfHomotopyEquiv e x gamma =
      FundamentalGroup.map e.toFun x gamma := by
  rfl

def fundamentalGroupCircleMapAt
    {X : Type*} [TopologicalSpace X] (e : X ≃ₕ Circle) (x : X)
    (h : (e.toFun : X → Circle) x = circleBasepoint) :
    FundamentalGroup X x →* FundamentalGroup Circle circleBasepoint :=
  FundamentalGroup.mapOfEq e.toFun h

noncomputable def fundamentalGroupCircleEquivAt
    {X : Type*} [TopologicalSpace X] (e : X ≃ₕ Circle) (x : X)
    (h : (e.toFun : X → Circle) x = circleBasepoint) :
    FundamentalGroup X x ≃* TrefoilPushout.IntegerGroup := by
  let prior : FundamentalGroup X x ≃* FundamentalGroup Circle circleBasepoint :=
    (fundamentalGroupMulEquivOfHomotopyEquiv e x).trans
      (MulEquiv.cast (M := fun u : Circle => FundamentalGroup Circle u)
        (congrArg (fun u : Circle => u) h))
  have hprior : fundamentalGroupCircleMapAt e x (by exact h) = prior.toMonoidHom := by
    apply MonoidHom.ext
    intro gamma
    have hforward : fundamentalGroupCircleMapAt e x (by exact h) gamma =
        Path.Homotopic.Quotient.cast
          (Path.Homotopic.Quotient.map gamma e.toFun) h.symm h.symm := by
      exact FundamentalGroup.mapOfEq_apply e.toFun h gamma
    rw [hforward]
    change Path.Homotopic.Quotient.cast
        (Path.Homotopic.Quotient.map gamma e.toFun) _ _ = prior gamma
    rw [show prior gamma =
        MulEquiv.cast (M := fun u : Circle => FundamentalGroup Circle u)
          (congrArg (fun u : Circle => u) h)
          (fundamentalGroupMulEquivOfHomotopyEquiv e x gamma) by rfl,
      fundamentalGroup_typeCast_eq_pathCast,
      fundamentalGroupMulEquivOfHomotopyEquiv_apply,
      FundamentalGroup.map_apply]
    all_goals exact h
  have hbijective : Function.Bijective (fundamentalGroupCircleMapAt e x (by exact h)) := by
    rw [hprior]
    exact prior.bijective
  exact (MulEquiv.ofBijective (fundamentalGroupCircleMapAt e x (by exact h))
    hbijective).trans circleOneFundamentalGroupEquiv

@[simp]
theorem fundamentalGroupCircleEquivAt_apply
    {X : Type*} [TopologicalSpace X] (e : X ≃ₕ Circle) (x : X)
    (h : (e.toFun : X → Circle) x = circleBasepoint)
    (gamma : FundamentalGroup X x) :
    fundamentalGroupCircleEquivAt e x h gamma =
      circleOneFundamentalGroupEquiv
        (fundamentalGroupCircleMapAt e x (by exact h) gamma) := by
  rfl

theorem fundamentalGroup_mapOfEq_comp
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (x : X) (y : Y) (z : Z)
    (hf : f x = y) (hg : g y = z) :
    FundamentalGroup.mapOfEq (g.comp f) (by change g (f x) = z; rw [hf, hg]) =
      (FundamentalGroup.mapOfEq g hg).comp (FundamentalGroup.mapOfEq f hf) := by
  subst y
  subst z
  apply MonoidHom.ext
  intro gamma
  induction gamma using Path.Homotopic.Quotient.ind with
  | mk path =>
      simp only [FundamentalGroup.mapOfEq_apply, MonoidHom.comp_apply]
      congr 1

theorem fundamentalGroup_mapOfEq_rfl
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) :
    FundamentalGroup.mapOfEq f (rfl : f x = f x) = FundamentalGroup.map f x := by
  apply MonoidHom.ext
  intro gamma
  rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.map_apply]
  simp

theorem fundamentalGroup_mapOfEq_eq_of_homotopy_fixed
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (H : f.Homotopy g) (x : X) (y : Y)
    (hf : f x = y) (hg : g x = y) (hfixed : ∀ s, H (s, x) = y) :
    FundamentalGroup.mapOfEq f hf = FundamentalGroup.mapOfEq g hg := by
  apply MonoidHom.ext
  intro gamma
  induction gamma using Path.Homotopic.Quotient.ind with
  | mk path =>
      rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
      apply Path.Homotopic.Quotient.eq.mpr
      refine ⟨{
        toFun := fun p => H (p.1, path p.2)
        continuous_toFun := H.continuous.comp
          (continuous_fst.prodMk (path.continuous.comp continuous_snd))
        map_zero_left := fun t => H.apply_zero (path t)
        map_one_left := fun t => H.apply_one (path t)
        prop' := fun s t ht => by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
          rcases ht with rfl | rfl
          · simpa using hfixed s
          · simpa using hfixed s }⟩

theorem overlapContract_basepoint (s : Set.Icc (0 : ℝ) 1) :
    overlapContract s overlapBasepoint = overlapBasepoint := by
  have hcoordinates := overlapCoordinates_fromCoordinates (overlapCoreCoordinates 1)
  have hradius := congrArg (fun coordinates : OverlapCoordinates => coordinates.1) hcoordinates
  have htau := congrArg (fun coordinates : OverlapCoordinates => coordinates.2.1) hcoordinates
  have hdelta := congrArg (fun coordinates : OverlapCoordinates => coordinates.2.2) hcoordinates
  unfold overlapContract overlapBasepoint overlapFromCircleMap overlapFromCoordinatesMap
  congr 1
  apply Prod.ext
  · apply Subtype.ext
    change (1 - (s : ℝ)) * (1 / 2) + (s : ℝ) *
        (overlapRadius (overlapFromCoordinates (overlapCoreCoordinates 1)) : ℝ) = 1 / 2
    have hradiusValue := congrArg Subtype.val hradius
    change (overlapRadius (overlapFromCoordinates (overlapCoreCoordinates 1)) : ℝ) = 1 / 2
      at hradiusValue
    rw [hradiusValue]
    ring
  · apply Prod.ext
    · exact htau
    · change realToPuncturedCircle ((s : ℝ) *
          puncturedCircleToReal (overlapDelta
            (overlapFromCoordinates (overlapCoreCoordinates 1)))) =
        realToPuncturedCircle 0
      have hdeltaReal := congrArg puncturedCircleToReal hdelta
      change puncturedCircleToReal
          (overlapDelta (overlapFromCoordinates (overlapCoreCoordinates 1))) =
        puncturedCircleToReal (realToPuncturedCircle 0) at hdeltaReal
      rw [hdeltaReal, realToPuncturedCircle_right, mul_zero]

theorem pieceZeroPowerHomotopy_fixed (s : Set.Icc (0 : ℝ) 1) :
    pieceZeroPowerHomotopy (s, overlapBasepoint) = circleBasepoint := by
  change pieceZeroOverlapCircleMap (overlapContract s overlapBasepoint) = circleBasepoint
  rw [overlapContract_basepoint]
  simpa [pieceZeroOverlapCircleMap, overlapBasepoint, circleBasepoint] using
    pieceZero_overlapFromCircle circleBasepoint

theorem pieceOnePowerHomotopy_fixed (s : Set.Icc (0 : ℝ) 1) :
    pieceOnePowerHomotopy (s, overlapBasepoint) = circleBasepoint := by
  change pieceOneOverlapCircleMap (overlapContract s overlapBasepoint) = circleBasepoint
  rw [overlapContract_basepoint]
  simpa [pieceOneOverlapCircleMap, overlapBasepoint, circleBasepoint] using
    pieceOne_overlapFromCircle circleBasepoint

abbrev trefoilCoverOverlapBase : TrefoilOverlap :=
  overlapBase trefoilCover trefoilSphereBasepoint trefoilSphereBasepoint_mem

abbrev trefoilCoverPieceBase (i : Fin 2) : TrefoilPiece i :=
  pieceBase trefoilCover trefoilSphereBasepoint trefoilSphereBasepoint_mem i

theorem trefoilCoverOverlapBase_eq : trefoilCoverOverlapBase = overlapBasepoint := by
  rfl

theorem overlapCircle_base_eq :
    overlapToCircleMap trefoilCoverOverlapBase = circleBasepoint := by
  rw [trefoilCoverOverlapBase_eq]
  exact overlapBasepoint_tau

theorem pieceZeroCircle_base_eq :
    pieceZeroToCircleMap (trefoilCoverPieceBase 0) = circleBasepoint := by
  have hbase : trefoilCoverPieceBase 0 =
      trefoilOverlapToPiece 0 overlapBasepoint := by
    apply Subtype.ext
    rfl
  rw [hbase]
  simpa [overlapBasepoint, circleBasepoint] using
    pieceZero_overlapFromCircle circleBasepoint

theorem pieceOneCircle_base_eq :
    pieceOneToCircleMap (trefoilCoverPieceBase 1) = circleBasepoint := by
  have hbase : trefoilCoverPieceBase 1 =
      trefoilOverlapToPiece 1 overlapBasepoint := by
    apply Subtype.ext
    rfl
  rw [hbase]
  simpa [overlapBasepoint, circleBasepoint] using
    pieceOne_overlapFromCircle circleBasepoint

noncomputable def overlapFundamentalGroupEquiv :
    FundamentalGroup TrefoilOverlap trefoilCoverOverlapBase ≃*
      TrefoilPushout.IntegerGroup :=
  fundamentalGroupCircleEquivAt overlapCircleHomotopyEquiv trefoilCoverOverlapBase
    overlapCircle_base_eq

noncomputable def pieceZeroFundamentalGroupEquiv :
    FundamentalGroup (TrefoilPiece 0) (trefoilCoverPieceBase 0) ≃*
      TrefoilPushout.IntegerGroup :=
  fundamentalGroupCircleEquivAt pieceZeroCircleHomotopyEquiv (trefoilCoverPieceBase 0)
    pieceZeroCircle_base_eq

noncomputable def pieceOneFundamentalGroupEquiv :
    FundamentalGroup (TrefoilPiece 1) (trefoilCoverPieceBase 1) ≃*
      TrefoilPushout.IntegerGroup :=
  fundamentalGroupCircleEquivAt pieceOneCircleHomotopyEquiv (trefoilCoverPieceBase 1)
    pieceOneCircle_base_eq

def overlapCircleFundamentalGroupMap :
    FundamentalGroup TrefoilOverlap trefoilCoverOverlapBase →*
      FundamentalGroup Circle circleBasepoint :=
  fundamentalGroupCircleMapAt overlapCircleHomotopyEquiv trefoilCoverOverlapBase
    overlapCircle_base_eq

def pieceZeroCircleFundamentalGroupMap :
    FundamentalGroup (TrefoilPiece 0) (trefoilCoverPieceBase 0) →*
      FundamentalGroup Circle circleBasepoint :=
  fundamentalGroupCircleMapAt pieceZeroCircleHomotopyEquiv (trefoilCoverPieceBase 0)
    pieceZeroCircle_base_eq

def pieceOneCircleFundamentalGroupMap :
    FundamentalGroup (TrefoilPiece 1) (trefoilCoverPieceBase 1) →*
      FundamentalGroup Circle circleBasepoint :=
  fundamentalGroupCircleMapAt pieceOneCircleHomotopyEquiv (trefoilCoverPieceBase 1)
    pieceOneCircle_base_eq

def pieceZeroOverlapFundamentalGroupMap :
    FundamentalGroup TrefoilOverlap trefoilCoverOverlapBase →*
      FundamentalGroup Circle circleBasepoint :=
  FundamentalGroup.mapOfEq pieceZeroOverlapCircleMap (by
    rw [trefoilCoverOverlapBase_eq]
    simpa [pieceZeroOverlapCircleMap, overlapBasepoint, circleBasepoint] using
      pieceZero_overlapFromCircle circleBasepoint)

def pieceOneOverlapFundamentalGroupMap :
    FundamentalGroup TrefoilOverlap trefoilCoverOverlapBase →*
      FundamentalGroup Circle circleBasepoint :=
  FundamentalGroup.mapOfEq pieceOneOverlapCircleMap (by
    rw [trefoilCoverOverlapBase_eq]
    simpa [pieceOneOverlapCircleMap, overlapBasepoint, circleBasepoint] using
      pieceOne_overlapFromCircle circleBasepoint)

def powerTwoOverlapFundamentalGroupMap :
    FundamentalGroup TrefoilOverlap trefoilCoverOverlapBase →*
      FundamentalGroup Circle circleBasepoint :=
  FundamentalGroup.mapOfEq ((circlePowerMap 2).comp overlapToCircleMap) (by
    rw [ContinuousMap.comp_apply, overlapCircle_base_eq, circlePowerMap_basepoint])

def powerThreeOverlapFundamentalGroupMap :
    FundamentalGroup TrefoilOverlap trefoilCoverOverlapBase →*
      FundamentalGroup Circle circleBasepoint :=
  FundamentalGroup.mapOfEq ((circlePowerMap 3).comp overlapToCircleMap) (by
    rw [ContinuousMap.comp_apply, overlapCircle_base_eq, circlePowerMap_basepoint])

theorem pieceZeroOverlapFundamentalGroupMap_eq_powerTwo :
    pieceZeroOverlapFundamentalGroupMap = powerTwoOverlapFundamentalGroupMap := by
  symm
  apply fundamentalGroup_mapOfEq_eq_of_homotopy_fixed pieceZeroPowerHomotopy
    trefoilCoverOverlapBase circleBasepoint
  · intro s
    rw [trefoilCoverOverlapBase_eq]
    exact pieceZeroPowerHomotopy_fixed s

theorem pieceOneOverlapFundamentalGroupMap_eq_powerThree :
    pieceOneOverlapFundamentalGroupMap = powerThreeOverlapFundamentalGroupMap := by
  symm
  apply fundamentalGroup_mapOfEq_eq_of_homotopy_fixed pieceOnePowerHomotopy
    trefoilCoverOverlapBase circleBasepoint
  · intro s
    rw [trefoilCoverOverlapBase_eq]
    exact pieceOnePowerHomotopy_fixed s

theorem pieceZeroCircleMap_comp_coverDiagram :
    pieceZeroCircleFundamentalGroupMap.comp
        (coverDiagram trefoilCover trefoilSphereBasepoint trefoilSphereBasepoint_mem 0) =
      pieceZeroOverlapFundamentalGroupMap := by
  have hcomp := fundamentalGroup_mapOfEq_comp
    (trefoilOverlapToPiece 0) pieceZeroToCircleMap trefoilCoverOverlapBase
    (trefoilCoverPieceBase 0) circleBasepoint rfl pieceZeroCircle_base_eq
  symm
  simpa [pieceZeroCircleFundamentalGroupMap, fundamentalGroupCircleMapAt,
    pieceZeroOverlapFundamentalGroupMap, pieceZeroOverlapCircleMap, coverDiagram,
    pieceZeroCircleHomotopyEquiv, fundamentalGroup_mapOfEq_rfl] using hcomp

theorem pieceOneCircleMap_comp_coverDiagram :
    pieceOneCircleFundamentalGroupMap.comp
        (coverDiagram trefoilCover trefoilSphereBasepoint trefoilSphereBasepoint_mem 1) =
      pieceOneOverlapFundamentalGroupMap := by
  have hcomp := fundamentalGroup_mapOfEq_comp
    (trefoilOverlapToPiece 1) pieceOneToCircleMap trefoilCoverOverlapBase
    (trefoilCoverPieceBase 1) circleBasepoint rfl pieceOneCircle_base_eq
  symm
  simpa [pieceOneCircleFundamentalGroupMap, fundamentalGroupCircleMapAt,
    pieceOneOverlapFundamentalGroupMap, pieceOneOverlapCircleMap, coverDiagram,
    pieceOneCircleHomotopyEquiv, fundamentalGroup_mapOfEq_rfl] using hcomp

theorem powerTwoOverlapFundamentalGroupMap_comp :
    powerTwoOverlapFundamentalGroupMap =
      (FundamentalGroup.mapOfEq (circlePowerMap 2) (circlePowerMap_basepoint 2)).comp
        overlapCircleFundamentalGroupMap := by
  simpa [powerTwoOverlapFundamentalGroupMap, overlapCircleFundamentalGroupMap,
    fundamentalGroupCircleMapAt, overlapCircleHomotopyEquiv] using
      fundamentalGroup_mapOfEq_comp overlapToCircleMap (circlePowerMap 2)
        trefoilCoverOverlapBase circleBasepoint circleBasepoint overlapCircle_base_eq
          (circlePowerMap_basepoint 2)

theorem powerThreeOverlapFundamentalGroupMap_comp :
    powerThreeOverlapFundamentalGroupMap =
      (FundamentalGroup.mapOfEq (circlePowerMap 3) (circlePowerMap_basepoint 3)).comp
        overlapCircleFundamentalGroupMap := by
  simpa [powerThreeOverlapFundamentalGroupMap, overlapCircleFundamentalGroupMap,
    fundamentalGroupCircleMapAt, overlapCircleHomotopyEquiv] using
      fundamentalGroup_mapOfEq_comp overlapToCircleMap (circlePowerMap 3)
        trefoilCoverOverlapBase circleBasepoint circleBasepoint overlapCircle_base_eq
          (circlePowerMap_basepoint 3)

noncomputable def pieceFundamentalGroupEquiv (i : Fin 2) :
    FundamentalGroup (TrefoilPiece i) (trefoilCoverPieceBase i) ≃*
      TrefoilPushout.IntegerGroup :=
  match i with
  | 0 => pieceZeroFundamentalGroupEquiv
  | 1 => pieceOneFundamentalGroupEquiv

theorem coverDiagram_commutes_integer (i : Fin 2) :
    (pieceFundamentalGroupEquiv i).toMonoidHom.comp
        (coverDiagram trefoilCover trefoilSphereBasepoint trefoilSphereBasepoint_mem i) =
      (TrefoilPushout.trefoilDiagram i).comp overlapFundamentalGroupEquiv.toMonoidHom := by
  fin_cases i
  · apply MonoidHom.ext
    intro gamma
    change pieceZeroFundamentalGroupEquiv
        ((coverDiagram trefoilCover trefoilSphereBasepoint trefoilSphereBasepoint_mem 0) gamma) =
      TrefoilPushout.integerMultipleHom 2 (overlapFundamentalGroupEquiv gamma)
    simp only [pieceZeroFundamentalGroupEquiv, overlapFundamentalGroupEquiv,
      fundamentalGroupCircleEquivAt_apply]
    change circleOneFundamentalGroupEquiv
        (pieceZeroCircleFundamentalGroupMap
          ((coverDiagram trefoilCover trefoilSphereBasepoint trefoilSphereBasepoint_mem 0) gamma)) =
      TrefoilPushout.integerMultipleHom 2
        (circleOneFundamentalGroupEquiv (overlapCircleFundamentalGroupMap gamma))
    have hcover := congrArg (fun hom => hom gamma) pieceZeroCircleMap_comp_coverDiagram
    have hhomotopy := congrArg (fun hom => hom gamma)
      pieceZeroOverlapFundamentalGroupMap_eq_powerTwo
    have hpower := congrArg (fun hom => hom gamma) powerTwoOverlapFundamentalGroupMap_comp
    simp only [MonoidHom.comp_apply] at hcover hpower
    rw [hcover, hhomotopy, hpower, circleOneFundamentalGroupEquiv_power,
      ← integerMultipleHom_nat_apply]
    norm_num
  · apply MonoidHom.ext
    intro gamma
    change pieceOneFundamentalGroupEquiv
        ((coverDiagram trefoilCover trefoilSphereBasepoint trefoilSphereBasepoint_mem 1) gamma) =
      TrefoilPushout.integerMultipleHom 3 (overlapFundamentalGroupEquiv gamma)
    simp only [pieceOneFundamentalGroupEquiv, overlapFundamentalGroupEquiv,
      fundamentalGroupCircleEquivAt_apply]
    change circleOneFundamentalGroupEquiv
        (pieceOneCircleFundamentalGroupMap
          ((coverDiagram trefoilCover trefoilSphereBasepoint trefoilSphereBasepoint_mem 1) gamma)) =
      TrefoilPushout.integerMultipleHom 3
        (circleOneFundamentalGroupEquiv (overlapCircleFundamentalGroupMap gamma))
    have hcover := congrArg (fun hom => hom gamma) pieceOneCircleMap_comp_coverDiagram
    have hhomotopy := congrArg (fun hom => hom gamma)
      pieceOneOverlapFundamentalGroupMap_eq_powerThree
    have hpower := congrArg (fun hom => hom gamma) powerThreeOverlapFundamentalGroupMap_comp
    simp only [MonoidHom.comp_apply] at hcover hpower
    rw [hcover, hhomotopy, hpower, circleOneFundamentalGroupEquiv_power,
      ← integerMultipleHom_nat_apply]
    norm_num

abbrev TrefoilCoverPushout :=
  CoverPushout trefoilCover trefoilSphereBasepoint trefoilSphereBasepoint_mem

def coverPushoutToTrefoilPiece (i : Fin 2) :
    FundamentalGroup (TrefoilPiece i) (trefoilCoverPieceBase i) →*
      TrefoilPushout.TrefoilAmalgam :=
  (Monoid.PushoutI.of (φ := TrefoilPushout.trefoilDiagram) i).comp
    (pieceFundamentalGroupEquiv i).toMonoidHom

def coverPushoutToTrefoilBase :
    FundamentalGroup TrefoilOverlap trefoilCoverOverlapBase →*
      TrefoilPushout.TrefoilAmalgam :=
  (Monoid.PushoutI.base TrefoilPushout.trefoilDiagram).comp
    overlapFundamentalGroupEquiv.toMonoidHom

theorem coverPushoutToTrefoil_commutes (i : Fin 2) :
    (coverPushoutToTrefoilPiece i).comp
        (coverDiagram trefoilCover trefoilSphereBasepoint trefoilSphereBasepoint_mem i) =
      coverPushoutToTrefoilBase := by
  apply MonoidHom.ext
  intro gamma
  have hdiagram := congrArg (fun hom => hom gamma) (coverDiagram_commutes_integer i)
  have hpushout := congrArg (fun hom => hom (overlapFundamentalGroupEquiv gamma))
    (Monoid.PushoutI.of_comp_eq_base (φ := TrefoilPushout.trefoilDiagram) i)
  simp only [coverPushoutToTrefoilPiece, coverPushoutToTrefoilBase,
    MonoidHom.comp_apply] at hdiagram hpushout ⊢
  rw [hdiagram]
  exact hpushout

def coverPushoutToTrefoil : TrefoilCoverPushout →* TrefoilPushout.TrefoilAmalgam :=
  Monoid.PushoutI.lift coverPushoutToTrefoilPiece coverPushoutToTrefoilBase
    coverPushoutToTrefoil_commutes

theorem coverDiagram_commutes_integer_symm (i : Fin 2) :
    (pieceFundamentalGroupEquiv i).symm.toMonoidHom.comp
        (TrefoilPushout.trefoilDiagram i) =
      (coverDiagram trefoilCover trefoilSphereBasepoint trefoilSphereBasepoint_mem i).comp
        overlapFundamentalGroupEquiv.symm.toMonoidHom := by
  apply MonoidHom.ext
  intro z
  apply (pieceFundamentalGroupEquiv i).injective
  have h := congrArg (fun hom => hom (overlapFundamentalGroupEquiv.symm z))
    (coverDiagram_commutes_integer i)
  calc
    pieceFundamentalGroupEquiv i
        ((pieceFundamentalGroupEquiv i).symm.toMonoidHom
          ((TrefoilPushout.trefoilDiagram i) z)) =
        (TrefoilPushout.trefoilDiagram i) z :=
      (pieceFundamentalGroupEquiv i).apply_symm_apply _
    _ = pieceFundamentalGroupEquiv i
        ((coverDiagram trefoilCover trefoilSphereBasepoint trefoilSphereBasepoint_mem i)
          (overlapFundamentalGroupEquiv.symm.toMonoidHom z)) := by
      change pieceFundamentalGroupEquiv i
          ((coverDiagram trefoilCover trefoilSphereBasepoint trefoilSphereBasepoint_mem i)
            (overlapFundamentalGroupEquiv.symm z)) =
        (TrefoilPushout.trefoilDiagram i)
          (overlapFundamentalGroupEquiv
            (overlapFundamentalGroupEquiv.symm z)) at h
      rw [overlapFundamentalGroupEquiv.apply_symm_apply] at h
      exact h.symm

def trefoilToCoverPushoutPiece (i : Fin 2) :
    TrefoilPushout.IntegerGroup →* TrefoilCoverPushout :=
  (Monoid.PushoutI.of
      (φ := coverDiagram trefoilCover trefoilSphereBasepoint trefoilSphereBasepoint_mem) i).comp
    (pieceFundamentalGroupEquiv i).symm.toMonoidHom

def trefoilToCoverPushoutBase : TrefoilPushout.IntegerGroup →* TrefoilCoverPushout :=
  (Monoid.PushoutI.base
      (coverDiagram trefoilCover trefoilSphereBasepoint trefoilSphereBasepoint_mem)).comp
    overlapFundamentalGroupEquiv.symm.toMonoidHom

theorem trefoilToCoverPushout_commutes (i : Fin 2) :
    (trefoilToCoverPushoutPiece i).comp (TrefoilPushout.trefoilDiagram i) =
      trefoilToCoverPushoutBase := by
  apply MonoidHom.ext
  intro z
  have hdiagram := congrArg (fun hom => hom z) (coverDiagram_commutes_integer_symm i)
  have hpushout := congrArg
    (fun hom => hom (overlapFundamentalGroupEquiv.symm z))
    (Monoid.PushoutI.of_comp_eq_base
      (φ := coverDiagram trefoilCover trefoilSphereBasepoint trefoilSphereBasepoint_mem) i)
  simp only [trefoilToCoverPushoutPiece, trefoilToCoverPushoutBase,
    MonoidHom.comp_apply] at hdiagram hpushout ⊢
  rw [hdiagram]
  exact hpushout

def trefoilToCoverPushout : TrefoilPushout.TrefoilAmalgam →* TrefoilCoverPushout :=
  Monoid.PushoutI.lift trefoilToCoverPushoutPiece trefoilToCoverPushoutBase
    trefoilToCoverPushout_commutes

theorem trefoilToCoverPushout_comp_coverPushoutToTrefoil :
    trefoilToCoverPushout.comp coverPushoutToTrefoil = MonoidHom.id TrefoilCoverPushout := by
  apply Monoid.PushoutI.hom_ext_nonempty
  intro i
  apply MonoidHom.ext
  intro gamma
  simp [trefoilToCoverPushout, coverPushoutToTrefoil, coverPushoutToTrefoilPiece,
    trefoilToCoverPushoutPiece]

theorem coverPushoutToTrefoil_comp_trefoilToCoverPushout :
    coverPushoutToTrefoil.comp trefoilToCoverPushout =
      MonoidHom.id TrefoilPushout.TrefoilAmalgam := by
  apply Monoid.PushoutI.hom_ext_nonempty
  intro i
  apply MonoidHom.ext
  intro z
  simp [trefoilToCoverPushout, coverPushoutToTrefoil, coverPushoutToTrefoilPiece,
    trefoilToCoverPushoutPiece]

def coverPushoutEquivTrefoilAmalgam :
    TrefoilCoverPushout ≃* TrefoilPushout.TrefoilAmalgam :=
  MonoidHom.toMulEquiv coverPushoutToTrefoil trefoilToCoverPushout
    trefoilToCoverPushout_comp_coverPushoutToTrefoil
    coverPushoutToTrefoil_comp_trefoilToCoverPushout

instance : PathConnectedSpace SphereTorusComplement := by
  rw [pathConnectedSpace_iff_univ, ← trefoilCover_union]
  apply IsPathConnected.union
  · exact isPathConnected_iff_pathConnectedSpace.mpr (by infer_instance)
  · exact isPathConnected_iff_pathConnectedSpace.mpr (by infer_instance)
  · exact ⟨trefoilSphereBasepoint, trefoilSphereBasepoint_mem⟩

noncomputable def trefoilSphereFundamentalGroupEquiv :
    FundamentalGroup SphereTorusComplement trefoilSphereBasepoint ≃*
      Submission.Algebra.TrefoilPresentation :=
  ((coverPushoutEquivFundamentalGroup trefoilCover trefoilSphereBasepoint
      trefoilSphereBasepoint_mem trefoilCover_open trefoilCover_union).symm.trans
    coverPushoutEquivTrefoilAmalgam).trans
      TrefoilPushout.trefoilPushoutEquivPresentation

noncomputable def ambientTorusFundamentalGroupEquiv :
    FundamentalGroup
        (Submission.CompactInvariant.AmbientKnotComplement Submission.Helpers.torusKnot)
        (Submission.CompactInvariant.ambientCoe Submission.Helpers.torusKnot
          Submission.Trefoil.torusBasepoint) ≃*
      Submission.Algebra.TrefoilPresentation :=
  (Submission.Invariant.fundamentalGroupMulEquivOfHomeomorph
      ambientTorusSphereComplementHomeomorph
      (Submission.CompactInvariant.ambientCoe Submission.Helpers.torusKnot
        Submission.Trefoil.torusBasepoint)).trans
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath
        (ambientTorusSphereComplementHomeomorph
          (Submission.CompactInvariant.ambientCoe Submission.Helpers.torusKnot
            Submission.Trefoil.torusBasepoint))
        trefoilSphereBasepoint)).trans trefoilSphereFundamentalGroupEquiv)

theorem ambientRepCount_torusBasepoint :
    Submission.CompactInvariant.ambientRepCount Submission.Helpers.torusKnot
        (Submission.CompactInvariant.ambientCoe Submission.Helpers.torusKnot
          Submission.Trefoil.torusBasepoint) = 12 := by
  unfold Submission.CompactInvariant.ambientRepCount
  rw [Nat.card_congr
    (MulEquiv.monoidHomCongrLeftEquiv ambientTorusFundamentalGroupEquiv)]
  exact Submission.Algebra.trefoilPresentation_d3_hom_card

end

end Submission.TrefoilFundamentalGroup
