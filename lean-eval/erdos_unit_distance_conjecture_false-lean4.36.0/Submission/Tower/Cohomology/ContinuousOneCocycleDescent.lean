import Submission.Tower.Cohomology.TowerUnits
import Submission.Tower.FiniteTopologicalRank
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Finite-stage descent of continuous tower-unit one-cocycles

For a cubic base field, every finite stage of the maximal unramified
pro-three tower has odd absolute degree.  Consequently its unit group, and
hence the directed union of all stage unit groups, has no nontrivial
three-primary torsion.

This turns value descent for a continuous one-cocycle into genuine quotient
descent.  On the subgroup fixing a common value stage, the cocycle equation
becomes the homomorphism equation.  Continuity and the pro-three finite
quotients force that homomorphism to have three-primary image, so it is
trivial.  The cocycle therefore factors through the finite coset quotient by
the stage-fixing subgroup.
-/

namespace Submission.Tower.TowerUnits

open NumberField
open scoped NumberField

set_option linter.style.haveILetI false

variable (F : Type) [Field F] [NumberField F]

/-- Every finite Galois stage inside the maximal unramified pro-three field
has a finite three-group as its Galois group. -/
theorem stageGalois_isPGroup
    (L : FiniteStageUnitNorms.Stage F) :
    IsPGroup 3 (L.field ≃ₐ[F] L.field) := by
  letI : Fact (Nat.Prime 3) := Nat.fact_prime_three
  let res : TowerGaloisGroup F →* (L.field ≃ₐ[F] L.field) :=
    AlgEquiv.restrictNormalHom L.field
  have hresSurj : Function.Surjective res :=
    maximalUnramified_restrictNormalHom_surjective F 3 L.field
  have hresCont : Continuous res :=
    InfiniteGalois.restrictNormalHom_continuous L.field
  have hkerOpen : IsOpen (res.ker : Set (TowerGaloisGroup F)) := by
    change IsOpen (res ⁻¹' ({1} : Set (L.field ≃ₐ[F] L.field)))
    exact (isOpen_discrete {1}).preimage hresCont
  have hpQuot : IsPGroup 3 (TowerGaloisGroup F ⧸ res.ker) :=
    FiniteTopologicalRank.isPGroup_quotient_of_open_normal F 3 res.ker hkerOpen
  exact hpQuot.of_equiv
    (QuotientGroup.quotientKerEquivOfSurjective res hresSurj)

/-- A finite stage over a cubic base has odd absolute degree. -/
theorem stage_finrank_odd
    (hcubic : Module.finrank ℚ F = 3)
    (L : FiniteStageUnitNorms.Stage F) :
    Odd (Module.finrank ℚ L.field) := by
  letI : Fact (Nat.Prime 3) := Nat.fact_prime_three
  obtain ⟨k, hk⟩ :=
    (IsPGroup.iff_card.mp (stageGalois_isPGroup F L))
  have hrel : Module.finrank F L.field = 3 ^ k := by
    rw [← IsGalois.card_aut_eq_finrank]
    exact hk
  rw [← Module.finrank_mul_finrank ℚ F L.field, hcubic, hrel]
  exact (show Odd 3 by decide).mul ((show Odd 3 by decide).pow)

/-- A finite-stage unit killed by a power of three is trivial. -/
theorem stageUnit_eq_one_of_pow_three_pow_eq_one
    (hcubic : Module.finrank ℚ F = 3)
    (L : FiniteStageUnitNorms.Stage F)
    (u : FiniteStageUnitNorms.UnitGroup L.field) (k : ℕ)
    (hu : u ^ (3 ^ k) = 1) : u = 1 := by
  have huTorsion : u ∈ NumberField.Units.torsion L.field := by
    rw [NumberField.Units.torsion, CommGroup.mem_torsion,
      isOfFinOrder_iff_pow_eq_one]
    exact ⟨3 ^ k, by positivity, hu⟩
  let z : NumberField.Units.torsion L.field := ⟨u, huTorsion⟩
  rcases NumberField.Units.torsion_eq_one_or_neg_one_of_odd_finrank
      (stage_finrank_odd F hcubic L) z with h1 | hneg
  · exact h1
  · have hpowOdd : Odd (3 ^ k) := (show Odd 3 by decide).pow
    have hnegU : u = -1 := hneg
    rw [hnegU, hpowOdd.neg_one_pow] at hu
    have hne : (-1 : FiniteStageUnitNorms.UnitGroup L.field) ≠ 1 := by
      intro h
      have hv := congrArg
        (fun v : FiniteStageUnitNorms.UnitGroup L.field ↦
          (v.val : L.field)) h
      exact (show (-1 : L.field) ≠ 1 by norm_num) hv
    exact (hne hu).elim

/-- The full tower-unit group has no nontrivial three-primary torsion. -/
theorem towerUnit_eq_one_of_pow_three_pow_eq_one
    (hcubic : Module.finrank ℚ F = 3)
    (u : TowerUnitGroup F) (k : ℕ)
    (hu : u ^ (3 ^ k) = 1) : u = 1 := by
  obtain ⟨L, uL, huL⟩ := exists_stageUnit_preimage F u
  have huLpow : uL ^ (3 ^ k) = 1 := by
    apply stageUnitMap_injective F L
    rw [map_pow, huL, hu, map_one]
  have huMapOne : stageUnitMap F L uL = 1 := by
    exact congrArg (stageUnitMap F L)
      (stageUnit_eq_one_of_pow_three_pow_eq_one F hcubic L uL k huLpow) |>.trans
        (map_one (stageUnitMap F L))
  exact huL.symm.trans huMapOne

/-- A continuous homomorphism from an open subgroup of the tower Galois
group to the tower-unit group is trivial. -/
theorem continuousMonoidHom_openSubgroup_eq_one
    (hcubic : Module.finrank ℚ F = 3)
    (H : Subgroup (TowerGaloisGroup F))
    (hHOpen : IsOpen (H : Set (TowerGaloisGroup F)))
    (φ : H →* TowerUnitGroup F) (hφ : Continuous φ) :
    ∀ h : H, φ h = 1 := by
  letI : Fact (Nat.Prime 3) := Nat.fact_prime_three
  have hkerOpen : IsOpen (φ.ker : Set H) := by
    change IsOpen (φ ⁻¹' ({1} : Set (TowerUnitGroup F)))
    exact (isOpen_discrete {1}).preimage hφ
  let W : Set (TowerGaloisGroup F) :=
    Subtype.val '' (φ.ker : Set H)
  have hWOpen : IsOpen W :=
    hHOpen.isOpenMap_subtype_val _ hkerOpen
  have h1W : (1 : TowerGaloisGroup F) ∈ W := by
    refine ⟨1, ?_, rfl⟩
    exact MonoidHom.mem_ker.mpr (map_one φ)
  obtain ⟨N, hNW⟩ :=
    set_option synthInstance.maxHeartbeats 400000 in
    ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hWOpen h1W
  have hpQuot : IsPGroup 3 (TowerGaloisGroup F ⧸ N.toSubgroup) :=
    FiniteTopologicalRank.isPGroup_quotient_of_open_normal
      F 3 N.toSubgroup N.isOpen
  intro h
  obtain ⟨k, hk⟩ := hpQuot (QuotientGroup.mk (h : TowerGaloisGroup F))
  have hpowN : (h : TowerGaloisGroup F) ^ (3 ^ k) ∈ N := by
    exact (QuotientGroup.eq_one_iff _).mp hk
  obtain ⟨h', hh'ker, hh'val⟩ := hNW hpowN
  have hh' : h' = h ^ (3 ^ k) := by
    apply Subtype.ext
    exact hh'val
  have hφpow : (φ h) ^ (3 ^ k) = 1 := by
    rw [← map_pow]
    exact MonoidHom.mem_ker.mp (hh' ▸ hh'ker)
  exact towerUnit_eq_one_of_pow_three_pow_eq_one F hcubic (φ h) k hφpow

/-- A member of the subgroup fixing a finite stage acts trivially on every
unit coming from that stage. -/
theorem smul_stageUnitMap_eq_self_of_mem_fixingSubgroup
    (L : FiniteStageUnitNorms.Stage F)
    (σ : TowerGaloisGroup F) (σmem : σ ∈ L.field.fixingSubgroup)
    (u : FiniteStageUnitNorms.UnitGroup L.field) :
    σ • stageUnitMap F L u = stageUnitMap F L u := by
  rw [smul_stageUnitMap]
  apply congrArg (stageUnitMap F L)
  apply Units.ext
  apply RingOfIntegers.ext
  change AlgEquiv.restrictNormalHom L.field σ (u.val : L.field) =
    (u.val : L.field)
  apply Subtype.ext
  rw [AlgEquiv.restrictNormalHom_apply]
  exact (IntermediateField.mem_fixingSubgroup_iff L.field σ).mp σmem
    (u.val : L.field) (u.val : L.field).property

/-- Multiplicative continuous one-cocycle equation for the tower-unit
action. -/
def IsContinuousOneCocycle
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F)) : Prop :=
  ∀ g h : TowerGaloisGroup F, f (g * h) = f g * g • f h

theorem IsContinuousOneCocycle.map_one
    {f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F)}
    (hf : IsContinuousOneCocycle F f) : f 1 = 1 := by
  have h := hf 1 1
  simp only [one_mul, one_smul] at h
  nth_rewrite 1 [← mul_one (f 1)] at h
  exact (mul_left_cancel h).symm

/-- On the subgroup fixing a value stage, a one-cocycle is an ordinary
homomorphism because that subgroup acts trivially on all its values. -/
noncomputable def oneCocycleFixingHom
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (hf : IsContinuousOneCocycle F f)
    (L : FiniteStageUnitNorms.Stage F)
    (hvalues : ∀ g : TowerGaloisGroup F,
      ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uL = f g) :
    L.field.fixingSubgroup →* TowerUnitGroup F where
  toFun h := f h
  map_one' := hf.map_one
  map_mul' h k := by
    change f ((h : TowerGaloisGroup F) * (k : TowerGaloisGroup F)) =
      f h * f k
    rw [hf]
    obtain ⟨uL, huL⟩ := hvalues k
    have hfix : (h : TowerGaloisGroup F) • f k = f k := by
      rw [← huL]
      exact smul_stageUnitMap_eq_self_of_mem_fixingSubgroup
        F L h h.property uL
    rw [hfix]

theorem oneCocycleFixingHom_continuous
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (hf : IsContinuousOneCocycle F f)
    (L : FiniteStageUnitNorms.Stage F)
    (hvalues : ∀ g : TowerGaloisGroup F,
      ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uL = f g) :
    Continuous (oneCocycleFixingHom F f hf L hvalues) :=
  f.continuous.comp continuous_subtype_val

/-- A one-cocycle with values in a stage is trivial on its stage-fixing
subgroup. -/
theorem oneCocycle_eq_one_on_fixingSubgroup
    (hcubic : Module.finrank ℚ F = 3)
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (hf : IsContinuousOneCocycle F f)
    (L : FiniteStageUnitNorms.Stage F)
    (hvalues : ∀ g : TowerGaloisGroup F,
      ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uL = f g) :
    ∀ h : L.field.fixingSubgroup, f h = 1 := by
  letI : IsGalois F (TowerField F) :=
    MaxUnramifiedProPGaloisGroup.isGalois_maximalUnramifiedProPF F 3
  have hopen : IsOpen
      (L.field.fixingSubgroup : Set (TowerGaloisGroup F)) :=
    (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois L.field).mpr
      ⟨inferInstance, inferInstance⟩ |>.1
  exact continuousMonoidHom_openSubgroup_eq_one F hcubic
    L.field.fixingSubgroup hopen
    (oneCocycleFixingHom F f hf L hvalues)
    (oneCocycleFixingHom_continuous F f hf L hvalues)

/-- A one-cocycle with values in a stage is constant on right cosets of its
stage-fixing subgroup. -/
theorem oneCocycle_mul_fixing_eq
    (hcubic : Module.finrank ℚ F = 3)
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (hf : IsContinuousOneCocycle F f)
    (L : FiniteStageUnitNorms.Stage F)
    (hvalues : ∀ g : TowerGaloisGroup F,
      ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uL = f g)
    (g : TowerGaloisGroup F) (h : L.field.fixingSubgroup) :
    f (g * h) = f g := by
  rw [hf, oneCocycle_eq_one_on_fixingSubgroup F hcubic f hf L hvalues h,
    smul_one, mul_one]

/-- Every continuous one-cocycle has one finite normal stage containing all
of its values. -/
theorem exists_oneCocycle_valueStage
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F)) :
    ∃ L : FiniteStageUnitNorms.Stage F,
      ∀ g : TowerGaloisGroup F,
        ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
          stageUnitMap F L uL = f g := by
  letI : Fact (Nat.Prime 3) := Nat.fact_prime_three
  exact exists_stageUnit_preimages_continuousMap F f

/-- A continuous one-cocycle on a cubic tower factors through the finite
left-coset quotient by the subgroup fixing a common value stage.  The
descended map still has all values in that same stage. -/
theorem exists_oneCocycle_finiteStage_factorization
    (hcubic : Module.finrank ℚ F = 3)
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (hf : IsContinuousOneCocycle F f) :
    ∃ (L : FiniteStageUnitNorms.Stage F)
      (fL : ContinuousMap
        (TowerGaloisGroup F ⧸ L.field.fixingSubgroup)
        (TowerUnitGroup F)),
      (∀ g : TowerGaloisGroup F,
        fL (QuotientGroup.mk g) = f g) ∧
      ∀ q : TowerGaloisGroup F ⧸ L.field.fixingSubgroup,
        ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
          stageUnitMap F L uL = fL q := by
  classical
  letI : Fact (Nat.Prime 3) := Nat.fact_prime_three
  obtain ⟨L, hvalues⟩ := exists_oneCocycle_valueStage F f
  letI : IsGalois F (TowerField F) :=
    MaxUnramifiedProPGaloisGroup.isGalois_maximalUnramifiedProPF F 3
  have hOpenNormal :
      IsOpen (L.field.fixingSubgroup : Set (TowerGaloisGroup F)) ∧
        L.field.fixingSubgroup.Normal :=
    (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois L.field).mpr
      ⟨inferInstance, inferInstance⟩
  letI : L.field.fixingSubgroup.Normal := hOpenNormal.2
  letI : DiscreteTopology
      (TowerGaloisGroup F ⧸ L.field.fixingSubgroup) :=
    QuotientGroup.discreteTopology hOpenNormal.1
  let fLfun :
      (TowerGaloisGroup F ⧸ L.field.fixingSubgroup) →
        TowerUnitGroup F := fun q ↦
    q.liftOn' f (by
      intro a b hab
      rw [QuotientGroup.leftRel_eq] at hab
      let h : L.field.fixingSubgroup := ⟨a⁻¹ * b, hab⟩
      have hconst :=
        oneCocycle_mul_fixing_eq F hcubic f hf L hvalues a h
      have hah : a * (h : TowerGaloisGroup F) = b := by
        dsimp only [h]
        group
      exact hconst.symm.trans (congrArg f hah))
  let fL : ContinuousMap
      (TowerGaloisGroup F ⧸ L.field.fixingSubgroup)
      (TowerUnitGroup F) :=
    ⟨fLfun, continuous_of_discreteTopology⟩
  refine ⟨L, fL, ?_, ?_⟩
  · intro g
    rfl
  · intro q
    induction q using Quotient.inductionOn' with
    | _ g =>
      simpa [fL, fLfun] using hvalues g

end Submission.Tower.TowerUnits

