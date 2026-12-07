import Mathlib

open CategoryTheory
open Finsupp

/-!
# A low-degree universal-coefficient bound for finite groups

This file constructs the restriction map from ordinary H²(G, ZMod 3) to
ZMod 3-valued characters of integral H₂(G, ℤ) directly on Mathlib's
inhomogeneous bar chains.  It proves that the map is onto and controls its
kernel by ordinary H¹.  The resulting theorem is the exact group-theoretic
front end needed by the finite Shafarevich--Koch argument.
-/

namespace Submission.ShafarevichKoch.UniversalCoefficient

set_option linter.style.haveILetI false

noncomputable section

variable (G : Type) [Group G]

abbrev IZ : Rep ℤ G := Rep.trivial ℤ G ℤ
abbrev F3 : Rep (ZMod 3) G := Rep.trivial (ZMod 3) G (ZMod 3)

def intToF3Mul (a : ZMod 3) : ℤ →+ ZMod 3 where
  toFun n := n • a
  map_zero' := zero_zsmul a
  map_add' m n := add_zsmul a m n

def evalOne (f : G → ZMod 3) : (G →₀ ℤ) →+ ZMod 3 :=
  Finsupp.liftAddHom fun g ↦ intToF3Mul (f g)

def evalTwo (f : G × G → ZMod 3) : (G × G →₀ ℤ) →+ ZMod 3 :=
  Finsupp.liftAddHom fun gh ↦ intToF3Mul (f gh)

def evalThree (f : G × G × G → ZMod 3) :
    (G × G × G →₀ ℤ) →+ ZMod 3 :=
  Finsupp.liftAddHom fun ghi ↦ intToF3Mul (f ghi)

omit [Group G] in
@[simp] theorem evalOne_single (f : G → ZMod 3) (g : G) (n : ℤ) :
    evalOne G f (single g n) = n • f g := by
  simp [evalOne, intToF3Mul]

omit [Group G] in
@[simp] theorem evalTwo_single (f : G × G → ZMod 3)
    (gh : G × G) (n : ℤ) :
    evalTwo G f (single gh n) = n • f gh := by
  simp [evalTwo, intToF3Mul]

omit [Group G] in
@[simp] theorem evalThree_single (f : G × G × G → ZMod 3)
    (ghi : G × G × G) (n : ℤ) :
    evalThree G f (single ghi n) = n • f ghi := by
  simp [evalThree, intToF3Mul]

omit [Group G] in
@[simp] theorem evalTwo_zero (z : G × G →₀ ℤ) :
    evalTwo G 0 z = 0 := by
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add gh n z hgh hz ih => simp [ih]

omit [Group G] in
theorem evalTwo_add (f g : G × G → ZMod 3) (z : G × G →₀ ℤ) :
    evalTwo G (f + g) z = evalTwo G f z + evalTwo G g z := by
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add gh n z hgh hz ih => simp [ih]; ac_rfl

omit [Group G] in
@[simp] theorem evalThree_zero (z : G × G × G →₀ ℤ) :
    evalThree G 0 z = 0 := by
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add ghi n z hghi hz ih => simp [ih]

theorem eval_d21 (f : G → ZMod 3) (z : G × G →₀ ℤ) :
    evalOne G f (groupHomology.d₂₁ (IZ G) z) =
      evalTwo G (groupCohomology.d₁₂ (F3 G) f) z := by
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add gh n z hgh hz ih =>
      simp only [map_add, ih]
      rw [groupHomology.d₂₁_single]
      simp [groupCohomology.d₁₂, sub_eq_add_neg]

theorem eval_d32 (f : G × G → ZMod 3)
    (z : G × G × G →₀ ℤ) :
    evalTwo G f (groupHomology.d₃₂ (IZ G) z) =
      evalThree G (groupCohomology.d₂₃ (F3 G) f) z := by
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add ghi n z hghi hz ih =>
      simp only [map_add, ih]
      rw [groupHomology.d₃₂_single]
      simp [groupCohomology.d₂₃, sub_eq_add_neg]

abbrev IntegralH2 := groupHomology.H2 (IZ G)

abbrev SchurCharacters := IntegralH2 G →+ ZMod 3

local instance schurCharactersModule : Module (ZMod 3) (SchurCharacters G) :=
  @AddMonoidHom.instModule (ZMod 3) (IntegralH2 G) (ZMod 3)
    inferInstance inferInstance inferInstance inferInstance

def integralCycleCharacter
    (c : groupCohomology.cocycles₂ (F3 G)) :
    groupHomology.cycles₂ (IZ G) →+ ZMod 3 :=
  (evalTwo G c).comp (groupHomology.cycles₂ (IZ G)).subtype.toAddMonoidHom

theorem integralCycleCharacter_kills_boundaries
    (c : groupCohomology.cocycles₂ (F3 G)) :
    (groupHomology.H2π (IZ G)).hom.toAddMonoidHom.ker ≤
      (integralCycleCharacter G c).ker := by
  intro z hz
  rw [AddMonoidHom.mem_ker] at hz ⊢
  have hz' := (groupHomology.H2π_eq_zero_iff z).mp hz
  obtain ⟨b, hb⟩ := hz'
  change evalTwo G c z = 0
  rw [← hb]
  rw [eval_d32]
  rw [show groupCohomology.d₂₃ (F3 G) c = 0 from c.property]
  exact evalThree_zero G b

noncomputable def integralH2Character
    (c : groupCohomology.cocycles₂ (F3 G)) : SchurCharacters G :=
  (groupHomology.H2π (IZ G)).hom.toAddMonoidHom.liftOfSurjective
    ((ModuleCat.epi_iff_surjective (groupHomology.H2π (IZ G))).mp inferInstance)
    ⟨integralCycleCharacter G c,
      integralCycleCharacter_kills_boundaries G c⟩

@[simp] theorem integralH2Character_H2π
    (c : groupCohomology.cocycles₂ (F3 G))
    (z : groupHomology.cycles₂ (IZ G)) :
    integralH2Character G c (groupHomology.H2π (IZ G) z) =
      evalTwo G c z := by
  exact AddMonoidHom.liftOfRightInverse_comp_apply
    (groupHomology.H2π (IZ G)).hom.toAddMonoidHom
    (Function.surjInv
      ((ModuleCat.epi_iff_surjective (groupHomology.H2π (IZ G))).mp inferInstance))
    (Function.rightInverse_surjInv
      ((ModuleCat.epi_iff_surjective (groupHomology.H2π (IZ G))).mp inferInstance))
    ⟨integralCycleCharacter G c,
      integralCycleCharacter_kills_boundaries G c⟩ z

noncomputable def cocyclesToSchurCharacters :
    groupCohomology.cocycles₂ (F3 G) →+ SchurCharacters G where
  toFun := integralH2Character G
  map_zero' := by
    apply AddMonoidHom.ext
    intro h
    change integralH2Character G 0 h = 0
    induction h using groupHomology.H2_induction_on with
    | _ z =>
        rw [integralH2Character_H2π]
        exact evalTwo_zero G z
  map_add' c d := by
    apply AddMonoidHom.ext
    intro h
    change integralH2Character G (c + d) h =
      integralH2Character G c h + integralH2Character G d h
    induction h using groupHomology.H2_induction_on with
    | _ z =>
        rw [integralH2Character_H2π, integralH2Character_H2π,
          integralH2Character_H2π]
        change evalTwo G ((c : G × G → ZMod 3) + d) z =
          evalTwo G c z + evalTwo G d z
        exact evalTwo_add G c d z

theorem cocyclesToSchurCharacters_kills_coboundaries :
    (groupCohomology.H2π (F3 G)).hom.toAddMonoidHom.ker ≤
      (cocyclesToSchurCharacters G).ker := by
  intro c hc
  rw [AddMonoidHom.mem_ker] at hc ⊢
  have hc' := (groupCohomology.H2π_eq_zero_iff c).mp hc
  obtain ⟨f, hf⟩ := hc'
  apply AddMonoidHom.ext
  intro h
  change integralH2Character G c h = 0
  induction h using groupHomology.H2_induction_on with
  | _ z =>
      rw [integralH2Character_H2π]
      change evalTwo G c z = 0
      rw [← hf, ← eval_d21]
      rw [show groupHomology.d₂₁ (IZ G) z = 0 from z.property]
      simp

noncomputable def uctRestrictionAddHom :
    groupCohomology.H2 (F3 G) →+ SchurCharacters G :=
  (groupCohomology.H2π (F3 G)).hom.toAddMonoidHom.liftOfSurjective
    ((ModuleCat.epi_iff_surjective (groupCohomology.H2π (F3 G))).mp inferInstance)
    ⟨cocyclesToSchurCharacters G,
      cocyclesToSchurCharacters_kills_coboundaries G⟩

noncomputable def uctRestriction :
    groupCohomology.H2 (F3 G) →ₗ[ZMod 3] SchurCharacters G :=
  (uctRestrictionAddHom G).toZModLinearMap 3

@[simp] theorem uctRestriction_H2π
    (c : groupCohomology.cocycles₂ (F3 G)) :
    uctRestriction G (groupCohomology.H2π (F3 G) c) =
      integralH2Character G c := by
  exact AddMonoidHom.liftOfRightInverse_comp_apply
    (groupCohomology.H2π (F3 G)).hom.toAddMonoidHom
    (Function.surjInv
      ((ModuleCat.epi_iff_surjective (groupCohomology.H2π (F3 G))).mp inferInstance))
    (Function.rightInverse_surjInv
      ((ModuleCat.epi_iff_surjective (groupCohomology.H2π (F3 G))).mp inferInstance))
    ⟨cocyclesToSchurCharacters G,
      cocyclesToSchurCharacters_kills_coboundaries G⟩ c

section Finite

variable [Fintype G]

abbrev BoundaryOne := groupHomology.boundaries₁ (IZ G)

def boundaryMap : (G × G →₀ ℤ) →ₗ[ℤ] BoundaryOne G :=
  (groupHomology.d₂₁ (IZ G)).hom.rangeRestrict

omit [Fintype G] in
theorem boundaryMap_surjective : Function.Surjective (boundaryMap G) :=
  LinearMap.surjective_rangeRestrict _

noncomputable def boundarySection :
    BoundaryOne G →ₗ[ℤ] (G × G →₀ ℤ) :=
  Classical.choose ((boundaryMap G).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (boundaryMap_surjective G)))

theorem boundaryMap_comp_boundarySection :
    boundaryMap G ∘ₗ boundarySection G = LinearMap.id :=
  Classical.choose_spec ((boundaryMap G).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (boundaryMap_surjective G)))

noncomputable def cycleProjectionVal :
    (G × G →₀ ℤ) →ₗ[ℤ] (G × G →₀ ℤ) :=
  LinearMap.id - (boundarySection G).comp (boundaryMap G)

theorem cycleProjectionVal_mem (z : G × G →₀ ℤ) :
    cycleProjectionVal G z ∈ groupHomology.cycles₂ (IZ G) := by
  change groupHomology.d₂₁ (IZ G) (cycleProjectionVal G z) = 0
  change groupHomology.d₂₁ (IZ G)
    (z - boundarySection G (boundaryMap G z)) = 0
  rw [map_sub]
  have hsection :
      boundaryMap G (boundarySection G (boundaryMap G z)) = boundaryMap G z := by
    have h := LinearMap.congr_fun (boundaryMap_comp_boundarySection G) (boundaryMap G z)
    simpa using h
  have hval := congrArg Subtype.val hsection
  change groupHomology.d₂₁ (IZ G) (boundarySection G (boundaryMap G z)) =
    groupHomology.d₂₁ (IZ G) z at hval
  change groupHomology.d₂₁ (IZ G) z -
    groupHomology.d₂₁ (IZ G) (boundarySection G (boundaryMap G z)) = 0
  rw [hval, sub_self]

noncomputable def cycleProjection :
    (G × G →₀ ℤ) →ₗ[ℤ] groupHomology.cycles₂ (IZ G) :=
  (cycleProjectionVal G).codRestrict _ (cycleProjectionVal_mem G)

@[simp] theorem cycleProjection_apply_cycle
    (z : groupHomology.cycles₂ (IZ G)) :
    cycleProjection G z = z := by
  apply Subtype.ext
  change z - boundarySection G (boundaryMap G z) = z
  have hz : boundaryMap G z = 0 := by
    apply Subtype.ext
    exact z.property
  rw [hz, map_zero, sub_zero]

noncomputable def extendedCharacter (chi : SchurCharacters G) :
    (G × G →₀ ℤ) →ₗ[ℤ] ZMod 3 :=
  (chi.comp ((groupHomology.H2π (IZ G)).hom.toAddMonoidHom.comp
    (cycleProjection G).toAddMonoidHom)).toIntLinearMap

@[simp] theorem extendedCharacter_apply_cycle (chi : SchurCharacters G)
    (z : groupHomology.cycles₂ (IZ G)) :
    extendedCharacter G chi z = chi (groupHomology.H2π (IZ G) z) := by
  change chi (groupHomology.H2π (IZ G) (cycleProjection G z)) =
    chi (groupHomology.H2π (IZ G) z)
  rw [cycleProjection_apply_cycle]

noncomputable def liftedCochain (chi : SchurCharacters G) :
    G × G → ZMod 3 :=
  fun gh ↦ extendedCharacter G chi (single gh 1)

theorem evalTwo_liftedCochain (chi : SchurCharacters G)
    (z : G × G →₀ ℤ) :
    evalTwo G (liftedCochain G chi) z = extendedCharacter G chi z := by
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add gh n z hgh hz ih =>
      simp only [map_add, ih, evalTwo_single]
      congr 1
      change n • extendedCharacter G chi (single gh 1) =
        extendedCharacter G chi (single gh n)
      simpa using
        (map_zsmul (extendedCharacter G chi) n (single gh 1)).symm

theorem extendedCharacter_d32 (chi : SchurCharacters G)
    (b : G × G × G →₀ ℤ) :
    extendedCharacter G chi (groupHomology.d₃₂ (IZ G) b) = 0 := by
  let z : groupHomology.cycles₂ (IZ G) :=
    ⟨groupHomology.d₃₂ (IZ G) b,
      groupHomology.d₃₂_apply_mem_cycles₂ (A := IZ G) b⟩
  calc
    extendedCharacter G chi (groupHomology.d₃₂ (IZ G) b) =
        extendedCharacter G chi (z : G × G →₀ ℤ) := rfl
    _ = chi (groupHomology.H2π (IZ G) z) :=
      extendedCharacter_apply_cycle G chi z
    _ = 0 := by
      rw [show groupHomology.H2π (IZ G) z = 0 by
        rw [groupHomology.H2π_eq_zero_iff]
        exact ⟨b, rfl⟩, map_zero]

noncomputable def liftedCocycle (chi : SchurCharacters G) :
    groupCohomology.cocycles₂ (F3 G) := by
  refine ⟨liftedCochain G chi, ?_⟩
  apply funext
  intro ghi
  have h := eval_d32 G (liftedCochain G chi) (single ghi 1)
  simp only [evalThree_single, one_zsmul] at h
  rw [← h, evalTwo_liftedCochain, extendedCharacter_d32]
  rfl

theorem uctRestriction_liftedCocycle (chi : SchurCharacters G) :
    uctRestriction G (groupCohomology.H2π (F3 G) (liftedCocycle G chi)) = chi := by
  rw [uctRestriction_H2π]
  apply AddMonoidHom.ext
  intro h
  induction h using groupHomology.H2_induction_on with
  | _ z =>
      rw [integralH2Character_H2π]
      exact (evalTwo_liftedCochain G chi z).trans
        (extendedCharacter_apply_cycle G chi z)

theorem uctRestriction_surjective : Function.Surjective (uctRestriction G) := by
  intro chi
  exact ⟨groupCohomology.H2π (F3 G) (liftedCocycle G chi),
    uctRestriction_liftedCocycle G chi⟩

local instance groupCohomologyH2Finite :
    Module.Finite (ZMod 3) (groupCohomology.H2 (F3 G)) :=
  Module.Finite.of_surjective (groupCohomology.H2π (F3 G)).hom
    ((ModuleCat.epi_iff_surjective (groupCohomology.H2π (F3 G))).mp inferInstance)

local instance schurCharactersFinite :
    Module.Finite (ZMod 3) (SchurCharacters G) :=
  Module.Finite.of_surjective (uctRestriction G) (uctRestriction_surjective G)

abbrev ChainOneCharacters := (G →₀ ℤ) →+ ZMod 3

abbrev BoundaryOneCharacters := BoundaryOne G →+ ZMod 3

local instance chainOneCharactersModule : Module (ZMod 3) (ChainOneCharacters G) :=
  @AddMonoidHom.instModule (ZMod 3) (G →₀ ℤ) (ZMod 3)
    inferInstance inferInstance inferInstance inferInstance

local instance boundaryOneCharactersModule :
    Module (ZMod 3) (BoundaryOneCharacters G) :=
  @AddMonoidHom.instModule (ZMod 3) (BoundaryOne G) (ZMod 3)
    inferInstance inferInstance inferInstance inferInstance

local instance chainOneCharactersFinite :
    Module.Finite (ZMod 3) (ChainOneCharacters G) :=
  Module.Finite.equiv
    (addMonoidHomLequivInt (A := G →₀ ℤ) (B := ZMod 3) (ZMod 3)).symm

local instance boundaryOneCharactersFinite :
    Module.Finite (ZMod 3) (BoundaryOneCharacters G) :=
  Module.Finite.equiv
    (addMonoidHomLequivInt (A := BoundaryOne G) (B := ZMod 3) (ZMod 3)).symm

def restrictBoundary :
    ChainOneCharacters G →ₗ[ZMod 3] BoundaryOneCharacters G where
  toFun f := f.comp (BoundaryOne G).subtype.toAddMonoidHom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def boundaryCochain (beta : BoundaryOneCharacters G) : G × G → ZMod 3 :=
  fun gh ↦ beta (boundaryMap G (single gh 1))

omit [Fintype G] in
theorem evalTwo_boundaryCochain (beta : BoundaryOneCharacters G)
    (z : G × G →₀ ℤ) :
    evalTwo G (boundaryCochain G beta) z = beta (boundaryMap G z) := by
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add gh n z hgh hz ih =>
      simp only [map_add, ih, evalTwo_single]
      congr 1
      change n • beta (boundaryMap G (single gh 1)) =
        beta (boundaryMap G (single gh n))
      rw [← map_zsmul beta, ← map_zsmul (boundaryMap G)]
      congr 2
      simp

def boundaryCocycle (beta : BoundaryOneCharacters G) :
    groupCohomology.cocycles₂ (F3 G) := by
  refine ⟨boundaryCochain G beta, ?_⟩
  apply funext
  intro ghi
  have h := eval_d32 G (boundaryCochain G beta) (single ghi 1)
  simp only [evalThree_single, one_zsmul] at h
  rw [← h, evalTwo_boundaryCochain]
  have hzero : boundaryMap G (groupHomology.d₃₂ (IZ G) (single ghi 1)) = 0 := by
    apply Subtype.ext
    exact congr($(groupHomology.d₃₂_comp_d₂₁ (IZ G)) (single ghi 1))
  rw [hzero, map_zero]
  rfl

def boundaryCocycles :
    BoundaryOneCharacters G →+ groupCohomology.cocycles₂ (F3 G) where
  toFun := boundaryCocycle G
  map_zero' := by
    apply Subtype.ext
    funext gh
    simp [boundaryCocycle, boundaryCochain]
    rfl
  map_add' beta gamma := by
    apply Subtype.ext
    funext gh
    simp [boundaryCocycle, boundaryCochain]

noncomputable def boundaryClass :
    BoundaryOneCharacters G →ₗ[ZMod 3] groupCohomology.H2 (F3 G) :=
  ((groupCohomology.H2π (F3 G)).hom.toAddMonoidHom.comp
    (boundaryCocycles G)).toZModLinearMap 3

omit [Fintype G] in
theorem uctRestriction_boundaryClass (beta : BoundaryOneCharacters G) :
    uctRestriction G (boundaryClass G beta) = 0 := by
  change uctRestriction G
    (groupCohomology.H2π (F3 G) (boundaryCocycle G beta)) = 0
  rw [uctRestriction_H2π]
  apply AddMonoidHom.ext
  intro h
  change integralH2Character G (boundaryCocycle G beta) h = 0
  induction h using groupHomology.H2_induction_on with
  | _ z =>
      rw [integralH2Character_H2π]
      change evalTwo G (boundaryCochain G beta) z = 0
      rw [evalTwo_boundaryCochain]
      have hz : boundaryMap G z = 0 := by
        apply Subtype.ext
        exact z.property
      rw [hz, map_zero]

omit [Fintype G] in
theorem range_boundaryClass_le_ker_uctRestriction :
    LinearMap.range (boundaryClass G) ≤ LinearMap.ker (uctRestriction G) := by
  rintro _ ⟨beta, rfl⟩
  exact uctRestriction_boundaryClass G beta

def chainOneCochain (alpha : ChainOneCharacters G) : G → ZMod 3 :=
  fun g ↦ alpha (single g 1)

omit [Fintype G] [Group G] in
theorem evalOne_chainOneCochain (alpha : ChainOneCharacters G) (z : G →₀ ℤ) :
    evalOne G (chainOneCochain G alpha) z = alpha z := by
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add g n z hg hz ih =>
      simp only [map_add, ih, evalOne_single]
      congr 1
      change n • alpha (single g 1) = alpha (single g n)
      rw [← map_zsmul]
      congr 2
      simp

omit [Fintype G] in
theorem boundaryCochain_restrictBoundary (alpha : ChainOneCharacters G) :
    boundaryCochain G (restrictBoundary G alpha) =
      groupCohomology.d₁₂ (F3 G) (chainOneCochain G alpha) := by
  funext gh
  have h := eval_d21 G (chainOneCochain G alpha) (single gh 1)
  simp only [evalTwo_single, one_zsmul] at h
  rw [← h, evalOne_chainOneCochain]
  rfl

omit [Fintype G] in
theorem range_restrictBoundary_le_ker_boundaryClass :
    LinearMap.range (restrictBoundary G) ≤ LinearMap.ker (boundaryClass G) := by
  rintro _ ⟨alpha, rfl⟩
  change groupCohomology.H2π (F3 G)
    (boundaryCocycle G (restrictBoundary G alpha)) = 0
  rw [groupCohomology.H2π_eq_zero_iff]
  refine ⟨chainOneCochain G alpha, ?_⟩
  exact (boundaryCochain_restrictBoundary G alpha).symm

omit [Fintype G] in
theorem ker_uctRestriction_le_range_boundaryClass :
    LinearMap.ker (uctRestriction G) ≤ LinearMap.range (boundaryClass G) := by
  intro x hx
  rw [LinearMap.mem_ker] at hx
  induction x using groupCohomology.H2_induction_on with
  | _ c =>
      have hc : integralH2Character G c = 0 := by
        rw [uctRestriction_H2π] at hx
        exact hx
      have hker :
          (boundaryMap G).toAddMonoidHom.ker ≤ (evalTwo G c).ker := by
        intro z hz
        rw [AddMonoidHom.mem_ker] at hz ⊢
        let zc : groupHomology.cycles₂ (IZ G) := ⟨z, by
          change groupHomology.d₂₁ (IZ G) z = 0
          exact congrArg Subtype.val hz⟩
        change evalTwo G c z = 0
        rw [← integralH2Character_H2π G c zc, hc]
        rfl
      let beta : BoundaryOneCharacters G :=
        (boundaryMap G).toAddMonoidHom.liftOfSurjective
          (boundaryMap_surjective G) ⟨evalTwo G c, hker⟩
      refine ⟨beta, ?_⟩
      change groupCohomology.H2π (F3 G) (boundaryCocycle G beta) =
        groupCohomology.H2π (F3 G) c
      apply congrArg (groupCohomology.H2π (F3 G))
      apply Subtype.ext
      funext gh
      change beta (boundaryMap G (single gh 1)) = c gh
      rw [show beta (boundaryMap G (single gh 1)) =
        evalTwo G c (single gh 1) by
          exact AddMonoidHom.liftOfRightInverse_comp_apply
            (boundaryMap G).toAddMonoidHom
            (Function.surjInv (boundaryMap_surjective G))
            (Function.rightInverse_surjInv (boundaryMap_surjective G))
            ⟨evalTwo G c, hker⟩ (single gh 1)]
      simp

omit [Fintype G] in
theorem range_boundaryClass_eq_ker_uctRestriction :
    LinearMap.range (boundaryClass G) = LinearMap.ker (uctRestriction G) :=
  le_antisymm (range_boundaryClass_le_ker_uctRestriction G)
    (ker_uctRestriction_le_range_boundaryClass G)

noncomputable def kerRestrictToCocycle :
    LinearMap.ker (restrictBoundary G) →ₗ[ZMod 3]
      groupCohomology.cocycles₁ (F3 G) where
  toFun alpha := ⟨chainOneCochain G alpha, by
    change groupCohomology.d₁₂ (F3 G) (chainOneCochain G alpha) = 0
    have halpha := alpha.property
    rw [LinearMap.mem_ker] at halpha
    have h := boundaryCochain_restrictBoundary G (alpha : ChainOneCharacters G)
    rw [halpha] at h
    have hzero : boundaryCochain G 0 = 0 := by
      funext gh
      rfl
    rw [hzero] at h
    exact h.symm⟩
  map_add' _ _ := by
    apply Subtype.ext
    rfl
  map_smul' _ _ := by
    apply Subtype.ext
    rfl

omit [Fintype G] in
theorem kerRestrictToCocycle_injective :
    Function.Injective (kerRestrictToCocycle G) := by
  intro alpha beta h
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro z
  rw [← evalOne_chainOneCochain G alpha z,
    ← evalOne_chainOneCochain G beta z]
  have hfun := congrArg Subtype.val h
  change chainOneCochain G alpha = chainOneCochain G beta at hfun
  rw [hfun]

omit [Fintype G] in
theorem kerRestrictToCocycle_surjective :
    Function.Surjective (kerRestrictToCocycle G) := by
  intro c
  let alpha : ChainOneCharacters G := evalOne G c
  have halpha : restrictBoundary G alpha = 0 := by
    apply AddMonoidHom.ext
    intro b
    obtain ⟨z, hz⟩ := b.property
    change evalOne G c b = 0
    rw [← hz, eval_d21]
    rw [show groupCohomology.d₁₂ (F3 G) c = 0 from c.property]
    exact evalTwo_zero G z
  refine ⟨⟨alpha, halpha⟩, ?_⟩
  apply Subtype.ext
  funext g
  simp [kerRestrictToCocycle, chainOneCochain, alpha]

noncomputable def kerRestrictEquivCocycles :
    LinearMap.ker (restrictBoundary G) ≃ₗ[ZMod 3]
      groupCohomology.cocycles₁ (F3 G) :=
  LinearEquiv.ofBijective (kerRestrictToCocycle G)
    ⟨kerRestrictToCocycle_injective G, kerRestrictToCocycle_surjective G⟩

noncomputable def cocyclesOneEquivH1 :
    groupCohomology.cocycles₁ (F3 G) ≃ₗ[ZMod 3]
      groupCohomology.H1 (F3 G) :=
  (groupCohomology.cocycles₁IsoOfIsTrivial (F3 G)).toLinearEquiv.trans
    (groupCohomology.H1IsoOfIsTrivial (F3 G)).symm.toLinearEquiv

noncomputable def kerRestrictEquivH1 :
    LinearMap.ker (restrictBoundary G) ≃ₗ[ZMod 3]
      groupCohomology.H1 (F3 G) :=
  (kerRestrictEquivCocycles G).trans (cocyclesOneEquivH1 G)

abbrev IntegralH1 := groupHomology.H1 (IZ G)

noncomputable def integralH1Projection :
    (G →₀ ℤ) →ₗ[ℤ] IntegralH1 G :=
  (groupHomology.H1π (IZ G)).hom.comp
    (groupHomology.cycles₁IsoOfIsTrivial (IZ G)).inv.hom

omit [Fintype G] in
theorem integralH1Projection_surjective :
    Function.Surjective (integralH1Projection G) := by
  intro h
  induction h using groupHomology.H1_induction_on with
  | _ z =>
      refine ⟨z, ?_⟩
      change groupHomology.H1π (IZ G)
        ((groupHomology.cycles₁IsoOfIsTrivial (IZ G)).inv z) =
        groupHomology.H1π (IZ G) z
      apply congrArg (groupHomology.H1π (IZ G))
      apply Subtype.ext
      rfl

omit [Fintype G] in
theorem integralH1Projection_ker :
    LinearMap.ker (integralH1Projection G) = BoundaryOne G := by
  ext z
  change groupHomology.H1π (IZ G)
    ((groupHomology.cycles₁IsoOfIsTrivial (IZ G)).inv z) = 0 ↔
      z ∈ BoundaryOne G
  rw [groupHomology.H1π_eq_zero_iff]
  change ((groupHomology.cycles₁IsoOfIsTrivial (IZ G)).inv z :
    groupHomology.cycles₁ (IZ G)).1 ∈ BoundaryOne G ↔ z ∈ BoundaryOne G
  rw [groupHomology.cycles₁IsoOfIsTrivial_inv_apply]

noncomputable def chainOneQuotientEquivIntegralH1 :
    ((G →₀ ℤ) ⧸ BoundaryOne G) ≃ₗ[ℤ] IntegralH1 G :=
  (Submodule.quotEquivOfEq (BoundaryOne G)
    (LinearMap.ker (integralH1Projection G))
    (integralH1Projection_ker G).symm).trans
      (LinearMap.quotKerEquivOfSurjective (integralH1Projection G)
        (integralH1Projection_surjective G))

noncomputable def integralH1EquivAbelianization :
    IntegralH1 G ≃ₗ[ℤ] Additive (Group.Abelianization G) :=
  (groupHomology.H1AddEquivOfIsTrivial (IZ G)).toIntLinearEquiv.trans
    (TensorProduct.rid ℤ (Additive (Group.Abelianization G)))

noncomputable def chainOneQuotientEquivAbelianization :
    ((G →₀ ℤ) ⧸ BoundaryOne G) ≃ₗ[ℤ] Additive (Group.Abelianization G) :=
  (chainOneQuotientEquivIntegralH1 G).trans
    (integralH1EquivAbelianization G)

theorem boundaryOne_finrank_eq_chainOne :
    Module.finrank ℤ (BoundaryOne G) = Module.finrank ℤ (G →₀ ℤ) := by
  let e := chainOneQuotientEquivAbelianization G
  let _ : Finite ((G →₀ ℤ) ⧸ BoundaryOne G) :=
    Finite.of_equiv (Additive (Group.Abelianization G)) e.symm.toEquiv
  have hquot :
      Module.finrank ℤ ((G →₀ ℤ) ⧸ BoundaryOne G) = 0 := by
    rw [Module.finrank_eq_zero_iff]
    intro x
    refine ⟨(addOrderOf x : ℤ), ?_, ?_⟩
    · exact_mod_cast (Nat.ne_of_gt (addOrderOf_pos x))
    · simp
  have h := (BoundaryOne G).finrank_quotient_add_finrank
  rw [hquot, zero_add] at h
  exact h

theorem boundaryOneCharacters_finrank_eq_chainOneCharacters :
    Module.finrank (ZMod 3) (BoundaryOneCharacters G) =
      Module.finrank (ZMod 3) (ChainOneCharacters G) := by
  calc
    Module.finrank (ZMod 3) (BoundaryOneCharacters G) =
        Module.finrank (ZMod 3)
          (BoundaryOne G →ₗ[ℤ] ZMod 3) :=
      (addMonoidHomLequivInt (A := BoundaryOne G) (B := ZMod 3) (ZMod 3)).finrank_eq
    _ = Module.finrank ℤ (BoundaryOne G) *
        Module.finrank (ZMod 3) (ZMod 3) :=
      Module.finrank_linearMap ℤ (ZMod 3) (BoundaryOne G) (ZMod 3)
    _ = Module.finrank ℤ (BoundaryOne G) := by simp
    _ = Module.finrank ℤ (G →₀ ℤ) := boundaryOne_finrank_eq_chainOne G
    _ = Module.finrank ℤ (G →₀ ℤ) *
        Module.finrank (ZMod 3) (ZMod 3) := by simp
    _ = Module.finrank (ZMod 3)
          ((G →₀ ℤ) →ₗ[ℤ] ZMod 3) :=
      (Module.finrank_linearMap ℤ (ZMod 3) (G →₀ ℤ) (ZMod 3)).symm
    _ = Module.finrank (ZMod 3) (ChainOneCharacters G) :=
      (addMonoidHomLequivInt (A := G →₀ ℤ) (B := ZMod 3) (ZMod 3)).finrank_eq.symm

theorem finrank_ker_uctRestriction_le_h1 :
    Module.finrank (ZMod 3) (LinearMap.ker (uctRestriction G)) ≤
      Module.finrank (ZMod 3) (groupCohomology.H1 (F3 G)) := by
  have hsub :
      Module.finrank (ZMod 3) (LinearMap.range (restrictBoundary G)) ≤
        Module.finrank (ZMod 3) (LinearMap.ker (boundaryClass G)) :=
    Submodule.finrank_mono (range_restrictBoundary_le_ker_boundaryClass G)
  have hboundary := (boundaryClass G).finrank_range_add_finrank_ker
  have hrestrict := (restrictBoundary G).finrank_range_add_finrank_ker
  have hcharacters := boundaryOneCharacters_finrank_eq_chainOneCharacters G
  have hkerH1 := (kerRestrictEquivH1 G).finrank_eq
  rw [← range_boundaryClass_eq_ker_uctRestriction G]
  omega

theorem uct_finrank_bound :
    Module.finrank (ZMod 3) (groupCohomology.H2 (F3 G)) ≤
      Module.finrank (ZMod 3) (groupCohomology.H1 (F3 G)) +
        Module.finrank (ZMod 3) (SchurCharacters G) := by
  have hkernel := finrank_ker_uctRestriction_le_h1 G
  have hrank := (uctRestriction G).finrank_range_add_finrank_ker
  have hrange : LinearMap.range (uctRestriction G) = ⊤ :=
    LinearMap.range_eq_top.mpr (uctRestriction_surjective G)
  rw [hrange, finrank_top] at hrank
  omega

end Finite

end

end Submission.ShafarevichKoch.UniversalCoefficient
