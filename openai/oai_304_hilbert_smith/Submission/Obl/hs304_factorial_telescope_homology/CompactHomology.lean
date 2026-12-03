module

public import Submission.Seed.HSPort.hs_newman.RelativeCompactLifting
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris

/-!
# Compact witnesses for absolute singular homology

Every integral singular homology class comes from a compact subspace. A class
of a subspace which vanishes in the ambient space already vanishes after adjoining
one compact subset. These facts provide the elementwise homology comparison for
compactly cofinal increasing exhaustions.
-/

public section

set_option autoImplicit false

open CategoryTheory Set Function Mathoverflow1973
open SingularMayerVietoris
open Submission.Seed.HSPort.hs_newman.Relative

noncomputable section

namespace Submission.Obl.hs304_factorial_telescope_homology

variable {X : Type} [TopologicalSpace X]

/-- A chain supported in a subspace has a preimage under the chain inclusion. -/
theorem chain_lift_of_supported (U : Set X) (n : ℕ) (c : (chains X).X n)
    (hc : c ∈ chainSupport U n) :
    ∃ b : (chains U).X n, ((inclusion U).f n).hom b = c := hc

/-- A preimage of a cycle under a subspace inclusion is a cycle. -/
theorem cycle_of_inclusion_cycle (U : Set X) (n : ℕ) (b : (chains U).X n)
    (hb : ((chains X).d n (n - 1)).hom (((inclusion U).f n).hom b) = 0) :
    ((chains U).d n (n - 1)).hom b = 0 := by
  apply SingularMayerVietoris.subtypeInclusion_chain_injective U (n - 1)
  change ((inclusion U).f (n - 1)).hom _ = ((inclusion U).f (n - 1)).hom 0
  rw [map_zero]
  exact (congrArg (fun F : (chains U).X n ⟶ (chains X).X (n - 1) => F.hom b)
    ((inclusion U).comm n (n - 1))).symm.trans hb

/-- Every integral homology class is represented in a compact subspace. -/
theorem exists_compact_homology_lift (n : ℕ) (a : SingularHomology X n) :
    ∃ K : Set X, IsCompact K ∧ ∃ b : SingularHomology K n,
      singularHomologyMap (subtypeMap K) n b = a := by
  obtain ⟨c, rfl⟩ := ModuleHomology.cycleClass_surjective (chains X) n a
  have hc : c.val ∈ chainSupport (univ : Set X) n := by
    rw [chainSupport_univ]
    trivial
  obtain ⟨K, hK, _, hcK⟩ := chainSupport_exists_compact univ n c.val hc
  obtain ⟨b, hb⟩ := chain_lift_of_supported K n c.val hcK
  have hcycle : ((chains K).d n (n - 1)).hom b = 0 :=
    cycle_of_inclusion_cycle K n b (by rw [hb]; exact ModuleHomology.cycle_condition _ _ c)
  let cK := ModuleHomology.mkCycle (chains K) n b hcycle
  refine ⟨K, hK, ModuleHomology.cycleClass (chains K) n cK, ?_⟩
  change (HomologicalComplex.homologyMap (inclusion K) n).hom _ = _
  rw [ModuleHomology.homologyMap_cycleClass]
  congr 1
  apply Subtype.ext
  exact (ModuleHomology.mapCycles_val _ _ _).trans hb

/-- Vanishing in the ambient space has a compact bounding-chain witness. -/
theorem exists_compact_homology_zero_witness (U : Set X) (n : ℕ)
    (a : SingularHomology U n) (ha : singularHomologyMap (subtypeMap U) n a = 0) :
    ∃ K : Set X, IsCompact K ∧ ∀ (V : Set X) (hUV : U ⊆ V), K ⊆ V →
      singularHomologyMap (ContinuousMap.inclusion hUV) n a = 0 := by
  obtain ⟨c, rfl⟩ := ModuleHomology.cycleClass_surjective (chains U) n a
  change (HomologicalComplex.homologyMap (inclusion U) n).hom _ = 0 at ha
  rw [ModuleHomology.homologyMap_cycleClass] at ha
  obtain ⟨b, hb⟩ := (ModuleHomology.cycleClass_eq_zero_iff _ _ _).mp ha
  have hbuniv : b ∈ chainSupport (univ : Set X) (n + 1) := by
    rw [chainSupport_univ]
    trivial
  obtain ⟨K, hK, _, hbK⟩ := chainSupport_exists_compact univ (n + 1) b hbuniv
  refine ⟨K, hK, ?_⟩
  intro V hUV hKV
  obtain ⟨bV, hbV⟩ := chain_lift_of_supported V (n + 1) b
    (chainSupport_mono hKV (n + 1) hbK)
  change (HomologicalComplex.homologyMap (chainMap (ContinuousMap.inclusion hUV)) n).hom _ = 0
  rw [ModuleHomology.homologyMap_cycleClass, ModuleHomology.cycleClass_eq_zero_iff]
  refine ⟨bV, ?_⟩
  apply SingularMayerVietoris.subtypeInclusion_chain_injective V n
  change ((inclusion V).f n).hom (((chains V).d (n + 1) n).hom bV) = _
  rw [show ((inclusion V).f n).hom (((chains V).d (n + 1) n).hom bV) =
    ((chains X).d (n + 1) n).hom (((inclusion V).f (n + 1)).hom bV) from
    (congrArg (fun F : (chains V).X (n + 1) ⟶ (chains X).X n => F.hom bV)
      ((inclusion V).comm (n + 1) n)).symm]
  rw [hbV, hb, ModuleHomology.mapCycles_val, ModuleHomology.mapCycles_val]
  change ((inclusion U).f n).hom c.val =
    (((chainMap (ContinuousMap.inclusion hUV)) ≫ inclusion V).f n).hom c.val
  rw [chainMap_comp]
  rfl

end Submission.Obl.hs304_factorial_telescope_homology

namespace Submission.Obl.hs304_factorial_telescope_homology

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Functoriality of the integral homology map, evaluated at a class. -/
theorem integral_homologyMap_comp (f : C(X, Y)) (g : C(Y, Z)) (n : ℕ)
    (a : SingularHomology X n) :
    singularHomologyMap g n (singularHomologyMap f n a) =
      singularHomologyMap (g.comp f) n a := by
  change ((HomologicalComplex.homologyMap (chainMap f) n) ≫
    HomologicalComplex.homologyMap (chainMap g) n).hom a = _
  rw [← HomologicalComplex.homologyMap_comp, chainMap_comp]

/-- Compact cofinality of subspaces implies that every class occurs at a stage. -/
theorem exists_stage_homology_lift (U : ℕ → Set X)
    (hcofinal : ∀ K : Set X, IsCompact K → ∃ N : ℕ, K ⊆ U N)
    (n : ℕ) (a : SingularHomology X n) :
    ∃ (N : ℕ) (b : SingularHomology (U N) n),
      singularHomologyMap (subtypeMap (U N)) n b = a := by
  obtain ⟨K, hK, b, hb⟩ := exists_compact_homology_lift n a
  obtain ⟨N, hKN⟩ := hcofinal K hK
  refine ⟨N, singularHomologyMap (ContinuousMap.inclusion hKN) n b, ?_⟩
  rw [integral_homologyMap_comp]
  exact hb

/-- Nullity in an increasing compactly cofinal union is detected at a later stage. -/
theorem exists_stage_homology_zero (U : ℕ → Set X) (hmono : Monotone U)
    (hcofinal : ∀ K : Set X, IsCompact K → ∃ N : ℕ, K ⊆ U N)
    (n N : ℕ) (a : SingularHomology (U N) n)
    (ha : singularHomologyMap (subtypeMap (U N)) n a = 0) :
    ∃ (M : ℕ) (hNM : N ≤ M),
      singularHomologyMap (ContinuousMap.inclusion (hmono hNM)) n a = 0 := by
  obtain ⟨K, hK, hzero⟩ := exists_compact_homology_zero_witness (U N) n a ha
  obtain ⟨L, hKL⟩ := hcofinal K hK
  exact ⟨max N L, le_max_left _ _, hzero (U (max N L))
    (hmono (le_max_left _ _)) (hKL.trans (hmono (le_max_right _ _)))⟩

/-- Equality of classes is detected at a later stage of such an exhaustion. -/
theorem exists_stage_homology_eq (U : ℕ → Set X) (hmono : Monotone U)
    (hcofinal : ∀ K : Set X, IsCompact K → ∃ N : ℕ, K ⊆ U N)
    (n N : ℕ) (a b : SingularHomology (U N) n)
    (hab : singularHomologyMap (subtypeMap (U N)) n a =
      singularHomologyMap (subtypeMap (U N)) n b) :
    ∃ (M : ℕ) (hNM : N ≤ M),
      singularHomologyMap (ContinuousMap.inclusion (hmono hNM)) n a =
        singularHomologyMap (ContinuousMap.inclusion (hmono hNM)) n b := by
  obtain ⟨M, hNM, h⟩ := exists_stage_homology_zero U hmono hcofinal n N (a - b)
    (by rw [map_sub, hab, sub_self])
  exact ⟨M, hNM, sub_eq_zero.mp (by simpa only [map_sub] using h)⟩

/-- Vanishing on a compactly cofinal exhaustion implies ambient vanishing. -/
theorem homology_subsingleton_of_exhaustion (U : ℕ → Set X)
    (hcofinal : ∀ K : Set X, IsCompact K → ∃ N : ℕ, K ⊆ U N)
    (n : ℕ) (hstage : ∀ N : ℕ, Subsingleton (SingularHomology (U N) n)) :
    Subsingleton (SingularHomology X n) := by
  suffices hz : ∀ a : SingularHomology X n, a = 0 from
    ⟨fun a b => (hz a).trans (hz b).symm⟩
  intro a
  obtain ⟨N, b, rfl⟩ := exists_stage_homology_lift U hcofinal n a
  have : b = 0 := @Subsingleton.elim _ (hstage N) _ _
  rw [this, map_zero]

end Submission.Obl.hs304_factorial_telescope_homology

namespace Submission.Obl.hs304_factorial_telescope_homology

/-- A cocone computes a sequential direct limit if it is jointly surjective and
its kernel at each stage consists of elements which vanish at a later stage. -/
def directLimitEquivOfEventualKernel
    {R : Type} [CommRing R] (A : ℕ → Type) [∀ N, AddCommGroup (A N)]
    [∀ N, Module R (A N)] (f : ∀ N M, N ≤ M → A N →ₗ[R] A M)
    {B : Type} [AddCommGroup B] [Module R B]
    (g : ∀ N, A N →ₗ[R] B)
    (hcompat : ∀ N M hNM a, g M (f N M hNM a) = g N a)
    (hsurj : ∀ b : B, ∃ (N : ℕ) (a : A N), g N a = b)
    (hker : ∀ (N : ℕ) (a : A N), g N a = 0 →
      ∃ (M : ℕ) (hNM : N ≤ M), f N M hNM a = 0) :
    Module.DirectLimit A f ≃ₗ[R] B := by
  let l := Module.DirectLimit.lift R ℕ A f g hcompat
  apply LinearEquiv.ofBijective l
  constructor
  · apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    obtain ⟨N, a, rfl⟩ := Module.DirectLimit.exists_of x
    have hx' : g N a = 0 := by
      simpa only [l, Module.DirectLimit.lift_of] using hx
    obtain ⟨M, hNM, ha⟩ := hker N a hx'
    rw [← Module.DirectLimit.of_f (hij := hNM), ha, map_zero]
  · intro b
    obtain ⟨N, a, ha⟩ := hsurj b
    refine ⟨Module.DirectLimit.of R ℕ A f N a, ?_⟩
    exact (Module.DirectLimit.lift_of g hcompat a).trans ha

variable {X : Type} [TopologicalSpace X]

local instance directLimitIntModule (A : ℕ → Type) [∀ N, AddCommGroup (A N)]
    [∀ N, Module ℤ (A N)] (f : ∀ N M, N ≤ M → A N →ₗ[ℤ] A M) :
    Module ℤ (Module.DirectLimit A f) := Module.DirectLimit.module A f

/-- The transition maps in the homology of an increasing exhaustion. -/
def exhaustionHomologyTransition (U : ℕ → Set X) (hmono : Monotone U) (n : ℕ)
    (N M : ℕ) (hNM : N ≤ M) :
    SingularHomology (U N) n →ₗ[ℤ] SingularHomology (U M) n :=
  singularHomologyMap (ContinuousMap.inclusion (hmono hNM)) n

/-- The homology of a compactly cofinal increasing exhaustion is its algebraic
sequential direct limit. -/
def exhaustionHomologyEquiv (U : ℕ → Set X) (hmono : Monotone U)
    (hcofinal : ∀ K : Set X, IsCompact K → ∃ N : ℕ, K ⊆ U N) (n : ℕ) :
    Module.DirectLimit (fun N => SingularHomology (U N) n)
      (exhaustionHomologyTransition U hmono n) ≃ₗ[ℤ] SingularHomology X n :=
  directLimitEquivOfEventualKernel (fun N => SingularHomology (U N) n)
    (exhaustionHomologyTransition U hmono n)
    (fun N => singularHomologyMap (subtypeMap (U N)) n)
    (fun N M hNM a => integral_homologyMap_comp
      (ContinuousMap.inclusion (hmono hNM)) (subtypeMap (U M)) n a)
    (exists_stage_homology_lift U hcofinal n)
    (exists_stage_homology_zero U hmono hcofinal n)

/-- On a stage, the comparison is the map induced by inclusion into the union. -/
theorem exhaustionHomologyEquiv_of (U : ℕ → Set X) (hmono : Monotone U)
    (hcofinal : ∀ K : Set X, IsCompact K → ∃ N : ℕ, K ⊆ U N)
    (n N : ℕ) (a : SingularHomology (U N) n) :
    exhaustionHomologyEquiv U hmono hcofinal n
      (Module.DirectLimit.of ℤ ℕ _ (exhaustionHomologyTransition U hmono n) N a) =
      singularHomologyMap (subtypeMap (U N)) n a :=
  Module.DirectLimit.lift_of
    (fun N => singularHomologyMap (subtypeMap (U N)) n)
    (fun N M hNM a => integral_homologyMap_comp
      (ContinuousMap.inclusion (hmono hNM)) (subtypeMap (U M)) n a) a

end Submission.Obl.hs304_factorial_telescope_homology
