import Submission.Obl.hs304_factorial_telescope_homology.CompactHomology
import Submission.Obl.hs304_sphere_telescope_lower_connectivity.TelescopeRetraction

/-!
# Integral homology classes and relations in the telescope

The topological height and collapse maps are imported from the accepted o043
helpers. Compact homology witnesses turn their compact-map factorization into
a comparison of homology classes and their eventual relations.
-/

set_option autoImplicit false

open CategoryTheory Set Function Mathoverflow1973
open SingularMayerVietoris
open Submission.Seed.HSPort.hs_newman.Relative
open Submission.Obl.hs304_sphere_telescope_lower_connectivity

noncomputable section

namespace Submission.Obl.hs304_factorial_telescope_homology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Homotopic maps induce the same integral homology map. -/
theorem integral_homologyMap_homotopic {f g : C(X, Y)} (h : f.Homotopic g) (k : ℕ) :
    singularHomologyMap f k = singularHomologyMap g k := by
  obtain ⟨H⟩ := h
  exact congrArg ModuleCat.Hom.hom
    (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (C := ModuleCat ℤ) (f := TopCat.ofHom f) (g := TopCat.ofHom g) H
      (ModuleCat.of ℤ ℤ) k)

/-- Every integral homology class of the telescope comes from a sphere stage. -/
theorem telescope_homology_jointly_surjective (f : ℕ → C(X, X)) (x₀ : X)
    (k : ℕ) (a : SingularHomology (Telescope f) k) :
    ∃ (N : ℕ) (b : SingularHomology X k),
      singularHomologyMap (telescopeStageInclusion f N) k b = a := by
  obtain ⟨K, hK, b, hb⟩ := exists_compact_homology_lift k a
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨N, g, hg⟩ := compact_homotopic_stage f x₀ (subtypeMap K)
  refine ⟨N, singularHomologyMap g k b, ?_⟩
  rw [integral_homologyMap_comp, ← integral_homologyMap_homotopic hg k]
  exact hb

/-- The open height parts increase with their natural-number bound. -/
theorem telescopeBelow_monotone (f : ℕ → C(X, X)) : Monotone (telescopeBelow f) := by
  intro a b hab t ht
  change telescopeHeight f t < (b : ℝ)
  exact lt_of_lt_of_le (show telescopeHeight f t < (a : ℝ) from ht)
    (by exact_mod_cast hab)

/-- The open height parts are cofinal among compact subsets of the telescope. -/
theorem telescopeBelow_compact_cofinal (f : ℕ → C(X, X))
    (K : Set (Telescope f)) (hK : IsCompact K) :
    ∃ N : ℕ, K ⊆ telescopeBelow f N := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨N, hN⟩ := compact_height_bound f (subtypeMap K)
  exact ⟨N, fun t ht => hN ⟨t, ht⟩⟩

@[simp]
theorem telescopeHeight_stage (f : ℕ → C(X, X)) (N : ℕ) (x : X) :
    telescopeHeight f (telescopeStageInclusion f N x) = (N : ℝ) := by
  simp [telescopeStageInclusion_apply, cylinderInclusion]

/-- The stage of index `N` lies below every larger height bound. -/
theorem telescopeStageInclusion_mem_below (f : ℕ → C(X, X))
    (N A : ℕ) (hNA : N < A) (x : X) :
    telescopeStageInclusion f N x ∈ telescopeBelow f A := by
  change telescopeHeight f (telescopeStageInclusion f N x) < (A : ℝ)
  rw [telescopeHeight_stage]
  exact_mod_cast hNA

/-- The `N`th stage regarded as a map into the open part of height below `A`. -/
def telescopeStageBelow (f : ℕ → C(X, X)) (N A : ℕ) (hNA : N < A) :
    C(X, telescopeBelow f A) where
  toFun x := ⟨telescopeStageInclusion f N x, telescopeStageInclusion_mem_below f N A hNA x⟩
  continuous_toFun := (telescopeStageInclusion f N).continuous.subtype_mk _

/-- The finite-stage coordinate evaluates a stage by the forward composite. -/
theorem telescopeRetraction_stageBelow (f : ℕ → C(X, X)) (x₀ : X)
    (N A : ℕ) (hNA : N < A) :
    (telescopeRetraction f A x₀).comp (telescopeStageBelow f N A hNA) =
      forwardComposite f N A := by
  ext x
  change telescopeStageCoordinateAux f A x₀ (N, 0, x) = forwardComposite f N A x
  have h : (N : ℝ) + ((0 : unitInterval) : ℝ) < (A : ℝ) := by
    simpa only [Set.Icc.coe_zero, add_zero] using (show (N : ℝ) < A by exact_mod_cast hNA)
  exact ite_eq_left h

/-- A homology class killed in the telescope is killed by a later forward composite. -/
theorem telescope_homology_eventually_zero (f : ℕ → C(X, X)) (x₀ : X)
    (k N : ℕ) (b : SingularHomology X k)
    (hb : singularHomologyMap (telescopeStageInclusion f N) k b = 0) :
    ∃ (M : ℕ) (_hNM : N < M), singularHomologyMap (forwardComposite f N M) k b = 0 := by
  let U := telescopeBelow f
  have hmono : Monotone U := telescopeBelow_monotone f
  let bU := singularHomologyMap (telescopeStageBelow f N (N + 1) (Nat.lt_succ_self N)) k b
  have hbU : singularHomologyMap (subtypeMap (U (N + 1))) k bU = 0 := by
    dsimp only [bU]
    rw [integral_homologyMap_comp]
    exact hb
  obtain ⟨M, hNM, hzero⟩ := exists_stage_homology_zero U hmono
    (telescopeBelow_compact_cofinal f) k (N + 1) bU hbU
  have hNM' : N < M := lt_of_lt_of_le (Nat.lt_succ_self N) hNM
  have hz : singularHomologyMap (telescopeStageBelow f N M hNM') k b = 0 := by
    change singularHomologyMap (ContinuousMap.inclusion (hmono hNM)) k
      (singularHomologyMap (telescopeStageBelow f N (N + 1) (Nat.lt_succ_self N)) k b) = 0 at hzero
    rw [integral_homologyMap_comp] at hzero
    exact hzero
  refine ⟨M, hNM', ?_⟩
  have h := congrArg (singularHomologyMap (telescopeRetraction f M x₀) k) hz
  rw [map_zero, integral_homologyMap_comp, telescopeRetraction_stageBelow] at h
  exact h

end Submission.Obl.hs304_factorial_telescope_homology

namespace Submission.Obl.hs304_factorial_telescope_homology

variable {X : Type} [TopologicalSpace X]

/-- Pushing a stage forward gives a homotopic map to the telescope. -/
theorem telescopeStage_forward_homotopic (f : ℕ → C(X, X))
    (N M : ℕ) (hNM : N ≤ M) :
    (telescopeStageInclusion f N).Homotopic
      ((telescopeStageInclusion f M).comp (forwardComposite f N M)) := by
  have he : (telescopeCollapse f M).comp (telescopeStageInclusion f N) =
      (telescopeStageInclusion f M).comp (forwardComposite f N M) := by
    ext x
    change telescopeCollapse f M (Quot.mk _ (N, 0, x)) =
      telescopeStageInclusion f M (forwardComposite f N M x)
    rw [telescopeCollapse_mk]
    by_cases h : N < M
    · simp only [ite_eq_left h, telescopeStageInclusion_apply]
    · have hEq : N = M := by omega
      subst M
      simp [forwardComposite_self, telescopeStageInclusion_apply]
  simpa only [ContinuousMap.id_comp, he] using
    (telescopeCollapse_homotopic f M).comp
      (ContinuousMap.Homotopic.refl (telescopeStageInclusion f N))

/-- The stage maps form a cocone for the homology transition maps. -/
theorem telescope_homology_compatible (f : ℕ → C(X, X)) (k N M : ℕ) (hNM : N ≤ M)
    (b : SingularHomology X k) :
    singularHomologyMap (telescopeStageInclusion f M) k
        (singularHomologyMap (forwardComposite f N M) k b) =
      singularHomologyMap (telescopeStageInclusion f N) k b := by
  rw [integral_homologyMap_comp,
    ← integral_homologyMap_homotopic (telescopeStage_forward_homotopic f N M hNM) k]

/-- Integral homology transitions from one sphere stage to any later stage. -/
def telescopeHomologyTransition (f : ℕ → C(X, X)) (k : ℕ)
    (N M : ℕ) (_hNM : N ≤ M) : SingularHomology X k →ₗ[ℤ] SingularHomology X k :=
  singularHomologyMap (forwardComposite f N M) k

local instance telescopeDirectLimitIntModule
    (A : ℕ → Type) [∀ N, AddCommGroup (A N)] [∀ N, Module ℤ (A N)]
    (f : ∀ N M, N ≤ M → A N →ₗ[ℤ] A M) :
    Module ℤ (Module.DirectLimit A f) := Module.DirectLimit.module A f

/-- Integral homology of the literal telescope is the direct limit of the
homology of its sphere stages. -/
def telescopeHomologyEquiv (f : ℕ → C(X, X)) (x₀ : X) (k : ℕ) :
    Module.DirectLimit (fun _ : ℕ => SingularHomology X k)
      (telescopeHomologyTransition f k) ≃ₗ[ℤ] SingularHomology (Telescope f) k :=
  directLimitEquivOfEventualKernel (fun _ : ℕ => SingularHomology X k)
    (telescopeHomologyTransition f k)
    (fun N => singularHomologyMap (telescopeStageInclusion f N) k)
    (fun N M hNM b => telescope_homology_compatible f k N M hNM b)
    (telescope_homology_jointly_surjective f x₀ k)
    (fun N b hb => by
      obtain ⟨M, hNM, hzero⟩ := telescope_homology_eventually_zero f x₀ k N b hb
      exact ⟨M, hNM.le, hzero⟩)

/-- The direct-limit comparison carries each representative to its stage image. -/
theorem telescopeHomologyEquiv_of (f : ℕ → C(X, X)) (x₀ : X) (k N : ℕ)
    (b : SingularHomology X k) :
    telescopeHomologyEquiv f x₀ k
      (Module.DirectLimit.of ℤ ℕ _ (telescopeHomologyTransition f k) N b) =
      singularHomologyMap (telescopeStageInclusion f N) k b :=
  Module.DirectLimit.lift_of
    (fun N => singularHomologyMap (telescopeStageInclusion f N) k)
    (fun N M hNM b => telescope_homology_compatible f k N M hNM b) b

end Submission.Obl.hs304_factorial_telescope_homology

namespace Submission.Obl.hs304_factorial_telescope_homology

variable {X : Type} [TopologicalSpace X]

attribute [local instance] telescopeDirectLimitIntModule

/-- The identity induces the identity on integral homology. -/
theorem integral_homologyMap_id (k : ℕ) :
    singularHomologyMap (ContinuousMap.id X) k =
      (LinearMap.id : SingularHomology X k →ₗ[ℤ] SingularHomology X k) := by
  exact congrArg ModuleCat.Hom.hom
    (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).map_id (TopCat.of X))

/-- Compatibility at adjacent stages implies compatibility with each finite composite. -/
theorem integral_cocone_forward_compatible (f : ℕ → C(X, X)) (k : ℕ)
    {A : Type} [AddCommGroup A] [Module ℤ A]
    (g : ℕ → SingularHomology X k →ₗ[ℤ] A)
    (hg : ∀ (N : ℕ) (b : SingularHomology X k),
      g (N + 1) (singularHomologyMap (f N) k b) = g N b)
    (N M : ℕ) (hNM : N ≤ M) (b : SingularHomology X k) :
    g M (singularHomologyMap (forwardComposite f N M) k b) = g N b := by
  induction M with
  | zero =>
    have hN : N = 0 := Nat.eq_zero_of_le_zero hNM
    subst N
    rw [forwardComposite, integral_homologyMap_id]
    rfl
  | succ M ih =>
    by_cases h : N ≤ M
    · rw [forwardComposite_step f h, ← integral_homologyMap_comp, hg, ih h]
    · have hN : N = M + 1 := by omega
      subst N
      rw [forwardComposite_self, integral_homologyMap_id]
      rfl

/-- Universal property of the integral homology cocone of the literal telescope. -/
theorem telescope_homology_universal (f : ℕ → C(X, X)) (x₀ : X) (k : ℕ)
    (A : Type) [AddCommGroup A] [Module ℤ A]
    (g : ℕ → SingularHomology X k →ₗ[ℤ] A)
    (hg : ∀ (N : ℕ) (b : SingularHomology X k),
      g (N + 1) (singularHomologyMap (f N) k b) = g N b) :
    ∃! l : SingularHomology (Telescope f) k →ₗ[ℤ] A,
      ∀ (N : ℕ) (b : SingularHomology X k),
        l (singularHomologyMap (telescopeStageInclusion f N) k b) = g N b := by
  have hcompat : ∀ (N M : ℕ) (hNM : N ≤ M) (b : SingularHomology X k),
      g M (telescopeHomologyTransition f k N M hNM b) = g N b :=
    fun N M hNM b => integral_cocone_forward_compatible f k g hg N M hNM b
  let dl := Module.DirectLimit.lift ℤ ℕ (fun _ : ℕ => SingularHomology X k)
    (telescopeHomologyTransition f k) g hcompat
  let l : SingularHomology (Telescope f) k →ₗ[ℤ] A :=
    dl.comp (telescopeHomologyEquiv f x₀ k).symm.toLinearMap
  have hl : ∀ (N : ℕ) (b : SingularHomology X k),
      l (singularHomologyMap (telescopeStageInclusion f N) k b) = g N b := by
    intro N b
    have he : (telescopeHomologyEquiv f x₀ k).symm
        (singularHomologyMap (telescopeStageInclusion f N) k b) =
        Module.DirectLimit.of ℤ ℕ _ (telescopeHomologyTransition f k) N b := by
      apply (telescopeHomologyEquiv f x₀ k).injective
      rw [LinearEquiv.apply_symm_apply, telescopeHomologyEquiv_of]
    change dl ((telescopeHomologyEquiv f x₀ k).symm _) = _
    rw [he]
    exact Module.DirectLimit.lift_of g hcompat b
  refine ⟨l, hl, ?_⟩
  intro l' hl'
  apply LinearMap.ext
  intro a
  obtain ⟨N, b, rfl⟩ := telescope_homology_jointly_surjective f x₀ k a
  exact (hl' N b).trans (hl N b).symm

end Submission.Obl.hs304_factorial_telescope_homology

namespace Submission.Obl.hs304_factorial_telescope_homology

variable {X : Type} [TopologicalSpace X]

/-- The canonical stages give the integral homology colimit cocone, expressed
using only its adjacent compatibility and linear universal property. -/
theorem telescope_homology_cocone [Nonempty X] (f : ℕ → C(X, X))
    (i : ℕ → C(X, Telescope f))
    (hi : ∀ (N : ℕ) (x : X), i N x = Quot.mk (telescopeRel f) (N, 0, x)) (q : ℕ) :
    (∀ N : ℕ, (singularHomologyMap (i (N + 1)) q).comp
      (singularHomologyMap (f N) q) = singularHomologyMap (i N) q) ∧
    (∀ (P : Type) [AddCommGroup P] [Module ℤ P]
      (g : ℕ → SingularHomology X q →ₗ[ℤ] P),
      (∀ N : ℕ, (g (N + 1)).comp (singularHomologyMap (f N) q) = g N) →
      ∃! L : SingularHomology (Telescope f) q →ₗ[ℤ] P,
        ∀ N : ℕ, L.comp (singularHomologyMap (i N) q) = g N) := by
  classical
  have hstage : i = telescopeStageInclusion f := by
    funext N
    ext x
    exact hi N x
  subst i
  constructor
  · intro N
    ext b
    have hforward : forwardComposite f N (N + 1) = f N := by
      simp [forwardComposite_step f le_rfl, forwardComposite_self]
    simpa only [hforward, LinearMap.comp_apply] using telescope_homology_compatible f q N (N + 1) (Nat.le_succ N) b
  · intro P _ _ g hg
    obtain ⟨L, hL, huniq⟩ := telescope_homology_universal f (Classical.choice inferInstance) q P g
      (fun N b => LinearMap.congr_fun (hg N) b)
    refine ⟨L, ?_, ?_⟩
    · intro N
      ext b
      exact hL N b
    · intro L' hL'
      apply huniq L'
      intro N b
      exact LinearMap.congr_fun (hL' N) b

end Submission.Obl.hs304_factorial_telescope_homology

namespace Submission.Obl.hs304_factorial_telescope_homology

variable {X : Type} [TopologicalSpace X]

/-- Injective bonding homology maps give injective finite-composite homology maps. -/
theorem integral_forward_homology_injective (f : ℕ → C(X, X)) (k : ℕ)
    (hf : ∀ N : ℕ, Function.Injective (singularHomologyMap (f N) k))
    (N M : ℕ) : Function.Injective (singularHomologyMap (forwardComposite f N M) k) := by
  induction M with
  | zero =>
    rw [forwardComposite, integral_homologyMap_id]
    exact fun a b h => h
  | succ M ih =>
    by_cases h : N ≤ M
    · rw [forwardComposite_step f h]
      intro a b hab
      rw [← integral_homologyMap_comp, ← integral_homologyMap_comp] at hab
      exact ih (hf M hab)
    · rw [forwardComposite, ite_eq_right h, integral_homologyMap_id]
      exact fun a b h => h

/-- If bonding maps are injective in a degree, every stage inclusion is injective
on homology in that degree. -/
theorem telescope_stage_homology_injective (f : ℕ → C(X, X)) (x₀ : X) (k : ℕ)
    (hf : ∀ N : ℕ, Function.Injective (singularHomologyMap (f N) k)) (N : ℕ) :
    Function.Injective (singularHomologyMap (telescopeStageInclusion f N) k) := by
  intro a b hab
  have hz : singularHomologyMap (telescopeStageInclusion f N) k (a - b) = 0 := by
    rw [map_sub, hab, sub_self]
  obtain ⟨M, _, hzero⟩ := telescope_homology_eventually_zero f x₀ k N (a - b) hz
  apply sub_eq_zero.mp
  apply integral_forward_homology_injective f k hf N M
  simpa only [map_zero] using hzero

end Submission.Obl.hs304_factorial_telescope_homology
