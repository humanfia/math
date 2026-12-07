/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.RelativeLayerRetraction
import Submission.FundamentalGroupEquiv

noncomputable section


/-!
# Split maps in the rounded compact exhaustion

The relative layer collapse supplies a literal retraction from each rounded/full compact stage
to its predecessor.  This file iterates those maps, keeps the fixed basepoint explicit, and
records the fundamental-group functoriality needed for compact detection.
-/

open scoped ContinuousMap
open Set
open LeanEval.Geometry

namespace Submission.FundamentalGroup

open Path.Homotopic

variable {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  {a : A} {b : B} {c : C}

/-- Based induced maps compose, with all endpoint transports kept explicit.  This is the
participant-side specialization of the path-quotient calculation also used by TauCeti's
`AlgebraicTopology/FundamentalGroup/Homeomorph.lean`. -/
theorem mapOfEq_comp (g : C(B, C)) (f : C(A, B)) (hf : f a = b) (hg : g b = c)
    (p : _root_.FundamentalGroup A a) :
    _root_.FundamentalGroup.mapOfEq g hg
        (_root_.FundamentalGroup.mapOfEq f hf p) =
      _root_.FundamentalGroup.mapOfEq (g.comp f)
        (show (g.comp f) a = c by rw [ContinuousMap.comp_apply, hf, hg]) p := by
  simp only [_root_.FundamentalGroup.mapOfEq_apply]
  rw [Path.Homotopic.Quotient.map_cast, Path.Homotopic.Quotient.cast_cast,
    ← Path.Homotopic.Quotient.map_comp]

@[simp]
theorem mapOfEq_id (h : (ContinuousMap.id A) a = a)
    (p : _root_.FundamentalGroup A a) :
    _root_.FundamentalGroup.mapOfEq (ContinuousMap.id A) h p = p := by
  have key : ∀ q : Path.Homotopic.Quotient a a,
      Path.Homotopic.Quotient.map q (ContinuousMap.id A) = q := by
    intro q
    induction q using Quotient.inductionOn with
    | h γ => exact congrArg _ (Path.map_id γ)
  rw [_root_.FundamentalGroup.mapOfEq_apply, key]
  exact congrArg CategoryTheory.End.of (Path.Homotopic.Quotient.cast_rfl_rfl p.asHom)

theorem mapOfEq_congr {f₁ f₂ : C(A, B)} (hfe : f₁ = f₂)
    (h₁ : f₁ a = b) (h₂ : f₂ a = b) (p : _root_.FundamentalGroup A a) :
    _root_.FundamentalGroup.mapOfEq f₁ h₁ p =
      _root_.FundamentalGroup.mapOfEq f₂ h₂ p := by
  subst hfe
  rfl

/-- A continuous left inverse gives a left inverse on based fundamental groups. -/
theorem mapOfEq_mapOfEq_of_comp_eq_id
    (g : C(B, A)) (f : C(A, B)) (hf : f a = b) (hg : g b = a)
    (hgf : g.comp f = ContinuousMap.id A) (p : _root_.FundamentalGroup A a) :
    _root_.FundamentalGroup.mapOfEq g hg
        (_root_.FundamentalGroup.mapOfEq f hf p) = p := by
  rw [mapOfEq_comp g f hf hg]
  exact (mapOfEq_congr hgf _ rfl p).trans (mapOfEq_id rfl p)

end Submission.FundamentalGroup

namespace Submission.RoundedStageSystem

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold mℂ 1 X]

/-- Underlying space of the `n`th rounded/full compact stage. -/
abbrev Stage (E : CompactExhaustion X) (x : X) (n : ℕ) :=
  (roundedFullSurfaceStage E x n).carrier

/-- The fixed ambient basepoint as a point of every compact stage. -/
def basepoint (E : CompactExhaustion X) (x : X) (n : ℕ) : Stage E x n :=
  ⟨x, interior_subset (basepoint_mem_roundedFullSurfaceStage_interior E x n)⟩

/-- Inclusion of a stage into its successor. -/
noncomputable def successorInclusionMap (E : CompactExhaustion X) (x : X) (n : ℕ) :
    C(Stage E x n, Stage E x (n + 1)) :=
  ⟨AmbientC1SurfaceLayer.compactStageInclusion
      (roundedFullSurfaceStage E x n) (roundedFullSurfaceStage E x (n + 1))
      (roundedFullSurfaceStage_subset_interior_succ E x n),
    AmbientC1SurfaceLayer.continuous_compactStageInclusion
      (roundedFullSurfaceStage E x n) (roundedFullSurfaceStage E x (n + 1))
      (roundedFullSurfaceStage_subset_interior_succ E x n)⟩

/-- Retraction of a successor stage onto its predecessor. -/
noncomputable def successorRetractionMap
    (E : CompactExhaustion X) (x : X) (n : ℕ) :
    C(Stage E x (n + 1), Stage E x n) :=
  ⟨AmbientC1SurfaceLayer.compactStageRetraction
      (roundedFullSurfaceStage E x n) (roundedFullSurfaceStage E x (n + 1))
      (roundedFullSurfaceStage_subset_interior_succ E x n)
      (roundedFullSurfaceStage_isFull E x n),
    AmbientC1SurfaceLayer.continuous_compactStageRetraction
      (roundedFullSurfaceStage E x n) (roundedFullSurfaceStage E x (n + 1))
      (roundedFullSurfaceStage_subset_interior_succ E x n)
      (roundedFullSurfaceStage_isFull E x n)⟩

@[simp]
theorem successorRetractionMap_successorInclusionMap
    (E : CompactExhaustion X) (x : X) (n : ℕ) (p : Stage E x n) :
    successorRetractionMap E x n (successorInclusionMap E x n p) = p :=
  AmbientC1SurfaceLayer.compactStageRetraction_inclusion
    (roundedFullSurfaceStage E x n) (roundedFullSurfaceStage E x (n + 1))
    (roundedFullSurfaceStage_subset_interior_succ E x n)
    (roundedFullSurfaceStage_isFull E x n) p

/-- Inclusion from stage `n` to stage `n + k`. -/
noncomputable def inclusionMap (E : CompactExhaustion X) (x : X) (n : ℕ) :
    ∀ k : ℕ, C(Stage E x n, Stage E x (n + k))
  | 0 => ContinuousMap.id _
  | k + 1 => (successorInclusionMap E x (n + k)).comp (inclusionMap E x n k)

/-- Retraction from stage `n + k` to stage `n`. -/
noncomputable def retractionMap (E : CompactExhaustion X) (x : X) (n : ℕ) :
    ∀ k : ℕ, C(Stage E x (n + k), Stage E x n)
  | 0 => ContinuousMap.id _
  | k + 1 => (retractionMap E x n k).comp (successorRetractionMap E x (n + k))

/-- Iterated stage inclusions do not change the underlying ambient point. -/
@[simp]
theorem inclusionMap_val
    (E : CompactExhaustion X) (x : X) (n : ℕ) :
    ∀ (k : ℕ) (p : Stage E x n), (inclusionMap E x n k p).1 = p.1
  | 0, _ => rfl
  | k + 1, p => by
      change (successorInclusionMap E x (n + k) (inclusionMap E x n k p)).1 = p.1
      exact inclusionMap_val E x n k p

/-- Every iterated retraction is a literal left inverse to the corresponding inclusion. -/
@[simp]
theorem retractionMap_inclusionMap
    (E : CompactExhaustion X) (x : X) (n : ℕ) :
    ∀ (k : ℕ) (p : Stage E x n),
      retractionMap E x n k (inclusionMap E x n k p) = p
  | 0, _ => rfl
  | k + 1, p => by
      change retractionMap E x n k
        (successorRetractionMap E x (n + k)
          (successorInclusionMap E x (n + k) (inclusionMap E x n k p))) = p
      rw [successorRetractionMap_successorInclusionMap]
      exact retractionMap_inclusionMap E x n k p

@[simp]
theorem successorInclusionMap_basepoint
    (E : CompactExhaustion X) (x : X) (n : ℕ) :
    successorInclusionMap E x n (basepoint E x n) = basepoint E x (n + 1) :=
  Subtype.ext rfl

@[simp]
theorem inclusionMap_basepoint
    (E : CompactExhaustion X) (x : X) (n : ℕ) :
    ∀ k : ℕ, inclusionMap E x n k (basepoint E x n) = basepoint E x (n + k)
  | 0 => Subtype.ext rfl
  | k + 1 => by
      change successorInclusionMap E x (n + k)
        (inclusionMap E x n k (basepoint E x n)) = basepoint E x (n + (k + 1))
      rw [inclusionMap_basepoint E x n k]
      exact successorInclusionMap_basepoint E x (n + k)

@[simp]
theorem retractionMap_basepoint
    (E : CompactExhaustion X) (x : X) (n k : ℕ) :
    retractionMap E x n k (basepoint E x (n + k)) = basepoint E x n := by
  rw [← inclusionMap_basepoint E x n k]
  exact retractionMap_inclusionMap E x n k (basepoint E x n)

theorem retractionMap_comp_inclusionMap
    (E : CompactExhaustion X) (x : X) (n k : ℕ) :
    (retractionMap E x n k).comp (inclusionMap E x n k) =
      ContinuousMap.id (Stage E x n) := by
  apply ContinuousMap.ext
  intro p
  exact retractionMap_inclusionMap E x n k p

/-- Based fundamental-group map induced by an iterated stage inclusion. -/
noncomputable def fundamentalGroupInclusion
    (E : CompactExhaustion X) (x : X) (n k : ℕ) :
    _root_.FundamentalGroup (Stage E x n) (basepoint E x n) →*
      _root_.FundamentalGroup (Stage E x (n + k)) (basepoint E x (n + k)) :=
  _root_.FundamentalGroup.mapOfEq (inclusionMap E x n k)
    (inclusionMap_basepoint E x n k)

/-- Based fundamental-group map induced by the iterated stage retraction. -/
noncomputable def fundamentalGroupRetraction
    (E : CompactExhaustion X) (x : X) (n k : ℕ) :
    _root_.FundamentalGroup (Stage E x (n + k)) (basepoint E x (n + k)) →*
      _root_.FundamentalGroup (Stage E x n) (basepoint E x n) :=
  _root_.FundamentalGroup.mapOfEq (retractionMap E x n k)
    (retractionMap_basepoint E x n k)

/-- The induced retraction is a literal left inverse on fundamental groups. -/
@[simp]
theorem fundamentalGroupRetraction_inclusion
    (E : CompactExhaustion X) (x : X) (n k : ℕ)
    (p : _root_.FundamentalGroup (Stage E x n) (basepoint E x n)) :
    fundamentalGroupRetraction E x n k
        (fundamentalGroupInclusion E x n k p) = p := by
  exact Submission.FundamentalGroup.mapOfEq_mapOfEq_of_comp_eq_id
    (retractionMap E x n k) (inclusionMap E x n k)
    (inclusionMap_basepoint E x n k) (retractionMap_basepoint E x n k)
    (retractionMap_comp_inclusionMap E x n k) p

theorem fundamentalGroupInclusion_injective
    (E : CompactExhaustion X) (x : X) (n k : ℕ) :
    Function.Injective (fundamentalGroupInclusion E x n k) :=
  Function.LeftInverse.injective (fundamentalGroupRetraction_inclusion E x n k)

/-- Abelianization map induced by a compact-stage inclusion. -/
noncomputable def abelianizationInclusion
    (E : CompactExhaustion X) (x : X) (n k : ℕ) :
    Group.Abelianization
        (_root_.FundamentalGroup (Stage E x n) (basepoint E x n)) →*
      Group.Abelianization
        (_root_.FundamentalGroup (Stage E x (n + k)) (basepoint E x (n + k))) :=
  Group.Abelianization.map (fundamentalGroupInclusion E x n k)

/-- Abelianization map induced by an iterated compact-stage retraction. -/
noncomputable def abelianizationRetraction
    (E : CompactExhaustion X) (x : X) (n k : ℕ) :
    Group.Abelianization
        (_root_.FundamentalGroup (Stage E x (n + k)) (basepoint E x (n + k))) →*
      Group.Abelianization
        (_root_.FundamentalGroup (Stage E x n) (basepoint E x n)) :=
  Group.Abelianization.map (fundamentalGroupRetraction E x n k)

@[simp]
theorem abelianizationRetraction_inclusion
    (E : CompactExhaustion X) (x : X) (n k : ℕ)
    (a : Group.Abelianization
      (_root_.FundamentalGroup (Stage E x n) (basepoint E x n))) :
    abelianizationRetraction E x n k
        (abelianizationInclusion E x n k a) = a := by
  have hcomp :
      (fundamentalGroupRetraction E x n k).comp
          (fundamentalGroupInclusion E x n k) =
        MonoidHom.id
          (_root_.FundamentalGroup (Stage E x n) (basepoint E x n)) := by
    refine MonoidHom.ext fun p => ?_
    exact fundamentalGroupRetraction_inclusion E x n k p
  rw [abelianizationRetraction, abelianizationInclusion,
    Group.Abelianization.map_map_apply, hcomp, Group.Abelianization.map_id]
  rfl

theorem abelianizationInclusion_injective
    (E : CompactExhaustion X) (x : X) (n k : ℕ) :
    Function.Injective (abelianizationInclusion E x n k) :=
  Function.LeftInverse.injective (abelianizationRetraction_inclusion E x n k)

end Submission.RoundedStageSystem
