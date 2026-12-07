-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Tensor/Mixed/Fiber.lean, DifferentialGeometry/Tensor/Mixed/Bundle.lean, DifferentialGeometry/Tensor/Mixed/Field.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Tensor.Multilinear.Bundle.Fiber
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Submission.DG.Tensor.Multilinear.Bundle.Section
import Submission.DG.Bundle.Section

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Tensor/Mixed/Fiber.lean ======
section


noncomputable section


open Bundle Set ContinuousLinearMap

open scoped Manifold Topology Bundle ContDiff BigOperators

namespace Bundle.continuousMultilinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {B : Type*} [TopologicalSpace B]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
variable [TopologicalSpace (TotalSpace F E)]
variable [FiberBundle F E] [VectorBundle 𝕜 F E]
variable {r s : ℕ}

private theorem mixed_type_eq (r s : ℕ) (x : B) :
    (Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜]
     Bundle.continuousMultilinearMap 𝕜 s F E x) =
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => E x) 𝕜 →L[𝕜]
     ContinuousMultilinearMap 𝕜 (fun _ : Fin s => E x) 𝕜) := by
  unfold Bundle.continuousMultilinearMap
  congr 1 <;> exact topology_eq (𝕜 := 𝕜) (F := F) (E := E) _ x

private def mixed_normedInstances (r s : ℕ) (x : B) :
    Σ' (ng : NormedAddCommGroup
          (Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜]
           Bundle.continuousMultilinearMap 𝕜 s F E x)),
      @NormedSpace 𝕜
        (Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜]
         Bundle.continuousMultilinearMap 𝕜 s F E x)
        _ ng.toSeminormedAddCommGroup :=
  (mixed_type_eq (𝕜 := 𝕜) (F := F) (E := E) r s x) ▸ ⟨inferInstance, inferInstance⟩

instance mixedInstNormedAddCommGroup (r s : ℕ) (x : B) :
    NormedAddCommGroup
      (Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜]
       Bundle.continuousMultilinearMap 𝕜 s F E x) :=
  (mixed_normedInstances (𝕜 := 𝕜) (F := F) (E := E) r s x).1

instance mixedInstNormedSpace (r s : ℕ) (x : B) :
    NormedSpace 𝕜
      (Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜]
       Bundle.continuousMultilinearMap 𝕜 s F E x) :=
  (mixed_normedInstances (𝕜 := 𝕜) (F := F) (E := E) r s x).2

instance mixed_instContinuousSMul (r s : ℕ) (x : B) :
    ContinuousSMul 𝕜
      (Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜]
       Bundle.continuousMultilinearMap 𝕜 s F E x) :=
  inferInstanceAs (ContinuousSMul 𝕜
    (Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜]
     Bundle.continuousMultilinearMap 𝕜 s F E x))

def mixedContinuousLinearEquivAt (r s : ℕ) (x : B) :
    (Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜]
     Bundle.continuousMultilinearMap 𝕜 s F E x) ≃L[𝕜]
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜]
     ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜) :=
  (continuousLinearEquivAt (𝕜 := 𝕜) (F := F) (E := E) r x).arrowCongr
    (continuousLinearEquivAt (𝕜 := 𝕜) (F := F) (E := E) s x)

def mixedToModel {r s : ℕ} {x : B}
    (T : Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜]
         Bundle.continuousMultilinearMap 𝕜 s F E x) :
    ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜]
    ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜 :=
  (mixedContinuousLinearEquivAt (𝕜 := 𝕜) (F := F) (E := E) r s x).toContinuousLinearMap T

def mixedToModelL (r s : ℕ) (x : B) :
    (Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜]
     Bundle.continuousMultilinearMap 𝕜 s F E x) →L[𝕜]
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜]
     ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜) :=
  (mixedContinuousLinearEquivAt (𝕜 := 𝕜) (F := F) (E := E) r s x).toContinuousLinearMap

def mixedOfModel {r s : ℕ} {x : B}
    (f : ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜]
         ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜) :
    Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜]
    Bundle.continuousMultilinearMap 𝕜 s F E x :=
  (mixedContinuousLinearEquivAt (𝕜 := 𝕜) (F := F) (E := E) r s x).symm.toContinuousLinearMap f

@[simp]
theorem mixedToModelL_apply {r s : ℕ} {x : B}
    (T : Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜]
         Bundle.continuousMultilinearMap 𝕜 s F E x) :
    (mixedToModelL (𝕜 := 𝕜) (F := F) (E := E) r s x).toFun T = mixedToModel T := rfl

@[simp]
theorem mixedToModel_add {r s : ℕ} {x : B}
    (T₁ T₂ : Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜]
             Bundle.continuousMultilinearMap 𝕜 s F E x) :
    mixedToModel (𝕜 := 𝕜) (F := F) (E := E) (T₁ + T₂) =
      mixedToModel T₁ + mixedToModel T₂ :=
  map_add (mixedContinuousLinearEquivAt (𝕜 := 𝕜) (F := F) (E := E) r s x).toContinuousLinearMap
    T₁ T₂

@[simp]
theorem mixedToModel_smul {r s : ℕ} {x : B}
    (c : 𝕜) (T : Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜]
                  Bundle.continuousMultilinearMap 𝕜 s F E x) :
    mixedToModel (𝕜 := 𝕜) (F := F) (E := E) (c • T) = c • mixedToModel T :=
  map_smul (mixedContinuousLinearEquivAt (𝕜 := 𝕜) (F := F) (E := E) r s x).toContinuousLinearMap
    c T

@[simp]
theorem mixedToModel_zero {r s : ℕ} {x : B} :
    mixedToModel (𝕜 := 𝕜) (F := F) (E := E)
      (0 : Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜]
           Bundle.continuousMultilinearMap 𝕜 s F E x) = 0 :=
  map_zero (mixedContinuousLinearEquivAt (𝕜 := 𝕜) (F := F) (E := E) r s x).toContinuousLinearMap

@[simp]
theorem mixedToModel_neg {r s : ℕ} {x : B}
    (T : Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜]
         Bundle.continuousMultilinearMap 𝕜 s F E x) :
    mixedToModel (𝕜 := 𝕜) (F := F) (E := E) (-T) = -mixedToModel T := by
  ext m; simp only [mixedToModel, neg_apply]; rfl

@[simp]
theorem mixedToModel_sub {r s : ℕ} {x : B}
    (T₁ T₂ : Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜]
             Bundle.continuousMultilinearMap 𝕜 s F E x) :
    mixedToModel (𝕜 := 𝕜) (F := F) (E := E) (T₁ - T₂) =
      mixedToModel T₁ - mixedToModel T₂ := by
  ext m; simp only [mixedToModel, sub_apply]; rfl

@[simp]
theorem mixedOfModel_mixedToModel {r s : ℕ} {x : B}
    (T : Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜]
         Bundle.continuousMultilinearMap 𝕜 s F E x) :
    mixedOfModel (𝕜 := 𝕜) (F := F) (E := E) (mixedToModel T) = T :=
  (mixedContinuousLinearEquivAt (𝕜 := 𝕜) (F := F) (E := E) r s x).left_inv T

@[simp]
theorem mixedToModel_mixedOfModel {r s : ℕ} {x : B}
    (f : ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜]
         ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜) :
    mixedToModel (𝕜 := 𝕜) (F := F) (E := E) (mixedOfModel (x := x) f) = f :=
  (mixedContinuousLinearEquivAt (𝕜 := 𝕜) (F := F) (E := E) r s x).right_inv f

theorem mixedToModel_continuous {r s : ℕ} {x : B} :
    Continuous
      (fun T : Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜]
              Bundle.continuousMultilinearMap 𝕜 s F E x =>
        mixedToModel (𝕜 := 𝕜) (F := F) (E := E) T) :=
  (mixedContinuousLinearEquivAt (𝕜 := 𝕜) (F := F) (E := E) r s x).toContinuousLinearMap.continuous

theorem mixedToModel_injective {r s : ℕ} {x : B} :
    Function.Injective
      (fun T : Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜]
              Bundle.continuousMultilinearMap 𝕜 s F E x =>
        mixedToModel (𝕜 := 𝕜) (F := F) (E := E) T) :=
  (mixedContinuousLinearEquivAt (𝕜 := 𝕜) (F := F) (E := E) r s x).injective

theorem mixedToModel_surjective {r s : ℕ} {x : B} :
    Function.Surjective
      (fun T : Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜]
              Bundle.continuousMultilinearMap 𝕜 s F E x =>
        mixedToModel (𝕜 := 𝕜) (F := F) (E := E) T) :=
  (mixedContinuousLinearEquivAt (𝕜 := 𝕜) (F := F) (E := E) r s x).surjective

theorem mixedToModel_bijective {r s : ℕ} {x : B} :
    Function.Bijective
      (fun T : Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜]
              Bundle.continuousMultilinearMap 𝕜 s F E x =>
        mixedToModel (𝕜 := 𝕜) (F := F) (E := E) T) :=
  (mixedContinuousLinearEquivAt (𝕜 := 𝕜) (F := F) (E := E) r s x).bijective

end Bundle.continuousMultilinearMap

end
end
-- ====== end DifferentialGeometry/Tensor/Mixed/Fiber.lean ======

-- ====== begin DifferentialGeometry/Tensor/Mixed/Bundle.lean ======
section


noncomputable section


open Bundle Set ContinuousLinearMap

open scoped Manifold Topology Bundle ContDiff BigOperators

namespace Bundle.continuousMultilinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {B : Type*} [TopologicalSpace B]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
variable [TopologicalSpace (TotalSpace F E)]
variable [FiberBundle F E] [VectorBundle 𝕜 F E]
variable {r s : ℕ}

noncomputable instance mixedTopology (r s : ℕ) :
    TopologicalSpace (TotalSpace
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜]
       ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
      (fun x : B => Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜]
                     Bundle.continuousMultilinearMap 𝕜 s F E x)) :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id 𝕜)
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜)
    (fun x => Bundle.continuousMultilinearMap 𝕜 r F E x)
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
    (fun x => Bundle.continuousMultilinearMap 𝕜 s F E x)

noncomputable instance mixedFiberBundle (r s : ℕ) :
    @FiberBundle B
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜]
       ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
      _ (by infer_instance : TopologicalSpace _)
      (fun x : B => Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜]
                     Bundle.continuousMultilinearMap 𝕜 s F E x)
      (mixedTopology r s) _ :=
  Bundle.ContinuousLinearMap.fiberBundle (RingHom.id 𝕜)
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜)
    (fun x => Bundle.continuousMultilinearMap 𝕜 r F E x)
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
    (fun x => Bundle.continuousMultilinearMap 𝕜 s F E x)

noncomputable instance mixedVectorBundle (r s : ℕ) :
    @VectorBundle 𝕜 B
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜]
       ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
      (fun x : B => Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜]
                     Bundle.continuousMultilinearMap 𝕜 s F E x)
      _
      (fun x => by infer_instance) (fun x => by infer_instance)
      inferInstance inferInstance _
      (mixedTopology r s) _
      (mixedFiberBundle r s) :=
  Bundle.ContinuousLinearMap.vectorBundle (RingHom.id 𝕜)
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜)
    (fun x => Bundle.continuousMultilinearMap 𝕜 r F E x)
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
    (fun x => Bundle.continuousMultilinearMap 𝕜 s F E x)

section smooth

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
variable {HB : Type*} [TopologicalSpace HB]
variable (IB : ModelWithCorners 𝕜 EB HB)
variable [ChartedSpace HB B]
variable (n : WithTop ℕ∞)
variable [ContMDiffVectorBundle n F E IB]

noncomputable instance mixedSmoothVectorBundle (r s : ℕ) :
    @ContMDiffVectorBundle n 𝕜 B
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜]
       ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
      (fun x : B => Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜]
                     Bundle.continuousMultilinearMap 𝕜 s F E x)
      _ EB _ _ HB _ IB _ _ _ _ _ _
      (mixedTopology r s) _
      (mixedFiberBundle r s)
      (mixedVectorBundle r s) :=
  ContMDiffVectorBundle.continuousLinearMap

end smooth

end Bundle.continuousMultilinearMap

end
end
-- ====== end DifferentialGeometry/Tensor/Mixed/Bundle.lean ======

-- ====== begin DifferentialGeometry/Tensor/Mixed/Field.lean ======
section


noncomputable section
namespace DifferentialGeometry


open Bundle Set ContinuousLinearMap

open scoped Manifold Topology Bundle ContDiff BigOperators

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
variable {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
variable {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
variable {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
  [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]

abbrev MixedSection
    (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
    {HB : Type*} [TopologicalSpace HB] (IB : ModelWithCorners 𝕜 EB HB)
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
    (E : B → Type*) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
    [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] [VectorBundle 𝕜 F E]
    (n : WithTop ℕ∞) (r s : ℕ) :=
  @ContMDiffSection 𝕜 _ EB _ _ HB _ IB B _ _
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin r => F) 𝕜 →L[𝕜]
     ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
    _ _ n
    (fun x => Bundle.continuousMultilinearMap 𝕜 r F E x →L[𝕜]
              Bundle.continuousMultilinearMap 𝕜 s F E x)
    (Bundle.continuousMultilinearMap.mixedTopology r s)
    (fun _ => inferInstance)
    (Bundle.continuousMultilinearMap.mixedFiberBundle r s)

namespace MixedSection

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
variable (n : WithTop ℕ∞) [ContMDiffVectorBundle n F E IB]

noncomputable def toMultilinearSection {s : ℕ}
    (T : MixedSection 𝕜 F IB E n 0 s) :
    MultilinearSection 𝕜 F IB E n s :=
  ⟨fun x => T x (ContinuousMultilinearMap.constOfIsEmpty 𝕜 (fun _ : Fin 0 => E x) 1), by
    exact T.contMDiff.clm_bundle_apply
      (MultilinearSection.fromScalarField (F := F) (E := E) n
        (fun _ => (1 : 𝕜)) contMDiff_const).contMDiff⟩

noncomputable def eval₀ (x : B) :
    Bundle.continuousMultilinearMap 𝕜 0 F E x →L[𝕜] 𝕜 :=
  (continuousMultilinearCurryFin0 𝕜 F 𝕜).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (Bundle.continuousMultilinearMap.toModelL (𝕜 := 𝕜) (F := F) (E := E) 0 x)

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] in
theorem eval₀_apply (x : B) (T : Bundle.continuousMultilinearMap 𝕜 0 F E x) :
    eval₀ (F := F) (E := E) x T = T Fin.elim0 := by
  change (continuousMultilinearCurryFin0 𝕜 F 𝕜)
      (Bundle.continuousMultilinearMap.toModel (F := F) (E := E) T) = T Fin.elim0
  rw [continuousMultilinearCurryFin0_apply]
  exact congrArg T (Subsingleton.elim _ _)

noncomputable def fromMultilinearSection {s : ℕ}
    (α : MultilinearSection 𝕜 F IB E n s) :
    MixedSection 𝕜 F IB E n 0 s :=
  ⟨fun x => (eval₀ (F := F) (E := E) x).smulRight (α x), by
    intro x₀
    rw [contMDiffAt_section x₀]
    have hα := (contMDiffAt_section x₀).mp α.contMDiff.contMDiffAt
    refine ((contMDiffAt_const
      (c := ContinuousLinearMap.smulRightL 𝕜
        (ContinuousMultilinearMap 𝕜 (fun _ : Fin 0 => F) 𝕜)
        (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
        (continuousMultilinearCurryFin0 𝕜 F 𝕜).toContinuousLinearMap)).clm_apply
      hα).congr_of_eventuallyEq ?_
    filter_upwards [(trivializationAt F E x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F E x₀)] with x hx
    have hx_s : x ∈ (trivializationAt (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
      (Bundle.continuousMultilinearMap 𝕜 s F E) x₀).baseSet := hx
    apply ContinuousLinearMap.ext
    intro ω₀
    apply ContinuousMultilinearMap.ext
    intro m
    rw [hom_trivializationAt_apply]
    simp only [ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smulRightL_apply_apply,
      smul_apply,
      map_smul,
      eval₀_apply]
    rw [Bundle.continuousMultilinearMap.triv_zero_symmL_apply_elim0
      (F := F) (E := E) x₀ x hx ω₀]
    congr 2
    rw [(trivializationAt (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
      (Bundle.continuousMultilinearMap 𝕜 s F E) x₀).continuousLinearMapAt_apply 𝕜]
    exact congrFun ((trivializationAt _ (Bundle.continuousMultilinearMap 𝕜 s F E) x₀
      ).coe_linearMapAt_of_mem (R := 𝕜) hx_s) (α x)⟩

def smulByFun {r s : ℕ}
    (φ : B → 𝕜) (hφ : ContMDiff IB 𝓘(𝕜) n φ)
    (T : MixedSection 𝕜 F IB E n r s) :
    MixedSection 𝕜 F IB E n r s :=
  ⟨fun x => φ x • T x, hφ.smul_section T.contMDiff⟩

@[simp]
theorem toMultilinearSection_add {s : ℕ}
    (T₁ T₂ : MixedSection 𝕜 F IB E n 0 s) :
    (T₁ + T₂).toMultilinearSection n =
      T₁.toMultilinearSection n + T₂.toMultilinearSection n := by
  apply ContMDiffSection.ext
  intro x
  apply Bundle.continuousMultilinearMap.ext
  intro m
  rfl

@[simp]
theorem toMultilinearSection_smulByFun {s : ℕ}
    (φ : B → 𝕜) (hφ : ContMDiff IB 𝓘(𝕜) n φ)
    (T : MixedSection 𝕜 F IB E n 0 s) :
    (smulByFun n φ hφ T).toMultilinearSection n =
      MultilinearSection.smulByFun n φ hφ (T.toMultilinearSection n) := by
  apply ContMDiffSection.ext
  intro x
  apply Bundle.continuousMultilinearMap.ext
  intro m
  rfl

omit [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace B]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] in
theorem zero_fiber_eq_smul_constOfIsEmpty {x : B}
    (ψ : Bundle.continuousMultilinearMap 𝕜 0 F E x) :
    (ψ Fin.elim0) • (ContinuousMultilinearMap.constOfIsEmpty 𝕜 (fun _ : Fin 0 => E x) 1
      : Bundle.continuousMultilinearMap 𝕜 0 F E x) = ψ := by
  apply Bundle.continuousMultilinearMap.ext
  intro m
  rw [smul_apply,
    ContinuousMultilinearMap.constOfIsEmpty_apply, smul_eq_mul, mul_one]
  exact (congrArg ψ (Subsingleton.elim _ _)).symm

@[simp]
theorem toMultilinearSection_fromMultilinearSection {s : ℕ}
    (α : MultilinearSection 𝕜 F IB E n s) :
    (fromMultilinearSection n α).toMultilinearSection n = α := by
  apply ContMDiffSection.ext
  intro x
  change ((eval₀ (F := F) (E := E) x).smulRight (α x))
      (ContinuousMultilinearMap.constOfIsEmpty 𝕜 (fun _ : Fin 0 => E x) 1) = α x
  rw [ContinuousLinearMap.smulRight_apply, eval₀_apply,
    ContinuousMultilinearMap.constOfIsEmpty_apply, one_smul]

@[simp]
theorem fromMultilinearSection_toMultilinearSection {s : ℕ}
    (T : MixedSection 𝕜 F IB E n 0 s) :
    fromMultilinearSection n (T.toMultilinearSection n) = T := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro ψ
  change ((eval₀ (F := F) (E := E) x).smulRight (T x
      (ContinuousMultilinearMap.constOfIsEmpty 𝕜 (fun _ : Fin 0 => E x) 1))) ψ = T x ψ
  rw [ContinuousLinearMap.smulRight_apply, eval₀_apply]
  rw [← map_smul (T x), zero_fiber_eq_smul_constOfIsEmpty ψ]

theorem fromMultilinearSection_add {s : ℕ}
    (α β : MultilinearSection 𝕜 F IB E n s) (x : B) :
    (fromMultilinearSection n (α + β)).1 x =
    (fromMultilinearSection n α).1 x + (fromMultilinearSection n β).1 x := by
  change (eval₀ (F := F) (E := E) x).smulRight (α.1 x + β.1 x) =
    (eval₀ (F := F) (E := E) x).smulRight (α.1 x) +
      (eval₀ (F := F) (E := E) x).smulRight (β.1 x)
  apply ContinuousLinearMap.ext
  intro ψ
  rw [add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
    smul_add]

theorem fromMultilinearSection_smulByFun {s : ℕ}
    (φ : B → 𝕜) (hφ : ContMDiff IB 𝓘(𝕜) n φ)
    (α : MultilinearSection 𝕜 F IB E n s) (x : B) :
    (fromMultilinearSection n (MultilinearSection.smulByFun n φ hφ α)).1 x =
    φ x • (fromMultilinearSection n α).1 x := by
  change (eval₀ (F := F) (E := E) x).smulRight (φ x • α.1 x) =
    φ x • (eval₀ (F := F) (E := E) x).smulRight (α.1 x)
  apply ContinuousLinearMap.ext
  intro ψ
  rw [smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smulRight_apply, smul_comm]

end MixedSection

section BundleEquiv

open DifferentialGeometry.MixedSection

variable {s : ℕ}

noncomputable def multilinearBundleMixedBundleEquiv
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM}
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
    {FM : Type*} [NormedAddCommGroup FM] [NormedSpace ℝ FM] [FiniteDimensional ℝ FM]
    [CompleteSpace ℝ]
    {EM' : M → Type*} [∀ x, NormedAddCommGroup (EM' x)] [∀ x, NormedSpace ℝ (EM' x)]
    [TopologicalSpace (TotalSpace FM EM')]
    [FiberBundle FM EM'] [VectorBundle ℝ FM EM']
    {nm : ℕ∞} [Fact (1 ≤ nm)] [ContMDiffVectorBundle nm FM EM' IM]
    [IsManifold IM ∞ M] [T2Space M]
    [FiniteDimensional ℝ EM] :
    ContMDiffVectorBundleEquiv ℝ IM nm
      (ContinuousMultilinearMap ℝ (fun _ : Fin s => FM) ℝ)
      (Bundle.continuousMultilinearMap ℝ s FM EM')
      (ContinuousMultilinearMap ℝ (fun _ : Fin 0 => FM) ℝ →L[ℝ]
       ContinuousMultilinearMap ℝ (fun _ : Fin s => FM) ℝ)
      (fun x => Bundle.continuousMultilinearMap ℝ 0 FM EM' x →L[ℝ]
                Bundle.continuousMultilinearMap ℝ s FM EM' x) := by
  let Fequiv : Cₛ^nm⟮IM; ContinuousMultilinearMap ℝ (fun _ : Fin s => FM) ℝ,
        Bundle.continuousMultilinearMap ℝ s FM EM'⟯
      ≃ₗ[C^nm⟮IM, M; ℝ⟯]
      Cₛ^nm⟮IM; ContinuousMultilinearMap ℝ (fun _ : Fin 0 => FM) ℝ →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin s => FM) ℝ,
        fun x => Bundle.continuousMultilinearMap ℝ 0 FM EM' x →L[ℝ]
                  Bundle.continuousMultilinearMap ℝ s FM EM' x⟯ :=
    { toFun := fun α => fromMultilinearSection nm α
      invFun := fun T => toMultilinearSection nm T
      map_add' := fun α β => by
        apply ContMDiffSection.ext; intro x
        exact fromMultilinearSection_add nm α β x
      map_smul' := fun φ α => by
        apply ContMDiffSection.ext; intro x
        exact fromMultilinearSection_smulByFun nm φ φ.contMDiff α x
      left_inv := fun α => toMultilinearSection_fromMultilinearSection nm α
      right_inv := fun T => fromMultilinearSection_toMultilinearSection nm T }
  exact ContMDiffVectorBundleEquiv.ofLinearEquivSection Fequiv

end BundleEquiv

end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Tensor/Mixed/Field.lean ======
