import Submission.Obl.hs304_simply_connected_delooping_rational_acyclic.AugmentedChains
import Submission.Obl.hs304_postnikov_mapping_fiber_homotopy.HomotopyFiber

/-! Local chain maps determined by a choice of lifted simplex chains. -/

noncomputable section

namespace Submission.Obl.hs304_simply_connected_delooping_rational_acyclic

open CategoryTheory
open Submission.Obl.hs304_postnikov_mapping_fiber_homotopy

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X K L M : Type} [TopologicalSpace X] [TopologicalSpace K]
  [TopologicalSpace L] [TopologicalSpace M]

/-- A map of domains gives a map of their based path-fibration pullbacks. -/
def fiberMap (f : C(K, X)) (g : C(L, K)) (x : X) :
    C(HomotopyFiber.Fiber (f.comp g) x, HomotopyFiber.Fiber f x) where
  toFun z := ⟨(g z.val.1, z.val.2), z.property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (g.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)

@[simp] theorem fiberMap_id (f : C(K, X)) (x : X) :
    fiberMap f (ContinuousMap.id K) x = ContinuousMap.id (HomotopyFiber.Fiber f x) := rfl

@[simp] theorem fiberMap_comp (f : C(K, X)) (g : C(L, K)) (h : C(M, L)) (x : X) :
    (fiberMap f g x).comp (fiberMap (f.comp g) h x) = fiberMap f (g.comp h) x := rfl

/-- A collection of lifted `n`-simplex chains gives a local degree-`n` map
over every continuous map into `X`. -/
def localLift (x : X) (n : ℕ)
    (u : ∀ σ : C(Simplex n, X), Chains (HomotopyFiber.Fiber σ x) n)
    (f : C(K, X)) : Chains K n →ₗ[ℚ] Chains (HomotopyFiber.Fiber f x) n :=
  extendLinear n (fun θ => (chainMap (fiberMap f θ x)).f n (u (f.comp θ)))

@[simp] theorem localLift_simplex (x : X) (n : ℕ)
    (u : ∀ σ : C(Simplex n, X), Chains (HomotopyFiber.Fiber σ x) n)
    (f : C(K, X)) (θ : C(Simplex n, K)) :
    localLift x n u f (simplex θ) = (chainMap (fiberMap f θ x)).f n (u (f.comp θ)) :=
  extendLinear_simplex n _ θ

@[simp] theorem localLift_identity (x : X) (n : ℕ)
    (u : ∀ σ : C(Simplex n, X), Chains (HomotopyFiber.Fiber σ x) n)
    (σ : C(Simplex n, X)) :
    localLift x n u σ (simplex (ContinuousMap.id (Simplex n))) = u σ := by
  rw [localLift_simplex]
  change (chainMap (ContinuousMap.id (HomotopyFiber.Fiber σ x))).f n (u σ) = u σ
  rw [chainMap_id]
  rfl

/-- The local maps are natural under maps of domains, even though the
chosen simplex fillers need not be natural themselves. -/
theorem localLift_natural (x : X) (n : ℕ)
    (u : ∀ σ : C(Simplex n, X), Chains (HomotopyFiber.Fiber σ x) n)
    (f : C(K, X)) (g : C(L, K)) (c : Chains L n) :
    (chainMap (fiberMap f g x)).f n (localLift x n u (f.comp g) c) =
      localLift x n u f ((chainMap g).f n c) := by
  have h : ((chainMap (fiberMap f g x)).f n).hom.comp (localLift x n u (f.comp g)) =
      (localLift x n u f).comp ((chainMap g).f n).hom := by
    apply chains_ext
    intro θ
    simp only [LinearMap.comp_apply, localLift_simplex, chainMap_simplex]
    rw [chainMap_comp_apply, fiberMap_comp]
    rfl
  exact LinearMap.congr_fun h c

/-- Augmentation of a local map in degree zero. -/
theorem localLift_augmentation (x : X)
    (u : ∀ σ : C(Simplex 0, X), Chains (HomotopyFiber.Fiber σ x) 0)
    (hu : ∀ σ, augmentation _ (u σ) = 1) (f : C(K, X)) (c : Chains K 0) :
    augmentation _ (localLift x 0 u f c) = augmentation K c := by
  have h : (augmentation _).comp (localLift x 0 u f) = augmentation K := by
    apply chains_ext
    intro θ
    simp only [LinearMap.comp_apply, localLift_simplex, augmentation_simplex]
    have he := LinearMap.congr_fun (augmentation_natural (fiberMap f θ x)) (u (f.comp θ))
    exact he.trans (hu _)
  exact LinearMap.congr_fun h c

/-- A boundary formula on the chosen fundamental chains implies the chain
map identity over every domain. -/
theorem localLift_boundary (x : X) (n : ℕ)
    (u : ∀ σ : C(Simplex n, X), Chains (HomotopyFiber.Fiber σ x) n)
    (v : ∀ σ : C(Simplex (n + 1), X), Chains (HomotopyFiber.Fiber σ x) (n + 1))
    (hv : ∀ σ, boundary _ n (v σ) =
      localLift x n u σ (boundary (Simplex (n + 1)) n
        (simplex (ContinuousMap.id (Simplex (n + 1))))))
    (f : C(K, X)) (c : Chains K (n + 1)) :
    boundary _ n (localLift x (n + 1) v f c) =
      localLift x n u f (boundary K n c) := by
  have h : (boundary _ n).comp (localLift x (n + 1) v f) =
      (localLift x n u f).comp (boundary K n) := by
    apply chains_ext
    intro θ
    simp only [LinearMap.comp_apply, localLift_simplex]
    rw [boundary_chainMap_apply, hv, localLift_natural]
    rw [← boundary_chainMap_apply, chainMap_simplex]
    rfl
  exact LinearMap.congr_fun h c

/-- Exact projection on fundamental chains gives exact projection on all
local chains. -/
theorem localLift_projection (x : X) (n : ℕ)
    (u : ∀ σ : C(Simplex n, X), Chains (HomotopyFiber.Fiber σ x) n)
    (hu : ∀ σ, (chainMap (HomotopyFiber.projection σ x)).f n (u σ) =
      simplex (ContinuousMap.id (Simplex n)))
    (f : C(K, X)) (c : Chains K n) :
    (chainMap (HomotopyFiber.projection f x)).f n (localLift x n u f c) = c := by
  have h : ((chainMap (HomotopyFiber.projection f x)).f n).hom.comp
      (localLift x n u f) = LinearMap.id := by
    apply chains_ext
    intro θ
    simp only [LinearMap.comp_apply, localLift_simplex, LinearMap.id_apply]
    rw [chainMap_comp_apply]
    have he : (HomotopyFiber.projection f x).comp (fiberMap f θ x) =
        θ.comp (HomotopyFiber.projection (f.comp θ) x) := rfl
    rw [he, ← chainMap_comp_apply, hu, chainMap_simplex]
    rfl
  exact LinearMap.congr_fun h c

end Submission.Obl.hs304_simply_connected_delooping_rational_acyclic
