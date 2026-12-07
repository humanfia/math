-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/LocalDegree/IsolatedZero.lean, DifferentialGeometry/Topology/LocalDegree/Euclidean.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.LocalDegree.SphereMap
import Submission.DG.Topology.LocalDegree.SphereDegree

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/LocalDegree/IsolatedZero.lean ======
section


set_option autoImplicit false
open Filter Metric Set
open scoped Topology
noncomputable section
namespace DifferentialGeometry.LocalDegree
variable {E F : Type*} [PseudoMetricSpace E] [TopologicalSpace F] [Zero F]

structure IsolatingRadius (f : E → F) (x : E) (R : ℝ) : Prop where
  pos : 0 < R
  continuousOn : ContinuousOn f (closedBall x R)
  zero_iff : ∀ y ∈ closedBall x R, f y = 0 ↔ y = x


def isolatedZero (f : E → F) (x : E) : Prop :=
  ∃ R, IsolatingRadius f x R

namespace IsolatingRadius

variable {f g : E → F} {x : E} {R : ℝ} (h : IsolatingRadius f x R)

include h


theorem zero : f x = 0 := (h.zero_iff x (mem_closedBall_self h.pos.le)).mpr rfl


theorem nonzero (y : E) (hy : y ∈ closedBall x R) (hne : y ≠ x) : f y ≠ 0 :=
  mt (h.zero_iff y hy).mp hne


theorem mono {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) : IsolatingRadius f x r where
  pos := hr
  continuousOn := h.continuousOn.mono (closedBall_subset_closedBall hrR)
  zero_iff y hy := h.zero_iff y (closedBall_subset_closedBall hrR hy)


theorem congr (hfg : EqOn f g (closedBall x R)) : IsolatingRadius g x R where
  pos := h.pos
  continuousOn := h.continuousOn.congr hfg.symm
  zero_iff y hy := by rw [← hfg hy]; exact h.zero_iff y hy

end IsolatingRadius

theorem isolatedZero_of_nhds {f : E → F} {x : E} {s : Set E}
    (hs : s ∈ 𝓝 x) (hc : ContinuousOn f s) (hz : f x = 0)
    (hzero : ∀ᶠ y in 𝓝[≠] x, f y ≠ 0) : isolatedZero f x := by
  have hs' : ∀ᶠ y in 𝓝 x, y ∈ s := hs
  have hn := hs'.and (eventually_nhdsWithin_iff.mp hzero)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨ε / 2, ?_⟩
  have hsub : closedBall x (ε / 2) ⊆ s ∩ {y | y ≠ x → f y ≠ 0} := by
    intro y hy
    apply hball
    exact (closedBall_subset_ball (by linarith)) hy
  exact {
    pos := by positivity
    continuousOn := hc.mono (fun y hy ↦ (hsub hy).1)
    zero_iff := fun y hy ↦ ⟨fun hfy ↦ by
      by_contra hne
      exact (hsub hy).2 hne hfy, fun hyx ↦ hyx ▸ hz⟩ }


theorem isolatedZero_congr {f g : E → F} {x : E} (hfg : f =ᶠ[𝓝 x] g) :
    isolatedZero f x ↔ isolatedZero g x := by
  suffices transfer : ∀ {f g : E → F}, f =ᶠ[𝓝 x] g →
      isolatedZero f x → isolatedZero g x from
    ⟨transfer hfg, transfer hfg.symm⟩
  intro f g hfg ⟨R, hR⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hfg
  let r := min R (ε / 2)
  have hr : 0 < r := lt_min hR.pos (by positivity)
  have hrr : r ≤ R := min_le_left _ _
  refine ⟨r, (hR.mono hr hrr).congr ?_⟩
  intro y hy
  exact hball (closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _)
    (by linarith)) hy)

end DifferentialGeometry.LocalDegree
end
end
-- ====== end DifferentialGeometry/Topology/LocalDegree/IsolatedZero.lean ======

-- ====== begin DifferentialGeometry/Topology/LocalDegree/Euclidean.lean ======
section


set_option autoImplicit false
open Filter Metric Set
open scoped Topology
noncomputable section
namespace DifferentialGeometry.LocalDegree
variable {d : ℕ}


theorem euclideanSphereDegree_sphereMap_eq
    (f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)))
    (x : EuclideanSpace ℝ (Fin (d + 1))) (R : ℝ)
    (hf : ContinuousOn f (closedBall x R))
    (hz : ∀ y ∈ closedBall x R, y ≠ x → f y ≠ 0) (r₀ r₁ : Ioc (0 : ℝ) R) :
    euclideanSphereDegree (sphereMap f x R hf hz r₀) =
      euclideanSphereDegree (sphereMap f x R hf hz r₁) :=
  euclideanSphereDegree_eq_of_homotopy (sphereMapHomotopy f x R hf hz r₀ r₁)

private def radiusSphereMap
    {f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {x : EuclideanSpace ℝ (Fin (d + 1))} {R : ℝ} (h : IsolatingRadius f x R) :
    C(EuclideanSphere d, EuclideanSphere d) :=
  sphereMap f x R h.continuousOn h.nonzero ⟨R, h.pos, le_rfl⟩

private theorem radius_degree_eq
    {f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {x : EuclideanSpace ℝ (Fin (d + 1))} {R S : ℝ}
    (hR : IsolatingRadius f x R) (hS : IsolatingRadius f x S) :
    euclideanSphereDegree (radiusSphereMap hR) = euclideanSphereDegree (radiusSphereMap hS) := by
  let r : ℝ := min R S
  have hr : 0 < r := lt_min hR.pos hS.pos
  have hrR : r ≤ R := min_le_left _ _
  have hrS : r ≤ S := min_le_right _ _
  calc
    euclideanSphereDegree (radiusSphereMap hR) =
        euclideanSphereDegree (sphereMap f x R hR.continuousOn hR.nonzero ⟨r, hr, hrR⟩) :=
      euclideanSphereDegree_sphereMap_eq _ _ _ _ _ _ _
    _ = euclideanSphereDegree (sphereMap f x S hS.continuousOn hS.nonzero ⟨r, hr, hrS⟩) := by
      congr 1
    _ = euclideanSphereDegree (radiusSphereMap hS) :=
      euclideanSphereDegree_sphereMap_eq _ _ _ _ _ _ _

def euclideanLocalDegree
    (f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)))
    (x : EuclideanSpace ℝ (Fin (d + 1))) (h : isolatedZero f x) : ℤ :=
  euclideanSphereDegree (radiusSphereMap h.choose_spec)


theorem euclideanLocalDegree_eq_sphereDegree
    {f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {x : EuclideanSpace ℝ (Fin (d + 1))} (h : isolatedZero f x)
    {R : ℝ} (hR : IsolatingRadius f x R) (r : Ioc (0 : ℝ) R) :
    euclideanLocalDegree f x h =
      euclideanSphereDegree (sphereMap f x R hR.continuousOn hR.nonzero r) :=
  (radius_degree_eq h.choose_spec hR).trans
    (euclideanSphereDegree_sphereMap_eq _ _ _ _ _ _ _)


theorem euclideanLocalDegree_generator
    {f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {x : EuclideanSpace ℝ (Fin (d + 1))} (h : isolatedZero f x)
    {R : ℝ} (hR : IsolatingRadius f x R) (r : Ioc (0 : ℝ) R) :
    DifferentialGeometry.Homology.reducedSingularHomologyMap (ModuleCat.of ℤ ℤ)
        (TopCat.ofHom (sphereMap f x R hR.continuousOn hR.nonzero r)) d
          (euclideanSphereTopGenerator d) =
      euclideanLocalDegree f x h • euclideanSphereTopGenerator d := by
  rw [euclideanLocalDegree_eq_sphereDegree h hR r]
  exact euclideanSphereDegree_generator _


theorem euclideanLocalDegree_congr
    {f g : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hf : isolatedZero f x) (hg : isolatedZero g x) (hfg : f =ᶠ[𝓝 x] g) :
    euclideanLocalDegree f x hf = euclideanLocalDegree g x hg := by
  let R := hf.choose
  have hR : IsolatingRadius f x R := hf.choose_spec
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hfg
  let r := min R (ε / 2)
  have hr : 0 < r := lt_min hR.pos (by positivity)
  have hrr : r ≤ R := min_le_left _ _
  have heq : EqOn f g (closedBall x r) := fun y hy ↦
    hball (closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (by linarith)) hy)
  have hfr := hR.mono hr hrr
  have hgr := hfr.congr heq
  rw [euclideanLocalDegree_eq_sphereDegree hf hfr ⟨r, hr, le_rfl⟩,
    euclideanLocalDegree_eq_sphereDegree hg hgr ⟨r, hr, le_rfl⟩]
  congr 1
  apply ContinuousMap.ext
  intro v
  apply Subtype.ext
  simp only [sphereMap_apply]
  rw [heq (by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere v, mul_one])]


theorem isolatedZero_euclidean_id :
    isolatedZero (fun y : EuclideanSpace ℝ (Fin (d + 1)) => y) 0 :=
  ⟨1, ⟨by norm_num, continuousOn_id, fun _ _ => Iff.rfl⟩⟩


@[simp]
theorem euclideanLocalDegree_id :
    euclideanLocalDegree (fun y : EuclideanSpace ℝ (Fin (d + 1)) => y) 0
      isolatedZero_euclidean_id = 1 := by
  have hR : IsolatingRadius (fun y : EuclideanSpace ℝ (Fin (d + 1)) => y) 0 1 :=
    ⟨by norm_num, continuousOn_id, fun _ _ => Iff.rfl⟩
  rw [euclideanLocalDegree_eq_sphereDegree isolatedZero_euclidean_id hR ⟨1, by norm_num, le_rfl⟩]
  change euclideanSphereDegree (sphereMap (fun y : EuclideanSpace ℝ (Fin (d + 1)) => y)
    0 1 continuousOn_id (fun _ _ h => h) ⟨1, by norm_num, le_rfl⟩) = 1
  rw [sphereMap_id, euclideanSphereDegree_id]

end DifferentialGeometry.LocalDegree
end
end
-- ====== end DifferentialGeometry/Topology/LocalDegree/Euclidean.lean ======
