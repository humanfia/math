-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/TerminalModel/PlanarDisk/ModelRealization.lean.
-- Adapted from o150/x0392 at 715ed45, TerminalModel/PlanarDisk/ModelRealization.lean.
-- Adapted from this LOT tree, o022/x0272 f0d0cb5, Submission/Obl/Piccirillo__finitePLHomeomorphOfCompactPolygonPair/PlanarDisk/ModelRealization.lean.
-- Adapted from same-tree o014, x0025/x0405 at 04837b3, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/PlanarDisk/ModelRealization.lean.
import Mathlib
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.PlanarDisk.HullWeights
import LeanPool.ClassificationOfSurfaces.Moise.IntrinsicComplex
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.PlanarDisk.Common

noncomputable section


section
open Set
open scoped BigOperators
open LeanEval.Topology.ClassificationOfSurfaces
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.AffineRealization, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/Realization.lean:14-23, lib 73afa41051ce.
--   where it stands there: open Set | open scoped BigOperators | open LeanEval.Topology.ClassificationOfSurfaces | open LeanEval.Topology.ClassificationOfSurfaces.Moise | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- A straight realization of an intrinsic two-complex in a real vector space. -/
structure AffineRealization (K : IntrinsicTwoComplex) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  position : K.Vertex → E
  injective : Function.Injective position
  independent : ∀ t ∈ K.faces, AffineIndependent ℝ (fun v : t => position v)
  meet : ∀ t ∈ K.faces, ∀ u ∈ K.faces,
    convexHull ℝ (position '' (t : Set K.Vertex)) ∩
      convexHull ℝ (position '' (u : Set K.Vertex)) =
      convexHull ℝ (position '' ((t ∩ u : Finset K.Vertex) : Set K.Vertex))

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel
end

section
open Set
open scoped BigOperators
open LeanEval.Topology.ClassificationOfSurfaces
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace AffineRealization
variable {K : IntrinsicTwoComplex} (R : AffineRealization K E)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.AffineRealization.eval, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/Realization.lean:29-30, lib 73afa41051ce.
--   where it stands there: open Set | open scoped BigOperators | open LeanEval.Topology.ClassificationOfSurfaces | open LeanEval.Topology.ClassificationOfSurfaces.Moise | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] | namespace AffineRealization | variable {K : IntrinsicTwoComplex} (R : AffineRealization K E)
noncomputable def eval : (K.Vertex → ℝ) →ᵃ[ℝ] E :=
  (∑ v, (LinearMap.proj v).smulRight (R.position v)).toAffineMap


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.AffineRealization.eval_apply, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/Realization.lean:32-34, lib 73afa41051ce.
--   where it stands there: open Set | open scoped BigOperators | open LeanEval.Topology.ClassificationOfSurfaces | open LeanEval.Topology.ClassificationOfSurfaces.Moise | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] | namespace AffineRealization | variable {K : IntrinsicTwoComplex} (R : AffineRealization K E)
@[simp] theorem eval_apply (w : K.Vertex → ℝ) :
    R.eval w = ∑ v, w v • R.position v := by
  simp [eval]


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.AffineRealization.carrier, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/Realization.lean:36-37, lib 73afa41051ce.
--   where it stands there: open Set | open scoped BigOperators | open LeanEval.Topology.ClassificationOfSurfaces | open LeanEval.Topology.ClassificationOfSurfaces.Moise | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] | namespace AffineRealization | variable {K : IntrinsicTwoComplex} (R : AffineRealization K E)
def carrier (t : Finset K.Vertex) : Set E :=
  convexHull ℝ (R.position '' (t : Set K.Vertex))


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.AffineRealization.support, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/Realization.lean:39-39, lib 73afa41051ce.
--   where it stands there: open Set | open scoped BigOperators | open LeanEval.Topology.ClassificationOfSurfaces | open LeanEval.Topology.ClassificationOfSurfaces.Moise | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] | namespace AffineRealization | variable {K : IntrinsicTwoComplex} (R : AffineRealization K E)
def support : Set E := ⋃ t ∈ K.faces, R.carrier t


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.AffineRealization.sum_restrict, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/Realization.lean:41-47, lib 73afa41051ce.
--   where it stands there: open Set | open scoped BigOperators | open LeanEval.Topology.ClassificationOfSurfaces | open LeanEval.Topology.ClassificationOfSurfaces.Moise | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] | namespace AffineRealization | variable {K : IntrinsicTwoComplex} (R : AffineRealization K E)
lemma sum_restrict {F : Type*} [AddCommMonoid F] (w : K.Vertex → F)
    (t : Finset K.Vertex) (h : ∀ v ∉ t, w v = 0) :
    ∑ v, w v = ∑ v : t, w v := by
  rw [Finset.sum_coe_sort]
  exact (Finset.sum_subset (Finset.subset_univ t) (by
    intro v _ hv
    exact h v hv)).symm


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.AffineRealization.eval_restrict, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/Realization.lean:49-53, lib 73afa41051ce.
--   where it stands there: open Set | open scoped BigOperators | open LeanEval.Topology.ClassificationOfSurfaces | open LeanEval.Topology.ClassificationOfSurfaces.Moise | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] | namespace AffineRealization | variable {K : IntrinsicTwoComplex} (R : AffineRealization K E)
lemma eval_restrict (t : Finset K.Vertex) (w : K.Vertex → ℝ)
    (hw : ∀ v ∉ t, w v = 0) :
    R.eval w = ∑ v : t, w v • R.position v := by
  rw [eval_apply]
  exact sum_restrict _ t (fun v hv => by rw [hw v hv, zero_smul])


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.AffineRealization.eval_mem_carrier, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/Realization.lean:55-62, lib 73afa41051ce.
--   where it stands there: open Set | open scoped BigOperators | open LeanEval.Topology.ClassificationOfSurfaces | open LeanEval.Topology.ClassificationOfSurfaces.Moise | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] | namespace AffineRealization | variable {K : IntrinsicTwoComplex} (R : AffineRealization K E)
lemma eval_mem_carrier (t : Finset K.Vertex) (w : K.Vertex → ℝ)
    (hw : ∀ v ∉ t, w v = 0) (h0 : ∀ v, 0 ≤ w v) (h1 : ∑ v, w v = 1) :
    R.eval w ∈ R.carrier t := by
  apply mem_convexHull_of_exists_fintype (fun v : t => w v) (fun v : t => R.position v)
  · exact fun v => h0 v
  · rwa [← sum_restrict w t hw]
  · exact fun v => ⟨v, v.2, rfl⟩
  · exact (R.eval_restrict t w hw).symm


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.AffineRealization.exists_weights, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/Realization.lean:64-85, lib 73afa41051ce.
--   where it stands there: open Set | open scoped BigOperators | open LeanEval.Topology.ClassificationOfSurfaces | open LeanEval.Topology.ClassificationOfSurfaces.Moise | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] | namespace AffineRealization | variable {K : IntrinsicTwoComplex} (R : AffineRealization K E)
lemma exists_weights (t : Finset K.Vertex) {p : E} (hp : p ∈ R.carrier t) :
    ∃ w : K.Vertex → ℝ, (∀ v ∉ t, w v = 0) ∧
      (∀ v, 0 ≤ w v) ∧ (∑ v, w v = 1) ∧ R.eval w = p := by
  classical
  have hr : range (fun v : t => R.position v) = R.position '' (t : Set K.Vertex) := by
    ext p
    simp
  rw [carrier, ← hr,
    Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel.DiskWeights.convexHull_eq_weightedPoint_image] at hp
  obtain ⟨a, ha, hpa⟩ := hp
  let w : K.Vertex → ℝ := fun v => if h : v ∈ t then a ⟨v, h⟩ else 0
  have hw (v : K.Vertex) (hv : v ∉ t) : w v = 0 := by simp [w, hv]
  have hwa (v : t) : w v = a v := by simp [w, v.2]
  refine ⟨w, hw, ?_, ?_, ?_⟩
  · intro v
    by_cases hv : v ∈ t
    · simpa [w, hv] using ha.1 ⟨v, hv⟩
    · simp [w, hv]
  · rw [sum_restrict w t hw]
    simpa only [hwa] using ha.2
  · rw [R.eval_restrict t w hw]
    simpa only [hwa, Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel.DiskWeights.weightedPoint] using hpa


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.AffineRealization.eval_inj_face, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/Realization.lean:87-97, lib 73afa41051ce.
--   where it stands there: open Set | open scoped BigOperators | open LeanEval.Topology.ClassificationOfSurfaces | open LeanEval.Topology.ClassificationOfSurfaces.Moise | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] | namespace AffineRealization | variable {K : IntrinsicTwoComplex} (R : AffineRealization K E)
lemma eval_inj_face (t : Finset K.Vertex) (ht : t ∈ K.faces)
    (a b : K.Vertex → ℝ) (ha : ∀ v ∉ t, a v = 0) (hb : ∀ v ∉ t, b v = 0)
    (ha1 : ∑ v, a v = 1) (hb1 : ∑ v, b v = 1) (hab : R.eval a = R.eval b) : a = b := by
  have hs : ∑ v : t, a v = ∑ v : t, b v := by
    rw [← sum_restrict a t ha, ← sum_restrict b t hb, ha1, hb1]
  have he : ∑ v : t, a v • R.position v = ∑ v : t, b v • R.position v := by
    rw [← R.eval_restrict t a ha, ← R.eval_restrict t b hb, hab]
  funext v
  by_cases hv : v ∈ t
  · exact (R.independent t ht).eq_of_sum_eq_sum hs he ⟨v, hv⟩ (Finset.mem_univ _)
  · rw [ha v hv, hb v hv]


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.AffineRealization.eval_mem_support, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/Realization.lean:99-101, lib 73afa41051ce.
--   where it stands there: open Set | open scoped BigOperators | open LeanEval.Topology.ClassificationOfSurfaces | open LeanEval.Topology.ClassificationOfSurfaces.Moise | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] | namespace AffineRealization | variable {K : IntrinsicTwoComplex} (R : AffineRealization K E)
lemma eval_mem_support (x : K.realization) : R.eval x.1 ∈ R.support := by
  obtain ⟨t, ht, hxt⟩ := x.2.2
  exact mem_iUnion₂.mpr ⟨t, ht, R.eval_mem_carrier t x.1 hxt x.2.1.1 x.2.1.2⟩


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.AffineRealization.eval_injective, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/Realization.lean:103-118, lib 73afa41051ce.
--   where it stands there: open Set | open scoped BigOperators | open LeanEval.Topology.ClassificationOfSurfaces | open LeanEval.Topology.ClassificationOfSurfaces.Moise | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] | namespace AffineRealization | variable {K : IntrinsicTwoComplex} (R : AffineRealization K E)
lemma eval_injective : Function.Injective (fun x : K.realization => R.eval x.1) := by
  intro x y hxy
  obtain ⟨t, ht, hxt⟩ := x.2.2
  obtain ⟨u, hu, hyu⟩ := y.2.2
  have hi : R.eval x.1 ∈ R.carrier (t ∩ u) := by
    change R.eval x.1 ∈ convexHull ℝ (R.position '' ((t ∩ u : Finset K.Vertex) : Set K.Vertex))
    rw [← R.meet t ht u hu]
    exact ⟨R.eval_mem_carrier t x.1 hxt x.2.1.1 x.2.1.2,
      by simpa only [hxy, carrier] using R.eval_mem_carrier u y.1 hyu y.2.1.1 y.2.1.2⟩
  obtain ⟨w, hw, hw0, hw1, hwe⟩ := R.exists_weights (t ∩ u) hi
  have hwt : ∀ v ∉ t, w v = 0 := fun v hv => hw v (by simp [hv])
  have hwu : ∀ v ∉ u, w v = 0 := fun v hv => hw v (by simp [hv])
  apply Subtype.ext
  calc
    x.1 = w := R.eval_inj_face t ht x.1 w hxt hwt x.2.1.2 hw1 hwe.symm
    _ = y.1 := R.eval_inj_face u hu w y.1 hwu hyu hw1 y.2.1.2 (hwe.trans hxy)


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.AffineRealization.image_eval, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/Realization.lean:120-127, lib 73afa41051ce.
--   where it stands there: open Set | open scoped BigOperators | open LeanEval.Topology.ClassificationOfSurfaces | open LeanEval.Topology.ClassificationOfSurfaces.Moise | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] | namespace AffineRealization | variable {K : IntrinsicTwoComplex} (R : AffineRealization K E)
lemma image_eval : (fun x : K.realization => R.eval x.1) '' univ = R.support := by
  apply Subset.antisymm
  · rintro _ ⟨x, _, rfl⟩
    exact R.eval_mem_support x
  · intro p hp
    obtain ⟨t, ht, hpt⟩ := mem_iUnion₂.mp hp
    obtain ⟨w, hw, hw0, hw1, hwe⟩ := R.exists_weights t hpt
    exact ⟨⟨w, ⟨hw0, hw1⟩, t, ht, hw⟩, mem_univ _, hwe⟩


-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization.AffineRealization.homeomorph, obligation o418, Submission/Obl/hs_polyhedral_disk_relative_pl_parametrization/Realization.lean:129-142, lib 73afa41051ce.
--   where it stands there: open Set | open scoped BigOperators | open LeanEval.Topology.ClassificationOfSurfaces | open LeanEval.Topology.ClassificationOfSurfaces.Moise | namespace Submission.Obl.hs_polyhedral_disk_relative_pl_parametrization | variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] | namespace AffineRealization | variable {K : IntrinsicTwoComplex} (R : AffineRealization K E)
noncomputable def homeomorph : K.realization ≃ₜ R.support := by
  let f : K.realization → R.support := fun x => ⟨R.eval x.1, R.eval_mem_support x⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      exact R.eval_injective (congrArg Subtype.val hxy)
    · intro y
      have hy : y.1 ∈ (fun x : K.realization => R.eval x.1) '' univ := by
        rw [R.image_eval]
        exact y.2
      obtain ⟨x, _, hx⟩ := hy
      exact ⟨x, Subtype.ext hx⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    ((R.eval.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _)

end AffineRealization
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel
end

end
