-- Adapted from LOT tree g-oai-304-v45 (this tree), obligation o183
-- `hs304_verdier_sphere_line`, branch x0662, commit 037b84b, file
-- Submission/Obl/hs304_verdier_sphere_line/SphereCharts.lean (session x0662),
-- cut down to one chart and renamed into this obligation's namespace. The
-- connectedness of the sphere is proved here from Mathlib's `isConnected_sphere`.
import Submission.Lib.HS304SheafWitt
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Normed.Module.Connected

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-!
# One inverse stereographic chart of the sphere

The chart domain is the literal Euclidean-open test space on all of `ℝⁿ`, and
the inverse stereographic projection is an open embedding into the sphere.
-/

namespace Submission.Obl.hs304_local_sphere_pairing_symmetry

open CategoryTheory TopologicalSpace Metric Set
open Submission.Lib.HS304SheafWitt

noncomputable section

/-- The chart domain: the Euclidean-open test space on the whole of `ℝⁿ`. -/
abbrev sphereChartDomain (n : ℕ) : TestSpace := TestSpace.euclideanOpen n ⊤

local instance sphereChartDimension (n : ℕ) :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩

theorem sphereChartDomain_connectedSpace (n : ℕ) : ConnectedSpace (sphereChartDomain n).top :=
  isConnected_iff_connectedSpace.mp (show IsConnected (Set.univ : Set (EuclideanSpace ℝ (Fin n))) from
    isConnected_univ)

/-- The sphere of positive dimension is connected. -/
theorem sphere_connectedSpace (n : ℕ) (hn : 0 < n) : ConnectedSpace (TestSpace.sphere n).top := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [← Module.finrank_eq_rank]
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    exact_mod_cast (by omega : 1 < n + 1)
  exact isConnected_iff_connectedSpace.mp
    (isConnected_sphere hrank (0 : EuclideanSpace ℝ (Fin (n + 1))) zero_le_one)

/-- A chosen point of the sphere, used as the pole of the chart. -/
def spherePole (n : ℕ) : (TestSpace.sphere n).top :=
  Classical.choice ((NormedSpace.sphere_nonempty (E := EuclideanSpace ℝ (Fin (n + 1)))).2
    zero_le_one).coe_sort

/-- The inverse stereographic chart has its literal Euclidean-open test domain. -/
def sphereChart (n : ℕ) (v : (TestSpace.sphere n).top) :
    C((sphereChartDomain n).top, (TestSpace.sphere n).top) :=
  ⟨fun x => (stereographic' n v).symm x.val,
    ((stereographic' n v).symm.isOpenEmbedding (by simp)).continuous.comp continuous_subtype_val⟩

theorem sphereChart_openEmbedding (n : ℕ) (v : (TestSpace.sphere n).top) :
    Topology.IsOpenEmbedding (sphereChart n v) :=
  ((stereographic' n v).symm.isOpenEmbedding (by simp)).comp
    (Homeomorph.Set.univ (EuclideanSpace ℝ (Fin n))).isOpenEmbedding

end

end Submission.Obl.hs304_local_sphere_pairing_symmetry
