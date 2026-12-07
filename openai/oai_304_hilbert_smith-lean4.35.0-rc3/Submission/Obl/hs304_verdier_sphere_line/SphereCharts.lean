import Submission.Lib.HS304SheafWitt
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Normed.Module.Connected

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_verdier_sphere_line

open CategoryTheory TopologicalSpace Metric Set
open Submission.Lib.HS304SheafWitt

noncomputable section

abbrev sphereChartDomain (n : ℕ) : TestSpace := TestSpace.euclideanOpen n ⊤

local instance sphereChartDimension (n : ℕ) :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩

local instance sphereChartT2 (n : ℕ) : T2Space (TestSpace.sphere n).top :=
  inferInstanceAs (T2Space (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))

local instance sphereChartNeg (n : ℕ) : Neg (TestSpace.sphere n).top :=
  inferInstanceAs (Neg (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))

local instance sphereChartDomainConnected (n : ℕ) : ConnectedSpace (sphereChartDomain n).top :=
  isConnected_iff_connectedSpace.mp (show IsConnected (Set.univ : Set (EuclideanSpace ℝ (Fin n))) from
    isConnected_univ)

def spherePole (n : ℕ) : (TestSpace.sphere n).top :=
  Classical.choice ((NormedSpace.sphere_nonempty (E := EuclideanSpace ℝ (Fin (n + 1)))).2
    zero_le_one).coe_sort

def sphereAntipode (n : ℕ) (v : (TestSpace.sphere n).top) : (TestSpace.sphere n).top := -v

/-- The inverse stereographic chart has its literal Euclidean-open test domain. -/
def sphereChart (n : ℕ) (v : (TestSpace.sphere n).top) :
    C((sphereChartDomain n).top, (TestSpace.sphere n).top) :=
  ⟨fun x => (stereographic' n v).symm x.val,
    ((stereographic' n v).symm.isOpenEmbedding (by simp)).continuous.comp continuous_subtype_val⟩

theorem sphereChart_openEmbedding (n : ℕ) (v : (TestSpace.sphere n).top) :
    Topology.IsOpenEmbedding (sphereChart n v) :=
  ((stereographic' n v).symm.isOpenEmbedding (by simp)).comp
    (Homeomorph.Set.univ (EuclideanSpace ℝ (Fin n))).isOpenEmbedding

def sphereChartImage (n : ℕ) (v : (TestSpace.sphere n).top) : Opens (TestSpace.sphere n).top :=
  ⟨{v}ᶜ, isClosed_singleton.isOpen_compl⟩

theorem sphereChart_range (n : ℕ) (v : (TestSpace.sphere n).top) :
    Set.range (sphereChart n v) = (sphereChartImage n v : Set (TestSpace.sphere n).top) := by
  have h := (stereographic' n v).symm.image_source_eq_target
  simp only [OpenPartialHomeomorph.symm_source, stereographic'_target, Set.image_univ,
    OpenPartialHomeomorph.symm_target, stereographic'_source] at h
  change Set.range (sphereChart n v) = {v}ᶜ
  rw [← h]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.val, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨⟨y, trivial⟩, rfl⟩

theorem sphereChartImages_cover (n : ℕ) (v : (TestSpace.sphere n).top) :
    sphereChartImage n v ⊔ sphereChartImage n (sphereAntipode n v) = ⊤ := by
  apply top_unique
  intro x hx
  change x ≠ v ∨ x ≠ -v
  by_cases h : x = v
  · exact Or.inr (h ▸ ne_neg_of_mem_unit_sphere ℝ v)
  · exact Or.inl h

/-- Every chart is connected, including the zero-dimensional chart domain. -/
theorem sphereChartImage_connected (n : ℕ) (v : (TestSpace.sphere n).top) :
    IsConnected (sphereChartImage n v : Set (TestSpace.sphere n).top) := by
  rw [← sphereChart_range]
  exact isConnected_range (sphereChart n v).continuous

/-- The overlap of the antipodal stereographic charts is connected in dimension at least two. -/
theorem sphereChartOverlap_connected (n : ℕ) (hn : 1 < n)
    (v : (TestSpace.sphere n).top) :
    IsConnected (↑(sphereChartImage n v ⊓ sphereChartImage n (sphereAntipode n v)) :
      Set (TestSpace.sphere n).top) := by
  let e := stereographic' n v
  have he : Topology.IsOpenEmbedding e.symm := e.symm.isOpenEmbedding (by simp [e])
  have hneg : (-v) ∈ e.source := by
    simp only [e, stereographic'_source, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact (ne_neg_of_mem_unit_sphere ℝ v).symm
  let y₀ := e (-v)
  have hy₀ : e.symm y₀ = -v := e.left_inv hneg
  have himage : e.symm '' ({y₀}ᶜ : Set (EuclideanSpace ℝ (Fin n))) =
      (↑(sphereChartImage n v ⊓ sphereChartImage n (sphereAntipode n v)) :
        Set (TestSpace.sphere n).top) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      constructor
      · have h := e.map_target (by simp [e] : y ∈ e.target)
        change e.symm y ≠ v
        simpa only [e, stereographic'_source, Set.mem_compl_iff, Set.mem_singleton_iff] using h
      · change e.symm y ≠ -v
        intro h
        exact hy (Set.mem_singleton_iff.mpr (he.injective (h.trans hy₀.symm)))
    · rintro ⟨hv, hmv⟩
      have hx : x ∈ e.source := by
        change x ≠ v at hv
        simpa [e] using hv
      refine ⟨e x, ?_, e.left_inv hx⟩
      intro h
      have h' : e x = y₀ := Set.mem_singleton_iff.mp h
      have : x = -v := (e.left_inv hx).symm.trans ((congrArg e.symm h').trans hy₀)
      exact hmv this
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_eq_rank]
    simpa using hn
  rw [← himage]
  exact (isConnected_compl_singleton_of_one_lt_rank hrank y₀).image
    e.symm he.continuous.continuousOn

end

end Submission.Obl.hs304_verdier_sphere_line
