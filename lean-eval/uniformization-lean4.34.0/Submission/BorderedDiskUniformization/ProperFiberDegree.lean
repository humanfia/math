import Submission.ThirdParty.LeanPool.JacobianDiffgeo.MappingDegree.LocalConstancy
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Fiber degree for proper holomorphic surface maps

The local multiplicity argument in the vendored lean-pool development uses
compactness only to make fibers compact and the map closed.  This file records
the corresponding proper-map form, which is the one needed for maps between
open bordered interiors.
-/

open Filter Set Function
open scoped ContDiff Manifold Topology

namespace RS

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable {F : X → Y}

omit [T2Space X] in
/-- A fiber of a proper nonconstant holomorphic surface map is finite. -/
theorem fiber_finite_of_isProperMap
    (hproper : IsProperMap F) (hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F)
    (hne : ¬ ∃ c, ∀ x, F x = c) (y : Y) : (F ⁻¹' {y}).Finite := by
  exact (hproper.isCompact_preimage isCompact_singleton).finite
    (isDiscrete_fiber hF hne y)

/-- Adapted charts over a fiber of a proper map. -/
theorem exists_fiberStack_of_isProperMap
    (hproper : IsProperMap F) (hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F)
    (hne : ¬ ∃ c, ∀ x, F x = c) (y₀ : Y) : Nonempty (FiberStack F y₀) := by
  have hnc : ∀ x : X, ¬ EventuallyConst F (𝓝 x) := not_eventuallyConst hF hne
  have hfin : (F ⁻¹' {y₀}).Finite := fiber_finite_of_isProperMap hproper hF hne y₀
  obtain ⟨n, pt, hrange⟩ := hfin.fin_embedding
  have hmem_fiber : ∀ i, (pt : Fin n → X) i ∈ F ⁻¹' {y₀} := fun i ↦ by
    rw [← hrange]
    exact Set.mem_range_self i
  obtain ⟨U, hU, hUdisj⟩ := hfin.t2_separation
  have hex : ∀ i : Fin n, ∃ A : AdaptedChartsAt F (pt i) (multiplicity F (pt i)),
      A.e.source ⊆ U (pt i) := fun i ↦
    exists_adaptedChartsAt (hF (pt i)) (hnc (pt i))
      ((hU (pt i)).2.mem_nhds (hU (pt i)).1)
  choose A hA using hex
  have hdisj : Pairwise (Disjoint on fun i ↦ (A i).e.source) := fun i j hij ↦
    (hUdisj (hmem_fiber i) (hmem_fiber j) (pt.injective.ne hij)).mono (hA i) (hA j)
  have hW₀open : IsOpen (⋃ i, (A i).e.source) :=
    isOpen_iUnion fun i ↦ (A i).e.open_source
  have hfiber_sub : F ⁻¹' {y₀} ⊆ ⋃ i, (A i).e.source := by
    intro x hx
    rw [← hrange] at hx
    obtain ⟨i, rfl⟩ := hx
    exact Set.mem_iUnion.mpr ⟨i, (A i).mem_source⟩
  have hW₀mem : (⋃ i, (A i).e.source) ∈ 𝓝ˢ (F ⁻¹' {y₀}) :=
    hW₀open.mem_nhdsSet.mpr hfiber_sub
  obtain ⟨W, hWmem, hWsub⟩ :=
    mem_comap.mp (hproper.isClosedMap.comap_nhds_le hW₀mem)
  obtain ⟨W', hW'sub, hW'open, hyW'⟩ := mem_nhds_iff.mp hWmem
  refine ⟨⟨n, pt, pt.injective, hrange,
    fun i ↦ one_le_multiplicity_of_not_const hF hne (pt i), A, hdisj,
    W' ∩ ⋂ i, ((A i).e'.source ∩
      (A i).e' ⁻¹' Metric.ball 0 ((A i).radius ^ multiplicity F (pt i))),
    ?_, ?_, ?_, ?_, ?_⟩⟩
  · apply hW'open.inter
    apply isOpen_iInter_of_finite
    intro i
    exact (A i).e'.continuousOn.isOpen_inter_preimage
      (A i).e'.open_source Metric.isOpen_ball
  · refine ⟨hyW', Set.mem_iInter.mpr fun i ↦ ⟨?_, ?_⟩⟩
    · rw [show y₀ = F (pt i) from (hmem_fiber i : F (pt i) = y₀).symm]
      exact (A i).mem_source'
    · rw [Set.mem_preimage,
        show y₀ = F (pt i) from (hmem_fiber i : F (pt i) = y₀).symm,
        (A i).map_eq_zero']
      exact Metric.mem_ball_self (pow_pos (A i).radius_pos _)
  · exact fun i y hy ↦ (Set.mem_iInter.mp hy.2 i).1
  · exact fun i y hy ↦ (Set.mem_iInter.mp hy.2 i).2
  · exact fun x hx ↦ hWsub (hW'sub hx.1)

/-- Fiber multiplicity sums of a proper nonconstant holomorphic map are locally constant. -/
theorem isLocallyConstant_fiberMultSum_of_isProperMap
    (hproper : IsProperMap F) (hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F)
    (hne : ¬ ∃ c, ∀ x, F x = c) : IsLocallyConstant (fiberMultSum F) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro y₀
  obtain ⟨S⟩ := exists_fiberStack_of_isProperMap hproper hF hne y₀
  refine ⟨S.V, S.isOpen_V, S.mem_V, fun y hy ↦ ?_⟩
  rw [S.fiberMultSum_eq_sum hF hy, S.fiberMultSum_eq_sum hF S.mem_V]

/-- Fiber multiplicity sums of a proper nonconstant holomorphic map agree on a connected target. -/
theorem fiberMultSum_const_of_isProperMap [ConnectedSpace Y]
    (hproper : IsProperMap F) (hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F)
    (hne : ¬ ∃ c, ∀ x, F x = c) (y y' : Y) :
    fiberMultSum F y = fiberMultSum F y' :=
  (isLocallyConstant_fiberMultSum_of_isProperMap hproper hF hne).apply_eq_of_preconnectedSpace y y'

omit [T2Space X] in
/-- A proper nonconstant holomorphic map onto a connected surface is surjective. -/
theorem surjective_of_isProperMap_of_not_const [ConnectedSpace Y]
    (hproper : IsProperMap F) (hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F)
    (hne : ¬ ∃ c, ∀ x, F x = c) : Function.Surjective F := by
  have hrange : IsClopen (Set.range F) :=
    ⟨hproper.isClosedMap.isClosed_range, (isOpenMap_of_not_const' hF hne).isOpen_range⟩
  exact Set.range_eq_univ.mp (hrange.eq_univ (Set.range_nonempty F))

/-- If one fiber of a proper holomorphic surface map has total multiplicity one,
then the map is bijective. -/
theorem bijective_of_isProperMap_of_fiberMultSum_eq_one [ConnectedSpace Y]
    (hproper : IsProperMap F) (hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F)
    (hne : ¬ ∃ c, ∀ x, F x = c) (y₀ : Y)
    (h1 : fiberMultSum F y₀ = 1) : Function.Bijective F := by
  classical
  refine ⟨?_, surjective_of_isProperMap_of_not_const hproper hF hne⟩
  intro x₁ x₂ hFx
  by_contra hxne
  let y := F x₁
  have hfin := fiber_finite_of_isProperMap hproper hF hne y
  have hx1mem : x₁ ∈ hfin.toFinset := hfin.mem_toFinset.mpr rfl
  have hx2mem : x₂ ∈ hfin.toFinset := hfin.mem_toFinset.mpr hFx.symm
  have hsub : ({x₁, x₂} : Finset X) ⊆ hfin.toFinset := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx1mem
    · exact hx2mem
  have hcard : ({x₁, x₂} : Finset X).card = 2 := Finset.card_pair hxne
  have hconst : (∑ _x ∈ ({x₁, x₂} : Finset X), (1 : ℕ)) = 2 := by
    rw [Finset.sum_const, hcard, smul_eq_mul, mul_one]
  have h2le : (2 : ℕ) ≤ ∑ x ∈ hfin.toFinset, multiplicity F x :=
    calc
      (2 : ℕ) = ∑ _x ∈ ({x₁, x₂} : Finset X), (1 : ℕ) := hconst.symm
      _ ≤ ∑ x ∈ ({x₁, x₂} : Finset X), multiplicity F x :=
        Finset.sum_le_sum (fun z _ ↦ one_le_multiplicity_of_not_const hF hne z)
      _ ≤ ∑ x ∈ hfin.toFinset, multiplicity F x :=
        Finset.sum_le_sum_of_subset hsub
  rw [← fiberMultSum_eq_finset_sum hfin,
    fiberMultSum_const_of_isProperMap hproper hF hne y y₀, h1] at h2le
  omega

end RS
