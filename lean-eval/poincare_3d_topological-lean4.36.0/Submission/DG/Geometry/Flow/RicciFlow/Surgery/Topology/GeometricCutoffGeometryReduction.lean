-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CapPersistence.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/Recenter.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/NeckRecenteringFields.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/GeometricCutoffFrontier.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/PresentedStaticCapReduction.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/GeometricCutoffGeometryReduction.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.CappingCover
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.StaticCap
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.RecenterAux
import Submission.DG.Topology.Manifold.SmoothEmbeddingComposition
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff
import Mathlib.Topology.Connected.Clopen
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.StandardNeckCutCapInstance

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CapPersistence.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u v w z

section Capping

variable {M : Type u} [TopologicalSpace M] {N : Type v} [TopologicalSpace N]
  {T : TubeSystem M}

theorem Capping.cap_mem_component_coreBoundary (K : Capping T N) (b : T.Boundary)
    (y : ThreeBall) (z : Sphere 2) :
    ConnectedComponents.mk (K.cap b y) =
      ConnectedComponents.mk
        (K.coreInclusion (T.coreBoundarySphere b (K.attaching b z))) := by
  have hpc : IsPreconnected (Set.range (K.cap b)) :=
    isPreconnected_range (K.cap b).continuous
  have hmem : K.coreInclusion (T.coreBoundarySphere b (K.attaching b z)) ∈
      Set.range (K.cap b) :=
    ⟨sphereToThreeBall z, K.boundary_eq b z⟩
  exact (ConnectedComponents.coe_eq_coe'.mpr
    (hpc.subset_connectedComponent ⟨y, rfl⟩ hmem)).symm

end Capping

namespace CutCapTopology

variable {M : Type u} [TopologicalSpace M] {Q : Type v} [TopologicalSpace Q]
  {D : Type w} [TopologicalSpace D] {N : Type z} [TopologicalSpace N]

def capRetained (E : CutCapTopology M Q D N) (b : E.tubes.Boundary) : Prop :=
  ∀ y : ThreeBall, E.presentation (E.capping.cap b y) ∈ Set.range (Sum.inl : Q → Q ⊕ D)

def capDiscarded (E : CutCapTopology M Q D N) (b : E.tubes.Boundary) : Prop :=
  ∀ y : ThreeBall, E.presentation (E.capping.cap b y) ∈ Set.range (Sum.inr : D → Q ⊕ D)

theorem cap_retained_or_discarded (E : CutCapTopology M Q D N) (b : E.tubes.Boundary) :
    E.capRetained b ∨ E.capDiscarded b := by
  have hpc : IsPreconnected
      (Set.range fun y : ThreeBall => E.presentation (E.capping.cap b y)) :=
    isPreconnected_range (E.presentation.continuous.comp (E.capping.cap b).continuous)
  have hbase : E.presentation (E.capping.cap b threeBallNorth) ∈
      Set.range fun y : ThreeBall => E.presentation (E.capping.cap b y) :=
    ⟨threeBallNorth, rfl⟩
  have hsame : ∀ y : ThreeBall,
      E.presentation (E.capping.cap b y) ∈
        connectedComponent (E.presentation (E.capping.cap b threeBallNorth)) :=
    fun y => hpc.subset_connectedComponent hbase ⟨y, rfl⟩
  have hsum : ∀ x : Q ⊕ D, x ∈ Set.range (Sum.inl : Q → Q ⊕ D) ∨
      x ∈ Set.range (Sum.inr : D → Q ⊕ D) := by
    intro x
    cases x with
    | inl q => exact Or.inl ⟨q, rfl⟩
    | inr d => exact Or.inr ⟨d, rfl⟩
  by_cases h : E.presentation (E.capping.cap b threeBallNorth) ∈
      Set.range (Sum.inl : Q → Q ⊕ D)
  · left
    intro y
    exact isClopen_range_inl.connectedComponent_subset h (hsame y)
  · right
    rcases hsum (E.presentation (E.capping.cap b threeBallNorth)) with h' | h'
    · exact absurd h' h
    · intro y
      exact isClopen_range_inr.connectedComponent_subset h' (hsame y)

theorem capDiscarded_iff_not_capRetained (E : CutCapTopology M Q D N) (b : E.tubes.Boundary) :
    E.capDiscarded b ↔ ¬ E.capRetained b := by
  constructor
  · intro hd hr
    obtain ⟨d, hd'⟩ := hd (sphereToThreeBall sphereNorth)
    obtain ⟨q, hq⟩ := hr (sphereToThreeBall sphereNorth)
    exact Sum.inr_ne_inl (hd'.trans hq.symm)
  · intro hr
    rcases E.cap_retained_or_discarded b with h | h
    · exact absurd h hr
    · exact h

theorem capRetained_coreBoundarySphere_mem_retainedCore (E : CutCapTopology M Q D N)
    (b : E.tubes.Boundary) (h : E.capRetained b) (z : Sphere 2) :
    E.tubes.coreBoundarySphere b z ∈ E.retainedCore := by
  have hb := E.capping.boundary_eq b ((E.capping.attaching b).symm z)
  have hz : E.capping.attaching b ((E.capping.attaching b).symm z) = z :=
    (E.capping.attaching b).apply_symm_apply z
  rw [hz] at hb
  obtain ⟨q, hq⟩ := h (sphereToThreeBall ((E.capping.attaching b).symm z))
  exact ⟨q, by rw [← hb]; exact hq.symm⟩

theorem capDiscarded_coreBoundarySphere_not_mem_retainedCore (E : CutCapTopology M Q D N)
    (b : E.tubes.Boundary) (h : E.capDiscarded b) (z : Sphere 2) :
    E.tubes.coreBoundarySphere b z ∉ E.retainedCore := by
  rintro ⟨q, hq⟩
  have hb := E.capping.boundary_eq b ((E.capping.attaching b).symm z)
  have hz : E.capping.attaching b ((E.capping.attaching b).symm z) = z :=
    (E.capping.attaching b).apply_symm_apply z
  rw [hz] at hb
  obtain ⟨d, hd⟩ := h (sphereToThreeBall ((E.capping.attaching b).symm z))
  rw [hb, hq] at hd
  exact Sum.inr_ne_inl hd

theorem capRetained_of_coreBoundarySphere_mem_retainedCore (E : CutCapTopology M Q D N)
    (b : E.tubes.Boundary) (z₀ : Sphere 2)
    (h : E.tubes.coreBoundarySphere b z₀ ∈ E.retainedCore) :
    E.capRetained b := by
  obtain ⟨q, hq⟩ := h
  intro y
  have hcomp := Capping.cap_mem_component_coreBoundary E.capping b y
    ((E.capping.attaching b).symm z₀)
  have hz : E.capping.attaching b ((E.capping.attaching b).symm z₀) = z₀ :=
    (E.capping.attaching b).apply_symm_apply z₀
  rw [hz] at hcomp
  have hmap := congrArg E.presentation.continuous.connectedComponentsMap hcomp
  simp only [Continuous.connectedComponentsMap_mk] at hmap
  rw [hq] at hmap
  refine isClopen_range_inl.connectedComponent_subset (Set.mem_range_self q) ?_
  exact ConnectedComponents.coe_eq_coe'.mp hmap

theorem capRetained_iff_coreBoundarySphere_mem_retainedCore (E : CutCapTopology M Q D N)
    (b : E.tubes.Boundary) :
    E.capRetained b ↔ ∀ z : Sphere 2, E.tubes.coreBoundarySphere b z ∈ E.retainedCore := by
  constructor
  · intro h z
    exact E.capRetained_coreBoundarySphere_mem_retainedCore b h z
  · intro h
    exact E.capRetained_of_coreBoundarySphere_mem_retainedCore b sphereNorth (h sphereNorth)

end CutCapTopology

private theorem norm_eq_one_of_mem_sphere (y : Sphere 2) : ‖(y : ThreeSpace)‖ = 1 := by
  have h : dist (y : ThreeSpace) 0 = 1 := Metric.mem_sphere.mp y.2
  rwa [dist_eq_norm, sub_zero] at h

private theorem norm_le_one_of_mem_closedBall (v : ThreeBall) : ‖(v : ThreeSpace)‖ ≤ 1 := by
  have h : dist (v : ThreeSpace) 0 ≤ 1 := Metric.mem_closedBall.mp v.2
  rwa [dist_eq_norm, sub_zero] at h

private theorem mem_threeBall_of_norm_le {v : ThreeSpace} (h : ‖v‖ ≤ 1) : v ∈ ThreeBall := by
  rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
  exact h

private theorem radius_abs_le_two (z : TubeDomain) : |(z.2 : ℝ)| ≤ 2 :=
  abs_le.mpr ⟨z.2.2.1, z.2.2.2⟩

def cylinderTubeSystem : TubeSystem TubeDomain where
  Index := PUnit
  finiteIndex := inferInstance
  tube := fun _ => ContinuousMap.id TubeDomain
  embedding := fun _ => by
    simpa using (Topology.IsEmbedding.id : Topology.IsEmbedding (id : TubeDomain → TubeDomain))
  disjoint := fun a b hab => (hab (Subsingleton.elim a b)).elim

private theorem mem_cylinderTubeSystem_core_iff (z : TubeDomain) :
    z ∈ cylinderTubeSystem.core ↔ (z.2 : ℝ) ≤ -1 ∨ 1 ≤ (z.2 : ℝ) := by
  have hiff : z ∈ cylinderTubeSystem.core ↔ ¬(-1 < (z.2 : ℝ) ∧ (z.2 : ℝ) < 1) := by
    simp [TubeSystem.core, TubeSystem.removedBand, cylinderTubeSystem]
  rw [hiff]
  constructor
  · intro h
    by_cases h1 : (z.2 : ℝ) ≤ -1
    · exact Or.inl h1
    · exact Or.inr (by by_contra h2; exact h ⟨by linarith, by linarith⟩)
  · rintro (h | h)
    · exact fun ⟨h1, _⟩ => absurd h1 (by linarith)
    · exact fun ⟨_, h2⟩ => absurd h2 (by linarith)

private theorem continuous_core_radius :
    Continuous fun z : cylinderTubeSystem.core => ((z.1 : TubeDomain).2 : ℝ) :=
  continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)

private theorem isClosed_core_upper : IsClosed {z : cylinderTubeSystem.core | (1 : ℝ) ≤ (z.1.2 : ℝ)} :=
  isClosed_Ici.preimage (f := fun z : cylinderTubeSystem.core => (z.1.2 : ℝ)) continuous_core_radius

private theorem isClosed_core_lower : IsClosed {z : cylinderTubeSystem.core | (z.1.2 : ℝ) ≤ -1} :=
  isClosed_Iic.preimage (f := fun z : cylinderTubeSystem.core => (z.1.2 : ℝ)) continuous_core_radius

private theorem eq_compl_of_core {z : cylinderTubeSystem.core} :
    ((z.1.2 : ℝ) ≤ -1) ↔ ¬ (1 ≤ (z.1.2 : ℝ)) := by
  constructor
  · intro h hge
    linarith
  · intro hlt
    rcases (mem_cylinderTubeSystem_core_iff z.1).mp z.2 with h1 | h2
    · exact h1
    · exact absurd h2 hlt

private theorem eq_not_lower_of_core {z : cylinderTubeSystem.core} :
    (1 ≤ (z.1.2 : ℝ)) ↔ ¬ ((z.1.2 : ℝ) ≤ -1) := by
  constructor
  · intro h hle
    linarith
  · intro h
    by_contra hlt
    exact h ((eq_compl_of_core (z := z)).mpr hlt)

private theorem isOpen_core_lower : IsOpen {z : cylinderTubeSystem.core | (z.1.2 : ℝ) ≤ -1} := by
  have hset : {z : cylinderTubeSystem.core | (z.1.2 : ℝ) ≤ -1} =
      {z : cylinderTubeSystem.core | (1 : ℝ) ≤ (z.1.2 : ℝ)}ᶜ := by
    ext w
    exact eq_compl_of_core
  rw [hset]
  exact isClosed_core_upper.isOpen_compl

private theorem isOpen_core_upper : IsOpen {z : cylinderTubeSystem.core | 1 ≤ (z.1.2 : ℝ)} := by
  have hset : {z : cylinderTubeSystem.core | (1 : ℝ) ≤ (z.1.2 : ℝ)} =
      {z : cylinderTubeSystem.core | (z.1.2 : ℝ) ≤ -1}ᶜ := by
    ext w
    exact eq_not_lower_of_core
  rw [hset]
  exact isClosed_core_lower.isOpen_compl

private def lowerPoint (z : TubeDomain) : ThreeBall :=
  ⟨(-(z.2 : ℝ) / 2) • (z.1 : ThreeSpace),
    mem_threeBall_of_norm_le (by
      rw [norm_smul, norm_eq_one_of_mem_sphere z.1, mul_one, Real.norm_eq_abs]
      have := radius_abs_le_two z
      rw [abs_div, abs_neg, abs_two]
      linarith)⟩

private def upperPoint (z : TubeDomain) : ThreeBall :=
  ⟨((z.2 : ℝ) / 2) • (z.1 : ThreeSpace),
    mem_threeBall_of_norm_le (by
      rw [norm_smul, norm_eq_one_of_mem_sphere z.1, mul_one, Real.norm_eq_abs]
      have := radius_abs_le_two z
      rw [abs_div, abs_two]
      linarith)⟩

private def coreInclusionMap (z : cylinderTubeSystem.core) : ThreeBall ⊕ ThreeBall :=
  if (z.1.2 : ℝ) ≤ -1 then Sum.inl (lowerPoint z.1) else Sum.inr (upperPoint z.1)

private theorem coreInclusionMap_lower {z : cylinderTubeSystem.core}
    (h : (z.1.2 : ℝ) ≤ -1) : coreInclusionMap z = Sum.inl (lowerPoint z.1) :=
  dite_eq_left h

private theorem coreInclusionMap_upper {z : cylinderTubeSystem.core}
    (h : ¬ (z.1.2 : ℝ) ≤ -1) : coreInclusionMap z = Sum.inr (upperPoint z.1) :=
  dite_eq_right h

private theorem continuous_lowerPoint :
    Continuous fun z : cylinderTubeSystem.core => lowerPoint z.1 :=
  Continuous.subtype_mk (f := fun z : cylinderTubeSystem.core => (-(z.1.2 : ℝ) / 2) • (z.1.1 : ThreeSpace))
    (by fun_prop) _

private theorem continuous_upperPoint :
    Continuous fun z : cylinderTubeSystem.core => upperPoint z.1 :=
  Continuous.subtype_mk (f := fun z : cylinderTubeSystem.core => ((z.1.2 : ℝ) / 2) • (z.1.1 : ThreeSpace))
    (by fun_prop) _

private theorem continuous_coreInclusionMap : Continuous coreInclusionMap := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases h : (z.1.2 : ℝ) ≤ -1
  · refine (continuous_inl.comp continuous_lowerPoint).continuousAt.congr ?_
    filter_upwards [isOpen_core_lower.mem_nhds h] with w hw
    exact (coreInclusionMap_lower hw).symm
  · have hmem : z ∈ {w : cylinderTubeSystem.core | 1 ≤ (w.1.2 : ℝ)} :=
      (eq_not_lower_of_core (z := z)).mpr h
    refine (continuous_inr.comp continuous_upperPoint).continuousAt.congr ?_
    filter_upwards [isOpen_core_upper.mem_nhds hmem] with w hw
    exact (coreInclusionMap_upper ((eq_not_lower_of_core (z := w)).mp hw)).symm


private theorem isCompact_core : IsCompact cylinderTubeSystem.core := by
  have hclosed : IsClosed cylinderTubeSystem.core := by
    have hset : cylinderTubeSystem.core =
        {z : TubeDomain | (z.2 : ℝ) ≤ -1} ∪ {z : TubeDomain | 1 ≤ (z.2 : ℝ)} := by
      ext z
      exact mem_cylinderTubeSystem_core_iff z
    rw [hset]
    exact (isClosed_Iic.preimage (f := fun z : TubeDomain => (z.2 : ℝ))
        (continuous_subtype_val.comp continuous_snd)).union
      (isClosed_Ici.preimage (f := fun z : TubeDomain => (z.2 : ℝ))
        (continuous_subtype_val.comp continuous_snd))
  exact hclosed.isCompact

private theorem coreInclusionMap_injective_lower (a b : cylinderTubeSystem.core)
    (ha : (a.1.2 : ℝ) ≤ -1) (hb : (b.1.2 : ℝ) ≤ -1)
    (hab : coreInclusionMap a = coreInclusionMap b) : a = b := by
  have hv : (-(a.1.2 : ℝ) / 2) • (a.1.1 : ThreeSpace) =
      (-(b.1.2 : ℝ) / 2) • (b.1.1 : ThreeSpace) := by
    have hab' := hab
    rw [coreInclusionMap_lower ha, coreInclusionMap_lower hb] at hab'
    exact congrArg Subtype.val (Sum.inl_injective hab')
  have hnorm : ‖(-(a.1.2 : ℝ) / 2) • (a.1.1 : ThreeSpace)‖ =
      ‖(-(b.1.2 : ℝ) / 2) • (b.1.1 : ThreeSpace)‖ := congrArg norm hv
  rw [norm_smul, norm_smul, norm_eq_one_of_mem_sphere a.1.1,
    norm_eq_one_of_mem_sphere b.1.1, mul_one, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < -(a.1.2 : ℝ) / 2),
    abs_of_pos (by linarith : (0 : ℝ) < -(b.1.2 : ℝ) / 2)] at hnorm
  have ht : (a.1.2 : ℝ) = (b.1.2 : ℝ) := by linarith
  have hc : (-(a.1.2 : ℝ) / 2) ≠ 0 := by linarith
  have hy : (a.1.1 : ThreeSpace) = (b.1.1 : ThreeSpace) := by
    have hinj : Function.Injective (fun v : ThreeSpace => (-(a.1.2 : ℝ) / 2) • v) := by
      intro u v huv
      have h := congrArg (fun w : ThreeSpace => (-(a.1.2 : ℝ) / 2)⁻¹ • w) huv
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul, smul_smul, inv_mul_cancel₀ hc, one_smul] at h
      exact h
    exact hinj (by simpa [← hnorm] using hv)
  exact Subtype.ext (Prod.ext (Subtype.ext hy) (Subtype.ext ht))

private theorem coreInclusionMap_injective_upper (a b : cylinderTubeSystem.core)
    (ha : 1 ≤ (a.1.2 : ℝ)) (hb : 1 ≤ (b.1.2 : ℝ))
    (hab : coreInclusionMap a = coreInclusionMap b) : a = b := by
  have hna : ¬ (a.1.2 : ℝ) ≤ -1 := by linarith
  have hnb : ¬ (b.1.2 : ℝ) ≤ -1 := by linarith
  have hv : ((a.1.2 : ℝ) / 2) • (a.1.1 : ThreeSpace) =
      ((b.1.2 : ℝ) / 2) • (b.1.1 : ThreeSpace) := by
    have hab' := hab
    rw [coreInclusionMap_upper hna, coreInclusionMap_upper hnb] at hab'
    exact congrArg Subtype.val (Sum.inr_injective hab')
  have hnorm : ‖((a.1.2 : ℝ) / 2) • (a.1.1 : ThreeSpace)‖ =
      ‖((b.1.2 : ℝ) / 2) • (b.1.1 : ThreeSpace)‖ := congrArg norm hv
  rw [norm_smul, norm_smul, norm_eq_one_of_mem_sphere a.1.1,
    norm_eq_one_of_mem_sphere b.1.1, mul_one, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < (a.1.2 : ℝ) / 2),
    abs_of_pos (by linarith : (0 : ℝ) < (b.1.2 : ℝ) / 2)] at hnorm
  have ht : (a.1.2 : ℝ) = (b.1.2 : ℝ) := by linarith
  have hc : ((a.1.2 : ℝ) / 2) ≠ 0 := by linarith
  have hy : (a.1.1 : ThreeSpace) = (b.1.1 : ThreeSpace) := by
    have hinj : Function.Injective (fun v : ThreeSpace => ((a.1.2 : ℝ) / 2) • v) := by
      intro u v huv
      have h := congrArg (fun w : ThreeSpace => ((a.1.2 : ℝ) / 2)⁻¹ • w) huv
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul, smul_smul, inv_mul_cancel₀ hc, one_smul] at h
      exact h
    exact hinj (by simpa [← hnorm] using hv)
  exact Subtype.ext (Prod.ext (Subtype.ext hy) (Subtype.ext ht))

private theorem injective_coreInclusionMap : Injective coreInclusionMap := by
  intro z w hzw
  rcases (mem_cylinderTubeSystem_core_iff z.1).mp z.2 with hz | hz
  · rcases (mem_cylinderTubeSystem_core_iff w.1).mp w.2 with hw | hw
    · exact coreInclusionMap_injective_lower z w hz hw hzw
    · have h := hzw
      rw [coreInclusionMap_lower hz, coreInclusionMap_upper (by linarith)] at h
      exact absurd h Sum.inl_ne_inr
  · rcases (mem_cylinderTubeSystem_core_iff w.1).mp w.2 with hw | hw
    · have h := hzw
      rw [coreInclusionMap_upper (by linarith), coreInclusionMap_lower hw] at h
      exact absurd h Sum.inr_ne_inl
    · exact coreInclusionMap_injective_upper z w hz hw hzw

private theorem isEmbedding_coreInclusionMap : Topology.IsEmbedding coreInclusionMap := by
  have : CompactSpace ↥(cylinderTubeSystem.core) := isCompact_iff_compactSpace.mp isCompact_core
  exact (continuous_coreInclusionMap.isClosedEmbedding injective_coreInclusionMap).isEmbedding

private def halfPoint (y : ThreeBall) : ThreeBall :=
  ⟨(1/2 : ℝ) • (y : ThreeSpace),
    mem_threeBall_of_norm_le (by
      rw [norm_smul]
      norm_num
      linarith [norm_le_one_of_mem_closedBall y])⟩

private theorem continuous_halfPoint : Continuous halfPoint :=
  Continuous.subtype_mk (f := fun y : ThreeBall => (1/2 : ℝ) • (y : ThreeSpace)) (by fun_prop) _

private theorem injective_halfPoint : Injective halfPoint := by
  have hinj : Function.Injective (fun w : ThreeSpace => (1/2 : ℝ) • w) := by
    intro p q hpq
    have h := congrArg (fun w : ThreeSpace => (2 : ℝ) • w) hpq
    rw [smul_smul, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num] at h
    simpa using h
  intro u v huv
  exact Subtype.ext (hinj (congrArg Subtype.val huv))

private theorem isEmbedding_halfPoint : Topology.IsEmbedding halfPoint :=
  (continuous_halfPoint.isClosedEmbedding injective_halfPoint).isEmbedding

private def capMap (side : Bool) : C(ThreeBall, ThreeBall ⊕ ThreeBall) :=
  match side with
  | false => ⟨fun y => Sum.inl (halfPoint y), continuous_inl.comp continuous_halfPoint⟩
  | true => ⟨fun y => Sum.inr (halfPoint y), continuous_inr.comp continuous_halfPoint⟩

private theorem capMap_false_apply (y : ThreeBall) :
    capMap false y = Sum.inl (halfPoint y) := rfl

private theorem capMap_true_apply (y : ThreeBall) :
    capMap true y = Sum.inr (halfPoint y) := rfl

private theorem isEmbedding_capMap (side : Bool) : Topology.IsEmbedding (capMap side) := by
  cases side
  · change Topology.IsEmbedding (fun y : ThreeBall => Sum.inl (halfPoint y))
    exact (Topology.IsEmbedding.inl (X := ThreeBall) (Y := ThreeBall)).comp isEmbedding_halfPoint
  · change Topology.IsEmbedding (fun y : ThreeBall => Sum.inr (halfPoint y))
    exact (Topology.IsEmbedding.inr (X := ThreeBall) (Y := ThreeBall)).comp isEmbedding_halfPoint

private theorem halfPoint_inl_mem_range (v : ThreeBall) (hv : ‖(v : ThreeSpace)‖ ≤ 1 / 2) :
    Sum.inl v ∈ Set.range (capMap false) := by
  refine ⟨⟨(2 : ℝ) • (v : ThreeSpace), mem_threeBall_of_norm_le (by
    rw [norm_smul]
    norm_num
    linarith)⟩, ?_⟩
  simp only [capMap_false_apply, Sum.inl.injEq]
  exact Subtype.ext (by
    rw [halfPoint, Subtype.coe_mk, smul_smul]
    norm_num)

private theorem halfPoint_inr_mem_range (v : ThreeBall) (hv : ‖(v : ThreeSpace)‖ ≤ 1 / 2) :
    Sum.inr v ∈ Set.range (capMap true) := by
  refine ⟨⟨(2 : ℝ) • (v : ThreeSpace), mem_threeBall_of_norm_le (by
    rw [norm_smul]
    norm_num
    linarith)⟩, ?_⟩
  simp only [capMap_true_apply, Sum.inr.injEq]
  exact Subtype.ext (by
    rw [halfPoint, Subtype.coe_mk, smul_smul]
    norm_num)

private theorem half_le_norm_of_mem_range_coreInclusionMap {v : ThreeBall}
    (hv : Sum.inl v ∈ Set.range coreInclusionMap) : 1 / 2 ≤ ‖(v : ThreeSpace)‖ := by
  obtain ⟨z, hz⟩ := hv
  by_cases h : (z.1.2 : ℝ) ≤ -1
  · rw [coreInclusionMap_lower h] at hz
    have hval : lowerPoint z.1 = v := Sum.inl_injective hz
    have hnorm : ‖(v : ThreeSpace)‖ = -(z.1.2 : ℝ) / 2 := by
      rw [← hval, lowerPoint, norm_smul, norm_eq_one_of_mem_sphere z.1.1, mul_one,
        Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < -(z.1.2 : ℝ) / 2)]
    rw [hnorm]
    linarith
  · rw [coreInclusionMap_upper h] at hz
    exact absurd hz Sum.inr_ne_inl

private def normalizedSpherePoint (v : ThreeSpace) (h : ‖v‖ ≠ 0) : Sphere 2 :=
  ⟨‖v‖⁻¹ • v, by
    rw [Metric.mem_sphere, dist_eq_norm, sub_zero, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v))]
    exact inv_mul_cancel₀ h⟩

private theorem normalizedSpherePoint_coe (v : ThreeSpace) (h : ‖v‖ ≠ 0) :
    ((normalizedSpherePoint v h : Sphere 2) : ThreeSpace) = ‖v‖⁻¹ • v := rfl

private theorem mem_range_coreInclusionMap_of_half_le_norm (v : ThreeSpace)
    (hv : 1 / 2 ≤ ‖v‖) (hv1 : ‖v‖ ≤ 1) :
    Sum.inl (⟨v, mem_threeBall_of_norm_le hv1⟩ : ThreeBall) ∈
      Set.range coreInclusionMap := by
  have hpos : ‖v‖ ≠ 0 := by linarith
  have htmem : (-2 * ‖v‖) ∈ Set.Icc (-2 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have hcore : (normalizedSpherePoint v hpos, ⟨-2 * ‖v‖, htmem⟩) ∈ cylinderTubeSystem.core := by
    rw [mem_cylinderTubeSystem_core_iff]
    exact Or.inl (by linarith)
  refine ⟨⟨(normalizedSpherePoint v hpos, ⟨-2 * ‖v‖, htmem⟩), hcore⟩, ?_⟩
  rw [coreInclusionMap_lower (z := ⟨(normalizedSpherePoint v hpos, ⟨-2 * ‖v‖, htmem⟩), hcore⟩)
    (by simp only; linarith)]
  congr 1
  exact Subtype.ext (by
    rw [lowerPoint, Subtype.coe_mk, normalizedSpherePoint_coe]
    rw [show -(-2 * ‖v‖) / 2 = ‖v‖ by ring]
    rw [smul_smul, mul_inv_cancel₀ hpos, one_smul])

private theorem cylinderTubeSystem_boundarySphere (b : cylinderTubeSystem.Boundary) (y : Sphere 2) :
    cylinderTubeSystem.boundarySphere b y = (y, TubeSystem.boundaryLevel b.2) := by
  simp only [TubeSystem.boundarySphere, cylinderTubeSystem, ContinuousMap.coe_comp,
    ContinuousMap.coe_mk, Function.comp_apply]
  rw [ContinuousMap.id_apply]

private theorem cylinderTubeSystem_coreBoundarySphere_coe (b : cylinderTubeSystem.Boundary)
    (y : Sphere 2) :
    ((cylinderTubeSystem.coreBoundarySphere b y : cylinderTubeSystem.core) : TubeDomain) =
      (y, TubeSystem.boundaryLevel b.2) := by
  simp only [TubeSystem.coreBoundarySphere, Subtype.coe_mk, ContinuousMap.coe_mk]
  exact cylinderTubeSystem_boundarySphere b y

private theorem coreBoundarySphere_false_coe (y : Sphere 2) :
    ((cylinderTubeSystem.coreBoundarySphere (PUnit.unit, false) y : cylinderTubeSystem.core) :
      TubeDomain) = (y, ⟨-1, by norm_num⟩) := by
  rw [cylinderTubeSystem_coreBoundarySphere_coe]
  exact Prod.ext rfl (Subtype.ext rfl)

private theorem coreBoundarySphere_true_coe (y : Sphere 2) :
    ((cylinderTubeSystem.coreBoundarySphere (PUnit.unit, true) y : cylinderTubeSystem.core) :
      TubeDomain) = (y, ⟨1, by norm_num⟩) := by
  rw [cylinderTubeSystem_coreBoundarySphere_coe]
  exact Prod.ext rfl (Subtype.ext rfl)

private theorem coreInclusionMap_boundary_false (y : Sphere 2) :
    coreInclusionMap (cylinderTubeSystem.coreBoundarySphere (PUnit.unit, false) y) =
      Sum.inl (halfPoint (sphereToThreeBall y)) := by
  have hle : (((cylinderTubeSystem.coreBoundarySphere (PUnit.unit, false) y :
      cylinderTubeSystem.core)).1.2 : ℝ) ≤ -1 := by
    rw [coreBoundarySphere_false_coe y]
  rw [coreInclusionMap_lower hle]
  refine congrArg Sum.inl ?_
  refine Subtype.ext ?_
  simp only [lowerPoint, halfPoint, Subtype.coe_mk, coreBoundarySphere_false_coe y,
    sphereToThreeBall, ContinuousMap.coe_mk]
  norm_num

private theorem coreInclusionMap_boundary_true (y : Sphere 2) :
    coreInclusionMap (cylinderTubeSystem.coreBoundarySphere (PUnit.unit, true) y) =
      Sum.inr (halfPoint (sphereToThreeBall y)) := by
  have hnot : ¬ (((cylinderTubeSystem.coreBoundarySphere (PUnit.unit, true) y :
      cylinderTubeSystem.core)).1.2 : ℝ) ≤ -1 := by
    rw [coreBoundarySphere_true_coe y]
    norm_num
  rw [coreInclusionMap_upper hnot]
  rfl

private theorem mem_range_coreInclusionMap_inr_of_half_le_norm (v : ThreeSpace)
    (hv : 1 / 2 ≤ ‖v‖) (hv1 : ‖v‖ ≤ 1) :
    Sum.inr (⟨v, mem_threeBall_of_norm_le hv1⟩ : ThreeBall) ∈
      Set.range coreInclusionMap := by
  have hpos : ‖v‖ ≠ 0 := by linarith
  have htmem : (2 * ‖v‖) ∈ Set.Icc (-2 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have hcore : (normalizedSpherePoint v hpos, ⟨2 * ‖v‖, htmem⟩) ∈ cylinderTubeSystem.core := by
    rw [mem_cylinderTubeSystem_core_iff]
    exact Or.inr (by linarith)
  refine ⟨⟨(normalizedSpherePoint v hpos, ⟨2 * ‖v‖, htmem⟩), hcore⟩, ?_⟩
  rw [coreInclusionMap_upper (z := ⟨(normalizedSpherePoint v hpos, ⟨2 * ‖v‖, htmem⟩), hcore⟩)
    (by simp only; linarith)]
  congr 1
  refine Subtype.ext ?_
  rw [upperPoint, Subtype.coe_mk, normalizedSpherePoint_coe,
    show (2 * ‖v‖) / 2 = ‖v‖ by ring]
  rw [smul_smul, mul_inv_cancel₀ hpos, one_smul]

def twoBallCapping : Capping cylinderTubeSystem (ThreeBall ⊕ ThreeBall) where
  coreInclusion := ⟨coreInclusionMap, continuous_coreInclusionMap⟩
  coreEmbedding := isEmbedding_coreInclusionMap
  cap := fun b => capMap b.2
  capEmbedding := fun b => isEmbedding_capMap b.2
  attaching := fun _ => Homeomorph.refl (Sphere 2)
  boundary_eq := by
    rintro ⟨⟨⟩, side⟩ y
    cases side
    · change capMap false (sphereToThreeBall y) =
        coreInclusionMap (cylinderTubeSystem.coreBoundarySphere (PUnit.unit, false) y)
      rw [capMap_false_apply, coreInclusionMap_boundary_false]
    · change capMap true (sphereToThreeBall y) =
        coreInclusionMap (cylinderTubeSystem.coreBoundarySphere (PUnit.unit, true) y)
      rw [capMap_true_apply, coreInclusionMap_boundary_true]
  exhaustive := by
    ext x
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    rcases x with v | v
    · by_cases hv : ‖(v : ThreeSpace)‖ ≤ 1 / 2
      · exact Or.inr (Set.mem_iUnion.mpr ⟨(PUnit.unit, false),
          halfPoint_inl_mem_range v hv⟩)
      · have hle1 : ‖(v : ThreeSpace)‖ ≤ 1 := norm_le_one_of_mem_closedBall v
        have hv' : 1 / 2 ≤ ‖(v : ThreeSpace)‖ := by linarith
        refine Or.inl ?_
        have hmem := mem_range_coreInclusionMap_of_half_le_norm (v : ThreeSpace) hv' hle1
        have hval : (⟨(v : ThreeSpace), mem_threeBall_of_norm_le hle1⟩ : ThreeBall) = v :=
          Subtype.ext rfl
        rwa [hval] at hmem
    · by_cases hv : ‖(v : ThreeSpace)‖ ≤ 1 / 2
      · exact Or.inr (Set.mem_iUnion.mpr ⟨(PUnit.unit, true),
          halfPoint_inr_mem_range v hv⟩)
      · have hle1 : ‖(v : ThreeSpace)‖ ≤ 1 := norm_le_one_of_mem_closedBall v
        have hv' : 1 / 2 ≤ ‖(v : ThreeSpace)‖ := by linarith
        refine Or.inl ?_
        have hmem := mem_range_coreInclusionMap_inr_of_half_le_norm (v : ThreeSpace) hv' hle1
        have hval : (⟨(v : ThreeSpace), mem_threeBall_of_norm_le hle1⟩ : ThreeBall) = v :=
          Subtype.ext rfl
        rwa [hval] at hmem
  core_cap_intersection := by
    rintro ⟨⟨⟩, side⟩
    cases side
    · ext x
      constructor
      · rintro ⟨hcore, hcap⟩
        obtain ⟨y, hy⟩ := hcap
        have hxe : x = Sum.inl (halfPoint y) := by rw [← hy, capMap_false_apply]
        subst hxe
        have hhalf : 1 / 2 ≤ ‖(halfPoint y : ThreeSpace)‖ :=
          half_le_norm_of_mem_range_coreInclusionMap hcore
        have hle : ‖(halfPoint y : ThreeSpace)‖ ≤ 1 / 2 := by
          rw [halfPoint, norm_smul]
          norm_num
          linarith [norm_le_one_of_mem_closedBall y]
        have hnorm : ‖(halfPoint y : ThreeSpace)‖ = 1 / 2 := le_antisymm hle hhalf
        have hy1 : ‖(y : ThreeSpace)‖ = 1 := by
          rw [halfPoint, norm_smul] at hnorm
          norm_num at hnorm
          linarith [norm_le_one_of_mem_closedBall y]
        refine ⟨⟨y, Metric.mem_sphere.mpr ?_⟩, ?_⟩
        · rw [dist_eq_norm, sub_zero]
          exact hy1
        · simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
          rw [coreInclusionMap_boundary_false]
          rfl
      · rintro ⟨y, rfl⟩
        constructor
        · exact ⟨_, rfl⟩
        · simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
          rw [coreInclusionMap_boundary_false]
          refine halfPoint_inl_mem_range _ ?_
          rw [halfPoint, norm_smul]
          norm_num
          linarith [norm_le_one_of_mem_closedBall (sphereToThreeBall y)]
    · ext x
      constructor
      · rintro ⟨hcore, hcap⟩
        obtain ⟨y, hy⟩ := hcap
        have hxe : x = Sum.inr (halfPoint y) := by rw [← hy, capMap_true_apply]
        subst hxe
        obtain ⟨z, hz⟩ := hcore
        change coreInclusionMap z = Sum.inr (halfPoint y) at hz
        by_cases h : (z.1.2 : ℝ) ≤ -1
        · rw [coreInclusionMap_lower h] at hz
          exact absurd hz Sum.inl_ne_inr
        · rw [coreInclusionMap_upper h] at hz
          have hval : upperPoint z.1 = halfPoint y := Sum.inr_injective hz
          have hge : (1 : ℝ) ≤ (z.1.2 : ℝ) := by
            rcases (mem_cylinderTubeSystem_core_iff z.1).mp z.2 with h1 | h2
            · exact absurd h1 h
            · exact h2
          have hnorm : ‖(halfPoint y : ThreeSpace)‖ = (z.1.2 : ℝ) / 2 := by
            rw [← hval, upperPoint, norm_smul, norm_eq_one_of_mem_sphere z.1.1, mul_one,
              Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < (z.1.2 : ℝ) / 2)]
          have hhalf : 1 / 2 ≤ ‖(halfPoint y : ThreeSpace)‖ := by
            rw [hnorm]
            linarith
          have hle : ‖(halfPoint y : ThreeSpace)‖ ≤ 1 / 2 := by
            rw [halfPoint, norm_smul]
            norm_num
            linarith [norm_le_one_of_mem_closedBall y]
          have heq : ‖(halfPoint y : ThreeSpace)‖ = 1 / 2 := le_antisymm hle hhalf
          have hy1 : ‖(y : ThreeSpace)‖ = 1 := by
            rw [halfPoint, norm_smul] at heq
            norm_num at heq
            linarith [norm_le_one_of_mem_closedBall y]
          refine ⟨⟨y, Metric.mem_sphere.mpr ?_⟩, ?_⟩
          · rw [dist_eq_norm, sub_zero]
            exact hy1
          · simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
            rw [coreInclusionMap_boundary_true]
            rfl
      · rintro ⟨y, rfl⟩
        constructor
        · exact ⟨_, rfl⟩
        · simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
          rw [coreInclusionMap_boundary_true]
          refine halfPoint_inr_mem_range _ ?_
          rw [halfPoint, norm_smul]
          norm_num
          linarith [norm_le_one_of_mem_closedBall (sphereToThreeBall y)]
  cap_disjoint := by
    rintro ⟨⟨⟩, s⟩ ⟨⟨⟩, s'⟩ hne
    cases s <;> cases s'
    · exact absurd rfl hne
    · rw [Set.disjoint_left]
      rintro x ⟨y, hy⟩ ⟨y', hy'⟩
      rw [capMap_false_apply] at hy
      rw [capMap_true_apply] at hy'
      exact Sum.inl_ne_inr (hy.trans hy'.symm)
    · rw [Set.disjoint_left]
      rintro x ⟨y, hy⟩ ⟨y', hy'⟩
      rw [capMap_true_apply] at hy
      rw [capMap_false_apply] at hy'
      exact Sum.inr_ne_inl (hy.trans hy'.symm)
    · exact absurd rfl hne

def twoBallCutCap :
    CutCapTopology TubeDomain ThreeBall ThreeBall (ThreeBall ⊕ ThreeBall) where
  tubes := cylinderTubeSystem
  capping := twoBallCapping
  presentation := Homeomorph.refl _
  nontrivial := Or.inl ⟨PUnit.unit⟩

theorem twoBallCutCap_capRetained : twoBallCutCap.capRetained (PUnit.unit, false) := by
  intro y
  exact ⟨halfPoint y, rfl⟩

theorem twoBallCutCap_capDiscarded : twoBallCutCap.capDiscarded (PUnit.unit, true) := by
  intro y
  exact ⟨halfPoint y, rfl⟩

theorem twoBallCutCap_cap_retained_and_discarded :
    twoBallCutCap.capRetained (PUnit.unit, false) ∧
      twoBallCutCap.capDiscarded (PUnit.unit, true) :=
  ⟨twoBallCutCap_capRetained, twoBallCutCap_capDiscarded⟩

theorem twoBallCutCap_boundary_retained_and_discarded :
    (∀ z : Sphere 2, twoBallCutCap.tubes.coreBoundarySphere (PUnit.unit, false) z ∈
        twoBallCutCap.retainedCore) ∧
      (∀ z : Sphere 2, twoBallCutCap.tubes.coreBoundarySphere (PUnit.unit, true) z ∉
        twoBallCutCap.retainedCore) :=
  ⟨fun z => twoBallCutCap.capRetained_coreBoundarySphere_mem_retainedCore _
      twoBallCutCap_capRetained z,
    fun z => twoBallCutCap.capDiscarded_coreBoundarySphere_not_mem_retainedCore _
      twoBallCutCap_capDiscarded z⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CapPersistence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/Recenter.lean ======
section




noncomputable section

open Set Bundle Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

theorem exists_universal_neck_recenter_constants :
    ∃ c : ℝ, 4 ≤ c ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M],
      ∀ (g : SmoothRiemannianMetric ThreeModel M) (k : ℕ), 2 ≤ k →
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ N : NormalizedNeck g δ k,
      ∀ side : Bool,
      let s : ℝ := if side then 1 else -1
      ∃ hbuffer : ∀ x : neckBuffer (c * δ),
          (x.1.1, s * (1 + x.1.2)) ∈ neckBuffer δ,
      ∃ N' : NormalizedNeck g (c * δ) k,
        N'.sphereMark = N.sphereMark ∧
        (∀ x : neckBuffer (c * δ), N'.chart x =
          N.chart ⟨(x.1.1, s * (1 + x.1.2)), hbuffer x⟩) ∧
        (∃ hcenter : (N.sphereMark, s) ∈ neckBuffer δ,
          N'.center = N.chart ⟨(N.sphereMark, s), hcenter⟩) ∧
        |N'.scale / N.scale - 1| ≤ c * δ := by
  refine ⟨20000, by norm_num, 1 / 40000, by norm_num, ?_⟩
  intro M _ _ _ _ _ g k hk δ hδ hδle N side
  have hcpos : (0 : ℝ) < 20000 := by norm_num
  have hεpos : 0 < 20000 * δ := mul_pos hcpos hδ
  have hδhalf : δ ≤ 1 / 2 := by linarith
  have hδinv : 40000 ≤ δ⁻¹ :=
    (le_inv_comm₀ (by norm_num : (0 : ℝ) < 40000) hδ).mpr (by norm_num; linarith)
  have hfit : ((20000 : ℝ) * δ)⁻¹ + 1 ≤ δ⁻¹ := by
    rw [mul_inv_rev]
    nlinarith [hδinv, inv_pos.mpr hδ]
  set s : ℝ := if side then 1 else -1 with hs_def
  have hs : s ^ 2 = 1 := by rcases side <;> simp [hs_def]
  let hbuffer : ∀ x : neckBuffer (20000 * δ), (x.1.1, s * (1 + x.1.2)) ∈ neckBuffer δ :=
    fun x => neckShift_mem_neckBuffer hfit hs x
  refine ⟨hbuffer, ?_⟩
  have hcenterMem : (N.sphereMark, s) ∈ neckBuffer δ := by
    change -δ⁻¹ - 1 < s ∧ s < δ⁻¹ + 1
    have hi : 1 ≤ δ⁻¹ := by linarith
    obtain h | h := sq_eq_one_iff.mp hs <;> rw [h] <;> constructor <;> linarith
  let xc : neckBuffer δ := ⟨(N.sphereMark, s), hcenterMem⟩
  let center' : M := N.chart xc
  let lam : ℝ := metricScalarAt g center' / N.scale
  have hcltest : xc ∈ neckClosedTest δ := by
    change -δ⁻¹ ≤ s ∧ s ≤ δ⁻¹
    have hi : 1 ≤ δ⁻¹ := by linarith
    obtain h | h := sq_eq_one_iff.mp hs <;> rw [h] <;> constructor <;> linarith
  have hlam_bound : |lam - 1| ≤ 4323 * δ := by
    have h := NormalizedNeck.abs_scalar_ratio_sub_one_le N hk hδhalf xc hcltest
    simpa only [lam, center', xc] using h
  have hsmall : 4323 * δ < 11353 := by nlinarith [hδle]
  have hlam_pos : 0 < lam := by
    have h1 : 1 - 4323 * δ ≤ lam := by linarith [abs_le.mp hlam_bound]
    have h2 : 4323 * δ < 1 := by nlinarith [hsmall]
    linarith
  let gε : SmoothRiemannianMetric NeckCylinderModel ↥(neckBuffer (20000 * δ)) :=
    Geometry.Neck.recenteringMetric hs hfit N.normalizedMetric
  let nmetric : SmoothRiemannianMetric NeckCylinderModel (neckBuffer (20000 * δ)) :=
    scaleMetric lam hlam_pos gε
  have hlamscale : lam * N.scale = metricScalarAt g center' := by
    change metricScalarAt g center' / N.scale * N.scale = metricScalarAt g center'
    exact div_mul_cancel₀ _ (ne_of_gt N.scale_pos)
  have hscale_pos : 0 < metricScalarAt g center' := by
    rw [← hlamscale]
    exact mul_pos hlam_pos N.scale_pos
  let ψ : C(neckBuffer (20000 * δ), neckBuffer δ) :=
    ⟨Geometry.Neck.recenteringCylinderMap hs hfit,
      (Geometry.Neck.contMDiff_recenteringCylinderMap hs hfit).continuous⟩
  have hψ_smooth : IsSmoothEmbedding NeckCylinderModel NeckCylinderModel ∞
      (Geometry.Neck.recenteringCylinderMap hs hfit) :=
    Geometry.Neck.isSmoothEmbedding_recenteringCylinderMap hs hfit
  refine ⟨{ delta_pos := hεpos
            delta_lt_one := by linarith
            sphereMark := N.sphereMark
            center := center'
            chart := N.chart.comp ψ
            chart_smooth := ?_
            marked := ?_
            scale := metricScalarAt g center'
            scale_pos := hscale_pos
            scale_scalar := rfl
            normalizedMetric := nmetric
            normalized_inner := ?_
            closeness := ?_ }, ?_, ?_, ?_, ?_⟩
  · exact IsSmoothEmbedding.comp (f := Geometry.Neck.recenteringCylinderMap hs hfit)
      (g := (N.chart : neckBuffer δ → M)) N.chart_smooth hψ_smooth (by simp)
  · change (N.chart : neckBuffer δ → M)
        (Geometry.Neck.recenteringCylinderMap hs hfit ⟨(N.sphereMark, 0), _⟩) =
      (N.chart : neckBuffer δ → M) ⟨(N.sphereMark, s), hcenterMem⟩
    congr 1
    apply Subtype.ext
    rw [Geometry.Neck.recenteringCylinderMap_val hs hfit]
    simp
  · intro x V W
    let rcF : ↥(neckBuffer (20000 * δ)) → ↥(neckBuffer δ) :=
      Geometry.Neck.recenteringCylinderMap hs hfit
    let chF : ↥(neckBuffer δ) → M := N.chart
    have hψ_md_x : MDifferentiableAt NeckCylinderModel NeckCylinderModel rcF x :=
      (Geometry.Neck.contMDiff_recenteringCylinderMap hs hfit).mdifferentiableAt (by simp)
    have hchart_md : MDifferentiableAt NeckCylinderModel ThreeModel chF (rcF x) :=
      N.chart_smooth.contMDiff.mdifferentiableAt (by simp)
    have hV : mfderiv NeckCylinderModel ThreeModel (fun y => chF (rcF y)) x V =
        mfderiv NeckCylinderModel ThreeModel chF (rcF x)
          (mfderiv NeckCylinderModel NeckCylinderModel rcF x V) :=
      mfderiv_comp_apply x (f := rcF) (g := chF) hchart_md hψ_md_x V
    have hW : mfderiv NeckCylinderModel ThreeModel (fun y => chF (rcF y)) x W =
        mfderiv NeckCylinderModel ThreeModel chF (rcF x)
          (mfderiv NeckCylinderModel NeckCylinderModel rcF x W) :=
      mfderiv_comp_apply x (f := rcF) (g := chF) hchart_md hψ_md_x W
    change nmetric.inner x V W = metricScalarAt g center' *
      g.inner (chF (rcF x))
        (mfderiv NeckCylinderModel ThreeModel (fun y => chF (rcF y)) x V)
        (mfderiv NeckCylinderModel ThreeModel (fun y => chF (rcF y)) x W)
    calc nmetric.inner x V W
        = lam * gε.inner x V W := scaleMetric_inner lam hlam_pos gε x V W
      _ = lam * N.normalizedMetric.inner (rcF x)
            (mfderiv NeckCylinderModel NeckCylinderModel rcF x V)
            (mfderiv NeckCylinderModel NeckCylinderModel rcF x W) := by
          exact congrArg (fun t : ℝ => lam * t)
            (Geometry.Neck.recenteringMetric_inner hs hfit N.normalizedMetric x V W)
      _ = lam * (N.scale * g.inner (chF (rcF x))
            (mfderiv NeckCylinderModel ThreeModel chF (rcF x)
              (mfderiv NeckCylinderModel NeckCylinderModel rcF x V))
            (mfderiv NeckCylinderModel ThreeModel chF (rcF x)
              (mfderiv NeckCylinderModel NeckCylinderModel rcF x W))) := by
          exact congrArg (fun t : ℝ => lam * t)
            (N.normalized_inner (rcF x)
              (mfderiv NeckCylinderModel NeckCylinderModel rcF x V)
              (mfderiv NeckCylinderModel NeckCylinderModel rcF x W))
      _ = metricScalarAt g center' * g.inner (chF (rcF x))
            (mfderiv NeckCylinderModel ThreeModel (fun y => chF (rcF y)) x V)
            (mfderiv NeckCylinderModel ThreeModel (fun y => chF (rcF y)) x W) := by
          rw [hV, hW, ← mul_assoc, hlamscale]
  · let gRefδ : SmoothRiemannianMetric NeckCylinderModel ↥(neckBuffer δ) :=
      Geometry.Neck.referenceMetric δ
    let gRefε : SmoothRiemannianMetric NeckCylinderModel ↥(neckBuffer (20000 * δ)) :=
      Geometry.Neck.referenceMetric (20000 * δ)
    have hsubset : Geometry.Neck.recenteringCylinderMap hs hfit '' neckClosedTest (20000 * δ) ⊆
        neckClosedTest δ := by
      rintro y ⟨x, hx, rfl⟩
      have hxy : Geometry.Neck.recenteringCylinderMap hs hfit x =
          (⟨(x.1.1, s * (1 + x.1.2)), neckShift_mem_neckBuffer hfit hs x⟩ : neckBuffer δ) := by
        apply Subtype.ext
        rw [Geometry.Neck.recenteringCylinderMap_val hs hfit]
      rw [hxy]
      exact neckShift_mem_neckClosedTest hfit hs x hx
    have hrec := metricDerivNormSupOn_recenteringMetric (ε := 20000 * δ) (δ := δ) (σ := s)
      hs hfit N.normalizedMetric gRefδ (neckClosedTest (20000 * δ)) k
    have hRefε : Geometry.Neck.referenceMetric (20000 * δ) = gRefε := rfl
    have hGε : Geometry.Neck.recenteringMetric hs hfit N.normalizedMetric = gε := rfl
    have hGRef : Geometry.Neck.recenteringMetric hs hfit gRefδ = gRefε :=
      Geometry.Neck.recenteringMetric_reference hs hfit
    rw [hRefε, hGε, hGRef] at hrec
    let Kδ : Set ↥(neckBuffer δ) :=
      Geometry.Neck.recenteringCylinderMap hs hfit '' neckClosedTest (20000 * δ)
    have hbnd : CheegerGromovCompactness.metricDerivNormSupOn (I := NeckCylinderModel)
        Kδ k N.normalizedMetric gRefδ gRefδ < δ := by
      have hclos := N.closeness
      rw [roundCylinderMetric_eq_geometry] at hclos
      refine lt_of_le_of_lt ?_ hclos
      refine CheegerGromovCompactness.metricDerivNormSupOn_le_of_forall (I := NeckCylinderModel)
        (K := Kδ) (p := k) (gk := N.normalizedMetric) (gInf := gRefδ) (gRef := gRefδ)
        (c := CheegerGromovCompactness.metricDerivNormSupOn (I := NeckCylinderModel)
          (neckClosedTest δ) k N.normalizedMetric gRefδ gRefδ)
        (metricDerivNormSupOn_nonneg _ _ _ _ _) ?_
      intro a ha x hx
      exact CheegerGromovCompactness.derivNorm_le_sup (I := NeckCylinderModel)
        (isCompact_neckClosedTest δ) ha _ _ _
        (hsubset hx)
    have hbound : CheegerGromovCompactness.metricDerivNormSupOn (I := NeckCylinderModel)
        (neckClosedTest (20000 * δ)) k gε gRefε gRefε < δ :=
      hrec.trans_lt hbnd
    have hscaled := metricDerivNormSupOn_scaleMetric_left_lt (I := NeckCylinderModel)
      (M := ↥(neckBuffer (20000 * δ))) (K := neckClosedTest (20000 * δ)) (ε := δ)
      (isCompact_neckClosedTest (20000 * δ)) k lam hlam_pos gε gRefε hbound
    have hroot : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ) = 3 := by simp
    rw [hroot] at hscaled
    rw [roundCylinderMetric_eq_geometry]
    exact hscaled.trans (recenter_scaled_error_bound hδ hlam_bound hsmall)
  · rfl
  · intro x
    change (N.chart : neckBuffer δ → M)
        (Geometry.Neck.recenteringCylinderMap hs hfit
          (⟨(x.1.1, x.1.2), x.2⟩ : ↥(Geometry.Neck.bufferedCylinder (20000 * δ)))) =
      (N.chart : neckBuffer δ → M) ⟨(x.1.1, s * (1 + x.1.2)), hbuffer x⟩
    congr 1
    apply Subtype.ext
    rw [Geometry.Neck.recenteringCylinderMap_val hs hfit]
  · exact ⟨hcenterMem, rfl⟩
  · change |lam - 1| ≤ 20000 * δ
    nlinarith [hlam_bound, hδ.le]


end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/Recenter.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/NeckRecenteringFields.lean ======
section


noncomputable section

open Set Bundle Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

structure NeckRecenteringFields {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric ThreeModel M) (k : ℕ) (δ : ℝ) (c : ℝ)
    (N : NormalizedNeck g δ k) (side : Bool) where
  buffer : ∀ x : neckBuffer (c * δ),
    (x.1.1, (if side then (1 : ℝ) else -1) * (1 + x.1.2)) ∈ neckBuffer δ
  neck : NormalizedNeck g (c * δ) k
  mark_eq : neck.sphereMark = N.sphereMark
  chart_eq : ∀ x : neckBuffer (c * δ),
    neck.chart x =
      N.chart ⟨(x.1.1, (if side then (1 : ℝ) else -1) * (1 + x.1.2)), buffer x⟩
  center_eq : ∃ hcenter : (N.sphereMark, (if side then (1 : ℝ) else -1)) ∈ neckBuffer δ,
    neck.center = N.chart ⟨(N.sphereMark, (if side then (1 : ℝ) else -1)), hcenter⟩
  scale_comparison : |neck.scale / N.scale - 1| ≤ c * δ

theorem exists_neckRecenteringFields :
    ∃ c : ℝ, 4 ≤ c ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
        (g : SmoothRiemannianMetric ThreeModel M) (k : ℕ), 2 ≤ k →
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ N : NormalizedNeck g δ k, ∀ side : Bool,
          Nonempty (NeckRecenteringFields g k δ c N side) := by
  obtain ⟨c, hc, δ₀, hδ₀, H⟩ := exists_universal_neck_recenter_constants
  refine ⟨c, hc, δ₀, hδ₀, ?_⟩
  intro M _ _ _ _ _ g k hk δ hδ hδle N side
  obtain ⟨hbuffer, N', hmark, hchart, hcenter, hscale⟩ := H M g k hk δ hδ hδle N side
  refine ⟨⟨hbuffer, N', hmark, ?_, hcenter, hscale⟩⟩
  intro x
  exact hchart x

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/NeckRecenteringFields.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/GeometricCutoffFrontier.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

theorem mem_neckBuffer_of_pos_of_lt_one {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1)
    (x : TubeDomain) : (x.1, x.2.1) ∈ neckBuffer δ := by
  have hinv : 1 < δ⁻¹ := by
    exact (one_lt_inv₀ h0).mpr h1
  obtain ⟨hlo, hhi⟩ := x.2.2
  exact ⟨by linarith, by linarith⟩

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}

local instance frontierTerminalSecondCountable (H : ObservedHistory.{u}) (i : Fin H.eventCount) :
    SecondCountableTopology (H.event i).incoming.terminalRegularOpen := by
  let : SecondCountableTopology (H.stage i.castSucc).Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact ThreeSpace (H.stage i.castSucc).Carrier
  infer_instance

local instance frontierTerminalLocallyCompact (H : ObservedHistory.{u}) (i : Fin H.eventCount) :
    LocallyCompactSpace (H.event i).incoming.terminalRegularOpen :=
  ChartedSpace.locallyCompactSpace ThreeSpace (H.event i).incoming.terminalRegularOpen

theorem tube_in_buffer_of_normalizedNeck
    {delta : (H.event i).transition.trace.tubes.Index → ℝ}
    {order : (H.event i).transition.trace.tubes.Index → ℕ}
    (neck : ∀ α, NormalizedNeck (H.event i).terminal.metric (delta α) (order α)) :
    ∀ α, ∀ x : TubeDomain, (x.1, x.2.1) ∈ neckBuffer (delta α) :=
  fun α x => mem_neckBuffer_of_pos_of_lt_one (neck α).delta_pos (neck α).delta_lt_one x

theorem delta_pos_of_normalizedNeck
    {delta : (H.event i).transition.trace.tubes.Index → ℝ}
    {order : (H.event i).transition.trace.tubes.Index → ℕ}
    (neck : ∀ α, NormalizedNeck (H.event i).terminal.metric (delta α) (order α)) :
    ∀ α, 0 < delta α :=
  fun α => (neck α).delta_pos

theorem nominal_pos_of_incomingBackwardNeck
    {nominalRadius : Nonempty (H.event i).transition.trace.tubes.Index → ℝ}
    {delta : (H.event i).transition.trace.tubes.Index → ℝ}
    {order : (H.event i).transition.trace.tubes.Index → ℕ}
    (neck : ∀ α, NormalizedNeck (H.event i).terminal.metric (delta α) (order α))
    (backward : ∀ α, IncomingBackwardNeck H i (neck α) (nominalRadius ⟨α⟩)) :
    ∀ h, 0 < nominalRadius h := by
  intro h
  cases h with
  | intro α => exact (backward α).radius_pos

theorem retained_terminal_of_old_eq_retained {P Q : OrientedThreeStage.{u}} {a s : ℝ}
    (E : MetricCutCapEvent P Q a s) (h : E.old = E.transition.trace.retainedCore) :
    ∀ x ∈ E.transition.trace.retainedCore, x.1 ∈ E.incoming.terminalRegularRegion := by
  intro x hx
  rw [← h] at hx
  rw [← E.oldTerminal_eq ⟨x, hx⟩]
  exact (E.oldTerminal ⟨x, hx⟩).2

theorem recenter_scale_of_presentedStaticCap
    (static : ∀ b : (H.event i).RetainedBoundaryIndex,
      PresentedStaticCap H i parameters.fixed parameters.modelRadius parameters.modelOrder
        parameters.modelAccuracy b) :
    ∀ b : (H.event i).RetainedBoundaryIndex,
      (static b).neck.scale =
        metricScalarAt (H.event i).terminal.metric ((static b).neck.center) :=
  fun b => (static b).neck.scale_scalar

theorem exists_notMem_retainedCore_iff_ne_univ :
    (∃ x : (H.event i).transition.trace.tubes.core,
        x ∉ (H.event i).transition.trace.retainedCore) ↔
      (H.event i).transition.trace.retainedCore ≠ Set.univ :=
  (Set.ne_univ_iff_exists_notMem _).symm

def HasRecenterConstants (q : CutoffParameters) : Prop :=
  ∃ (c : ℝ) (δ₀ : ℝ), 4 ≤ c ∧ 0 < δ₀ ∧ q.recenterConstant = c ∧
    (∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
      [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
      (g : SmoothRiemannianMetric ThreeModel M) (k : ℕ), 2 ≤ k →
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ N : NormalizedNeck g δ k, ∀ side : Bool,
        Nonempty (NeckRecenteringFields g k δ c N side)) ∧
    ∀ t, 0 ≤ t → q.delta t ≤ δ₀

theorem exists_recenterConstants :
    ∃ (c : ℝ) (δ₀ : ℝ), 4 ≤ c ∧ 0 < δ₀ ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
        (g : SmoothRiemannianMetric ThreeModel M) (k : ℕ), 2 ≤ k →
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ N : NormalizedNeck g δ k, ∀ side : Bool,
          Nonempty (NeckRecenteringFields g k δ c N side) := by
  obtain ⟨c, hc, δ₀, hδ₀, h⟩ := exists_neckRecenteringFields
  refine ⟨c, δ₀, hc, hδ₀, ?_⟩
  intro M _ _ _ _ _ g k hk δ hδ hδle N side
  exact h M g k hk δ hδ hδle N side

theorem exists_cutoffParameters_hasRecenterConstants (q₀ : CutoffParameters) :
    ∃ q : CutoffParameters, HasRecenterConstants q := by
  obtain ⟨c, δ₀, hc, hδ₀, huniv⟩ := exists_recenterConstants
  have hhalf : 0 < δ₀ / 2 := by linarith
  refine ⟨{ delta := fun _ => min (δ₀ / 2) (1 / 2)
            neckRadius := fun _ => 1
            protectedRadius := fun _ => 1
            delta_pos := fun _ _ => lt_min hhalf (by norm_num)
            delta_lt_one := fun _ _ => lt_of_le_of_lt (min_le_right _ _) (by norm_num)
            neckRadius_pos := fun _ _ => one_pos
            protectedRadius_pos := fun _ _ => one_pos
            fixed := q₀.fixed
            modelRadius := q₀.modelRadius
            modelRadius_pos := q₀.modelRadius_pos
            modelOrder := q₀.modelOrder
            modelAccuracy := q₀.modelAccuracy
            modelAccuracy_pos := q₀.modelAccuracy_pos
            recenterConstant := c
            recenterConstant_ge_four := hc },
    c, δ₀, hc, hδ₀, rfl, huniv, fun _ _ => (min_le_left _ _).trans (by linarith)⟩

theorem recenter_fields_of_recenterConstants (h : HasRecenterConstants.{u} parameters)
    {delta : (H.event i).transition.trace.tubes.Index → ℝ}
    {order : (H.event i).transition.trace.tubes.Index → ℕ}
    (neck : ∀ α, NormalizedNeck (H.event i).terminal.metric (delta α) (order α))
    (horder : ∀ α, 2 ≤ order α)
    (hdelta : ∀ α, delta α ≤ parameters.delta (H.time i.succ)) :
    ∀ b : (H.event i).RetainedBoundaryIndex,
      ∃ hbuffer : ∀ x : neckBuffer (parameters.recenterConstant * delta b.1.1),
          (x.1.1, (if b.1.2 then (1 : ℝ) else -1) * (1 + x.1.2)) ∈ neckBuffer (delta b.1.1),
      ∃ N' : NormalizedNeck (H.event i).terminal.metric
          (parameters.recenterConstant * delta b.1.1) (order b.1.1),
        N'.sphereMark = (neck b.1.1).sphereMark ∧
        (∀ x : neckBuffer (parameters.recenterConstant * delta b.1.1),
          N'.chart x = (neck b.1.1).chart
            ⟨(x.1.1, (if b.1.2 then (1 : ℝ) else -1) * (1 + x.1.2)), hbuffer x⟩) ∧
        |N'.scale / (neck b.1.1).scale - 1| ≤ parameters.recenterConstant * delta b.1.1 := by
  obtain ⟨c, δ₀, _hc, _hδ₀, hconst, huniv, hsmall⟩ := h
  intro b
  have htime : 0 ≤ H.time i.succ := by
    simpa [H.time_zero] using H.time_strictMono.monotone (Fin.zero_le i.succ)
  have hle : delta b.1.1 ≤ δ₀ := (hdelta b.1.1).trans (hsmall (H.time i.succ) htime)
  obtain ⟨R⟩ :=
    huniv (M := (H.event i).incoming.terminalRegularOpen) (g := (H.event i).terminal.metric)
      (k := order b.1.1) (horder b.1.1) (delta b.1.1) (neck b.1.1).delta_pos hle
      (neck b.1.1) b.1.2
  obtain ⟨hbuffer, N', hmark, hchart, _hcenter, hscale⟩ := R
  rw [hconst]
  exact ⟨hbuffer, N', hmark, hchart, hscale⟩

structure GeometricCutoffFrontier (H : ObservedHistory.{u}) (i : Fin H.eventCount)
    (parameters : CutoffParameters) where
  singular : (H.event i).incoming.SingularEndpoint
  nominalRadius : Nonempty (H.event i).transition.trace.tubes.Index → ℝ
  nominal_small : ∀ h, nominalRadius h <
    (parameters.delta (H.time i.succ))^2 * parameters.neckRadius (H.time i.succ)
  nominal_time : ∀ h, (nominalRadius h)^2 ≤ H.time i.succ
  delta : (H.event i).transition.trace.tubes.Index → ℝ
  delta_le : ∀ α, delta α ≤ parameters.delta (H.time i.succ)
  order : (H.event i).transition.trace.tubes.Index → ℕ
  order_lower : ∀ α, max (parameters.modelOrder + 6)
    (2 * ⌊(delta α)⁻¹⌋₊ + 4) ≤ order α
  neck : ∀ α, NormalizedNeck (H.event i).terminal.metric (delta α) (order α)
  scale_eq : ∀ α, (neck α).scale = ((nominalRadius ⟨α⟩) ^ 2)⁻¹
  buffer_disjoint : Pairwise fun α β =>
    Disjoint (Set.range (neck α).chart) (Set.range (neck β).chart)
  tube_eq : ∀ α, ∀ x : TubeDomain, ∀ hx : (x.1, x.2.1) ∈ neckBuffer (delta α),
    (H.event i).transition.trace.tubes.tube α x = ((neck α).chart ⟨(x.1, x.2.1), hx⟩).1
  backward : ∀ α, IncomingBackwardNeck H i (neck α) (nominalRadius ⟨α⟩)
  protected_interior : ∀ x : (H.event i).incoming.terminalRegularOpen,
    metricScalarAt (H.event i).terminal.metric x ≤
      ((parameters.protectedRadius (H.time i.succ)) ^ 2)⁻¹ →
    x.1 ∈ interior (Subtype.val '' (H.event i).transition.trace.retainedCore)
  retained_meets_protected : ∀ c : ConnectedComponents (H.event i).transition.trace.tubes.core,
    (∃ x : (H.event i).transition.trace.tubes.core,
      ConnectedComponents.mk x = c ∧ x ∈ (H.event i).transition.trace.retainedCore) →
    ∃ x : (H.event i).incoming.terminalRegularOpen,
      ∃ hx : x.1 ∈ (H.event i).transition.trace.tubes.core,
        ConnectedComponents.mk ⟨x.1, hx⟩ = c ∧
          metricScalarAt (H.event i).terminal.metric x ≤
            ((parameters.protectedRadius (H.time i.succ)) ^ 2)⁻¹
  one_retained_side : ∀ α,
    (H.event i).RetainedBoundary (α, true) ↔ ¬ (H.event i).RetainedBoundary (α, false)
  no_cuts_discard : IsEmpty (H.event i).transition.trace.tubes.Index →
    ∃ x : (H.event i).transition.trace.tubes.core, x ∉ (H.event i).transition.trace.retainedCore
  static : ∀ b : (H.event i).RetainedBoundaryIndex,
    PresentedStaticCap H i parameters.fixed parameters.modelRadius parameters.modelOrder
      parameters.modelAccuracy b
  recenter_mark : ∀ b : (H.event i).RetainedBoundaryIndex,
    (static b).neck.sphereMark = (neck b.1.1).sphereMark
  recenter_delta : ∀ b : (H.event i).RetainedBoundaryIndex,
    (static b).delta = parameters.recenterConstant * delta b.1.1
  recenter_scale_comparison : ∀ b : (H.event i).RetainedBoundaryIndex,
    |(static b).neck.scale / (neck b.1.1).scale - 1| ≤
      parameters.recenterConstant * delta b.1.1
  recenter_chart : ∀ b : (H.event i).RetainedBoundaryIndex,
    ∀ x : neckBuffer (static b).delta,
    ∀ hx : (x.1.1, (if b.1.2 then 1 else -1) * (1 + x.1.2)) ∈ neckBuffer (delta b.1.1),
      (static b).neck.chart x = (neck b.1.1).chart
        ⟨(x.1.1, (if b.1.2 then 1 else -1) * (1 + x.1.2)), hx⟩
  recenter_in_buffer : ∀ b : (H.event i).RetainedBoundaryIndex,
    ∀ x : neckBuffer (static b).delta,
      (x.1.1, (if b.1.2 then 1 else -1) * (1 + x.1.2)) ∈ neckBuffer (delta b.1.1)
  old_eq_retained : (H.event i).old = (H.event i).transition.trace.retainedCore
  curvature_preserving : ∀ a : ℝ, 0 < a →
    (∀ x : (H.event i).incoming.terminalRegularOpen,
      InFixedHamiltonIveyRegion (H.event i).terminal.metric a x) →
    ∀ x : (H.stage i.succ).Carrier, InFixedHamiltonIveyRegion (H.event i).outputMetric a x
  scalar_preserving : ∀ L : ℝ, L ≤ 0 →
    (∀ x : (H.event i).incoming.terminalRegularOpen,
      L ≤ metricScalarAt (H.event i).terminal.metric x) →
    ∀ x : (H.stage i.succ).Carrier, L ≤ metricScalarAt (H.event i).outputMetric x

def GeometricCutoffRecord.ofFrontier
    (F : GeometricCutoffFrontier H i parameters) : GeometricCutoffRecord H i parameters where
  singular := F.singular
  nominalRadius := F.nominalRadius
  nominal_pos := nominal_pos_of_incomingBackwardNeck (nominalRadius := F.nominalRadius)
    (delta := F.delta) (order := F.order) F.neck F.backward
  nominal_small := F.nominal_small
  nominal_time := F.nominal_time
  delta := F.delta
  delta_pos := delta_pos_of_normalizedNeck F.neck
  delta_le := F.delta_le
  order := F.order
  order_lower := F.order_lower
  neck := F.neck
  scale_eq := F.scale_eq
  buffer_disjoint := F.buffer_disjoint
  tube_eq := F.tube_eq
  tube_in_buffer := tube_in_buffer_of_normalizedNeck F.neck
  backward := F.backward
  retained_terminal := retained_terminal_of_old_eq_retained (H.event i) F.old_eq_retained
  protected_interior := F.protected_interior
  retained_meets_protected := F.retained_meets_protected
  one_retained_side := F.one_retained_side
  no_cuts_discard := F.no_cuts_discard
  static := F.static
  recenter_scale := recenter_scale_of_presentedStaticCap F.static
  recenter_mark := F.recenter_mark
  recenter_delta := F.recenter_delta
  recenter_scale_comparison := F.recenter_scale_comparison
  recenter_chart := F.recenter_chart
  recenter_in_buffer := F.recenter_in_buffer
  old_eq_retained := F.old_eq_retained
  curvature_preserving := F.curvature_preserving
  scalar_preserving := F.scalar_preserving

def GeometricCutoffRecord.toFrontier
    (R : GeometricCutoffRecord H i parameters) : GeometricCutoffFrontier H i parameters where
  singular := R.singular
  nominalRadius := R.nominalRadius
  nominal_small := R.nominal_small
  nominal_time := R.nominal_time
  delta := R.delta
  delta_le := R.delta_le
  order := R.order
  order_lower := R.order_lower
  neck := R.neck
  scale_eq := R.scale_eq
  buffer_disjoint := R.buffer_disjoint
  tube_eq := R.tube_eq
  backward := R.backward
  protected_interior := R.protected_interior
  retained_meets_protected := R.retained_meets_protected
  one_retained_side := R.one_retained_side
  no_cuts_discard := R.no_cuts_discard
  static := R.static
  recenter_mark := R.recenter_mark
  recenter_delta := R.recenter_delta
  recenter_scale_comparison := R.recenter_scale_comparison
  recenter_chart := R.recenter_chart
  recenter_in_buffer := R.recenter_in_buffer
  old_eq_retained := R.old_eq_retained
  curvature_preserving := R.curvature_preserving
  scalar_preserving := R.scalar_preserving

theorem nonempty_geometricCutoffFrontier_iff_nonempty_record :
    Nonempty (GeometricCutoffFrontier H i parameters) ↔
      Nonempty (GeometricCutoffRecord H i parameters) :=
  ⟨fun ⟨F⟩ => ⟨GeometricCutoffRecord.ofFrontier F⟩, fun ⟨R⟩ => ⟨R.toFrontier⟩⟩

theorem pairwise_disjoint_range_of_isEmpty_index [IsEmpty (H.event i).transition.trace.tubes.Index]
    {Z Y : Type*} (f : (H.event i).transition.trace.tubes.Index → Z → Y) :
    _root_.Pairwise fun a b => Disjoint (Set.range (f a)) (Set.range (f b)) := by
  intro a
  exact isEmptyElim a

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/GeometricCutoffFrontier.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/PresentedStaticCapReduction.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

namespace MetricCutCapEvent

variable {P Q : OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s)

theorem exists_cap_presentation_eq_sum_inl {b : E.transition.trace.tubes.Boundary}
    (hb : E.RetainedBoundary b) (x : ThreeBall) :
    ∃ q : Q.Carrier,
      E.transition.trace.presentation (E.transition.trace.capping.cap b x) = Sum.inl q := by
  classical
  have hconn : IsPreconnected (univ : Set ThreeBall) := by
    have : ConnectedSpace ThreeBall := isConnected_iff_connectedSpace.mp
      ((convex_closedBall (0 : ThreeSpace) 1).isConnected ⟨0, by simp⟩)
    exact isPreconnected_univ
  have hcont : Continuous fun y : ThreeBall =>
      E.transition.trace.presentation (E.transition.trace.capping.cap b y) :=
    E.transition.trace.presentation.continuous.comp
      (E.transition.trace.capping.cap b).continuous
  let y₀ : Sphere 2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hcap : E.transition.trace.capping.cap b (sphereToThreeBall y₀) =
      E.transition.trace.capping.coreInclusion
        (E.transition.trace.tubes.coreBoundarySphere b
          (E.transition.trace.capping.attaching b y₀)) :=
    E.transition.trace.capping.boundary_eq b y₀
  have hpoint : (fun y : ThreeBall =>
      E.transition.trace.presentation (E.transition.trace.capping.cap b y))
        (sphereToThreeBall y₀) ∈ Set.range (Sum.inl : Q.Carrier → Q.Carrier ⊕
          E.discarded.Carrier) := by
    dsimp only
    rw [hcap]
    obtain ⟨q, hq⟩ := hb (E.transition.trace.capping.attaching b y₀)
    exact ⟨q, hq.symm⟩
  have hsub : (univ : Set ThreeBall) ⊆ (fun y : ThreeBall =>
      E.transition.trace.presentation (E.transition.trace.capping.cap b y)) ⁻¹'
        Set.range (Sum.inl : Q.Carrier → Q.Carrier ⊕ E.discarded.Carrier) :=
    hconn.subset_isClopen (isClopen_range_inl.preimage hcont)
      ⟨sphereToThreeBall y₀, mem_univ _, hpoint⟩
  obtain ⟨q, hq⟩ := hsub (mem_univ x)
  exact ⟨q, hq.symm⟩

theorem retainedCore_of_presentation_eq_sum_inl {x : E.transition.trace.tubes.core}
    {q : Q.Carrier}
    (h : E.transition.trace.presentation (E.transition.trace.capping.coreInclusion x) =
      Sum.inl q) :
    x ∈ E.transition.trace.retainedCore :=
  ⟨q, h⟩

end MetricCutCapEvent

variable (H : ObservedHistory.{u}) (i : Fin H.eventCount)

structure PresentedStaticCapFrontier (fixed : StaticCapScaffold) (D : ℝ) (m : ℕ) (η : ℝ)
    {delta : ℝ} {order : ℕ} (neck : NormalizedNeck (H.event i).terminal.metric delta order)
    (b : (H.event i).RetainedBoundaryIndex) where
  witness : StaticCapWitness neck fixed D m η
  inclusion : C(witness.Output, (H.stage i.succ).Carrier)
  inclusion_smooth : IsSmoothEmbedding ThreeModel ThreeModel ∞ inclusion
  inclusion_metric : ∀ x V W, witness.metric.inner x V W =
    (H.event i).outputMetric.inner (inclusion x)
      (mfderiv ThreeModel ThreeModel inclusion x V)
      (mfderiv ThreeModel ThreeModel inclusion x W)
  attaching_eq : (witness.attaching : Sphere 2 → Sphere 2) =
    (H.event i).transition.trace.capping.attaching b.1
  cap_presentation : ∀ x : ThreeBall,
    (H.event i).transition.trace.presentation
      ((H.event i).transition.trace.capping.cap b.1 x) =
        Sum.inl (inclusion (witness.cap x))
  retainedPoint : (x : neckRetainedCollar delta) →
    (H.event i).transition.trace.tubes.core
  retained_point_eq : ∀ (x : neckRetainedCollar delta) (hx : x.1 ∈ neckBuffer delta),
    (retainedPoint x).1 = (neck.chart ⟨x.1, hx⟩).1
  retained_presentation : ∀ x : neckRetainedCollar delta,
    (H.event i).transition.trace.presentation
      ((H.event i).transition.trace.capping.coreInclusion (retainedPoint x)) =
        Sum.inl (inclusion (witness.retained x))

namespace PresentedStaticCapFrontier

variable {H i}

def ofFrontier {fixed : StaticCapScaffold} {D : ℝ} {m : ℕ} {η : ℝ}
    {delta : ℝ} {order : ℕ}
    {neck : NormalizedNeck (H.event i).terminal.metric delta order}
    {b : (H.event i).RetainedBoundaryIndex}
    (F : PresentedStaticCapFrontier H i fixed D m η neck b) :
    PresentedStaticCap H i fixed D m η b where
  delta := delta
  order := order
  neck := neck
  witness := F.witness
  inclusion := F.inclusion
  inclusion_smooth := F.inclusion_smooth
  inclusion_metric := F.inclusion_metric
  cap_eq := F.cap_presentation
  attaching_eq := F.attaching_eq
  retainedPoint := fun x => ⟨F.retainedPoint x, ⟨_, F.retained_presentation x⟩⟩
  retained_point_eq := F.retained_point_eq
  retained_eq := F.retained_presentation

def toFrontier {fixed : StaticCapScaffold} {D : ℝ} {m : ℕ} {η : ℝ}
    {b : (H.event i).RetainedBoundaryIndex}
    (S : PresentedStaticCap H i fixed D m η b) :
    PresentedStaticCapFrontier H i fixed D m η S.neck b where
  witness := S.witness
  inclusion := S.inclusion
  inclusion_smooth := S.inclusion_smooth
  inclusion_metric := S.inclusion_metric
  attaching_eq := S.attaching_eq
  cap_presentation := S.cap_eq
  retainedPoint := fun x => (S.retainedPoint x).1
  retained_point_eq := S.retained_point_eq
  retained_presentation := S.retained_eq

end PresentedStaticCapFrontier

variable {H i}

theorem nonempty_presentedStaticCap_of_nonempty_frontier {fixed : StaticCapScaffold} {D : ℝ}
    {m : ℕ} {η : ℝ} {delta : ℝ} {order : ℕ}
    {neck : NormalizedNeck (H.event i).terminal.metric delta order}
    {b : (H.event i).RetainedBoundaryIndex}
    (h : Nonempty (PresentedStaticCapFrontier H i fixed D m η neck b)) :
    Nonempty (PresentedStaticCap H i fixed D m η b) :=
  h.map PresentedStaticCapFrontier.ofFrontier

theorem exists_nonempty_frontier_of_presentedStaticCap {fixed : StaticCapScaffold} {D : ℝ}
    {m : ℕ} {η : ℝ} {b : (H.event i).RetainedBoundaryIndex}
    (S : PresentedStaticCap H i fixed D m η b) :
    ∃ (delta : ℝ) (order : ℕ)
      (neck : NormalizedNeck (H.event i).terminal.metric delta order),
      Nonempty (PresentedStaticCapFrontier H i fixed D m η neck b) :=
  ⟨S.delta, S.order, S.neck, ⟨PresentedStaticCapFrontier.toFrontier S⟩⟩

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}

theorem GeometricCutoffRecord.ofFrontier_toFrontier
    (R : GeometricCutoffRecord H i parameters) :
    GeometricCutoffRecord.ofFrontier (GeometricCutoffRecord.toFrontier R) = R := by
  rfl

theorem GeometricCutoffFrontier.toFrontier_ofFrontier
    (F : GeometricCutoffFrontier H i parameters) :
    GeometricCutoffRecord.toFrontier (GeometricCutoffRecord.ofFrontier F) = F := by
  rfl

theorem two_le_order_of_order_lower {ι : Type*} {parameters : CutoffParameters}
    {delta : ι → ℝ} {order : ι → ℕ}
    (h : ∀ α, max (parameters.modelOrder + 6) (2 * ⌊(delta α)⁻¹⌋₊ + 4) ≤ order α) :
    ∀ α, 2 ≤ order α :=
  fun α => le_trans (le_trans (by norm_num) (Nat.le_add_left 4 (2 * ⌊(delta α)⁻¹⌋₊)))
    (le_trans (le_max_right _ _) (h α))

theorem recenterBuffer {H : ObservedHistory.{u}} {i : Fin H.eventCount}
    {parameters : CutoffParameters} (h : HasRecenterConstants.{u} parameters)
    {delta : (H.event i).transition.trace.tubes.Index → ℝ}
    {order : (H.event i).transition.trace.tubes.Index → ℕ}
    (neck : ∀ α, NormalizedNeck (H.event i).terminal.metric (delta α) (order α))
    (delta_le : ∀ α, delta α ≤ parameters.delta (H.time i.succ))
    (order_lower : ∀ α, max (parameters.modelOrder + 6)
      (2 * ⌊(delta α)⁻¹⌋₊ + 4) ≤ order α)
    (b : (H.event i).RetainedBoundaryIndex) :
    ∀ x : neckBuffer (parameters.recenterConstant * delta b.1.1),
      (x.1.1, (if b.1.2 then (1 : ℝ) else -1) * (1 + x.1.2)) ∈ neckBuffer (delta b.1.1) :=
  Classical.choose (recenter_fields_of_recenterConstants (H := H) (i := i)
    (parameters := parameters) h neck (two_le_order_of_order_lower order_lower) delta_le b)

noncomputable def recenterNeck {H : ObservedHistory.{u}} {i : Fin H.eventCount}
    {parameters : CutoffParameters} (h : HasRecenterConstants.{u} parameters)
    {delta : (H.event i).transition.trace.tubes.Index → ℝ}
    {order : (H.event i).transition.trace.tubes.Index → ℕ}
    (neck : ∀ α, NormalizedNeck (H.event i).terminal.metric (delta α) (order α))
    (delta_le : ∀ α, delta α ≤ parameters.delta (H.time i.succ))
    (order_lower : ∀ α, max (parameters.modelOrder + 6)
      (2 * ⌊(delta α)⁻¹⌋₊ + 4) ≤ order α)
    (b : (H.event i).RetainedBoundaryIndex) :
    NormalizedNeck (H.event i).terminal.metric
      (parameters.recenterConstant * delta b.1.1) (order b.1.1) :=
  Classical.choose (Classical.choose_spec (recenter_fields_of_recenterConstants (H := H) (i := i)
    (parameters := parameters) h neck (two_le_order_of_order_lower order_lower) delta_le b))

theorem recenterNeck_spec {H : ObservedHistory.{u}} {i : Fin H.eventCount}
    {parameters : CutoffParameters} (h : HasRecenterConstants.{u} parameters)
    {delta : (H.event i).transition.trace.tubes.Index → ℝ}
    {order : (H.event i).transition.trace.tubes.Index → ℕ}
    (neck : ∀ α, NormalizedNeck (H.event i).terminal.metric (delta α) (order α))
    (delta_le : ∀ α, delta α ≤ parameters.delta (H.time i.succ))
    (order_lower : ∀ α, max (parameters.modelOrder + 6)
      (2 * ⌊(delta α)⁻¹⌋₊ + 4) ≤ order α)
    (b : (H.event i).RetainedBoundaryIndex) :
    (recenterNeck h neck delta_le order_lower b).sphereMark = (neck b.1.1).sphereMark ∧
    (∀ x : neckBuffer (parameters.recenterConstant * delta b.1.1),
      (recenterNeck h neck delta_le order_lower b).chart x =
        (neck b.1.1).chart
          ⟨(x.1.1, (if b.1.2 then (1 : ℝ) else -1) * (1 + x.1.2)),
            recenterBuffer h neck delta_le order_lower b x⟩) ∧
    |(recenterNeck h neck delta_le order_lower b).scale / (neck b.1.1).scale - 1| ≤
      parameters.recenterConstant * delta b.1.1 :=
  Classical.choose_spec (Classical.choose_spec (recenter_fields_of_recenterConstants
    (H := H) (i := i) (parameters := parameters)
    h neck (two_le_order_of_order_lower order_lower) delta_le b))

structure GeometricCutoffFrontierReduction (H : ObservedHistory.{u}) (i : Fin H.eventCount)
    (parameters : CutoffParameters) where
  singular : (H.event i).incoming.SingularEndpoint
  nominalRadius : Nonempty (H.event i).transition.trace.tubes.Index → ℝ
  nominal_small : ∀ h, nominalRadius h <
    (parameters.delta (H.time i.succ))^2 * parameters.neckRadius (H.time i.succ)
  nominal_time : ∀ h, (nominalRadius h)^2 ≤ H.time i.succ
  delta : (H.event i).transition.trace.tubes.Index → ℝ
  delta_le : ∀ α, delta α ≤ parameters.delta (H.time i.succ)
  order : (H.event i).transition.trace.tubes.Index → ℕ
  order_lower : ∀ α, max (parameters.modelOrder + 6)
    (2 * ⌊(delta α)⁻¹⌋₊ + 4) ≤ order α
  neck : ∀ α, NormalizedNeck (H.event i).terminal.metric (delta α) (order α)
  scale_eq : ∀ α, (neck α).scale = ((nominalRadius ⟨α⟩) ^ 2)⁻¹
  buffer_disjoint : Pairwise fun α β =>
    Disjoint (Set.range (neck α).chart) (Set.range (neck β).chart)
  tube_eq : ∀ α, ∀ x : TubeDomain, ∀ hx : (x.1, x.2.1) ∈ neckBuffer (delta α),
    (H.event i).transition.trace.tubes.tube α x = ((neck α).chart ⟨(x.1, x.2.1), hx⟩).1
  backward : ∀ α, IncomingBackwardNeck H i (neck α) (nominalRadius ⟨α⟩)
  protected_interior : ∀ x : (H.event i).incoming.terminalRegularOpen,
    metricScalarAt (H.event i).terminal.metric x ≤
      ((parameters.protectedRadius (H.time i.succ)) ^ 2)⁻¹ →
    x.1 ∈ interior (Subtype.val '' (H.event i).transition.trace.retainedCore)
  retained_meets_protected : ∀ c : ConnectedComponents (H.event i).transition.trace.tubes.core,
    (∃ x : (H.event i).transition.trace.tubes.core,
      ConnectedComponents.mk x = c ∧ x ∈ (H.event i).transition.trace.retainedCore) →
    ∃ x : (H.event i).incoming.terminalRegularOpen,
      ∃ hx : x.1 ∈ (H.event i).transition.trace.tubes.core,
        ConnectedComponents.mk ⟨x.1, hx⟩ = c ∧
          metricScalarAt (H.event i).terminal.metric x ≤
            ((parameters.protectedRadius (H.time i.succ)) ^ 2)⁻¹
  one_retained_side : ∀ α,
    (H.event i).RetainedBoundary (α, true) ↔ ¬ (H.event i).RetainedBoundary (α, false)
  no_cuts_discard : IsEmpty (H.event i).transition.trace.tubes.Index →
    ∃ x : (H.event i).transition.trace.tubes.core, x ∉ (H.event i).transition.trace.retainedCore
  old_eq_retained : (H.event i).old = (H.event i).transition.trace.retainedCore
  curvature_preserving : ∀ a : ℝ, 0 < a →
    (∀ x : (H.event i).incoming.terminalRegularOpen,
      InFixedHamiltonIveyRegion (H.event i).terminal.metric a x) →
    ∀ x : (H.stage i.succ).Carrier, InFixedHamiltonIveyRegion (H.event i).outputMetric a x
  scalar_preserving : ∀ L : ℝ, L ≤ 0 →
    (∀ x : (H.event i).incoming.terminalRegularOpen,
      L ≤ metricScalarAt (H.event i).terminal.metric x) →
    ∀ x : (H.stage i.succ).Carrier, L ≤ metricScalarAt (H.event i).outputMetric x
  recenter : HasRecenterConstants.{u} parameters
  staticFrontier : ∀ b : (H.event i).RetainedBoundaryIndex,
    PresentedStaticCapFrontier H i parameters.fixed parameters.modelRadius parameters.modelOrder
      parameters.modelAccuracy
      (recenterNeck (H := H) (i := i) (parameters := parameters) recenter neck
        (fun α => delta_le α) (fun α => order_lower α) b) b

namespace GeometricCutoffFrontierReduction

def ofReduction (R : GeometricCutoffFrontierReduction H i parameters) :
    GeometricCutoffFrontier H i parameters where
  singular := R.singular
  nominalRadius := R.nominalRadius
  nominal_small := R.nominal_small
  nominal_time := R.nominal_time
  delta := R.delta
  delta_le := R.delta_le
  order := R.order
  order_lower := R.order_lower
  neck := R.neck
  scale_eq := R.scale_eq
  buffer_disjoint := R.buffer_disjoint
  tube_eq := R.tube_eq
  backward := R.backward
  protected_interior := R.protected_interior
  retained_meets_protected := R.retained_meets_protected
  one_retained_side := R.one_retained_side
  no_cuts_discard := R.no_cuts_discard
  static := fun b => PresentedStaticCapFrontier.ofFrontier (R.staticFrontier b)
  recenter_mark := fun b => (recenterNeck_spec (H := H) (i := i) (parameters := parameters)
    R.recenter R.neck R.delta_le R.order_lower b).1
  recenter_delta := fun b => rfl
  recenter_scale_comparison := fun b => (recenterNeck_spec (H := H) (i := i)
    (parameters := parameters) R.recenter R.neck R.delta_le R.order_lower b).2.2
  recenter_chart := fun b x hx => by
    have hspec := (recenterNeck_spec (H := H) (i := i) (parameters := parameters)
      R.recenter R.neck R.delta_le R.order_lower b).2.1
    change (recenterNeck (H := H) (i := i) (parameters := parameters) R.recenter R.neck
        R.delta_le R.order_lower b).chart x =
      (R.neck b.1.1).chart
        ⟨(x.1.1, (if b.1.2 then (1 : ℝ) else -1) * (1 + x.1.2)), hx⟩
    rw [hspec x]
  recenter_in_buffer := fun b => recenterBuffer (H := H) (i := i) (parameters := parameters)
    R.recenter R.neck R.delta_le R.order_lower b
  old_eq_retained := R.old_eq_retained
  curvature_preserving := R.curvature_preserving
  scalar_preserving := R.scalar_preserving

theorem nonempty_geometricCutoffFrontier_of_reduction
    (h : Nonempty (GeometricCutoffFrontierReduction H i parameters)) :
    Nonempty (GeometricCutoffFrontier H i parameters) :=
  h.map ofReduction

end GeometricCutoffFrontierReduction

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/PresentedStaticCapReduction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/GeometricCutoffGeometryReduction.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Bundle Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

namespace CutCapTopology

variable {M Q D N : Type*} [TopologicalSpace M] [TopologicalSpace Q] [TopologicalSpace D]
  [TopologicalSpace N]

theorem iUnion_range_cap_eq_empty (E : CutCapTopology M Q D N) [IsEmpty E.tubes.Index] :
    (⋃ b : E.tubes.Boundary, Set.range (E.capping.cap b)) = ∅ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
  exact fun b => isEmptyElim b.1

theorem range_coreInclusion_eq_univ (E : CutCapTopology M Q D N) [IsEmpty E.tubes.Index] :
    Set.range E.capping.coreInclusion = Set.univ := by
  have h := E.capping.exhaustive
  rw [iUnion_range_cap_eq_empty E, Set.union_empty] at h
  exact h

theorem exists_notMem_retainedCore (E : CutCapTopology M Q D N) [IsEmpty E.tubes.Index] :
    ∃ x : E.tubes.core, x ∉ E.retainedCore := by
  rcases E.nontrivial with h | h
  · exact isEmptyElim h.some
  · obtain ⟨d⟩ := h
    have hsurj : Function.Surjective fun x : E.tubes.core =>
        E.presentation (E.capping.coreInclusion x) := by
      intro y
      obtain ⟨n, hn⟩ := E.presentation.surjective y
      have hnmem : n ∈ Set.range E.capping.coreInclusion := by
        rw [range_coreInclusion_eq_univ E]
        exact Set.mem_univ n
      obtain ⟨x, hx⟩ := hnmem
      exact ⟨x, by change E.presentation (E.capping.coreInclusion x) = y; rw [hx]; exact hn⟩
    obtain ⟨x, hx⟩ := hsurj (Sum.inr d)
    refine ⟨x, fun hxr => ?_⟩
    obtain ⟨q, hq⟩ := hxr
    exact Sum.inr_ne_inl (hx.symm.trans hq)

end CutCapTopology

variable (H : ObservedHistory.{u}) (i : Fin H.eventCount)

theorem geometricCutoff_no_cuts_discard
    [IsEmpty (H.event i).transition.trace.tubes.Index] :
    ∃ x : (H.event i).transition.trace.tubes.core,
      x ∉ (H.event i).transition.trace.retainedCore :=
  CutCapTopology.exists_notMem_retainedCore (H.event i).transition.trace

namespace MetricCutCapEvent

variable {P Q : OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s)

theorem retainedBoundary_iff_capRetained (b : E.transition.trace.tubes.Boundary) :
    E.RetainedBoundary b ↔ E.transition.trace.capRetained b :=
  (E.transition.trace.capRetained_iff_coreBoundarySphere_mem_retainedCore b).symm

theorem one_retained_side_iff_cap (α : E.transition.trace.tubes.Index) :
    (E.RetainedBoundary (α, true) ↔ ¬ E.RetainedBoundary (α, false)) ↔
      (E.transition.trace.capRetained (α, true) ↔
        E.transition.trace.capDiscarded (α, false)) := by
  rw [retainedBoundary_iff_capRetained, retainedBoundary_iff_capRetained,
    CutCapTopology.capDiscarded_iff_not_capRetained]

end MetricCutCapEvent

def canonicalNominalRadius {ι : Type*} (s : ι → ℝ) (h : Nonempty ι) : ℝ :=
  Real.sqrt ((s (Classical.choice h))⁻¹)

theorem canonicalNominalRadius_pos {ι : Type*} {s : ι → ℝ} (hpos : ∀ a, 0 < s a)
    (h : Nonempty ι) : 0 < canonicalNominalRadius s h :=
  Real.sqrt_pos.2 (inv_pos.2 (hpos _))

theorem canonicalNominalRadius_sq {ι : Type*} {s : ι → ℝ} (hpos : ∀ a, 0 < s a)
    (hconst : ∀ a b, s a = s b) (a : ι) :
    ((canonicalNominalRadius s ⟨a⟩) ^ 2)⁻¹ = s a := by
  have hchoice : s (Classical.choice (⟨a⟩ : Nonempty ι)) = s a := hconst _ _
  have hsq : (canonicalNominalRadius s ⟨a⟩) ^ 2 = (s a)⁻¹ := by
    rw [canonicalNominalRadius, hchoice,
      Real.sq_sqrt (le_of_lt (inv_pos.2 (hpos a)))]
  rw [hsq, inv_inv]

theorem scale_const_of_scale_eq_shape {ι : Type*} {s : ι → ℝ} {r : Nonempty ι → ℝ}
    (h : ∀ α, s α = ((r ⟨α⟩) ^ 2)⁻¹) : ∀ α β, s α = s β := by
  intro α β
  have hp : (⟨α⟩ : Nonempty ι) = ⟨β⟩ := Subsingleton.elim _ _
  rw [h α, h β, hp]

theorem canonicalNominalRadius_eq_of_scale_eq_shape {ι : Type*} {s : ι → ℝ}
    {r : Nonempty ι → ℝ} (hpos : ∀ h, 0 < r h) (h : ∀ α, s α = ((r ⟨α⟩) ^ 2)⁻¹)
    (hh : Nonempty ι) : canonicalNominalRadius s hh = r hh := by
  set α : ι := Classical.choice hh
  have hα : (⟨α⟩ : Nonempty ι) = hh := Subsingleton.elim _ _
  have hs : s α = ((r hh) ^ 2)⁻¹ := by rw [h α, hα]
  have hsq : (r hh) ^ 2 = (s α)⁻¹ := by rw [hs, inv_inv]
  rw [canonicalNominalRadius, ← hsq, Real.sqrt_sq (le_of_lt (hpos hh))]

namespace MetricCutCapEvent

variable {P Q : OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s)

def TubeBandHit (x : E.transition.trace.tubes.core) : Prop :=
  ∃ t : E.transition.trace.tubes.Index, x.1 ∈ E.transition.trace.tubes.tube t ''
    {z : TubeDomain | (-2 : ℝ) < z.2.1 ∧ z.2.1 < 2}

theorem old_eq_retained_of_old_tubeBand
    (h : ∀ x ∈ E.transition.trace.retainedCore, E.TubeBandHit x → x ∈ E.old) :
    E.old = E.transition.trace.retainedCore := by
  refine Set.Subset.antisymm E.old_retained fun x hx => ?_
  by_cases hband : E.TubeBandHit x
  · exact h x hx hband
  · exact E.old_contains_outside x hx fun t ht => hband ⟨t, ht⟩

theorem old_tubeBand_of_old_eq_retained (h : E.old = E.transition.trace.retainedCore) :
    ∀ x ∈ E.transition.trace.retainedCore, E.TubeBandHit x → x ∈ E.old := by
  intro x hx _
  rw [h]
  exact hx

theorem old_eq_retained_of_isEmpty_index [IsEmpty E.transition.trace.tubes.Index] :
    E.old = E.transition.trace.retainedCore :=
  E.old_eq_retained_of_old_tubeBand fun _ _ hb => by
    obtain ⟨t, _⟩ := hb
    exact isEmptyElim t

end MetricCutCapEvent

namespace GeometricCutoffRecord

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  (G : GeometricCutoffRecord H i parameters)

theorem scale_const_of_scale_eq (α β : (H.event i).transition.trace.tubes.Index) :
    (G.neck α).scale = (G.neck β).scale :=
  scale_const_of_scale_eq_shape G.scale_eq α β

theorem nominalRadius_eq_canonical (α : (H.event i).transition.trace.tubes.Index) :
    G.nominalRadius ⟨α⟩ = canonicalNominalRadius (fun γ => (G.neck γ).scale) ⟨α⟩ :=
  (canonicalNominalRadius_eq_of_scale_eq_shape G.nominal_pos G.scale_eq ⟨α⟩).symm

end GeometricCutoffRecord

theorem tube_eq_of_abs_snd_le_two {H : ObservedHistory.{u}} {i : Fin H.eventCount}
    {parameters : CutoffParameters} (G : GeometricCutoffRecord H i parameters)
    (α : (H.event i).transition.trace.tubes.Index) (z : neckBuffer (G.delta α))
    (hz : |(z.1.2)| ≤ 2) :
    ∃ w : TubeDomain, (H.event i).transition.trace.tubes.tube α w = ((G.neck α).chart z).1 := by
  obtain ⟨hz1, hz2⟩ := abs_le.mp hz
  exact ⟨(z.1.1, ⟨z.1.2, hz1, hz2⟩),
    G.tube_eq α (z.1.1, ⟨z.1.2, hz1, hz2⟩) z.2⟩

theorem pairwise_disjoint_chart_range_central {H : ObservedHistory.{u}} {i : Fin H.eventCount}
    {parameters : CutoffParameters} (G : GeometricCutoffRecord H i parameters)
    {α β : (H.event i).transition.trace.tubes.Index} (h : α ≠ β) :
    Disjoint (Set.range fun z : {z : neckBuffer (G.delta α) | |(z.1.2)| ≤ 2} =>
        (G.neck α).chart z)
      (Set.range fun z : {z : neckBuffer (G.delta β) | |(z.1.2)| ≤ 2} =>
        (G.neck β).chart z) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨z, rfl⟩ := hp
  obtain ⟨z', hz'⟩ := hq
  obtain ⟨w, hw⟩ := tube_eq_of_abs_snd_le_two G α z z.2
  obtain ⟨w', hw'⟩ := tube_eq_of_abs_snd_le_two G β z' z'.2
  refine Set.disjoint_left.mp ((H.event i).transition.trace.tubes.disjoint h) ⟨w, hw⟩ ?_
  exact ⟨w', hw'.trans (congrArg Subtype.val hz')⟩

theorem standardNeckCutCap_one_retained_side :
    (∀ z : Sphere 2, standardNeckCutCap.tubes.coreBoundarySphere (PUnit.unit, true) z ∈
        standardNeckCutCap.retainedCore) ↔
      ¬ (∀ z : Sphere 2,
        standardNeckCutCap.tubes.coreBoundarySphere (PUnit.unit, false) z ∈
          standardNeckCutCap.retainedCore) := by
  constructor
  · intro h
    exact absurd (h sphereNorth)
      (standardNeckCutCap_coreBoundarySphere_true_not_mem_retainedCore sphereNorth)
  · intro h
    exact absurd (fun z =>
      standardNeckCutCap_coreBoundarySphere_false_mem_retainedCore z) h

structure GeometricCutoffGeometryFrontier (H : ObservedHistory.{u}) (i : Fin H.eventCount)
    (parameters : CutoffParameters) where
  delta : (H.event i).transition.trace.tubes.Index → ℝ
  delta_le : ∀ α, delta α ≤ parameters.delta (H.time i.succ)
  order : (H.event i).transition.trace.tubes.Index → ℕ
  order_lower : ∀ α, max (parameters.modelOrder + 6)
    (2 * ⌊(delta α)⁻¹⌋₊ + 4) ≤ order α
  neck : ∀ α, NormalizedNeck (H.event i).terminal.metric (delta α) (order α)
  scale_const : ∀ α β, (neck α).scale = (neck β).scale
  nominal_small : ∀ h, canonicalNominalRadius (fun α => (neck α).scale) h <
    (parameters.delta (H.time i.succ))^2 * parameters.neckRadius (H.time i.succ)
  nominal_time : ∀ h, (canonicalNominalRadius (fun α => (neck α).scale) h)^2 ≤
    H.time i.succ
  backward : ∀ α, IncomingBackwardNeck H i (neck α)
    (canonicalNominalRadius (fun α => (neck α).scale) ⟨α⟩)
  singular : (H.event i).incoming.SingularEndpoint
  buffer_disjoint : Pairwise fun α β =>
    Disjoint (Set.range (neck α).chart) (Set.range (neck β).chart)
  tube_eq : ∀ α, ∀ x : TubeDomain, ∀ hx : (x.1, x.2.1) ∈ neckBuffer (delta α),
    (H.event i).transition.trace.tubes.tube α x = ((neck α).chart ⟨(x.1, x.2.1), hx⟩).1
  protected_interior : ∀ x : (H.event i).incoming.terminalRegularOpen,
    metricScalarAt (H.event i).terminal.metric x ≤
      ((parameters.protectedRadius (H.time i.succ)) ^ 2)⁻¹ →
    x.1 ∈ interior (Subtype.val '' (H.event i).transition.trace.retainedCore)
  retained_meets_protected : ∀ c : ConnectedComponents (H.event i).transition.trace.tubes.core,
    (∃ x : (H.event i).transition.trace.tubes.core,
      ConnectedComponents.mk x = c ∧ x ∈ (H.event i).transition.trace.retainedCore) →
    ∃ x : (H.event i).incoming.terminalRegularOpen,
      ∃ hx : x.1 ∈ (H.event i).transition.trace.tubes.core,
        ConnectedComponents.mk ⟨x.1, hx⟩ = c ∧
          metricScalarAt (H.event i).terminal.metric x ≤
            ((parameters.protectedRadius (H.time i.succ)) ^ 2)⁻¹
  one_retained_side : ∀ α,
    (H.event i).RetainedBoundary (α, true) ↔ ¬ (H.event i).RetainedBoundary (α, false)
  old_tube_band : ∀ x ∈ (H.event i).transition.trace.retainedCore,
    MetricCutCapEvent.TubeBandHit (H.event i) x → x ∈ (H.event i).old
  curvature_preserving : ∀ a : ℝ, 0 < a →
    (∀ x : (H.event i).incoming.terminalRegularOpen,
      InFixedHamiltonIveyRegion (H.event i).terminal.metric a x) →
    ∀ x : (H.stage i.succ).Carrier, InFixedHamiltonIveyRegion (H.event i).outputMetric a x
  scalar_preserving : ∀ L : ℝ, L ≤ 0 →
    (∀ x : (H.event i).incoming.terminalRegularOpen,
      L ≤ metricScalarAt (H.event i).terminal.metric x) →
    ∀ x : (H.stage i.succ).Carrier, L ≤ metricScalarAt (H.event i).outputMetric x
  recenter : HasRecenterConstants.{u} parameters
  staticFrontier : ∀ b : (H.event i).RetainedBoundaryIndex,
    PresentedStaticCapFrontier H i parameters.fixed parameters.modelRadius parameters.modelOrder
      parameters.modelAccuracy
      (recenterNeck (H := H) (i := i) (parameters := parameters) recenter neck
        (fun α => delta_le α) (fun α => order_lower α) b) b

namespace GeometricCutoffGeometryFrontier

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}

def toReduction (F : GeometricCutoffGeometryFrontier H i parameters) :
    GeometricCutoffFrontierReduction H i parameters where
  singular := F.singular
  nominalRadius := canonicalNominalRadius fun α => (F.neck α).scale
  nominal_small := fun h => F.nominal_small h
  nominal_time := fun h => F.nominal_time h
  delta := F.delta
  delta_le := F.delta_le
  order := F.order
  order_lower := F.order_lower
  neck := F.neck
  scale_eq := fun α => (canonicalNominalRadius_sq
    (s := fun β => (F.neck β).scale) (fun β => (F.neck β).scale_pos) F.scale_const α).symm
  buffer_disjoint := F.buffer_disjoint
  tube_eq := F.tube_eq
  backward := fun α => F.backward α
  protected_interior := F.protected_interior
  retained_meets_protected := F.retained_meets_protected
  one_retained_side := F.one_retained_side
  no_cuts_discard := fun h => @geometricCutoff_no_cuts_discard H i h
  old_eq_retained := (H.event i).old_eq_retained_of_old_tubeBand F.old_tube_band
  curvature_preserving := F.curvature_preserving
  scalar_preserving := F.scalar_preserving
  recenter := F.recenter
  staticFrontier := F.staticFrontier

def toFrontier (F : GeometricCutoffGeometryFrontier H i parameters) :
    GeometricCutoffFrontier H i parameters :=
  GeometricCutoffFrontierReduction.ofReduction F.toReduction

def ofReduction (R : GeometricCutoffFrontierReduction H i parameters) :
    GeometricCutoffGeometryFrontier H i parameters where
  delta := R.delta
  delta_le := R.delta_le
  order := R.order
  order_lower := R.order_lower
  neck := R.neck
  scale_const := scale_const_of_scale_eq_shape R.scale_eq
  nominal_small := fun h => by
    rw [canonicalNominalRadius_eq_of_scale_eq_shape
      (nominal_pos_of_incomingBackwardNeck R.neck R.backward) R.scale_eq h]
    exact R.nominal_small h
  nominal_time := fun h => by
    rw [canonicalNominalRadius_eq_of_scale_eq_shape
      (nominal_pos_of_incomingBackwardNeck R.neck R.backward) R.scale_eq h]
    exact R.nominal_time h
  backward := fun α => by
    rw [canonicalNominalRadius_eq_of_scale_eq_shape
      (nominal_pos_of_incomingBackwardNeck R.neck R.backward) R.scale_eq ⟨α⟩]
    exact R.backward α
  singular := R.singular
  buffer_disjoint := R.buffer_disjoint
  tube_eq := R.tube_eq
  protected_interior := R.protected_interior
  retained_meets_protected := R.retained_meets_protected
  one_retained_side := R.one_retained_side
  old_tube_band := (H.event i).old_tubeBand_of_old_eq_retained R.old_eq_retained
  curvature_preserving := R.curvature_preserving
  scalar_preserving := R.scalar_preserving
  recenter := R.recenter
  staticFrontier := R.staticFrontier

theorem nonempty_geometricCutoffGeometryFrontier_iff_nonempty_reduction :
    Nonempty (GeometricCutoffGeometryFrontier H i parameters) ↔
      Nonempty (GeometricCutoffFrontierReduction H i parameters) :=
  ⟨fun ⟨F⟩ => ⟨F.toReduction⟩, fun ⟨R⟩ => ⟨ofReduction R⟩⟩

theorem nonempty_geometricCutoffRecord_of_geometryFrontier
    (h : Nonempty (GeometricCutoffGeometryFrontier H i parameters)) :
    Nonempty (GeometricCutoffRecord H i parameters) :=
  h.map fun F => GeometricCutoffRecord.ofFrontier F.toFrontier

end GeometricCutoffGeometryFrontier

namespace GeometricCutoffRecord

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {p : CutoffParameters}

def ofEmptyIndex [hindex : IsEmpty (H.event i).transition.trace.tubes.Index]
    (hsingular : (H.event i).incoming.SingularEndpoint)
    (hprotected : ∀ x : (H.event i).incoming.terminalRegularOpen,
      metricScalarAt (H.event i).terminal.metric x ≤ ((p.protectedRadius (H.time i.succ)) ^ 2)⁻¹ →
      x.val ∈ interior (Subtype.val '' (H.event i).transition.trace.retainedCore))
    (hmeets : ∀ c : ConnectedComponents (H.event i).transition.trace.tubes.core,
      (∃ x : (H.event i).transition.trace.tubes.core,
        ConnectedComponents.mk x = c ∧ x ∈ (H.event i).transition.trace.retainedCore) →
      ∃ x : (H.event i).incoming.terminalRegularOpen,
        ∃ hx : x.val ∈ (H.event i).transition.trace.tubes.core,
          ConnectedComponents.mk ⟨x.val, hx⟩ = c ∧
            metricScalarAt (H.event i).terminal.metric x ≤
              ((p.protectedRadius (H.time i.succ)) ^ 2)⁻¹)
    (hcurvature : ∀ a : ℝ, 0 < a →
      (∀ x : (H.event i).incoming.terminalRegularOpen,
        InFixedHamiltonIveyRegion (H.event i).terminal.metric a x) →
      ∀ x : (H.stage i.succ).Carrier, InFixedHamiltonIveyRegion (H.event i).outputMetric a x)
    (hscalar : ∀ L : ℝ, L ≤ 0 →
      (∀ x : (H.event i).incoming.terminalRegularOpen,
        L ≤ metricScalarAt (H.event i).terminal.metric x) →
      ∀ x : (H.stage i.succ).Carrier, L ≤ metricScalarAt (H.event i).outputMetric x) :
    GeometricCutoffRecord H i p where
  singular := hsingular
  nominalRadius := fun h => (h.elim hindex.false).elim
  nominal_pos := fun h => (h.elim hindex.false).elim
  nominal_small := fun h => (h.elim hindex.false).elim
  nominal_time := fun h => (h.elim hindex.false).elim
  delta := fun α => isEmptyElim α
  delta_pos := fun α => isEmptyElim α
  delta_le := fun α => isEmptyElim α
  order := fun α => isEmptyElim α
  order_lower := fun α => isEmptyElim α
  neck := fun α => isEmptyElim α
  scale_eq := fun α => isEmptyElim α
  buffer_disjoint := fun α => isEmptyElim α
  tube_eq := fun α => isEmptyElim α
  tube_in_buffer := fun α => isEmptyElim α
  backward := fun α => isEmptyElim α
  retained_terminal := retained_terminal_of_old_eq_retained (H.event i)
    (H.event i).old_eq_retained_of_isEmpty_index
  protected_interior := hprotected
  retained_meets_protected := hmeets
  one_retained_side := fun α => isEmptyElim α
  no_cuts_discard := fun _ => geometricCutoff_no_cuts_discard H i
  static := fun b => isEmptyElim b.val.1
  recenter_scale := fun b => isEmptyElim b.val.1
  recenter_mark := fun b => isEmptyElim b.val.1
  recenter_delta := fun b => isEmptyElim b.val.1
  recenter_scale_comparison := fun b => isEmptyElim b.val.1
  recenter_chart := fun b => isEmptyElim b.val.1
  recenter_in_buffer := fun b => isEmptyElim b.val.1
  old_eq_retained := (H.event i).old_eq_retained_of_isEmpty_index
  curvature_preserving := hcurvature
  scalar_preserving := hscalar

end GeometricCutoffRecord

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/GeometricCutoffGeometryReduction.lean ======
