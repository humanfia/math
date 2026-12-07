-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/CoOrientedNeckChainReflection.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/EndNeckContractReduction.lean, DifferentialGeometry/Geometry/Metric/Distance/ConnectedLevel.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/HornCylinderEscape.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/HornEndpointRadius.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CylinderCoOrientationReduction
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckAxialReflection
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Contract.EndNeckFields
import Mathlib.Topology.Order.IntermediateValue
import Submission.DG.Geometry.Comparison.Distance.Continuity
import Submission.DG.Geometry.Metric.Distance.Ball
import Submission.DG.Geometry.Metric.Distance.CompactImage
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Contract.HornNeckCoordinates
import Submission.DG.Topology.SphereSeparation.ComplementPair

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/CoOrientedNeckChainReflection.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := M) D} {eps t : ℝ} {x : M}

section MapDistinctness

omit [T2Space M] [SigmaCompactSpace M] in
theorem StrongNeck.map_cast {y : M} (h : y = x) (nk : StrongNeck S eps x t) :
    (h ▸ nk).map = nk.map := by
  cases h
  rfl

omit [T2Space M] [SigmaCompactSpace M] in
theorem StrongNeck.one_lt_inv_eps (nk : StrongNeck S eps x t) : (1 : ℝ) < eps⁻¹ := by
  have h : (1 / 11 : ℝ)⁻¹ < eps⁻¹ :=
    (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 1 / 11) nk.eps_pos).2 nk.eps_small
  norm_num at h
  linarith

omit [T2Space M] [SigmaCompactSpace M] in
theorem StrongNeck.mem_source_of_abs_lt_inv (nk : StrongNeck S eps x t) {a : ℝ}
    (ha : |a| < eps⁻¹) : (nk.center, a) ∈ nk.map.source := by
  refine nk.domain ⟨trivial, ?_⟩
  rwa [abs_lt] at ha

omit [T2Space M] [SigmaCompactSpace M] in
theorem StrongNeck.axialReflection_map_ne (nk : StrongNeck S eps x t) :
    nk.axialReflection.map ≠ nk.map := by
  intro h
  have hsrc : (nk.center, (1 : ℝ)) ∈ nk.map.source :=
    nk.mem_source_of_abs_lt_inv (by rw [abs_one]; exact nk.one_lt_inv_eps)
  have hsrc' : (nk.center, (-1 : ℝ)) ∈ nk.map.source :=
    nk.mem_source_of_abs_lt_inv (by rw [abs_neg, abs_one]; exact nk.one_lt_inv_eps)
  have hkey : nk.map (nk.center, (-1 : ℝ)) = nk.map (nk.center, (1 : ℝ)) := by
    have hpt : nk.axialReflection.map (nk.center, (1 : ℝ)) = nk.map (nk.center, (1 : ℝ)) := by
      rw [h]
    rwa [StrongNeck.axialReflection_map, PartialDiffeomorph.trans_apply,
      cylinderAxialReflection_apply] at hpt
  have hinj : (nk.center, (-1 : ℝ)) = (nk.center, (1 : ℝ)) := by
    have h2 : nk.map.invFun (nk.map (nk.center, (-1 : ℝ))) =
        nk.map.invFun (nk.map (nk.center, (1 : ℝ))) := by rw [hkey]
    rw [nk.map.left_inv' hsrc', nk.map.left_inv' hsrc] at h2
    exact h2
  have : (-1 : ℝ) = 1 := congrArg Prod.snd hinj
  norm_num at this

end MapDistinctness

section ReflectionObstruction

omit [T2Space M] [SigmaCompactSpace M] in
theorem not_cylinderCoOriented_of_map_eq_axialReflection (nk : StrongNeck S eps x t)
    {Ψ : PartialDiffeomorph IC IC Cylinder Cylinder ∞}
    (h : nk.axialReflection.map = Ψ.trans nk.map) : ¬ CylinderCoOriented Ψ := by
  have hsource : (nk.axialReflection.map).source = (Ψ.trans nk.map).source :=
    congrArg (fun Φ : PartialDiffeomorph IC I3 Cylinder M ∞ => Φ.source) h
  have hmap : Ψ.trans nk.map = cylinderAxialReflection.trans nk.map := by
    rw [← h, StrongNeck.axialReflection_map]
  have hfun : ∀ z : Cylinder, nk.map (Ψ z) = nk.map (cylinderAxialReflection z) := by
    intro z
    have hpt : (Ψ.trans nk.map) z = (cylinderAxialReflection.trans nk.map) z := by rw [hmap]
    rwa [PartialDiffeomorph.trans_apply, PartialDiffeomorph.trans_apply] at hpt
  have hsrc0 : (nk.center, (0 : ℝ)) ∈ (nk.axialReflection.map).source :=
    nk.axialReflection.mem_source_of_abs_lt_inv (by rw [abs_zero]; exact inv_pos.mpr nk.eps_pos)
  have hwin : {a : ℝ | (nk.center, a) ∈ (nk.axialReflection.map).source} ∈ 𝓝 (0 : ℝ) :=
    (nk.axialReflection.map.open_source.preimage (Continuous.prodMk_right nk.center)).mem_nhds
      hsrc0
  have h0mem : (0 : ℝ) ∈ Set.Ioo (-eps⁻¹) eps⁻¹ :=
    ⟨by linarith [inv_pos.mpr nk.eps_pos], inv_pos.mpr nk.eps_pos⟩
  have hev : ∀ᶠ a in 𝓝 (0 : ℝ),
      Ψ (nk.center, a) = cylinderAxialReflection (nk.center, a) := by
    refine Filter.eventually_of_mem (Filter.inter_mem hwin (isOpen_Ioo.mem_nhds h0mem))
      fun a ha => ?_
    obtain ⟨hsrc, haIoo⟩ := ha
    have hsource_pt : (nk.center, a) ∈ (Ψ.trans nk.map).source := hsource ▸ hsrc
    rw [PartialDiffeomorph.trans_source] at hsource_pt
    obtain ⟨_, htarget⟩ := hsource_pt
    have hrefl : cylinderAxialReflection (nk.center, a) ∈ nk.map.source := by
      rw [cylinderAxialReflection_apply]
      have h1 := nk.one_lt_inv_eps
      refine nk.domain ⟨trivial, ?_⟩
      constructor <;> linarith [haIoo.1, haIoo.2, h1]
    have h3 := nk.map.left_inv' htarget
    have h4 := nk.map.left_inv' hrefl
    rw [hfun (nk.center, a)] at h3
    exact h3.symm.trans h4
  have hmem : (nk.center, (0 : ℝ)) ∈ Ψ.source := by
    have hpt : (nk.center, (0 : ℝ)) ∈ (Ψ.trans nk.map).source := hsource ▸ hsrc0
    rw [PartialDiffeomorph.trans_source] at hpt
    exact hpt.1
  exact not_cylinderCoOriented_of_eventuallyEq_axialReflection hmem hev

end ReflectionObstruction

section PositiveInstance

omit [T2Space M] [SigmaCompactSpace M] in
theorem StrongNeck.axialReflection_map_symm_apply (nk : StrongNeck S eps x t) {w : M}
    (hw : w ∈ nk.map.target) :
    nk.axialReflection.map.symm w = cylinderAxialReflection.symm (nk.map.symm w) := by
  have hsrc : nk.map.symm w ∈ nk.map.source := nk.map.map_target' hw
  rw [StrongNeck.axialReflection_map]
  conv_lhs => rw [← nk.map.right_inv' hw]
  exact PartialDiffeomorph.trans_symm_apply cylinderAxialReflection nk.map hsrc

omit [T2Space M] [SigmaCompactSpace M] in
theorem StrongNeck.axialReflection_transition_axial_fderiv_flip {nk₀ nk₁ : StrongNeck S eps x t}
    {z : Cylinder} (hz : z ∈ nk₀.map.source) (hzt : nk₀.map z ∈ nk₁.map.target) :
    fderiv ℝ (fun a : ℝ => (nk₁.axialReflection.map.symm (nk₀.map (z.1, a))).2) z.2 1 =
      -fderiv ℝ (fun a : ℝ => (nk₁.map.symm (nk₀.map (z.1, a))).2) z.2 1 := by
  have hpre : {a : ℝ | nk₀.map (z.1, a) ∈ nk₁.map.target} ∈ 𝓝 z.2 := by
    have hcurve : ContinuousAt (fun a : ℝ => (z.1, a)) z.2 :=
      (Continuous.prodMk_right z.1).continuousAt
    have hmap : ContinuousAt (nk₀.map : Cylinder → M) (z.1, z.2) :=
      nk₀.map.contMDiffOn_toFun.continuousOn.continuousAt
        (nk₀.map.open_source.mem_nhds hz)
    exact (hmap.comp hcurve).preimage_mem_nhds (nk₁.map.open_target.mem_nhds hzt)
  have hev : (fun a : ℝ => (nk₁.axialReflection.map.symm (nk₀.map (z.1, a))).2) =ᶠ[𝓝 z.2]
      fun a : ℝ => -(nk₁.map.symm (nk₀.map (z.1, a))).2 := by
    refine Filter.eventually_of_mem hpre fun a ha => ?_
    simp only [StrongNeck.axialReflection_map_symm_apply nk₁ ha, cylinderAxialReflection_symm_apply]
  have hval : (fderiv ℝ (fun a : ℝ => -(nk₁.map.symm (nk₀.map (z.1, a))).2) z.2) 1 =
      -(fderiv ℝ (fun a : ℝ => (nk₁.map.symm (nk₀.map (z.1, a))).2) z.2) 1 := by
    have hfun : (fun a : ℝ => -(nk₁.map.symm (nk₀.map (z.1, a))).2) =
        -(fun a : ℝ => (nk₁.map.symm (nk₀.map (z.1, a))).2) := by
      funext a
      rfl
    rw [hfun, fderiv_neg, neg_apply]
  rw [hev.fderiv_eq, hval]

omit [T2Space M] [SigmaCompactSpace M] in
theorem StrongNeck.transition_axial_fderiv_eq_one_of_map_eq {nk₀ nk₁ : StrongNeck S eps x t}
    (h : nk₁.map = nk₀.map) {z : Cylinder} (hz : z ∈ nk₀.map.source) :
    fderiv ℝ (fun a : ℝ => (nk₁.map.symm (nk₀.map (z.1, a))).2) z.2 1 = 1 := by
  have h' : nk₁.map = cylinderIdentity.trans nk₀.map := by
    rw [cylinderIdentity_trans]
    exact h
  rw [PartialDiffeomorph.trans_symm_axial_fderiv (Φ := nk₀.map) (Ψ := nk₁.map) h' hz]
  have hfun : (fun a : ℝ => (cylinderIdentity.symm (z.1, a)).2) = fun a : ℝ => a := by
    funext a
    rfl
  rw [hfun]
  simp

end PositiveInstance

section ChainObstruction

omit [T2Space M] [SigmaCompactSpace M] in
theorem CoOrientedNeckChain.not_necks_eq_axialReflection {V : Set M}
    (c : CoOrientedNeckChain S eps t V) {i j : Fin c.count} (hij : j.val = i.val + 1)
    (hc : c.centers j = c.centers i) :
    c.necks j ≠ hc ▸ (c.necks i).axialReflection := by
  intro h
  have hmap : (c.necks j).map = ((c.necks i).axialReflection).map := by
    rw [h, StrongNeck.map_cast hc]
  have hkey : ((c.necks i).axialReflection).map =
      (c.reparam i j hij).trans (c.necks i).map := by
    rw [← hmap, c.reparam_map i j hij]
  exact (not_cylinderCoOriented_of_map_eq_axialReflection (c.necks i) hkey)
    (c.reparam_cooriented i j hij)

end ChainObstruction

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/CoOrientedNeckChainReflection.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/EndNeckContractReduction.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

def cylinderAxialReflectionShift (c : ℝ) : PartialDiffeomorph IC IC Cylinder Cylinder ∞ :=
  cylinderAxialReflection.trans (cylinderAxialShift c)

theorem cylinderAxialReflectionShift_source (c : ℝ) :
    (cylinderAxialReflectionShift c).source = Set.univ := by
  rw [cylinderAxialReflectionShift, PartialDiffeomorph.trans_source]
  simp [cylinderAxialReflection, cylinderAxialShift]

@[simp]
theorem cylinderAxialReflectionShift_apply (c : ℝ) (y : Cylinder) :
    cylinderAxialReflectionShift c y = (y.1, c - y.2) := by
  rw [cylinderAxialReflectionShift, PartialDiffeomorph.trans_apply,
    cylinderAxialReflection_apply]
  simp only [cylinderAxialShift, sub_eq_add_neg, add_comm]

theorem cylinderAxialReflectionShift_symm_apply (c : ℝ) (y : Cylinder) :
    (cylinderAxialReflectionShift c).symm y = (y.1, c - y.2) := by
  have hy : (y.1, y.2 - c) ∈ (cylinderAxialShift c).source := trivial
  have h := PartialDiffeomorph.trans_symm_apply cylinderAxialReflection
    (cylinderAxialShift c) hy
  have hshift : (cylinderAxialShift c) (y.1, y.2 - c) = y := by
    apply Prod.ext
    · rfl
    · simp only [cylinderAxialShift]
      ring
  have hrefl : cylinderAxialReflection.symm (y.1, y.2 - c) = (y.1, c - y.2) := by
    rw [cylinderAxialReflection_symm_apply]
    apply Prod.ext
    · rfl
    · ring
  rw [hshift, hrefl] at h
  simpa [cylinderAxialReflectionShift] using h

theorem cylinderAxialReflectionShift_fiberPreserving (c : ℝ) :
    CylinderFiberPreserving (cylinderAxialReflectionShift c) := by
  intro y a
  rw [cylinderAxialReflectionShift_apply, cylinderAxialReflectionShift_apply]

theorem cylinderAxialReflectionShift_symm_fiberPreserving (c : ℝ) :
    CylinderFiberPreserving (cylinderAxialReflectionShift c).symm := by
  intro y a
  rw [cylinderAxialReflectionShift_symm_apply, cylinderAxialReflectionShift_symm_apply]

theorem cylinderAxialReflectionShift_axial_fderiv (c : ℝ) (y : Cylinder) :
    fderiv ℝ (fun a : ℝ => (cylinderAxialReflectionShift c (y.1, a)).2) y.2 1 = -1 := by
  have h : (fun a : ℝ => (cylinderAxialReflectionShift c (y.1, a)).2) = fun a : ℝ => c - a := by
    funext a
    rw [cylinderAxialReflectionShift_apply]
  rw [h]
  simp

theorem not_cylinderAxiallyIncreasing_cylinderAxialReflectionShift (c : ℝ) :
    ¬ CylinderAxiallyIncreasing (cylinderAxialReflectionShift c) := by
  intro h
  have hpos := h (DifferentialGeometry.Topology.sphereTwoNorth, (0 : ℝ))
    (by rw [cylinderAxialReflectionShift_source]; exact Set.mem_univ _)
  rw [cylinderAxialReflectionShift_axial_fderiv] at hpos
  norm_num at hpos

theorem not_cylinderCoOriented_cylinderAxialReflectionShift (c : ℝ) :
    ¬ CylinderCoOriented (cylinderAxialReflectionShift c) :=
  fun h => not_cylinderAxiallyIncreasing_cylinderAxialReflectionShift c h.2.2

theorem cylinderAxialReflectionShift_trans_reflection_apply (c : ℝ) (y : Cylinder) :
    (cylinderAxialReflectionShift c).trans cylinderAxialReflection y =
      cylinderAxialShift (-c) y := by
  rw [PartialDiffeomorph.trans_apply, cylinderAxialReflectionShift_apply,
    cylinderAxialReflection_apply]
  apply Prod.ext
  · rfl
  · simp only [cylinderAxialShift]
    ring

theorem cylinderAxialReflectionShift_zero (y : Cylinder) :
    cylinderAxialReflectionShift 0 y = cylinderAxialReflection y := by
  rw [cylinderAxialReflectionShift_apply, cylinderAxialReflection_apply]
  simp


end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open DifferentialGeometry.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

universe u

variable {D : OneStepIncoming.{u}}

private theorem not_isCompact_Ici_zero : ¬ IsCompact (Set.Ici (0 : ℝ)) := by
  intro h
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp (Metric.isCompact_iff_isClosed_bounded.mp h).2
  have h1 : |C| + 1 ≤ C := by
    have h2 := hC (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (by positivity : (0 : ℝ) ≤ |C| + 1))
    have h3 : dist (0 : ℝ) (|C| + 1) = |C| + 1 := by
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    rwa [h3] at h2
  have hCnonneg : 0 ≤ C := by linarith [abs_nonneg C]
  rw [abs_of_nonneg hCnonneg] at h1
  linarith

theorem not_isCompact_univ_halfNeckCylinder : ¬ IsCompact (Set.univ : Set HalfNeckCylinder) := by
  intro h
  have himage : IsCompact (Set.range fun p : HalfNeckCylinder => p.1.2) := by
    simpa [Set.image_univ] using h.image continuous_subtype_val.snd
  have hrange : Set.range (fun p : HalfNeckCylinder => p.1.2) = Set.Ici (0 : ℝ) := by
    ext t
    constructor
    · rintro ⟨p, rfl⟩
      exact p.2
    · intro ht
      exact ⟨⟨(DifferentialGeometry.Topology.sphereTwoNorth, t), ht⟩, rfl⟩
  rw [hrange] at himage
  exact not_isCompact_Ici_zero himage

theorem TerminalCorePresentation.horn_range_not_isCompact {ε Λ : ℝ}
    (P : TerminalCorePresentation D ε Λ)
    (c : ConnectedComponents ↥D.slab.terminalRegularOpen) (e : P.hornIndex c) :
    ¬ IsCompact (Set.range fun p : HalfNeckCylinder => P.horn c e p.1) := by
  intro hcomp
  have hpre := (P.horn_proper c e).isCompact_preimage hcomp
  rw [Set.preimage_range] at hpre
  exact not_isCompact_univ_halfNeckCylinder hpre

theorem AdaptedHistoricalNeck.chart_apply_reflectionShift
    {horn : NeckCylinder → ↥D.slab.terminalRegularOpen} {d h : ℝ} {k : ℕ}
    (A : AdaptedHistoricalNeck D horn d h k) (p : neckBuffer d) :
    A.chart (cylinderAxialReflectionShift A.shift p.1) = A.neck.chart p := by
  rw [cylinderAxialReflectionShift_apply]
  exact A.chart_eq_neck p

theorem TerminalCorePresentation.component_eq_empty_of_forall_not_low {ε Λ : ℝ}
    (P : TerminalCorePresentation D ε Λ)
    (h : ∀ x : ↥D.slab.terminalRegularOpen,
      ¬ metricScalarAt D.terminal.metric x ≤ (P.coreRadius ^ 2)⁻¹) :
    P.component = ∅ := by
  ext c
  constructor
  · intro hc
    obtain ⟨x, -, hx⟩ := (P.component_iff_meets_low c).mp hc
    exact absurd hx (h x)
  · intro hc
    exact hc.elim

theorem TerminalCorePresentation.core_eq_componentSet_of_isEmpty_hornIndex {ε Λ : ℝ}
    (P : TerminalCorePresentation D ε Λ)
    {c : ConnectedComponents ↥D.slab.terminalRegularOpen} (hc : c ∈ P.component)
    (h : IsEmpty (P.hornIndex c)) :
    P.core c = {x : ↥D.slab.terminalRegularOpen | ConnectedComponents.mk x = c} := by
  rw [P.horn_covers_component c hc, Set.iUnion_of_empty, Set.union_empty]

theorem TerminalCorePresentation.core_eq_componentSet_or_hornIndex_nonempty {ε Λ : ℝ}
    (P : TerminalCorePresentation D ε Λ)
    {c : ConnectedComponents ↥D.slab.terminalRegularOpen} (hc : c ∈ P.component) :
    P.core c = {x : ↥D.slab.terminalRegularOpen | ConnectedComponents.mk x = c} ∨
      Nonempty (P.hornIndex c) := by
  by_cases h : Nonempty (P.hornIndex c)
  · exact Or.inr h
  · exact Or.inl (P.core_eq_componentSet_of_isEmpty_hornIndex hc ⟨fun a => h ⟨a⟩⟩)

theorem TerminalCorePresentation.coreRadius_inv_sq_lt_scalar_of_not_mem_core {ε Λ : ℝ}
    (P : TerminalCorePresentation D ε Λ)
    {c : ConnectedComponents ↥D.slab.terminalRegularOpen} (hc : c ∈ P.component)
    {x : ↥D.slab.terminalRegularOpen} (hxc : ConnectedComponents.mk x = c)
    (hx : x ∉ P.core c) :
    (P.coreRadius ^ 2)⁻¹ < metricScalarAt D.terminal.metric x := by
  apply lt_of_not_ge
  intro h
  exact hx (interior_subset (P.low_mem_interior_core c hc x hxc h))

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/EndNeckContractReduction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Distance/ConnectedLevel.lean ======
section


set_option autoImplicit false
noncomputable section

open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Riemannian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem exists_riemannianEDistOf_eq_of_isPreconnected_of_closure
    (g : SmoothRiemannianMetric I M) (p : M) {U : Set M} (hU : IsPreconnected U)
    {a b : M} (ha : a ∈ closure U) (hb : b ∈ U) {R : ℝ}
    (hnear : riemannianEDistOf g p a < ENNReal.ofReal R)
    (hfar : ENNReal.ofReal R ≤ riemannianEDistOf g p b) :
    ∃ z ∈ U, riemannianEDistOf g p z = ENNReal.ofReal R := by
  have hcont : Continuous (fun z => riemannianEDistOf g p z) := continuous_riemannianEDist g p
  have hnhds : {z | riemannianEDistOf g p z < ENNReal.ofReal R} ∈ 𝓝 a :=
    (isOpen_lt hcont continuous_const).mem_nhds hnear
  obtain ⟨a', ha'near, ha'U⟩ := mem_closure_iff_nhds.mp ha _ hnhds
  exact hU.intermediate_value ha'U hb hcont.continuousOn ⟨ha'near.le, hfar⟩

end DifferentialGeometry.Geometry.Riemannian
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Distance/ConnectedLevel.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/HornCylinderEscape.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Function Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

variable {D : OneStepIncoming.{u}}

theorem halfNeckCylinder_eq_prod :
    (Set.univ ×ˢ Set.Ici (0 : ℝ) : Set NeckCylinder) = {x : NeckCylinder | 0 ≤ x.2} := by
  ext x
  simp

theorem TerminalCorePresentation.continuousOn_horn {ε Λ : ℝ}
    (P : TerminalCorePresentation D ε Λ)
    (c : ConnectedComponents ↥D.slab.terminalRegularOpen) (e : P.hornIndex c) :
    ContinuousOn (fun x : NeckCylinder => P.horn c e x) {x : NeckCylinder | 0 ≤ x.2} := by
  have h := (P.horn_smooth c e).continuousOn
  rwa [halfNeckCylinder_eq_prod] at h

theorem TerminalCorePresentation.continuousOn_horn_scalar {ε Λ : ℝ}
    (P : TerminalCorePresentation D ε Λ)
    (c : ConnectedComponents ↥D.slab.terminalRegularOpen) (e : P.hornIndex c) :
    ContinuousOn (fun x : NeckCylinder => metricScalarAt D.terminal.metric (P.horn c e x))
      {x : NeckCylinder | 0 ≤ x.2} :=
  (metricScalar_smooth D.terminal.metric).continuous.comp_continuousOn
    (P.continuousOn_horn c e)

theorem isCompact_neckCylinder_slab (U : ℝ) :
    IsCompact {x : NeckCylinder | 0 ≤ x.2 ∧ x.2 ≤ U} := by
  have h : IsCompact ((Set.univ : Set (Sphere 2)) ×ˢ Set.Icc (0 : ℝ) U) :=
    isCompact_univ.prod isCompact_Icc
  have hset : ((Set.univ : Set (Sphere 2)) ×ˢ Set.Icc (0 : ℝ) U) =
      {x : NeckCylinder | 0 ≤ x.2 ∧ x.2 ≤ U} := by
    ext x
    simp
  rwa [hset] at h

theorem tendsto_axial_of_tendsto_scalar_atTop {ε Λ : ℝ}
    (P : TerminalCorePresentation D ε Λ)
    (c : ConnectedComponents ↥D.slab.terminalRegularOpen) (e : P.hornIndex c)
    (f : ℕ → NeckCylinder) (hf : ∀ n, 0 ≤ (f n).2)
    (hR : Tendsto (fun n => metricScalarAt D.terminal.metric (P.horn c e (f n))) atTop atTop) :
    Tendsto (fun n => (f n).2) atTop atTop := by
  rw [tendsto_atTop_atTop] at hR ⊢
  intro U
  have hcont : ContinuousOn
      (fun x : NeckCylinder => metricScalarAt D.terminal.metric (P.horn c e x))
      {x : NeckCylinder | 0 ≤ x.2 ∧ x.2 ≤ U} :=
    (P.continuousOn_horn_scalar c e).mono (fun x hx => hx.1)
  have hbd : BddAbove ((fun x : NeckCylinder =>
      metricScalarAt D.terminal.metric (P.horn c e x)) ''
        {x : NeckCylinder | 0 ≤ x.2 ∧ x.2 ≤ U}) :=
    (isCompact_neckCylinder_slab U).bddAbove_image hcont
  obtain ⟨B, hB⟩ := hbd
  obtain ⟨i, hi⟩ := hR (B + 1)
  refine ⟨i, fun n hn => ?_⟩
  have hbig : B + 1 ≤ metricScalarAt D.terminal.metric (P.horn c e (f n)) := hi n hn
  by_contra hlt
  have hmem : f n ∈ {x : NeckCylinder | 0 ≤ x.2 ∧ x.2 ≤ U} :=
    ⟨hf n, le_of_lt (not_le.mp hlt)⟩
  have hle : metricScalarAt D.terminal.metric (P.horn c e (f n)) ≤ B :=
    hB (Set.mem_image_of_mem _ hmem)
  linarith

theorem TerminalCorePresentation.tendsto_axial_of_tendsto_scalar_atTop {ε Λ : ℝ}
    (P : TerminalCorePresentation D ε Λ)
    (c : ConnectedComponents ↥D.slab.terminalRegularOpen) (e : P.hornIndex c)
    (p : ℕ → HalfNeckCylinder)
    (hR : Tendsto (fun n : ℕ => metricScalarAt D.terminal.metric (P.horn c e (p n).1)) atTop atTop) :
    Tendsto (fun n : ℕ => (p n).1.2) atTop atTop :=
  DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.tendsto_axial_of_tendsto_scalar_atTop
    P c e (fun n : ℕ => (p n).1) (fun n : ℕ => (p n).2) hR

theorem TerminalCorePresentation.exists_horn_scalar_gt {ε Λ : ℝ}
    (P : TerminalCorePresentation D ε Λ)
    (c : ConnectedComponents ↥D.slab.terminalRegularOpen) (e : P.hornIndex c) (B : ℝ) :
    ∃ p : HalfNeckCylinder, B < metricScalarAt D.terminal.metric (P.horn c e p.1) := by
  obtain ⟨uL, hu⟩ := P.horn_scalar_diverges c e B
  refine ⟨⟨(DifferentialGeometry.Topology.sphereTwoNorth, max uL 0 + 1), ?_⟩, ?_⟩
  · exact le_trans (le_max_right uL 0) (le_add_of_nonneg_right zero_le_one)
  · exact hu _ _ (le_trans (le_max_left uL 0) (le_add_of_nonneg_right zero_le_one))

theorem not_tendsto_scalar_atTop_of_axial_bounded {ε Λ : ℝ}
    (P : TerminalCorePresentation D ε Λ)
    (c : ConnectedComponents ↥D.slab.terminalRegularOpen) (e : P.hornIndex c)
    (f : ℕ → NeckCylinder) (hf_nonneg : ∀ n, 0 ≤ (f n).2) (U : ℝ)
    (hf_le : ∀ n, (f n).2 ≤ U) :
    ¬ Tendsto (fun n => metricScalarAt D.terminal.metric (P.horn c e (f n))) atTop atTop := by
  intro hR
  have hcont : ContinuousOn
      (fun x : NeckCylinder => metricScalarAt D.terminal.metric (P.horn c e x))
      {x : NeckCylinder | 0 ≤ x.2 ∧ x.2 ≤ U} :=
    (P.continuousOn_horn_scalar c e).mono (fun x hx => hx.1)
  obtain ⟨B, hB⟩ := (isCompact_neckCylinder_slab U).bddAbove_image hcont
  obtain ⟨i, hi⟩ := tendsto_atTop_atTop.mp hR (B + 1)
  have hmem : f i ∈ {x : NeckCylinder | 0 ≤ x.2 ∧ x.2 ≤ U} := ⟨hf_nonneg i, hf_le i⟩
  have hle : metricScalarAt D.terminal.metric (P.horn c e (f i)) ≤ B :=
    hB (Set.mem_image_of_mem _ hmem)
  linarith [hi i le_rfl]

theorem TerminalCorePresentation.not_bddAbove_horn_scalar {ε Λ : ℝ}
    (P : TerminalCorePresentation D ε Λ)
    (c : ConnectedComponents ↥D.slab.terminalRegularOpen) (e : P.hornIndex c) :
    ¬ BddAbove (Set.range fun p : HalfNeckCylinder =>
      metricScalarAt D.terminal.metric (P.horn c e p.1)) := by
  intro h
  obtain ⟨B, hB⟩ := h
  obtain ⟨p, hp⟩ := P.exists_horn_scalar_gt c e B
  exact absurd (hB ⟨p, rfl⟩) (not_le.mpr hp)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

set_option autoImplicit false
noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.TerminalCorePresentation

universe u
variable {D : OneStepIncoming.{u}} {eps Lambda : ℝ} (P : TerminalCorePresentation D eps Lambda)

theorem exists_horn_point_outside_compact
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c)
    (K : Set D.slab.terminalRegularOpen) (hK : IsCompact K) (y : Sphere 2) (T : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ T < t ∧ P.horn c e (y, t) ∉ K := by
  have hpre : IsCompact ((fun p : HalfNeckCylinder => P.horn c e p.val) ⁻¹' K) :=
    (P.horn_proper c e).isCompact_preimage hK
  obtain ⟨B, hB⟩ := hpre.bddAbove_image continuous_subtype_val.snd.continuousOn
  let t := max (max B T) 0 + 1
  have ht : 0 ≤ t := by dsimp only [t]; linarith [le_max_right (max B T) 0]
  have hBt : B < t := by
    dsimp only [t]
    linarith [le_max_left B T, le_max_left (max B T) 0]
  have hTt : T < t := by
    dsimp only [t]
    linarith [le_max_right B T, le_max_left (max B T) 0]
  refine ⟨t, ht, hTt, ?_⟩
  intro hmem
  exact hBt.not_ge (hB ⟨⟨(y, t), ht⟩, hmem, rfl⟩)

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_horn_point_distance_gt_of_isCompact_closedBall
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c)
    (y : Sphere 2) {s : ℝ} (hs : 0 ≤ s) (R T : ℝ)
    (hcompact : IsCompact (riemannianClosedBallOf D.terminal.metric (P.horn c e (y, s)) R)) :
    ∃ t : ℝ, 0 ≤ t ∧ T < t ∧
      ENNReal.ofReal R < riemannianEDistOf D.terminal.metric
        (P.horn c e (y, s)) (P.horn c e (y, t)) ∧
      riemannianEDistOf D.terminal.metric (P.horn c e (y, s)) (P.horn c e (y, t)) ≠ ⊤ := by
  obtain ⟨t, ht, hT, hout⟩ := P.exists_horn_point_outside_compact c e _ hcompact y T
  refine ⟨t, ht, hT, lt_of_not_ge hout, ?_⟩
  let : RiemannianBundle (fun x : D.slab.terminalRegularOpen => TangentSpace ThreeModel x) :=
    ⟨D.terminal.metric.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle ThreeSpace
      (fun x : D.slab.terminalRegularOpen => TangentSpace ThreeModel x) :=
    ⟨D.terminal.metric.inner, D.terminal.metric.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace D.slab.terminalRegularOpen :=
    PseudoEMetricSpace.ofRiemannianMetric ThreeModel D.slab.terminalRegularOpen
  let f : ℝ≥0 → D.slab.terminalRegularOpen := fun u => P.horn c e (y, u)
  have hf : Continuous f :=
    (P.horn_proper c e).continuous.comp
      ((continuous_const.prodMk NNReal.continuous_coe).subtype_mk (fun u => u.property))
  exact (EMetric.edist_lt_top_of_continuous_of_preconnected hf ⟨s, hs⟩ ⟨t, ht⟩).ne

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.TerminalCorePresentation
end
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/HornCylinderEscape.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/HornEndpointRadius.lean ======
section


set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.TerminalCorePresentation

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Topology.SphereSeparation

universe u
variable {D : OneStepIncoming.{u}} {eps Lambda : ℝ} (P : TerminalCorePresentation D eps Lambda)

theorem exists_outer_horn_point_at_distance_in_side
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c)
    (U : Set positiveHornDomain) (hU : IsPreconnected U)
    (y : Sphere 2) {s : ℝ} (hs : 0 < s)
    (hcenter : (⟨(y, s), mem_univ _, hs⟩ : positiveHornDomain) ∈ closure U)
    {A : ℝ} (hA : 0 < A)
    (hcompact : IsCompact (riemannianClosedBallOf D.terminal.metric (P.horn c e (y, s)) A))
    (T : ℝ) (htail : ∀ z : positiveHornDomain, T < z.val.2 → z ∈ U) :
    ∃ z ∈ U, riemannianEDistOf D.terminal.metric (P.horn c e (y, s))
      (P.positiveHornMap c e z) = ENNReal.ofReal A := by
  obtain ⟨t, ht, hT, hfar, _⟩ := P.exists_horn_point_distance_gt_of_isCompact_closedBall
    c e y hs.le A (max T 0) hcompact
  have htpos : 0 < t := (le_max_right T 0).trans_lt hT
  let b : positiveHornDomain := ⟨(y, t), mem_univ _, htpos⟩
  have hb : b ∈ U := htail b ((le_max_left T 0).trans_lt hT)
  have hmap : Continuous (P.positiveHornMap c e) :=
    (P.positiveHornMap_local c e).contMDiff.continuous
  have hnear : riemannianEDistOf D.terminal.metric (P.horn c e (y, s))
      (P.positiveHornMap c e ⟨(y, s), mem_univ _, hs⟩) < ENNReal.ofReal A := by
    change riemannianEDistOf D.terminal.metric (P.horn c e (y, s))
      (P.horn c e (y, s)) < ENNReal.ofReal A
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hA
  have haimage : P.positiveHornMap c e ⟨(y, s), mem_univ _, hs⟩ ∈
      closure (P.positiveHornMap c e '' U) :=
    hmap.continuousOn.image_closure ⟨_, hcenter, rfl⟩
  obtain ⟨z, ⟨w, hw, rfl⟩, hdist⟩ :=
    exists_riemannianEDistOf_eq_of_isPreconnected_of_closure D.terminal.metric
      (P.horn c e (y, s)) (hU.image (P.positiveHornMap c e) hmap.continuousOn)
      haimage (mem_image_of_mem _ hb) hnear hfar.le
  exact ⟨w, hw, hdist⟩

theorem exists_inner_horn_point_at_distance_in_side
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c)
    (U : Set positiveHornDomain) (hU : IsPreconnected U)
    (y : Sphere 2) {s : ℝ} (hs : 0 < s)
    (hcenter : (⟨(y, s), mem_univ _, hs⟩ : positiveHornDomain) ∈ closure U)
    {A T : ℝ} (hA : 0 < A) (hT : 0 < T)
    (hbase : ENNReal.ofReal A < riemannianEDistOf D.terminal.metric
      (P.horn c e (y, s)) (P.horn c e (y, 0)))
    (hside : ∀ z : positiveHornDomain, z.val.2 < T → z ∈ U) :
    ∃ z ∈ U, riemannianEDistOf D.terminal.metric (P.horn c e (y, s))
      (P.positiveHornMap c e z) = ENNReal.ofReal A := by
  have hdist : Continuous (fun z => riemannianEDistOf D.terminal.metric
      (P.horn c e (y, s)) z) := continuous_riemannianEDist D.terminal.metric _
  have hhorn : ContinuousWithinAt (fun t : ℝ => P.horn c e (y, t)) (Ici 0) 0 :=
    ((P.horn_smooth c e).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => ⟨mem_univ _, ht⟩)) 0 (by simp)
  have hfar : {t : ℝ | ENNReal.ofReal A < riemannianEDistOf D.terminal.metric
      (P.horn c e (y, s)) (P.horn c e (y, t))} ∈ 𝓝[Ici 0] 0 :=
    (hdist.continuousAt.comp_continuousWithinAt hhorn)
      (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hbase))
  have hfarPos : {t : ℝ | ENNReal.ofReal A < riemannianEDistOf D.terminal.metric
      (P.horn c e (y, s)) (P.horn c e (y, t))} ∈ 𝓝[>] (0 : ℝ) :=
    nhdsWithin_mono _ Ioi_subset_Ici_self hfar
  have hfarEvent : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal A < riemannianEDistOf D.terminal.metric
        (P.horn c e (y, s)) (P.horn c e (y, t)) := hfarPos
  have hpositive : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hbelow : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < T :=
    nhdsWithin_le_nhds (Iio_mem_nhds hT)
  obtain ⟨t, hfarT, htpos, htT⟩ := (hfarEvent.and (hpositive.and hbelow)).exists
  let b : positiveHornDomain := ⟨(y, t), mem_univ _, htpos⟩
  have hb : b ∈ U := hside b htT
  have hmap : Continuous (P.positiveHornMap c e) :=
    (P.positiveHornMap_local c e).contMDiff.continuous
  have hnear : riemannianEDistOf D.terminal.metric (P.horn c e (y, s))
      (P.positiveHornMap c e ⟨(y, s), mem_univ _, hs⟩) < ENNReal.ofReal A := by
    change riemannianEDistOf D.terminal.metric (P.horn c e (y, s))
      (P.horn c e (y, s)) < ENNReal.ofReal A
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hA
  have haimage : P.positiveHornMap c e ⟨(y, s), mem_univ _, hs⟩ ∈
      closure (P.positiveHornMap c e '' U) :=
    hmap.continuousOn.image_closure ⟨_, hcenter, rfl⟩
  obtain ⟨z, ⟨w, hw, rfl⟩, hlevel⟩ :=
    exists_riemannianEDistOf_eq_of_isPreconnected_of_closure D.terminal.metric
      (P.horn c e (y, s)) (hU.image (P.positiveHornMap c e) hmap.continuousOn)
      haimage (mem_image_of_mem _ hb) hnear hfarT.le
  exact ⟨w, hw, hlevel⟩

theorem exists_horn_side_points_at_distance
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c)
    {S : Set positiveHornDomain} (d : ComplementPair S)
    (hleft : S ⊆ closure d.left) (hright : S ⊆ closure d.right)
    (y : Sphere 2) {s : ℝ} (hs : 0 < s)
    (hcenter : (⟨(y, s), mem_univ _, hs⟩ : positiveHornDomain) ∈ S)
    {A Tlo Thi : ℝ} (hA : 0 < A) (hTlo : 0 < Tlo)
    (hcompact : IsCompact (riemannianClosedBallOf D.terminal.metric (P.horn c e (y, s)) A))
    (hbase : ENNReal.ofReal A < riemannianEDistOf D.terminal.metric
      (P.horn c e (y, s)) (P.horn c e (y, 0)))
    (hlow : ∀ z : positiveHornDomain, z.val.2 < Tlo → z ∈ d.left)
    (hhigh : ∀ z : positiveHornDomain, Thi < z.val.2 → z ∈ d.right) :
    ∃ a b : positiveHornDomain, a ∈ d.left ∧ b ∈ d.right ∧
      riemannianEDistOf D.terminal.metric (P.horn c e (y, s))
        (P.positiveHornMap c e a) = ENNReal.ofReal A ∧
      riemannianEDistOf D.terminal.metric (P.horn c e (y, s))
        (P.positiveHornMap c e b) = ENNReal.ofReal A := by
  obtain ⟨a, ha, hdistA⟩ := P.exists_inner_horn_point_at_distance_in_side c e d.left
    d.isConnected_left.isPreconnected y hs (hleft hcenter) hA hTlo hbase hlow
  obtain ⟨b, hb, hdistB⟩ := P.exists_outer_horn_point_at_distance_in_side c e d.right
    d.isConnected_right.isPreconnected y hs (hright hcenter) hA hcompact Thi hhigh
  exact ⟨a, b, ha, hb, hdistA, hdistB⟩

theorem exists_horn_side_points_at_scaled_distance
    (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c)
    {S : Set positiveHornDomain} (d : ComplementPair S)
    (hleft : S ⊆ closure d.left) (hright : S ⊆ closure d.right)
    (y : Sphere 2) {s : ℝ} (hs : 0 < s)
    (hcenter : (⟨(y, s), mem_univ _, hs⟩ : positiveHornDomain) ∈ S)
    (Q : ℝ) (hQ : 0 < Q) {A Tlo Thi : ℝ} (hA : 0 < A) (hTlo : 0 < Tlo)
    (hcompact : IsCompact (riemannianClosedBallOf (scaleMetric Q hQ D.terminal.metric)
      (P.horn c e (y, s)) A))
    (hbase : ENNReal.ofReal A < riemannianEDistOf (scaleMetric Q hQ D.terminal.metric)
      (P.horn c e (y, s)) (P.horn c e (y, 0)))
    (hlow : ∀ z : positiveHornDomain, z.val.2 < Tlo → z ∈ d.left)
    (hhigh : ∀ z : positiveHornDomain, Thi < z.val.2 → z ∈ d.right) :
    ∃ a b : positiveHornDomain, a ∈ d.left ∧ b ∈ d.right ∧
      riemannianEDistOf (scaleMetric Q hQ D.terminal.metric) (P.horn c e (y, s))
        (P.positiveHornMap c e a) = ENNReal.ofReal A ∧
      riemannianEDistOf (scaleMetric Q hQ D.terminal.metric) (P.horn c e (y, s))
        (P.positiveHornMap c e b) = ENNReal.ofReal A := by
  have hsqrt : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hmul : Real.sqrt Q * (A / Real.sqrt Q) = A := mul_div_cancel₀ _ hsqrt.ne'
  have hball : riemannianClosedBallOf (scaleMetric Q hQ D.terminal.metric)
      (P.horn c e (y, s)) A =
      riemannianClosedBallOf D.terminal.metric (P.horn c e (y, s)) (A / Real.sqrt Q) := by
    simpa only [hmul] using
      riemannianClosedBallOf_scaleMetric Q hQ D.terminal.metric (P.horn c e (y, s))
        (A / Real.sqrt Q)
  have hbasePhysical : ENNReal.ofReal (A / Real.sqrt Q) < riemannianEDistOf D.terminal.metric
      (P.horn c e (y, s)) (P.horn c e (y, 0)) := by
    have hzero : ENNReal.ofReal (Real.sqrt Q) ≠ 0 := (ENNReal.ofReal_pos.mpr hsqrt).ne'
    apply (ENNReal.mul_lt_mul_iff_right hzero ENNReal.ofReal_ne_top).mp
    rw [← ENNReal.ofReal_mul hsqrt.le, hmul, ← edistOf_scale]
    exact hbase
  obtain ⟨a, b, ha, hb, hdistA, hdistB⟩ := P.exists_horn_side_points_at_distance
    c e d hleft hright y hs hcenter (div_pos hA hsqrt) hTlo (hball ▸ hcompact)
      hbasePhysical hlow hhigh
  refine ⟨a, b, ha, hb, ?_, ?_⟩
  · rw [edistOf_scale, hdistA, ← ENNReal.ofReal_mul hsqrt.le, hmul]
  · rw [edistOf_scale, hdistB, ← ENNReal.ofReal_mul hsqrt.le, hmul]

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.TerminalCorePresentation
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/HornEndpointRadius.lean ======
