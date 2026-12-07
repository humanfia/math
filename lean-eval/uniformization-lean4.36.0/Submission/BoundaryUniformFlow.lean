import Submission.BoundaryComponentCircle
import Submission.LocalC1ManifoldFlow

open LeanEval.Geometry
open scoped Manifold ContDiff Topology

namespace Submission

open Set
open Function

noncomputable section

namespace AmbientC1CompactSurface

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [SecondCountableTopology X] [ChartedSpace ℂ X] [IsManifold mℂ 1 X]

local notation "realModel" => modelWithCornersSelf ℝ ℂ

local instance uniformFlowRealC1Manifold : IsManifold realModel 1 X :=
  complex_c1_manifold_is_real_c1

local instance uniformFlowBoundarylessManifold : BoundarylessManifold realModel X := by
  infer_instance

/-- A fixed jointly `C¹` local flow of the global inward field at an ambient point. -/
noncomputable def localInwardFlowAt (K : AmbientC1CompactSurface X) (x : X) :
    LocalC1Flow K.smoothInwardTransverseField x :=
  Classical.choice (K.exists_localC1Flow_smoothInwardTransverseField x)

theorem localInwardFlowAt_mem_source (K : AmbientC1CompactSurface X) (x : X) :
    x ∈ (K.localInwardFlowAt x).source :=
  (K.localInwardFlowAt x).mem_source

/-- Compactness of one boundary component extracts finitely many local-flow neighborhoods covering
that component. -/
theorem exists_finite_localInwardFlow_cover (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    ∃ s : Finset (K.BoundaryComponentType c),
      (univ : Set (K.BoundaryComponentType c)) ⊆
        ⋃ p ∈ s,
          K.boundaryComponentInclusion c ⁻¹'
            (K.localInwardFlowAt (K.boundaryComponentInclusion c p)).source := by
  let U : K.BoundaryComponentType c → Set (K.BoundaryComponentType c) := fun p =>
    K.boundaryComponentInclusion c ⁻¹'
      (K.localInwardFlowAt (K.boundaryComponentInclusion c p)).source
  have hUopen : ∀ p, IsOpen (U p) := fun p =>
    (K.localInwardFlowAt (K.boundaryComponentInclusion c p)).isOpen_source.preimage
      (K.boundaryComponentInclusion_continuous c)
  have hcover : (univ : Set (K.BoundaryComponentType c)) ⊆ ⋃ p, U p := by
    intro z _hz
    exact mem_iUnion.mpr
      ⟨z, K.localInwardFlowAt_mem_source (K.boundaryComponentInclusion c z)⟩
  exact isCompact_univ.elim_finite_subcover U hUopen hcover

/-- A fixed finite set of local-flow centers covering one boundary component. -/
noncomputable def boundaryFlowCenters (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    Finset (K.BoundaryComponentType c) :=
  Classical.choose (K.exists_finite_localInwardFlow_cover c)

theorem boundaryFlowCenters_cover (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    (univ : Set (K.BoundaryComponentType c)) ⊆
      ⋃ p ∈ K.boundaryFlowCenters c,
        K.boundaryComponentInclusion c ⁻¹'
          (K.localInwardFlowAt (K.boundaryComponentInclusion c p)).source :=
  Classical.choose_spec (K.exists_finite_localInwardFlow_cover c)

theorem boundaryFlowCenters_nonempty (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    (K.boundaryFlowCenters c).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  let z : K.BoundaryComponentType c := Classical.choice inferInstance
  have hz := K.boundaryFlowCenters_cover c (show z ∈ (univ : Set _) by simp)
  simp [hne] at hz

/-- The common time radius is half the minimum of the finitely many positive local radii. -/
noncomputable def boundaryUniformTimeRadius (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) : ℝ :=
  (K.boundaryFlowCenters c).inf' (K.boundaryFlowCenters_nonempty c) fun p =>
    (K.localInwardFlowAt (K.boundaryComponentInclusion c p)).timeRadius / 2

theorem boundaryUniformTimeRadius_pos (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    0 < K.boundaryUniformTimeRadius c := by
  rw [boundaryUniformTimeRadius, Finset.lt_inf'_iff]
  intro p hp
  exact half_pos (K.localInwardFlowAt
    (K.boundaryComponentInclusion c p)).timeRadius_pos

theorem boundaryUniformTimeRadius_lt_local (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    {p : K.BoundaryComponentType c} (hp : p ∈ K.boundaryFlowCenters c) :
    K.boundaryUniformTimeRadius c <
      (K.localInwardFlowAt (K.boundaryComponentInclusion c p)).timeRadius := by
  calc
    K.boundaryUniformTimeRadius c
        ≤ (K.localInwardFlowAt
            (K.boundaryComponentInclusion c p)).timeRadius / 2 := by
          exact Finset.inf'_le _ hp
    _ < (K.localInwardFlowAt
          (K.boundaryComponentInclusion c p)).timeRadius :=
      half_lt_self (K.localInwardFlowAt
        (K.boundaryComponentInclusion c p)).timeRadius_pos

theorem exists_boundaryFlowCenter (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    (z : K.BoundaryComponentType c) :
    ∃ p ∈ K.boundaryFlowCenters c,
      K.boundaryComponentInclusion c z ∈
        (K.localInwardFlowAt (K.boundaryComponentInclusion c p)).source := by
  have hz := K.boundaryFlowCenters_cover c (show z ∈ (univ : Set _) by simp)
  rw [mem_iUnion] at hz
  obtain ⟨p, hp⟩ := hz
  rw [mem_iUnion] at hp
  obtain ⟨hpMem, hzp⟩ := hp
  exact ⟨p, hpMem, hzp⟩

/-- A selected finite-cover center whose local flow is defined at a boundary point. -/
noncomputable def boundaryFlowCenter (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    (z : K.BoundaryComponentType c) : K.BoundaryComponentType c :=
  Classical.choose (K.exists_boundaryFlowCenter c z)

theorem boundaryFlowCenter_mem_centers (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    (z : K.BoundaryComponentType c) :
    K.boundaryFlowCenter c z ∈ K.boundaryFlowCenters c :=
  (Classical.choose_spec (K.exists_boundaryFlowCenter c z)).1

theorem boundaryFlowCenter_covers (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    (z : K.BoundaryComponentType c) :
    K.boundaryComponentInclusion c z ∈
      (K.localInwardFlowAt
        (K.boundaryComponentInclusion c (K.boundaryFlowCenter c z))).source :=
  (Classical.choose_spec (K.exists_boundaryFlowCenter c z)).2

/-- The component-wide flow obtained from any selected member of the finite local-flow cover.
Uniqueness below proves that the apparent finite choice is immaterial. -/
noncomputable def boundaryFlow (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    K.BoundaryComponentType c × ℝ → X := fun zt =>
  (K.localInwardFlowAt
      (K.boundaryComponentInclusion c (K.boundaryFlowCenter c zt.1))).flow
    (K.boundaryComponentInclusion c zt.1, zt.2)

theorem boundaryFlow_eq_localInwardFlow (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    {p z : K.BoundaryComponentType c} (hp : p ∈ K.boundaryFlowCenters c)
    (hzp : K.boundaryComponentInclusion c z ∈
      (K.localInwardFlowAt (K.boundaryComponentInclusion c p)).source)
    {t : ℝ} (ht : t ∈ Ioo (-K.boundaryUniformTimeRadius c)
      (K.boundaryUniformTimeRadius c)) :
    K.boundaryFlow c (z, t) =
      (K.localInwardFlowAt (K.boundaryComponentInclusion c p)).flow
        (K.boundaryComponentInclusion c z, t) := by
  let q := K.boundaryFlowCenter c z
  let Fq := K.localInwardFlowAt (K.boundaryComponentInclusion c q)
  let Fp := K.localInwardFlowAt (K.boundaryComponentInclusion c p)
  have hq : q ∈ K.boundaryFlowCenters c := K.boundaryFlowCenter_mem_centers c z
  have hzq : K.boundaryComponentInclusion c z ∈ Fq.source :=
    K.boundaryFlowCenter_covers c z
  have huq := K.boundaryUniformTimeRadius_lt_local c hq
  have hup := K.boundaryUniformTimeRadius_lt_local c hp
  have hIq : Ioo (-K.boundaryUniformTimeRadius c) (K.boundaryUniformTimeRadius c) ⊆
      Ioo (-Fq.timeRadius) Fq.timeRadius :=
    Ioo_subset_Ioo (neg_le_neg huq.le) huq.le
  have hIp : Ioo (-K.boundaryUniformTimeRadius c) (K.boundaryUniformTimeRadius c) ⊆
      Ioo (-Fp.timeRadius) Fp.timeRadius :=
    Ioo_subset_Ioo (neg_le_neg hup.le) hup.le
  have hγq : IsMIntegralCurveOn
      (fun s => Fq.flow (K.boundaryComponentInclusion c z, s))
      K.smoothInwardTransverseField
      (Ioo (-K.boundaryUniformTimeRadius c) (K.boundaryUniformTimeRadius c)) :=
    (Fq.isMIntegralCurveOn _ hzq).mono hIq
  have hγp : IsMIntegralCurveOn
      (fun s => Fp.flow (K.boundaryComponentInclusion c z, s))
      K.smoothInwardTransverseField
      (Ioo (-K.boundaryUniformTimeRadius c) (K.boundaryUniformTimeRadius c)) :=
    (Fp.isMIntegralCurveOn _ hzp).mono hIp
  have hzero :
      Fq.flow (K.boundaryComponentInclusion c z, 0) =
        Fp.flow (K.boundaryComponentInclusion c z, 0) := by
    rw [Fq.flow_zero _ hzq, Fp.flow_zero _ hzp]
  have heq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
    (I := realModel) (t₀ := 0)
    (show (0 : ℝ) ∈ Ioo (-K.boundaryUniformTimeRadius c)
        (K.boundaryUniformTimeRadius c) by
      simpa using K.boundaryUniformTimeRadius_pos c)
    (K.smoothInwardTransverseField_contMDiff.of_le (by simp)) hγq hγp hzero
  change Fq.flow (K.boundaryComponentInclusion c z, t) =
    Fp.flow (K.boundaryComponentInclusion c z, t)
  exact heq ht

@[simp]
theorem boundaryFlow_zero (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    (z : K.BoundaryComponentType c) :
    K.boundaryFlow c (z, 0) = K.boundaryComponentInclusion c z := by
  rw [boundaryFlow]
  exact (K.localInwardFlowAt
    (K.boundaryComponentInclusion c (K.boundaryFlowCenter c z))).flow_zero _
      (K.boundaryFlowCenter_covers c z)

theorem boundaryFlow_isMIntegralCurveOn (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier))
    (z : K.BoundaryComponentType c) :
    IsMIntegralCurveOn (fun t => K.boundaryFlow c (z, t))
      K.smoothInwardTransverseField
      (Ioo (-K.boundaryUniformTimeRadius c) (K.boundaryUniformTimeRadius c)) := by
  let p := K.boundaryFlowCenter c z
  have hp := K.boundaryFlowCenter_mem_centers c z
  have hzp := K.boundaryFlowCenter_covers c z
  have hlocal := (K.localInwardFlowAt
    (K.boundaryComponentInclusion c p)).isMIntegralCurveOn _ hzp
  have hlocal' := hlocal.mono (Ioo_subset_Ioo
    (neg_le_neg (K.boundaryUniformTimeRadius_lt_local c hp).le)
    (K.boundaryUniformTimeRadius_lt_local c hp).le)
  intro t ht
  have heq := K.boundaryFlow_eq_localInwardFlow c hp hzp ht
  refine (hlocal' t ht).congr_of_eventuallyEq ?_ heq
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact K.boundaryFlow_eq_localInwardFlow c hp hzp hs

theorem boundaryFlow_continuousOn (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    ContinuousOn (K.boundaryFlow c)
      (univ ×ˢ Ioo (-K.boundaryUniformTimeRadius c)
        (K.boundaryUniformTimeRadius c)) := by
  intro zt hzt
  obtain ⟨p, hp, hzp⟩ := K.exists_boundaryFlowCenter c zt.1
  let Fp := K.localInwardFlowAt (K.boundaryComponentInclusion c p)
  let g : K.BoundaryComponentType c × ℝ → X := fun wt =>
    Fp.flow (K.boundaryComponentInclusion c wt.1, wt.2)
  have hu := K.boundaryUniformTimeRadius_lt_local c hp
  have htime : zt.2 ∈ Ioo (-Fp.timeRadius) Fp.timeRadius :=
    (Ioo_subset_Ioo (neg_le_neg hu.le) hu.le) hzt.2
  have hmap : (K.boundaryComponentInclusion c zt.1, zt.2) ∈
      Fp.source ×ˢ Ioo (-Fp.timeRadius) Fp.timeRadius := ⟨hzp, htime⟩
  have hFpAt : ContinuousAt Fp.flow
      (K.boundaryComponentInclusion c zt.1, zt.2) :=
    (Fp.continuousOn_flow _ hmap).continuousAt
      ((Fp.isOpen_source.prod isOpen_Ioo).mem_nhds hmap)
  have hinputAt : ContinuousAt
      (fun wt : K.BoundaryComponentType c × ℝ =>
        (K.boundaryComponentInclusion c wt.1, wt.2)) zt :=
    ((K.boundaryComponentInclusion_continuous c).continuousAt.comp'
      continuousAt_fst).prodMk continuousAt_snd
  have hgAt : ContinuousAt g zt := by
    exact hFpAt.comp'
      (f := fun wt : K.BoundaryComponentType c × ℝ =>
        (K.boundaryComponentInclusion c wt.1, wt.2)) hinputAt
  apply hgAt.continuousWithinAt.congr_of_eventuallyEq_of_mem
  · have hV : K.boundaryComponentInclusion c ⁻¹' Fp.source ∈ 𝓝 zt.1 :=
      (Fp.isOpen_source.preimage (K.boundaryComponentInclusion_continuous c)).mem_nhds hzp
    have hVprod :
        (K.boundaryComponentInclusion c ⁻¹' Fp.source) ×ˢ (univ : Set ℝ) ∈ 𝓝 zt :=
      prod_mem_nhds hV Filter.univ_mem
    have hVwithin :
        (K.boundaryComponentInclusion c ⁻¹' Fp.source) ×ˢ (univ : Set ℝ) ∈
          𝓝[univ ×ˢ Ioo (-K.boundaryUniformTimeRadius c)
            (K.boundaryUniformTimeRadius c)] zt :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨_, hVprod, inter_subset_left⟩
    filter_upwards [hVwithin, self_mem_nhdsWithin] with wt hwtV hwtD
    exact K.boundaryFlow_eq_localInwardFlow c hp hwtV.1 hwtD.2
  · exact hzt

end AmbientC1CompactSurface

end

end Submission
