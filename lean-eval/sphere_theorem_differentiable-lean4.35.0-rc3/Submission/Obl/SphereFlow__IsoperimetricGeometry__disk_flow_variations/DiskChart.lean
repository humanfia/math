import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskExtension
import Submission.Obl.constant_curvature_sphere.InverseFunction

/- The partial-diffeomorphism construction is adapted from this tree's
o130/x0274 commit 31f44ae8694f908f931bbc068aee1a1322f60d08. The disk-local step
uses our smooth representative and neighborhood embedding results. -/

open Set Filter
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]

theorem disk_local_diffeomorph (hdim : Module.finrank ℝ E = 2)
    {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F) {p : ℝ × ℝ}
    (hp : p.1 ^ 2 + p.2 ^ 2 ≤ 1) :
    IsLocalDiffeomorphAt (modelWithCornersSelf ℝ (ℝ × ℝ)) I ∞ F p := by
  obtain ⟨G, hG, hGD, he⟩ := (IsEmbeddedDisk.exists_smooth_representative (hF := hF))
  have hdimeq : Module.finrank ℝ (TangentSpace (modelWithCornersSelf ℝ (ℝ × ℝ)) p) =
      Module.finrank ℝ (TangentSpace I (G p)) := by
    change Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ E
    simpa using hdim.symm
  have hbij : Function.Bijective (mfderiv (modelWithCornersSelf ℝ (ℝ × ℝ)) I G p) :=
    ⟨hGD.2.2 p hp, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdimeq).mp
      (hGD.2.2 p hp)⟩
  have hl := Submission.Obl.constant_curvature_sphere.isLocalDiffeomorphAt_of_invertible_mfderiv
    hG p ⟨(LinearEquiv.ofBijective
      (mfderiv (modelWithCornersSelf ℝ (ℝ × ℝ)) I G p).toLinearMap hbij).toContinuousLinearEquiv,
      rfl⟩
  exact Submission.Obl.constant_curvature_sphere.isLocalDiffeomorphAt_congr hl (he p hp)

theorem isOpen_disk_localDiffeomorph_locus (F : ℝ × ℝ → M) :
    IsOpen {p | IsLocalDiffeomorphAt (modelWithCornersSelf ℝ (ℝ × ℝ)) I ∞ F p} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨φ, hp, he⟩
  exact mem_of_superset (φ.open_source.mem_nhds hp) (fun q hq => ⟨φ, hq, he⟩)

theorem exists_disk_diffeomorph_neighborhood (hdim : Module.finrank ℝ E = 2)
    {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ⊆ U ∧
      U ⊆ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 2} ∧ InjOn F U ∧
      IsLocalDiffeomorphOn (modelWithCornersSelf ℝ (ℝ × ℝ)) I ∞ F U := by
  obtain ⟨V, hV, hDV, hV2, hi⟩ := (IsEmbeddedDisk.exists_injective_neighborhood (hF := hF)) hdim
  refine ⟨V ∩ {p | IsLocalDiffeomorphAt (modelWithCornersSelf ℝ (ℝ × ℝ)) I ∞ F p},
    hV.inter (isOpen_disk_localDiffeomorph_locus F), ?_, fun p hp => hV2 hp.1,
    hi.mono inter_subset_left, ?_⟩
  · exact fun p hp => ⟨hDV hp, disk_local_diffeomorph hdim hF hp⟩
  · intro p
    exact p.property.2

theorem exists_disk_partialDiffeomorph_of_injective {F : ℝ × ℝ → M} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hi : InjOn F U)
    (hF : IsLocalDiffeomorphOn (modelWithCornersSelf ℝ (ℝ × ℝ)) I ∞ F U) :
    ∃ φ : PartialDiffeomorph (modelWithCornersSelf ℝ (ℝ × ℝ)) I (ℝ × ℝ) M ∞,
      (φ : (ℝ × ℝ) → M) = F ∧ φ.source = U := by
  have hlr : IsLocalHomeomorph (U.domRestrict F) :=
    isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
      (hF.isLocalHomeomorphOn.comp
        hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
        (fun x _ => x.property))
  let e : OpenPartialHomeomorph (ℝ × ℝ) M := OpenPartialHomeomorph.ofContinuousOpenRestrict
    hi.toPartialEquiv hF.contMDiffOn.continuousOn hlr.isOpenMap hU
  have hs : ContMDiffOn I (modelWithCornersSelf ℝ (ℝ × ℝ)) ∞ e.symm e.target := by
    intro y hy
    let x := e.symm y
    have hx : x ∈ U := e.map_target hy
    have hFx : F x = y := e.right_inv hy
    have hl := hF ⟨x, hx⟩
    have hli : ContMDiffAt I (modelWithCornersSelf ℝ (ℝ × ℝ)) ∞ hl.localInverse y := by
      simpa only [hFx] using hl.contMDiffAt_localInverse
    have hlx : hl.localInverse y = x := by
      rw [← hFx]
      exact hl.localInverse_left_inv hl.localInverse_mem_target
    have hls : hl.localInverse.source ∈ 𝓝 y := by
      rw [← hFx]
      exact hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source
    have hUinv : ∀ᶠ z in 𝓝 y, hl.localInverse z ∈ U :=
      hli.continuousAt.preimage_mem_nhds (by simpa only [hlx] using hU.mem_nhds hx)
    apply ContMDiffAt.contMDiffWithinAt
    apply hli.congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds hy, hls, hUinv] with z hz hzs hzU
    apply hi (e.map_target hz) hzU
    exact (e.right_inv hz).trans (hl.localInverse_right_inv hzs).symm
  exact ⟨{ e with contMDiffOn_toFun := hF.contMDiffOn, contMDiffOn_invFun := hs }, rfl, rfl⟩

theorem exists_disk_partialDiffeomorph (hdim : Module.finrank ℝ E = 2)
    {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F) :
    ∃ φ : PartialDiffeomorph (modelWithCornersSelf ℝ (ℝ × ℝ)) I (ℝ × ℝ) M ∞,
      (φ : (ℝ × ℝ) → M) = F ∧
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ⊆ φ.source ∧
      φ.source ⊆ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 2} := by
  obtain ⟨U, hU, hDU, hU2, hi, hl⟩ := exists_disk_diffeomorph_neighborhood hdim hF
  obtain ⟨φ, he, hs⟩ := exists_disk_partialDiffeomorph_of_injective hU hi hl
  exact ⟨φ, he, hs ▸ hDU, hs ▸ hU2⟩

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
