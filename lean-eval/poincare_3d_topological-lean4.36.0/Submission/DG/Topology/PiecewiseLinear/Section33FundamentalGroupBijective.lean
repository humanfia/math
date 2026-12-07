-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section33LoopTheoremInjective.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section33TubeRayChart.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section33CollarPush.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section33FundamentalGroupBijective.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.ExtendedLoopTheoremStatement
import Submission.DG.Topology.PiecewiseLinear.GeneralPosition
import Submission.DG.Topology.PiecewiseLinear.SurfaceEssentialDisk
import Submission.DG.Topology.PiecewiseLinear.DerivedNeighborhoodRayEmbedding
import Submission.DG.Topology.PiecewiseLinear.FreeFaceArc
import Submission.DG.Topology.PiecewiseLinear.PolyhedralTubeNeighborhoodExists
import Submission.DG.Topology.FundamentalGroup.HomotopyEquiv
import Submission.DG.Topology.BicollaredComplement
import Submission.DG.Topology.SimplicialComplex.GeometricConnectivity
import Submission.DG.Topology.PiecewiseLinear.LoopTheoremDiskVocabulary
import Submission.DG.Topology.PiecewiseLinear.SurfaceSideLoops

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section33LoopTheoremInjective.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem injective_fundamentalGroup_map_of_moise264Orientable (h264 : Moise264Orientable)
    (hdim : Module.finrank ℝ E = 3)
    {L : Geometry.SimplicialComplex ℝ E} [Finite L.faces] (hL : IsCombinatorialManifold 2 L)
    (hLc : IsConnected L.space) {S : Set E} (hLS : L.space = S) {U : Set E} (hU : IsOpen U)
    (hLU : S ⊆ U)
    (hno : ∀ (Δ : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ → Δ ⊆ U →
        Δ ∩ S = r '' stdSimplexBoundary 2 → ∀ hb : r '' stdSimplexBoundary 2 ⊆ S,
          (⟨Set.inclusion hb, continuous_inclusion hb⟩ :
            C(r '' stdSimplexBoundary 2, S)).Nullhomotopic)
    (x : S) :
    Function.Injective (FundamentalGroup.map
      (⟨Set.inclusion hLU, continuous_inclusion hLU⟩ : C(S, U)) x) := by
  subst hLS
  rw [injective_iff_map_eq_one]
  intro g hg
  by_contra hne
  obtain ⟨N₀, hN₀fin, hN₀, -, hLN, hN₀U, hnull⟩ :=
    exists_connected_neighborhood_fundamentalGroup_map_eq_one (n := 2) hdim
      (isPolyhedron_space L).isCompact hLc hU hLU x g hg
  let _ : Finite N₀.faces := hN₀fin.to_subtype
  have hLint : L.space ⊆ N₀.space \ (boundaryComplex 3 N₀).space := by
    rw [← frontier_space_eq_boundaryComplex_space_of_finrank hdim N₀ hN₀]
    exact fun y hy => ⟨interior_subset (hLN hy), fun hz => hz.2 (hLN hy)⟩
  obtain ⟨T, -, hTcard, hNT⟩ := exists_affineIndependent_openSimplex_superset 3 hdim
    (isPolyhedron_space N₀).isCompact.isBounded
  have hor : IsOrientable 3 N₀ := isOrientable_of_space_subset_convexHull N₀ hN₀ T hTcard
    (hNT.trans (openSimplex_subset_convexHull T))
  have htwo : IsTwoSided (((↑) : N₀.space → E) ⁻¹' L.space) := by
    refine (hL.isTwoSided L hdim hLc).preimage_of_isInducing IsInducing.subtypeVal ?_
    rw [Subtype.range_coe]
    exact Filter.mem_of_superset (isOpen_interior.mem_nhdsSet.mpr hLN) interior_subset
  obtain ⟨Δ, r, hr, hΔ, hmeet, hb, hnon⟩ :=
    h264 N₀ inferInstance hN₀ hor L inferInstance hL hLint htwo x g hne (hnull _)
  exact hnon (hno Δ r hr (hΔ.trans (sdiff_subset.trans hN₀U)) hmeet hb)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section33LoopTheoremInjective.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section33TubeRayChart.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_continuousOn_rayCoordinates {Y M : Set E3} (hY : IsCompact Y)
    {Φ : E3 → ℝ → E3} (hΦc : ContinuousOn (fun q : E3 × ℝ => Φ q.1 q.2) (Y ×ˢ Icc 0 1))
    (hM : ∀ b ∈ Y, ∀ t ∈ Icc (0 : ℝ) 1, (Φ b t ∈ M ↔ t < 1))
    (hinj : InjOn (fun q : E3 × ℝ => Φ q.1 q.2) (Y ×ˢ Ico 0 1))
    (hsurj : ∀ z ∈ M, ∃ b ∈ Y, ∃ t ∈ Ico (0 : ℝ) 1, Φ b t = z) :
    ∃ (β : E3 → E3) (τ : E3 → ℝ), ContinuousOn β M ∧ ContinuousOn τ M ∧
      ∀ z ∈ M, β z ∈ Y ∧ τ z ∈ Ico (0 : ℝ) 1 ∧ Φ (β z) (τ z) = z := by
  classical
  have hDc : IsCompact (Y ×ˢ Icc (0 : ℝ) 1) := hY.prod isCompact_Icc
  let _ : CompactSpace ↥(Y ×ˢ Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp hDc
  let F : ↥(Y ×ˢ Icc (0 : ℝ) 1) → E3 := fun q => Φ q.1.1 q.1.2
  have hF : Continuous F := hΦc.domRestrict
  let F' := M.restrictPreimage F
  have hbij : Function.Bijective F' := by
    constructor
    · rintro ⟨⟨q, hq⟩, hqM⟩ ⟨⟨q', hq'⟩, hq'M⟩ heq
      have h1 : q.2 < 1 := (hM q.1 hq.1 q.2 hq.2).mp hqM
      have h2 : q'.2 < 1 := (hM q'.1 hq'.1 q'.2 hq'.2).mp hq'M
      have hqq : q = q' := hinj ⟨hq.1, hq.2.1, h1⟩ ⟨hq'.1, hq'.2.1, h2⟩
        (congrArg Subtype.val heq)
      subst hqq
      rfl
    · rintro ⟨z, hz⟩
      obtain ⟨b, hb, t, ht, rfl⟩ := hsurj z hz
      exact ⟨⟨⟨(b, t), hb, ht.1, ht.2.le⟩, (hM b hb t ⟨ht.1, ht.2.le⟩).mpr ht.2⟩, rfl⟩
  have hhom : IsHomeomorph F' := isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨hF.restrictPreimage, hF.isClosedMap.restrictPreimage M, hbij⟩
  let ψ := (IsHomeomorph.homeomorph F' hhom).symm
  have hψ : ∀ z : M, F' (ψ z) = z := fun z => (IsHomeomorph.homeomorph F' hhom).apply_symm_apply z
  refine ⟨fun z => if hz : z ∈ M then ((ψ ⟨z, hz⟩).1 : E3 × ℝ).1 else z,
    fun z => if hz : z ∈ M then ((ψ ⟨z, hz⟩).1 : E3 × ℝ).2 else 0, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have heq : M.domRestrict (fun z => if hz : z ∈ M then ((ψ ⟨z, hz⟩).1 : E3 × ℝ).1 else z) =
        fun z : M => ((ψ z).1 : E3 × ℝ).1 := by
      funext z
      simp only [domRestrict_apply, dite_eq_left z.2]
    rw [heq]
    exact continuous_fst.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp ψ.continuous))
  · rw [continuousOn_iff_continuous_domRestrict]
    have heq : M.domRestrict (fun z => if hz : z ∈ M then ((ψ ⟨z, hz⟩).1 : E3 × ℝ).2 else 0) =
        fun z : M => ((ψ z).1 : E3 × ℝ).2 := by
      funext z
      simp only [domRestrict_apply, dite_eq_left z.2]
    rw [heq]
    exact continuous_snd.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp ψ.continuous))
  · intro z hz
    simp only [dite_eq_left hz]
    have hw := (ψ ⟨z, hz⟩).1.2
    have hwM := (ψ ⟨z, hz⟩).2
    have hF'eq := congrArg Subtype.val (hψ ⟨z, hz⟩)
    refine ⟨hw.1, ⟨hw.2.1, ?_⟩, hF'eq⟩
    exact (hM _ hw.1 _ hw.2).mp hwM

theorem IsTube.exists_rayChart {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3}
    {C : E3 → Set E3} {D Dbd : Finset E3 → Set E3} {h : E3 → E3}
    (ht : IsTube K N C D Dbd h N') :
    ∃ (Y : Set E3) (Φ : E3 → ℝ → E3), IsCompact Y ∧
      ContinuousOn (fun q : E3 × ℝ => Φ q.1 q.2) (Y ×ˢ Icc 0 1) ∧
      (∀ b ∈ Y, ∀ t ∈ Icc (0 : ℝ) 1, Φ b t ∈ N') ∧
      (∀ b ∈ Y, Φ b 1 ∈ h '' K.space) ∧
      (∀ b ∈ Y, ∀ t ∈ Ico (0 : ℝ) 1, Φ b t ∉ h '' K.space) ∧
      (∀ b ∈ Y, ∀ t ∈ Ioo (0 : ℝ) 1, Φ b t ∈ interior N') ∧
      (∀ b ∈ Y, Φ b 0 ∉ interior N') ∧
      InjOn (fun q : E3 × ℝ => Φ q.1 q.2) (Y ×ˢ Ico 0 1) ∧
      ∃ (β : E3 → E3) (τ : E3 → ℝ), ContinuousOn β (N' \ h '' K.space) ∧
        ContinuousOn τ (N' \ h '' K.space) ∧ ∀ z ∈ N' \ h '' K.space,
          β z ∈ Y ∧ τ z ∈ Ico (0 : ℝ) 1 ∧ Φ (β z) (τ z) = z := by
  classical
  let _ : DecidableEq E3 := fun a b => Classical.propDecidable (a = b)
  have hNc := ht.isCompact
  have hNcl := ht.isClosed
  have hhc := ht.continuousOn
  have hhi := ht.injOn
  have hint := ht.interior_eq_image_interior
  have himg := ht.imageEq
  have hKN : K.space ⊆ interior N := subset_interior_iff_mem_nhdsSet.mpr ht.isNeighborhood
  obtain ⟨A, hAfin, hA, hKA, hC, -⟩ := ht.derivedModel
  let _ : Finite A.faces := hAfin.to_subtype
  have hN : N = (derivedNeighborhood A K).space := by
    rw [ht.unionEq, ← iUnion_graphDualCell_space A K hKA]
    exact iUnion₂_congr hC
  subst hN
  have hNA := derivedNeighborhood_space_subset A K
  have hKint : K.space ⊆ interior A.space := hKN.trans (interior_mono hNA)
  have hNint : (derivedNeighborhood A K).space ⊆ interior A.space :=
    derivedNeighborhood_space_subset_interior (n := 2) finrank_euclideanSpace_fin hA hKA hKint
  have hYN := hNcl.frontier_subset
  have hpc : ContinuousOn (subcomplexBarycentricProjection (barycentricSubdivision A)
      (barycentricSubdivision K)) (derivedNeighborhood A K).space :=
    continuousOn_subcomplexBarycentricProjection_derivedNeighborhood
  have hpK : ∀ b ∈ (derivedNeighborhood A K).space, subcomplexBarycentricProjection
      (barycentricSubdivision A) (barycentricSubdivision K) b ∈ K.space :=
    fun b hb => subcomplexBarycentricProjection_mem_subcomplex hKA hb
  have hRN : ∀ b ∈ frontier (derivedNeighborhood A K).space, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • b + t • subcomplexBarycentricProjection (barycentricSubdivision A)
        (barycentricSubdivision K) b ∈ (derivedNeighborhood A K).space := by
    intro b hb t ht'
    rcases eq_or_lt_of_le ht'.2 with h1 | h1
    · rw [h1, sub_self, zero_smul, one_smul, zero_add]
      exact interior_subset (hKN (hpK b (hYN hb)))
    rcases eq_or_lt_of_le ht'.1 with h0 | h0
    · rw [← h0, sub_zero, zero_smul, one_smul, add_zero]
      exact hYN hb
    · exact interior_subset
        (smul_add_smul_subcomplexBarycentricProjection_mem_interior hNint hb h0 h1)
  have hRc : ContinuousOn (fun q : E3 × ℝ => (1 - q.2) • q.1 + q.2 •
      subcomplexBarycentricProjection (barycentricSubdivision A) (barycentricSubdivision K) q.1)
      (frontier (derivedNeighborhood A K).space ×ˢ Icc 0 1) := by
    refine ((continuous_const.sub continuous_snd).smul continuous_fst).continuousOn.add
      (continuous_snd.continuousOn.smul ?_)
    exact hpc.comp continuous_fst.continuousOn fun q hq => hYN hq.1
  have hnotK : ∀ b ∈ frontier (derivedNeighborhood A K).space, ∀ t ∈ Ico (0 : ℝ) 1,
      h ((1 - t) • b + t • subcomplexBarycentricProjection (barycentricSubdivision A)
        (barycentricSubdivision K) b) ∉ h '' K.space := by
    rintro b hb t ⟨ht0, ht1⟩ ⟨k, hk, hkeq⟩
    have hmem := hRN b hb t ⟨ht0, ht1.le⟩
    have heq := hhi (interior_subset (hKN hk)) hmem hkeq
    exact smul_add_smul_subcomplexBarycentricProjection_notMem hKA hNint hb ht0 ht1 (heq ▸ hk)
  refine ⟨frontier (derivedNeighborhood A K).space, fun b t => h ((1 - t) • b + t •
    subcomplexBarycentricProjection (barycentricSubdivision A) (barycentricSubdivision K) b),
    hNc.of_isClosed_subset isClosed_frontier hYN, ?_, ?_, ?_, hnotK, ?_, ?_, ?_, ?_⟩
  · exact hhc.comp hRc fun q hq => hRN q.1 hq.1 q.2 hq.2
  · intro b hb t ht'
    rw [himg]
    exact mem_image_of_mem h (hRN b hb t ht')
  · intro b hb
    refine ⟨_, hpK b (hYN hb), ?_⟩
    simp only [sub_self, zero_smul, one_smul, zero_add]
  · intro b hb t ht'
    rw [hint]
    exact mem_image_of_mem h
      (smul_add_smul_subcomplexBarycentricProjection_mem_interior hNint hb ht'.1 ht'.2)
  · intro b hb hbi
    rw [hint] at hbi
    obtain ⟨y, hy, hyeq⟩ := hbi
    have hb' : (1 - (0 : ℝ)) • b + (0 : ℝ) • subcomplexBarycentricProjection
        (barycentricSubdivision A) (barycentricSubdivision K) b = b := by
      rw [sub_zero, zero_smul, one_smul, add_zero]
    have hyeq' : h y = h b := by
      rw [hyeq]
      beta_reduce
      rw [hb']
    have hyb := hhi (interior_subset hy) (hYN hb) hyeq'
    exact hb.2 (hyb ▸ hy)
  · rintro ⟨b, t⟩ ⟨hb, ht0, ht1⟩ ⟨b', t'⟩ ⟨hb', ht0', ht1'⟩ heq
    have h1 := hhi (hRN b hb t ⟨ht0, ht1.le⟩) (hRN b' hb' t' ⟨ht0', ht1'.le⟩) heq
    obtain ⟨hbb, htt⟩ :=
      eq_of_smul_add_smul_subcomplexBarycentricProjection_eq hNint hb hb' ht0 ht1 ht0' ht1' h1
    exact Prod.ext hbb htt
  · refine exists_continuousOn_rayCoordinates (Φ := fun b t => h ((1 - t) • b + t •
      subcomplexBarycentricProjection (barycentricSubdivision A) (barycentricSubdivision K) b))
      (hNc.of_isClosed_subset isClosed_frontier hYN)
      (hhc.comp hRc fun q hq => hRN q.1 hq.1 q.2 hq.2) ?_ ?_ ?_
    · intro b hb t ht'
      beta_reduce
      constructor
      · intro hmem
        by_contra hge
        have ht1 : t = 1 := le_antisymm ht'.2 (not_lt.mp hge)
        subst ht1
        refine hmem.2 ⟨_, hpK b (hYN hb), ?_⟩
        simp only [sub_self, zero_smul, one_smul, zero_add]
      · intro ht1
        refine ⟨?_, hnotK b hb t ⟨ht'.1, ht1⟩⟩
        rw [himg]
        exact mem_image_of_mem h (hRN b hb t ht')
    · rintro ⟨b, t⟩ ⟨hb, ht0, ht1⟩ ⟨b', t'⟩ ⟨hb', ht0', ht1'⟩ heq
      have h1 := hhi (hRN b hb t ⟨ht0, ht1.le⟩) (hRN b' hb' t' ⟨ht0', ht1'.le⟩) heq
      obtain ⟨hbb, htt⟩ :=
        eq_of_smul_add_smul_subcomplexBarycentricProjection_eq hNint hb hb' ht0 ht1 ht0' ht1' h1
      exact Prod.ext hbb htt
    · rintro z ⟨hzN, hzK⟩
      rw [himg] at hzN
      obtain ⟨y, hy, rfl⟩ := hzN
      have hyK : y ∉ K.space := fun hk => hzK (mem_image_of_mem h hk)
      by_cases hyi : y ∈ interior (derivedNeighborhood A K).space
      · obtain ⟨b, hb, t, ht', hbt⟩ :=
          exists_mem_frontier_derivedNeighborhood_of_mem_interior hKA hyi hyK
        exact ⟨b, hb, t, ⟨ht'.1.le, ht'.2⟩, by rw [hbt]⟩
      · refine ⟨y, ⟨subset_closure hy, hyi⟩, 0, ⟨le_rfl, zero_lt_one⟩, ?_⟩
        simp only [sub_zero, zero_smul, one_smul, add_zero]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section33TubeRayChart.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section33CollarPush.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsTube.bijective_fundamentalGroup_map_interior_sdiff
    {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3} {C : E3 → Set E3}
    {D Dbd : Finset E3 → Set E3} {h : E3 → E3} (ht : IsTube K N C D Dbd h N')
    (hWM : interior N' \ h '' K.space ⊆ N' \ h '' K.space)
    (x : ↥(interior N' \ h '' K.space)) :
    Function.Bijective (FundamentalGroup.map
      (⟨Set.inclusion hWM, continuous_inclusion hWM⟩ :
        C(↥(interior N' \ h '' K.space), ↥(N' \ h '' K.space))) x) := by
  obtain ⟨Y, Φ, -, hΦc, hΦN, -, hΦnK, hΦint, hΦ0, -, β, τ, hβc, hτc, hinv⟩ :=
    ht.exists_rayChart
  have hlev : ∀ z ∈ N' \ h '' K.space, ∀ s ∈ Icc (0 : ℝ) 1,
      max (τ z) (s / 2) ∈ Ico (0 : ℝ) 1 := by
    intro z hz s hs
    obtain ⟨-, hτ, -⟩ := hinv z hz
    refine ⟨le_max_of_le_left hτ.1, max_lt hτ.2 ?_⟩
    linarith [hs.2]
  have hGM : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ N' \ h '' K.space,
      Φ (β z) (max (τ z) (s / 2)) ∈ N' \ h '' K.space := by
    intro s hs z hz
    have hl := hlev z hz s hs
    exact ⟨hΦN _ (hinv z hz).1 _ ⟨hl.1, hl.2.le⟩, hΦnK _ (hinv z hz).1 _ hl⟩
  have hGint : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ N' \ h '' K.space, 0 < max (τ z) (s / 2) →
      Φ (β z) (max (τ z) (s / 2)) ∈ interior N' \ h '' K.space := by
    intro s hs z hz hpos
    have hl := hlev z hz s hs
    exact ⟨hΦint _ (hinv z hz).1 _ ⟨hpos, hl.2⟩, hΦnK _ (hinv z hz).1 _ hl⟩
  have hτpos : ∀ z ∈ interior N' \ h '' K.space, 0 < τ z := by
    intro z hz
    obtain ⟨hβ, hτ, heq⟩ := hinv z (hWM hz)
    rcases eq_or_lt_of_le hτ.1 with h0 | h0
    · exfalso
      have h1 : Φ (β z) 0 = z := by
        rw [h0]
        exact heq
      apply hΦ0 _ hβ
      rw [h1]
      exact hz.1
    · exact h0
  have hG0 : ∀ z ∈ N' \ h '' K.space, Φ (β z) (max (τ z) ((0 : ℝ) / 2)) = z := by
    intro z hz
    rw [zero_div, max_eq_left (hinv z hz).2.1.1]
    exact (hinv z hz).2.2
  have hGc : ContinuousOn (fun q : ℝ × E3 => Φ (β q.2) (max (τ q.2) (q.1 / 2)))
      (Icc (0 : ℝ) 1 ×ˢ (N' \ h '' K.space)) := by
    have h1 : ContinuousOn (fun q : ℝ × E3 => β q.2) (Icc (0 : ℝ) 1 ×ˢ (N' \ h '' K.space)) :=
      hβc.comp continuous_snd.continuousOn fun q hq => hq.2
    have h2 : ContinuousOn (fun q : ℝ × E3 => τ q.2) (Icc (0 : ℝ) 1 ×ˢ (N' \ h '' K.space)) :=
      hτc.comp continuous_snd.continuousOn fun q hq => hq.2
    have h3 : ContinuousOn (fun q : ℝ × E3 => max (τ q.2) (q.1 / 2))
        (Icc (0 : ℝ) 1 ×ˢ (N' \ h '' K.space)) :=
      h2.sup (continuous_fst.div_const 2).continuousOn
    have hin : ContinuousOn (fun q : ℝ × E3 => (β q.2, max (τ q.2) (q.1 / 2)))
        (Icc (0 : ℝ) 1 ×ˢ (N' \ h '' K.space)) := h1.prodMk h3
    exact hΦc.comp hin fun q hq => ⟨(hinv q.2 hq.2).1, (hlev q.2 hq.2 q.1 hq.1).1,
      (hlev q.2 hq.2 q.1 hq.1).2.le⟩
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let ρ : C(↥(N' \ h '' K.space), ↥(interior N' \ h '' K.space)) :=
    ⟨fun z => ⟨Φ (β z) (max (τ z) (1 / 2)), hGint 1 hone z z.2
      (lt_max_of_lt_right (by norm_num))⟩,
      (hGc.comp_continuous (continuous_const.prodMk continuous_subtype_val)
        fun z => ⟨hone, z.2⟩).subtype_mk _⟩
  let ι : C(↥(interior N' \ h '' K.space), ↥(N' \ h '' K.space)) :=
    ⟨Set.inclusion hWM, continuous_inclusion hWM⟩
  have hsI : ∀ s : unitInterval, (1 - (s : ℝ)) ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨sub_nonneg.mpr s.2.2, sub_le_self _ s.2.1⟩
  let HL : ContinuousMap.Homotopy (ρ.comp ι) (ContinuousMap.id _) :=
    { toFun := fun q => ⟨Φ (β q.2) (max (τ q.2) ((1 - (q.1 : ℝ)) / 2)),
        hGint _ (hsI q.1) q.2 (hWM q.2.2) (lt_max_of_lt_left (hτpos q.2 q.2.2))⟩
      continuous_toFun := (hGc.comp_continuous
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk
          (continuous_subtype_val.comp continuous_snd))
        fun q => ⟨hsI q.1, hWM q.2.2⟩).subtype_mk _
      map_zero_left := fun w => by
        apply Subtype.ext
        simp only [Set.Icc.coe_zero, sub_zero]
        rfl
      map_one_left := fun w => by
        apply Subtype.ext
        simp only [Set.Icc.coe_one, sub_self]
        exact hG0 w (hWM w.2) }
  let HR : ContinuousMap.Homotopy (ι.comp ρ) (ContinuousMap.id _) :=
    { toFun := fun q => ⟨Φ (β q.2) (max (τ q.2) ((1 - (q.1 : ℝ)) / 2)),
        hGM _ (hsI q.1) q.2 q.2.2⟩
      continuous_toFun := (hGc.comp_continuous
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk
          (continuous_subtype_val.comp continuous_snd))
        fun q => ⟨hsI q.1, q.2.2⟩).subtype_mk _
      map_zero_left := fun z => by
        apply Subtype.ext
        simp only [Set.Icc.coe_zero, sub_zero]
        rfl
      map_one_left := fun z => by
        apply Subtype.ext
        simp only [Set.Icc.coe_one, sub_self]
        exact hG0 z z.2 }
  let e : ContinuousMap.HomotopyEquiv ↥(interior N' \ h '' K.space) ↥(N' \ h '' K.space) :=
    { toFun := ι
      invFun := ρ
      left_inv := ⟨HL⟩
      right_inv := ⟨HR⟩ }
  have hbase : e.toFun x = e.toFun x := rfl
  have hbij := fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv e x (e.toFun x) hbase
  have hmaps : FundamentalGroup.mapOfEq e.toFun hbase = FundamentalGroup.map ι x := by
    ext g
    rw [FundamentalGroup.mapOfEq_apply]
    rw [show hbase = rfl from Subsingleton.elim _ _, Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  rw [hmaps] at hbij
  exact hbij

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section33CollarPush.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section33FundamentalGroupBijective.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem section33_fundamentalGroup_map_bijective_of_isTube
    {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3} {C : E3 → Set E3}
    {D Dbd Ec Eint Ebd : Finset E3 → Set E3} {h : E3 → E3}
    {XK : Geometry.SimplicialComplex ℝ E3} (h264 : Moise264Orientable)
    (ht : IsTube K N C D Dbd h N')
    (h2 : IsPolyhedralTubeNeighborhood K h N' Ec Eint Ebd XK)
    (hXc : IsConnected (frontier XK.space))
    (hnoLTD : ∀ Δ : Set E3, ¬ IsLoopTheoremDisk (h '' K.space) N' (frontier XK.space) Δ) :
    ∀ hsub : frontier XK.space ⊆ N' \ h '' K.space, ∀ x : frontier XK.space,
      Function.Bijective (FundamentalGroup.map
        (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ :
          C(frontier XK.space, ↥(N' \ h '' K.space))) x) := by
  intro hsub x
  classical
  let _ : Finite XK.faces := h2.facesFinite.to_subtype
  have hXcl : IsClosed XK.space := (isPolyhedron_space XK).isClosed
  let BX := @boundaryComplex _ _ _ (Classical.decEq _) (2 + 1) XK
  have hFr : frontier XK.space = BX.space := frontier_space_eq_boundaryComplex_space h2.isManifold
  let _ : Finite BX.faces :=
    ((Set.toFinite XK.faces).subset (t := BX.faces) fun _ hs => hs.1).to_subtype
  have hBman : IsCombinatorialManifold 2 BX :=
    isCombinatorialManifold_boundaryComplex XK h2.isManifold
  have hSc : IsCompact (frontier XK.space) :=
    (isPolyhedron_space XK).isCompact.of_isClosed_subset isClosed_frontier hXcl.frontier_subset
  have hlpc : LocallyPathConnectedSpace (frontier XK.space) := by
    rw [hFr]
    exact SimplicialComplex.locallyPathConnectedSpace_geometricSpace BX
  have hpc : PathConnectedSpace (frontier XK.space) := by
    have := isConnected_iff_connectedSpace.mp hXc
    exact PathConnectedSpace.of_locallyPathConnectedSpace
  have hKint : h '' K.space ⊆ interior XK.space :=
    subset_interior_iff_mem_nhdsSet.mpr h2.isNeighborhood
  have hSW : frontier XK.space ⊆ interior N' \ h '' K.space := fun y hy =>
    ⟨h2.subsetInterior (hXcl.frontier_subset hy),
      fun hyK => disjoint_interior_frontier.notMem_of_mem_left (hKint hyK) hy⟩
  have hWo : IsOpen (interior N' \ h '' K.space) :=
    isOpen_interior.sdiff ht.isCompact_image_space.isClosed
  have hWM : interior N' \ h '' K.space ⊆ N' \ h '' K.space := fun z hz =>
    ⟨interior_subset hz.1, hz.2⟩
  have hdisj : Disjoint (interior XK.space) XK.spaceᶜ :=
    disjoint_compl_right.mono_left interior_subset
  have hWS : (interior N' \ h '' K.space) \ frontier XK.space ⊆
      interior XK.space ∪ XK.spaceᶜ := fun z hz => by
    rw [← compl_frontier_eq_interior_union_compl hXcl]
    exact hz.2
  have hWS' : (interior N' \ h '' K.space) \ frontier XK.space ⊆
      XK.spaceᶜ ∪ interior XK.space := fun z hz => Or.symm (hWS hz)
  obtain ⟨Y, Φ, hYc, hΦc, -, hΦK, hΦnK, hΦint, hΦ0, hinj, β, τ, hβc, hτc, hinv⟩ :=
    ht.exists_rayChart
  have hτpos : ∀ z ∈ interior N' \ h '' K.space, 0 < τ z := by
    intro z hz
    obtain ⟨hβ, hτ, heq⟩ := hinv z (hWM hz)
    rcases eq_or_lt_of_le hτ.1 with h0 | h0
    · exfalso
      have h1 : Φ (β z) 0 = z := by
        rw [h0]
        exact heq
      apply hΦ0 _ hβ
      rw [h1]
      exact hz.1
    · exact h0
  have hinvW : ∀ z ∈ interior N' \ h '' K.space,
      β z ∈ Y ∧ τ z ∈ Ioo (0 : ℝ) 1 ∧ Φ (β z) (τ z) = z := fun z hz =>
    ⟨(hinv z (hWM hz)).1, ⟨hτpos z hz, (hinv z (hWM hz)).2.1.2⟩, (hinv z (hWM hz)).2.2⟩
  have hΦW : ∀ b ∈ Y, ∀ t ∈ Ioo (0 : ℝ) 1, Φ b t ∈ interior N' \ h '' K.space :=
    fun b hb t htt => ⟨hΦint b hb t htt, hΦnK b hb t ⟨htt.1.le, htt.2⟩⟩
  have hτeq : ∀ z ∈ interior N' \ h '' K.space, ∀ b ∈ Y, ∀ t ∈ Ico (0 : ℝ) 1,
      Φ b t = z → τ z = t := by
    intro z hz b hb t htt hΦz
    have hq := hinj
      (show (β z, τ z) ∈ Y ×ˢ Ico (0 : ℝ) 1 from ⟨(hinv z (hWM hz)).1, (hinv z (hWM hz)).2.1⟩)
      (show (b, t) ∈ Y ×ˢ Ico (0 : ℝ) 1 from ⟨hb, htt⟩) ((hinv z (hWM hz)).2.2.trans hΦz.symm)
    exact congrArg Prod.snd hq
  have hslice : ∀ b ∈ Y, ContinuousOn (fun t : ℝ => Φ b t) (Icc 0 1) := fun b hb =>
    hΦc.comp (continuousOn_const.prodMk continuousOn_id) fun t htt => ⟨hb, htt⟩
  have hxW := hinvW x (hSW x.2)
  have hxmem : (β x, τ x) ∈ Y ×ˢ Icc (0 : ℝ) 1 := ⟨hxW.1, hxW.2.1.1.le, hxW.2.1.2.le⟩
  have hYI : IsCompact (Y ×ˢ Icc (0 : ℝ) 1) := hYc.prod isCompact_Icc
  have hZin : IsCompact ((Y ×ˢ Icc (0 : ℝ) 1) ∩ (fun q : E3 × ℝ => Φ q.1 q.2) ⁻¹' XK.space) :=
    hYI.of_isClosed_subset (hΦc.preimage_isClosed_of_isClosed hYI.isClosed hXcl)
      inter_subset_left
  have hxZ : (β x, τ x) ∈ (Y ×ˢ Icc (0 : ℝ) 1) ∩ (fun q : E3 × ℝ => Φ q.1 q.2) ⁻¹' XK.space := by
    refine ⟨hxmem, ?_⟩
    change Φ (β x) (τ x) ∈ XK.space
    rw [hxW.2.2]
    exact hXcl.frontier_subset x.2
  obtain ⟨q₀, hq₀, hmin⟩ := hZin.exists_isMinOn ⟨_, hxZ⟩ continuous_snd.continuousOn
  have hq₀le : ∀ q ∈ (Y ×ˢ Icc (0 : ℝ) 1) ∩ (fun q : E3 × ℝ => Φ q.1 q.2) ⁻¹' XK.space,
      q₀.2 ≤ q.2 := fun q hq => isMinOn_iff.mp hmin q hq
  have he0 : 0 < q₀.2 := by
    rcases eq_or_lt_of_le hq₀.1.2.1 with h0 | h0
    · exfalso
      have hmemX : Φ q₀.1 q₀.2 ∈ XK.space := hq₀.2
      rw [← h0] at hmemX
      exact hΦ0 _ hq₀.1.1 (h2.subsetInterior hmemX)
    · exact h0
  have he1 : q₀.2 < 1 := (hq₀le _ hxZ).trans_lt hxW.2.1.2
  have hlevin : ∀ b ∈ Y, Φ b q₀.2 ∉ interior XK.space := by
    intro b hb hbint
    have hev : (fun t : ℝ => Φ b t) ⁻¹' interior XK.space ∈ 𝓝[Icc (0 : ℝ) 1] q₀.2 :=
      hslice b hb q₀.2 ⟨he0.le, he1.le⟩ (isOpen_interior.mem_nhds hbint)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
    have hlt := max_lt (show q₀.2 - ε / 2 < q₀.2 by linarith) (show q₀.2 / 2 < q₀.2 by linarith)
    have htI : max (q₀.2 - ε / 2) (q₀.2 / 2) ∈ Icc (0 : ℝ) 1 :=
      ⟨le_max_of_le_right (by linarith), max_le (by linarith) (by linarith)⟩
    have htb : max (q₀.2 - ε / 2) (q₀.2 / 2) ∈ Metric.ball q₀.2 ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      constructor
      · linarith
      · linarith [le_max_left (q₀.2 - ε / 2) (q₀.2 / 2)]
    have hle := hq₀le (b, max (q₀.2 - ε / 2) (q₀.2 / 2))
      ⟨⟨hb, htI⟩, interior_subset (s := XK.space) (hball ⟨htb, htI⟩)⟩
    exact absurd hle (not_le.mpr hlt)
  have hP₀ : Φ q₀.1 q₀.2 ∈ frontier XK.space := by
    rw [hXcl.frontier_eq]
    exact ⟨hq₀.2, hlevin q₀.1 hq₀.1.1⟩
  have hτP₀ : τ (Φ q₀.1 q₀.2) = q₀.2 := hτeq _ (hSW hP₀) q₀.1 hq₀.1.1 q₀.2 ⟨he0.le, he1⟩ rfl
  have hZout : IsCompact
      ((Y ×ˢ Icc (0 : ℝ) 1) ∩ (fun q : E3 × ℝ => Φ q.1 q.2) ⁻¹' (interior XK.space)ᶜ) :=
    hYI.of_isClosed_subset
      (hΦc.preimage_isClosed_of_isClosed hYI.isClosed isOpen_interior.isClosed_compl)
      inter_subset_left
  have hxZ₂ : (β x, τ x) ∈
      (Y ×ˢ Icc (0 : ℝ) 1) ∩ (fun q : E3 × ℝ => Φ q.1 q.2) ⁻¹' (interior XK.space)ᶜ := by
    refine ⟨hxmem, ?_⟩
    change Φ (β x) (τ x) ∈ (interior XK.space)ᶜ
    rw [hxW.2.2]
    exact fun hxi => disjoint_interior_frontier.notMem_of_mem_left hxi x.2
  obtain ⟨q₂, hq₂, hmax⟩ := hZout.exists_isMaxOn ⟨_, hxZ₂⟩ continuous_snd.continuousOn
  have hq₂ge : ∀ q ∈ (Y ×ˢ Icc (0 : ℝ) 1) ∩ (fun q : E3 × ℝ => Φ q.1 q.2) ⁻¹'
      (interior XK.space)ᶜ, q.2 ≤ q₂.2 := fun q hq => isMaxOn_iff.mp hmax q hq
  have he2pos : 0 < q₂.2 := hxW.2.1.1.trans_le (hq₂ge _ hxZ₂)
  have he21 : q₂.2 < 1 := by
    rcases eq_or_lt_of_le hq₂.1.2.2 with h1 | h1
    · exfalso
      have hmem : Φ q₂.1 q₂.2 ∈ (interior XK.space)ᶜ := hq₂.2
      rw [h1] at hmem
      exact hmem (hKint (hΦK _ hq₂.1.1))
    · exact h1
  have hlevout : ∀ b ∈ Y, Φ b q₂.2 ∈ XK.space := by
    intro b hb
    by_contra hbX
    have hev : (fun t : ℝ => Φ b t) ⁻¹' XK.spaceᶜ ∈ 𝓝[Icc (0 : ℝ) 1] q₂.2 :=
      hslice b hb q₂.2 ⟨he2pos.le, he21.le⟩ (hXcl.isOpen_compl.mem_nhds hbX)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
    have hlt := lt_min (show q₂.2 < q₂.2 + ε / 2 by linarith)
      (show q₂.2 < (q₂.2 + 1) / 2 by linarith)
    have htI : min (q₂.2 + ε / 2) ((q₂.2 + 1) / 2) ∈ Icc (0 : ℝ) 1 :=
      ⟨le_min (by linarith) (by linarith), min_le_of_right_le (by linarith)⟩
    have htb : min (q₂.2 + ε / 2) ((q₂.2 + 1) / 2) ∈ Metric.ball q₂.2 ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      constructor
      · linarith [min_le_left (q₂.2 + ε / 2) ((q₂.2 + 1) / 2)]
      · linarith
    have hle := hq₂ge (b, min (q₂.2 + ε / 2) ((q₂.2 + 1) / 2))
      ⟨⟨hb, htI⟩, fun hint => hball ⟨htb, htI⟩ (interior_subset (s := XK.space) hint)⟩
    exact absurd hle (not_le.mpr hlt)
  have hP₂ : Φ q₂.1 q₂.2 ∈ frontier XK.space := by
    rw [hXcl.frontier_eq]
    exact ⟨hlevout q₂.1 hq₂.1.1, hq₂.2⟩
  have hτP₂ : τ (Φ q₂.1 q₂.2) = q₂.2 :=
    hτeq _ (hSW hP₂) q₂.1 hq₂.1.1 q₂.2 ⟨he2pos.le, he21⟩ rfl
  have hlev₁ : ∀ b ∈ Y, Φ b (τ (Φ q₀.1 q₀.2)) ∈ XK.spaceᶜ ∪ frontier XK.space := by
    intro b hb
    rw [hτP₀]
    by_cases hbX : Φ b q₀.2 ∈ XK.space
    · right
      rw [hXcl.frontier_eq]
      exact ⟨hbX, hlevin b hb⟩
    · exact Or.inl hbX
  have hlev₂ : ∀ b ∈ Y, Φ b (τ (Φ q₂.1 q₂.2)) ∈ interior XK.space ∪ frontier XK.space := by
    intro b hb
    rw [hτP₂]
    by_cases hbi : Φ b q₂.2 ∈ interior XK.space
    · exact Or.inl hbi
    · right
      rw [hXcl.frontier_eq]
      exact ⟨hlevout b hb, hbi⟩
  let ιSW : C(frontier XK.space, ↥(interior N' \ h '' K.space)) :=
    ⟨Set.inclusion hSW, continuous_inclusion hSW⟩
  have h₁ : ∀ (a b : frontier XK.space) (p : Path (Set.inclusion hSW a) (Set.inclusion hSW b)),
      (∀ s, (p s : E3) ∈ interior XK.space ∪ frontier XK.space) →
        ∃ σ : Path a b, p.Homotopic (σ.map (continuous_inclusion hSW)) := by
    intro a b p hp
    exact exists_path_homotopic_map_of_loops ιSW
      (R := {w | (w : E3) ∈ interior XK.space ∪ frontier XK.space})
      (by
        rintro _ ⟨y, rfl⟩
        exact Or.inr y.2)
      ⟨Φ q₀.1 q₀.2, hP₀⟩
      (fun γ hγ => exists_surface_loop_homotopic_of_level hWo hSc hSW isOpen_interior
        hXcl.isOpen_compl hdisj hWS hΦc hΦW (hβc.mono hWM) (hτc.mono hWM) hinvW
        ⟨Φ q₀.1 q₀.2, hP₀⟩ hlev₁ γ hγ) p hp
  have h₂ : ∀ (a b : frontier XK.space) (p : Path (Set.inclusion hSW a) (Set.inclusion hSW b)),
      (∀ s, (p s : E3) ∈ XK.spaceᶜ ∪ frontier XK.space) →
        ∃ σ : Path a b, p.Homotopic (σ.map (continuous_inclusion hSW)) := by
    intro a b p hp
    exact exists_path_homotopic_map_of_loops ιSW
      (R := {w | (w : E3) ∈ XK.spaceᶜ ∪ frontier XK.space})
      (by
        rintro _ ⟨y, rfl⟩
        exact Or.inr y.2)
      ⟨Φ q₂.1 q₂.2, hP₂⟩
      (fun γ hγ => exists_surface_loop_homotopic_of_level hWo hSc hSW hXcl.isOpen_compl
        isOpen_interior hdisj.symm hWS' hΦc hΦW (hβc.mono hWM) (hτc.mono hWM) hinvW
        ⟨Φ q₂.1 q₂.2, hP₂⟩ hlev₂ γ hγ) p hp
  have hsurjSW : Function.Surjective (FundamentalGroup.map ιSW x) := by
    intro g
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
    obtain ⟨σ, hσ⟩ := exists_surface_path_homotopic_of_sides hWo hSc hSW isOpen_interior
      hXcl.isOpen_compl hdisj hWS h₁ h₂ (a := x) (b := x) γ
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk σ), ?_⟩
    refine Eq.trans ?_ (congrArg FundamentalGroup.fromPath hγ)
    exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr hσ).symm
  have hinjSW : Function.Injective (FundamentalGroup.map ιSW x) :=
    injective_fundamentalGroup_map_of_moise264Orientable h264 finrank_euclideanSpace_fin hBman
      (hFr ▸ hXc) hFr.symm hWo hSW (fun Δ r hr hΔ hmeet hb => by
        by_contra hnn
        exact hnoLTD Δ ⟨r, hr, hΔ, hmeet, hb, hnn⟩) x
  let ιWM : C(↥(interior N' \ h '' K.space), ↥(N' \ h '' K.space)) :=
    ⟨Set.inclusion hWM, continuous_inclusion hWM⟩
  have hWMbij := ht.bijective_fundamentalGroup_map_interior_sdiff hWM (ιSW x)
  have hcomp : ∀ g, FundamentalGroup.map (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ :
      C(frontier XK.space, ↥(N' \ h '' K.space))) x g =
      FundamentalGroup.map ιWM (ιSW x) (FundamentalGroup.map ιSW x g) := by
    intro g
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
    rw [show g = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) from
      (congrArg FundamentalGroup.fromPath hγ).symm]
    rfl
  refine ⟨fun g₁ g₂ hg => hinjSW (hWMbij.1 ?_), fun g => ?_⟩
  · rw [← hcomp, ← hcomp]
    exact hg
  · obtain ⟨g', rfl⟩ := hWMbij.2 g
    obtain ⟨g'', rfl⟩ := hsurjSW g'
    exact ⟨g'', hcomp g''⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section33FundamentalGroupBijective.lean ======
