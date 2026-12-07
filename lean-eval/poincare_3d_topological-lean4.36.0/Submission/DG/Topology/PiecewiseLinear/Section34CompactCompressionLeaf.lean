-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34CompressionCases.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34ThroughTube.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompressionOutsideTube.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTraceHomology.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactCompressionBall.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactCompressionCarrier.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactCompressionOutside.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompressionInside.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactCompressionInside.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactCompressionLeaf.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34CompressionTools
import Submission.DG.Topology.PiecewiseLinear.Section34FaceBalls
import Submission.DG.Topology.PiecewiseLinear.Section34TubeArc
import Submission.DG.Topology.PiecewiseLinear.Section34CompressionOutside
import Submission.DG.Topology.PiecewiseLinear.BicollarEmbedding
import Submission.DG.Topology.PiecewiseLinear.ExistsCombinatorialTriangulation
import Submission.DG.Topology.BicollaredComplement
import Submission.DG.Topology.PiecewiseLinear.Section34CompactGeneralPosition
import Submission.DG.Topology.PiecewiseLinear.NonseparatingPolygonCarrier
import Submission.DG.Topology.PiecewiseLinear.Section34CompactTargetCells
import Submission.DG.Topology.PiecewiseLinear.Section34CompactSplitDiskIntersection
import Submission.DG.Topology.PiecewiseLinear.Section34CompactFaceEnvelopes
import Submission.DG.Topology.PiecewiseLinear.Section34FaceBallUpdate
import Submission.DG.Topology.PiecewiseLinear.Section34CompressionPocket
import Submission.DG.Topology.PiecewiseLinear.CurveCrossingGeneralPosition
import Submission.DG.Topology.PiecewiseLinear.CrossingTraceCircles
import Submission.DG.Topology.PiecewiseLinear.Section34FaceTorusCycle

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompressionCases.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

section Dichotomy

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem subset_interior_or_disjoint_sdiff_of_isPLCellOn
    {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (hc : c ∈ (plGroupoid 3).maximalAtlas M) {F Fb Dj Jd : Set M} (hF : IsPLCellOn 3 F Fb)
    (hD : IsPLCellOn 2 Dj Jd) (hFc : F ⊆ c.source) (hDc : Dj ⊆ c.source)
    (hDF : Dj ∩ Fb ⊆ Jd) : Dj \ Jd ⊆ interior F ∨ Disjoint (Dj \ Jd) F := by
  obtain ⟨-, hFfr⟩ := hF.isPLBall_image_chart hc hFc
  obtain ⟨q, hq, hqJ⟩ := hD.exists_isPLHomeomorphOn_image_chart hc hDc
  have hFcomp : IsCompact F := hF.isCompact
  have hfrF : frontier F = Fb := by
    have h1 : c '' frontier F = c '' Fb := by
      rw [c.image_frontier_of_isCompact hFcomp hFc, hFfr]
    have hfrc : frontier F ⊆ c.source := hFcomp.isClosed.frontier_subset.trans hFc
    have hFbc : Fb ⊆ c.source := hF.boundary_subset.trans hFc
    exact (c.injOn.image_eq_image_iff hfrc hFbc).mp h1
  have hJD : Jd ⊆ Dj := hD.boundary_subset
  have hopen : c '' (Dj \ Jd) = q '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) \ stdSimplexBoundary 2) := by
    rw [(c.injOn.mono hDc).image_sdiff_subset hJD, ← hq.image_eq, hqJ,
      hq.bijOn.injOn.image_sdiff_subset (t := stdSimplexBoundary 2) (fun x hx => hx.1)]
  have hconv : Convex ℝ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) \ stdSimplexBoundary 2) := by
    intro x hx y hy a b ha hb hab
    refine ⟨(Convexity.StdSimplex.convex_coordinateSet ℝ (Fin 3)) hx.1 hy.1 ha hb hab, ?_⟩
    rintro ⟨-, i, hi⟩
    have hxi : 0 < x i := lt_of_le_of_ne (hx.1.1 i) fun h => hx.2 ⟨hx.1, i, h.symm⟩
    have hyi : 0 < y i := lt_of_le_of_ne (hy.1.1 i) fun h => hy.2 ⟨hy.1, i, h.symm⟩
    have hsum : (a • x + b • y) i = a * x i + b * y i := by simp
    rw [hsum] at hi
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab
      subst hab
      nlinarith
    · nlinarith [mul_pos ha' hxi, mul_nonneg hb hyi.le]
  have hpcq : IsPreconnected (q '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) \ stdSimplexBoundary 2)) :=
    hconv.isPreconnected.image q (hq.isPiecewiseAffineOn.continuousOn.mono fun x hx => hx.1)
  have hDJc : Dj \ Jd ⊆ c.source := sdiff_subset.trans hDc
  have hpc : IsPreconnected (Dj \ Jd) := by
    have ht : c '' (Dj \ Jd) ⊆ c.target := by
      rintro _ ⟨x, hx, rfl⟩
      exact c.map_source (hDJc hx)
    have h1 := hpcq.image c.symm (hopen ▸ c.continuousOn_symm.mono ht)
    rw [← hopen] at h1
    convert h1 using 1
    exact (c.symm_image_image_of_subset_source hDJc).symm
  have hfr : Disjoint (Dj \ Jd) (frontier F) := by
    rw [hfrF]
    exact Set.disjoint_left.mpr fun x hx hxb => hx.2 (hDF ⟨hx.1, hxb⟩)
  by_cases hne : (Dj \ Jd ∩ F).Nonempty
  · left
    have hsub := IsPreconnected.subset_of_disjoint_frontier hpc hne hfr
    intro x hx
    rw [← hFcomp.isClosed.closure_eq] at hsub
    exact (mem_interior_iff_notMem_frontier (hFcomp.isClosed.closure_eq ▸ hsub hx)).mpr
      (Set.disjoint_left.mp hfr hx)
  · right
    exact Set.disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hne)

end Dichotomy

section Escape

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] {U : Set M₁} {h : M₁ → M₂} {H : Finset Ea → Set M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U} {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁}

theorem exists_tetra_section34Incident_not_incident [FiniteDimensional ℝ Ea]
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd) (s : Section34SimplexIndex 𝒦 3)
    {w : Section34VertexIndex 𝒦 𝒦'} (hw : ¬ Section34Incident w.1 s.1) :
    ∃ t : Section34SimplexIndex 𝒦 4, Section34Incident s.1 t.1 ∧
      ¬ Section34Incident w.1 t.1 := by
  classical
  obtain ⟨hK, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcof⟩ := hcut
  obtain ⟨t₁, hst₁⟩ := hcof s
  have hsub : s.1 ⊆ t₁.1 := by
    intro v hv
    have hvs : ({v} : Finset Ea) ∈ 𝒦.complex.faces :=
      𝒦.complex.down_closed s.2.1 (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v)
    exact mem_of_mem_convexHull_of_singleton_mem 𝒦.complex hvs t₁.2.1
      (hst₁ (Finset.mem_coe.mpr hv))
  obtain ⟨d, hdt, hds⟩ : ∃ d ∈ t₁.1, d ∉ s.1 := by
    by_contra hcon
    push Not at hcon
    have hle := Finset.card_le_card (show t₁.1 ⊆ s.1 from hcon)
    rw [t₁.2.2, s.2.2] at hle
    omega
  have ht₁eq : t₁.1 = insert d s.1 := by
    refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset hdt hsub) ?_).symm
    rw [Finset.card_insert_of_notMem hds, t₁.2.2, s.2.2]
  have hins : insert d s.1 ∈ 𝒦.complex.faces := ht₁eq ▸ t₁.2.1
  obtain ⟨z, hzs, hzd, hz⟩ := 𝒦.exists_insert_mem_faces_ne hK s.2.1 s.2.2 hds hins
  have hzcard : (insert z s.1).card = 4 := by
    rw [Finset.card_insert_of_notMem hzs, s.2.2]
  have hst₂ : Section34Incident s.1 (insert z s.1) := fun x hx =>
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx)))
  by_cases hw₁ : Section34Incident w.1 t₁.1
  · refine ⟨⟨insert z s.1, hz, hzcard⟩, hst₂, fun hw₂ => hw fun x hx => ?_⟩
    have hmem := 𝒦.complex.inter_subset_convexHull t₁.2.1 hz ⟨hw₁ hx, hw₂ hx⟩
    rw [ht₁eq] at hmem
    refine convexHull_mono ?_ hmem
    rintro y ⟨hy1, hy2⟩
    simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe] at hy1 hy2
    rcases hy1 with rfl | hy1
    · rcases hy2 with rfl | hy2
      · exact absurd rfl hzd
      · exact hy2
    · exact hy1
  · exact ⟨t₁, hst₁, hw₁⟩

theorem Section34Exterior.notMem_of_frontier_subset
    {tgtV : Section34VertexIndex 𝒦 𝒦' → Set M₂}
    {fbl : Section34SimplexIndex 𝒦 3 → Set M₂} (hext : Section34Exterior 𝒦 𝒦' h H tgtV fbl)
    {t : Section34SimplexIndex 𝒦 4} {w : Section34VertexIndex 𝒦 𝒦'}
    (hw : ¬ Section34Incident w.1 t.1) {y : M₂} (hy : y ∈ h '' simplexBody 𝒦' w.1)
    (hyH : y ∈ H t.1) {K : Set M₂} (hK : frontier K ⊆ section34TetraObstacle tgtV fbl t)
    (hKH : Disjoint K (frontier (H t.1))) : y ∉ K := by
  obtain ⟨-, -, h3⟩ := hext
  obtain ⟨hyo, hne⟩ := h3 t w hw y hy hyH
  intro hyK
  have hpc : IsPreconnected
      (connectedComponentIn (H t.1 \ section34TetraObstacle tgtV fbl t) y) :=
    isPreconnected_connectedComponentIn
  have hCK := IsPreconnected.subset_of_disjoint_frontier hpc
    ⟨y, mem_connectedComponentIn ⟨hyH, hyo⟩, hyK⟩
    (Set.disjoint_left.mpr fun z hz hzf => (connectedComponentIn_subset _ y hz).2 (hK hzf))
  obtain ⟨z, hzC, hzf⟩ := hne
  exact Set.disjoint_left.mp hKH (hCK hzC) hzf

end Escape

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompressionCases.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ThroughTube.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_param_of_mem_segment_affine {p d x : E3} {lo hi : ℝ} (hlh : lo ≤ hi)
    (hx : x ∈ segment ℝ (p + lo • d) (p + hi • d)) : ∃ s ∈ Icc lo hi, x = p + s • d := by
  rw [segment_eq_image'] at hx
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
  refine ⟨lo + t * (hi - lo), ⟨by nlinarith, by nlinarith⟩, ?_⟩
  have : p + hi • d - (p + lo • d) = (hi - lo) • d := by rw [sub_smul]; abel
  change p + lo • d + t • (p + hi • d - (p + lo • d)) = p + (lo + t * (hi - lo)) • d
  rw [this, smul_smul, add_smul, add_assoc]

theorem segment_affine_subset {p d : E3} {lo hi : ℝ} (hlo : 0 ≤ lo) (hlh : lo ≤ hi)
    (hhi : hi ≤ 1) : segment ℝ (p + lo • d) (p + hi • d) ⊆ segment ℝ p (p + d) := by
  intro x hx
  obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := exists_param_of_mem_segment_affine hlh hx
  rw [segment_eq_image']
  refine ⟨s, ⟨by linarith, by linarith⟩, ?_⟩
  change p + s • (p + d - p) = p + s • d
  rw [add_sub_cancel_left]

theorem isPLBall_sdiff_interior_tube_of_crossing {X W O U : Set E3} (hX : IsPLBall 3 X)
    (hW : IsPLBall 3 W) (hXW : X ⊆ interior W) (hO : IsOpen O) (hU : IsOpen U) (hWU : W ⊆ U)
    {w : ℕ → E3} {N j k : ℕ} {ta tb ρa ρb : ℝ} {na nb : E3}
    (hjk : j ≤ k) (hkN : k < N) (hta0 : 0 < ta) (hta1 : ta < 1) (htb0 : 0 < tb)
    (htb1 : tb < 1) (hkj : k = j → ta < tb)
    (hafter : ∀ s, ta < s → s ≤ 1 → w j + s • (w (j + 1) - w j) ∉ X)
    (hlater : ∀ i, j < i → i < N → ∀ s ∈ Icc (0 : ℝ) 1, w i + s • (w (i + 1) - w i) ∉ X)
    (hbefore : ∀ s, (if k = j then ta else 0) ≤ s → s < tb →
      w k + s • (w (k + 1) - w k) ∈ interior W)
    (hmid : ∀ i, j ≤ i → i < k → ∀ s, (if i = j then ta else 0) ≤ s → s ≤ 1 →
      w i + s • (w (i + 1) - w i) ∈ interior W)
    (hρa : 0 < ρa) (hna : 0 < inner ℝ na (w (j + 1) - w j))
    (hflatX : X ∩ ball (w j + ta • (w (j + 1) - w j)) ρa =
      {x | inner ℝ na (x - (w j + ta • (w (j + 1) - w j))) ≤ 0} ∩
        ball (w j + ta • (w (j + 1) - w j)) ρa)
    (hρb : 0 < ρb) (hnb : 0 < inner ℝ nb (w (k + 1) - w k))
    (hflatW : W ∩ ball (w k + tb • (w (k + 1) - w k)) ρb =
      {x | inner ℝ nb (x - (w k + tb • (w (k + 1) - w k))) ≤ 0} ∩
        ball (w k + tb • (w (k + 1) - w k)) ρb)
    (hsegO : ∀ i < N, segment ℝ (w i) (w (i + 1)) ⊆ O) (hwne : ∀ i < N, w i ≠ w (i + 1))
    (hnonadj : ∀ i i', i' < N → i + 1 < i' →
      Disjoint (segment ℝ (w i) (w (i + 1))) (segment ℝ (w i') (w (i' + 1))))
    (hadj : ∀ i, i + 1 < N →
      segment ℝ (w i) (w (i + 1)) ∩ segment ℝ (w (i + 1)) (w (i + 2)) ⊆ {w (i + 1)})
    (hncol : ∀ i, 0 < i → i < N → w (i + 1) ∉ affineSpan ℝ ({w (i - 1), w i} : Set E3)) :
    ∃ Nt : Set E3, IsCompact Nt ∧ Nt ⊆ O ∩ U ∧ IsPLBall 3 (W \ interior (X ∪ Nt)) := by
  classical
  set d : ℕ → E3 := fun i => w (i + 1) - w i with hd
  have hwd : ∀ i, w (i + 1) = w i + (1 : ℝ) • d i := fun i => by
    rw [one_smul]
    exact (add_sub_cancel (w i) (w (i + 1))).symm
  set b := w k + tb • d k with hbdef
  have hbW : b ∈ W := by
    have := (hflatW.symm.subset ⟨by simp, mem_ball_self hρb⟩).1
    exact this
  obtain ⟨rU, hrU, hrUsub⟩ := Metric.isOpen_iff.mp hU b (hWU hbW)
  set r := min ρb rU with hr
  have hr0 : 0 < r := lt_min hρb hrU
  set μ := min ((1 - tb) / 2) (r / (2 * (‖d k‖ + 1))) with hμ
  have hμ0 : 0 < μ := lt_min (by linarith) (div_pos hr0 (by positivity))
  have hμ1 : μ ≤ (1 - tb) / 2 := min_le_left _ _
  have hμ2 : μ * ‖d k‖ < r := by
    calc μ * ‖d k‖ ≤ r / (2 * (‖d k‖ + 1)) * ‖d k‖ := by
          gcongr
          exact min_le_right _ _
      _ < r := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg (d k)]
  set tp := tb + μ with htp
  have htp1 : tp < 1 := by linarith
  set m := k - j with hm
  have hjm : j + m = k := by omega
  set lo : ℕ → ℝ := fun i => if i = 0 then ta else 0 with hlo
  set hi : ℕ → ℝ := fun i => if i = m then tp else 1 with hhi
  set u' : ℕ → E3 := fun i => if i ≤ m then w (j + i) + lo i • d (j + i)
    else w k + tp • d k with hu'
  have hu'i : ∀ i ≤ m, u' i = w (j + i) + lo i • d (j + i) := fun i hi' => by
    simp only [hu', ite_eq_left hi']
  have hu'succ : ∀ i ≤ m, u' (i + 1) = w (j + i) + hi i • d (j + i) := by
    intro i hi'
    rcases Nat.lt_or_ge i m with him | him
    · have hle : i + 1 ≤ m := him
      rw [hu'i (i + 1) hle]
      simp only [hlo, hhi, ite_eq_right (Nat.succ_ne_zero i), ite_eq_right (Nat.ne_of_lt him), zero_smul,
        add_zero]
      rw [show j + (i + 1) = j + i + 1 by omega, hwd]
    · have him' : i = m := le_antisymm hi' him
      subst him'
      simp only [hu', hhi, ite_eq_right (Nat.not_succ_le_self m), ite_eq_left rfl]
      rw [hjm]
  have hlohi : ∀ i ≤ m, 0 ≤ lo i ∧ lo i < hi i ∧ hi i ≤ 1 := by
    intro i hi'
    simp only [hlo, hhi]
    refine ⟨by split_ifs <;> linarith, ?_, by split_ifs <;> linarith⟩
    split_ifs with h0 hm'
    · have hk : k = j := by omega
      have := hkj hk
      linarith
    · linarith
    · linarith
    · linarith
  have hseg' : ∀ i ≤ m, segment ℝ (u' i) (u' (i + 1)) ⊆ segment ℝ (w (j + i)) (w (j + i + 1)) := by
    intro i hi'
    rw [hu'i i hi', hu'succ i hi', hwd, one_smul]
    exact segment_affine_subset (hlohi i hi').1 (hlohi i hi').2.1.le (hlohi i hi').2.2
  have hdir : ∀ i ≤ m, u' (i + 1) - u' i = (hi i - lo i) • d (j + i) := by
    intro i hi'
    rw [hu'i i hi', hu'succ i hi', sub_smul]
    abel
  have hloj : ∀ i, (if j + i = j then ta else 0) = lo i := by
    intro i
    by_cases h : i = 0
    · subst h
      simp [hlo]
    · rw [ite_eq_right (by omega)]
      simp only [hlo, ite_eq_right h]
  have hlok : (if k = j then ta else 0) = lo m := by
    by_cases h : m = 0
    · rw [ite_eq_left (by omega)]
      simp only [hlo, ite_eq_left h]
    · rw [ite_eq_right (by omega)]
      simp only [hlo, ite_eq_right h]
  have hhim : hi m = tp := by simp only [hhi, ite_eq_left rfl]
  have hhilt : ∀ i < m, hi i = 1 := fun i him => by simp only [hhi, ite_eq_right (Nat.ne_of_lt him)]
  set ν : ℕ → E3 := fun i => if i = 0 then na else
    ‖d (j + i)‖⁻¹ • d (j + i) + ‖d (j + i - 1)‖⁻¹ • d (j + i - 1) with hνdef
  have hbis : ∀ i, 1 ≤ i → i ≤ m →
      0 < inner ℝ (ν i) (d (j + i)) ∧ 0 < inner ℝ (ν i) (d (j + i - 1)) := by
    intro i hi1 him
    have hjiN : j + i < N := by omega
    have hidx : j + i - 1 + 1 = j + i := by omega
    have h1 := hwne (j + i - 1) (by omega)
    rw [hidx] at h1
    have hx : d (j + i - 1) ≠ 0 := by
      simp only [hd, hidx]
      exact sub_ne_zero.mpr (Ne.symm h1)
    have hy : d (j + i) ≠ 0 := by
      simp only [hd]
      exact sub_ne_zero.mpr (Ne.symm (hwne (j + i) hjiN))
    have hxy : ‖d (j + i - 1)‖ • d (j + i) + ‖d (j + i)‖ • d (j + i - 1) ≠ 0 := by
      have := bisector_ne_zero_of_notMem_affineSpan h1 (hncol (j + i) (by omega) hjiN)
      simpa only [hd, hidx] using this
    have := inner_bisector_pos hx hy hxy
    simp only [hνdef, ite_eq_right (by omega : i ≠ 0)]
    exact this
  have hu0 : u' 0 = w j + ta • (w (j + 1) - w j) := by
    rw [hu'i 0 (Nat.zero_le _)]
    simp [hlo, hd]
  have hum : u' m = w k + lo m • d k := by rw [hu'i m le_rfl, hjm]
  have hum1 : u' (m + 1) = w k + tp • d k := by rw [hu'succ m le_rfl, hhim, hjm]
  have hlom : lo m < tb := by
    by_cases h : m = 0
    · simp only [hlo, ite_eq_left h]
      exact hkj (by omega)
    · simp only [hlo, ite_eq_right h]
      exact htb0
  have hlo0 : 0 ≤ lo m := (hlohi m le_rfl).1
  have hcsegO : ∀ i ≤ m, segment ℝ (u' i) (u' (i + 1)) ⊆ O ∩ U := by
    intro i hi' x hx
    refine ⟨hsegO (j + i) (by omega) (hseg' i hi' hx), ?_⟩
    rw [hu'i i hi', hu'succ i hi'] at hx
    obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := exists_param_of_mem_segment_affine (hlohi i hi').2.1.le hx
    rcases Nat.lt_or_ge i m with him | him
    · rw [hhilt i him] at hs2
      exact hWU (interior_subset (hmid (j + i) (by omega) (by omega) s (by rw [hloj]; exact hs1)
        hs2))
    · have him' : i = m := le_antisymm hi' him
      subst him'
      rw [hjm]
      rw [hhim] at hs2
      by_cases hsb : s < tb
      · exact hWU (interior_subset (hbefore s (by rw [hlok]; exact hs1) hsb))
      · push Not at hsb
        apply hrUsub
        rw [mem_ball, dist_eq_norm, hbdef]
        have : w k + s • d k - (w k + tb • d k) = (s - tb) • d k := by rw [sub_smul]; abel
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        have : (s - tb) * ‖d k‖ ≤ μ * ‖d k‖ := by gcongr; linarith
        have := min_le_right ρb rU
        linarith
  have hcsegW : ∀ i < m, segment ℝ (u' i) (u' (i + 1)) ⊆ interior W := by
    intro i him x hx
    rw [hu'i i him.le, hu'succ i him.le, hhilt i him] at hx
    obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := exists_param_of_mem_segment_affine
      (by have := hlohi i him.le; rw [hhilt i him] at this; exact this.2.1.le) hx
    exact hmid (j + i) (by omega) (by omega) s (by rw [hloj]; exact hs1) hs2
  have hcb : b ∈ openSegment ℝ (u' m) (u' (m + 1)) := by
    rw [hum, hum1, openSegment_eq_image']
    refine ⟨(tb - lo m) / (tp - lo m), ⟨div_pos (by linarith) (by linarith),
      (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
    change w k + lo m • d k + ((tb - lo m) / (tp - lo m)) •
      (w k + tp • d k - (w k + lo m • d k)) = b
    have : w k + tp • d k - (w k + lo m • d k) = (tp - lo m) • d k := by rw [sub_smul]; abel
    rw [this, smul_smul, div_mul_cancel₀ _ (by linarith : tp - lo m ≠ 0), hbdef, add_assoc,
      ← add_smul]
    congr 2
    ring
  have hcsegW' : ∀ x ∈ segment ℝ (u' m) (u' (m + 1)), x ∈ frontier W → x = b := by
    intro x hx hxW
    rw [hum, hum1] at hx
    obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := exists_param_of_mem_segment_affine (by linarith) hx
    rcases lt_trichotomy s tb with hsb | hsb | hsb
    · exact absurd (hbefore s (by rw [hlok]; exact hs1) hsb) hxW.2
    · rw [hsb]
    · exfalso
      have hxball : w k + s • d k ∈ ball b ρb := by
        rw [mem_ball, dist_eq_norm, hbdef]
        have : w k + s • d k - (w k + tb • d k) = (s - tb) • d k := by rw [sub_smul]; abel
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
        have : (s - tb) * ‖d k‖ ≤ μ * ‖d k‖ := by gcongr; linarith
        have := min_le_left ρb rU
        linarith
      have hle := (hflatW.subset ⟨hW.isPolyhedron.isClosed.frontier_subset hxW, hxball⟩).1
      change inner ℝ nb (w k + s • d k - (w k + tb • d k)) ≤ 0 at hle
      have : w k + s • d k - (w k + tb • d k) = (s - tb) • d k := by rw [sub_smul]; abel
      rw [this, real_inner_smul_right] at hle
      have := mul_pos (by linarith : 0 < s - tb) hnb
      linarith
  have hcν : ∀ i ≤ m, 0 < inner ℝ (ν i) (u' (i + 1) - u' i) := by
    intro i hi'
    rw [hdir i hi', real_inner_smul_right]
    refine mul_pos (by linarith [(hlohi i hi').2.1]) ?_
    by_cases h : i = 0
    · subst h
      simpa [hνdef, hd] using hna
    · exact (hbis i (by omega) hi').1
  have hcν' : ∀ i < m, 0 < inner ℝ (ν (i + 1)) (u' (i + 1) - u' i) := by
    intro i him
    rw [hdir i him.le, real_inner_smul_right]
    refine mul_pos (by linarith [(hlohi i him.le).2.1]) ?_
    have := (hbis (i + 1) (by omega) him).2
    rwa [show j + (i + 1) - 1 = j + i by omega] at this
  have hcXA : ∀ i ≤ m, ∀ x ∈ segment ℝ (u' i) (u' (i + 1)), x ∈ X → x = u' 0 := by
    intro i hi' x hx hxX
    rw [hu'i i hi', hu'succ i hi'] at hx
    obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := exists_param_of_mem_segment_affine (hlohi i hi').2.1.le hx
    by_cases h : i = 0
    · subst h
      simp only [hlo, ite_eq_left rfl, add_zero] at hs1 ⊢
      rcases hs1.lt_or_eq with hlt | heq
      · exact absurd hxX (hafter s hlt (hs2.trans (hlohi 0 hi').2.2))
      · rw [hu0, ← heq]
    · exfalso
      exact hlater (j + i) (by omega) (by omega) s ⟨(hlohi i hi').1.trans hs1,
        hs2.trans (hlohi i hi').2.2⟩ hxX
  have hcdisj : ∀ i i', i' ≤ m → i + 1 < i' →
      Disjoint (segment ℝ (u' i) (u' (i + 1))) (segment ℝ (u' i') (u' (i' + 1))) := by
    intro i i' hi' hii'
    exact (hnonadj (j + i) (j + i') (by omega) (by omega)).mono (hseg' i (by omega))
      (hseg' i' hi')
  have hcadj : ∀ i < m, segment ℝ (u' i) (u' (i + 1)) ∩ segment ℝ (u' (i + 1)) (u' (i + 2)) ⊆
      {u' (i + 1)} := by
    intro i him x hx
    have h1 := hseg' i him.le hx.1
    have h2 := hseg' (i + 1) him hx.2
    rw [show j + (i + 1) = j + i + 1 by omega] at h2
    have := hadj (j + i) (by omega) ⟨h1, h2⟩
    rw [mem_singleton_iff] at this ⊢
    rw [this, hu'i (i + 1) him, show j + (i + 1) = j + i + 1 by omega]
    simp [hlo]
  have hcnb : 0 < inner ℝ nb (u' (m + 1) - u' m) := by
    rw [hum1, hum]
    have : w k + tp • d k - (w k + lo m • d k) = (tp - lo m) • d k := by rw [sub_smul]; abel
    rw [this, real_inner_smul_right]
    exact mul_pos (by linarith) hnb
  have hcflat : X ∩ ball (u' 0) ρa = {x | inner ℝ (ν 0) (x - u' 0) ≤ 0} ∩ ball (u' 0) ρa := by
    rw [hu0]
    simpa [hνdef] using hflatX
  exact isPLBall_sdiff_interior_union_prismChain (m := m) (u := u') (ν := ν) (b := b)
    (nb := nb) (ρ := ρa) (ρb := ρb) (O := O ∩ U) hX hW hXW (hO.inter hU) hρa hcflat hρb hflatW
    hcsegO hcsegW hcb hcsegW' hcν hcν' hcnb hcXA hcdisj hcadj

theorem disjoint_convexHull_of_card_le_two {A : Set E3} {σ : Finset E3} (hne : σ.Nonempty)
    (hσ : σ.card ≤ 2) (h : ∀ e₁ ∈ σ, ∀ e₂ ∈ σ, Disjoint A (segment ℝ e₁ e₂)) :
    Disjoint A (convexHull ℝ (σ : Set E3)) := by
  have hpos := hne.card_pos
  rcases (show σ.card = 1 ∨ σ.card = 2 by omega) with h1 | h2
  · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
    have := h e (Finset.mem_singleton_self e) e (Finset.mem_singleton_self e)
    rwa [segment_same, ← convexHull_singleton (𝕜 := ℝ), ← Finset.coe_singleton] at this
  · obtain ⟨e₁, e₂, -, rfl⟩ := Finset.card_eq_two.mp h2
    have := h e₁ (Finset.mem_insert_self _ _) e₂
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rwa [← convexHull_pair (𝕜 := ℝ), ← Finset.coe_pair] at this

theorem exists_isPLBall_sdiff_interior_tube {X W K U : Set E3} (S : Finset (E3 × E3))
    (hX : IsPLBall 3 X) (hW : IsPLBall 3 W) (hXW : X ⊆ interior W) (hK : IsClosed K)
    (hU : IsOpen U) (hWU : W ⊆ U) {p q : E3} (hp : p ∈ interior X) (hq : q ∉ W)
    (hpq : JoinedIn Kᶜ p q) :
    ∃ N : Set E3, IsCompact N ∧ N ⊆ U ∧ Disjoint N K ∧
      (∀ e ∈ S, Disjoint N (segment ℝ e.1 e.2)) ∧ IsPLBall 3 (W \ interior (X ∪ N)) := by
  classical
  have hXc : IsClosed X := hX.isPolyhedron.isClosed
  have hWc : IsClosed W := hW.isPolyhedron.isClosed
  obtain ⟨LX, hLXf, hLX⟩ := hX.isPLSphere_frontier.isPolyhedron.exists_simplicialComplex
  obtain ⟨LW, hLWf, hLW⟩ := hW.isPLSphere_frontier.isPolyhedron.exists_simplicialComplex
  have : Finite LX.faces := hLXf.to_subtype
  have : Finite LW.faces := hLWf.to_subtype
  have hex : ∀ τ : Finset E3, ∃ n g : E3, τ.card = 3 → n ≠ 0 ∧
      ∀ x ∈ convexHull ℝ (τ : Set E3), inner ℝ n (x - g) = 0 := by
    intro τ
    by_cases h : τ.card = 3
    · obtain ⟨n, g, hn, hng⟩ := exists_unit_normal_of_card_eq_three h
      refine ⟨n, g, fun _ => ⟨fun h0 => ?_, hng⟩⟩
      rw [h0, norm_zero] at hn
      exact zero_ne_one hn
    · exact ⟨0, 0, fun h' => absurd h' h⟩
  choose nrm g hnrm using hex
  set F : Finset E3 := hLXf.toFinset.biUnion id ∪ hLWf.toFinset.biUnion id ∪
    S.image Prod.fst ∪ S.image Prod.snd with hF
  set ℋ : Set (Set E3) := (fun τ : Finset E3 => {x : E3 | inner ℝ (nrm τ) x =
    inner ℝ (nrm τ) (g τ)}) '' {τ | (τ ∈ LX.faces ∨ τ ∈ LW.faces) ∧ τ.card = 3} with hℋ
  have hℋf : ℋ.Finite :=
    ((hLXf.union hLWf).subset (t := {τ | (τ ∈ LX.faces ∨ τ ∈ LW.faces) ∧ τ.card = 3})
      fun τ hτ => hτ.1).image _
  have hℋc : ∀ B ∈ ℋ, IsClosed B := by
    rintro _ ⟨τ, -, rfl⟩
    exact isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hℋi : ∀ B ∈ ℋ, interior B = ∅ := by
    rintro _ ⟨τ, hτ, rfl⟩
    exact interior_setOf_inner_eq_eq_empty (hnrm τ hτ.2).1 _
  obtain ⟨N, w, hN0, hw0, hwN, hsegK, hwℋ, hgen⟩ := exists_generic_polygonal_path hK
    isOpen_interior hWc.isOpen_compl hp hq hpq F hℋf hℋc hℋi
  obtain ⟨hFd, hnonadj, hadj, hncol⟩ := generic_polygonal_path_facts hgen
  have hnotconv : ∀ k ≤ N, ∀ σ : Finset E3, σ ⊆ F → σ.card ≤ 3 →
      w k ∉ convexHull ℝ (σ : Set E3) := fun k hk σ hσ hc hmem =>
    hgen k hk σ (hσ.trans Finset.subset_union_left) hc (convexHull_subset_affineSpan _ hmem)
  have hfX : ∀ σ ∈ LX.faces, σ ⊆ F := fun σ hσ =>
    (Finset.subset_biUnion_of_mem id (hLXf.mem_toFinset.mpr hσ)).trans
      (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  have hfW : ∀ σ ∈ LW.faces, σ ⊆ F := fun σ hσ =>
    (Finset.subset_biUnion_of_mem id (hLWf.mem_toFinset.mpr hσ)).trans
      (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  have hcX : ∀ σ ∈ LX.faces, σ.card ≤ 3 := fun σ hσ =>
    card_le_three_of_interior_eq_empty LX (by rw [hLX]; exact interior_frontier hXc) hσ
  have hcW : ∀ σ ∈ LW.faces, σ.card ≤ 3 := fun σ hσ =>
    card_le_three_of_interior_eq_empty LW (by rw [hLW]; exact interior_frontier hWc) hσ
  have hvX : ∀ k ≤ N, w k ∉ frontier X := fun k hk hkX => by
    rw [← hLX] at hkX
    obtain ⟨σ, hσ, hkσ⟩ := LX.mem_space_iff.mp hkX
    exact hnotconv k hk σ (hfX σ hσ) (hcX σ hσ) hkσ
  have hvW : ∀ k ≤ N, w k ∉ frontier W := fun k hk hkW => by
    rw [← hLW] at hkW
    obtain ⟨σ, hσ, hkσ⟩ := LW.mem_space_iff.mp hkW
    exact hnotconv k hk σ (hfW σ hσ) (hcW σ hσ) hkσ
  have hwne : ∀ i < N, w i ≠ w (i + 1) := by
    intro i hi h
    apply hgen (i + 1) hi {w i} (by
      intro e he
      rw [Finset.mem_singleton.mp he]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr
        (Nat.lt_succ_self i), rfl⟩)) (by simp)
    rw [← h, Finset.coe_singleton]
    exact mem_affineSpan ℝ (mem_singleton _)
  have hedge : ∀ i < N, ∀ (L : Geometry.SimplicialComplex ℝ E3), (∀ σ ∈ L.faces, σ ⊆ F) →
      ∀ σ ∈ L.faces, σ.card ≤ 2 →
        Disjoint (segment ℝ (w i) (w (i + 1))) (convexHull ℝ (σ : Set E3)) :=
    fun i hi L hLF σ hσ hc => disjoint_convexHull_of_card_le_two (L.nonempty_of_mem_faces hσ)
      hc fun e₁ he₁ e₂ he₂ => hFd i hi e₁ (hLF σ hσ he₁) e₂ (hLF σ hσ he₂)
  have hoff : ∀ k ≤ N, ∀ τ, (τ ∈ LX.faces ∨ τ ∈ LW.faces) → τ.card = 3 →
      inner ℝ (nrm τ) (w k - g τ) ≠ 0 := by
    intro k hk τ hτ hτ3 h0
    apply hwℋ k hk _ ⟨τ, ⟨hτ, hτ3⟩, rfl⟩
    change inner ℝ (nrm τ) (w k) = inner ℝ (nrm τ) (g τ)
    rw [inner_sub_right] at h0
    linarith
  obtain ⟨j, k, ta, tb, hjk, hkN, hta0, hta1, htb0, htb1, hkj, hafr, hafter, hlater, hbfr,
    hbefore, hmid⟩ := exists_crossing_params hXc hWc hXW hN0 (interior_subset hw0) hwN hvX hvW
  obtain ⟨ρa, hρa, na, hna, hflatX⟩ := exists_flat_of_mem_frontier_of_mem_segment hX LX hLX
    (nrm := nrm) (g := g) (fun τ _ hτ3 => hnrm τ hτ3) hta0 hta1 hafr
    (hedge j (by omega) LX hfX) (fun τ hτ hτ3 => hoff j (by omega) τ (Or.inl hτ) hτ3)
    (Or.inl ⟨1 - ta, by linarith, fun s hs1 hs2 => hafter s hs1 (by linarith)⟩)
  have hlow : (if k = j then ta else 0) < tb := by
    split_ifs with h
    · exact hkj h
    · exact htb0
  obtain ⟨ρb, hρb, nb, hnb, hflatW⟩ := exists_flat_of_mem_frontier_of_mem_segment hW LW hLW
    (nrm := nrm) (g := g) (fun τ _ hτ3 => hnrm τ hτ3) htb0 htb1 hbfr
    (hedge k hkN LW hfW) (fun τ hτ hτ3 => hoff k (by omega) τ (Or.inr hτ) hτ3)
    (Or.inr ⟨tb - (if k = j then ta else 0), by linarith, fun s hs1 hs2 =>
      hbefore s (by linarith) hs2⟩)
  set O := Kᶜ ∩ (⋃ e ∈ S, segment ℝ e.1 e.2)ᶜ with hOdef
  have hO : IsOpen O := hK.isOpen_compl.inter
    ((S.finite_toSet.isClosed_biUnion fun e _ =>
      (isCompact_segment_euclidean e.1 e.2).isClosed).isOpen_compl)
  have hsegO : ∀ i < N, segment ℝ (w i) (w (i + 1)) ⊆ O := by
    intro i hi x hx
    refine ⟨hsegK i hi hx, fun hxS => ?_⟩
    obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hxS
    have he1 : e.1 ∈ F := Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ he))
    have he2 : e.2 ∈ F := Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
    exact Set.disjoint_left.mp (hFd i hi e.1 he1 e.2 he2) hx hxe
  obtain ⟨Nt, hNtc, hNtOU, hball⟩ := isPLBall_sdiff_interior_tube_of_crossing hX hW hXW hO hU
    hWU hjk hkN hta0 hta1 htb0 htb1 hkj hafter hlater hbefore hmid hρa hna hflatX hρb hnb
    hflatW hsegO hwne hnonadj hadj hncol
  refine ⟨Nt, hNtc, fun x hx => (hNtOU hx).2, Set.disjoint_left.mpr fun x hx hxK =>
    (hNtOU hx).1.1 hxK, fun e he => Set.disjoint_left.mpr fun x hx hxe =>
    (hNtOU hx).1.2 (mem_iUnion₂.mpr ⟨e, he, hxe⟩), hball⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ThroughTube.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompressionOutsideTube.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem frontier_inter_eq_of_inter_eq {A B V : Set E3} (hV : IsOpen V) (h : A ∩ V = B ∩ V) :
    frontier A ∩ V = frontier B ∩ V := by
  have hcl : ∀ C : Set E3, closure C ∩ V = closure (C ∩ V) ∩ V := by
    intro C
    apply Subset.antisymm
    · rintro x ⟨hx, hxV⟩
      exact ⟨by rw [inter_comm]; exact hV.inter_closure ⟨hxV, hx⟩, hxV⟩
    · exact inter_subset_inter_left _ (closure_mono inter_subset_left)
  have hint : ∀ C : Set E3, interior C ∩ V = interior (C ∩ V) := by
    intro C
    rw [interior_inter, hV.interior_eq]
  ext x
  constructor
  · rintro ⟨⟨hxc, hxi⟩, hxV⟩
    refine ⟨⟨?_, fun hxi' => hxi ?_⟩, hxV⟩
    · have := (hcl A).subset ⟨hxc, hxV⟩
      rw [h] at this
      exact closure_mono inter_subset_left this.1
    · have := (hint B).subset ⟨hxi', hxV⟩
      rw [← h, ← hint A] at this
      exact this.1
  · rintro ⟨⟨hxc, hxi⟩, hxV⟩
    refine ⟨⟨?_, fun hxi' => hxi ?_⟩, hxV⟩
    · have := (hcl B).subset ⟨hxc, hxV⟩
      rw [← h] at this
      exact closure_mono inter_subset_left this.1
    · have := (hint A).subset ⟨hxi', hxV⟩
      rw [h, ← hint B] at this
      exact this.1

theorem frontier_sdiff_interior_of_subset_interior {W X : Set E3} (hWc : IsClosed W)
    (hXc : IsClosed X) (hXcl : closure (interior X) = X) (hXW : X ⊆ interior W) :
    frontier (W \ interior X) = frontier W ∪ frontier X := by
  have hc : IsClosed (W \ interior X) := hWc.sdiff isOpen_interior
  have hint : interior (W \ interior X) = interior W \ X := by
    rw [sdiff_eq, interior_inter, interior_compl, hXcl, ← sdiff_eq]
  rw [hc.frontier_eq, hint, hWc.frontier_eq, hXc.frontier_eq]
  ext x
  constructor
  · rintro ⟨⟨hxW, hxi⟩, hx⟩
    by_cases hxW' : x ∈ interior W
    · right
      have hxX : x ∈ X := by
        by_contra hxX
        exact hx ⟨hxW', hxX⟩
      exact ⟨hxX, hxi⟩
    · exact Or.inl ⟨hxW, hxW'⟩
  · rintro (⟨hxW, hxW'⟩ | ⟨hxX, hxi⟩)
    · refine ⟨⟨hxW, fun h => hxW' (hXW (interior_subset h))⟩, fun h => hxW' h.1⟩
    · exact ⟨⟨interior_subset (hXW hxX), hxi⟩, fun h => h.2 hxX⟩

theorem isConnected_compl_of_isCombinatorialSolidTorus {S : Set E3}
    (hS : IsCombinatorialSolidTorus S) : IsConnected Sᶜ := by
  have hSc : IsCompact S := hS.isPolyhedron.isCompact
  have hΘ : IsPLTorus (frontier S) := hS.isPLTorus_frontier
  obtain ⟨L, hLfin, hLcomb, hLconn, hLspace⟩ := hΘ.exists_combinatorial_triangulation
  let _ : Finite L.faces := hLfin.to_subtype
  have hpoly : IsPolyhedralManifold (n := 3) 2 (frontier S) := by
    have hLt : L.space ⊆ (chartAt (EuclideanSpace ℝ (Fin 3)) (0 : E3)).target := by
      rw [chartAt_self_eq]
      exact subset_univ _
    have h : IsPolyhedralManifold (n := 3) 2
        ((chartAt (EuclideanSpace ℝ (Fin 3)) (0 : E3)).symm '' L.space) :=
      ⟨⟨3, chartPieceOfComplex _ (chart_mem_atlas _ _) L hLt⟩, hLcomb⟩
    rw [← hLspace]
    simpa only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply, image_id] using h
  have hconn : IsConnected (frontier S) := hΘ.isPathConnected.isConnected
  have hbi := hpoly.isBicollared (hpoly.isTwoSided hconn)
  obtain ⟨-, n, hn3, C, -, hCS, hCball, -⟩ := hS
  have hint : (interior S).Nonempty := by
    obtain ⟨p, hp⟩ := (hCball ⟨0, by omega⟩).interior_nonempty
    rw [← hCS]
    exact ⟨p, interior_mono (subset_iUnion (fun i => (C i).space) ⟨0, by omega⟩) hp⟩
  exact isConnected_compl_of_isBicollared_frontier hSc.isClosed
    (hSc.of_isClosed_subset isClosed_frontier hSc.isClosed.frontier_subset) hconn hint
    (nonempty_compl.mpr hSc.ne_univ) hbi

theorem exists_reroute_push_push {M : Type*} [TopologicalSpace M] [T2Space M]
    {c : OpenPartialHomeomorph M E3} {Hs Obs Mk : Set M}
    {R₁ Lr₁ Bh₁ T₁ R₂ Lr₂ Bh₂ T₂ : Set E3} {g₁ g₂ : E3 → E3}
    (hR₁o : IsOpen R₁) (hclR₁ : closure R₁ ⊆ R₁ ∪ Bh₁ ∪ Lr₁)
    (hclR₁c : IsCompact (closure R₁)) (hclR₁t : closure R₁ ⊆ c.target) (hLr₁t : Lr₁ ⊆ c.target)
    (hT₁t : T₁ ⊆ c.target) (hBh₁ : c.symm '' Bh₁ ⊆ Obs)
    (hg₁c : ContinuousOn g₁ (R₁ ∪ Lr₁)) (hg₁Lr : ∀ y ∈ Lr₁, g₁ y = y) (hg₁R : MapsTo g₁ R₁ R₁)
    (hg₁T : ∀ y ∈ R₁, g₁ y ∉ T₁) (hT₁R : T₁ ⊆ R₁ ∪ Bh₁) (hR₁H : c.symm '' R₁ ⊆ Hs)
    (hR₁obs : c.symm '' R₁ ⊆ Obs ∨ Disjoint (c.symm '' R₁) Obs)
    (hR₁fr : Disjoint (c.symm '' R₁) (frontier Hs)) (hMk₁ : Disjoint Mk (c.symm '' R₁))
    (hR₂o : IsOpen R₂) (hclR₂ : closure R₂ ⊆ R₂ ∪ Bh₂ ∪ Lr₂)
    (hclR₂c : IsCompact (closure R₂)) (hclR₂t : closure R₂ ⊆ c.target) (hLr₂t : Lr₂ ⊆ c.target)
    (hT₂t : T₂ ⊆ c.target) (hBh₂ : c.symm '' Bh₂ ⊆ Obs)
    (hg₂c : ContinuousOn g₂ (R₂ ∪ Lr₂)) (hg₂Lr : ∀ y ∈ Lr₂, g₂ y = y) (hg₂R : MapsTo g₂ R₂ R₂)
    (hg₂T : ∀ y ∈ R₂, g₂ y ∉ T₂) (hT₂R : T₂ ⊆ R₂ ∪ Bh₂) (hR₂H : c.symm '' R₂ ⊆ Hs)
    (hR₂obs : c.symm '' R₂ ⊆ Obs ∨ Disjoint (c.symm '' R₂) Obs)
    (hR₂fr : Disjoint (c.symm '' R₂) (frontier Hs)) (hMk₂ : Disjoint Mk (c.symm '' R₂))
    (hR₂T₁ : Disjoint R₂ T₁) :
    ∃ r : M → M, ContinuousOn r (Hs \ Obs) ∧
      MapsTo r (Hs \ Obs) (Hs \ (Obs ∪ c.symm '' (T₁ ∪ T₂))) ∧
      (∀ z ∈ frontier Hs, r z = z) ∧ ∀ y ∈ Mk, r y = y := by
  obtain ⟨r₁, hr₁c, hr₁m, hr₁fr, hr₁k, -⟩ :=
    exists_reroute_push hR₁o hclR₁ hclR₁c hclR₁t hLr₁t hT₁t hBh₁ hg₁c hg₁Lr hg₁R hg₁T hT₁R hR₁H
      hR₁obs hR₁fr hMk₁
  obtain ⟨r₂, hr₂c, hr₂m, hr₂fr, hr₂k, hr₂id, hr₂in⟩ :=
    exists_reroute_push hR₂o hclR₂ hclR₂c hclR₂t hLr₂t hT₂t hBh₂ hg₂c hg₂Lr hg₂R hg₂T hT₂R hR₂H
      hR₂obs hR₂fr hMk₂
  have hR₂t : R₂ ⊆ c.target := subset_closure.trans hclR₂t
  have hr₂Z : ∀ y ∈ Hs \ (Obs ∪ c.symm '' T₁), r₂ y ∉ c.symm '' T₁ := by
    intro y hy
    have hyD : y ∈ Hs \ Obs := ⟨hy.1, fun h' => hy.2 (Or.inl h')⟩
    by_cases hyR : y ∈ c.symm '' R₂
    · obtain ⟨x', hx', hx'e⟩ := hr₂in y hyD hyR
      rintro ⟨x, hx, hxe⟩
      rw [← hxe] at hx'e
      have hxx := c.symm.injOn (hR₂t hx') (hT₁t hx) hx'e
      rw [hxx] at hx'
      exact Set.disjoint_left.mp hR₂T₁ hx' hx
    · rw [hr₂id y hyD hyR]
      exact fun h' => hy.2 (Or.inr h')
  obtain ⟨r, hrc, hrm, hrfr, hrk⟩ :=
    exists_reroute_comp hr₁c hr₁m hr₁fr hr₁k hr₂c hr₂m hr₂fr hr₂k hr₂Z
  refine ⟨r, hrc, fun y hy => ?_, hrfr, hrk⟩
  have h1 := hrm hy
  refine ⟨h1.1, fun h2 => h1.2 ?_⟩
  rw [image_union] at h2
  rcases h2 with h2 | h2 | h2
  · exact Or.inl h2
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h2)

section OutsideTube

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U W : Set M₁} {h : M₁ → M₂} {η ψ : M₁ → ℝ} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {H : Finset Ea → Set M₂}
  {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea} {f₁ : M₁ → M₂}

theorem exists_section34Compression_of_disjoint_of_uncleanPocket
    (hh : Topology.IsEmbedding (U.domRestrict h))
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hctrl : Section34CarrierControl U 𝒦 h η H)
    (hgraph : Section34GraphFrame U W h ψ H 𝒦 𝒦' src cr f₁)
    {fbl fblBd : Section34SimplexIndex 𝒦 3 → Set M₂}
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (s : Section34SimplexIndex 𝒦 3) {w : Section34VertexIndex 𝒦 𝒦'} {Dj Jd : Set M₂}
    (hDcell : IsPLCellOn 2 Dj Jd) (hDw : Dj ⊆ section34VertexBallImage srcBd f₁ w)
    (hDJ : Dj ∩ fblBd s = Jd)
    (hDE : ∀ e : Section34EdgeIndex 𝒦 𝒦', Disjoint Dj (section34SplitDiskImage src f₁ e))
    (hDo : ∀ s' : Section34SimplexIndex 𝒦 3, s' ≠ s → Disjoint (Dj \ Jd) (fbl s'))
    (hout : Disjoint (Dj \ Jd) (fbl s)) (t₀ : Section34SimplexIndex 𝒦 4)
    (hst₀ : Section34Incident s.1 t₀.1) {c : OpenPartialHomeomorph M₂ E3}
    (hc : c ∈ (plGroupoid 3).maximalAtlas M₂) (hHc : H t₀.1 ⊆ c.source)
    (hfsc : fbl s ⊆ c.source)
    (hTc : section34FaceTorus (section34VertexBallImage src f₁) s ⊆ c.source)
    (hTcomp : IsCompact (section34FaceTorus (section34VertexBallImage src f₁) s)) {O₀ : Set M₂}
    (hO₀def : O₀ = interior (H t₀.1) \ ⋃ w' ∈ {w' : Section34VertexIndex 𝒦 𝒦' |
      (section34VertexBallImage src f₁ w' ∩ H t₀.1).Nonempty ∧ ¬ Section34Incident w'.1 s.1},
      section34VertexBallImage src f₁ w') (hO₀ : IsOpen O₀) (hfO₀ : fbl s ⊆ O₀)
    (hSgO₀ : frontier (⋃ w, section34VertexBallImage src f₁ w) ∩ O₀ =
      frontier (section34FaceTorus (section34VertexBallImage src f₁) s) ∩ O₀)
    {Q : Set M₂} (hQcell : IsPLCellOn 3 Q (frontier Q)) (hQfr : frontier Q ⊆ Dj ∪ fblBd s)
    (hQP : Disjoint (interior (fbl s)) Q) (hQH : Q ⊆ interior (H t₀.1))
    (hunclean : ¬ (Disjoint (interior Q)
      (frontier (section34FaceTorus (section34VertexBallImage src f₁) s)) ∧
      ∀ u : Section34VertexIndex 𝒦 𝒦', ¬ Section34Incident u.1 s.1 →
        Disjoint Q (section34VertexBallImage src f₁ u))) :
    ∃ fbl' fblBd' : Section34SimplexIndex 𝒦 3 → Set M₂,
      Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
        (section34SplitDiskImage srcBd f₁) fbl' fblBd' ∧
      (∀ s', s' ≠ s → fbl' s' = fbl s' ∧ fblBd' s' = fblBd s') ∧
      section34TraceCount (section34VertexBallImage src f₁) fblBd' s + 1 ≤
        section34TraceCount (section34VertexBallImage src f₁) fblBd s ∧
      section34CrossingCount (section34SplitDiskImage srcBd f₁) fblBd' s ≤
        section34CrossingCount (section34SplitDiskImage srcBd f₁) fblBd s := by
  classical
  obtain ⟨hfcell, hfrim, hfV, hf4, hf5, -, hf7, -, -, hext⟩ := id hinv
  obtain ⟨-, hsubdiv, hmap, hcell, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hends, -, -⟩ := id hcut
  obtain ⟨-, -, hf₁, -, -, hmark, -, -, hrimT, -, -, -, -, -⟩ := id hgraph
  obtain ⟨hsupp, -, -, -, hHcell, -⟩ := id hctrl
  obtain ⟨hext1, -, hext3⟩ := id hext
  set T := section34FaceTorus (section34VertexBallImage src f₁) s with hTdef
  set Sg := frontier (⋃ w', section34VertexBallImage src f₁ w') with hSgdef
  have hNV : ∀ v : Section34VertexIndex 𝒦 𝒦',
      src (.vertexBall v) ⊆ section34CutNeighborhood src :=
    fun v => subset_iUnion (fun v => src (Section34Label.vertexBall v)) v
  have hVT : ∀ w' : Section34VertexIndex 𝒦 𝒦', Section34Incident w'.1 s.1 →
      section34VertexBallImage src f₁ w' ⊆ T := fun w' hw z hz =>
    mem_iUnion₂.mpr ⟨⟨(s, w'), hw⟩, rfl, hz⟩
  have hTinc : ∀ z ∈ T, ∃ w' : Section34VertexIndex 𝒦 𝒦', Section34Incident w'.1 s.1 ∧
      z ∈ section34VertexBallImage src f₁ w' := by
    intro z hz
    obtain ⟨a, ha, hza⟩ := mem_iUnion₂.mp hz
    refine ⟨a.1.2, ?_, hza⟩
    rw [← ha]
    exact a.2
  have hVc : ∀ w' : Section34VertexIndex 𝒦 𝒦', Section34Incident w'.1 s.1 →
      section34VertexBallImage src f₁ w' ⊆ c.source := fun w' hw => (hVT w' hw).trans hTc
  have hfbs : fblBd s ⊆ fbl s := (hfcell s).boundary_subset
  have hVcell : ∀ w' : Section34VertexIndex 𝒦 𝒦',
      IsPLCellOn 3 (section34VertexBallImage src f₁ w') (section34VertexBallImage srcBd f₁ w') :=
    fun w' => (hcell (.vertexBall w')).image
      (hf₁.mono_of_isPLCellOn (hcell (.vertexBall w')) (hNV w'))
  have hDN : ∀ e : Section34EdgeIndex 𝒦 𝒦',
      src (.splitDisk e) ⊆ section34CutNeighborhood src := by
    intro e
    obtain ⟨w', _, -, -, he⟩ := hends e
    rw [he]
    exact inter_subset_left.trans (hNV w')
  have hJdb : Jd ⊆ fblBd s := by
    rw [← hDJ]
    exact inter_subset_right
  have hJdD : Jd ⊆ Dj := by
    rw [← hDJ]
    exact inter_subset_left
  obtain ⟨yJ, hyJ⟩ : Jd.Nonempty := by
    obtain ⟨P0, r0, u0, -, -, -, hB⟩ := id hDcell
    rw [hB]
    exact ⟨u0 (r0 (Pi.single 0 1)), r0 (Pi.single 0 1),
      ⟨Pi.single 0 1, ⟨Convexity.StdSimplex.single_mem_coordinateSet ℝ 0, 1,
        Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide) (1 : ℝ)⟩, rfl⟩, rfl⟩
  have hDwV : Dj ⊆ section34VertexBallImage src f₁ w := fun z hz =>
    image_mono (hcell (.vertexBall w)).boundary_subset (hDw hz)
  have hwinc : Section34Incident w.1 s.1 := by
    by_contra hn
    have hmem : yJ ∈ fbl s ∩ section34VertexBallImage src f₁ w :=
      ⟨hfbs (hJdb hyJ), hDwV (hJdD hyJ)⟩
    rw [hfV s w hn] at hmem
    exact hmem
  have hDjV : ∀ w' : Section34VertexIndex 𝒦 𝒦', w' ≠ w →
      Disjoint Dj (section34VertexBallImage src f₁ w') := by
    intro w' hw'
    refine Set.disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨a, ha, haz⟩ := image_mono (hcell (.vertexBall w)).boundary_subset (hDw hz)
    obtain ⟨b, hb, hbz⟩ := hz'
    have hEq : b = a := hf₁.injOn (hNV w' hb) (hNV w ha) (hbz.trans haz.symm)
    rw [hEq] at hb
    obtain ⟨e, he⟩ := exists_splitDisk_src_eq_inter_vertexBall hcut hw'.symm ⟨a, ha, hb⟩
    refine Set.disjoint_left.mp (hDE e) hz ⟨a, ?_, haz⟩
    rw [he]
    exact ⟨ha, hb⟩
  have hIfin := finite_setOf_section34Incident_graphIndex hsubdiv (graphSkeletonSpace 𝒦) 1 s.2.1
  have hEfin := finite_setOf_section34Incident_graphIndex hsubdiv (graphSkeletonSpace 𝒦) 2 s.2.1
  have hcT : IsCompact (c '' T) := hTcomp.image_of_continuousOn (c.continuousOn.mono hTc)
  have hTcl : IsClosed (c '' T) := hcT.isClosed
  set Θ := frontier (c '' T) with hΘdef
  have hΘeq : c '' frontier T = Θ := c.image_frontier_of_isCompact hTcomp hTc
  have hfrTc : frontier T ⊆ c.source := hTcomp.isClosed.frontier_subset.trans hTc
  have hΘt : Θ ⊆ c.target := by
    rw [← hΘeq]
    rintro _ ⟨y, hy, rfl⟩
    exact c.map_source (hfrTc hy)
  have hΘtor : IsPLTorus Θ := by
    rw [← hΘeq]
    exact isPLTorus_image_frontier_section34FaceTorus hcut (hgraph.2.2.1) s hc hTc
  have hmemT : ∀ y ∈ c.source, (y ∈ frontier T ↔ c y ∈ Θ) := by
    intro y hy
    rw [← hΘeq]
    constructor
    · exact fun h1 => mem_image_of_mem c h1
    · rintro ⟨y', hy', hyy⟩
      rwa [← c.injOn (hfrTc hy') hy hyy]
  obtain ⟨hPb, hPfr⟩ := (hfcell s).isPLBall_image_chart hc hfsc
  have hmemP : ∀ y ∈ c.source, (y ∈ fblBd s ↔ c y ∈ frontier (c '' fbl s)) := by
    intro y hy
    rw [← hPfr]
    constructor
    · exact fun h1 => mem_image_of_mem c h1
    · rintro ⟨y', hy', hyy⟩
      rwa [← c.injOn (hfsc (hfbs hy')) hy hyy]
  have hmemSg : ∀ y ∈ fbl s, (y ∈ Sg ↔ c y ∈ Θ) := by
    intro y hy
    have hyO := hfO₀ hy
    rw [← hmemT y (hfsc hy)]
    constructor
    · intro h1
      have h2 : y ∈ Sg ∩ O₀ := ⟨h1, hyO⟩
      rw [hSgO₀] at h2
      exact h2.1
    · intro h1
      have h2 : y ∈ frontier T ∩ O₀ := ⟨h1, hyO⟩
      rw [← hSgO₀] at h2
      exact h2.1
  have hcrossΘ : ∀ y ∈ fblBd s ∩ frontier T,
      HasPLCrossingAt (frontier (c '' fbl s)) Θ (c y) := by
    rintro y ⟨hyb, hyT⟩
    have hyO₀ : y ∈ O₀ := hfO₀ (hfbs hyb)
    have hy : y ∈ c.source := hfsc (hfbs hyb)
    have hySg : y ∈ Sg := (hmemSg y (hfbs hyb)).mpr ((hmemT y hy).mp hyT)
    obtain ⟨c', hc', hyc', hcr⟩ := hf5 s y ⟨hyb, hySg⟩
    have hcr' := hcr.image_chart_of_mem_maximalAtlas hc hc' hy hyc'
    refine hcr'.congr ?_ ?_
    · rw [inter_eq_left.mpr (hfbs.trans hfsc), hPfr]
      exact Filter.Eventually.of_forall fun _ => Iff.rfl
    · filter_upwards [eventually_mem_image_inter_source_iff hO₀ hSgO₀ hyO₀ hy] with z hz
      rw [hz, inter_eq_left.mpr hfrTc, hΘeq]
  have hDjc : Dj ⊆ c.source := hDwV.trans (hVc w hwinc)
  obtain ⟨q, hq, hqJ⟩ := hDcell.exists_isPLHomeomorphOn_image_chart hc hDjc
  have hDjfbl : Dj ∩ fbl s = Jd := by
    apply Subset.antisymm
    · rintro z ⟨hzD, hzf⟩
      by_contra hzJ
      exact Set.disjoint_left.mp hout ⟨hzD, hzJ⟩ hzf
    · exact fun z hz => ⟨hJdD hz, hfbs (hJdb hz)⟩
  have hDP : c '' Dj ∩ c '' fbl s = q '' stdSimplexBoundary 2 := by
    rw [← c.injOn.image_inter hDjc hfsc, hDjfbl, hqJ]
  obtain ⟨hVwb, hVwfr⟩ := (hVcell w).isPLBall_image_chart hc (hVc w hwinc)
  have hDV : c '' Dj ⊆ frontier (c '' section34VertexBallImage src f₁ w) := by
    rw [← hVwfr]
    exact image_mono hDw
  obtain ⟨Oo, hOo, hDO, hΘO⟩ : ∃ Oo : Set (EuclideanSpace ℝ (Fin 3)), IsOpen Oo ∧
      c '' Dj ⊆ Oo ∧ Oo ∩ Θ = Oo ∩ frontier (c '' section34VertexBallImage src f₁ w) := by
    have hcl : IsClosed (⋃ w' ∈ {w' : Section34VertexIndex 𝒦 𝒦' |
        Section34Incident w'.1 s.1 ∧ w' ≠ w}, c '' section34VertexBallImage src f₁ w') :=
      (hIfin.subset (t := {w' : Section34VertexIndex 𝒦 𝒦' | Section34Incident w'.1 s.1 ∧ w' ≠ w})
        fun w' hw' => hw'.1).isClosed_biUnion fun w' hw' =>
        ((hVcell w').isCompact.image_of_continuousOn
          (c.continuousOn.mono (hVc w' hw'.1))).isClosed
    have hcTO : c '' T ∩ (⋃ w' ∈ {w' : Section34VertexIndex 𝒦 𝒦' |
        Section34Incident w'.1 s.1 ∧ w' ≠ w}, c '' section34VertexBallImage src f₁ w')ᶜ =
        c '' section34VertexBallImage src f₁ w ∩ (⋃ w' ∈ {w' : Section34VertexIndex 𝒦 𝒦' |
          Section34Incident w'.1 s.1 ∧ w' ≠ w}, c '' section34VertexBallImage src f₁ w')ᶜ := by
      apply Subset.antisymm
      · rintro _ ⟨⟨z, hz, rfl⟩, hzO⟩
        obtain ⟨w', hw', hzw'⟩ := hTinc z hz
        by_cases hww : w' = w
        · subst hww
          exact ⟨⟨z, hzw', rfl⟩, hzO⟩
        · exact (hzO (mem_iUnion₂.mpr ⟨w', ⟨hw', hww⟩, ⟨z, hzw', rfl⟩⟩)).elim
      · exact inter_subset_inter_left _ (image_mono (hVT w hwinc))
    refine ⟨_, hcl.isOpen_compl, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩ hzU
      obtain ⟨w', ⟨hw', hww⟩, ⟨z', hz', hzz⟩⟩ := mem_iUnion₂.mp hzU
      have hzz' := c.injOn (hVc w' hw' hz') (hDjc hz) hzz
      rw [hzz'] at hz'
      exact Set.disjoint_left.mp (hDjV w' hww) hz hz'
    · have h1 := frontier_inter_open_inter (s := c '' T) hcl.isOpen_compl
      have h2 := frontier_inter_open_inter (s := c '' section34VertexBallImage src f₁ w)
        hcl.isOpen_compl
      rw [hcTO] at h1
      change _ ∩ frontier (c '' T) = _
      rw [inter_comm _ (frontier (c '' T)), inter_comm _ (frontier _), ← h1, h2]
  have hDjT : Dj ⊆ frontier T := by
    intro z hz
    have hzc : c z ∈ Oo ∩ frontier (c '' section34VertexBallImage src f₁ w) :=
      ⟨hDO ⟨z, hz, rfl⟩, hDV ⟨z, hz, rfl⟩⟩
    rw [← hΘO] at hzc
    exact (hmemT z (hDjc hz)).mpr hzc.2
  have hJdSg : Jd ⊆ Sg := fun z hz =>
    (hmemSg z (hfbs (hJdb hz))).mpr ((hmemT z (hDjc (hJdD hz))).mp (hDjT (hJdD hz)))
  have hcrossΘJ : ∀ x ∈ q '' stdSimplexBoundary 2,
      HasPLCrossingAt (frontier (c '' fbl s)) Θ x := by
    intro x hx
    rw [← hqJ] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hcrossΘ y ⟨hJdb hy, hDjT (hJdD hy)⟩
  have hcrossVP : ∀ x ∈ q '' stdSimplexBoundary 2,
      HasPLCrossingAt (frontier (c '' section34VertexBallImage src f₁ w))
        (frontier (c '' fbl s)) x := by
    intro x hx
    refine (hcrossΘJ x hx).symm.congr ?_ (Filter.Eventually.of_forall fun _ => Iff.rfl)
    have hxO : x ∈ Oo := by
      rw [← hqJ] at hx
      exact hDO (image_mono hJdD hx)
    filter_upwards [hOo.mem_nhds hxO] with z hz
    constructor
    · intro h1
      have h2 : z ∈ Oo ∩ Θ := ⟨hz, h1⟩
      rw [hΘO] at h2
      exact h2.2
    · intro h1
      have h2 : z ∈ Oo ∩ frontier (c '' section34VertexBallImage src f₁ w) := ⟨hz, h1⟩
      rw [← hΘO] at h2
      exact h2.2
  have hEsc : ∀ e : Section34EdgeIndex 𝒦 𝒦', Section34Incident e.1 s.1 →
      section34SplitDiskImage src f₁ e ⊆ c.source := by
    intro e he
    obtain ⟨u, u', -, hew, hDu⟩ := hends e
    have hue : ((u.1 : Finset Ea) : Set Ea) ⊆ (e.1 : Set Ea) := by
      rw [hew]
      exact subset_union_left
    change f₁ '' src (.splitDisk e) ⊆ c.source
    rw [hDu]
    exact (image_mono inter_subset_left).trans (hVc u (hue.trans he))
  have hEcc : IsClosed (⋃ e ∈ {e : Section34EdgeIndex 𝒦 𝒦' | Section34Incident e.1 s.1},
      c '' section34SplitDiskImage src f₁ e) := hEfin.isClosed_biUnion fun e he =>
    (((hcell (.splitDisk e)).image (hf₁.mono_of_isPLCellOn (hcell (.splitDisk e))
      (hDN e))).isCompact.image_of_continuousOn (c.continuousOn.mono (hEsc e he))).isClosed
  have hDEc : Disjoint (⋃ e ∈ {e : Section34EdgeIndex 𝒦 𝒦' |
      Section34Incident e.1 s.1}, c '' section34SplitDiskImage src f₁ e) (c '' Dj) := by
    refine Set.disjoint_right.mpr fun x hx hxE => ?_
    obtain ⟨e, he, z, hz, hzx⟩ := mem_iUnion₂.mp hxE
    obtain ⟨y, hy, rfl⟩ := hx
    have hzy := c.injOn (hEsc e he hz) (hDjc hy) hzx
    rw [hzy] at hz
    exact Set.disjoint_left.mp (hDE e) hy hz
  have hsTs : ∀ t : Section34SimplexIndex 𝒦 4, Section34Incident s.1 t.1 →
      fbl s ⊆ interior (H t.1) := by
    intro t hst
    refine Subset.trans ?_ (hext1 t)
    unfold section34TetraObstacle
    exact subset_union_of_subset_right
      (subset_iUnion₂ (s := fun s' (_ : Section34Incident s'.1 t.1) => fbl s') s hst) _
  have hTsfin : {t : Section34SimplexIndex 𝒦 4 | Section34Incident s.1 t.1}.Finite := by
    obtain ⟨z, hz⟩ := (hfcell s).nonempty
    have himg : (Subtype.val '' {t : Section34SimplexIndex 𝒦 4 |
        Section34Incident s.1 t.1}).Finite := by
      refine (finite_setOf_carrier_inter_nonempty hctrl t₀.2.1).subset ?_
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨t.2.1, z, interior_subset (hsTs t ht hz), interior_subset (hsTs t₀ hst₀ hz)⟩
    exact himg.of_finite_image Subtype.val_injective.injOn
  have hwt : ∀ t : Section34SimplexIndex 𝒦 4, Section34Incident s.1 t.1 →
      Section34Incident w.1 t.1 :=
    fun t hst => hwinc.trans (convexHull_min hst (convex_convexHull ℝ _))
  have hVwt : ∀ t : Section34SimplexIndex 𝒦 4, Section34Incident s.1 t.1 →
      section34VertexBallImage src f₁ w ⊆ interior (H t.1) := fun t hst =>
    image_vertexBall_subset_interior_of_incident hh hcut hctrl hgraph w t.2.1 (hwt t hst)
  set Qv := ⋃ u ∈ {u : Section34VertexIndex 𝒦 𝒦' | u ≠ w ∧
    (section34VertexBallImage src f₁ u ∩ H t₀.1).Nonempty}, section34VertexBallImage src f₁ u
    with hQvdef
  set Qf := ⋃ s' ∈ {s' : Section34SimplexIndex 𝒦 3 | s' ≠ s ∧ (fbl s' ∩ H t₀.1).Nonempty},
    fbl s' with hQfdef
  have hQvc : IsClosed Qv :=
    ((finite_setOf_vertexBallImage_inter_nonempty hctrl hgraph t₀.2.1).subset
      (t := {u : Section34VertexIndex 𝒦 𝒦' | u ≠ w ∧
        (section34VertexBallImage src f₁ u ∩ H t₀.1).Nonempty})
      fun u hu => hu.2).isClosed_biUnion fun u _ => (hVcell u).isCompact.isClosed
  have hQfc : IsClosed Qf :=
    ((finite_setOf_faceBall_inter_nonempty hcut hctrl hext t₀.2.1).subset
      (t := {s' : Section34SimplexIndex 𝒦 3 | s' ≠ s ∧ (fbl s' ∩ H t₀.1).Nonempty})
      fun s' hs' => hs'.2).isClosed_biUnion fun s' _ => (hfcell s').isCompact.isClosed
  set OM := (⋂ t ∈ {t : Section34SimplexIndex 𝒦 4 | Section34Incident s.1 t.1},
    interior (H t.1)) ∩ O₀ ∩ (Qv ∪ Qf)ᶜ with hOMdef
  have hOMo : IsOpen OM :=
    ((hTsfin.isOpen_biInter fun t _ => isOpen_interior).inter hO₀).inter
      (hQvc.union hQfc).isOpen_compl
  have hDjOM : Dj ⊆ OM := by
    intro z hz
    refine ⟨⟨mem_iInter₂.mpr fun t ht => hVwt t ht (hDwV hz), ?_⟩, ?_⟩
    · rw [hO₀def]
      refine ⟨hVwt t₀ hst₀ (hDwV hz), fun hzQ => ?_⟩
      obtain ⟨u, ⟨-, hu⟩, hzu⟩ := mem_iUnion₂.mp hzQ
      have huw : u ≠ w := fun h => hu (h ▸ hwinc)
      exact Set.disjoint_left.mp (hDjV u huw) hz hzu
    · rintro (hzQ | hzQ)
      · obtain ⟨u, ⟨huw, -⟩, hzu⟩ := mem_iUnion₂.mp hzQ
        exact Set.disjoint_left.mp (hDjV u huw) hz hzu
      · obtain ⟨s', ⟨hs', -⟩, hzs'⟩ := mem_iUnion₂.mp hzQ
        by_cases hzJ : z ∈ Jd
        · have hzN := hf4 s s' (Ne.symm hs') ⟨hfbs (hJdb hzJ), hzs'⟩
          exact (hJdSg hzJ).2 hzN
        · exact Set.disjoint_left.mp (hDo s' hs') ⟨hz, hzJ⟩ hzs'
  set O := c '' (OM ∩ c.source) ∩ Oo with hOdef
  have hOo' : IsOpen O :=
    (c.isOpen_image_of_subset_source (hOMo.inter c.open_source) inter_subset_right).inter hOo
  have hDO' : c '' Dj ⊆ O := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨⟨z, ⟨hDjOM hz, hDjc hz⟩, rfl⟩, hDO ⟨z, hz, rfl⟩⟩
  have hOsymm : ∀ x ∈ O, x ∈ c.target ∧ c.symm x ∈ OM := by
    rintro _ ⟨⟨z, hz, rfl⟩, -⟩
    exact ⟨c.map_source hz.2, by rw [c.left_inv hz.2]; exact hz.1⟩
  obtain ⟨Wc, Xc, Ein, Eout, Bin, Bout, Ain, Aout, Lin, Lout, Tin, Tout, hW, hX, hXW, hPX, hWeq,
    hWf, hXf, hEu, hEi, hEinB, hEoutB, hBAin, hBAout, hBinJ, hBoutJ, hEinc, hEoutc, hAinc,
    hAoutc, hLinc, hLoutc, hBinc, hBoutc, hsubO, hAVF, hLVF, hLinP, hLoutP, hYs, hYsf, R, Lr, g,
    hRo, hRO,
    hLrO, hToutR, hclR, hgc, hgLr, hgR, hgT, hRP, hRVF, hRV, hRY, hclRY, R', Lr', g', hR'o,
    hR'O, hLr'O, hTinR', hclR', hg'c, hg'Lr, hg'R, hg'T, hR'P, hR'VF, hR'V, hR'Y, -, hToutb, hToutf,
    hToutP, hLinT⟩ :=
    exists_compressionShell hPb hVwb hq hDV hDP hcrossVP hEcc hDEc hOo' hDO'
  have hAinO : Ain ⊆ O := fun x hx => hsubO (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx)))))
  have hAoutO : Aout ⊆ O := fun x hx => hsubO (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))
  have hLinO : Lin ⊆ O := fun x hx => hsubO (Or.inl (Or.inl (Or.inl (Or.inr hx))))
  have hLoutO : Lout ⊆ O := fun x hx => hsubO (Or.inl (Or.inl (Or.inr hx)))
  have hTinO : Tin ⊆ O := fun x hx => hsubO (Or.inl (Or.inr hx))
  have hToutO : Tout ⊆ O := fun x hx => hsubO (Or.inr hx)
  have hOt : O ⊆ c.target := fun x hx => (hOsymm x hx).1
  have hOΘ : ∀ x ∈ O, (x ∈ Θ ↔ x ∈ frontier (c '' section34VertexBallImage src f₁ w)) := by
    intro x hx
    constructor
    · intro h1
      have h2 : x ∈ Oo ∩ Θ := ⟨hx.2, h1⟩
      rw [hΘO] at h2
      exact h2.2
    · intro h1
      have h2 : x ∈ Oo ∩ frontier (c '' section34VertexBallImage src f₁ w) := ⟨hx.2, h1⟩
      rw [← hΘO] at h2
      exact h2.2
  have hLΘ : ∀ x ∈ Lin ∪ Lout, x ∉ Θ := by
    intro x hx hxΘ
    have hxO : x ∈ O := hx.elim (fun h => hLinO h) (fun h => hLoutO h)
    exact Set.disjoint_left.mp hLVF hx (Or.inl ((hOΘ x hxO).mp hxΘ))
  have hAΘ : ∀ x ∈ Ain ∪ Aout, x ∈ Θ → x ∈ q '' stdSimplexBoundary 2 := by
    intro x hx hxΘ
    have hxO : x ∈ O := hx.elim (fun h => hAinO h) (fun h => hAoutO h)
    exact hAVF ⟨hx, Or.inl ((hOΘ x hxO).mp hxΘ)⟩
  have hPfrE : frontier (c '' fbl s) = Bin ∪ Ain ∪ (Bout ∪ Aout) := by
    rw [← hEu, hEinB, hEoutB]
  have hOMH : ∀ y ∈ OM, ∀ t : Section34SimplexIndex 𝒦 4, Section34Incident s.1 t.1 →
      y ∈ interior (H t.1) := fun y hy t ht => mem_iInter₂.mp hy.1.1 t ht
  have hOMV : ∀ y ∈ OM, ∀ u : Section34VertexIndex 𝒦 𝒦', u ≠ w →
      y ∉ section34VertexBallImage src f₁ u := by
    intro y hy u hu hyu
    have hyH := hOMH y hy t₀ hst₀
    exact hy.2 (Or.inl (mem_iUnion₂.mpr ⟨u, ⟨hu, y, hyu, interior_subset hyH⟩, hyu⟩))
  have hOMf : ∀ y ∈ OM, ∀ s' : Section34SimplexIndex 𝒦 3, s' ≠ s → y ∉ fbl s' := by
    intro y hy s' hs' hys'
    have hyH := hOMH y hy t₀ hst₀
    exact hy.2 (Or.inr (mem_iUnion₂.mpr ⟨s', ⟨hs', y, hys', interior_subset hyH⟩, hys'⟩))
  have hsplitV : ∀ e : Section34EdgeIndex 𝒦 𝒦', ∀ y ∈ section34SplitDiskImage srcBd f₁ e,
      ∃ u : Section34VertexIndex 𝒦 𝒦', u ≠ w ∧ y ∈ section34VertexBallImage src f₁ u := by
    intro e y hy
    obtain ⟨u, u', huu', -, hDu⟩ := hends e
    obtain ⟨a, ha, rfl⟩ := image_mono (hcell (.splitDisk e)).boundary_subset hy
    rw [hDu] at ha
    by_cases huw : u = w
    · exact ⟨u', fun h => huu' (huw.trans h.symm), a, ha.2, rfl⟩
    · exact ⟨u, huw, a, ha.1, rfl⟩
  have hOsplit : ∀ x ∈ O, ∀ e : Section34EdgeIndex 𝒦 𝒦',
      x ∉ c '' (section34SplitDiskImage srcBd f₁ e ∩ c.source) := by
    rintro x hxO e ⟨y, ⟨hye, hyc⟩, rfl⟩
    obtain ⟨u, hu, hyu⟩ := hsplitV e y hye
    have hyOM := (hOsymm _ hxO).2
    rw [c.left_inv hyc] at hyOM
    exact hOMV y hyOM u hu hyu
  have hJTr : q '' stdSimplexBoundary 2 ⊆ frontier (c '' fbl s) ∩ Θ := by
    intro x hx
    rw [← hqJ] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨(hmemP y (hDjc (hJdD hy))).mp (hJdb hy),
      (hmemT y (hDjc (hJdD hy))).mp (hDjT (hJdD hy))⟩
  have hcy₀ : c yJ ∈ q '' stdSimplexBoundary 2 := by
    rw [← hqJ]
    exact ⟨yJ, hyJ, rfl⟩
  have hZc : frontier (c '' fbl s) ∩ Θ = c '' (fblBd s ∩ frontier T) := by
    rw [c.injOn.image_inter (hfbs.trans hfsc) hfrTc, hPfr, hΘeq]
  have hcTreg : ∀ x ∈ Θ, x ∈ closure (interior (c '' T)) := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ : x ∈ c '' T := hTcl.frontier_subset hx
    obtain ⟨w', hw', hzw'⟩ := hTinc z hz
    obtain ⟨hb', -⟩ := (hVcell w').isPLBall_image_chart hc (hVc w' hw')
    have hcl := hb'.closure_interior_of_finrank (by simp)
    have hzin : c z ∈ closure (interior (c '' section34VertexBallImage src f₁ w')) := by
      rw [hcl]
      exact ⟨z, hzw', rfl⟩
    exact closure_mono (interior_mono (image_mono (hVT w' hw'))) hzin
  have hcrossPΘ : ∀ x ∈ frontier (c '' fbl s) ∩ Θ,
      HasPLCrossingAt (frontier (c '' fbl s)) Θ x := by
    intro x hx
    rw [hZc] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hcrossΘ y hy
  obtain ⟨ι, hιfin, C, hC, hCd, hCeq⟩ := exists_iUnion_isPLSphere_one_of_forall_lineChart
    (hPb.isPolyhedron.frontier.inter hΘtor.1) hcrossPΘ fun x hx =>
      (hcrossPΘ x hx).exists_lineChart hx.1
        (hPb.isPLSphere_frontier.exists_isOpen_inter_homeomorph_of_two hx.1) hTcl (hcTreg x hx.2)
  have hZS : CarriesFirstHomologyOnto (c.symm '' (frontier (c '' fbl s) ∩ Θ)) T := by
    rw [hZc]
    convert hf7 s using 1
    exact c.symm_image_image_of_subset_source (inter_subset_right.trans hfrTc)
  have hΘS : c.symm '' Θ ⊆ T := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← hΘeq] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    rw [c.left_inv (hfrTc hz)]
    exact hTcomp.isClosed.frontier_subset hz
  have hJsph : IsPLSphere 1 (q '' stdSimplexBoundary 2) :=
    hq.isPLSphere_image_stdSimplexBoundary (n := 1)
  have hDΘ : c '' Dj ⊆ Θ := by
    rw [← hΘeq]
    exact image_mono hDjT
  have hJD : q '' stdSimplexBoundary 2 ⊆ c '' Dj :=
    (image_mono (s := stdSimplexBoundary 2)
      (t := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) fun _ hx => hx.1).trans hq.image_eq.subset
  have hDcl : IsClosed (c '' Dj) := (IsPLBall.isPolyhedron ⟨q, hq⟩).isClosed
  have hDJne : (c '' Dj \ q '' stdSimplexBoundary 2).Nonempty :=
    closure_nonempty_iff.mp ⟨c yJ, mem_closure_sdiff_image_stdSimplexBoundary hq hcy₀⟩
  have hDo' : ∀ z ∈ c '' Dj \ q '' stdSimplexBoundary 2, ∃ O' : Set E3, IsOpen O' ∧ z ∈ O' ∧
      O' ∩ Θ ⊆ c '' Dj := by
    intro z hz
    have hS := hVwb.isPLSphere_frontier
    have hint := hS.inter_closure_sdiff_eq_image_stdSimplexBoundary hq hDV
    refine ⟨Oo ∩ (closure (frontier (c '' section34VertexBallImage src f₁ w) \ c '' Dj))ᶜ,
      hOo.inter isClosed_closure.isOpen_compl, ⟨hDO hz.1, fun hzc => hz.2 ?_⟩, ?_⟩
    · rw [← hint]
      exact ⟨hz.1, hzc⟩
    · rintro y ⟨⟨hyO, hycl⟩, hyΘ⟩
      have h2 : y ∈ Oo ∩ Θ := ⟨hyO, hyΘ⟩
      rw [hΘO] at h2
      by_contra hyD
      exact hycl (subset_closure ⟨h2.2, hyD⟩)
  have hΘD : (Θ \ c '' Dj).Nonempty := by
    obtain ⟨p, hp⟩ := hJsph.nonempty
    obtain ⟨U₁, φ, r, hU₁, hpU₁, hr, hφ, hφp, hloc⟩ :=
      exists_quadrantChart hPb hVwb hq hDV hDP hp (hcrossVP p hp)
    have hpOo : p ∈ Oo := hDO (hJD hp)
    have hopen : IsOpen (φ '' (U₁ ∩ Oo)) :=
      hφ.isOpen_image_of_isOpen Metric.isOpen_ball (hU₁.inter hOo) inter_subset_left
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 ⟨p, ⟨hpU₁, hpOo⟩, hφp⟩
    have hmem : ((0 : ℝ), ε / 2, (0 : ℝ)) ∈ Metric.ball (0 : ℝ × ℝ × ℝ) ε := by
      rw [mem_ball_zero_iff, Prod.norm_def, Prod.norm_def]
      simp only [norm_zero, Real.norm_eq_abs]
      have h1 : |ε / 2| < ε := by rw [abs_of_pos (by linarith)]; linarith
      exact max_lt hε (max_lt h1 hε)
    obtain ⟨z, ⟨hzU, hzO⟩, hzφ⟩ := hball hmem
    obtain ⟨h1, -, -, -, h5⟩ := hloc z hzU
    refine ⟨z, ?_, fun hzD => ?_⟩
    · have hzV : z ∈ frontier (c '' section34VertexBallImage src f₁ w) :=
        h1.mpr (by rw [hzφ])
      have h3 : z ∈ Oo ∩ frontier (c '' section34VertexBallImage src f₁ w) := ⟨hzO, hzV⟩
      rw [← hΘO] at h3
      exact h3.2
    · have h6 := (h5.mp hzD).2
      rw [hzφ] at h6
      change ε / 2 ≤ 0 at h6
      linarith
  have hJo : ∃ O' : Set E3, IsOpen O' ∧ q '' stdSimplexBoundary 2 ⊆ O' ∧
      frontier (c '' fbl s) ∩ Θ ∩ O' ⊆ q '' stdSimplexBoundary 2 := by
    refine ⟨(Bin ∪ Bout)ᶜ, (hBinc.union hBoutc).isOpen_compl, fun x hx hxB => ?_, ?_⟩
    · rcases hxB with h | h
      · exact Set.disjoint_left.mp hBinJ h hx
      · exact Set.disjoint_left.mp hBoutJ h hx
    · rintro x ⟨⟨hxP, hxΘ⟩, hxO⟩
      rw [hPfrE] at hxP
      rcases hxP with (hxB | hxA) | (hxB | hxA)
      · exact absurd (Or.inl hxB) hxO
      · exact hAΘ x (Or.inl hxA) hxΘ
      · exact absurd (Or.inr hxB) hxO
      · exact hAΘ x (Or.inr hxA) hxΘ
  have hcarry : CarriesFirstHomologyOnto
      (c.symm '' ((frontier (c '' fbl s) ∩ Θ) \ q '' stdSimplexBoundary 2)) T :=
    hΘtor.carriesFirstHomologyOnto_image_sdiff_of_disk (Tr := frontier (c '' fbl s) ∩ Θ)
      hC hCd hCeq.symm inter_subset_right hJsph.isConnected hJsph.isPolyhedron.isClosed hJTr hJo hDΘ
      hJD hDcl hDJne hDo' hΘD (c.continuousOn_symm.mono hΘt) (c.symm.injOn.mono hΘt) hΘS hZS
  have hy₀ : yJ ∈ fblBd s ∩ Sg := ⟨hJdb hyJ, hJdSg hyJ⟩
  have hPcl : IsClosed (c '' fbl s) := hPb.isPolyhedron.isClosed
  have hPt : c '' fbl s ⊆ c.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact c.map_source (hfsc hz)
  have hsymmP : c.symm '' (c '' fbl s) = fbl s := c.symm_image_image_of_subset_source hfsc
  have hrimP : c '' (h '' simplexRim 𝒦 s.1) ⊆ interior (c '' fbl s) := by
    rw [← c.image_interior_of_subset_source hfsc]
    exact image_mono (hfrim s)
  have hfrH : ∀ t : Section34SimplexIndex 𝒦 4, IsConnected (frontier (H t.1)) := by
    intro t
    obtain ⟨P0, r0, u0, hr0, hu0, hS0, hB0⟩ := hHcell t.1 t.2.1
    rw [hB0]
    exact ((isConnected_stdSimplexBoundary 1).image r0
      (hr0.isPiecewiseAffineOn.continuousOn.mono fun x hx => hx.1)).image u0
      (hu0.continuousOn.mono (by
        rintro _ ⟨x, hx, rfl⟩
        exact hr0.bijOn.mapsTo hx.1))
  have hVobs : ∀ t : Section34SimplexIndex 𝒦 4, Section34Incident s.1 t.1 →
      section34VertexBallImage src f₁ w ⊆
        section34TetraObstacle (section34VertexBallImage src f₁) fbl t := fun t hst z hz =>
    Or.inl (mem_iUnion₂.mpr ⟨⟨(t, w), hwt t hst⟩, rfl, hz⟩)
  have hfobs : ∀ t : Section34SimplexIndex 𝒦 4, Section34Incident s.1 t.1 →
      fbl s ⊆ section34TetraObstacle (section34VertexBallImage src f₁) fbl t := fun t hst z hz =>
    Or.inr (mem_iUnion₂.mpr ⟨s, hst, hz⟩)
  have hPfrf : ∀ x ∈ frontier (c '' fbl s), c.symm x ∈ fbl s := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := hPcl.frontier_subset hx
    rw [c.left_inv (hfsc hz)]
    exact hz
  have hDsymm : c.symm '' (c '' Dj) = Dj := c.symm_image_image_of_subset_source hDjc
  obtain ⟨hHb, -⟩ := (hHcell t₀.1 t₀.2.1).isPLBall_image_chart hc hHc
  have hint₀ : c '' interior (H t₀.1) = interior (c '' H t₀.1) :=
    c.image_interior_of_subset_source hHc
  have hfrY : frontier (Xc ∪ Tin) ⊆ interior (c '' H t₀.1) := by
    rw [hYsf, ← hint₀]
    rintro x (⟨z, hz, rfl⟩ | hx)
    · exact ⟨z, hVwt t₀ hst₀ (hDwV hz), rfl⟩
    · obtain ⟨z, hz, rfl⟩ := hPcl.frontier_subset (hEu.subset (Or.inl hx))
      exact ⟨z, hsTs t₀ hst₀ hz, rfl⟩
  have hYH : Xc ∪ Tin ⊆ interior (c '' H t₀.1) := by
    have hsub := hHb.subset_of_isCompact_frontier_subset hYs.isPolyhedron.isCompact
      (hfrY.trans interior_subset)
    intro x hx
    by_cases hxi : x ∈ interior (Xc ∪ Tin)
    · exact interior_mono hsub hxi
    · exact hfrY ⟨subset_closure hx, hxi⟩
  have hYt : Xc ∪ Tin ⊆ c.target := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := interior_subset (hYH hx)
    exact c.map_source (hHc hz)
  have hXt : Xc ⊆ c.target := fun x hx => hYt (Or.inl hx)
  have hPW : c '' fbl s ⊆ Wc := fun x hx => by
    rw [hWeq]
    exact Or.inl (Or.inl (Or.inl hx))
  have hXW' : Xc ⊆ Wc := fun x hx => by
    rw [hWeq]
    exact Or.inl (Or.inl (Or.inr hx))
  have hTinW : Tin ⊆ Wc := fun x hx => by
    rw [hWeq]
    exact Or.inl (Or.inr hx)
  have hWt : Wc ⊆ c.target := by
    rw [hWeq]
    rintro x (((hx | hx) | hx) | hx)
    · exact hPt hx
    · exact hXt hx
    · exact hYt (Or.inr hx)
    · exact hOt (hToutO hx)
  have hDY : c '' Dj ⊆ Xc ∪ Tin := by
    intro x hx
    have hxf : x ∈ frontier (Xc ∪ Tin) := by
      rw [hYsf]
      exact Or.inl hx
    exact hYs.isPolyhedron.isClosed.frontier_subset hxf
  have hwne : ∀ u : Section34VertexIndex 𝒦 𝒦', ¬ Section34Incident u.1 s.1 → u ≠ w :=
    fun u hu h' => hu (by rw [h']; exact hwinc)
  have hTinM : ∀ x ∈ Tin, c.symm x ∈ OM := fun x hx => (hOsymm x (hTinO hx)).2
  have hToutM : ∀ x ∈ Tout, c.symm x ∈ OM := fun x hx => (hOsymm x (hToutO hx)).2
  have hPsymm : ∀ x ∈ c '' fbl s, c.symm x ∈ fbl s := by
    rintro _ ⟨z, hz, rfl⟩
    rw [c.left_inv (hfsc hz)]
    exact hz
  have hQc : Q ⊆ c.source := hQH.trans (interior_subset.trans hHc)
  obtain ⟨hQb, hQfrc⟩ := hQcell.isPLBall_image_chart hc hQc
  have hQcfr : frontier (c '' Q) ⊆ c '' Dj ∪ frontier (c '' fbl s) := by
    rw [← hQfrc, ← hPfr]
    rintro _ ⟨y, hy, rfl⟩
    rcases hQfr hy with h' | h'
    · exact Or.inl ⟨y, h', rfl⟩
    · exact Or.inr ⟨y, h', rfl⟩
  have hQW : c '' Q ⊆ Wc := hW.subset_of_isCompact_frontier_subset hQb.isPolyhedron.isCompact
    (hQcfr.trans (union_subset (hDY.trans (union_subset hXW' hTinW))
      (hPcl.frontier_subset.trans hPW)))
  have hintQ : interior (c '' Q) = c '' interior Q := (c.image_interior_of_subset_source hQc).symm
  have hQintP : Disjoint (interior (c '' Q)) (c '' fbl s) := by
    have h1 : Disjoint (interior (c '' fbl s)) (c '' Q) := by
      rw [← c.image_interior_of_subset_source hfsc]
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', hyy'⟩
      have hyy := c.injOn (hQc hy') (hfsc (interior_subset hy)) hyy'
      rw [hyy] at hy'
      exact Set.disjoint_left.mp hQP hy hy'
    refine Set.disjoint_left.mpr fun x hxi hxP => ?_
    have hxcl : x ∈ closure (interior (c '' fbl s)) := by
      rw [hPb.closure_interior_of_finrank (by simp)]
      exact hxP
    obtain ⟨z, hzQ, hzP⟩ := mem_closure_iff.mp hxcl _ isOpen_interior hxi
    exact Set.disjoint_left.mp h1 hzP (interior_subset hzQ)
  have hLoutP : ∃ l ∈ Lout, l ∉ c '' fbl s := by
    by_contra hno
    push Not at hno
    have hWP : Wc ⊆ c '' fbl s := hPb.subset_of_isCompact_frontier_subset
      hW.isPolyhedron.isCompact (by
        rw [hWf]
        rintro x (hx | hx)
        · exact hno x hx
        · exact hPcl.frontier_subset (hEu.subset (Or.inr (hEoutB.symm.subset (Or.inl hx)))))
    obtain ⟨y, hy⟩ := hX.interior_nonempty
    have hyP : y ∈ c '' fbl s := hWP (hXW' (interior_subset hy))
    have hycl : y ∈ closure (interior (c '' fbl s)) := by
      rw [hPb.closure_interior_of_finrank (by simp)]
      exact hyP
    obtain ⟨z, hzX, hzP⟩ := mem_closure_iff.mp hycl _ isOpen_interior hy
    exact Set.disjoint_left.mp hPX hzP (interior_subset hzX)
  have hQTout : Disjoint (interior (c '' Q)) (interior Tout) := by
    refine Set.disjoint_left.mpr fun z hzQ hzT => ?_
    have hToutPc : Disjoint (interior Tout) (c '' fbl s) := by
      refine Set.disjoint_left.mpr fun x hx hxP => ?_
      have hxA : x ∈ Aout := by
        rw [← hToutP]
        exact ⟨interior_subset hx, hxP⟩
      have hxfr : x ∈ frontier Tout := by
        rw [hToutf]
        exact Or.inl (Or.inr hxA)
      exact hxfr.2 hx
    have hToutD : Disjoint (interior Tout) (c '' Dj) := by
      refine Set.disjoint_left.mpr fun x hx hxD => ?_
      have hxfr : x ∈ frontier Tout := by
        rw [hToutf]
        exact Or.inl (Or.inl hxD)
      exact hxfr.2 hx
    have hdisj : Disjoint (interior Tout) (frontier (c '' Q)) := by
      refine Set.disjoint_left.mpr fun x hx hxf => ?_
      rcases hQcfr hxf with h' | h'
      · exact Set.disjoint_left.mp hToutD hx h'
      · exact Set.disjoint_left.mp hToutPc hx (hPcl.frontier_subset h')
    have hsub : interior Tout ⊆ interior (c '' Q) :=
      subset_interior_of_isPreconnected_of_disjoint_frontier
        (hToutb.isConnected_interior_of_finrank (by simp)).isPreconnected hdisj ⟨z, hzT, hzQ⟩
    have hToutQ : Tout ⊆ c '' Q := by
      rw [← hToutb.closure_interior_of_finrank (by simp)]
      exact closure_minimal (hsub.trans interior_subset) hQb.isPolyhedron.isClosed
    obtain ⟨l, hlL, hlP⟩ := hLoutP
    have hlT : l ∈ Tout := hToutb.isPolyhedron.isClosed.frontier_subset (by
      rw [hToutf]
      exact Or.inr hlL)
    have hlQ := hToutQ hlT
    have hlW : l ∈ frontier Wc := by
      rw [hWf]
      exact Or.inl hlL
    have hlfr : l ∈ frontier (c '' Q) :=
      ⟨subset_closure hlQ, fun hli => hlW.2 (interior_mono hQW hli)⟩
    rcases hQcfr hlfr with h' | h'
    · exact Set.disjoint_left.mp hLVF (Or.inr hlL) (Or.inl (hDV h'))
    · exact hlP (hPcl.frontier_subset h')
  have hQsub : interior (c '' Q) ⊆ Xc ∪ Tin := by
    intro x hx
    have hxW : x ∈ Wc := hQW (interior_subset hx)
    rw [hWeq] at hxW
    rcases hxW with ((hxP | hxX) | hxT) | hxT
    · exact absurd hxP (Set.disjoint_left.mp hQintP hx)
    · exact Or.inl hxX
    · exact Or.inr hxT
    · by_cases hxi : x ∈ interior Tout
      · exact absurd hxi (Set.disjoint_left.mp hQTout hx)
      · have hxf : x ∈ frontier Tout := ⟨subset_closure hxT, hxi⟩
        rw [hToutf] at hxf
        rcases hxf with (hxD | hxA) | hxL
        · exact hDY hxD
        · exact absurd (hPcl.frontier_subset (hEu.subset (Or.inr (hEoutB.symm.subset
            (Or.inr hxA))))) (Set.disjoint_left.mp hQintP hx)
        · exfalso
          have hlW : x ∈ frontier Wc := by
            rw [hWf]
            exact Or.inl hxL
          exact hlW.2 (interior_mono hQW hx)
  have hz : ∃ z ∈ interior (c '' Q), z ∉ c '' T := by
    rcases not_and_or.mp hunclean with h' | h'
    · rw [not_disjoint_iff] at h'
      obtain ⟨y, hyi, hyT⟩ := h'
      have hyc : y ∈ c.source := hQc (interior_subset hyi)
      have hcyi : c y ∈ interior (c '' Q) := by
        rw [hintQ]
        exact ⟨y, hyi, rfl⟩
      have hcyΘ : c y ∈ Θ := (hmemT y hyc).mp hyT
      have hcl : c y ∈ closure (c '' T)ᶜ := by
        rw [hΘdef, frontier_eq_closure_inter_closure] at hcyΘ
        exact hcyΘ.2
      obtain ⟨z, hzQ, hzT⟩ := mem_closure_iff.mp hcl _ isOpen_interior hcyi
      exact ⟨z, hzQ, hzT⟩
    · push Not at h'
      obtain ⟨u, hu, hne⟩ := h'
      rw [not_disjoint_iff] at hne
      obtain ⟨y, hyQ, hyu⟩ := hne
      have hyc : y ∈ c.source := hQc hyQ
      have hyfr : y ∉ frontier Q := by
        intro hyf
        rcases hQfr hyf with hyD | hyB
        · exact Set.disjoint_left.mp (hDjV u (hwne u hu)) hyD hyu
        · have hmem : y ∈ fbl s ∩ section34VertexBallImage src f₁ u := ⟨hfbs hyB, hyu⟩
          rw [hfV s u hu] at hmem
          exact hmem
      have hyi : y ∈ interior Q := by
        by_contra h''
        exact hyfr ⟨subset_closure hyQ, h''⟩
      have hyV : y ∈ closure (interior (section34VertexBallImage src f₁ u)) :=
        (hVcell u).subset_closure_interior hyu
      have hU' : IsOpen (c.source ∩ c ⁻¹' interior (c '' Q)) :=
        c.isOpen_inter_preimage isOpen_interior
      have hyU' : y ∈ c.source ∩ c ⁻¹' interior (c '' Q) := by
        refine ⟨hyc, ?_⟩
        change c y ∈ interior (c '' Q)
        rw [hintQ]
        exact ⟨y, hyi, rfl⟩
      obtain ⟨y', ⟨hy'c, hy'Q⟩, hy'V⟩ := mem_closure_iff.mp hyV _ hU' hyU'
      refine ⟨c y', hy'Q, ?_⟩
      rintro ⟨t, ht, hte⟩
      have htt := c.injOn (hTc ht) hy'c hte
      rw [htt] at ht
      obtain ⟨w', hw', hy'w'⟩ := hTinc y' ht
      have huw' : u ≠ w' := fun h'' => hu (h'' ▸ hw')
      have hemp := interior_image_vertexBall_inter_image_vertexBall hcut hgraph huw'
      exact (Set.eq_empty_iff_forall_notMem.mp hemp) y' ⟨hy'V, hy'w'⟩
  have hmainp : ∀ x ∈ Xc, x ∉ c '' T → ∃ p ∈ interior Xc, p ∉ c '' T := by
    intro x hx hxT
    have hxcl : x ∈ closure (interior Xc) := by
      rw [hX.closure_interior_of_finrank (by simp)]
      exact hx
    obtain ⟨p, hpT, hpX⟩ := mem_closure_iff.mp hxcl _ hTcl.isOpen_compl hxT
    exact ⟨p, hpX, hpT⟩
  obtain ⟨p, hpX, hpT⟩ : ∃ p ∈ interior Xc, p ∉ c '' T := by
    obtain ⟨z, hzi, hzT⟩ := hz
    rcases hQsub hzi with hzX | hzTin
    · exact hmainp z hzX hzT
    by_cases hzX : z ∈ Xc
    · exact hmainp z hzX hzT
    have hzD : z ∉ c '' Dj := fun h' =>
      hzT (image_mono (hDjT.trans hTcomp.isClosed.frontier_subset) h')
    have hzA : z ∉ Ain := fun h' => Set.disjoint_left.mp hQintP hzi
      (hPcl.frontier_subset (hEu.subset (Or.inl (hEinB.symm.subset (Or.inr h')))))
    have hzR : z ∈ R' := by
      rcases hTinR' hzTin with h' | h' | h'
      · exact h'
      · exact absurd h' hzD
      · exact absurd h' hzA
    have hR'V' : Disjoint R' (c '' section34VertexBallImage src f₁ w) := by
      rcases hR'V with h' | h'
      · exact absurd (image_mono (hVT w hwinc) (h' hzR)) hzT
      · exact h'
    have hz'R := hg'R hzR
    have hz'X : g' z ∈ Xc := by
      rcases interior_subset (hR'Y hz'R) with h' | h'
      · exact h'
      · exact absurd h' (hg'T z hzR)
    refine hmainp (g' z) hz'X ?_
    rintro ⟨t, ht, hte⟩
    obtain ⟨w', hw', htw'⟩ := hTinc t ht
    by_cases hww : w' = w
    · subst hww
      exact Set.disjoint_left.mp hR'V' hz'R ⟨t, htw', hte⟩
    · have hOM := (hOsymm _ (hR'O hz'R)).2
      rw [← hte, c.left_inv (hTc ht)] at hOM
      exact hOMV t hOM w' hww htw'
  have hTsolid := isCombinatorialSolidTorus_image_section34FaceTorus hcut (hgraph.2.2.1) s hc hTc
  have hTconn := isConnected_compl_of_isCombinatorialSolidTorus hTsolid
  obtain ⟨qq, hqq⟩ : (Wc ∪ c '' T)ᶜ.Nonempty :=
    nonempty_compl.mpr (hW.isPolyhedron.isCompact.union hcT).ne_univ
  have hqqW : qq ∉ Wc := fun h' => hqq (Or.inl h')
  have hqqT : qq ∉ c '' T := fun h' => hqq (Or.inr h')
  have hjoin : JoinedIn (c '' T)ᶜ p qq :=
    ((hTcl.isOpen_compl.isConnected_iff_isPathConnected).mp hTconn).joinedIn p hpT qq hqqT
  obtain ⟨Nt, hNtc, -, hNtT, -, hG⟩ := exists_isPLBall_sdiff_interior_tube
    (∅ : Finset (E3 × E3)) hX hW hXW hTcl c.open_target hWt hpX hqqW hjoin
  set G := Wc \ interior (Xc ∪ Nt) with hGdef
  have hNtc' : IsClosed Nt := hNtc.isClosed
  have hGcl : IsClosed G := hW.isPolyhedron.isClosed.sdiff isOpen_interior
  have hGsub : G ⊆ c '' fbl s ∪ (Tin ∪ Tout) := by
    rintro x ⟨hxW, hxi⟩
    rw [hWeq] at hxW
    rcases hxW with ((hxP | hxX) | hxT) | hxT
    · exact Or.inl hxP
    · have hxf : x ∈ frontier Xc :=
        ⟨subset_closure hxX, fun h' => hxi (interior_mono subset_union_left h')⟩
      rw [hXf] at hxf
      rcases hxf with hxL | hxB
      · exact Or.inr (Or.inl (hLinT hxL))
      · exact Or.inl (hPcl.frontier_subset (hEu.subset (Or.inl (hEinB.symm.subset
          (Or.inl hxB)))))
    · exact Or.inr (Or.inl hxT)
    · exact Or.inr (Or.inr hxT)
  have hGt : G ⊆ c.target := fun x hx => hWt hx.1
  have hGN : G ∩ Ntᶜ = (Wc \ interior Xc) ∩ Ntᶜ := by
    ext x
    constructor
    · rintro ⟨⟨hxW, hxi⟩, hxN⟩
      exact ⟨⟨hxW, fun h' => hxi (interior_mono subset_union_left h')⟩, hxN⟩
    · rintro ⟨⟨hxW, hxi⟩, hxN⟩
      refine ⟨⟨hxW, fun h' => hxi ?_⟩, hxN⟩
      have hO' : IsOpen (interior (Xc ∪ Nt) ∩ Ntᶜ) := isOpen_interior.inter hNtc'.isOpen_compl
      exact interior_maximal (t := interior (Xc ∪ Nt) ∩ Ntᶜ)
        (fun y hy => (interior_subset hy.1).resolve_right hy.2) hO'
        ⟨h', hxN⟩
  have hfrG : frontier G ∩ Ntᶜ = (Lout ∪ Bout ∪ (Lin ∪ Bin)) ∩ Ntᶜ := by
    rw [frontier_inter_eq_of_inter_eq hNtc'.isOpen_compl hGN,
      frontier_sdiff_interior_of_subset_interior hW.isPolyhedron.isClosed
        hX.isPolyhedron.isClosed (hX.closure_interior_of_finrank (by simp)) hXW, hWf, hXf]
  have hΘT : Θ ⊆ c '' T := hTcl.frontier_subset
  have hGΘ : frontier G ∩ Θ = (Bin ∪ Bout) ∩ Θ := by
    ext x
    constructor
    · rintro ⟨hxf, hxΘ⟩
      have hxN : x ∉ Nt := fun h' => Set.disjoint_left.mp hNtT h' (hΘT hxΘ)
      rcases (hfrG.subset ⟨hxf, hxN⟩).1 with (hxL | hxB) | (hxL | hxB)
      · exact absurd hxΘ (hLΘ x (Or.inr hxL))
      · exact ⟨Or.inr hxB, hxΘ⟩
      · exact absurd hxΘ (hLΘ x (Or.inl hxL))
      · exact ⟨Or.inl hxB, hxΘ⟩
    · rintro ⟨hxB, hxΘ⟩
      have hxN : x ∉ Nt := fun h' => Set.disjoint_left.mp hNtT h' (hΘT hxΘ)
      refine ⟨(hfrG.symm.subset ⟨?_, hxN⟩).1, hxΘ⟩
      rcases hxB with hxB | hxB
      · exact Or.inr (Or.inr hxB)
      · exact Or.inl (Or.inr hxB)
  have hBΘ : (Bin ∪ Bout) ∩ Θ = (frontier (c '' fbl s) ∩ Θ) \ q '' stdSimplexBoundary 2 := by
    ext x
    constructor
    · rintro ⟨hxB, hxΘ⟩
      refine ⟨⟨?_, hxΘ⟩, fun hxJ => ?_⟩
      · rcases hxB with hxB | hxB
        · exact hEu.subset (Or.inl (hEinB.symm.subset (Or.inl hxB)))
        · exact hEu.subset (Or.inr (hEoutB.symm.subset (Or.inl hxB)))
      · rcases hxB with hxB | hxB
        · exact Set.disjoint_left.mp hBinJ hxB hxJ
        · exact Set.disjoint_left.mp hBoutJ hxB hxJ
    · rintro ⟨⟨hxP, hxΘ⟩, hxJ⟩
      rw [hPfrE] at hxP
      rcases hxP with (hxB | hxA) | (hxB | hxA)
      · exact ⟨Or.inl hxB, hxΘ⟩
      · exact absurd (hAΘ x (Or.inl hxA) hxΘ) hxJ
      · exact ⟨Or.inr hxB, hxΘ⟩
      · exact absurd (hAΘ x (Or.inr hxA) hxΘ) hxJ
  set Oc := (Nt ∪ (Lin ∪ Lout) ∪ (Ain ∪ Aout))ᶜ with hOcdef
  have hOc : IsOpen Oc :=
    ((hNtc'.union (hLinc.union hLoutc)).union (hAinc.union hAoutc)).isOpen_compl
  have hOcN : Oc ⊆ Ntᶜ := fun x hx h' => hx (Or.inl (Or.inl h'))
  have hfrO : frontier G ∩ Oc = frontier (c '' fbl s) ∩ Oc := by
    ext x
    constructor
    · rintro ⟨hxf, hxO⟩
      refine ⟨?_, hxO⟩
      rw [hPfrE]
      rcases (hfrG.subset ⟨hxf, hOcN hxO⟩).1 with (hxL | hxB) | (hxL | hxB)
      · exact absurd (Or.inl (Or.inr (Or.inr hxL))) hxO
      · exact Or.inr (Or.inl hxB)
      · exact absurd (Or.inl (Or.inr (Or.inl hxL))) hxO
      · exact Or.inl (Or.inl hxB)
    · rintro ⟨hxP, hxO⟩
      refine ⟨(hfrG.symm.subset ⟨?_, hOcN hxO⟩).1, hxO⟩
      rw [hPfrE] at hxP
      rcases hxP with (hxB | hxA) | (hxB | hxA)
      · exact Or.inr (Or.inr hxB)
      · exact absurd (Or.inr (Or.inl hxA)) hxO
      · exact Or.inl (Or.inr hxB)
      · exact absurd (Or.inr (Or.inr hxA)) hxO
  have hk2 : frontier G ∩ Θ ⊆ Oc := by
    intro x hx
    rw [hGΘ] at hx
    obtain ⟨hxB, hxΘ⟩ := hx
    rintro ((hxN | hxL | hxL) | hxA | hxA)
    · exact Set.disjoint_left.mp hNtT hxN (hΘT hxΘ)
    · exact hLΘ x (Or.inl hxL) hxΘ
    · exact hLΘ x (Or.inr hxL) hxΘ
    · have hxJ := hAΘ x (Or.inl hxA) hxΘ
      rcases hxB with hxB | hxB
      · exact Set.disjoint_left.mp hBinJ hxB hxJ
      · exact Set.disjoint_left.mp hBoutJ hxB hxJ
    · have hxJ := hAΘ x (Or.inr hxA) hxΘ
      rcases hxB with hxB | hxB
      · exact Set.disjoint_left.mp hBinJ hxB hxJ
      · exact Set.disjoint_left.mp hBoutJ hxB hxJ
  have hk4 : ∀ e : Section34EdgeIndex 𝒦 𝒦',
      frontier G ∩ c '' (section34SplitDiskImage srcBd f₁ e ∩ c.source) ⊆ Oc := by
    rintro e x ⟨hxf, hxE⟩ ((hxN | hxL | hxL) | hxA | hxA)
    · rcases hGsub (hGcl.frontier_subset hxf) with hxP | hxT | hxT
      · obtain ⟨y, ⟨hye, hyc⟩, rfl⟩ := hxE
        have hyf : y ∈ fbl s := by
          obtain ⟨y', hy', hyy⟩ := hxP
          rw [← c.injOn (hfsc hy') hyc hyy]
          exact hy'
        obtain ⟨u, u', -, -, hDu⟩ := hends e
        obtain ⟨a, ha, hay⟩ := image_mono (hcell (.splitDisk e)).boundary_subset hye
        rw [hDu] at ha
        have hyu : y ∈ section34VertexBallImage src f₁ u := ⟨a, ha.1, hay⟩
        have hinc : Section34Incident u.1 s.1 := by
          by_contra hn
          have hmem : y ∈ fbl s ∩ section34VertexBallImage src f₁ u := ⟨hyf, hyu⟩
          rw [hfV s u hn] at hmem
          exact hmem
        exact Set.disjoint_left.mp hNtT hxN ⟨y, hVT u hinc hyu, rfl⟩
      · exact hOsplit x (hTinO hxT) e hxE
      · exact hOsplit x (hToutO hxT) e hxE
    · exact hOsplit x (hLinO hxL) e hxE
    · exact hOsplit x (hLoutO hxL) e hxE
    · exact hOsplit x (hAinO hxA) e hxE
    · exact hOsplit x (hAoutO hxA) e hxE
  have hk3 : frontier G ∩ Θ = frontier (c '' fbl s) ∩ Θ ∩ (Bin ∪ Bout) := by
    rw [hGΘ]
    ext x
    constructor
    · rintro ⟨hxB, hxΘ⟩
      refine ⟨⟨?_, hxΘ⟩, hxB⟩
      rcases hxB with hxB | hxB
      · exact hEu.subset (Or.inl (hEinB.symm.subset (Or.inl hxB)))
      · exact hEu.subset (Or.inr (hEoutB.symm.subset (Or.inl hxB)))
    · rintro ⟨⟨-, hxΘ⟩, hxB⟩
      exact ⟨hxB, hxΘ⟩
  have hBP : Bin ∪ Bout ⊆ frontier (c '' fbl s) := by
    rintro x (hx | hx)
    · exact hEu.subset (Or.inl (hEinB.symm.subset (Or.inl hx)))
    · exact hEu.subset (Or.inr (hEoutB.symm.subset (Or.inl hx)))
  have hSel : IsCompact (Bin ∪ Bout) :=
    (hPb.isPolyhedron.isCompact.of_isClosed_subset isClosed_frontier
      hPcl.frontier_subset).of_isClosed_subset (hBinc.union hBoutc) hBP
  have hSelt : Bin ∪ Bout ⊆ c.target := fun x hx => hPt (hPcl.frontier_subset (hBP hx))
  have hy₀S : c yJ ∉ Bin ∪ Bout := by
    rintro (h' | h')
    · exact Set.disjoint_left.mp hBinJ h' hcy₀
    · exact Set.disjoint_left.mp hBoutJ h' hcy₀
  have h7 : CarriesFirstHomologyOnto (c.symm '' (frontier G ∩ Θ)) T := by
    rw [hGΘ, hBΘ]
    exact hcarry
  have hrimG : c '' (h '' simplexRim 𝒦 s.1) ⊆ interior G := by
    intro x hx
    have hxP := hrimP hx
    have hxT : x ∈ c '' T := by
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨y, interior_subset (hrimT s hy), rfl⟩
    have hxN : x ∉ Nt := fun h' => Set.disjoint_left.mp hNtT h' hxT
    have hO' : IsOpen (interior (c '' fbl s) ∩ Ntᶜ) := isOpen_interior.inter hNtc'.isOpen_compl
    refine interior_maximal (t := interior (c '' fbl s) ∩ Ntᶜ) (s := G) (fun y hy => ?_) hO'
      ⟨hxP, hxN⟩
    refine ⟨hPW (interior_subset hy.1), fun h' => ?_⟩
    rcases interior_subset h' with h'' | h''
    · exact Set.disjoint_left.mp hPX hy.1 h''
    · exact hy.2 h''
  have hGO₀ : c.symm '' G ⊆ O₀ := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hGsub hx with hxP | hxT | hxT
    · exact hfO₀ (hPsymm x hxP)
    · exact (hTinM x hxT).1.2
    · exact (hToutM x hxT).1.2
  have hGZ : c.symm '' G ⊆ fbl s ∪ c.symm '' (Tin ∪ Tout) := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hGsub hx with hxP | hxT
    · exact Or.inl (hPsymm x hxP)
    · exact Or.inr ⟨x, hxT, rfl⟩
  have hZV : ∀ u : Section34VertexIndex 𝒦 𝒦', ¬ Section34Incident u.1 s.1 →
      Disjoint (c.symm '' (Tin ∪ Tout)) (section34VertexBallImage src f₁ u) := by
    intro u hu
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx | hx, rfl⟩ hxu
    · exact hOMV _ (hTinM x hx) u (hwne u hu) hxu
    · exact hOMV _ (hToutM x hx) u (hwne u hu) hxu
  have hZs : ∀ s', s' ≠ s → c.symm '' (Tin ∪ Tout) ∩ fbl s' ⊆
      interior (⋃ w', section34VertexBallImage src f₁ w') := by
    rintro s' hs' _ ⟨⟨x, hx | hx, rfl⟩, hy⟩
    · exact absurd hy (hOMf _ (hTinM x hx) s' hs')
    · exact absurd hy (hOMf _ (hToutM x hx) s' hs')
  have hZH : ∀ t : Section34SimplexIndex 𝒦 4, Section34Incident s.1 t.1 →
      c.symm '' (Tin ∪ Tout) ⊆ interior (H t.1) := by
    intro t hst
    rintro _ ⟨x, hx | hx, rfl⟩
    · exact hOMH _ (hTinM x hx) t hst
    · exact hOMH _ (hToutM x hx) t hst
  have hRM : ∀ S : Set E3, S ⊆ O → ∀ y ∈ c.symm '' S, y ∈ OM := by
    rintro S hSO _ ⟨x, hx, rfl⟩
    exact (hOsymm x (hSO hx)).2
  have hbdd : ∀ S : Set E3, S ⊆ O → closure S ⊆ c '' H t₀.1 := by
    intro S hSO
    refine closure_minimal (fun x hx => ?_) hHb.isPolyhedron.isClosed
    obtain ⟨⟨z, hz, rfl⟩, -⟩ := hSO hx
    exact ⟨z, interior_subset (hOMH z hz.1 t₀ hst₀), rfl⟩
  have hbddc : ∀ S : Set E3, S ⊆ O → IsCompact (closure S) := fun S hSO =>
    hHb.isPolyhedron.isCompact.of_isClosed_subset isClosed_closure (hbdd S hSO)
  have hbddt : ∀ S : Set E3, S ⊆ O → closure S ⊆ c.target := by
    intro S hSO x hx
    obtain ⟨z, hz, rfl⟩ := hbdd S hSO hx
    exact c.map_source (hHc hz)
  have hr : ∀ t : Section34SimplexIndex 𝒦 4, Section34Incident s.1 t.1 → ∃ r : M₂ → M₂,
      ContinuousOn r (H t.1 \ section34TetraObstacle (section34VertexBallImage src f₁) fbl t) ∧
      MapsTo r (H t.1 \ section34TetraObstacle (section34VertexBallImage src f₁) fbl t)
        (H t.1 \ (section34TetraObstacle (section34VertexBallImage src f₁) fbl t ∪
          c.symm '' (Tin ∪ Tout))) ∧
      (∀ z ∈ frontier (H t.1), r z = z) ∧
      ∀ u : Section34VertexIndex 𝒦 𝒦', ¬ Section34Incident u.1 t.1 →
        ∀ y ∈ h '' simplexBody 𝒦' u.1, r y = y := by
    intro t hst
    set Obs := section34TetraObstacle (section34VertexBallImage src f₁) fbl t with hObsdef
    set Mk := ⋃ (u : Section34VertexIndex 𝒦 𝒦') (_ : ¬ Section34Incident u.1 t.1),
      h '' simplexBody 𝒦' u.1 with hMkdef
    have hMkV : ∀ y ∈ Mk, ∃ u : Section34VertexIndex 𝒦 𝒦', ¬ Section34Incident u.1 s.1 ∧
        u ≠ w ∧ y ∈ section34VertexBallImage src f₁ u := by
      intro y hy
      obtain ⟨u, hu, hyu⟩ := mem_iUnion₂.mp hy
      have hus : ¬ Section34Incident u.1 s.1 := fun h' =>
        hu (h'.trans (convexHull_min hst (convex_convexHull ℝ _)))
      exact ⟨u, hus, hwne u hus, interior_subset (hmark u hyu)⟩
    have hMkR : ∀ S : Set E3, S ⊆ O → Disjoint Mk (c.symm '' S) := fun S hSO =>
      Set.disjoint_left.mpr fun y hy hyS => by
        obtain ⟨u, -, huw, hyu⟩ := hMkV y hy
        exact hOMV y (hRM S hSO y hyS) u huw hyu
    have hRobsG : ∀ S : Set E3, S ⊆ O → Disjoint S (c '' fbl s) →
        (S ⊆ c '' section34VertexBallImage src f₁ w ∨
          Disjoint S (c '' section34VertexBallImage src f₁ w)) →
        c.symm '' S ⊆ Obs ∨ Disjoint (c.symm '' S) Obs := by
      intro S hSO hSP hSV
      rcases hSV with hSV | hSV
      · left
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨z, hz, rfl⟩ := hSV hx
        rw [c.left_inv (hVc w hwinc hz)]
        exact hVobs t hst hz
      · right
        refine Set.disjoint_left.mpr ?_
        rintro _ ⟨x, hx, rfl⟩ hxo
        have hxM := (hOsymm x (hSO hx)).2
        rcases hxo with hxo | hxo
        · obtain ⟨pp, -, hpp⟩ := mem_iUnion₂.mp hxo
          by_cases hpw : pp.1.2 = w
          · rw [hpw] at hpp
            refine Set.disjoint_left.mp hSV hx ?_
            rw [← c.right_inv (hOt (hSO hx))]
            exact ⟨c.symm x, hpp, rfl⟩
          · exact hOMV _ hxM pp.1.2 hpw hpp
        · obtain ⟨s'', -, hs''⟩ := mem_iUnion₂.mp hxo
          by_cases hss : s'' = s
          · rw [hss] at hs''
            refine Set.disjoint_left.mp hSP hx ?_
            rw [← c.right_inv (hOt (hSO hx))]
            exact ⟨c.symm x, hs'', rfl⟩
          · exact hOMf _ hxM s'' hss hs''
    have hBh₁ : c.symm '' (c '' Dj ∪ Ain) ⊆ Obs := by
      rw [image_union, hDsymm]
      rintro y (hy | ⟨x, hx, rfl⟩)
      · exact hVobs t hst (hDwV hy)
      · exact hfobs t hst (hPfrf x (hEu.subset (Or.inl (hEinB.symm.subset (Or.inr hx)))))
    have hBh₂ : c.symm '' (c '' Dj ∪ Aout) ⊆ Obs := by
      rw [image_union, hDsymm]
      rintro y (hy | ⟨x, hx, rfl⟩)
      · exact hVobs t hst (hDwV hy)
      · exact hfobs t hst (hPfrf x (hEu.subset (Or.inr (hEoutB.symm.subset (Or.inr hx)))))
    have hRH : ∀ S : Set E3, S ⊆ O → c.symm '' S ⊆ H t.1 := fun S hSO y hy =>
      interior_subset (hOMH y (hRM S hSO y hy) t hst)
    have hRfr : ∀ S : Set E3, S ⊆ O → Disjoint (c.symm '' S) (frontier (H t.1)) := fun S hSO =>
      Set.disjoint_left.mpr fun y hy hyf => hyf.2 (hOMH y (hRM S hSO y hy) t hst)
    obtain ⟨r, hrc, hrm, hrfr, hrk⟩ := exists_reroute_push_push (c := c) (Hs := H t.1)
      (Obs := Obs) (Mk := Mk) hR'o hclR' (hbddc R' hR'O) (hbddt R' hR'O)
      (fun x hx => hOt (hLr'O hx)) (fun x hx => hOt (hTinO hx)) hBh₁ hg'c hg'Lr hg'R hg'T
      hTinR' (hRH R' hR'O) (hRobsG R' hR'O hR'P hR'V) (hRfr R' hR'O) (hMkR R' hR'O)
      hRo hclR (hbddc R hRO) (hbddt R hRO) (fun x hx => hOt (hLrO hx))
      (fun x hx => hOt (hToutO hx)) hBh₂ hgc hgLr hgR hgT hToutR (hRH R hRO)
      (hRobsG R hRO hRP hRV) (hRfr R hRO) (hMkR R hRO) (hRY.mono_right subset_union_right)
    exact ⟨r, hrc, hrm, hrfr, fun u hu y hy => hrk y (mem_iUnion₂.mpr ⟨u, hu, hy⟩)⟩
  exact exists_section34Compression_of_chartBall hinv s hc hfsc hTc hTcomp hfO₀ hSgO₀ hG hGt
    hGO₀ hrimG hGZ hZV hZs hZH hr hOc hfrO hk2 hk4 hk3 hSel hSelt hy₀ hy₀S h7

end OutsideTube

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompressionOutsideTube.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTraceHomology.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_simplicialComplex_subcomplex_of_isPolyhedron {P Q : Set E3} (hP : IsPolyhedron P)
    (hQ : IsPolyhedron Q) (hQP : Q ⊆ P) :
    ∃ A B : Geometry.SimplicialComplex ℝ E3, A.faces.Finite ∧ B.faces ⊆ A.faces ∧
      A.space = P ∧ B.space = Q := by
  obtain ⟨A₀, hA₀fin, hA₀sp⟩ := hP.exists_simplicialComplex
  obtain ⟨G, hGfin, hGsp⟩ := hQ.exists_simplicialComplex
  have : Finite A₀.faces := hA₀fin.to_subtype
  have : Finite G.faces := hGfin.to_subtype
  obtain ⟨A, hA, hAfin, hGA⟩ := exists_isSubdivision_restrict_isSubdivision A₀ G
    (by rw [hGsp, hA₀sp]; exact hQP)
  exact ⟨A, restrict A G.space, hAfin, restrict_faces_subset A _, hA.space_eq.trans hA₀sp,
    hGA.space_eq.trans hGsp⟩

section Leaves

variable {C V : Set (EuclideanSpace ℝ (Fin 3))}
  {h f₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {ε : ℝ}
  {K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))}
  {src srcBd : Section34CompactLabelOf K K' → Set (EuclideanSpace ℝ (Fin 3))}
  {H : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3))}
  {env : Section34CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3))}

theorem compactTraceHomology
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    (henv : Section34CompactFaceEnvelopes K K' h H (section34CompactVertexBallImage src f₁)
      env)
    (s : Section34CompactSimplexIndex K 3)
    (hgen : CarriesFundamentalGroupOnto (h '' section34CompactSimplexRim s.1)
      (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s))
    {B BBd : Set (EuclideanSpace ℝ (Fin 3))}
    (hB : IsPLCellOn 3 B BBd) (hrim : h '' section34CompactSimplexRim s.1 ⊆ interior B)
    (hBenv : B ⊆ env s) :
    CarriesIntegralFirstHomologyOnto
      (BBd ∩ frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s))
      (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) := by
  obtain ⟨-, -, -, -, -, -, -, -, hnest, -, -⟩ := hgraph
  obtain ⟨S₁, S₂, -, -, hT, -⟩ := hnest s
  obtain ⟨-, -, -, -, -, haux, -⟩ := henv
  obtain ⟨A, hA, hRA, hAT⟩ := haux s
  have hTpoly := hT.isPolyhedron
  have hR : CarriesFirstHomologyOnto (h '' section34CompactSimplexRim s.1)
      (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) :=
    hgen.carriesFirstHomologyOnto
      ((section34CompactSimplexRim_nonempty (by rw [s.2.2]; norm_num)).image h)
      hT.1.isPathConnected
  have hBA : B ∩ A ⊆
      interior (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) :=
    fun y hy => hAT ⟨hBenv hy.1, hy.2⟩
  have hint := hB.carriesFirstHomologyOnto_inter_interior hA.isPLCellOn_frontier.isCompact
    hA.isPLCellOn_frontier.subsingleton_integralSingularHomology_one
    (hRA.trans interior_subset) hrim hBA hR
  have hBdpoly : IsPolyhedron BBd := by
    rw [hB.boundary_eq_frontier]
    exact hB.isPLBall_three.isPLSphere_frontier.isPolyhedron
  obtain ⟨Ac, Bc, hAcfin, hBcAc, hAcsp, hBcsp⟩ :=
    exists_simplicialComplex_subcomplex_of_isPolyhedron (hBdpoly.inter hTpoly)
      (hBdpoly.inter hTpoly.frontier) (inter_subset_inter_right _ hTpoly.isClosed.frontier_subset)
  have : Finite Ac.faces := hAcfin.to_subtype
  have hfinal := hint.inter_frontier_of_chart hBdpoly.isClosed hTpoly.isClosed
    hB.subsingleton_integralSingularHomology_one_boundary
    (c := chartAt E3 (0 : E3)) (by rw [chartAt_self_eq]; exact subset_univ _) Ac Bc hBcAc
    (by rw [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, image_id]; exact hAcsp)
    (by rw [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, image_id]; exact hBcsp)
  exact hfinal

end Leaves

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTraceHomology.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactCompressionBall.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

section Push

theorem exists_compactPush {Obs R Lr Bh T : Set E3} {g : E3 → E3} (hRo : IsOpen R)
    (hclR : closure R ⊆ R ∪ Bh ∪ Lr) (hBh : Bh ⊆ Obs) (hgc : ContinuousOn g (R ∪ Lr))
    (hgLr : ∀ y ∈ Lr, g y = y) (hgR : MapsTo g R R) (hgT : ∀ y ∈ R, g y ∉ T)
    (hTR : T ⊆ R ∪ Bh) (hRobs : R ⊆ Obs ∨ Disjoint R Obs) :
    ∃ r : E3 → E3, ContinuousOn r Obsᶜ ∧ MapsTo r Obsᶜ (Obs ∪ T)ᶜ ∧ (∀ y ∉ R, r y = y) ∧
      MapsTo r R R := by
  classical
  refine ⟨R.piecewise g id, ?_, ?_, fun y hy => piecewise_eq_of_notMem R g id hy,
    fun y hy => by rw [piecewise_eq_of_mem R g id hy]; exact hgR hy⟩
  · refine continuousOn_of_isClosed_cover (isClosed_closure (s := R)) hRo.isClosed_compl
      (fun y _ => ?_) ?_ ?_
    · by_cases hyR : y ∈ R
      · exact Or.inl (subset_closure hyR)
      · exact Or.inr hyR
    · have hsub : Obsᶜ ∩ closure R ⊆ R ∪ Lr := by
        rintro y ⟨hy, hycl⟩
        rcases hclR hycl with (hyR | hyB) | hyL
        · exact Or.inl hyR
        · exact absurd (hBh hyB) hy
        · exact Or.inr hyL
      refine (hgc.mono hsub).congr fun y hy => ?_
      by_cases hyR : y ∈ R
      · exact piecewise_eq_of_mem R g id hyR
      · rw [piecewise_eq_of_notMem R g id hyR]
        rcases hsub hy with h | h
        · exact absurd h hyR
        · exact (hgLr y h).symm
    · exact continuousOn_id.congr fun y hy => piecewise_eq_of_notMem R g id hy.2
  · intro y hy
    by_cases hyR : y ∈ R
    · have hdis : Disjoint R Obs := hRobs.resolve_left fun h => hy (h hyR)
      rw [piecewise_eq_of_mem R g id hyR]
      rintro (h | h)
      · exact Set.disjoint_left.mp hdis (hgR hyR) h
      · exact hgT y hyR h
    · rw [piecewise_eq_of_notMem R g id hyR]
      rintro (h | h)
      · exact hy h
      · rcases hTR h with h' | h'
        · exact hyR h'
        · exact hy (hBh h')

end Push

section Spine

theorem IsSpine.eq_range {S J : Set E3} (hJ : IsSpine S J) :
    ∃ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → E3, Continuous f ∧ J = range f := by
  obtain ⟨φ, p, hp, rfl⟩ := hJ
  let p' : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨p, interior_subset hp⟩
  refine ⟨fun z => (φ (p', z) : E3), continuous_subtype_val.comp
    (φ.continuous.comp (continuous_const.prodMk continuous_id)), ?_⟩
  ext x
  constructor
  · rintro ⟨y, ⟨q, hq, rfl⟩, rfl⟩
    have hq' : q = (p', q.2) := Prod.ext (Subtype.ext hq) rfl
    exact ⟨q.2, congrArg (fun q => (φ q : E3)) hq'.symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨φ (p', z), ⟨(p', z), rfl, rfl⟩, rfl⟩

theorem IsSpine.isCompact {S J : Set E3} (hJ : IsSpine S J) : IsCompact J := by
  obtain ⟨f, hf, rfl⟩ := hJ.eq_range
  exact isCompact_range hf

theorem IsSpine.isConnected {S J : Set E3} (hJ : IsSpine S J) : IsConnected J := by
  obtain ⟨f, hf, rfl⟩ := hJ.eq_range
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isConnected_iff_connectedSpace.mp
      (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 zero_le_one)
  exact isConnected_range hf

end Spine

section Frontier

variable {K K' : Geometry.SimplicialComplex ℝ E3}

theorem frontier_iUnion_inter_eq_faceTorus_inter
    {tgtV : Section34CompactVertexIndex K K' → Set E3} (s : Section34CompactSimplexIndex K 3)
    {O : Set E3} (hO : IsOpen O)
    (hOV : ∀ w : Section34CompactVertexIndex K K', ¬ Section34Incident w.1 s.1 →
      Disjoint O (tgtV w)) :
    frontier (⋃ w, tgtV w) ∩ O = frontier (section34CompactFaceTorus tgtV s) ∩ O := by
  have heq : (⋃ w, tgtV w) ∩ O = section34CompactFaceTorus tgtV s ∩ O := by
    apply Subset.antisymm
    · rintro x ⟨hx, hxO⟩
      obtain ⟨w, hxw⟩ := mem_iUnion.mp hx
      by_cases hw : Section34Incident w.1 s.1
      · exact ⟨mem_iUnion₂.mpr ⟨⟨(s, w), hw⟩, rfl, hxw⟩, hxO⟩
      · exact absurd hxw (Set.disjoint_left.mp (hOV w hw) hxO)
    · rintro x ⟨hx, hxO⟩
      obtain ⟨a, -, hxa⟩ := mem_iUnion₂.mp hx
      exact ⟨mem_iUnion.mpr ⟨a.1.2, hxa⟩, hxO⟩
  rw [← frontier_inter_open_inter hO, heq, frontier_inter_open_inter hO]

theorem frontier_iUnion_inter_eq_vertexBall_inter
    {tgtV : Section34CompactVertexIndex K K' → Set E3} (w : Section34CompactVertexIndex K K')
    {O : Set E3} (hO : IsOpen O)
    (hOV : ∀ w' : Section34CompactVertexIndex K K', w' ≠ w → Disjoint O (tgtV w')) :
    frontier (⋃ w', tgtV w') ∩ O = frontier (tgtV w) ∩ O := by
  have heq : (⋃ w', tgtV w') ∩ O = tgtV w ∩ O := by
    apply Subset.antisymm
    · rintro x ⟨hx, hxO⟩
      obtain ⟨w', hxw⟩ := mem_iUnion.mp hx
      by_cases hw : w' = w
      · exact ⟨hw ▸ hxw, hxO⟩
      · exact absurd hxw (Set.disjoint_left.mp (hOV w' hw) hxO)
    · exact inter_subset_inter_left _ (subset_iUnion tgtV w)
  rw [← frontier_inter_open_inter hO, heq, frontier_inter_open_inter hO]

variable {C : Set E3} {src srcBd : Section34CompactLabelOf K K' → Set E3} {f₁ : E3 → E3}

theorem Section34CompactCutFrame.interior_vertexBallImage_inter
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    {w w' : Section34CompactVertexIndex K K'} (hww : w ≠ w') :
    interior (section34CompactVertexBallImage src f₁ w) ∩
      section34CompactVertexBallImage src f₁ w' = ∅ := by
  obtain ⟨-, -, -, -, -, -, hcell, hbd, -⟩ := id hcut
  have hN : ∀ v : Section34CompactVertexIndex K K',
      src (.vertexBall v) ⊆ section34CompactCutNeighborhood src :=
    fun v => subset_iUnion (fun v => src (.vertexBall v)) v
  have hG := isPLHomeomorphInto_of_isPLHomeomorphOn_of_subset hf₁
    (hcell (.vertexBall w)).isPolyhedron (hN w)
  have hint := ((hcell (.vertexBall w)).image_boundary_interior hG).2
  change interior (f₁ '' src (.vertexBall w)) ∩ f₁ '' src (.vertexBall w') = ∅
  rw [← hint]
  refine eq_empty_of_forall_notMem ?_
  rintro _ ⟨⟨q, ⟨hqV, hqB⟩, rfl⟩, q', hq', hqq'⟩
  have hqq : q' = q := hf₁.bijOn.injOn (hN w' hq') (hN w hqV) hqq'
  rw [hqq] at hq'
  obtain ⟨e, he⟩ := hcut.exists_splitDisk_eq_inter_vertexBall hww ⟨q, hqV, hq'⟩
  have hqe : q ∈ src (.splitDisk e) := by
    rw [he]
    exact ⟨hqV, hq'⟩
  have hsub : src (.splitDisk e) ⊆ src (.vertexBall w) := by
    rw [he]
    exact inter_subset_left
  apply hqB
  rw [hbd (.vertexBall w)]
  exact mem_iUnion₂.mpr ⟨.splitDisk e, ⟨hsub, by simp⟩, hqe⟩

end Frontier

section Exterior

variable {K K' : Geometry.SimplicialComplex ℝ E3} {h : E3 → E3}

open Classical in
theorem section34CompactTetraObstacle_update_subset
    {tgtV : Section34CompactVertexIndex K K' → Set E3}
    {fbl : Section34CompactSimplexIndex K 3 → Set E3} {s : Section34CompactSimplexIndex K 3}
    {F Z : Set E3} (hFZ : F ⊆ fbl s ∪ Z) (t : Section34CompactSimplexIndex K 4) :
    section34CompactTetraObstacle tgtV (Function.update fbl s F) t ⊆
      section34CompactTetraObstacle tgtV fbl t ∪ Z := by
  rintro x (hx | hx)
  · exact Or.inl (Or.inl hx)
  · obtain ⟨s', hs', hx'⟩ := mem_iUnion₂.mp hx
    by_cases hne : s' = s
    · rw [hne, Function.update_self] at hx'
      rcases hFZ hx' with hx'' | hx''
      · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨s, hne ▸ hs', hx''⟩))
      · exact Or.inr hx''
    · rw [Function.update_of_ne hne] at hx'
      exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨s', hs', hx'⟩))

open Classical in
theorem section34CompactTetraObstacle_update_of_not_incident
    {tgtV : Section34CompactVertexIndex K K' → Set E3}
    {fbl : Section34CompactSimplexIndex K 3 → Set E3} {s : Section34CompactSimplexIndex K 3}
    (F : Set E3) {t : Section34CompactSimplexIndex K 4} (hst : ¬ Section34Incident s.1 t.1) :
    section34CompactTetraObstacle tgtV (Function.update fbl s F) t =
      section34CompactTetraObstacle tgtV fbl t := by
  simp only [section34CompactTetraObstacle]
  congr 1
  refine iUnion₂_congr fun s' hs' => ?_
  have hne : s' ≠ s := by
    rintro rfl
    exact hst hs'
  rw [Function.update_of_ne hne]

open Classical in
theorem Section34CompactExterior.update_of_subset_union
    {tgtV : Section34CompactVertexIndex K K' → Set E3}
    {fbl : Section34CompactSimplexIndex K 3 → Set E3}
    (hext : Section34CompactExterior K K' h tgtV fbl) {s : Section34CompactSimplexIndex K 3}
    {F Z : Set E3} (hFZ : F ⊆ fbl s ∪ Z)
    (hr : ∀ t : Section34CompactSimplexIndex K 4, Section34Incident s.1 t.1 →
      ∃ (r : E3 → E3) (Y B : Set E3), IsCompact Y ∧ Bornology.IsBounded B ∧
        frontier Y ⊆ section34CompactTetraObstacle tgtV fbl t ∧
        ContinuousOn r ((section34CompactTetraObstacle tgtV fbl t)ᶜ \ Y) ∧
        MapsTo r ((section34CompactTetraObstacle tgtV fbl t)ᶜ \ Y)
          (section34CompactTetraObstacle tgtV fbl t ∪ Z)ᶜ ∧
        (∀ x ∉ B, r x = x) ∧
        ∀ w : Section34CompactVertexIndex K K', ¬ Section34Incident w.1 t.1 →
          ∀ y ∈ h '' (w.1 : Set E3), r y = y) :
    Section34CompactExterior K K' h tgtV (Function.update fbl s F) := by
  intro t w hw y hy
  have hunb := hext t w hw y hy
  by_cases hst : Section34Incident s.1 t.1
  · obtain ⟨r, Y, B, hY, hB, hYfr, hrc, hrm, hrB, hrw⟩ := hr t hst
    have hyO : y ∈ (section34CompactTetraObstacle tgtV fbl t)ᶜ := by
      by_contra hyO
      rw [connectedComponentIn_eq_empty hyO] at hunb
      exact hunb Bornology.isBounded_empty
    have hCO : connectedComponentIn (section34CompactTetraObstacle tgtV fbl t)ᶜ y ⊆
        (section34CompactTetraObstacle tgtV fbl t)ᶜ := connectedComponentIn_subset _ _
    have hCpc : IsPreconnected
        (connectedComponentIn (section34CompactTetraObstacle tgtV fbl t)ᶜ y) :=
      isPreconnected_connectedComponentIn
    have hCY : connectedComponentIn (section34CompactTetraObstacle tgtV fbl t)ᶜ y ⊆ Yᶜ := by
      have hdis : Disjoint (connectedComponentIn (section34CompactTetraObstacle tgtV fbl t)ᶜ y)
          (frontier Y) := Set.disjoint_left.mpr fun x hx hxY => hCO hx (hYfr hxY)
      rcases subset_interior_or_subset_compl_of_disjoint_frontier hY.isClosed hCpc hdis with
        h1 | h1
      · exact absurd (hY.isBounded.subset (h1.trans interior_subset)) hunb
      · exact h1
    have hCdom : connectedComponentIn (section34CompactTetraObstacle tgtV fbl t)ᶜ y ⊆
        (section34CompactTetraObstacle tgtV fbl t)ᶜ \ Y := fun x hx => ⟨hCO hx, hCY hx⟩
    have hobs := section34CompactTetraObstacle_update_subset (tgtV := tgtV) hFZ t
    have hsub : r '' connectedComponentIn (section34CompactTetraObstacle tgtV fbl t)ᶜ y ⊆
        (section34CompactTetraObstacle tgtV (Function.update fbl s F) t)ᶜ := by
      rintro _ ⟨x, hx, rfl⟩ hxo
      exact hrm (hCdom hx) (hobs hxo)
    have hyimg : y ∈ r '' connectedComponentIn (section34CompactTetraObstacle tgtV fbl t)ᶜ y :=
      ⟨y, mem_connectedComponentIn hyO, hrw w hw y hy⟩
    have hsubC := (hCpc.image r (hrc.mono hCdom)).subset_connectedComponentIn hyimg hsub
    intro hbdd
    apply hunb
    refine ((hbdd.subset hsubC).union hB).subset fun x hx => ?_
    by_cases hxB : x ∈ B
    · exact Or.inr hxB
    · exact Or.inl ⟨x, hx, hrB x hxB⟩
  · change ¬ Bornology.IsBounded (connectedComponentIn
      (section34CompactTetraObstacle tgtV (Function.update fbl s F) t)ᶜ y)
    rw [section34CompactTetraObstacle_update_of_not_incident F hst]
    exact hunb

end Exterior

section Invariants

variable {K K' : Geometry.SimplicialComplex ℝ E3} {h : E3 → E3} {H : Finset E3 → Set E3}

open Classical in
theorem section34CompactFaceBallInvariants_update_of_overlap
    {tgtV : Section34CompactVertexIndex K K' → Set E3}
    {tgtEBd : Section34CompactEdgeIndex K K' → Set E3}
    {fbl fblBd : Section34CompactSimplexIndex K 3 → Set E3}
    (hinv : Section34CompactFaceBallInvariants K K' h H tgtV tgtEBd fbl fblBd)
    {s : Section34CompactSimplexIndex K 3} {F Fb Z : Set E3} (hF : IsPLCellOn 3 F Fb)
    (hrim : h '' section34CompactSimplexRim s.1 ⊆ interior F) (hFZ : F ⊆ fbl s ∪ Z)
    (hZV : ∀ w : Section34CompactVertexIndex K K', ¬ Section34Incident w.1 s.1 →
      Disjoint Z (tgtV w))
    (hZs : ∀ s', s' ≠ s → Z ∩ fbl s' ⊆ interior (⋃ w, tgtV w))
    (hZH : ∀ t : Section34CompactSimplexIndex K 4, Section34Incident s.1 t.1 →
      Z ⊆ interior (H t.1))
    (hr : ∀ t : Section34CompactSimplexIndex K 4, Section34Incident s.1 t.1 →
      ∃ (r : E3 → E3) (Y B : Set E3), IsCompact Y ∧ Bornology.IsBounded B ∧
        frontier Y ⊆ section34CompactTetraObstacle tgtV fbl t ∧
        ContinuousOn r ((section34CompactTetraObstacle tgtV fbl t)ᶜ \ Y) ∧
        MapsTo r ((section34CompactTetraObstacle tgtV fbl t)ᶜ \ Y)
          (section34CompactTetraObstacle tgtV fbl t ∪ Z)ᶜ ∧
        (∀ x ∉ B, r x = x) ∧
        ∀ w : Section34CompactVertexIndex K K', ¬ Section34Incident w.1 t.1 →
          ∀ y ∈ h '' (w.1 : Set E3), r y = y)
    (h5 : ∀ y ∈ Fb ∩ frontier (⋃ w, tgtV w), HasPLCrossingAt Fb (frontier (⋃ w, tgtV w)) y)
    (h6 : ∀ (e : Section34CompactEdgeIndex K K'), ∀ y ∈ Fb ∩ tgtEBd e,
      HasPLSurfaceCurveCrossingAt (frontier (⋃ w, tgtV w)) (Fb ∩ frontier (⋃ w, tgtV w))
        (tgtEBd e) y)
    (h7 : CarriesIntegralFirstHomologyOnto (Fb ∩ frontier (section34CompactFaceTorus tgtV s))
      (section34CompactFaceTorus tgtV s))
    (h8 : (Fb ∩ ⋃ e : Section34CompactEdgeIndex K K', tgtEBd e).Finite)
    (h9 : ((fun y => connectedComponentIn (Fb ∩ frontier (⋃ w, tgtV w)) y) ''
      (Fb ∩ frontier (⋃ w, tgtV w))).Finite) :
    Section34CompactFaceBallInvariants K K' h H tgtV tgtEBd (Function.update fbl s F)
      (Function.update fblBd s Fb) := by
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11⟩ := hinv
  have hFs : ∀ s', s' ≠ s → F ∩ fbl s' ⊆ interior (⋃ w, tgtV w) := by
    rintro s' hs' x ⟨hxF, hx'⟩
    rcases hFZ hxF with hx | hx
    · exact hc4 s s' (Ne.symm hs') ⟨hx, hx'⟩
    · exact hZs s' hs' ⟨hx, hx'⟩
  refine ⟨fun s' => ?_, fun s' => ?_, fun s' w hw => ?_, fun s₁ s₂ hne => ?_, fun s' => ?_,
    fun s' e => ?_, fun s' => ?_, fun s' => ?_, fun s' => ?_, fun s' t hst => ?_,
    hc11.update_of_subset_union hFZ hr⟩
  · rcases eq_or_ne s' s with rfl | hs
    · simpa only [Function.update_self] using hF
    · simpa only [Function.update_of_ne hs] using hc1 s'
  · rcases eq_or_ne s' s with rfl | hs
    · simpa only [Function.update_self] using hrim
    · simpa only [Function.update_of_ne hs] using hc2 s'
  · by_cases hs : s' = s
    · have hw' : ¬ Section34Incident w.1 s.1 := by rwa [hs] at hw
      rw [hs, Function.update_self]
      refine eq_empty_iff_forall_notMem.mpr fun x ⟨hxF, hxw⟩ => ?_
      rcases hFZ hxF with hx | hx
      · have hmem : x ∈ fbl s ∩ tgtV w := ⟨hx, hxw⟩
        rw [hc3 s w hw'] at hmem
        exact hmem
      · exact Set.disjoint_left.mp (hZV w hw') hx hxw
    · rw [Function.update_of_ne hs]
      exact hc3 s' w hw
  · by_cases hs₁ : s₁ = s
    · have hs₂ : s₂ ≠ s := fun h => hne (hs₁.trans h.symm)
      rw [hs₁, Function.update_self, Function.update_of_ne hs₂]
      exact hFs s₂ hs₂
    · by_cases hs₂ : s₂ = s
      · rw [hs₂, Function.update_self, Function.update_of_ne hs₁, inter_comm]
        exact hFs s₁ hs₁
      · rw [Function.update_of_ne hs₁, Function.update_of_ne hs₂]
        exact hc4 s₁ s₂ hne
  · rcases eq_or_ne s' s with rfl | hs
    · simpa only [Function.update_self] using h5
    · simpa only [Function.update_of_ne hs] using hc5 s'
  · rcases eq_or_ne s' s with rfl | hs
    · simpa only [Function.update_self] using h6 e
    · simpa only [Function.update_of_ne hs] using hc6 s' e
  · rcases eq_or_ne s' s with rfl | hs
    · simpa only [Function.update_self] using h7
    · simpa only [Function.update_of_ne hs] using hc7 s'
  · rcases eq_or_ne s' s with rfl | hs
    · simpa only [Function.update_self] using h8
    · simpa only [Function.update_of_ne hs] using hc8 s'
  · rcases eq_or_ne s' s with rfl | hs
    · simpa only [section34CompactTraceComponents, Function.update_self] using h9
    · simpa only [section34CompactTraceComponents, Function.update_of_ne hs] using hc9 s'
  · rcases eq_or_ne s' s with rfl | hs
    · rw [Function.update_self]
      intro x hx
      rcases hFZ hx with hx' | hx'
      · exact hc10 _ t hst hx'
      · exact hZH t hst hx'
    · rw [Function.update_of_ne hs]
      exact hc10 s' t hst

theorem section34CompactFaceBall_fields_of_inter_eq
    {tgtV : Section34CompactVertexIndex K K' → Set E3}
    {tgtEBd : Section34CompactEdgeIndex K K' → Set E3}
    {fbl fblBd : Section34CompactSimplexIndex K 3 → Set E3}
    (hinv : Section34CompactFaceBallInvariants K K' h H tgtV tgtEBd fbl fblBd)
    {s : Section34CompactSimplexIndex K 3} {F Fb OM : Set E3} (hOM : IsOpen OM)
    (hF : IsClosed F) (hFbO : Fb ∩ OM = fblBd s ∩ OM)
    (hZO : Fb ∩ frontier (⋃ w, tgtV w) ⊆ OM) (hEO : ∀ e, Fb ∩ tgtEBd e ⊆ OM)
    (hZF : Fb ∩ frontier (⋃ w, tgtV w) = fblBd s ∩ frontier (⋃ w, tgtV w) ∩ F)
    {y₀ : E3} (hy₀ : y₀ ∈ fblBd s ∩ frontier (⋃ w, tgtV w)) (hy₀F : y₀ ∉ F) :
    (∀ y ∈ Fb ∩ frontier (⋃ w, tgtV w), HasPLCrossingAt Fb (frontier (⋃ w, tgtV w)) y) ∧
    (∀ e : Section34CompactEdgeIndex K K', ∀ y ∈ Fb ∩ tgtEBd e,
      HasPLSurfaceCurveCrossingAt (frontier (⋃ w, tgtV w)) (Fb ∩ frontier (⋃ w, tgtV w))
        (tgtEBd e) y) ∧
    (Fb ∩ ⋃ e : Section34CompactEdgeIndex K K', tgtEBd e).Finite ∧
    ((fun y => connectedComponentIn (Fb ∩ frontier (⋃ w, tgtV w)) y) ''
      (Fb ∩ frontier (⋃ w, tgtV w))).Finite ∧
    ((fun y => connectedComponentIn (Fb ∩ frontier (⋃ w, tgtV w)) y) ''
      (Fb ∩ frontier (⋃ w, tgtV w))).ncard + 1 ≤
      ((fun y => connectedComponentIn (fblBd s ∩ frontier (⋃ w, tgtV w)) y) ''
        (fblBd s ∩ frontier (⋃ w, tgtV w))).ncard ∧
    (Fb ∩ ⋃ e : Section34CompactEdgeIndex K K', tgtEBd e).ncard ≤
      (fblBd s ∩ ⋃ e : Section34CompactEdgeIndex K K', tgtEBd e).ncard := by
  obtain ⟨-, -, -, -, hf5, hf6, -, hf8, hf9, -, -⟩ := hinv
  have hloc : ∀ z ∈ OM, z ∈ fblBd s ↔ z ∈ Fb := by
    intro z hz
    constructor
    · intro h1
      have h2 : z ∈ fblBd s ∩ OM := ⟨h1, hz⟩
      rw [← hFbO] at h2
      exact h2.1
    · intro h1
      have h2 : z ∈ Fb ∩ OM := ⟨h1, hz⟩
      rw [hFbO] at h2
      exact h2.1
  have hZ'O : Fb ∩ frontier (⋃ w, tgtV w) = fblBd s ∩ frontier (⋃ w, tgtV w) ∩ OM := by
    ext y
    constructor
    · intro hy
      exact ⟨⟨(hloc y (hZO hy)).mpr hy.1, hy.2⟩, hZO hy⟩
    · rintro ⟨⟨hy, hySg⟩, hyOM⟩
      exact ⟨(hloc y hyOM).mp hy, hySg⟩
  have hy₀' : y₀ ∉ Fb ∩ frontier (⋃ w, tgtV w) := fun hy => by
    rw [hZF] at hy
    exact hy₀F hy.2
  have hsub := image_connectedComponentIn_subset_diff hOM hF hZ'O hZF hy₀ hy₀'
  have h8sub : Fb ∩ ⋃ e : Section34CompactEdgeIndex K K', tgtEBd e ⊆
      fblBd s ∩ ⋃ e : Section34CompactEdgeIndex K K', tgtEBd e := by
    rintro y ⟨hy, hyE⟩
    obtain ⟨e, hye⟩ := mem_iUnion.mp hyE
    exact ⟨(hloc y (hEO e ⟨hy, hye⟩)).mpr hy, hyE⟩
  refine ⟨fun y hy => ?_, fun e y hy => ?_, (hf8 s).subset h8sub,
    (hf9 s).subset (hsub.trans sdiff_subset),
    ncard_image_connectedComponentIn_add_one_le hOM hF hZ'O hZF hy₀ hy₀' (hf9 s),
    Set.ncard_le_ncard h8sub (hf8 s)⟩
  · have hyOM := hZO hy
    refine (hf5 s y ⟨(hloc y hyOM).mpr hy.1, hy.2⟩).congr ?_
      (Filter.Eventually.of_forall fun _ => Iff.rfl)
    filter_upwards [hOM.mem_nhds hyOM] with z hz using hloc z hz
  · have hyOM := hEO e hy
    have hc : HasPLCurveCrossingOnAt (frontier (⋃ w, tgtV w))
        (fblBd s ∩ frontier (⋃ w, tgtV w)) (tgtEBd e) y :=
      hf6 s e y ⟨(hloc y hyOM).mpr hy.1, hy.2⟩
    change HasPLCurveCrossingOnAt _ _ _ _
    refine hc.congr (Filter.Eventually.of_forall fun _ => Iff.rfl) ?_
      (Filter.Eventually.of_forall fun _ => Iff.rfl)
    filter_upwards [hOM.mem_nhds hyOM] with z hz
    exact and_congr (hloc z hz) Iff.rfl

theorem exists_compactCompression_of_ball
    {tgtV : Section34CompactVertexIndex K K' → Set E3}
    {tgtEBd : Section34CompactEdgeIndex K K' → Set E3}
    {fbl fblBd : Section34CompactSimplexIndex K 3 → Set E3}
    (hinv : Section34CompactFaceBallInvariants K K' h H tgtV tgtEBd fbl fblBd)
    (s : Section34CompactSimplexIndex K 3) {O₀ : Set E3} (hfO₀ : fbl s ⊆ O₀)
    (hSgO₀ : frontier (⋃ w, tgtV w) ∩ O₀ = frontier (section34CompactFaceTorus tgtV s) ∩ O₀)
    {G Z Oc Sel : Set E3} (hG : IsPLBall 3 G) (hGO₀ : G ⊆ O₀)
    (hrim : h '' section34CompactSimplexRim s.1 ⊆ interior G) (hGZ : G ⊆ fbl s ∪ Z)
    (hZV : ∀ w : Section34CompactVertexIndex K K', ¬ Section34Incident w.1 s.1 →
      Disjoint Z (tgtV w))
    (hZs : ∀ s', s' ≠ s → Z ∩ fbl s' ⊆ interior (⋃ w, tgtV w))
    (hZH : ∀ t : Section34CompactSimplexIndex K 4, Section34Incident s.1 t.1 →
      Z ⊆ interior (H t.1))
    (hr : ∀ t : Section34CompactSimplexIndex K 4, Section34Incident s.1 t.1 →
      ∃ (r : E3 → E3) (Y B : Set E3), IsCompact Y ∧ Bornology.IsBounded B ∧
        frontier Y ⊆ section34CompactTetraObstacle tgtV fbl t ∧
        ContinuousOn r ((section34CompactTetraObstacle tgtV fbl t)ᶜ \ Y) ∧
        MapsTo r ((section34CompactTetraObstacle tgtV fbl t)ᶜ \ Y)
          (section34CompactTetraObstacle tgtV fbl t ∪ Z)ᶜ ∧
        (∀ x ∉ B, r x = x) ∧
        ∀ w : Section34CompactVertexIndex K K', ¬ Section34Incident w.1 t.1 →
          ∀ y ∈ h '' (w.1 : Set E3), r y = y)
    (hOc : IsOpen Oc) (hfrO : frontier G ∩ Oc = fblBd s ∩ Oc)
    (hk2 : frontier G ∩ frontier (section34CompactFaceTorus tgtV s) ⊆ Oc)
    (hk4 : ∀ e : Section34CompactEdgeIndex K K', frontier G ∩ tgtEBd e ⊆ Oc)
    (hk3 : frontier G ∩ frontier (section34CompactFaceTorus tgtV s) =
      fblBd s ∩ frontier (section34CompactFaceTorus tgtV s) ∩ Sel)
    (hSel : IsClosed Sel) {y₀ : E3} (hy₀ : y₀ ∈ fblBd s ∩ frontier (⋃ w, tgtV w))
    (hy₀S : y₀ ∉ Sel)
    (h7 : CarriesIntegralFirstHomologyOnto
      (frontier G ∩ frontier (section34CompactFaceTorus tgtV s))
      (section34CompactFaceTorus tgtV s)) :
    ∃ fbl' fblBd' : Section34CompactSimplexIndex K 3 → Set E3,
      Section34CompactFaceBallInvariants K K' h H tgtV tgtEBd fbl' fblBd' ∧
      (∀ s', s' ≠ s → fbl' s' = fbl s' ∧ fblBd' s' = fblBd s') ∧
      section34CompactTraceCount tgtV fblBd' s + 1 ≤ section34CompactTraceCount tgtV fblBd s ∧
      section34CompactCrossingCount tgtEBd fblBd' s ≤
        section34CompactCrossingCount tgtEBd fblBd s := by
  classical
  obtain ⟨hfcell, -⟩ := id hinv
  have hfbs : fblBd s ⊆ fbl s := (hfcell s).boundary_subset
  have hGc : IsClosed G := hG.isPolyhedron.isClosed
  have hfrGG : frontier G ⊆ G := hGc.frontier_subset
  have hSgT : ∀ y ∈ O₀, (y ∈ frontier (⋃ w, tgtV w) ↔
      y ∈ frontier (section34CompactFaceTorus tgtV s)) := by
    intro y hy
    constructor
    · intro h1
      have h2 : y ∈ frontier (⋃ w, tgtV w) ∩ O₀ := ⟨h1, hy⟩
      rw [hSgO₀] at h2
      exact h2.1
    · intro h1
      have h2 : y ∈ frontier (section34CompactFaceTorus tgtV s) ∩ O₀ := ⟨h1, hy⟩
      rw [← hSgO₀] at h2
      exact h2.1
  have hZO : frontier G ∩ frontier (⋃ w, tgtV w) ⊆ Oc := fun y hy =>
    hk2 ⟨hy.1, (hSgT y (hGO₀ (hfrGG hy.1))).mp hy.2⟩
  have hZF : frontier G ∩ frontier (⋃ w, tgtV w) =
      fblBd s ∩ frontier (⋃ w, tgtV w) ∩ Sel := by
    ext y
    constructor
    · rintro ⟨hy, hySg⟩
      have hx : y ∈ frontier G ∩ frontier (section34CompactFaceTorus tgtV s) :=
        ⟨hy, (hSgT y (hGO₀ (hfrGG hy))).mp hySg⟩
      rw [hk3] at hx
      exact ⟨⟨hx.1.1, hySg⟩, hx.2⟩
    · rintro ⟨⟨hy, hySg⟩, hyS⟩
      have hx : y ∈ fblBd s ∩ frontier (section34CompactFaceTorus tgtV s) ∩ Sel :=
        ⟨⟨hy, (hSgT y (hfO₀ (hfbs hy))).mp hySg⟩, hyS⟩
      rw [← hk3] at hx
      exact ⟨hx.1, hySg⟩
  obtain ⟨h5, h6, h8, h9, hcount, hpcount⟩ := section34CompactFaceBall_fields_of_inter_eq hinv hOc
    hSel hfrO hZO hk4 hZF hy₀ hy₀S
  refine ⟨Function.update fbl s G, Function.update fblBd s (frontier G),
    section34CompactFaceBallInvariants_update_of_overlap hinv hG.isPLCellOn_frontier hrim hGZ
      hZV hZs hZH hr h5 h6 h7 h8 h9,
    fun s' hs' => ⟨Function.update_of_ne hs' _ _, Function.update_of_ne hs' _ _⟩, ?_, ?_⟩
  · simp only [section34CompactTraceCount, section34CompactTraceComponents, Function.update_self]
    exact hcount
  · simp only [section34CompactCrossingCount, Function.update_self]
    exact hpcount

end Invariants

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactCompressionBall.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactCompressionCarrier.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C V : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {h f₁ : E3 → E3} {ε : ℝ}
  {H : Finset E3 → Set E3}

theorem Section34CompactFaceBallInvariants.exists_isOpen_frontier_eq
    {tgtV : Section34CompactVertexIndex K K' → Set E3}
    {tgtEBd : Section34CompactEdgeIndex K K' → Set E3}
    {fbl fblBd : Section34CompactSimplexIndex K 3 → Set E3}
    (hinv : Section34CompactFaceBallInvariants K K' h H tgtV tgtEBd fbl fblBd)
    (hfin : K'.faces.Finite) (hV : ∀ w, IsClosed (tgtV w))
    (s : Section34CompactSimplexIndex K 3) :
    ∃ O : Set E3, IsOpen O ∧ fbl s ⊆ O ∧
      frontier (⋃ w, tgtV w) ∩ O = frontier (section34CompactFaceTorus tgtV s) ∩ O ∧
      ∀ w, ¬ Section34Incident w.1 s.1 → Disjoint O (tgtV w) := by
  let _ : Finite (Section34CompactVertexIndex K K') :=
    finite_section34CompactGraphIndex hfin _ 1
  let A := ⋃ w ∈ {w : Section34CompactVertexIndex K K' | ¬ Section34Incident w.1 s.1}, tgtV w
  have hA : IsClosed A := (Set.toFinite _).isClosed_biUnion fun w _ => hV w
  have hOV : ∀ w, ¬ Section34Incident w.1 s.1 → Disjoint Aᶜ (tgtV w) :=
    fun w hw => disjoint_left.mpr fun x hx hxw => hx (mem_iUnion₂.mpr ⟨w, hw, hxw⟩)
  refine ⟨Aᶜ, hA.isOpen_compl, ?_,
    frontier_iUnion_inter_eq_faceTorus_inter s hA.isOpen_compl hOV, hOV⟩
  intro x hx hxA
  obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.mp hxA
  exact notMem_empty x ((hinv.2.2.1 s w hw) ▸ ⟨hx, hxw⟩)

theorem Section34CompactCutFrame.exists_isOpen_compression_disk
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    {w : Section34CompactVertexIndex K K'} {D : Set E3}
    (hDw : D ⊆ section34CompactVertexBallImage srcBd f₁ w)
    (hDE : ∀ e, Disjoint D (section34CompactSplitDiskImage src f₁ e)) :
    ∃ O : Set E3, IsOpen O ∧ D ⊆ O ∧
      frontier (⋃ v, section34CompactVertexBallImage src f₁ v) ∩ O =
        frontier (section34CompactVertexBallImage src f₁ w) ∩ O ∧
      (∀ v, v ≠ w → Disjoint O (section34CompactVertexBallImage src f₁ v)) ∧
      ∀ e, Disjoint O (section34CompactSplitDiskImage src f₁ e) := by
  let _ : Finite (Section34CompactVertexIndex K K') :=
    finite_section34CompactGraphIndex hcut.2.2.1 _ 1
  let _ : Finite (Section34CompactEdgeIndex K K') :=
    finite_section34CompactGraphIndex hcut.2.2.1 _ 2
  have hVcell := hcut.isPLCellOn_vertexBallImage hf₁
  have hEcell := hcut.isPLCellOn_splitDiskImage hf₁
  let A := ⋃ v ∈ {v : Section34CompactVertexIndex K K' | v ≠ w},
    section34CompactVertexBallImage src f₁ v
  let B := ⋃ e, section34CompactSplitDiskImage src f₁ e
  have hAc : IsClosed A := (Set.toFinite _).isClosed_biUnion fun v _ =>
    (hVcell v).isCompact.isClosed
  have hBc : IsClosed B := isClosed_iUnion_of_finite fun e => (hEcell e).isCompact.isClosed
  have hOV : ∀ v, v ≠ w → Disjoint (A ∪ B)ᶜ (section34CompactVertexBallImage src f₁ v) :=
    fun v hv => disjoint_left.mpr fun x hx hxv =>
      hx (Or.inl (mem_iUnion₂.mpr ⟨v, hv, hxv⟩))
  refine ⟨(A ∪ B)ᶜ, (hAc.union hBc).isOpen_compl, ?_,
    frontier_iUnion_inter_eq_vertexBall_inter w (hAc.union hBc).isOpen_compl hOV, hOV,
    fun e => disjoint_left.mpr fun x hx hxe => hx (Or.inr (mem_iUnion.mpr ⟨e, hxe⟩))⟩
  intro x hx
  rintro (hxA | hxB)
  · obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hxA
    obtain ⟨e, hxe⟩ := hcut.exists_mem_splitDiskImage_of_ne hf₁ (Ne.symm hv)
      ((hVcell w).boundary_subset (hDw hx)) hxv
    exact disjoint_left.mp (hDE e) hx hxe
  · obtain ⟨e, hxe⟩ := mem_iUnion.mp hxB
    exact disjoint_left.mp (hDE e) hx hxe

theorem Section34CompactGraphFrame.isCompact_image_simplexRim
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    (s : Section34CompactSimplexIndex K 3) : IsCompact (h '' section34CompactSimplexRim s.1) := by
  obtain ⟨-, -, -, -, -, -, -, -, hnest, -⟩ := hgraph
  obtain ⟨S₁, S₂, -, -, -, -, -, -, hspine⟩ := hnest s
  exact hspine.isCompact

theorem Section34CompactGraphFrame.isConnected_image_simplexRim
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    (s : Section34CompactSimplexIndex K 3) : IsConnected (h '' section34CompactSimplexRim s.1) := by
  obtain ⟨-, -, -, -, -, -, -, -, hnest, -⟩ := hgraph
  obtain ⟨S₁, S₂, -, -, -, -, -, -, hspine⟩ := hnest s
  exact hspine.isConnected

theorem Section34CompactGraphFrame.carriesFirstHomologyOnto
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    (s : Section34CompactSimplexIndex K 3) :
    CarriesFirstHomologyOnto (h '' section34CompactSimplexRim s.1)
      (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) := by
  obtain ⟨-, -, -, -, -, -, -, -, hnest, -⟩ := id hgraph
  obtain ⟨S₁, S₂, -, -, hT, -⟩ := hnest s
  exact (hgraph.carriesFundamentalGroupOnto s).carriesFirstHomologyOnto
    (hgraph.isConnected_image_simplexRim s).nonempty hT.1.isPathConnected

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactCompressionCarrier.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactCompressionOutside.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C V : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {h f₁ : E3 → E3} {ε : ℝ}
  {H : Finset E3 → Set E3}

private theorem compact_compression_of_shell_fill
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hcar : Section34CompactCarrierControl K h ε H)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    {fbl fblBd : Section34CompactSimplexIndex K 3 → Set E3}
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd) (s : Section34CompactSimplexIndex K 3)
    {w : Section34CompactVertexIndex K K'} {Dj Jd : Set E3}
    {q : (Fin 3 → ℝ) → E3}
    (hDw : Dj ⊆ section34CompactVertexBallImage srcBd f₁ w)
    (hDJ : Dj ∩ fblBd s = Jd) (hqJ : Jd = q '' stdSimplexBoundary 2)
    (hDP : Dj ∩ fbl s = q '' stdSimplexBoundary 2)
    (hwinc : Section34Incident w.1 s.1)
    (hDjT : Dj ⊆ frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s))
    {yJ : E3} (hyJ : yJ ∈ Jd)
    {Wc Xc Ein Eout Bin Bout Ain Aout Lin Lout Tin Tout O O₀ : Set E3}
    (hDO : Dj ⊆ O)
    (hfO₀ : fbl s ⊆ O₀)
    (hSgO₀ : frontier (⋃ u, section34CompactVertexBallImage src f₁ u) ∩ O₀ =
      frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) ∩ O₀)
    (hOO₀ : O ⊆ O₀)
    (hOMH : ∀ x ∈ O, ∀ t : Section34CompactSimplexIndex K 4, Section34Incident s.1 t.1 →
      x ∈ interior (H t.1))
    (hOMV : ∀ x ∈ O, ∀ u, u ≠ w → x ∉ section34CompactVertexBallImage src f₁ u)
    (hOMf : ∀ x ∈ O, ∀ s', s' ≠ s → x ∉ fbl s')
    (hOsplit : ∀ x ∈ O, ∀ e, x ∉ section34CompactSplitDiskImage srcBd f₁ e)
    (hLΘ : ∀ x ∈ Lin ∪ Lout,
      x ∉ frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s))
    (hAΘ : ∀ x ∈ Ain ∪ Aout,
      x ∈ frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) →
        x ∈ q '' stdSimplexBoundary 2)
    (hcarry : CarriesFirstHomologyOnto
      ((frontier (fbl s) ∩ frontier
        (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s)) \
          q '' stdSimplexBoundary 2)
      (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s))
    (hcrossPΘ : ∀ x ∈ frontier (fbl s) ∩ frontier
        (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s),
      HasPLCrossingAt (frontier (fbl s))
        (frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s)) x)
    (hcTreg : ∀ x ∈ frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s),
      x ∈ closure (interior (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s)))
    (hO₀def : O₀ = (⋃ u ∈ {u : Section34CompactVertexIndex K K' |
      ¬ Section34Incident u.1 s.1}, section34CompactVertexBallImage src f₁ u)ᶜ)
    (hShell :
      IsPLBall 3 Wc ∧ IsPLBall 3 Xc ∧ Xc ⊆ interior Wc ∧ Disjoint (interior (fbl s)) Xc ∧
      Wc = (fbl s) ∪ Xc ∪ Tin ∪ Tout ∧ frontier Wc = Lout ∪ Bout ∧ frontier Xc = Lin ∪ Bin ∧
      Ein ∪ Eout = frontier (fbl s) ∧ Ein ∩ Eout = q '' stdSimplexBoundary 2 ∧
      Ein = Bin ∪ Ain ∧ Eout = Bout ∪ Aout ∧ Bin ∩ Ain ⊆ Lin ∧ Bout ∩ Aout ⊆ Lout ∧
      Disjoint Bin (q '' stdSimplexBoundary 2) ∧ Disjoint Bout (q '' stdSimplexBoundary 2) ∧
      IsClosed Ein ∧ IsClosed Eout ∧ IsClosed Ain ∧ IsClosed Aout ∧ IsClosed Lin ∧
      IsClosed Lout ∧ IsClosed Bin ∧ IsClosed Bout ∧ Ain ∪ Aout ∪ Lin ∪ Lout ∪ Tin ∪ Tout ⊆ O ∧
      (Ain ∪ Aout) ∩ (frontier (section34CompactVertexBallImage src f₁ w) ∪ (⋃ e,
        section34CompactSplitDiskImage src f₁ e)) ⊆ q '' stdSimplexBoundary 2 ∧
      Disjoint (Lin ∪ Lout) (frontier (section34CompactVertexBallImage src f₁ w) ∪ (⋃ e,
        section34CompactSplitDiskImage src f₁ e)) ∧ Lin ∩ (fbl s) ⊆ Bin ∧ Lout ∩ (fbl s) ⊆ Bout ∧
      IsPLBall 3 (Xc ∪ Tin) ∧ frontier (Xc ∪ Tin) = Dj ∪ Ein ∧
      ∃ (R Lr : Set E3) (g : E3 → E3), IsOpen R ∧ R ⊆ O ∧ Lr ⊆ O ∧
        Tout ⊆ R ∪ (Dj ∪ Aout) ∧ closure R ⊆ R ∪ (Dj ∪ Aout) ∪ Lr ∧ ContinuousOn g (R ∪ Lr) ∧
        (∀ y ∈ Lr, g y = y) ∧ MapsTo g R R ∧ (∀ y ∈ R, g y ∉ Tout) ∧ Disjoint R (fbl s) ∧
        Disjoint R (frontier (section34CompactVertexBallImage src f₁ w) ∪ (⋃ e,
          section34CompactSplitDiskImage src f₁ e)) ∧ (R ⊆ (section34CompactVertexBallImage src f₁
          w) ∨ Disjoint R (section34CompactVertexBallImage src f₁ w)) ∧ Disjoint R (Xc ∪ Tin) ∧
        Disjoint (closure R) (interior (Xc ∪ Tin)) ∧
      ∃ (R' Lr' : Set E3) (g' : E3 → E3), IsOpen R' ∧ R' ⊆ O ∧ Lr' ⊆ O ∧
        Tin ⊆ R' ∪ (Dj ∪ Ain) ∧ closure R' ⊆ R' ∪ (Dj ∪ Ain) ∪ Lr' ∧ ContinuousOn g' (R' ∪ Lr') ∧
        (∀ y ∈ Lr', g' y = y) ∧ MapsTo g' R' R' ∧ (∀ y ∈ R', g' y ∉ Tin) ∧ Disjoint R' (fbl s) ∧
        Disjoint R' (frontier (section34CompactVertexBallImage src f₁ w) ∪ (⋃ e,
          section34CompactSplitDiskImage src f₁ e)) ∧ (R' ⊆ (section34CompactVertexBallImage src
          f₁ w) ∨ Disjoint R' (section34CompactVertexBallImage src f₁ w)) ∧ R' ⊆ interior (Xc ∪
          Tin) ∧
        Disjoint Tout (interior (Xc ∪ Tin)) ∧ IsPLBall 3 Tout ∧ frontier Tout = Dj ∪ Aout ∪ Lout ∧
        Tout ∩ (fbl s) = Aout ∧ Lin ⊆ Tin)
    (hclean : Disjoint (interior (Xc ∪ Tin))
      (frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s)) ∧
      ∀ u : Section34CompactVertexIndex K K', ¬ Section34Incident u.1 s.1 →
        Disjoint (Xc ∪ Tin) (section34CompactVertexBallImage src f₁ u)) :
    ∃ fbl' fblBd' : Section34CompactSimplexIndex K 3 → Set E3,
      Section34CompactFaceBallInvariants K K' h H (section34CompactVertexBallImage src f₁)
        (section34CompactSplitDiskImage srcBd f₁) fbl' fblBd' ∧
      (∀ s', s' ≠ s → fbl' s' = fbl s' ∧ fblBd' s' = fblBd s') ∧
      section34CompactTraceCount (section34CompactVertexBallImage src f₁) fblBd' s + 1 ≤
        section34CompactTraceCount (section34CompactVertexBallImage src f₁) fblBd s ∧
      section34CompactCrossingCount (section34CompactSplitDiskImage srcBd f₁) fblBd' s ≤
        section34CompactCrossingCount (section34CompactSplitDiskImage srcBd f₁) fblBd s := by
  classical
  obtain ⟨hfcell, hfrim, hfV, hf4, -, -, -, -, -, hsTs, -⟩ := id hinv
  obtain ⟨-, hf₁, -, -, hmark, -, -, hrimT, hnest, hVcar, -⟩ := id hgraph
  have hVcell := hcut.isPLCellOn_vertexBallImage hf₁
  have hEcell := hcut.isPLCellOn_splitDiskImage hf₁
  set T := section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s
  set Sg := frontier (⋃ u, section34CompactVertexBallImage src f₁ u)
  set Θ := frontier T
  obtain ⟨S₁, S₂, -, -, hTsolid, -⟩ := hnest s
  have hTcomp := hTsolid.isPolyhedron.isCompact
  have hTcl := hTcomp.isClosed
  have hΘT : Θ ⊆ T := hTcl.frontier_subset
  have hPb := (hfcell s).isPLBall_three
  have hPfr := (hfcell s).boundary_eq_frontier
  have hPcl := hPb.isPolyhedron.isClosed
  have hfbs := (hfcell s).boundary_subset
  have hDwV := hDw.trans (hVcell w).boundary_subset
  have hJdb : Jd ⊆ fblBd s := hDJ.symm.subset.trans inter_subset_right
  have hJdD : Jd ⊆ Dj := hDJ.symm.subset.trans inter_subset_left
  have hJD : q '' stdSimplexBoundary 2 ⊆ Dj := hqJ.symm.subset.trans hJdD
  have hJTr : q '' stdSimplexBoundary 2 ⊆ frontier (fbl s) ∩ Θ :=
    fun x hx => ⟨hPfr.subset (hJdb (hqJ.symm.subset hx)), hDjT (hJD hx)⟩
  have hwne : ∀ u : Section34CompactVertexIndex K K', ¬ Section34Incident u.1 s.1 → u ≠ w :=
    fun u hu he => hu (he ▸ hwinc)
  have hVT : ∀ u : Section34CompactVertexIndex K K', Section34Incident u.1 s.1 →
      section34CompactVertexBallImage src f₁ u ⊆ T := fun u hu x hx =>
    mem_iUnion₂.mpr ⟨⟨(s, u), hu⟩, rfl, hx⟩
  have hTinc : ∀ x ∈ T, ∃ u : Section34CompactVertexIndex K K', Section34Incident u.1 s.1 ∧
      x ∈ section34CompactVertexBallImage src f₁ u := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hx
    exact ⟨a.1.2, ha ▸ a.2, hxa⟩
  have hwt : ∀ t : Section34CompactSimplexIndex K 4, Section34Incident s.1 t.1 →
      Section34Incident w.1 t.1 :=
    fun t ht => hwinc.trans (convexHull_min ht (convex_convexHull ℝ _))
  have hVwt : ∀ t : Section34CompactSimplexIndex K 4, Section34Incident s.1 t.1 →
      section34CompactVertexBallImage src f₁ w ⊆ interior (H t.1) :=
    fun t ht x hx => hVcar w t.1 t.2.1 (hwt t ht) (Or.inr hx)
  have hDjV : ∀ u, u ≠ w → Disjoint Dj (section34CompactVertexBallImage src f₁ u) :=
    fun u hu => disjoint_left.mpr fun x hx hxV => hOMV x (hDO hx) u hu hxV
  have hy₀ : yJ ∈ fblBd s ∩ Sg := by
    refine ⟨hJdb hyJ, ?_⟩
    have hm : yJ ∈ frontier T ∩ O₀ :=
      ⟨hDjT (hJdD hyJ), hfO₀ (hfbs (hJdb hyJ))⟩
    rw [← hSgO₀] at hm
    exact hm.1
  have hcy₀ : yJ ∈ q '' stdSimplexBoundary 2 := hqJ.subset hyJ
  obtain ⟨hW, hX, hXW, hPX, hWeq,
    hWf, hXf, hEu, hEi, hEinB, hEoutB, hBAin, hBAout, hBinJ, hBoutJ, hEinc, hEoutc, hAinc,
    hAoutc, hLinc, hLoutc, hBinc, hBoutc, hsubO, hAVF, hLVF, hLinP, hLoutP, hYs, hYsf, R, Lr, g,
    hRo, hRO,
    hLrO, hToutR, hclR, hgc, hgLr, hgR, hgT, hRP, hRVF, hRV, hRY, hclRY, R', Lr', g', hR'o,
    hR'O, hLr'O, hTinR', hclR', hg'c, hg'Lr, hg'R, hg'T, hR'P, hR'VF, hR'V, hR'Y, hToutY,
    hToutb, hToutf,
    hToutP, hLinT⟩ := hShell
  have hAinO : Ain ⊆ O := fun x hx => hsubO (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx)))))
  have hAoutO : Aout ⊆ O := fun x hx => hsubO (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))
  have hLinO : Lin ⊆ O := fun x hx => hsubO (Or.inl (Or.inl (Or.inl (Or.inr hx))))
  have hLoutO : Lout ⊆ O := fun x hx => hsubO (Or.inl (Or.inl (Or.inr hx)))
  have hTinO : Tin ⊆ O := fun x hx => hsubO (Or.inl (Or.inr hx))
  have hToutO : Tout ⊆ O := fun x hx => hsubO (Or.inr hx)
  have hPfrE : frontier (fbl s) = Bin ∪ Ain ∪ (Bout ∪ Aout) := by
    rw [← hEu, hEinB, hEoutB]
  have hVobs : ∀ t : Section34CompactSimplexIndex K 4, Section34Incident s.1 t.1 →
      section34CompactVertexBallImage src f₁ w ⊆
        section34CompactTetraObstacle (section34CompactVertexBallImage src f₁) fbl t :=
    fun t ht x hx => Or.inl (mem_iUnion₂.mpr ⟨⟨(t, w), hwt t ht⟩, rfl, hx⟩)
  have hfobs : ∀ t : Section34CompactSimplexIndex K 4, Section34Incident s.1 t.1 →
      fbl s ⊆ section34CompactTetraObstacle (section34CompactVertexBallImage src f₁) fbl t :=
    fun t ht x hx => Or.inr (mem_iUnion₂.mpr ⟨s, ht, hx⟩)
  have hYfr : frontier (Xc ∪ Tin) ⊆ Dj ∪ fblBd s := by
    rw [hYsf]
    exact union_subset_union_right _ (fun x hx => hPfr.symm.subset (hEu.subset (Or.inl hx)))
  have hpocketH : ∀ t : Section34CompactSimplexIndex K 4, Section34Incident s.1 t.1 →
      Xc ∪ Tin ⊆ interior (H t.1) := by
    intro t ht
    have hfrY : frontier (Xc ∪ Tin) ⊆ interior (H t.1) :=
      hYfr.trans (union_subset (hDwV.trans (hVwt t ht)) (hfbs.trans (hsTs s t ht)))
    have hsub := (hcar.2.2 t.1 t.2.1).isPLBall_three.subset_of_isCompact_frontier_subset
      hYs.isPolyhedron.isCompact (hfrY.trans interior_subset)
    intro x hx
    by_cases hxi : x ∈ interior (Xc ∪ Tin)
    · exact interior_mono hsub hxi
    · exact hfrY ⟨subset_closure hx, hxi⟩
  have hPkfr : ∀ t : Section34CompactSimplexIndex K 4, Section34Incident s.1 t.1 →
      frontier (Xc ∪ Tin) ⊆
        section34CompactTetraObstacle (section34CompactVertexBallImage src f₁) fbl t :=
    fun t ht => hYfr.trans (union_subset (hDwV.trans (hVobs t ht)) (hfbs.trans (hfobs t ht)))
  have hTinP : Disjoint Tin (interior (fbl s)) := by
    refine Set.disjoint_left.mpr fun x hxT hxi => ?_
    rcases hTinR' hxT with hxR | hxD | hxA
    · exact Set.disjoint_left.mp hR'P hxR (interior_subset hxi)
    · exact (hJTr (hDP.subset ⟨hxD, interior_subset hxi⟩)).1.2 hxi
    · exact (hEu.subset (Or.inl (hEinB.symm.subset (Or.inr hxA)))).2 hxi
  have hYP : Disjoint (interior (fbl s)) (Xc ∪ Tin) := by
    refine Set.disjoint_left.mpr fun x hxi hx => ?_
    rcases hx with hxX | hxT
    · exact Set.disjoint_left.mp hPX hxi hxX
    · exact Set.disjoint_left.mp hTinP hxT hxi
  have hPW : fbl s ⊆ Wc := fun x hx => by
    rw [hWeq]
    exact Or.inl (Or.inl (Or.inl hx))
  have hRobsG : ∀ (t : Section34CompactSimplexIndex K 4), Section34Incident s.1 t.1 →
      ∀ A : Set E3, A ⊆ O → Disjoint A (fbl s) →
        (A ⊆ section34CompactVertexBallImage src f₁ w ∨
          Disjoint A (section34CompactVertexBallImage src f₁ w)) →
        A ⊆ section34CompactTetraObstacle (section34CompactVertexBallImage src f₁) fbl t ∨
          Disjoint A (section34CompactTetraObstacle (section34CompactVertexBallImage src f₁) fbl t)
      := by
    intro t ht A hAO hAP hAV
    rcases hAV with hAV | hAV
    · exact Or.inl (hAV.trans (hVobs t ht))
    · right
      refine disjoint_left.mpr fun x hx hxo => ?_
      rcases hxo with hxo | hxo
      · obtain ⟨a, -, hxa⟩ := mem_iUnion₂.mp hxo
        by_cases haw : a.1.2 = w
        · exact disjoint_left.mp hAV hx (haw ▸ hxa)
        · exact hOMV x (hAO hx) a.1.2 haw hxa
      · obtain ⟨s', -, hxs'⟩ := mem_iUnion₂.mp hxo
        by_cases hs' : s' = s
        · exact disjoint_left.mp hAP hx (hs' ▸ hxs')
        · exact hOMf x (hAO hx) s' hs' hxs'
  have hBhG : ∀ (t : Section34CompactSimplexIndex K 4), Section34Incident s.1 t.1 →
      ∀ A : Set E3, A ⊆ frontier (fbl s) → Dj ∪ A ⊆
        section34CompactTetraObstacle (section34CompactVertexBallImage src f₁) fbl t :=
    fun t ht A hA => union_subset (hDwV.trans (hVobs t ht))
      (hA.trans (hPcl.frontier_subset.trans (hfobs t ht)))
  have hAinP : Ain ⊆ frontier (fbl s) :=
    fun x hx => hEu.subset (Or.inl (hEinB.symm.subset (Or.inr hx)))
  have hAoutP : Aout ⊆ frontier (fbl s) :=
    fun x hx => hEu.subset (Or.inr (hEoutB.symm.subset (Or.inr hx)))
  have hMkO : ∀ (t : Section34CompactSimplexIndex K 4), Section34Incident s.1 t.1 →
      ∀ u : Section34CompactVertexIndex K K', ¬ Section34Incident u.1 t.1 →
        ∀ y ∈ h '' (u.1 : Set E3), y ∉ O := by
    intro t ht u hu y hy hyO
    have huw : u ≠ w := fun he => hu (he ▸ hwt t ht)
    exact hOMV y hyO u huw (interior_subset (hmark u hy))
  have hObdd : ∀ (t : Section34CompactSimplexIndex K 4), Section34Incident s.1 t.1 →
      Bornology.IsBounded O := fun t ht =>
    (hcar.2.2 t.1 t.2.1).isCompact.isBounded.subset
      (fun x hx => interior_subset (hOMH x hx t ht))
  have hfillΘ : Disjoint Θ (interior Xc) :=
    hclean.1.symm.mono_right (interior_mono subset_union_left)
  have hfillV : ∀ u : Section34CompactVertexIndex K K', ¬ Section34Incident u.1 s.1 →
      Disjoint Xc (section34CompactVertexBallImage src f₁ u) :=
    fun u hu => (hclean.2 u hu).mono_left subset_union_left
  have hLinΘ : Disjoint Lin Θ := Set.disjoint_left.mpr fun x hx => hLΘ x (Or.inl hx)
  have hBinΘ : Disjoint Bin Θ := by
    refine disjoint_torus_of_disjoint_interior hPb hX hPX hXf
      (by rw [← hEu, hEinB, union_assoc]) hLinc (hAinc.union hEoutc) ?_ hLinΘ hfillΘ rfl
      hTcl hcrossPΘ hcTreg
    rintro x ⟨hxB, hxA | hxE⟩
    · exact hBAin ⟨hxB, hxA⟩
    · have hxJ : x ∈ q '' stdSimplexBoundary 2 :=
        hEi.subset ⟨hEinB.symm.subset (Or.inl hxB), hxE⟩
      exact absurd hxJ (Set.disjoint_left.mp hBinJ hxB)
  have hWΘ : frontier Wc ∩ Θ = (frontier (fbl s) ∩ Θ) \ q '' stdSimplexBoundary 2 := by
    rw [hWf]
    ext x
    constructor
    · rintro ⟨hxL | hxB, hxΘ⟩
      · exact absurd hxΘ (hLΘ x (Or.inr hxL))
      · exact ⟨⟨hEu.subset (Or.inr (hEoutB.symm.subset (Or.inl hxB))), hxΘ⟩,
          fun hxJ => Set.disjoint_left.mp hBoutJ hxB hxJ⟩
    · rintro ⟨⟨hxP, hxΘ⟩, hxJ⟩
      rw [hPfrE] at hxP
      rcases hxP with (hxB | hxA) | (hxB | hxA)
      · exact absurd hxΘ (Set.disjoint_left.mp hBinΘ hxB)
      · exact absurd (hAΘ x (Or.inl hxA) hxΘ) hxJ
      · exact ⟨Or.inr hxB, hxΘ⟩
      · exact absurd (hAΘ x (Or.inr hxA) hxΘ) hxJ
  have hXΘ : Disjoint Xc Θ := by
    refine Set.disjoint_left.mpr fun x hx hxΘ => ?_
    by_cases hxi : x ∈ interior Xc
    · exact Set.disjoint_left.mp hfillΘ hxΘ hxi
    · have hxf : x ∈ frontier Xc := ⟨subset_closure hx, hxi⟩
      rw [hXf] at hxf
      rcases hxf with hxL | hxB
      · exact hLΘ x (Or.inl hxL) hxΘ
      · exact Set.disjoint_left.mp hBinΘ hxB hxΘ
  have hXN : ∀ s', s' ≠ s → Xc ∩ fbl s' ⊆
      interior (⋃ u, section34CompactVertexBallImage src f₁ u) := by
    intro s' hs'
    have hTN : interior T ⊆ interior (⋃ u, section34CompactVertexBallImage src f₁ u) :=
      interior_mono fun x hx => by
        obtain ⟨u, -, hxu⟩ := hTinc x hx
        exact mem_iUnion.mpr ⟨u, hxu⟩
    rcases subset_interior_or_subset_compl_of_disjoint_frontier hTcl
      hX.isConnected.isPreconnected hXΘ with hXT | hXT
    · exact fun x hx => hTN (hXT hx.1)
    · have hXNd : ∀ x ∈ Xc, ∀ u, x ∉ section34CompactVertexBallImage src f₁ u := by
        intro x hx u hxu
        by_cases hu : Section34Incident u.1 s.1
        · exact hXT hx (hVT u hu hxu)
        · exact disjoint_left.mp (hfillV u hu) hx hxu
      have hdisj : Disjoint (fbl s') (frontier Xc) := by
        rw [hXf]
        refine disjoint_left.mpr fun x hx hxF => ?_
        rcases hxF with hxL | hxB
        · exact hOMf x (hLinO hxL) s' hs' hx
        · have hxP : x ∈ fbl s := hPcl.frontier_subset
            (hEu.subset (Or.inl (hEinB.symm.subset (Or.inl hxB))))
          obtain ⟨u, hxu⟩ := mem_iUnion.mp (interior_subset (hf4 s s' (Ne.symm hs') ⟨hxP, hx⟩))
          exact hXNd x (hX.isPolyhedron.isClosed.frontier_subset
            (hXf.symm.subset (Or.inr hxB))) u hxu
      rintro x ⟨hxX, hxs'⟩
      exfalso
      have hsub : fbl s' ⊆ Xc :=
        IsPreconnected.subset_of_disjoint_frontier (hfcell s').isConnected.isPreconnected
          ⟨x, hxs', hxX⟩ hdisj
      obtain ⟨z, hz⟩ := (hgraph.isConnected_image_simplexRim s').nonempty
      obtain ⟨a, -, hza⟩ := mem_iUnion₂.mp (interior_subset (hrimT s' hz))
      exact hXNd z (hsub (interior_subset (hfrim s' hz))) a.1.2 hza
  have hZV : ∀ u : Section34CompactVertexIndex K K', ¬ Section34Incident u.1 s.1 →
      Disjoint (Xc ∪ Tin ∪ Tout) (section34CompactVertexBallImage src f₁ u) := by
    intro u hu
    refine disjoint_left.mpr fun x hx hxu => ?_
    rcases hx with (hx | hx) | hx
    · exact disjoint_left.mp (hfillV u hu) hx hxu
    · exact hOMV x (hTinO hx) u (hwne u hu) hxu
    · exact hOMV x (hToutO hx) u (hwne u hu) hxu
  have hZs : ∀ s', s' ≠ s → (Xc ∪ Tin ∪ Tout) ∩ fbl s' ⊆
      interior (⋃ u, section34CompactVertexBallImage src f₁ u) := by
    rintro s' hs' x ⟨(hx | hx) | hx, hxs'⟩
    · exact hXN s' hs' ⟨hx, hxs'⟩
    · exact False.elim (hOMf x (hTinO hx) s' hs' hxs')
    · exact False.elim (hOMf x (hToutO hx) s' hs' hxs')
  have hZH : ∀ t : Section34CompactSimplexIndex K 4, Section34Incident s.1 t.1 →
      Xc ∪ Tin ∪ Tout ⊆ interior (H t.1) := by
    intro t ht x hx
    rcases hx with hx | hx
    · exact hpocketH t ht hx
    · exact hOMH x (hToutO hx) t ht
  have hWO₀ : Wc ⊆ O₀ := by
    rw [hWeq]
    rintro x (((hx | hx) | hx) | hx)
    · exact hfO₀ hx
    · rw [hO₀def]
      intro hxA
      obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp hxA
      exact disjoint_left.mp (hfillV u hu) hx hxu
    · exact hOO₀ (hTinO hx)
    · exact hOO₀ (hToutO hx)
  have hGZ : Wc ⊆ fbl s ∪ (Xc ∪ Tin ∪ Tout) := by
    rw [hWeq]
    rintro x (((hx | hx) | hx) | hx)
    · exact Or.inl hx
    · exact Or.inr (Or.inl (Or.inl hx))
    · exact Or.inr (Or.inl (Or.inr hx))
    · exact Or.inr (Or.inr hx)
  have hr : ∀ t : Section34CompactSimplexIndex K 4, Section34Incident s.1 t.1 →
      ∃ (r : E3 → E3) (Y B : Set E3), IsCompact Y ∧ Bornology.IsBounded B ∧
        frontier Y ⊆
          section34CompactTetraObstacle (section34CompactVertexBallImage src f₁) fbl t ∧
        ContinuousOn r ((section34CompactTetraObstacle
          (section34CompactVertexBallImage src f₁) fbl t)ᶜ \ Y) ∧
        MapsTo r ((section34CompactTetraObstacle (section34CompactVertexBallImage src f₁)
          fbl t)ᶜ \ Y)
          (section34CompactTetraObstacle (section34CompactVertexBallImage src f₁) fbl t ∪
            (Xc ∪ Tin ∪ Tout))ᶜ ∧
        (∀ x ∉ B, r x = x) ∧
        ∀ u : Section34CompactVertexIndex K K', ¬ Section34Incident u.1 t.1 →
          ∀ y ∈ h '' (u.1 : Set E3), r y = y := by
    intro t ht
    obtain ⟨r, hrc, hrm, hrid, hrR⟩ := exists_compactPush hRo hclR (hBhG t ht Aout hAoutP)
      hgc hgLr hgR hgT hToutR (hRobsG t ht R hRO hRP hRV)
    refine ⟨r, Xc ∪ Tin, O, hYs.isPolyhedron.isCompact, hObdd t ht, hPkfr t ht,
      hrc.mono sdiff_subset, ?_, fun x hx => hrid x (fun h => hx (hRO h)),
      fun u hu y hy => hrid y (fun h => hMkO t ht u hu y hy (hRO h))⟩
    intro x hx
    have hm := hrm hx.1
    have hy : r x ∉ Xc ∪ Tin := by
      by_cases hxR : x ∈ R
      · exact disjoint_left.mp hRY (hrR hxR)
      · rw [hrid x hxR]
        exact hx.2
    rintro (ho | hY | hT)
    · exact hm (Or.inl ho)
    · exact hy hY
    · exact hm (Or.inr hT)
  have hOc : IsOpen (Lout ∪ Ein ∪ Aout)ᶜ := ((hLoutc.union hEinc).union hAoutc).isOpen_compl
  have hfrO : frontier Wc ∩ (Lout ∪ Ein ∪ Aout)ᶜ =
      frontier (fbl s) ∩ (Lout ∪ Ein ∪ Aout)ᶜ := by
    rw [hWf, ← hEu, hEoutB]
    ext x
    constructor
    · rintro ⟨hxL | hxB, hxO⟩
      · exact absurd (Or.inl (Or.inl hxL)) hxO
      · exact ⟨Or.inr (Or.inl hxB), hxO⟩
    · rintro ⟨hxE | hxB | hxA, hxO⟩
      · exact absurd (Or.inl (Or.inr hxE)) hxO
      · exact ⟨Or.inr hxB, hxO⟩
      · exact absurd (Or.inr hxA) hxO
  have hk2 : frontier Wc ∩ Θ ⊆ (Lout ∪ Ein ∪ Aout)ᶜ := by
    rw [hWΘ]
    rintro x ⟨⟨hxP, hxΘ⟩, hxJ⟩ ((hxL | hxE) | hxA)
    · exact hLΘ x (Or.inr hxL) hxΘ
    · rw [hEinB] at hxE
      rcases hxE with hxB | hxA
      · exact Set.disjoint_left.mp hBinΘ hxB hxΘ
      · exact hxJ (hAΘ x (Or.inl hxA) hxΘ)
    · exact hxJ (hAΘ x (Or.inr hxA) hxΘ)
  have hk4 : ∀ e : Section34CompactEdgeIndex K K',
      frontier Wc ∩ section34CompactSplitDiskImage srcBd f₁ e ⊆ (Lout ∪ Ein ∪ Aout)ᶜ := by
    rintro e x ⟨hxW, hxE⟩ ((hxL | hxI) | hxA)
    · exact hOsplit x (hLoutO hxL) e hxE
    · rw [hWf] at hxW
      rcases hxW with hxL | hxB
      · exact hOsplit x (hLoutO hxL) e hxE
      · have hxJ := hEi.subset ⟨hxI, hEoutB.symm.subset (Or.inl hxB)⟩
        exact hOsplit x (hDO (hJD hxJ)) e hxE
    · exact hOsplit x (hAoutO hxA) e hxE
  have hk3 : frontier Wc ∩ Θ = frontier (fbl s) ∩ Θ ∩ Bout := by
    rw [hWΘ]
    ext x
    constructor
    · rintro ⟨⟨hxP, hxΘ⟩, hxJ⟩
      refine ⟨⟨hxP, hxΘ⟩, ?_⟩
      rw [hPfrE] at hxP
      rcases hxP with (hxB | hxA) | (hxB | hxA)
      · exact absurd hxΘ (Set.disjoint_left.mp hBinΘ hxB)
      · exact absurd (hAΘ x (Or.inl hxA) hxΘ) hxJ
      · exact hxB
      · exact absurd (hAΘ x (Or.inr hxA) hxΘ) hxJ
    · rintro ⟨hxPΘ, hxB⟩
      exact ⟨hxPΘ, fun hxJ => Set.disjoint_left.mp hBoutJ hxB hxJ⟩
  have h7 : CarriesIntegralFirstHomologyOnto (frontier Wc ∩ Θ) T := by
    change CarriesFirstHomologyOnto (frontier Wc ∩ Θ) T
    rw [hWΘ]
    exact hcarry
  exact exists_compactCompression_of_ball hinv s hfO₀ hSgO₀ hW hWO₀
    ((hfrim s).trans (interior_mono hPW)) hGZ hZV hZs hZH hr hOc
    (by rw [hPfr]; exact hfrO) hk2 hk4 (by rw [hPfr]; exact hk3) hBoutc hy₀
    (fun hx => disjoint_left.mp hBoutJ hx hcy₀) h7

private theorem compact_compression_of_shell_tube
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hcar : Section34CompactCarrierControl K h ε H)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    {fbl fblBd : Section34CompactSimplexIndex K 3 → Set E3}
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd) (s : Section34CompactSimplexIndex K 3)
    {w : Section34CompactVertexIndex K K'} {Dj Jd : Set E3}
    {q : (Fin 3 → ℝ) → E3}
    (hDw : Dj ⊆ section34CompactVertexBallImage srcBd f₁ w)
    (hDJ : Dj ∩ fblBd s = Jd) (hqJ : Jd = q '' stdSimplexBoundary 2)
    (hDP : Dj ∩ fbl s = q '' stdSimplexBoundary 2)
    (hwinc : Section34Incident w.1 s.1)
    (hDjT : Dj ⊆ frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s))
    {yJ : E3} (hyJ : yJ ∈ Jd)
    {Wc Xc Ein Eout Bin Bout Ain Aout Lin Lout Tin Tout O O₀ : Set E3}
    (hDO : Dj ⊆ O)
    (hfO₀ : fbl s ⊆ O₀)
    (hSgO₀ : frontier (⋃ u, section34CompactVertexBallImage src f₁ u) ∩ O₀ =
      frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) ∩ O₀)
    (hOO₀ : O ⊆ O₀)
    (hOMH : ∀ x ∈ O, ∀ t : Section34CompactSimplexIndex K 4, Section34Incident s.1 t.1 →
      x ∈ interior (H t.1))
    (hOMV : ∀ x ∈ O, ∀ u, u ≠ w → x ∉ section34CompactVertexBallImage src f₁ u)
    (hOMf : ∀ x ∈ O, ∀ s', s' ≠ s → x ∉ fbl s')
    (hOsplit : ∀ x ∈ O, ∀ e, x ∉ section34CompactSplitDiskImage srcBd f₁ e)
    (hLΘ : ∀ x ∈ Lin ∪ Lout,
      x ∉ frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s))
    (hAΘ : ∀ x ∈ Ain ∪ Aout,
      x ∈ frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) →
        x ∈ q '' stdSimplexBoundary 2)
    (hcarry : CarriesFirstHomologyOnto
      ((frontier (fbl s) ∩ frontier
        (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s)) \
          q '' stdSimplexBoundary 2)
      (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s))
    (hShell :
      IsPLBall 3 Wc ∧ IsPLBall 3 Xc ∧ Xc ⊆ interior Wc ∧ Disjoint (interior (fbl s)) Xc ∧
      Wc = (fbl s) ∪ Xc ∪ Tin ∪ Tout ∧ frontier Wc = Lout ∪ Bout ∧ frontier Xc = Lin ∪ Bin ∧
      Ein ∪ Eout = frontier (fbl s) ∧ Ein ∩ Eout = q '' stdSimplexBoundary 2 ∧
      Ein = Bin ∪ Ain ∧ Eout = Bout ∪ Aout ∧ Bin ∩ Ain ⊆ Lin ∧ Bout ∩ Aout ⊆ Lout ∧
      Disjoint Bin (q '' stdSimplexBoundary 2) ∧ Disjoint Bout (q '' stdSimplexBoundary 2) ∧
      IsClosed Ein ∧ IsClosed Eout ∧ IsClosed Ain ∧ IsClosed Aout ∧ IsClosed Lin ∧
      IsClosed Lout ∧ IsClosed Bin ∧ IsClosed Bout ∧ Ain ∪ Aout ∪ Lin ∪ Lout ∪ Tin ∪ Tout ⊆ O ∧
      (Ain ∪ Aout) ∩ (frontier (section34CompactVertexBallImage src f₁ w) ∪ (⋃ e,
        section34CompactSplitDiskImage src f₁ e)) ⊆ q '' stdSimplexBoundary 2 ∧
      Disjoint (Lin ∪ Lout) (frontier (section34CompactVertexBallImage src f₁ w) ∪ (⋃ e,
        section34CompactSplitDiskImage src f₁ e)) ∧ Lin ∩ (fbl s) ⊆ Bin ∧ Lout ∩ (fbl s) ⊆ Bout ∧
      IsPLBall 3 (Xc ∪ Tin) ∧ frontier (Xc ∪ Tin) = Dj ∪ Ein ∧
      ∃ (R Lr : Set E3) (g : E3 → E3), IsOpen R ∧ R ⊆ O ∧ Lr ⊆ O ∧
        Tout ⊆ R ∪ (Dj ∪ Aout) ∧ closure R ⊆ R ∪ (Dj ∪ Aout) ∪ Lr ∧ ContinuousOn g (R ∪ Lr) ∧
        (∀ y ∈ Lr, g y = y) ∧ MapsTo g R R ∧ (∀ y ∈ R, g y ∉ Tout) ∧ Disjoint R (fbl s) ∧
        Disjoint R (frontier (section34CompactVertexBallImage src f₁ w) ∪ (⋃ e,
          section34CompactSplitDiskImage src f₁ e)) ∧ (R ⊆ (section34CompactVertexBallImage src f₁
          w) ∨ Disjoint R (section34CompactVertexBallImage src f₁ w)) ∧ Disjoint R (Xc ∪ Tin) ∧
        Disjoint (closure R) (interior (Xc ∪ Tin)) ∧
      ∃ (R' Lr' : Set E3) (g' : E3 → E3), IsOpen R' ∧ R' ⊆ O ∧ Lr' ⊆ O ∧
        Tin ⊆ R' ∪ (Dj ∪ Ain) ∧ closure R' ⊆ R' ∪ (Dj ∪ Ain) ∪ Lr' ∧ ContinuousOn g' (R' ∪ Lr') ∧
        (∀ y ∈ Lr', g' y = y) ∧ MapsTo g' R' R' ∧ (∀ y ∈ R', g' y ∉ Tin) ∧ Disjoint R' (fbl s) ∧
        Disjoint R' (frontier (section34CompactVertexBallImage src f₁ w) ∪ (⋃ e,
          section34CompactSplitDiskImage src f₁ e)) ∧ (R' ⊆ (section34CompactVertexBallImage src
          f₁ w) ∨ Disjoint R' (section34CompactVertexBallImage src f₁ w)) ∧ R' ⊆ interior (Xc ∪
          Tin) ∧
        Disjoint Tout (interior (Xc ∪ Tin)) ∧ IsPLBall 3 Tout ∧ frontier Tout = Dj ∪ Aout ∪ Lout ∧
        Tout ∩ (fbl s) = Aout ∧ Lin ⊆ Tin)
    (hclean : ¬ (Disjoint (interior (Xc ∪ Tin))
      (frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s)) ∧
      ∀ u : Section34CompactVertexIndex K K', ¬ Section34Incident u.1 s.1 →
        Disjoint (Xc ∪ Tin) (section34CompactVertexBallImage src f₁ u))) :
    ∃ fbl' fblBd' : Section34CompactSimplexIndex K 3 → Set E3,
      Section34CompactFaceBallInvariants K K' h H (section34CompactVertexBallImage src f₁)
        (section34CompactSplitDiskImage srcBd f₁) fbl' fblBd' ∧
      (∀ s', s' ≠ s → fbl' s' = fbl s' ∧ fblBd' s' = fblBd s') ∧
      section34CompactTraceCount (section34CompactVertexBallImage src f₁) fblBd' s + 1 ≤
        section34CompactTraceCount (section34CompactVertexBallImage src f₁) fblBd s ∧
      section34CompactCrossingCount (section34CompactSplitDiskImage srcBd f₁) fblBd' s ≤
        section34CompactCrossingCount (section34CompactSplitDiskImage srcBd f₁) fblBd s := by
  classical
  obtain ⟨hfcell, hfrim, hfV, hf4, -, -, -, -, -, hsTs, -⟩ := id hinv
  obtain ⟨-, hf₁, -, -, hmark, -, -, hrimT, hnest, hVcar, -⟩ := id hgraph
  have hVcell := hcut.isPLCellOn_vertexBallImage hf₁
  have hEcell := hcut.isPLCellOn_splitDiskImage hf₁
  set T := section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s
  set Sg := frontier (⋃ u, section34CompactVertexBallImage src f₁ u)
  set Θ := frontier T
  obtain ⟨S₁, S₂, -, -, hTsolid, -⟩ := hnest s
  have hTcomp := hTsolid.isPolyhedron.isCompact
  have hTcl := hTcomp.isClosed
  have hΘT : Θ ⊆ T := hTcl.frontier_subset
  have hPb := (hfcell s).isPLBall_three
  have hPfr := (hfcell s).boundary_eq_frontier
  have hPcl := hPb.isPolyhedron.isClosed
  have hfbs := (hfcell s).boundary_subset
  have hDwV := hDw.trans (hVcell w).boundary_subset
  have hJdb : Jd ⊆ fblBd s := hDJ.symm.subset.trans inter_subset_right
  have hJdD : Jd ⊆ Dj := hDJ.symm.subset.trans inter_subset_left
  have hJD : q '' stdSimplexBoundary 2 ⊆ Dj := hqJ.symm.subset.trans hJdD
  have hJTr : q '' stdSimplexBoundary 2 ⊆ frontier (fbl s) ∩ Θ :=
    fun x hx => ⟨hPfr.subset (hJdb (hqJ.symm.subset hx)), hDjT (hJD hx)⟩
  have hwne : ∀ u : Section34CompactVertexIndex K K', ¬ Section34Incident u.1 s.1 → u ≠ w :=
    fun u hu he => hu (he ▸ hwinc)
  have hVT : ∀ u : Section34CompactVertexIndex K K', Section34Incident u.1 s.1 →
      section34CompactVertexBallImage src f₁ u ⊆ T := fun u hu x hx =>
    mem_iUnion₂.mpr ⟨⟨(s, u), hu⟩, rfl, hx⟩
  have hTinc : ∀ x ∈ T, ∃ u : Section34CompactVertexIndex K K', Section34Incident u.1 s.1 ∧
      x ∈ section34CompactVertexBallImage src f₁ u := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hx
    exact ⟨a.1.2, ha ▸ a.2, hxa⟩
  have hwt : ∀ t : Section34CompactSimplexIndex K 4, Section34Incident s.1 t.1 →
      Section34Incident w.1 t.1 :=
    fun t ht => hwinc.trans (convexHull_min ht (convex_convexHull ℝ _))
  have hVwt : ∀ t : Section34CompactSimplexIndex K 4, Section34Incident s.1 t.1 →
      section34CompactVertexBallImage src f₁ w ⊆ interior (H t.1) :=
    fun t ht x hx => hVcar w t.1 t.2.1 (hwt t ht) (Or.inr hx)
  have hDjV : ∀ u, u ≠ w → Disjoint Dj (section34CompactVertexBallImage src f₁ u) :=
    fun u hu => disjoint_left.mpr fun x hx hxV => hOMV x (hDO hx) u hu hxV
  have hy₀ : yJ ∈ fblBd s ∩ Sg := by
    refine ⟨hJdb hyJ, ?_⟩
    have hm : yJ ∈ frontier T ∩ O₀ :=
      ⟨hDjT (hJdD hyJ), hfO₀ (hfbs (hJdb hyJ))⟩
    rw [← hSgO₀] at hm
    exact hm.1
  have hcy₀ : yJ ∈ q '' stdSimplexBoundary 2 := hqJ.subset hyJ
  obtain ⟨hW, hX, hXW, hPX, hWeq,
    hWf, hXf, hEu, hEi, hEinB, hEoutB, hBAin, hBAout, hBinJ, hBoutJ, hEinc, hEoutc, hAinc,
    hAoutc, hLinc, hLoutc, hBinc, hBoutc, hsubO, hAVF, hLVF, hLinP, hLoutP, hYs, hYsf, R, Lr, g,
    hRo, hRO,
    hLrO, hToutR, hclR, hgc, hgLr, hgR, hgT, hRP, hRVF, hRV, hRY, hclRY, R', Lr', g', hR'o,
    hR'O, hLr'O, hTinR', hclR', hg'c, hg'Lr, hg'R, hg'T, hR'P, hR'VF, hR'V, hR'Y, hToutY,
    hToutb, hToutf,
    hToutP, hLinT⟩ := hShell
  have hAinO : Ain ⊆ O := fun x hx => hsubO (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx)))))
  have hAoutO : Aout ⊆ O := fun x hx => hsubO (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))
  have hLinO : Lin ⊆ O := fun x hx => hsubO (Or.inl (Or.inl (Or.inl (Or.inr hx))))
  have hLoutO : Lout ⊆ O := fun x hx => hsubO (Or.inl (Or.inl (Or.inr hx)))
  have hTinO : Tin ⊆ O := fun x hx => hsubO (Or.inl (Or.inr hx))
  have hToutO : Tout ⊆ O := fun x hx => hsubO (Or.inr hx)
  have hPfrE : frontier (fbl s) = Bin ∪ Ain ∪ (Bout ∪ Aout) := by
    rw [← hEu, hEinB, hEoutB]
  have hVobs : ∀ t : Section34CompactSimplexIndex K 4, Section34Incident s.1 t.1 →
      section34CompactVertexBallImage src f₁ w ⊆
        section34CompactTetraObstacle (section34CompactVertexBallImage src f₁) fbl t :=
    fun t ht x hx => Or.inl (mem_iUnion₂.mpr ⟨⟨(t, w), hwt t ht⟩, rfl, hx⟩)
  have hfobs : ∀ t : Section34CompactSimplexIndex K 4, Section34Incident s.1 t.1 →
      fbl s ⊆ section34CompactTetraObstacle (section34CompactVertexBallImage src f₁) fbl t :=
    fun t ht x hx => Or.inr (mem_iUnion₂.mpr ⟨s, ht, hx⟩)
  have hYfr : frontier (Xc ∪ Tin) ⊆ Dj ∪ fblBd s := by
    rw [hYsf]
    exact union_subset_union_right _ (fun x hx => hPfr.symm.subset (hEu.subset (Or.inl hx)))
  have hpocketH : ∀ t : Section34CompactSimplexIndex K 4, Section34Incident s.1 t.1 →
      Xc ∪ Tin ⊆ interior (H t.1) := by
    intro t ht
    have hfrY : frontier (Xc ∪ Tin) ⊆ interior (H t.1) :=
      hYfr.trans (union_subset (hDwV.trans (hVwt t ht)) (hfbs.trans (hsTs s t ht)))
    have hsub := (hcar.2.2 t.1 t.2.1).isPLBall_three.subset_of_isCompact_frontier_subset
      hYs.isPolyhedron.isCompact (hfrY.trans interior_subset)
    intro x hx
    by_cases hxi : x ∈ interior (Xc ∪ Tin)
    · exact interior_mono hsub hxi
    · exact hfrY ⟨subset_closure hx, hxi⟩
  have hPkfr : ∀ t : Section34CompactSimplexIndex K 4, Section34Incident s.1 t.1 →
      frontier (Xc ∪ Tin) ⊆
        section34CompactTetraObstacle (section34CompactVertexBallImage src f₁) fbl t :=
    fun t ht => hYfr.trans (union_subset (hDwV.trans (hVobs t ht)) (hfbs.trans (hfobs t ht)))
  have hTinP : Disjoint Tin (interior (fbl s)) := by
    refine Set.disjoint_left.mpr fun x hxT hxi => ?_
    rcases hTinR' hxT with hxR | hxD | hxA
    · exact Set.disjoint_left.mp hR'P hxR (interior_subset hxi)
    · exact (hJTr (hDP.subset ⟨hxD, interior_subset hxi⟩)).1.2 hxi
    · exact (hEu.subset (Or.inl (hEinB.symm.subset (Or.inr hxA)))).2 hxi
  have hYP : Disjoint (interior (fbl s)) (Xc ∪ Tin) := by
    refine Set.disjoint_left.mpr fun x hxi hx => ?_
    rcases hx with hxX | hxT
    · exact Set.disjoint_left.mp hPX hxi hxX
    · exact Set.disjoint_left.mp hTinP hxT hxi
  have hPW : fbl s ⊆ Wc := fun x hx => by
    rw [hWeq]
    exact Or.inl (Or.inl (Or.inl hx))
  have hRobsG : ∀ (t : Section34CompactSimplexIndex K 4), Section34Incident s.1 t.1 →
      ∀ A : Set E3, A ⊆ O → Disjoint A (fbl s) →
        (A ⊆ section34CompactVertexBallImage src f₁ w ∨
          Disjoint A (section34CompactVertexBallImage src f₁ w)) →
        A ⊆ section34CompactTetraObstacle (section34CompactVertexBallImage src f₁) fbl t ∨
          Disjoint A (section34CompactTetraObstacle (section34CompactVertexBallImage src f₁) fbl t)
      := by
    intro t ht A hAO hAP hAV
    rcases hAV with hAV | hAV
    · exact Or.inl (hAV.trans (hVobs t ht))
    · right
      refine disjoint_left.mpr fun x hx hxo => ?_
      rcases hxo with hxo | hxo
      · obtain ⟨a, -, hxa⟩ := mem_iUnion₂.mp hxo
        by_cases haw : a.1.2 = w
        · exact disjoint_left.mp hAV hx (haw ▸ hxa)
        · exact hOMV x (hAO hx) a.1.2 haw hxa
      · obtain ⟨s', -, hxs'⟩ := mem_iUnion₂.mp hxo
        by_cases hs' : s' = s
        · exact disjoint_left.mp hAP hx (hs' ▸ hxs')
        · exact hOMf x (hAO hx) s' hs' hxs'
  have hBhG : ∀ (t : Section34CompactSimplexIndex K 4), Section34Incident s.1 t.1 →
      ∀ A : Set E3, A ⊆ frontier (fbl s) → Dj ∪ A ⊆
        section34CompactTetraObstacle (section34CompactVertexBallImage src f₁) fbl t :=
    fun t ht A hA => union_subset (hDwV.trans (hVobs t ht))
      (hA.trans (hPcl.frontier_subset.trans (hfobs t ht)))
  have hAinP : Ain ⊆ frontier (fbl s) :=
    fun x hx => hEu.subset (Or.inl (hEinB.symm.subset (Or.inr hx)))
  have hAoutP : Aout ⊆ frontier (fbl s) :=
    fun x hx => hEu.subset (Or.inr (hEoutB.symm.subset (Or.inr hx)))
  have hMkO : ∀ (t : Section34CompactSimplexIndex K 4), Section34Incident s.1 t.1 →
      ∀ u : Section34CompactVertexIndex K K', ¬ Section34Incident u.1 t.1 →
        ∀ y ∈ h '' (u.1 : Set E3), y ∉ O := by
    intro t ht u hu y hy hyO
    have huw : u ≠ w := fun he => hu (he ▸ hwt t ht)
    exact hOMV y hyO u huw (interior_subset (hmark u hy))
  have hObdd : ∀ (t : Section34CompactSimplexIndex K 4), Section34Incident s.1 t.1 →
      Bornology.IsBounded O := fun t ht =>
    (hcar.2.2 t.1 t.2.1).isCompact.isBounded.subset
      (fun x hx => interior_subset (hOMH x hx t ht))
  have hYintP : Disjoint (interior (Xc ∪ Tin)) (fbl s) := by
    refine disjoint_left.mpr fun x hx hxP => ?_
    have hxcl : x ∈ closure (interior (fbl s)) :=
      (hPb.closure_interior_of_finrank (by simp)).symm ▸ hxP
    obtain ⟨z, hzY, hzP⟩ := mem_closure_iff.mp hxcl _ isOpen_interior hx
    exact disjoint_left.mp hYP hzP (interior_subset hzY)
  have hz : ∃ z ∈ interior (Xc ∪ Tin), z ∉ T := by
    rcases not_and_or.mp hclean with hbad | hbad
    · rw [not_disjoint_iff] at hbad
      obtain ⟨y, hyY, hyΘ⟩ := hbad
      have hcl : y ∈ closure Tᶜ := by
        change y ∈ frontier T at hyΘ
        rw [frontier_eq_closure_inter_closure] at hyΘ
        exact hyΘ.2
      obtain ⟨z, hzY, hzT⟩ := mem_closure_iff.mp hcl _ isOpen_interior hyY
      exact ⟨z, hzY, hzT⟩
    · push Not at hbad
      obtain ⟨u, hu, hne⟩ := hbad
      rw [not_disjoint_iff] at hne
      obtain ⟨y, hyY, hyu⟩ := hne
      have hyfr : y ∉ frontier (Xc ∪ Tin) := by
        intro hyf
        rcases hYfr hyf with hyD | hyB
        · exact disjoint_left.mp (hDjV u (hwne u hu)) hyD hyu
        · exact notMem_empty y ((hfV s u hu) ▸ ⟨hfbs hyB, hyu⟩)
      have hyi : y ∈ interior (Xc ∪ Tin) := by
        by_contra hn
        exact hyfr ⟨subset_closure hyY, hn⟩
      have hycl := (hVcell u).subset_closure_interior hyu
      obtain ⟨z, hzY, hzV⟩ := mem_closure_iff.mp hycl _ isOpen_interior hyi
      refine ⟨z, hzY, fun hzT => ?_⟩
      obtain ⟨v, hv, hzv⟩ := hTinc z hzT
      have huv : u ≠ v := fun he => hu (he ▸ hv)
      exact notMem_empty z ((hcut.interior_vertexBallImage_inter hf₁ huv) ▸ ⟨hzV, hzv⟩)
  have hmainp : ∀ x ∈ Xc, x ∉ T → ∃ p ∈ interior Xc, p ∉ T := by
    intro x hx hxT
    have hxcl : x ∈ closure (interior Xc) :=
      (hX.closure_interior_of_finrank (by simp)).symm ▸ hx
    obtain ⟨p, hpT, hpX⟩ := mem_closure_iff.mp hxcl _ hTcl.isOpen_compl hxT
    exact ⟨p, hpX, hpT⟩
  obtain ⟨p, hpX, hpT⟩ : ∃ p ∈ interior Xc, p ∉ T := by
    obtain ⟨z, hzi, hzT⟩ := hz
    rcases interior_subset hzi with hzX | hzTin
    · exact hmainp z hzX hzT
    have hzD : z ∉ Dj := fun h => hzT (hΘT (hDjT h))
    have hzA : z ∉ Ain := fun h => disjoint_left.mp hYintP hzi
      (hPcl.frontier_subset (hAinP h))
    have hzR : z ∈ R' := by
      rcases hTinR' hzTin with h | h | h
      · exact h
      · exact False.elim (hzD h)
      · exact False.elim (hzA h)
    have hR'V' : Disjoint R' (section34CompactVertexBallImage src f₁ w) := by
      rcases hR'V with h | h
      · exact False.elim (hzT (hVT w hwinc (h hzR)))
      · exact h
    have hz'R := hg'R hzR
    have hz'X : g' z ∈ Xc := by
      rcases interior_subset (hR'Y hz'R) with h | h
      · exact h
      · exact False.elim (hg'T z hzR h)
    refine hmainp (g' z) hz'X fun hz'T => ?_
    obtain ⟨u, -, hzu⟩ := hTinc (g' z) hz'T
    by_cases huw : u = w
    · exact disjoint_left.mp hR'V' hz'R (huw ▸ hzu)
    · exact hOMV (g' z) (hR'O hz'R) u huw hzu
  have hTconn := isConnected_compl_of_isCombinatorialSolidTorus hTsolid
  obtain ⟨qq, hqq⟩ : (Wc ∪ T)ᶜ.Nonempty :=
    nonempty_compl.mpr (hW.isPolyhedron.isCompact.union hTcomp).ne_univ
  have hqqW : qq ∉ Wc := fun h => hqq (Or.inl h)
  have hqqT : qq ∉ T := fun h => hqq (Or.inr h)
  have hjoin : JoinedIn Tᶜ p qq :=
    ((hTcl.isOpen_compl.isConnected_iff_isPathConnected).mp hTconn).joinedIn p hpT qq hqqT
  obtain ⟨Nt, hNtc, -, hNtT, -, hG⟩ := exists_isPLBall_sdiff_interior_tube
    (∅ : Finset (E3 × E3)) hX hW hXW hTcl isOpen_univ (subset_univ _) hpX hqqW hjoin
  set G := Wc \ interior (Xc ∪ Nt) with hGdef
  have hNtc' : IsClosed Nt := hNtc.isClosed
  have hGcl : IsClosed G := hW.isPolyhedron.isClosed.sdiff isOpen_interior
  have hGsub : G ⊆ fbl s ∪ (Tin ∪ Tout) := by
    rintro x ⟨hxW, hxi⟩
    rw [hWeq] at hxW
    rcases hxW with ((hxP | hxX) | hxT) | hxT
    · exact Or.inl hxP
    · have hxf : x ∈ frontier Xc :=
        ⟨subset_closure hxX, fun h' => hxi (interior_mono subset_union_left h')⟩
      rw [hXf] at hxf
      rcases hxf with hxL | hxB
      · exact Or.inr (Or.inl (hLinT hxL))
      · exact Or.inl (hPcl.frontier_subset (hEu.subset (Or.inl (hEinB.symm.subset
          (Or.inl hxB)))))
    · exact Or.inr (Or.inl hxT)
    · exact Or.inr (Or.inr hxT)
  have hGN : G ∩ Ntᶜ = (Wc \ interior Xc) ∩ Ntᶜ := by
    ext x
    constructor
    · rintro ⟨⟨hxW, hxi⟩, hxN⟩
      exact ⟨⟨hxW, fun h' => hxi (interior_mono subset_union_left h')⟩, hxN⟩
    · rintro ⟨⟨hxW, hxi⟩, hxN⟩
      refine ⟨⟨hxW, fun h' => hxi ?_⟩, hxN⟩
      have hO' : IsOpen (interior (Xc ∪ Nt) ∩ Ntᶜ) := isOpen_interior.inter hNtc'.isOpen_compl
      exact interior_maximal (t := interior (Xc ∪ Nt) ∩ Ntᶜ)
        (fun y hy => (interior_subset hy.1).resolve_right hy.2) hO'
        ⟨h', hxN⟩
  have hfrG : frontier G ∩ Ntᶜ = (Lout ∪ Bout ∪ (Lin ∪ Bin)) ∩ Ntᶜ := by
    rw [frontier_inter_eq_of_inter_eq hNtc'.isOpen_compl hGN,
      frontier_sdiff_interior_of_subset_interior hW.isPolyhedron.isClosed
        hX.isPolyhedron.isClosed (hX.closure_interior_of_finrank (by simp)) hXW, hWf, hXf]
  have hGΘ : frontier G ∩ Θ = (Bin ∪ Bout) ∩ Θ := by
    ext x
    constructor
    · rintro ⟨hxf, hxΘ⟩
      have hxN : x ∉ Nt := fun h' => Set.disjoint_left.mp hNtT h' (hΘT hxΘ)
      rcases (hfrG.subset ⟨hxf, hxN⟩).1 with (hxL | hxB) | (hxL | hxB)
      · exact absurd hxΘ (hLΘ x (Or.inr hxL))
      · exact ⟨Or.inr hxB, hxΘ⟩
      · exact absurd hxΘ (hLΘ x (Or.inl hxL))
      · exact ⟨Or.inl hxB, hxΘ⟩
    · rintro ⟨hxB, hxΘ⟩
      have hxN : x ∉ Nt := fun h' => Set.disjoint_left.mp hNtT h' (hΘT hxΘ)
      refine ⟨(hfrG.symm.subset ⟨?_, hxN⟩).1, hxΘ⟩
      rcases hxB with hxB | hxB
      · exact Or.inr (Or.inr hxB)
      · exact Or.inl (Or.inr hxB)
  have hBΘ : (Bin ∪ Bout) ∩ Θ = (frontier (fbl s) ∩ Θ) \ q '' stdSimplexBoundary 2 := by
    ext x
    constructor
    · rintro ⟨hxB, hxΘ⟩
      refine ⟨⟨?_, hxΘ⟩, fun hxJ => ?_⟩
      · rcases hxB with hxB | hxB
        · exact hEu.subset (Or.inl (hEinB.symm.subset (Or.inl hxB)))
        · exact hEu.subset (Or.inr (hEoutB.symm.subset (Or.inl hxB)))
      · rcases hxB with hxB | hxB
        · exact Set.disjoint_left.mp hBinJ hxB hxJ
        · exact Set.disjoint_left.mp hBoutJ hxB hxJ
    · rintro ⟨⟨hxP, hxΘ⟩, hxJ⟩
      rw [hPfrE] at hxP
      rcases hxP with (hxB | hxA) | (hxB | hxA)
      · exact ⟨Or.inl hxB, hxΘ⟩
      · exact absurd (hAΘ x (Or.inl hxA) hxΘ) hxJ
      · exact ⟨Or.inr hxB, hxΘ⟩
      · exact absurd (hAΘ x (Or.inr hxA) hxΘ) hxJ
  set Oc := (Nt ∪ (Lin ∪ Lout) ∪ (Ain ∪ Aout))ᶜ with hOcdef
  have hOc : IsOpen Oc :=
    ((hNtc'.union (hLinc.union hLoutc)).union (hAinc.union hAoutc)).isOpen_compl
  have hOcN : Oc ⊆ Ntᶜ := fun x hx h' => hx (Or.inl (Or.inl h'))
  have hfrO : frontier G ∩ Oc = frontier (fbl s) ∩ Oc := by
    ext x
    constructor
    · rintro ⟨hxf, hxO⟩
      refine ⟨?_, hxO⟩
      rw [hPfrE]
      rcases (hfrG.subset ⟨hxf, hOcN hxO⟩).1 with (hxL | hxB) | (hxL | hxB)
      · exact absurd (Or.inl (Or.inr (Or.inr hxL))) hxO
      · exact Or.inr (Or.inl hxB)
      · exact absurd (Or.inl (Or.inr (Or.inl hxL))) hxO
      · exact Or.inl (Or.inl hxB)
    · rintro ⟨hxP, hxO⟩
      refine ⟨(hfrG.symm.subset ⟨?_, hOcN hxO⟩).1, hxO⟩
      rw [hPfrE] at hxP
      rcases hxP with (hxB | hxA) | (hxB | hxA)
      · exact Or.inr (Or.inr hxB)
      · exact absurd (Or.inr (Or.inl hxA)) hxO
      · exact Or.inl (Or.inr hxB)
      · exact absurd (Or.inr (Or.inr hxA)) hxO
  have hk2 : frontier G ∩ Θ ⊆ Oc := by
    intro x hx
    rw [hGΘ] at hx
    obtain ⟨hxB, hxΘ⟩ := hx
    rintro ((hxN | hxL | hxL) | hxA | hxA)
    · exact Set.disjoint_left.mp hNtT hxN (hΘT hxΘ)
    · exact hLΘ x (Or.inl hxL) hxΘ
    · exact hLΘ x (Or.inr hxL) hxΘ
    · have hxJ := hAΘ x (Or.inl hxA) hxΘ
      rcases hxB with hxB | hxB
      · exact Set.disjoint_left.mp hBinJ hxB hxJ
      · exact Set.disjoint_left.mp hBoutJ hxB hxJ
    · have hxJ := hAΘ x (Or.inr hxA) hxΘ
      rcases hxB with hxB | hxB
      · exact Set.disjoint_left.mp hBinJ hxB hxJ
      · exact Set.disjoint_left.mp hBoutJ hxB hxJ
  have hk4 : ∀ e : Section34CompactEdgeIndex K K',
      frontier G ∩ section34CompactSplitDiskImage srcBd f₁ e ⊆ Oc := by
    rintro e x ⟨hxf, hxE⟩ ((hxN | hxL | hxL) | hxA | hxA)
    · rcases hGsub (hGcl.frontier_subset hxf) with hxP | hxT | hxT
      · obtain ⟨u, v, -, -, he⟩ := hcut.splitDiskImage_eq_inter hf₁ e
        have hxu : x ∈ section34CompactVertexBallImage src f₁ u :=
          (he ▸ (hEcell e).boundary_subset hxE).1
        have hui : Section34Incident u.1 s.1 := by
          by_contra hn
          exact notMem_empty x ((hfV s u hn) ▸ ⟨hxP, hxu⟩)
        exact disjoint_left.mp hNtT hxN (hVT u hui hxu)
      · exact hOsplit x (hTinO hxT) e hxE
      · exact hOsplit x (hToutO hxT) e hxE
    · exact hOsplit x (hLinO hxL) e hxE
    · exact hOsplit x (hLoutO hxL) e hxE
    · exact hOsplit x (hAinO hxA) e hxE
    · exact hOsplit x (hAoutO hxA) e hxE
  have hk3 : frontier G ∩ Θ = frontier (fbl s) ∩ Θ ∩ (Bin ∪ Bout) := by
    rw [hGΘ]
    ext x
    constructor
    · rintro ⟨hxB, hxΘ⟩
      refine ⟨⟨?_, hxΘ⟩, hxB⟩
      rcases hxB with hxB | hxB
      · exact hEu.subset (Or.inl (hEinB.symm.subset (Or.inl hxB)))
      · exact hEu.subset (Or.inr (hEoutB.symm.subset (Or.inl hxB)))
    · rintro ⟨⟨-, hxΘ⟩, hxB⟩
      exact ⟨hxB, hxΘ⟩
  have h7 : CarriesIntegralFirstHomologyOnto (frontier G ∩ Θ) T := by
    change CarriesFirstHomologyOnto (frontier G ∩ Θ) T
    rw [hGΘ, hBΘ]
    exact hcarry
  have hrimG : h '' section34CompactSimplexRim s.1 ⊆ interior G := by
    intro x hx
    have hxP := hfrim s hx
    have hxT := interior_subset (hrimT s hx)
    have hxN : x ∉ Nt := fun h => disjoint_left.mp hNtT h hxT
    have hOpen : IsOpen (interior (fbl s) ∩ Ntᶜ) := isOpen_interior.inter hNtc'.isOpen_compl
    refine interior_maximal (t := interior (fbl s) ∩ Ntᶜ) (s := G) (fun y hy => ?_)
      hOpen ⟨hxP, hxN⟩
    refine ⟨hPW (interior_subset hy.1), fun h => ?_⟩
    rcases interior_subset h with h | h
    · exact disjoint_left.mp hPX hy.1 h
    · exact hy.2 h
  have hGO₀ : G ⊆ O₀ := by
    intro x hx
    rcases hGsub hx with hx | hx | hx
    · exact hfO₀ hx
    · exact hOO₀ (hTinO hx)
    · exact hOO₀ (hToutO hx)
  have hZV : ∀ u : Section34CompactVertexIndex K K', ¬ Section34Incident u.1 s.1 →
      Disjoint (Tin ∪ Tout) (section34CompactVertexBallImage src f₁ u) := by
    intro u hu
    refine disjoint_left.mpr fun x hx hxu => ?_
    rcases hx with hx | hx
    · exact hOMV x (hTinO hx) u (hwne u hu) hxu
    · exact hOMV x (hToutO hx) u (hwne u hu) hxu
  have hZs : ∀ s', s' ≠ s → (Tin ∪ Tout) ∩ fbl s' ⊆
      interior (⋃ u, section34CompactVertexBallImage src f₁ u) := by
    rintro s' hs' x ⟨hx | hx, hxs'⟩
    · exact False.elim (hOMf x (hTinO hx) s' hs' hxs')
    · exact False.elim (hOMf x (hToutO hx) s' hs' hxs')
  have hZH : ∀ t : Section34CompactSimplexIndex K 4, Section34Incident s.1 t.1 →
      Tin ∪ Tout ⊆ interior (H t.1) := by
    intro t ht x hx
    rcases hx with hx | hx
    · exact hOMH x (hTinO hx) t ht
    · exact hOMH x (hToutO hx) t ht
  have hr : ∀ t : Section34CompactSimplexIndex K 4, Section34Incident s.1 t.1 →
      ∃ (r : E3 → E3) (Y B : Set E3), IsCompact Y ∧ Bornology.IsBounded B ∧
        frontier Y ⊆
          section34CompactTetraObstacle (section34CompactVertexBallImage src f₁) fbl t ∧
        ContinuousOn r ((section34CompactTetraObstacle
          (section34CompactVertexBallImage src f₁) fbl t)ᶜ \ Y) ∧
        MapsTo r ((section34CompactTetraObstacle (section34CompactVertexBallImage src f₁)
          fbl t)ᶜ \ Y)
          (section34CompactTetraObstacle (section34CompactVertexBallImage src f₁) fbl t ∪
            (Tin ∪ Tout))ᶜ ∧
        (∀ x ∉ B, r x = x) ∧
        ∀ u : Section34CompactVertexIndex K K', ¬ Section34Incident u.1 t.1 →
          ∀ y ∈ h '' (u.1 : Set E3), r y = y := by
    intro t ht
    set Obs := section34CompactTetraObstacle (section34CompactVertexBallImage src f₁) fbl t
    obtain ⟨ri, hric, hrim, hriid, -⟩ := exists_compactPush hR'o hclR' (hBhG t ht Ain hAinP)
      hg'c hg'Lr hg'R hg'T hTinR' (hRobsG t ht R' hR'O hR'P hR'V)
    obtain ⟨ro, hroc, hrom, hroid, hroR⟩ := exists_compactPush hRo hclR (hBhG t ht Aout hAoutP)
      hgc hgLr hgR hgT hToutR (hRobsG t ht R hRO hRP hRV)
    have hriO : MapsTo ri Obsᶜ Obsᶜ :=
      fun x hx ho => hrim hx (Or.inl ho)
    have hid : ∀ x ∉ O, (ro ∘ ri) x = x := by
      intro x hx
      change ro (ri x) = x
      rw [hriid x (fun h => hx (hR'O h)), hroid x (fun h => hx (hRO h))]
    refine ⟨ro ∘ ri, ∅, O, isCompact_empty, hObdd t ht, by simp,
      (hroc.comp hric hriO).mono sdiff_subset, ?_, hid,
      fun u hu y hy => hid y (hMkO t ht u hu y hy)⟩
    intro x hx
    have h1 := hrim hx.1
    have h2 := hrom (hriO hx.1)
    have hn : ro (ri x) ∉ Tin := by
      by_cases hxR : ri x ∈ R
      · exact fun h => disjoint_left.mp hRY (hroR hxR) (Or.inr h)
      · rw [hroid (ri x) hxR]
        exact fun h => h1 (Or.inr h)
    rintro (ho | hTi | hTo)
    · exact h2 (Or.inl ho)
    · exact hn hTi
    · exact h2 (Or.inr hTo)
  exact exists_compactCompression_of_ball hinv s hfO₀ hSgO₀ hG hGO₀ hrimG hGsub
    hZV hZs hZH hr hOc (by rw [hPfr]; exact hfrO) hk2 hk4
    (by rw [hPfr]; exact hk3) (hBinc.union hBoutc) hy₀
    (fun hx => hx.elim (fun h => disjoint_left.mp hBinJ h hcy₀)
      (fun h => disjoint_left.mp hBoutJ h hcy₀)) h7

theorem exists_compactCompression_of_disjoint
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hcar : Section34CompactCarrierControl K h ε H)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    {fbl fblBd : Section34CompactSimplexIndex K 3 → Set E3}
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd) (s : Section34CompactSimplexIndex K 3)
    {w : Section34CompactVertexIndex K K'} {Dj Jd : Set E3}
    (hDcell : IsPLCellOn 2 Dj Jd) (hDw : Dj ⊆ section34CompactVertexBallImage srcBd f₁ w)
    (hDJ : Dj ∩ fblBd s = Jd)
    (hDE : ∀ e, Disjoint Dj (section34CompactSplitDiskImage src f₁ e))
    (hDo : ∀ s', s' ≠ s → Disjoint (Dj \ Jd) (fbl s'))
    (hout : Disjoint (Dj \ Jd) (fbl s)) :
    ∃ fbl' fblBd' : Section34CompactSimplexIndex K 3 → Set E3,
      Section34CompactFaceBallInvariants K K' h H (section34CompactVertexBallImage src f₁)
        (section34CompactSplitDiskImage srcBd f₁) fbl' fblBd' ∧
      (∀ s', s' ≠ s → fbl' s' = fbl s' ∧ fblBd' s' = fblBd s') ∧
      section34CompactTraceCount (section34CompactVertexBallImage src f₁) fblBd' s + 1 ≤
        section34CompactTraceCount (section34CompactVertexBallImage src f₁) fblBd s ∧
      section34CompactCrossingCount (section34CompactSplitDiskImage srcBd f₁) fblBd' s ≤
        section34CompactCrossingCount (section34CompactSplitDiskImage srcBd f₁) fblBd s := by
  classical
  obtain ⟨hfcell, hfrim, hfV, hf4, hf5, -, hf7, -, -, hsTs, -⟩ := id hinv
  obtain ⟨-, hf₁, -, -, hmark, -, -, hrimT, hnest, hVcar, -⟩ := id hgraph
  have hVcell := hcut.isPLCellOn_vertexBallImage hf₁
  have hEcell := hcut.isPLCellOn_splitDiskImage hf₁
  let _ : Finite (Section34CompactVertexIndex K K') :=
    finite_section34CompactGraphIndex hcut.2.2.1 _ 1
  let _ : Finite (Section34CompactEdgeIndex K K') :=
    finite_section34CompactGraphIndex hcut.2.2.1 _ 2
  let _ : Finite (Section34CompactSimplexIndex K 3) :=
    finite_section34CompactSimplexIndex hcut.2.1 3
  let _ : Finite (Section34CompactSimplexIndex K 4) :=
    finite_section34CompactSimplexIndex hcut.2.1 4
  set T := section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s
  set Sg := frontier (⋃ u, section34CompactVertexBallImage src f₁ u)
  set Θ := frontier T
  obtain ⟨S₁, S₂, -, -, hTsolid, -⟩ := hnest s
  have hTcomp := hTsolid.isPolyhedron.isCompact
  have hTcl := hTcomp.isClosed
  have hΘtor := hTsolid.isPLTorus_frontier
  have hΘT : Θ ⊆ T := hTcl.frontier_subset
  have hPb := (hfcell s).isPLBall_three
  have hPfr := (hfcell s).boundary_eq_frontier
  have hPcl := hPb.isPolyhedron.isClosed
  have hfbs := (hfcell s).boundary_subset
  have hVwb := (hVcell w).isPLBall_three
  have hVwfr := (hVcell w).boundary_eq_frontier
  have hDV : Dj ⊆ frontier (section34CompactVertexBallImage src f₁ w) := hDw.trans hVwfr.subset
  have hDwV := hDw.trans (hVcell w).boundary_subset
  obtain ⟨q, hq, hqJ⟩ := hDcell.exists_isPLHomeomorphOn_stdSimplex
  have hJdD := hDcell.boundary_subset
  have hJdb : Jd ⊆ fblBd s := hDJ.symm.subset.trans inter_subset_right
  obtain ⟨yJ, hyJ⟩ : Jd.Nonempty := by
    rw [hqJ]
    exact (nonempty_stdSimplexBoundary_of_pos (by decide : 0 < 2)).image q
  have hwinc : Section34Incident w.1 s.1 := by
    by_contra hn
    exact notMem_empty yJ ((hfV s w hn) ▸ ⟨hfbs (hJdb hyJ), hDwV (hJdD hyJ)⟩)
  have hwne : ∀ u : Section34CompactVertexIndex K K', ¬ Section34Incident u.1 s.1 → u ≠ w :=
    fun u hu he => hu (he ▸ hwinc)
  have hVT : ∀ u : Section34CompactVertexIndex K K', Section34Incident u.1 s.1 →
      section34CompactVertexBallImage src f₁ u ⊆ T := fun u hu x hx =>
    mem_iUnion₂.mpr ⟨⟨(s, u), hu⟩, rfl, hx⟩
  have hTinc : ∀ x ∈ T, ∃ u : Section34CompactVertexIndex K K', Section34Incident u.1 s.1 ∧
      x ∈ section34CompactVertexBallImage src f₁ u := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hx
    exact ⟨a.1.2, ha ▸ a.2, hxa⟩
  obtain ⟨Ov, hOv, hDOv, hSgOv, hOvV, hOvE⟩ := hcut.exists_isOpen_compression_disk hf₁ hDw hDE
  have hDjV : ∀ u, u ≠ w → Disjoint Dj (section34CompactVertexBallImage src f₁ u) :=
    fun u hu => (hOvV u hu).mono_left hDOv
  have hDjSg : Dj ⊆ Sg := by
    intro x hx
    have hm : x ∈ frontier (section34CompactVertexBallImage src f₁ w) ∩ Ov := ⟨hDV hx, hDOv hx⟩
    rw [← hSgOv] at hm
    exact hm.1
  set O₀ := (⋃ u ∈ {u : Section34CompactVertexIndex K K' | ¬ Section34Incident u.1 s.1},
    section34CompactVertexBallImage src f₁ u)ᶜ
  have hO₀ : IsOpen O₀ := ((Set.toFinite _).isClosed_biUnion fun u _ =>
    (hVcell u).isCompact.isClosed).isOpen_compl
  have hO₀V : ∀ u, ¬ Section34Incident u.1 s.1 →
      Disjoint O₀ (section34CompactVertexBallImage src f₁ u) :=
    fun u hu => disjoint_left.mpr fun x hx hxv => hx (mem_iUnion₂.mpr ⟨u, hu, hxv⟩)
  have hfO₀ : fbl s ⊆ O₀ := by
    intro x hx hxO
    obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp hxO
    exact notMem_empty x ((hfV s u hu) ▸ ⟨hx, hxu⟩)
  have hDO₀ : Dj ⊆ O₀ := by
    intro x hx hxO
    obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp hxO
    exact disjoint_left.mp (hDjV u (hwne u hu)) hx hxu
  have hSgO₀ := frontier_iUnion_inter_eq_faceTorus_inter s hO₀ hO₀V
  have hSgT : ∀ x ∈ O₀, (x ∈ Sg ↔ x ∈ Θ) := by
    intro x hx
    simpa only [mem_inter_iff, hx, and_true] using
      Iff.of_eq (congrArg (fun A => x ∈ A) hSgO₀)
  have hDjT : Dj ⊆ Θ := fun x hx => (hSgT x (hDO₀ hx)).mp (hDjSg hx)
  have hcrossPΘ : ∀ x ∈ frontier (fbl s) ∩ Θ,
      HasPLCrossingAt (frontier (fbl s)) Θ x := by
    rintro x ⟨hxP, hxΘ⟩
    have hxb := hPfr.symm.subset hxP
    have hxO := hfO₀ (hfbs hxb)
    have hcr := hf5 s x ⟨hxb, (hSgT x hxO).mpr hxΘ⟩
    rw [hPfr] at hcr
    refine hcr.congr (Filter.Eventually.of_forall fun _ => Iff.rfl) ?_
    filter_upwards [hO₀.mem_nhds hxO] with z hz
    exact hSgT z hz
  set Oo := Ov ∩ O₀
  have hOo : IsOpen Oo := hOv.inter hO₀
  have hDO : Dj ⊆ Oo := fun x hx => ⟨hDOv hx, hDO₀ hx⟩
  have hΘO : Oo ∩ Θ = Oo ∩ frontier (section34CompactVertexBallImage src f₁ w) := by
    ext x
    by_cases hx : x ∈ Oo
    · have hv : x ∈ Sg ↔ x ∈ frontier (section34CompactVertexBallImage src f₁ w) := by
        simpa only [mem_inter_iff, hx.1, and_true] using
          Iff.of_eq (congrArg (fun A => x ∈ A) hSgOv)
      simp only [mem_inter_iff, hx, true_and]
      exact (hSgT x hx.2).symm.trans hv
    · simp only [mem_inter_iff, hx, false_and]
  have hDP : Dj ∩ fbl s = q '' stdSimplexBoundary 2 := by
    rw [← hqJ]
    apply Subset.antisymm
    · rintro x ⟨hxD, hxP⟩
      by_contra hxJ
      exact disjoint_left.mp hout ⟨hxD, hxJ⟩ hxP
    · exact fun x hx => ⟨hJdD hx, hfbs (hJdb hx)⟩
  have hJD : q '' stdSimplexBoundary 2 ⊆ Dj := hqJ.symm.subset.trans hJdD
  have hJTr : q '' stdSimplexBoundary 2 ⊆ frontier (fbl s) ∩ Θ :=
    fun x hx => ⟨hPfr.subset (hJdb (hqJ.symm.subset hx)), hDjT (hJD hx)⟩
  have hcrossVP : ∀ x ∈ q '' stdSimplexBoundary 2,
      HasPLCrossingAt (frontier (section34CompactVertexBallImage src f₁ w))
        (frontier (fbl s)) x := by
    intro x hx
    refine (hcrossPΘ x (hJTr hx)).symm.congr ?_ (Filter.Eventually.of_forall fun _ => Iff.rfl)
    filter_upwards [hOo.mem_nhds (hDO (hJD hx))] with z hz
    simpa only [mem_inter_iff, hz, true_and] using
      Iff.of_eq (congrArg (fun A => z ∈ A) hΘO)
  have hwt : ∀ t : Section34CompactSimplexIndex K 4, Section34Incident s.1 t.1 →
      Section34Incident w.1 t.1 :=
    fun t ht => hwinc.trans (convexHull_min ht (convex_convexHull ℝ _))
  have hVwt : ∀ t : Section34CompactSimplexIndex K 4, Section34Incident s.1 t.1 →
      section34CompactVertexBallImage src f₁ w ⊆ interior (H t.1) :=
    fun t ht x hx => hVcar w t.1 t.2.1 (hwt t ht) (Or.inr hx)
  have hDs' : ∀ s', s' ≠ s → Disjoint Dj (fbl s') := by
    intro s' hs'
    refine disjoint_left.mpr fun x hx hx' => ?_
    by_cases hxJ : x ∈ Jd
    · exact (hDjSg hx).2 (hf4 s s' (Ne.symm hs') ⟨hfbs (hJdb hxJ), hx'⟩)
    · exact disjoint_left.mp (hDo s' hs') ⟨hx, hxJ⟩ hx'
  set Qf := ⋃ s' ∈ {s' : Section34CompactSimplexIndex K 3 | s' ≠ s}, fbl s'
  have hQfc : IsClosed Qf := (Set.toFinite _).isClosed_biUnion fun s' _ =>
    (hfcell s').isCompact.isClosed
  set O := ((⋂ t ∈ {t : Section34CompactSimplexIndex K 4 | Section34Incident s.1 t.1},
    interior (H t.1)) ∩ Oo) ∩ Qfᶜ
  have hOo' : IsOpen O :=
    (((Set.toFinite _).isOpen_biInter fun _ _ => isOpen_interior).inter hOo).inter hQfc.isOpen_compl
  have hDO' : Dj ⊆ O := by
    intro x hx
    refine ⟨⟨mem_iInter₂.mpr fun t ht => hVwt t ht (hDwV hx), hDO hx⟩, ?_⟩
    intro hxQ
    obtain ⟨s', hs', hxs'⟩ := mem_iUnion₂.mp hxQ
    exact disjoint_left.mp (hDs' s' hs') hx hxs'
  have hOMH : ∀ x ∈ O, ∀ t : Section34CompactSimplexIndex K 4, Section34Incident s.1 t.1 →
      x ∈ interior (H t.1) := fun x hx t ht => mem_iInter₂.mp hx.1.1 t ht
  have hOMV : ∀ x ∈ O, ∀ u, u ≠ w → x ∉ section34CompactVertexBallImage src f₁ u :=
    fun x hx u hu => disjoint_left.mp (hOvV u hu) hx.1.2.1
  have hOMf : ∀ x ∈ O, ∀ s', s' ≠ s → x ∉ fbl s' :=
    fun x hx s' hs' hxs' => hx.2 (mem_iUnion₂.mpr ⟨s', hs', hxs'⟩)
  have hOsplit : ∀ x ∈ O, ∀ e, x ∉ section34CompactSplitDiskImage srcBd f₁ e :=
    fun x hx e he => disjoint_left.mp (hOvE e) hx.1.2.1 ((hEcell e).boundary_subset he)
  have hOΘ : ∀ x ∈ O,
      (x ∈ Θ ↔ x ∈ frontier (section34CompactVertexBallImage src f₁ w)) := by
    intro x hx
    simpa only [mem_inter_iff, hx.1.2, true_and] using
      Iff.of_eq (congrArg (fun A => x ∈ A) hΘO)
  have hEcc : IsClosed (⋃ e, section34CompactSplitDiskImage src f₁ e) :=
    isClosed_iUnion_of_finite fun e => (hEcell e).isCompact.isClosed
  have hDEc : Disjoint (⋃ e, section34CompactSplitDiskImage src f₁ e) Dj := by
    refine disjoint_right.mpr fun x hx hxE => ?_
    obtain ⟨e, he⟩ := mem_iUnion.mp hxE
    exact disjoint_left.mp (hDE e) hx he
  obtain ⟨Wc, Xc, Ein, Eout, Bin, Bout, Ain, Aout, Lin, Lout, Tin, Tout, hShell⟩ :=
    exists_compressionShell hPb hVwb hq hDV hDP hcrossVP hEcc hDEc hOo' hDO'
  obtain ⟨hW, hX, hXW, hPX, hWeq,
    hWf, hXf, hEu, hEi, hEinB, hEoutB, hBAin, hBAout, hBinJ, hBoutJ, hEinc, hEoutc, hAinc,
    hAoutc, hLinc, hLoutc, hBinc, hBoutc, hsubO, hAVF, hLVF, hLinP, hLoutP, hYs, hYsf, R, Lr, g,
    hRo, hRO,
    hLrO, hToutR, hclR, hgc, hgLr, hgR, hgT, hRP, hRVF, hRV, hRY, hclRY, R', Lr', g', hR'o,
    hR'O, hLr'O, hTinR', hclR', hg'c, hg'Lr, hg'R, hg'T, hR'P, hR'VF, hR'V, hR'Y, hToutY,
    hToutb, hToutf,
    hToutP, hLinT⟩ := id hShell
  have hAinO : Ain ⊆ O := fun x hx => hsubO (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx)))))
  have hAoutO : Aout ⊆ O := fun x hx => hsubO (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))
  have hLinO : Lin ⊆ O := fun x hx => hsubO (Or.inl (Or.inl (Or.inl (Or.inr hx))))
  have hLoutO : Lout ⊆ O := fun x hx => hsubO (Or.inl (Or.inl (Or.inr hx)))
  have hTinO : Tin ⊆ O := fun x hx => hsubO (Or.inl (Or.inr hx))
  have hToutO : Tout ⊆ O := fun x hx => hsubO (Or.inr hx)
  have hLΘ : ∀ x ∈ Lin ∪ Lout, x ∉ Θ := by
    intro x hx hxΘ
    have hxO : x ∈ O := hx.elim (fun h => hLinO h) (fun h => hLoutO h)
    exact Set.disjoint_left.mp hLVF hx (Or.inl ((hOΘ x hxO).mp hxΘ))
  have hAΘ : ∀ x ∈ Ain ∪ Aout, x ∈ Θ → x ∈ q '' stdSimplexBoundary 2 := by
    intro x hx hxΘ
    have hxO : x ∈ O := hx.elim (fun h => hAinO h) (fun h => hAoutO h)
    exact hAVF ⟨hx, Or.inl ((hOΘ x hxO).mp hxΘ)⟩
  have hPfrE : frontier (fbl s) = Bin ∪ Ain ∪ (Bout ∪ Aout) := by
    rw [← hEu, hEinB, hEoutB]
  have hcy₀ : yJ ∈ q '' stdSimplexBoundary 2 := hqJ.subset hyJ
  have hcTreg : ∀ x ∈ Θ, x ∈ closure (interior T) := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := hTinc x (hΘT hx)
    have hcl := (hVcell u).isPLBall_three.closure_interior_of_finrank (by simp)
    exact closure_mono (interior_mono (hVT u hu)) (hcl.symm ▸ hxu)
  obtain ⟨ι, hιfin, Cs, hC, hCd, hCeq⟩ := exists_iUnion_isPLSphere_one_of_forall_lineChart
    (hPb.isPolyhedron.frontier.inter hΘtor.1) hcrossPΘ fun x hx =>
      (hcrossPΘ x hx).exists_lineChart hx.1
        (hPb.isPLSphere_frontier.exists_isOpen_inter_homeomorph_of_two hx.1) hTcl (hcTreg x hx.2)
  have hZS : CarriesFirstHomologyOnto (id '' (frontier (fbl s) ∩ Θ)) T := by
    rw [image_id, ← hPfr]
    exact hf7 s
  have hJsph : IsPLSphere 1 (q '' stdSimplexBoundary 2) :=
    hq.isPLSphere_image_stdSimplexBoundary (n := 1)
  have hDΘ : Dj ⊆ Θ := hDjT
  have hDcl : IsClosed (Dj) := (IsPLBall.isPolyhedron ⟨q, hq⟩).isClosed
  have hDJne : (Dj \ q '' stdSimplexBoundary 2).Nonempty :=
    closure_nonempty_iff.mp ⟨yJ, mem_closure_sdiff_image_stdSimplexBoundary hq hcy₀⟩
  have hDo' : ∀ z ∈ Dj \ q '' stdSimplexBoundary 2, ∃ O' : Set E3, IsOpen O' ∧ z ∈ O' ∧
      O' ∩ Θ ⊆ Dj := by
    intro z hz
    have hS := hVwb.isPLSphere_frontier
    have hint := hS.inter_closure_sdiff_eq_image_stdSimplexBoundary hq hDV
    refine ⟨Oo ∩ (closure (frontier (section34CompactVertexBallImage src f₁ w) \ Dj))ᶜ,
      hOo.inter isClosed_closure.isOpen_compl, ⟨hDO hz.1, fun hzc => hz.2 ?_⟩, ?_⟩
    · rw [← hint]
      exact ⟨hz.1, hzc⟩
    · rintro y ⟨⟨hyO, hycl⟩, hyΘ⟩
      have h2 : y ∈ Oo ∩ Θ := ⟨hyO, hyΘ⟩
      rw [hΘO] at h2
      by_contra hyD
      exact hycl (subset_closure ⟨h2.2, hyD⟩)
  have hΘD : (Θ \ Dj).Nonempty := by
    obtain ⟨p, hp⟩ := hJsph.nonempty
    obtain ⟨U₁, φ, r, hU₁, hpU₁, hr, hφ, hφp, hloc⟩ :=
      exists_quadrantChart hPb hVwb hq hDV hDP hp (hcrossVP p hp)
    have hpOo : p ∈ Oo := hDO (hJD hp)
    have hopen : IsOpen (φ '' (U₁ ∩ Oo)) :=
      hφ.isOpen_image_of_isOpen Metric.isOpen_ball (hU₁.inter hOo) inter_subset_left
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 ⟨p, ⟨hpU₁, hpOo⟩, hφp⟩
    have hmem : ((0 : ℝ), ε / 2, (0 : ℝ)) ∈ Metric.ball (0 : ℝ × ℝ × ℝ) ε := by
      rw [mem_ball_zero_iff, Prod.norm_def, Prod.norm_def]
      simp only [norm_zero, Real.norm_eq_abs]
      have h1 : |ε / 2| < ε := by rw [abs_of_pos (by linarith)]; linarith
      exact max_lt hε (max_lt h1 hε)
    obtain ⟨z, ⟨hzU, hzO⟩, hzφ⟩ := hball hmem
    obtain ⟨h1, -, -, -, h5⟩ := hloc z hzU
    refine ⟨z, ?_, fun hzD => ?_⟩
    · have hzV : z ∈ frontier (section34CompactVertexBallImage src f₁ w) :=
        h1.mpr (by rw [hzφ])
      have h3 : z ∈ Oo ∩ frontier (section34CompactVertexBallImage src f₁ w) := ⟨hzO, hzV⟩
      rw [← hΘO] at h3
      exact h3.2
    · have h6 := (h5.mp hzD).2
      rw [hzφ] at h6
      change ε / 2 ≤ 0 at h6
      linarith
  have hJo : ∃ O' : Set E3, IsOpen O' ∧ q '' stdSimplexBoundary 2 ⊆ O' ∧
      frontier (fbl s) ∩ Θ ∩ O' ⊆ q '' stdSimplexBoundary 2 := by
    refine ⟨(Bin ∪ Bout)ᶜ, (hBinc.union hBoutc).isOpen_compl, fun x hx hxB => ?_, ?_⟩
    · rcases hxB with h | h
      · exact Set.disjoint_left.mp hBinJ h hx
      · exact Set.disjoint_left.mp hBoutJ h hx
    · rintro x ⟨⟨hxP, hxΘ⟩, hxO⟩
      rw [hPfrE] at hxP
      rcases hxP with (hxB | hxA) | (hxB | hxA)
      · exact absurd (Or.inl hxB) hxO
      · exact hAΘ x (Or.inl hxA) hxΘ
      · exact absurd (Or.inr hxB) hxO
      · exact hAΘ x (Or.inr hxA) hxΘ
  have hcarry : CarriesFirstHomologyOnto
      ((frontier (fbl s) ∩ Θ) \ q '' stdSimplexBoundary 2) T := by
    have hc := hΘtor.carriesFirstHomologyOnto_image_sdiff_of_disk
      (Tr := frontier (fbl s) ∩ Θ) (φ := id) hC hCd hCeq.symm inter_subset_right
      hJsph.isConnected hJsph.isPolyhedron.isClosed hJTr hJo hDΘ hJD hDcl hDJne hDo' hΘD
      continuousOn_id (fun _ _ _ _ he => he) (by simpa only [image_id] using hΘT) hZS
    simpa only [image_id] using hc
  have hy₀ : yJ ∈ fblBd s ∩ Sg := ⟨hJdb hyJ, hDjSg (hJdD hyJ)⟩
  by_cases hclean : Disjoint (interior (Xc ∪ Tin)) Θ ∧
    ∀ u : Section34CompactVertexIndex K K', ¬ Section34Incident u.1 s.1 →
      Disjoint (Xc ∪ Tin) (section34CompactVertexBallImage src f₁ u)
  · exact compact_compression_of_shell_fill hcut hcar hgraph hinv s hDw hDJ hqJ hDP hwinc hDjT hyJ
      hDO' hfO₀ hSgO₀ (fun x hx => hx.1.2.2) hOMH hOMV hOMf hOsplit hLΘ hAΘ hcarry
      hcrossPΘ hcTreg rfl hShell hclean
  · exact compact_compression_of_shell_tube hcut hcar hgraph hinv s hDw hDJ hqJ hDP hwinc hDjT hyJ
      hDO' hfO₀ hSgO₀ (fun x hx => hx.1.2.2) hOMH hOMV hOMf hOsplit hLΘ hAΘ hcarry hShell hclean

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactCompressionOutside.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompressionInside.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

section Compression

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U W : Set M₁} {h : M₁ → M₂} {η ψ : M₁ → ℝ} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {H : Finset Ea → Set M₂}
  {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea} {f₁ : M₁ → M₂}

theorem exists_section34Compression_of_subset (hh : Topology.IsEmbedding (U.domRestrict h))
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hctrl : Section34CarrierControl U 𝒦 h η H)
    (hgraph : Section34GraphFrame U W h ψ H 𝒦 𝒦' src cr f₁)
    {fbl fblBd : Section34SimplexIndex 𝒦 3 → Set M₂}
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (s : Section34SimplexIndex 𝒦 3) {w : Section34VertexIndex 𝒦 𝒦'} {Dj Jd : Set M₂}
    (hDcell : IsPLCellOn 2 Dj Jd) (hDw : Dj ⊆ section34VertexBallImage srcBd f₁ w)
    (hDJ : Dj ∩ fblBd s = Jd)
    (hDE : ∀ e : Section34EdgeIndex 𝒦 𝒦', Disjoint Dj (section34SplitDiskImage src f₁ e))
    (hDs : Dj ⊆ fbl s) :
    ∃ fbl' fblBd' : Section34SimplexIndex 𝒦 3 → Set M₂,
      Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
        (section34SplitDiskImage srcBd f₁) fbl' fblBd' ∧
      (∀ s', s' ≠ s → fbl' s' = fbl s' ∧ fblBd' s' = fblBd s') ∧
      section34TraceCount (section34VertexBallImage src f₁) fblBd' s + 1 ≤
        section34TraceCount (section34VertexBallImage src f₁) fblBd s ∧
      section34CrossingCount (section34SplitDiskImage srcBd f₁) fblBd' s ≤
        section34CrossingCount (section34SplitDiskImage srcBd f₁) fblBd s := by
  classical
  obtain ⟨hfcell, hfrim, hfV, -, hf5, -, hf7, -, -, hext⟩ := id hinv
  obtain ⟨-, hsubdiv, -, hcell, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hends, -, -⟩ := id hcut
  obtain ⟨-, -, hf₁, -, -, -, -, -, hrimT, -, -, -, -, -⟩ := id hgraph
  obtain ⟨c, hc, hfsc, hTc, hTcomp, O₀, hO₀, hfO₀, hSgO₀⟩ :=
    exists_chart_section34FaceBall hh hcut hctrl hgraph hext s (hfV s)
  set T := section34FaceTorus (section34VertexBallImage src f₁) s
  set Sg := frontier (⋃ w', section34VertexBallImage src f₁ w')
  have hNV : ∀ v : Section34VertexIndex 𝒦 𝒦',
      src (.vertexBall v) ⊆ section34CutNeighborhood src :=
    fun v => subset_iUnion (fun v => src (Section34Label.vertexBall v)) v
  have hVT : ∀ w' : Section34VertexIndex 𝒦 𝒦', Section34Incident w'.1 s.1 →
      section34VertexBallImage src f₁ w' ⊆ T := fun w' hw z hz =>
    mem_iUnion₂.mpr ⟨⟨(s, w'), hw⟩, rfl, hz⟩
  have hTinc : ∀ z ∈ T, ∃ w' : Section34VertexIndex 𝒦 𝒦', Section34Incident w'.1 s.1 ∧
      z ∈ section34VertexBallImage src f₁ w' := by
    intro z hz
    obtain ⟨a, ha, hza⟩ := mem_iUnion₂.mp hz
    refine ⟨a.1.2, ?_, hza⟩
    rw [← ha]
    exact a.2
  have hVc : ∀ w' : Section34VertexIndex 𝒦 𝒦', Section34Incident w'.1 s.1 →
      section34VertexBallImage src f₁ w' ⊆ c.source := fun w' hw => (hVT w' hw).trans hTc
  have hfbs : fblBd s ⊆ fbl s := (hfcell s).boundary_subset
  have hVcell : ∀ w' : Section34VertexIndex 𝒦 𝒦',
      IsPLCellOn 3 (section34VertexBallImage src f₁ w') (section34VertexBallImage srcBd f₁ w') :=
    fun w' => (hcell (.vertexBall w')).image
      (hf₁.mono_of_isPLCellOn (hcell (.vertexBall w')) (hNV w'))
  have hDN : ∀ e : Section34EdgeIndex 𝒦 𝒦',
      src (.splitDisk e) ⊆ section34CutNeighborhood src := by
    intro e
    obtain ⟨w', _, -, -, he⟩ := hends e
    rw [he]
    exact inter_subset_left.trans (hNV w')
  have hwinc : Section34Incident w.1 s.1 := by
    by_contra hn
    obtain ⟨z, hz⟩ := hDcell.nonempty
    have hmem : z ∈ fbl s ∩ section34VertexBallImage src f₁ w :=
      ⟨hDs hz, image_mono (hcell (.vertexBall w)).boundary_subset (hDw hz)⟩
    rw [hfV s w hn] at hmem
    exact hmem
  have hDjV : ∀ w' : Section34VertexIndex 𝒦 𝒦', w' ≠ w →
      Disjoint Dj (section34VertexBallImage src f₁ w') := by
    intro w' hw'
    refine Set.disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨a, ha, haz⟩ := image_mono (hcell (.vertexBall w)).boundary_subset (hDw hz)
    obtain ⟨b, hb, hbz⟩ := hz'
    have hEq : b = a := hf₁.injOn (hNV w' hb) (hNV w ha) (hbz.trans haz.symm)
    rw [hEq] at hb
    obtain ⟨e, he⟩ := exists_splitDisk_src_eq_inter_vertexBall hcut hw'.symm ⟨a, ha, hb⟩
    refine Set.disjoint_left.mp (hDE e) hz ⟨a, ?_, haz⟩
    rw [he]
    exact ⟨ha, hb⟩
  have hIfin := finite_setOf_section34Incident_graphIndex hsubdiv (graphSkeletonSpace 𝒦) 1 s.2.1
  have hEfin := finite_setOf_section34Incident_graphIndex hsubdiv (graphSkeletonSpace 𝒦) 2 s.2.1
  have hcT : IsCompact (c '' T) := hTcomp.image_of_continuousOn (c.continuousOn.mono hTc)
  have hTcl : IsClosed (c '' T) := hcT.isClosed
  set Θ := frontier (c '' T)
  have hΘeq : c '' frontier T = Θ := c.image_frontier_of_isCompact hTcomp hTc
  have hfrTc : frontier T ⊆ c.source := hTcomp.isClosed.frontier_subset.trans hTc
  have hΘt : Θ ⊆ c.target := by
    rw [← hΘeq]
    rintro _ ⟨y, hy, rfl⟩
    exact c.map_source (hfrTc hy)
  have hΘtor : IsPLTorus Θ := by
    rw [← hΘeq]
    exact isPLTorus_image_frontier_section34FaceTorus hcut (hgraph.2.2.1) s hc hTc
  have hTsolid := isCombinatorialSolidTorus_image_section34FaceTorus hcut (hgraph.2.2.1) s hc hTc
  have hmemT : ∀ y ∈ c.source, (y ∈ frontier T ↔ c y ∈ Θ) := by
    intro y hy
    rw [← hΘeq]
    constructor
    · exact fun h1 => mem_image_of_mem c h1
    · rintro ⟨y', hy', hyy⟩
      rwa [← c.injOn (hfrTc hy') hy hyy]
  obtain ⟨hPb, hPfr⟩ := (hfcell s).isPLBall_image_chart hc hfsc
  have hmemP : ∀ y ∈ c.source, (y ∈ fblBd s ↔ c y ∈ frontier (c '' fbl s)) := by
    intro y hy
    rw [← hPfr]
    constructor
    · exact fun h1 => mem_image_of_mem c h1
    · rintro ⟨y', hy', hyy⟩
      rwa [← c.injOn (hfsc (hfbs hy')) hy hyy]
  have hmemSg : ∀ y ∈ fbl s, (y ∈ Sg ↔ c y ∈ Θ) := by
    intro y hy
    have hyO := hfO₀ hy
    rw [← hmemT y (hfsc hy)]
    constructor
    · intro h1
      have h2 : y ∈ Sg ∩ O₀ := ⟨h1, hyO⟩
      rw [hSgO₀] at h2
      exact h2.1
    · intro h1
      have h2 : y ∈ frontier T ∩ O₀ := ⟨h1, hyO⟩
      rw [← hSgO₀] at h2
      exact h2.1
  have hcrossΘ : ∀ y ∈ fblBd s ∩ frontier T,
      HasPLCrossingAt (frontier (c '' fbl s)) Θ (c y) := by
    rintro y ⟨hyb, hyT⟩
    have hyO₀ : y ∈ O₀ := hfO₀ (hfbs hyb)
    have hy : y ∈ c.source := hfsc (hfbs hyb)
    have hySg : y ∈ Sg := (hmemSg y (hfbs hyb)).mpr ((hmemT y hy).mp hyT)
    obtain ⟨c', hc', hyc', hcr⟩ := hf5 s y ⟨hyb, hySg⟩
    have hcr' := hcr.image_chart_of_mem_maximalAtlas hc hc' hy hyc'
    refine hcr'.congr ?_ ?_
    · rw [inter_eq_left.mpr (hfbs.trans hfsc), hPfr]
      exact Filter.Eventually.of_forall fun _ => Iff.rfl
    · filter_upwards [eventually_mem_image_inter_source_iff hO₀ hSgO₀ hyO₀ hy] with z hz
      rw [hz, inter_eq_left.mpr hfrTc, hΘeq]
  have hDjc : Dj ⊆ c.source := hDs.trans hfsc
  obtain ⟨q, hq, hqJ⟩ := hDcell.exists_isPLHomeomorphOn_image_chart hc hDjc
  have hJdb : Jd ⊆ fblBd s := by
    rw [← hDJ]
    exact inter_subset_right
  have hJdD : Jd ⊆ Dj := by
    rw [← hDJ]
    exact inter_subset_left
  have htrace : c '' Dj ∩ frontier (c '' fbl s) = q '' stdSimplexBoundary 2 := by
    rw [← hPfr, ← c.injOn.image_inter hDjc (hfbs.trans hfsc), hDJ, hqJ]
  obtain ⟨hVwb, hVwfr⟩ := (hVcell w).isPLBall_image_chart hc (hVc w hwinc)
  obtain ⟨Oo, hOo, hDO, hΘO⟩ : ∃ Oo : Set (EuclideanSpace ℝ (Fin 3)), IsOpen Oo ∧
      c '' Dj ⊆ Oo ∧ Oo ∩ Θ = Oo ∩ frontier (c '' section34VertexBallImage src f₁ w) := by
    have hcl : IsClosed (⋃ w' ∈ {w' : Section34VertexIndex 𝒦 𝒦' |
        Section34Incident w'.1 s.1 ∧ w' ≠ w}, c '' section34VertexBallImage src f₁ w') :=
      (hIfin.subset (t := {w' : Section34VertexIndex 𝒦 𝒦' | Section34Incident w'.1 s.1 ∧ w' ≠ w})
        fun w' hw' => hw'.1).isClosed_biUnion fun w' hw' =>
        ((hVcell w').isCompact.image_of_continuousOn
          (c.continuousOn.mono (hVc w' hw'.1))).isClosed
    have hcTO : c '' T ∩ (⋃ w' ∈ {w' : Section34VertexIndex 𝒦 𝒦' |
        Section34Incident w'.1 s.1 ∧ w' ≠ w}, c '' section34VertexBallImage src f₁ w')ᶜ =
        c '' section34VertexBallImage src f₁ w ∩ (⋃ w' ∈ {w' : Section34VertexIndex 𝒦 𝒦' |
          Section34Incident w'.1 s.1 ∧ w' ≠ w}, c '' section34VertexBallImage src f₁ w')ᶜ := by
      apply Subset.antisymm
      · rintro _ ⟨⟨z, hz, rfl⟩, hzO⟩
        obtain ⟨w', hw', hzw'⟩ := hTinc z hz
        by_cases hww : w' = w
        · subst hww
          exact ⟨⟨z, hzw', rfl⟩, hzO⟩
        · exact (hzO (mem_iUnion₂.mpr ⟨w', ⟨hw', hww⟩, ⟨z, hzw', rfl⟩⟩)).elim
      · exact inter_subset_inter_left _ (image_mono (hVT w hwinc))
    refine ⟨_, hcl.isOpen_compl, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩ hzU
      obtain ⟨w', ⟨hw', hww⟩, ⟨z', hz', hzz⟩⟩ := mem_iUnion₂.mp hzU
      have hzz' := c.injOn (hVc w' hw' hz') (hDjc hz) hzz
      rw [hzz'] at hz'
      exact Set.disjoint_left.mp (hDjV w' hww) hz hz'
    · have h1 := frontier_inter_open_inter (s := c '' T) hcl.isOpen_compl
      have h2 := frontier_inter_open_inter (s := c '' section34VertexBallImage src f₁ w)
        hcl.isOpen_compl
      rw [hcTO] at h1
      change _ ∩ frontier (c '' T) = _
      rw [inter_comm _ (frontier (c '' T)), inter_comm _ (frontier _), ← h1, h2]
  have hDjT : Dj ⊆ frontier T := by
    intro z hz
    have hzc : c z ∈ Oo ∩ frontier (c '' section34VertexBallImage src f₁ w) :=
      ⟨hDO ⟨z, hz, rfl⟩, hVwfr.subset ⟨z, hDw hz, rfl⟩⟩
    rw [← hΘO] at hzc
    exact (hmemT z (hDjc hz)).mpr hzc.2
  have hDjSg : Dj ⊆ Sg := fun z hz =>
    (hmemSg z (hDs hz)).mpr ((hmemT z (hDjc hz)).mp (hDjT hz))
  have hcrossJ : ∀ x ∈ q '' stdSimplexBoundary 2,
      HasPLCrossingAt (frontier (c '' fbl s)) Θ x := by
    intro x hx
    rw [← hqJ] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hcrossΘ y ⟨hJdb hy, hDjT (hJdD hy)⟩
  have hEsc : ∀ e : Section34EdgeIndex 𝒦 𝒦', Section34Incident e.1 s.1 →
      section34SplitDiskImage src f₁ e ⊆ c.source := by
    intro e he
    obtain ⟨u, u', -, hew, hDu⟩ := hends e
    have hue : ((u.1 : Finset Ea) : Set Ea) ⊆ (e.1 : Set Ea) := by
      rw [hew]
      exact subset_union_left
    change f₁ '' src (.splitDisk e) ⊆ c.source
    rw [hDu]
    exact (image_mono inter_subset_left).trans (hVc u (hue.trans he))
  have hEcc : IsClosed (⋃ e ∈ {e : Section34EdgeIndex 𝒦 𝒦' | Section34Incident e.1 s.1},
      c '' section34SplitDiskImage src f₁ e) := hEfin.isClosed_biUnion fun e he =>
    (((hcell (.splitDisk e)).image (hf₁.mono_of_isPLCellOn (hcell (.splitDisk e))
      (hDN e))).isCompact.image_of_continuousOn (c.continuousOn.mono (hEsc e he))).isClosed
  have hDEc : Disjoint (c '' Dj) (⋃ e ∈ {e : Section34EdgeIndex 𝒦 𝒦' |
      Section34Incident e.1 s.1}, c '' section34SplitDiskImage src f₁ e) := by
    refine Set.disjoint_left.mpr fun x hx hxE => ?_
    obtain ⟨e, he, z, hz, hzx⟩ := mem_iUnion₂.mp hxE
    obtain ⟨y, hy, rfl⟩ := hx
    have hzy := c.injOn (hEsc e he hz) (hDjc hy) hzx
    rw [hzy] at hz
    exact Set.disjoint_left.mp (hDE e) hy hz
  set R : Set Ea := ⋃ u ∈ s.1, convexHull ℝ ((s.1.erase u : Finset Ea) : Set Ea)
  have hRsph : IsPLSphere 1 R := isPLSphere_biUnion_erase s.1 (𝒦.complex.indep s.2.1) s.2.2
  have hR𝒦 : R ⊆ 𝒦.complex.space :=
    (iUnion₂_subset fun u _ =>
      convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset u s.1))).trans
      (𝒦.complex.convexHull_subset_space s.2.1)
  have hrimeq : simplexRim 𝒦 s.1 = 𝒦.map '' R := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨τ, hτ, a, ha, rfl⟩ := mem_iUnion₂.mp hx
      obtain ⟨u, hus, huτ⟩ := Finset.exists_of_ssubset hτ
      refine ⟨a, mem_iUnion₂.mpr ⟨u, hus, convexHull_mono ?_ ha⟩, rfl⟩
      intro z hz
      rw [Finset.coe_erase]
      exact ⟨Finset.coe_subset.mpr hτ.subset hz,
        fun hzu => huτ ((mem_singleton_iff.mp hzu) ▸ hz)⟩
    · rintro _ ⟨a, ha, rfl⟩
      obtain ⟨u, hu, hau⟩ := mem_iUnion₂.mp ha
      exact mem_iUnion₂.mpr ⟨s.1.erase u, Finset.erase_ssubset hu, a, hau, rfl⟩
  have hhU : ContinuousOn h U := continuousOn_iff_continuous_domRestrict.mpr hh.continuous
  have hrimU : 𝒦.map '' R ⊆ U := by
    rintro _ ⟨a, ha, rfl⟩
    exact 𝒦.bijOn.mapsTo (hR𝒦 ha)
  have hrimc : h '' simplexRim 𝒦 s.1 ⊆ c.source := (hfrim s).trans (interior_subset.trans hfsc)
  have hKc : IsCompact (c '' (h '' simplexRim 𝒦 s.1)) := by
    have h1 : IsCompact (𝒦.map '' R) :=
      hRsph.isPolyhedron.isCompact.image_of_continuousOn (𝒦.continuousOn.mono hR𝒦)
    have h2 := h1.image_of_continuousOn (hhU.mono hrimU)
    rw [← hrimeq] at h2
    exact h2.image_of_continuousOn (c.continuousOn.mono hrimc)
  have hKpc : IsPreconnected (c '' (h '' simplexRim 𝒦 s.1)) := by
    have h1 : IsPreconnected (𝒦.map '' R) :=
      hRsph.isConnected.isPreconnected.image _ (𝒦.continuousOn.mono hR𝒦)
    have h2 := h1.image h (hhU.mono hrimU)
    rw [← hrimeq] at h2
    exact h2.image c (c.continuousOn.mono hrimc)
  have hKP : c '' (h '' simplexRim 𝒦 s.1) ⊆ interior (c '' fbl s) :=
    (image_mono (hfrim s)).trans (interior_maximal (image_mono interior_subset)
      (c.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hfsc)))
  have hKD : Disjoint (c '' (h '' simplexRim 𝒦 s.1)) (c '' Dj) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, hzy⟩
    have hzy' := c.injOn (hDjc hz) (hrimc hy) hzy
    rw [hzy'] at hz
    exact (hDjT hz).2 (hrimT s hy)
  obtain ⟨P', Oc, hP'b, hP'P, hKP', hP'D, hOc, hfrO, hk2, hk4, hk3⟩ :=
    hPb.exists_compression_trace hq (image_mono hDs) htrace hVwb.isPLSphere_frontier
      ((image_mono hDw).trans hVwfr.subset) hOo hDO hΘO hcrossJ hEcc hDEc hKc hKpc hKP hKD
  have hPt : c '' fbl s ⊆ c.target := by
    rintro _ ⟨y, hy, rfl⟩
    exact c.map_source (hfsc hy)
  have hP't : P' ⊆ c.target := hP'P.trans hPt
  have hP'poly : IsPolyhedron P' := hP'b.isPolyhedron
  have hP'c : IsClosed P' := hP'poly.isClosed
  have hfrP'P' : frontier P' ⊆ P' := hP'c.frontier_subset
  obtain ⟨r, hr⟩ := id hP'b
  have hfr : r '' stdSimplexBoundary 3 = frontier P' :=
    IsPLHomeomorphOn.image_stdSimplexBoundary (n := 2) hr
  have hFcell : IsPLCellOn 3 (c.symm '' P') (c.symm '' frontier P') :=
    ⟨P', r, c.symm, hr, isPLHomeomorphInto_symm_of_mem_maximalAtlas hc hP'poly hP't, rfl,
      by rw [hfr]⟩
  have hFs : c.symm '' P' ⊆ fbl s := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hP'P hx
    rw [c.left_inv (hfsc hz)]
    exact hz
  have hFc : c.symm '' P' ⊆ c.source := hFs.trans hfsc
  have hFbF : c.symm '' frontier P' ⊆ c.symm '' P' := image_mono hfrP'P'
  have hmemF : ∀ y ∈ c.source, (y ∈ c.symm '' P' ↔ c y ∈ P') := by
    intro y hy
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [c.right_inv (hP't hx)]
      exact hx
    · exact fun hy' => ⟨c y, hy', c.left_inv hy⟩
  have hmemFb : ∀ y ∈ c.source, (y ∈ c.symm '' frontier P' ↔ c y ∈ frontier P') := by
    intro y hy
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [c.right_inv (hP't (hfrP'P' hx))]
      exact hx
    · exact fun hy' => ⟨c y, hy', c.left_inv hy⟩
  have hFrim : h '' simplexRim 𝒦 s.1 ⊆ interior (c.symm '' P') := by
    intro y hy
    refine interior_maximal (image_mono interior_subset)
      (c.isOpen_image_symm_of_subset_target isOpen_interior (interior_subset.trans hP't)) ?_
    exact ⟨c y, hKP' (mem_image_of_mem c hy), c.left_inv (hrimc hy)⟩
  have hOM : IsOpen (c.source ∩ c ⁻¹' Oc) := c.isOpen_inter_preimage hOc
  have hFbO : c.symm '' frontier P' ∩ (c.source ∩ c ⁻¹' Oc) =
      fblBd s ∩ (c.source ∩ c ⁻¹' Oc) := by
    ext y
    constructor
    · rintro ⟨hy, hyO⟩
      refine ⟨(hmemP y hyO.1).mpr ?_, hyO⟩
      have h1 : c y ∈ frontier P' ∩ Oc := ⟨(hmemFb y hyO.1).mp hy, hyO.2⟩
      rw [hfrO] at h1
      exact h1.1
    · rintro ⟨hy, hyO⟩
      refine ⟨(hmemFb y hyO.1).mpr ?_, hyO⟩
      have h1 : c y ∈ frontier (c '' fbl s) ∩ Oc := ⟨(hmemP y hyO.1).mp hy, hyO.2⟩
      rw [← hfrO] at h1
      exact h1.1
  have hZO : c.symm '' frontier P' ∩ Sg ⊆ c.source ∩ c ⁻¹' Oc := by
    rintro y ⟨hy, hySg⟩
    have hyc := hFc (hFbF hy)
    exact ⟨hyc, hk2 ⟨(hmemFb y hyc).mp hy, (hmemSg y (hFs (hFbF hy))).mp hySg⟩⟩
  have hEO : ∀ e : Section34EdgeIndex 𝒦 𝒦',
      c.symm '' frontier P' ∩ section34SplitDiskImage srcBd f₁ e ⊆ c.source ∩ c ⁻¹' Oc := by
    rintro e y ⟨hy, hye⟩
    have hyc := hFc (hFbF hy)
    obtain ⟨u, u', -, hew, hDu⟩ := hends e
    obtain ⟨a, ha, hay⟩ := image_mono (hcell (.splitDisk e)).boundary_subset hye
    rw [hDu] at ha
    have hinc1 : ∀ v : Section34VertexIndex 𝒦 𝒦', a ∈ src (.vertexBall v) →
        Section34Incident v.1 s.1 := by
      intro v hv
      by_contra hn
      have hmem : y ∈ fbl s ∩ section34VertexBallImage src f₁ v :=
        ⟨hFs (hFbF hy), a, hv, hay⟩
      rw [hfV s v hn] at hmem
      exact hmem
    have he : Section34Incident e.1 s.1 := by
      change ((e.1 : Finset Ea) : Set Ea) ⊆ convexHull ℝ (s.1 : Set Ea)
      rw [hew]
      exact union_subset (hinc1 u ha.1) (hinc1 u' ha.2)
    exact ⟨hyc, hk4 ⟨(hmemFb y hyc).mp hy, mem_iUnion₂.mpr ⟨e, he, y,
      image_mono (hcell (.splitDisk e)).boundary_subset hye, rfl⟩⟩⟩
  have hZF : c.symm '' frontier P' ∩ Sg = fblBd s ∩ Sg ∩ c.symm '' P' := by
    ext y
    constructor
    · intro hy
      have h1 : y ∈ c.symm '' frontier P' ∩ (c.source ∩ c ⁻¹' Oc) := ⟨hy.1, hZO hy⟩
      rw [hFbO] at h1
      exact ⟨⟨h1.1, hy.2⟩, hFbF hy.1⟩
    · rintro ⟨⟨hy, hySg⟩, hyF⟩
      have hyc := hFc hyF
      have hx : c y ∈ frontier (c '' fbl s) ∩ Θ ∩ P' :=
        ⟨⟨(hmemP y hyc).mp hy, (hmemSg y (hfbs hy)).mp hySg⟩, (hmemF y hyc).mp hyF⟩
      rw [← hk3] at hx
      exact ⟨(hmemFb y hyc).mpr hx.1, hySg⟩
  obtain ⟨x₀, hx₀⟩ : (q '' stdSimplexBoundary 2).Nonempty :=
    (nonempty_stdSimplexBoundary_of_pos (by norm_num)).image q
  rw [← hqJ] at hx₀
  obtain ⟨y₀, hy₀J, -⟩ := hx₀
  have hy₀F : y₀ ∉ c.symm '' P' := fun hy =>
    Set.disjoint_left.mp hP'D ((hmemF y₀ (hFc hy)).mp hy) ⟨y₀, hJdD hy₀J, rfl⟩
  obtain ⟨h5, h6, h8, h9, hcount, hpcount⟩ := section34FaceBall_fields_of_inter_eq hinv hOM
    hFcell.isCompact.isClosed hFbO hZO hEO hZF ⟨hJdb hy₀J, hDjSg (hJdD hy₀J)⟩ hy₀F
  have hZc : frontier (c '' fbl s) ∩ Θ = c '' (fblBd s ∩ frontier T) := by
    rw [c.injOn.image_inter (hfbs.trans hfsc) hfrTc, hPfr, hΘeq]
  have hcTreg : ∀ x ∈ Θ, x ∈ closure (interior (c '' T)) := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ : x ∈ c '' T := hTcl.frontier_subset hx
    obtain ⟨w', hw', hzw'⟩ := hTinc z hz
    obtain ⟨hb', -⟩ := (hVcell w').isPLBall_image_chart hc (hVc w' hw')
    have hcl := hb'.closure_interior_of_finrank (by simp)
    have hzin : c z ∈ closure (interior (c '' section34VertexBallImage src f₁ w')) := by
      rw [hcl]
      exact ⟨z, hzw', rfl⟩
    exact closure_mono (interior_mono (image_mono (hVT w' hw'))) hzin
  have hcrossPΘ : ∀ x ∈ frontier (c '' fbl s) ∩ Θ,
      HasPLCrossingAt (frontier (c '' fbl s)) Θ x := by
    intro x hx
    rw [hZc] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hcrossΘ y hy
  obtain ⟨ι, hιfin, C, hC, hCd, hCeq⟩ := exists_iUnion_isPLSphere_one_of_forall_lineChart
    (hPb.isPolyhedron.frontier.inter hΘtor.1) hcrossPΘ fun x hx =>
      (hcrossPΘ x hx).exists_lineChart hx.1
        (hPb.isPLSphere_frontier.exists_isOpen_inter_homeomorph_of_two hx.1) hTcl (hcTreg x hx.2)
  have hZP' : frontier (c '' fbl s) ∩ Θ ∩ P' = frontier (c '' fbl s) ∩ Θ ∩ Oc := by
    rw [← hk3]
    ext x
    constructor
    · rintro ⟨hx, hxΘ⟩
      have h1 : x ∈ frontier P' ∩ Oc := ⟨hx, hk2 ⟨hx, hxΘ⟩⟩
      rw [hfrO] at h1
      exact ⟨⟨h1.1, hxΘ⟩, h1.2⟩
    · rintro ⟨⟨hx, hxΘ⟩, hxO⟩
      have h1 : x ∈ frontier (c '' fbl s) ∩ Oc := ⟨hx, hxO⟩
      rw [← hfrO] at h1
      exact ⟨h1.1, hxΘ⟩
  have hsymmΘ : c.symm '' Θ = frontier T := by
    rw [← hΘeq]
    exact c.symm_image_image_of_subset_source hfrTc
  have hΘS : c.symm '' Θ ⊆ T := by
    rw [hsymmΘ]
    exact hTcomp.isClosed.frontier_subset
  have hZS : CarriesFirstHomologyOnto (c.symm '' (frontier (c '' fbl s) ∩ Θ)) T := by
    rw [hZc]
    convert hf7 s using 1
    exact c.symm_image_image_of_subset_source (inter_subset_right.trans hfrTc)
  have hWS : CarriesFirstHomologyOnto (c.symm '' (P' ∩ Θ)) T := by
    have hFint : CarriesFirstHomologyOnto (c.symm '' P' ∩ interior T) T :=
      (carriesFirstHomologyOnto_image_simplexRim hh hcut hgraph s).mono
        (fun y hy => ⟨interior_subset (hFrim hy), hrimT s hy⟩)
        (inter_subset_right.trans interior_subset)
    obtain ⟨A, B, hAfin, hBA, hAsp, hBsp⟩ :=
      exists_simplicialComplex_subcomplex_of_isPolyhedron
        (hP'poly.inter hTsolid.isPolyhedron) (hP'poly.inter hΘtor.1)
        (inter_subset_inter_right _ hTcl.frontier_subset)
    have : Finite A.faces := hAfin.to_subtype
    have hcF : c '' (c.symm '' P') = P' := c.image_symm_image_of_subset_target hP't
    have hA : A.space = c '' (c.symm '' P' ∩ T) := by
      rw [c.injOn.image_inter hFc hTc, hcF, hAsp]
    have hB : B.space = c '' (c.symm '' P' ∩ frontier T) := by
      rw [c.injOn.image_inter hFc hfrTc, hcF, hΘeq, hBsp]
    have hcarry := hFint.inter_frontier_of_chart hFcell.isCompact.isClosed hTcomp.isClosed
      hFcell.subsingleton_integralSingularHomology_one hFc A B hBA hA hB
    convert hcarry using 1
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hxΘ⟩, rfl⟩
      refine ⟨⟨x, hx, rfl⟩, ?_⟩
      rw [← hsymmΘ]
      exact ⟨x, hxΘ, rfl⟩
    · rintro ⟨hy, hyT⟩
      have hyc := hFc hy
      exact ⟨c y, ⟨(hmemF y hyc).mp hy, (hmemT y hyc).mp hyT⟩, c.left_inv hyc⟩
  have hfrZ : ∀ x ∈ P' ∩ Θ, x ∉ interior P' → x ∈ frontier (c '' fbl s) ∩ Θ := by
    intro x hx hxi
    have hxfr : x ∈ frontier P' ∩ Θ := by
      refine ⟨?_, hx.2⟩
      rw [hP'c.frontier_eq]
      exact ⟨hx.1, hxi⟩
    rw [hk3] at hxfr
    exact hxfr.1
  have h7' := hΘtor.carriesFirstHomologyOnto_image_inter_of_isClopen hC hCd hCeq
    inter_subset_right hP'c hOc hZP' hfrZ (c.continuousOn_symm.mono hΘt)
    (c.symm.injOn.mono hΘt) hΘS hZS hWS
  have h7 : CarriesFirstHomologyOnto (c.symm '' frontier P' ∩ frontier T) T := by
    convert h7' using 1
    rw [← hk3]
    ext y
    constructor
    · rintro ⟨hy, hyT⟩
      have hyc := hFc (hFbF hy)
      exact ⟨c y, ⟨(hmemFb y hyc).mp hy, (hmemT y hyc).mp hyT⟩, c.left_inv hyc⟩
    · rintro ⟨x, ⟨hx, hxΘ⟩, rfl⟩
      refine ⟨⟨x, hx, rfl⟩, ?_⟩
      rw [← hsymmΘ]
      exact ⟨x, hxΘ, rfl⟩
  refine ⟨Function.update fbl s (c.symm '' P'), Function.update fblBd s (c.symm '' frontier P'),
    section34FaceBallInvariants_update_of_subset hinv hFcell hFrim hFs h5 h6 h7 h8 h9,
    fun s' hs' => ⟨Function.update_of_ne hs' _ _, Function.update_of_ne hs' _ _⟩, ?_, ?_⟩
  · simp only [section34TraceCount, section34TraceComponents, Function.update_self]
    exact hcount
  · simp only [section34CrossingCount, Function.update_self]
    exact hpcount

end Compression

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompressionInside.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactCompressionInside.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C V : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {h f₁ : E3 → E3} {ε : ℝ}
  {H : Finset E3 → Set E3}

theorem exists_compactCompression_of_subset
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    {fbl fblBd : Section34CompactSimplexIndex K 3 → Set E3}
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd) (s : Section34CompactSimplexIndex K 3)
    {w : Section34CompactVertexIndex K K'} {Dj Jd : Set E3}
    (hDcell : IsPLCellOn 2 Dj Jd) (hDw : Dj ⊆ section34CompactVertexBallImage srcBd f₁ w)
    (hDJ : Dj ∩ fblBd s = Jd)
    (hDE : ∀ e, Disjoint Dj (section34CompactSplitDiskImage src f₁ e)) (hDs : Dj ⊆ fbl s) :
    ∃ fbl' fblBd' : Section34CompactSimplexIndex K 3 → Set E3,
      Section34CompactFaceBallInvariants K K' h H (section34CompactVertexBallImage src f₁)
        (section34CompactSplitDiskImage srcBd f₁) fbl' fblBd' ∧
      (∀ s', s' ≠ s → fbl' s' = fbl s' ∧ fblBd' s' = fblBd s') ∧
      section34CompactTraceCount (section34CompactVertexBallImage src f₁) fblBd' s + 1 ≤
        section34CompactTraceCount (section34CompactVertexBallImage src f₁) fblBd s ∧
      section34CompactCrossingCount (section34CompactSplitDiskImage srcBd f₁) fblBd' s ≤
        section34CompactCrossingCount (section34CompactSplitDiskImage srcBd f₁) fblBd s := by
  classical
  obtain ⟨hfcell, hfrim, -, -, hf5, -, hf7, -, -, -, -⟩ := id hinv
  obtain ⟨-, hf₁, -, -, -, -, -, hrimT, hnest, -⟩ := id hgraph
  let _ : Finite (Section34CompactEdgeIndex K K') :=
    finite_section34CompactGraphIndex hcut.2.2.1 _ 2
  have hVcell := hcut.isPLCellOn_vertexBallImage hf₁
  have hEcell := hcut.isPLCellOn_splitDiskImage hf₁
  obtain ⟨O₀, hO₀, hfO₀, hSgO₀, -⟩ := hinv.exists_isOpen_frontier_eq hcut.2.2.1
    (fun v => (hVcell v).isCompact.isClosed) s
  obtain ⟨Oo, hOo, hDO, hSgOo, -, -⟩ := hcut.exists_isOpen_compression_disk hf₁ hDw hDE
  set T := section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s
  set Sg := frontier (⋃ v, section34CompactVertexBallImage src f₁ v)
  set Θ := frontier T
  have hSgT : ∀ x ∈ O₀, (x ∈ Sg ↔ x ∈ Θ) := by
    intro x hx
    have he := Iff.of_eq (congrArg (fun A => x ∈ A) hSgO₀)
    simpa only [mem_inter_iff, hx, and_true] using he
  have hVfr := (hVcell w).boundary_eq_frontier
  have hDV : Dj ⊆ frontier (section34CompactVertexBallImage src f₁ w) := hDw.trans hVfr.subset
  have hDjSg : Dj ⊆ Sg := by
    intro x hx
    have hmem : x ∈ frontier (section34CompactVertexBallImage src f₁ w) ∩ Oo := ⟨hDV hx, hDO hx⟩
    rw [← hSgOo] at hmem
    exact hmem.1
  have hDjT : Dj ⊆ Θ := fun x hx => (hSgT x (hfO₀ (hDs hx))).mp (hDjSg hx)
  have hOΘ : (Oo ∩ O₀) ∩ Θ = (Oo ∩ O₀) ∩
      frontier (section34CompactVertexBallImage src f₁ w) := by
    ext x
    by_cases hx : x ∈ Oo ∩ O₀
    · have hv : x ∈ Sg ↔ x ∈ frontier (section34CompactVertexBallImage src f₁ w) := by
        have he := congrArg (fun A => x ∈ A) hSgOo
        simpa only [mem_inter_iff, hx.1, and_true] using Iff.of_eq he
      simp only [mem_inter_iff, hx, true_and]
      exact (hSgT x hx.2).symm.trans hv
    · simp only [mem_inter_iff, hx, false_and]
  have hPb := (hfcell s).isPLBall_three
  have hPfr := (hfcell s).boundary_eq_frontier
  have hfbs := (hfcell s).boundary_subset
  have hcross : ∀ x ∈ frontier (fbl s) ∩ Θ,
      HasPLCrossingAt (frontier (fbl s)) Θ x := by
    rintro x ⟨hxP, hxΘ⟩
    have hxb : x ∈ fblBd s := hPfr.symm ▸ hxP
    have hxO := hfO₀ (hfbs hxb)
    have hcr := hf5 s x ⟨hxb, (hSgT x hxO).mpr hxΘ⟩
    rw [hPfr] at hcr
    refine hcr.congr (Filter.Eventually.of_forall fun _ => Iff.rfl) ?_
    filter_upwards [hO₀.mem_nhds hxO] with z hz
    exact hSgT z hz
  obtain ⟨q, hq, hqJ⟩ := hDcell.exists_isPLHomeomorphOn_stdSimplex
  have hJdD := hDcell.boundary_subset
  have hJdb : Jd ⊆ fblBd s := hDJ.symm.subset.trans inter_subset_right
  have htrace : Dj ∩ frontier (fbl s) = q '' stdSimplexBoundary 2 := by
    rw [← hPfr, hDJ, hqJ]
  have hEc : IsClosed (⋃ e, section34CompactSplitDiskImage src f₁ e) :=
    isClosed_iUnion_of_finite fun e => (hEcell e).isCompact.isClosed
  have hDEc : Disjoint Dj (⋃ e, section34CompactSplitDiskImage src f₁ e) := by
    refine disjoint_left.mpr fun x hx hxe => ?_
    obtain ⟨e, he⟩ := mem_iUnion.mp hxe
    exact disjoint_left.mp (hDE e) hx he
  have hKD : Disjoint (h '' section34CompactSimplexRim s.1) Dj :=
    disjoint_left.mpr fun x hx hxD => (hDjT hxD).2 (hrimT s hx)
  obtain ⟨G, Oc, hG, hGP, hrimG, hGD, hOc, hfrO, hk2, hk4, hk3⟩ :=
    hPb.exists_compression_trace hq hDs htrace (hVcell w).isPLBall_three.isPLSphere_frontier
      hDV (hOo.inter hO₀) (fun x hx => ⟨hDO hx, hfO₀ (hDs hx)⟩) hOΘ
      (fun x hx => hcross x ⟨hPfr ▸ hJdb (hqJ.symm ▸ hx), hDjT (hJdD (hqJ.symm ▸ hx))⟩)
      hEc hDEc (hgraph.isCompact_image_simplexRim s)
      (hgraph.isConnected_image_simplexRim s).isPreconnected (hfrim s) hKD
  have hGc := hG.isPolyhedron.isClosed
  have hfrGG := hGc.frontier_subset
  obtain ⟨S₁, S₂, -, -, hTsolid, -⟩ := hnest s
  have hTcl := hTsolid.isPolyhedron.isClosed
  have hΘtor := hTsolid.isPLTorus_frontier
  have hTreg : ∀ x ∈ Θ, x ∈ closure (interior T) := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (hTcl.frontier_subset hx)
    have hv : section34CompactVertexBallImage src f₁ a.1.2 ⊆ T :=
      fun y hy => mem_iUnion₂.mpr ⟨a, ha, hy⟩
    have hcl := (hVcell a.1.2).isPLBall_three.closure_interior_of_finrank (by simp)
    exact closure_mono (interior_mono hv) (hcl.symm ▸ hxa)
  obtain ⟨ι, hιfin, Cs, hCs, hCsd, hCseq⟩ := exists_iUnion_isPLSphere_one_of_forall_lineChart
    (hPb.isPolyhedron.frontier.inter hΘtor.1) hcross fun x hx =>
      (hcross x hx).exists_lineChart hx.1
        (hPb.isPLSphere_frontier.exists_isOpen_inter_homeomorph_of_two hx.1) hTcl (hTreg x hx.2)
  have hZGO : frontier (fbl s) ∩ Θ ∩ G = frontier (fbl s) ∩ Θ ∩ Oc := by
    rw [← hk3]
    ext x
    constructor
    · rintro ⟨hx, hxΘ⟩
      have h1 : x ∈ frontier G ∩ Oc := ⟨hx, hk2 ⟨hx, hxΘ⟩⟩
      rw [hfrO] at h1
      exact ⟨⟨h1.1, hxΘ⟩, h1.2⟩
    · rintro ⟨⟨hx, hxΘ⟩, hxO⟩
      have h1 : x ∈ frontier (fbl s) ∩ Oc := ⟨hx, hxO⟩
      rw [← hfrO] at h1
      exact ⟨h1.1, hxΘ⟩
  have hWS : CarriesFirstHomologyOnto (G ∩ Θ) T := by
    have hFint : CarriesFirstHomologyOnto (G ∩ interior T) T :=
      (hgraph.carriesFirstHomologyOnto s).mono
        (fun x hx => ⟨interior_subset (hrimG hx), hrimT s hx⟩)
        (inter_subset_right.trans interior_subset)
    obtain ⟨A, B, hAfin, hBA, hAsp, hBsp⟩ :=
      exists_simplicialComplex_subcomplex_of_isPolyhedron
        (hG.isPolyhedron.inter hTsolid.isPolyhedron) (hG.isPolyhedron.inter hΘtor.1)
        (inter_subset_inter_right _ hTcl.frontier_subset)
    let _ : Finite A.faces := hAfin.to_subtype
    exact hFint.inter_frontier_of_chart hGc hTcl
      hG.isPLCellOn_frontier.subsingleton_integralSingularHomology_one
      (c := chartAt E3 (0 : E3)) (by rw [chartAt_self_eq]; exact subset_univ _) A B hBA
      (by rw [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, image_id]; exact hAsp)
      (by rw [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, image_id]; exact hBsp)
  have hfrZ : ∀ x ∈ G ∩ Θ, x ∉ interior G → x ∈ frontier (fbl s) ∩ Θ := by
    intro x hx hxi
    have hxf : x ∈ frontier G ∩ Θ := ⟨⟨subset_closure hx.1, hxi⟩, hx.2⟩
    rw [hk3] at hxf
    exact hxf.1
  have hZS : CarriesFirstHomologyOnto (id '' (frontier (fbl s) ∩ Θ)) T := by
    rw [image_id, ← hPfr]
    exact hf7 s
  have h7 : CarriesIntegralFirstHomologyOnto (frontier G ∩ Θ) T := by
    have hc := hΘtor.carriesFirstHomologyOnto_image_inter_of_isClopen hCs hCsd hCseq
      inter_subset_right hGc hOc hZGO hfrZ continuousOn_id (fun _ _ _ _ he => he)
      (by rw [image_id]; exact hTcl.frontier_subset) hZS (by simpa only [image_id] using hWS)
    change CarriesFirstHomologyOnto (frontier G ∩ Θ) T
    rw [hk3]
    simpa only [image_id] using hc
  obtain ⟨y₀, hy₀⟩ : Jd.Nonempty := by
    rw [hqJ]
    exact (nonempty_stdSimplexBoundary_of_pos (by decide : 0 < 2)).image q
  have hy₀G : y₀ ∉ G := fun hy => disjoint_left.mp hGD hy (hJdD hy₀)
  have hr : ∀ t : Section34CompactSimplexIndex K 4, Section34Incident s.1 t.1 →
      ∃ (r : E3 → E3) (Y B : Set E3), IsCompact Y ∧ Bornology.IsBounded B ∧
        frontier Y ⊆ section34CompactTetraObstacle (section34CompactVertexBallImage src f₁) fbl t ∧
        ContinuousOn r ((section34CompactTetraObstacle
          (section34CompactVertexBallImage src f₁) fbl t)ᶜ \ Y) ∧
        MapsTo r ((section34CompactTetraObstacle (section34CompactVertexBallImage src f₁)
          fbl t)ᶜ \ Y)
          (section34CompactTetraObstacle (section34CompactVertexBallImage src f₁) fbl t ∪ ∅)ᶜ ∧
        (∀ x ∉ B, r x = x) ∧
        ∀ v : Section34CompactVertexIndex K K', ¬ Section34Incident v.1 t.1 →
          ∀ y ∈ h '' (v.1 : Set E3), r y = y := by
    intro t _
    refine ⟨id, ∅, ∅, isCompact_empty, Bornology.isBounded_empty, by simp, continuousOn_id, ?_,
      fun _ _ => rfl, fun _ _ _ _ => rfl⟩
    intro x hx
    simpa only [union_empty, id_eq] using hx.1
  exact exists_compactCompression_of_ball hinv s hfO₀ hSgO₀ hG (hGP.trans hfO₀) hrimG
    (hGP.trans subset_union_left) (fun _ _ => by simp)
    (fun _ _ => by simp) (fun _ _ => empty_subset _) hr hOc
    (by rw [hPfr]; exact hfrO) hk2
    (fun e x hx => hk4 ⟨hx.1, mem_iUnion.mpr ⟨e, (hEcell e).boundary_subset hx.2⟩⟩)
    (by rw [hPfr]; exact hk3) hGc ⟨hJdb hy₀, hDjSg (hJdD hy₀)⟩ hy₀G h7

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactCompressionInside.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactCompressionLeaf.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe v

section Leaves

variable {C V : Set (EuclideanSpace ℝ (Fin 3))}
  {h f₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {ε : ℝ}
  {K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))}
  {src srcBd : Section34CompactLabelOf K K' → Set (EuclideanSpace ℝ (Fin 3))}
  {H : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3))}
  {env : Section34CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3))}

theorem exists_compactCompression (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hcar : Section34CompactCarrierControl K h ε H)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    {fbl fblBd : Section34CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3))}
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd)
    (s : Section34CompactSimplexIndex K 3)
    (hop : Section34CompactCompression K K' (section34CompactVertexBallImage srcBd f₁)
      (section34CompactSplitDiskImage src f₁) fbl fblBd s) :
    ∃ fbl' fblBd' : Section34CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3)),
      Section34CompactFaceBallInvariants K K' h H (section34CompactVertexBallImage src f₁)
        (section34CompactSplitDiskImage srcBd f₁) fbl' fblBd' ∧
      (∀ s', s' ≠ s → fbl' s' = fbl s' ∧ fblBd' s' = fblBd s') ∧
      section34CompactTraceCount (section34CompactVertexBallImage src f₁) fblBd' s + 1 ≤
        section34CompactTraceCount (section34CompactVertexBallImage src f₁) fblBd s ∧
      section34CompactCrossingCount (section34CompactSplitDiskImage srcBd f₁) fblBd' s ≤
        section34CompactCrossingCount (section34CompactSplitDiskImage srcBd f₁) fblBd s := by
  obtain ⟨w, Dj, Jd, hDcell, hDw, hJdb, hDJ, hDE, hDo⟩ := hop
  have hc := StructureGroupoid.chart_mem_maximalAtlas (plGroupoid 3)
    (0 : EuclideanSpace ℝ (Fin 3))
  have hfsc : fbl s ⊆ (chartAt (EuclideanSpace ℝ (Fin 3))
      (0 : EuclideanSpace ℝ (Fin 3))).source := by
    rw [chartAt_self_eq]
    exact subset_univ _
  have hDjc : Dj ⊆ (chartAt (EuclideanSpace ℝ (Fin 3))
      (0 : EuclideanSpace ℝ (Fin 3))).source := by
    rw [chartAt_self_eq]
    exact subset_univ _
  rcases subset_interior_or_disjoint_sdiff_of_isPLCellOn hc (hinv.1 s) hDcell hfsc hDjc
    hDJ.subset with hin | hout
  · refine exists_compactCompression_of_subset hcut hgraph hinv s hDcell hDw hDJ hDE
      fun x hx => ?_
    by_cases hxJ : x ∈ Jd
    · exact (hinv.1 s).boundary_subset (hJdb hxJ)
    · exact interior_subset (hin ⟨hx, hxJ⟩)
  · exact exists_compactCompression_of_disjoint hcut hcar hgraph hinv s hDcell hDw hDJ hDE
      hDo hout

end Leaves

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactCompressionLeaf.lean ======
