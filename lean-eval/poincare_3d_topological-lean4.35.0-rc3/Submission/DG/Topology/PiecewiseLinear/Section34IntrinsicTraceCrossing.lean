-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/CrossingInteriorClosure.lean, DifferentialGeometry/Topology/PiecewiseLinear/CyclicBallModel.lean, DifferentialGeometry/Topology/PiecewiseLinear/LocalLinePolyhedron.lean, DifferentialGeometry/Topology/PiecewiseLinear/ModelLineCharts.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SourceFaceTorusModel.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SourceTetraBuffer.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicFaceTorusModel.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34FaceTorusFrontier.lean, DifferentialGeometry/Topology/PiecewiseLinear/RegularFrontierLineChart.lean, DifferentialGeometry/Topology/PiecewiseLinear/PolyhedralSphereImage.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicTraceCircles.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicTraceCrossing.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Submission.DG.Topology.PiecewiseLinear.PolyhedralTubeTraces
import Submission.DG.Topology.PiecewiseLinear.CyclicBallUnion
import Submission.DG.Topology.PiecewiseLinear.PLCellOnInterior
import Submission.DG.Topology.PiecewiseLinear.PLModelCellRestriction
import Submission.DG.Topology.PiecewiseLinear.LocallyFinitePieceBallUnion
import Submission.DG.Topology.PiecewiseLinear.Section34FaceVertexCycle
import Submission.DG.Topology.PiecewiseLinear.Section34SourceVertexAdjacency
import Submission.DG.Topology.PiecewiseLinear.Section34ImageLocalFiniteness
import Submission.DG.Topology.PiecewiseLinear.PLHomeomorphOpen
import Submission.DG.Topology.PiecewiseLinear.ChartImagePLCell
import Submission.DG.Topology.PiecewiseLinear.PieceTransition
import Submission.DG.Topology.PiecewiseLinear.PLModelIntersection
import Submission.DG.Topology.PiecewiseLinear.CurveCrossingGeneralPosition
import Submission.DG.Topology.PiecewiseLinear.PolyhedralSphereInclusion

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CrossingInteriorClosure.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem HasPLCrossingAt.mem_closure_inter_interior {A X : Set E} {x : E}
    (hcross : HasPLCrossingAt A (frontier X) x) (hXc : IsClosed X)
    (hX : x ∈ closure (interior X)) : x ∈ closure (A ∩ interior X) := by
  obtain ⟨U, φ, ρ, α, β, hU, hxU, hρ, hφ, hφx, hα, hβ, hloc⟩ :=
    hcross.exists_coordinateChart
  have hβ0 : β = 0 := hβ.resolve_right fun hne =>
    false_of_frontier_halfPlane hU hxU hφ hφx hne
      (fun y hy => (hloc y hy).2) hXc hX
  have hBU : ∀ y ∈ U, y ∈ frontier X ↔ (φ y).2.1 = 0 := fun y hy => by
    simpa [hβ0] using (hloc y hy).2
  obtain ⟨b, hb, hside⟩ : ∃ b : ℝ, b ≠ 0 ∧
      ∀ y ∈ U, 0 < b * (φ y).2.1 → y ∈ interior X := by
    rcases side_of_frontier_plane hU hxU hφ hφx hBU hXc hX with hp | hm
    · refine ⟨1, one_ne_zero, fun y hy hpos => ?_⟩
      have hypos : 0 < (φ y).2.1 := by simpa only [one_mul] using hpos
      exact (mem_interior_iff_notMem_frontier ((hp y hy).mpr hypos.le)).mpr
        (fun hfr => hypos.ne' ((hBU y hy).mp hfr))
    · refine ⟨-1, neg_ne_zero.mpr one_ne_zero, fun y hy hpos => ?_⟩
      have hyneg : (φ y).2.1 < 0 := by linarith
      exact (mem_interior_iff_notMem_frontier ((hm y hy).mpr hyneg.le)).mpr
        (fun hfr => hyneg.ne ((hBU y hy).mp hfr))
  let v : ℝ × ℝ × ℝ := (-(α (0, b, 0) / α (1, 0, 0)), b, 0)
  have hvα : α v = 0 := by
    rcases hα with rfl | hαne
    · simp
    · have hv : v = (-(α (0, b, 0) / α (1, 0, 0))) • (1, 0, 0) + (0, b, 0) := by
        ext <;> simp [v]
      rw [hv, map_add, map_smul, smul_eq_mul, neg_mul, div_mul_cancel₀ _ hαne]
      ring
  let ψ := Function.invFunOn φ U
  have hψ0 : ψ 0 = x := by
    rw [← hφx]
    exact hφ.bijOn.invOn_invFunOn.1 hxU
  have h0ball : (0 : ℝ × ℝ × ℝ) ∈ Metric.ball 0 ρ := by
    simpa only [Metric.mem_ball, dist_self] using hρ
  have hψcont : ContinuousAt ψ 0 :=
    hφ.isPiecewiseAffineOn_invFunOn.continuousOn.continuousAt
      (Metric.isOpen_ball.mem_nhds h0ball)
  have hcont : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
  have hline : Filter.Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_smul] using
      (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have htend : Filter.Tendsto (fun t : ℝ => ψ (t • v)) (𝓝[>] 0) (𝓝 x) := by
    simpa only [hψ0, Function.comp_def] using hψcont.tendsto.comp hline
  refine mem_closure_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin,
    hline.eventually (Metric.isOpen_ball.mem_nhds h0ball)] with t ht htball
  have htpos : 0 < t := ht
  have hψU : ψ (t • v) ∈ U := hφ.bijOn.surjOn.mapsTo_invFunOn htball
  have hφψ : φ (ψ (t • v)) = t • v := hφ.bijOn.invOn_invFunOn.2 htball
  refine ⟨(hloc _ hψU).1.mpr ?_, hside _ hψU ?_⟩
  · rw [hφψ]
    exact ⟨by simp [v], by simp [map_smul, hvα]⟩
  · rw [hφψ]
    change 0 < b * (t * b)
    nlinarith [mul_pos htpos (sq_pos_of_ne_zero hb)]

theorem HasPLCrossingAt.mem_closure_inter_interior_of_chart
    {M : Type*} [TopologicalSpace M] {c : OpenPartialHomeomorph M E}
    {A X : Set M} {x : M} (hx : x ∈ c.source)
    (hcross : HasPLCrossingAt (c '' (A ∩ c.source))
      (c '' (frontier X ∩ c.source)) (c x))
    (hXc : IsClosed X) (hX : x ∈ closure (interior X)) :
    x ∈ closure (A ∩ interior X) := by
  have himg (S : Set M) : c.IsImage S (c '' (S ∩ c.source)) := by
    intro z hz
    constructor
    · rintro ⟨w, ⟨hwS, hws⟩, hwz⟩
      exact c.injOn hws hz hwz ▸ hwS
    · intro hzS
      exact ⟨z, ⟨hzS, hz⟩, rfl⟩
  let Q := closure (c '' (X ∩ c.source))
  have hQ : c.IsImage X Q := by
    simpa only [hXc.closure_eq] using (himg X).closure
  have hcrossQ : HasPLCrossingAt (c '' (A ∩ c.source)) (frontier Q) (c x) := by
    refine hcross.congr (Filter.Eventually.of_forall fun _ => Iff.rfl) ?_
    filter_upwards [c.open_target.mem_nhds (c.map_source hx)] with z hz
    exact ((himg (frontier X)).symm_apply_mem_iff hz).symm.trans
      (hQ.frontier.symm_apply_mem_iff hz)
  have hxQ : c x ∈ closure (interior Q) := (hQ.interior.closure hx).mpr hX
  exact (((himg A).inter hQ.interior).closure hx).mp
    (hcrossQ.mem_closure_inter_interior isClosed_closure hxQ)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CrossingInteriorClosure.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CyclicBallModel.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_isCombinatorialSolidTorus_model_of_cycle_in_ball {B : Set E}
    (hB : IsPLBall 3 B) {n : ℕ} (C : Fin (n + 3) → Set E)
    (hC : ∀ i, IsPLBall 3 (C i)) (hCB : ∀ i, C i ⊆ B)
    (hnext : ∀ i j, (SimpleGraph.cycleGraph (n + 3)).Adj i j → IsPLBall 2 (C i ∩ C j))
    (hdis : ∀ i j, i ≠ j → ¬(SimpleGraph.cycleGraph (n + 3)).Adj i j →
      Disjoint (C i) (C j))
    (htriple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → C i ∩ C j ∩ C k = ∅) :
    ∃ (P : Set (EuclideanSpace ℝ (Fin 3))) (g : EuclideanSpace ℝ (Fin 3) → E),
      IsCombinatorialSolidTorus P ∧ IsPLHomeomorphOn g P (⋃ i, C i) := by
  classical
  obtain ⟨Q, ρ, -, hρ⟩ := exists_isPLHomeomorphOn_euclidean_of_isPLBall hB
  let D := fun i => ρ '' C i
  have hD (i : Fin (n + 3)) : IsPLBall 3 (D i) :=
    (hC i).of_isPLHomeomorphOn (hρ.restrict (hC i).isPolyhedron (hCB i))
  have hinter (i j : Fin (n + 3)) : D i ∩ D j = ρ '' (C i ∩ C j) :=
    (hρ.bijOn.injOn.image_inter (hCB i) (hCB j)).symm
  have hDnext (i j : Fin (n + 3)) (hij : (SimpleGraph.cycleGraph (n + 3)).Adj i j) :
      IsPLBall 2 (D i ∩ D j) := by
    rw [hinter]
    exact (hnext i j hij).of_isPLHomeomorphOn
      (hρ.restrict (hnext i j hij).isPolyhedron (inter_subset_left.trans (hCB i)))
  have hDdis (i j : Fin (n + 3)) (hij : i ≠ j)
      (hnadj : ¬(SimpleGraph.cycleGraph (n + 3)).Adj i j) : Disjoint (D i) (D j) := by
    rw [disjoint_iff_inter_eq_empty, hinter, disjoint_iff_inter_eq_empty.mp (hdis i j hij hnadj),
      image_empty]
  have hDtriple (i j k : Fin (n + 3)) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      D i ∩ D j ∩ D k = ∅ := by
    rw [hinter]
    change ρ '' (C i ∩ C j) ∩ ρ '' C k = ∅
    rw [← hρ.bijOn.injOn.image_inter (inter_subset_left.trans (hCB i)) (hCB k),
      htriple i j k hij hik hjk, image_empty]
  have hP := isCombinatorialSolidTorus_iUnion_of_cycle D hD hDnext hDdis hDtriple
  have hρC := hρ.restrict (IsPolyhedron.iUnion fun i => (hC i).isPolyhedron)
    (iUnion_subset hCB)
  have himage : ρ '' (⋃ i, C i) = ⋃ i, D i := image_iUnion
  rw [himage] at hρC
  exact ⟨⋃ i, D i, Function.invFunOn ρ (⋃ i, C i), hP, hρC.symm⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CyclicBallModel.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LocalLinePolyhedron.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_iUnion_isPLSphere_one_of_local_real_embeddings {Z : Set E}
    (hZ : IsPolyhedron Z)
    (hcoord : ∀ x ∈ Z, ∃ (U : Set E) (f : E → ℝ), IsOpen U ∧ x ∈ U ∧
      ContinuousOn f (U ∩ Z) ∧ InjOn f (U ∩ Z))
    (harc : ∀ x ∈ Z, ∃ r : ℝ, 0 < r ∧ ∃ γ : ℝ → E,
      ContinuousOn γ (Ioo (-r) r) ∧ InjOn γ (Ioo (-r) r) ∧
        MapsTo γ (Ioo (-r) r) Z ∧ γ 0 = x) :
    ∃ (ι : Type u) (_ : Finite ι) (C : ι → Set E), (∀ i, IsPLSphere 1 (C i)) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧ Z = ⋃ i, C i := by
  let _ : DecidableEq E := fun a b => Classical.propDecidable (a = b)
  obtain ⟨G, hGfin, hGT⟩ := hZ.exists_simplicialComplex
  have : Finite G.faces := hGfin.to_subtype
  have hvT : ∀ v, ({v} : Finset E) ∈ G.faces → v ∈ Z := fun v hv =>
    hGT ▸ G.vertices_subset_space hv
  have hlink : ∀ v, ({v} : Finset E) ∈ G.faces →
      (SimplicialComplex.geometricLink G {v}).space.encard ≤ 2 := by
    intro v hv
    obtain ⟨U, f, hU, hvU, hf, hinj⟩ := hcoord v (hvT v hv)
    apply (isRadiallyInjective_geometricLink G).encard_le_two_of_real_embedding
      (notMem_geometricLink_space G) hf hinj
    intro q hq
    have hcont : Continuous (fun t : ℝ => v + t • (q - v)) := by fun_prop
    have htend : Filter.Tendsto (fun t : ℝ => v + t • (q - v)) (𝓝 0) (𝓝 v) := by
      simpa only [zero_smul, add_zero] using hcont.tendsto 0
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      (htend.eventually_mem (hU.mem_nhds hvU))
    refine ⟨min (δ / 2) 1, lt_min (by positivity) zero_lt_one, fun t ht => ?_⟩
    have htδ : t < δ := lt_of_le_of_lt (ht.2.trans (min_le_left _ _)) (by linarith)
    have ht1 : t ≤ 1 := ht.2.trans (min_le_right _ _)
    refine ⟨hball ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact htδ
    · rw [← hGT]
      exact mem_convexHull_insert_of_mem_geometricLink_space G hq ht.1 ht1
  have hcardle : ∀ s ∈ G.faces, s.card ≤ 2 := by
    intro s hs
    by_contra hlt
    push Not at hlt
    obtain ⟨v, hv⟩ := G.nonempty_of_mem_faces hs
    have hvG := G.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    have herase : 1 < (s.erase v).card := by
      rw [Finset.card_erase_of_mem hv]
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp herase
    have hmem : s.erase v ∈ (SimplicialComplex.geometricLink G {v}).faces :=
      (SimplicialComplex.mem_geometricLink_singleton G v _).mpr
        ⟨⟨a, ha⟩, Finset.notMem_erase v s, by rwa [Finset.insert_erase hv]⟩
    have hsubset : convexHull ℝ ({a, b} : Set E) ⊆
        (SimplicialComplex.geometricLink G {v}).space := by
      refine (convexHull_mono ?_).trans
        ((SimplicialComplex.geometricLink G {v}).convexHull_subset_space hmem)
      intro y hy
      rcases hy with rfl | rfl
      · exact ha
      · exact hb
    exact infinite_convexHull_pair hab ((Set.finite_of_encard_le_coe (hlink v hvG)).subset hsubset)
  have hnbr : ∀ v, ({v} : Finset E) ∈ G.faces →
      ∃ a b, a ≠ b ∧ {w | w ≠ v ∧ ({v, w} : Finset E) ∈ G.faces} = {a, b} := by
    intro v hv
    have hsp := geometricLink_space_eq_neighbors_of_card_le G hcardle v
    have hle := hlink v hv
    rw [hsp] at hle
    by_cases hle1 : {w | w ≠ v ∧ ({v, w} : Finset E) ∈ G.faces}.encard ≤ 1
    · exfalso
      obtain ⟨w₀, hNb⟩ : ∃ w₀ : E,
          {w | w ≠ v ∧ ({v, w} : Finset E) ∈ G.faces} ⊆ {w₀} := by
        rcases Set.encard_le_one_iff_eq.mp hle1 with h0 | ⟨w₀, h1⟩
        · exact ⟨v, by rw [h0]; exact empty_subset _⟩
        · exact ⟨w₀, h1.subset⟩
      have hstar : closedStar G v ⊆ convexHull ℝ ({v, w₀} : Set E) := by
        intro y hy
        obtain ⟨s, ⟨hs, hvs⟩, hys⟩ := mem_iUnion₂.mp hy
        have hvs' : v ∈ s := mem_of_mem_convexHull_of_singleton_mem G hv hs hvs
        apply convexHull_mono _ hys
        intro z hz
        by_cases hzv : z = v
        · exact Or.inl hzv
        · have hzs : ({v, z} : Finset E) ∈ G.faces := by
            refine G.down_closed hs (fun u hu => ?_) (by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl
            · exact hvs'
            · exact hz
          exact Or.inr (hNb ⟨hzv, hzs⟩)
      obtain ⟨ρ, hρ, γ, hγcont, hγi, hγmaps, hγ0⟩ := harc v (hvT v hv)
      have hγT : ∀ t : ℝ, |t| < ρ → γ t ∈ G.space := by
        intro t ht
        rw [hGT]
        exact hγmaps (abs_lt.mp ht)
      have hγinj : ∀ t t' : ℝ, |t| < ρ → |t'| < ρ → γ t = γ t' → t = t' :=
        fun t t' ht ht' heq => hγi (abs_lt.mp ht) (abs_lt.mp ht') heq
      obtain ⟨O, hO, hvO, hOstar⟩ : ∃ O : Set E, IsOpen O ∧ v ∈ O ∧
          O ∩ G.space ⊆ closedStar G v := by
        obtain ⟨O, hOn, hOsub⟩ :=
          mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (closedStar_mem_nhdsWithin G v)
        obtain ⟨O', hO'sub, hO', hvO'⟩ := mem_nhds_iff.mp hOn
        exact ⟨O', hO', hvO', fun y hy => hOsub ⟨hO'sub hy.1, hy.2⟩⟩
      have hγO : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ O := by
        have hc : ContinuousAt γ 0 :=
          hγcont.continuousAt (Ioo_mem_nhds (by linarith) hρ)
        exact hc.preimage_mem_nhds (by rw [hγ0]; exact hO.mem_nhds hvO)
      obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp
        (Filter.inter_mem hγO (Ioo_mem_nhds (show -ρ < 0 by linarith) hρ))
      have hseg : ∀ t : ℝ, |t| < δ → γ t ∈ convexHull ℝ ({v, w₀} : Set E) := by
        intro t ht
        have htb : t ∈ Metric.ball (0 : ℝ) δ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero]
          exact ht
        have hmem := hδsub htb
        have htρ : |t| < ρ := abs_lt.mpr hmem.2
        exact hstar (hOstar ⟨hmem.1, hγT t htρ⟩)
      have hsmall : ∀ t : ℝ, |t| ≤ δ / 2 → |t| < δ ∧ |t| < ρ := by
        have hδρ : δ / 2 < ρ := by
          have h1 : (δ / 2 : ℝ) ∈ Metric.ball (0 : ℝ) δ := by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
            linarith
          exact (hδsub h1).2.2
        exact fun t ht => ⟨by linarith, by linarith⟩
      by_cases hw₀ : w₀ = v
      · subst hw₀
        have hγv := hseg (δ / 2) (by rw [abs_of_pos (by positivity)]; linarith)
        rw [Set.pair_eq_singleton, convexHull_singleton, mem_singleton_iff] at hγv
        have := hγinj (δ / 2) 0 (hsmall _ (by rw [abs_of_pos (by positivity)])).2
          (by simpa using hρ) (hγv.trans hγ0.symm)
        linarith
      · obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : E →L[ℝ] ℝ, ℓ (w₀ - v) = 1 := by
          obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℝ (w₀ - v)
            (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw₀))
          refine ⟨‖w₀ - v‖⁻¹ • ℓ, ?_⟩
          have hn : ‖w₀ - v‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw₀)
          simp [hℓ, hn]
        have hsegform : ∀ y ∈ convexHull ℝ ({v, w₀} : Set E),
            0 ≤ ℓ (y - v) ∧ (ℓ (y - v) = 0 → y = v) := by
          intro y hy
          rw [convexHull_pair, segment_eq_image'] at hy
          obtain ⟨θ, hθ, rfl⟩ := hy
          simp only [add_sub_cancel_left, map_smul, hℓ, smul_eq_mul, mul_one]
          exact ⟨hθ.1, fun h0 => by rw [h0, zero_smul, add_zero]⟩
        let f : ℝ → ℝ := fun t => ℓ (γ t - v)
        have hfc : ContinuousOn f (Set.Icc (-(δ / 2)) (δ / 2)) := by
          apply (ℓ.continuous.comp_continuousOn ((hγcont.mono ?_).sub continuousOn_const))
          intro t ht
          obtain ⟨-, htρ⟩ := hsmall t (abs_le.mpr ⟨ht.1, ht.2⟩)
          exact abs_lt.mp htρ
        have hf0 : f 0 = 0 := by simp [f, hγ0]
        have hfpos : ∀ t : ℝ, |t| ≤ δ / 2 → t ≠ 0 → 0 < f t := by
          intro t ht ht0
          obtain ⟨htδ, htρ⟩ := hsmall t ht
          obtain ⟨hnn, heq⟩ := hsegform _ (hseg t htδ)
          rcases eq_or_lt_of_le hnn with hz | hp
          · exact (ht0 (hγinj t 0 htρ (by simpa using hρ) ((heq hz.symm).trans hγ0.symm))).elim
          · exact hp
        have ha := hfpos (-(δ / 2)) (by rw [abs_neg, abs_of_pos (by positivity)])
          (by linarith)
        have hb := hfpos (δ / 2) (by rw [abs_of_pos (by positivity)]) (by linarith)
        have hinjf : ∀ t t' : ℝ, |t| ≤ δ / 2 → |t'| ≤ δ / 2 → f t = f t' → t = t' := by
          intro t t' ht ht' hff
          apply hγinj t t' (hsmall t ht).2 (hsmall t' ht').2
          have hy := hseg t (hsmall t ht).1
          have hy' := hseg t' (hsmall t' ht').1
          rw [convexHull_pair, segment_eq_image'] at hy hy'
          obtain ⟨θ, -, hθ⟩ := hy
          obtain ⟨θ', -, hθ'⟩ := hy'
          have hfθ : f t = θ := by
            simp only [f, ← hθ, add_sub_cancel_left, map_smul, hℓ, smul_eq_mul, mul_one]
          have hfθ' : f t' = θ' := by
            simp only [f, ← hθ', add_sub_cancel_left, map_smul, hℓ, smul_eq_mul, mul_one]
          rw [← hθ, ← hθ', ← hfθ, ← hfθ', hff]
        rcases le_total (f (-(δ / 2))) (f (δ / 2)) with hle | hle
        · have hsub' : Set.Icc (f 0) (f (δ / 2)) ⊆ f '' Set.Icc 0 (δ / 2) :=
            intermediate_value_Icc (by positivity) (hfc.mono fun t ht =>
              ⟨by linarith [ht.1], ht.2⟩)
          obtain ⟨t', ht', hft'⟩ := hsub' ⟨by rw [hf0]; exact ha.le, hle⟩
          have := hinjf t' (-(δ / 2)) (by rw [abs_of_nonneg ht'.1]; exact ht'.2)
            (by rw [abs_neg, abs_of_pos (by positivity)]) hft'
          linarith [ht'.1]
        · have hsub' : Set.Icc (f 0) (f (-(δ / 2))) ⊆ f '' Set.Icc (-(δ / 2)) 0 := by
            have hfc' : ContinuousOn (fun t => f (-t)) (Set.Icc 0 (δ / 2)) :=
              hfc.comp (continuous_neg.continuousOn) fun t ht =>
                ⟨by linarith [ht.2], by linarith [ht.1]⟩
            intro y hy
            obtain ⟨t', ht', hft'⟩ := intermediate_value_Icc (by positivity) hfc'
              (by simpa using hy)
            exact ⟨-t', ⟨by linarith [ht'.2], by linarith [ht'.1]⟩, hft'⟩
          obtain ⟨t', ht', hft'⟩ := hsub' ⟨by rw [hf0]; exact hb.le, hle⟩
          have := hinjf t' (δ / 2) (by rw [abs_of_nonpos ht'.2]; linarith [ht'.1])
            (by rw [abs_of_pos (by positivity)]) hft'
          linarith [ht'.2]
    · have hlt : 1 < {w | w ≠ v ∧ ({v, w} : Finset E) ∈ G.faces}.encard := not_le.mp hle1
      have htwo : {w | w ≠ v ∧ ({v, w} : Finset E) ∈ G.faces}.encard = 2 := by
        apply le_antisymm hle
        exact Order.add_one_le_of_lt hlt
      exact Set.encard_eq_two.mp htwo
  have hG1 : IsCombinatorialManifold 1 G := (isCombinatorialManifold_one_iff G).mpr ⟨hcardle, hnbr⟩
  have : Finite (ConnectedComponents G.space) := finite_connectedComponents_space G
  refine ⟨ConnectedComponents G.space, inferInstance,
    fun c => (connectedComponentComplex G c).space, fun c => ?_,
    pairwise_disjoint_connectedComponentComplex_space G, ?_⟩
  · have : Finite (connectedComponentComplex G c).faces :=
      (connectedComponentComplex_faces_finite G c).to_subtype
    exact isPLSphere_one_of_edgeGraph_connected _ (hG1.connectedComponentComplex c)
      (edgeGraph_connected_of_isConnected_space _
        (isConnected_connectedComponentComplex_space G c))
  · rw [← hGT, iUnion_connectedComponentComplex_space G]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LocalLinePolyhedron.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ModelLineCharts.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open Classical in
theorem IsPLHomeomorphInto.exists_model_circles_of_image_lineCharts
    {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    {u : E3 → M} {P S : Set E3} (hu : IsPLHomeomorphInto 3 u P)
    (hS : IsPolyhedron S) (hSP : S ⊆ P)
    (hcharts : ∀ y ∈ u '' S, ∃ e : OpenPartialHomeomorph M (ℝ × ℝ × ℝ),
      y ∈ e.source ∧ e y = 0 ∧
        ∀ z ∈ e.source, z ∈ u '' S ↔ (e z).2 = 0) :
    ∃ (ι : Type) (_ : Finite ι) (J : ι → Set E3), (∀ i, IsPLSphere 1 (J i)) ∧
      (Pairwise fun i j => Disjoint (J i) (J j)) ∧ S = ⋃ i, J i := by
  apply exists_iUnion_isPLSphere_one_of_local_real_embeddings hS
  · intro x hx
    obtain ⟨e, hxe, -, hline⟩ := hcharts (u x) ⟨x, hx, rfl⟩
    have hpre : u ⁻¹' e.source ∈ 𝓝[P] x :=
      (hu.continuousOn x (hSP hx)).preimage_mem_nhdsWithin
        (e.open_source.mem_nhds hxe)
    obtain ⟨O, hO, hxO, hOsub⟩ := mem_nhdsWithin.mp hpre
    have hmap : MapsTo u (O ∩ S) e.source := fun z hz => hOsub ⟨hz.1, hSP hz.2⟩
    refine ⟨O, fun z => (e (u z)).1, hO, hxO, ?_, ?_⟩
    · exact (e.continuousOn.comp (hu.continuousOn.mono
        (inter_subset_right.trans hSP)) hmap).fst
    · intro z hz w hw hzw
      apply hu.injOn (hSP hz.2) (hSP hw.2)
      apply e.injOn (hmap hz) (hmap hw)
      apply Prod.ext hzw
      rw [(hline _ (hmap hz)).mp ⟨z, hz.2, rfl⟩,
        (hline _ (hmap hw)).mp ⟨w, hw.2, rfl⟩]
  · intro x hx
    obtain ⟨e, hxe, hex, hline⟩ := hcharts (u x) ⟨x, hx, rfl⟩
    let l : ℝ → ℝ × ℝ × ℝ := fun t => (t, 0, 0)
    have hl : Continuous l := by fun_prop
    have hzero : (0 : ℝ × ℝ × ℝ) ∈ e.target := hex ▸ e.map_source hxe
    have hnear : l ⁻¹' e.target ∈ 𝓝 (0 : ℝ) :=
      hl.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hzero)
    obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp hnear
    have hltarget : MapsTo l (Ioo (-r) r) e.target := by
      intro t ht
      apply hrsub
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using abs_lt.mpr ht
    have himage : MapsTo (e.symm ∘ l) (Ioo (-r) r) (u '' S) := by
      intro t ht
      apply (hline _ (e.map_target (hltarget ht))).mpr
      rw [e.right_inv (hltarget ht)]
      rfl
    let g := Function.invFunOn u P
    let γ : ℝ → E3 := g ∘ e.symm ∘ l
    have hgleft : LeftInvOn g u P := hu.injOn.leftInvOn_invFunOn
    have hgright : RightInvOn g u (u '' P) := hu.injOn.bijOn_image.invOn_invFunOn.2
    have hγS : MapsTo γ (Ioo (-r) r) S := by
      intro t ht
      obtain ⟨z, hz, hzt⟩ := himage ht
      change u z = e.symm (l t) at hzt
      change g (e.symm (l t)) ∈ S
      rw [← hzt, hgleft (hSP hz)]
      exact hz
    have hγval : ∀ t ∈ Ioo (-r) r, e (u (γ t)) = l t := by
      intro t ht
      change e (u (g (e.symm (l t)))) = l t
      have htimage : e.symm (l t) ∈ u '' P := image_mono hSP (himage ht)
      rw [hgright htimage, e.right_inv (hltarget ht)]
    have hgcont : ContinuousOn g (u '' P) :=
      fun z hz => (hu.isPLOn_inverse hgleft z hz).continuousWithinAt
    refine ⟨r, hr, γ, ?_, ?_, hγS, ?_⟩
    · exact hgcont.comp
        (e.continuousOn_symm.comp hl.continuousOn hltarget)
        (fun t ht => image_mono hSP (himage ht))
    · intro t ht t' ht' htt'
      have heq := congrArg (fun z => (e (u z)).1) htt'
      simpa only [hγval t ht, hγval t' ht', l] using heq
    · change g (e.symm (l 0)) = x
      have hl0 : l 0 = e (u x) := hex.symm
      rw [hl0, e.left_inv hxe, hgleft (hSP hx)]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ModelLineCharts.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SourceFaceTorusModel.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {U : Set M} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M}

open Classical in
theorem exists_section34SourceFaceTorus_cycle
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd) (s : Section34SimplexIndex 𝒦 3) :
    ∃ (n : ℕ) (v : Fin (n + 3) → Section34VertexIndex 𝒦 𝒦'),
      Function.Injective v ∧ (∀ w, Section34Incident w.1 s.1 ↔ ∃ i, v i = w) ∧
      let C : Fin (n + 3) → Set Ea := fun i =>
        𝒦.complex.space ∩ 𝒦.map ⁻¹' src (.vertexBall (v i))
      (∀ i, IsPLBall 3 (C i)) ∧
      (∀ i j, (SimpleGraph.cycleGraph (n + 3)).Adj i j → IsPLBall 2 (C i ∩ C j)) ∧
      (∀ i j, i ≠ j → ¬(SimpleGraph.cycleGraph (n + 3)).Adj i j →
        Disjoint (C i) (C j)) ∧
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k → C i ∩ C j ∩ C k = ∅) ∧
      (⋃ i, C i) = 𝒦.complex.space ∩
        𝒦.map ⁻¹' section34FaceTorus (fun w => src (.vertexBall w)) s := by
  classical
  obtain ⟨-, hsubdiv, hmap, hcell, -, -, -, -, hcover, -, -, -, -, -, -, -, -, -, -, -, -,
    hvertexEdge, hends, -, -⟩ := id hcut
  choose a b hab he hsplit using hends
  let ends := fun e => (a e, b e)
  have hends' : ∀ e, (e.1 : Set Ea) =
      (((ends e).1).1 : Set Ea) ∪ (((ends e).2).1 : Set Ea) := he
  obtain ⟨n, v, hv, hvinc, hadj⟩ :=
    exists_section34Face_vertex_cycle hsubdiv hmap ends hends' s
  let C : Fin (n + 3) → Set Ea := fun i =>
    𝒦.complex.space ∩ 𝒦.map ⁻¹' src (.vertexBall (v i))
  have hsrcU (l : Section34CutLabelOf 𝒦 𝒦') : src l ⊆ U := by
    rw [← hcover]
    exact subset_iUnion src l
  have hinter (i j : Fin (n + 3)) : C i ∩ C j =
      𝒦.complex.space ∩
        𝒦.map ⁻¹' (src (.vertexBall (v i)) ∩ src (.vertexBall (v j))) := by
    ext x
    exact ⟨fun hx => ⟨hx.1.1, hx.1.2, hx.2.2⟩,
      fun hx => ⟨⟨hx.1, hx.2.1⟩, hx.1, hx.2.2⟩⟩
  refine ⟨n, v, hv, hvinc, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact 𝒦.isPLBall_preimage_of_isPLCellOn (hcell (.vertexBall (v i)))
      (hsrcU (.vertexBall (v i)))
  · intro i j hij
    obtain ⟨e, heij⟩ := (hadj i j hij.ne).mp hij
    have hmeet : src (.vertexBall (v i)) ∩ src (.vertexBall (v j)) =
        src (.splitDisk e) := by
      rcases heij with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · rw [hi, hj]
        exact (hsplit e).symm
      · rw [hi, hj, inter_comm]
        exact (hsplit e).symm
    change IsPLBall 2 (C i ∩ C j)
    rw [hinter, hmeet]
    exact 𝒦.isPLBall_preimage_of_isPLCellOn (hcell (.splitDisk e))
      (hsrcU (.splitDisk e))
  · intro i j hij hnot
    apply disjoint_left.mpr
    intro x hxi hxj
    have hmeet : (src (.vertexBall (v i)) ∩ src (.vertexBall (v j))).Nonempty :=
      ⟨𝒦.map x, hxi.2, hxj.2⟩
    obtain ⟨e, -, heij⟩ := exists_section34Edge_of_vertex_inter_nonempty hcut ends hends'
      (fun heq => hij (hv heq)) hmeet
    exact hnot ((hadj i j hij).mpr ⟨e, heij⟩)
  · intro i j k hij hik hjk
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨⟨hxi, hxj⟩, hxk⟩
    obtain ⟨e, heij, -⟩ := exists_section34Edge_of_vertex_inter_nonempty hcut ends hends'
      (fun heq => hij (hv heq)) ⟨𝒦.map x, hxi.2, hxj.2⟩
    have hxD : 𝒦.map x ∈ src (.splitDisk e) := heij.symm ▸ ⟨hxi.2, hxj.2⟩
    have hsub (l : Fin (n + 3)) (hxl : 𝒦.map x ∈ src (.vertexBall (v l))) :
        v l = a e ∨ v l = b e :=
      eq_or_eq_of_section34VertexIndex_subset e (he e) (hvertexEdge (v l) e ⟨_, hxl, hxD⟩)
    rcases hsub i hxi.2 with hi | hi <;> rcases hsub j hxj.2 with hj | hj <;>
      rcases hsub k hxk.2 with hk | hk
    all_goals first
      | exact hij (hv (hi.trans hj.symm))
      | exact hik (hv (hi.trans hk.symm))
      | exact hjk (hv (hj.trans hk.symm))
  · ext x
    constructor
    · rintro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      refine ⟨hi.1, mem_iUnion₂.mpr
        ⟨⟨(s, v i), (hvinc _).mpr ⟨i, rfl⟩⟩, rfl, hi.2⟩⟩
    · rintro ⟨hxK, hx⟩
      obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hx
      have hia : Section34Incident a.1.2.1 s.1 := by
        rw [← ha]
        exact a.2
      obtain ⟨i, hi⟩ := (hvinc _).mp hia
      exact mem_iUnion.mpr ⟨i, hxK, hi.symm ▸ hxa⟩

theorem isPolyhedron_section34SourceFaceTorus_model
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd) (s : Section34SimplexIndex 𝒦 3) :
    IsPolyhedron (𝒦.complex.space ∩
      𝒦.map ⁻¹' section34FaceTorus (fun w => src (.vertexBall w)) s) := by
  obtain ⟨n, v, -, -, hC, -, -, -, hcover⟩ := exists_section34SourceFaceTorus_cycle hcut s
  rw [← hcover]
  exact IsPolyhedron.iUnion fun i => (hC i).isPolyhedron

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SourceFaceTorusModel.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SourceTetraBuffer.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {U : Set M} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M}

open Classical in
theorem isPLBall_section34SourceTetra_union_faceTorus_model
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (s : Section34SimplexIndex 𝒦 3) (t : Section34SimplexIndex 𝒦 4)
    (hst : Section34Incident s.1 t.1) :
    IsPLBall 3 (𝒦.complex.space ∩ 𝒦.map ⁻¹'
      (src (.tetraBall t) ∪ section34FaceTorus (fun w => src (.vertexBall w)) s)) := by
  classical
  obtain ⟨n, v, hv, hvinc, hC, hnext, hdis, htriple, hcover⟩ :=
    exists_section34SourceFaceTorus_cycle hcut s
  obtain ⟨-, -, -, hcell, -, -, -, -, hcoverU, -, -, hpatch, hedge, -, -, -, -, -, -, -, -,
    -, hends, -, -⟩ := id hcut
  choose a b hab he hsplit using hends
  let ends := fun e => (a e, b e)
  have hends' : ∀ e, (e.1 : Set Ea) =
      (((ends e).1).1 : Set Ea) ∪ (((ends e).2).1 : Set Ea) := he
  let R := 𝒦.complex.space ∩ 𝒦.map ⁻¹' src (.tetraBall t)
  let C : Fin (n + 3) → Set Ea := fun i =>
    𝒦.complex.space ∩ 𝒦.map ⁻¹' src (.vertexBall (v i))
  have hsrcU (l : Section34CutLabelOf 𝒦 𝒦') : src l ⊆ U := by
    rw [← hcoverU]
    exact subset_iUnion src l
  have hvt (i : Fin (n + 3)) : Section34Incident (v i).1 t.1 :=
    ((hvinc _).mpr ⟨i, rfl⟩).trans (convexHull_min hst (convex_convexHull ℝ _))
  have hR : IsPLBall 3 R := 𝒦.isPLBall_preimage_of_isPLCellOn
    (hcell (.tetraBall t)) (hsrcU (.tetraBall t))
  have hCR (i : Fin (n + 3)) : IsPLBall 2 (C i ∩ R) := by
    let p : Section34PatchIndex 𝒦 𝒦' := ⟨(t, v i), hvt i⟩
    have hP := 𝒦.isPLBall_preimage_of_isPLCellOn (hcell (.patch p)) (hsrcU (.patch p))
    have hPset : C i ∩ R = 𝒦.complex.space ∩ 𝒦.map ⁻¹' src (.patch p) := by
      rw [hpatch p]
      ext x
      simp only [C, R, mem_inter_iff, mem_preimage, p]
      tauto
    exact hPset.symm ▸ hP
  have hCC (i j : Fin (n + 3)) (hne : i ≠ j) (hmeet : (C i ∩ C j).Nonempty) :
      IsPLBall 2 (C i ∩ C j) := by
    apply hnext i j
    by_contra hnot
    obtain ⟨x, hxi, hxj⟩ := hmeet
    exact disjoint_left.mp (hdis i j hne hnot) hxi hxj
  have hCRC (i j : Fin (n + 3)) (hne : i ≠ j) (hmeet : (C i ∩ C j).Nonempty) :
      IsPLBall 1 ((C i ∩ R) ∩ C j) := by
    obtain ⟨x, hxi, hxj⟩ := hmeet
    obtain ⟨e, heij, hend⟩ := exists_section34Edge_of_vertex_inter_nonempty hcut ends hends'
      (fun heq => hne (hv heq)) ⟨𝒦.map x, hxi.2, hxj.2⟩
    have het : Section34Incident e.1 t.1 := by
      change (e.1 : Set Ea) ⊆ convexHull ℝ (t.1 : Set Ea)
      rw [hends' e]
      rcases hend with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · rw [← hi, ← hj]
        exact union_subset (hvt i) (hvt j)
      · rw [← hi, ← hj]
        exact union_subset (hvt j) (hvt i)
    let a : Section34EdgeArcIndex 𝒦 𝒦' := ⟨(t, e), het⟩
    have hA := 𝒦.isPLBall_preimage_of_isPLCellOn (hcell (.edgeArc a))
      (hsrcU (.edgeArc a))
    have hAset : (C i ∩ R) ∩ C j = 𝒦.complex.space ∩ 𝒦.map ⁻¹' src (.edgeArc a) := by
      rw [hedge a, heij]
      ext y
      simp only [C, R, mem_inter_iff, mem_preimage, a]
      tauto
    exact hAset.symm ▸ hA
  have hball := 𝒦.isPLBall_union_iUnion_of_disk_intersections hR Finset.univ C
    inter_subset_left (fun i _ => hC i) (fun _ _ => inter_subset_left)
    (fun i _ => hCR i) (fun i _ j _ hne => hCC i j hne)
    (fun i _ j _ hne => hCRC i j hne)
    (fun i _ j _ k _ hij hik hjk => htriple i j k hij hik hjk)
  have hset : R ∪ ⋃ i ∈ (Finset.univ : Finset (Fin (n + 3))), C i =
      𝒦.complex.space ∩ 𝒦.map ⁻¹'
        (src (.tetraBall t) ∪ section34FaceTorus (fun w => src (.vertexBall w)) s) := by
    simp only [Finset.mem_univ, iUnion_true]
    rw [hcover]
    ext x
    simp only [R, mem_union, mem_inter_iff, mem_preimage]
    tauto
  exact hset ▸ hball

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SourceTetraBuffer.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicFaceTorusModel.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U W : Set M₁} {h : M₁ → M₂} {η : M₁ → ℝ} {H : Finset Ea → Set M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea} {f₁ : M₁ → M₂}

open Classical in
theorem exists_section34FaceTorus_intrinsic_model
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hgraph : Section34GraphFrame U W h η H 𝒦 𝒦' src cr f₁)
    (s : Section34SimplexIndex 𝒦 3) :
    ∃ (P : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → M₂),
      IsCombinatorialSolidTorus P ∧ IsPLHomeomorphInto 3 u P ∧
      u '' P = section34FaceTorus (section34VertexBallImage src f₁) s ∧
      u '' frontier P = frontier (section34FaceTorus (section34VertexBallImage src f₁) s) := by
  classical
  obtain ⟨n, v, -, -, hC, hnext, hdis, htriple, hcover⟩ :=
    exists_section34SourceFaceTorus_cycle hcut s
  obtain ⟨-, -, -, -, -, -, -, -, hcoverU, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hfaces⟩ := id hcut
  obtain ⟨t, hst⟩ := hfaces s
  have hbuffer := isPLBall_section34SourceTetra_union_faceTorus_model hcut s t hst
  let C : Fin (n + 3) → Set Ea := fun i =>
    𝒦.complex.space ∩ 𝒦.map ⁻¹' src (.vertexBall (v i))
  have hCB (i : Fin (n + 3)) : C i ⊆ 𝒦.complex.space ∩ 𝒦.map ⁻¹'
      (src (.tetraBall t) ∪ section34FaceTorus (fun w => src (.vertexBall w)) s) := by
    intro x hx
    have hxS : x ∈ 𝒦.complex.space ∩
        𝒦.map ⁻¹' section34FaceTorus (fun w => src (.vertexBall w)) s :=
      hcover ▸ mem_iUnion.mpr ⟨i, hx⟩
    exact ⟨hxS.1, Or.inr hxS.2⟩
  obtain ⟨P, g, hP, hg⟩ := exists_isCombinatorialSolidTorus_model_of_cycle_in_ball
    hbuffer C hC hCB hnext hdis htriple
  rw [hcover] at hg
  let S := section34FaceTorus (fun w => src (.vertexBall w)) s
  have hSN : S ⊆ section34CutNeighborhood src := by
    rintro y hy
    obtain ⟨a, -, hya⟩ := mem_iUnion₂.mp hy
    exact mem_iUnion.mpr ⟨a.1.2, hya⟩
  have hSU : S ⊆ U := by
    rintro y hy
    obtain ⟨a, -, hya⟩ := mem_iUnion₂.mp hy
    rw [← hcoverU]
    exact mem_iUnion.mpr ⟨.vertexBall a.1.2, hya⟩
  have hgK : MapsTo g P 𝒦.complex.space := fun x hx => (hg.bijOn.mapsTo hx).1
  have hgN : MapsTo (𝒦.map ∘ g) P (section34CutNeighborhood src) := fun x hx =>
    hSN (hg.bijOn.mapsTo hx).2
  have hfg := hgraph.2.2.1
  let u := f₁ ∘ 𝒦.map ∘ g
  have huPL : IsPLOn 3 3 u P :=
    IsPLOn.comp_of_mapsTo hfg.isPLOn (𝒦.isPLOn_comp hg.isPiecewiseAffineOn hgK) hgN
  have huinj : InjOn u P := by
    intro x hx y hy hxy
    apply hg.bijOn.injOn hx hy
    apply 𝒦.bijOn.injOn (hgK hx) (hgK hy)
    exact hfg.injOn (hgN hx) (hgN hy) hxy
  have hu : IsPLHomeomorphInto 3 u P :=
    huPL.isPLHomeomorphInto_of_isCompact hP.isPolyhedron.isCompact huinj
  have hκimage : 𝒦.map '' (𝒦.complex.space ∩ 𝒦.map ⁻¹' S) = S := by
    apply Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      exact hx.2
    · intro y hy
      obtain ⟨x, hx, hxy⟩ := 𝒦.bijOn.surjOn (hSU hy)
      exact ⟨x, ⟨hx, by change 𝒦.map x ∈ S; rwa [hxy]⟩, hxy⟩
  have himage : u '' P = section34FaceTorus (section34VertexBallImage src f₁) s := by
    change (f₁ ∘ 𝒦.map ∘ g) '' P = _
    rw [image_comp, image_comp, hg.image_eq, hκimage]
    simp only [S, section34FaceTorus, section34VertexBallImage, image_iUnion]
  refine ⟨P, u, hP, hu, himage, ?_⟩
  rw [hu.image_frontier_of_isCompact hP.isPolyhedron.isCompact, himage]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicFaceTorusModel.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34FaceTorusFrontier.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {f₁ h : M₁ → M₂}
  {H : Finset Ea → Set M₂} {fbl fblBd : Section34SimplexIndex 𝒦 3 → Set M₂}

omit [FiniteDimensional ℝ Ea] in
theorem section34FaceBall_inter_vertexUnion_subset_faceTorus
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd) (s : Section34SimplexIndex 𝒦 3) :
    fbl s ∩ (⋃ w, section34VertexBallImage src f₁ w) ⊆
      section34FaceTorus (section34VertexBallImage src f₁) s := by
  rintro x ⟨hxF, hxN⟩
  obtain ⟨w, hxw⟩ := mem_iUnion.mp hxN
  by_cases hws : Section34Incident w.1 s.1
  · exact mem_section34FaceTorus_iff.mpr ⟨w, hws, hxw⟩
  · have hbad := hinv.2.2.1 s w hws
    exact (show x ∈ (∅ : Set M₂) from hbad ▸ ⟨hxF, hxw⟩).elim

omit [FiniteDimensional ℝ Ea] in
theorem section34Trace_subset_faceTorus
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hf₁ : IsPLHomeomorphInto 3 f₁ (section34CutNeighborhood src))
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd) (s : Section34SimplexIndex 𝒦 3) :
    fblBd s ∩ frontier (⋃ w, section34VertexBallImage src f₁ w) ⊆
      section34FaceTorus (section34VertexBallImage src f₁) s := by
  let N := ⋃ w, section34VertexBallImage src f₁ w
  let T := section34FaceTorus (section34VertexBallImage src f₁) s
  have hTc : IsClosed T := isClosed_section34FaceTorus hcut.2.1
    (fun w => (hcut.isPLCellOn_vertexBallImage hf₁ w).isCompact.isClosed) s
  have hFT : fbl s ∩ N ⊆ T :=
    section34FaceBall_inter_vertexUnion_subset_faceTorus hinv s
  have hsub : frontier N ∩ interior (fbl s) ⊆ T := by
    rintro z ⟨hzN, hzF⟩
    by_contra hzT
    have hO : IsOpen (interior (fbl s) ∩ Tᶜ) := isOpen_interior.inter hTc.isOpen_compl
    obtain ⟨w, hwO, hwN⟩ := mem_closure_iff.mp (frontier_subset_closure hzN)
      _ hO ⟨hzF, hzT⟩
    exact hwO.2 (hFT ⟨interior_subset hwO.1, hwN⟩)
  intro y hy
  obtain ⟨c, -, hyc, hcross⟩ := hinv.2.2.2.2.1 s y hy
  have hcross' : HasPLCrossingAt (c '' (frontier N ∩ c.source))
      (c '' (frontier (fbl s) ∩ c.source)) (c y) := by
    rw [← (hinv.1 s).boundary_eq_frontier]
    exact hcross.symm
  have hcl := HasPLCrossingAt.mem_closure_inter_interior_of_chart hyc hcross'
    (hinv.1 s).isCompact.isClosed
    ((hinv.1 s).subset_closure_interior ((hinv.1 s).boundary_subset hy.1))
  exact closure_minimal hsub hTc hcl

open Classical in
omit [FiniteDimensional ℝ Ea] in
theorem eventually_mem_frontier_vertexUnion_iff_faceTorus
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hf₁ : IsPLHomeomorphInto 3 f₁ (section34CutNeighborhood src))
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd) (s : Section34SimplexIndex 𝒦 3)
    {y : M₂} (hy : y ∈ fbl s ∩ (⋃ w, section34VertexBallImage src f₁ w)) :
    ∀ᶠ z in 𝓝 y, z ∈ frontier (⋃ w, section34VertexBallImage src f₁ w) ↔
      z ∈ frontier (section34FaceTorus (section34VertexBallImage src f₁) s) := by
  let V := section34VertexBallImage src f₁
  let T := section34FaceTorus V s
  have hyimage : y ∈ f₁ '' section34CutNeighborhood src := by
    change y ∈ f₁ '' (⋃ w, src (.vertexBall w))
    rw [image_iUnion]
    exact hy.2
  obtain ⟨O, hO, hyO, hfin⟩ :=
    exists_section34VertexBallImage_finite_neighborhood hcut hf₁ hyimage
  let F : Set (Section34VertexIndex 𝒦 𝒦') :=
    {w | (V w ∩ O).Nonempty ∧ ¬ Section34Incident w.1 s.1}
  have hFfin : F.Finite := hfin.subset fun _ hw => hw.1
  have hclosed : IsClosed (⋃ w ∈ F, V w) := hFfin.isClosed_biUnion fun w _ =>
    (hcut.isPLCellOn_vertexBallImage hf₁ w).isCompact.isClosed
  let W := O ∩ (⋃ w ∈ F, V w)ᶜ
  have hW : IsOpen W := hO.inter hclosed.isOpen_compl
  have hyW : y ∈ W := by
    refine ⟨hyO, ?_⟩
    intro hybad
    obtain ⟨w, hwF, hyw⟩ := mem_iUnion₂.mp hybad
    have hbad := hinv.2.2.1 s w hwF.2
    exact (show y ∈ (∅ : Set M₂) from hbad ▸ ⟨hy.1, hyw⟩).elim
  have heq : (⋃ w, V w) ∩ W = T ∩ W := by
    ext z
    constructor
    · rintro ⟨hzN, hzW⟩
      obtain ⟨w, hzw⟩ := mem_iUnion.mp hzN
      refine ⟨?_, hzW⟩
      by_cases hws : Section34Incident w.1 s.1
      · exact mem_section34FaceTorus_iff.mpr ⟨w, hws, hzw⟩
      · exact (hzW.2 (mem_iUnion₂.mpr ⟨w, ⟨⟨z, hzw, hzW.1⟩, hws⟩, hzw⟩)).elim
    · rintro ⟨hzT, hzW⟩
      obtain ⟨w, -, hzw⟩ := mem_section34FaceTorus_iff.mp hzT
      exact ⟨mem_iUnion.mpr ⟨w, hzw⟩, hzW⟩
  have hfr : frontier (⋃ w, V w) ∩ W = frontier T ∩ W := by
    rw [← frontier_inter_open_inter hW, heq, frontier_inter_open_inter hW]
  filter_upwards [hW.mem_nhds hyW] with z hz
  exact ⟨fun h => (hfr.subset ⟨h, hz⟩).1, fun h => (hfr.symm.subset ⟨h, hz⟩).1⟩

omit [FiniteDimensional ℝ Ea] in
theorem section34Trace_eq_inter_frontier_faceTorus
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hf₁ : IsPLHomeomorphInto 3 f₁ (section34CutNeighborhood src))
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd) (s : Section34SimplexIndex 𝒦 3) :
    fblBd s ∩ frontier (⋃ w, section34VertexBallImage src f₁ w) =
      fblBd s ∩ frontier (section34FaceTorus (section34VertexBallImage src f₁) s) := by
  have hTc := isClosed_section34FaceTorus hcut.2.1
    (fun w => (hcut.isPLCellOn_vertexBallImage hf₁ w).isCompact.isClosed) s
  have hTN : section34FaceTorus (section34VertexBallImage src f₁) s ⊆
      ⋃ w, section34VertexBallImage src f₁ w := by
    intro z hz
    obtain ⟨w, -, hzw⟩ := mem_section34FaceTorus_iff.mp hz
    exact mem_iUnion.mpr ⟨w, hzw⟩
  ext y
  constructor
  · intro hy
    have hyT := section34Trace_subset_faceTorus hcut hf₁ hinv s hy
    have hlocal := eventually_mem_frontier_vertexUnion_iff_faceTorus hcut hf₁ hinv s
      ⟨(hinv.1 s).boundary_subset hy.1, hTN hyT⟩
    exact ⟨hy.1, (Filter.Eventually.self_of_nhds hlocal).mp hy.2⟩
  · intro hy
    have hlocal := eventually_mem_frontier_vertexUnion_iff_faceTorus hcut hf₁ hinv s
      ⟨(hinv.1 s).boundary_subset hy.1, hTN (hTc.frontier_subset hy.2)⟩
    exact ⟨hy.1, (Filter.Eventually.self_of_nhds hlocal).mpr hy.2⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34FaceTorusFrontier.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/RegularFrontierLineChart.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem HasPLCrossingAt.exists_lineChart_of_regular_frontiers {F T : Set E} {x : E}
    (hcross : HasPLCrossingAt (frontier F) (frontier T) x)
    (hFc : IsClosed F) (hTc : IsClosed T)
    (hF : x ∈ closure (interior F)) (hT : x ∈ closure (interior T)) :
    ∃ (U : Set E) (φ : E → ℝ × ℝ × ℝ) (ρ : ℝ), IsOpen U ∧ x ∈ U ∧ 0 < ρ ∧
      IsPLHomeomorphOn φ U (Metric.ball 0 ρ) ∧ φ x = 0 ∧
        ∀ y ∈ U, (y ∈ frontier F ↔ (φ y).2.2 = 0) ∧
          (y ∈ frontier T ↔ (φ y).2.1 = 0) := by
  obtain ⟨U, φ, ρ, α, β, hU, hxU, hρ, hφ, hφx, hα, hβ, hloc⟩ :=
    hcross.exists_coordinateChart
  let N : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ) :=
    { toFun := fun z => (z.1, z.2.2, z.2.1)
      invFun := fun z => (z.1, z.2.2, z.2.1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hNapply : ∀ z, N z = (z.1, z.2.2, z.2.1) := fun _ => rfl
  have hNnorm : ∀ z, ‖N z‖ = ‖z‖ := fun z => by
    simp only [hNapply, Prod.norm_def, max_comm ‖z.2.2‖ ‖z.2.1‖]
  have hNball : (fun z => N z) '' Metric.ball (0 : ℝ × ℝ × ℝ) ρ =
      Metric.ball 0 ρ := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      rw [mem_ball_zero_iff, hNnorm]
      exact mem_ball_zero_iff.mp hz
    · intro z hz
      refine ⟨N z, ?_, N.apply_symm_apply z⟩
      rw [mem_ball_zero_iff, hNnorm]
      exact mem_ball_zero_iff.mp hz
  have hNφ : IsPLHomeomorphOn ((fun z => N z) ∘ φ) U (Metric.ball 0 ρ) := by
    have h := hφ.trans (isPLHomeomorphOn_linearEquiv N Metric.isOpen_ball)
    rwa [hNball] at h
  have hα0 : α = 0 := by
    rcases hα with h | hne
    · exact h
    · exfalso
      refine false_of_frontier_halfPlane hU hxU hNφ
        (by simp only [Function.comp_apply, hφx, map_zero])
        (β := α.comp N.toLinearMap) ?_ ?_ hFc hF
      · simpa [N] using hne
      · intro y hy
        simpa [Function.comp_apply, N] using (hloc y hy).1
  have hβ0 : β = 0 := hβ.resolve_right fun hne =>
    false_of_frontier_halfPlane hU hxU hφ hφx hne
      (fun y hy => (hloc y hy).2) hTc hT
  refine ⟨U, φ, ρ, hU, hxU, hρ, hφ, hφx, fun y hy => ⟨?_, ?_⟩⟩
  · simpa [hα0] using (hloc y hy).1
  · simpa [hβ0] using (hloc y hy).2

theorem HasPLCrossingAt.exists_lineChart_of_regular_frontiers_of_chart
    {M : Type*} [TopologicalSpace M] {c : OpenPartialHomeomorph M E}
    {F T : Set M} {x : M} (hx : x ∈ c.source)
    (hcross : HasPLCrossingAt (c '' (frontier F ∩ c.source))
      (c '' (frontier T ∩ c.source)) (c x))
    (hFc : IsClosed F) (hTc : IsClosed T)
    (hF : x ∈ closure (interior F)) (hT : x ∈ closure (interior T)) :
    ∃ e : OpenPartialHomeomorph M (ℝ × ℝ × ℝ), x ∈ e.source ∧ e x = 0 ∧
      ∀ y ∈ e.source, (y ∈ frontier F ↔ (e y).2.2 = 0) ∧
        (y ∈ frontier T ↔ (e y).2.1 = 0) := by
  have himg (S : Set M) : c.IsImage S (c '' (S ∩ c.source)) := by
    intro z hz
    constructor
    · rintro ⟨w, ⟨hwS, hws⟩, hwz⟩
      exact c.injOn hws hz hwz ▸ hwS
    · intro hzS
      exact ⟨z, ⟨hzS, hz⟩, rfl⟩
  let P := closure (c '' (F ∩ c.source))
  let Q := closure (c '' (T ∩ c.source))
  have hP : c.IsImage F P := by
    simpa only [hFc.closure_eq] using (himg F).closure
  have hQ : c.IsImage T Q := by
    simpa only [hTc.closure_eq] using (himg T).closure
  have hcrossPQ : HasPLCrossingAt (frontier P) (frontier Q) (c x) := by
    refine hcross.congr ?_ ?_
    · filter_upwards [c.open_target.mem_nhds (c.map_source hx)] with z hz
      exact ((himg (frontier F)).symm_apply_mem_iff hz).symm.trans
        (hP.frontier.symm_apply_mem_iff hz)
    · filter_upwards [c.open_target.mem_nhds (c.map_source hx)] with z hz
      exact ((himg (frontier T)).symm_apply_mem_iff hz).symm.trans
        (hQ.frontier.symm_apply_mem_iff hz)
  obtain ⟨U, φ, ρ, hU, hxU, -, hφ, hφx, hloc⟩ :=
    hcrossPQ.exists_lineChart_of_regular_frontiers isClosed_closure isClosed_closure
      ((hP.interior.closure hx).mpr hF) ((hQ.interior.closure hx).mpr hT)
  let e := c.trans (hφ.toOpenPartialHomeomorph hU Metric.isOpen_ball)
  refine ⟨e, ⟨hx, hxU⟩, hφx, ?_⟩
  intro y hy
  exact ⟨(hP.frontier hy.1).symm.trans ((hloc (c y) hy.2).1),
    (hQ.frontier hy.1).symm.trans ((hloc (c y) hy.2).2)⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/RegularFrontierLineChart.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PolyhedralSphereImage.lean ======
section


open Set Topology
open scoped Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem exists_maximalAtlas_chart_eventuallyEq_of_mem_atlas
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {e c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    (hc : c ∈ (plGroupoid n).maximalAtlas M) {y : M}
    (hye : y ∈ e.source) (hyc : y ∈ c.source) :
    ∃ d : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)),
      d ∈ (plGroupoid n).maximalAtlas M ∧ y ∈ d.source ∧ d y = e y ∧
      (⇑d =ᶠ[𝓝 y] e) ∧ (⇑d.symm =ᶠ[𝓝 (e y)] e.symm) := by
  let τ := c.symm ≫ₕ e
  have hτ : τ ∈ plGroupoid n := (hc e he).1
  let d := c ≫ₕ τ
  refine ⟨d, ?_, ?_, ?_, ?_, ?_⟩
  · intro e' he'
    constructor
    · simpa only [d, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.trans_assoc] using
        (plGroupoid n).trans ((plGroupoid n).symm hτ) (hc e' he').1
    · simpa only [d, OpenPartialHomeomorph.trans_assoc] using
        (plGroupoid n).trans (hc e' he').2 hτ
  · change y ∈ c.source ∩ c ⁻¹' τ.source
    refine ⟨hyc, ?_⟩
    change c y ∈ c.target ∩ c.symm ⁻¹' e.source
    exact ⟨c.map_source hyc, by rw [mem_preimage, c.left_inv hyc]; exact hye⟩
  · change e (c.symm (c y)) = e y
    rw [c.left_inv hyc]
  · filter_upwards [c.eventually_left_inverse hyc] with z hz
    change e (c.symm (c z)) = e z
    rw [hz]
  · have hcN : c.source ∈ 𝓝 (e.symm (e y)) := by
      rw [e.left_inv hye]
      exact c.open_source.mem_nhds hyc
    have hN := (e.continuousAt_symm (e.map_source hye)).preimage_mem_nhds hcN
    filter_upwards [hN] with z hz
    change c.symm (c (e.symm z)) = e.symm z
    exact c.left_inv hz

private theorem isPiecewiseAffineWithinAt_chart_symm_of_maximalAtlas
    {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    {g : M → E3} {S : Set M} {y : M} (hg : IsPLWithinAt 3 3 g S y)
    {e c : OpenPartialHomeomorph M E3} (he : e ∈ atlas E3 M)
    (hc : c ∈ (plGroupoid 3).maximalAtlas M) (hye : y ∈ e.source)
    (hyc : y ∈ c.source) :
    IsPiecewiseAffineWithinAt (g ∘ e.symm) (e.target ∩ e.symm ⁻¹' S) (e y) := by
  obtain ⟨d, hd, hyd, hdy, -, hinv⟩ :=
    exists_maximalAtlas_chart_eventuallyEq_of_mem_atlas he hc hye hyc
  have hgcoord := hg.prop
  change IsPiecewiseAffineWithinAt (g ∘ (chartAt E3 y).symm)
    ((chartAt E3 y).symm ⁻¹' S) (chartAt E3 y y) at hgcoord
  have hcoord : IsPiecewiseAffineWithinAt (g ∘ d.symm) (d.symm ⁻¹' S) (d y) :=
    (piecewiseAffineProperty_localInvariantProp.liftPropWithinAt_indep_chart_source_aux
      g hd hyd).mp hgcoord
  rw [hdy] at hcoord
  have hsets : (d.symm ⁻¹' S : Set E3) =ᶠ[𝓝 (e y)]
      (e.target ∩ e.symm ⁻¹' S : Set E3) := by
    filter_upwards [hinv, e.open_target.mem_nhds (e.map_source hye)] with z hz hzt
    change (d.symm z ∈ S) = (z ∈ e.target ∧ e.symm z ∈ S)
    apply propext
    rw [hz]
    exact ⟨fun h => ⟨hzt, h⟩, fun h => h.2⟩
  have hfun : (g ∘ d.symm) =ᶠ[𝓝 (e y)] (g ∘ e.symm) := by
    filter_upwards [hinv] with z hz
    exact congrArg g hz
  exact (piecewiseAffineProperty_localInvariantProp.congr_set_fun hsets hfun).mp hcoord

theorem IsPLSphere.isPolyhedralSphere_image_of_maximalAtlas_cover
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
    {m : ℕ} {J P : Set E3} {u : E3 → M} (hJ : IsPLSphere m J)
    (hu : IsPLHomeomorphInto 3 u P) (hJP : J ⊆ P)
    (hcharts : ∀ y ∈ u '' J, ∃ c : OpenPartialHomeomorph M E3,
      c ∈ (plGroupoid 3).maximalAtlas M ∧ y ∈ c.source) :
    IsPolyhedralSphere (n := 3) m (u '' J) := by
  classical
  have huPL : IsPLOn 3 3 u J := hu.isPLOn.mono_of_isPolyhedron hJ.isPolyhedron hJP
  have huJ : IsPLHomeomorphInto 3 u J :=
    huPL.isPLHomeomorphInto_of_isCompact hJ.isPolyhedron.isCompact (hu.injOn.mono hJP)
  have hinv := huJ.isPLOn_inverse huJ.injOn.leftInvOn_invFunOn
  obtain ⟨K, hKfin, hKJ⟩ := hJ.isPolyhedron.exists_simplicialComplex
  let T : PLPieceIn E3 3 M (u '' J) :=
    { complex := K
      finite_faces := hKfin
      map := u
      bijOn := by rw [hKJ]; exact huJ.injOn.bijOn_image
      continuousOn := hKJ.symm ▸ huJ.continuousOn
      isPiecewiseAffineOn_chart := fun e he => by
        rw [hKJ]
        apply isPLOn_iff_isPiecewiseAffineOn.mp
        intro x hx
        obtain ⟨c, hc, huc⟩ := hcharts (u x) ⟨x, hx.1, rfl⟩
        obtain ⟨d, hd, hud, -, hde, -⟩ :=
          exists_maximalAtlas_chart_eventuallyEq_of_mem_atlas he hc hx.2 huc
        have hePL : IsPLAt 3 3 e (u x) :=
          piecewiseAffineProperty_localInvariantProp.liftPropAt_congr_of_eventuallyEq
            (isPLAt_of_mem_maximalAtlas hd hud) hde.symm
        have hN : J ∩ u ⁻¹' e.source ∈ 𝓝[J] x :=
          Filter.inter_mem self_mem_nhdsWithin
            ((huJ.continuousOn x hx.1).preimage_mem_nhdsWithin (e.open_source.mem_nhds hx.2))
        exact hePL.comp_isPLWithinAt
          (IsPLWithinAt.mono_of_mem_nhdsWithin (huPL x hx.1) inter_subset_left hN)
      isPiecewiseAffineOn_chart_symm := fun e he => by
        rw [hKJ]
        intro z hz
        obtain ⟨c, hc, hyc⟩ := hcharts (e.symm z) hz.2
        have hcoord := isPiecewiseAffineWithinAt_chart_symm_of_maximalAtlas
          (hinv (e.symm z) hz.2) he hc (e.map_target hz.1) hyc
        rwa [e.right_inv hz.1] at hcoord }
  exact isPolyhedralSphere_of_pieceIn T (hKJ.symm ▸ hJ)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PolyhedralSphereImage.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicTraceCircles.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace E3 M₁]
  [MetricSpace M₂] [ChartedSpace E3 M₂]
  {U W : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {f₁ h : M₁ → M₂}
  {η : M₁ → ℝ} {H : Finset Ea → Set M₂} {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea}
  {fbl fblBd : Section34SimplexIndex 𝒦 3 → Set M₂}

omit [FiniteDimensional ℝ Ea] in
theorem exists_finite_section34Trace_model_circles
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hf₁ : IsPLHomeomorphInto 3 f₁ (section34CutNeighborhood src))
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (s : Section34SimplexIndex 𝒦 3) {P : Set E3} {u : E3 → M₂}
    (hP : IsCombinatorialSolidTorus P) (hu : IsPLHomeomorphInto 3 u P)
    (himage : u '' P = section34FaceTorus (section34VertexBallImage src f₁) s)
    (hfront : u '' frontier P =
      frontier (section34FaceTorus (section34VertexBallImage src f₁) s)) :
    ∃ (ι : Type) (_ : Finite ι) (J : ι → Set E3),
      (∀ i, IsPLSphere 1 (J i)) ∧ (Pairwise fun i j => Disjoint (J i) (J j)) ∧
      frontier P ∩ u ⁻¹' fblBd s = ⋃ i, J i ∧
      (∀ i, IsPolyhedralSphere (n := 3) 1 (u '' J i)) ∧
      (Pairwise fun i j => Disjoint (u '' J i) (u '' J j)) ∧
      fblBd s ∩ frontier (⋃ w, section34VertexBallImage src f₁ w) = ⋃ i, u '' J i ∧
      fblBd s ∩ frontier
        (section34FaceTorus (section34VertexBallImage src f₁) s) = ⋃ i, u '' J i := by
  let S := frontier P ∩ u ⁻¹' fblBd s
  let T := section34FaceTorus (section34VertexBallImage src f₁) s
  let N := ⋃ w, section34VertexBallImage src f₁ w
  have hSP : S ⊆ P := inter_subset_left.trans hP.isPolyhedron.isClosed.frontier_subset
  have hS : IsPolyhedron S := (hinv.1 s).isPolyhedron_inter_preimage_boundary hu
    hP.isPolyhedron.frontier hP.isPolyhedron.isClosed.frontier_subset
  have hTc : IsClosed T := by
    change IsClosed (section34FaceTorus (section34VertexBallImage src f₁) s)
    rw [← himage]
    exact (hP.isPolyhedron.isCompact.image_of_continuousOn hu.continuousOn).isClosed
  have hTN : T ⊆ N := by
    intro z hz
    obtain ⟨w, -, hzw⟩ := mem_section34FaceTorus_iff.mp hz
    exact mem_iUnion.mpr ⟨w, hzw⟩
  have hSN : u '' S = fblBd s ∩ frontier N := by
    change u '' (frontier P ∩ u ⁻¹' fblBd s) = _
    rw [image_inter_preimage, hfront, inter_comm]
    exact (section34Trace_eq_inter_frontier_faceTorus hcut hf₁ hinv s).symm
  have hST : u '' S = fblBd s ∩ frontier T := by
    change u '' (frontier P ∩ u ⁻¹' fblBd s) = _
    rw [image_inter_preimage, hfront, inter_comm]
  have hcharts : ∀ y ∈ u '' S, ∃ e : OpenPartialHomeomorph M₂ (ℝ × ℝ × ℝ),
      y ∈ e.source ∧ e y = 0 ∧ ∀ z ∈ e.source, z ∈ u '' S ↔ (e z).2 = 0 := by
    intro y hy
    have hyN : y ∈ fblBd s ∩ frontier N := hSN ▸ hy
    have hyT : y ∈ fblBd s ∩ frontier T := hST ▸ hy
    obtain ⟨c, -, hyc, hcross⟩ := hinv.2.2.2.2.1 s y hyN
    have hyFT : y ∈ fbl s ∩ N :=
      ⟨(hinv.1 s).boundary_subset hyT.1, hTN (hTc.frontier_subset hyT.2)⟩
    have hlocal := eventually_mem_frontier_vertexUnion_iff_faceTorus hcut hf₁ hinv s hyFT
    have himg (A : Set M₂) : c.IsImage A (c '' (A ∩ c.source)) := by
      intro z hz
      constructor
      · rintro ⟨w, ⟨hwA, hwc⟩, hwz⟩
        exact c.injOn hwc hz hwz ▸ hwA
      · intro hzA
        exact ⟨z, ⟨hzA, hz⟩, rfl⟩
    have hcrossT : HasPLCrossingAt (c '' (frontier (fbl s) ∩ c.source))
        (c '' (frontier T ∩ c.source)) (c y) := by
      rw [← (hinv.1 s).boundary_eq_frontier]
      refine hcross.congr (Filter.Eventually.of_forall fun _ => Iff.rfl) ?_
      have htend := (c.continuousAt_symm (c.map_source hyc)).tendsto
      have hevent : ∀ᶠ z in 𝓝 (c y), c.symm z ∈ frontier N ↔
          c.symm z ∈ frontier T := by
        exact htend.eventually (show ∀ᶠ z in 𝓝 (c.symm (c y)),
          z ∈ frontier N ↔ z ∈ frontier T from by rwa [c.left_inv hyc])
      filter_upwards [c.open_target.mem_nhds (c.map_source hyc), hevent] with z hzt hz
      exact ((himg (frontier N)).symm_apply_mem_iff hzt).symm.trans
        (hz.trans ((himg (frontier T)).symm_apply_mem_iff hzt))
    have hyregT : y ∈ closure (interior T) := by
      obtain ⟨w, hws, hyw⟩ := mem_section34FaceTorus_iff.mp (hTc.frontier_subset hyT.2)
      have hVT : section34VertexBallImage src f₁ w ⊆ T := fun z hz =>
        mem_section34FaceTorus_iff.mpr ⟨w, hws, hz⟩
      exact closure_mono (interior_mono hVT)
        ((hcut.isPLCellOn_vertexBallImage hf₁ w).subset_closure_interior hyw)
    obtain ⟨e, hye, hey, hline⟩ :=
      HasPLCrossingAt.exists_lineChart_of_regular_frontiers_of_chart hyc hcrossT
        (hinv.1 s).isCompact.isClosed hTc
        ((hinv.1 s).subset_closure_interior ((hinv.1 s).boundary_subset hyT.1)) hyregT
    refine ⟨e, hye, hey, fun z hz => ?_⟩
    rw [hST, mem_inter_iff, (hinv.1 s).boundary_eq_frontier,
      (hline z hz).1, (hline z hz).2]
    exact ⟨fun h => Prod.ext h.2 h.1, fun h =>
      ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩⟩
  obtain ⟨ι, hι, J, hJ, hdis, hcover⟩ :=
    hu.exists_model_circles_of_image_lineCharts hS hSP hcharts
  have hJS : ∀ i, J i ⊆ S := fun i => hcover.symm ▸ subset_iUnion J i
  have hJP : ∀ i, J i ⊆ P := fun i => (hJS i).trans hSP
  have hactual : ∀ i, IsPolyhedralSphere (n := 3) 1 (u '' J i) := by
    intro i
    apply (hJ i).isPolyhedralSphere_image_of_maximalAtlas_cover hu (hJP i)
    intro y hy
    have hyN : y ∈ fblBd s ∩ frontier N := hSN ▸ image_mono (hJS i) hy
    obtain ⟨c, hc, hyc, -⟩ := hinv.2.2.2.2.1 s y hyN
    exact ⟨c, hc, hyc⟩
  have hactualdis : Pairwise fun i j => Disjoint (u '' J i) (u '' J j) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro y ⟨x, hxi, hxy⟩ ⟨z, hzj, hzy⟩
    have hxz : x = z := hu.injOn (hJP i hxi) (hJP j hzj) (hxy.trans hzy.symm)
    exact disjoint_left.mp (hdis hij) hxi (hxz.symm ▸ hzj)
  have himagecover : u '' S = ⋃ i, u '' J i := by rw [hcover, image_iUnion]
  exact ⟨ι, hι, J, hJ, hdis, hcover, hactual, hactualdis,
    hSN.symm.trans himagecover, hST.symm.trans himagecover⟩

theorem exists_finite_section34Trace_circles_of_crossings
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hgraph : Section34GraphFrame U W h η H 𝒦 𝒦' src cr f₁)
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd) (s : Section34SimplexIndex 𝒦 3) :
    ∃ (ι : Type) (_ : Finite ι) (J : ι → Set M₂),
      (∀ i, IsPolyhedralSphere (n := 3) 1 (J i)) ∧
      (Pairwise fun i j => Disjoint (J i) (J j)) ∧
      fblBd s ∩ frontier (⋃ w, section34VertexBallImage src f₁ w) = ⋃ i, J i ∧
      fblBd s ∩ frontier
        (section34FaceTorus (section34VertexBallImage src f₁) s) = ⋃ i, J i := by
  obtain ⟨P, u, hP, hu, himage, hfront⟩ :=
    exists_section34FaceTorus_intrinsic_model hcut hgraph s
  obtain ⟨ι, hι, J, -, -, -, hJ, hdis, hN, hT⟩ :=
    exists_finite_section34Trace_model_circles hcut hgraph.2.2.1 hinv s hP hu himage hfront
  exact ⟨ι, hι, fun i => u '' J i, hJ, hdis, hN, hT⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicTraceCircles.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicTraceCrossing.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem eventually_polyhedral_trace_eq_circle
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
    {ι : Type*} [Finite ι] {F : ι → Set M}
    (hF : ∀ i, IsPolyhedralSphere (n := 3) 1 (F i))
    (hdis : Pairwise fun i j => Disjoint (F i) (F j))
    {J : Set M} (hJ : IsPolyhedralSphere (n := 3) 1 J)
    (hJU : J ⊆ ⋃ i, F i) {x : M} (hx : x ∈ J) :
    ∀ᶠ y in 𝓝 x, y ∈ ⋃ i, F i ↔ y ∈ J := by
  have hpair : (range F).PairwiseDisjoint id := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact hdis (fun hij => hne (congrArg F hij))
  have hmem : J ∈ range F :=
    (setOf_isPolyhedralSphere_one_subset_sUnion_eq (finite_range F)
      (by rintro _ ⟨i, rfl⟩; exact hF i) hpair).subset
        ⟨hJ, by simpa only [sUnion_range] using hJU⟩
  obtain ⟨k, hk⟩ := hmem
  let O := (⋃ i ∈ {i | i ≠ k}, F i)ᶜ
  have hO : IsOpen O :=
    ((Set.toFinite _).isClosed_biUnion fun i _ => (hF i).isCompact.isClosed).isOpen_compl
  have hxO : x ∈ O := by
    intro hbad
    obtain ⟨i, hik, hxi⟩ := mem_iUnion₂.mp hbad
    exact disjoint_left.mp (hdis hik) hxi (hk.symm ▸ hx)
  filter_upwards [hO.mem_nhds hxO] with y hyO
  constructor
  · intro hy
    obtain ⟨i, hyi⟩ := mem_iUnion.mp hy
    by_cases hik : i = k
    · exact hk ▸ hik ▸ hyi
    · exact (hyO (mem_iUnion₂.mpr ⟨i, hik, hyi⟩)).elim
  · intro hy
    exact mem_iUnion.mpr ⟨k, hk.symm ▸ hy⟩

theorem OpenPartialHomeomorph.eventually_mem_image_inter_source_of_eventually
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (c : OpenPartialHomeomorph M N) {A B : Set M} {x : M} (hxc : x ∈ c.source)
    (hlocal : ∀ᶠ y in 𝓝 x, y ∈ A ↔ y ∈ B) :
    ∀ᶠ z in 𝓝 (c x), z ∈ c '' (A ∩ c.source) ↔ z ∈ c '' (B ∩ c.source) := by
  have htarget : c x ∈ c.target := c.map_source hxc
  have hloc := (c.continuousAt_symm htarget).tendsto.eventually
    (show ∀ᶠ y in 𝓝 (c.symm (c x)), y ∈ A ↔ y ∈ B from by rwa [c.left_inv hxc])
  filter_upwards [hloc, c.open_target.mem_nhds htarget] with z hz hzt
  have hmem (Q : Set M) : z ∈ c '' (Q ∩ c.source) ↔ c.symm z ∈ Q := by
    constructor
    · rintro ⟨y, hy, hyz⟩
      rw [← hyz, c.left_inv hy.2]
      exact hy.1
    · intro hy
      exact ⟨c.symm z, ⟨hy, c.map_target hzt⟩, c.right_inv hzt⟩
  exact (hmem A).trans (hz.trans (hmem B).symm)

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace E3 M₁]
  [MetricSpace M₂] [ChartedSpace E3 M₂]
  {U W : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {f₁ h : M₁ → M₂}
  {η : M₁ → ℝ} {H : Finset Ea → Set M₂} {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea}
  {fbl fblBd : Section34SimplexIndex 𝒦 3 → Set M₂}

theorem Section34FaceBallInvariants.curve_crossing_trace_circle_in_chart
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hgraph : Section34GraphFrame U W h η H 𝒦 𝒦' src cr f₁)
    (s : Section34SimplexIndex 𝒦 3) {J : Set M₂}
    (hJ : IsPolyhedralSphere (n := 3) 1 J)
    (hJT : J ⊆ fblBd s ∩ frontier (⋃ w, section34VertexBallImage src f₁ w))
    (e : Section34EdgeIndex 𝒦 𝒦') {x : M₂}
    (hx : x ∈ J ∩ section34SplitDiskImage srcBd f₁ e) :
    ∃ c ∈ (plGroupoid 3).maximalAtlas M₂, x ∈ c.source ∧
      HasPLCurveCrossingOnAt
        (c '' (frontier (⋃ w, section34VertexBallImage src f₁ w) ∩ c.source))
        (c '' (J ∩ c.source)) (c '' (section34SplitDiskImage srcBd f₁ e ∩ c.source)) (c x) := by
  obtain ⟨ι, hι, F, hF, hdis, htrace, -⟩ :=
    exists_finite_section34Trace_circles_of_crossings hcut hgraph hinv s
  have : Finite ι := hι
  have hloc := eventually_polyhedral_trace_eq_circle hF hdis hJ (hJT.trans htrace.subset) hx.1
  rw [← htrace] at hloc
  obtain ⟨-, -, -, -, -, hc, -⟩ := id hinv
  obtain ⟨c, hc, hxc, hcross⟩ := hc s e x ⟨(hJT hx.1).1, hx.2⟩
  refine ⟨c, hc, hxc, hcross.congr (Filter.Eventually.of_forall fun _ => Iff.rfl) ?_
    (Filter.Eventually.of_forall fun _ => Iff.rfl)⟩
  exact OpenPartialHomeomorph.eventually_mem_image_inter_source_of_eventually c hxc hloc

theorem Section34FaceBallInvariants.curve_crossing_face_torus_in_chart
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hgraph : Section34GraphFrame U W h η H 𝒦 𝒦' src cr f₁)
    (s : Section34SimplexIndex 𝒦 3) {J : Set M₂}
    (hJ : IsPolyhedralSphere (n := 3) 1 J)
    (hJT : J ⊆ fblBd s ∩ frontier (⋃ w, section34VertexBallImage src f₁ w))
    (e : Section34EdgeIndex 𝒦 𝒦') {x : M₂}
    (hx : x ∈ J ∩ section34SplitDiskImage srcBd f₁ e) :
    ∃ c ∈ (plGroupoid 3).maximalAtlas M₂, x ∈ c.source ∧
      HasPLCurveCrossingOnAt
        (c '' (frontier (section34FaceTorus (section34VertexBallImage src f₁) s) ∩ c.source))
        (c '' (J ∩ c.source)) (c '' (section34SplitDiskImage srcBd f₁ e ∩ c.source)) (c x) := by
  obtain ⟨c, hc, hxc, hcross⟩ :=
    hinv.curve_crossing_trace_circle_in_chart hcut hgraph s hJ hJT e hx
  have hT := section34Trace_subset_faceTorus hcut hgraph.2.2.1 hinv s (hJT hx.1)
  have hN : x ∈ ⋃ w, section34VertexBallImage src f₁ w := by
    obtain ⟨w, -, hxw⟩ := mem_section34FaceTorus_iff.mp hT
    exact mem_iUnion.mpr ⟨w, hxw⟩
  have hlocal := eventually_mem_frontier_vertexUnion_iff_faceTorus hcut hgraph.2.2.1 hinv s
    ⟨(hinv.1 s).boundary_subset (hJT hx.1).1, hN⟩
  exact ⟨c, hc, hxc, hcross.congr
    (OpenPartialHomeomorph.eventually_mem_image_inter_source_of_eventually c hxc hlocal)
    (Filter.Eventually.of_forall fun _ => Iff.rfl)
    (Filter.Eventually.of_forall fun _ => Iff.rfl)⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicTraceCrossing.lean ======
