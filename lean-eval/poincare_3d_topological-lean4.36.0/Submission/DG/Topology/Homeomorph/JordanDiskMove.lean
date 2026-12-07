-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PlanarJordan/ArcFamilyDrawing.lean, DifferentialGeometry/Topology/PlanarJordan/GraphSubdivision.lean, DifferentialGeometry/Topology/PlanarJordan/GraphStraightening.lean, DifferentialGeometry/Topology/PlanarJordan/GraphApproximation.lean, DifferentialGeometry/Topology/Homeomorph/JordanDiskMove.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.External.Schoenflies.Graph.Drawing
import Submission.DG.External.Schoenflies.ArcComplementPrep
import Submission.DG.External.Schoenflies.Subarc
import Submission.DG.Topology.PlanarJordan.ArcFamilyStraightening
import Submission.DG.Topology.PlanarJordan.VertexNeighborhood
import Submission.DG.Topology.PiecewiseLinear.PlanarDiskMove

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/ArcFamilyDrawing.lean ======
section


open Set
open scoped Graph

namespace Graph

def curveGraph {α β : Type*} (f : β → ℝ → α) (W : Set α) : Graph α β where
  vertexSet := W ∪ range (fun d => f d 0) ∪ range (fun d => f d 1)
  edgeSet := univ
  IsLink d x y := (x = f d 0 ∧ y = f d 1) ∨ (x = f d 1 ∧ y = f d 0)
  isLink_symm := by
    intro d _
    exact ⟨fun _ _ h => h.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro d x y v w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    all_goals simp
  edge_mem_iff_exists_isLink := fun d => ⟨fun _ => ⟨f d 0, f d 1, Or.inl ⟨rfl, rfl⟩⟩,
    fun _ => mem_univ _⟩
  left_mem_of_isLink := by
    rintro d x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl (Or.inr (mem_range_self d))
    · exact Or.inr (mem_range_self d)

theorem finite_curveGraph {α β : Type*} [_root_.Finite β]
    (f : β → ℝ → α) {W : Set α} (hW : W.Finite) : (curveGraph f W).Finite :=
  ⟨(hW.union (finite_range _)).union (finite_range _), finite_univ⟩

open Schoenflies in
theorem isDrawing_curveGraph {β : Type*} {f : β → ℝ → Plane} {W : Set Plane}
    (hf : ∀ d, ContinuousOn (f d) unitInterval) (hi : ∀ d, InjOn (f d) unitInterval)
    (hW : ∀ d, edgeArc f d ∩ W ⊆ {f d 0, f d 1})
    (hmeet : Pairwise fun d j => edgeArc f d ∩ edgeArc f j ⊆ {f d 0, f d 1}) :
    IsDrawing (curveGraph f W) f := by
  have hlink (d : β) : (curveGraph f W).IsLink d (f d 0) (f d 1) := Or.inl ⟨rfl, rfl⟩
  have hvertex (d : β) {v : Plane} (hv : v ∈ V(curveGraph f W))
      (hvd : v ∈ edgeArc f d) : v = f d 0 ∨ v = f d 1 := by
    rcases hv with (hv | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · exact hW d ⟨hvd, hv⟩
    · by_cases hj : d = j
      · subst j
        exact Or.inl rfl
      exact hmeet hj ⟨hvd, mem_image_of_mem (f j) zero_mem_I⟩
    · by_cases hj : d = j
      · subst j
        exact Or.inr rfl
      exact hmeet hj ⟨hvd, mem_image_of_mem (f j) one_mem_I⟩
  refine ⟨fun {d} _ => ⟨hf d, hi d, hlink d⟩, ?_, ?_⟩
  · intro d x y v hxy hv hvd
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hvertex d hv hvd
    · exact (hvertex d hv hvd).symm
  · intro d j _ _ hdj p hpd hpj
    have hpdends := hmeet hdj ⟨hpd, hpj⟩
    have hpjends := hmeet (Ne.symm hdj) ⟨hpj, hpd⟩
    refine ⟨?_, ?_, ?_⟩
    · rcases hpdends with rfl | rfl
      · exact (hlink d).left_mem
      · exact (hlink d).right_mem
    · exact hpdends.elim (fun heq => heq ▸ (hlink d).inc_left)
        (fun heq => heq ▸ (hlink d).inc_right)
    · exact hpjends.elim (fun heq => heq ▸ (hlink j).inc_left)
        (fun heq => heq ▸ (hlink j).inc_right)

end Graph
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/ArcFamilyDrawing.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/GraphSubdivision.lean ======
section


open Set Schoenflies
open scoped Graph

namespace Graph

noncomputable def subdivisionDrawing {β : Type*} (G : Graph Plane β) (drawing : β → ℝ → Plane)
    (n : E(G) → ℕ) (d : Σ e : E(G), Fin (n e)) : ℝ → Plane :=
  subarc (drawing d.1) (sample (n d.1) d.2) (sample (n d.1) (d.2 + 1))

theorem edgeArc_subdivisionDrawing {β : Type*} {G : Graph Plane β}
    {drawing : β → ℝ → Plane} {n : E(G) → ℕ} (d : Σ e : E(G), Fin (n e)) :
    edgeArc (subdivisionDrawing G drawing n) d =
      drawing d.1 '' Icc (sample (n d.1) d.2) (sample (n d.1) (d.2 + 1)) := by
  rw [edgeArc, subdivisionDrawing, subarc_image, uIcc_of_le (sample_mono (Nat.le_succ _))]

theorem edgeArc_subdivisionDrawing_subset {β : Type*} {G : Graph Plane β}
    {drawing : β → ℝ → Plane} {n : E(G) → ℕ} (d : Σ e : E(G), Fin (n e)) :
    edgeArc (subdivisionDrawing G drawing n) d ⊆ edgeArc drawing d.1 := by
  rw [edgeArc_subdivisionDrawing]
  exact image_mono (Icc_sample_subset_I (Nat.succ_le_of_lt d.2.isLt))

theorem edgeArc_eq_iUnion_subdivisionDrawing {β : Type*} {G : Graph Plane β}
    {drawing : β → ℝ → Plane} {n : E(G) → ℕ} (hn : ∀ d, 0 < n d) (d : E(G)) :
    edgeArc drawing d = ⋃ i : Fin (n d), edgeArc (subdivisionDrawing G drawing n) ⟨d, i⟩ := by
  apply Subset.antisymm
  · rintro x ⟨t, ht, rfl⟩
    obtain ⟨i, hi, hit⟩ := exists_mem_Icc_sample (hn d) ht
    apply mem_iUnion.mpr
    refine ⟨⟨i, hi⟩, ?_⟩
    rw [edgeArc_subdivisionDrawing]
    exact mem_image_of_mem (drawing d) hit
  · exact iUnion_subset fun i => edgeArc_subdivisionDrawing_subset ⟨d, i⟩

theorem IsDrawing.subdivision {β : Type*} {G : Graph Plane β}
    {drawing : β → ℝ → Plane} (h : IsDrawing G drawing) (n : E(G) → ℕ) :
    IsDrawing (curveGraph (subdivisionDrawing G drawing n) V(G))
      (subdivisionDrawing G drawing n) := by
  let f := subdivisionDrawing G drawing n
  have hleft (d : Σ e : E(G), Fin (n e)) : sample (n d.1) d.2 ∈ unitInterval :=
    sample_mem_I d.2.isLt.le
  have hright (d : Σ e : E(G), Fin (n e)) : sample (n d.1) (d.2 + 1) ∈ unitInterval :=
    sample_mem_I (Nat.succ_le_of_lt d.2.isLt)
  have hV (d : Σ e : E(G), Fin (n e)) : edgeArc f d ∩ V(G) ⊆ {f d 0, f d 1} := by
    rintro x ⟨hx, hxV⟩
    rw [edgeArc_subdivisionDrawing] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    have htI := Icc_sample_subset_I (Nat.succ_le_of_lt d.2.isLt) ht
    have hxA : drawing d.1 t ∈ edgeArc drawing d.1 := mem_image_of_mem _ htI
    rcases h.vertex_mem_edgeArc (h.edge_param d.1.2).2.2 hxV hxA with h0 | h1
    · have ht0 := (h.edge_param d.1.2).2.1 htI zero_mem_I h0
      have ha : sample (n d.1) d.2 = 0 := by linarith [(hleft d).1, ht.1]
      left
      change drawing d.1 t = subarc (drawing d.1) _ _ 0
      rw [subarc_zero, ha, ht0]
    · have ht1 := (h.edge_param d.1.2).2.1 htI one_mem_I h1
      have hb : sample (n d.1) (d.2 + 1) = 1 := by linarith [(hright d).2, ht.2]
      right
      change drawing d.1 t = subarc (drawing d.1) _ _ 1
      rw [subarc_one, hb, ht1]
  apply isDrawing_curveGraph
  · intro d
    exact continuousOn_subarc (h.edge_param d.1.2).1 (hleft d) (hright d)
  · intro d
    exact injOn_subarc ((h.edge_param d.1.2).2.1.mono (uIcc_subset_I (hleft d) (hright d)))
      (sample_strictMono (Nat.zero_lt_of_lt d.2.isLt) (Nat.lt_succ_self _)).ne
  · exact hV
  · intro d j hdj x hx
    by_cases heq : d.1 = j.1
    · rcases d with ⟨d, i⟩
      rcases j with ⟨j, k⟩
      dsimp only at heq
      subst j
      have hik : i ≠ k := fun hik => hdj (by cases hik; rfl)
      rw [edgeArc_subdivisionDrawing, edgeArc_subdivisionDrawing] at hx
      obtain ⟨⟨t, ht, rfl⟩, ⟨u, hu, heq⟩⟩ := hx
      have htu := (h.edge_param d.2).2.1
        (Icc_sample_subset_I (Nat.succ_le_of_lt k.isLt) hu)
        (Icc_sample_subset_I (Nat.succ_le_of_lt i.isLt) ht) heq
      subst u
      rcases lt_or_gt_of_ne hik with hik | hki
      · have hle := sample_mono (n := n d) (Nat.succ_le_of_lt hik)
        have htend : t = sample (n d) (i + 1) := by linarith [ht.2, hu.1]
        right
        change drawing d t = subarc (drawing d) _ _ 1
        rw [subarc_one, htend]
      · have hle := sample_mono (n := n d) (Nat.succ_le_of_lt hki)
        have htend : t = sample (n d) i := by linarith [ht.1, hu.2]
        left
        change drawing d t = subarc (drawing d) _ _ 0
        rw [subarc_zero, htend]
    · exact hV d ⟨hx.1, h.arcs_meet_at_vertex d.1.2 j.1.2
        (fun he => heq (Subtype.ext he))
        (edgeArc_subdivisionDrawing_subset d hx.1) (edgeArc_subdivisionDrawing_subset j hx.2)⟩

theorem pointSet_subdivisionDrawing {β : Type*} {G : Graph Plane β}
    {drawing : β → ℝ → Plane} {n : E(G) → ℕ} (hn : ∀ d, 0 < n d) :
    pointSet (curveGraph (subdivisionDrawing G drawing n) V(G)) (subdivisionDrawing G drawing n) =
      pointSet G drawing := by
  let f := subdivisionDrawing G drawing n
  apply Subset.antisymm
  · rintro x (((hx | ⟨d, rfl⟩) | ⟨d, rfl⟩) | hx)
    · exact vertexSet_subset_pointSet hx
    · exact edgeArc_subset_pointSet d.1.2 (edgeArc_subdivisionDrawing_subset d
        (mem_image_of_mem (f d) zero_mem_I))
    · exact edgeArc_subset_pointSet d.1.2 (edgeArc_subdivisionDrawing_subset d
        (mem_image_of_mem (f d) one_mem_I))
    · obtain ⟨d, _, hd⟩ := mem_iUnion₂.mp hx
      exact edgeArc_subset_pointSet d.1.2 (edgeArc_subdivisionDrawing_subset d hd)
  · rintro x (hx | hx)
    · exact Or.inl (Or.inl (Or.inl hx))
    · obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.mp hx
      rw [edgeArc_eq_iUnion_subdivisionDrawing hn ⟨d, hd⟩] at hxd
      obtain ⟨i, hi⟩ := mem_iUnion.mp hxd
      exact edgeArc_subset_pointSet (G := curveGraph f V(G)) (mem_univ ⟨⟨d, hd⟩, i⟩) hi

open Classical in
theorem IsDrawing.exists_subdivisionDrawing_diam_lt {β : Type*} {G : Graph Plane β}
    {drawing : β → ℝ → Plane} (h : IsDrawing G drawing) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : E(G) → ℕ, (∀ d, 0 < n d) ∧
      ∀ d : Σ e : E(G), Fin (n e), Metric.diam (edgeArc (subdivisionDrawing G drawing n) d) < ε :=
          by
  have hmesh (d : E(G)) := exists_mesh (h.edge_param d.2).1
    (show 0 < ε / 4 by positivity) 1 zero_lt_one
  choose n hn hsmall using hmesh
  simp only [one_mul] at hsmall
  refine ⟨n, hn, fun d => ?_⟩
  have hball : edgeArc (subdivisionDrawing G drawing n) d ⊆
      Metric.closedBall (drawing d.1 (sample (n d.1) d.2)) (ε / 4) := by
    rw [edgeArc_subdivisionDrawing]
    rintro x ⟨t, ht, rfl⟩
    exact (hsmall d.1 d.2 d.2.isLt t ht).le
  exact (Metric.diam_le_of_subset_closedBall (by positivity) hball).trans_lt (by linarith)

end Graph
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/GraphSubdivision.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/GraphStraightening.lean ======
section


open Set Topology

namespace Graph

open Schoenflies DifferentialGeometry.Topology.PlanarJordan
open scoped Graph

open Classical in
theorem IsDrawing.exists_homeomorph_polygonal_edges_of_diam_lt
    {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane} [G.Finite]
    (h : IsDrawing G drawing) {ε : ℝ} (hε : 0 < ε)
    (hdiam : ∀ d ∈ E(G), Metric.diam (edgeArc drawing d) < ε / 8)
    {U : Set Plane} (hU : IsOpen U) (hGU : pointSet G drawing ⊆ U) :
    ∃ e : Plane ≃ₜ Plane, (∀ d ∈ E(G), IsPolygonal (e '' edgeArc drawing d)) ∧
      EqOn e id V(G) ∧ EqOn e id Uᶜ ∧ ∀ x, dist (e x) x < ε := by
  let s := (finite_vertexSet (G := G)).toFinset.filter fun v => (G.incidenceSet v).Nonempty
  have hs : ∀ v ∈ s, (G.incidenceSet v).Nonempty :=
    fun _ hv => (Finset.mem_filter.mp hv).2
  have hsU : (s : Set Plane) ⊆ U := fun _ hv =>
    hGU (Or.inl ((finite_vertexSet (G := G)).mem_toFinset.mp (Finset.mem_filter.mp hv).1))
  obtain ⟨r, p, e₀, hr, _, hp, _, _, _, heV, heU, he₀dist⟩ :=
    h.exists_homeomorph_radial_vertex_neighborhoods s hs hU hsU
      (continuous_const : Continuous fun _ : Plane => ε / 8) (fun _ => by positivity)
  let I := {d // d ∈ E(G)}
  let _ : _root_.Finite I := (finite_edgeSet (G := G)).to_subtype
  have hlink (d : I) := (h.edge_param d.2).2.2
  have hleft (d : I) : drawing d 0 ∈ s := Finset.mem_filter.mpr
    ⟨(finite_vertexSet (G := G)).mem_toFinset.mpr (hlink d).left_mem,
      ⟨d, (hlink d).inc_left⟩⟩
  have hright (d : I) : drawing d 1 ∈ s := Finset.mem_filter.mpr
    ⟨(finite_vertexSet (G := G)).mem_toFinset.mpr (hlink d).right_mem,
      ⟨d, (hlink d).inc_right⟩⟩
  have hne (v : {v // v ∈ s}) (d : {d // G.Inc d v.1}) : v.1 ≠ p v d := by
    have hbd : Plane.supDist (p v d) v.1 = r v := by
      simpa only [Plane.frontier_closedSquare, mem_ofPred_eq] using (hp v d).1
    intro heq
    rw [← heq, Plane.supDist_self] at hbd
    exact (hr v).1.ne' hbd.symm
  have hsegment (v : {v // v ∈ s}) (d : {d // G.Inc d v.1}) :
      segment ℝ v.1 (p v d) ⊆ e₀ '' edgeArc drawing d := by
    rw [← (hp v d).2]
    exact inter_subset_right
  let f (d : I) (t : ℝ) := e₀ (drawing d t)
  have hf (d : I) : ContinuousOn (f d) unitInterval :=
    e₀.continuous.comp_continuousOn (h.edge_param d.2).1
  have hi (d : I) : InjOn (f d) unitInterval := e₀.injective.injOn.comp
    (h.edge_param d.2).2.1 (mapsTo_univ _ _)
  have himage (d : I) : f d '' unitInterval = e₀ '' edgeArc drawing d := by
    rw [edgeArc, image_image]
  have hends (d : I) : ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧
      IsPolygonal (f d '' Icc 0 a) ∧ IsPolygonal (f d '' Icc b 1) := by
    let v : {v // v ∈ s} := ⟨drawing d 0, hleft d⟩
    let w : {v // v ∈ s} := ⟨drawing d 1, hright d⟩
    let dl : {e // G.Inc e v.1} := ⟨d, (hlink d).inc_left⟩
    let dr : {e // G.Inc e w.1} := ⟨d, (hlink d).inc_right⟩
    have hf0 : f d 0 = v.1 := heV (hlink d).left_mem
    have hf1 : f d 1 = w.1 := heV (hlink d).right_mem
    apply exists_polygonal_subarcs_of_segment_subsets (hf d) (hi d)
      (hf0.symm ▸ hne v dl) (hf1.symm ▸ hne w dr)
    · rw [hf0, himage]
      exact hsegment v dl
    · rw [hf1, himage]
      exact hsegment w dr
  choose a b ha hab hb hlpoly hrpoly using hends
  have hmeet (d j : I) (hdj : d ≠ j) :
      (f d '' unitInterval) ∩ (f j '' unitInterval) ⊆ {f d 0, f d 1} := by
    rintro x ⟨⟨t, ht, rfl⟩, ⟨u, hu, heq⟩⟩
    have hdraw : drawing j u = drawing d t := e₀.injective heq
    have hxV := h.arcs_meet_at_vertex d.2 j.2 (fun heq => hdj (Subtype.ext heq))
      (mem_image_of_mem (drawing d) ht) (hdraw ▸ mem_image_of_mem (drawing j) hu)
    exact (h.vertex_mem_edgeArc (hlink d) hxV (mem_image_of_mem (drawing d) ht)).elim
      (fun heq => Or.inl (congrArg e₀ heq)) (fun heq => Or.inr (congrArg e₀ heq))
  have hmaps : MapsTo e₀ U U := by
    intro x hx
    by_contra hnot
    exact hnot ((e₀.injective (heU hnot)).symm ▸ hx)
  have hcore (d : I) : f d '' Icc (a d) (b d) ⊆ U \ V(G) := by
    rintro x ⟨t, ht, rfl⟩
    have htI : t ∈ unitInterval := ⟨(ha d).le.trans ht.1, ht.2.trans (hb d).le⟩
    have hxA : drawing d t ∈ edgeArc drawing d := mem_image_of_mem _ htI
    refine ⟨hmaps (hGU (edgeArc_subset_pointSet d.2 hxA)), ?_⟩
    intro hxV
    have hx : e₀ (drawing d t) = drawing d t := e₀.injective (heV hxV)
    have htV : drawing d t ∈ V(G) := hx ▸ hxV
    rcases h.vertex_mem_edgeArc (hlink d) htV hxA with h0 | h1
    · have heq := (h.edge_param d.2).2.1 htI zero_mem_I h0
      linarith [ht.1, ha d]
    · have heq := (h.edge_param d.2).2.1 htI one_mem_I h1
      linarith [ht.2, hb d]
  have hball (d : I) : f d '' Icc (a d) (b d) ⊆ Metric.ball (drawing d 0) (ε / 4) := by
    rintro x ⟨t, ht, rfl⟩
    have htI : t ∈ unitInterval := ⟨(ha d).le.trans ht.1, ht.2.trans (hb d).le⟩
    have hdist := Metric.dist_le_diam_of_mem (h.isCompact_edgeArc d.2).isBounded
      (mem_image_of_mem (drawing d) htI) (mem_image_of_mem (drawing d) zero_mem_I)
    have hvertex := he₀dist (drawing d t)
    have hedge := hdiam d d.2
    change dist (e₀ (drawing d t)) (drawing d 0) < ε / 4
    linarith [dist_triangle (e₀ (drawing d t)) (drawing d t) (drawing d 0)]
  have hN (d : I) : (U \ V(G)) ∩ Metric.ball (drawing d 0) (ε / 4) ∈
      𝓝ˢ (f d '' Icc (a d) (b d)) :=
    ((hU.sdiff (finite_vertexSet (G := G)).isClosed).inter Metric.isOpen_ball).mem_nhdsSet.mpr
      (subset_inter (hcore d) (hball d))
  obtain ⟨D, e₁, hD, _, _, hpoly, hfix, hdist⟩ :=
    exists_homeomorph_polygonal_arc_family_of_polygonal_ends hf hi ha hab hb
      hlpoly hrpoly hmeet hN
  have he₁V : EqOn e₁ id V(G) := by
    intro x hx
    apply hfix
    intro hmem
    obtain ⟨d, hd⟩ := mem_iUnion.mp hmem
    exact ((hD d).2.2.1 (interior_subset hd)).1.2 hx
  have he₁U : EqOn e₁ id Uᶜ := by
    intro x hx
    apply hfix
    intro hmem
    obtain ⟨d, hd⟩ := mem_iUnion.mp hmem
    exact hx ((hD d).2.2.1 (interior_subset hd)).1.1
  refine ⟨e₀.trans e₁, ?_, ?_, ?_, ?_⟩
  · intro d hd
    have hpolyd := hpoly ⟨d, hd⟩
    rw [himage] at hpolyd
    change IsPolygonal ((e₁ ∘ e₀) '' edgeArc drawing d)
    simpa only [image_image, Function.comp_def] using hpolyd
  · intro x hx
    change e₁ (e₀ x) = x
    rw [heV hx, id_eq, he₁V hx]
    rfl
  · intro x hx
    change e₁ (e₀ x) = x
    rw [heU hx, id_eq, he₁U hx]
    rfl
  · intro x
    have hsmall : dist (e₁ (e₀ x)) (e₀ x) ≤ ε / 2 := by
      by_cases hx : e₀ x ∈ ⋃ d, interior (D d)
      · obtain ⟨d, hd⟩ := mem_iUnion.mp hx
        have hDbound : Metric.diam (D d) ≤ 2 * (ε / 4) :=
          Metric.diam_le_of_subset_closedBall (by positivity) fun y hy =>
            Metric.ball_subset_closedBall ((hD d).2.2.1 hy).2
        exact (hdist d (e₀ x) (interior_subset hd)).trans (by linarith)
      · rw [hfix hx, id_eq, dist_self]
        positivity
    change dist (e₁ (e₀ x)) x < ε
    have hvertex := he₀dist x
    linarith [dist_triangle (e₁ (e₀ x)) (e₀ x) x]

theorem IsDrawing.exists_homeomorph_polygonal_edges
    {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane} [G.Finite]
    (h : IsDrawing G drawing)
    {U : Set Plane} (hU : IsOpen U) (hGU : pointSet G drawing ⊆ U) :
    ∃ e : Plane ≃ₜ Plane, (∀ d ∈ E(G), IsPolygonal (e '' edgeArc drawing d)) ∧
      EqOn e id V(G) ∧ EqOn e id Uᶜ := by
  let ε := 8 * (Metric.diam (pointSet G drawing) + 1)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hdiam (d : β) (hd : d ∈ E(G)) : Metric.diam (edgeArc drawing d) < ε / 8 := by
    have hle := Metric.diam_mono (edgeArc_subset_pointSet hd) h.isCompact_pointSet.isBounded
    dsimp only [ε]
    linarith
  obtain ⟨e, hpoly, heV, heU, _⟩ := h.exists_homeomorph_polygonal_edges_of_diam_lt hε hdiam hU hGU
  exact ⟨e, hpoly, heV, heU⟩

end Graph
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/GraphStraightening.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/GraphApproximation.lean ======
section


open Set Schoenflies
open DifferentialGeometry.Topology.PlanarJordan DifferentialGeometry.Topology.PiecewiseLinear
open scoped Graph

namespace Graph

theorem IsDrawing.exists_homeomorph_polygonal_edges_dist_lt_const
    {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane} [G.Finite]
    (h : IsDrawing G drawing) {ε : ℝ} (hε : 0 < ε)
    {U : Set Plane} (hU : IsOpen U) (hGU : pointSet G drawing ⊆ U) :
    ∃ e : Plane ≃ₜ Plane, (∀ d ∈ E(G), IsPolygonal (e '' edgeArc drawing d)) ∧
      EqOn e id V(G) ∧ EqOn e id Uᶜ ∧ ∀ x, dist (e x) x < ε := by
  obtain ⟨n, hn, hdiam⟩ := h.exists_subdivisionDrawing_diam_lt (show 0 < ε / 8 by positivity)
  let f := subdivisionDrawing G drawing n
  let H := curveGraph f V(G)
  let _ : H.Finite := finite_curveGraph f (finite_vertexSet (G := G))
  have hH : IsDrawing H f := h.subdivision n
  have hpoint : pointSet H f = pointSet G drawing := pointSet_subdivisionDrawing hn
  obtain ⟨e, hpoly, hfixV, hfixU, hdist⟩ := hH.exists_homeomorph_polygonal_edges_of_diam_lt hε
    (fun d _ => hdiam d) hU (hpoint ▸ hGU)
  refine ⟨e, ?_, ?_, hfixU, hdist⟩
  · intro d hd
    have hP : IsPolyhedron (e '' edgeArc drawing d) := by
      rw [edgeArc_eq_iUnion_subdivisionDrawing hn ⟨d, hd⟩, image_iUnion]
      apply IsPolyhedron.iUnion
      intro i
      have hi : (⟨⟨d, hd⟩, i⟩ : Σ d : E(G), Fin (n d)) ∈ E(H) := mem_univ _
      exact (isPLBall_one_of_isArcBetween_of_isPolygonal
        (isArcBetween_image e (hH.edge_isArcBetween (hH.edge_param hi).2.2)) (hpoly _
            hi)).isPolyhedron
    exact hP.isPolygonal_of_isArcBetween
      (isArcBetween_image e (h.edge_isArcBetween (h.edge_param hd).2.2))
  · exact hfixV.mono (fun _ hx => Or.inl (Or.inl hx))

theorem IsDrawing.exists_homeomorph_polygonal_edges_dist_lt
    {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane} [G.Finite]
    (h : IsDrawing G drawing) {U : Set Plane} (hU : IsOpen U) (hGU : pointSet G drawing ⊆ U)
    {ε : Plane → ℝ}
    (hε : ∀ K : Set Plane, IsCompact K → K ⊆ U → ∃ c > 0, ∀ x ∈ K, c ≤ ε x) :
    ∃ e : Plane ≃ₜ Plane, (∀ d ∈ E(G), IsPolygonal (e '' edgeArc drawing d)) ∧
      EqOn e id V(G) ∧ EqOn e id Uᶜ ∧ ∀ x ∈ U, dist (e x) x < ε x := by
  obtain ⟨K, hK, hGK, hKU⟩ := exists_compact_between h.isCompact_pointSet hU hGU
  obtain ⟨c, hc, hbound⟩ := hε K hK hKU
  obtain ⟨e, hpoly, hfixV, hfixK, hdist⟩ :=
    h.exists_homeomorph_polygonal_edges_dist_lt_const hc isOpen_interior hGK
  refine ⟨e, hpoly, hfixV,
    hfixK.mono (compl_subset_compl.mpr (interior_subset.trans hKU)), ?_⟩
  intro x hxU
  by_cases hx : x ∈ interior K
  · exact (hdist x).trans_le (hbound x (interior_subset hx))
  · rw [hfixK hx, id_eq, dist_self]
    obtain ⟨a, ha, hax⟩ := hε {x} isCompact_singleton (singleton_subset_iff.mpr hxU)
    exact ha.trans_le (hax x (mem_singleton x))

theorem IsDrawing.exists_homeomorph_polygonal_edges_dist_lt_of_continuous
    {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane} [G.Finite]
    (h : IsDrawing G drawing) {ε : Plane → ℝ} (hε : Continuous ε) (hεpos : ∀ x, 0 < ε x)
    {U : Set Plane} (hU : IsOpen U) (hGU : pointSet G drawing ⊆ U) :
    ∃ e : Plane ≃ₜ Plane, (∀ d ∈ E(G), IsPolygonal (e '' edgeArc drawing d)) ∧
      EqOn e id V(G) ∧ EqOn e id Uᶜ ∧ ∀ x, dist (e x) x < ε x := by
  obtain ⟨e, hpoly, hfixV, hfixU, hdist⟩ := h.exists_homeomorph_polygonal_edges_dist_lt hU hGU
    (fun K hK _ => hK.exists_forall_le' hε.continuousOn (fun x _ => hεpos x))
  refine ⟨e, hpoly, hfixV, hfixU, fun x => ?_⟩
  by_cases hx : x ∈ U
  · exact hdist x hx
  · rw [hfixU hx, id_eq, dist_self]
    exact hεpos x

end Graph
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/GraphApproximation.lean ======

-- ====== begin DifferentialGeometry/Topology/Homeomorph/JordanDiskMove.lean ======
section


open Set Schoenflies
open DifferentialGeometry.Topology.PlanarJordan
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped Graph

namespace Homeomorph

theorem exists_isPLSphere_image_eqOn_compl_of_isJordanCurve {C U : Set Plane}
    (hC : IsJordanCurve C) (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ e : Plane ≃ₜ Plane, IsPLSphere 1 (e '' C) ∧ EqOn e id Uᶜ := by
  obtain ⟨γ, hγ, hγC⟩ := hC
  have hp : γ 0 ∈ C := hγC ▸ mem_image_of_mem γ zero_mem_I
  have hq : γ (1 / 2) ∈ C := hγC ▸ mem_image_of_mem γ (by norm_num)
  have hpq : γ 0 ≠ γ (1 / 2) := by
    intro heq
    have h := hγ.injOn (by norm_num) (by norm_num) heq
    norm_num at h
  obtain ⟨A, B, hcut⟩ := exists_isCutPair ⟨γ, hγ, hγC⟩ hp hq hpq
  obtain ⟨a, hac, hai, ha, ha0, ha1⟩ := hcut.fst
  obtain ⟨b, hbc, hbi, hb, hb0, hb1⟩ := hcut.snd
  let f : Fin 2 → ℝ → Plane := ![a, b]
  let G := Graph.curveGraph f ∅
  let _ : G.Finite := Graph.finite_curveGraph f finite_empty
  have h0 (i : Fin 2) : f i 0 = γ 0 := by
    fin_cases i <;> assumption
  have h1 (i : Fin 2) : f i 1 = γ (1 / 2) := by
    fin_cases i <;> assumption
  have himage (i : Fin 2) : Graph.edgeArc f i = ![A, B] i := by
    fin_cases i <;> assumption
  have hf : Graph.IsDrawing G f := Graph.isDrawing_curveGraph
    (by intro i; fin_cases i <;> assumption)
    (by intro i; fin_cases i <;> assumption)
    (fun _ _ hx => hx.2.elim) (by
      intro i j hij x hx
      rw [h0, h1]
      rw [himage, himage] at hx
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hcut.inter_eq.subset hx
      · exact hcut.inter_eq.subset ⟨hx.2, hx.1⟩
      · exact (hij rfl).elim)
  have hpoint : Graph.pointSet G f ⊆ U := by
    rintro x (hx | hx)
    · rcases hx with (hx | ⟨i, rfl⟩) | ⟨i, rfl⟩
      · exact hx.elim
      · change f i 0 ∈ U
        rw [h0]
        exact hCU hp
      · change f i 1 ∈ U
        rw [h1]
        exact hCU hq
    · obtain ⟨i, _, hx⟩ := mem_iUnion₂.mp hx
      rw [himage] at hx
      apply hCU
      fin_cases i
      · exact hcut.fst_subset hx
      · exact hcut.snd_subset hx
  obtain ⟨e, he, _, hefix, _⟩ := hf.exists_homeomorph_polygonal_edges_dist_lt_const
    zero_lt_one hU hpoint
  have heA : IsPolygonal (e '' A) := by
    simpa only [himage, Matrix.cons_val_zero] using he 0 (mem_univ _)
  have heB : IsPolygonal (e '' B) := by
    simpa only [himage, Matrix.cons_val_one, Matrix.cons_val_zero] using he 1 (mem_univ _)
  have hpoly : IsPolygonal (e '' C) := by
    rw [← hcut.union_eq, image_union]
    exact heA.union heB ⟨e (γ 0), mem_image_of_mem e hcut.fst.left_mem,
      mem_image_of_mem e hcut.snd.left_mem⟩
  exact ⟨e, isPLSphere_one_of_isJordanCurve_of_isPolygonal
    (isJordanCurve_image e ⟨γ, hγ, hγC⟩) hpoly, hefix⟩

theorem exists_image_closed_region_eqOn_compl {C D U : Set Plane}
    (hC : IsJordanCurve C) (hD : IsJordanCurve D)
    (hU : IsOpen U) (hc : IsPreconnected U)
    (hCU : closure (inside C) ⊆ U) (hDU : closure (inside D) ⊆ U) :
    ∃ e : Plane ≃ₜ Plane, e '' closure (inside C) = closure (inside D) ∧
      EqOn e id Uᶜ := by
  have hfront (J : Set Plane) (hJ : IsJordanCurve J) : J ⊆ closure (inside J) := by
    intro x hx
    exact frontier_subset_closure ((jordan_curve_theorem hJ).frontier_inside.symm ▸ hx)
  obtain ⟨a, ha, hafix⟩ := exists_isPLSphere_image_eqOn_compl_of_isJordanCurve hC hU
    ((hfront C hC).trans hCU)
  obtain ⟨b, hb, hbfix⟩ := exists_isPLSphere_image_eqOn_compl_of_isJordanCurve hD hU
    ((hfront D hD).trans hDU)
  have him (e : Plane ≃ₜ Plane) (J : Set Plane) :
      e '' closure (inside J) = closure (inside (e '' J)) := by
    rw [e.image_closure, image_inside]
  have hpres (e : Plane ≃ₜ Plane) (hfix : EqOn e id Uᶜ) : e '' U = U := by
    have h := e.image_compl Uᶜ
    simpa only [hfix.image_eq, image_id, compl_compl] using h
  obtain ⟨g, _, hgfix, hgab⟩ := exists_isPLHomeomorphOn_map_disk_eqOn_compl
    (isPLBall_closure_inside_of_isPLSphere_one ha)
    (isPLBall_closure_inside_of_isPLSphere_one hb) hU hc
    (by rw [← him]; exact (image_mono hCU).trans (hpres a hafix).subset)
    (by rw [← him]; exact (image_mono hDU).trans (hpres b hbfix).subset)
  refine ⟨(a.trans g).trans b.symm, ?_, ?_⟩
  · change (b.symm ∘ (g ∘ a)) '' closure (inside C) = closure (inside D)
    rw [image_comp, image_comp, him, hgab, ← him]
    exact b.symm_image_image _
  · intro x hx
    change b.symm (g (a x)) = x
    rw [hafix hx, id_eq, hgfix hx, id_eq]
    exact b.symm_apply_eq.mpr (hbfix hx).symm

end Homeomorph
end
-- ====== end DifferentialGeometry/Topology/Homeomorph/JordanDiskMove.lean ======
