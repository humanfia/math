-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section33ExtensionSides.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section33ExtensionBalls.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section33ExtensionLabels.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section33ExtensionSphereMaps.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section33ExtensionRegions
import Submission.DG.Topology.PiecewiseLinear.SurfaceSideChaining
import Submission.DG.Topology.Connected.Frontier
import Submission.DG.Topology.PiecewiseLinear.HandlePieceChart
import Submission.DG.Topology.PiecewiseLinear.PseudoCellLocalSides
import Submission.DG.Topology.PiecewiseLinear.LoopTheoremDiskCircleStep
import Submission.DG.Topology.PiecewiseLinear.LoopTheoremDiskArcSide
import Submission.DG.Topology.PiecewiseLinear.BallReplacement

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section33ExtensionSides.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsPLSphere.exists_connected_neighborhood_pair_sdiff_of_two {S : Set E3}
    (hS : IsPLSphere 2 S) {p : E3} (hp : p ∈ S) {U : Set E3} (hU : U ∈ 𝓝 p) :
    ∃ C ∈ 𝓝 p, C ⊆ U ∧
      ∃ A B : Set E3, IsConnected A ∧ IsConnected B ∧ A ∪ B = C \ S ∧
        C ∩ S ⊆ closure A ∧ C ∩ S ⊆ closure B := by
  classical
  obtain ⟨L, hLfin, hLS⟩ := hS.isPolyhedron.exists_simplicialComplex
  let _ : Finite L.faces := hLfin.to_subtype
  have hL : IsCombinatorialManifold 2 L := IsPLSphere.isCombinatorialManifold (n := 1) (hLS ▸ hS)
  rw [← hLS] at hp ⊢
  exact hL.exists_connected_neighborhood_pair_sdiff L finrank_euclideanSpace_fin hp hU

theorem exists_connected_neighborhood_pair_sdiff_frontier_space
    {XK : Geometry.SimplicialComplex ℝ E3} (hfin : XK.faces.Finite)
    (hX : IsCombinatorialManifoldWithBoundary 3 XK) {p : E3} (hp : p ∈ frontier XK.space)
    {U : Set E3} (hU : U ∈ 𝓝 p) :
    ∃ C ∈ 𝓝 p, C ⊆ U ∧
      ∃ A B : Set E3, IsConnected A ∧ IsConnected B ∧ A ∪ B = C \ frontier XK.space ∧
        C ∩ frontier XK.space ⊆ closure A ∧ C ∩ frontier XK.space ⊆ closure B := by
  classical
  let _ : Finite XK.faces := hfin.to_subtype
  let BX := @boundaryComplex _ _ _ (Classical.decEq _) (2 + 1) XK
  have hFr : frontier XK.space = BX.space := frontier_space_eq_boundaryComplex_space hX
  let _ : Finite BX.faces :=
    ((Set.toFinite XK.faces).subset (t := BX.faces) fun _ hs => hs.1).to_subtype
  have hBman : IsCombinatorialManifold 2 BX := isCombinatorialManifold_boundaryComplex XK hX
  rw [hFr] at hp ⊢
  exact hBman.exists_connected_neighborhood_pair_sdiff BX finrank_euclideanSpace_fin hp hU

theorem isConnected_sdiff_closedBall_of_ball_subset {V : Set E3} (hV : IsConnected V)
    {p : E3} {r : ℝ} (hr : 0 < r) (hball : Metric.ball p (2 * r) ⊆ V) :
    IsConnected (V \ Metric.closedBall p r) := by
  have hrank : 1 < Module.rank ℝ E3 := by
    rw [← Module.finrank_eq_rank]
    simp
  have hA : IsPreconnected (Metric.ball p (2 * r) \ Metric.closedBall p r) :=
    isPreconnected_ball_sdiff_closedBall hrank p hr.le
  have hAW : Metric.ball p (2 * r) \ Metric.closedBall p r ⊆ V \ Metric.closedBall p r :=
    fun z hz => ⟨hball hz.1, hz.2⟩
  obtain ⟨u, hu⟩ := exists_norm_eq E3 zero_le_one
  have hz₀ : p + ((3 / 2) * r) • u ∈ Metric.ball p (2 * r) \ Metric.closedBall p r := by
    have hd : dist (p + ((3 / 2) * r) • u) p = (3 / 2) * r := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
        Real.norm_of_nonneg (by positivity)]
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, hd]
      linarith
    · rw [Metric.mem_closedBall, hd, not_le]
      linarith
  refine ⟨⟨_, hAW hz₀⟩, ?_⟩
  have key : ∀ a b : Set E3, IsOpen a → IsOpen b → V \ Metric.closedBall p r ⊆ a ∪ b →
      (V \ Metric.closedBall p r) ∩ (a ∩ b) = ∅ →
      Metric.ball p (2 * r) \ Metric.closedBall p r ⊆ a → V \ Metric.closedBall p r ⊆ a := by
    intro a b ha hb hab hdis hAa
    have hV' : V ⊆ (a ∪ Metric.ball p (2 * r)) ∪ (b ∩ (Metric.closedBall p r)ᶜ) := by
      intro z hz
      by_cases hzc : z ∈ Metric.closedBall p r
      · left
        right
        rw [Metric.mem_ball]
        have := Metric.mem_closedBall.mp hzc
        linarith
      · rcases hab ⟨hz, hzc⟩ with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr ⟨h, hzc⟩
    have hdis' : V ∩ ((a ∪ Metric.ball p (2 * r)) ∩ (b ∩ (Metric.closedBall p r)ᶜ)) = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro z ⟨hzV, hza, hzb, hzc⟩
      have hzW : z ∈ V \ Metric.closedBall p r := ⟨hzV, hzc⟩
      have hzA : z ∈ a := by
        rcases hza with h | h
        · exact h
        · exact hAa ⟨h, hzc⟩
      have : z ∈ (V \ Metric.closedBall p r) ∩ (a ∩ b) := ⟨hzW, hzA, hzb⟩
      rw [hdis] at this
      exact this
    rcases isPreconnected_iff_subset_of_disjoint.mp hV.isPreconnected _ _
      (ha.union Metric.isOpen_ball) (hb.inter Metric.isClosed_closedBall.isOpen_compl) hV' hdis'
      with h | h
    · intro z hz
      rcases h hz.1 with h' | h'
      · exact h'
      · exact hAa ⟨h', hz.2⟩
    · exfalso
      have hzV := hball hz₀.1
      have hzb := (h hzV).1
      have : p + ((3 / 2) * r) • u ∈ (V \ Metric.closedBall p r) ∩ (a ∩ b) :=
        ⟨⟨hzV, hz₀.2⟩, hAa hz₀, hzb⟩
      rw [hdis] at this
      exact this
  rw [isPreconnected_iff_subset_of_disjoint]
  intro a b ha hb hab hdis
  have hAab : Metric.ball p (2 * r) \ Metric.closedBall p r ⊆ a ∪ b := hAW.trans hab
  have hAdis : (Metric.ball p (2 * r) \ Metric.closedBall p r) ∩ (a ∩ b) = ∅ :=
    subset_empty_iff.mp (hdis ▸ inter_subset_inter_left _ hAW)
  rcases isPreconnected_iff_subset_of_disjoint.mp hA a b ha hb hAab hAdis with h | h
  · exact Or.inl (key a b ha hb hab hdis h)
  · refine Or.inr (key b a hb ha (by rw [union_comm]; exact hab) ?_ h)
    rw [inter_comm b a]
    exact hdis

theorem isConnected_sdiff_biUnion_closedBall {ι : Type*} {s : Set ι} (hs : s.Finite)
    {V : Set E3} (hV : IsConnected V) (hVo : IsOpen V) (p : ι → E3) {r : ℝ} (hr : 0 < r)
    (hball : ∀ i ∈ s, Metric.ball (p i) (2 * r) ⊆ V)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 3 * r ≤ dist (p i) (p j)) :
    IsConnected (V \ ⋃ i ∈ s, Metric.closedBall (p i) r) := by
  classical
  have key : ∀ t : Finset ι, (↑t : Set ι) ⊆ s →
      IsConnected (V \ ⋃ i ∈ t, Metric.closedBall (p i) r) ∧
        IsOpen (V \ ⋃ i ∈ t, Metric.closedBall (p i) r) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, sdiff_empty]
      exact ⟨hV, hVo⟩
    | insert j t hj ih =>
      intro hts
      have hjs : j ∈ s := hts (Finset.mem_coe.mpr (Finset.mem_insert_self j t))
      have hts' : (↑t : Set ι) ⊆ s := fun i hi =>
        hts (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hi)))
      obtain ⟨hc, ho⟩ := ih hts'
      have heq : V \ ⋃ i ∈ insert j t, Metric.closedBall (p i) r =
          (V \ ⋃ i ∈ t, Metric.closedBall (p i) r) \ Metric.closedBall (p j) r := by
        rw [Finset.set_biUnion_insert]
        ext z
        simp only [mem_sdiff, mem_union]
        tauto
      have hsub : Metric.ball (p j) (2 * r) ⊆ V \ ⋃ i ∈ t, Metric.closedBall (p i) r := by
        intro z hz
        refine ⟨hball j hjs hz, ?_⟩
        simp only [mem_iUnion, not_exists]
        intro i hi hzi
        have hij : i ≠ j := fun h => hj (h ▸ hi)
        have h3 := hsep i (hts' (Finset.mem_coe.mpr hi)) j hjs hij
        have h1 := Metric.mem_closedBall.mp hzi
        have h2 := Metric.mem_ball.mp hz
        have := dist_triangle (p i) z (p j)
        rw [dist_comm (p i) z] at this
        linarith
      rw [heq]
      exact ⟨isConnected_sdiff_closedBall_of_ball_subset hc hr hsub,
        ho.sdiff Metric.isClosed_closedBall⟩
  have h := (key hs.toFinset (by simp)).1
  simpa only [Set.Finite.mem_toFinset] using h

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section33ExtensionSides.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section33ExtensionBalls.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3} {C Cpp : E3 → Set E3}
  {D Dbd Ec Eint Ebd : Finset E3 → Set E3} {h : E3 → E3}
  {XK : Geometry.SimplicialComplex ℝ E3} {F : Finset E3 → Set E3} {B : E3 → Set E3}

theorem Finset.eq_of_card_eq_two_of_mem_of_mem {e e' : Finset E3} (he : e.card = 2)
    (he' : e'.card = 2) {u v : E3} (huv : u ≠ v) (hue : u ∈ e) (hve : v ∈ e) (hue' : u ∈ e')
    (hve' : v ∈ e') : e = e' := by
  classical
  have h1 : ({u, v} : Finset E3) = e := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hue (Finset.singleton_subset_iff.mpr hve))
    (by rw [he, Finset.card_pair huv])
  have h2 : ({u, v} : Finset E3) = e' := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hue' (Finset.singleton_subset_iff.mpr hve'))
    (by rw [he', Finset.card_pair huv])
  rw [← h1, ← h2]

theorem IsHandleDecompositionOfTube.ball_subset_and_disjoint_interior
    (hd : IsHandleDecompositionOfTube K N C D Dbd h N' Ec Eint Ebd Cpp)
    (h34 : HasSinglePolygonTraces K h Ec XK.space) (hXfin : XK.faces.Finite)
    (hXc : IsConnected XK.spaceᶜ) (hFX : ∀ e ∈ K.faces, e.card = 2 → F e ⊆ XK.space)
    (hFbd : ∀ e ∈ K.faces, e.card = 2 → F e ∩ frontier XK.space = Ec e ∩ frontier XK.space)
    (hFc : ∀ e ∈ K.faces, e.card = 2 → IsPreconnected (F e))
    (hFdisj : ∀ e ∈ K.faces, e.card = 2 → ∀ e' ∈ K.faces, e'.card = 2 → e ≠ e' →
      Disjoint (F e) (F e'))
    {v : E3} (hv : v ∈ K.vertices) (hB : IsPLBall 3 (B v))
    (hBfr : frontier (B v) = (Cpp v ∩ frontier XK.space) ∪ ⋃ e ∈ edgesAt K v, F e) :
    B v ⊆ XK.space ∧ Disjoint (interior (B v)) (frontier XK.space) ∧
      ∀ e ∈ K.faces, e.card = 2 → Disjoint (interior (B v)) (F e) := by
  let _ : Finite XK.faces := hXfin.to_subtype
  have hXcl : IsClosed XK.space := (isPolyhedron_space XK).isClosed
  have hBc : IsClosed (B v) := hB.isPolyhedron.isClosed
  have hfrX : frontier (B v) ⊆ XK.space := by
    rw [hBfr]
    refine union_subset (inter_subset_right.trans hXcl.frontier_subset) ?_
    exact iUnion₂_subset fun e he => hFX e he.1 he.2.1
  have hBX : B v ⊆ XK.space := subset_closure.trans
    (closure_subset_of_frontier_subset_of_isConnected_compl
      (isPolyhedron_space XK).isCompact.isBounded hXc hB.isPolyhedron.isCompact.isBounded hfrX)
  have hint : Disjoint (interior (B v)) (frontier XK.space) := by
    rw [disjoint_left]
    intro y hyB hyF
    exact hyF.2 (interior_mono hBX hyB)
  refine ⟨hBX, hint, fun e he hc => ?_⟩
  by_cases hve : v ∈ e
  · have hsub : F e ⊆ frontier (B v) := by
      rw [hBfr]
      exact (subset_biUnion_of_mem (u := F) (show e ∈ edgesAt K v from ⟨he, hc, hve⟩)).trans
        subset_union_right
    exact disjoint_interior_frontier.mono_right hsub
  · have hdis : Disjoint (F e) (frontier (B v)) := by
      rw [hBfr, disjoint_union_right]
      refine ⟨?_, disjoint_iUnion₂_right.mpr fun e' he' =>
        hFdisj e he hc e' he'.1 he'.2.1 fun h => hve (h ▸ he'.2.2)⟩
      rw [disjoint_left]
      rintro y hyF ⟨hyC, hyX⟩
      have hyE : y ∈ F e ∩ frontier XK.space := ⟨hyF, hyX⟩
      rw [hFbd e he hc] at hyE
      have : y ∈ Cpp v ∩ Ec e := ⟨hyC, hyE.1⟩
      rw [hd.handlePiece_inter_pseudoCell_eq_empty hv he hc hve] at this
      exact this
    obtain ⟨y, hy⟩ := (h34 e he hc).1.isConnected.nonempty
    have hyF : y ∈ F e := by
      rw [← hFbd e he hc] at hy
      exact hy.1
    have hcomp := compl_frontier_eq_interior_union_compl hBc
    rcases (hFc e he hc).subset_or_subset isOpen_interior hBc.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset)
      (by rw [← hcomp]; exact fun z hz hzf => disjoint_left.mp hdis hz hzf) with h' | h'
    · exact absurd hy.2 (disjoint_left.mp hint (h' hyF))
    · exact disjoint_left.mpr fun z hz hzF => h' hzF (interior_subset hz)

theorem IsHandleDecompositionOfTube.disjoint_interior_balls
    (hd : IsHandleDecompositionOfTube K N C D Dbd h N' Ec Eint Ebd Cpp)
    (h34 : HasSinglePolygonTraces K h Ec XK.space) (hXfin : XK.faces.Finite)
    (hXc : IsConnected XK.spaceᶜ) (hFX : ∀ e ∈ K.faces, e.card = 2 → F e ⊆ XK.space)
    (hFbd : ∀ e ∈ K.faces, e.card = 2 → F e ∩ frontier XK.space = Ec e ∩ frontier XK.space)
    (hFc : ∀ e ∈ K.faces, e.card = 2 → IsPreconnected (F e))
    (hFdisj : ∀ e ∈ K.faces, e.card = 2 → ∀ e' ∈ K.faces, e'.card = 2 → e ≠ e' →
      Disjoint (F e) (F e'))
    (hB : ∀ v ∈ K.vertices, IsPLBall 3 (B v))
    (hBfr : ∀ v ∈ K.vertices,
      frontier (B v) = (Cpp v ∩ frontier XK.space) ∪ ⋃ e ∈ edgesAt K v, F e)
    (hpt : ∀ v ∈ K.vertices,
      ∃ y ∈ Cpp v ∩ frontier XK.space, ∀ e ∈ K.faces, e.card = 2 → y ∉ Ec e)
    {u v : E3} (hu : u ∈ K.vertices) (hv : v ∈ K.vertices) (huv : u ≠ v) :
    Disjoint (interior (B u)) (interior (B v)) := by
  have hA := fun w (hw : w ∈ K.vertices) =>
    hd.ball_subset_and_disjoint_interior h34 hXfin hXc hFX hFbd hFc hFdisj hw (hB w hw)
      (hBfr w hw)
  have hmiss : ∀ a ∈ K.vertices, ∀ b ∈ K.vertices,
      Disjoint (interior (B a)) (frontier (B b)) := by
    intro a ha b hb
    rw [hBfr b hb, disjoint_union_right]
    exact ⟨(hA a ha).2.1.mono_right inter_subset_right,
      disjoint_iUnion₂_right.mpr fun e he => (hA a ha).2.2 e he.1 he.2.1⟩
  have hsub : ∀ a ∈ K.vertices, ∀ b ∈ K.vertices,
      (interior (B a) ∩ interior (B b)).Nonempty → interior (B a) ⊆ interior (B b) :=
    fun a ha b hb hne => subset_interior_of_isPreconnected_of_disjoint_frontier
      (IsPLBall.isConnected_interior_of_finrank finrank_euclideanSpace_fin (hB a ha)).isPreconnected
      (hmiss a ha b hb) hne
  rw [disjoint_iff_inter_eq_empty]
  by_contra hne
  rw [← ne_eq, ← nonempty_iff_ne_empty] at hne
  have h1 := hsub u hu v hv hne
  have h2 := hsub v hv u hu (by rwa [inter_comm])
  have heq : B u = B v := by
    rw [← (hB u hu).closure_interior, ← (hB v hv).closure_interior, Subset.antisymm h1 h2]
  have hfr := congrArg frontier heq
  rw [hBfr u hu, hBfr v hv] at hfr
  obtain ⟨y, hy, hyE⟩ := hpt u hu
  have hyv : y ∈ (Cpp v ∩ frontier XK.space) ∪ ⋃ e ∈ edgesAt K v, F e := by
    rw [← hfr]
    exact Or.inl hy
  rcases hyv with hyv | hyF
  · obtain ⟨e, he, hce, -, -, hye⟩ := hd.exists_trace_of_mem_inter hu hv huv hy hyv
    exact hyE e he hce hye.1
  · obtain ⟨e, he, hyFe⟩ := mem_iUnion₂.mp hyF
    have hyE' : y ∈ F e ∩ frontier XK.space := ⟨hyFe, hy.2⟩
    rw [hFbd e he.1 he.2.1] at hyE'
    exact hyE e he.1 he.2.1 hyE'.1

theorem IsHandleDecompositionOfTube.exists_edge_of_mem_ball_inter_ball
    (hd : IsHandleDecompositionOfTube K N C D Dbd h N' Ec Eint Ebd Cpp)
    (h34 : HasSinglePolygonTraces K h Ec XK.space) (hXfin : XK.faces.Finite)
    (hXc : IsConnected XK.spaceᶜ) (hFX : ∀ e ∈ K.faces, e.card = 2 → F e ⊆ XK.space)
    (hFbd : ∀ e ∈ K.faces, e.card = 2 → F e ∩ frontier XK.space = Ec e ∩ frontier XK.space)
    (hFc : ∀ e ∈ K.faces, e.card = 2 → IsPreconnected (F e))
    (hFdisj : ∀ e ∈ K.faces, e.card = 2 → ∀ e' ∈ K.faces, e'.card = 2 → e ≠ e' →
      Disjoint (F e) (F e'))
    (hB : ∀ v ∈ K.vertices, IsPLBall 3 (B v))
    (hBfr : ∀ v ∈ K.vertices,
      frontier (B v) = (Cpp v ∩ frontier XK.space) ∪ ⋃ e ∈ edgesAt K v, F e)
    (hpt : ∀ v ∈ K.vertices,
      ∃ y ∈ Cpp v ∩ frontier XK.space, ∀ e ∈ K.faces, e.card = 2 → y ∉ Ec e)
    {u v : E3} (hu : u ∈ K.vertices) (hv : v ∈ K.vertices) (huv : u ≠ v) {y : E3}
    (hy : y ∈ B u ∩ B v) : ∃ e ∈ K.faces, e.card = 2 ∧ u ∈ e ∧ v ∈ e ∧ y ∈ F e := by
  have hA := fun w (hw : w ∈ K.vertices) =>
    hd.ball_subset_and_disjoint_interior h34 hXfin hXc hFX hFbd hFc hFdisj hw (hB w hw)
      (hBfr w hw)
  have hmiss : ∀ a ∈ K.vertices, ∀ b ∈ K.vertices,
      Disjoint (interior (B a)) (frontier (B b)) := by
    intro a ha b hb
    rw [hBfr b hb, disjoint_union_right]
    exact ⟨(hA a ha).2.1.mono_right inter_subset_right,
      disjoint_iUnion₂_right.mpr fun e he => (hA a ha).2.2 e he.1 he.2.1⟩
  have hdisj : ∀ a ∈ K.vertices, ∀ b ∈ K.vertices, a ≠ b →
      Disjoint (interior (B a)) (interior (B b)) := fun a ha b hb hab =>
    hd.disjoint_interior_balls h34 hXfin hXc hFX hFbd hFc hFdisj hB hBfr hpt ha hb hab
  have hfr : ∀ a ∈ K.vertices, ∀ b ∈ K.vertices, a ≠ b → y ∈ B a → y ∈ B b →
      y ∈ frontier (B a) := by
    intro a ha b hb hab hya hyb
    refine ⟨subset_closure hya, fun hyi => ?_⟩
    by_cases hybi : y ∈ interior (B b)
    · exact disjoint_left.mp (hdisj a ha b hb hab) hyi hybi
    · exact disjoint_left.mp (hmiss a ha b hb) hyi ⟨subset_closure hyb, hybi⟩
  have hyu := hfr u hu v hv huv hy.1 hy.2
  have hyv := hfr v hv u hu huv.symm hy.2 hy.1
  rw [hBfr u hu] at hyu
  rw [hBfr v hv] at hyv
  have hcase : ∀ a ∈ K.vertices, ∀ b ∈ K.vertices, ∀ e ∈ edgesAt K a,
      y ∈ F e → y ∈ (Cpp b ∩ frontier XK.space) ∪ ⋃ e ∈ edgesAt K b, F e → b ∈ e := by
    intro a ha b hb e he hyFe hyb
    rcases hyb with hyb | hyb
    · by_contra hbe
      have hyE : y ∈ F e ∩ frontier XK.space := ⟨hyFe, hyb.2⟩
      rw [hFbd e he.1 he.2.1] at hyE
      have : y ∈ Cpp b ∩ Ec e := ⟨hyb.1, hyE.1⟩
      rw [hd.handlePiece_inter_pseudoCell_eq_empty hb he.1 he.2.1 hbe] at this
      exact this
    · obtain ⟨e', he', hyFe'⟩ := mem_iUnion₂.mp hyb
      by_contra hbe
      have hne : e ≠ e' := fun h => hbe (h ▸ he'.2.2)
      exact disjoint_left.mp (hFdisj e he.1 he.2.1 e' he'.1 he'.2.1 hne) hyFe hyFe'
  rcases hyu with hyu | hyu
  · rcases hyv with hyv | hyv
    · obtain ⟨e, he, hce, hue, hve, hye⟩ := hd.exists_trace_of_mem_inter hu hv huv hyu hyv
      have hyF : y ∈ Ec e ∩ frontier XK.space := hye
      rw [← hFbd e he hce] at hyF
      exact ⟨e, he, hce, hue, hve, hyF.1⟩
    · obtain ⟨e, he, hyFe⟩ := mem_iUnion₂.mp hyv
      exact ⟨e, he.1, he.2.1, hcase v hv u hu e he hyFe (Or.inl hyu), he.2.2, hyFe⟩
  · obtain ⟨e, he, hyFe⟩ := mem_iUnion₂.mp hyu
    exact ⟨e, he.1, he.2.1, he.2.2, hcase u hu v hv e he hyFe hyv, hyFe⟩

theorem IsHandleDecompositionOfTube.mem_interior_iUnion_balls_of_mem_disk
    (hd : IsHandleDecompositionOfTube K N C D Dbd h N' Ec Eint Ebd Cpp)
    (h34 : HasSinglePolygonTraces K h Ec XK.space) (hXfin : XK.faces.Finite)
    (hXc : IsConnected XK.spaceᶜ) (hFX : ∀ e ∈ K.faces, e.card = 2 → F e ⊆ XK.space)
    (hFbd : ∀ e ∈ K.faces, e.card = 2 → F e ∩ frontier XK.space = Ec e ∩ frontier XK.space)
    (hFc : ∀ e ∈ K.faces, e.card = 2 → IsPreconnected (F e))
    (hFcl : ∀ e ∈ K.faces, e.card = 2 → IsClosed (F e))
    (hFdisj : ∀ e ∈ K.faces, e.card = 2 → ∀ e' ∈ K.faces, e'.card = 2 → e ≠ e' →
      Disjoint (F e) (F e'))
    (hB : ∀ v ∈ K.vertices, IsPLBall 3 (B v))
    (hBfr : ∀ v ∈ K.vertices,
      frontier (B v) = (Cpp v ∩ frontier XK.space) ∪ ⋃ e ∈ edgesAt K v, F e)
    (hpt : ∀ v ∈ K.vertices,
      ∃ y ∈ Cpp v ∩ frontier XK.space, ∀ e ∈ K.faces, e.card = 2 → y ∉ Ec e)
    {e : Finset E3} (he : e ∈ K.faces) (hc : e.card = 2) {z : E3} (hzF : z ∈ F e)
    (hzX : z ∉ frontier XK.space) : z ∈ interior (⋃ v ∈ K.vertices, B v) := by
  obtain ⟨a, hae, b, hbe, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < e.card)
  have ha : a ∈ K.vertices :=
    K.down_closed he (Finset.singleton_subset_iff.mpr hae) (Finset.singleton_nonempty a)
  have hb : b ∈ K.vertices :=
    K.down_closed he (Finset.singleton_subset_iff.mpr hbe) (Finset.singleton_nonempty b)
  have hEfin : {e' : Finset E3 | e' ∈ K.faces ∧ e'.card = 2 ∧ e' ≠ e}.Finite :=
    hd.tube.facesFinite.subset fun e' h => h.1
  have hTc : IsClosed (frontier XK.space ∪
      ⋃ e' ∈ {e' : Finset E3 | e' ∈ K.faces ∧ e'.card = 2 ∧ e' ≠ e}, F e') :=
    isClosed_frontier.union (hEfin.isClosed_biUnion fun e' h => hFcl e' h.1 h.2.1)
  have hzT : z ∉ frontier XK.space ∪
      ⋃ e' ∈ {e' : Finset E3 | e' ∈ K.faces ∧ e'.card = 2 ∧ e' ≠ e}, F e' := by
    rintro (h' | h')
    · exact hzX h'
    · obtain ⟨e', he', hze'⟩ := mem_iUnion₂.mp h'
      exact disjoint_left.mp (hFdisj e he hc e' he'.1 he'.2.1 (Ne.symm he'.2.2)) hzF hze'
  have hST : ∀ w ∈ K.vertices, frontier (B w) ⊆ (frontier XK.space ∪
      ⋃ e' ∈ {e' : Finset E3 | e' ∈ K.faces ∧ e'.card = 2 ∧ e' ≠ e}, F e') ∪ F e := by
    intro w hw
    rw [hBfr w hw]
    refine union_subset (fun y hy => Or.inl (Or.inl hy.2)) (iUnion₂_subset fun e' he' => ?_)
    by_cases h' : e' = e
    · rw [h']
      exact subset_union_right
    · exact fun y hy => Or.inl (Or.inr (mem_iUnion₂.mpr ⟨e', ⟨he'.1, he'.2.1, h'⟩, hy⟩))
  have hFS : ∀ w ∈ K.vertices, w ∈ e → F e ⊆ frontier (B w) := by
    intro w hw hwe
    rw [hBfr w hw]
    exact (subset_biUnion_of_mem (u := F) (show e ∈ edgesAt K w from ⟨he, hc, hwe⟩)).trans
      subset_union_right
  obtain ⟨Cn, hCn, hCT, A₀, B₀, hA₀, hB₀, hAB, -, -⟩ :=
    (hB a ha).isPLSphere_frontier.exists_connected_neighborhood_pair_sdiff_of_two
      (hFS a ha hae hzF) (hTc.isOpen_compl.mem_nhds hzT)
  have hiff : ∀ w ∈ K.vertices, w ∈ e → ∀ y ∈ Cn, (y ∈ frontier (B w) ↔ y ∈ F e) := by
    intro w hw hwe y hyC
    refine ⟨fun hy => ?_, fun hy => hFS w hw hwe hy⟩
    rcases hST w hw hy with hyT | hyF
    · exact absurd hyT (hCT hyC)
    · exact hyF
  have hsd : ∀ w ∈ K.vertices, w ∈ e → Cn \ frontier (B w) = A₀ ∪ B₀ := by
    intro w hw hwe
    rw [hAB]
    ext y
    constructor
    · rintro ⟨hyC, hyn⟩
      exact ⟨hyC, fun h' => hyn ((hiff w hw hwe y hyC).mpr ((hiff a ha hae y hyC).mp h'))⟩
    · rintro ⟨hyC, hyn⟩
      exact ⟨hyC, fun h' => hyn ((hiff a ha hae y hyC).mpr ((hiff w hw hwe y hyC).mp h'))⟩
  have hZsub : ∀ w ∈ K.vertices, w ∈ e → ∀ Z : Set E3, IsPreconnected Z → Z ⊆ A₀ ∪ B₀ →
      (Z ∩ interior (B w)).Nonempty → Z ⊆ interior (B w) := by
    intro w hw hwe Z hZ hZs hne
    rw [← hsd w hw hwe] at hZs
    exact subset_interior_of_isPreconnected_of_disjoint_frontier hZ
      (disjoint_left.mpr fun y hy hyf => (hZs hy).2 hyf) hne
  have hmeet : ∀ w ∈ K.vertices, w ∈ e →
      (A₀ ∩ interior (B w)).Nonempty ∨ (B₀ ∩ interior (B w)).Nonempty := by
    intro w hw hwe
    have hzB : z ∈ closure (interior (B w)) := by
      rw [(hB w hw).closure_interior]
      exact (hB w hw).isPolyhedron.isClosed.frontier_subset (hFS w hw hwe hzF)
    obtain ⟨y, hyC, hyI⟩ := mem_closure_iff_nhds.mp hzB Cn hCn
    have hy' : y ∈ Cn \ frontier (B w) :=
      ⟨hyC, fun hf => disjoint_left.mp disjoint_interior_frontier hyI hf⟩
    rw [hsd w hw hwe] at hy'
    rcases hy' with hyA | hyB
    · exact Or.inl ⟨y, hyA, hyI⟩
    · exact Or.inr ⟨y, hyB, hyI⟩
  have hdisj :=
    hd.disjoint_interior_balls h34 hXfin hXc hFX hFbd hFc hFdisj hB hBfr hpt ha hb hab
  have hcov : A₀ ∪ B₀ ⊆ interior (B a) ∪ interior (B b) := by
    rcases hmeet a ha hae with hAa | hBa
    · have hAa' := hZsub a ha hae A₀ hA₀.isPreconnected subset_union_left hAa
      rcases hmeet b hb hbe with hAb | hBb
      · exfalso
        have hAb' := hZsub b hb hbe A₀ hA₀.isPreconnected subset_union_left hAb
        obtain ⟨y, hy⟩ := hA₀.nonempty
        exact disjoint_left.mp hdisj (hAa' hy) (hAb' hy)
      · have hBb' := hZsub b hb hbe B₀ hB₀.isPreconnected subset_union_right hBb
        exact union_subset (hAa'.trans subset_union_left) (hBb'.trans subset_union_right)
    · have hBa' := hZsub a ha hae B₀ hB₀.isPreconnected subset_union_right hBa
      rcases hmeet b hb hbe with hAb | hBb
      · have hAb' := hZsub b hb hbe A₀ hA₀.isPreconnected subset_union_left hAb
        exact union_subset (hAb'.trans subset_union_right) (hBa'.trans subset_union_left)
      · exfalso
        have hBb' := hZsub b hb hbe B₀ hB₀.isPreconnected subset_union_right hBb
        obtain ⟨y, hy⟩ := hB₀.nonempty
        exact disjoint_left.mp hdisj (hBa' hy) (hBb' hy)
  have hCsub : Cn ⊆ ⋃ v ∈ K.vertices, B v := by
    intro y hyC
    by_cases hyF : y ∈ F e
    · exact mem_iUnion₂.mpr
        ⟨a, ha, (hB a ha).isPolyhedron.isClosed.frontier_subset (hFS a ha hae hyF)⟩
    · have hy : y ∈ A₀ ∪ B₀ := by
        rw [← hsd a ha hae]
        exact ⟨hyC, fun hf => hyF ((hiff a ha hae y hyC).mp hf)⟩
      rcases hcov hy with h' | h'
      · exact mem_iUnion₂.mpr ⟨a, ha, interior_subset h'⟩
      · exact mem_iUnion₂.mpr ⟨b, hb, interior_subset h'⟩
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hCn hCsub)

theorem IsHandleDecompositionOfTube.iUnion_balls_eq
    (hd : IsHandleDecompositionOfTube K N C D Dbd h N' Ec Eint Ebd Cpp)
    (h2 : IsPolyhedralTubeNeighborhood K h N' Ec Eint Ebd XK)
    (h34 : HasSinglePolygonTraces K h Ec XK.space) (hXc : IsConnected XK.spaceᶜ)
    (hXint : IsConnected (interior XK.space))
    (hFX : ∀ e ∈ K.faces, e.card = 2 → F e ⊆ XK.space)
    (hFbd : ∀ e ∈ K.faces, e.card = 2 → F e ∩ frontier XK.space = Ec e ∩ frontier XK.space)
    (hFc : ∀ e ∈ K.faces, e.card = 2 → IsPreconnected (F e))
    (hFcl : ∀ e ∈ K.faces, e.card = 2 → IsClosed (F e))
    (hFdisj : ∀ e ∈ K.faces, e.card = 2 → ∀ e' ∈ K.faces, e'.card = 2 → e ≠ e' →
      Disjoint (F e) (F e'))
    (hB : ∀ v ∈ K.vertices, IsPLBall 3 (B v))
    (hBfr : ∀ v ∈ K.vertices,
      frontier (B v) = (Cpp v ∩ frontier XK.space) ∪ ⋃ e ∈ edgesAt K v, F e)
    (hpt : ∀ v ∈ K.vertices,
      ∃ y ∈ Cpp v ∩ frontier XK.space, ∀ e ∈ K.faces, e.card = 2 → y ∉ Ec e) :
    ⋃ v ∈ K.vertices, B v = XK.space := by
  have hXfin := h2.facesFinite
  have hA := fun w (hw : w ∈ K.vertices) =>
    hd.ball_subset_and_disjoint_interior h34 hXfin hXc hFX hFbd hFc hFdisj hw (hB w hw)
      (hBfr w hw)
  refine Subset.antisymm (iUnion₂_subset fun v hv => (hA v hv).1) ?_
  have hYc : IsClosed (⋃ v ∈ K.vertices, B v) :=
    hd.tube.finite_vertices.isClosed_biUnion fun v hv => (hB v hv).isPolyhedron.isClosed
  obtain ⟨e₁, he₁, he₁c⟩ := hd.tube.hasEdge
  obtain ⟨v₀, hv₀e⟩ := Finset.card_pos.mp (by omega : 0 < e₁.card)
  have hv₀ : v₀ ∈ K.vertices :=
    K.down_closed he₁ (Finset.singleton_subset_iff.mpr hv₀e) (Finset.singleton_nonempty v₀)
  have hint : interior XK.space ⊆ interior (⋃ v ∈ K.vertices, B v) := by
    apply hXint.isPreconnected.subset_of_closure_inter_subset isOpen_interior
    · obtain ⟨z, hz⟩ := (hB v₀ hv₀).interior_nonempty
      exact ⟨z, interior_mono (hA v₀ hv₀).1 hz,
        interior_mono (subset_biUnion_of_mem (u := B) hv₀) hz⟩
    · rintro z ⟨hzc, hzX⟩
      have hzY : z ∈ ⋃ v ∈ K.vertices, B v :=
        hYc.closure_subset (closure_mono interior_subset hzc)
      obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.mp hzY
      by_cases hzi : z ∈ interior (B w)
      · exact interior_mono (subset_biUnion_of_mem (u := B) hw) hzi
      · have hzfr : z ∈ frontier (B w) := ⟨subset_closure hzw, hzi⟩
        rw [hBfr w hw] at hzfr
        have hzX' : z ∉ frontier XK.space := fun h' => h'.2 hzX
        rcases hzfr with h' | h'
        · exact absurd h'.2 hzX'
        · obtain ⟨e, he, hzF⟩ := mem_iUnion₂.mp h'
          exact hd.mem_interior_iUnion_balls_of_mem_disk h34 hXfin hXc hFX hFbd hFc hFcl hFdisj
            hB hBfr hpt he.1 he.2.1 hzF hzX'
  intro z hzX
  by_cases hzi : z ∈ interior XK.space
  · exact interior_subset (hint hzi)
  · have hzfr : z ∈ frontier XK.space := ⟨subset_closure hzX, hzi⟩
    have hzN : z ∈ N' := interior_subset (h2.subsetInterior hzX)
    rw [hd.coversTube] at hzN
    obtain ⟨v, hv, hzv⟩ := mem_iUnion₂.mp hzN
    have hzv' : z ∈ frontier (B v) := by
      rw [hBfr v hv]
      exact Or.inl ⟨hzv, hzfr⟩
    exact mem_iUnion₂.mpr ⟨v, hv, (hB v hv).isPolyhedron.isClosed.frontier_subset hzv'⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section33ExtensionBalls.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section33ExtensionLabels.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3} {C Cpp : E3 → Set E3}
  {D Dbd Ec Eint Ebd : Finset E3 → Set E3} {h : E3 → E3}
  {XK : Geometry.SimplicialComplex ℝ E3} {F : Finset E3 → Set E3} {B : E3 → Set E3}

theorem eq_empty_of_isPreconnected_of_closure_cover {X : Type*} [TopologicalSpace X]
    {S G Bd : Set X} (hS : IsPreconnected S) (hGS : G ⊆ S) (hBS : Bd ⊆ S) (hGne : G.Nonempty)
    (hcov : S ⊆ closure G ∪ closure Bd) (hdis : ∀ y ∈ S, y ∈ closure G → y ∉ closure Bd) :
    Bd = ∅ := by
  have hint : S ∩ (closure G ∩ closure Bd) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro y ⟨hyS, hyG, hyB⟩
    exact hdis y hyS hyG hyB
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hS _ _ isClosed_closure isClosed_closure
    hcov hint with h' | h'
  · apply eq_empty_of_forall_notMem
    intro b hb
    exact hdis b (hBS hb) (h' (hBS hb)) (subset_closure hb)
  · obtain ⟨g, hg⟩ := hGne
    exact absurd (h' (hGS hg)) (hdis g (hGS hg) (subset_closure hg))

theorem IsHandleDecompositionOfTube.mem_handlePiece_of_mem_interior_ball
    (hd : IsHandleDecompositionOfTube K N C D Dbd h N' Ec Eint Ebd Cpp)
    (h2 : IsPolyhedralTubeNeighborhood K h N' Ec Eint Ebd XK)
    (h34 : HasSinglePolygonTraces K h Ec XK.space) (hXc : IsConnected XK.spaceᶜ)
    (hXint : IsConnected (interior XK.space))
    (hXcl : frontier XK.space ⊆ closure (interior XK.space))
    (hFX : ∀ e ∈ K.faces, e.card = 2 → F e ⊆ XK.space)
    (hFbd : ∀ e ∈ K.faces, e.card = 2 → F e ∩ frontier XK.space = Ec e ∩ frontier XK.space)
    (hFc : ∀ e ∈ K.faces, e.card = 2 → IsPreconnected (F e))
    (hFcl : ∀ e ∈ K.faces, e.card = 2 → IsClosed (F e))
    (hFdisj : ∀ e ∈ K.faces, e.card = 2 → ∀ e' ∈ K.faces, e'.card = 2 → e ≠ e' →
      Disjoint (F e) (F e'))
    (hB : ∀ v ∈ K.vertices, IsPLBall 3 (B v))
    (hBfr : ∀ v ∈ K.vertices,
      frontier (B v) = (Cpp v ∩ frontier XK.space) ∪ ⋃ e ∈ edgesAt K v, F e)
    (hpt : ∀ v ∈ K.vertices,
      ∃ y ∈ Cpp v ∩ frontier XK.space, ∀ e ∈ K.faces, e.card = 2 → y ∉ Ec e)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hFsub : ∀ e ∈ K.faces, e.card = 2 → F e ⊆ Ec e ∪ Metric.ball (h (e.centroid ℝ id)) δ₀)
    (hFsup : ∀ e ∈ K.faces, e.card = 2 →
      (Ec e ∩ XK.space) \ Metric.ball (h (e.centroid ℝ id)) δ₀ ⊆ F e)
    (hball : ∀ e ∈ K.faces, e.card = 2 →
      Metric.ball (h (e.centroid ℝ id)) (2 * δ₀) ⊆ interior XK.space)
    (hsep : ∀ e ∈ K.faces, e.card = 2 → ∀ e' ∈ K.faces, e'.card = 2 → e ≠ e' →
      3 * δ₀ ≤ dist (h (e.centroid ℝ id)) (h (e'.centroid ℝ id)))
    {y : E3} (hyX : y ∈ interior XK.space)
    (hyb : ∀ e ∈ K.faces, e.card = 2 → δ₀ < dist y (h (e.centroid ℝ id)))
    (hyE : ∀ e ∈ K.faces, e.card = 2 → y ∉ Ec e) {x : E3} (hx : x ∈ K.vertices)
    (hyx : y ∈ interior (B x)) : y ∈ Cpp x := by
  have hXfin := h2.facesFinite
  have hEfin : {e : Finset E3 | e ∈ K.faces ∧ e.card = 2}.Finite :=
    hd.tube.facesFinite.subset fun e he => he.1
  have hEcl : ∀ e ∈ K.faces, e.card = 2 → IsClosed (Ec e) := fun e he hc => by
    have hpc := hd.pseudoCell e he hc
    rw [hpc.carrierEq, ← hpc.closureEq]
    exact isClosed_closure
  have hEUc : IsClosed (⋃ e ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2}, Ec e) :=
    hEfin.isClosed_biUnion fun e he => hEcl e he.1 he.2
  have hCppc : ∀ w ∈ K.vertices, IsClosed (Cpp w) := fun w hw => by
    rw [hd.componentClosure w hw]
    exact isClosed_closure
  have hA := fun w (hw : w ∈ K.vertices) =>
    hd.ball_subset_and_disjoint_interior h34 hXfin hXc hFX hFbd hFc hFdisj hw (hB w hw)
      (hBfr w hw)
  have hdisj : ∀ a ∈ K.vertices, ∀ b ∈ K.vertices, a ≠ b →
      Disjoint (interior (B a)) (interior (B b)) := fun a ha b hb hab =>
    hd.disjoint_interior_balls h34 hXfin hXc hFX hFbd hFc hFdisj hB hBfr hpt ha hb hab
  have hcover := hd.iUnion_balls_eq h2 h34 hXc hXint hFX hFbd hFc hFcl hFdisj hB hBfr hpt
  obtain ⟨Ω, hΩdef⟩ : ∃ Ω : Set E3, Ω = interior XK.space \
      ⋃ e ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2},
        Metric.closedBall (h (e.centroid ℝ id)) δ₀ := ⟨_, rfl⟩
  have hΩ : ∀ z, z ∈ Ω ↔ z ∈ interior XK.space ∧
      ∀ e ∈ K.faces, e.card = 2 → δ₀ < dist z (h (e.centroid ℝ id)) := by
    intro z
    rw [hΩdef, mem_sdiff, mem_iUnion₂]
    constructor
    · rintro ⟨hz, hn⟩
      exact ⟨hz, fun e he hc => not_le.mp fun hle =>
        hn ⟨e, ⟨he, hc⟩, Metric.mem_closedBall.mpr hle⟩⟩
    · rintro ⟨hz, hd'⟩
      refine ⟨hz, ?_⟩
      rintro ⟨e, he, hze⟩
      exact (not_le.mpr (hd' e he.1 he.2)) (Metric.mem_closedBall.mp hze)
  have hΩc : IsConnected Ω := by
    rw [hΩdef]
    exact isConnected_sdiff_biUnion_closedBall hEfin hXint isOpen_interior
      (fun e => h (e.centroid ℝ id)) hδ₀ (fun e he => hball e he.1 he.2)
      (fun e he e' he' hne => hsep e he.1 he.2 e' he'.1 he'.2 hne)
  have hΩo : IsOpen Ω := by
    rw [hΩdef]
    exact isOpen_interior.sdiff (hEfin.isClosed_biUnion fun e _ => Metric.isClosed_closedBall)
  have hFΩ : ∀ e ∈ K.faces, e.card = 2 → ∀ z ∈ Ω, (z ∈ F e ↔ z ∈ Ec e) := by
    intro e he hc z hz
    obtain ⟨hzX, hzd⟩ := (hΩ z).mp hz
    have hzb : z ∉ Metric.ball (h (e.centroid ℝ id)) δ₀ := fun hb =>
      lt_asymm (Metric.mem_ball.mp hb) (hzd e he hc)
    constructor
    · intro hzF
      rcases hFsub e he hc hzF with h' | h'
      · exact h'
      · exact absurd h' hzb
    · intro hzE
      exact hFsup e he hc ⟨⟨hzE, interior_subset hzX⟩, hzb⟩
  have hCuniq : ∀ q : E3, (∀ e ∈ K.faces, e.card = 2 → q ∉ Ec e) →
      ∀ w ∈ K.vertices, ∀ w' ∈ K.vertices, q ∈ Cpp w → q ∈ Cpp w' → w = w' := by
    intro q hq w hw w' hw' h1 h2'
    by_contra hne
    obtain ⟨e, he, hqe⟩ :=
      mem_iUnion₂.mp (hd.handlePiece_inter_subset_pseudoCells hw hw' hne ⟨h1, h2'⟩)
    exact hq e he.1 he.2 hqe
  have hlab : ∀ Z : Set E3, IsPreconnected Z → Z.Nonempty → Z ⊆ Ω →
      (∀ z ∈ Z, ∀ e ∈ K.faces, e.card = 2 → z ∉ Ec e) →
      ∃ a ∈ K.vertices, Z ⊆ interior (B a) ∧ ∃ w ∈ K.vertices, Z ⊆ Cpp w := by
    intro Z hZ hZne hZΩ hZE
    obtain ⟨z, hz⟩ := hZne
    have hzX := ((hΩ z).mp (hZΩ hz)).1
    have hzY : z ∈ ⋃ v ∈ K.vertices, B v := by
      rw [hcover]
      exact interior_subset hzX
    obtain ⟨a, ha, hza⟩ := mem_iUnion₂.mp hzY
    have hZfr : Disjoint Z (frontier (B a)) := by
      rw [hBfr a ha, disjoint_union_right]
      refine ⟨disjoint_left.mpr fun q hq hq' => ?_,
        disjoint_iUnion₂_right.mpr fun e he => disjoint_left.mpr fun q hq hqF => ?_⟩
      · exact hq'.2.2 ((hΩ q).mp (hZΩ hq)).1
      · exact hZE q hq e he.1 he.2.1 ((hFΩ e he.1 he.2.1 q (hZΩ hq)).mp hqF)
    have hzI : z ∈ interior (B a) := by
      by_contra hn
      exact disjoint_left.mp hZfr hz ⟨subset_closure hza, hn⟩
    refine ⟨a, ha, subset_interior_of_isPreconnected_of_disjoint_frontier hZ hZfr ⟨z, hz, hzI⟩, ?_⟩
    have hZN : Z ⊆ interior N' := fun q hq =>
      h2.subsetInterior (interior_subset ((hΩ q).mp (hZΩ hq)).1)
    have hZEU : Disjoint Z (⋃ e ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2}, Ec e) :=
      disjoint_left.mpr fun q hq hqE => by
        obtain ⟨e, he, hqe⟩ := mem_iUnion₂.mp hqE
        exact hZE q hq e he.1 he.2 hqe
    exact hd.exists_subset_handlePiece hZ ⟨z, hz⟩ hZN hZEU
  obtain ⟨G, hG⟩ : ∃ G : Set E3, ∀ q, q ∈ G ↔ q ∈ Ω ∧
      (∀ e ∈ K.faces, e.card = 2 → q ∉ Ec e) ∧
      ∃ w ∈ K.vertices, q ∈ interior (B w) ∧ q ∈ Cpp w :=
    ⟨{q | q ∈ Ω ∧ (∀ e ∈ K.faces, e.card = 2 → q ∉ Ec e) ∧
      ∃ w ∈ K.vertices, q ∈ interior (B w) ∧ q ∈ Cpp w}, fun q => Iff.rfl⟩
  obtain ⟨Bd, hBd⟩ : ∃ Bd : Set E3, ∀ q, q ∈ Bd ↔ q ∈ Ω ∧
      (∀ e ∈ K.faces, e.card = 2 → q ∉ Ec e) ∧
      ∃ w ∈ K.vertices, ∃ w' ∈ K.vertices, w ≠ w' ∧ q ∈ interior (B w) ∧ q ∈ Cpp w' :=
    ⟨{q | q ∈ Ω ∧ (∀ e ∈ K.faces, e.card = 2 → q ∉ Ec e) ∧
      ∃ w ∈ K.vertices, ∃ w' ∈ K.vertices, w ≠ w' ∧ q ∈ interior (B w) ∧ q ∈ Cpp w'},
      fun q => Iff.rfl⟩
  have hGB : ∀ Z : Set E3, IsPreconnected Z → Z.Nonempty → Z ⊆ Ω →
      (∀ z ∈ Z, ∀ e ∈ K.faces, e.card = 2 → z ∉ Ec e) → Z ⊆ G ∨ Z ⊆ Bd := by
    intro Z hZ hZne hZΩ hZE
    obtain ⟨a, ha, hZa, w, hw, hZw⟩ := hlab Z hZ hZne hZΩ hZE
    by_cases haw : a = w
    · left
      intro q hq
      exact (hG q).mpr ⟨hZΩ hq, hZE q hq, a, ha, hZa hq, haw ▸ hZw hq⟩
    · right
      intro q hq
      exact (hBd q).mpr ⟨hZΩ hq, hZE q hq, a, ha, w, hw, haw, hZa hq, hZw hq⟩
  have hGBdisj : Disjoint G Bd := by
    rw [disjoint_left]
    intro q hqG hqB
    obtain ⟨-, hqE, w, hw, hqw, hqCw⟩ := (hG q).mp hqG
    obtain ⟨-, -, a, ha, a', ha', haa', hqa, hqCa'⟩ := (hBd q).mp hqB
    have hwa : w = a := by
      by_contra hne
      exact disjoint_left.mp (hdisj w hw a ha hne) hqw hqa
    exact haa' (hwa.symm.trans (hCuniq q hqE w hw a' ha' hqCw hqCa'))
  have hGsub : ∀ q ∈ G, (∀ e ∈ K.faces, e.card = 2 → q ∉ Ec e) := fun q hq => ((hG q).mp hq).2.1
  have hBsub : ∀ q ∈ Bd, (∀ e ∈ K.faces, e.card = 2 → q ∉ Ec e) :=
    fun q hq => ((hBd q).mp hq).2.1
  have hopen : ∀ q ∈ Ω, (∀ e ∈ K.faces, e.card = 2 → q ∉ Ec e) →
      ∃ W ∈ 𝓝 q, W ⊆ G ∨ W ⊆ Bd := by
    intro q hqΩ hqE
    have hO : IsOpen (Ω \ ⋃ e ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2}, Ec e) :=
      hΩo.sdiff hEUc
    have hqO : q ∈ Ω \ ⋃ e ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2}, Ec e := by
      refine ⟨hqΩ, fun h' => ?_⟩
      obtain ⟨e, he, hqe⟩ := mem_iUnion₂.mp h'
      exact hqE e he.1 he.2 hqe
    obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.mp hO q hqO
    refine ⟨Metric.ball q r, Metric.ball_mem_nhds q hr, hGB _ (convex_ball q r).isPreconnected
      ⟨q, Metric.mem_ball_self hr⟩ (fun z hz => (hrO hz).1) fun z hz e he hc hze => ?_⟩
    exact (hrO hz).2 (mem_iUnion₂.mpr ⟨e, ⟨he, hc⟩, hze⟩)
  have hsides : ∀ q ∈ Ω, ∀ e ∈ K.faces, e.card = 2 → q ∈ Ec e →
      ∃ Cn ∈ 𝓝 q, Cn ⊆ Ω ∧ ∃ A₀ B₀ : Set E3, IsConnected A₀ ∧ IsConnected B₀ ∧
        A₀ ∪ B₀ = Cn \ Ec e ∧ q ∈ closure A₀ ∧ q ∈ closure B₀ ∧
        (A₀ ⊆ G ∨ A₀ ⊆ Bd) ∧ (B₀ ⊆ G ∨ B₀ ⊆ Bd) := by
    intro q hq e he hc hqe
    have hpc := hd.pseudoCell e he hc
    obtain ⟨hqX, hqd⟩ := (hΩ q).mp hq
    have hqI : q ∈ Eint e := by
      have hq' := hqe
      rw [hpc.carrierEq] at hq'
      rcases hq' with h' | h'
      · exact h'
      · exact absurd (interior_subset hqX) (disjoint_left.mp (h2.rimDisjoint e he hc) h')
    have hqP : q ≠ h (e.centroid ℝ id) := by
      intro hqP
      have := hqd e he hc
      rw [hqP, dist_self] at this
      linarith
    have hOthc : IsClosed
        (⋃ e' ∈ {e' : Finset E3 | e' ∈ K.faces ∧ e'.card = 2 ∧ e' ≠ e}, Ec e') :=
      (hEfin.subset (t := {e' : Finset E3 | e' ∈ K.faces ∧ e'.card = 2 ∧ e' ≠ e})
        fun e' h' => ⟨h'.1, h'.2.1⟩).isClosed_biUnion
        fun e' h' => hEcl e' h'.1 h'.2.1
    have hqOth : q ∉ ⋃ e' ∈ {e' : Finset E3 | e' ∈ K.faces ∧ e'.card = 2 ∧ e' ≠ e}, Ec e' := by
      intro h'
      obtain ⟨e', he', hqe'⟩ := mem_iUnion₂.mp h'
      exact disjoint_left.mp (hd.pseudoCellDisjoint e he hc e' he'.1 he'.2.1 (Ne.symm he'.2.2))
        hqe hqe'
    have hU : Ω \ ⋃ e' ∈ {e' : Finset E3 | e' ∈ K.faces ∧ e'.card = 2 ∧ e' ≠ e}, Ec e' ∈ 𝓝 q :=
      (hΩo.sdiff hOthc).mem_nhds ⟨hq, hqOth⟩
    obtain ⟨Cn, hCn, hCU, A₀, B₀, hA₀, hB₀, hAB, hcA, hcB⟩ :=
      hpc.exists_connected_neighborhood_pair_sdiff hqI hqP hU
    have hside : ∀ Z : Set E3, IsConnected Z → Z ⊆ A₀ ∪ B₀ → Z ⊆ G ∨ Z ⊆ Bd := by
      intro Z hZ hZs
      rw [hAB] at hZs
      refine hGB Z hZ.isPreconnected hZ.nonempty (fun z hz => (hCU (hZs hz).1).1) ?_
      intro z hz e' he' hc' hze'
      by_cases hee : e' = e
      · exact (hZs hz).2 (hee ▸ hze')
      · exact (hCU (hZs hz).1).2 (mem_iUnion₂.mpr ⟨e', ⟨he', hc', hee⟩, hze'⟩)
    exact ⟨Cn, hCn, fun z hz => (hCU hz).1, A₀, B₀, hA₀, hB₀, hAB,
      hcA ⟨mem_of_mem_nhds hCn, hqe⟩, hcB ⟨mem_of_mem_nhds hCn, hqe⟩,
      hside A₀ hA₀ subset_union_left, hside B₀ hB₀ subset_union_right⟩
  have hcov : Ω ⊆ closure G ∪ closure Bd := by
    intro q hq
    by_cases hqE : ∀ e ∈ K.faces, e.card = 2 → q ∉ Ec e
    · obtain ⟨W, hW, hW'⟩ := hopen q hq hqE
      rcases hW' with h' | h'
      · exact Or.inl (subset_closure (h' (mem_of_mem_nhds hW)))
      · exact Or.inr (subset_closure (h' (mem_of_mem_nhds hW)))
    · push Not at hqE
      obtain ⟨e, he, hc, hqe⟩ := hqE
      obtain ⟨Cn, -, -, A₀, -, -, -, -, hqA, -, hAGB, -⟩ := hsides q hq e he hc hqe
      rcases hAGB with h' | h'
      · exact Or.inl (closure_mono h' hqA)
      · exact Or.inr (closure_mono h' hqA)
  have hcontra : ∀ q ∈ Ω, ∀ e ∈ K.faces, e.card = 2 → q ∈ Ec e → ∀ Cn ∈ 𝓝 q, Cn ⊆ Ω →
      ∀ Z₁ Z₂ : Set E3, Z₁ ∪ Z₂ = Cn \ Ec e → IsConnected Z₁ → IsConnected Z₂ → Z₁ ⊆ G →
      Z₂ ⊆ Bd → q ∈ closure Z₁ → q ∈ closure Z₂ → False := by
    intro q hq e he hc hqe Cn hCn hCnΩ Z₁ Z₂ hZ hZ₁ hZ₂ hZ₁G hZ₂B hq₁ hq₂
    obtain ⟨z₁, hz₁⟩ := hZ₁.nonempty
    obtain ⟨-, hz₁E, x₁, hx₁, hz₁x, hz₁C⟩ := (hG z₁).mp (hZ₁G hz₁)
    obtain ⟨z₂, hz₂⟩ := hZ₂.nonempty
    obtain ⟨-, hz₂E, x₂, hx₂, w₂, hw₂, hxw₂, hz₂x, hz₂C⟩ := (hBd z₂).mp (hZ₂B hz₂)
    obtain ⟨a₁, ha₁, hZa₁, c₁, hc₁, hZc₁⟩ := hlab Z₁ hZ₁.isPreconnected hZ₁.nonempty
      (fun z hz => ((hG z).mp (hZ₁G hz)).1) (fun z hz => hGsub z (hZ₁G hz))
    obtain ⟨a₂, ha₂, hZa₂, c₂, hc₂, hZc₂⟩ := hlab Z₂ hZ₂.isPreconnected hZ₂.nonempty
      (fun z hz => ((hBd z).mp (hZ₂B hz)).1) (fun z hz => hBsub z (hZ₂B hz))
    have ha₁x : a₁ = x₁ := by
      by_contra hne
      exact disjoint_left.mp (hdisj a₁ ha₁ x₁ hx₁ hne) (hZa₁ hz₁) hz₁x
    have hc₁x : c₁ = x₁ := hCuniq z₁ hz₁E c₁ hc₁ x₁ hx₁ (hZc₁ hz₁) hz₁C
    have ha₂x : a₂ = x₂ := by
      by_contra hne
      exact disjoint_left.mp (hdisj a₂ ha₂ x₂ hx₂ hne) (hZa₂ hz₂) hz₂x
    have hc₂w : c₂ = w₂ := hCuniq z₂ hz₂E c₂ hc₂ w₂ hw₂ (hZc₂ hz₂) hz₂C
    rw [ha₁x] at hZa₁
    rw [hc₁x] at hZc₁
    rw [ha₂x] at hZa₂
    rw [hc₂w] at hZc₂
    have hqF : q ∈ F e := (hFΩ e he hc q hq).mpr hqe
    have hmemE : ∀ w ∈ K.vertices, q ∈ Cpp w → w ∈ e := by
      intro w hw hqw
      by_contra hwe
      have hqwe : q ∈ Cpp w ∩ Ec e := ⟨hqw, hqe⟩
      rw [hd.handlePiece_inter_pseudoCell_eq_empty hw he hc hwe] at hqwe
      exact hqwe
    have hx₁e : x₁ ∈ e := hmemE x₁ hx₁ ((hCppc x₁ hx₁).closure_subset (closure_mono hZc₁ hq₁))
    have hw₂e : w₂ ∈ e := hmemE w₂ hw₂ ((hCppc w₂ hw₂).closure_subset (closure_mono hZc₂ hq₂))
    have hx₂e : x₂ ∈ e := by
      have hqB : q ∈ B x₂ := (hB x₂ hx₂).isPolyhedron.isClosed.closure_subset
        (closure_mono (hZa₂.trans interior_subset) hq₂)
      have hqni : q ∉ interior (B x₂) := fun hi =>
        disjoint_left.mp ((hA x₂ hx₂).2.2 e he hc) hi hqF
      have hqfr : q ∈ frontier (B x₂) := ⟨subset_closure hqB, hqni⟩
      rw [hBfr x₂ hx₂] at hqfr
      rcases hqfr with h' | h'
      · exact absurd ((hΩ q).mp hq).1 h'.2.2
      · obtain ⟨e', he', hqe'⟩ := mem_iUnion₂.mp h'
        by_cases hee : e' = e
        · exact hee ▸ he'.2.2
        · exact absurd hqe' (disjoint_left.mp (hFdisj e he hc e' he'.1 he'.2.1 (Ne.symm hee)) hqF)
    have hx₁₂ : x₁ ≠ x₂ := by
      intro heq
      obtain ⟨t, hte, htx⟩ := Finset.exists_mem_ne (by omega : 1 < e.card) x₁
      have ht : t ∈ K.vertices :=
        K.down_closed he (Finset.singleton_subset_iff.mpr hte) (Finset.singleton_nonempty t)
      have hqt : q ∈ closure (interior (B t)) := by
        rw [(hB t ht).closure_interior]
        have hqtf : q ∈ frontier (B t) := by
          rw [hBfr t ht]
          exact Or.inr (mem_iUnion₂.mpr ⟨e, ⟨he, hc, hte⟩, hqF⟩)
        exact (hB t ht).isPolyhedron.isClosed.frontier_subset hqtf
      obtain ⟨p, hpC, hpt'⟩ := mem_closure_iff_nhds.mp hqt Cn hCn
      have hpE : p ∉ Ec e := fun hpe =>
        disjoint_left.mp ((hA t ht).2.2 e he hc) hpt' ((hFΩ e he hc p (hCnΩ hpC)).mpr hpe)
      have hpZ : p ∈ Z₁ ∪ Z₂ := by
        rw [hZ]
        exact ⟨hpC, hpE⟩
      have hpx : p ∈ interior (B x₁) := by
        rcases hpZ with hp | hp
        · exact hZa₁ hp
        · rw [heq]
          exact hZa₂ hp
      exact disjoint_left.mp (hdisj t ht x₁ hx₁ htx) hpt' hpx
    have hw₂x₁ : w₂ = x₁ := by
      rcases mem_or_mem_of_card_eq_two hc hx₁e hx₂e hx₁₂ hw₂e with h' | h'
      · exact h'
      · exact absurd h'.symm hxw₂
    have hqCx₂ : q ∈ Cpp x₂ := hd.pseudoCell_subset_handlePiece he hc hx₂e hqe
    rw [hd.componentClosure x₂ hx₂] at hqCx₂
    obtain ⟨p, hpC, hpG⟩ := mem_closure_iff_nhds.mp hqCx₂ Cn hCn
    have hpNE := connectedComponentIn_subset _ _ hpG
    have hpE' : ∀ e' ∈ K.faces, e'.card = 2 → p ∉ Ec e' := fun e' he' hc' hpe' =>
      hpNE.2 (mem_iUnion₂.mpr ⟨e', ⟨he', hc'⟩, hpe'⟩)
    have hpZ : p ∈ Z₁ ∪ Z₂ := by
      rw [hZ]
      exact ⟨hpC, hpE' e he hc⟩
    have hpx₁ : p ∈ Cpp x₁ := by
      rcases hpZ with hp | hp
      · exact hZc₁ hp
      · rw [← hw₂x₁]
        exact hZc₂ hp
    have hpx₂ : p ∈ Cpp x₂ := by
      rw [hd.componentClosure x₂ hx₂]
      exact subset_closure hpG
    exact hx₁₂ (hCuniq p hpE' x₁ hx₁ x₂ hx₂ hpx₁ hpx₂)
  have hdis : ∀ q ∈ Ω, q ∈ closure G → q ∉ closure Bd := by
    intro q hq hqG hqB
    by_cases hqE : ∀ e ∈ K.faces, e.card = 2 → q ∉ Ec e
    · obtain ⟨W, hW, hW'⟩ := hopen q hq hqE
      rcases hW' with h' | h'
      · obtain ⟨z, hzW, hzB⟩ := mem_closure_iff_nhds.mp hqB W hW
        exact disjoint_left.mp hGBdisj (h' hzW) hzB
      · obtain ⟨z, hzW, hzG⟩ := mem_closure_iff_nhds.mp hqG W hW
        exact disjoint_left.mp hGBdisj hzG (h' hzW)
    · push Not at hqE
      obtain ⟨e, he, hc, hqe⟩ := hqE
      obtain ⟨Cn, hCn, hCnΩ, A₀, B₀, hA₀, hB₀, hAB, hqA, hqB', hAGB, hBGB⟩ :=
        hsides q hq e he hc hqe
      have hmeetG : (A₀ ∩ G).Nonempty ∨ (B₀ ∩ G).Nonempty := by
        obtain ⟨z, hzC, hzS⟩ := mem_closure_iff_nhds.mp hqG Cn hCn
        have hz : z ∈ A₀ ∪ B₀ := by
          rw [hAB]
          exact ⟨hzC, hGsub z hzS e he hc⟩
        rcases hz with h' | h'
        · exact Or.inl ⟨z, h', hzS⟩
        · exact Or.inr ⟨z, h', hzS⟩
      have hmeetB : (A₀ ∩ Bd).Nonempty ∨ (B₀ ∩ Bd).Nonempty := by
        obtain ⟨z, hzC, hzS⟩ := mem_closure_iff_nhds.mp hqB Cn hCn
        have hz : z ∈ A₀ ∪ B₀ := by
          rw [hAB]
          exact ⟨hzC, hBsub z hzS e he hc⟩
        rcases hz with h' | h'
        · exact Or.inl ⟨z, h', hzS⟩
        · exact Or.inr ⟨z, h', hzS⟩
      have hresG : ∀ Z : Set E3, (Z ⊆ G ∨ Z ⊆ Bd) → (Z ∩ G).Nonempty → Z ⊆ G :=
        fun Z hZ hne => hZ.resolve_right fun hZB => by
          obtain ⟨z, hzZ, hzG⟩ := hne
          exact disjoint_left.mp hGBdisj hzG (hZB hzZ)
      have hresB : ∀ Z : Set E3, (Z ⊆ G ∨ Z ⊆ Bd) → (Z ∩ Bd).Nonempty → Z ⊆ Bd :=
        fun Z hZ hne => hZ.resolve_left fun hZG => by
          obtain ⟨z, hzZ, hzB⟩ := hne
          exact disjoint_left.mp hGBdisj (hZG hzZ) hzB
      rcases hmeetG with hAG | hBG
      · have hAG' := hresG A₀ hAGB hAG
        rcases hmeetB with hABd | hBBd
        · obtain ⟨z, hzA, hzB⟩ := hABd
          exact disjoint_left.mp hGBdisj (hAG' hzA) hzB
        · exact hcontra q hq e he hc hqe Cn hCn hCnΩ A₀ B₀ hAB hA₀ hB₀ hAG'
            (hresB B₀ hBGB hBBd) hqA hqB'
      · have hBG' := hresG B₀ hBGB hBG
        rcases hmeetB with hABd | hBBd
        · exact hcontra q hq e he hc hqe Cn hCn hCnΩ B₀ A₀ (by rw [union_comm]; exact hAB) hB₀
            hA₀ hBG' (hresB A₀ hAGB hABd) hqB' hqA
        · obtain ⟨z, hzB, hzBd⟩ := hBBd
          exact disjoint_left.mp hGBdisj (hBG' hzB) hzBd
  have hGne : G.Nonempty := by
    let _ : Finite XK.faces := hXfin.to_subtype
    obtain ⟨e₁, he₁, he₁c⟩ := hd.tube.hasEdge
    obtain ⟨v₀, hv₀e⟩ := Finset.card_pos.mp (by omega : 0 < e₁.card)
    have hv₀ : v₀ ∈ K.vertices :=
      K.down_closed he₁ (Finset.singleton_subset_iff.mpr hv₀e) (Finset.singleton_nonempty v₀)
    obtain ⟨y₀, ⟨hy₀C, hy₀X⟩, hy₀E⟩ := hpt v₀ hv₀
    have hXcl' : IsClosed XK.space := (isPolyhedron_space XK).isClosed
    have hFUc : IsClosed (⋃ e ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2}, F e) :=
      hEfin.isClosed_biUnion fun e he => hFcl e he.1 he.2
    have hy₀F : y₀ ∉ ⋃ e ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2}, F e := by
      intro h'
      obtain ⟨e, he, hy₀e⟩ := mem_iUnion₂.mp h'
      have hy₀e' : y₀ ∈ F e ∩ frontier XK.space := ⟨hy₀e, hy₀X⟩
      rw [hFbd e he.1 he.2] at hy₀e'
      exact hy₀E e he.1 he.2 hy₀e'.1
    have hy₀EU : y₀ ∉ ⋃ e ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2}, Ec e := by
      intro h'
      obtain ⟨e, he, hy₀e⟩ := mem_iUnion₂.mp h'
      exact hy₀E e he.1 he.2 hy₀e
    have hy₀N : y₀ ∈ interior N' := h2.subsetInterior (hXcl'.frontier_subset hy₀X)
    have hU₀ : Metric.ball y₀ (δ₀ / 2) ∩ interior N' ∩
        (⋃ e ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2}, Ec e)ᶜ ∩
        (⋃ e ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2}, F e)ᶜ ∈ 𝓝 y₀ :=
      Filter.inter_mem (Filter.inter_mem (Filter.inter_mem
        (Metric.ball_mem_nhds y₀ (by linarith)) (isOpen_interior.mem_nhds hy₀N))
        (hEUc.isOpen_compl.mem_nhds hy₀EU)) (hFUc.isOpen_compl.mem_nhds hy₀F)
    obtain ⟨Cn, hCn, hCU, A₀, B₀, hA₀, hB₀, hAB, hcA, hcB⟩ :=
      exists_connected_neighborhood_pair_sdiff_frontier_space hXfin h2.isManifold hy₀X hU₀
    obtain ⟨p, hpC, hpI⟩ := mem_closure_iff_nhds.mp (hXcl hy₀X) Cn hCn
    have hfar : ∀ e ∈ K.faces, e.card = 2 → 2 * δ₀ ≤ dist y₀ (h (e.centroid ℝ id)) := by
      intro e he hc
      by_contra hlt
      push Not at hlt
      exact hy₀X.2 (hball e he hc (Metric.mem_ball.mpr hlt))
    have hZG : ∀ Z : Set E3, IsConnected Z → Z ⊆ A₀ ∪ B₀ → y₀ ∈ closure Z → p ∈ Z →
        G.Nonempty := by
      intro Z hZ hZs hy₀Z hpZ
      rw [hAB] at hZs
      have hZX : Z ⊆ interior XK.space := by
        have hcomp := compl_frontier_eq_interior_union_compl hXcl'
        rcases hZ.isPreconnected.subset_or_subset isOpen_interior hXcl'.isOpen_compl
          (disjoint_compl_right.mono_left interior_subset)
          (by rw [← hcomp]; exact fun z hz => (hZs hz).2) with h' | h'
        · exact h'
        · exact absurd (interior_subset hpI) (h' hpZ)
      have hZΩ : Z ⊆ Ω := by
        intro z hz
        refine (hΩ z).mpr ⟨hZX hz, fun e he hc => ?_⟩
        have h1 := hfar e he hc
        have h2' : dist z y₀ < δ₀ / 2 := Metric.mem_ball.mp (hCU (hZs hz).1).1.1.1
        have h3 := dist_triangle y₀ z (h (e.centroid ℝ id))
        rw [dist_comm y₀ z] at h3
        linarith
      have hZE : ∀ z ∈ Z, ∀ e ∈ K.faces, e.card = 2 → z ∉ Ec e := fun z hz e he hc hze =>
        (hCU (hZs hz).1).1.2 (mem_iUnion₂.mpr ⟨e, ⟨he, hc⟩, hze⟩)
      obtain ⟨a, ha, hZa, w, hw, hZw⟩ := hlab Z hZ.isPreconnected hZ.nonempty hZΩ hZE
      have hy₀w : y₀ ∈ Cpp w := (hCppc w hw).closure_subset (closure_mono hZw hy₀Z)
      have hwv : w = v₀ := hCuniq y₀ hy₀E w hw v₀ hv₀ hy₀w hy₀C
      have hy₀a : y₀ ∈ Cpp a := by
        have hy₀B : y₀ ∈ B a := (hB a ha).isPolyhedron.isClosed.closure_subset
          (closure_mono (hZa.trans interior_subset) hy₀Z)
        have hni : y₀ ∉ interior (B a) := fun hi => disjoint_left.mp (hA a ha).2.1 hi hy₀X
        have hfr : y₀ ∈ frontier (B a) := ⟨subset_closure hy₀B, hni⟩
        rw [hBfr a ha] at hfr
        rcases hfr with h' | h'
        · exact h'.1
        · obtain ⟨e, he, hye⟩ := mem_iUnion₂.mp h'
          exact absurd (mem_iUnion₂.mpr ⟨e, ⟨he.1, he.2.1⟩, hye⟩) hy₀F
      have hav : a = v₀ := hCuniq y₀ hy₀E a ha v₀ hv₀ hy₀a hy₀C
      refine ⟨p, (hG p).mpr ⟨hZΩ hpZ, hZE p hpZ, a, ha, hZa hpZ, ?_⟩⟩
      rw [hav, ← hwv]
      exact hZw hpZ
    have hpAB : p ∈ A₀ ∪ B₀ := by
      rw [hAB]
      exact ⟨hpC, fun hpf => hpf.2 hpI⟩
    rcases hpAB with hpA | hpB
    · exact hZG A₀ hA₀ subset_union_left (hcA ⟨mem_of_mem_nhds hCn, hy₀X⟩) hpA
    · exact hZG B₀ hB₀ subset_union_right (hcB ⟨mem_of_mem_nhds hCn, hy₀X⟩) hpB
  have hBd0 : Bd = ∅ := eq_empty_of_isPreconnected_of_closure_cover hΩc.isPreconnected
    (fun q hq => ((hG q).mp hq).1) (fun q hq => ((hBd q).mp hq).1) hGne hcov hdis
  have hyΩ : y ∈ Ω := (hΩ y).mpr ⟨hyX, hyb⟩
  have hyN : y ∈ N' := interior_subset (h2.subsetInterior (interior_subset hyX))
  rw [hd.coversTube] at hyN
  obtain ⟨w, hw, hyw⟩ := mem_iUnion₂.mp hyN
  by_cases hxw : x = w
  · rw [hxw]
    exact hyw
  · have hyB : y ∈ Bd := (hBd y).mpr ⟨hyΩ, hyE, x, hx, w, hw, hxw, hyx, hyw⟩
    rw [hBd0] at hyB
    exact absurd hyB (notMem_empty y)

theorem IsHandleDecompositionOfTube.mem_interior_ball_of_vertex
    (hd : IsHandleDecompositionOfTube K N C D Dbd h N' Ec Eint Ebd Cpp)
    (h2 : IsPolyhedralTubeNeighborhood K h N' Ec Eint Ebd XK)
    (h34 : HasSinglePolygonTraces K h Ec XK.space) (hXc : IsConnected XK.spaceᶜ)
    (hXint : IsConnected (interior XK.space))
    (hXcl : frontier XK.space ⊆ closure (interior XK.space))
    (hFX : ∀ e ∈ K.faces, e.card = 2 → F e ⊆ XK.space)
    (hFbd : ∀ e ∈ K.faces, e.card = 2 → F e ∩ frontier XK.space = Ec e ∩ frontier XK.space)
    (hFc : ∀ e ∈ K.faces, e.card = 2 → IsPreconnected (F e))
    (hFcl : ∀ e ∈ K.faces, e.card = 2 → IsClosed (F e))
    (hFdisj : ∀ e ∈ K.faces, e.card = 2 → ∀ e' ∈ K.faces, e'.card = 2 → e ≠ e' →
      Disjoint (F e) (F e'))
    (hB : ∀ v ∈ K.vertices, IsPLBall 3 (B v))
    (hBfr : ∀ v ∈ K.vertices,
      frontier (B v) = (Cpp v ∩ frontier XK.space) ∪ ⋃ e ∈ edgesAt K v, F e)
    (hpt : ∀ v ∈ K.vertices,
      ∃ y ∈ Cpp v ∩ frontier XK.space, ∀ e ∈ K.faces, e.card = 2 → y ∉ Ec e)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hFsub : ∀ e ∈ K.faces, e.card = 2 → F e ⊆ Ec e ∪ Metric.ball (h (e.centroid ℝ id)) δ₀)
    (hFsup : ∀ e ∈ K.faces, e.card = 2 →
      (Ec e ∩ XK.space) \ Metric.ball (h (e.centroid ℝ id)) δ₀ ⊆ F e)
    (hball : ∀ e ∈ K.faces, e.card = 2 →
      Metric.ball (h (e.centroid ℝ id)) (2 * δ₀) ⊆ interior XK.space)
    (hsep : ∀ e ∈ K.faces, e.card = 2 → ∀ e' ∈ K.faces, e'.card = 2 → e ≠ e' →
      3 * δ₀ ≤ dist (h (e.centroid ℝ id)) (h (e'.centroid ℝ id)))
    (hvert : ∀ v ∈ K.vertices, ∀ e ∈ K.faces, e.card = 2 →
      δ₀ < dist (h v) (h (e.centroid ℝ id)))
    {v : E3} (hv : v ∈ K.vertices) : h v ∈ interior (B v) := by
  have hXfin := h2.facesFinite
  have ht := hd.tube
  have hKN : K.space ⊆ N :=
    (subset_interior_iff_mem_nhdsSet.mpr ht.isNeighborhood).trans interior_subset
  have hvK : ∀ w ∈ K.vertices, w ∈ K.space := fun w hw =>
    K.convexHull_subset_space hw (subset_convexHull ℝ _ (Finset.mem_singleton_self w))
  have hvX : h v ∈ interior XK.space :=
    subset_interior_iff_mem_nhdsSet.mpr h2.isNeighborhood (mem_image_of_mem h (hvK v hv))
  have hhv : ∀ w ∈ K.vertices, h w ∈ Cpp w := fun w hw => by
    have hw' : h w ∈ Cpp w ∩ h '' K.vertices := by
      rw [hd.oneVertex w hw]
      exact mem_singleton _
    exact hw'.1
  have hvE : ∀ e ∈ K.faces, e.card = 2 → h v ∉ Ec e := by
    intro e he hc hve
    obtain ⟨a, hae, b, hbe, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < e.card)
    have ha : a ∈ K.vertices :=
      K.down_closed he (Finset.singleton_subset_iff.mpr hae) (Finset.singleton_nonempty a)
    have hb : b ∈ K.vertices :=
      K.down_closed he (Finset.singleton_subset_iff.mpr hbe) (Finset.singleton_nonempty b)
    have hva : h v = h a := by
      have hva' : h v ∈ Cpp a ∩ h '' K.vertices :=
        ⟨hd.pseudoCell_subset_handlePiece he hc hae hve, mem_image_of_mem h hv⟩
      rw [hd.oneVertex a ha] at hva'
      exact hva'
    have hvb : h v = h b := by
      have hvb' : h v ∈ Cpp b ∩ h '' K.vertices :=
        ⟨hd.pseudoCell_subset_handlePiece he hc hbe hve, mem_image_of_mem h hv⟩
      rw [hd.oneVertex b hb] at hvb'
      exact hvb'
    exact hab (ht.injOn (hKN (hvK a ha)) (hKN (hvK b hb)) (hva.symm.trans hvb))
  have hcover := hd.iUnion_balls_eq h2 h34 hXc hXint hFX hFbd hFc hFcl hFdisj hB hBfr hpt
  have hvY : h v ∈ ⋃ w ∈ K.vertices, B w := by
    rw [hcover]
    exact interior_subset hvX
  obtain ⟨x, hx, hvx⟩ := mem_iUnion₂.mp hvY
  have hvF : ∀ e ∈ K.faces, e.card = 2 → h v ∉ F e := fun e he hc hvF => by
    rcases hFsub e he hc hvF with h' | h'
    · exact hvE e he hc h'
    · exact lt_asymm (Metric.mem_ball.mp h') (hvert v hv e he hc)
  have hvxi : h v ∈ interior (B x) := by
    by_contra hn
    have hfr : h v ∈ frontier (B x) := ⟨subset_closure hvx, hn⟩
    rw [hBfr x hx] at hfr
    rcases hfr with h' | h'
    · exact h'.2.2 hvX
    · obtain ⟨e, he, hve⟩ := mem_iUnion₂.mp h'
      exact hvF e he.1 he.2.1 hve
  have hvCx := hd.mem_handlePiece_of_mem_interior_ball h2 h34 hXc hXint hXcl hFX hFbd hFc hFcl
    hFdisj hB hBfr hpt hδ₀ hFsub hFsup hball hsep hvX (hvert v hv) hvE hx hvxi
  have hxv : x = v := by
    by_contra hne
    obtain ⟨e, he, hye⟩ :=
      mem_iUnion₂.mp (hd.handlePiece_inter_subset_pseudoCells hx hv hne ⟨hvCx, hhv v hv⟩)
    exact hvE e he.1 he.2 hye
  rw [hxv] at hvxi
  exact hvxi

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section33ExtensionLabels.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section33ExtensionSphereMaps.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3} {C Cpp : E3 → Set E3}
  {D Dbd Ec Eint Ebd : Finset E3 → Set E3} {h : E3 → E3}

theorem IsHandleDecompositionOfTube.vertex_image_notMem_pseudoCell
    (hd : IsHandleDecompositionOfTube K N C D Dbd h N' Ec Eint Ebd Cpp) {v : E3}
    (hv : v ∈ K.vertices) {e : Finset E3} (he : e ∈ K.faces) (hc : e.card = 2) :
    h v ∉ Ec e := by
  intro hve
  have ht := hd.tube
  have hKN : K.space ⊆ N :=
    (subset_interior_iff_mem_nhdsSet.mpr ht.isNeighborhood).trans interior_subset
  have hvK : ∀ w ∈ K.vertices, w ∈ K.space := fun w hw =>
    K.convexHull_subset_space hw (subset_convexHull ℝ _ (Finset.mem_singleton_self w))
  obtain ⟨a, hae, b, hbe, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < e.card)
  have ha : a ∈ K.vertices :=
    K.down_closed he (Finset.singleton_subset_iff.mpr hae) (Finset.singleton_nonempty a)
  have hb : b ∈ K.vertices :=
    K.down_closed he (Finset.singleton_subset_iff.mpr hbe) (Finset.singleton_nonempty b)
  have hva : h v = h a := by
    have hva' : h v ∈ Cpp a ∩ h '' K.vertices :=
      ⟨hd.pseudoCell_subset_handlePiece he hc hae hve, mem_image_of_mem h hv⟩
    rw [hd.oneVertex a ha] at hva'
    exact hva'
  have hvb : h v = h b := by
    have hvb' : h v ∈ Cpp b ∩ h '' K.vertices :=
      ⟨hd.pseudoCell_subset_handlePiece he hc hbe hve, mem_image_of_mem h hv⟩
    rw [hd.oneVertex b hb] at hvb'
    exact hvb'
  exact hab (ht.injOn (hKN (hvK a ha)) (hKN (hvK b hb)) (hva.symm.trans hvb))

theorem IsHandleDecompositionOfTube.exists_freeFace_image_notMem_pseudoCell
    (hd : IsHandleDecompositionOfTube K N C D Dbd h N' Ec Eint Ebd Cpp) {X : Set E3}
    {g : E3 → E3} (hg : IsPLHomeomorphOn g (frontier N) X)
    (hgA : ∀ v ∈ K.vertices, g '' (frontier (C v) ∩ frontier N) = Cpp v ∩ X)
    (hgD : ∀ e ∈ K.faces, e.card = 2 → g '' Dbd e = Ec e ∩ X) {v : E3} (hv : v ∈ K.vertices) :
    ∃ y ∈ Cpp v ∩ X, ∀ e ∈ K.faces, e.card = 2 → y ∉ Ec e := by
  obtain ⟨x, hxA, hxD⟩ := (hd.tube.freeFaceConnected v hv).nonempty
  refine ⟨g x, by rw [← hgA v hv]; exact mem_image_of_mem g hxA, fun e he hc hxe => ?_⟩
  by_cases hve : v ∈ e
  · have hxe' : g x ∈ Ec e ∩ X := ⟨hxe, (hg.bijOn.mapsTo hxA.2)⟩
    rw [← hgD e he hc] at hxe'
    obtain ⟨x', hx', hx'x⟩ := hxe'
    have hx'N : x' ∈ frontier N := by
      rw [← hd.tube.splitProper e he hc] at hx'
      exact hx'.2
    have hxx' : x' = x := hg.bijOn.injOn hx'N hxA.2 hx'x
    exact hxD (mem_iUnion₂.mpr ⟨e, ⟨he, hc, hve⟩, hxx' ▸ hx'⟩)
  · have hmem : g x ∈ Cpp v ∩ Ec e := by
      refine ⟨?_, hxe⟩
      have hgx : g x ∈ Cpp v ∩ X := by
        rw [← hgA v hv]
        exact mem_image_of_mem g hxA
      exact hgx.1
    rw [hd.handlePiece_inter_pseudoCell_eq_empty hv he hc hve] at hmem
    exact hmem

open Classical in
theorem IsHandleDecompositionOfTube.exists_sphere_maps
    (hd : IsHandleDecompositionOfTube K N C D Dbd h N' Ec Eint Ebd Cpp) {X : Set E3}
    {g : E3 → E3} (hg : IsPLHomeomorphOn g (frontier N) X)
    (hgA : ∀ v ∈ K.vertices, g '' (frontier (C v) ∩ frontier N) = Cpp v ∩ X)
    (hgD : ∀ e ∈ K.faces, e.card = 2 → g '' Dbd e = Ec e ∩ X)
    (hApoly : ∀ v ∈ K.vertices, IsPolyhedron (Cpp v ∩ X)) {F : Finset E3 → Set E3}
    (hF : ∀ e ∈ K.faces, e.card = 2 → ∃ r : (Fin 3 → ℝ) → E3,
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (F e) ∧ r '' stdSimplexBoundary 2 = Ec e ∩ X)
    (hFX : ∀ e ∈ K.faces, e.card = 2 → F e ∩ X = Ec e ∩ X)
    (hFdisj : ∀ e ∈ K.faces, e.card = 2 → ∀ e' ∈ K.faces, e'.card = 2 → e ≠ e' →
      Disjoint (F e) (F e')) :
    ∃ ψ : E3 → E3, EqOn ψ g (frontier N) ∧
      (∀ e ∈ K.faces, e.card = 2 → IsPLHomeomorphOn ψ (D e) (F e)) ∧
      ∀ v ∈ K.vertices,
        IsPLHomeomorphOn ψ (frontier (C v)) ((Cpp v ∩ X) ∪ ⋃ e ∈ edgesAt K v, F e) := by
  have ht := hd.tube
  have hφ : ∀ e : Finset E3, ∃ φ : E3 → E3, e ∈ K.faces → e.card = 2 →
      IsPLHomeomorphOn φ (D e) (F e) ∧ EqOn φ g (Dbd e) := by
    intro e
    by_cases he : e ∈ K.faces ∧ e.card = 2
    · obtain ⟨R, hR, hRb⟩ := ht.splitCell e he.1 he.2
      obtain ⟨r, hr, hrb⟩ := hF e he.1 he.2
      have hDbdN : Dbd e ⊆ frontier N := by
        rw [← ht.splitProper e he.1 he.2]
        exact inter_subset_right
      have hDbdpoly : IsPolyhedron (Dbd e) := by
        rw [hRb]
        exact (hR.isPLSphere_image_stdSimplexBoundary (n := 1)).isPolyhedron
      have hb := hg.restrict hDbdpoly hDbdN
      rw [hgD e he.1 he.2, ← hrb, hRb] at hb
      obtain ⟨φ, hφ, hφb⟩ := exists_isPLHomeomorphOn_extension_of_stdSimplexBoundary hR hr hb
      exact ⟨φ, fun _ _ => ⟨hφ, hRb ▸ hφb⟩⟩
    · exact ⟨id, fun h1 h2 => absurd ⟨h1, h2⟩ he⟩
  choose φ hφ using hφ
  let ψ : E3 → E3 := fun x =>
    if hx : ∃ e, (e ∈ K.faces ∧ e.card = 2) ∧ x ∈ D e then φ hx.choose x else g x
  have hψD : ∀ e ∈ K.faces, e.card = 2 → EqOn ψ (φ e) (D e) := by
    intro e he hc x hx
    have hex : ∃ e, (e ∈ K.faces ∧ e.card = 2) ∧ x ∈ D e := ⟨e, ⟨he, hc⟩, hx⟩
    have hch := hex.choose_spec
    have heq : hex.choose = e := by
      by_contra hne
      exact disjoint_left.mp (ht.splitDisjoint hch.1.1 hch.1.2 he hc hne) hch.2 hx
    change (if hx : ∃ e, (e ∈ K.faces ∧ e.card = 2) ∧ x ∈ D e then φ hx.choose x else g x) =
      φ e x
    rw [dite_eq_left hex, heq]
  have hψg : EqOn ψ g (frontier N) := by
    intro x hx
    by_cases hex : ∃ e, (e ∈ K.faces ∧ e.card = 2) ∧ x ∈ D e
    · obtain ⟨e, ⟨he, hc⟩, hxe⟩ := hex
      rw [hψD e he hc hxe]
      have hxb : x ∈ Dbd e := by
        rw [← ht.splitProper e he hc]
        exact ⟨hxe, hx⟩
      exact (hφ e he hc).2 hxb
    · change (if hx : ∃ e, (e ∈ K.faces ∧ e.card = 2) ∧ x ∈ D e then φ hx.choose x else g x) =
        g x
      rw [dite_eq_right hex]
  have hψDF : ∀ e ∈ K.faces, e.card = 2 → IsPLHomeomorphOn ψ (D e) (F e) :=
    fun e he hc => (hφ e he hc).1.congr (hψD e he hc)
  refine ⟨ψ, hψg, hψDF, fun v hv => ?_⟩
  have hAsub : frontier (C v) ∩ frontier N ⊆ frontier N := inter_subset_right
  have hApolyv : IsPolyhedron (frontier (C v) ∩ frontier N) := by
    have hpre := hg.isPolyhedron_preimage (hApoly v hv) inter_subset_right
    convert hpre using 1
    ext x
    constructor
    · intro hx
      refine ⟨hx.2, ?_⟩
      rw [mem_preimage, ← hgA v hv]
      exact mem_image_of_mem g hx
    · rintro ⟨hxN, hxg⟩
      rw [mem_preimage, ← hgA v hv] at hxg
      obtain ⟨a, ha, hax⟩ := hxg
      rwa [← hg.bijOn.injOn (hAsub ha) hxN hax]
  have hA0 : IsPLHomeomorphOn ψ (frontier (C v) ∩ frontier N) (Cpp v ∩ X) := by
    have h1 := hg.restrict hApolyv hAsub
    rw [hgA v hv] at h1
    exact h1.congr (hψg.mono hAsub)
  have hDpoly : ∀ e' ∈ edgesAt K v, IsPolyhedron (D e') := fun e' he' => by
    obtain ⟨R, hR, -⟩ := ht.splitCell e' he'.1 he'.2.1
    exact IsPLBall.isPolyhedron ⟨R, hR⟩
  have hind : ∀ s : Finset (Finset E3), (↑s : Set (Finset E3)) ⊆ edgesAt K v →
      IsPolyhedron ((frontier (C v) ∩ frontier N) ∪ ⋃ e ∈ s, D e) ∧
      IsPLHomeomorphOn ψ ((frontier (C v) ∩ frontier N) ∪ ⋃ e ∈ s, D e)
        ((Cpp v ∩ X) ∪ ⋃ e ∈ s, F e) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty]
      exact ⟨hApolyv, hA0⟩
    | insert e s hes ih =>
      intro hs
      have he : e ∈ edgesAt K v := hs (Finset.mem_coe.mpr (Finset.mem_insert_self e s))
      have hs' : (↑s : Set (Finset E3)) ⊆ edgesAt K v := fun e' he' =>
        hs (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp he')))
      obtain ⟨hPpoly, hIH⟩ := ih hs'
      have hL : ((frontier (C v) ∩ frontier N) ∪ ⋃ e' ∈ s, D e') ∩ D e = Dbd e := by
        apply Subset.antisymm
        · rintro x ⟨hx | hx, hxe⟩
          · rw [← ht.splitProper e he.1 he.2.1]
            exact ⟨hxe, hx.2⟩
          · obtain ⟨e', he', hxe'⟩ := mem_iUnion₂.mp hx
            have hne : e' ≠ e := fun h' => hes (h' ▸ he')
            have he's := hs' (Finset.mem_coe.mpr he')
            exact absurd hxe
              (disjoint_left.mp (ht.splitDisjoint he's.1 he's.2.1 he.1 he.2.1 hne) hxe')
        · intro x hx
          exact ⟨Or.inl (ht.rim_subset_freeFace he.1 he.2.1 hv he.2.2 hx),
            ht.rim_subset_splitDisk he.1 he.2.1 hx⟩
      have hR : ((Cpp v ∩ X) ∪ ⋃ e' ∈ s, F e') ∩ F e = Ec e ∩ X := by
        apply Subset.antisymm
        · rintro x ⟨hx | hx, hxF⟩
          · have hx' : x ∈ F e ∩ X := ⟨hxF, hx.2⟩
            rw [hFX e he.1 he.2.1] at hx'
            exact hx'
          · obtain ⟨e', he', hxe'⟩ := mem_iUnion₂.mp hx
            have hne : e' ≠ e := fun h' => hes (h' ▸ he')
            have he's := hs' (Finset.mem_coe.mpr he')
            exact absurd hxF
              (disjoint_left.mp (hFdisj e' he's.1 he's.2.1 e he.1 he.2.1 hne) hxe')
        · intro x hx
          have hxF : x ∈ F e := by
            rw [← hFX e he.1 he.2.1] at hx
            exact hx.1
          exact ⟨Or.inl ⟨hd.pseudoCell_subset_handlePiece he.1 he.2.1 he.2.2 hx.1, hx.2⟩, hxF⟩
      have hDbdN : Dbd e ⊆ frontier N := by
        rw [← ht.splitProper e he.1 he.2.1]
        exact inter_subset_right
      have hmeet : ψ '' (((frontier (C v) ∩ frontier N) ∪ ⋃ e' ∈ s, D e') ∩ D e) =
          ((Cpp v ∩ X) ∪ ⋃ e' ∈ s, F e') ∩ F e := by
        rw [hL, hR, ← hgD e he.1 he.2.1]
        exact image_congr (hψg.mono hDbdN)
      have hU := hIH.union (hψDF e he.1 he.2.1) hPpoly (hDpoly e he) hmeet
      have hdom : (frontier (C v) ∩ frontier N) ∪ ⋃ e' ∈ insert e s, D e' =
          ((frontier (C v) ∩ frontier N) ∪ ⋃ e' ∈ s, D e') ∪ D e := by
        rw [Finset.set_biUnion_insert]
        ext x
        simp only [mem_union]
        tauto
      have hcod : (Cpp v ∩ X) ∪ ⋃ e' ∈ insert e s, F e' =
          ((Cpp v ∩ X) ∪ ⋃ e' ∈ s, F e') ∪ F e := by
        rw [Finset.set_biUnion_insert]
        ext x
        simp only [mem_union]
        tauto
      rw [hdom, hcod]
      exact ⟨hPpoly.union (hDpoly e he), hU⟩
  have hEv : (edgesAt K v).Finite := ht.facesFinite.subset fun e he => he.1
  obtain ⟨-, hfin⟩ := hind hEv.toFinset (by simp)
  have hdom : (frontier (C v) ∩ frontier N) ∪ ⋃ e ∈ hEv.toFinset, D e = frontier (C v) := by
    apply Subset.antisymm
    · refine union_subset inter_subset_left (iUnion₂_subset fun e he => ?_)
      have he' : e ∈ edgesAt K v := hEv.mem_toFinset.mp he
      exact ht.splitDisk_subset_frontier hv he'.1 he'.2.1 he'.2.2
    · intro x hx
      by_cases hxD : x ∈ ⋃ e : {e // e ∈ edgesAt K v}, (D e.1 \ Dbd e.1)
      · obtain ⟨⟨e, he⟩, hxe⟩ := mem_iUnion.mp hxD
        exact Or.inr (mem_iUnion₂.mpr ⟨e, hEv.mem_toFinset.mpr he, hxe.1⟩)
      · left
        rw [ht.freeFace_eq_sdiff hv]
        exact ⟨hx, hxD⟩
  have hcod : (Cpp v ∩ X) ∪ ⋃ e ∈ hEv.toFinset, F e = (Cpp v ∩ X) ∪ ⋃ e ∈ edgesAt K v, F e := by
    simp only [Set.Finite.mem_toFinset]
  rw [hdom, hcod] at hfin
  exact hfin

theorem IsTube.exists_isPLHomeomorphOn_glue {D Dbd : Finset E3 → Set E3}
    (ht : IsTube K N C D Dbd h N') {B : E3 → Set E3} {ψ : E3 → E3} {fv : E3 → E3 → E3}
    (hfv : ∀ v ∈ K.vertices, IsPLHomeomorphOn (fv v) (C v) (B v))
    (hfvψ : ∀ v ∈ K.vertices, EqOn (fv v) ψ (frontier (C v)))
    (hmeet : ∀ u ∈ K.vertices, ∀ v ∈ K.vertices, u ≠ v → B u ∩ B v ⊆ ψ '' (C u ∩ C v)) :
    ∃ f : E3 → E3, IsPLHomeomorphOn f N (⋃ v ∈ K.vertices, B v) ∧
      ∀ v ∈ K.vertices, EqOn f (fv v) (C v) := by
  classical
  let f : E3 → E3 := fun x =>
    if hx : ∃ v, v ∈ K.vertices ∧ x ∈ C v then fv hx.choose x else x
  have hfC : ∀ v ∈ K.vertices, EqOn f (fv v) (C v) := by
    intro v hv x hx
    have hex : ∃ v, v ∈ K.vertices ∧ x ∈ C v := ⟨v, hv, hx⟩
    have hch := hex.choose_spec
    change (if hx : ∃ v, v ∈ K.vertices ∧ x ∈ C v then fv hx.choose x else x) = fv v x
    rw [dite_eq_left hex]
    by_cases heq : hex.choose = v
    · rw [heq]
    · have h1 : x ∈ frontier (C hex.choose) :=
        ht.dualCell_inter_subset_frontier hch.1 hv heq ⟨hch.2, hx⟩
      have h2 : x ∈ frontier (C v) :=
        ht.dualCell_inter_subset_frontier hv hch.1 (Ne.symm heq) ⟨hx, hch.2⟩
      rw [hfvψ _ hch.1 h1, hfvψ v hv h2]
  have hind : ∀ W : Finset E3, (↑W : Set E3) ⊆ K.vertices →
      IsPolyhedron (⋃ v ∈ W, C v) ∧ IsPLHomeomorphOn f (⋃ v ∈ W, C v) (⋃ v ∈ W, B v) := by
    intro W
    induction W using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
      exact ⟨IsPolyhedron.empty, bijOn_empty f, fun x hx => absurd hx (notMem_empty x),
        fun x hx => absurd hx (notMem_empty x)⟩
    | insert a W haW ih =>
      intro hW
      have ha : a ∈ K.vertices := hW (Finset.mem_coe.mpr (Finset.mem_insert_self a W))
      have hW' : (↑W : Set E3) ⊆ K.vertices := fun w hw =>
        hW (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hw)))
      obtain ⟨hPpoly, hIH⟩ := ih hW'
      have hfa : IsPLHomeomorphOn f (C a) (B a) := (hfv a ha).congr (hfC a ha)
      have hmeet' : f '' (C a ∩ ⋃ w ∈ W, C w) = B a ∩ ⋃ w ∈ W, B w := by
        apply Subset.antisymm
        · rintro _ ⟨x, ⟨hxa, hxW⟩, rfl⟩
          obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.mp hxW
          have hw' := hW' (Finset.mem_coe.mpr hw)
          refine ⟨hfa.bijOn.mapsTo hxa, mem_iUnion₂.mpr ⟨w, hw, ?_⟩⟩
          rw [hfC w hw' hxw]
          exact (hfv w hw').bijOn.mapsTo hxw
        · rintro y ⟨hya, hyW⟩
          obtain ⟨w, hw, hyw⟩ := mem_iUnion₂.mp hyW
          have hw' := hW' (Finset.mem_coe.mpr hw)
          have haw : a ≠ w := fun h' => haW (h' ▸ hw)
          obtain ⟨x, ⟨hxa, hxw⟩, rfl⟩ := hmeet a ha w hw' haw ⟨hya, hyw⟩
          refine ⟨x, ⟨hxa, mem_iUnion₂.mpr ⟨w, hw, hxw⟩⟩, ?_⟩
          rw [hfC a ha hxa]
          exact hfvψ a ha (ht.dualCell_inter_subset_frontier ha hw' haw ⟨hxa, hxw⟩)
      have hU := hfa.union hIH (ht.dualBall a ha).isPolyhedron hPpoly hmeet'
      rw [Finset.set_biUnion_insert, Finset.set_biUnion_insert]
      exact ⟨(ht.dualBall a ha).isPolyhedron.union hPpoly, hU⟩
  obtain ⟨-, hfin⟩ := hind ht.finite_vertices.toFinset (by simp)
  simp only [Set.Finite.mem_toFinset] at hfin
  rw [ht.unionEq]
  exact ⟨f, hfin, hfC⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section33ExtensionSphereMaps.lean ======
