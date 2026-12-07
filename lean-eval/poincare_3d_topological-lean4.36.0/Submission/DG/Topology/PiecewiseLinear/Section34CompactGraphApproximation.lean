-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section33Extension.lean, DifferentialGeometry/Topology/PiecewiseLinear/SurfaceCapSphere.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section33BoundaryMatch.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section33Approximation.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section33TubeApproximation.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactGraphApproximation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.PseudoCellDiskReplacement
import Submission.DG.Topology.PiecewiseLinear.Section33ExtensionSphereMaps
import Submission.DG.Topology.PiecewiseLinear.SphereComplement
import Submission.DG.Topology.PiecewiseLinear.HandlePieceEulerChar
import Submission.DG.Topology.PiecewiseLinear.Section33ExtensionRegions
import Submission.DG.Topology.PiecewiseLinear.HoledSphereExtension
import Submission.DG.Topology.PiecewiseLinear.PolyhedralTubeNeighborhood
import Submission.DG.Topology.PiecewiseLinear.DerivedNeighborhoodRayEmbedding
import Submission.DG.Topology.PiecewiseLinear.PolyhedralTubeNeighborhoodExists
import Submission.DG.Topology.PiecewiseLinear.Section33TubeFrame
import Submission.DG.Topology.PiecewiseLinear.LoopTheoremDiskVocabulary
import Submission.DG.Topology.PiecewiseLinear.HandlePieceChart
import Submission.DG.Topology.PiecewiseLinear.NoHandleLoopTheoremDisk
import Submission.DG.Topology.PiecewiseLinear.NotLoopTheoremDisk
import Submission.DG.Topology.PiecewiseLinear.Section33FundamentalGroupBijective
import Submission.DG.Topology.PiecewiseLinear.DerivedNeighborhoodSurgery
import Submission.DG.Topology.PiecewiseLinear.Section34CompactVocabulary
import Submission.DG.Topology.PiecewiseLinear.SurfaceSpanningTrees
import Submission.DG.Topology.SimplicialComplex.ConnectedSpace

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section33Extension.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsHandleDecompositionOfTube.exists_small_radius
    {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3} {C Cpp : E3 → Set E3}
    {D Dbd Ec Eint Ebd : Finset E3 → Set E3} {h : E3 → E3}
    (hd : IsHandleDecompositionOfTube K N C D Dbd h N' Ec Eint Ebd Cpp) {X : Set E3}
    (hX : h '' K.space ⊆ interior X) {ε : ℝ}
    (hsmall : ∀ v ∈ K.vertices, ∀ x ∈ Cpp v, ∀ y ∈ Cpp v, dist x y < ε / 4) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      (∀ e ∈ K.faces, e.card = 2 → Metric.ball (h (e.centroid ℝ id)) (2 * δ₀) ⊆ interior X) ∧
      (∀ e ∈ K.faces, e.card = 2 → ∀ e' ∈ K.faces, e'.card = 2 → e ≠ e' →
        3 * δ₀ ≤ dist (h (e.centroid ℝ id)) (h (e'.centroid ℝ id))) ∧
      (∀ e ∈ K.faces, e.card = 2 → ∀ e' ∈ K.faces, e'.card = 2 → e ≠ e' →
        Disjoint (Metric.ball (h (e.centroid ℝ id)) δ₀) (Ec e')) ∧
      (∀ v ∈ K.vertices, ∀ e ∈ K.faces, e.card = 2 → δ₀ < dist (h v) (h (e.centroid ℝ id))) ∧
      ∀ v ∈ K.vertices, ∀ x ∈ Cpp v, ∀ y ∈ Cpp v, dist x y + 3 * δ₀ ≤ ε / 4 := by
  have ht := hd.tube
  have hEfin : {e : Finset E3 | e ∈ K.faces ∧ e.card = 2}.Finite :=
    ht.facesFinite.subset fun e he => he.1
  have hEcl : ∀ e ∈ K.faces, e.card = 2 → IsClosed (Ec e) := fun e he hc => by
    have hpc := hd.pseudoCell e he hc
    rw [hpc.carrierEq, ← hpc.closureEq]
    exact isClosed_closure
  have hPE : ∀ e ∈ K.faces, e.card = 2 → h (e.centroid ℝ id) ∈ Ec e ∩ h '' K.space :=
    fun e he hc => by
      rw [hd.meetsGraph e he hc]
      exact mem_singleton _
  have hev : ∀ {p : ℝ → Prop} {r : ℝ}, 0 < r → (∀ δ, 0 < δ → δ < r → p δ) →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), p δ := fun hr hp =>
    Filter.mem_of_superset (Ioo_mem_nhdsGT hr) fun δ hδ => hp δ hδ.1 hδ.2
  have h0 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ e ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2},
      Metric.ball (h (e.centroid ℝ id)) (2 * δ) ⊆ interior X := by
    refine (Filter.eventually_all_finite hEfin).mpr fun e he => ?_
    obtain ⟨r, hr, hrX⟩ := Metric.isOpen_iff.mp isOpen_interior _ (hX (hPE e he.1 he.2).2)
    exact hev (half_pos hr) fun δ _ hδr => (Metric.ball_subset_ball (by linarith)).trans hrX
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ e ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2},
      ∀ e' ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2}, e ≠ e' →
        3 * δ ≤ dist (h (e.centroid ℝ id)) (h (e'.centroid ℝ id)) := by
    refine (Filter.eventually_all_finite hEfin).mpr fun e he =>
      (Filter.eventually_all_finite hEfin).mpr fun e' he' => ?_
    by_cases hne : e = e'
    · exact Filter.Eventually.of_forall fun δ h' => absurd hne h'
    · have hpos : 0 < dist (h (e.centroid ℝ id)) (h (e'.centroid ℝ id)) := by
        refine dist_pos.mpr fun heq => ?_
        have h3 := (hPE e' he'.1 he'.2).1
        rw [← heq] at h3
        exact disjoint_left.mp (hd.pseudoCellDisjoint e he.1 he.2 e' he'.1 he'.2 hne)
          (hPE e he.1 he.2).1 h3
      exact hev (by positivity : 0 < dist (h (e.centroid ℝ id)) (h (e'.centroid ℝ id)) / 3)
        fun δ _ hδr _ => by linarith
  have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ e ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2},
      ∀ e' ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2}, e ≠ e' →
        Disjoint (Metric.ball (h (e.centroid ℝ id)) δ) (Ec e') := by
    refine (Filter.eventually_all_finite hEfin).mpr fun e he =>
      (Filter.eventually_all_finite hEfin).mpr fun e' he' => ?_
    by_cases hne : e = e'
    · exact Filter.Eventually.of_forall fun δ h' => absurd hne h'
    · have hPn : h (e.centroid ℝ id) ∈ (Ec e')ᶜ := fun h' =>
        disjoint_left.mp (hd.pseudoCellDisjoint e he.1 he.2 e' he'.1 he'.2 hne)
          (hPE e he.1 he.2).1 h'
      obtain ⟨r, hr, hrE⟩ := Metric.isOpen_iff.mp (hEcl e' he'.1 he'.2).isOpen_compl _ hPn
      exact hev hr fun δ _ hδr _ =>
        disjoint_compl_left.mono_left ((Metric.ball_subset_ball hδr.le).trans hrE)
  have h4 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ v ∈ K.vertices,
      ∀ e ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2}, δ < dist (h v) (h (e.centroid ℝ id)) := by
    refine (Filter.eventually_all_finite ht.finite_vertices).mpr fun v hv =>
      (Filter.eventually_all_finite hEfin).mpr fun e he => ?_
    have hpos : 0 < dist (h v) (h (e.centroid ℝ id)) := by
      refine dist_pos.mpr fun heq => ?_
      exact hd.vertex_image_notMem_pseudoCell hv he.1 he.2 (heq ▸ (hPE e he.1 he.2).1)
    exact hev hpos fun δ _ hδr => hδr
  have h5 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ v ∈ K.vertices, ∀ x ∈ Cpp v, ∀ y ∈ Cpp v,
      dist x y + 3 * δ ≤ ε / 4 := by
    refine (Filter.eventually_all_finite ht.finite_vertices).mpr fun v hv => ?_
    have hN'c : IsCompact N' := by
      rw [ht.imageEq]
      exact ht.isCompact.image_of_continuousOn ht.continuousOn
    have hCc : IsCompact (Cpp v) := by
      refine hN'c.of_isClosed_subset ?_ ?_
      · rw [hd.componentClosure v hv]
        exact isClosed_closure
      · rw [hd.coversTube]
        exact subset_biUnion_of_mem (u := Cpp) hv
    by_cases hne : (Cpp v).Nonempty
    · obtain ⟨p, hp, hmax⟩ := (hCc.prod hCc).exists_isMaxOn (hne.prod hne)
        (continuous_dist.continuousOn (s := Cpp v ×ˢ Cpp v))
      have hlt := hsmall v hv p.1 hp.1 p.2 hp.2
      refine hev (by linarith : 0 < (ε / 4 - dist p.1 p.2) / 3) fun δ _ hδr x hx y hy => ?_
      have hxy : dist x y ≤ dist p.1 p.2 := isMaxOn_iff.mp hmax (x, y) ⟨hx, hy⟩
      linarith
    · exact Filter.Eventually.of_forall fun δ x hx => absurd ⟨x, hx⟩ hne
  obtain ⟨δ₀, hδ0, hb, hs, hd3, hv4, h5'⟩ := (h0.and (h1.and (h2.and (h3.and (h4.and h5))))).exists
  exact ⟨δ₀, hδ0, fun e he hc => hb e ⟨he, hc⟩,
    fun e he hc e' he' hc' hne => hs e ⟨he, hc⟩ e' ⟨he', hc'⟩ hne,
    fun e he hc e' he' hc' hne => hd3 e ⟨he, hc⟩ e' ⟨he', hc'⟩ hne,
    fun v hv e he hc => hv4 v hv e ⟨he, hc⟩, h5'⟩

theorem IsHandleDecompositionOfTube.exists_plDisks (h324 : Moise324)
    {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3} {C Cpp : E3 → Set E3}
    {D Dbd Ec Eint Ebd : Finset E3 → Set E3} {h : E3 → E3}
    {XK : Geometry.SimplicialComplex ℝ E3}
    (hd : IsHandleDecompositionOfTube K N C D Dbd h N' Ec Eint Ebd Cpp)
    (h2 : IsPolyhedralTubeNeighborhood K h N' Ec Eint Ebd XK)
    (h34 : HasSinglePolygonTraces K h Ec XK.space) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ F : Finset E3 → Set E3, ∀ e ∈ K.faces, e.card = 2 →
      (∃ r : (Fin 3 → ℝ) → E3, IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (F e) ∧
        r '' stdSimplexBoundary 2 = Ec e ∩ frontier XK.space) ∧
      F e ⊆ (Ec e ∩ XK.space) ∪ Metric.ball (h (e.centroid ℝ id)) δ₀ ∧
      (Ec e ∩ XK.space) \ Metric.ball (h (e.centroid ℝ id)) δ₀ ⊆ F e := by
  have hex : ∀ e : Finset E3, ∃ Fe : Set E3, e ∈ K.faces → e.card = 2 →
      (∃ r : (Fin 3 → ℝ) → E3, IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Fe ∧
        r '' stdSimplexBoundary 2 = Ec e ∩ frontier XK.space) ∧
      Fe ⊆ (Ec e ∩ XK.space) ∪ Metric.ball (h (e.centroid ℝ id)) δ₀ ∧
      (Ec e ∩ XK.space) \ Metric.ball (h (e.centroid ℝ id)) δ₀ ⊆ Fe := by
    intro e
    by_cases he : e ∈ K.faces ∧ e.card = 2
    · obtain ⟨hJ, DJint, hDJ, hDJbd, hPDJ⟩ := h34 e he.1 he.2
      have hpc := hd.pseudoCell e he.1 he.2
      have hDJE : Ec e ∩ XK.space ⊆ Eint e := by
        rintro x ⟨hxE, hxX⟩
        rw [hpc.carrierEq] at hxE
        exact hxE.resolve_right fun hb => disjoint_left.mp (h2.rimDisjoint e he.1 he.2) hb hxX
      obtain ⟨Fe, r, hr, hrb, hsub, hsup⟩ :=
        hpc.exists_plDisk_agreeing_off_ball h324 hDJ hDJE (hDJbd ▸ hJ) hPDJ hδ₀
      exact ⟨Fe, fun _ _ => ⟨⟨r, hr, hrb.trans hDJbd⟩, hsub, hsup⟩⟩
    · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ he⟩
  choose F hF using hex
  exact ⟨F, hF⟩

section Leaves

variable {K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))}
  {N N' : Set (EuclideanSpace ℝ (Fin 3))}
  {C Cpp : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))}
  {D Dbd Ec Eint Ebd : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3))}
  {h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {XK : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))}
  {AK : EuclideanSpace ℝ (Fin 3) → Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))}

theorem exists_section33Extension (h324 : Moise324)
    (hd : IsHandleDecompositionOfTube K N C D Dbd h N' Ec Eint Ebd Cpp)
    (h2 : IsPolyhedralTubeNeighborhood K h N' Ec Eint Ebd XK)
    (h34 : HasSinglePolygonTraces K h Ec XK.space)
    (h56 : HasConnectedHandlePieces K Ec Cpp XK.space AK)
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hg : IsPLHomeomorphOn g (frontier N) (frontier XK.space))
    (hgA : ∀ v ∈ K.vertices, g '' (frontier (C v) ∩ frontier N) = Cpp v ∩ frontier XK.space)
    (hgD : ∀ e ∈ K.faces, e.card = 2 → g '' Dbd e = Ec e ∩ frontier XK.space) {ε : ℝ}
    (hsmall : ∀ v ∈ K.vertices, ∀ x ∈ Cpp v, ∀ y ∈ Cpp v, dist x y < ε / 4) :
    ∃ f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsPLHomeomorphOn f N (f '' N) ∧ f '' N ∈ nhdsSet (h '' K.space) ∧
      EqOn f g (frontier N) ∧ (∀ v ∈ K.vertices, h v ∈ f '' C v) ∧
      ∀ v ∈ K.vertices, ∀ x ∈ C v, ∀ y ∈ C v, dist (f x) (f y) < ε / 4 := by
  classical
  have ht := hd.tube
  have hXfin := h2.facesFinite
  let _ : Finite XK.faces := hXfin.to_subtype
  have hXclosed : IsClosed XK.space := (isPolyhedron_space XK).isClosed
  have hKX : h '' K.space ⊆ interior XK.space :=
    subset_interior_iff_mem_nhdsSet.mpr h2.isNeighborhood
  obtain ⟨e₁, he₁, he₁c⟩ := ht.hasEdge
  obtain ⟨v₀, hv₀e⟩ := Finset.card_pos.mp (by omega : 0 < e₁.card)
  have hv₀ : v₀ ∈ K.vertices :=
    K.down_closed he₁ (Finset.singleton_subset_iff.mpr hv₀e) (Finset.singleton_nonempty v₀)
  have hint : (interior XK.space).Nonempty := ⟨h v₀, hKX (mem_image_of_mem h
    (K.convexHull_subset_space hv₀ (subset_convexHull ℝ _ (Finset.mem_singleton_self v₀))))⟩
  obtain ⟨hXint, hXc, hXfr⟩ := isConnected_interior_space_and_compl hXfin h2.isManifold h56.2.1 hint
  obtain ⟨δ₀, hδ₀, hball, hsep, hbEc, hvert, hslack⟩ := hd.exists_small_radius hKX hsmall
  obtain ⟨F, hF⟩ := hd.exists_plDisks h324 h2 h34 hδ₀
  have hPEc : ∀ e ∈ K.faces, e.card = 2 → h (e.centroid ℝ id) ∈ Ec e := fun e he hc => by
    have hpc := hd.pseudoCell e he hc
    rw [hpc.carrierEq]
    exact Or.inl hpc.centerMem
  have hballX : ∀ e ∈ K.faces, e.card = 2 →
      Metric.ball (h (e.centroid ℝ id)) δ₀ ⊆ interior XK.space := fun e he hc =>
    (Metric.ball_subset_ball (by linarith)).trans (hball e he hc)
  have hFX : ∀ e ∈ K.faces, e.card = 2 → F e ⊆ XK.space := fun e he hc x hx => by
    rcases (hF e he hc).2.1 hx with h' | h'
    · exact h'.2
    · exact interior_subset (hballX e he hc h')
  have hFbd : ∀ e ∈ K.faces, e.card = 2 →
      F e ∩ frontier XK.space = Ec e ∩ frontier XK.space := by
    intro e he hc
    apply Subset.antisymm
    · rintro x ⟨hxF, hxb⟩
      rcases (hF e he hc).2.1 hxF with h' | h'
      · exact ⟨h'.1, hxb⟩
      · exact absurd (hballX e he hc h') hxb.2
    · rintro x ⟨hxE, hxb⟩
      exact ⟨(hF e he hc).2.2 ⟨⟨hxE, hXclosed.frontier_subset hxb⟩,
        fun hxball => hxb.2 (hballX e he hc hxball)⟩, hxb⟩
  have hFpl : ∀ e ∈ K.faces, e.card = 2 → IsPLBall 2 (F e) := fun e he hc => by
    obtain ⟨r, hr, -⟩ := (hF e he hc).1
    exact ⟨r, hr⟩
  have hFc : ∀ e ∈ K.faces, e.card = 2 → IsPreconnected (F e) := fun e he hc =>
    (hFpl e he hc).isConnected.isPreconnected
  have hFcl : ∀ e ∈ K.faces, e.card = 2 → IsClosed (F e) := fun e he hc =>
    (hFpl e he hc).isPolyhedron.isClosed
  have hFdisj : ∀ e ∈ K.faces, e.card = 2 → ∀ e' ∈ K.faces, e'.card = 2 → e ≠ e' →
      Disjoint (F e) (F e') := by
    intro e he hc e' he' hc' hne
    rw [disjoint_left]
    intro x hx hx'
    rcases (hF e he hc).2.1 hx with h1 | h1 <;> rcases (hF e' he' hc').2.1 hx' with h2' | h2'
    · exact disjoint_left.mp (hd.pseudoCellDisjoint e he hc e' he' hc' hne) h1.1 h2'.1
    · exact disjoint_left.mp (hbEc e' he' hc' e he hc (Ne.symm hne)) h2' h1.1
    · exact disjoint_left.mp (hbEc e he hc e' he' hc' hne) h1 h2'.1
    · have h3 := hsep e he hc e' he' hc' hne
      have h4 := Metric.mem_ball.mp h1
      have h5 := Metric.mem_ball.mp h2'
      have h6 := dist_triangle (h (e.centroid ℝ id)) x (h (e'.centroid ℝ id))
      rw [dist_comm (h (e.centroid ℝ id)) x] at h6
      linarith
  have hFsub : ∀ e ∈ K.faces, e.card = 2 →
      F e ⊆ Ec e ∪ Metric.ball (h (e.centroid ℝ id)) δ₀ := fun e he hc x hx => by
    rcases (hF e he hc).2.1 hx with h' | h'
    · exact Or.inl h'.1
    · exact Or.inr h'
  have hApoly : ∀ v ∈ K.vertices, IsPolyhedron (Cpp v ∩ frontier XK.space) := fun v hv => by
    obtain ⟨hfin, hsp, -⟩ := h56.2.2 v hv
    let _ : Finite (AK v).faces := hfin.to_subtype
    rw [← hsp]
    exact isPolyhedron_space (AK v)
  obtain ⟨ψ, hψg, hψD, hψS⟩ := hd.exists_sphere_maps hg hgA hgD hApoly
    (fun e he hc => (hF e he hc).1) hFbd hFdisj
  have hBex : ∀ v : E3, ∃ Bv : Set E3, v ∈ K.vertices → IsPLBall 3 Bv ∧
      frontier Bv = (Cpp v ∩ frontier XK.space) ∪ ⋃ e ∈ edgesAt K v, F e := by
    intro v
    by_cases hv : v ∈ K.vertices
    · have hS : IsPLSphere 2 ((Cpp v ∩ frontier XK.space) ∪ ⋃ e ∈ edgesAt K v, F e) :=
        (ht.dualBall v hv).isPLSphere_frontier.of_isPLHomeomorphOn (hψS v hv)
      obtain ⟨Bv, hBv, hfr, -⟩ := hS.exists_isPLBall_complement_components
      exact ⟨Bv, fun _ => ⟨hBv, hfr⟩⟩
    · exact ⟨∅, fun h' => absurd h' hv⟩
  choose B hB using hBex
  have hBpl : ∀ v ∈ K.vertices, IsPLBall 3 (B v) := fun v hv => (hB v hv).1
  have hBfr : ∀ v ∈ K.vertices,
      frontier (B v) = (Cpp v ∩ frontier XK.space) ∪ ⋃ e ∈ edgesAt K v, F e :=
    fun v hv => (hB v hv).2
  have hpt : ∀ v ∈ K.vertices,
      ∃ y ∈ Cpp v ∩ frontier XK.space, ∀ e ∈ K.faces, e.card = 2 → y ∉ Ec e :=
    fun v hv => hd.exists_freeFace_image_notMem_pseudoCell hg hgA hgD hv
  have hfvex : ∀ v : E3, ∃ G : E3 → E3, v ∈ K.vertices →
      IsPLHomeomorphOn G (C v) (B v) ∧ EqOn G ψ (frontier (C v)) := by
    intro v
    by_cases hv : v ∈ K.vertices
    · have hψ' : IsPLHomeomorphOn ψ (frontier (C v)) (frontier (B v)) := by
        rw [hBfr v hv]
        exact hψS v hv
      obtain ⟨G, hG, hGe⟩ := exists_isPLHomeomorphOn_of_frontier (ht.dualBall v hv) (hBpl v hv) hψ'
      exact ⟨G, fun _ => ⟨hG, hGe⟩⟩
    · exact ⟨id, fun h' => absurd h' hv⟩
  choose fv hfv using hfvex
  have hmeet : ∀ u ∈ K.vertices, ∀ v ∈ K.vertices, u ≠ v → B u ∩ B v ⊆ ψ '' (C u ∩ C v) := by
    intro u hu v hv huv y hy
    obtain ⟨e, he, hc, hue, hve, hyF⟩ := hd.exists_edge_of_mem_ball_inter_ball h34 hXfin hXc hFX
      hFbd hFc hFdisj hBpl hBfr hpt hu hv huv hy
    rw [← (hψD e he hc).image_eq] at hyF
    obtain ⟨x, hx, rfl⟩ := hyF
    exact ⟨x, ⟨(ht.dualBall u hu).isPolyhedron.isClosed.frontier_subset
      (ht.splitDisk_subset_frontier hu he hc hue hx),
      (ht.dualBall v hv).isPolyhedron.isClosed.frontier_subset
      (ht.splitDisk_subset_frontier hv he hc hve hx)⟩, rfl⟩
  obtain ⟨f, hf, hfC⟩ := ht.exists_isPLHomeomorphOn_glue (fun v hv => (hfv v hv).1)
    (fun v hv => (hfv v hv).2) hmeet
  have hcover := hd.iUnion_balls_eq h2 h34 hXc hXint hFX hFbd hFc hFcl hFdisj hBpl hBfr hpt
  rw [hcover] at hf
  have hfN : f '' N = XK.space := hf.image_eq
  refine ⟨f, by rw [hfN]; exact hf, by rw [hfN]; exact h2.isNeighborhood, ?_, ?_, ?_⟩
  · intro x hx
    have hxN : x ∈ N := ht.isClosed.frontier_subset hx
    rw [ht.unionEq] at hxN
    obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hxN
    have hxfr : x ∈ frontier (C v) :=
      ⟨subset_closure hxv, fun hi => hx.2 (interior_mono (ht.dualCell_subset hv) hi)⟩
    rw [hfC v hv hxv, (hfv v hv).2 hxfr, hψg hx]
  · intro v hv
    have himg : f '' C v = B v := by
      rw [image_congr (hfC v hv)]
      exact (hfv v hv).1.image_eq
    rw [himg]
    exact interior_subset (hd.mem_interior_ball_of_vertex h2 h34 hXc hXint hXfr hFX hFbd hFc
      hFcl hFdisj hBpl hBfr hpt hδ₀ hFsub (fun e he hc => (hF e he hc).2.2) hball hsep hvert hv)
  · intro v hv x hx y hy
    have hfx : f x ∈ B v := by
      rw [hfC v hv hx]
      exact (hfv v hv).1.bijOn.mapsTo hx
    have hfy : f y ∈ B v := by
      rw [hfC v hv hy]
      exact (hfv v hv).1.bijOn.mapsTo hy
    obtain ⟨z, hz, z', hz', hle⟩ :=
      IsCompact.exists_mem_frontier_pair_dist_le (hBpl v hv).isPolyhedron.isCompact hfx hfy
    rw [hBfr v hv] at hz hz'
    have hnear : ∀ w ∈ (Cpp v ∩ frontier XK.space) ∪ ⋃ e ∈ edgesAt K v, F e,
        ∃ c ∈ Cpp v, dist w c ≤ δ₀ := by
      rintro w (hw | hw)
      · exact ⟨w, hw.1, by rw [dist_self]; exact hδ₀.le⟩
      · obtain ⟨e, he, hwe⟩ := mem_iUnion₂.mp hw
        rcases (hF e he.1 he.2.1).2.1 hwe with h' | h'
        · exact ⟨w, hd.pseudoCell_subset_handlePiece he.1 he.2.1 he.2.2 h'.1,
            by rw [dist_self]; exact hδ₀.le⟩
        · exact ⟨h (e.centroid ℝ id),
            hd.pseudoCell_subset_handlePiece he.1 he.2.1 he.2.2 (hPEc e he.1 he.2.1),
            (Metric.mem_ball.mp h').le⟩
    obtain ⟨c, hc, hzc⟩ := hnear z hz
    obtain ⟨c', hc', hzc'⟩ := hnear z' hz'
    have h1 := hslack v hv c hc c' hc'
    have h3 := dist_triangle4 z c c' z'
    rw [dist_comm c' z'] at h3
    linarith

end Leaves

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section33Extension.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SurfaceCapSphere.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_isPLSphere_cap
    (M : Geometry.SimplicialComplex ℝ E) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 2 M) (hconn : IsConnected M.space)
    {ι : Type} [Fintype ι] (J : ι → Set E) (hJ : ∀ i, IsPLSphere 1 (J i))
    (hdisj : Pairwise fun i j => Disjoint (J i) (J j))
    (hbd : (boundaryComplex 2 M).space = ⋃ i, J i)
    (hχ : SimplicialComplex.faceEulerChar M.toPreAbstractSimplicialComplex = 2 - Nat.card ι) :
    ∃ (S : Set (E × (ι → ℝ))) (D : ι → Set (E × (ι → ℝ)))
      (q : ι → (Fin 3 → ℝ) → E × (ι → ℝ)),
      IsPLSphere 2 S ∧ S = LinearMap.inl ℝ E (ι → ℝ) '' M.space ∪ ⋃ i, D i ∧
      (∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i)) ∧
      (∀ i, q i '' stdSimplexBoundary 2 = LinearMap.inl ℝ E (ι → ℝ) '' J i) ∧
      (∀ i, D i ∩ LinearMap.inl ℝ E (ι → ℝ) '' M.space = LinearMap.inl ℝ E (ι → ℝ) '' J i) ∧
      Pairwise fun i j => Disjoint (D i) (D j) := by
  classical
  let _ : DecidableEq (E × (ι → ℝ)) := fun a b => Classical.propDecidable (a = b)
  let ι₀ : E →ₗ[ℝ] E × (ι → ℝ) := LinearMap.inl ℝ E (ι → ℝ)
  have hι₀ : Function.Injective ι₀ := LinearMap.inl_injective
  have hMpoly := isPolyhedron_space M
  have hι₀M := hMpoly.isPLHomeomorphOn_linearMap_image ι₀ hι₀
  obtain ⟨M', hM'fin, hM'space⟩ := (hMpoly.image_of_isPiecewiseAffineOn
    hι₀M.isPiecewiseAffineOn hι₀.injOn).exists_simplicialComplex
  let _ : Finite M'.faces := hM'fin.to_subtype
  have hι : IsPLHomeomorphOn ι₀ M.space M'.space := by
    rw [hM'space]
    exact hι₀M
  have hM' : IsCombinatorialManifoldWithBoundary 2 M' := hM.of_isPLHomeomorphOn hι
  have hJM : ∀ i, J i ⊆ M.space := fun i =>
    (subset_iUnion J i).trans (hbd.symm.subset.trans (boundaryComplex_space_subset 2 M))
  have hM'bd : (boundaryComplex 2 M').space = ⋃ i, ι₀ '' J i := by
    change (boundaryComplex (1 + 1) M').space = _
    rw [boundaryComplex_space_of_isPLHomeomorphOn M M' hM hι, hbd, image_iUnion]
  have hdisk : ∀ i : ι, ∃ (D : Set (E × (ι → ℝ))) (r : (Fin 3 → ℝ) → E × (ι → ℝ)),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ r '' stdSimplexBoundary 2 = ι₀ '' J i ∧
      D ∩ M'.space = ι₀ '' J i ∧
      ∀ y ∈ D, ∃ s : ℝ, y.2 = s • Pi.single i (1 : ℝ) ∧ (s = 0 → y ∈ ι₀ '' J i) := by
    intro i
    obtain ⟨D, r, hr, hrbd, hD⟩ := exists_cone_disk_of_isPLSphere_one (hJ i)
    let Λ : E × ℝ →ₗ[ℝ] E × (ι → ℝ) := LinearMap.prodMap LinearMap.id
      ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (Pi.single i (1 : ℝ)))
    have hΛapply : ∀ z : E × ℝ, Λ z = (z.1, z.2 • Pi.single i (1 : ℝ)) := fun z => rfl
    have hΛ : Function.Injective Λ := by
      intro z z' hzz
      rw [hΛapply, hΛapply, Prod.mk.injEq] at hzz
      have h2 := congrFun hzz.2 i
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h2
      exact Prod.ext hzz.1 h2
    have hball : IsPLBall 2 D := ⟨r, hr⟩
    have hr' := hr.trans (hball.isPolyhedron.isPLHomeomorphOn_linearMap_image Λ hΛ)
    have hΛJ : Λ '' (J i ×ˢ {0}) = ι₀ '' J i := by
      ext y
      simp only [mem_image, mem_prod, mem_singleton_iff, Prod.exists]
      constructor
      · rintro ⟨x, s, ⟨hx, rfl⟩, rfl⟩
        exact ⟨x, hx, by rw [hΛapply]; simp [ι₀]⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, 0, ⟨hx, rfl⟩, by rw [hΛapply]; simp [ι₀]⟩
    have hpt : ∀ y ∈ Λ '' D, ∃ s : ℝ, y.2 = s • Pi.single i (1 : ℝ) ∧
        (s = 0 → y ∈ ι₀ '' J i) := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨z.2, by rw [hΛapply], fun hs => ?_⟩
      have hzJ := (hD z hz).2 hs
      rw [← hΛJ]
      exact mem_image_of_mem Λ hzJ
    refine ⟨Λ '' D, Λ ∘ r, hr', by rw [image_comp, hrbd, hΛJ], ?_, hpt⟩
    apply Subset.antisymm
    · rintro y ⟨hyD, hyM⟩
      obtain ⟨s, hs, hsJ⟩ := hpt y hyD
      refine hsJ ?_
      rw [hM'space] at hyM
      obtain ⟨x, -, rfl⟩ := hyM
      have h0 := congrFun hs i
      simpa [ι₀] using h0.symm
    · intro y hy
      refine ⟨?_, ?_⟩
      · rw [← hΛJ, ← hrbd] at hy
        exact image_mono ((image_mono (s := stdSimplexBoundary 2)
          (t := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) fun x hx => hx.1).trans
            hr.image_eq.subset) hy
      · rw [hM'space]
        exact image_mono (hJM i) hy
  choose D r hr hrbd hDM hDpt using hdisk
  have hDdisj : Pairwise fun i j => Disjoint (D i) (D j) := by
    intro i j hij
    rw [disjoint_left]
    intro y hyi hyj
    obtain ⟨s, hs, hsJ⟩ := hDpt i y hyi
    obtain ⟨s', hs', hs'J⟩ := hDpt j y hyj
    have hsi : s = 0 := by
      have h := congrFun (hs.symm.trans hs') i
      simpa [Pi.single_apply, hij] using h
    have hs'j : s' = 0 := by
      have h := congrFun (hs.symm.trans hs') j
      simpa [Pi.single_apply, Ne.symm hij] using h.symm
    obtain ⟨x, hx, rfl⟩ := hsJ hsi
    obtain ⟨x', hx', hxx'⟩ := hs'J hs'j
    have hxeq : x' = x := hι₀ hxx'
    rw [hxeq] at hx'
    exact disjoint_left.mp (hdisj hij) hx hx'
  have hunion : ∀ W : Finset ι, ∃ L : Geometry.SimplicialComplex ℝ (E × (ι → ℝ)),
      L.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 2 L ∧ L.space = ⋃ i ∈ W, D i ∧
      (boundaryComplex 2 L).space = ⋃ i ∈ W, ι₀ '' J i := by
    intro W
    induction W using Finset.induction_on with
    | empty =>
      refine ⟨⊥, by simp [Geometry.SimplicialComplex.faces_bot], fun v hv => ?_, ?_, ?_⟩
      · simp [Geometry.SimplicialComplex.faces_bot] at hv
      · rw [Geometry.SimplicialComplex.space_bot]
        ext y
        simp
      · have h : (boundaryComplex 2 (⊥ : Geometry.SimplicialComplex ℝ (E × (ι → ℝ)))).space =
            ∅ := by
          ext y
          simp only [mem_empty_iff_false, iff_false]
          intro hy
          obtain ⟨t, ht, -⟩ := (boundaryComplex 2 _).mem_space_iff.mp hy
          simpa [Geometry.SimplicialComplex.faces_bot] using
            boundaryComplex_faces_subset 2 _ ht
        rw [h]
        ext y
        simp
    | insert i W hi ih =>
      obtain ⟨LW, hLWfin, hLW, hLWspace, hLWbd⟩ := ih
      let _ : Finite LW.faces := hLWfin.to_subtype
      have hball : IsPLBall 2 (D i) := ⟨r i, hr i⟩
      obtain ⟨Li, hLifin, hLispace⟩ := hball.isPolyhedron.exists_simplicialComplex
      let _ : Finite Li.faces := hLifin.to_subtype
      have hLi : IsCombinatorialManifoldWithBoundary 2 Li :=
        (hLispace.symm ▸ hball).isCombinatorialManifoldWithBoundary
      have hLibd : (boundaryComplex 2 Li).space = ι₀ '' J i := by
        change (boundaryComplex (1 + 1) Li).space = _
        rw [boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex Li (hLispace.symm ▸ hr i),
          simplexBoundary_stdVertices_space, hrbd i]
      have hdis : Disjoint LW.space Li.space := by
        rw [hLWspace, hLispace, Set.disjoint_iUnion₂_left]
        intro j hj
        exact hDdisj fun h => hi (h ▸ hj)
      obtain ⟨R, hRfin, hR, hRspace, hRbd⟩ := hLW.exists_space_disjoint_union LW Li hLi hdis
      refine ⟨R, hRfin, hR, ?_, ?_⟩
      · rw [hRspace, hLWspace, hLispace, Finset.set_biUnion_insert, union_comm]
      · rw [hRbd, hLWbd, hLibd, Finset.set_biUnion_insert, union_comm]
  obtain ⟨L, hLfin, hL, hLspace, hLbd⟩ := hunion Finset.univ
  let _ : Finite L.faces := hLfin.to_subtype
  have hLspace' : L.space = ⋃ i, D i := by
    rw [hLspace]
    ext y
    simp
  have hinter : M'.space ∩ L.space = ⋃ i, ι₀ '' J i := by
    rw [hLspace', inter_iUnion]
    exact iUnion_congr fun i => by rw [inter_comm, hDM i]
  have hLbd' : (boundaryComplex 2 L).space = ⋃ i, ι₀ '' J i := by
    rw [hLbd]
    ext y
    simp
  obtain ⟨R, hRfin, hR, hRspace⟩ := exists_isCombinatorialManifold_space_union M' L hM' hL
    (hinter.trans hM'bd.symm) (hinter.trans hLbd'.symm)
  let _ : Finite R.faces := hRfin.to_subtype
  have hM'c : IsConnected M'.space := by
    rw [hM'space]
    exact hconn.image ι₀ ι₀.continuous_of_finiteDimensional.continuousOn
  have hRc : IsConnected R.space := by
    have h := IsConnected.union_biUnion hM'c Finset.univ
      (fun i _ => IsPLBall.isConnected ⟨r i, hr i⟩) fun i _ => by
        rw [inter_comm, hDM i]
        exact (hJ i).nonempty.image ι₀
    rw [hRspace, hLspace']
    simpa using h
  let Bd := boundaryComplex 2 M'
  let _ : Finite Bd.faces := (boundaryComplex_faces_finite 2 M').to_subtype
  have hsplit := eulerChar_eq_add_sub_of_space_union R M' L Bd hRspace
    (by rw [hinter]; exact hM'bd)
  have hχM := eulerChar_eq_of_isPLHomeomorphOn M M' hι
  have hχL : eulerChar L = Nat.card ι := by
    rw [eulerChar_eq_singular L ℚ, hLspace]
    have h := IsPolyhedron.eulerChar_biUnion (Finset.univ : Finset ι)
      (fun i _ => IsPLBall.isPolyhedron ⟨r i, hr i⟩) (fun i _ j _ hij => hDdisj hij)
    rw [h.2, Finset.sum_congr rfl fun i _ => IsPLBall.homologyEulerChar_eq_one ⟨r i, hr i⟩]
    simp [Nat.card_eq_fintype_card]
  have hχBd : eulerChar Bd = 0 := by
    rw [eulerChar_eq_singular Bd ℚ, hM'bd]
    have hsph : ∀ i : ι, IsPLSphere 1 (ι₀ '' J i) := fun i =>
      (hJ i).of_isPLHomeomorphOn
        ((hJ i).isPolyhedron.isPLHomeomorphOn_linearMap_image ι₀ hι₀)
    have hU : (⋃ i : ι, ι₀ '' J i) = ⋃ i ∈ (Finset.univ : Finset ι), ι₀ '' J i := by
      ext y
      simp
    rw [hU]
    have h := IsPolyhedron.eulerChar_biUnion (Finset.univ : Finset ι)
      (fun i _ => (hsph i).isPolyhedron) fun i _ j _ hij =>
        (hdisj hij).image hι₀.injOn (subset_univ _) (subset_univ _)
    rw [h.2]
    exact Finset.sum_eq_zero fun i _ => (hsph i).homologyEulerChar_eq_zero
  have hχR : SimplicialComplex.faceEulerChar R.toPreAbstractSimplicialComplex = 2 := by
    change eulerChar R = 2
    rw [hsplit, hχBd, hχL, ← hχM, sub_zero]
    change SimplicialComplex.faceEulerChar M.toPreAbstractSimplicialComplex + _ = 2
    rw [hχ]
    ring
  refine ⟨R.space, D, r, hR.isPLSphere_two_of_faceEulerChar_eq_two R hRc hχR, ?_, hr, hrbd,
    fun i => by rw [← hM'space]; exact hDM i, hDdisj⟩
  rw [hRspace, hLspace', hM'space]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SurfaceCapSphere.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section33BoundaryMatch.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem isPLHomeomorphOn_fst_inl {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {P : Set E} (hP : IsPolyhedron P) :
    IsPLHomeomorphOn Prod.fst (LinearMap.inl ℝ E F '' P) P := by
  have hκ := hP.isPLHomeomorphOn_linearMap_image (LinearMap.inl ℝ E F) LinearMap.inl_injective
  refine hκ.symm.congr ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [hκ.bijOn.invOn_invFunOn.1 hy]
  rfl

section PieceMap

variable {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3} {C Cpp : E3 → Set E3}
  {D Dbd Ec Eint Ebd : Finset E3 → Set E3} {h : E3 → E3}
  {XK : Geometry.SimplicialComplex ℝ E3} {AK : E3 → Geometry.SimplicialComplex ℝ E3}

theorem IsHandleDecompositionOfTube.exists_piece_map
    (hd : IsHandleDecompositionOfTube K N C D Dbd h N' Ec Eint Ebd Cpp)
    (h34 : HasSinglePolygonTraces K h Ec XK.space)
    (h56 : HasConnectedHandlePieces K Ec Cpp XK.space AK)
    (hχ : ∀ v ∈ K.vertices, ∀ [Finite (AK v).faces],
      SimplicialComplex.faceEulerChar (AK v).toPreAbstractSimplicialComplex =
        2 - ((edgesAt K v).ncard : ℤ))
    {R : Finset E3 → (Fin 3 → ℝ) → E3}
    (hR : ∀ e ∈ K.faces, e.card = 2 → IsPLHomeomorphOn (R e) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D e) ∧
      Dbd e = R e '' stdSimplexBoundary 2)
    {w : E3} (hw : w ∈ K.vertices) {e₀ : Finset E3} (he₀ : e₀ ∈ edgesAt K w) {φ : E3 → E3}
    (hφ : IsPLHomeomorphOn φ (Dbd e₀) (Ec e₀ ∩ frontier XK.space)) :
    ∃ G₀ : E3 → E3,
      IsPLHomeomorphOn G₀ (frontier (C w) ∩ frontier N) (Cpp w ∩ frontier XK.space) ∧
      EqOn G₀ φ (Dbd e₀) ∧
      (∀ e ∈ edgesAt K w, G₀ '' Dbd e = Ec e ∩ frontier XK.space) ∧
      ∀ ψ : Finset E3 → E3 → E3,
        (∀ e ∈ edgesAt K w, e ≠ e₀ →
          IsPLHomeomorphOn (ψ e) (Dbd e) (Ec e ∩ frontier XK.space)) →
        (∀ e ∈ edgesAt K w, e ≠ e₀ → IsPLCirclePositive (Ec e ∩ frontier XK.space)
          (ψ e ∘ Function.invFunOn G₀ (Dbd e))) →
        ∃ G : E3 → E3,
          IsPLHomeomorphOn G (frontier (C w) ∩ frontier N) (Cpp w ∩ frontier XK.space) ∧
          EqOn G φ (Dbd e₀) ∧ ∀ e ∈ edgesAt K w, e ≠ e₀ → EqOn G (ψ e) (Dbd e) := by
  classical
  have ht := hd.tube
  let ι := {e // e ∈ edgesAt K w}
  have hfin : (edgesAt K w).Finite := ht.facesFinite.subset fun e he => he.1
  have _ : Finite ι := hfin.to_subtype
  let _ : Fintype ι := Fintype.ofFinite ι
  have hS : IsPLSphere 2 (frontier (C w)) := (ht.dualBall w hw).isPLSphere_frontier (n := 2)
  have hq : ∀ e : ι, IsPLHomeomorphOn (R e.1) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D e.1) := fun e =>
    (hR e.1 e.2.1 e.2.2.1).1
  have hc : ∀ e : ι, R e.1 '' stdSimplexBoundary 2 = Dbd e.1 := fun e =>
    (hR e.1 e.2.1 e.2.2.1).2.symm
  have hDS : ∀ e : ι, D e.1 ⊆ frontier (C w) := fun e =>
    ht.splitDisk_subset_frontier hw e.2.1 e.2.2.1 e.2.2.2
  have hdis : Pairwise fun e f : ι => Disjoint (D e.1) (D f.1) :=
    fun e f hef => ht.splitDisjoint e.2.1 e.2.2.1 f.2.1 f.2.2.1 fun h => hef (Subtype.ext h)
  have hholed : frontier (C w) \ ⋃ e : ι, (D e.1 \ R e.1 '' stdSimplexBoundary 2) =
      frontier (C w) ∩ frontier N := by
    rw [ht.freeFace_eq_sdiff hw]
    congr 1
    exact iUnion_congr fun e => by rw [hc e]
  obtain ⟨hAKfin, hAKsp, hAKman, hAKconn, hAKbd⟩ := h56.2.2 w hw
  let _ : Finite (AK w).faces := hAKfin.to_subtype
  let J : ι → Set E3 := fun e => Ec e.1 ∩ frontier XK.space
  have hJ : ∀ e : ι, IsPLSphere 1 (J e) := fun e => (h34 e.1 e.2.1 e.2.2.1).1
  have hJdis : Pairwise fun e f : ι => Disjoint (J e) (J f) := fun e f hef =>
    (hd.pseudoCellDisjoint e.1 e.2.1 e.2.2.1 f.1 f.2.1 f.2.2.1 fun h => hef (Subtype.ext h)).mono
      inter_subset_left inter_subset_left
  have hbd : (boundaryComplex 2 (AK w)).space = ⋃ e : ι, J e := by
    rw [hAKbd]
    ext y
    simp only [mem_iUnion, exists_prop, J]
    constructor
    · rintro ⟨e, he, hy⟩
      exact ⟨⟨e, he⟩, hy⟩
    · rintro ⟨e, hy⟩
      exact ⟨e.1, e.2, hy⟩
  have hχw : SimplicialComplex.faceEulerChar (AK w).toPreAbstractSimplicialComplex =
      2 - Nat.card ι := by
    rw [hχ w hw, Nat.card_coe_set_eq]
  obtain ⟨S', D', q', hS', hS'eq, hq', hq'bd, hD'M, hD'dis⟩ :=
    hAKman.exists_isPLSphere_cap (AK w) hAKconn J hJ hJdis (by convert hbd using 3) hχw
  let κ : E3 →ₗ[ℝ] E3 × (ι → ℝ) := LinearMap.inl ℝ E3 (ι → ℝ)
  have hD'S' : ∀ e : ι, D' e ⊆ S' := fun e => by
    rw [hS'eq]
    exact subset_union_of_subset_right (subset_iUnion D' e) _
  have hA'poly : IsPolyhedron (Cpp w ∩ frontier XK.space) := by
    rw [← hAKsp]
    exact isPolyhedron_space (AK w)
  have hholed' : S' \ ⋃ e : ι, (D' e \ q' e '' stdSimplexBoundary 2) =
      κ '' (Cpp w ∩ frontier XK.space) := by
    rw [← hAKsp]
    apply Subset.antisymm
    · rintro y ⟨hyS, hy⟩
      rw [hS'eq] at hyS
      rcases hyS with hyA | hyD
      · exact hyA
      · obtain ⟨e, hye⟩ := mem_iUnion.mp hyD
        have hyc : y ∈ q' e '' stdSimplexBoundary 2 := by
          by_contra hyc
          exact hy (mem_iUnion.mpr ⟨e, hye, hyc⟩)
        rw [hq'bd e] at hyc
        obtain ⟨z, hz, rfl⟩ := hyc
        exact ⟨z, (boundaryComplex_space_subset 2 (AK w)) (hbd ▸ mem_iUnion.mpr ⟨e, hz⟩), rfl⟩
    · intro y hy
      refine ⟨by rw [hS'eq]; exact Or.inl hy, ?_⟩
      simp only [mem_iUnion, not_exists]
      intro e hye
      exact hye.2 (by rw [hq'bd e, ← hD'M e]; exact ⟨hye.1, hy⟩)
  have hc' : ∀ e : ι, q' e '' stdSimplexBoundary 2 = κ '' J e := hq'bd
  have hJpoly : ∀ e : ι, IsPolyhedron (J e) := fun e => (hJ e).isPolyhedron
  have hκJ : ∀ e : ι, IsPLHomeomorphOn κ (J e) (κ '' J e) := fun e =>
    (hJpoly e).isPLHomeomorphOn_linearMap_image κ LinearMap.inl_injective
  let i₀ : ι := ⟨e₀, he₀⟩
  have hφF : IsPLHomeomorphOn (κ ∘ φ) (R i₀.1 '' stdSimplexBoundary 2)
      (q' i₀ '' stdSimplexBoundary 2) := by
    rw [hc i₀, hc' i₀]
    exact hφ.trans (hκJ i₀)
  obtain ⟨G₀F, hG₀F, hG₀Fφ, hG₀Fc, hextF⟩ := hS.exists_isPLHomeomorphOn_holed hS'
    (D := fun e => D e.1) (q := fun e => R e.1) hq hq' hDS hD'S' hdis hD'dis i₀ hφF
  rw [hholed, hholed'] at hG₀F
  have hfst := isPLHomeomorphOn_fst_inl (F := ι → ℝ) hA'poly
  have hG₀Fc' : ∀ e : ι, G₀F '' Dbd e.1 = κ '' J e := fun e => by
    have h1 := hG₀Fc e
    rwa [hc e, hc' e] at h1
  have hrimA : ∀ e : ι, Dbd e.1 ⊆ frontier (C w) ∩ frontier N := fun e =>
    ht.rim_subset_freeFace e.2.1 e.2.2.1 hw e.2.2.2
  have hG₀img : ∀ e : ι, (Prod.fst ∘ G₀F) '' Dbd e.1 = J e := fun e => by
    rw [image_comp, hG₀Fc' e, image_image]
    exact image_id' _
  have hG₀Fκ : ∀ e : ι, ∀ x ∈ Dbd e.1, G₀F x = κ (G₀F x).1 := by
    intro e x hx
    obtain ⟨y, -, hy⟩ := (hG₀Fc' e).subset (mem_image_of_mem G₀F hx)
    rw [← hy]
    rfl
  refine ⟨Prod.fst ∘ G₀F, hG₀F.trans hfst, ?_, fun e he => hG₀img ⟨e, he⟩, ?_⟩
  · intro y hy
    have hy' : y ∈ R i₀.1 '' stdSimplexBoundary 2 := by rw [hc i₀]; exact hy
    change (G₀F y).1 = φ y
    rw [hG₀Fφ hy']
    rfl
  · intro ψ hψ hpos
    let ψF : ι → E3 → E3 × (ι → ℝ) := fun e => κ ∘ ψ e.1
    have hψF : ∀ e : ι, e ≠ i₀ → IsPLHomeomorphOn (ψF e) (R e.1 '' stdSimplexBoundary 2)
        (q' e '' stdSimplexBoundary 2) := by
      intro e he
      rw [hc e, hc' e]
      exact (hψ e.1 e.2 fun h => he (Subtype.ext h)).trans (hκJ e)
    have hposF : ∀ e : ι, e ≠ i₀ → IsPLCirclePositive (q' e '' stdSimplexBoundary 2)
        (ψF e ∘ Function.invFunOn G₀F (R e.1 '' stdSimplexBoundary 2)) := by
      intro e he
      have hne : e.1 ≠ e₀ := fun h => he (Subtype.ext h)
      have hψe := hψ e.1 e.2 hne
      have hsurj : SurjOn (Prod.fst ∘ G₀F) (Dbd e.1) (J e) := (hG₀img e) ▸ surjOn_image _ _
      have hmu : MapsTo (ψ e.1 ∘ Function.invFunOn (Prod.fst ∘ G₀F) (Dbd e.1)) (J e) (J e) :=
        fun y hy => hψe.bijOn.mapsTo (hsurj.mapsTo_invFunOn hy)
      have h1 := (hpos e.1 e.2 hne).conj hmu (hκJ e).isPiecewiseAffineOn.continuousOn
        (hκJ e).bijOn
      rw [hc e, hc' e]
      refine h1.of_eqOn ?_
      rintro _ ⟨y, hy, rfl⟩
      have hx := hsurj.mapsTo_invFunOn hy
      have hGx : (Prod.fst ∘ G₀F) (Function.invFunOn (Prod.fst ∘ G₀F) (Dbd e.1) y) = y :=
        hsurj.rightInvOn_invFunOn hy
      have hGFx : G₀F (Function.invFunOn (Prod.fst ∘ G₀F) (Dbd e.1) y) = κ y := by
        rw [hG₀Fκ e _ hx]
        exact congrArg κ hGx
      have hinj : InjOn G₀F (Dbd e.1) := hG₀F.bijOn.injOn.mono (hrimA e)
      have hinv : Function.invFunOn G₀F (Dbd e.1) (κ y) =
          Function.invFunOn (Prod.fst ∘ G₀F) (Dbd e.1) y := by
        rw [← hGFx]
        exact hinj.leftInvOn_invFunOn hx
      change κ (ψ e.1 (Function.invFunOn G₀F (Dbd e.1) (κ y))) =
        κ (ψ e.1 (Function.invFunOn (Prod.fst ∘ G₀F) (Dbd e.1)
          (Function.invFunOn κ (J e) (κ y))))
      rw [hinv, (hκJ e).bijOn.invOn_invFunOn.1 hy]
    obtain ⟨GF, hGF, hGFφ, hGFψ⟩ := hextF ψF hψF hposF
    rw [hholed, hholed'] at hGF
    refine ⟨Prod.fst ∘ GF, hGF.trans hfst, ?_, ?_⟩
    · intro y hy
      have hy' : y ∈ R i₀.1 '' stdSimplexBoundary 2 := by rw [hc i₀]; exact hy
      change (GF y).1 = φ y
      rw [hGFφ hy']
      rfl
    · intro e he hne y hy
      have hy' : y ∈ R e '' stdSimplexBoundary 2 := by rw [hc ⟨e, he⟩]; exact hy
      change (GF y).1 = ψ e y
      rw [hGFψ ⟨e, he⟩ (fun h => hne (congrArg Subtype.val h)) hy']
      rfl

theorem IsHandleDecompositionOfTube.exists_boundaryMatch_step
    (hd : IsHandleDecompositionOfTube K N C D Dbd h N' Ec Eint Ebd Cpp)
    (hconn : IsConnected K.space) (h2 : IsPolyhedralTubeNeighborhood K h N' Ec Eint Ebd XK)
    (h34 : HasSinglePolygonTraces K h Ec XK.space)
    (h56 : HasConnectedHandlePieces K Ec Cpp XK.space AK)
    (hχ : ∀ v ∈ K.vertices, ∀ [Finite (AK v).faces],
      SimplicialComplex.faceEulerChar (AK v).toPreAbstractSimplicialComplex =
        2 - ((edgesAt K v).ncard : ℤ))
    {R : Finset E3 → (Fin 3 → ℝ) → E3}
    (hR : ∀ e ∈ K.faces, e.card = 2 → IsPLHomeomorphOn (R e) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D e) ∧
      Dbd e = R e '' stdSimplexBoundary 2)
    {W : Finset K.vertices} {f : E3 → E3}
    (hf : ∀ v ∈ W,
      IsPLHomeomorphOn f (frontier (C v) ∩ frontier N) (Cpp v ∩ frontier XK.space))
    (hfrim : ∀ v ∈ W, ∀ e ∈ edgesAt K v, f '' Dbd e = Ec e ∩ frontier XK.space)
    (hW : ∀ u ∈ W, ∀ v ∈ W, ∃ p : (SimplicialComplex.edgeGraph K).Walk u v,
      p.IsPath ∧ ∀ z ∈ p.support, z ∈ W)
    {w x₀ : K.vertices} (hw : w ∉ W) (hx₀ : x₀ ∈ W)
    (hadj : (SimplicialComplex.edgeGraph K).Adj x₀ w) :
    ∃ f' : E3 → E3,
      (∀ v ∈ insert w W,
        IsPLHomeomorphOn f' (frontier (C v) ∩ frontier N) (Cpp v ∩ frontier XK.space)) ∧
      ∀ v ∈ insert w W, ∀ e ∈ edgesAt K v, f' '' Dbd e = Ec e ∩ frontier XK.space := by
  classical
  have ht := hd.tube
  have hx₀w : (x₀ : E3) ≠ w := fun h => hadj.1 (Subtype.ext h)
  have he₀F : ({(x₀ : E3), (w : E3)} : Finset E3) ∈ K.faces := by
    have h := hadj.2
    rwa [classical_insert_singleton_eq_pair] at h
  have he₀w : ({(x₀ : E3), (w : E3)} : Finset E3) ∈ edgesAt K w :=
    ⟨he₀F, Finset.card_pair hx₀w, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hx₀e₀ : (x₀ : E3) ∈ ({(x₀ : E3), (w : E3)} : Finset E3) := Finset.mem_insert_self _ _
  have hrimpoly : ∀ e ∈ edgesAt K w, IsPolyhedron (Dbd e) := fun e he => by
    rw [(hR e he.1 he.2.1).2]
    exact ((hR e he.1 he.2.1).1.isPLSphere_image_stdSimplexBoundary (n := 1)).isPolyhedron
  have hfrimPL : ∀ e ∈ edgesAt K w, (∃ v ∈ W, (v : E3) ∈ e) →
      IsPLHomeomorphOn f (Dbd e) (Ec e ∩ frontier XK.space) := by
    rintro e he ⟨v, hv, hve⟩
    have h1 := (hf v hv).restrict (hrimpoly e he)
      (ht.rim_subset_freeFace he.1 he.2.1 v.2 hve)
    rwa [hfrim v hv e ⟨he.1, he.2.1, hve⟩] at h1
  obtain ⟨G₀, hG₀, hG₀φ, hG₀rim, hext⟩ := hd.exists_piece_map h34 h56 hχ hR w.2 he₀w
    (hfrimPL _ he₀w ⟨x₀, hx₀, hx₀e₀⟩)
  have hG₀g : ∀ g ∈ edgesAt K w, IsPLHomeomorphOn G₀ (Dbd g) (Ec g ∩ frontier XK.space) := by
    intro g hg
    have h1 := hG₀.restrict (hrimpoly g hg) (ht.rim_subset_freeFace hg.1 hg.2.1 w.2 hg.2.2)
    rwa [hG₀rim g hg] at h1
  have hJsph : ∀ g ∈ edgesAt K w, IsPLSphere 1 (Ec g ∩ frontier XK.space) := fun g hg =>
    (h34 g hg.1 hg.2.1).1
  have hG₀pos : ∀ g ∈ edgesAt K w, IsPLCirclePositive (Ec g ∩ frontier XK.space)
      (G₀ ∘ Function.invFunOn G₀ (Dbd g)) := fun g hg =>
    (isPLCirclePositive_id (hJsph g hg)).of_eqOn fun z hz =>
      (hG₀g g hg).bijOn.surjOn.rightInvOn_invFunOn hz
  have hXpoly : ∀ v ∈ K.vertices, IsPolyhedron (Cpp v ∩ frontier XK.space) := fun v hv => by
    obtain ⟨hfin, hsp, -⟩ := h56.2.2 v hv
    let _ : Finite (AK v).faces := hfin.to_subtype
    rw [← hsp]
    exact isPolyhedron_space (AK v)
  have hgood : ∀ e ∈ edgesAt K w, e ≠ {(x₀ : E3), (w : E3)} → (∃ v ∈ W, (v : E3) ∈ e) →
      IsPLCirclePositive (Ec e ∩ frontier XK.space) (f ∘ Function.invFunOn G₀ (Dbd e)) := by
    by_contra hbad
    push Not at hbad
    obtain ⟨e, he, hne, ⟨x, hx, hxe⟩, hnpos⟩ := hbad
    have hrefl : ∀ g ∈ edgesAt K w, ∃ (r : E3 → E3) (a : ℝ → E3),
        IsPLHomeomorphOn r (Dbd g) (Dbd g) ∧ ¬ IsPLCirclePositive (Dbd g) r ∧
        IsPLHomeomorphOn a (Icc 0 1) (a '' Icc 0 1) ∧ a '' Icc 0 1 ⊆ Dbd g ∧
        ∀ t ∈ Icc (0 : ℝ) 1, r (a t) = a (1 - t) := by
      intro g hg
      have hsph : IsPLSphere 1 (Dbd g) := by
        rw [(hR g hg.1 hg.2.1).2]
        exact (hR g hg.1 hg.2.1).1.isPLSphere_image_stdSimplexBoundary (n := 1)
      obtain ⟨r, A, a, hr, hnr, -, ha, hAS, hra⟩ := exists_isPLHomeomorphOn_reflection_arc hsph
      rw [← ha.image_eq] at hAS
      exact ⟨r, a, hr, hnr, by rw [ha.image_eq]; exact ha, hAS, hra⟩
    choose! r a hr hnr ha hac hra using hrefl
    let pos : Finset E3 → Prop := fun g =>
      IsPLCirclePositive (Ec g ∩ frontier XK.space) (f ∘ Function.invFunOn G₀ (Dbd g))
    let ψ : Finset E3 → E3 → E3 := fun g =>
      if (∃ v ∈ W, (v : E3) ∈ g) then (if pos g then f else f ∘ r g) else G₀
    have hflip : ∀ g ∈ edgesAt K w, (∃ v ∈ W, (v : E3) ∈ g) → ¬ pos g →
        IsPLCirclePositive (Ec g ∩ frontier XK.space)
          ((f ∘ r g) ∘ Function.invFunOn G₀ (Dbd g)) := by
      intro g hg hpre hng
      have hu : IsPLHomeomorphOn (f ∘ Function.invFunOn G₀ (Dbd g))
          (Ec g ∩ frontier XK.space) (Ec g ∩ frontier XK.space) :=
        (hG₀g g hg).symm.trans (hfrimPL g hg hpre)
      have hv : IsPLHomeomorphOn (G₀ ∘ r g ∘ Function.invFunOn G₀ (Dbd g))
          (Ec g ∩ frontier XK.space) (Ec g ∩ frontier XK.space) :=
        (hG₀g g hg).symm.trans ((hr g hg).trans (hG₀g g hg))
      have hnv : ¬ IsPLCirclePositive (Ec g ∩ frontier XK.space)
          (G₀ ∘ r g ∘ Function.invFunOn G₀ (Dbd g)) := by
        intro hpv
        apply hnr g hg
        have hc := hpv.conj hv.bijOn.mapsTo (hG₀g g hg).symm.isPiecewiseAffineOn.continuousOn
          (hG₀g g hg).symm.bijOn
        refine hc.of_eqOn fun y hy => ?_
        have hGy : G₀ y ∈ Ec g ∩ frontier XK.space := (hG₀g g hg).bijOn.mapsTo hy
        have h1 : Function.invFunOn (Function.invFunOn G₀ (Dbd g))
            (Ec g ∩ frontier XK.space) y = G₀ y := by
          have h := (hG₀g g hg).symm.bijOn.injOn.leftInvOn_invFunOn hGy
          rwa [(hG₀g g hg).bijOn.invOn_invFunOn.1 hy] at h
        change r g y = Function.invFunOn G₀ (Dbd g) (G₀ (r g (Function.invFunOn G₀ (Dbd g)
          (Function.invFunOn (Function.invFunOn G₀ (Dbd g)) (Ec g ∩ frontier XK.space) y))))
        rw [h1, (hG₀g g hg).bijOn.invOn_invFunOn.1 hy,
          (hG₀g g hg).bijOn.invOn_invFunOn.1 ((hr g hg).bijOn.mapsTo hy)]
      have hcomp := isPLCirclePositive_comp_of_not_isPLCirclePositive (u := f ∘
        Function.invFunOn G₀ (Dbd g)) (v := G₀ ∘ r g ∘ Function.invFunOn G₀ (Dbd g))
        (hJsph g hg) hu hv hng hnv
      refine hcomp.of_eqOn fun z hz => ?_
      have hz' : Function.invFunOn G₀ (Dbd g) z ∈ Dbd g :=
        (hG₀g g hg).bijOn.surjOn.mapsTo_invFunOn hz
      change f (r g (Function.invFunOn G₀ (Dbd g) z)) = f (Function.invFunOn G₀ (Dbd g)
        (G₀ (r g (Function.invFunOn G₀ (Dbd g) z))))
      rw [(hG₀g g hg).bijOn.invOn_invFunOn.1 ((hr g hg).bijOn.mapsTo hz')]
    have hψ1 : ∀ g, (∃ v ∈ W, (v : E3) ∈ g) → pos g → ψ g = f := fun g h1 h2 => by
      simp only [ψ, ite_eq_left h1, ite_eq_left h2]
    have hψ2 : ∀ g, (∃ v ∈ W, (v : E3) ∈ g) → ¬ pos g → ψ g = f ∘ r g := fun g h1 h2 => by
      simp only [ψ, ite_eq_left h1, ite_eq_right h2]
    have hψ3 : ∀ g, ¬ (∃ v ∈ W, (v : E3) ∈ g) → ψ g = G₀ := fun g h1 => by
      simp only [ψ, ite_eq_right h1]
    have hψ : ∀ g ∈ edgesAt K w, g ≠ {(x₀ : E3), (w : E3)} →
        IsPLHomeomorphOn (ψ g) (Dbd g) (Ec g ∩ frontier XK.space) := by
      intro g hg _
      by_cases hpre : ∃ v ∈ W, (v : E3) ∈ g
      · by_cases hp : pos g
        · rw [hψ1 g hpre hp]
          exact hfrimPL g hg hpre
        · rw [hψ2 g hpre hp]
          exact (hr g hg).trans (hfrimPL g hg hpre)
      · rw [hψ3 g hpre]
        exact hG₀g g hg
    have hψpos : ∀ g ∈ edgesAt K w, g ≠ {(x₀ : E3), (w : E3)} →
        IsPLCirclePositive (Ec g ∩ frontier XK.space) (ψ g ∘ Function.invFunOn G₀ (Dbd g)) := by
      intro g hg _
      by_cases hpre : ∃ v ∈ W, (v : E3) ∈ g
      · by_cases hp : pos g
        · rw [hψ1 g hpre hp]
          exact hp
        · rw [hψ2 g hpre hp]
          exact hflip g hg hpre hp
      · rw [hψ3 g hpre]
        exact hG₀pos g hg
    obtain ⟨G, hG, hGφ, hGψ⟩ := hext ψ hψ hψpos
    have hGrim : ∀ g ∈ edgesAt K w, G '' Dbd g = Ec g ∩ frontier XK.space := by
      intro g hg
      by_cases hge : g = {(x₀ : E3), (w : E3)}
      · subst hge
        rw [image_congr hGφ]
        exact (hfrimPL _ he₀w ⟨x₀, hx₀, hx₀e₀⟩).image_eq
      · rw [image_congr (hGψ g hg hge)]
        exact (hψ g hg hge).image_eq
    have hfPi := hd.isPLHomeomorphOn_iUnion_freeFace hXpoly W hf hfrim
    obtain ⟨p, hp, hpW⟩ := hW x hx x₀ hx₀
    have hGe : ∀ y ∈ Dbd e, G y = f (r e y) := by
      intro y hy
      rw [hGψ e he hne hy, hψ2 e ⟨x, hx, hxe⟩ hnpos]
      rfl
    exact hd.false_of_reversed_rim hconn h2.facesFinite h2.isManifold h56.2.1 hR hfPi
      (fun v hv => (hf v hv).bijOn.mapsTo) hw hx hx₀ he hxe he₀w hx₀e₀ hne p hp hpW hG hGrim
      hGφ (hr e he) (hnr e he) (ha e he) (hac e he) (hra e he) hGe
  let ψ : Finset E3 → E3 → E3 := fun g => if (∃ v ∈ W, (v : E3) ∈ g) then f else G₀
  have hψ1 : ∀ g, (∃ v ∈ W, (v : E3) ∈ g) → ψ g = f := fun g h1 => by
    simp only [ψ, ite_eq_left h1]
  have hψ3 : ∀ g, ¬ (∃ v ∈ W, (v : E3) ∈ g) → ψ g = G₀ := fun g h1 => by
    simp only [ψ, ite_eq_right h1]
  have hψ : ∀ g ∈ edgesAt K w, g ≠ {(x₀ : E3), (w : E3)} →
      IsPLHomeomorphOn (ψ g) (Dbd g) (Ec g ∩ frontier XK.space) := by
    intro g hg _
    by_cases hpre : ∃ v ∈ W, (v : E3) ∈ g
    · rw [hψ1 g hpre]
      exact hfrimPL g hg hpre
    · rw [hψ3 g hpre]
      exact hG₀g g hg
  have hψpos : ∀ g ∈ edgesAt K w, g ≠ {(x₀ : E3), (w : E3)} →
      IsPLCirclePositive (Ec g ∩ frontier XK.space) (ψ g ∘ Function.invFunOn G₀ (Dbd g)) := by
    intro g hg hne
    by_cases hpre : ∃ v ∈ W, (v : E3) ∈ g
    · rw [hψ1 g hpre]
      exact hgood g hg hne hpre
    · rw [hψ3 g hpre]
      exact hG₀pos g hg
  obtain ⟨G, hG, hGφ, hGψ⟩ := hext ψ hψ hψpos
  have hGrim : ∀ g ∈ edgesAt K w, G '' Dbd g = Ec g ∩ frontier XK.space := by
    intro g hg
    by_cases hge : g = {(x₀ : E3), (w : E3)}
    · subst hge
      rw [image_congr hGφ]
      exact (hfrimPL _ he₀w ⟨x₀, hx₀, hx₀e₀⟩).image_eq
    · rw [image_congr (hGψ g hg hge)]
      exact (hψ g hg hge).image_eq
  have hGf : ∀ v ∈ W, EqOn G f ((frontier (C w) ∩ frontier N) ∩ (frontier (C v) ∩ frontier N)) := by
    intro v hv y hy
    have hwv : (w : E3) ≠ v := fun h => hw (Subtype.ext h ▸ hv)
    obtain ⟨g, hg, hgc, hwg, hvg, hyg⟩ := ht.exists_rim_of_mem_freeFace_inter w.2 v.2 hwv hy.1 hy.2
    by_cases hge : g = {(x₀ : E3), (w : E3)}
    · subst hge
      exact hGφ hyg
    · rw [hGψ g ⟨hg, hgc, hwg⟩ hge hyg, hψ1 g ⟨v, hv, hvg⟩]
  refine ⟨(frontier (C w) ∩ frontier N).piecewise G f, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hG.congr fun y hy => piecewise_eq_of_mem _ _ _ hy
    · refine (hf v hv).congr fun y hy => ?_
      by_cases hyw : y ∈ frontier (C w) ∩ frontier N
      · rw [piecewise_eq_of_mem _ _ _ hyw]
        exact hGf v hv ⟨hyw, hy⟩
      · exact piecewise_eq_of_notMem _ _ _ hyw
  · intro v hv g hg
    rcases Finset.mem_insert.mp hv with rfl | hv
    · refine (image_congr fun y hy => ?_).trans (hGrim g hg)
      exact piecewise_eq_of_mem _ _ _
        (ht.rim_subset_freeFace hg.1 hg.2.1 (Subtype.coe_prop _) hg.2.2 hy)
    · rw [← hfrim v hv g hg]
      refine image_congr fun y hy => ?_
      have hyv := ht.rim_subset_freeFace hg.1 hg.2.1 v.2 hg.2.2 hy
      by_cases hyw : y ∈ frontier (C w) ∩ frontier N
      · rw [piecewise_eq_of_mem _ _ _ hyw]
        exact hGf v hv ⟨hyw, hyv⟩
      · exact piecewise_eq_of_notMem _ _ _ hyw

end PieceMap

section Leaves

variable {K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))}
  {N N' : Set (EuclideanSpace ℝ (Fin 3))}
  {C Cpp : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))}
  {D Dbd Ec Eint Ebd : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3))}
  {h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {XK : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))}
  {AK : EuclideanSpace ℝ (Fin 3) → Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))}

theorem exists_section33BoundaryMatch
    (hd : IsHandleDecompositionOfTube K N C D Dbd h N' Ec Eint Ebd Cpp)
    (hconn : IsConnected K.space)
    (h2 : IsPolyhedralTubeNeighborhood K h N' Ec Eint Ebd XK)
    (h34 : HasSinglePolygonTraces K h Ec XK.space)
    (h56 : HasConnectedHandlePieces K Ec Cpp XK.space AK)
    (hχ : ∀ v ∈ K.vertices, ∀ [Finite (AK v).faces],
      SimplicialComplex.faceEulerChar (AK v).toPreAbstractSimplicialComplex =
        2 - ((edgesAt K v).ncard : ℤ)) :
    ∃ g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsPLHomeomorphOn g (frontier N) (frontier XK.space) ∧
      (∀ v ∈ K.vertices, g '' (frontier (C v) ∩ frontier N) = Cpp v ∩ frontier XK.space) ∧
      ∀ e ∈ K.faces, e.card = 2 → g '' Dbd e = Ec e ∩ frontier XK.space := by
  classical
  have ht := hd.tube
  have hRex : ∀ e : Finset E3, ∃ R : (Fin 3 → ℝ) → E3, e ∈ K.faces → e.card = 2 →
      IsPLHomeomorphOn R (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D e) ∧ Dbd e = R '' stdSimplexBoundary 2 := by
    intro e
    by_cases he : e ∈ K.faces ∧ e.card = 2
    · obtain ⟨r, hr, hrb⟩ := ht.splitCell e he.1 he.2
      exact ⟨r, fun _ _ => ⟨hr, hrb⟩⟩
    · exact ⟨fun _ => 0, fun h1 h2 => absurd ⟨h1, h2⟩ he⟩
  choose R hR using hRex
  let _ : Finite K.faces := ht.facesFinite.to_subtype
  let _ : Fintype K.vertices := ht.finite_vertices.fintype
  have hgraph := edgeGraph_connected_of_isConnected_space K hconn
  have hXpoly : ∀ v ∈ K.vertices, IsPolyhedron (Cpp v ∩ frontier XK.space) := fun v hv => by
    obtain ⟨hfin, hsp, -⟩ := h56.2.2 v hv
    let _ : Finite (AK v).faces := hfin.to_subtype
    rw [← hsp]
    exact isPolyhedron_space (AK v)
  obtain ⟨e₁, he₁, he₁c⟩ := ht.hasEdge
  obtain ⟨a, hae, b, hbe, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < e₁.card)
  have ha : a ∈ K.vertices :=
    K.down_closed he₁ (Finset.singleton_subset_iff.mpr hae) (Finset.singleton_nonempty a)
  obtain ⟨f₀, hf₀, hf₀rim⟩ : ∃ f₀ : E3 → E3,
      IsPLHomeomorphOn f₀ (frontier (C a) ∩ frontier N) (Cpp a ∩ frontier XK.space) ∧
      ∀ e ∈ edgesAt K a, f₀ '' Dbd e = Ec e ∩ frontier XK.space := by
    have hDsph : IsPLSphere 1 (Dbd e₁) := by
      rw [(hR e₁ he₁ he₁c).2]
      exact (hR e₁ he₁ he₁c).1.isPLSphere_image_stdSimplexBoundary (n := 1)
    obtain ⟨u, hu⟩ := hDsph
    obtain ⟨u', hu'⟩ := (h34 e₁ he₁ he₁c).1
    obtain ⟨G₀, hG₀, -, hG₀rim, -⟩ := hd.exists_piece_map h34 h56 hχ hR ha ⟨he₁, he₁c, hae⟩
      (hu.symm.trans hu')
    exact ⟨G₀, hG₀, hG₀rim⟩
  have hind : ∀ n : ℕ, ∃ (W : Finset K.vertices) (f : E3 → E3),
      (n ≤ W.card ∨ W = Finset.univ) ∧ W.Nonempty ∧
      (∀ v ∈ W,
        IsPLHomeomorphOn f (frontier (C v) ∩ frontier N) (Cpp v ∩ frontier XK.space)) ∧
      (∀ v ∈ W, ∀ e ∈ edgesAt K v, f '' Dbd e = Ec e ∩ frontier XK.space) ∧
      ∀ u ∈ W, ∀ v ∈ W, ∃ p : (SimplicialComplex.edgeGraph K).Walk u v,
        p.IsPath ∧ ∀ z ∈ p.support, z ∈ W := by
    intro n
    induction n with
    | zero =>
      refine ⟨{⟨a, ha⟩}, f₀, Or.inl (Nat.zero_le _), Finset.singleton_nonempty _, ?_, ?_, ?_⟩
      · intro v hv
        rw [Finset.mem_singleton.mp hv]
        exact hf₀
      · intro v hv
        rw [Finset.mem_singleton.mp hv]
        exact hf₀rim
      · intro u hu v hv
        rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
        exact ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, by simp⟩
    | succ n ih =>
      obtain ⟨W, f, hn, hne, hf, hfrim, hW⟩ := ih
      by_cases hWu : W = Finset.univ
      · exact ⟨W, f, Or.inr hWu, hne, hf, hfrim, hW⟩
      · obtain ⟨v, hv⟩ : ∃ v, v ∉ W := by
          by_contra hall
          push Not at hall
          exact hWu (Finset.eq_univ_iff_forall.mpr hall)
        obtain ⟨u, hu⟩ := hne
        obtain ⟨p⟩ := hgraph.preconnected u v
        obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart (↑W) (Finset.mem_coe.mpr hu)
          (fun h => hv (Finset.mem_coe.mp h))
        have hd1' : d.fst ∈ W := Finset.mem_coe.mp hd1
        have hd2' : d.snd ∉ W := fun h => hd2 (Finset.mem_coe.mpr h)
        obtain ⟨f', hf', hf'rim⟩ := hd.exists_boundaryMatch_step hconn h2 h34 h56 hχ hR hf
          hfrim hW hd2' hd1' d.adj
        refine ⟨insert d.snd W, f', Or.inl ?_, ⟨d.snd, Finset.mem_insert_self _ _⟩, hf', hf'rim,
          ?_⟩
        · rw [Finset.card_insert_of_notMem hd2']
          rcases hn with hn | hn
          · omega
          · exact absurd hn hWu
        · have hto : ∀ z ∈ W, ∃ p : (SimplicialComplex.edgeGraph K).Walk d.snd z,
              p.IsPath ∧ ∀ y ∈ p.support, y ∈ insert d.snd W := by
            intro z hz
            obtain ⟨q, hq, hqW⟩ := hW d.fst hd1' z hz
            refine ⟨SimpleGraph.Walk.cons d.adj.symm q, ?_, ?_⟩
            · exact hq.cons fun h => hd2' (hqW _ h)
            · intro y hy
              rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hy
              rcases hy with rfl | hy
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (hqW y hy)
          intro u hu v hv
          rcases Finset.mem_insert.mp hu with rfl | hu
          · rcases Finset.mem_insert.mp hv with rfl | hv
            · exact ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, by simp⟩
            · exact hto v hv
          · rcases Finset.mem_insert.mp hv with rfl | hv
            · obtain ⟨q, hq, hqW⟩ := hto u hu
              refine ⟨q.reverse, hq.reverse, fun y hy => ?_⟩
              rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hy
              exact hqW y hy
            · obtain ⟨q, hq, hqW⟩ := hW u hu v hv
              exact ⟨q, hq, fun y hy => Finset.mem_insert_of_mem (hqW y hy)⟩
  obtain ⟨W, f, hn, -, hf, hfrim, -⟩ := hind (Fintype.card K.vertices)
  have hWu : W = Finset.univ := by
    rcases hn with hn | hn
    · exact Finset.eq_univ_of_card W (le_antisymm (Finset.card_le_univ W) hn)
    · exact hn
  subst hWu
  have hglue := hd.isPLHomeomorphOn_iUnion_freeFace hXpoly Finset.univ hf hfrim
  have hsrc : ⋃ v ∈ (Finset.univ : Finset K.vertices), frontier (C v) ∩ frontier N =
      frontier N := by
    refine Eq.trans ?_ ht.frontier_eq_iUnion_freeFace.symm
    apply Subset.antisymm
    · exact iUnion₂_subset fun v _ => subset_iUnion₂
        (s := fun v (_ : v ∈ K.vertices) => frontier (C v) ∩ frontier N) v.1 v.2
    · exact iUnion₂_subset fun v hv => subset_iUnion₂
        (s := fun (v : K.vertices) (_ : v ∈ (Finset.univ : Finset K.vertices)) =>
          frontier (C (v : E3)) ∩ frontier N) ⟨v, hv⟩ (Finset.mem_univ _)
  have htgt : ⋃ v ∈ (Finset.univ : Finset K.vertices), Cpp v ∩ frontier XK.space =
      frontier XK.space := by
    apply Subset.antisymm
    · exact iUnion₂_subset fun v _ => inter_subset_right
    · intro y hy
      let _ : Finite XK.faces := h2.facesFinite.to_subtype
      have hyX : y ∈ XK.space :=
        (isPolyhedron_space XK).isClosed.frontier_subset hy
      have hyN' : y ∈ N' := interior_subset (h2.subsetInterior hyX)
      rw [hd.coversTube] at hyN'
      obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.mp hyN'
      exact mem_iUnion₂.mpr ⟨⟨v, hv⟩, Finset.mem_univ _, hyv, hy⟩
  rw [hsrc, htgt] at hglue
  refine ⟨f, hglue, fun v hv => (hf ⟨v, hv⟩ (Finset.mem_univ _)).image_eq, ?_⟩
  intro e he hc
  obtain ⟨u, hue, -, -, -⟩ := Finset.one_lt_card.mp (by omega : 1 < e.card)
  have hu : u ∈ K.vertices :=
    K.down_closed he (Finset.singleton_subset_iff.mpr hue) (Finset.singleton_nonempty u)
  exact hfrim ⟨u, hu⟩ (Finset.mem_univ _) e ⟨he, hc, hue⟩

end Leaves

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section33BoundaryMatch.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section33Approximation.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

section Vocabulary

end Vocabulary

section Leaves

variable {K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))}
  {N N' : Set (EuclideanSpace ℝ (Fin 3))}
  {C Cpp : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))}
  {D Dbd Ec Eint Ebd : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3))}
  {h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {XK : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))}
  {AK : EuclideanSpace ℝ (Fin 3) → Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))}

end Leaves

section Assembly

variable {K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))}
  {N N' : Set (EuclideanSpace ℝ (Fin 3))}
  {C : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))}
  {D Dbd : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3))}
  {h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

theorem exists_section33HandleFrame (h323 : Moise323) (ht : IsTube K N C D Dbd h N') {ε : ℝ}
    (hsmall : ∀ v ∈ K.vertices, ∀ x ∈ C v, ∀ y ∈ C v, dist (h x) (h y) < ε / 4) :
    ∃ (Ec Eint Ebd : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3)))
      (Cpp : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))),
      IsHandleDecompositionOfTube K N C D Dbd h N' Ec Eint Ebd Cpp ∧
      ∀ v ∈ K.vertices, ∀ x ∈ Cpp v, ∀ y ∈ Cpp v, dist x y < ε / 4 := by
  have hcont : ContinuousOn h N :=
    continuousOn_iff_continuous_domRestrict.mpr ht.isEmbedding.continuous
  have key : ∀ v : EuclideanSpace ℝ (Fin 3), ∃ V : Set (EuclideanSpace ℝ (Fin 3)),
      v ∈ K.vertices → V ∈ nhdsSet (h '' C v) ∧ ∀ x ∈ V, ∀ y ∈ V, dist x y < ε / 4 := by
    intro v
    by_cases hv : v ∈ K.vertices
    · have hCN : C v ⊆ N := by
        rw [ht.unionEq]
        exact subset_biUnion_of_mem (u := C) hv
      have hvC : v ∈ C v := by
        have hmem : v ∈ C v ∩ K.vertices := by
          rw [ht.dualVertex hv]
          exact mem_singleton v
        exact hmem.1
      have hSc : IsCompact (h '' C v) :=
        (ht.dualBall v hv).isPolyhedron.isCompact.image_of_continuousOn (hcont.mono hCN)
      have hne : (h '' C v).Nonempty := ⟨h v, mem_image_of_mem h hvC⟩
      obtain ⟨p, hp, hmax⟩ := (hSc.prod hSc).exists_isMaxOn (hne.prod hne)
        (continuous_dist.continuousOn (s := (h '' C v) ×ˢ (h '' C v)))
      obtain ⟨x₀, hx₀, hpx⟩ := (mem_prod.mp hp).1
      obtain ⟨y₀, hy₀, hpy⟩ := (mem_prod.mp hp).2
      have hm : dist p.1 p.2 < ε / 4 := by
        rw [← hpx, ← hpy]
        exact hsmall v hv x₀ hx₀ y₀ hy₀
      have hrpos : 0 < (ε / 4 - dist p.1 p.2) / 3 := by linarith
      refine ⟨Metric.thickening ((ε / 4 - dist p.1 p.2) / 3) (h '' C v), fun _ => ⟨?_, ?_⟩⟩
      · exact Metric.isOpen_thickening.mem_nhdsSet.mpr (Metric.self_subset_thickening hrpos _)
      · intro x hx y hy
        obtain ⟨s, hs, hxs⟩ := Metric.mem_thickening_iff.mp hx
        obtain ⟨s', hs', hys⟩ := Metric.mem_thickening_iff.mp hy
        have hss' : dist s s' ≤ dist p.1 p.2 :=
          isMaxOn_iff.mp hmax (s, s') (mk_mem_prod hs hs')
        have h4 := dist_triangle4 x s s' y
        rw [dist_comm s' y] at h4
        linarith
    · exact ⟨univ, fun hv' => absurd hv' hv⟩
  choose V hV using key
  obtain ⟨Ec, Eint, Ebd, Cpp, hd, hsub⟩ :=
    h323 K N C D Dbd h N' ht V fun v hv => (hV v hv).1
  exact ⟨Ec, Eint, Ebd, Cpp, hd,
    fun v hv x hx y hy => (hV v hv).2 x (hsub v hv hx) y (hsub v hv hy)⟩

open Classical in
theorem moise331_of_moise323_of_moise324_of_moise264Orientable (h323 : Moise323) (h324 : Moise324)
    (h264 : Moise264Orientable) : Moise331 := by
  intro L hfin hdim hedge hconn hend U hU hLU h hh ε hε
  obtain ⟨T, L', C, D, Dbd, hTfin, hsub, hLT, hT, hDN, hNU, hend', ht, -, hCsmall⟩ :=
    exists_section33TubeFrame L hdim hedge hend hU hLU hh hε
  obtain ⟨Ec, Eint, Ebd, Cpp, hd, hCppSmall⟩ := exists_section33HandleFrame h323 ht hCsmall
  have hconn' : IsConnected L'.space := by
    rw [hsub.space_eq]
    exact hconn
  obtain ⟨XK₀, h2₀⟩ := exists_isPolyhedralTubeNeighborhood hd
  obtain ⟨XK₁, h2₁, h34₁⟩ := exists_hasSinglePolygonTraces hd h2₀
  obtain ⟨XK₂, AK₂, h2₂, h34₂, h56₂⟩ := exists_hasConnectedHandlePieces hd hconn' h2₁ h34₁
  obtain ⟨XK, AK, h2, h34, h56, h7⟩ := exists_hasNoHandleLoopTheoremDisk hd h2₂ h34₂ h56₂
  have h8 : ∀ v₁ ∈ L'.vertices, ∀ e₁ ∈ L'.faces, e₁.card = 2 →
      ∀ (Δ : Set (EuclideanSpace ℝ (Fin 3))) (r : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)),
        IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ →
        Δ ⊆ Cpp v₁ ∩ interior (h '' (derivedNeighborhood T L').space) →
        Δ ∩ Ec e₁ = r '' stdSimplexBoundary 2 →
        (∃ DJ DJint : Set (EuclideanSpace ℝ (Fin 3)),
          IsTopologicalCellWithInterior 2 DJ DJint ∧ DJ ⊆ Ec e₁ ∧
            DJ \ DJint = r '' stdSimplexBoundary 2 ∧ h (e₁.centroid ℝ id) ∈ DJint) →
        (∀ e ∈ L'.faces, e.card = 2 → e ≠ e₁ → Disjoint Δ (Ec e)) →
        (Δ ∩ h '' L'.space).Nonempty :=
    fun _ hv₁ _ he₁ hcard _ _ hr hΔ hbd hcenter hmiss =>
      section33_disk_meets_graph h324 hd hend' hv₁ he₁ hcard hr hΔ hbd hcenter hmiss
  have h9 := section33_not_isLoopTheoremDisk hd h2 h34 h7 h8
  have h10 := section33_fundamentalGroup_map_bijective_of_isTube h264 ht h2 h56.2.1 h9
  have h12 := section33_faceEulerChar_handlePiece hd h2 h34 h56 h10
  obtain ⟨g, hg, hgA, hgD⟩ := exists_section33BoundaryMatch hd hconn' h2 h34 h56 h12
  obtain ⟨f, hf, hfN, -, hfv, hfsmall⟩ :=
    exists_section33Extension h324 hd h2 h34 h56 hg hgA hgD hCppSmall
  refine ⟨T, L', hTfin, hsub, hLT, hT, ?_, hDN, ?_, hNU, f, hf, ?_, ?_⟩
  · rw [← hsub.space_eq]
    exact Filter.mem_of_superset ht.isNeighborhood (derivedNeighborhood_space_subset T L')
  · rw [← hsub.space_eq]
    exact ht.isNeighborhood
  · rw [← hsub.space_eq]
    exact hfN
  · intro x hx
    have hx' : x ∈ ⋃ v ∈ L'.vertices, C v := by
      rw [← ht.unionEq]
      exact hx
    obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hx'
    have hvC : v ∈ C v := by
      have hmem : v ∈ C v ∩ L'.vertices := by
        rw [ht.dualVertex hv]
        exact mem_singleton v
      exact hmem.1
    obtain ⟨y, hy, hfy⟩ := hfv v hv
    calc dist (f x) (h x) ≤ dist (f x) (f y) + dist (f y) (h x) := dist_triangle _ _ _
      _ = dist (f x) (f y) + dist (h v) (h x) := by rw [hfy]
      _ < ε / 4 + ε / 4 := add_lt_add (hfsmall v hv x hxv y hy) (hCsmall v hv v hvC x hxv)
      _ < ε := by linarith

end Assembly

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section33Approximation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section33TubeApproximation.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
def Moise331OnTube : Prop :=
  ∀ (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (N N' : Set (EuclideanSpace ℝ (Fin 3)))
    (C : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3)))
    (D Dbd : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3)))
    (h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
    IsTube K N C D Dbd h N' → IsConnected K.space →
    (∀ v : K.vertices, ((SimplicialComplex.edgeGraph K).neighborSet v).ncard ≠ 1) →
    ∀ W : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3)),
      (∀ v ∈ K.vertices, W v ∈ nhdsSet (h '' C v)) →
      ∃ f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        IsPLHomeomorphOn f N (f '' N) ∧ f '' N ∈ nhdsSet (h '' K.space) ∧
          ∀ v ∈ K.vertices, f '' C v ⊆ W v

section Extension

variable {K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))}
  {N N' : Set (EuclideanSpace ℝ (Fin 3))}
  {C Cpp : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))}
  {D Dbd Ec Eint Ebd : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3))}
  {h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {XK : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))}
  {AK : EuclideanSpace ℝ (Fin 3) → Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))}

theorem exists_section33Extension_image_dualCell_subset (h324 : Moise324)
    (hd : IsHandleDecompositionOfTube K N C D Dbd h N' Ec Eint Ebd Cpp)
    (h2 : IsPolyhedralTubeNeighborhood K h N' Ec Eint Ebd XK)
    (h34 : HasSinglePolygonTraces K h Ec XK.space)
    (h56 : HasConnectedHandlePieces K Ec Cpp XK.space AK)
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hg : IsPLHomeomorphOn g (frontier N) (frontier XK.space))
    (hgA : ∀ v ∈ K.vertices, g '' (frontier (C v) ∩ frontier N) = Cpp v ∩ frontier XK.space)
    (hgD : ∀ e ∈ K.faces, e.card = 2 → g '' Dbd e = Ec e ∩ frontier XK.space) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsPLHomeomorphOn f N (f '' N) ∧ f '' N ∈ nhdsSet (h '' K.space) ∧
      ∀ v ∈ K.vertices, f '' C v ⊆
        Cpp v ∪ ⋃ e ∈ edgesAt K v, Metric.ball (h (e.centroid ℝ id)) δ := by
  classical
  have ht := hd.tube
  have hXfin := h2.facesFinite
  let _ : Finite XK.faces := hXfin.to_subtype
  have hXclosed : IsClosed XK.space := (isPolyhedron_space XK).isClosed
  have hKX : h '' K.space ⊆ interior XK.space :=
    subset_interior_iff_mem_nhdsSet.mpr h2.isNeighborhood
  obtain ⟨e₁, he₁, he₁c⟩ := ht.hasEdge
  obtain ⟨v₀, hv₀e⟩ := Finset.card_pos.mp (by omega : 0 < e₁.card)
  have hv₀ : v₀ ∈ K.vertices :=
    K.down_closed he₁ (Finset.singleton_subset_iff.mpr hv₀e) (Finset.singleton_nonempty v₀)
  have hint : (interior XK.space).Nonempty := ⟨h v₀, hKX (mem_image_of_mem h
    (K.convexHull_subset_space hv₀ (subset_convexHull ℝ _ (Finset.mem_singleton_self v₀))))⟩
  obtain ⟨hXint, hXc, hXfr⟩ := isConnected_interior_space_and_compl hXfin h2.isManifold h56.2.1 hint
  have hN'c : IsCompact N' := by
    rw [ht.imageEq]
    exact ht.isCompact.image_of_continuousOn ht.continuousOn
  have hsmall : ∀ v ∈ K.vertices, ∀ x ∈ Cpp v, ∀ y ∈ Cpp v,
      dist x y < 4 * (Metric.diam N' + 1) / 4 := by
    intro v hv x hx y hy
    have hsub : Cpp v ⊆ N' := by
      rw [hd.coversTube]
      exact subset_biUnion_of_mem (u := Cpp) hv
    have hle := Metric.dist_le_diam_of_mem hN'c.isBounded (hsub hx) (hsub hy)
    linarith
  obtain ⟨δ₀, hδ₀, hball, hsep, hbEc, -, -⟩ := hd.exists_small_radius hKX hsmall
  set ρ := min δ₀ δ / 2 with hρdef
  have hρ : 0 < ρ := by
    rw [hρdef]
    exact half_pos (lt_min hδ₀ hδ)
  have hρδ₀ : 2 * ρ ≤ δ₀ := by
    rw [hρdef]
    linarith [min_le_left δ₀ δ]
  have hρδ : ρ < δ := by
    rw [hρdef]
    linarith [min_le_right δ₀ δ]
  obtain ⟨F, hF⟩ := hd.exists_plDisks h324 h2 h34 hρ
  have hPEc : ∀ e ∈ K.faces, e.card = 2 → h (e.centroid ℝ id) ∈ Ec e := fun e he hc => by
    have hpc := hd.pseudoCell e he hc
    rw [hpc.carrierEq]
    exact Or.inl hpc.centerMem
  have hball' : ∀ e ∈ K.faces, e.card = 2 →
      Metric.ball (h (e.centroid ℝ id)) (2 * ρ) ⊆ interior XK.space := fun e he hc =>
    (Metric.ball_subset_ball (by linarith)).trans (hball e he hc)
  have hsep' : ∀ e ∈ K.faces, e.card = 2 → ∀ e' ∈ K.faces, e'.card = 2 → e ≠ e' →
      3 * ρ ≤ dist (h (e.centroid ℝ id)) (h (e'.centroid ℝ id)) :=
    fun e he hc e' he' hc' hne => by linarith [hsep e he hc e' he' hc' hne]
  have hballX : ∀ e ∈ K.faces, e.card = 2 →
      Metric.ball (h (e.centroid ℝ id)) ρ ⊆ interior XK.space := fun e he hc =>
    (Metric.ball_subset_ball (by linarith)).trans (hball' e he hc)
  have hFX : ∀ e ∈ K.faces, e.card = 2 → F e ⊆ XK.space := fun e he hc x hx => by
    rcases (hF e he hc).2.1 hx with h' | h'
    · exact h'.2
    · exact interior_subset (hballX e he hc h')
  have hFbd : ∀ e ∈ K.faces, e.card = 2 →
      F e ∩ frontier XK.space = Ec e ∩ frontier XK.space := by
    intro e he hc
    apply Subset.antisymm
    · rintro x ⟨hxF, hxb⟩
      rcases (hF e he hc).2.1 hxF with h' | h'
      · exact ⟨h'.1, hxb⟩
      · exact absurd (hballX e he hc h') hxb.2
    · rintro x ⟨hxE, hxb⟩
      exact ⟨(hF e he hc).2.2 ⟨⟨hxE, hXclosed.frontier_subset hxb⟩,
        fun hxball => hxb.2 (hballX e he hc hxball)⟩, hxb⟩
  have hFpl : ∀ e ∈ K.faces, e.card = 2 → IsPLBall 2 (F e) := fun e he hc => by
    obtain ⟨r, hr, -⟩ := (hF e he hc).1
    exact ⟨r, hr⟩
  have hFc : ∀ e ∈ K.faces, e.card = 2 → IsPreconnected (F e) := fun e he hc =>
    (hFpl e he hc).isConnected.isPreconnected
  have hFcl : ∀ e ∈ K.faces, e.card = 2 → IsClosed (F e) := fun e he hc =>
    (hFpl e he hc).isPolyhedron.isClosed
  have hbEc' : ∀ e ∈ K.faces, e.card = 2 → ∀ e' ∈ K.faces, e'.card = 2 → e ≠ e' →
      Disjoint (Metric.ball (h (e.centroid ℝ id)) (2 * ρ)) (Ec e') :=
    fun e he hc e' he' hc' hne =>
      (hbEc e he hc e' he' hc' hne).mono_left (Metric.ball_subset_ball hρδ₀)
  have hFdisj : ∀ e ∈ K.faces, e.card = 2 → ∀ e' ∈ K.faces, e'.card = 2 → e ≠ e' →
      Disjoint (F e) (F e') := by
    intro e he hc e' he' hc' hne
    rw [disjoint_left]
    intro x hx hx'
    rcases (hF e he hc).2.1 hx with h1 | h1 <;> rcases (hF e' he' hc').2.1 hx' with h2' | h2'
    · exact disjoint_left.mp (hd.pseudoCellDisjoint e he hc e' he' hc' hne) h1.1 h2'.1
    · exact disjoint_left.mp (hbEc' e' he' hc' e he hc (Ne.symm hne))
        (Metric.ball_subset_ball (by linarith) h2') h1.1
    · exact disjoint_left.mp (hbEc' e he hc e' he' hc' hne)
        (Metric.ball_subset_ball (by linarith) h1) h2'.1
    · have h3 := hsep' e he hc e' he' hc' hne
      have h4 := Metric.mem_ball.mp h1
      have h5 := Metric.mem_ball.mp h2'
      have h6 := dist_triangle (h (e.centroid ℝ id)) x (h (e'.centroid ℝ id))
      rw [dist_comm (h (e.centroid ℝ id)) x] at h6
      linarith
  have hFsub : ∀ e ∈ K.faces, e.card = 2 →
      F e ⊆ Ec e ∪ Metric.ball (h (e.centroid ℝ id)) ρ := fun e he hc x hx => by
    rcases (hF e he hc).2.1 hx with h' | h'
    · exact Or.inl h'.1
    · exact Or.inr h'
  have hApoly : ∀ v ∈ K.vertices, IsPolyhedron (Cpp v ∩ frontier XK.space) := fun v hv => by
    obtain ⟨hfin, hsp, -⟩ := h56.2.2 v hv
    let _ : Finite (AK v).faces := hfin.to_subtype
    rw [← hsp]
    exact isPolyhedron_space (AK v)
  obtain ⟨ψ, hψg, hψD, hψS⟩ := hd.exists_sphere_maps hg hgA hgD hApoly
    (fun e he hc => (hF e he hc).1) hFbd hFdisj
  have hBex : ∀ v : EuclideanSpace ℝ (Fin 3), ∃ Bv : Set (EuclideanSpace ℝ (Fin 3)),
      v ∈ K.vertices → IsPLBall 3 Bv ∧
        frontier Bv = (Cpp v ∩ frontier XK.space) ∪ ⋃ e ∈ edgesAt K v, F e := by
    intro v
    by_cases hv : v ∈ K.vertices
    · have hS : IsPLSphere 2 ((Cpp v ∩ frontier XK.space) ∪ ⋃ e ∈ edgesAt K v, F e) :=
        (ht.dualBall v hv).isPLSphere_frontier.of_isPLHomeomorphOn (hψS v hv)
      obtain ⟨Bv, hBv, hfr, -⟩ := hS.exists_isPLBall_complement_components
      exact ⟨Bv, fun _ => ⟨hBv, hfr⟩⟩
    · exact ⟨∅, fun h' => absurd h' hv⟩
  choose B hB using hBex
  have hBpl : ∀ v ∈ K.vertices, IsPLBall 3 (B v) := fun v hv => (hB v hv).1
  have hBfr : ∀ v ∈ K.vertices,
      frontier (B v) = (Cpp v ∩ frontier XK.space) ∪ ⋃ e ∈ edgesAt K v, F e :=
    fun v hv => (hB v hv).2
  have hpt : ∀ v ∈ K.vertices,
      ∃ y ∈ Cpp v ∩ frontier XK.space, ∀ e ∈ K.faces, e.card = 2 → y ∉ Ec e :=
    fun v hv => hd.exists_freeFace_image_notMem_pseudoCell hg hgA hgD hv
  have hfvex : ∀ v : EuclideanSpace ℝ (Fin 3),
      ∃ G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), v ∈ K.vertices →
        IsPLHomeomorphOn G (C v) (B v) ∧ EqOn G ψ (frontier (C v)) := by
    intro v
    by_cases hv : v ∈ K.vertices
    · have hψ' : IsPLHomeomorphOn ψ (frontier (C v)) (frontier (B v)) := by
        rw [hBfr v hv]
        exact hψS v hv
      obtain ⟨G, hG, hGe⟩ :=
        exists_isPLHomeomorphOn_of_frontier (ht.dualBall v hv) (hBpl v hv) hψ'
      exact ⟨G, fun _ => ⟨hG, hGe⟩⟩
    · exact ⟨id, fun h' => absurd h' hv⟩
  choose fv hfv using hfvex
  have hmeet : ∀ u ∈ K.vertices, ∀ v ∈ K.vertices, u ≠ v → B u ∩ B v ⊆ ψ '' (C u ∩ C v) := by
    intro u hu v hv huv y hy
    obtain ⟨e, he, hc, hue, hve, hyF⟩ := hd.exists_edge_of_mem_ball_inter_ball h34 hXfin hXc hFX
      hFbd hFc hFdisj hBpl hBfr hpt hu hv huv hy
    rw [← (hψD e he hc).image_eq] at hyF
    obtain ⟨x, hx, rfl⟩ := hyF
    exact ⟨x, ⟨(ht.dualBall u hu).isPolyhedron.isClosed.frontier_subset
      (ht.splitDisk_subset_frontier hu he hc hue hx),
      (ht.dualBall v hv).isPolyhedron.isClosed.frontier_subset
      (ht.splitDisk_subset_frontier hv he hc hve hx)⟩, rfl⟩
  obtain ⟨f, hf, hfC⟩ := ht.exists_isPLHomeomorphOn_glue (fun v hv => (hfv v hv).1)
    (fun v hv => (hfv v hv).2) hmeet
  have hcover := hd.iUnion_balls_eq h2 h34 hXc hXint hFX hFbd hFc hFcl hFdisj hBpl hBfr hpt
  rw [hcover] at hf
  have hfN : f '' N = XK.space := hf.image_eq
  refine ⟨f, by rw [hfN]; exact hf, by rw [hfN]; exact h2.isNeighborhood, fun v hv => ?_⟩
  have himg : f '' C v = B v := by
    rw [image_congr (hfC v hv)]
    exact (hfv v hv).1.image_eq
  rw [himg]
  have hA := hd.ball_subset_and_disjoint_interior h34 hXfin hXc hFX hFbd hFc hFdisj hv
    (hBpl v hv) (hBfr v hv)
  intro y hy
  by_cases hyi : y ∈ interior (B v)
  · by_cases hnear : ∃ e ∈ K.faces, e.card = 2 ∧ dist y (h (e.centroid ℝ id)) ≤ ρ
    · obtain ⟨e, he, hc, hye⟩ := hnear
      by_cases hve : v ∈ e
      · exact Or.inr (mem_iUnion₂.mpr ⟨e, ⟨he, hc, hve⟩,
          Metric.mem_ball.mpr (hye.trans_lt hρδ)⟩)
      · exfalso
        set P := h (e.centroid ℝ id)
        have hQfr : Disjoint (Metric.ball P (2 * ρ)) (frontier (B v)) := by
          rw [hBfr v hv, disjoint_union_right]
          refine ⟨disjoint_left.mpr fun z hzQ hzA => hzA.2.2 (hball' e he hc hzQ), ?_⟩
          rw [disjoint_iUnion₂_right]
          intro e' he'
          have hne : e ≠ e' := fun heq => hve (heq ▸ he'.2.2)
          rw [disjoint_left]
          intro z hzQ hzF
          rcases hFsub e' he'.1 he'.2.1 hzF with h' | h'
          · exact disjoint_left.mp (hbEc' e he hc e' he'.1 he'.2.1 hne) hzQ h'
          · have h3 := hsep' e he hc e' he'.1 he'.2.1 hne
            have h4 := Metric.mem_ball.mp hzQ
            have h5 := Metric.mem_ball.mp h'
            have h6 := dist_triangle P z (h (e'.centroid ℝ id))
            rw [dist_comm P z] at h6
            linarith
        have hQsub : Metric.ball P (2 * ρ) ⊆ interior (B v) := by
          refine (convex_ball P (2 * ρ)).isPreconnected.subset_left_of_subset_union
            isOpen_interior isClosed_closure.isOpen_compl
            (disjoint_compl_right.mono_left interior_subset_closure) ?_
            ⟨y, Metric.mem_ball.mpr (by linarith), hyi⟩
          intro z hzQ
          by_cases hzi : z ∈ interior (B v)
          · exact Or.inl hzi
          · refine Or.inr fun hzc => disjoint_left.mp hQfr hzQ ⟨hzc, hzi⟩
        have hpc := hd.pseudoCell e he hc
        obtain ⟨φ⟩ := hpc.isSphere
        obtain ⟨r, hr⟩ : (Ebd e).Nonempty := by
          have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty :=
            NormedSpace.sphere_nonempty.mpr zero_le_one
          obtain ⟨p, hp⟩ := hne
          exact ⟨(φ.symm ⟨p, hp⟩ : EuclideanSpace ℝ (Fin 3)), (φ.symm ⟨p, hp⟩).2⟩
        have hrE : r ∈ Ec e := by
          rw [hpc.carrierEq]
          exact Or.inr hr
        have hrfar : 2 * ρ ≤ dist r P := by
          by_contra hlt
          push Not at hlt
          have hrfr : r ∈ Ec e ∩ frontier N' := by
            rw [hd.rimFrontier e he hc]
            exact hr
          exact hrfr.2.2 (h2.subsetInterior
            (interior_subset (hball' e he hc (Metric.mem_ball.mpr hlt))))
        have hcont : ContinuousOn (fun z => dist z P) (Ec e) :=
          (continuous_id.dist continuous_const).continuousOn
        obtain ⟨z, hzE, hz'⟩ := hpc.isPreconnected.intermediate_value (hPEc e he hc) hrE hcont
          (show 3 * ρ / 2 ∈ Icc (dist P P) (dist r P) by
            rw [dist_self]
            constructor <;> linarith)
        have hz : dist z P = 3 * ρ / 2 := hz'
        have hzQ : z ∈ Metric.ball P (2 * ρ) := by
          rw [Metric.mem_ball, hz]
          linarith
        have hzF : z ∈ F e := (hF e he hc).2.2 ⟨⟨hzE, interior_subset (hball' e he hc hzQ)⟩,
          fun hzb => by
            rw [Metric.mem_ball, hz] at hzb
            linarith⟩
        exact disjoint_left.mp (hA.2.2 e he hc) (hQsub hzQ) hzF
    · push Not at hnear
      by_cases hyE : ∃ e ∈ K.faces, e.card = 2 ∧ y ∈ Ec e
      · obtain ⟨e, he, hc, hyEe⟩ := hyE
        by_cases hve : v ∈ e
        · exact Or.inl (hd.pseudoCell_subset_handlePiece he hc hve hyEe)
        · exfalso
          have hyF : y ∈ F e := (hF e he hc).2.2 ⟨⟨hyEe, hA.1 (interior_subset hyi)⟩,
            fun hyb => by
              rw [Metric.mem_ball] at hyb
              linarith [hnear e he hc]⟩
          exact disjoint_left.mp (hA.2.2 e he hc) hyi hyF
      · push Not at hyE
        exact Or.inl (hd.mem_handlePiece_of_mem_interior_ball h2 h34 hXc hXint hXfr hFX hFbd hFc
          hFcl hFdisj hBpl hBfr hpt hρ hFsub (fun e he hc => (hF e he hc).2.2) hball' hsep'
          (interior_mono hA.1 hyi) hnear hyE hv hyi)
  · have hyfr : y ∈ frontier (B v) := ⟨subset_closure hy, hyi⟩
    rw [hBfr v hv] at hyfr
    rcases hyfr with hyA | hyF
    · exact Or.inl hyA.1
    · obtain ⟨e, he, hyFe⟩ := mem_iUnion₂.mp hyF
      rcases hFsub e he.1 he.2.1 hyFe with h' | h'
      · exact Or.inl (hd.pseudoCell_subset_handlePiece he.1 he.2.1 he.2.2 h')
      · exact Or.inr (mem_iUnion₂.mpr ⟨e, he, Metric.ball_subset_ball hρδ.le h'⟩)

end Extension

theorem moise331OnTube_of_moise323_of_moise324_of_moise264Orientable (h323 : Moise323)
    (h324 : Moise324) (h264 : Moise264Orientable) : Moise331OnTube := by
  intro K N N' C D Dbd h ht hconn hend W hW
  have hr : ∀ v : EuclideanSpace ℝ (Fin 3), ∃ r : ℝ, v ∈ K.vertices →
      0 < r ∧ Metric.thickening (2 * r) (h '' C v) ⊆ W v := by
    intro v
    by_cases hv : v ∈ K.vertices
    · have hCN : C v ⊆ N := by
        rw [ht.unionEq]
        exact subset_biUnion_of_mem (u := C) hv
      have hc : IsCompact (h '' C v) :=
        (ht.dualBall v hv).isPolyhedron.isCompact.image_of_continuousOn (ht.continuousOn.mono hCN)
      obtain ⟨r, hr, hrW⟩ := hc.exists_thickening_subset_open isOpen_interior
        (subset_interior_iff_mem_nhdsSet.mpr (hW v hv))
      exact ⟨r / 2, fun _ => ⟨half_pos hr, by
        rw [mul_div_cancel₀ r two_ne_zero]
        exact hrW.trans interior_subset⟩⟩
    · exact ⟨1, fun h' => absurd h' hv⟩
  choose r hr using hr
  obtain ⟨Ec, Eint, Ebd, Cpp, hd, hsub⟩ := h323 K N C D Dbd h N' ht
    (fun v => Metric.thickening (r v) (h '' C v)) fun v hv =>
      Metric.isOpen_thickening.mem_nhdsSet.mpr (Metric.self_subset_thickening (hr v hv).1 _)
  obtain ⟨XK₀, h2₀⟩ := exists_isPolyhedralTubeNeighborhood hd
  obtain ⟨XK₁, h2₁, h34₁⟩ := exists_hasSinglePolygonTraces hd h2₀
  obtain ⟨XK₂, AK₂, h2₂, h34₂, h56₂⟩ := exists_hasConnectedHandlePieces hd hconn h2₁ h34₁
  obtain ⟨XK, AK, h2, h34, h56, h7⟩ := exists_hasNoHandleLoopTheoremDisk hd h2₂ h34₂ h56₂
  have h9 := section33_not_isLoopTheoremDisk hd h2 h34 h7
    fun _ hv₁ _ he₁ hcard _ _ hr' hΔ hbd hcenter hmiss =>
      section33_disk_meets_graph h324 hd hend hv₁ he₁ hcard hr' hΔ hbd hcenter hmiss
  have h10 := section33_fundamentalGroup_map_bijective_of_isTube h264 ht h2 h56.2.1 h9
  have h12 := section33_faceEulerChar_handlePiece hd h2 h34 h56 h10
  obtain ⟨g, hg, hgA, hgD⟩ := exists_section33BoundaryMatch hd hconn h2 h34 h56 h12
  obtain ⟨e₁, he₁, he₁c⟩ := ht.hasEdge
  obtain ⟨v₀, hv₀e⟩ := Finset.card_pos.mp (by omega : 0 < e₁.card)
  have hv₀ : v₀ ∈ K.vertices :=
    K.down_closed he₁ (Finset.singleton_subset_iff.mpr hv₀e) (Finset.singleton_nonempty v₀)
  obtain ⟨w₀, hw₀, hmin⟩ := ht.finite_vertices.toFinset.exists_min_image r
    ⟨v₀, ht.finite_vertices.mem_toFinset.mpr hv₀⟩
  have hδ : 0 < r w₀ := (hr w₀ (ht.finite_vertices.mem_toFinset.mp hw₀)).1
  have hle : ∀ v ∈ K.vertices, r w₀ ≤ r v :=
    fun v hv => hmin v (ht.finite_vertices.mem_toFinset.mpr hv)
  obtain ⟨f, hf, hfN, hfC⟩ :=
    exists_section33Extension_image_dualCell_subset h324 hd h2 h34 h56 hg hgA hgD hδ
  refine ⟨f, hf, hfN, fun v hv => (hfC v hv).trans (union_subset ?_ ?_)⟩
  · exact (hsub v hv).trans ((Metric.thickening_mono (by linarith [(hr v hv).1]) _).trans
      (hr v hv).2)
  · refine iUnion₂_subset fun e he => ?_
    intro y hy
    have hPC : h (e.centroid ℝ id) ∈ Metric.thickening (r v) (h '' C v) := by
      refine hsub v hv (hd.pseudoCell_subset_handlePiece he.1 he.2.1 he.2.2 ?_)
      have hpc := hd.pseudoCell e he.1 he.2.1
      rw [hpc.carrierEq]
      exact Or.inl hpc.centerMem
    obtain ⟨z, hz, hdz⟩ := Metric.mem_thickening_iff.mp hPC
    refine (hr v hv).2 (Metric.mem_thickening_iff.mpr ⟨z, hz, ?_⟩)
    have h1 := Metric.mem_ball.mp hy
    have h2' := dist_triangle y (h (e.centroid ℝ id)) z
    linarith [hle v hv]

open Classical in
theorem Moise331OnTube.moise331 (h331 : Moise331OnTube) : Moise331 := by
  intro L hfin hdim hedge hconn hend U hU hLU h hh ε hε
  obtain ⟨T, L', C, D, Dbd, hTfin, hsub, hLT, hT, hDN, hNU, hend', ht, -, hCsmall⟩ :=
    exists_section33TubeFrame L hdim hedge hend hU hLU hh hε
  have hconn' : IsConnected L'.space := by
    rw [hsub.space_eq]
    exact hconn
  obtain ⟨f, hf, hfN, hfC⟩ := h331 L' _ _ C D Dbd h ht hconn' hend'
    (fun v => Metric.thickening (ε / 4) (h '' C v)) fun v _ =>
      Metric.isOpen_thickening.mem_nhdsSet.mpr (Metric.self_subset_thickening (by linarith) _)
  refine ⟨T, L', hTfin, hsub, hLT, hT, ?_, hDN, ?_, hNU, f, hf, ?_, fun x hx => ?_⟩
  · rw [← hsub.space_eq]
    exact Filter.mem_of_superset ht.isNeighborhood (derivedNeighborhood_space_subset T L')
  · rw [← hsub.space_eq]
    exact ht.isNeighborhood
  · rw [← hsub.space_eq]
    exact hfN
  · have hx' : x ∈ ⋃ v ∈ L'.vertices, C v := by
      rw [← ht.unionEq]
      exact hx
    obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hx'
    obtain ⟨z, ⟨y, hy, rfl⟩, hdz⟩ := Metric.mem_thickening_iff.mp (hfC v hv ⟨x, hxv, rfl⟩)
    have h1 := hCsmall v hv y hy x hxv
    have h2 := dist_triangle (f x) (h y) (h x)
    linarith

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section33TubeApproximation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactGraphApproximation.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsPLBall.exists_collarTriangulation {C V : Set E3} (hC : IsPLBall 3 C) (hV : IsOpen V)
    (hCV : C ⊆ V) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : Geometry.SimplicialComplex ℝ E3, M.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 3 M ∧ M.space ⊆ V ∧ C ⊆ interior M.space ∧
      (restrict M C).space = C ∧ ∀ s ∈ M.faces, Metric.diam (convexHull ℝ (s : Set E3)) < δ := by
  obtain ⟨B, hB, hCB, hBV⟩ := hC.exists_isPLBall_subset_interior_of_isOpen hV hCV
  obtain ⟨M₀, hM₀fin, hM₀⟩ := hB.isPolyhedron.exists_simplicialComplex
  have : Finite M₀.faces := hM₀fin.to_subtype
  have hCM₀ : C ⊆ M₀.space := by
    rw [hM₀]
    exact hCB.trans interior_subset
  obtain ⟨M, hM, hMfin, hMC, -, hdiam⟩ :=
    exists_isSubdivision_restrict_space_diam_lt M₀ hC.isPolyhedron hCM₀ hC.isPolyhedron hCM₀ hδ
  have : Finite M.faces := hMfin.to_subtype
  have hMsp : M.space = B := hM.space_eq.trans hM₀
  have hB' : IsPLBall (2 + 1) M.space := by
    rw [hMsp]
    exact hB
  refine ⟨M, hMfin, hB'.isCombinatorialManifoldWithBoundary, ?_, ?_, hMC, hdiam⟩
  · rw [hMsp]
    exact hBV
  · rw [hMsp]
    exact hCB

theorem exists_subset_of_convexHull_subset_section34CompactGraphSkeleton
    {K : Geometry.SimplicialComplex ℝ E3} {s : Finset E3} (hs : s ∈ K.faces)
    (hsΓ : convexHull ℝ (s : Set E3) ⊆ section34CompactGraphSkeleton K) :
    ∃ e ∈ K.faces, e.card ≤ 2 ∧ s ⊆ e := by
  have hne := K.nonempty_of_mem_faces hs
  have hx := hsΓ (openSimplex_subset_convexHull s (centroid_mem_openSimplex hne))
  obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hx
  exact ⟨e, he.1, he.2,
    face_subset_of_mem_openSimplex_of_mem_convexHull K hs he.1 (centroid_mem_openSimplex hne) hxe⟩

theorem card_le_two_of_mem_restrict_section34CompactGraphSkeleton
    {K : Geometry.SimplicialComplex ℝ E3} {s : Finset E3}
    (hs : s ∈ (restrict K (section34CompactGraphSkeleton K)).faces) : s.card ≤ 2 := by
  obtain ⟨e, -, he, hse⟩ :=
    exists_subset_of_convexHull_subset_section34CompactGraphSkeleton hs.1 hs.2
  exact (Finset.card_le_card hse).trans he

theorem convexHull_subset_section34CompactGraphSkeleton {K : Geometry.SimplicialComplex ℝ E3}
    {e : Finset E3} (he : e ∈ K.faces) (hcard : e.card ≤ 2) :
    convexHull ℝ (e : Set E3) ⊆ section34CompactGraphSkeleton K :=
  subset_biUnion_of_mem (u := fun t : Finset E3 => convexHull ℝ (t : Set E3))
    (show e ∈ {t : Finset E3 | t ∈ K.faces ∧ t.card ≤ 2} from ⟨he, hcard⟩)

theorem restrict_section34CompactGraphSkeleton_space (K : Geometry.SimplicialComplex ℝ E3) :
    (restrict K (section34CompactGraphSkeleton K)).space = section34CompactGraphSkeleton K := by
  refine Subset.antisymm (restrict_space_subset _ _) fun x hx => ?_
  obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hx
  exact (restrict K _).convexHull_subset_space
    ⟨he.1, convexHull_subset_section34CompactGraphSkeleton he.1 he.2⟩ hxe

theorem isConnected_section34CompactGraphSkeleton {K : Geometry.SimplicialComplex ℝ E3}
    [Finite K.faces] (hK : IsConnected K.space) :
    IsConnected (section34CompactGraphSkeleton K) := by
  classical
  set L := restrict K (section34CompactGraphSkeleton K)
  have hvert : ∀ v : K.vertices, (v : E3) ∈ L.vertices := fun v =>
    ⟨v.2, convexHull_subset_section34CompactGraphSkeleton v.2 (by simp)⟩
  let φ : SimplicialComplex.edgeGraph K →g SimplicialComplex.edgeGraph L :=
    { toFun := fun v => ⟨v, hvert v⟩
      map_rel' := fun {u v} huv => by
        refine ⟨fun h => huv.1 (Subtype.ext (congrArg (fun w : L.vertices => (w : E3)) h)),
          huv.2, convexHull_subset_section34CompactGraphSkeleton huv.2 ?_⟩
        convert Finset.card_le_two }
  have hsurj : Function.Surjective φ := fun w => ⟨⟨w, (w.2 : {(w : E3)} ∈ L.faces).1⟩, rfl⟩
  have hG := (edgeGraph_connected_of_isConnected_space K hK).map φ hsurj
  have h := isConnected_space_of_edgeGraph_connected L hG
  rwa [restrict_section34CompactGraphSkeleton_space] at h

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_two_neighbors
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces] {n : ℕ}
    (hK : IsCombinatorialManifoldWithBoundary (n + 2) K) {v : E} (hv : {v} ∈ K.faces) :
    ∃ a b : E, a ≠ b ∧ a ≠ v ∧ b ≠ v ∧ ∃ t ∈ K.faces, v ∈ t ∧ a ∈ t ∧ b ∈ t := by
  have hvertex : ∀ (A : Geometry.SimplicialComplex ℝ E), A.space.Nonempty →
      ∃ a, {a} ∈ A.faces := by
    intro A ⟨x, hx⟩
    obtain ⟨t, ht, -⟩ := A.mem_space_iff.mp hx
    obtain ⟨a, ha⟩ := A.nonempty_of_mem_faces ht
    exact ⟨a, A.down_closed ht (Finset.singleton_subset_iff.mpr ha) (Finset.singleton_nonempty a)⟩
  have hLk : IsCombinatorialManifoldWithBoundary (n + 1)
      (SimplicialComplex.geometricLink K {v}) ∧
      (SimplicialComplex.geometricLink K {v}).space.Nonempty := by
    rcases hK v hv with hS | hB
    · exact ⟨hS.isCombinatorialManifold.isCombinatorialManifoldWithBoundary, hS.nonempty⟩
    · exact ⟨hB.isCombinatorialManifoldWithBoundary, hB.nonempty⟩
  obtain ⟨a, ha⟩ := hvertex _ hLk.2
  have hne : (SimplicialComplex.geometricLink (SimplicialComplex.geometricLink K {v})
      {a}).space.Nonempty := by
    rcases hLk.1 a ha with hS | hB
    · exact hS.nonempty
    · exact hB.nonempty
  obtain ⟨b, hb⟩ := hvertex _ hne
  obtain ⟨-, hab, habLk⟩ := (SimplicialComplex.mem_geometricLink_singleton _ a {b}).mp hb
  obtain ⟨-, hvab, hvabK⟩ := (SimplicialComplex.mem_geometricLink_singleton K v _).mp habLk
  obtain ⟨-, hva, -⟩ := (SimplicialComplex.mem_geometricLink_singleton K v {a}).mp ha
  exact ⟨a, b, fun h => hab (by simp [h]), fun h => hva (by simp [h]),
    fun h => hvab (by simp [h]), _, hvabK, by simp, by simp, by simp⟩

theorem ncard_neighborSet_restrict_section34CompactGraphSkeleton_ne_one
    {K : Geometry.SimplicialComplex ℝ E3} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (v : (restrict K (section34CompactGraphSkeleton K)).vertices) :
    ((SimplicialComplex.edgeGraph (restrict K (section34CompactGraphSkeleton K))).neighborSet
      v).ncard ≠ 1 := by
  classical
  revert v
  set L := restrict K (section34CompactGraphSkeleton K)
  intro v
  have hvK : {(v : E3)} ∈ K.faces := (v.2 : {(v : E3)} ∈ L.faces).1
  obtain ⟨a, b, hab, hav, hbv, t, ht, hvt, hat, hbt⟩ := hK.exists_two_neighbors (n := 1) hvK
  have hedge : ∀ c : E3, c ∈ t → c ≠ (v : E3) → {(v : E3), c} ∈ L.faces := by
    intro c hc hcv
    have hK2 : {(v : E3), c} ∈ K.faces := K.down_closed ht
      (Finset.insert_subset hvt (Finset.singleton_subset_iff.mpr hc)) (Finset.insert_nonempty _ _)
    exact ⟨hK2, convexHull_subset_section34CompactGraphSkeleton hK2 Finset.card_le_two⟩
  have hvertL : ∀ c : E3, c ∈ t → c ≠ (v : E3) → c ∈ L.vertices := fun c hc hcv =>
    L.down_closed (hedge c hc hcv) (Finset.singleton_subset_iff.mpr (by simp))
      (Finset.singleton_nonempty c)
  let a' : L.vertices := ⟨a, hvertL a hat hav⟩
  let b' : L.vertices := ⟨b, hvertL b hbt hbv⟩
  have hadj : ∀ (c : L.vertices), (c : E3) ∈ t → (c : E3) ≠ (v : E3) →
      c ∈ (SimplicialComplex.edgeGraph L).neighborSet v := fun c hc hcv =>
    ⟨fun h => hcv (congrArg Subtype.val h).symm, by convert hedge c hc hcv⟩
  have : Finite L.faces := (restrict_faces_finite K _).to_subtype
  have : Finite L.vertices := (SimplicialComplex.finite_vertices L).to_subtype
  have hfin : ((SimplicialComplex.edgeGraph L).neighborSet v).Finite := Set.toFinite _
  have h2 : ({a', b'} : Set L.vertices).ncard = 2 :=
    Set.ncard_pair fun h => hab (congrArg Subtype.val h)
  have hle := Set.ncard_le_ncard (insert_subset (hadj a' hat hav)
    (singleton_subset_iff.mpr (hadj b' hbt hbv))) hfin
  omega

open Classical in
theorem exists_compactGraphApproximation (h331 : Moise331OnTube) {C V : Set E3}
    {h : E3 → E3} (hC : IsPLBall 3 C) (hV : IsOpen V) (hCV : C ⊆ V)
    (hh : Topology.IsEmbedding (V.domRestrict h)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : Geometry.SimplicialComplex ℝ E3, M.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 3 M ∧ M.space ⊆ V ∧ C ⊆ interior M.space ∧
      (restrict M C).space = C ∧
      (∀ s ∈ M.faces, Metric.diam (convexHull ℝ (s : Set E3)) < δ) ∧
      ∀ W : E3 → Set E3, (∀ v ∈ (restrict M C).vertices,
        W v ∈ nhdsSet (h '' (graphDualCell M (restrict (restrict M C)
          (section34CompactGraphSkeleton (restrict M C))) v).space)) →
      ∃ f₁ : E3 → E3,
        IsPLHomeomorphOn f₁ (⋃ v ∈ (restrict M C).vertices, (graphDualCell M (restrict
          (restrict M C) (section34CompactGraphSkeleton (restrict M C))) v).space)
          (f₁ '' ⋃ v ∈ (restrict M C).vertices, (graphDualCell M (restrict (restrict M C)
            (section34CompactGraphSkeleton (restrict M C))) v).space) ∧
        f₁ '' (⋃ v ∈ (restrict M C).vertices, (graphDualCell M (restrict (restrict M C)
          (section34CompactGraphSkeleton (restrict M C))) v).space) ∈
            nhdsSet (h '' section34CompactGraphSkeleton (restrict M C)) ∧
        ∀ v ∈ (restrict M C).vertices, f₁ '' (graphDualCell M (restrict (restrict M C)
          (section34CompactGraphSkeleton (restrict M C))) v).space ⊆ W v := by
  obtain ⟨M, hMfin, hM, hMV, hCM, hMC, hdiam⟩ := hC.exists_collarTriangulation hV hCV hδ
  refine ⟨M, hMfin, hM, hMV, hCM, hMC, hdiam, fun W hW => ?_⟩
  have : Finite M.faces := hMfin.to_subtype
  set K := restrict M C with hKdef
  set L := restrict K (section34CompactGraphSkeleton K) with hLdef
  have : Finite K.faces := (restrict_faces_finite M C).to_subtype
  have hKM : K.faces ⊆ M.faces := restrict_faces_subset M C
  have hLK : L.faces ⊆ K.faces := restrict_faces_subset K _
  have hKball : IsPLBall (2 + 1) K.space := by
    rw [hMC]
    exact hC
  have hKm : IsCombinatorialManifoldWithBoundary 3 K := hKball.isCombinatorialManifoldWithBoundary
  have hvertLK : L.vertices = K.vertices := by
    ext v
    exact ⟨fun hv => hLK hv, fun hv =>
      ⟨hv, convexHull_subset_section34CompactGraphSkeleton hv (by simp)⟩⟩
  have hLsp : L.space ⊆ C := by
    rw [hLdef, restrict_section34CompactGraphSkeleton_space]
    refine iUnion₂_subset fun e he => ?_
    rw [← hMC]
    exact K.convexHull_subset_space he.1
  have hedge : ∃ e ∈ L.faces, e.card = 2 := by
    obtain ⟨v, hv⟩ : ∃ v, {v} ∈ K.faces := by
      obtain ⟨x, hx⟩ := hKball.nonempty
      obtain ⟨t, ht, -⟩ := K.mem_space_iff.mp hx
      obtain ⟨a, ha⟩ := K.nonempty_of_mem_faces ht
      exact ⟨a, K.down_closed ht (Finset.singleton_subset_iff.mpr ha) (Finset.singleton_nonempty a)⟩
    obtain ⟨a, -, -, hav, -, t, ht, hvt, hat, -⟩ := hKm.exists_two_neighbors (n := 1) hv
    have hK2 : {v, a} ∈ K.faces := K.down_closed ht
      (Finset.insert_subset hvt (Finset.singleton_subset_iff.mpr hat)) (Finset.insert_nonempty _ _)
    exact ⟨{v, a}, ⟨hK2, convexHull_subset_section34CompactGraphSkeleton hK2 Finset.card_le_two⟩,
      Finset.card_pair (Ne.symm hav)⟩
  have hint : ∀ v ∈ L.vertices, v ∈ interior M.space := fun v hv =>
    hCM (hLsp (L.convexHull_subset_space hv (subset_convexHull ℝ _ (by simp))))
  have htube₀ := isTube_graphDualCell hMfin hM (hLK.trans hKM)
    (fun s hs => card_le_two_of_mem_restrict_section34CompactGraphSkeleton hs) hedge hint
  set N := ⋃ v ∈ L.vertices, (graphDualCell M L v).space with hNdef
  have hNM : N ⊆ M.space := by
    refine iUnion₂_subset fun v _ x hx => ?_
    have hx' := graphDualCell_space_subset M L v hx
    exact derivedNeighborhood_space_subset M L (by convert hx')
  have hh' : IsEmbedding (N.domRestrict h) := hh.comp (IsEmbedding.inclusion (hNM.trans hMV))
  have htube := htube₀.of_isEmbedding hh'
  have hconn : IsConnected L.space := by
    rw [hLdef, restrict_section34CompactGraphSkeleton_space]
    refine isConnected_section34CompactGraphSkeleton ?_
    rw [hMC]
    exact hC.isConnected
  have hend : ∀ v : L.vertices,
      ((SimplicialComplex.edgeGraph L).neighborSet v).ncard ≠ 1 :=
    ncard_neighborSet_restrict_section34CompactGraphSkeleton_ne_one hKm
  obtain ⟨f₁, hf₁, hf₁N, hf₁W⟩ :=
    h331 L _ _ _ _ _ h htube hconn hend W fun v hv => hW v (hvertLK ▸ hv)
  have hNK : (⋃ v ∈ K.vertices, (graphDualCell M L v).space) = N := by
    rw [hNdef, hvertLK]
  rw [hNK]
  refine ⟨f₁, hf₁, ?_, fun v hv => hf₁W v (hvertLK.symm ▸ hv)⟩
  have hsp := restrict_section34CompactGraphSkeleton_space K
  rw [← hLdef] at hsp
  rw [← hsp]
  exact hf₁N

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactGraphApproximation.lean ======
