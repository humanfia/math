-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/PseudoCellLocalDisks.lean, DifferentialGeometry/Topology/PiecewiseLinear/LevelSetOneManifold.lean, DifferentialGeometry/Topology/PiecewiseLinear/LevelSetComponents.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheoremDiskLevelSet.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.ConvexPolytope
import Submission.DG.Topology.PiecewiseLinear.FrontierBoundary
import Submission.DG.Topology.PiecewiseLinear.ManifoldInvariance
import Submission.DG.Topology.PiecewiseLinear.PolyhedralTubeTraces
import Submission.DG.Topology.PiecewiseLinear.PseudoCellFlatChart
import Submission.DG.Topology.PiecewiseLinear.BallStarring
import Submission.DG.Topology.PiecewiseLinear.GeneralPosition
import Submission.DG.Topology.PiecewiseLinear.BoundaryFacets
import Submission.DG.Topology.PiecewiseLinear.OneManifoldComponents
import Submission.DG.Topology.PiecewiseLinear.FreeFaceArc
import Submission.DG.Topology.PiecewiseLinear.LoopTheoremDiskPrism
import Submission.DG.Topology.PiecewiseLinear.PolygonalSchoenflies
import Submission.DG.Topology.PiecewiseLinear.StarSubdivision
import Submission.DG.Topology.PiecewiseLinear.VertexChart

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PseudoCellLocalDisks.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_isPLHomeomorphOn_box {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    ∃ q : (Fin 3 → ℝ) → ℝ × ℝ, IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (Icc a b ×ˢ Icc c d) ∧
      q '' stdSimplexBoundary 2 = frontier (Icc a b ×ˢ Icc c d) := by
  classical
  have hC : IsHPolytope (Icc a b ×ˢ Icc c d) := isHPolytope_Icc.prod isHPolytope_Icc
  have hint : (interior (Icc a b ×ˢ Icc c d)).Nonempty := by
    rw [interior_prod_eq, interior_Icc, interior_Icc]
    exact ⟨((a + b) / 2, (c + d) / 2), ⟨by constructor <;> linarith, by constructor <;> linarith⟩⟩
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 1 + 1 := by simp
  have hball := hC.isPLBall hint
  rw [hdim] at hball
  obtain ⟨q, hq⟩ := hball
  obtain ⟨K, hKfin, hK⟩ := hC.isPolyhedron.exists_simplicialComplex
  have : Finite K.faces := hKfin.to_subtype
  have hKb : IsPLBall (1 + 1) K.space := by
    rw [hK]
    exact ⟨q, hq⟩
  have hKm : IsCombinatorialManifoldWithBoundary (1 + 1) K :=
    hKb.isCombinatorialManifoldWithBoundary
  refine ⟨q, hq, ?_⟩
  rw [hq.image_stdSimplexBoundary_eq_boundaryComplex (m := 1) K hK,
    ← frontier_space_eq_boundaryComplex_space_of_finrank (n := 1) hdim K hKm, hK]

noncomputable def planeEmbed : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ × ℝ :=
  (LinearMap.fst ℝ ℝ ℝ).prod ((LinearMap.snd ℝ ℝ ℝ).prod 0)

theorem planeEmbed_apply (w : ℝ × ℝ) : planeEmbed w = (w.1, w.2, 0) := rfl

theorem planeEmbed_injective : Function.Injective planeEmbed := fun w w' h => by
  rw [planeEmbed_apply, planeEmbed_apply] at h
  obtain ⟨h1, h23⟩ := Prod.mk.inj h
  obtain ⟨h2, -⟩ := Prod.mk.inj h23
  exact Prod.ext h1 h2

theorem isPLHomeomorphOn_planeEmbed {H : Set (ℝ × ℝ)} (hH : IsPolyhedron H) :
    IsPLHomeomorphOn planeEmbed H (planeEmbed '' H) := by
  apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hH
  · exact (isPiecewiseAffineOn_of_affine planeEmbed.toAffineMap
      isOpen_univ).mono_of_isPolyhedron hH (subset_univ _)
  · exact planeEmbed_injective.injOn.bijOn_image

theorem notMem_frontier_box {a b c d : ℝ} {w : ℝ × ℝ} (h1 : w.1 ∈ Ioo a b)
    (h2 : w.2 ∈ Ioo c d) : w ∉ frontier (Icc a b ×ˢ Icc c d) := by
  intro hw
  have hint : w ∈ interior (Icc a b ×ˢ Icc c d) := by
    rw [interior_prod_eq, interior_Icc, interior_Icc]
    exact ⟨h1, h2⟩
  exact hw.2 hint

theorem IsPseudoCell.exists_localDisk {Ec Eint Ebd : Set E3} {P : E3}
    (hpc : IsPseudoCell Ec Eint Ebd P) {y : E3} (hy : y ∈ Eint) (hyP : y ≠ P) {O : Set E3}
    (hO : O ∈ 𝓝 y) :
    ∃ (D W : Set E3) (q : (Fin 3 → ℝ) → E3), IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧
      D ⊆ Ec ∩ O ∧ IsOpen W ∧ y ∈ W ∧ W ∩ Ec ⊆ D ∧ Disjoint W (q '' stdSimplexBoundary 2) := by
  obtain ⟨U, V, φ, hU, hV, hyU, hUO, hφ, hE⟩ := hpc.exists_flatChart hy hyP hO
  have hφV : ∀ z ∈ U, φ z ∈ V := fun z hz => hφ.bijOn.mapsTo hz
  have hgφ : ∀ z ∈ U, Function.invFunOn φ U (φ z) = z := fun z hz =>
    hφ.bijOn.invOn_invFunOn.1 hz
  have hφg : ∀ p ∈ V, φ (Function.invFunOn φ U p) = p := fun p hp =>
    hφ.bijOn.invOn_invFunOn.2 hp
  have hgU : ∀ p ∈ V, Function.invFunOn φ U p ∈ U := fun p hp => hφ.symm.bijOn.mapsTo hp
  have hyE : y ∈ Ec := by
    rw [hpc.carrierEq]
    exact Or.inl hy
  have hc3 : (φ y).2.2 = 0 := (hE y hyU).mp hyE
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.mp hV (φ y) (hφV y hyU)
  have hε : 0 < δ / 2 := half_pos hδ
  obtain ⟨q₂, hq₂, hq₂b⟩ := exists_isPLHomeomorphOn_box
    (a := (φ y).1 - δ / 2) (b := (φ y).1 + δ / 2) (c := (φ y).2.1 - δ / 2)
    (d := (φ y).2.1 + δ / 2) (by linarith) (by linarith)
  set Q₂ : Set (ℝ × ℝ) := Icc ((φ y).1 - δ / 2) ((φ y).1 + δ / 2) ×ˢ
    Icc ((φ y).2.1 - δ / 2) ((φ y).2.1 + δ / 2) with hQ₂def
  have hQ₂poly : IsPolyhedron Q₂ := (isHPolytope_Icc.prod isHPolytope_Icc).isPolyhedron
  have hjV : planeEmbed '' Q₂ ⊆ V := by
    rintro _ ⟨w, hw, rfl⟩
    apply hδV
    rw [Metric.mem_ball, planeEmbed_apply]
    have h1 : |w.1 - (φ y).1| ≤ δ / 2 :=
      abs_sub_le_iff.mpr ⟨by linarith [hw.1.2], by linarith [hw.1.1]⟩
    have h2 : |w.2 - (φ y).2.1| ≤ δ / 2 :=
      abs_sub_le_iff.mpr ⟨by linarith [hw.2.2], by linarith [hw.2.1]⟩
    have hdist : dist ((w.1, w.2, 0) : ℝ × ℝ × ℝ) (φ y) ≤ δ / 2 := by
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, hc3, sub_zero,
        abs_zero]
      exact max_le h1 (max_le h2 hε.le)
    linarith
  have hjpoly : IsPolyhedron (planeEmbed '' Q₂) := hQ₂poly.image_of_isPiecewiseAffineOn
    (isPLHomeomorphOn_planeEmbed hQ₂poly).isPiecewiseAffineOn planeEmbed_injective.injOn
  have hg := hφ.symm.restrict hjpoly hjV
  have hq := (hq₂.trans (isPLHomeomorphOn_planeEmbed hQ₂poly)).trans hg
  set g := Function.invFunOn φ U with hgdef
  set W : Set E3 := U ∩ φ ⁻¹' (Ioo ((φ y).1 - δ / 2) ((φ y).1 + δ / 2) ×ˢ
    (Ioo ((φ y).2.1 - δ / 2) ((φ y).2.1 + δ / 2) ×ˢ univ)) with hWdef
  have hWopen : IsOpen W := hφ.isPiecewiseAffineOn.continuousOn.isOpen_inter_preimage hU
    (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_univ))
  refine ⟨g '' (planeEmbed '' Q₂), W, g ∘ planeEmbed ∘ q₂, ?_, ?_, hWopen, ?_, ?_, ?_⟩
  · exact hq
  · rintro _ ⟨p, hp, rfl⟩
    have hpV := hjV hp
    refine ⟨?_, hUO (hgU p hpV)⟩
    apply (hE _ (hgU p hpV)).mpr
    rw [hφg p hpV]
    obtain ⟨w, -, rfl⟩ := hp
    rfl
  · exact ⟨hyU, ⟨by constructor <;> linarith, by constructor <;> linarith, trivial⟩⟩
  · rintro z ⟨⟨hzU, hz1, hz2, -⟩, hzE⟩
    have hz3 : (φ z).2.2 = 0 := (hE z hzU).mp hzE
    refine ⟨planeEmbed ((φ z).1, (φ z).2.1), ⟨((φ z).1, (φ z).2.1),
      ⟨Ioo_subset_Icc_self hz1, Ioo_subset_Icc_self hz2⟩, rfl⟩, ?_⟩
    have hφz : planeEmbed ((φ z).1, (φ z).2.1) = φ z := by
      rw [planeEmbed_apply]
      exact Prod.ext rfl (Prod.ext rfl hz3.symm)
    rw [hφz]
    exact hgφ z hzU
  · refine Set.disjoint_left.mpr ?_
    rintro z ⟨hzU, hz1, hz2, -⟩ ⟨x, hx, rfl⟩
    have hq₂x : q₂ x ∈ frontier Q₂ := by
      rw [← hq₂b]
      exact ⟨x, hx, rfl⟩
    have hpV : planeEmbed (q₂ x) ∈ V := hjV ⟨q₂ x, hq₂.bijOn.mapsTo hx.1, rfl⟩
    have hφz : φ ((g ∘ planeEmbed ∘ q₂) x) = planeEmbed (q₂ x) := hφg _ hpV
    rw [hφz, planeEmbed_apply] at hz1 hz2
    exact notMem_frontier_box hz1 hz2 hq₂x

theorem mem_Icc_signed_iff {s c v : ℝ} (hs : s = 1 ∨ s = -1) (hc : 0 < c) :
    v ∈ Icc (min 0 (s * c)) (max 0 (s * c)) ↔ 0 ≤ s * v ∧ s * v ≤ c := by
  rcases hs with rfl | rfl
  · rw [one_mul, one_mul, min_eq_left hc.le, max_eq_right hc.le]
    exact Iff.rfl
  · rw [neg_one_mul, neg_one_mul, min_eq_right (by linarith), max_eq_left (by linarith)]
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      constructor <;> linarith

theorem mem_Ioo_signed_iff {s c v : ℝ} (hs : s = 1 ∨ s = -1) (hc : 0 < c) :
    v ∈ Ioo (min 0 (s * c)) (max 0 (s * c)) ↔ 0 < s * v ∧ s * v < c := by
  rcases hs with rfl | rfl
  · rw [one_mul, one_mul, min_eq_left hc.le, max_eq_right hc.le]
    exact Iff.rfl
  · rw [neg_one_mul, neg_one_mul, min_eq_right (by linarith), max_eq_left (by linarith)]
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      constructor <;> linarith

theorem dist_zero_lt_of_abs_lt {p : ℝ × ℝ × ℝ} {c : ℝ} (h1 : |p.1| < c) (h2 : |p.2.1| < c)
    (h3 : |p.2.2| < c) : dist p 0 < c := by
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero]
  exact max_lt h1 (max_lt h2 h3)

theorem mem_frontier_halfBox_iff {s ε : ℝ} (hs : s = 1 ∨ s = -1) (hε : 0 < ε) {w : ℝ × ℝ}
    (h1 : w.1 ∈ Ioo (-ε) ε) (h2 : w.2 ∈ Ioo (-ε) ε) :
    w ∈ frontier (Icc (-ε) ε ×ˢ Icc (min 0 (s * ε)) (max 0 (s * ε))) ↔ w.2 = 0 := by
  rw [frontier_prod_eq, closure_Icc, closure_Icc, frontier_Icc (a := -ε) (b := ε) (by linarith),
    frontier_Icc (a := min 0 (s * ε)) (b := max 0 (s * ε)) min_le_max]
  have hne1 : w.1 ≠ -ε := ne_of_gt h1.1
  have hne2 : w.1 ≠ ε := ne_of_lt h1.2
  rcases hs with rfl | rfl
  · rw [one_mul, min_eq_left hε.le, max_eq_right hε.le]
    simp only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff, hne1, hne2, or_self,
      false_and, or_false]
    constructor
    · rintro ⟨-, h | h⟩
      · exact h
      · exact absurd h (ne_of_lt h2.2)
    · intro h0
      exact ⟨⟨h1.1.le, h1.2.le⟩, Or.inl h0⟩
  · rw [neg_one_mul, min_eq_right (by linarith), max_eq_left (by linarith)]
    simp only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff, hne1, hne2, or_self,
      false_and, or_false]
    constructor
    · rintro ⟨-, h | h⟩
      · exact absurd h (ne_of_gt h2.1)
      · exact h
    · intro h0
      exact ⟨⟨h1.1.le, h1.2.le⟩, Or.inr h0⟩

section Side

variable {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3} {C : E3 → Set E3}
  {D Dbd Ec Eint Ebd : Finset E3 → Set E3} {h : E3 → E3} {Cpp : E3 → Set E3}
  {XK : Geometry.SimplicialComplex ℝ E3}

theorem IsPolyhedralTubeNeighborhood.exists_sideDisk
    (hd : IsHandleDecompositionOfTube K N C D Dbd h N' Ec Eint Ebd Cpp)
    (h2 : IsPolyhedralTubeNeighborhood K h N' Ec Eint Ebd XK) {e : Finset E3}
    (he : e ∈ K.faces) (hcard : e.card = 2) {y : E3} (hy : y ∈ Ec e ∩ frontier XK.space)
    {Sd : Set E3} (hSd : Sd = XK.space ∨ Sd = (interior XK.space)ᶜ)
    {M : Set E3} (hMc : IsClosed M) (hMSd : M ⊆ Sd)
    (hMint : ∀ᶠ z in 𝓝 y, z ∈ M → z ∉ frontier XK.space → M ∈ 𝓝 z)
    (hMy : y ∈ closure (M \ frontier XK.space)) {O : Set E3} (hO : O ∈ 𝓝 y) :
    ∃ (Dk W : Set E3) (q : (Fin 3 → ℝ) → E3), IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Dk ∧
      Dk ⊆ Ec e ∩ M ∩ O ∧ IsOpen W ∧ y ∈ W ∧ W ∩ Ec e ∩ M ⊆ Dk ∧
      ∀ z ∈ W ∩ Dk, (z ∈ q '' stdSimplexBoundary 2 ↔ z ∈ frontier XK.space) := by
  classical
  have : Finite XK.faces := h2.facesFinite.to_subtype
  have hXc : IsClosed XK.space := (isPolyhedron_space XK).isClosed
  have hpc := hd.pseudoCell e he hcard
  obtain ⟨U, φ, ρ, hU, hyU, hρ, hφ, hφy, hloc⟩ := h2.exists_sideChart hd he hcard hy
  have hintX : ∀ z, z ∈ interior XK.space ↔ z ∈ XK.space ∧ z ∉ frontier XK.space := by
    intro z
    rw [frontier, hXc.closure_eq]
    constructor
    · intro hz
      exact ⟨interior_subset hz, fun h' => h'.2 hz⟩
    · rintro ⟨hz, hzf⟩
      by_contra hn
      exact hzf ⟨hz, hn⟩
  obtain ⟨s, hs, hsd⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ z ∈ U, (z ∈ Sd ↔ 0 ≤ s * (φ z).2.1) := by
    rcases hSd with rfl | rfl
    · exact ⟨1, Or.inl rfl, fun z hz => by rw [one_mul]; exact (hloc z hz).2.2⟩
    · refine ⟨-1, Or.inr rfl, fun z hz => ?_⟩
      rw [mem_compl_iff, hintX, (hloc z hz).2.2, (hloc z hz).2.1]
      constructor
      · intro h'
        by_contra hc
        have hp : 0 < (φ z).2.1 := by linarith [not_le.mp hc]
        exact h' ⟨hp.le, hp.ne'⟩
      · rintro h' ⟨hp0, hne⟩
        exact hne (by linarith)
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hyint : y ∈ interior N' := h2.subsetInterior (hXc.frontier_subset hy.2)
  obtain ⟨VM, hVM, hVMo, hyVM⟩ := mem_nhds_iff.mp hMint
  set O'' : Set E3 := interior O ∩ interior N' ∩ VM ∩ U with hO''def
  have hO''o : IsOpen O'' := ((isOpen_interior.inter isOpen_interior).inter hVMo).inter hU
  have hyO'' : y ∈ O'' := ⟨⟨⟨mem_interior_iff_mem_nhds.mpr hO, hyint⟩, hyVM⟩, hyU⟩
  set g := Function.invFunOn φ U with hgdef
  have hg : IsPLHomeomorphOn g (Metric.ball 0 ρ) U := hφ.symm
  have hφg : ∀ p ∈ Metric.ball (0 : ℝ × ℝ × ℝ) ρ, φ (g p) = p := fun p hp =>
    hφ.bijOn.invOn_invFunOn.2 hp
  have hgφ : ∀ z ∈ U, g (φ z) = z := fun z hz => hφ.bijOn.invOn_invFunOn.1 hz
  have hgU : ∀ p ∈ Metric.ball (0 : ℝ × ℝ × ℝ) ρ, g p ∈ U := fun p hp => hg.bijOn.mapsTo hp
  have hg0 : g 0 = y := by
    rw [← hφy]
    exact hgφ y hyU
  have hgc : ContinuousOn g (Metric.ball 0 ρ) := hg.isPiecewiseAffineOn.continuousOn
  have hgca : ContinuousAt g 0 := hgc.continuousAt (Metric.ball_mem_nhds 0 hρ)
  obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.mp
    (hgca.preimage_mem_nhds (hO''o.mem_nhds (hg0.symm ▸ hyO'')))
  set ε := min η ρ / 4 with hεdef
  have hε : 0 < ε := by positivity
  have hεη : 2 * ε < η := by
    have := min_le_left η ρ
    linarith
  have hερ : 2 * ε < ρ := by
    have := min_le_right η ρ
    linarith
  have hball : ∀ p : ℝ × ℝ × ℝ, |p.1| ≤ 3 / 2 * ε → |p.2.1| ≤ 3 / 2 * ε →
      |p.2.2| ≤ 3 / 2 * ε → p ∈ Metric.ball (0 : ℝ × ℝ × ℝ) ρ ∧ g p ∈ O'' := by
    intro p h1 h2' h3
    have hd2 : dist p 0 < 2 * ε := dist_zero_lt_of_abs_lt (by linarith) (by linarith)
      (by linarith)
    exact ⟨Metric.mem_ball.mpr (by linarith), hηsub (Metric.mem_ball.mpr (by linarith))⟩
  have habs : ∀ b v : ℝ, 0 ≤ s * v → s * v ≤ b → |v| ≤ b := by
    intro b v h1 h2'
    rcases hs with rfl | rfl
    · rw [one_mul] at h1 h2'
      exact abs_le.mpr ⟨by linarith, h2'⟩
    · rw [neg_one_mul] at h1 h2'
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hslt : ∀ b v : ℝ, v ∈ Ioo (-b) b → s * v < b := by
    intro b v hv
    rcases hs with rfl | rfl
    · rw [one_mul]
      exact hv.2
    · rw [neg_one_mul]
      linarith [hv.1]
  have hmm : ∀ b : ℝ, 0 < b → min 0 (s * b) < max 0 (s * b) := by
    intro b hb
    rcases hs with rfl | rfl
    · rw [one_mul, min_eq_left hb.le, max_eq_right hb.le]
      exact hb
    · rw [neg_one_mul, min_eq_right (by linarith), max_eq_left (by linarith)]
      linarith
  obtain ⟨q₂, hq₂, hq₂b⟩ := exists_isPLHomeomorphOn_box (a := -ε) (b := ε) (by linarith)
    (hmm ε hε)
  set H₂ : Set (ℝ × ℝ) := Icc (-ε) ε ×ˢ Icc (min 0 (s * ε)) (max 0 (s * ε)) with hH₂def
  have hH₂poly : IsPolyhedron H₂ := (isHPolytope_Icc.prod isHPolytope_Icc).isPolyhedron
  have hH₂v : ∀ w ∈ H₂, |w.1| ≤ ε ∧ 0 ≤ s * w.2 ∧ s * w.2 ≤ ε := fun w hw =>
    ⟨abs_le.mpr ⟨hw.1.1, hw.1.2⟩, (mem_Icc_signed_iff hs hε).mp hw.2⟩
  have hjball : ∀ w ∈ H₂,
      planeEmbed w ∈ Metric.ball (0 : ℝ × ℝ × ℝ) ρ ∧ g (planeEmbed w) ∈ O'' := by
    intro w hw
    obtain ⟨h1, h2', h3⟩ := hH₂v w hw
    have hw2 := habs ε w.2 h2' h3
    rw [planeEmbed_apply]
    exact hball _ (by linarith) (by linarith) (by rw [abs_zero]; positivity)
  have hjsub : planeEmbed '' H₂ ⊆ Metric.ball (0 : ℝ × ℝ × ℝ) ρ := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hjball w hw).1
  have hjpoly : IsPolyhedron (planeEmbed '' H₂) := hH₂poly.image_of_isPiecewiseAffineOn
    (isPLHomeomorphOn_planeEmbed hH₂poly).isPiecewiseAffineOn planeEmbed_injective.injOn
  have hq := (hq₂.trans (isPLHomeomorphOn_planeEmbed hH₂poly)).trans (hg.restrict hjpoly hjsub)
  set c : ℝ := 3 / 2 * ε with hcdef
  have hc : 0 < c := by positivity
  set B : Set (ℝ × ℝ × ℝ) :=
    Ioo (-c) c ×ˢ (Ioo (min 0 (s * c)) (max 0 (s * c)) ×ˢ Ioo (-c) c) with hBdef
  have hBconv : Convex ℝ B := (convex_Ioo _ _).prod ((convex_Ioo _ _).prod (convex_Ioo _ _))
  have hBcl : closure B = Icc (-c) c ×ˢ (Icc (min 0 (s * c)) (max 0 (s * c)) ×ˢ Icc (-c) c) := by
    rw [closure_prod_eq, closure_prod_eq, closure_Ioo (neg_lt_self hc).ne,
      closure_Ioo (hmm c hc).ne]
  have hBclball : ∀ p ∈ closure B,
      p ∈ Metric.ball (0 : ℝ × ℝ × ℝ) ρ ∧ g p ∈ O'' := by
    intro p hp
    rw [hBcl] at hp
    obtain ⟨h1, h2', h3⟩ := hp
    have hv := (mem_Icc_signed_iff hs hc).mp h2'
    exact hball p (abs_le.mpr ⟨h1.1, h1.2⟩) (habs c _ hv.1 hv.2) (abs_le.mpr ⟨h3.1, h3.2⟩)
  have hBball : B ⊆ Metric.ball (0 : ℝ × ℝ × ℝ) ρ := fun p hp =>
    (hBclball p (subset_closure hp)).1
  have hZpre : IsPreconnected (g '' B) := hBconv.isPreconnected.image g (hgc.mono hBball)
  have hZfr : ∀ z ∈ g '' B, z ∉ frontier XK.space ∧ z ∈ VM := by
    rintro _ ⟨p, hp, rfl⟩
    have hpb := hBball hp
    refine ⟨fun hfr => ?_, (hBclball p (subset_closure hp)).2.1.2⟩
    have h0 := ((hloc (g p) (hgU p hpb)).2.1).mp hfr
    rw [hφg p hpb] at h0
    have hpos := ((mem_Ioo_signed_iff hs hc).mp hp.2.1).1
    rw [h0, mul_zero] at hpos
    exact lt_irrefl _ hpos
  have hcover : g '' B ⊆ interior M ∪ Mᶜ := by
    intro z hz
    by_cases hzM : z ∈ M
    · exact Or.inl (mem_interior_iff_mem_nhds.mpr (hVM (hZfr z hz).2 hzM (hZfr z hz).1))
    · exact Or.inr hzM
  have hne : (g '' B ∩ interior M).Nonempty := by
    set G : Set E3 := U ∩ φ ⁻¹' (Ioo (-c) c ×ˢ (Ioo (-c) c ×ˢ Ioo (-c) c)) with hGdef
    have hGo : IsOpen G := hφ.isPiecewiseAffineOn.continuousOn.isOpen_inter_preimage hU
      (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo))
    have hyG : y ∈ G := by
      refine ⟨hyU, ?_⟩
      rw [mem_preimage, hφy]
      exact ⟨⟨neg_lt_zero.mpr hc, hc⟩, ⟨neg_lt_zero.mpr hc, hc⟩, ⟨neg_lt_zero.mpr hc, hc⟩⟩
    obtain ⟨z₀, hz₀G, hz₀M, hz₀fr⟩ := mem_closure_iff_nhds.mp hMy G (hGo.mem_nhds hyG)
    have hsign := (hsd z₀ hz₀G.1).mp (hMSd hz₀M)
    have hp2 : (φ z₀).2.1 ≠ 0 := fun h0 => hz₀fr (((hloc z₀ hz₀G.1).2.1).mpr h0)
    have hpos : 0 < s * (φ z₀).2.1 := lt_of_le_of_ne hsign (Ne.symm (mul_ne_zero hs0 hp2))
    have hB : φ z₀ ∈ B := ⟨hz₀G.2.1, (mem_Ioo_signed_iff hs hc).mpr
      ⟨hpos, hslt c _ hz₀G.2.2.1⟩, hz₀G.2.2.2⟩
    have hz₀Z : z₀ ∈ g '' B := ⟨φ z₀, hB, hgφ z₀ hz₀G.1⟩
    exact ⟨z₀, hz₀Z, mem_interior_iff_mem_nhds.mpr (hVM (hZfr _ hz₀Z).2 hz₀M hz₀fr)⟩
  have hZM : g '' B ⊆ interior M := hZpre.subset_left_of_subset_union isOpen_interior
    hMc.isOpen_compl (disjoint_compl_right.mono_left interior_subset) hcover hne
  have hHcl : planeEmbed '' H₂ ⊆ closure B := by
    rintro _ ⟨w, hw, rfl⟩
    rw [hBcl, planeEmbed_apply]
    obtain ⟨h1, h2', h3⟩ := hH₂v w hw
    refine ⟨⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩,
      (mem_Icc_signed_iff hs hc).mpr ⟨h2', by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hDM : g '' (planeEmbed '' H₂) ⊆ M := by
    have hcl : g '' closure B ⊆ closure (g '' B) :=
      (hgc.mono fun p hp => (hBclball p hp).1).image_closure
    rintro _ ⟨p, hp, rfl⟩
    exact closure_minimal (hZM.trans interior_subset) hMc (hcl ⟨p, hHcl hp, rfl⟩)
  set W : Set E3 := U ∩ φ ⁻¹' (Ioo (-ε) ε ×ˢ (Ioo (-ε) ε ×ˢ Ioo (-ε) ε)) with hWdef
  have hWo : IsOpen W := hφ.isPiecewiseAffineOn.continuousOn.isOpen_inter_preimage hU
    (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo))
  have hyW : y ∈ W := by
    refine ⟨hyU, ?_⟩
    rw [mem_preimage, hφy]
    exact ⟨⟨neg_lt_zero.mpr hε, hε⟩, ⟨neg_lt_zero.mpr hε, hε⟩, ⟨neg_lt_zero.mpr hε, hε⟩⟩
  have hWO : ∀ z ∈ W, z ∈ O'' := by
    rintro z ⟨hzU, h1, h2', h3⟩
    have h := (hball (φ z) (abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩)
      (abs_le.mpr ⟨by linarith [h2'.1], by linarith [h2'.2]⟩)
      (abs_le.mpr ⟨by linarith [h3.1], by linarith [h3.2]⟩)).2
    rwa [hgφ z hzU] at h
  refine ⟨g '' (planeEmbed '' H₂), W, g ∘ planeEmbed ∘ q₂, hq, ?_, hWo, hyW, ?_, ?_⟩
  · intro z hz
    refine ⟨⟨?_, hDM hz⟩, ?_⟩
    · obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hz
      have hpb := (hjball w hw).1
      have hEint : g (planeEmbed w) ∈ Eint e := ((hloc _ (hgU _ hpb)).1).mpr (by
        rw [hφg _ hpb, planeEmbed_apply])
      rw [hpc.carrierEq]
      exact Or.inl hEint
    · obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hz
      exact interior_subset (hjball w hw).2.1.1.1
  · rintro z ⟨⟨hzW, hzE⟩, hzM⟩
    have hzO := hWO z hzW
    obtain ⟨hzU, h1, h2', h3⟩ := hzW
    have hzEint : z ∈ Eint e := by
      rw [hpc.carrierEq] at hzE
      rcases hzE with h' | h'
      · exact h'
      · exfalso
        have hbd : z ∈ Ec e ∩ frontier N' := by
          rw [hd.rimFrontier e he hcard]
          exact h'
        exact hbd.2.2 hzO.1.1.2
    have hz3 : (φ z).2.2 = 0 := ((hloc z hzU).1).mp hzEint
    have hsg := (hsd z hzU).mp (hMSd hzM)
    refine ⟨planeEmbed ((φ z).1, (φ z).2.1), ⟨((φ z).1, (φ z).2.1),
      ⟨⟨h1.1.le, h1.2.le⟩, (mem_Icc_signed_iff hs hε).mpr ⟨hsg, (hslt ε _ h2').le⟩⟩, rfl⟩, ?_⟩
    rw [show planeEmbed ((φ z).1, (φ z).2.1) = φ z from Prod.ext rfl (Prod.ext rfl hz3.symm)]
    exact hgφ z hzU
  · rintro z ⟨hzW, ⟨_, ⟨w, hw, rfl⟩, rfl⟩⟩
    obtain ⟨hzU, h1, h2', -⟩ := hzW
    have hpb := (hjball w hw).1
    have hφz : φ (g (planeEmbed w)) = planeEmbed w := hφg _ hpb
    rw [hφz, planeEmbed_apply] at h1 h2'
    have himg : (g ∘ planeEmbed ∘ q₂) '' stdSimplexBoundary 2 =
        g '' (planeEmbed '' frontier H₂) := by
      rw [← hq₂b, image_image, image_image]
      rfl
    have hfrH : frontier H₂ ⊆ H₂ :=
      (isHPolytope_Icc.prod isHPolytope_Icc).isCompact.isClosed.frontier_subset
    rw [himg, ((hloc _ hzU).2.1), hφz, planeEmbed_apply]
    constructor
    · rintro ⟨_, ⟨w', hw', rfl⟩, heq⟩
      have hpb' := (hjball w' (hfrH hw')).1
      have hww : planeEmbed w' = planeEmbed w := hg.bijOn.injOn hpb' hpb heq
      rw [planeEmbed_injective hww] at hw'
      exact (mem_frontier_halfBox_iff hs hε h1 h2').mp hw'
    · intro h0
      exact ⟨planeEmbed w, ⟨w, (mem_frontier_halfBox_iff hs hε h1 h2').mpr h0, rfl⟩, rfl⟩

end Side

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PseudoCellLocalDisks.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LevelSetOneManifold.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem vectorSpan_sup_ker_eq_top_of_mem_convexHull_level {s : Finset E} (ℓ : E →ₗ[ℝ] ℝ)
    {r : ℝ} (hs : ∀ v ∈ s, ℓ v ≠ r) {x : E} (hx : x ∈ convexHull ℝ (s : Set E))
    (hxr : ℓ x = r) : vectorSpan ℝ (s : Set E) ⊔ LinearMap.ker ℓ = ⊤ := by
  have hne : (s : Set E).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, convexHull_empty] at hx
    exact hx
  obtain ⟨v, hv⟩ := hne
  by_cases hconst : ∀ w ∈ s, ℓ w = ℓ v
  · have hconv : Convex ℝ {y : E | ℓ y = ℓ v} := by
      have h := convex_hyperplane (f := fun y : E => ℓ y) ℓ.isLinear (ℓ v)
      exact h
    have hsub : (s : Set E) ⊆ {y : E | ℓ y = ℓ v} := fun w hw => hconst w hw
    have hxv : ℓ x = ℓ v := convexHull_min hsub hconv hx
    exact absurd (hxv.symm.trans hxr) (hs v hv)
  · push Not at hconst
    obtain ⟨w, hw, hwv⟩ := hconst
    apply sup_ker_eq_top_of_apply_ne_zero _ ℓ
      (show w - v ∈ vectorSpan ℝ (s : Set E) from vsub_mem_vectorSpan ℝ hw hv)
    rw [map_sub]
    exact sub_ne_zero.mpr hwv

theorem card_le_one_of_subset_convexHull_level {s u : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (hscard : s.card = 2) (ℓ : E →ₗ[ℝ] ℝ) {r : ℝ}
    (hsr : ∀ v ∈ s, ℓ v ≠ r) (hu : (u : Set E) ⊆ convexHull ℝ (s : Set E))
    (hur : ∀ y ∈ u, ℓ y = r) : u.card ≤ 1 := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hscard
  by_contra hcard
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (not_le.mp hcard)
  have hpab := hu hp
  have hqab := hu hq
  rw [Finset.coe_pair, convexHull_pair, segment_eq_image_lineMap] at hpab hqab
  obtain ⟨t, -, rfl⟩ := hpab
  obtain ⟨t', -, rfl⟩ := hqab
  have hpr := hur _ hp
  have hqr := hur _ hq
  simp only [AffineMap.lineMap_apply_module, map_add, map_smul, smul_eq_mul] at hpr hqr
  have har := hsr a (by simp)
  have hbr := hsr b (by simp)
  by_cases hla : ℓ a = ℓ b
  · rw [hla] at hpr
    have : ℓ b = r := by linarith
    exact hbr this
  · have htt : t = t' := by
      have h1 : (t - t') * (ℓ b - ℓ a) = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h | h
      · linarith
      · exact absurd (by linarith) hla
    exact hpq (by rw [htt])

open Classical in
theorem exists_levelComplex_of_cofaces [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {n : ℕ} (hdimE : Module.finrank ℝ E = n + 1) (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) {r : ℝ}
    (hr : ∀ v ∈ K.vertices, ℓ v ≠ r)
    (hcard : ∀ s ∈ K.faces, (convexHull ℝ (s : Set E) ∩ {x | ℓ x = r}).Nonempty → s.card ≤ 3)
    (W : Set E)
    (hcof : ∀ s ∈ K.faces, s.card = 2 → ∀ x ∈ openSimplex s, ℓ x = r →
      (x ∈ W → ∃ a, {w | w ∉ s ∧ insert w s ∈ K.faces} = {a}) ∧
      (x ∉ W → ∃ a b, a ≠ b ∧ {w | w ∉ s ∧ insert w s ∈ K.faces} = {a, b}))
    (htri : ∀ s ∈ K.faces, s.card = 3 → ∀ x ∈ openSimplex s, ℓ x = r → x ∉ W) :
    ∃ G : Geometry.SimplicialComplex ℝ E, G.faces.Finite ∧
      G.space = K.space ∩ {x | ℓ x = r} ∧ (∀ u ∈ G.faces, u.card ≤ 2) ∧
      (∀ x ∈ G.space ∩ W, {x} ∈ G.faces) ∧
      ∀ x, {x} ∈ G.faces →
        (x ∈ W → ∃ a, {y | y ≠ x ∧ {x, y} ∈ G.faces} = {a}) ∧
        (x ∉ W → ∃ a b, a ≠ b ∧ {y | y ≠ x ∧ {x, y} ∈ G.faces} = {a, b}) := by
  obtain ⟨T, hT, hTcard, hspace, hKT, -, hspan⟩ := exists_simplex_containing_fiber K hdimE ℓ hℓ r
  let L := simplexComplex T hT
  have : Finite L.faces := (simplexComplex_faces_finite T hT).to_subtype
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  have ht : T ∈ L.faces := ⟨hTne, Finset.Subset.refl T⟩
  have hLspace : L.space = convexHull ℝ (T : Set E) := simplexComplex_space T hT hTne
  obtain ⟨G, hGfin, hGspace, hGcarrier⟩ := exists_triangulation_inter K L
  have : Finite G.faces := hGfin.to_subtype
  have hGlevel : G.space = K.space ∩ {x | ℓ x = r} := by rw [hGspace, hLspace, hspace]
  have htmax : ∀ u ∈ L.faces, T ⊆ u → u.card ≤ T.card := fun _ hu _ => Finset.card_le_card hu.2
  have hvert : ∀ v ∈ K.faces, ∀ w ∈ v, ℓ w ≠ r := fun v hv w hw =>
    hr w (K.down_closed hv (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty w))
  have hTrank : Module.finrank ℝ (vectorSpan ℝ (T : Set E)) = n := by
    have h := hT.finrank_vectorSpan (show Fintype.card T = n + 1 by
      simpa only [Fintype.card_coe] using hTcard)
    have hrange : Set.range ((↑) : T → E) = (T : Set E) := by ext y; simp
    rwa [hrange] at h
  have hfaceRank : ∀ v ∈ K.faces, Module.finrank ℝ (vectorSpan ℝ (v : Set E)) + 1 = v.card := by
    intro v hv
    obtain ⟨w, hw⟩ := K.nonempty_of_mem_faces hv
    have : Nonempty v := ⟨⟨w, hw⟩⟩
    have hrange : Set.range ((↑) : v → E) = (v : Set E) := by ext y; simp
    have h := (K.indep hv).finrank_vectorSpan_add_one
    change Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : v → E))) + 1 = Fintype.card v at h
    rw [hrange] at h
    simpa only [Fintype.card_coe] using h
  have hsup : ∀ v ∈ K.faces, ∀ x ∈ convexHull ℝ (v : Set E), ℓ x = r →
      vectorSpan ℝ (v : Set E) ⊔ vectorSpan ℝ (T : Set E) = ⊤ := by
    intro v hv x hx hxr
    rw [hspan]
    exact vectorSpan_sup_ker_eq_top_of_mem_convexHull_level ℓ (hvert v hv) hx hxr
  have hGr : ∀ y ∈ G.space, ℓ y = r := fun y hy => by
    rw [hGlevel] at hy
    exact hy.2
  have hGcard : ∀ u ∈ G.faces, u.card ≤ 2 := by
    intro u hu
    obtain ⟨v, hv, z, hz, hsub⟩ := hGcarrier u hu
    obtain ⟨p, hp⟩ := G.nonempty_of_mem_faces hu
    have hpG : p ∈ G.space := G.subset_space hu hp
    have hpv : p ∈ convexHull ℝ (v : Set E) := (hsub (subset_convexHull ℝ _ hp)).1
    have htrans := hsup v hv p hpv (hGr p hpG)
    have huT : (u : Set E) ⊆ convexHull ℝ (T : Set E) :=
      ((subset_convexHull ℝ _).trans (hsub.trans inter_subset_right)).trans
        (convexHull_mono (Finset.coe_subset.mpr hz.2))
    have hus : (u : Set E) ⊆ convexHull ℝ (v : Set E) :=
      (subset_convexHull ℝ _).trans (hsub.trans inter_subset_left)
    have hsub' : (u : Set E) ⊆ (fun x : E => x + 0) '' convexHull ℝ (v : Set E) ∩
        convexHull ℝ (T : Set E) := by
      simpa only [add_zero, Set.image_id'] using Set.subset_inter hus huT
    have hbound := card_add_finrank_le_of_subset_transverse_faces K L hv ht
      (G.indep hu) (G.nonempty_of_mem_faces hu) 0 hsub' htrans
    have hvc := hcard v hv ⟨p, hpv, hGr p hpG⟩
    omega
  have hcarrierK : ∀ x ∈ G.space,
      ∃ s ∈ K.faces, x ∈ openSimplex s ∧ (s.card = 2 ∨ s.card = 3) := by
    intro x hx
    have hxK : x ∈ K.space := by
      rw [hGlevel] at hx
      exact hx.1
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openSimplex K hxK
    refine ⟨s, hs, hxs, ?_⟩
    have hs3 := hcard s hs ⟨x, openSimplex_subset_convexHull s hxs, hGr x hx⟩
    have hs1 : s.card ≠ 1 := by
      intro h1
      obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp h1
      have hxw : x = w := by
        have h := openSimplex_subset_convexHull _ hxs
        simpa only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] using h
      exact hr w hs (hxw ▸ hGr x hx)
    have hs0 : 0 < s.card := Finset.card_pos.mpr (K.nonempty_of_mem_faces hs)
    omega
  refine ⟨G, hGfin, hGlevel, hGcard, ?_, ?_⟩
  · rintro x ⟨hx, hxW⟩
    obtain ⟨u, hu, hxu⟩ := exists_face_mem_openSimplex G hx
    obtain ⟨s, hs, hxs, hs23⟩ := hcarrierK x hx
    have hs2 : s.card = 2 := hs23.resolve_right fun h3 => htri s hs h3 x hxs (hGr x hx) hxW
    obtain ⟨v, hv, z, hz, hsub⟩ := hGcarrier u hu
    have hxv : x ∈ convexHull ℝ (v : Set E) :=
      (hsub (openSimplex_subset_convexHull u hxu)).1
    have hsv : s ⊆ v := face_subset_of_mem_openSimplex_of_mem_convexHull K hs hv hxs hxv
    have hus : (u : Set E) ⊆ convexHull ℝ (v : Set E) :=
      (subset_convexHull ℝ _).trans (hsub.trans inter_subset_left)
    have hus' : (u : Set E) ⊆ convexHull ℝ (s : Set E) :=
      subset_convexHull_of_mem_openSimplex (K.indep hv) hsv hus hxu
        (openSimplex_subset_convexHull s hxs)
    have hule := card_le_one_of_subset_convexHull_level (K.indep hs) hs2 ℓ (hvert s hs) hus'
      (fun y hy => hGr y (G.subset_space hu hy))
    obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp
      (le_antisymm hule (Finset.card_pos.mpr (G.nonempty_of_mem_faces hu)))
    have hxw : x = w := by
      have h := openSimplex_subset_convexHull _ hxu
      simpa only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] using h
    rw [hxw]
    exact hu
  · intro x hxG
    have hx : x ∈ G.space := G.subset_space hxG (Finset.mem_singleton_self x)
    have hxr := hGr x hx
    have hxt : x ∈ openSimplex T := hKT (by rw [← hGlevel]; exact hx)
    obtain ⟨s, hs, hxs, hs23⟩ := hcarrierK x hx
    have hxsv : x ∈ convexHull ℝ (s : Set E) := openSimplex_subset_convexHull s hxs
    have hst := hsup s hs x hxsv hxr
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq
      (vectorSpan ℝ (s : Set E)) (vectorSpan ℝ (T : Set E))
    rw [hst, finrank_top, hTrank, hdimE] at hdim
    have hsR := hfaceRank s hs
    have hsbound : ∀ u ∈ K.faces, s ⊆ u → u.card ≤ s.card + 1 := by
      intro u hu hsu
      have := hcard u hu ⟨x, convexHull_mono (Finset.coe_subset.mpr hsu) hxsv, hxr⟩
      omega
    rcases hs23 with hs2 | hs3
    · have hinf : Module.finrank ℝ
          (vectorSpan ℝ (s : Set E) ⊓ vectorSpan ℝ (T : Set E) : Submodule ℝ E) = 0 := by omega
      have htrans : IsCompl (vectorSpan ℝ (s : Set E)) (vectorSpan ℝ (T : Set E)) :=
        IsCompl.of_eq (Submodule.finrank_eq_zero.mp hinf) hst
      obtain ⟨hW, hnW⟩ := hcof s hs hs2 x hxs hxr
      refine ⟨fun hxW => ?_, fun hxW => ?_⟩
      · obtain ⟨a, ha⟩ := hW hxW
        have hac : a ∉ s ∧ insert a s ∈ K.faces := by
          change a ∈ {w | w ∉ s ∧ insert w s ∈ K.faces}
          rw [ha]
          exact Set.mem_singleton a
        obtain ⟨y, hy, hyuniq⟩ := existsUnique_neighbor_mem_transverse_coface K L G
          hGcard hGspace hGcarrier ht hsbound htmax hxs hxt hxG hac.1 hac.2 htrans
        refine ⟨y, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hy.1, hy.2.1⟩, ?_⟩⟩
        rintro q ⟨hqx, hqG⟩
        obtain ⟨w, hw, -⟩ := existsUnique_transverse_coface_of_neighbor K L G hGcarrier hs ht
          hsbound htmax hxs hxt hqx hqG htrans.disjoint
        have hwa : w = a := by
          have hmem : w ∈ {w | w ∉ s ∧ insert w s ∈ K.faces} := ⟨hw.1, hw.2.1⟩
          rw [ha] at hmem
          exact hmem
        subst hwa
        exact hyuniq q ⟨hqx, hqG, hw.2.2⟩
      · obtain ⟨a, b, hab, habset⟩ := hnW hxW
        exact neighbors_eq_pair_of_transverse_cofaces K L G hGcard hGspace hGcarrier hs ht
          hsbound htmax hxs hxt hxG htrans hab habset
    · have hxW : x ∉ W := htri s hs hs3 x hxs hxr
      refine ⟨fun h => absurd h hxW, fun _ => ?_⟩
      have hinf : Module.finrank ℝ
          (vectorSpan ℝ (s : Set E) ⊓ vectorSpan ℝ (T : Set E) : Submodule ℝ E) = 1 := by omega
      have hsmax : ∀ u ∈ K.faces, s ⊆ u → u.card ≤ s.card := by
        intro u hu hsu
        have := hcard u hu ⟨x, convexHull_mono (Finset.coe_subset.mpr hsu) hxsv, hxr⟩
        omega
      exact neighbors_eq_pair_of_finrank_inter_eq_one K L G hGcard hGspace hGcarrier hs ht
        hsmax htmax hxs hxt hxG hinf

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LevelSetOneManifold.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LevelSetComponents.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem singleton_mem_graphComponentComplex_of_mem_space (K : Geometry.SimplicialComplex ℝ E)
    (c : (SimplicialComplex.edgeGraph K).ConnectedComponent) {x : E} (hxK : {x} ∈ K.faces)
    (hxc : x ∈ (graphComponentComplex K c).space) : {x} ∈ (graphComponentComplex K c).faces := by
  obtain ⟨t, ht, hxt⟩ := (graphComponentComplex K c).mem_space_iff.mp hxc
  have hxt' : x ∈ t := mem_of_mem_convexHull_of_singleton_mem K hxK ht.1 hxt
  refine ⟨hxK, ?_⟩
  rw [Finset.coe_singleton, singleton_subset_iff]
  exact ht.2 hxt'

open Classical in
theorem ncard_neighbors_graphComponentComplex (K : Geometry.SimplicialComplex ℝ E)
    (c : (SimplicialComplex.edgeGraph K).ConnectedComponent) {x : E}
    (hx : {x} ∈ (graphComponentComplex K c).faces) :
    {w | w ≠ x ∧ {x, w} ∈ (graphComponentComplex K c).faces}.ncard =
      {w | w ≠ x ∧ {x, w} ∈ K.faces}.ncard := by
  let v : (graphComponentComplex K c).vertices := ⟨x, hx⟩
  let w : c.supp := (graphComponentVertexEquiv K c).symm v
  have hvw : graphComponentVertex K c w = v := (graphComponentVertexEquiv K c).apply_symm_apply v
  have hwx : (w.1 : E) = x := by
    have h := congrArg Subtype.val hvw
    exact h
  have htransfer := graphComponentEdgeGraph_neighborSet_ncard K c w
  rw [hvw, SimplicialComplex.ncard_neighborSet_edgeGraph,
    SimplicialComplex.ncard_neighborSet_edgeGraph, hwx] at htransfer
  exact htransfer

open Classical in
theorem coface_set_singleton_eq (K : Geometry.SimplicialComplex ℝ E) (x : E) :
    {w | w ∉ ({x} : Finset E) ∧ insert w ({x} : Finset E) ∈ K.faces} =
      {w | w ≠ x ∧ {x, w} ∈ K.faces} := by
  ext w
  change (w ∉ ({x} : Finset E) ∧ ({w, x} : Finset E) ∈ K.faces) ↔
    (w ≠ x ∧ ({x, w} : Finset E) ∈ K.faces)
  rw [Finset.mem_singleton, Finset.pair_comm w x]

open Classical in
theorem exists_finite_circle_arc_decomposition_of_neighbors [FiniteDimensional ℝ E]
    (G : Geometry.SimplicialComplex ℝ E) [Finite G.faces] (hcard : ∀ u ∈ G.faces, u.card ≤ 2)
    (W : Set E) (hWv : ∀ x ∈ G.space ∩ W, {x} ∈ G.faces)
    (hdeg : ∀ x, {x} ∈ G.faces →
      (x ∈ W → ∃ a, {y | y ≠ x ∧ {x, y} ∈ G.faces} = {a}) ∧
      (x ∉ W → ∃ a b, a ≠ b ∧ {y | y ≠ x ∧ {x, y} ∈ G.faces} = {a, b})) :
    ∃ C : Set (Set E), C.Finite ∧ C.PairwiseDisjoint id ∧ G.space = ⋃₀ C ∧
      ∀ S ∈ C, (IsPLSphere 1 S ∧ Disjoint S W) ∨
        ∃ q : (Fin 2 → ℝ) → E, IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) S ∧
          q '' stdSimplexBoundary 1 = S ∩ W := by
  have hG : IsCombinatorialManifoldWithBoundary 1 G := by
    apply (isCombinatorialManifoldWithBoundary_one_iff G).mpr
    refine ⟨hcard, fun x hx => ?_⟩
    by_cases hxW : x ∈ W
    · exact Or.inl ((hdeg x hx).1 hxW)
    · exact Or.inr ((hdeg x hx).2 hxW)
  have hncard : ∀ x, {x} ∈ G.faces →
      ({y | y ≠ x ∧ {x, y} ∈ G.faces}.ncard = 1 ↔ x ∈ W) := by
    intro x hx
    constructor
    · intro h1
      by_contra hxW
      obtain ⟨a, b, hab, hpair⟩ := (hdeg x hx).2 hxW
      rw [hpair, Set.ncard_pair hab] at h1
      exact absurd h1 (by norm_num)
    · intro hxW
      obtain ⟨a, ha⟩ := (hdeg x hx).1 hxW
      rw [ha, Set.ncard_singleton]
  let _ : Finite G.vertices := (SimplicialComplex.finite_vertices G).to_subtype
  let F := fun c : (SimplicialComplex.edgeGraph G).ConnectedComponent =>
    (graphComponentComplex G c).space
  refine ⟨range F, Set.finite_range _, ?_, ?_, ?_⟩
  · rintro S ⟨c, rfl⟩ T ⟨d, rfl⟩ hne
    exact pairwise_disjoint_graphComponentComplex_space G (fun hcd => hne (congrArg F hcd))
  · simpa only [sUnion_range] using space_eq_iUnion_graphComponentComplex G
  · rintro S ⟨c, rfl⟩
    let R := graphComponentComplex G c
    have : Finite R.faces := (graphComponentComplex_faces_finite G c).to_subtype
    have hR : IsCombinatorialManifoldWithBoundary 1 R :=
      graphComponentComplex_isManifoldWithBoundary G hG c
    have hRG : R.space ⊆ G.space := graphComponentComplex_space_subset G c
    have hvertW : ∀ x ∈ R.space ∩ W, {x} ∈ R.faces ∧
        {y | y ≠ x ∧ {x, y} ∈ R.faces}.ncard = 1 := by
      rintro x ⟨hxR, hxW⟩
      have hxG : {x} ∈ G.faces := hWv x ⟨hRG hxR, hxW⟩
      have hxRf := singleton_mem_graphComponentComplex_of_mem_space G c hxG hxR
      refine ⟨hxRf, ?_⟩
      rw [ncard_neighbors_graphComponentComplex G c hxRf]
      exact (hncard x hxG).mpr hxW
    have hbd : (boundaryComplex 1 R).space = R.space ∩ W := by
      apply Subset.antisymm
      · intro y hy
        obtain ⟨s, hs, hys⟩ := (boundaryComplex 1 R).mem_space_iff.mp hy
        have hs' := (hR.mem_boundaryComplex_faces_iff (n := 0)).mp hs
        have hscard : s.card = 1 := by
          have := Finset.card_pos.mpr (R.nonempty_of_mem_faces hs'.1)
          omega
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hscard
        have hyx : y = x := by
          simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using hys
        subst hyx
        have hcof := (hR.mem_boundaryComplex_iff_unique_coface R (n := 0) hscard).mp hs
        rw [coface_set_singleton_eq R y] at hcof
        obtain ⟨a, ha⟩ := hcof
        have h1 : {w | w ≠ y ∧ {y, w} ∈ R.faces}.ncard = 1 := by
          rw [ha, Set.ncard_singleton]
        have hyG : {y} ∈ G.faces := hs'.1.1
        rw [ncard_neighbors_graphComponentComplex G c hs'.1] at h1
        exact ⟨R.subset_space hs'.1 (Finset.mem_singleton_self y), (hncard y hyG).mp h1⟩
      · intro x hx
        obtain ⟨hxRf, h1⟩ := hvertW x hx
        have hmem : {x} ∈ (boundaryComplex 1 R).faces := by
          apply (hR.mem_boundaryComplex_iff_unique_coface R (n := 0)
            (Finset.card_singleton x)).mpr
          rw [coface_set_singleton_eq R x]
          exact Set.ncard_eq_one.mp h1
        exact (boundaryComplex 1 R).subset_space hmem (Finset.mem_singleton_self x)
    rcases graphComponentComplex_isPLSphere_or_isPLBall G hG c with hsph | hball
    · refine Or.inl ⟨hsph, Set.disjoint_left.mpr fun x hxR hxW => ?_⟩
      have hRm : IsCombinatorialManifold 1 R := hsph.isCombinatorialManifold
      obtain ⟨hxRf, h1⟩ := hvertW x ⟨hxR, hxW⟩
      obtain ⟨a, b, hab, hpair⟩ := (isCombinatorialManifold_one_iff R).mp hRm |>.2 x hxRf
      rw [hpair, Set.ncard_pair hab] at h1
      exact absurd h1 (by norm_num)
    · obtain ⟨q, hq⟩ := hball
      refine Or.inr ⟨q, hq, ?_⟩
      rw [hq.image_stdSimplexBoundary_eq_boundaryComplex (m := 0) R rfl, hbd]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LevelSetComponents.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheoremDiskLevelSet.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem mem_openSimplex_stdVertices_of_mem_sdiff {x : Fin 3 → ℝ}
    (hx : x ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) \ stdSimplexBoundary 2) :
    x ∈ openSimplex (stdVertices 1) :=
  (mem_openSimplex_stdVertices_iff 1).mpr
    ⟨fun i => lt_of_le_of_ne (hx.1.1 i) fun h => hx.2 ⟨hx.1, i, h.symm⟩, hx.1.2⟩

theorem notMem_stdSimplexBoundary_of_mem_openSimplex {x : Fin 3 → ℝ}
    (hx : x ∈ openSimplex (stdVertices 1)) : x ∉ stdSimplexBoundary 2 := by
  rintro ⟨-, i, hi⟩
  exact (((mem_openSimplex_stdVertices_iff 1).mp hx).1 i).ne' hi

theorem prism_mem_interior_image {Np : Set E3} {f : (Fin 3 → ℝ) × ℝ → E3}
    (hf : IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) Np)
    {z : (Fin 3 → ℝ) × ℝ} (hz1 : z.1 ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) \ stdSimplexBoundary 2)
    (hz2 : z.2 ∈ Ioo (-1 : ℝ) 1) : f z ∈ interior Np := by
  let U : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := stdTarget 1 ×ˢ Ioo (-1 : ℝ) 1
  let ι : EuclideanSpace ℝ (Fin 2) × ℝ → (Fin 3 → ℝ) × ℝ := fun w => (stdLift 1 w.1, w.2)
  have hιc : Continuous ι :=
    ((stdLift 1).continuous_of_finiteDimensional.comp continuous_fst).prodMk continuous_snd
  have hιU : MapsTo ι U (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) := fun w hw =>
    ⟨openSimplex_stdVertices_subset_stdSimplex (n := 1) (stdLift_mem_openSimplex 1 hw.1),
      Ioo_subset_Icc_self hw.2⟩
  have hU : IsOpen U := (isOpen_stdTarget 1).prod isOpen_Ioo
  have hcont : ContinuousOn (f ∘ ι) U :=
    hf.isPiecewiseAffineOn.continuousOn.comp hιc.continuousOn hιU
  have hinj : InjOn (f ∘ ι) U := by
    intro w hw w' hw' hww
    have h := hf.bijOn.injOn (hιU hw) (hιU hw') hww
    have h1 : stdProj 1 (stdLift 1 w.1) = stdProj 1 (stdLift 1 w'.1) :=
      congrArg (stdProj 1) (congrArg Prod.fst h)
    rw [stdProj_stdLift, stdProj_stdLift] at h1
    have h2 := congrArg Prod.snd h
    exact Prod.ext h1 h2
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = Module.finrank ℝ E3 := by
    simp [Module.finrank_prod]
  have hopen := invariance_of_domain_isOpen_image_of_finrank_eq hdim hU hcont hinj
  have hsub : (f ∘ ι) '' U ⊆ Np := by
    rintro _ ⟨w, hw, rfl⟩
    exact hf.bijOn.mapsTo (hιU hw)
  have hx := mem_openSimplex_stdVertices_of_mem_sdiff hz1
  refine interior_maximal hsub hopen ⟨(stdProj 1 z.1, z.2), ⟨stdProj_mem_stdTarget 1 hx, hz2⟩, ?_⟩
  change f (stdLift 1 (stdProj 1 z.1), z.2) = f z
  rw [stdLift_stdProj_of_mem 1 hx]

theorem prism_mem_wall_iff {Np : Set E3} {f : (Fin 3 → ℝ) × ℝ → E3}
    (hf : IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) Np) {B : Set E3}
    (hwall : B ∩ Np = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1)) {w : (Fin 3 → ℝ) × ℝ}
    (hw : w ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) :
    f w ∈ B ↔ w.1 ∈ stdSimplexBoundary 2 := by
  constructor
  · intro hB
    obtain ⟨w', hw', hww⟩ := hwall.subset ⟨hB, hf.bijOn.mapsTo hw⟩
    have heq : w' = w := hf.bijOn.injOn ⟨hw'.1.1, hw'.2⟩ hw hww
    exact heq ▸ hw'.1
  · intro h1
    exact (hwall.symm.subset ⟨w, ⟨h1, hw.2⟩, rfl⟩).1

theorem prism_subset_or_subset {Np : Set E3} {f : (Fin 3 → ℝ) × ℝ → E3}
    (hf : IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) Np) {X : Set E3}
    (hX : IsClosed X)
    (hwall : frontier X ∩ Np = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1)) :
    Np ⊆ X ∨ Np ⊆ (interior X)ᶜ := by
  have hfc := hf.isPiecewiseAffineOn.continuousOn
  let S₀ : Set ((Fin 3 → ℝ) × ℝ) := openSimplex (stdVertices 1) ×ˢ Icc (-1 : ℝ) 1
  have hS₀sub : S₀ ⊆ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1 :=
    prod_mono (openSimplex_stdVertices_subset_stdSimplex (n := 1)) subset_rfl
  have hY : IsPreconnected (f '' S₀) :=
    ((convex_openSimplex _).prod (convex_Icc _ _)).isPreconnected.image f (hfc.mono hS₀sub)
  have hYB : ∀ y ∈ f '' S₀, y ∉ frontier X := by
    rintro _ ⟨w, hw, rfl⟩ hB
    exact notMem_stdSimplexBoundary_of_mem_openSimplex hw.1
      ((prism_mem_wall_iff hf hwall (hS₀sub hw)).mp hB)
  have hcl : Np ⊆ closure (f '' S₀) := by
    rw [← hf.image_eq]
    rintro _ ⟨w, hw, rfl⟩
    apply ((hfc w hw).mono hS₀sub).mem_closure_image
    rw [closure_prod_eq]
    exact ⟨stdSimplex_subset_closure_openSimplex 1 hw.1, subset_closure hw.2⟩
  have hcover : f '' S₀ ⊆ interior X ∪ (closure X)ᶜ := by
    intro y hy
    by_cases h1 : y ∈ interior X
    · exact Or.inl h1
    · exact Or.inr fun h2 => hYB y hy ⟨h2, h1⟩
  rcases hY.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left (interior_subset.trans subset_closure)) hcover with h | h
  · left
    calc Np ⊆ closure (f '' S₀) := hcl
      _ ⊆ closure (interior X) := closure_mono h
      _ ⊆ X := closure_minimal interior_subset hX
  · right
    rw [hX.closure_eq] at h
    calc Np ⊆ closure (f '' S₀) := hcl
      _ ⊆ closure Xᶜ := closure_mono h
      _ = (interior X)ᶜ := closure_compl

theorem mem_restrict_faces_of_inter_isOpen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Geometry.SimplicialComplex ℝ E) {Q U : Set E} (hQ : (restrict T Q).space = Q)
    (hU : IsOpen U) (hUQ : U ∩ T.space ⊆ Q) {s : Finset E} (hs : s ∈ T.faces)
    (hsU : (convexHull ℝ (s : Set E) ∩ U).Nonempty) : s ∈ (restrict T Q).faces := by
  obtain ⟨x, hxs, hxU⟩ := hsU
  obtain ⟨p, hpU, hps⟩ : (U ∩ openSimplex s).Nonempty :=
    mem_closure_iff.mp (convexHull_subset_closure_openSimplex (T.nonempty_of_mem_faces hs) hxs)
      U hU hxU
  have hpT : p ∈ T.space := T.convexHull_subset_space hs (openSimplex_subset_convexHull s hps)
  have hpQ : p ∈ (restrict T Q).space := hQ.symm ▸ hUQ ⟨hpU, hpT⟩
  obtain ⟨t, ht, hpt⟩ := (restrict T Q).mem_space_iff.mp hpQ
  have hst : s ⊆ t := face_subset_of_mem_openSimplex_of_mem_convexHull T hs ht.1 hps hpt
  exact ⟨hs, (convexHull_mono (Finset.coe_subset.mpr hst)).trans ht.2⟩

open Classical in
theorem restrict_isPLBall_cofaces {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (T : Geometry.SimplicialComplex ℝ E) [Finite T.faces]
    {Q U : Set E} {q : (Fin 3 → ℝ) → E} (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Q)
    (hQ : (restrict T Q).space = Q) (hU : IsOpen U) (hUQ : U ∩ T.space ⊆ Q) :
    (∀ s ∈ T.faces, (convexHull ℝ (s : Set E) ∩ U).Nonempty → s.card ≤ 3) ∧
    (∀ s ∈ T.faces, s.card = 2 → ∀ x ∈ openSimplex s, x ∈ U →
      (x ∈ q '' stdSimplexBoundary 2 → ∃ a, {w | w ∉ s ∧ insert w s ∈ T.faces} = {a}) ∧
      (x ∉ q '' stdSimplexBoundary 2 →
        ∃ a b, a ≠ b ∧ {w | w ∉ s ∧ insert w s ∈ T.faces} = {a, b})) ∧
    (∀ s ∈ T.faces, s.card = 3 → ∀ x ∈ openSimplex s, x ∈ U →
      x ∉ q '' stdSimplexBoundary 2) := by
  let R := restrict T Q
  have : Finite R.faces := (restrict_faces_finite T Q).to_subtype
  have hRball : IsPLBall (1 + 1) R.space := by
    rw [hQ]
    exact ⟨q, hq⟩
  have hR : IsCombinatorialManifoldWithBoundary (1 + 1) R :=
    IsPLBall.isCombinatorialManifoldWithBoundary hRball
  have hloc : ∀ s ∈ T.faces, (convexHull ℝ (s : Set E) ∩ U).Nonempty → s ∈ R.faces :=
    fun s hs hsU => mem_restrict_faces_of_inter_isOpen T hQ hU hUQ hs hsU
  have hbd : q '' stdSimplexBoundary 2 = (boundaryComplex 2 R).space :=
    hq.image_stdSimplexBoundary_eq_boundaryComplex (m := 1) R hQ
  have hmem : ∀ s ∈ R.faces, ∀ x ∈ openSimplex s,
      x ∈ q '' stdSimplexBoundary 2 → s ∈ (boundaryComplex 2 R).faces := by
    intro s hs x hx hxq
    rw [hbd] at hxq
    obtain ⟨t, ht, hxt⟩ := (boundaryComplex 2 R).mem_space_iff.mp hxq
    have hst : s ⊆ t := face_subset_of_mem_openSimplex_of_mem_convexHull R hs ht.1 hx hxt
    exact (boundaryComplex 2 R).down_closed ht hst (R.nonempty_of_mem_faces hs)
  refine ⟨fun s hs hsU => IsCombinatorialManifoldWithBoundary.card_le R hR (hloc s hs hsU),
    fun s hs hcard x hx hxU => ?_, fun s hs hcard x hx hxU hxq => ?_⟩
  · have hsR := hloc s hs ⟨x, openSimplex_subset_convexHull s hx, hxU⟩
    have hcof : {w | w ∉ s ∧ insert w s ∈ T.faces} = {w | w ∉ s ∧ insert w s ∈ R.faces} := by
      ext w
      refine ⟨fun hw => ⟨hw.1, hloc _ hw.2 ⟨x, ?_, hxU⟩⟩, fun hw => ⟨hw.1, hw.2.1⟩⟩
      refine convexHull_mono ?_ (openSimplex_subset_convexHull s hx)
      rw [Finset.coe_insert]
      exact subset_insert w _
    rw [hcof]
    refine ⟨fun hxq => ?_, fun hxq => ?_⟩
    · exact (IsCombinatorialManifoldWithBoundary.mem_boundaryComplex_iff_unique_coface R hR
        (n := 1) hcard).mp (hmem s hsR x hx hxq)
    · refine IsCombinatorialManifoldWithBoundary.codimension_one_cofaces_of_notMem_boundary R hR
        hsR hcard fun hsB => hxq ?_
      rw [hbd]
      exact (boundaryComplex 2 R).convexHull_subset_space hsB (openSimplex_subset_convexHull s hx)
  · have hsR := hloc s hs ⟨x, openSimplex_subset_convexHull s hx, hxU⟩
    obtain ⟨-, t, -, hst, htc, -⟩ := hmem s hsR x hx hxq
    have := Finset.card_le_card hst
    omega

section LevelSet

variable {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3} {C : E3 → Set E3}
  {D Dbd Ec Eint Ebd : Finset E3 → Set E3} {h : E3 → E3} {Cpp : E3 → Set E3}
  {XK : Geometry.SimplicialComplex ℝ E3}

theorem IsPolyhedralTubeNeighborhood.exists_prism_localDisk
    (hd : IsHandleDecompositionOfTube K N C D Dbd h N' Ec Eint Ebd Cpp)
    (h2 : IsPolyhedralTubeNeighborhood K h N' Ec Eint Ebd XK) {Np : Set E3}
    {f : (Fin 3 → ℝ) × ℝ → E3}
    (hf : IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) Np)
    (hNp : Np ⊆ interior N' \ h '' K.space)
    (hwall : frontier XK.space ∩ Np = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1))
    (hside : Np ⊆ XK.space ∨ Np ⊆ (interior XK.space)ᶜ) {z : (Fin 3 → ℝ) × ℝ}
    (hz : z ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1)
    (hzA : f z ∈ ⋃ e ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2}, Ec e)
    (hz2 : z.2 ∈ Ioo (-1 : ℝ) 1) :
    ∃ (Q U : Set ((Fin 3 → ℝ) × ℝ)) (q : (Fin 3 → ℝ) → (Fin 3 → ℝ) × ℝ),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Q ∧
      Q ⊆ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) ∩
        f ⁻¹' (⋃ e ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2}, Ec e) ∧
      IsOpen U ∧ z ∈ U ∧
      U ∩ ((Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) ∩
        f ⁻¹' (⋃ e ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2}, Ec e)) ⊆ Q ∧
      ∀ w ∈ U ∩ Q, (w ∈ q '' stdSimplexBoundary 2 ↔ w.1 ∈ stdSimplexBoundary 2) := by
  classical
  have : Finite XK.faces := h2.facesFinite.to_subtype
  have hXc : IsClosed XK.space := (isPolyhedron_space XK).isClosed
  set A := ⋃ e ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2}, Ec e with hAdef
  have hfc : ContinuousOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) :=
    hf.isPiecewiseAffineOn.continuousOn
  have hwiff : ∀ w ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1,
      f w ∈ frontier XK.space ↔ w.1 ∈ stdSimplexBoundary 2 :=
    fun w hw => prism_mem_wall_iff hf hwall hw
  obtain ⟨e, ⟨he, hcard⟩, hye⟩ := mem_iUnion₂.mp hzA
  have hpc := hd.pseudoCell e he hcard
  have hfin : {f : Finset E3 | f ∈ K.faces ∧ f.card = 2}.Finite :=
    hd.tube.facesFinite.subset fun f hf => hf.1
  set Oth := ⋃ e' ∈ {e' : Finset E3 | e' ∈ K.faces ∧ e'.card = 2 ∧ e' ≠ e}, Ec e' with hOthdef
  have hOthc : IsClosed Oth :=
    (hfin.subset (t := {e' : Finset E3 | e' ∈ K.faces ∧ e'.card = 2 ∧ e' ≠ e})
      fun e' he' => ⟨he'.1, he'.2.1⟩).isClosed_biUnion
    fun e' he' => (hd.pseudoCell e' he'.1 he'.2.1).isClosed
  have hyOth : f z ∉ Oth := by
    intro hy
    obtain ⟨e', ⟨he', hcard', hne⟩, hye'⟩ := mem_iUnion₂.mp hy
    exact Set.disjoint_left.mp (hd.pseudoCellDisjoint e he hcard e' he' hcard' hne.symm) hye hye'
  have hAOth : ∀ y ∈ A, y ∉ Oth → y ∈ Ec e := by
    intro y hy hyO
    obtain ⟨e', ⟨he', hcard'⟩, hye'⟩ := mem_iUnion₂.mp hy
    by_cases hee : e' = e
    · exact hee ▸ hye'
    · exact absurd (mem_iUnion₂.mpr ⟨e', ⟨he', hcard', hee⟩, hye'⟩) hyO
  have hEA : Ec e ⊆ A := fun y hy => mem_iUnion₂.mpr ⟨e, ⟨he, hcard⟩, hy⟩
  have hyN : f z ∈ Np := hf.bijOn.mapsTo hz
  have hyE : f z ∈ Eint e := by
    have hEc : f z ∈ Eint e ∪ Ebd e := hpc.carrierEq ▸ hye
    refine hEc.resolve_right fun hbd => ?_
    rw [← hd.rimFrontier e he hcard] at hbd
    exact Set.disjoint_left.mp disjoint_interior_frontier (hNp hyN).1 hbd.2
  have hyP : f z ≠ h (e.centroid ℝ id) := by
    intro heq
    have hmem : h (e.centroid ℝ id) ∈ Ec e ∩ h '' K.space := by
      rw [hd.meetsGraph e he hcard]
      rfl
    exact (hNp hyN).2 (heq ▸ hmem.2)
  set g := Function.invFunOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) with hgdef
  have hg : IsPLHomeomorphOn g Np (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) := hf.symm
  have hfg : ∀ y ∈ Np, f (g y) = y := fun y hy => hf.bijOn.invOn_invFunOn.2 hy
  have hgf : ∀ w ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1, g (f w) = w :=
    fun w hw => hf.bijOn.invOn_invFunOn.1 hw
  obtain ⟨Dk, W, q₀, hq₀, hDk, hW, hyW, hWDk, hbdk⟩ : ∃ (Dk W : Set E3)
      (q₀ : (Fin 3 → ℝ) → E3), IsPLHomeomorphOn q₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Dk ∧
      Dk ⊆ Ec e ∩ Np ∧ IsOpen W ∧ f z ∈ W ∧ W ∩ Ec e ∩ Np ⊆ Dk ∧
      ∀ d ∈ W ∩ Dk, (d ∈ q₀ '' stdSimplexBoundary 2 ↔ d ∈ frontier XK.space) := by
    by_cases hz1 : z.1 ∈ stdSimplexBoundary 2
    · have hyX : f z ∈ frontier XK.space := (hwiff z hz).mpr hz1
      obtain ⟨Sd, hSd, hNpSd⟩ : ∃ Sd : Set E3,
          (Sd = XK.space ∨ Sd = (interior XK.space)ᶜ) ∧ Np ⊆ Sd :=
        hside.elim (fun hs => ⟨_, Or.inl rfl, hs⟩) (fun hs => ⟨_, Or.inr rfl, hs⟩)
      have hprc : IsCompact (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) :=
        (Convexity.StdSimplex.isCompact_coordinateSet ℝ (Fin 3)).prod isCompact_Icc
      have hNpc : IsClosed Np := by
        rw [← hf.image_eq]
        exact (hprc.image_of_continuousOn hfc).isClosed
      have hTbsub : Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({-1, 1} : Set ℝ) ⊆
          Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1 := by
        refine prod_mono subset_rfl ?_
        rintro t (rfl | rfl) <;> constructor <;> norm_num
      have hTbc : IsCompact (f '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({-1, 1} : Set ℝ))) :=
        ((Convexity.StdSimplex.isCompact_coordinateSet ℝ (Fin 3)).prod (Set.toFinite _).isCompact).image_of_continuousOn
          (hfc.mono hTbsub)
      have hzTb : f z ∉ f '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ ({-1, 1} : Set ℝ)) := by
        rintro ⟨w, hw, hwz⟩
        have heq : w = z := hf.bijOn.injOn (hTbsub hw) hz hwz
        rcases hw.2 with h1 | h1
        · exact (heq ▸ hz2).1.ne' h1
        · exact (heq ▸ hz2).2.ne h1
      have hMint : ∀ᶠ y' in 𝓝 (f z), y' ∈ Np → y' ∉ frontier XK.space → Np ∈ 𝓝 y' := by
        filter_upwards [hTbc.isClosed.isOpen_compl.mem_nhds hzTb] with y' hy' hy'N hy'X
        rw [← hf.image_eq] at hy'N
        obtain ⟨w, hw, rfl⟩ := hy'N
        have hw1 : w.1 ∉ stdSimplexBoundary 2 := fun h1 => hy'X ((hwiff w hw).mpr h1)
        have hw2 : w.2 ∈ Ioo (-1 : ℝ) 1 := by
          refine ⟨lt_of_le_of_ne hw.2.1 fun h1 => hy' ⟨w, ⟨hw.1, Or.inl h1.symm⟩, rfl⟩,
            lt_of_le_of_ne hw.2.2 fun h1 => hy' ⟨w, ⟨hw.1, Or.inr h1⟩, rfl⟩⟩
        exact mem_interior_iff_mem_nhds.mp (prism_mem_interior_image hf ⟨hw.1, hw1⟩ hw2)
      have hMy : f z ∈ closure (Np \ frontier XK.space) := by
        let S₀ : Set ((Fin 3 → ℝ) × ℝ) := openSimplex (stdVertices 1) ×ˢ {z.2}
        have hS₀sub : S₀ ⊆ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1 := by
          rintro w ⟨hw1, hw2⟩
          exact ⟨openSimplex_stdVertices_subset_stdSimplex (n := 1) hw1,
            (mem_singleton_iff.mp hw2) ▸ hz.2⟩
        have hzS : z ∈ closure S₀ := by
          rw [closure_prod_eq]
          exact ⟨stdSimplex_subset_closure_openSimplex 1 hz.1, subset_closure rfl⟩
        refine closure_mono ?_ (((hfc z hz).mono hS₀sub).mem_closure_image hzS)
        rintro _ ⟨w, hw, rfl⟩
        exact ⟨hf.bijOn.mapsTo (hS₀sub hw), fun hX =>
          notMem_stdSimplexBoundary_of_mem_openSimplex hw.1 ((hwiff w (hS₀sub hw)).mp hX)⟩
      obtain ⟨Dk, W, q₀, hq₀, hDk, hW, hyW, hWDk, hbdk⟩ := h2.exists_sideDisk hd he hcard
        ⟨hye, hyX⟩ hSd hNpc hNpSd hMint hMy (hOthc.isOpen_compl.mem_nhds hyOth)
      exact ⟨Dk, W, q₀, hq₀, fun d hd' => ⟨(hDk hd').1.1, (hDk hd').1.2⟩, hW, hyW, hWDk, hbdk⟩
    · have hyX : f z ∉ frontier XK.space := fun hX => hz1 ((hwiff z hz).mp hX)
      have hint : f z ∈ interior Np := prism_mem_interior_image hf ⟨hz.1, hz1⟩ hz2
      have hO : interior Np ∩ (frontier XK.space)ᶜ ∈ 𝓝 (f z) :=
        (isOpen_interior.inter isClosed_frontier.isOpen_compl).mem_nhds ⟨hint, hyX⟩
      obtain ⟨Dk, W, q₀, hq₀, hDk, hW, hyW, hWDk, hWbd⟩ := hpc.exists_localDisk hyE hyP hO
      refine ⟨Dk, W, q₀, hq₀, fun d hd' => ⟨(hDk hd').1, interior_subset (hDk hd').2.1⟩, hW,
        hyW, fun d hd' => hWDk ⟨hd'.1.1, hd'.1.2⟩, fun d hd' => ?_⟩
      exact ⟨fun hq => absurd hq (Set.disjoint_left.mp hWbd hd'.1),
        fun hX => absurd hX (hDk hd'.2).2.2⟩
  have hDkN : Dk ⊆ Np := fun d hd' => (hDk hd').2
  have hDkpoly : IsPolyhedron Dk := IsPLBall.isPolyhedron (n := 2) ⟨q₀, hq₀⟩
  have hq : IsPLHomeomorphOn (g ∘ q₀) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (g '' Dk) :=
    hq₀.trans (hg.restrict hDkpoly hDkN)
  obtain ⟨U, hU, hUeq⟩ := _root_.continuousOn_iff'.mp hfc (W ∩ Othᶜ)
    (hW.inter hOthc.isOpen_compl)
  have hmemU : ∀ w ∈ U, w ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1 → f w ∈ W ∧ f w ∉ Oth :=
    fun w hwU hw => (hUeq.symm.subset ⟨hwU, hw⟩).1
  refine ⟨g '' Dk, U, g ∘ q₀, hq, ?_, hU, (hUeq.subset ⟨⟨hyW, hyOth⟩, hz⟩).1, ?_, ?_⟩
  · rintro _ ⟨d, hd', rfl⟩
    exact ⟨hg.bijOn.mapsTo (hDkN hd'), show f (g d) ∈ A by
      rw [hfg d (hDkN hd')]
      exact hEA (hDk hd').1⟩
  · rintro w ⟨hwU, hwpr, hwA⟩
    obtain ⟨hwW, hwO⟩ := hmemU w hwU hwpr
    have hwD : f w ∈ Dk := hWDk ⟨⟨hwW, hAOth _ hwA hwO⟩, hf.bijOn.mapsTo hwpr⟩
    exact ⟨f w, hwD, hgf w hwpr⟩
  · rintro w ⟨hwU, d, hd', rfl⟩
    have hdN := hDkN hd'
    have hgpr : g d ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1 := hg.bijOn.mapsTo hdN
    have hdW : d ∈ W := by
      have := (hmemU _ hwU hgpr).1
      rwa [hfg d hdN] at this
    rw [← hwiff _ hgpr, hfg d hdN, ← hbdk d ⟨hdW, hd'⟩]
    constructor
    · rintro ⟨x, hx, hxd⟩
      have hqx : q₀ x ∈ Np := hDkN (hq₀.bijOn.mapsTo hx.1)
      have := congrArg f hxd
      simp only [Function.comp_apply] at this
      rw [hfg _ hqx, hfg d hdN] at this
      exact ⟨x, hx, this⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩

open Classical in
theorem IsPolyhedralTubeNeighborhood.exists_isLoopTheoremDisk_levelSet
    (hd : IsHandleDecompositionOfTube K N C D Dbd h N' Ec Eint Ebd Cpp)
    (h2 : IsPolyhedralTubeNeighborhood K h N' Ec Eint Ebd XK) {Δ : Set E3}
    (hΔ : IsLoopTheoremDisk (h '' K.space) N' (frontier XK.space) Δ) :
    ∃ (Δ' : Set E3) (Cs : Set (Set E3)),
      IsLoopTheoremDisk (h '' K.space) N' (frontier XK.space) Δ' ∧ Cs.Finite ∧
      Cs.PairwiseDisjoint id ∧
      Δ' ∩ (⋃ e ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2}, Ec e) = ⋃₀ Cs ∧
      ∀ S ∈ Cs, (IsPLSphere 1 S ∧ Disjoint S (frontier XK.space)) ∨
        ∃ q : (Fin 2 → ℝ) → E3, IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) S ∧
          q '' stdSimplexBoundary 1 = S ∩ frontier XK.space := by
  have : Finite XK.faces := h2.facesFinite.to_subtype
  have hXc : IsClosed XK.space := (isPolyhedron_space XK).isClosed
  set A := ⋃ e ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2}, Ec e with hAdef
  have hfin : {f : Finset E3 | f ∈ K.faces ∧ f.card = 2}.Finite :=
    hd.tube.facesFinite.subset fun f hf => hf.1
  have hAc : IsClosed A := hfin.isClosed_biUnion fun f hf => (hd.pseudoCell f hf.1 hf.2).isClosed
  obtain ⟨r, hr, hΔsub, hΔB, hb, hnull⟩ := hΔ
  have hKc : IsClosed (h '' K.space) := hd.tube.isCompact_image_space.isClosed
  have hV : IsOpen (interior N' \ h '' K.space) := isOpen_interior.sdiff hKc
  obtain ⟨Np, f, hf, hNpV, hzero, hwall, -⟩ :=
    exists_prism_of_inter_frontier_eq XK h2.isManifold hV hr hΔsub hΔB
  have hprc : IsCompact (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) :=
    (Convexity.StdSimplex.isCompact_coordinateSet ℝ (Fin 3)).prod isCompact_Icc
  have hfc : ContinuousOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) :=
    hf.isPiecewiseAffineOn.continuousOn
  have hwiff : ∀ w ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1,
      f w ∈ frontier XK.space ↔ w.1 ∈ stdSimplexBoundary 2 :=
    fun w hw => prism_mem_wall_iff hf hwall hw
  have hside := prism_subset_or_subset hf hXc hwall
  set P : Set ((Fin 3 → ℝ) × ℝ) := (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) ∩ f ⁻¹' A
    with hPdef
  have hPc : IsClosed P := hfc.preimage_isClosed_of_isClosed hprc.isClosed hAc
  set Cm : Set ((Fin 3 → ℝ) × ℝ) := P ∩ {w | w.2 ∈ Icc (-(1 / 2) : ℝ) (1 / 2)} with hCmdef
  have hCmc : IsCompact Cm := hprc.of_isClosed_subset
    (hPc.inter (isClosed_Icc.preimage continuous_snd)) fun w hw => hw.1.1
  have hloc : ∀ z ∈ Cm, ∃ (Q U : Set ((Fin 3 → ℝ) × ℝ))
      (q : (Fin 3 → ℝ) → (Fin 3 → ℝ) × ℝ), IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Q ∧
      Q ⊆ P ∧ IsOpen U ∧ z ∈ U ∧ U ∩ P ⊆ Q ∧
      ∀ w ∈ U ∩ Q, (w ∈ q '' stdSimplexBoundary 2 ↔ w.1 ∈ stdSimplexBoundary 2) :=
    fun z hz => h2.exists_prism_localDisk hd hf hNpV hwall hside hz.1.1 hz.1.2
      ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
  choose! Q U q hq hQP hU hzU hUQ hQbd using hloc
  obtain ⟨t, htCm, hcover⟩ :=
    hCmc.elim_nhds_subcover U fun z hz => (hU z hz).mem_nhds (hzU z hz)
  have hQpoly : ∀ j : t, IsPolyhedron (Q j) :=
    fun j => IsPLBall.isPolyhedron (n := 2) ⟨q j, hq j (htCm j j.2)⟩
  obtain ⟨T₀, hT₀fin, hT₀⟩ := (IsPolyhedron.iUnion hQpoly).exists_simplicialComplex
  have : Finite T₀.faces := hT₀fin.to_subtype
  obtain ⟨T, hTT₀, hTfin, hTQ, -⟩ := exists_isSubdivision_subcomplexes_closedStars_subset_openStar
    T₀ (fun j : t => Q j) hQpoly fun j => hT₀ ▸ subset_iUnion (fun j : t => Q j) j
  have : Finite T.faces := hTfin.to_subtype
  have hTspace : T.space = ⋃ j : t, Q j := hTT₀.space_eq.trans hT₀
  have hTP : T.space ⊆ P := by
    rw [hTspace]
    exact iUnion_subset fun j => hQP j (htCm j j.2)
  have hlev : ∀ x ∈ P, x.2 ∈ Icc (-(1 / 2) : ℝ) (1 / 2) →
      ∃ j : t, x ∈ U j ∧ x ∈ Q j := by
    intro x hxP hx2
    obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.mp (hcover ⟨hxP, hx2⟩)
    exact ⟨⟨z, hzt⟩, hxz, hUQ z (htCm z hzt) ⟨hxz, hxP⟩⟩
  have hvf : ((fun v : (Fin 3 → ℝ) × ℝ => v.2) '' T.vertices).Finite :=
    (hTfin.preimage Finset.singleton_injective.injOn).image _
  obtain ⟨r₀, ⟨hr₀1, hr₀2⟩, hr₀v⟩ :=
    ((Ioo_infinite (by norm_num : (-(1 / 2) : ℝ) < 1 / 2)).sdiff hvf).nonempty
  have hr₀I : r₀ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hr₀J : r₀ ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := ⟨hr₀1.le, hr₀2.le⟩
  let ℓ : (Fin 3 → ℝ) × ℝ →ₗ[ℝ] ℝ := LinearMap.snd ℝ (Fin 3 → ℝ) ℝ
  have hℓ : ℓ ≠ 0 := by
    intro h0
    have h1 := LinearMap.congr_fun h0 ((0 : Fin 3 → ℝ), (1 : ℝ))
    simp [ℓ] at h1
  have hdimE : Module.finrank ℝ ((Fin 3 → ℝ) × ℝ) = 3 + 1 := by simp [Module.finrank_prod]
  have hUT : ∀ j : t, U j ∩ T.space ⊆ Q j :=
    fun j x hx => hUQ j (htCm j j.2) ⟨hx.1, hTP hx.2⟩
  have hcof := fun j : t =>
    restrict_isPLBall_cofaces T (hq j (htCm j j.2)) (hTQ j) (hU j (htCm j j.2)) (hUT j)
  have hlevT : ∀ x ∈ T.space, ℓ x = r₀ → ∃ j : t, x ∈ U j ∧ x ∈ Q j := fun x hx hxr =>
    hlev x (hTP hx) (show x.2 ∈ Icc (-(1 / 2) : ℝ) (1 / 2) from (show x.2 = r₀ from hxr) ▸ hr₀J)
  obtain ⟨G, hGfin, hGspace, hGcard, hGW, hGdeg⟩ := exists_levelComplex_of_cofaces T hdimE ℓ hℓ
    (r := r₀) (fun v hv hvr => hr₀v ⟨v, hv, hvr⟩)
    (fun s hs ⟨x, hxs, hxr⟩ => by
      obtain ⟨j, hxU, -⟩ := hlevT x (T.convexHull_subset_space hs hxs) hxr
      exact (hcof j).1 s hs ⟨x, hxs, hxU⟩)
    {w | w.1 ∈ stdSimplexBoundary 2}
    (fun s hs hs2 x hx hxr => by
      obtain ⟨j, hxU, hxQ⟩ :=
        hlevT x (T.convexHull_subset_space hs (openSimplex_subset_convexHull s hx)) hxr
      have hiff := hQbd j (htCm j j.2) x ⟨hxU, hxQ⟩
      obtain ⟨h1, h2'⟩ := (hcof j).2.1 s hs hs2 x hx hxU
      exact ⟨fun hW => h1 (hiff.mpr hW), fun hW => h2' fun hq' => hW (hiff.mp hq')⟩)
    (fun s hs hs3 x hx hxr hW => by
      obtain ⟨j, hxU, hxQ⟩ :=
        hlevT x (T.convexHull_subset_space hs (openSimplex_subset_convexHull s hx)) hxr
      exact (hcof j).2.2 s hs hs3 x hx hxU ((hQbd j (htCm j j.2) x ⟨hxU, hxQ⟩).mpr hW))
  have : Finite G.faces := hGfin.to_subtype
  obtain ⟨CT, hCTfin, hCTdisj, hGC, hCT⟩ :=
    exists_finite_circle_arc_decomposition_of_neighbors G hGcard _ hGW hGdeg
  have hCTpr : ∀ S ∈ CT, S ⊆ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1 := by
    intro S hS w hw
    have hwG : w ∈ G.space := hGC ▸ mem_sUnion_of_mem hw hS
    rw [hGspace] at hwG
    exact (hTP hwG.1).1
  have hlevel : (fun x => f (x, r₀)) '' Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ∩ A = f '' G.space := by
    rw [hGspace]
    apply Subset.antisymm
    · rintro _ ⟨⟨x, hx, rfl⟩, hxA⟩
      have hxP : (x, r₀) ∈ P := ⟨⟨hx, hr₀I⟩, hxA⟩
      obtain ⟨j, -, hxQ⟩ := hlev (x, r₀) hxP hr₀J
      exact ⟨(x, r₀), ⟨hTspace ▸ mem_iUnion.mpr ⟨j, hxQ⟩, rfl⟩, rfl⟩
    · rintro _ ⟨w, ⟨hwT, hwr⟩, rfl⟩
      have hwP := hTP hwT
      refine ⟨⟨w.1, hwP.1.1, ?_⟩, hwP.2⟩
      change f (w.1, r₀) = f w
      rw [show r₀ = w.2 from hwr.symm]
  have hΔ'B := prism_level_inter_eq hf hwall hr₀I
  have hbs : (fun x => f (x, r₀)) '' stdSimplexBoundary 2 ⊆ frontier XK.space := by
    rw [← hΔ'B]
    exact inter_subset_right
  refine ⟨(fun x => f (x, r₀)) '' Convexity.StdSimplex.coordinateSet ℝ (Fin 3), (fun S => f '' S) '' CT,
    ⟨fun x => f (x, r₀), isPLHomeomorphOn_prism_level hf hr₀I, ?_, hΔ'B, hbs,
      not_nullhomotopic_prism_level hf hwall hr hzero hb hnull hr₀I hbs⟩,
    hCTfin.image _, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hNpV (hf.bijOn.mapsTo ⟨hx, hr₀I⟩)
  · rintro _ ⟨S₁, h1, rfl⟩ _ ⟨S₂, h2', rfl⟩ hne
    have hS : S₁ ≠ S₂ := fun heq => hne (heq ▸ rfl)
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb', hba⟩
    have heq : b = a := hf.bijOn.injOn (hCTpr S₂ h2' hb') (hCTpr S₁ h1 ha) hba
    exact Set.disjoint_left.mp (hCTdisj h1 h2' hS) ha (heq ▸ hb')
  · rw [hlevel, hGC, image_sUnion]
  · rintro _ ⟨S, hS, rfl⟩
    have hSpr := hCTpr S hS
    rcases hCT S hS with ⟨hsph, hdisj⟩ | ⟨qa, hqa, hqaW⟩
    · refine Or.inl ⟨hsph.of_isPLHomeomorphOn (hf.restrict hsph.isPolyhedron hSpr), ?_⟩
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨w, hw, rfl⟩ hX
      exact Set.disjoint_left.mp hdisj hw ((hwiff w (hSpr hw)).mp hX)
    · have hSpoly : IsPolyhedron S := IsPLBall.isPolyhedron (n := 1) ⟨qa, hqa⟩
      refine Or.inr ⟨f ∘ qa, hqa.trans (hf.restrict hSpoly hSpr), ?_⟩
      rw [image_comp, hqaW]
      ext y
      constructor
      · rintro ⟨w, ⟨hwS, hwW⟩, rfl⟩
        exact ⟨mem_image_of_mem f hwS, (hwiff w (hSpr hwS)).mpr hwW⟩
      · rintro ⟨⟨w, hwS, rfl⟩, hX⟩
        exact ⟨w, ⟨hwS, (hwiff w (hSpr hwS)).mp hX⟩, rfl⟩

end LevelSet

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheoremDiskLevelSet.lean ======
