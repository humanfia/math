-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Neck/SpatialCollar.lean, DifferentialGeometry/Topology/Combinatorics/IntersectionChain.lean, DifferentialGeometry/Topology/MetricSpace/SeparatedCover.lean, DifferentialGeometry/Geometry/Neck/FiniteSelection.lean, DifferentialGeometry/Geometry/Neck/SpatialIsotopy.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Neck.SpatialOverlap
import Submission.DG.Geometry.Neck.CrossSectionGraph
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.Linarith
import Submission.DG.Geometry.Metric.Comparison.DistanceScaling
import Mathlib.Topology.Homotopy.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Neck/SpatialCollar.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Topology

universe u

theorem exists_spatial_neck_shared_collar_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M]
          (g : SmoothRiemannianMetric I3 M) (p₀ p₁ : M)
          (nk₀ : SpatialNeck g eps p₀) (nk₁ : SpatialNeck g eps p₁),
          (nk₀.map '' (univ ×ˢ Icc (-1 : ℝ) 1) ∩
            nk₁.map '' (univ ×ˢ Icc (-1 : ℝ) 1)).Nonempty →
          ∀ t : ℝ, t ∈ Ioo (-1 : ℝ) 1 →
          ∃ c : SmoothTwoSidedCollar I2 I3 (fun p : Sphere 2 => nk₀.map (p, t)),
            c.radius < min (t + 1) (1 - t) ∧
            (∀ x : Sphere 2 × symmetricOpenInterval c.radius,
              c.toFun x = nk₀.map (x.1, t + (x.2 : ℝ))) ∧
            range c.toFun ⊆ nk₀.map '' (univ ×ˢ Ioo (-1 : ℝ) 1) ∧
            range c.toFun ⊆ nk₁.map '' (univ ×ˢ Ioo (-eps⁻¹ + 1) (eps⁻¹ - 1)) := by
  obtain ⟨eta, heta, _, hcontrol⟩ := exists_spatial_neck_intersection_tolerance.{u}
  refine ⟨eta, heta, ?_⟩
  intro eps heps M _ _ _ _ g p₀ p₁ nk₀ nk₁ hmeet t ht
  obtain ⟨_, _, _, hbuffer, _⟩ := hcontrol eps heps M g p₀ p₁ nk₀ nk₁ hmeet
  have hunit : (1 : ℝ) < eps⁻¹ :=
    (one_lt_inv₀ nk₀.eps_pos).mpr (nk₀.eps_small.trans (by norm_num))
  have hgraph (p : Sphere 2) : (p, t) ∈ nk₀.cylindricalChart.domain :=
    ⟨mem_univ _, (neg_lt_neg hunit).trans ht.1, ht.2.trans hunit⟩
  have hr : 0 < min (t + 1) (1 - t) := lt_min (by linarith [ht.1]) (by linarith [ht.2])
  obtain ⟨c, hcr, _, hcoord⟩ := exists_smoothTwoSidedCollar_of_product_chart_graph
    nk₀.cylindricalChart.domain nk₀.cylindricalChart.target nk₀.cylindricalChart.chart
    (fun _ => t) contMDiff_const hgraph hr
  refine ⟨c, hcr, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨hx, heq⟩ := hcoord x
    exact heq
  · rintro y ⟨x, rfl⟩
    obtain ⟨hx, heq⟩ := hcoord x
    refine ⟨(x.1, t + (x.2 : ℝ)), ⟨mem_univ _, ?_⟩, heq.symm⟩
    have hl := hcr.trans_le (min_le_left _ _)
    have hu := hcr.trans_le (min_le_right _ _)
    constructor <;> linarith [x.2.property.1, x.2.property.2]
  · rintro y ⟨x, rfl⟩
    obtain ⟨hx, heq⟩ := hcoord x
    apply hbuffer
    left
    refine ⟨(x.1, t + (x.2 : ℝ)), ⟨mem_univ _, ?_⟩, heq.symm⟩
    have hl := hcr.trans_le (min_le_left _ _)
    have hu := hcr.trans_le (min_le_right _ _)
    constructor <;> linarith [x.2.property.1, x.2.property.2]

theorem SpatialNeck.unit_slab_local_sides
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
    {g : SmoothRiemannianMetric I3 M} {eps : ℝ} {p : M} (nk : SpatialNeck g eps p)
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    let L := nk.map '' (univ ×ˢ Ioo (-1 : ℝ) t)
    let U := nk.map '' (univ ×ˢ Ioo t 1)
    IsOpen L ∧ IsOpen U ∧ IsConnected L ∧ IsConnected U ∧ Disjoint L U ∧
      (nk.map '' (univ ×ˢ Ioo (-1 : ℝ) 1)) \ range (fun q : Sphere 2 => nk.map (q, t)) = L ∪ U := by
  have hlen : (1 : ℝ) < eps⁻¹ :=
    (one_lt_inv₀ nk.eps_pos).mpr (nk.eps_small.trans (by norm_num))
  have hslab : (univ ×ˢ Ioo (-1 : ℝ) 1 : Set Cylinder) ⊆ nk.map.source := by
    intro z hz
    exact nk.domain ⟨hz.1, (neg_lt_neg hlen).trans hz.2.1, hz.2.2.trans hlen⟩
  have hl : (univ ×ˢ Ioo (-1 : ℝ) t : Set Cylinder) ⊆ univ ×ˢ Ioo (-1 : ℝ) 1 := by
    intro z hz
    exact ⟨hz.1, hz.2.1, hz.2.2.trans ht.2⟩
  have hu : (univ ×ˢ Ioo t 1 : Set Cylinder) ⊆ univ ×ˢ Ioo (-1 : ℝ) 1 := by
    intro z hz
    exact ⟨hz.1, ht.1.trans hz.2.1, hz.2.2⟩
  let : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
      (0 : ThreeSpace) (by norm_num : (0 : ℝ) ≤ 1))
  have hconn (a b : ℝ) (hab : a < b)
      (hs : (univ ×ˢ Ioo a b : Set Cylinder) ⊆ nk.map.source) :
      IsConnected (nk.map '' (univ ×ˢ Ioo a b)) := by
    have hprod : IsConnected (univ ×ˢ Ioo a b : Set Cylinder) :=
      IsConnected.prod isConnected_univ (isConnected_Ioo hab)
    exact hprod.image nk.map (nk.map.contMDiffOn_toFun.continuousOn.mono hs)
  refine ⟨nk.map.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (isOpen_univ.prod isOpen_Ioo) (hl.trans hslab),
    nk.map.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (isOpen_univ.prod isOpen_Ioo) (hu.trans hslab),
    hconn (-1) t ht.1 (hl.trans hslab), hconn t 1 ht.2 (hu.trans hslab), ?_, ?_⟩
  · apply Set.disjoint_left.mpr
    rintro y ⟨x, hx, rfl⟩ ⟨z, hz, heq⟩
    have he := nk.map.injOn (hslab (hu hz)) (hslab (hl hx)) heq
    have hh := congrArg Prod.snd he
    linarith [hx.2.2, hz.2.1]
  · ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hcenter⟩
      have hne : x.2 ≠ t := by
        intro heq
        exact hcenter ⟨x.1, by rw [← heq]⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨x, ⟨hx.1, hx.2.1, h⟩, rfl⟩
      · exact Or.inr ⟨x, ⟨hx.1, h, hx.2.2⟩, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · refine ⟨⟨x, hl hx, rfl⟩, ?_⟩
        rintro ⟨q, hq⟩
        have he := nk.map.injOn (hslab ⟨mem_univ _, ht⟩) (hslab (hl hx)) hq
        have hh := congrArg Prod.snd he
        linarith [hx.2.2]
      · refine ⟨⟨x, hu hx, rfl⟩, ?_⟩
        rintro ⟨q, hq⟩
        have he := nk.map.injOn (hslab ⟨mem_univ _, ht⟩) (hslab (hu hx)) hq
        have hh := congrArg Prod.snd he
        linarith [hx.2.1]

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/SpatialCollar.lean ======

-- ====== begin DifferentialGeometry/Topology/Combinatorics/IntersectionChain.lean ======
section


set_option autoImplicit false

open Set

namespace DifferentialGeometry.Topology

theorem exists_chain_with_disjoint_nonadjacent_of_intersection_reachable
    {X ι : Type*} (T : ι → Set X) {a b : ι}
    (h : Relation.ReflTransGen (fun i j => (T i ∩ T j).Nonempty) a b) :
    ∃ n : ℕ, ∃ f : Fin (n + 1) → ι,
      f 0 = a ∧ f (Fin.last n) = b ∧ Function.Injective f ∧
      (∀ i : Fin n, (T (f i.castSucc) ∩ T (f i.succ)).Nonempty) ∧
      ∀ i j : Fin (n + 1), i.val + 1 < j.val → Disjoint (T (f i)) (T (f j)) := by
  let G : SimpleGraph ι := {
    Adj := fun i j => i ≠ j ∧ (T i ∩ T j).Nonempty
    symm := ⟨fun i j hij => ⟨hij.1.symm, by simpa only [inter_comm] using hij.2⟩⟩
    loopless := ⟨fun i h => h.1 rfl⟩ }
  have hab : G.Reachable a b := by
    induction h with
    | refl => exact SimpleGraph.Reachable.refl a
    | @tail b c hab hbc ih =>
      by_cases hne : b = c
      · exact hne ▸ ih
      · exact ih.trans (SimpleGraph.Adj.reachable (G := G) ⟨hne, hbc⟩)
  obtain ⟨p, hp⟩ := hab.exists_walk_length_eq_dist
  have hpath := p.isPath_of_length_eq_dist hp
  let f : Fin (p.length + 1) → ι := fun i => p.getVert i.val
  refine ⟨p.length, f, p.getVert_zero, p.getVert_length, ?_, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext (hpath.getVert_injOn (by simpa using Nat.le_of_lt_succ i.isLt)
      (by simpa using Nat.le_of_lt_succ j.isLt) hij)
  · intro i
    exact (p.adj_getVert_succ i.isLt).2
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have hne : p.getVert i.val ≠ p.getVert j.val := by
      intro heq
      have := hpath.getVert_injOn (by simpa using Nat.le_of_lt_succ i.isLt)
        (by simpa using Nat.le_of_lt_succ j.isLt) heq
      omega
    have hadj : G.Adj (p.getVert i.val) (p.getVert j.val) := ⟨hne, x, hxi, hxj⟩
    have hshort := SimpleGraph.dist_le ((p.take i.val).append ((p.drop j.val).cons hadj))
    rw [← hp, SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_length,
      SimpleGraph.Walk.length_cons, SimpleGraph.Walk.drop_length] at hshort
    have hi : i.val ≤ p.length := Nat.le_of_lt_succ i.isLt
    have hj : j.val ≤ p.length := Nat.le_of_lt_succ j.isLt
    omega

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Combinatorics/IntersectionChain.lean ======

-- ====== begin DifferentialGeometry/Topology/MetricSpace/SeparatedCover.lean ======
section


set_option autoImplicit false

open Set
open scoped ENNReal NNReal

namespace DifferentialGeometry.Topology

theorem exists_pos_isSeparated_of_finite
    {X : Type*} [EMetricSpace X] {A : Set X} (hA : A.Finite) :
    ∃ r : ℝ≥0, 0 < r ∧ Metric.IsSeparated r A := by
  let P : Set (X × X) := {z ∈ A ×ˢ A | z.1 ≠ z.2}
  have hP : P.Finite := (hA.prod hA).subset fun _ hz => hz.1
  rcases P.eq_empty_or_nonempty with hemp | hne
  · refine ⟨1, one_pos, ?_⟩
    intro x hx y hy hxy
    have hp : (x, y) ∈ P := ⟨⟨hx, hy⟩, hxy⟩
    rw [hemp] at hp
    exact hp.elim
  · obtain ⟨z, hz, hmin⟩ := Set.exists_min_image P (fun z => edist z.1 z.2) hP hne
    obtain ⟨r, hr, hrd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp
      (edist_pos.mpr hz.2)
    refine ⟨r, by exact_mod_cast hr, ?_⟩
    intro x hx y hy hxy
    exact hrd.trans_le (hmin (x, y) ⟨⟨hx, hy⟩, hxy⟩)

private theorem packingNumber_ne_top_of_totallyBounded
    {X : Type*} [PseudoEMetricSpace X] {C : Set X} (hC : TotallyBounded C)
    {r : ℝ≥0} (hr : 0 < r) : Metric.packingNumber r C ≠ ⊤ := by
  obtain ⟨A, _, hA, hcover⟩ :=
    Metric.exists_finite_isCover_of_totallyBounded (show r / 2 ≠ 0 by positivity) hC
  have hpack : Metric.packingNumber r C ≤ A.encard := by
    calc
      Metric.packingNumber r C = Metric.packingNumber (2 * (r / 2)) C := by congr 1; ring
      _ ≤ Metric.externalCoveringNumber (r / 2) C :=
        Metric.packingNumber_two_mul_le_externalCoveringNumber _ _
      _ ≤ A.encard := hcover.externalCoveringNumber_le_encard
  exact ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr hA) hpack

theorem exists_finite_separated_cover_containing
    {X : Type*} [PseudoEMetricSpace X] {C A : Set X}
    (hC : TotallyBounded C) (hA : A.Finite) (hAC : A ⊆ C)
    {r : ℝ≥0} (hr : 0 < r) (hsep : Metric.IsSeparated r A) :
    ∃ S : Set X, A ⊆ S ∧ S ⊆ C ∧ S.Finite ∧
      Metric.IsSeparated r S ∧ Metric.IsCover r C S := by
  classical
  let D : Set X := {x ∈ C | ∀ y ∈ A, (r : ℝ≥0∞) < edist x y}
  have hDC : D ⊆ C := fun _ hx => hx.1
  have hpack := packingNumber_ne_top_of_totallyBounded (hC.subset hDC) hr
  let B : Set X := Metric.maximalSeparatedSet r D
  have hBD : B ⊆ D := Metric.maximalSeparatedSet_subset
  have hBfin : B.Finite := Set.encard_ne_top_iff.mp (by
    rw [show B = Metric.maximalSeparatedSet r D from rfl,
      Metric.encard_maximalSeparatedSet hpack]
    exact hpack)
  have hBsep : Metric.IsSeparated r B := Metric.isSeparated_maximalSeparatedSet
  have hBcover : Metric.IsCover r D B := Metric.isCover_maximalSeparatedSet hpack
  refine ⟨A ∪ B, subset_union_left, union_subset hAC (hBD.trans hDC),
    hA.union hBfin, ?_, ?_⟩
  · change (A ∪ B).Pairwise (fun x y => (r : ℝ≥0∞) < edist x y)
    refine (Set.pairwise_union (s := A) (t := B)
      (r := fun x y => (r : ℝ≥0∞) < edist x y)).mpr ⟨hsep, hBsep, ?_⟩
    intro x hx y hy _
    have hxy := (hBD hy).2 x hx
    exact ⟨by simpa only [edist_comm] using hxy, hxy⟩
  · intro x hx
    by_cases hxD : x ∈ D
    · obtain ⟨y, hy, hdist⟩ := hBcover hxD
      exact ⟨y, Or.inr hy, hdist⟩
    · have hex : ∃ y ∈ A, edist x y ≤ r := by
        by_contra! h
        exact hxD ⟨hx, h⟩
      obtain ⟨y, hy, hdist⟩ := hex
      exact ⟨y, Or.inl hy, hdist⟩

theorem reflTransGen_edist_lt_of_isPreconnected_isCover
    {X : Type*} [PseudoEMetricSpace X] {C S : Set X}
    (hC : IsPreconnected C) (hSC : S ⊆ C) {r : ℝ≥0} (hr : 0 < r)
    (hcover : Metric.IsCover r C S) (a b : S) :
    Relation.ReflTransGen (fun p q : S => edist (p : X) q < (4 * r : ℝ≥0)) a b := by
  classical
  let R : S → S → Prop := fun p q => edist (p : X) q < (4 * r : ℝ≥0)
  let U : Set X := ⋃ p : S, ⋃ (_ : Relation.ReflTransGen R a p), Metric.eball p (2 * r : ℝ≥0)
  let V : Set X := ⋃ p : S, ⋃ (_ : ¬ Relation.ReflTransGen R a p), Metric.eball p (2 * r : ℝ≥0)
  have hU : IsOpen U := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_eball
  have hV : IsOpen V := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_eball
  have hc : C ⊆ U ∪ V := by
    intro x hx
    obtain ⟨p, hpS, hxp⟩ := hcover hx
    change edist x p ≤ (r : ℝ≥0∞) at hxp
    let q : S := ⟨p, hpS⟩
    have hball : x ∈ Metric.eball (q : X) (2 * r : ℝ≥0) := by
      change edist x p < (2 * r : ℝ≥0)
      have htwice : r < 2 * r := (lt_mul_iff_one_lt_left hr).mpr (by norm_num)
      exact hxp.trans_lt (by exact_mod_cast htwice)
    by_cases hq : Relation.ReflTransGen R a q
    · exact Or.inl (mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨hq, hball⟩⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨hq, hball⟩⟩)
  by_contra hab
  have ha : (C ∩ U).Nonempty := by
    refine ⟨a, hSC a.property, mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨.refl, ?_⟩⟩⟩
    exact Metric.mem_eball_self (by positivity)
  have hb : (C ∩ V).Nonempty := by
    refine ⟨b, hSC b.property, mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨hab, ?_⟩⟩⟩
    exact Metric.mem_eball_self (by positivity)
  obtain ⟨x, _, hxU, hxV⟩ := hC U V hU hV hc ha hb
  obtain ⟨p, hp⟩ := mem_iUnion.mp hxU
  obtain ⟨hpR, hxp⟩ := mem_iUnion.mp hp
  obtain ⟨q, hq⟩ := mem_iUnion.mp hxV
  obtain ⟨hqR, hxq⟩ := mem_iUnion.mp hq
  apply hqR
  apply hpR.tail
  change edist (p : X) q < (4 * r : ℝ≥0)
  have hpdist : edist x (p : X) < (2 * r : ℝ≥0) := hxp
  have hqdist : edist x (q : X) < (2 * r : ℝ≥0) := hxq
  calc
    edist (p : X) q ≤ edist (p : X) x + edist x q := edist_triangle _ _ _
    _ < (2 * r : ℝ≥0) + (2 * r : ℝ≥0) := by
      rw [edist_comm (p : X) x]
      exact ENNReal.add_lt_add hpdist hqdist
    _ = (4 * r : ℝ≥0) := by norm_cast; ring

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/MetricSpace/SeparatedCover.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/FiniteSelection.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Manifold
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

private theorem mem_unit_slab_of_edist_le
    {M : Type*} [EMetricSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
    (g : SmoothRiemannianMetric I3 M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    {eps : ℝ} {p x : M} (nk : SpatialNeck g eps p) {r : ℝ≥0}
    (hdist : edist p x ≤ r)
    (hsmall : Real.sqrt (metricScalarAt g p) * (r : ℝ) < 1 / 2) :
    x ∈ nk.map '' (univ ×ˢ Icc (-1 : ℝ) 1) := by
  apply nk.ball_subset_closed_slab (by norm_num : (0 : ℝ) < 1)
    ((one_lt_inv₀ nk.eps_pos).mpr (nk.eps_small.trans (by norm_num)))
  change riemannianEDistOf (scaleMetric (metricScalarAt g p) nk.Q_pos g) p x <
    ENNReal.ofReal (1 / 2 : ℝ)
  rw [DifferentialGeometry.edistOf_scale, ← hmetric p x]
  calc
    ENNReal.ofReal (Real.sqrt (metricScalarAt g p)) * edist p x ≤
        ENNReal.ofReal (Real.sqrt (metricScalarAt g p)) * (r : ℝ≥0∞) :=
      mul_le_mul' le_rfl hdist
    _ = ENNReal.ofReal (Real.sqrt (metricScalarAt g p) * (r : ℝ)) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    _ < ENNReal.ofReal (1 / 2 : ℝ) :=
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hsmall

private theorem exists_finite_connected_spatial_neck_cover_containing_of_scale_bound
    {M : Type*} [EMetricSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
    (g : SmoothRiemannianMetric I3 M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    {C A : Set M} (hC : IsCompact C) (hconn : IsPreconnected C)
    (hA : A.Finite) (hAC : A ⊆ C)
    {eps : ℝ} (neck : ∀ p ∈ C, SpatialNeck g eps p)
    {r : ℝ≥0} (hr : 0 < r) (hsep : Metric.IsSeparated r A)
    (hscale : ∀ p ∈ C, Real.sqrt (metricScalarAt g p) * (4 * (r : ℝ)) < 1 / 2) :
    ∃ S : Set M, ∃ hSC : S ⊆ C, A ⊆ S ∧ S.Finite ∧
      Metric.IsSeparated r S ∧
      (∀ x ∈ C, ∃ p : M, ∃ hp : p ∈ S,
        x ∈ (neck p (hSC hp)).map '' (univ ×ˢ Icc (-1 : ℝ) 1)) ∧
      ∀ a b : S, Relation.ReflTransGen
        (fun p q : S =>
          (p : M) ∈ (neck q (hSC q.property)).map '' (univ ×ˢ Icc (-1 : ℝ) 1) ∧
          (q : M) ∈ (neck p (hSC p.property)).map '' (univ ×ˢ Icc (-1 : ℝ) 1)) a b := by
  obtain ⟨S, hAS, hSC, hfinite, hseparated, hcover⟩ :=
    DifferentialGeometry.Topology.exists_finite_separated_cover_containing
      hC.totallyBounded hA hAC hr hsep
  have hsmall (p : M) (hp : p ∈ C) :
      Real.sqrt (metricScalarAt g p) * (r : ℝ) < 1 / 2 :=
    (mul_le_mul_of_nonneg_left (by nlinarith [NNReal.coe_nonneg r] : (r : ℝ) ≤ 4 * (r : ℝ))
      (Real.sqrt_nonneg _)).trans_lt (hscale p hp)
  refine ⟨S, hSC, hAS, hfinite, hseparated, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, hp, hdist⟩ := hcover hx
    change edist x p ≤ (r : ℝ≥0∞) at hdist
    refine ⟨p, hp, mem_unit_slab_of_edist_le g hmetric (neck p (hSC hp))
      (by simpa only [edist_comm] using hdist) (hsmall p (hSC hp))⟩
  · intro a b
    apply Relation.ReflTransGen.mono
      (r := fun p q : S => edist (p : M) q < (4 * r : ℝ≥0))
      (fun p q hpq => ?_) a b
      (DifferentialGeometry.Topology.reflTransGen_edist_lt_of_isPreconnected_isCover
        hconn hSC hr hcover a b)
    have hp (q : S) : Real.sqrt (metricScalarAt g q) * ((4 * r : ℝ≥0) : ℝ) < 1 / 2 :=
      by simpa only [NNReal.coe_mul, NNReal.coe_ofNat] using hscale q (hSC q.property)
    exact ⟨mem_unit_slab_of_edist_le g hmetric (neck q (hSC q.property))
        (by simpa only [edist_comm] using hpq.le) (hp q),
      mem_unit_slab_of_edist_le g hmetric (neck p (hSC p.property)) hpq.le (hp p)⟩

private theorem exists_finite_connected_spatial_neck_cover_containing_of_edist_eq
    {M : Type*} [EMetricSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
    (g : SmoothRiemannianMetric I3 M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    {C A : Set M} (hC : IsCompact C) (hconn : IsPreconnected C)
    (hA : A.Finite) (hAC : A ⊆ C)
    {eps : ℝ} (neck : ∀ p ∈ C, SpatialNeck g eps p) :
    ∃ r : ℝ≥0, 0 < r ∧ ∃ S : Set M, ∃ hSC : S ⊆ C,
      A ⊆ S ∧ S.Finite ∧ Metric.IsSeparated r S ∧
      (∀ x ∈ C, ∃ p : M, ∃ hp : p ∈ S,
        x ∈ (neck p (hSC hp)).map '' (univ ×ˢ Icc (-1 : ℝ) 1)) ∧
      ∀ a b : S, Relation.ReflTransGen
        (fun p q : S =>
          (p : M) ∈ (neck q (hSC q.property)).map '' (univ ×ˢ Icc (-1 : ℝ) 1) ∧
          (q : M) ∈ (neck p (hSC p.property)).map '' (univ ×ˢ Icc (-1 : ℝ) 1)) a b := by
  obtain ⟨s, hs, hsep⟩ := DifferentialGeometry.Topology.exists_pos_isSeparated_of_finite hA
  have hc : Continuous (fun p : M => Real.sqrt (metricScalarAt g p)) :=
    Real.continuous_sqrt.comp (metricScalar_smooth g).continuous
  obtain ⟨B, hB⟩ := hC.bddAbove_image hc.continuousOn
  let b : ℝ := max 1 B
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let t : ℝ≥0 := ⟨1 / (16 * b), by positivity⟩
  let r : ℝ≥0 := min s t
  have ht : 0 < t := by change (0 : ℝ) < 1 / (16 * b); positivity
  have hr : 0 < r := lt_min hs ht
  have hrs : r ≤ s := min_le_left _ _
  have hrt : (r : ℝ) ≤ 1 / (16 * b) := by
    exact_mod_cast (min_le_right s t)
  have hscale (p : M) (hp : p ∈ C) :
      Real.sqrt (metricScalarAt g p) * (4 * (r : ℝ)) < 1 / 2 := by
    have hpB : Real.sqrt (metricScalarAt g p) ≤ b :=
      (hB ⟨p, hp, rfl⟩).trans (le_max_right _ _)
    have hprod : (r : ℝ) * (16 * b) ≤ 1 :=
      (le_div_iff₀ (by positivity : 0 < 16 * b)).mp hrt
    have hmul := mul_le_mul_of_nonneg_right hpB (NNReal.coe_nonneg r)
    nlinarith
  exact ⟨r, hr, exists_finite_connected_spatial_neck_cover_containing_of_scale_bound
    g hmetric hC hconn hA hAC neck hr (hsep.anti (by exact_mod_cast hrs)) hscale⟩

open scoped Bundle in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_finite_connected_spatial_neck_cover_containing
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold I3 ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric I3 M)
    {C A : Set M} (hC : IsCompact C) (hconn : IsPreconnected C)
    (hA : A.Finite) (hAC : A ⊆ C)
    {eps : ℝ} (neck : ∀ p ∈ C, SpatialNeck g eps p) :
    ∃ r : ℝ≥0, 0 < r ∧ ∃ S : Set M, ∃ hSC : S ⊆ C,
      A ⊆ S ∧ S.Finite ∧
      S.Pairwise (fun p q => (r : ℝ≥0∞) < riemannianEDistOf g p q) ∧
      (∀ x ∈ C, ∃ p : M, ∃ hp : p ∈ S,
        x ∈ (neck p (hSC hp)).map '' (univ ×ˢ Icc (-1 : ℝ) 1)) ∧
      ∀ a b : S, Relation.ReflTransGen
        (fun p q : S =>
          (p : M) ∈ (neck q (hSC q.property)).map '' (univ ×ˢ Icc (-1 : ℝ) 1) ∧
          (q : M) ∈ (neck p (hSC p.property)).map '' (univ ×ˢ Icc (-1 : ℝ) 1)) a b := by
  let : IsManifold I3 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace ThreeSpace M
  let : T3Space M := inferInstance
  let : Bundle.RiemannianBundle (fun x : M => TangentSpace I3 x) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle ThreeSpace (fun x : M => TangentSpace I3 x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I3 M
  exact exists_finite_connected_spatial_neck_cover_containing_of_edist_eq g (fun _ _ => rfl)
    hC hconn hA hAC neck

theorem exists_spatial_neck_chain_with_disjoint_nonadjacent_slabs
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold I3 ∞ M]
    (g : SmoothRiemannianMetric I3 M)
    {C : Set M} (hC : IsPreconnected C)
    {eps : ℝ} (neck : ∀ p ∈ C, SpatialNeck g eps p) (a b : C) :
    ∃ n : ℕ, ∃ p : Fin (n + 1) → C,
      p 0 = a ∧ p (Fin.last n) = b ∧ Function.Injective p ∧
      (∀ i : Fin n,
        ((neck (p i.castSucc) (p i.castSucc).property).map '' (univ ×ˢ Icc (-1 : ℝ) 1) ∩
          (neck (p i.succ) (p i.succ).property).map '' (univ ×ˢ Icc (-1 : ℝ) 1)).Nonempty) ∧
      ∀ i j : Fin (n + 1), i.val + 1 < j.val →
        Disjoint ((neck (p i) (p i).property).map '' (univ ×ˢ Icc (-1 : ℝ) 1))
          ((neck (p j) (p j).property).map '' (univ ×ˢ Icc (-1 : ℝ) 1)) := by
  let U : C → Set M := fun p => (neck p p.property).map '' (univ ×ˢ Ioo (-1 : ℝ) 1)
  let T : C → Set M := fun p => (neck p p.property).map '' (univ ×ˢ Icc (-1 : ℝ) 1)
  have hUT (p : C) : U p ⊆ T p := image_mono (prod_mono_right Ioo_subset_Icc_self)
  have hopen (p : C) : IsOpen (U p) := by
    have hlen : (1 : ℝ) < eps⁻¹ :=
      (one_lt_inv₀ (neck p p.property).eps_pos).mpr
        ((neck p p.property).eps_small.trans (by norm_num))
    apply (neck p p.property).map.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (isOpen_univ.prod isOpen_Ioo)
    intro y hy
    exact (neck p p.property).domain ⟨hy.1,
      (neg_lt_neg hlen).trans hy.2.1, hy.2.2.trans hlen⟩
  have hcenter (p : C) : (p : M) ∈ U p :=
    ⟨((neck p p.property).center, 0), ⟨mem_univ _, by norm_num⟩,
      (neck p p.property).center_eq⟩
  let V : C → Set C := fun p => Subtype.val ⁻¹' U p
  have hV : ⋃ p, V p = univ := by
    apply eq_univ_of_forall
    intro p
    exact mem_iUnion.mpr ⟨p, hcenter p⟩
  let : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp hC
  have hconn : IsPreconnected (⋃ p, V p) := hV.symm ▸ isPreconnected_univ
  have hpath := (hconn.transGen_of_iUnion
    (fun p => (hopen p).preimage continuous_subtype_val) a b
    ⟨a, hcenter a⟩ ⟨b, hcenter b⟩).to_reflTransGen
  have hclosedPath : Relation.ReflTransGen (fun p q : C => (T p ∩ T q).Nonempty) a b := by
    apply Relation.ReflTransGen.mono (fun p q hpq => ?_) a b hpath
    obtain ⟨x, hx, hy⟩ := hpq
    exact ⟨x, hUT p hx, hUT q hy⟩
  exact
    DifferentialGeometry.Topology.exists_chain_with_disjoint_nonadjacent_of_intersection_reachable
      T hclosedPath

universe u

theorem exists_spatial_neck_chain_with_controlled_overlaps :
    ∃ eta : ℝ, 0 < eta ∧ eta < 1 / 200000 ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M]
          (g : SmoothRiemannianMetric I3 M) (C : Set M), IsPreconnected C →
          ∀ (neck : ∀ p ∈ C, SpatialNeck g eps p) (a b : C),
          ∃ n : ℕ, ∃ p : Fin (n + 1) → C,
            p 0 = a ∧ p (Fin.last n) = b ∧ Function.Injective p ∧
            (∀ i j : Fin (n + 1), i.val + 1 < j.val →
              Disjoint ((neck (p i) (p i).property).map '' (univ ×ˢ Icc (-1 : ℝ) 1))
                ((neck (p j) (p j).property).map '' (univ ×ˢ Icc (-1 : ℝ) 1))) ∧
            ∀ j : Fin n,
              let nk₀ := neck (p j.castSucc) (p j.castSucc).property
              let nk₁ := neck (p j.succ) (p j.succ).property
              let S := nk₀.map '' (univ ×ˢ Icc (-1 : ℝ) 1) ∪
                nk₁.map '' (univ ×ˢ Icc (-1 : ℝ) 1)
              (nk₀.map '' (univ ×ˢ Icc (-1 : ℝ) 1) ∩
                nk₁.map '' (univ ×ˢ Icc (-1 : ℝ) 1)).Nonempty ∧
              IsCompact S ∧ IsConnected S ∧
              S ⊆ nk₀.map '' (univ ×ˢ Ioo (-eps⁻¹ + 1) (eps⁻¹ - 1)) ∧
              S ⊆ nk₁.map '' (univ ×ˢ Ioo (-eps⁻¹ + 1) (eps⁻¹ - 1)) ∧
              ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ S,
                Real.sqrt (g.inner x
                  (Geometry.Operator.gradFun g nk₀.cylindricalChart.axial x -
                    σ • Geometry.Operator.gradFun g nk₁.cylindricalChart.axial x)
                  (Geometry.Operator.gradFun g nk₀.cylindricalChart.axial x -
                    σ • Geometry.Operator.gradFun g nk₁.cylindricalChart.axial x)) ≤
                369424 * eps := by
  obtain ⟨eta, heta, hsmall, hoverlap⟩ := exists_spatial_neck_intersection_tolerance.{u}
  refine ⟨eta, heta, hsmall, ?_⟩
  intro eps heps M _ _ _ _ g C hC neck a b
  obtain ⟨n, p, hfirst, hlast, hinj, hmeet, hdisj⟩ :=
    exists_spatial_neck_chain_with_disjoint_nonadjacent_slabs g hC neck a b
  refine ⟨n, p, hfirst, hlast, hinj, hdisj, ?_⟩
  intro j
  exact ⟨hmeet j, hoverlap eps heps M g (p j.castSucc) (p j.succ)
    (neck (p j.castSucc) (p j.castSucc).property)
    (neck (p j.succ) (p j.succ).property) (hmeet j)⟩

theorem exists_spatial_neck_chain_with_ordered_overlap_bands :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M]
          (g : SmoothRiemannianMetric I3 M) (C : Set M), IsPreconnected C →
          ∀ (neck : ∀ p ∈ C, SpatialNeck g eps p) (a b : C),
          ∃ n : ℕ, ∃ p : Fin (n + 1) → C,
            p 0 = a ∧ p (Fin.last n) = b ∧ Function.Injective p ∧
            (∀ i j : Fin (n + 1), i.val + 1 < j.val →
              Disjoint ((neck (p i) (p i).property).map '' (univ ×ˢ Icc (-1 : ℝ) 1))
                ((neck (p j) (p j).property).map '' (univ ×ˢ Icc (-1 : ℝ) 1))) ∧
            ∀ j : Fin n,
              let nk₀ := neck (p j.castSucc) (p j.castSucc).property
              let nk₁ := neck (p j.succ) (p j.succ).property
              let S := nk₀.map '' (univ ×ˢ Icc (-1 : ℝ) 1) ∪
                nk₁.map '' (univ ×ˢ Icc (-1 : ℝ) 1)
              S ⊆ nk₀.map '' (univ ×ˢ Ioo (-eps⁻¹ + 1) (eps⁻¹ - 1)) ∧
              S ⊆ nk₁.map '' (univ ×ˢ Ioo (-eps⁻¹ + 1) (eps⁻¹ - 1)) ∧
              ∃ z : M, z ∈ nk₀.map '' (univ ×ˢ Icc (-1 : ℝ) 1) ∧
                z ∈ nk₁.map '' (univ ×ˢ Icc (-1 : ℝ) 1) ∧
                ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
                  let c := nk₀.cylindricalChart.axial z - σ * nk₁.cylindricalChart.axial z
                  let ψ := fun x : Sphere 2 × Icc (-1 : ℝ) 1 =>
                    nk₁.map.symm (nk₀.map (x.1, (x.2 : ℝ)))
                  let e := fun x => ((ψ x).1,
                    σ * ((Real.sqrt (metricScalarAt g (p j.succ)))⁻¹ * (ψ x).2) + c)
                  ∃ h : C(Sphere 2 × Icc (-1 : ℝ) 1, ℝ),
                    (∀ x, e x = ((e x).1, h ((e x).1, x.2))) ∧
                    (∀ q, StrictMono (fun t => h (q, t))) ∧
                    range e = {y | h (y.1, ⟨-1, le_rfl, by norm_num⟩) ≤ y.2 ∧
                      y.2 ≤ h (y.1, ⟨1, by norm_num, le_rfl⟩)} ∧
                    ∀ s t : Icc (-1 : ℝ) 1,
                      e '' ((univ : Set (Sphere 2)) ×ˢ Icc s t) =
                        {y | h (y.1, s) ≤ y.2 ∧ y.2 ≤ h (y.1, t)} := by
  obtain ⟨eta, heta, hband⟩ := exists_spatial_neck_ordered_overlap_tolerance.{u}
  refine ⟨eta, heta, ?_⟩
  intro eps heps M _ _ _ _ g C hC neck a b
  obtain ⟨n, p, hfirst, hlast, hinj, hmeet, hdisj⟩ :=
    exists_spatial_neck_chain_with_disjoint_nonadjacent_slabs g hC neck a b
  refine ⟨n, p, hfirst, hlast, hinj, hdisj, ?_⟩
  intro j
  obtain ⟨z, hz₀, hz₁⟩ := hmeet j
  obtain ⟨hsub₀, hsub₁, hordered⟩ := hband eps heps M g (p j.castSucc) (p j.succ)
    (neck (p j.castSucc) (p j.castSucc).property)
    (neck (p j.succ) (p j.succ).property) z hz₀ hz₁
  exact ⟨hsub₀, hsub₁, z, hz₀, hz₁, hordered⟩

theorem exists_spatial_neck_chain_with_ordered_neighbor_slabs :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M]
          (g : SmoothRiemannianMetric I3 M) (C : Set M), IsPreconnected C →
          ∀ (neck : ∀ p ∈ C, SpatialNeck g eps p) (a b : C),
          ∃ n : ℕ, ∃ p : Fin (n + 1) → C,
            p 0 = a ∧ p (Fin.last n) = b ∧ Function.Injective p ∧
            (∀ j : Fin n,
              ((neck (p j.castSucc) (p j.castSucc).property).map '' (univ ×ˢ Icc (-1 : ℝ) 1) ∩
                (neck (p j.succ) (p j.succ).property).map '' (univ ×ˢ Icc (-1 : ℝ) 1)).Nonempty) ∧
            (∀ i j : Fin (n + 1), i.val + 1 < j.val →
              Disjoint ((neck (p i) (p i).property).map '' (univ ×ˢ Icc (-1 : ℝ) 1))
                ((neck (p j) (p j).property).map '' (univ ×ˢ Icc (-1 : ℝ) 1))) ∧
            ∀ i j k : Fin (n + 1), i.val + 1 = j.val → j.val + 1 = k.val →
              let ni := neck (p i) (p i).property
              let nj := neck (p j) (p j).property
              let nk := neck (p k) (p k).property
              ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
                ∀ x ∈ ni.map '' (univ ×ˢ Icc (-1 : ℝ) 1),
                  ∀ y ∈ nk.map '' (univ ×ˢ Icc (-1 : ℝ) 1),
                    (nj.map.symm x).1 = (nj.map.symm y).1 →
                    σ * (nj.map.symm x).2 < σ * (nj.map.symm y).2 := by
  obtain ⟨eta, heta, horder⟩ := exists_spatial_neck_triple_order_tolerance.{u}
  refine ⟨eta, heta, ?_⟩
  intro eps heps M _ _ _ _ g C hC neck a b
  obtain ⟨n, p, hfirst, hlast, hinj, hmeet, hdisj⟩ :=
    exists_spatial_neck_chain_with_disjoint_nonadjacent_slabs g hC neck a b
  refine ⟨n, p, hfirst, hlast, hinj, hmeet, hdisj, ?_⟩
  intro i j k hij hjk
  have hi : i.val < n := by omega
  have hj : j.val < n := by omega
  let i' : Fin n := ⟨i.val, hi⟩
  let j' : Fin n := ⟨j.val, hj⟩
  have hi₀ : i'.castSucc = i := Fin.ext rfl
  have hi₁ : i'.succ = j := Fin.ext hij
  have hj₀ : j'.castSucc = j := Fin.ext rfl
  have hj₁ : j'.succ = k := Fin.ext hjk
  have hleft := hmeet i'
  rw [hi₀, hi₁] at hleft
  have hright := hmeet j'
  rw [hj₀, hj₁, inter_comm] at hright
  exact horder eps heps M g (p i) (p j) (p k)
    (neck (p i) (p i).property) (neck (p j) (p j).property) (neck (p k) (p k).property)
    hleft hright (hdisj i k (by omega))

theorem exists_spatial_neck_chain_with_shared_collars :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M]
          (g : SmoothRiemannianMetric I3 M) (C : Set M), IsPreconnected C →
          ∀ (neck : ∀ p ∈ C, SpatialNeck g eps p) (a b : C),
          ∃ n : ℕ, ∃ p : Fin (n + 1) → C,
            p 0 = a ∧ p (Fin.last n) = b ∧ Function.Injective p ∧
            (∀ i j : Fin (n + 1), i.val + 1 < j.val →
              Disjoint ((neck (p i) (p i).property).map '' (univ ×ˢ Icc (-1 : ℝ) 1))
                ((neck (p j) (p j).property).map '' (univ ×ˢ Icc (-1 : ℝ) 1))) ∧
            ∀ j : Fin n,
              let nk₀ := neck (p j.castSucc) (p j.castSucc).property
              let nk₁ := neck (p j.succ) (p j.succ).property
              ∃ c : DifferentialGeometry.Topology.SmoothTwoSidedCollar I2 I3
                  (fun q : Sphere 2 => nk₀.map (q, 0)),
                c.radius < 1 ∧
                (∀ x : Sphere 2 × DifferentialGeometry.Topology.symmetricOpenInterval c.radius,
                  c.toFun x = nk₀.map (x.1, (x.2 : ℝ))) ∧
                range c.toFun ⊆ nk₀.map '' (univ ×ˢ Ioo (-1 : ℝ) 1) ∧
                range c.toFun ⊆ nk₁.map '' (univ ×ˢ Ioo (-eps⁻¹ + 1) (eps⁻¹ - 1)) ∧
                ∀ k : Fin (n + 1), (j.val + 1 < k.val ∨ k.val + 1 < j.val) →
                  Disjoint (range c.toFun)
                    ((neck (p k) (p k).property).map '' (univ ×ˢ Icc (-1 : ℝ) 1)) := by
  obtain ⟨eta, heta, hcollar⟩ := exists_spatial_neck_shared_collar_tolerance.{u}
  refine ⟨eta, heta, ?_⟩
  intro eps heps M _ _ _ _ g C hC neck a b
  obtain ⟨n, p, hfirst, hlast, hinj, hmeet, hdisj⟩ :=
    exists_spatial_neck_chain_with_disjoint_nonadjacent_slabs g hC neck a b
  refine ⟨n, p, hfirst, hlast, hinj, hdisj, ?_⟩
  intro j
  obtain ⟨c, hcr, heq, hsource, htarget⟩ := hcollar eps heps M g
    (p j.castSucc) (p j.succ) (neck (p j.castSucc) (p j.castSucc).property)
    (neck (p j.succ) (p j.succ).property) (hmeet j) 0 (by norm_num)
  refine ⟨c, by simpa only [zero_add, sub_zero, min_self] using hcr,
    (fun x => by simpa only [zero_add] using heq x), hsource, htarget, ?_⟩
  intro k hk
  have hsub := hsource.trans (image_mono (prod_mono_right Ioo_subset_Icc_self))
  rcases hk with hk | hk
  · exact (hdisj j.castSucc k hk).mono_left hsub
  · exact (hdisj k j.castSucc hk).symm.mono_left hsub


section

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
  {g : SmoothRiemannianMetric I3 M} {eps : ℝ}

private theorem SpatialNeck.scalar_le_twice_of_intersect_unit_slabs
    {x y : M} (nx : SpatialNeck g eps x) (ny : SpatialNeck g eps y) (heps : eps ≤ 1 / 20000)
    (hmeet : (nx.map '' (univ ×ˢ Icc (-1 : ℝ) 1) ∩ ny.map '' (univ ×ˢ Icc (-1 : ℝ) 1)).Nonempty) :
    metricScalarAt g y ≤ 2 * metricScalarAt g x := by
  obtain ⟨z, hzx, hzy⟩ := hmeet
  have hwindow : (univ : Set (Sphere 2)) ×ˢ Icc (-1 : ℝ) 1 ⊆ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ := by
    have hinv : (1 : ℝ) < eps⁻¹ := (one_lt_inv₀ nx.eps_pos).mpr (by linarith)
    intro p hp
    exact ⟨hp.1, by constructor <;> linarith [hp.2.1, hp.2.2]⟩
  have hx := (nx.scalar_bounds_on_image_window ((image_mono hwindow) hzx)).2
  have hy := (ny.scalar_bounds_on_image_window ((image_mono hwindow) hzy)).1
  have hposx := nx.Q_pos
  have hposy := ny.Q_pos
  nlinarith

private theorem scalar_le_pow_two_of_neck_chain
    {n : ℕ} (p : Fin (n + 1) → M) (neck : ∀ j, SpatialNeck g eps (p j))
    (heps : eps ≤ 1 / 20000)
    (hmeet : ∀ j : Fin n,
      ((neck j.castSucc).map '' (univ ×ˢ Icc (-1 : ℝ) 1) ∩
        (neck j.succ).map '' (univ ×ˢ Icc (-1 : ℝ) 1)).Nonempty) :
    metricScalarAt g (p (Fin.last n)) ≤ (2 : ℝ) ^ n * metricScalarAt g (p 0) := by
  have hb (j : Fin (n + 1)) : metricScalarAt g (p j) ≤ (2 : ℝ) ^ j.val * metricScalarAt g (p 0) := by
    induction j using Fin.induction with
    | zero => simp
    | succ j ih =>
      have hs := (neck j.castSucc).scalar_le_twice_of_intersect_unit_slabs (neck j.succ) heps (hmeet j)
      calc
        metricScalarAt g (p j.succ) ≤ 2 * metricScalarAt g (p j.castSucc) := hs
        _ ≤ 2 * ((2 : ℝ) ^ j.val * metricScalarAt g (p 0)) := by
          exact mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (2 : ℝ) ^ j.succ.val * metricScalarAt g (p 0) := by
          rw [Fin.val_succ, pow_succ]
          ring
  exact hb (Fin.last n)


theorem exists_long_spatial_neck_chain_of_scalar_ratio
    {C : Set M} (hC : IsPreconnected C)
    (neck : ∀ p ∈ C, SpatialNeck g eps p) (heps : eps ≤ 1 / 20000)
    (a b : C) (N : ℕ)
    (hratio : (2 : ℝ) ^ N * metricScalarAt g a ≤ metricScalarAt g b) :
    ∃ n : ℕ, N ≤ n ∧ ∃ p : Fin (n + 1) → C,
      p 0 = a ∧ p (Fin.last n) = b ∧ Function.Injective p ∧
      (∀ i : Fin n,
        ((neck (p i.castSucc) (p i.castSucc).property).map '' (univ ×ˢ Icc (-1 : ℝ) 1) ∩
          (neck (p i.succ) (p i.succ).property).map '' (univ ×ˢ Icc (-1 : ℝ) 1)).Nonempty) ∧
      ∀ i j : Fin (n + 1), i.val + 1 < j.val →
        Disjoint ((neck (p i) (p i).property).map '' (univ ×ˢ Icc (-1 : ℝ) 1))
          ((neck (p j) (p j).property).map '' (univ ×ˢ Icc (-1 : ℝ) 1)) := by
  obtain ⟨n, p, hp0, hpn, hinj, hmeet, hdisj⟩ :=
    exists_spatial_neck_chain_with_disjoint_nonadjacent_slabs g hC neck a b
  have hscale := scalar_le_pow_two_of_neck_chain
    (fun j => (p j).val) (fun j => neck (p j) (p j).property) heps hmeet
  rw [hp0, hpn] at hscale
  have hN : N ≤ n := by
    by_contra hn
    have hpow : (2 : ℝ) ^ n < (2 : ℝ) ^ N := pow_lt_pow_right₀ (by norm_num) (lt_of_not_ge hn)
    have hQ := (neck a a.property).Q_pos
    have hmul := mul_lt_mul_of_pos_right hpow hQ
    exact (not_lt_of_ge (hratio.trans hscale)) hmul
  exact ⟨n, hN, p, hp0, hpn, hinj, hmeet, hdisj⟩


end

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/FiniteSelection.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/SpatialIsotopy.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology


universe u

theorem exists_spatial_neck_center_graph_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M]
          (g : SmoothRiemannianMetric I3 M) (p₀ p₁ : M)
          (nk₀ : SpatialNeck g eps p₀) (nk₁ : SpatialNeck g eps p₁),
          (nk₀.map '' (univ ×ˢ Icc (-1 : ℝ) 1) ∩
            nk₁.map '' (univ ×ˢ Icc (-1 : ℝ) 1)).Nonempty →
          ∃ (η : Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2) (h : Sphere 2 → ℝ),
            ContMDiff I2 𝓘(ℝ) ∞ h ∧
            (∀ q, (q, h q) ∈ univ ×ˢ Ioo (-eps⁻¹ + 1) (eps⁻¹ - 1)) ∧
            ∀ q, nk₁.map (q, h q) = nk₀.map (η q, 0) := by
  obtain ⟨eta₀, C, heta₀, _, hC, hvalue⟩ := exists_spatial_neck_anchored_overlap_estimates.{u}
  obtain ⟨eta₁, heta₁, _, hoverlap⟩ := exists_spatial_neck_intersection_tolerance.{u}
  let eta := min eta₀ (min eta₁ (1 / (4 * 369424)))
  have heta : 0 < eta := by dsimp only [eta]; positivity
  refine ⟨eta, heta, ?_⟩
  intro eps heps M _ _ _ _ g p₀ p₁ nk₀ nk₁ hmeet
  have heps₀ : eps ≤ eta₀ := heps.trans (min_le_left _ _)
  have heps₁ : eps ≤ eta₁ := heps.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hepsG : eps ≤ 1 / (4 * 369424) :=
    heps.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨z, hz₀, hz₁⟩ := hmeet
  obtain ⟨σ, hσ, hest⟩ := hvalue eps heps₀ M g p₀ p₁ nk₀ nk₁ z hz₀ hz₁
  obtain ⟨_, _, _, hsub₁, _⟩ := hoverlap eps heps₁ M g p₀ p₁ nk₀ nk₁ ⟨z, hz₀, hz₁⟩
  let c := nk₀.cylindricalChart.axial z - σ * nk₁.cylindricalChart.axial z
  have hunit : (1 : ℝ) < eps⁻¹ :=
    (one_lt_inv₀ nk₀.eps_pos).mpr (nk₀.eps_small.trans (by norm_num))
  have hsection (q : Sphere 2) : (q, (0 : ℝ)) ∈ nk₀.cylindricalChart.domain :=
    ⟨mem_univ _, by constructor <;> linarith⟩
  have htarget (q : Sphere 2) :
      (nk₀.cylindricalChart.chart ⟨(q, (0 : ℝ)), hsection q⟩ : M) ∈
        nk₁.cylindricalChart.target := by
    have hh := hsub₁ (Or.inl ⟨(q, (0 : ℝ)), ⟨mem_univ _, by norm_num⟩, rfl⟩)
    apply (image_mono (show (univ ×ˢ Ioo (-eps⁻¹ + 1) (eps⁻¹ - 1) : Set Cylinder) ⊆
        univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ from ?_)) hh
    intro y hy
    exact ⟨hy.1, by constructor <;> linarith [hy.2.1, hy.2.2]⟩
  have hroot : Real.sqrt (1 + eps) ≤ 2 := by
    apply (Real.sqrt_le_left (by norm_num)).mpr
    linarith [nk₀.eps_small]
  have hgradsmall : (369424 * eps) * Real.sqrt (1 + eps) < 1 := by
    have hn := nk₀.eps_pos
    have hg := mul_le_mul_of_nonneg_left hroot (show 0 ≤ 369424 * eps by positivity)
    nlinarith
  obtain ⟨η, h, hh, hmem, heq, _⟩ :=
    nk₀.cylindricalChart.exists_graph_of_full_cross_section_and_gradient_close
      nk₁.cylindricalChart g 0 hsection htarget eps (by linarith [nk₀.eps_small])
      nk₁.cylindricalChart_metricCloseOn (fun _ => mem_univ _) σ c (369424 * eps)
      (C * eps / Real.sqrt (metricScalarAt g p₀)) hσ hgradsmall
      (fun q => (hest _ (Or.inl ⟨(q, (0 : ℝ)), ⟨mem_univ _, by norm_num⟩, rfl⟩)).2)
      (fun q => (hest _ (Or.inl ⟨(q, (0 : ℝ)), ⟨mem_univ _, by norm_num⟩, rfl⟩)).1)
  refine ⟨η, h, hh, ?_, heq⟩
  intro q
  have himage := hsub₁ (Or.inl ⟨(η q, (0 : ℝ)), ⟨mem_univ _, by norm_num⟩, rfl⟩)
  obtain ⟨y, hy, hyeq⟩ := himage
  have hySource : y ∈ nk₁.map.source := nk₁.domain
    ⟨hy.1, by constructor <;> linarith [hy.2.1, hy.2.2]⟩
  have hqSource : (q, h q) ∈ nk₁.map.source := nk₁.domain (hmem q)
  have he : y = (q, h q) := nk₁.map.injOn hySource hqSource (hyeq.trans (heq q).symm)
  exact he ▸ hy


theorem exists_spatial_neck_center_isotopy_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M]
          (g : SmoothRiemannianMetric I3 M) (p₀ p₁ : M)
          (nk₀ : SpatialNeck g eps p₀) (nk₁ : SpatialNeck g eps p₁),
          (nk₀.map '' (univ ×ˢ Icc (-1 : ℝ) 1) ∩
            nk₁.map '' (univ ×ˢ Icc (-1 : ℝ) 1)).Nonempty →
          ∃ (η : Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2) (h : Sphere 2 → ℝ),
            ContMDiff I2 𝓘(ℝ) ∞ h ∧
            let H := fun x : ℝ × Sphere 2 => nk₁.map (x.2, (1 - x.1) * h x.2)
            ContMDiffOn (𝓘(ℝ).prod I2) I3 ∞ H (Icc (0 : ℝ) 1 ×ˢ univ) ∧
            (∀ q, H (0, q) = nk₀.map (η q, 0)) ∧
            (∀ q, H (1, q) = nk₁.map (q, 0)) ∧
            (∀ s ∈ Icc (0 : ℝ) 1, _root_.Topology.IsEmbedding (fun q => H (s, q))) ∧
            (∀ s ∈ Icc (0 : ℝ) 1, ∀ q,
              Function.Injective (mfderiv I2 I3 (fun q => H (s, q)) q)) ∧
            ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ univ,
              H x ∈ nk₁.map '' (univ ×ˢ Ioo (-eps⁻¹ + 1) (eps⁻¹ - 1)) := by
  obtain ⟨eta, heta, hgraph⟩ := exists_spatial_neck_center_graph_tolerance.{u}
  refine ⟨eta, heta, ?_⟩
  intro eps heps M _ _ _ _ g p₀ p₁ nk₀ nk₁ hmeet
  obtain ⟨η, h, hh, hmem, heq⟩ := hgraph eps heps M g p₀ p₁ nk₀ nk₁ hmeet
  have hlen : (1 : ℝ) < eps⁻¹ :=
    (one_lt_inv₀ nk₁.eps_pos).mpr (nk₁.eps_small.trans (by norm_num))
  have hzero : (0 : ℝ) ∈ Ioo (-eps⁻¹ + 1) (eps⁻¹ - 1) := by
    constructor <;> linarith
  have hinside (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (q : Sphere 2) :
      (q, (1 - s) * h q) ∈ univ ×ˢ Ioo (-eps⁻¹ + 1) (eps⁻¹ - 1) := by
    refine ⟨mem_univ _, ?_⟩
    have hc := (convex_Ioo (-eps⁻¹ + 1) (eps⁻¹ - 1))
      (hmem q).2 hzero (sub_nonneg.mpr hs.2) hs.1 (by ring : (1 - s) + s = 1)
    simpa only [smul_eq_mul, mul_zero, add_zero] using hc
  have hsource (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (q : Sphere 2) :
      (q, (1 - s) * h q) ∈ nk₁.map.source := by
    have hx := hinside s hs q
    exact nk₁.domain ⟨hx.1, by constructor <;> linarith [hx.2.1, hx.2.2]⟩
  let H := fun x : ℝ × Sphere 2 => nk₁.map (x.2, (1 - x.1) * h x.2)
  have hcoordinates : ContMDiff (𝓘(ℝ).prod I2) IC ∞
      (fun x : ℝ × Sphere 2 => (x.2, (1 - x.1) * h x.2)) :=
    contMDiff_snd.prodMk ((contMDiff_const.sub contMDiff_fst).mul (hh.comp contMDiff_snd))
  have hH : ContMDiffOn (𝓘(ℝ).prod I2) I3 ∞ H (Icc (0 : ℝ) 1 ×ˢ univ) :=
    nk₁.map.contMDiffOn_toFun.comp hcoordinates.contMDiffOn (fun x hx => hsource x.1 hx.1 x.2)
  refine ⟨η, h, hh, hH, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    simpa only [H, sub_zero, one_mul] using heq q
  · intro q
    dsimp only [H]
    rw [sub_self, zero_mul]
  · intro s hs
    have hcoord : Continuous (fun q : Sphere 2 => (q, (1 - s) * h q)) :=
      continuous_id.prodMk (continuous_const.mul hh.continuous)
    have hc : Continuous (fun q => H (s, q)) :=
      nk₁.map.contMDiffOn_toFun.continuousOn.comp_continuous hcoord (hsource s hs)
    apply (hc.isClosedEmbedding ?_).isEmbedding
    intro q r heq
    have hc := nk₁.map.injOn (hsource s hs q) (hsource s hs r) heq
    exact congrArg Prod.fst hc
  · intro s hs q
    let f : Sphere 2 → Cylinder := fun q => (q, (1 - s) * h q)
    have hf : ContMDiff I2 IC ∞ f :=
      contMDiff_id.prodMk (contMDiff_const.mul hh)
    have hderiv := mfderiv_comp q
      (mdifferentiableAt_fst : MDifferentiableAt IC I2 Prod.fst (f q))
      (hf.mdifferentiable (by simp) q)
    have hcomp : Prod.fst ∘ f = id := rfl
    rw [hcomp, mfderiv_id] at hderiv
    have hinj : Function.Injective (mfderiv I2 IC f q) := by
      intro v w hvw
      have hv := DFunLike.congr_fun hderiv v
      have hw := DFunLike.congr_fun hderiv w
      change v = (mfderiv IC I2 Prod.fst (f q)) (mfderiv I2 IC f q v) at hv
      change w = (mfderiv IC I2 Prod.fst (f q)) (mfderiv I2 IC f q w) at hw
      exact hv.trans ((congrArg (mfderiv IC I2 Prod.fst (f q)) hvw).trans hw.symm)
    change Function.Injective (mfderiv I2 I3 (nk₁.map ∘ f) q)
    rw [mfderiv_comp q (nk₁.map.mdifferentiableAt (by simp) (hsource s hs q))
      (hf.mdifferentiable (by simp) q)]
    have hmd : nk₁.map.toOpenPartialHomeomorph.MDifferentiable IC I3 :=
      ⟨nk₁.map.contMDiffOn_toFun.mdifferentiableOn (by simp),
        nk₁.map.contMDiffOn_invFun.mdifferentiableOn (by simp)⟩
    exact (hmd.mfderiv_injective (hsource s hs q)).comp hinj
  · intro x hx
    exact ⟨(x.2, (1 - x.1) * h x.2), hinside x.1 hx.1 x.2, rfl⟩

private theorem SpatialNeck.continuous_center_sphere
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
    {g : SmoothRiemannianMetric I3 M} {eps : ℝ} {p : M} (nk : SpatialNeck g eps p) :
    Continuous (fun q : Sphere 2 => nk.map (q, 0)) := by
  apply nk.map.contMDiffOn_toFun.continuousOn.comp_continuous
    (continuous_id.prodMk continuous_const)
  intro q
  exact nk.domain ⟨mem_univ _, neg_lt_zero.mpr (inv_pos.mpr nk.eps_pos), inv_pos.mpr nk.eps_pos⟩


theorem exists_spatial_neck_center_homotopy_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M]
          (g : SmoothRiemannianMetric I3 M) (p₀ p₁ : M)
          (nk₀ : SpatialNeck g eps p₀) (nk₁ : SpatialNeck g eps p₁),
          (nk₀.map '' (univ ×ˢ Icc (-1 : ℝ) 1) ∩
            nk₁.map '' (univ ×ˢ Icc (-1 : ℝ) 1)).Nonempty →
          ∃ η : Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2,
            (⟨fun q => nk₀.map (η q, 0),
              nk₀.continuous_center_sphere.comp η.continuous⟩ : C(Sphere 2, M)).Homotopic
                ⟨fun q => nk₁.map (q, 0), nk₁.continuous_center_sphere⟩ := by
  obtain ⟨eta, heta, hisotopy⟩ := exists_spatial_neck_center_isotopy_tolerance.{u}
  refine ⟨eta, heta, ?_⟩
  intro eps heps M _ _ _ _ g p₀ p₁ nk₀ nk₁ hmeet
  obtain ⟨η, h, _, hH, hzero, hone, _, _, _⟩ :=
    hisotopy eps heps M g p₀ p₁ nk₀ nk₁ hmeet
  refine ⟨η, ⟨{
    toFun := fun x => nk₁.map (x.2, (1 - (x.1 : ℝ)) * h x.2)
    continuous_toFun := ?_
    map_zero_left := hzero
    map_one_left := hone }⟩⟩
  exact hH.continuousOn.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    (fun x => ⟨x.1.property, mem_univ _⟩)


private theorem SpatialNeck.center_mem_buffer
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
    {g : SmoothRiemannianMetric I3 M} {eps : ℝ} {p : M} (nk : SpatialNeck g eps p)
    (q : Sphere 2) :
    nk.map (q, 0) ∈ nk.map '' (univ ×ˢ Ioo (-eps⁻¹ + 1) (eps⁻¹ - 1)) := by
  have hlen : (1 : ℝ) < eps⁻¹ :=
    (one_lt_inv₀ nk.eps_pos).mpr (nk.eps_small.trans (by norm_num))
  exact ⟨(q, 0), ⟨mem_univ _, by constructor <;> linarith⟩, rfl⟩


set_option backward.isDefEq.respectTransparency false in
theorem exists_spatial_neck_centers_homotopic_in_region :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M]
          (g : SmoothRiemannianMetric I3 M) (C U : Set M), IsPreconnected C →
          ∀ (neck : ∀ p ∈ C, SpatialNeck g eps p),
          (∀ p (hp : p ∈ C), (neck p hp).map ''
            (univ ×ˢ Ioo (-eps⁻¹ + 1) (eps⁻¹ - 1)) ⊆ U) →
          ∀ a b : C, ∃ η : Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2,
            ∃ H : ContinuousMap.Homotopy
              (⟨fun q => (neck a a.property).map (η q, 0),
                (neck a a.property).continuous_center_sphere.comp η.continuous⟩ : C(Sphere 2, M))
              ⟨fun q => (neck b b.property).map (q, 0),
                (neck b b.property).continuous_center_sphere⟩,
              ∀ x, H x ∈ U := by
  obtain ⟨eta, heta, hiso⟩ := exists_spatial_neck_center_isotopy_tolerance.{u}
  refine ⟨eta, heta, ?_⟩
  intro eps heps M _ _ _ _ g C U hC neck hbuffer a b
  let f (p : C) : C(Sphere 2, M) :=
    ⟨fun q => (neck p p.property).map (q, 0), (neck p p.property).continuous_center_sphere⟩
  have hstep (a b : C)
      (hinter : ((neck a a.property).map '' (univ ×ˢ Icc (-1 : ℝ) 1) ∩
        (neck b b.property).map '' (univ ×ˢ Icc (-1 : ℝ) 1)).Nonempty) :
      ∃ η : Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2,
        ∃ H : ContinuousMap.Homotopy ((f a).comp ⟨η, η.continuous⟩) (f b), ∀ x, H x ∈ U := by
    obtain ⟨η, h, _, hH, hzero, hone, _, _, hmem⟩ :=
      hiso eps heps M g a b (neck a a.property) (neck b b.property) hinter
    let H : ContinuousMap.Homotopy ((f a).comp ⟨η, η.continuous⟩) (f b) := {
      toFun := fun x => (neck b b.property).map (x.2, (1 - (x.1 : ℝ)) * h x.2)
      continuous_toFun := hH.continuousOn.comp_continuous
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        (fun x => ⟨x.1.property, mem_univ _⟩)
      map_zero_left := hzero
      map_one_left := hone }
    exact ⟨η, H, fun x => hbuffer b b.property (hmem ((x.1 : ℝ), x.2) ⟨x.1.property, mem_univ _⟩)⟩
  obtain ⟨n, p, hfirst, hlast, _, hmeet, _⟩ :=
    exists_spatial_neck_chain_with_disjoint_nonadjacent_slabs g hC neck a b
  have hind (k : ℕ) (hk : k ≤ n) :
      ∃ η : Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2,
        ∃ H : ContinuousMap.Homotopy ((f (p 0)).comp ⟨η, η.continuous⟩)
          (f (p ⟨k, by omega⟩)), ∀ x, H x ∈ U := by
    induction k with
    | zero =>
      exact ⟨Diffeomorph.refl I2 (Sphere 2) ∞, ContinuousMap.Homotopy.refl (f (p 0)),
        fun x => hbuffer (p 0) (p 0).property ((neck (p 0) (p 0).property).center_mem_buffer x.2)⟩
    | succ k ih =>
      obtain ⟨η, H, hH⟩ := ih (by omega)
      let j : Fin n := ⟨k, by omega⟩
      obtain ⟨ξ, G, hG⟩ := hstep (p j.castSucc) (p j.succ) (hmeet j)
      refine ⟨ξ.trans η, (H.compContinuousMap ⟨ξ, ξ.continuous⟩).trans G, ?_⟩
      intro x
      have hx := ContinuousMap.Homotopy.trans_apply
        (H.compContinuousMap (⟨ξ, ξ.continuous⟩ : C(Sphere 2, Sphere 2))) G x
      rw [hx]
      split_ifs
      · exact hH _
      · exact hG _
  obtain ⟨η, H, hH⟩ := hind n le_rfl
  have heq : (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext rfl
  let HH := H.cast (by rw [hfirst]) (by rw [heq, hlast])
  refine ⟨η, HH, ?_⟩
  intro x
  simpa only [HH, ContinuousMap.Homotopy.cast_apply] using hH x

theorem exists_spatial_neck_centers_homotopic_of_preconnected :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M]
          (g : SmoothRiemannianMetric I3 M) (C : Set M), IsPreconnected C →
          ∀ (neck : ∀ p ∈ C, SpatialNeck g eps p) (a b : C),
          ∃ η : Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2,
            (⟨fun q => (neck a a.property).map (η q, 0),
              (neck a a.property).continuous_center_sphere.comp η.continuous⟩ :
                C(Sphere 2, M)).Homotopic
                ⟨fun q => (neck b b.property).map (q, 0),
                  (neck b b.property).continuous_center_sphere⟩ := by
  obtain ⟨eta, heta, hhom⟩ := exists_spatial_neck_centers_homotopic_in_region.{u}
  refine ⟨eta, heta, ?_⟩
  intro eps heps M _ _ _ _ g C hC neck a b
  obtain ⟨η, H, _⟩ := hhom eps heps M g C univ hC neck (fun _ _ => subset_univ _) a b
  exact ⟨η, ⟨H⟩⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/SpatialIsotopy.lean ======
