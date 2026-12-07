-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/FundamentalGroup/LoopPower.lean, DifferentialGeometry/Topology/FundamentalGroup/CircleLoopGenerator.lean, DifferentialGeometry/Topology/PiecewiseLinear/PolygonCircleParametrization.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.ZMultiples
import Submission.DG.External.CanonicalTopology.Topology.LoopSpace.BasedCircle
import Mathlib.Combinatorics.SimpleGraph.Matching
import Submission.DG.Topology.PiecewiseLinear.NeighborhoodCycle
import Submission.DG.Topology.PiecewiseLinear.WalkArcPath

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/FundamentalGroup/LoopPower.lean ======
section


namespace DifferentialGeometry.Topology

open Path

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X}

noncomputable def loopPow (p : Path x x) : ℕ → Path x x
  | 0 => Path.refl x
  | k + 1 => p.trans (loopPow p k)

noncomputable def loopZPow (p : Path x x) : ℤ → Path x x
  | Int.ofNat k => loopPow p k
  | Int.negSucc k => loopPow p.symm (k + 1)

theorem loopPow_zero (p : Path x x) : loopPow p 0 = Path.refl x := rfl

theorem loopPow_succ (p : Path x x) (k : ℕ) :
    loopPow p (k + 1) = p.trans (loopPow p k) := rfl

theorem loopZPow_natCast (p : Path x x) (k : ℕ) : loopZPow p (k : ℤ) = loopPow p k := rfl

theorem loopZPow_negSucc (p : Path x x) (k : ℕ) :
    loopZPow p (Int.negSucc k) = loopPow p.symm (k + 1) := rfl

theorem refl_map {f : X → Y} (hf : Continuous f) (a : X) :
    (Path.refl a).map hf = Path.refl (f a) := rfl

theorem symm_map (p : Path x x) {f : X → Y} (hf : Continuous f) :
    p.symm.map hf = (p.map hf).symm :=
  (Path.map_symm p hf).symm

theorem loopPow_map (p : Path x x) {f : X → Y} (hf : Continuous f) (k : ℕ) :
    (loopPow p k).map hf = loopPow (p.map hf) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [loopPow_succ, Path.map_trans, ih, loopPow_succ]

theorem loopZPow_map (p : Path x x) {f : X → Y} (hf : Continuous f) (k : ℤ) :
    (loopZPow p k).map hf = loopZPow (p.map hf) k := by
  cases k with
  | ofNat k => exact loopPow_map p hf k
  | negSucc k => rw [loopZPow_negSucc, loopPow_map, symm_map, loopZPow_negSucc]

theorem loopPow_homotopic {p q : Path x x} (h : p.Homotopic q) (k : ℕ) :
    (loopPow p k).Homotopic (loopPow q k) := by
  induction k with
  | zero => exact Path.Homotopic.refl _
  | succ k ih => exact h.hcomp ih

theorem loopZPow_homotopic {p q : Path x x} (h : p.Homotopic q) (k : ℤ) :
    (loopZPow p k).Homotopic (loopZPow q k) := by
  cases k with
  | ofNat k => exact loopPow_homotopic h k
  | negSucc k => exact loopPow_homotopic h.symm₂ (k + 1)

theorem cast_rfl (p : Path x x) : p.cast rfl rfl = p := Path.cast_rfl_rfl p

theorem loopPow_cast {y : X} (p : Path x x) (hx : y = x) (k : ℕ) :
    (loopPow p k).cast hx hx = loopPow (p.cast hx hx) k := by
  cases hx
  rfl

theorem loopZPow_cast {y : X} (p : Path x x) (hx : y = x) (k : ℤ) :
    (loopZPow p k).cast hx hx = loopZPow (p.cast hx hx) k := by
  cases hx
  rfl

theorem fromPath_loopPow (p : Path x x) (k : ℕ) :
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (loopPow p k)) :
        FundamentalGroup X x) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) ^ k := by
  induction k with
  | zero => exact (FundamentalGroup.one_def (x := x)).symm
  | succ k ih =>
      change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.trans (loopPow p k))) = _
      rw [Path.Homotopic.Quotient.mk_trans, pow_succ, ← ih, FundamentalGroup.mul_def]

theorem fromPath_symm (p : Path x x) :
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p.symm) : FundamentalGroup X x) =
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))⁻¹ :=
  (FundamentalGroup.inv_def (p := FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk p))).symm

theorem fromPath_loopZPow (p : Path x x) (k : ℤ) :
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (loopZPow p k)) :
        FundamentalGroup X x) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) ^ k := by
  cases k with
  | ofNat k =>
      have hk : (Int.ofNat k) = (k : ℤ) := rfl
      rw [hk, loopZPow_natCast, fromPath_loopPow, zpow_natCast]
  | negSucc k =>
      rw [loopZPow_negSucc, fromPath_loopPow, fromPath_symm, zpow_negSucc, inv_pow]

theorem exists_homotopic_loopZPow_of_homeomorph (h : X ≃ₜ Y) {p : Path x x}
    (hgen : ∀ ℓ : Path x x, ∃ k : ℤ, ℓ.Homotopic (loopZPow p k))
    (m : Path (h x) (h x)) :
    ∃ k : ℤ, m.Homotopic (loopZPow (p.map h.continuous) k) := by
  have hx : x = h.symm (h x) := (h.symm_apply_apply x).symm
  obtain ⟨k, hk⟩ := hgen ((m.map h.symm.continuous).cast hx hx)
  refine ⟨k, ?_⟩
  have hmap := hk.map (h : C(X, Y))
  have hleft : (((m.map h.symm.continuous).cast hx hx).map (h : C(X, Y)).continuous) = m := by
    refine Path.ext (funext fun t => ?_)
    change h (h.symm (m t)) = m t
    exact h.apply_symm_apply _
  have hright : ((loopZPow p k).map (h : C(X, Y)).continuous) =
      loopZPow (p.map h.continuous) k := loopZPow_map p (h : C(X, Y)).continuous k
  rw [hleft, hright] at hmap
  exact hmap

theorem exists_homotopic_loopZPow_of_forall_exists_zpow
    {p : Path x x}
    (h : ∀ a : FundamentalGroup X x,
      ∃ k : ℤ, a = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) ^ k)
    (m : Path x x) : ∃ k : ℤ, m.Homotopic (loopZPow p k) := by
  obtain ⟨k, hk⟩ := h (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m))
  refine ⟨k, Path.Homotopic.Quotient.eq.mp ?_⟩
  rw [← fromPath_loopZPow] at hk
  exact congrArg FundamentalGroup.toPath hk

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/FundamentalGroup/LoopPower.lean ======

-- ====== begin DifferentialGeometry/Topology/FundamentalGroup/CircleLoopGenerator.lean ======
section


namespace DifferentialGeometry.Topology

open AddSubgroup Set

noncomputable def circleGeneratorPath : Path (0 : loopCircle) (0 : loopCircle) where
  toFun t := ((t : ℝ) : loopCircle)
  continuous_toFun := (AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val
  source' := rfl
  target' := AddCircle.coe_period (1 : ℝ)

theorem circleGeneratorPath_apply (t : unitInterval) :
    circleGeneratorPath t = ((t : ℝ) : loopCircle) := rfl

noncomputable def unitRealPath : Path (0 : ℝ) (1 : ℝ) where
  toFun t := (t : ℝ)
  continuous_toFun := continuous_subtype_val
  source' := rfl
  target' := rfl

theorem circleQuotientCovering :
    IsAddQuotientCoveringMap ((↑) : ℝ → loopCircle) (zmultiples (1 : ℝ)) :=
  AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)

def circleFiberZero : ((↑) : ℝ → loopCircle) ⁻¹' {(0 : loopCircle)} := ⟨0, rfl⟩

def circleFiberOne : ((↑) : ℝ → loopCircle) ⁻¹' {(0 : loopCircle)} :=
  ⟨1, AddCircle.coe_period (1 : ℝ)⟩

theorem monodromy_circleGeneratorPath :
    circleQuotientCovering.isCoveringMap.monodromy
        (Path.Homotopic.Quotient.mk circleGeneratorPath) circleFiberZero = circleFiberOne := by
  refine circleQuotientCovering.isCoveringMap.monodromy_eq_of_map_eq
    (Path.Homotopic.Quotient.mk unitRealPath) ?_
  rfl

theorem fundamentalGroupToMulOpposite_circleGeneratorPath :
    circleQuotientCovering.fundamentalGroupToMulOpposite circleFiberZero
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circleGeneratorPath)) =
      MulOpposite.op (Multiplicative.ofAdd (⟨1, mem_zmultiples (1 : ℝ)⟩ : zmultiples (1 : ℝ))) := by
  rw [IsAddQuotientCoveringMap.fundamentalGroupToMulOpposite_apply_eq_Iff,
    monodromy_circleGeneratorPath]
  simp only [MulOpposite.unop_op, circleFiberZero, circleFiberOne]
  exact add_zero (1 : ℝ)

theorem exists_zpow_fundamentalGroup_loopCircle (a : FundamentalGroup loopCircle 0) :
    ∃ k : ℤ,
      a = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circleGeneratorPath) ^ k := by
  set s : FundamentalGroup loopCircle 0 :=
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circleGeneratorPath) with hs
  set φ := circleQuotientCovering.fundamentalGroupToMulOpposite circleFiberZero with hφ
  obtain ⟨x, hx⟩ := (φ a).unop.toAdd.2
  refine ⟨x, circleQuotientCovering.fundamentalGroupToMulOpposite_injective circleFiberZero ?_⟩
  rw [map_zpow, hs, fundamentalGroupToMulOpposite_circleGeneratorPath, ← MulOpposite.op_zpow,
    ← ofAdd_zsmul]
  refine MulOpposite.unop_injective (Subtype.ext ?_)
  change ((Multiplicative.toAdd (MulOpposite.unop (φ a)) : zmultiples (1 : ℝ)) : ℝ) =
    ((x • (⟨1, mem_zmultiples (1 : ℝ)⟩ : zmultiples (1 : ℝ)) : zmultiples (1 : ℝ)) : ℝ)
  rw [← hx]
  simp

theorem exists_homotopic_loopZPow_circleGeneratorPath (m : Path (0 : loopCircle) 0) :
    ∃ k : ℤ, m.Homotopic (loopZPow circleGeneratorPath k) :=
  exists_homotopic_loopZPow_of_forall_exists_zpow exists_zpow_fundamentalGroup_loopCircle m

variable {Q : Type*} [TopologicalSpace Q] [T2Space Q] {q : Q}

theorem exists_homotopic_loopZPow_of_bijective (G : C(loopCircle, Q))
    (hbij : Function.Bijective G) (hq : G 0 = q) (ℓ : Path q q)
    (hℓ : ∀ t : unitInterval, ℓ t = G ((t : ℝ) : loopCircle)) (m : Path q q) :
    ∃ k : ℤ, m.Homotopic (loopZPow ℓ k) := by
  set h : loopCircle ≃ₜ Q :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G hbij) G.continuous with hh
  set hc : C(loopCircle, Q) := (h : C(loopCircle, Q)) with hhc
  have hcoe : ∀ z : loopCircle, hc z = G z := fun _ => rfl
  have hq' : q = h 0 := hq.symm
  have hzero : (0 : loopCircle) = h.symm q := by
    rw [hq', h.symm_apply_apply]
  set m' : Path (0 : loopCircle) (0 : loopCircle) :=
    (m.map h.symm.continuous).cast hzero hzero with hm'
  obtain ⟨k, hk⟩ := exists_homotopic_loopZPow_circleGeneratorPath m'
  refine ⟨k, ?_⟩
  have hmap := (hk.map hc).pathCast hq' hq'
  have hleft : ((m'.map hc.continuous).cast hq' hq') = m := by
    refine Path.ext (funext fun t => ?_)
    change hc (m' t) = m t
    rw [hm']
    change hc (h.symm (m t)) = m t
    exact h.apply_symm_apply _
  have hgen : (circleGeneratorPath.map hc.continuous).cast hq' hq' = ℓ := by
    refine Path.ext (funext fun t => ?_)
    change hc (((t : ℝ) : loopCircle)) = ℓ t
    rw [hℓ t, hcoe]
  have hright :
      (((loopZPow circleGeneratorPath k).map hc.continuous).cast hq' hq') =
        loopZPow ℓ k := by
    rw [loopZPow_map, loopZPow_cast, hgen]
  rw [hleft, hright] at hmap
  exact hmap

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/FundamentalGroup/CircleLoopGenerator.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PolygonCircleParametrization.lean ======
section


namespace DifferentialGeometry.Topology.PiecewiseLinear

open Set SimpleGraph

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Geometry.SimplicialComplex ℝ E}

open Classical in
theorem ncard_neighborSet_edgeGraph_eq_two [FiniteDimensional ℝ E] [Finite K.faces]
    (hK : IsCombinatorialManifold 1 K) (v : K.vertices) :
    ((SimplicialComplex.edgeGraph K).neighborSet v).ncard = 2 := by
  rw [SimplicialComplex.ncard_neighborSet_edgeGraph]
  obtain ⟨a, b, hab, hpair⟩ := (isCombinatorialManifold_one_iff K).mp hK |>.2 v v.property
  convert hpair ▸ Set.ncard_pair hab using 1

open Classical in
theorem mem_edges_of_adj_of_spanning_cycle [FiniteDimensional ℝ E] [Finite K.faces]
    (hK : IsCombinatorialManifold 1 K) {v₀ : K.vertices}
    (γ : (SimplicialComplex.edgeGraph K).Walk v₀ v₀) (hcyc : γ.IsCycle)
    (hspan : γ.toSubgraph.verts = Set.univ) {a b : K.vertices}
    (hab : (SimplicialComplex.edgeGraph K).Adj a b) : s(a, b) ∈ γ.edges := by
  let _ : Fintype K.vertices := (SimplicialComplex.finite_vertices K).fintype
  let _ : (SimplicialComplex.edgeGraph K).LocallyFinite := fun _ => Fintype.ofFinite _
  have hcycles : (SimplicialComplex.edgeGraph K).IsCycles := fun v _ =>
    ncard_neighborSet_edgeGraph_eq_two hK v
  have hv : a ∈ γ.toSubgraph.verts := hspan ▸ Set.mem_univ a
  exact Walk.adj_toSubgraph_iff_mem_edges.mp
    ((hcyc.adj_toSubgraph_iff_of_isCycles hcycles hv b).mpr hab)

open Classical in
theorem space_subset_arcCarrier [FiniteDimensional ℝ E] [Finite K.faces]
    (hK : IsCombinatorialManifold 1 K) {v₀ : K.vertices}
    (γ : (SimplicialComplex.edgeGraph K).Walk v₀ v₀) (hcyc : γ.IsCycle)
    (hspan : γ.toSubgraph.verts = Set.univ) : K.space ⊆ arcCarrier γ := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
  have hcard : s.card ≤ 2 := ((isCombinatorialManifold_one_iff K).mp hK).1 s hs
  have hpos : 1 ≤ s.card :=
    Finset.card_pos.mpr (Geometry.SimplicialComplex.nonempty_of_mem_faces hs)
  interval_cases hc : s.card
  · obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hc
    have hy : y ∈ K.vertices := hs
    rw [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hxs
    subst hxs
    exact mem_arcCarrier_of_mem_support γ
      ((Walk.mem_verts_toSubgraph γ).mp (hspan ▸ Set.mem_univ (⟨x, hy⟩ : K.vertices)))
  · obtain ⟨y, z, hyz, rfl⟩ := Finset.card_eq_two.mp hc
    have hyv : y ∈ K.vertices :=
      Geometry.SimplicialComplex.down_closed hs (by simp) ⟨y, by simp⟩
    have hzv : z ∈ K.vertices :=
      Geometry.SimplicialComplex.down_closed hs (by simp) ⟨z, by simp⟩
    have hadj : (SimplicialComplex.edgeGraph K).Adj ⟨y, hyv⟩ ⟨z, hzv⟩ :=
      ⟨fun hh => hyz (congrArg Subtype.val hh), hs⟩
    refine mem_arcCarrier_of_mem_edges γ
      (mem_edges_of_adj_of_spanning_cycle hK γ hcyc hspan hadj) ?_
    rwa [← segment_eq_convexHull_pair] at hxs

open Classical in
theorem pathToCircle_arcPath_bijective [FiniteDimensional ℝ E] [Finite K.faces]
    (hK : IsCombinatorialManifold 1 K) {v₀ : K.vertices}
    (γ : (SimplicialComplex.edgeGraph K).Walk v₀ v₀) (hcyc : γ.IsCycle)
    (hspan : γ.toSubgraph.verts = Set.univ) :
    Function.Bijective (pathToCircle (arcPath γ)) := by
  have hsurj : Function.Surjective (pathToCircle (arcPath γ)) := by
    refine pathToCircle_surjective (arcPath γ) (Set.eq_univ_iff_forall.mpr fun z => ?_)
    obtain ⟨t, ht⟩ := space_subset_arcCarrier hK γ hcyc hspan z.2
    exact ⟨t, Subtype.ext ht⟩
  refine ⟨?_, hsurj⟩
  cases γ with
  | nil => exact absurd rfl hcyc.ne_nil
  | @cons _ v₁ _ h p =>
      have hlen3 : 3 ≤ (Walk.cons h p).length := hcyc.three_le_length
      rw [Walk.length_cons] at hlen3
      have hppos : 0 < p.length := by omega
      obtain ⟨hppath, hpedge⟩ := (Walk.cons_isCycle_iff p h).mp hcyc
      have hsub := segment_inter_arcCarrier_subset_pair h p hppos hpedge
      rw [← pathCarrier_edgePath h, arcCarrier_def] at hsub
      rw [arcPath_cons_of_pos h p hppos]
      refine pathToCircle_trans_injective (edgePath_injective h)
        (arcPath_injective p hppath hppos) ?_
      rintro y ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
      have hy : (y : E) ∈ ({(v₀ : E), (v₁ : E)} : Set E) :=
        hsub ⟨⟨s, congrArg (fun w : K.space => (w : E)) hs⟩,
          ⟨t, congrArg (fun w : K.space => (w : E)) ht⟩⟩
      rcases hy with hy | hy
      · exact Or.inl (Subtype.ext hy)
      · exact Or.inr (Subtype.ext hy)

open Classical in
theorem exists_homotopic_loopZPow_walkPath [FiniteDimensional ℝ E] [Finite K.faces]
    (hK : IsCombinatorialManifold 1 K) {v₀ : K.vertices}
    (γ : (SimplicialComplex.edgeGraph K).Walk v₀ v₀) (hcyc : γ.IsCycle)
    (hspan : γ.toSubgraph.verts = Set.univ)
    (ℓ : Path (vertexPoint K v₀) (vertexPoint K v₀)) :
    ∃ k : ℤ, ℓ.Homotopic (loopZPow (walkPath γ) k) := by
  obtain ⟨k, hk⟩ := exists_homotopic_loopZPow_of_bijective
    (pathToCircle (arcPath γ)) (pathToCircle_arcPath_bijective hK γ hcyc hspan)
    (pathToCircle_zero (arcPath γ)) (arcPath γ)
    (fun t => (pathToCircle_coe (arcPath γ) t).symm) ℓ
  exact ⟨k, hk.trans (loopZPow_homotopic (homotopic_walkPath_arcPath γ).symm k)⟩

open Classical in
theorem exists_spanning_cycle_of_isCombinatorialManifold_one [FiniteDimensional ℝ E]
    [Finite K.faces] (hK : IsCombinatorialManifold 1 K) (hconn : IsConnected K.space) :
    ∃ (v₀ : K.vertices) (γ : (SimplicialComplex.edgeGraph K).Walk v₀ v₀),
      γ.IsCycle ∧ γ.toSubgraph.verts = Set.univ := by
  have _ : Finite K.vertices := (SimplicialComplex.finite_vertices K)
  exact (SimplicialComplex.edgeGraph K).exists_spanning_cycle_of_connected_degree_two
    (edgeGraph_connected_of_isConnected_space K hconn)
    (ncard_neighborSet_edgeGraph_eq_two hK)

open Classical in
theorem exists_cycle_generating_loops [FiniteDimensional ℝ E] [Finite K.faces]
    (hK : IsCombinatorialManifold 1 K) (hconn : IsConnected K.space) :
    ∃ (v₀ : K.vertices) (γ : (SimplicialComplex.edgeGraph K).Walk v₀ v₀),
      γ.IsCycle ∧ γ.toSubgraph.verts = Set.univ ∧
        ∀ ℓ : Path (vertexPoint K v₀) (vertexPoint K v₀),
          ∃ k : ℤ, ℓ.Homotopic (loopZPow (walkPath γ) k) := by
  obtain ⟨v₀, γ, hcyc, hspan⟩ := exists_spanning_cycle_of_isCombinatorialManifold_one hK hconn
  exact ⟨v₀, γ, hcyc, hspan, exists_homotopic_loopZPow_walkPath hK γ hcyc hspan⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PolygonCircleParametrization.lean ======
