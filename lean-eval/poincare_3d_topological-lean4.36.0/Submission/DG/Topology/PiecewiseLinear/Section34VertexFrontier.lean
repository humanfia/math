-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/LocallyFiniteFrontier.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34VertexPairModel.lean, DifferentialGeometry/Topology/PiecewiseLinear/PLCellPairFrontier.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34VertexFrontier.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Compactness.LocallyFinite
import Submission.DG.Topology.PiecewiseLinear.LocallyFinitePieceBallUnion
import Submission.DG.Topology.PiecewiseLinear.PLModelTopology
import Submission.DG.Topology.PiecewiseLinear.Section34TargetCells
import Submission.DG.Topology.PiecewiseLinear.PLCellPullback
import Submission.DG.Topology.PiecewiseLinear.PLCellOnBoundary
import Submission.DG.Topology.PiecewiseLinear.BallUnionMeetingDisk
import Submission.DG.Topology.PiecewiseLinear.BallUnionFrontier
import Submission.DG.Topology.PiecewiseLinear.Section34ImageLocalFiniteness
import Submission.DG.Topology.PiecewiseLinear.Section34IncidentEdges

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/LocallyFiniteFrontier.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology

theorem eventually_mem_frontier_iUnion_iff_pair_of_finite_neighborhood
    {X ι : Type*} [TopologicalSpace X] {F : ι → Set X} (hF : ∀ i, IsClosed (F i))
    {x : X} {O : Set X} (hO : IsOpen O) (hxO : x ∈ O)
    (hfin : {i | (F i ∩ O).Nonempty}.Finite) (i j : ι)
    (hother : ∀ k, k ≠ i → k ≠ j → x ∉ F k) :
    ∀ᶠ y in 𝓝 x, y ∈ frontier (⋃ k, F k) ↔ y ∈ frontier (F i ∪ F j) := by
  let I : Set ι := {k | (F k ∩ O).Nonempty ∧ k ≠ i ∧ k ≠ j}
  have hIfin : I.Finite := hfin.subset fun _ hk => hk.1
  have hclosed : IsClosed (⋃ k ∈ I, F k) := hIfin.isClosed_biUnion fun k _ => hF k
  let W := O ∩ (⋃ k ∈ I, F k)ᶜ
  have hW : IsOpen W := hO.inter hclosed.isOpen_compl
  have hxW : x ∈ W := by
    refine ⟨hxO, ?_⟩
    intro hx
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
    exact hother k hk.2.1 hk.2.2 hxk
  have heq : (⋃ k, F k) ∩ W = (F i ∪ F j) ∩ W := by
    ext y
    constructor
    · rintro ⟨hy, hyW⟩
      obtain ⟨k, hyk⟩ := mem_iUnion.mp hy
      refine ⟨?_, hyW⟩
      by_cases hki : k = i
      · exact Or.inl (hki ▸ hyk)
      by_cases hkj : k = j
      · exact Or.inr (hkj ▸ hyk)
      exact (hyW.2 (mem_iUnion₂.mpr ⟨k, ⟨⟨y, hyk, hyW.1⟩, hki, hkj⟩, hyk⟩)).elim
    · rintro ⟨hy, hyW⟩
      exact ⟨hy.elim (fun h => subset_iUnion F i h) (fun h => subset_iUnion F j h), hyW⟩
  have hfr : frontier (⋃ k, F k) ∩ W = frontier (F i ∪ F j) ∩ W := by
    rw [← frontier_inter_open_inter hW, heq, frontier_inter_open_inter hW]
  filter_upwards [hW.mem_nhds hxW] with y hy
  exact ⟨fun h => (hfr.subset ⟨h, hy⟩).1, fun h => (hfr.symm.subset ⟨h, hy⟩).1⟩

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/LocallyFiniteFrontier.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34VertexPairModel.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {f₁ : M₁ → M₂}

theorem Section34CutFrame.exists_vertex_pair_cell
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hf₁ : IsPLHomeomorphInto 3 f₁ (section34CutNeighborhood src))
    (a b : Section34VertexIndex 𝒦 𝒦') (e : Section34EdgeIndex 𝒦 𝒦')
    (hinter : src (.vertexBall a) ∩ src (.vertexBall b) = src (.splitDisk e)) :
    ∃ B, IsPLCellOn 3
      (section34VertexBallImage src f₁ a ∪ section34VertexBallImage src f₁ b) B := by
  obtain ⟨-, -, -, hcell, -, -, -, -, hcover, -⟩ := id hcut
  have hsrcU (l : Section34CutLabelOf 𝒦 𝒦') : src l ⊆ U := by
    rw [← hcover]
    exact subset_iUnion src l
  let A := 𝒦.complex.space ∩ 𝒦.map ⁻¹' src (.vertexBall a)
  let B := 𝒦.complex.space ∩ 𝒦.map ⁻¹' src (.vertexBall b)
  have hA : IsPLBall 3 A := 𝒦.isPLBall_preimage_of_isPLCellOn
    (hcell (.vertexBall a)) (hsrcU (.vertexBall a))
  have hB : IsPLBall 3 B := 𝒦.isPLBall_preimage_of_isPLCellOn
    (hcell (.vertexBall b)) (hsrcU (.vertexBall b))
  have hI : IsPLBall 2 (A ∩ B) := by
    have heq : A ∩ B = 𝒦.complex.space ∩ 𝒦.map ⁻¹' src (.splitDisk e) := by
      rw [← hinter]
      ext x
      simp only [A, B, mem_inter_iff, mem_preimage]
      tauto
    rw [heq]
    exact 𝒦.isPLBall_preimage_of_isPLCellOn (hcell (.splitDisk e)) (hsrcU (.splitDisk e))
  have hball := 𝒦.isPLBall_union_of_inter_isPLBall_two hA hB
    inter_subset_left inter_subset_left hI
  obtain ⟨Bd, hAB⟩ := 𝒦.exists_isPLCellOn_image
    (union_subset inter_subset_left inter_subset_left) (by decide : 3 ≤ 3) hball
  have himage : 𝒦.map '' (A ∪ B) = src (.vertexBall a) ∪ src (.vertexBall b) := by
    have hpart (w : Section34VertexIndex 𝒦 𝒦') :
        𝒦.map '' (𝒦.complex.space ∩ 𝒦.map ⁻¹' src (.vertexBall w)) =
          src (.vertexBall w) := by
      apply Subset.antisymm
      · rintro y ⟨x, hx, rfl⟩
        exact hx.2
      · intro y hy
        obtain ⟨x, hx, hxy⟩ := 𝒦.bijOn.surjOn (hsrcU (.vertexBall w) hy)
        exact ⟨x, ⟨hx, by change 𝒦.map x ∈ src (.vertexBall w); rwa [hxy]⟩, hxy⟩
    rw [image_union, hpart a, hpart b]
  rw [himage] at hAB
  have hN : src (.vertexBall a) ∪ src (.vertexBall b) ⊆ section34CutNeighborhood src :=
    union_subset (subset_iUnion (fun w => src (.vertexBall w)) a)
      (subset_iUnion (fun w => src (.vertexBall w)) b)
  have htarget := hAB.image_of_subset hf₁ hN
  rw [image_union] at htarget
  exact ⟨f₁ '' Bd, htarget⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34VertexPairModel.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PLCellPairFrontier.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsPLCellOn.boundary_subset_frontier_union_of_model
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
    {A B Ab Bb Db Ubd : Set M} (hA : IsPLCellOn 3 A Ab) (hB : IsPLCellOn 3 B Bb)
    (hD : IsPLCellOn 2 (A ∩ B) Db) (hU : IsPLCellOn 3 (A ∪ B) Ubd) :
    Db ⊆ frontier (A ∪ B) := by
  classical
  obtain ⟨P, p, u, hp, hu, hUP, -⟩ := hU
  let g := Function.invFunOn u P
  have hAU : A ⊆ u '' P := by rw [← hUP]; exact subset_union_left
  have hBU : B ⊆ u '' P := by rw [← hUP]; exact subset_union_right
  obtain ⟨a, ha, -⟩ := hA.exists_isPLHomeomorphOn_invFunOn hu hAU
  obtain ⟨b, hb, -⟩ := hB.exists_isPLHomeomorphOn_invFunOn hu hBU
  obtain ⟨q, hq, hqb⟩ := hD.exists_isPLHomeomorphOn_invFunOn hu
    (inter_subset_left.trans hAU)
  have hg : InjOn g (u '' P) := Function.invFunOn_injOn_image u P
  have hinter : g '' (A ∩ B) = g '' A ∩ g '' B := hg.image_inter hAU hBU
  have hq' : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (g '' A ∩ g '' B) := hinter ▸ hq
  have hAa : IsPLBall 3 (g '' A) := ⟨a, ha⟩
  have hBb : IsPLBall 3 (g '' B) := ⟨b, hb⟩
  have hDa : g '' A ∩ g '' B ⊆ frontier (g '' A) :=
    hBb.inter_subset_frontier_of_isPLBall (show IsPLBall 2 _ from ⟨q, hq'⟩) (by decide)
  let C : Bool → Set E3 := fun i => cond i (g '' A) (g '' B)
  have hC : ∀ i, IsPLBall 3 (C i) := by
    intro i
    cases i
    · exact hBb
    · exact hAa
  have h3 : ∀ i j k : Bool, i ≠ j → k ≠ i → k ≠ j →
      Disjoint (C i ∩ C j) (C k) := by
    intro i j k hij hki hkj
    exfalso
    cases i <;> cases j <;> cases k <;> simp_all
  have hbound := image_stdSimplexBoundary_subset_frontier_iUnion hC h3
    (show (true : Bool) ≠ false by decide) hq' hDa
  have hcover : (⋃ i, C i) = P := by
    rw [← union_eq_iUnion, ← image_union, hUP]
    rw [image_image]
    exact (image_congr fun x hx => hu.injOn.leftInvOn_invFunOn hx).trans (image_id P)
  rw [hcover, ← hqb] at hbound
  have hPcompact : IsCompact P := (IsPLBall.isPolyhedron ⟨p, hp⟩).isCompact
  intro y hy
  have hyU : y ∈ u '' P := ((hD.boundary_subset.trans inter_subset_left).trans hAU) hy
  have hgy : g y ∈ frontier P := hbound ⟨y, hy, rfl⟩
  have hfr : u '' frontier P = frontier (A ∪ B) := by
    rw [hu.image_frontier_of_isCompact hPcompact, ← hUP]
  rw [← hfr]
  exact ⟨g y, hgy, hu.injOn.bijOn_image.invOn_invFunOn.2 hyU⟩

theorem IsPLCellOn.sdiff_subset_interior_union_of_model
    {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    {A B Ab Bb Db Ubd : Set M} (hA : IsPLCellOn 3 A Ab) (hB : IsPLCellOn 3 B Bb)
    (hD : IsPLCellOn 2 (A ∩ B) Db) (hU : IsPLCellOn 3 (A ∪ B) Ubd) :
    (A ∩ B) \ Db ⊆ interior (A ∪ B) := by
  classical
  obtain ⟨P, p, u, hp, hu, hUP, -⟩ := hU
  let g := Function.invFunOn u P
  have hAU : A ⊆ u '' P := by rw [← hUP]; exact subset_union_left
  have hBU : B ⊆ u '' P := by rw [← hUP]; exact subset_union_right
  obtain ⟨a, ha, -⟩ := hA.exists_isPLHomeomorphOn_invFunOn hu hAU
  obtain ⟨b, hb, -⟩ := hB.exists_isPLHomeomorphOn_invFunOn hu hBU
  obtain ⟨q, hq, hqb⟩ := hD.exists_isPLHomeomorphOn_invFunOn hu
    (inter_subset_left.trans hAU)
  have hg : InjOn g (u '' P) := Function.invFunOn_injOn_image u P
  have hinter : g '' (A ∩ B) = g '' A ∩ g '' B := hg.image_inter hAU hBU
  have hq' : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (g '' A ∩ g '' B) := hinter ▸ hq
  have hAa : IsPLBall 3 (g '' A) := ⟨a, ha⟩
  have hBb : IsPLBall 3 (g '' B) := ⟨b, hb⟩
  have hDa : g '' A ∩ g '' B ⊆ frontier (g '' A) :=
    hBb.inter_subset_frontier_of_isPLBall (show IsPLBall 2 _ from ⟨q, hq'⟩) (by decide)
  have hDb : g '' A ∩ g '' B ⊆ frontier (g '' B) := by
    have hq'' : IsPLBall 2 (g '' B ∩ g '' A) := by rw [inter_comm]; exact ⟨q, hq'⟩
    rw [inter_comm]
    exact hAa.inter_subset_frontier_of_isPLBall hq'' (by decide)
  have hcover : g '' A ∪ g '' B = P := by
    rw [← image_union, hUP]
    exact hu.injOn.invFunOn_image (Subset.refl P)
  have hkey := sdiff_subset_interior_union_of_inter_eq hAa hBb hq' rfl hDa hDb
  rw [hcover, ← hqb] at hkey
  rintro y ⟨hy, hyb⟩
  have hyP : y ∈ u '' P := hAU hy.1
  have hgy : g y ∈ interior P := by
    apply hkey
    refine ⟨hinter.subset ⟨y, hy, rfl⟩, ?_⟩
    rintro ⟨z, hz, hzy⟩
    exact hyb (hg ((hD.boundary_subset.trans inter_subset_left).trans hAU hz) hyP hzy ▸ hz)
  rw [hUP, ← hu.image_interior]
  exact ⟨g y, hgy, hu.injOn.bijOn_image.invOn_invFunOn.2 hyP⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PLCellPairFrontier.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34VertexFrontier.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {f₁ : M₁ → M₂}

omit [FiniteDimensional ℝ Ea] in
theorem Section34CutFrame.frontier_eventually_eq_vertex_pair
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hf₁ : IsPLHomeomorphInto 3 f₁ (section34CutNeighborhood src))
    (a b : Section34VertexIndex 𝒦 𝒦') {x : M₂}
    (hx : x ∈ ⋃ w, section34VertexBallImage src f₁ w)
    (hother : ∀ w, w ≠ a → w ≠ b → x ∉ section34VertexBallImage src f₁ w) :
    ∀ᶠ y in 𝓝 x, y ∈ frontier (⋃ w, section34VertexBallImage src f₁ w) ↔
      y ∈ frontier (section34VertexBallImage src f₁ a ∪
        section34VertexBallImage src f₁ b) := by
  have hximage : x ∈ f₁ '' section34CutNeighborhood src := by
    change x ∈ f₁ '' (⋃ w, src (.vertexBall w))
    rw [image_iUnion]
    exact hx
  obtain ⟨O, hO, hxO, hfin⟩ :=
    exists_section34VertexBallImage_finite_neighborhood hcut hf₁ hximage
  exact eventually_mem_frontier_iUnion_iff_pair_of_finite_neighborhood
    (fun w => (hcut.isPLCellOn_vertexBallImage hf₁ w).isCompact.isClosed)
    hO hxO hfin a b hother

omit [FiniteDimensional ℝ Ea] in
theorem Section34CutFrame.frontier_eventually_eq_vertexBallBoundary
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hf₁ : IsPLHomeomorphInto 3 f₁ (section34CutNeighborhood src))
    (w : Section34VertexIndex 𝒦 𝒦') {x : M₂}
    (hxw : x ∈ section34VertexBallImage src f₁ w)
    (hxE : ∀ e : Section34EdgeIndex 𝒦 𝒦', x ∉ section34SplitDiskImage src f₁ e) :
    ∀ᶠ y in 𝓝 x, y ∈ frontier (⋃ v, section34VertexBallImage src f₁ v) ↔
      y ∈ section34VertexBallImage srcBd f₁ w := by
  have hlocal := hcut.frontier_eventually_eq_vertex_pair hf₁ w w
    (mem_iUnion.mpr ⟨w, hxw⟩) (by
      intro v hvw _ hxv
      obtain ⟨e, hxe⟩ := hcut.exists_mem_splitDiskImage_of_ne hf₁.injOn hvw hxv hxw
      exact hxE e hxe)
  simpa only [union_self, ← (hcut.isPLCellOn_vertexBallImage hf₁ w).boundary_eq_frontier]
    using hlocal

theorem Section34CutFrame.splitDiskBoundary_subset_frontier_vertexBallImages
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hf₁ : IsPLHomeomorphInto 3 f₁ (section34CutNeighborhood src))
    (e : Section34EdgeIndex 𝒦 𝒦') :
    section34SplitDiskImage srcBd f₁ e ⊆ frontier (⋃ w, section34VertexBallImage src f₁ w) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hends, -, -⟩ :=
    id hcut
  obtain ⟨a, b, -, heab, heq⟩ := hends e
  obtain ⟨Bd, hpair⟩ := hcut.exists_vertex_pair_cell hf₁ a b e heq.symm
  have hN (w : Section34VertexIndex 𝒦 𝒦') :
      src (.vertexBall w) ⊆ section34CutNeighborhood src :=
    subset_iUnion (fun w => src (.vertexBall w)) w
  have hinter : section34VertexBallImage src f₁ a ∩ section34VertexBallImage src f₁ b =
      section34SplitDiskImage src f₁ e := by
    change f₁ '' src (.vertexBall a) ∩ f₁ '' src (.vertexBall b) = f₁ '' src (.splitDisk e)
    rw [← hf₁.injOn.image_inter (hN a) (hN b), ← heq]
  have hD := hcut.isPLCellOn_splitDiskImage hf₁ e
  have hD' := hD
  rw [← hinter] at hD'
  have hfr := (hcut.isPLCellOn_vertexBallImage hf₁ a).boundary_subset_frontier_union_of_model
    (hcut.isPLCellOn_vertexBallImage hf₁ b) hD' hpair
  intro x hx
  have hxE := hD.boundary_subset hx
  have hxN : x ∈ ⋃ w, section34VertexBallImage src f₁ w :=
    mem_iUnion.mpr ⟨a, (hinter.symm.subset hxE).1⟩
  have hlocal := hcut.frontier_eventually_eq_vertex_pair hf₁ a b hxN (by
    intro w hwa hwb hxw
    rcases eq_or_eq_of_section34VertexIndex_subset e heab
        (hcut.subset_of_mem_splitDiskImage hf₁.injOn hxE hxw) with hw | hw
    · exact hwa hw
    · exact hwb hw)
  exact hlocal.self_of_nhds.mpr (hfr hx)

theorem Section34CutFrame.splitDiskImage_sdiff_subset_interior_vertexBallImages
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hf₁ : IsPLHomeomorphInto 3 f₁ (section34CutNeighborhood src))
    (e : Section34EdgeIndex 𝒦 𝒦') :
    section34SplitDiskImage src f₁ e \ section34SplitDiskImage srcBd f₁ e ⊆
      interior (⋃ w, section34VertexBallImage src f₁ w) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hends, -, -⟩ :=
    id hcut
  obtain ⟨a, b, -, -, heq⟩ := hends e
  obtain ⟨Bd, hpair⟩ := hcut.exists_vertex_pair_cell hf₁ a b e heq.symm
  have hN (w : Section34VertexIndex 𝒦 𝒦') :
      src (.vertexBall w) ⊆ section34CutNeighborhood src :=
    subset_iUnion (fun w => src (.vertexBall w)) w
  have hinter : section34VertexBallImage src f₁ a ∩ section34VertexBallImage src f₁ b =
      section34SplitDiskImage src f₁ e := by
    change f₁ '' src (.vertexBall a) ∩ f₁ '' src (.vertexBall b) = f₁ '' src (.splitDisk e)
    rw [← hf₁.injOn.image_inter (hN a) (hN b), ← heq]
  have hD := hcut.isPLCellOn_splitDiskImage hf₁ e
  rw [← hinter] at hD
  have hkey := (hcut.isPLCellOn_vertexBallImage hf₁ a).sdiff_subset_interior_union_of_model
    (hcut.isPLCellOn_vertexBallImage hf₁ b) hD hpair
  rw [hinter] at hkey
  exact hkey.trans (interior_mono (union_subset (subset_iUnion _ a) (subset_iUnion _ b)))

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34VertexFrontier.lean ======
