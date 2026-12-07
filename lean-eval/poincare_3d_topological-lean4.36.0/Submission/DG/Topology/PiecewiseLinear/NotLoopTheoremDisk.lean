-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/PseudoCellArcDisk.lean, DifferentialGeometry/Topology/PiecewiseLinear/PseudoCellArcDiskSides.lean, DifferentialGeometry/Topology/PiecewiseLinear/PlanarGraphRegion.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheoremDiskTheta.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheoremDiskArcStep.lean, DifferentialGeometry/Topology/PiecewiseLinear/NotLoopTheoremDisk.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.DisplacedArcConnected
import Submission.DG.Topology.PiecewiseLinear.FourArcSphere
import Submission.DG.Topology.PiecewiseLinear.PlanarOutermostCrosscut
import Submission.DG.Topology.PiecewiseLinear.HandlePieceChart
import Submission.DG.Topology.PiecewiseLinear.PseudoCellChartDisks
import Submission.DG.External.Schoenflies.BoundaryContinuity2
import Submission.DG.Topology.Connected.BallComplement
import Submission.DG.Topology.PiecewiseLinear.PlanarDiskUnion
import Submission.DG.Topology.PiecewiseLinear.SimplexSection
import Submission.DG.Topology.PiecewiseLinear.GeneralPosition
import Submission.DG.Topology.PiecewiseLinear.Product
import Submission.DG.Topology.PiecewiseLinear.DiskCrosscut
import Submission.DG.Topology.PiecewiseLinear.JordanDiskPasting
import Submission.DG.Topology.PiecewiseLinear.DiskCrosscutExtension
import Submission.DG.Topology.PiecewiseLinear.LoopTheoremDiskArcSide
import Submission.DG.Topology.PiecewiseLinear.LoopTheoremDiskLevelSet

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PseudoCellArcDisk.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsPLHomeomorphOn.comp_lineMap_one_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {A : Set E} {γ : ℝ → E}
    (hγ : IsPLHomeomorphOn γ (Icc 0 1) A) :
    IsPLHomeomorphOn (γ ∘ AffineMap.lineMap (k := ℝ) (1 : ℝ) (0 : ℝ)) (Icc 0 1) A := by
  have hmaps : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap (k := ℝ) (1 : ℝ) (0 : ℝ) t = 1 - t := by
    intro t _
    rw [AffineMap.lineMap_apply]
    simp only [vsub_eq_sub, vadd_eq_add, smul_eq_mul]
    ring
  have hrev :
      IsPLHomeomorphOn (AffineMap.lineMap (k := ℝ) (1 : ℝ) (0 : ℝ)) (Icc 0 1) (Icc 0 1) := by
    refine isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
      ((isPiecewiseAffineOn_of_affine _ isOpen_univ).mono_of_isPolyhedron
        isHPolytope_Icc.isPolyhedron (subset_univ _)) ⟨?_, ?_, ?_⟩
    · intro t ht
      rw [hmaps t ht]
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · intro s hs t ht hst
      rw [hmaps s hs, hmaps t ht] at hst
      linarith
    · intro t ht
      refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      rw [hmaps (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩]
      ring
  exact hrev.trans hγ

section ArcDisk

variable {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3} {C : E3 → Set E3}
  {D Dbd Ec Eint Ebd : Finset E3 → Set E3} {h : E3 → E3} {Cpp : E3 → Set E3}
  {XK : Geometry.SimplicialComplex ℝ E3}

theorem IsPolyhedralTubeNeighborhood.exists_arc_eDisk_of_chart
    (hd : IsHandleDecompositionOfTube K N C D Dbd h N' Ec Eint Ebd Cpp)
    (h2 : IsPolyhedralTubeNeighborhood K h N' Ec Eint Ebd XK)
    (h34 : HasSinglePolygonTraces K h Ec XK.space) {e : Finset E3} (he : e ∈ K.faces)
    (hcard : e.card = 2) {Δ : Set E3} (hΔN : Δ ⊆ interior N' \ h '' K.space)
    {Cs : Set (Set E3)} (hfin : Cs.Finite) (hdisj : Cs.PairwiseDisjoint id)
    (hA : Δ ∩ (⋃ e ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2}, Ec e) = ⋃₀ Cs)
    (hCs : ∀ S ∈ Cs, ∃ g : ℝ → E3, IsPLHomeomorphOn g (Icc 0 1) S ∧
      ({g 0, g 1} : Set E3) = S ∩ frontier XK.space)
    {B₀ : Set E3} (hB₀ : B₀ ∈ Cs) (hB₀e : B₀ ⊆ Ec e)
    {χ : E3 → Schoenflies.Plane} {ξ : Schoenflies.Plane → E3}
    (hχ : ContinuousOn χ (Eint e \ {h (e.centroid ℝ id)}))
    (hξ : ContinuousOn ξ (χ '' (Eint e \ {h (e.centroid ℝ id)})))
    (hξχ : ∀ x ∈ Eint e \ {h (e.centroid ℝ id)}, ξ (χ x) = x) {a : Schoenflies.Plane}
    (ha : a ∈ Schoenflies.inside (χ '' (Ec e ∩ frontier XK.space)))
    (haM : a ∉ χ '' (Eint e \ {h (e.centroid ℝ id)}))
    (hin : ∀ S ∈ Cs, S ⊆ Ec e →
      χ '' (S \ frontier XK.space) ⊆ Schoenflies.inside (χ '' (Ec e ∩ frontier XK.space)))
    {H : Set Schoenflies.Plane} (hH : IsPreconnected H) (haH : a ∈ H)
    (hHM : Disjoint H (χ '' (Eint e \ {h (e.centroid ℝ id)})))
    (hHcl : closure (Schoenflies.inside (χ '' (Ec e ∩ frontier XK.space))) \ H ⊆
      χ '' (Eint e \ {h (e.centroid ℝ id)})) :
    ∃ B ∈ Cs, ∃ (B₁ DB : Set E3) (γ₁ : ℝ → E3) (rB : (Fin 3 → ℝ) → E3),
      B ⊆ Ec e ∧ IsPLHomeomorphOn γ₁ (Icc 0 1) B₁ ∧
      ({γ₁ 0, γ₁ 1} : Set E3) = B ∩ frontier XK.space ∧ B₁ ⊆ frontier XK.space ∧
      B ∩ B₁ = B ∩ frontier XK.space ∧ IsPLHomeomorphOn rB (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) DB ∧
      rB '' stdSimplexBoundary 2 = B ∪ B₁ ∧ DB ⊆ Ec e ∧ DB ⊆ interior N' \ h '' K.space ∧
      DB ∩ frontier XK.space = B₁ ∧ DB ∩ Δ = B := by
  classical
  set A := ⋃ e ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2}, Ec e with hAdef
  set M := Eint e \ {h (e.centroid ℝ id)} with hMdef
  set J := Ec e ∩ frontier XK.space with hJdef
  have hpc := hd.pseudoCell e he hcard
  have hEEc : Eint e ⊆ Ec e := by
    rw [hpc.carrierEq]
    exact subset_union_left
  have hEN : Eint e ⊆ interior N' := hd.interior_pseudoCell_subset_interior he hcard
  have hEK : Ec e ∩ h '' K.space = {h (e.centroid ℝ id)} := hd.meetsGraph e he hcard
  have hJM : J ⊆ M := h2.trace_subset hd he hcard
  have hJs : IsPLSphere 1 J := (h34 e he hcard).1
  have hχi : InjOn χ M := fun x hx y hy hxy => by rw [← hξχ x hx, ← hξχ y hy, hxy]
  have hχξ : ∀ p ∈ χ '' M, χ (ξ p) = p := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hξχ x hx]
  have hγ : Schoenflies.IsJordanCurve (χ '' J) :=
    isJordanCurve_image_of_isPLSphere_one hJs hJM hχ hχi
  have hCsΔ : ∀ S ∈ Cs, S ⊆ Δ := fun S hS y hy =>
    ((hA.symm ▸ mem_sUnion_of_mem hy hS : y ∈ Δ ∩ A)).1
  have hCsA : ∀ S ∈ Cs, S ⊆ A := fun S hS y hy =>
    ((hA.symm ▸ mem_sUnion_of_mem hy hS : y ∈ Δ ∩ A)).2
  have hSM : ∀ S ∈ Cs, S ⊆ Ec e → S ⊆ M := by
    intro S hS hSe y hy
    have hyN := hΔN (hCsΔ S hS hy)
    refine ⟨?_, fun hyP => hyN.2 ?_⟩
    · have hEc : y ∈ Eint e ∪ Ebd e := hpc.carrierEq ▸ hSe hy
      refine hEc.resolve_right fun hbd => ?_
      rw [← hd.rimFrontier e he hcard] at hbd
      exact Set.disjoint_left.mp disjoint_interior_frontier hyN.1 hbd.2
    · rw [mem_singleton_iff.mp hyP]
      exact (hEK.symm.subset (mem_singleton _)).2
  let ι := {S : Set E3 // S ∈ Cs ∧ S ⊆ Ec e}
  have : Finite ι := Set.Finite.to_subtype (s := {S : Set E3 | S ∈ Cs ∧ S ⊆ Ec e})
    (hfin.subset fun S hS => hS.1)
  have : Nonempty ι := ⟨⟨B₀, hB₀, hB₀e⟩⟩
  choose g hg hgend using fun i : ι => hCs i.1 i.2.1
  have hiM : ∀ i : ι, i.1 ⊆ M := fun i => hSM i.1 i.2.1 i.2.2
  have hgM : ∀ i : ι, ∀ t ∈ Icc (0 : ℝ) 1, g i t ∈ M := fun i t ht =>
    hiM i ((hg i).bijOn.mapsTo ht)
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hg01 : ∀ i : ι, g i 0 ≠ g i 1 := fun i h01 => by
    have := (hg i).bijOn.injOn h0I h1I h01
    norm_num at this
  have harc : ∀ i : ι, Schoenflies.IsArcBetween (χ '' i.1) (χ (g i 0)) (χ (g i 1)) := by
    intro i
    refine ⟨χ ∘ g i, hχ.comp (hg i).isPiecewiseAffineOn.continuousOn fun t ht => hgM i t ht,
      hχi.comp (hg i).bijOn.injOn fun t ht => hgM i t ht, ?_, rfl, rfl⟩
    rw [image_comp, (hg i).image_eq]
  have hend : ∀ i : ι, ∀ y ∈ i.1, (y ∈ frontier XK.space ↔ y = g i 0 ∨ y = g i 1) := by
    intro i y hy
    constructor
    · intro hyX
      have hmem : y ∈ ({g i 0, g i 1} : Set E3) := (hgend i).symm ▸ ⟨hy, hyX⟩
      exact hmem
    · intro hyg
      have hmem : y ∈ i.1 ∩ frontier XK.space := (hgend i) ▸ hyg
      exact hmem.2
  have hgJ : ∀ i : ι, g i 0 ∈ J ∧ g i 1 ∈ J := by
    intro i
    have h0 : g i 0 ∈ i.1 := (hg i).bijOn.mapsTo h0I
    have h1 : g i 1 ∈ i.1 := (hg i).bijOn.mapsTo h1I
    exact ⟨⟨i.2.2 h0, (hend i _ h0).mpr (Or.inl rfl)⟩, ⟨i.2.2 h1, (hend i _ h1).mpr (Or.inr rfl)⟩⟩
  have hinT : ∀ i : ι, χ '' i.1 \ {χ (g i 0), χ (g i 1)} ⊆
      Schoenflies.inside (χ '' J) := by
    intro i
    rintro _ ⟨⟨y, hy, rfl⟩, hyne⟩
    refine hin i.1 i.2.1 i.2.2 ⟨y, ⟨hy, fun hyX => hyne ?_⟩, rfl⟩
    rcases (hend i y hy).mp hyX with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hdisjT : Pairwise fun i j : ι => Disjoint (χ '' i.1) (χ '' j.1) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, hzy⟩
    have hzy' := hχi (hiM j hz) (hiM i hy) hzy
    have hne : i.1 ≠ j.1 := fun h' => hij (Subtype.ext h')
    exact Set.disjoint_left.mp (hdisj i.2.1 j.2.1 hne) hy (hzy' ▸ hz)
  have haT : ∀ i : ι, a ∉ χ '' i.1 := fun i hai => haM (image_mono (hiM i) hai)
  obtain ⟨i, β, ⟨β', hcutβ⟩, hβT, hΓ, hRin, haR, hclγ, hothers⟩ :=
    exists_outermost_crosscut hγ ha harc (fun i => mem_image_of_mem χ (hgJ i).1)
      (fun i => mem_image_of_mem χ (hgJ i).2) hinT hdisjT haT
  have hBCs : i.1 ∈ Cs := i.2.1
  have hBe : i.1 ⊆ Ec e := i.2.2
  have hBM := hiM i
  have hβγ : β ⊆ χ '' J := hcutβ.fst_subset
  have hβM : β ⊆ χ '' M := hβγ.trans (image_mono hJM)
  have hΓM : β ∪ χ '' i.1 ⊆ χ '' M := union_subset hβM (image_mono hBM)
  have hHΓ : Disjoint H (β ∪ χ '' i.1) := hHM.mono_right hΓM
  have hclR : closure (Schoenflies.inside (β ∪ χ '' i.1)) ⊆ χ '' M := by
    rcases subset_inside_or_subset_outside hΓ hH hHΓ with h1 | h1
    · exact absurd (h1 haH) haR
    · intro p hp
      refine hHcl ⟨closure_mono hRin hp, fun hpH => ?_⟩
      rw [closure_inside_eq_union hΓ] at hp
      rcases hp with hp | hp
      · exact Set.disjoint_left.mp Schoenflies.disjoint_inside_outside hp (h1 hpH)
      · exact Set.disjoint_left.mp hHΓ hpH hp
  have hB₁J : ξ '' β ⊆ J := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hβγ hp
    rw [hξχ y (hJM hy)]
    exact hy
  have hχB₁ : χ '' (ξ '' β) = β := by
    rw [image_image]
    exact (image_congr fun p hp => hχξ p (hβM hp)).trans (image_id' β)
  have hβc : IsCompact β := hcutβ.fst.isArc.isCompact
  have hB₁cl : IsClosed (ξ '' β) := (hβc.image_of_continuousOn (hξ.mono hβM)).isClosed
  have hB₁conn : IsConnected (ξ '' β) := hcutβ.fst.isArc.isConnected.image ξ (hξ.mono hβM)
  have hξp : ξ (χ (g i 0)) = g i 0 := hξχ _ (hgM i 0 h0I)
  have hξq : ξ (χ (g i 1)) = g i 1 := hξχ _ (hgM i 1 h1I)
  have hpB₁ : g i 0 ∈ ξ '' β := ⟨χ (g i 0), hcutβ.fst.left_mem, hξp⟩
  have hqB₁ : g i 1 ∈ ξ '' β := ⟨χ (g i 1), hcutβ.fst.right_mem, hξq⟩
  have hB₁nt : (ξ '' β).Nontrivial := ⟨g i 0, hpB₁, g i 1, hqB₁, hg01 i⟩
  have hB₁ss : ξ '' β ⊂ J := by
    refine ⟨hB₁J, fun hJB => ?_⟩
    obtain ⟨z, hz⟩ := hcutβ.snd.nonempty_diff
    obtain ⟨y, hy, rfl⟩ := hcutβ.snd_subset hz.1
    obtain ⟨p, hp, hpy⟩ := hJB hy
    have hχy : χ y = p := by rw [← hpy, hχξ p (hβM hp)]
    exact hz.2 (hcutβ.inter_eq.subset ⟨hχy ▸ hp, hz.1⟩)
  have hB₁ball : IsPLBall 1 (ξ '' β) :=
    hJs.isPLBall_one_of_isClosed_of_isConnected_of_ssubset hB₁cl hB₁conn hB₁nt hB₁ss
  obtain ⟨γ₁', hγ₁'⟩ := exists_isPLHomeomorphOn_Icc_of_isPLBall_one hB₁ball
  have hWeq : ξ '' β \ {g i 0, g i 1} = ξ '' (β \ {χ (g i 0), χ (g i 1)}) := by
    ext y
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hpne⟩
      refine ⟨p, ⟨hp, fun hpe => hpne ?_⟩, rfl⟩
      rcases hpe with rfl | rfl
      · exact Or.inl hξp
      · exact Or.inr hξq
    · rintro ⟨p, ⟨hp, hpne⟩, rfl⟩
      refine ⟨⟨p, hp, rfl⟩, fun hpe => hpne ?_⟩
      rcases hpe with hpe | hpe
      · left
        rw [← hχξ p (hβM hp), hpe]
      · right
        have hpe' : ξ p = g i 1 := hpe
        rw [← hχξ p (hβM hp), hpe']
        exact mem_singleton _
  have hW : IsConnected (ξ '' β \ {g i 0, g i 1}) := by
    rw [hWeq]
    exact hcutβ.fst.isConnected_diff.image ξ (hξ.mono (sdiff_subset.trans hβM))
  have hWcl : closure (ξ '' β \ {g i 0, g i 1}) = ξ '' β := by
    refine Subset.antisymm (closure_minimal sdiff_subset hB₁cl) ?_
    rw [hWeq]
    have h1 : ξ '' closure (β \ {χ (g i 0), χ (g i 1)}) ⊆
        closure (ξ '' (β \ {χ (g i 0), χ (g i 1)})) :=
      (hξ.mono (by rw [hcutβ.fst.closure_diff_eq]; exact hβM)).image_closure
    rwa [hcutβ.fst.closure_diff_eq] at h1
  have hends1 := sdiff_subset_endpoints_of_isConnected_of_closure_eq hγ₁' hW hWcl
  have hp1 : g i 0 ∈ ({γ₁' 0, γ₁' 1} : Set E3) := hends1 ⟨hpB₁, fun h' => h'.2 (Or.inl rfl)⟩
  have hq1 : g i 1 ∈ ({γ₁' 0, γ₁' 1} : Set E3) := hends1 ⟨hqB₁, fun h' => h'.2 (Or.inr rfl)⟩
  obtain ⟨γ₁, hγ₁, hγ₁0, hγ₁1⟩ : ∃ γ₁ : ℝ → E3, IsPLHomeomorphOn γ₁ (Icc 0 1) (ξ '' β) ∧
      γ₁ 0 = g i 0 ∧ γ₁ 1 = g i 1 := by
    rcases hp1 with hp1 | hp1
    · refine ⟨γ₁', hγ₁', hp1.symm, ?_⟩
      rcases hq1 with hq1 | hq1
      · exact absurd (hp1.trans hq1.symm) (hg01 i)
      · exact hq1.symm
    · refine ⟨γ₁' ∘ AffineMap.lineMap (k := ℝ) (1 : ℝ) (0 : ℝ), hγ₁'.comp_lineMap_one_zero, ?_, ?_⟩
      · simp only [Function.comp_apply, AffineMap.lineMap_apply_zero]
        exact hp1.symm
      · simp only [Function.comp_apply, AffineMap.lineMap_apply_one]
        rcases hq1 with hq1 | hq1
        · exact hq1.symm
        · exact absurd (hp1.trans hq1.symm) (hg01 i)
  have hBB₁ : i.1 ∩ ξ '' β = {g i 0, g i 1} := by
    apply Subset.antisymm
    · rintro _ ⟨hyB, p, hp, rfl⟩
      have hpB : p ∈ χ '' i.1 := by
        rw [← hχξ p (hβM hp)]
        exact mem_image_of_mem χ hyB
      rcases hβT.subset ⟨hp, hpB⟩ with rfl | rfl
      · exact Or.inl hξp
      · exact Or.inr hξq
    · rintro y (rfl | rfl)
      · exact ⟨(hg i).bijOn.mapsTo h0I, hpB₁⟩
      · exact ⟨(hg i).bijOn.mapsTo h1I, hqB₁⟩
  have hJ₁ : IsPLSphere 1 (i.1 ∪ ξ '' β) :=
    isPLSphere_one_union_of_isPLHomeomorphOn_Icc (hg i) hγ₁ hγ₁0 hγ₁1 hBB₁
  have hJ₁M : i.1 ∪ ξ '' β ⊆ M := union_subset hBM (hB₁J.trans hJM)
  have hχJ₁ : χ '' (i.1 ∪ ξ '' β) = β ∪ χ '' i.1 := by
    rw [image_union, hχB₁, union_comm]
  obtain ⟨rB, hrB, hrBb, hDM, hDmem⟩ := exists_isPLHomeomorphOn_chart_closure_inside
    hpc.regular hχ hξ hξχ hJ₁ hJ₁M (hχJ₁ ▸ hclR)
  rw [hχJ₁] at hrB hDM hDmem
  have hJ₁D : i.1 ∪ ξ '' β ⊆ ξ '' closure (Schoenflies.inside (β ∪ χ '' i.1)) := by
    rw [← hrBb, ← hrB.image_eq]
    exact image_mono fun x hx => hx.1
  have hBX : i.1 ∩ frontier XK.space = {g i 0, g i 1} := (hgend i).symm
  refine ⟨i.1, hBCs, ξ '' β, ξ '' closure (Schoenflies.inside (β ∪ χ '' i.1)), γ₁, rB, hBe,
    hγ₁, by rw [hγ₁0, hγ₁1, hBX], hB₁J.trans inter_subset_right, by rw [hBB₁, hBX], hrB, hrBb,
    fun y hy => hEEc (hDM hy).1, fun y hy => ⟨hEN (hDM hy).1, fun hyK => (hDM hy).2 ?_⟩, ?_, ?_⟩
  · exact hEK.subset ⟨hEEc (hDM hy).1, hyK⟩
  · apply Subset.antisymm
    · rintro y ⟨hyD, hyX⟩
      have hyM := hDM hyD
      have hyJ : y ∈ J := ⟨hEEc hyM.1, hyX⟩
      have hcl := (hDmem y hyM).mp hyD
      have hχβ : χ y ∈ β := hclγ.subset ⟨hcl, mem_image_of_mem χ hyJ⟩
      exact ⟨χ y, hχβ, hξχ y hyM⟩
    · exact subset_inter (subset_union_right.trans hJ₁D) (hB₁J.trans inter_subset_right)
  · apply Subset.antisymm
    · rintro y ⟨hyD, hyΔ⟩
      have hyM := hDM hyD
      obtain ⟨S, hS, hyS⟩ := mem_sUnion.mp (hA.subset ⟨hyΔ, mem_iUnion₂.mpr
        ⟨e, ⟨he, hcard⟩, hEEc hyM.1⟩⟩)
      have hSpre : IsPreconnected S := by
        obtain ⟨gS, hgS, -⟩ := hCs S hS
        rw [← hgS.image_eq]
        exact (convex_Icc (0 : ℝ) 1).isPreconnected.image gS hgS.isPiecewiseAffineOn.continuousOn
      have hSe : S ⊆ Ec e := hd.subset_pseudoCell_of_isPreconnected hSpre (hCsA S hS) he hcard
        ⟨y, hyS, hEEc hyM.1⟩
      by_cases hSi : (⟨S, hS, hSe⟩ : ι) = i
      · rw [← hSi]
        exact hyS
      · exact absurd ((hDmem y hyM).mp hyD) (Set.disjoint_left.mp (hothers _ hSi)
          (mem_image_of_mem χ hyS))
    · exact subset_inter (subset_union_left.trans hJ₁D) (hCsΔ i.1 hBCs)

end ArcDisk

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PseudoCellArcDisk.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PseudoCellArcDiskSides.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem isPreconnected_insert_invert_compl_ball {a : Schoenflies.Plane}
    (ha : a ∈ Metric.ball (0 : Schoenflies.Plane) 1) :
    IsPreconnected (insert a (Schoenflies.invert a '' (Metric.ball 0 1)ᶜ)) := by
  have hrank : 1 < Module.rank ℝ Schoenflies.Plane := by
    rw [← Module.finrank_eq_rank]
    norm_num
  have hs : IsPreconnected (Schoenflies.invert a '' (Metric.closedBall 0 1)ᶜ) := by
    refine (Topology.isPathConnected_compl_closedBall hrank 0 1).isConnected.isPreconnected.image
      _ ((Schoenflies.continuousOn_invert a).mono fun w hw hwa => ?_)
    rw [mem_singleton_iff] at hwa
    subst hwa
    exact hw (Metric.ball_subset_closedBall ha)
  refine hs.subset_closure ?_ ?_
  · exact (image_mono (compl_subset_compl.mpr Metric.ball_subset_closedBall)).trans
      (subset_insert _ _)
  · intro p hp
    rcases hp with hpa | ⟨w, hw, rfl⟩
    · rw [hpa, Metric.mem_closure_iff]
      intro ε hε
      set R : ℝ := ‖a‖ + 1 + ε⁻¹ with hRdef
      let u : Schoenflies.Plane := EuclideanSpace.single 0 1
      have hu : ‖u‖ = 1 := by simp [u]
      have hwnorm : ‖R • u‖ = R := by
        rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
      refine ⟨Schoenflies.invert a (R • u), ⟨R • u, ?_, rfl⟩, ?_⟩
      · rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, hwnorm, not_le]
        have : 0 < ε⁻¹ := inv_pos.mpr hε
        linarith [norm_nonneg a]
      · rw [dist_comm, Schoenflies.dist_invert_center]
        have hdist : ε⁻¹ < dist (R • u) a := by
          have h1 : ‖R • u‖ - ‖a‖ ≤ dist (R • u) a := by
            rw [dist_eq_norm]
            exact norm_sub_norm_le _ _
          rw [hwnorm] at h1
          linarith
        have hpos : 0 < ε⁻¹ := inv_pos.mpr hε
        calc (dist (R • u) a)⁻¹ < (ε⁻¹)⁻¹ := inv_strictAnti₀ hpos hdist
          _ = ε := inv_inv ε
    · have hwa : w ≠ a := fun hwp => hw (hwp ▸ ha)
      have hwcl : w ∈ closure (Metric.closedBall (0 : Schoenflies.Plane) 1)ᶜ := by
        rw [closure_compl, interior_closedBall (0 : Schoenflies.Plane) one_ne_zero]
        exact hw
      exact ((Schoenflies.continuousAt_invert hwa).continuousWithinAt).mem_closure_image hwcl

section ArcDiskSides

variable {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3} {C : E3 → Set E3}
  {D Dbd Ec Eint Ebd : Finset E3 → Set E3} {h : E3 → E3} {Cpp : E3 → Set E3}
  {XK : Geometry.SimplicialComplex ℝ E3}

theorem IsPolyhedralTubeNeighborhood.exists_arc_eDisk
    (hd : IsHandleDecompositionOfTube K N C D Dbd h N' Ec Eint Ebd Cpp)
    (h2 : IsPolyhedralTubeNeighborhood K h N' Ec Eint Ebd XK)
    (h34 : HasSinglePolygonTraces K h Ec XK.space) {e : Finset E3} (he : e ∈ K.faces)
    (hcard : e.card = 2) {Δ : Set E3} (hΔN : Δ ⊆ interior N' \ h '' K.space)
    (hside : Δ \ frontier XK.space ⊆ interior XK.space ∨ Δ \ frontier XK.space ⊆ XK.spaceᶜ)
    {Cs : Set (Set E3)} (hfin : Cs.Finite) (hdisj : Cs.PairwiseDisjoint id)
    (hA : Δ ∩ (⋃ e ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2}, Ec e) = ⋃₀ Cs)
    (hCs : ∀ S ∈ Cs, ∃ g : ℝ → E3, IsPLHomeomorphOn g (Icc 0 1) S ∧
      ({g 0, g 1} : Set E3) = S ∩ frontier XK.space)
    {B₀ : Set E3} (hB₀ : B₀ ∈ Cs) (hB₀e : B₀ ⊆ Ec e) :
    ∃ B ∈ Cs, ∃ (B₁ DB : Set E3) (γ₁ : ℝ → E3) (rB : (Fin 3 → ℝ) → E3),
      B ⊆ Ec e ∧ IsPLHomeomorphOn γ₁ (Icc 0 1) B₁ ∧
      ({γ₁ 0, γ₁ 1} : Set E3) = B ∩ frontier XK.space ∧ B₁ ⊆ frontier XK.space ∧
      B ∩ B₁ = B ∩ frontier XK.space ∧ IsPLHomeomorphOn rB (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) DB ∧
      rB '' stdSimplexBoundary 2 = B ∪ B₁ ∧ DB ⊆ Ec e ∧ DB ⊆ interior N' \ h '' K.space ∧
      DB ∩ frontier XK.space = B₁ ∧ DB ∩ Δ = B := by
  classical
  set A := ⋃ e ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2}, Ec e with hAdef
  have : Finite XK.faces := h2.facesFinite.to_subtype
  have hpc := hd.pseudoCell e he hcard
  obtain ⟨Ψ, Φ, hΨc, hΦc, hΨb, hΦb, hΦΨ, hΨΦ, -⟩ := hpc.isOpenCell.exists_planarChart
  have hΨi : InjOn Ψ (Eint e) := fun x hx y hy hxy => by rw [← hΦΨ x hx, ← hΦΨ y hy, hxy]
  have hPE : h (e.centroid ℝ id) ∈ Eint e := hpc.centerMem
  have hEEc : Eint e ⊆ Ec e := by
    rw [hpc.carrierEq]
    exact subset_union_left
  have hT := h2.trace_subset hd he hcard
  obtain ⟨hJs, DJint, hcell, hsd, hP⟩ := h34 e he hcard
  have hDJint : DJint ⊆ Ec e ∩ XK.space := by
    obtain ⟨θ, hθ⟩ := id hcell
    rw [hθ]
    rintro _ ⟨w, -, rfl⟩
    exact w.2
  obtain ⟨hEXsub, himg⟩ := hpc.subset_and_image_eq_inside hΨc hΦc hΨb hΦb hΦΨ hΨΦ hcell
    inter_subset_left (hsd.symm ▸ hJs) (hsd.symm ▸ hT.trans sdiff_subset) hP hPE
  rw [hsd] at himg
  have hainside : Ψ (h (e.centroid ℝ id)) ∈ Schoenflies.inside (Ψ '' (Ec e ∩ frontier XK.space)) :=
    himg ▸ mem_image_of_mem Ψ hP
  have hγ : Schoenflies.IsJordanCurve (Ψ '' (Ec e ∩ frontier XK.space)) :=
    isJordanCurve_image_of_isPLSphere_one hJs (hT.trans sdiff_subset) hΨc hΨi
  have hmemin : ∀ y ∈ Eint e,
      (Ψ y ∈ Schoenflies.inside (Ψ '' (Ec e ∩ frontier XK.space)) ↔ y ∈ DJint) := by
    intro y hy
    rw [← himg]
    constructor
    · rintro ⟨z, hz, hzy⟩
      rwa [← hΨi (hEXsub (hDJint hz)) hy hzy]
    · exact fun hyD => ⟨y, hyD, rfl⟩
  have hCsΔ : ∀ S ∈ Cs, S ⊆ Δ := fun S hS y hy =>
    ((hA.symm ▸ mem_sUnion_of_mem hy hS : y ∈ Δ ∩ A)).1
  have hSE : ∀ S ∈ Cs, S ⊆ Ec e → S ⊆ Eint e := by
    intro S hS hSe y hy
    have hyN := hΔN (hCsΔ S hS hy)
    have hEc : y ∈ Eint e ∪ Ebd e := hpc.carrierEq ▸ hSe hy
    refine hEc.resolve_right fun hbd => ?_
    rw [← hd.rimFrontier e he hcard] at hbd
    exact Set.disjoint_left.mp disjoint_interior_frontier hyN.1 hbd.2
  have hΨM : ContinuousOn Ψ (Eint e \ {h (e.centroid ℝ id)}) := hΨc.mono sdiff_subset
  have hΨne : ∀ y ∈ Eint e \ {h (e.centroid ℝ id)}, Ψ y ≠ Ψ (h (e.centroid ℝ id)) :=
    fun y hy hyP => hy.2 (hΨi hy.1 hPE hyP)
  rcases hside with hin | hout
  · refine h2.exists_arc_eDisk_of_chart hd h34 he hcard hΔN hfin hdisj hA hCs hB₀ hB₀e hΨM
      (hΦc.mono (image_subset_iff.mpr fun x hx => hΨb hx.1)) (fun x hx => hΦΨ x hx.1) hainside
      (fun ⟨y, hy, hyP⟩ => hΨne y hy hyP) ?_ isPreconnected_singleton (mem_singleton _)
      (Set.disjoint_left.mpr fun p hp ⟨y, hy, hyp⟩ =>
        hΨne y hy (hyp.trans (mem_singleton_iff.mp hp))) ?_
    · intro S hS hSe
      rintro _ ⟨y, ⟨hyS, hyX⟩, rfl⟩
      have hyE := hSE S hS hSe hyS
      refine (hmemin y hyE).mpr ?_
      have hyi : y ∈ interior XK.space := hin ⟨hCsΔ S hS hyS, hyX⟩
      have hyEX : y ∈ Ec e ∩ XK.space := ⟨hEEc hyE, interior_subset hyi⟩
      by_contra hn
      have hyJ : y ∈ Ec e ∩ frontier XK.space := hsd ▸ ⟨hyEX, hn⟩
      exact Set.disjoint_left.mp disjoint_interior_frontier hyi hyJ.2
    · rintro p ⟨hp, hpa⟩
      have hpb : p ∈ Metric.ball (0 : Schoenflies.Plane) 1 :=
        closure_inside_subset_ball hγ (image_subset_iff.mpr fun x hx => hΨb (hT hx).1) hp
      refine ⟨Φ p, ⟨hΦb hpb, fun hΦP => hpa ?_⟩, hΨΦ p hpb⟩
      rw [← hΨΦ p hpb, mem_singleton_iff.mp hΦP]
      exact mem_singleton _
  · set a := Ψ (h (e.centroid ℝ id)) with hadef
    have hab : a ∈ Metric.ball (0 : Schoenflies.Plane) 1 := hΨb hPE
    have hsides := Schoenflies.inversion_sides (fun _ hA' => Schoenflies.arc_complement hA')
      hγ hainside
    have hχimg : (Schoenflies.invert a ∘ Ψ) '' (Ec e ∩ frontier XK.space) =
        Schoenflies.invert a '' (Ψ '' (Ec e ∩ frontier XK.space)) := image_comp _ _ _
    have hainv : a ∈ Schoenflies.inside
        ((Schoenflies.invert a ∘ Ψ) '' (Ec e ∩ frontier XK.space)) := by
      rw [hχimg]
      exact Schoenflies.mem_inside_invert_image (fun _ hA' => Schoenflies.arc_complement hA')
        hγ hainside
    have hχne : ∀ y ∈ Eint e \ {h (e.centroid ℝ id)}, (Schoenflies.invert a ∘ Ψ) y ≠ a :=
      fun y hy hya => hΨne y hy (Schoenflies.invert_eq_center_iff.mp hya)
    have hχc : ContinuousOn (Schoenflies.invert a ∘ Ψ) (Eint e \ {h (e.centroid ℝ id)}) :=
      (Schoenflies.continuousOn_invert a).comp hΨM fun y hy hya => hΨne y hy hya
    have hξc : ContinuousOn (Φ ∘ Schoenflies.invert a)
        ((Schoenflies.invert a ∘ Ψ) '' (Eint e \ {h (e.centroid ℝ id)})) := by
      refine hΦc.comp ((Schoenflies.continuousOn_invert a).mono ?_) ?_
      · rintro _ ⟨y, hy, rfl⟩ hya
        exact hχne y hy hya
      · rintro _ ⟨y, hy, rfl⟩
        change Schoenflies.invert a (Schoenflies.invert a (Ψ y)) ∈ Metric.ball 0 1
        rw [Schoenflies.invert_invert]
        exact hΨb hy.1
    refine h2.exists_arc_eDisk_of_chart hd h34 he hcard hΔN hfin hdisj hA hCs hB₀ hB₀e hχc hξc
      (fun x hx => by
        change Φ (Schoenflies.invert a (Schoenflies.invert a (Ψ x))) = x
        rw [Schoenflies.invert_invert, hΦΨ x hx.1]) hainv
      (fun ⟨y, hy, hya⟩ => hχne y hy hya) ?_ (isPreconnected_insert_invert_compl_ball hab)
      (mem_insert _ _) ?_ ?_
    · intro S hS hSe
      rintro _ ⟨y, ⟨hyS, hyX⟩, rfl⟩
      have hyE := hSE S hS hSe hyS
      have hyout : y ∉ XK.space := hout ⟨hCsΔ S hS hyS, hyX⟩
      have hΨy : Ψ y ∈ Schoenflies.outside (Ψ '' (Ec e ∩ frontier XK.space)) := by
        have hΨyC : Ψ y ∈ Schoenflies.inside (Ψ '' (Ec e ∩ frontier XK.space)) ∪
            Schoenflies.outside (Ψ '' (Ec e ∩ frontier XK.space)) := by
          rw [Schoenflies.inside_union_outside]
          rintro ⟨z, hz, hzy⟩
          have hzy' := hΨi (hT hz).1 hyE hzy
          exact hyout (hzy' ▸ (isPolyhedron_space XK).isClosed.frontier_subset hz.2)
        exact hΨyC.resolve_left fun hin' => hyout (hDJint ((hmemin y hyE).mp hin')).2
      have h1 : Schoenflies.invert a (Ψ y) ∈
          Schoenflies.invert a '' Schoenflies.outside (Ψ '' (Ec e ∩ frontier XK.space)) :=
        mem_image_of_mem _ hΨy
      rw [hsides.2.1] at h1
      rw [hχimg]
      exact h1.1
    · refine Set.disjoint_left.mpr ?_
      rintro p (rfl | ⟨w, hw, rfl⟩) ⟨y, hy, hyp⟩
      · exact hχne y hy hyp
      · have hwy : w = Ψ y := by
          have := congrArg (Schoenflies.invert a) hyp
          simp only [Function.comp_apply, Schoenflies.invert_invert] at this
          exact this.symm
        exact hw (hwy ▸ hΨb hy.1)
    · rintro p ⟨-, hpH⟩
      have hpa : p ≠ a := fun hpa => hpH (Or.inl hpa)
      have hwb : Schoenflies.invert a p ∈ Metric.ball (0 : Schoenflies.Plane) 1 := by
        by_contra hn
        exact hpH (Or.inr ⟨Schoenflies.invert a p, hn, Schoenflies.invert_invert a p⟩)
      refine ⟨Φ (Schoenflies.invert a p), ⟨hΦb hwb, fun hΦP => ?_⟩, ?_⟩
      · have h1 : Schoenflies.invert a p = a := by
          rw [← hΨΦ _ hwb, mem_singleton_iff.mp hΦP]
        exact hpa (Schoenflies.invert_eq_center_iff.mp h1)
      · change Schoenflies.invert a (Ψ (Φ (Schoenflies.invert a p))) = p
        rw [hΨΦ _ hwb, Schoenflies.invert_invert]

end ArcDiskSides

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PseudoCellArcDiskSides.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PlanarGraphRegion.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

def planePoint (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]

theorem planePoint_apply_zero (x y : ℝ) : planePoint x y 0 = x := rfl

theorem planePoint_apply_one (x y : ℝ) : planePoint x y 1 = y := rfl

def graphRegion (a : ℝ → ℝ) (s t : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {w | w 1 ∈ Icc s t ∧ 0 ≤ w 0 ∧ w 0 ≤ a (w 1)}

def graphArc (a : ℝ → ℝ) (s t : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {w | w 1 ∈ Icc s t ∧ w 0 = a (w 1)}

theorem coordPair_apply (w : EuclideanSpace ℝ (Fin 2)) :
    (((EuclideanSpace.projₗ (0 : Fin 2)).prod
      (EuclideanSpace.projₗ (1 : Fin 2))).toAffineMap) w = (w 0, w 1) := rfl

theorem isHPolytope_coordBox (b c s t : ℝ) :
    IsHPolytope {w : EuclideanSpace ℝ (Fin 2) | w 0 ∈ Icc b c ∧ w 1 ∈ Icc s t} := by
  have hP : IsHPolytope
      ((((EuclideanSpace.projₗ (0 : Fin 2)).prod
        (EuclideanSpace.projₗ (1 : Fin 2))).toAffineMap) ⁻¹' (Icc b c ×ˢ Icc s t)) := by
    refine ((isHPolytope_Icc (a := b) (b := c)).prod
      (isHPolytope_Icc (a := s) (b := t))).preimage_affineMap_of_injective _ ?_
    intro w v h
    rw [coordPair_apply, coordPair_apply, Prod.mk.injEq] at h
    refine PiLp.ext ?_
    rw [Fin.forall_fin_two]
    exact ⟨h.1, h.2⟩
  convert hP using 1
  ext w
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem isHPolytope_graphRegion_of_affineOn {a : ℝ → ℝ} {s t p q : ℝ}
    (haff : ∀ v ∈ Icc s t, a v = p * v + q) : IsHPolytope (graphRegion a s t) := by
  have hcut := (isHPolytope_coordBox 0 (max (p * s + q) (p * t + q)) s t).inter_affine_le
    (LinearMap.toAffineMap (EuclideanSpace.projₗ (0 : Fin 2) -
      p • EuclideanSpace.projₗ (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)) q
  convert hcut using 1
  ext w
  constructor
  · rintro ⟨⟨hs, ht⟩, h0, h1⟩
    rw [haff (w 1) ⟨hs, ht⟩] at h1
    refine ⟨⟨⟨h0, ?_⟩, hs, ht⟩, ?_⟩
    · rcases le_or_gt 0 p with hp | hp
      · have hmul : 0 ≤ p * (t - w 1) := mul_nonneg hp (by linarith)
        exact le_trans (by linarith) (le_max_right _ _)
      · have hmul : 0 ≤ (-p) * (w 1 - s) := mul_nonneg (by linarith) (by linarith)
        exact le_trans (by linarith) (le_max_left _ _)
    · change w 0 - p * w 1 ≤ q
      linarith
  · rintro ⟨⟨⟨h0, -⟩, hs, ht⟩, hc⟩
    have hc' : w 0 - p * w 1 ≤ q := hc
    refine ⟨⟨hs, ht⟩, h0, ?_⟩
    rw [haff (w 1) ⟨hs, ht⟩]
    linarith

theorem isOpen_openGraphRegion (s t p q : ℝ) :
    IsOpen {w : EuclideanSpace ℝ (Fin 2) | s < w 1 ∧ w 1 < t ∧ 0 < w 0 ∧ w 0 < p * w 1 + q} := by
  have hc0 : Continuous fun w : EuclideanSpace ℝ (Fin 2) => w 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous
  have hc1 : Continuous fun w : EuclideanSpace ℝ (Fin 2) => w 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous
  exact (isOpen_lt (continuous_const (y := s)) hc1).inter
    ((isOpen_lt hc1 (continuous_const (y := t))).inter
    ((isOpen_lt (continuous_const (y := (0 : ℝ))) hc0).inter
      (isOpen_lt hc0 ((continuous_const.mul hc1).add continuous_const))))

theorem interior_graphRegion_nonempty {a : ℝ → ℝ} {s t p q u : ℝ}
    (haff : ∀ v ∈ Icc s t, a v = p * v + q) (hu : u ∈ Ioo s t) (hau : 0 < a u) :
    (interior (graphRegion a s t)).Nonempty := by
  have hau' : a u = p * u + q := haff u ⟨hu.1.le, hu.2.le⟩
  refine ⟨planePoint (a u / 2) u, interior_maximal ?_ (isOpen_openGraphRegion s t p q) ?_⟩
  · rintro w ⟨h1, h2, h3, h4⟩
    refine ⟨⟨h1.le, h2.le⟩, h3.le, ?_⟩
    rw [haff (w 1) ⟨h1.le, h2.le⟩]
    exact h4.le
  · refine ⟨hu.1, hu.2, ?_, ?_⟩
    · change (0 : ℝ) < a u / 2
      linarith
    · change a u / 2 < p * u + q
      linarith

theorem isPLBall_two_graphRegion_of_affineOn {a : ℝ → ℝ} {s t p q u : ℝ}
    (haff : ∀ v ∈ Icc s t, a v = p * v + q) (hu : u ∈ Ioo s t) (hau : 0 < a u) :
    IsPLBall 2 (graphRegion a s t) := by
  have h := (isHPolytope_graphRegion_of_affineOn haff).isPLBall
    (interior_graphRegion_nonempty haff hu hau)
  rwa [finrank_euclideanSpace_fin] at h

theorem forall_add_single_mem_of_mem_interior {C : Set (EuclideanSpace ℝ (Fin 2))}
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ interior C) (i : Fin 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, |δ| < ε → w + PiLp.single 2 i δ ∈ C := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior w hw
  refine ⟨ε, hε, fun δ hδ => interior_subset (hball ?_)⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, PiLp.norm_single]
  simpa using hδ

theorem notMem_interior_of_forall_le {C : Set (EuclideanSpace ℝ (Fin 2))} {i : Fin 2} {r : ℝ}
    (hC : ∀ x ∈ C, x i ≤ r) {w : EuclideanSpace ℝ (Fin 2)} (hw : r ≤ w i) : w ∉ interior C := by
  intro hmem
  obtain ⟨ε, hε, hall⟩ := forall_add_single_mem_of_mem_interior hmem i
  have h := hC _ (hall (ε / 2) (by rw [abs_of_pos (by linarith)]; linarith))
  rw [PiLp.add_apply, PiLp.single_eq_same] at h
  linarith

theorem notMem_interior_of_forall_ge {C : Set (EuclideanSpace ℝ (Fin 2))} {i : Fin 2} {r : ℝ}
    (hC : ∀ x ∈ C, r ≤ x i) {w : EuclideanSpace ℝ (Fin 2)} (hw : w i ≤ r) : w ∉ interior C := by
  intro hmem
  obtain ⟨ε, hε, hall⟩ := forall_add_single_mem_of_mem_interior hmem i
  have h := hC _ (hall (-(ε / 2)) (by rw [abs_of_neg (by linarith)]; linarith))
  rw [PiLp.add_apply, PiLp.single_eq_same] at h
  linarith

theorem union_graphRegion {a : ℝ → ℝ} {s t v : ℝ} (hst : s ≤ t) (htv : t ≤ v) :
    graphRegion a s t ∪ graphRegion a t v = graphRegion a s v := by
  ext w
  constructor
  · rintro (⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩)
    · exact ⟨⟨h1, h2.trans htv⟩, h3, h4⟩
    · exact ⟨⟨hst.trans h1, h2⟩, h3, h4⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    rcases le_or_gt (w 1) t with h | h
    · exact Or.inl ⟨⟨h1, h⟩, h3, h4⟩
    · exact Or.inr ⟨⟨h.le, h2⟩, h3, h4⟩

theorem inter_graphRegion {a : ℝ → ℝ} {s t v : ℝ} (hst : s ≤ t) (htv : t ≤ v) (hat : 0 < a t) :
    graphRegion a s t ∩ graphRegion a t v =
      segment ℝ (planePoint 0 t) (planePoint (a t) t) := by
  ext w
  constructor
  · rintro ⟨⟨⟨-, ht1⟩, h0, h1⟩, ⟨⟨ht2, -⟩, -, -⟩⟩
    have hw1 : w 1 = t := le_antisymm ht1 ht2
    rw [hw1] at h1
    refine ⟨1 - w 0 / a t, w 0 / a t, ?_, ?_, by ring, ?_⟩
    · have : w 0 / a t ≤ 1 := (div_le_one hat).mpr h1
      linarith
    · exact div_nonneg h0 hat.le
    · refine PiLp.ext ?_
      rw [Fin.forall_fin_two]
      constructor
      · change (1 - w 0 / a t) * (0 : ℝ) + w 0 / a t * a t = w 0
        field_simp
        ring
      · change (1 - w 0 / a t) * t + w 0 / a t * t = w 1
        rw [hw1]
        ring
  · rintro ⟨α, β, hα, hβ, hαβ, heq⟩
    have h0 : w 0 = β * a t := by
      rw [← heq]
      change α * (0 : ℝ) + β * a t = β * a t
      ring
    have h1 : w 1 = t := by
      rw [← heq]
      change α * t + β * t = t
      rw [← add_mul, hαβ, one_mul]
    have hβ1 : β ≤ 1 := by linarith
    have hle : w 0 ≤ a t := by
      rw [h0]
      nlinarith
    exact ⟨⟨⟨h1 ▸ hst, h1.le⟩, h0 ▸ mul_nonneg hβ hat.le, by rw [h1]; exact hle⟩,
      ⟨⟨h1.ge, h1 ▸ htv⟩, h0 ▸ mul_nonneg hβ hat.le, by rw [h1]; exact hle⟩⟩

theorem isPLBall_two_graphRegion_union {a : ℝ → ℝ} {s t v : ℝ} (hst : s ≤ t) (htv : t ≤ v)
    (hat : 0 < a t) (hC : IsPLBall 2 (graphRegion a s t))
    (hD : IsPLBall 2 (graphRegion a t v)) : IsPLBall 2 (graphRegion a s v) := by
  have hne : planePoint 0 t ≠ planePoint (a t) t := by
    intro h
    have h' := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h
    rw [planePoint_apply_zero, planePoint_apply_zero] at h'
    exact absurd h'.symm (ne_of_gt hat)
  have hI : IsPLBall 1 (graphRegion a s t ∩ graphRegion a t v) := by
    rw [inter_graphRegion hst htv hat]
    exact isPLBall_segment hne
  have hIC : graphRegion a s t ∩ graphRegion a t v ⊆ frontier (graphRegion a s t) := by
    rintro w ⟨hw1, hw2⟩
    exact (mem_frontier_iff_notMem_interior hw1).mpr
      (notMem_interior_of_forall_le (C := graphRegion a s t) (fun x hx => hx.1.2) hw2.1.1)
  have hID : graphRegion a s t ∩ graphRegion a t v ⊆ frontier (graphRegion a t v) := by
    rintro w ⟨hw1, hw2⟩
    exact (mem_frontier_iff_notMem_interior hw2).mpr
      (notMem_interior_of_forall_ge (C := graphRegion a t v) (fun x hx => hx.1.1) hw1.1.2)
  rw [← union_graphRegion hst htv]
  exact (isPLBall_union_and_finite_frontier_inter hC hD hI hIC hID).1

theorem lt_of_subdivision {N : ℕ} {σ : ℕ → ℝ} (hσ : ∀ k ≤ N, σ k < σ (k + 1)) :
    σ 0 < σ (N + 1) := by
  induction N with
  | zero => exact hσ 0 le_rfl
  | succ n ih => exact lt_trans (ih fun k hk => hσ k (by omega)) (hσ (n + 1) le_rfl)

theorem isPLBall_two_graphRegion_of_subdivision {N : ℕ} {σ : ℕ → ℝ} {a : ℝ → ℝ}
    (hσ : ∀ k ≤ N, σ k < σ (k + 1))
    (haff : ∀ k ≤ N, ∃ p q : ℝ, ∀ u ∈ Icc (σ k) (σ (k + 1)), a u = p * u + q)
    (hpos : ∀ u ∈ Ioo (σ 0) (σ (N + 1)), 0 < a u) :
    IsPLBall 2 (graphRegion a (σ 0) (σ (N + 1))) := by
  induction N with
  | zero =>
    obtain ⟨p, q, hpq⟩ := haff 0 le_rfl
    have hlt : σ 0 < σ (0 + 1) := hσ 0 le_rfl
    exact isPLBall_two_graphRegion_of_affineOn (u := (σ 0 + σ (0 + 1)) / 2) hpq
      ⟨by linarith, by linarith⟩ (hpos _ ⟨by linarith, by linarith⟩)
  | succ n ih =>
    have hmid : σ 0 < σ (n + 1) := lt_of_subdivision fun k hk => hσ k (by omega)
    have hlast : σ (n + 1) < σ (n + 1 + 1) := hσ (n + 1) le_rfl
    have hIH : IsPLBall 2 (graphRegion a (σ 0) (σ (n + 1))) :=
      ih (fun k hk => hσ k (by omega)) (fun k hk => haff k (by omega))
        fun u hu => hpos u ⟨hu.1, by linarith [hu.2]⟩
    obtain ⟨p, q, hpq⟩ := haff (n + 1) le_rfl
    have hD : IsPLBall 2 (graphRegion a (σ (n + 1)) (σ (n + 1 + 1))) :=
      isPLBall_two_graphRegion_of_affineOn (u := (σ (n + 1) + σ (n + 1 + 1)) / 2) hpq
        ⟨by linarith, by linarith⟩ (hpos _ ⟨by linarith, by linarith⟩)
    exact isPLBall_two_graphRegion_union hmid.le hlast.le (hpos _ ⟨hmid, hlast⟩) hIH hD

theorem IsPLBall.closure_inside_frontier {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : IsPLBall 2 C) : closure (Schoenflies.inside (frontier C)) = C :=
  PlanarJordan.closure_inside_frontier_eq_of_isCompact hC.isPolyhedron.isCompact
    (isJordanCurve_of_isPLSphere_one hC.isPLSphere_frontier) hC.interior_nonempty

theorem isPLBall_two_and_closure_inside_frontier_graphRegion {N : ℕ} {σ : ℕ → ℝ} {a : ℝ → ℝ}
    (hσ0 : σ 0 = 0) (hσN : σ (N + 1) = 1) (hσ : ∀ k ≤ N, σ k < σ (k + 1))
    (haff : ∀ k ≤ N, ∃ p q : ℝ, ∀ u ∈ Icc (σ k) (σ (k + 1)), a u = p * u + q)
    (hpos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < a u) :
    IsPLBall 2 (graphRegion a 0 1) ∧
      closure (Schoenflies.inside (frontier (graphRegion a 0 1))) = graphRegion a 0 1 := by
  have hball : IsPLBall 2 (graphRegion a 0 1) := by
    have h := isPLBall_two_graphRegion_of_subdivision hσ haff (by rw [hσ0, hσN]; exact hpos)
    rwa [hσ0, hσN] at h
  exact ⟨hball, hball.closure_inside_frontier⟩

theorem continuousOn_of_subdivision {N : ℕ} {σ : ℕ → ℝ} {a : ℝ → ℝ}
    (hσ : ∀ k ≤ N, σ k < σ (k + 1))
    (haff : ∀ k ≤ N, ∃ p q : ℝ, ∀ u ∈ Icc (σ k) (σ (k + 1)), a u = p * u + q) :
    ContinuousOn a (Icc (σ 0) (σ (N + 1))) := by
  induction N with
  | zero =>
    obtain ⟨p, q, hpq⟩ := haff 0 le_rfl
    exact ContinuousOn.congr
      ((continuous_const.mul continuous_id').add continuous_const).continuousOn hpq
  | succ n ih =>
    have hIH := ih (fun k hk => hσ k (by omega)) fun k hk => haff k (by omega)
    obtain ⟨p, q, hpq⟩ := haff (n + 1) le_rfl
    have hlast : ContinuousOn a (Icc (σ (n + 1)) (σ (n + 1 + 1))) :=
      ContinuousOn.congr
        ((continuous_const.mul continuous_id').add continuous_const).continuousOn hpq
    rw [← Icc_union_Icc_eq_Icc (lt_of_subdivision fun k hk => hσ k (by omega)).le
      (hσ (n + 1) le_rfl).le]
    exact hIH.union_of_isClosed hlast isClosed_Icc isClosed_Icc

theorem mem_interior_graphRegion {a : ℝ → ℝ} {s t : ℝ} (hcont : ContinuousOn a (Icc s t))
    {w : EuclideanSpace ℝ (Fin 2)} (hw1 : w 1 ∈ Ioo s t) (hw0 : 0 < w 0)
    (hlt : w 0 < a (w 1)) : w ∈ interior (graphRegion a s t) := by
  have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous
  have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hIcc : Icc s t ∈ 𝓝 (w 1) :=
    mem_nhds_iff.mpr ⟨Ioo s t, Ioo_subset_Icc_self, isOpen_Ioo, hw1⟩
  have hA : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 2) => a (x 1)) w :=
    ContinuousAt.comp (g := a) (f := fun x : EuclideanSpace ℝ (Fin 2) => (x 1 : ℝ))
      (hcont.continuousAt hIcc) hc1.continuousAt
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [(isOpen_lt continuous_const hc1).mem_nhds hw1.1,
    (isOpen_lt hc1 continuous_const).mem_nhds hw1.2,
    (isOpen_lt (continuous_const (y := (0 : ℝ))) hc0).mem_nhds hw0,
    hc0.continuousAt.eventually_lt hA hlt] with x hx1 hx2 hx3 hx4
  exact ⟨⟨hx1.le, hx2.le⟩, hx3.le, hx4.le⟩

theorem eq_zero_or_eq_of_notMem_interior_graphRegion {a : ℝ → ℝ} {s t : ℝ}
    (hcont : ContinuousOn a (Icc s t)) (has : a s ≤ 0) (hat : a t ≤ 0)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ graphRegion a s t)
    (hwi : w ∉ interior (graphRegion a s t)) : w 0 = 0 ∨ w 0 = a (w 1) := by
  by_contra hcon
  have hne0 : w 0 ≠ 0 := fun h => hcon (Or.inl h)
  have hnea : w 0 ≠ a (w 1) := fun h => hcon (Or.inr h)
  obtain ⟨⟨hs, ht⟩, h0, h1⟩ := hw
  have hpos : 0 < w 0 := lt_of_le_of_ne h0 (Ne.symm hne0)
  have hlt : w 0 < a (w 1) := lt_of_le_of_ne h1 hnea
  have hnes : w 1 ≠ s := by
    intro h
    rw [h] at hlt
    linarith
  have hnet : w 1 ≠ t := by
    intro h
    rw [h] at hlt
    linarith
  exact hwi (mem_interior_graphRegion hcont
    ⟨lt_of_le_of_ne hs (Ne.symm hnes), lt_of_le_of_ne ht hnet⟩ hpos hlt)

theorem frontier_graphRegion_subset {a : ℝ → ℝ} {s t : ℝ}
    (hclosed : IsClosed (graphRegion a s t)) (hcont : ContinuousOn a (Icc s t))
    (has : a s ≤ 0) (hat : a t ≤ 0) :
    frontier (graphRegion a s t) ⊆ {w : EuclideanSpace ℝ (Fin 2) | w 0 = 0} ∪ graphArc a s t := by
  intro w hw
  have hwR : w ∈ graphRegion a s t := hclosed.frontier_subset hw
  rcases eq_zero_or_eq_of_notMem_interior_graphRegion hcont has hat hwR
    ((mem_frontier_iff_notMem_interior hwR).mp hw) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨hwR.1, h⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PlanarGraphRegion.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheoremDiskTheta.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_continuousOn_extension_of_crosscut_half {X : Set E3}
    {Pl W Bp : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsPLBall 2 W)
    (hfrW : frontier W = W ∩ frontier Pl ∪ Bp) (hBpc : IsClosed Bp) (hPlc : IsClosed Pl)
    {ρ φ : EuclideanSpace ℝ (Fin 2) → E3} (hρ : ContinuousOn ρ Pl) (hφ : ContinuousOn φ Bp)
    (hφρ : ∀ x ∈ Bp ∩ frontier Pl, φ x = ρ x) {S₁ : Set E3} (hS₁X : S₁ ⊆ X)
    (hS₁ : ρ '' (W ∩ frontier Pl) ∪ φ '' Bp ⊆ S₁)
    (hn₁ : (⟨Set.inclusion hS₁X, continuous_inclusion hS₁X⟩ : C(S₁, X)).Nullhomotopic) :
    ∃ G : EuclideanSpace ℝ (Fin 2) → E3, ContinuousOn G W ∧ MapsTo G W X ∧
      (∀ x ∈ W ∩ frontier Pl, G x = ρ x) ∧ ∀ x ∈ Bp, G x = φ x := by
  classical
  let F : EuclideanSpace ℝ (Fin 2) → E3 := Bp.piecewise φ ρ
  have hFBp : ∀ x ∈ Bp, F x = φ x := fun x hx => piecewise_eq_of_mem Bp φ ρ hx
  have hFfr : ∀ x ∈ frontier Pl, F x = ρ x := by
    intro x hx
    by_cases hxB : x ∈ Bp
    · rw [hFBp x hxB, hφρ x ⟨hxB, hx⟩]
    · exact piecewise_eq_of_notMem Bp φ ρ hxB
  have hfrPl : frontier Pl ⊆ Pl := hPlc.frontier_subset
  have hFc : ContinuousOn F (frontier W) := by
    rw [hfrW]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hW.isPolyhedron.isClosed.inter isClosed_frontier)
      hBpc
    · exact (hρ.mono (inter_subset_right.trans hfrPl)).congr fun x hx => hFfr x hx.2
    · exact hφ.congr fun x hx => hFBp x hx
  have hFS : ∀ z ∈ frontier W, F z ∈ S₁ := by
    intro z hz
    rw [hfrW] at hz
    by_cases hzB : z ∈ Bp
    · rw [hFBp z hzB]
      exact hS₁ (Or.inr (mem_image_of_mem φ hzB))
    · have hzW : z ∈ W ∩ frontier Pl := hz.resolve_right hzB
      rw [hFfr z hzW.2]
      exact hS₁ (Or.inl (mem_image_of_mem ρ hzW))
  let k : C(frontier W, S₁) := ⟨fun z => ⟨F z, hFS z z.2⟩,
    hFc.domRestrict.subtype_mk _⟩
  let b : C(frontier W, X) := ⟨fun z => ⟨F z, hS₁X (hFS z z.2)⟩,
    hFc.domRestrict.subtype_mk _⟩
  have hb : b.Nullhomotopic := by
    have heq : b = (⟨Set.inclusion hS₁X, continuous_inclusion hS₁X⟩ : C(S₁, X)).comp k := by
      ext z
      rfl
    rw [heq]
    exact hn₁.comp_left k
  have hJ : Schoenflies.IsJordanCurve (frontier W) :=
    isJordanCurve_of_isPLSphere_one hW.isPLSphere_frontier
  obtain ⟨G, hGc, hGX, hGb⟩ := exists_continuousOn_mapsTo_closure_inside_of_nullhomotopic hJ b hb
  rw [hW.closure_inside_frontier] at hGc hGX
  refine ⟨G, hGc, hGX, fun x hx => ?_, fun x hx => ?_⟩
  · have hxfr : x ∈ frontier W := by
      rw [hfrW]
      exact Or.inl hx
    rw [← hFfr x hx.2]
    exact hGb ⟨x, hxfr⟩
  · have hxfr : x ∈ frontier W := by
      rw [hfrW]
      exact Or.inr hx
    rw [← hFBp x hx]
    exact hGb ⟨x, hxfr⟩

theorem nullhomotopic_of_crosscut_halves {X : Set E3}
    {Pl U V Bp : Set (EuclideanSpace ℝ (Fin 2))} (hPl : IsPLBall 2 Pl) (hU : IsPLBall 2 U)
    (hV : IsPLBall 2 V) (hUV : U ∪ V = Pl) (hUVi : U ∩ V = Bp)
    (hfrU : frontier U = U ∩ frontier Pl ∪ Bp) (hfrV : frontier V = V ∩ frontier Pl ∪ Bp)
    {ρ φ : EuclideanSpace ℝ (Fin 2) → E3} (hρ : ContinuousOn ρ Pl) (hφ : ContinuousOn φ Bp)
    (hφρ : ∀ x ∈ Bp ∩ frontier Pl, φ x = ρ x) (hρX : MapsTo ρ (frontier Pl) X)
    {S₁ S₂ S : Set E3} (hS₁X : S₁ ⊆ X) (hS₂X : S₂ ⊆ X) (hSX : S ⊆ X)
    (hS₁ : ρ '' (U ∩ frontier Pl) ∪ φ '' Bp ⊆ S₁) (hS₂ : ρ '' (V ∩ frontier Pl) ∪ φ '' Bp ⊆ S₂)
    {σ : E3 → EuclideanSpace ℝ (Fin 2)} (hσ : ContinuousOn σ S)
    (hσS : MapsTo σ S (frontier Pl)) (hρσ : ∀ y ∈ S, ρ (σ y) = y)
    (hn₁ : (⟨Set.inclusion hS₁X, continuous_inclusion hS₁X⟩ : C(S₁, X)).Nullhomotopic)
    (hn₂ : (⟨Set.inclusion hS₂X, continuous_inclusion hS₂X⟩ : C(S₂, X)).Nullhomotopic) :
    (⟨Set.inclusion hSX, continuous_inclusion hSX⟩ : C(S, X)).Nullhomotopic := by
  classical
  have hPlc : IsClosed Pl := hPl.isPolyhedron.isClosed
  have hUc : IsClosed U := hU.isPolyhedron.isClosed
  have hVc : IsClosed V := hV.isPolyhedron.isClosed
  have hBpc : IsClosed Bp := hUVi ▸ hUc.inter hVc
  obtain ⟨GU, hGUc, hGUX, hGUρ, hGUφ⟩ := exists_continuousOn_extension_of_crosscut_half hU hfrU
    hBpc hPlc hρ hφ hφρ hS₁X hS₁ hn₁
  obtain ⟨GV, hGVc, hGVX, hGVρ, hGVφ⟩ := exists_continuousOn_extension_of_crosscut_half hV hfrV
    hBpc hPlc hρ hφ hφρ hS₂X hS₂ hn₂
  let G : EuclideanSpace ℝ (Fin 2) → E3 := U.piecewise GU GV
  have hGU : ∀ x ∈ U, G x = GU x := fun x hx => piecewise_eq_of_mem U GU GV hx
  have hGV : ∀ x ∈ V, G x = GV x := by
    intro x hx
    by_cases hxU : x ∈ U
    · have hxB : x ∈ Bp := hUVi ▸ ⟨hxU, hx⟩
      rw [hGU x hxU, hGUφ x hxB, hGVφ x hxB]
    · exact piecewise_eq_of_notMem U GU GV hxU
  have hGc : ContinuousOn G Pl := by
    rw [← hUV]
    exact ContinuousOn.union_of_isClosed (hGUc.congr hGU) (hGVc.congr hGV) hUc hVc
  have hGX : MapsTo G Pl X := by
    intro x hx
    rw [← hUV] at hx
    rcases hx with hx | hx
    · rw [hGU x hx]
      exact hGUX hx
    · rw [hGV x hx]
      exact hGVX hx
  have hfrPl : frontier Pl ⊆ Pl := hPlc.frontier_subset
  let b : C(frontier Pl, X) := ⟨fun z => ⟨ρ z, hρX z.2⟩,
    (hρ.mono hfrPl).domRestrict.subtype_mk _⟩
  have hGb : ∀ z : frontier Pl, (b z : E3) = G z := by
    intro z
    have hz : (z : EuclideanSpace ℝ (Fin 2)) ∈ U ∪ V := by
      rw [hUV]
      exact hfrPl z.2
    rcases hz with hz | hz
    · rw [hGU z hz, hGUρ z ⟨hz, z.2⟩]
      rfl
    · rw [hGV z hz, hGVρ z ⟨hz, z.2⟩]
      rfl
  have hbnull : b.Nullhomotopic := hPl.nullhomotopic_of_continuousOn hfrPl hGc hGX b hGb
  let kσ : C(S, frontier Pl) := ⟨fun y => ⟨σ y, hσS y.2⟩, hσ.domRestrict.subtype_mk _⟩
  have heq : (⟨Set.inclusion hSX, continuous_inclusion hSX⟩ : C(S, X)) = b.comp kσ := by
    refine ContinuousMap.ext fun y => Subtype.ext ?_
    exact (hρσ y y.2).symm
  rw [heq]
  exact hbnull.comp_left kσ

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheoremDiskTheta.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheoremDiskArcStep.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

section ArcStep

variable {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3} {C : E3 → Set E3}
  {D Dbd Ec Eint Ebd : Finset E3 → Set E3} {h : E3 → E3} {Cpp : E3 → Set E3}
  {XK : Geometry.SimplicialComplex ℝ E3}

theorem IsPolyhedralTubeNeighborhood.exists_isLoopTheoremDisk_arcStep
    (hd : IsHandleDecompositionOfTube K N C D Dbd h N' Ec Eint Ebd Cpp)
    (h2 : IsPolyhedralTubeNeighborhood K h N' Ec Eint Ebd XK)
    (h34 : HasSinglePolygonTraces K h Ec XK.space)
    {Δ : Set E3} (hΔ : IsLoopTheoremDisk (h '' K.space) N' (frontier XK.space) Δ)
    {Cs : Set (Set E3)} (hfin : Cs.Finite) (hdisj : Cs.PairwiseDisjoint id)
    (hA : Δ ∩ (⋃ e ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2}, Ec e) = ⋃₀ Cs)
    (hCs : ∀ S ∈ Cs, ∃ q : (Fin 2 → ℝ) → E3, IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) S ∧
      q '' stdSimplexBoundary 1 = S ∩ frontier XK.space)
    (hne : Cs.Nonempty) :
    ∃ (Δ' : Set E3) (Cs' : Set (Set E3)),
      IsLoopTheoremDisk (h '' K.space) N' (frontier XK.space) Δ' ∧ Cs' ⊆ Cs ∧ Cs' ≠ Cs ∧
        Δ' ∩ (⋃ e ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2}, Ec e) = ⋃₀ Cs' := by
  classical
  set A := ⋃ e ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2}, Ec e with hAdef
  have : Finite XK.faces := h2.facesFinite.to_subtype
  have hXc : IsClosed XK.space := (isPolyhedron_space XK).isClosed
  obtain ⟨r, hr, hΔsub, hΔB, hb, hnull⟩ := id hΔ
  have hCsI : ∀ S ∈ Cs, ∃ g : ℝ → E3, IsPLHomeomorphOn g (Icc 0 1) S ∧
      ({g 0, g 1} : Set E3) = S ∩ frontier XK.space := fun S hS => by
    obtain ⟨q, hq, hqb⟩ := hCs S hS
    exact exists_isPLHomeomorphOn_Icc_of_stdSimplex_one hq hqb
  have hCsΔ : ∀ S ∈ Cs, S ⊆ Δ := fun S hS y hy =>
    ((hA.symm ▸ mem_sUnion_of_mem hy hS : y ∈ Δ ∩ A)).1
  have hCsA : ∀ S ∈ Cs, S ⊆ A := fun S hS y hy =>
    ((hA.symm ▸ mem_sUnion_of_mem hy hS : y ∈ Δ ∩ A)).2
  have hCspoly : ∀ S ∈ Cs, IsPolyhedron S := fun S hS => by
    obtain ⟨g, hg, -⟩ := hCsI S hS
    exact IsPLBall.isPolyhedron (n := 1) ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hg)
  have hCspre : ∀ S ∈ Cs, IsPreconnected S := fun S hS => by
    obtain ⟨g, hg, -⟩ := hCsI S hS
    rw [← hg.image_eq]
    exact (convex_Icc (0 : ℝ) 1).isPreconnected.image g hg.isPiecewiseAffineOn.continuousOn
  have hV : IsOpen (interior N' \ h '' K.space) :=
    isOpen_interior.sdiff hd.tube.isCompact_image_space.isClosed
  obtain ⟨Pl, ρ, hPl, hρ, hρb⟩ := hr.exists_planarModel
  set σρ := Function.invFunOn ρ Pl with hσρdef
  have hσρ : IsPLHomeomorphOn σρ Δ Pl := hρ.symm
  have hρσ : ∀ y ∈ Δ, ρ (σρ y) = y := fun y hy => hρ.bijOn.invOn_invFunOn.2 hy
  have hσρρ : ∀ x ∈ Pl, σρ (ρ x) = x := fun x hx => hρ.bijOn.invOn_invFunOn.1 hx
  have hρc : ContinuousOn ρ Pl := hρ.isPiecewiseAffineOn.continuousOn
  have hσρc : ContinuousOn σρ Δ := hσρ.isPiecewiseAffineOn.continuousOn
  have hρinj : InjOn ρ Pl := hρ.bijOn.injOn
  have hPlc : IsCompact Pl := hPl.isPolyhedron.isCompact
  have hPlcl : IsClosed Pl := hPlc.isClosed
  have hfrPl : frontier Pl ⊆ Pl := hPlcl.frontier_subset
  have hPlΔ : ∀ {T : Set (EuclideanSpace ℝ (Fin 2))}, T ⊆ Pl → ρ '' T ⊆ Δ :=
    fun hT => (image_mono hT).trans hρ.image_eq.subset
  have hbdry : ∀ y ∈ Δ, (y ∈ frontier XK.space ↔ σρ y ∈ frontier Pl) := by
    intro y hy
    constructor
    · intro hyX
      have hy' : y ∈ ρ '' frontier Pl := by
        rw [hρb, ← hΔB]
        exact ⟨hy, hyX⟩
      obtain ⟨x, hx, rfl⟩ := hy'
      rwa [hσρρ x (hfrPl hx)]
    · intro hx
      have h1 : y ∈ Δ ∩ frontier XK.space := by
        rw [hΔB, ← hρb]
        exact ⟨σρ y, hx, hρσ y hy⟩
      exact h1.2
  have hρσimg : ∀ S ∈ Cs, ρ '' (σρ '' S) = S := by
    intro S hS
    rw [image_image]
    exact (image_congr fun y hy => hρσ y (hCsΔ S hS hy)).trans (image_id' S)
  have hside : Δ \ frontier XK.space ⊆ interior XK.space ∨
      Δ \ frontier XK.space ⊆ XK.spaceᶜ := by
    have heq : Δ \ frontier XK.space = ρ '' interior Pl := by
      ext y
      constructor
      · rintro ⟨hy, hyX⟩
        refine ⟨σρ y, ?_, hρσ y hy⟩
        rw [← self_sdiff_frontier]
        exact ⟨hσρ.bijOn.mapsTo hy, fun h' => hyX ((hbdry y hy).mpr h')⟩
      · rintro ⟨x, hx, rfl⟩
        have hxPl := interior_subset hx
        refine ⟨hρ.bijOn.mapsTo hxPl, fun hX => ?_⟩
        have h1 := (hbdry _ (hρ.bijOn.mapsTo hxPl)).mp hX
        rw [hσρρ x hxPl] at h1
        exact Set.disjoint_left.mp disjoint_interior_frontier hx h1
    have hpre : IsPreconnected (Δ \ frontier XK.space) := by
      rw [heq]
      exact hPl.isConnected_interior.isPreconnected.image ρ (hρc.mono interior_subset)
    have hcov : Δ \ frontier XK.space ⊆ interior XK.space ∪ XK.spaceᶜ := fun y hy => by
      by_cases hyi : y ∈ interior XK.space
      · exact Or.inl hyi
      · exact Or.inr fun hyX => hy.2 ⟨subset_closure hyX, hyi⟩
    exact hpre.subset_or_subset isOpen_interior hXc.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) hcov
  obtain ⟨B₀, hB₀⟩ := hne
  obtain ⟨y₀, hy₀⟩ : B₀.Nonempty := by
    obtain ⟨g, hg, -⟩ := hCsI B₀ hB₀
    exact ⟨g 0, hg.bijOn.mapsTo ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨e₀, ⟨he₀, hcard₀⟩, hy₀e⟩ := mem_iUnion₂.mp (hCsA B₀ hB₀ hy₀)
  have hB₀e : B₀ ⊆ Ec e₀ := hd.subset_pseudoCell_of_isPreconnected (hCspre B₀ hB₀)
    (hCsA B₀ hB₀) he₀ hcard₀ ⟨y₀, hy₀, hy₀e⟩
  obtain ⟨B, hBCs, B₁, DB, γ₁, rB, hBe, hγ₁, hγ₁e, hB₁X, hBB₁, hrB, hrBb, hDBE, hDBN, hDBX,
    hDBΔ⟩ := h2.exists_arc_eDisk hd h34 he₀ hcard₀ hΔsub hside hfin hdisj hA hCsI hB₀ hB₀e
  obtain ⟨gB, hgB, hgBe⟩ := hCsI B hBCs
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hgB01 : gB 0 ≠ gB 1 := fun h01 => by
    have := hgB.bijOn.injOn h0I h1I h01
    norm_num at this
  obtain ⟨γ₁', hγ₁', hγ₁'0, hγ₁'1⟩ : ∃ γ₁' : ℝ → E3, IsPLHomeomorphOn γ₁' (Icc 0 1) B₁ ∧
      γ₁' 0 = gB 0 ∧ γ₁' 1 = gB 1 := by
    have hset : ({γ₁ 0, γ₁ 1} : Set E3) = {gB 0, gB 1} := hγ₁e.trans hgBe.symm
    have h0 : gB 0 ∈ ({γ₁ 0, γ₁ 1} : Set E3) := hset ▸ Or.inl rfl
    have h1 : gB 1 ∈ ({γ₁ 0, γ₁ 1} : Set E3) := hset ▸ Or.inr rfl
    rcases h0 with h0 | h0
    · refine ⟨γ₁, hγ₁, h0.symm, ?_⟩
      rcases h1 with h1 | h1
      · exact absurd (h0.trans h1.symm) hgB01
      · exact (mem_singleton_iff.mp h1).symm
    · have h0' : gB 0 = γ₁ 1 := mem_singleton_iff.mp h0
      refine ⟨γ₁ ∘ AffineMap.lineMap (k := ℝ) (1 : ℝ) (0 : ℝ), hγ₁.comp_lineMap_one_zero, ?_, ?_⟩
      · simp only [Function.comp_apply, AffineMap.lineMap_apply_zero]
        exact h0'.symm
      · simp only [Function.comp_apply, AffineMap.lineMap_apply_one]
        rcases h1 with h1 | h1
        · exact h1.symm
        · exact absurd (h0'.trans (mem_singleton_iff.mp h1).symm) hgB01
  have hBΔ := hCsΔ B hBCs
  have hBpoly := hCspoly B hBCs
  have hgB' : IsPLHomeomorphOn (σρ ∘ gB) (Icc 0 1) (σρ '' B) :=
    hgB.trans (hσρ.restrict hBpoly hBΔ)
  have hgB0 : gB 0 ∈ B ∩ frontier XK.space := hgBe ▸ Or.inl rfl
  have hgB1 : gB 1 ∈ B ∩ frontier XK.space := hgBe ▸ Or.inr rfl
  have hp'fr : σρ (gB 0) ∈ frontier Pl := (hbdry _ (hBΔ hgB0.1)).mp hgB0.2
  have hq'fr : σρ (gB 1) ∈ frontier Pl := (hbdry _ (hBΔ hgB1.1)).mp hgB1.2
  have hp'q' : σρ (gB 0) ≠ σρ (gB 1) := fun h' =>
    hgB01 (hσρ.bijOn.injOn (hBΔ hgB0.1) (hBΔ hgB1.1) h')
  have harcB' : Schoenflies.IsArcBetween (σρ '' B) (σρ (gB 0)) (σρ (gB 1)) :=
    ⟨σρ ∘ gB, hgB'.isPiecewiseAffineOn.continuousOn, hgB'.bijOn.injOn, hgB'.image_eq, rfl, rfl⟩
  have hBpball : IsPLBall 1 (σρ '' B) := (isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hgB'
  have hBpin : σρ '' B \ {σρ (gB 0), σρ (gB 1)} ⊆ Schoenflies.inside (frontier Pl) := by
    rw [← hPl.interior_eq_inside_frontier]
    rintro _ ⟨⟨y, hy, rfl⟩, hyne⟩
    rw [← self_sdiff_frontier]
    refine ⟨hσρ.bijOn.mapsTo (hBΔ hy), fun hfr => hyne ?_⟩
    have hyX : y ∈ frontier XK.space := (hbdry y (hBΔ hy)).mpr hfr
    have hy2 : y ∈ ({gB 0, gB 1} : Set E3) := hgBe ▸ ⟨hy, hyX⟩
    rcases hy2 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hJfr : Schoenflies.IsJordanCurve (frontier Pl) :=
    isJordanCurve_of_isPLSphere_one hPl.isPLSphere_frontier
  have hcross : Schoenflies.IsCrosscut (frontier Pl) (σρ '' B) (σρ (gB 0)) (σρ (gB 1)) :=
    ⟨hJfr, harcB', isPolygonal_of_isPLBall_one hBpball, hp'fr, hq'fr, hBpin⟩
  obtain ⟨A₁, A₂, hcutA⟩ := Schoenflies.exists_isCutPair hJfr hp'fr hq'fr hp'q'
  obtain ⟨-, -, hUfr, hVfr⟩ := PlanarJordan.crosscut_regions hJfr harcB' hcutA hBpin
  obtain ⟨hUVu, hUVi⟩ := PlanarJordan.closed_crosscut_regions hJfr harcB' hcutA hBpin
  have hPleq : frontier Pl ∪ Schoenflies.inside (frontier Pl) = Pl := by
    rw [union_comm, ← closure_inside_eq_union hJfr, hPl.closure_inside_frontier]
  rw [hPleq] at hUVu
  have hS₁s := isPLSphere_one_union_of_isCrosscut hPl.isPLSphere_frontier hBpball hcross hcutA
  have hS₂s := isPLSphere_one_union_of_isCrosscut hPl.isPLSphere_frontier hBpball hcross
    hcutA.symm
  have hU := isPLBall_closure_inside_of_isPLSphere_one hS₁s
  have hVb := isPLBall_closure_inside_of_isPLSphere_one hS₂s
  have hfrU := frontier_closure_inside_of_isPLSphere_one hS₁s
  have hfrV := frontier_closure_inside_of_isPLSphere_one hS₂s
  have hssub : ∀ {A₁' A₂' : Set (EuclideanSpace ℝ (Fin 2))},
      Schoenflies.IsCutPair (frontier Pl) (σρ (gB 0)) (σρ (gB 1)) A₁' A₂' → A₁' ⊂ frontier Pl := by
    intro A₁' A₂' hc
    refine ⟨hc.fst_subset, fun hsub => ?_⟩
    obtain ⟨z, hz⟩ := hc.snd.nonempty_diff
    exact hz.2 (hc.inter_eq.subset ⟨hsub (hc.snd_subset hz.1), hz.1⟩)
  have hA₁ball : IsPLBall 1 A₁ :=
    hPl.isPLSphere_frontier.isPLBall_one_of_isClosed_of_isConnected_of_ssubset
      hcutA.fst.isArc.isCompact.isClosed hcutA.fst.isArc.isConnected
      ⟨_, hcutA.fst.left_mem, _, hcutA.fst.right_mem, hp'q'⟩ (hssub hcutA)
  have hA₂ball : IsPLBall 1 A₂ :=
    hPl.isPLSphere_frontier.isPLBall_one_of_isClosed_of_isConnected_of_ssubset
      hcutA.snd.isArc.isCompact.isClosed hcutA.snd.isArc.isConnected
      ⟨_, hcutA.snd.left_mem, _, hcutA.snd.right_mem, hp'q'⟩ (hssub hcutA.symm)
  obtain ⟨a₁, ha₁, ha₁0, ha₁1⟩ := exists_isPLHomeomorphOn_Icc_of_isArcBetween hA₁ball hcutA.fst
  obtain ⟨a₂, ha₂, ha₂0, ha₂1⟩ := exists_isPLHomeomorphOn_Icc_of_isArcBetween hA₂ball hcutA.snd
  set φ := γ₁' ∘ Function.invFunOn (σρ ∘ gB) (Icc (0 : ℝ) 1) with hφdef
  have hφ : IsPLHomeomorphOn φ (σρ '' B) B₁ := hgB'.symm.trans hγ₁'
  have hφ0 : φ (σρ (gB 0)) = gB 0 := by
    change γ₁' (Function.invFunOn (σρ ∘ gB) (Icc (0 : ℝ) 1) ((σρ ∘ gB) 0)) = gB 0
    rw [hgB'.bijOn.invOn_invFunOn.1 h0I, hγ₁'0]
  have hφ1 : φ (σρ (gB 1)) = gB 1 := by
    change γ₁' (Function.invFunOn (σρ ∘ gB) (Icc (0 : ℝ) 1) ((σρ ∘ gB) 1)) = gB 1
    rw [hgB'.bijOn.invOn_invFunOn.1 h1I, hγ₁'1]
  have hBpfr : σρ '' B ∩ frontier Pl = {σρ (gB 0), σρ (gB 1)} :=
    PlanarJordan.arc_inter_curve_eq_pair harcB' hp'fr hq'fr hBpin
  have hφρ : ∀ x ∈ σρ '' B ∩ frontier Pl, φ x = ρ x := by
    intro x hx
    rw [hBpfr] at hx
    rcases hx with rfl | rfl
    · rw [hφ0, hρσ _ (hBΔ hgB0.1)]
    · rw [hφ1, hρσ _ (hBΔ hgB1.1)]
  have hρX : MapsTo ρ (frontier Pl) (frontier XK.space) := fun x hx =>
    hb (hρb ▸ mem_image_of_mem ρ hx)
  have hS₁X : ρ '' A₁ ∪ B₁ ⊆ frontier XK.space :=
    union_subset ((image_mono hcutA.fst_subset).trans (image_subset_iff.mpr hρX)) hB₁X
  have hS₂X : ρ '' A₂ ∪ B₁ ⊆ frontier XK.space :=
    union_subset ((image_mono hcutA.snd_subset).trans (image_subset_iff.mpr hρX)) hB₁X
  have hSσ : MapsTo σρ (r '' stdSimplexBoundary 2) (frontier Pl) := by
    rw [← hρb]
    rintro _ ⟨x, hx, rfl⟩
    rwa [hσρρ x (hfrPl hx)]
  have hSΔ : r '' stdSimplexBoundary 2 ⊆ Δ := hΔB ▸ inter_subset_left
  have htheta : ¬ (⟨Set.inclusion hS₁X, continuous_inclusion hS₁X⟩ :
      C(↥(ρ '' A₁ ∪ B₁), frontier XK.space)).Nullhomotopic ∨
      ¬ (⟨Set.inclusion hS₂X, continuous_inclusion hS₂X⟩ :
      C(↥(ρ '' A₂ ∪ B₁), frontier XK.space)).Nullhomotopic := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    exact hnull (nullhomotopic_of_crosscut_halves hPl hU hVb hUVu hUVi
      (by rw [hfrU, hUfr]) (by rw [hfrV, hVfr]) hρc hφ.isPiecewiseAffineOn.continuousOn hφρ hρX
      hS₁X hS₂X hb (by rw [hUfr, hφ.image_eq]) (by rw [hVfr, hφ.image_eq])
      (hσρc.mono hSΔ) hSσ (fun y hy => hρσ y (hSΔ hy)) hcon.1 hcon.2)
  obtain ⟨W, W', AW, AW', aW', haW', haW'0, haW'1, hW, hW', hWW', hWi, hfrW, hfrW', hWfr,
      hW'fr, hAWu, -, hSX, hnt⟩ : ∃ (W W' AW AW' : Set (EuclideanSpace ℝ (Fin 2)))
      (aW' : ℝ → EuclideanSpace ℝ (Fin 2)), IsPLHomeomorphOn aW' (Icc 0 1) AW' ∧
      aW' 0 = σρ (gB 0) ∧ aW' 1 = σρ (gB 1) ∧ IsPLBall 2 W ∧ IsPLBall 2 W' ∧ W ∪ W' = Pl ∧
      W ∩ W' = σρ '' B ∧ frontier W = AW ∪ σρ '' B ∧ frontier W' = AW' ∪ σρ '' B ∧
      W ∩ frontier Pl = AW ∧ W' ∩ frontier Pl = AW' ∧ AW ∪ AW' = frontier Pl ∧
      AW ∩ AW' = {σρ (gB 0), σρ (gB 1)} ∧ ∃ hS : ρ '' AW ∪ B₁ ⊆ frontier XK.space,
        ¬ (⟨Set.inclusion hS, continuous_inclusion hS⟩ :
          C(↥(ρ '' AW ∪ B₁), frontier XK.space)).Nullhomotopic := by
    rcases htheta with h' | h'
    · exact ⟨_, _, A₁, A₂, a₂, ha₂, ha₂0, ha₂1, hU, hVb, hUVu, hUVi, hfrU, hfrV, hUfr, hVfr,
        hcutA.union_eq, hcutA.inter_eq, hS₁X, h'⟩
    · exact ⟨_, _, A₂, A₁, a₁, ha₁, ha₁0, ha₁1, hVb, hU, (union_comm _ _).trans hUVu,
        (inter_comm _ _).trans hUVi, hfrV, hfrU, hVfr, hUfr, (union_comm _ _).trans
        hcutA.union_eq, (inter_comm _ _).trans hcutA.inter_eq, hS₂X, h'⟩
  have hWPl : W ⊆ Pl := hWW' ▸ subset_union_left
  have hW'Pl : W' ⊆ Pl := hWW' ▸ subset_union_right
  have hBpW : σρ '' B ⊆ W := hWi ▸ inter_subset_left
  have hBpW' : σρ '' B ⊆ W' := hWi ▸ inter_subset_right
  have hAWW : AW ⊆ W := hWfr ▸ inter_subset_left
  have hAW'W' : AW' ⊆ W' := hW'fr ▸ inter_subset_left
  have hAW'Pl : AW' ⊆ frontier Pl := hW'fr ▸ inter_subset_right
  have hAW'poly : IsPolyhedron AW' :=
    IsPLBall.isPolyhedron (n := 1) ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn haW')
  have hα' : IsPLHomeomorphOn (ρ ∘ aW') (Icc 0 1) (ρ '' AW') :=
    haW'.trans (hρ.restrict hAW'poly (hAW'Pl.trans hfrPl))
  have hα'poly : IsPolyhedron (ρ '' AW') :=
    IsPLBall.isPolyhedron (n := 1) ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hα')
  set ψ := γ₁' ∘ Function.invFunOn (ρ ∘ aW') (Icc (0 : ℝ) 1) with hψdef
  have hψ : IsPLHomeomorphOn ψ (ρ '' AW') B₁ := hα'.symm.trans hγ₁'
  have hρp : ρ (σρ (gB 0)) = gB 0 := hρσ _ (hBΔ hgB0.1)
  have hρq : ρ (σρ (gB 1)) = gB 1 := hρσ _ (hBΔ hgB1.1)
  have hα'0 : (ρ ∘ aW') 0 = gB 0 := by
    simp only [Function.comp_apply, haW'0, hρp]
  have hα'1 : (ρ ∘ aW') 1 = gB 1 := by
    simp only [Function.comp_apply, haW'1, hρq]
  have hψ0 : ψ (gB 0) = gB 0 := by
    calc ψ (gB 0) = γ₁' (Function.invFunOn (ρ ∘ aW') (Icc (0 : ℝ) 1) ((ρ ∘ aW') 0)) := by
          simp only [hα'0, hψdef, Function.comp_apply]
      _ = γ₁' 0 := by rw [hα'.bijOn.invOn_invFunOn.1 h0I]
      _ = gB 0 := hγ₁'0
  have hψ1 : ψ (gB 1) = gB 1 := by
    calc ψ (gB 1) = γ₁' (Function.invFunOn (ρ ∘ aW') (Icc (0 : ℝ) 1) ((ρ ∘ aW') 1)) := by
          simp only [hα'1, hψdef, Function.comp_apply]
      _ = γ₁' 1 := by rw [hα'.bijOn.invOn_invFunOn.1 h1I]
      _ = gB 1 := hγ₁'1
  have hBpimg : σρ '' B ⊆ Pl := hBpW.trans hWPl
  have hAW'Bp : AW' ∩ σρ '' B = {σρ (gB 0), σρ (gB 1)} := by
    rw [← hBpfr]
    ext x
    constructor
    · rintro ⟨hxA, hxB⟩
      exact ⟨hxB, hAW'Pl hxA⟩
    · rintro ⟨hxB, hxfr⟩
      exact ⟨hW'fr ▸ ⟨hBpW' hxB, hxfr⟩, hxB⟩
  have hα'B : ρ '' AW' ∩ B = {gB 0, gB 1} := by
    rw [← hρσimg B hBCs, ← hρinj.image_inter (hAW'Pl.trans hfrPl) hBpimg, hAW'Bp, image_pair,
      hρp, hρq]
  have hB₁B : B₁ ∩ B = {gB 0, gB 1} := by
    rw [inter_comm, hBB₁, hgBe]
  obtain ⟨H₀, hH₀, hH₀ψ, hH₀id⟩ := exists_isPLHomeomorphOn_union hα'poly hBpoly hψ
    hBpoly.isPLHomeomorphOn_id
    (by
      rw [hα'B]
      rintro x (rfl | rfl)
      · exact hψ0
      · exact hψ1)
    (by
      rw [hα'B, hB₁B]
      rintro x (rfl | rfl)
      · exact ⟨gB 0, Or.inl rfl, hψ0⟩
      · exact ⟨gB 1, Or.inr rfl, hψ1⟩)
  obtain ⟨qW', hqW'⟩ := id hW'
  have hrW' : IsPLHomeomorphOn (ρ ∘ qW') (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (ρ '' W') :=
    hqW'.trans (hρ.restrict hW'.isPolyhedron hW'Pl)
  have hrW'b : (ρ ∘ qW') '' stdSimplexBoundary 2 = ρ '' AW' ∪ B := by
    rw [image_comp, hqW'.image_stdSimplexBoundary_eq_frontier (n := 1), hfrW', image_union,
      hρσimg B hBCs]
  have hH₀' : IsPLHomeomorphOn H₀ ((ρ ∘ qW') '' stdSimplexBoundary 2)
      (rB '' stdSimplexBoundary 2) := by
    rw [hrW'b, hrBb, union_comm B B₁]
    exact hH₀
  obtain ⟨G, hG, hGH₀⟩ :=
    exists_isPLHomeomorphOn_extension_of_stdSimplexBoundary (n := 1) hrW' hrB hH₀'
  have hGH₀' : EqOn G H₀ (ρ '' AW' ∪ B) := by
    have h1 : EqOn G H₀ ((ρ ∘ qW') '' stdSimplexBoundary 2) := hGH₀
    rwa [hrW'b] at h1
  have hWpoly : IsPolyhedron (ρ '' W) := hW.isPolyhedron.image_of_isPiecewiseAffineOn
    (hρ.isPiecewiseAffineOn.mono_of_isPolyhedron hW.isPolyhedron hWPl) (hρinj.mono hWPl)
  have hW'poly : IsPolyhedron (ρ '' W') := hW'.isPolyhedron.image_of_isPiecewiseAffineOn
    (hρ.isPiecewiseAffineOn.mono_of_isPolyhedron hW'.isPolyhedron hW'Pl) (hρinj.mono hW'Pl)
  have hWW'img : ρ '' W ∩ ρ '' W' = B := by
    rw [← hρinj.image_inter hWPl hW'Pl, hWi, hρσimg B hBCs]
  have hWΔ : ρ '' W ∪ ρ '' W' = Δ := by
    rw [← image_union, hWW', hρ.image_eq]
  have hBW : B ⊆ ρ '' W := by
    rw [← hρσimg B hBCs]
    exact image_mono hBpW
  have hBDB : B ⊆ DB := by
    intro y hy
    have h1 : y ∈ rB '' stdSimplexBoundary 2 := hrBb ▸ Or.inl hy
    obtain ⟨x, hx, rfl⟩ := h1
    exact hrB.bijOn.mapsTo hx.1
  have hWDB : ρ '' W ∩ DB = B := by
    apply Subset.antisymm
    · intro y hy
      rw [← hDBΔ]
      exact ⟨hy.2, hPlΔ hWPl hy.1⟩
    · exact subset_inter hBW hBDB
  obtain ⟨H, hH, hHid, hHG⟩ := exists_isPLHomeomorphOn_union hWpoly hW'poly
    hWpoly.isPLHomeomorphOn_id hG
    (by
      rw [hWW'img]
      intro y hy
      exact ((hGH₀' (Or.inr hy)).trans (hH₀id hy)).symm)
    (by
      rw [hWW'img, hWDB]
      exact surjOn_id B)
  rw [hWΔ] at hH
  have hr₁ : IsPLHomeomorphOn (H ∘ r) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (ρ '' W ∪ DB) := hr.trans hH
  have hr₁b : (H ∘ r) '' stdSimplexBoundary 2 = ρ '' AW ∪ B₁ := by
    rw [image_comp, ← hρb, ← hAWu, image_union, image_union]
    have h1 : H '' (ρ '' AW) = ρ '' AW :=
      ((hHid.mono (image_mono hAWW)).image_eq).trans (image_id _)
    have h2 : H '' (ρ '' AW') = B₁ := by
      rw [(hHG.mono (image_mono hAW'W')).image_eq, (hGH₀'.mono subset_union_left).image_eq,
        hH₀ψ.image_eq, hψ.image_eq]
    rw [h1, h2]
  have hΔ₁sub : ρ '' W ∪ DB ⊆ interior N' \ h '' K.space :=
    union_subset ((hPlΔ hWPl).trans hΔsub) hDBN
  have hΔ₁B : (ρ '' W ∪ DB) ∩ frontier XK.space = ρ '' AW ∪ B₁ := by
    rw [union_inter_distrib_right, hDBX]
    congr 1
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hX⟩
      have h1 := (hbdry _ (hρ.bijOn.mapsTo (hWPl hx))).mp hX
      rw [hσρρ x (hWPl hx)] at h1
      exact ⟨x, hWfr ▸ ⟨hx, h1⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have hxW : x ∈ W ∩ frontier Pl := hWfr.symm ▸ hx
      refine ⟨⟨x, hxW.1, rfl⟩, (hbdry _ (hρ.bijOn.mapsTo (hWPl hxW.1))).mpr ?_⟩
      rw [hσρρ x (hWPl hxW.1)]
      exact hxW.2
  have hΔ₁ : IsLoopTheoremDisk (h '' K.space) N' (frontier XK.space) (ρ '' W ∪ DB) :=
    IsLoopTheoremDisk.of_isPLHomeomorphOn hr₁ hΔ₁sub hΔ₁B hr₁b hSX hnt
  have hWcl : IsClosed (ρ '' W) :=
    ((hPlc.of_isClosed_subset hW.isPolyhedron.isClosed hWPl).image_of_continuousOn
      (hρc.mono hWPl)).isClosed
  have hW'cl : IsClosed (ρ '' W') :=
    ((hPlc.of_isClosed_subset hW'.isPolyhedron.isClosed hW'Pl).image_of_continuousOn
      (hρc.mono hW'Pl)).isClosed
  have hSside : ∀ S ∈ Cs, S ≠ B → S ⊆ ρ '' W ∨ S ⊆ ρ '' W' := by
    intro S hS hSB
    have hcov : S ⊆ ρ '' W ∪ ρ '' W' := hWΔ.symm ▸ hCsΔ S hS
    have hdis : S ∩ (ρ '' W ∩ ρ '' W') = ∅ := by
      rw [hWW'img]
      exact (hdisj hS hBCs hSB).inter_eq
    exact (isPreconnected_iff_subset_of_disjoint_closed.mp (hCspre S hS)) _ _ hWcl hW'cl
      hcov hdis
  set Cs' := {S ∈ Cs | S ≠ B ∧ S ⊆ ρ '' W} with hCs'def
  have hWA : ρ '' W ∩ A ⊆ B ∪ ⋃₀ Cs' := by
    rintro y ⟨hyW, hyA⟩
    obtain ⟨S, hS, hyS⟩ := mem_sUnion.mp (hA.subset ⟨hPlΔ hWPl hyW, hyA⟩)
    by_cases hSB : S = B
    · exact Or.inl (hSB ▸ hyS)
    · rcases hSside S hS hSB with h' | h'
      · exact Or.inr (mem_sUnion_of_mem hyS ⟨hS, hSB, h'⟩)
      · exfalso
        have h3 : y ∈ ρ '' W ∩ ρ '' W' := ⟨hyW, h' hyS⟩
        rw [hWW'img] at h3
        exact Set.disjoint_left.mp (hdisj hS hBCs hSB) hyS h3
  have hCs'fin : Cs'.Finite := hfin.subset fun S hS => hS.1
  have hFc : IsCompact (⋃₀ Cs') :=
    hCs'fin.isCompact_sUnion fun S hS => (hCspoly S hS.1).isCompact
  have hFPc : ⋃₀ Cs' ⊆ ρ '' W := sUnion_subset fun S hS => hS.2.2
  have hFc_disj : Disjoint (⋃₀ Cs') B :=
    Set.disjoint_sUnion_left.mpr fun S hS => hdisj hS.1 hBCs hS.2.1
  have hFA : ⋃₀ Cs' ⊆ A := sUnion_subset fun S hS => hCsA S hS.1
  have hFΔ : ⋃₀ Cs' ⊆ Δ := sUnion_subset fun S hS => hCsΔ S hS.1
  have hσF : IsCompact (σρ '' ⋃₀ Cs') := hFc.image_of_continuousOn (hσρc.mono hFΔ)
  have hBpW₀ : σρ '' B ⊆ (σρ '' ⋃₀ Cs')ᶜ := by
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hzF, hzy⟩
    have hzy' := hσρ.bijOn.injOn (hFΔ hzF) (hBΔ hy) hzy
    exact Set.disjoint_left.mp hFc_disj hzF (hzy' ▸ hy)
  obtain ⟨v, hv, Wo, hWoo, hBpWo, hWov⟩ := hd.exists_handlePiece_near hW (hρc.mono hWPl)
    (fun y hy => (hΔsub (hPlΔ hWPl hy)).1) harcB'.isArc.isConnected.isPreconnected
    harcB'.isArc.nonempty hBpW hσF.isClosed.isOpen_compl hBpW₀
    (fun z hz hzA => by
      have hzW := interior_subset hz.1
      rcases hWA ⟨mem_image_of_mem ρ hzW, hzA⟩ with h' | h'
      · have hzBp : z ∈ σρ '' B := ⟨ρ z, h', hσρρ z (hWPl hzW)⟩
        have hzfr : z ∈ frontier W := hfrW ▸ Or.inr hzBp
        exact Set.disjoint_left.mp disjoint_interior_frontier hz.1 hzfr
      · exact hz.2 ⟨ρ z, h', hσρρ z (hWPl hzW)⟩)
  have hBv : B ⊆ Cpp v := by
    rw [← hρσimg B hBCs]
    exact (image_mono (subset_inter hBpW hBpWo)).trans hWov
  have hve : v ∈ e₀ := by
    by_contra hn
    have h1 := hd.handlePiece_inter_pseudoCell_eq_empty hv he₀ hcard₀ hn
    have h3 : gB 0 ∈ Cpp v ∩ Ec e₀ := ⟨hBv hgB0.1, hBe hgB0.1⟩
    rw [h1] at h3
    exact h3
  have hDBv : DB ⊆ Cpp v := hDBE.trans (hd.pseudoCell_subset_handlePiece he₀ hcard₀ hve)
  have hWcomp : IsCompact (ρ '' (W \ Wo)) :=
    (hPlc.of_isClosed_subset (hW.isPolyhedron.isClosed.sdiff hWoo)
      (sdiff_subset.trans hWPl)).image_of_continuousOn (hρc.mono (sdiff_subset.trans hWPl))
  have hO : IsOpen ((interior N' \ h '' K.space) ∩ (⋃₀ Cs')ᶜ ∩ (ρ '' (W \ Wo))ᶜ) :=
    (hV.inter hFc.isClosed.isOpen_compl).inter hWcomp.isClosed.isOpen_compl
  have hBWo : Disjoint B (ρ '' (W \ Wo)) := by
    rw [← hρσimg B hBCs]
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨z, hz, hzx⟩
    have hzx' := hρinj (hWPl hz.1) (hBpW.trans hWPl hx) hzx
    exact hz.2 (hzx' ▸ hBpWo hx)
  have hDBc : IsCompact DB := by
    rw [← hrB.image_eq]
    exact (Convexity.StdSimplex.isCompact_coordinateSet ℝ (Fin 3)).image_of_continuousOn
      hrB.isPiecewiseAffineOn.continuousOn
  have hDBO : DB ⊆ (interior N' \ h '' K.space) ∩ (⋃₀ Cs')ᶜ ∩ (ρ '' (W \ Wo))ᶜ := by
    intro y hy
    refine ⟨⟨hDBN hy, fun hyF => ?_⟩, fun hyW => ?_⟩
    · have h1 : y ∈ B := hDBΔ ▸ ⟨hy, hFΔ hyF⟩
      exact Set.disjoint_left.mp hFc_disj hyF h1
    · have h1 : y ∈ B := hDBΔ ▸ ⟨hy, hPlΔ (sdiff_subset.trans hWPl) hyW⟩
      exact Set.disjoint_left.mp hBWo h1 hyW
  have hΔ₁O : (ρ '' W ∪ DB) ∩ ((interior N' \ h '' K.space) ∩ (⋃₀ Cs')ᶜ ∩
      (ρ '' (W \ Wo))ᶜ) ⊆ Cpp v := by
    rintro y ⟨hy | hy, hyO⟩
    · obtain ⟨x, hx, rfl⟩ := hy
      have hxWo : x ∈ Wo := by
        by_contra hn
        exact hyO.2 ⟨x, ⟨hx, hn⟩, rfl⟩
      exact hWov ⟨x, ⟨hx, hxWo⟩, rfl⟩
    · exact hDBv hy
  have hΔ₁Z : (ρ '' W ∪ DB) ∩ ((interior N' \ h '' K.space) ∩ (⋃₀ Cs')ᶜ ∩
      (ρ '' (W \ Wo))ᶜ) ∩ A ⊆ DB := by
    rintro y ⟨⟨hy | hy, hyO⟩, hyA⟩
    · rcases hWA ⟨hy, hyA⟩ with h1 | h1
      · exact hBDB h1
      · exact absurd h1 hyO.1.2
    · exact hy
  obtain ⟨Δ₂, hΔ₂, hΔ₂A⟩ := h2.exists_isLoopTheoremDisk_pushOff hd hv hΔ₁ hO
    (fun y hy => hy.1.1.1) (Set.disjoint_left.mpr fun y hy hyK => hy.1.1.2 hyK) hDBc hDBO hDBv
    hΔ₁O hΔ₁Z
  refine ⟨Δ₂, Cs', hΔ₂, fun S hS => hS.1, fun heq => ?_, ?_⟩
  · have h1 : B ∈ Cs' := heq ▸ hBCs
    exact h1.2.1 rfl
  · rw [hΔ₂A]
    apply Subset.antisymm
    · rintro y ⟨⟨hy1 | hy1, hyO⟩, hyA⟩
      · rcases hWA ⟨hy1, hyA⟩ with h1 | h1
        · exact absurd (hDBO (hBDB h1)) hyO
        · exact h1
      · exact absurd (hDBO hy1) hyO
    · intro y hy
      exact ⟨⟨Or.inl (hFPc hy), fun hyO => hyO.1.2 hy⟩, hFA hy⟩

end ArcStep

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheoremDiskArcStep.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/NotLoopTheoremDisk.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

section Descent

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3} {C : E3 → Set E3}
  {D Dbd Ec Eint Ebd : Finset E3 → Set E3} {h : E3 → E3} {Cpp : E3 → Set E3}
  {XK : Geometry.SimplicialComplex ℝ E3}

theorem IsPolyhedralTubeNeighborhood.exists_isLoopTheoremDisk_disjoint_of_decomposition
    (hd : IsHandleDecompositionOfTube K N C D Dbd h N' Ec Eint Ebd Cpp)
    (h2 : IsPolyhedralTubeNeighborhood K h N' Ec Eint Ebd XK)
    (h34 : HasSinglePolygonTraces K h Ec XK.space)
    (h8 : ∀ v₁ ∈ K.vertices, ∀ e₁ ∈ K.faces, e₁.card = 2 →
      ∀ (Δ : Set (EuclideanSpace ℝ (Fin 3))) (r : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)),
        IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ → Δ ⊆ Cpp v₁ ∩ interior N' →
        Δ ∩ Ec e₁ = r '' stdSimplexBoundary 2 →
        (∃ DJ DJint : Set (EuclideanSpace ℝ (Fin 3)),
          IsTopologicalCellWithInterior 2 DJ DJint ∧ DJ ⊆ Ec e₁ ∧
            DJ \ DJint = r '' stdSimplexBoundary 2 ∧ h (e₁.centroid ℝ id) ∈ DJint) →
        (∀ e ∈ K.faces, e.card = 2 → e ≠ e₁ → Disjoint Δ (Ec e)) →
        (Δ ∩ h '' K.space).Nonempty)
    (n : ℕ) {Δ : Set E3} (hΔ : IsLoopTheoremDisk (h '' K.space) N' (frontier XK.space) Δ)
    {Cs : Set (Set E3)} (hfin : Cs.Finite) (hn : Cs.ncard = n) (hdisj : Cs.PairwiseDisjoint id)
    (hA : Δ ∩ (⋃ e ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2}, Ec e) = ⋃₀ Cs)
    (hCs : ∀ S ∈ Cs, (IsPLSphere 1 S ∧ Disjoint S (frontier XK.space)) ∨
      ∃ q : (Fin 2 → ℝ) → E3, IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) S ∧
        q '' stdSimplexBoundary 1 = S ∩ frontier XK.space) :
    ∃ Δ' : Set E3, IsLoopTheoremDisk (h '' K.space) N' (frontier XK.space) Δ' ∧
      Disjoint Δ' (⋃ e ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2}, Ec e) := by
  induction n using Nat.strong_induction_on generalizing Δ Cs with
  | _ n ih =>
    rcases Cs.eq_empty_or_nonempty with hCe | hCne
    · refine ⟨Δ, hΔ, Set.disjoint_iff_inter_eq_empty.mpr ?_⟩
      rw [hA, hCe, sUnion_empty]
    · have hstep : ∃ (Δ' : Set E3) (Cs' : Set (Set E3)),
          IsLoopTheoremDisk (h '' K.space) N' (frontier XK.space) Δ' ∧ Cs' ⊆ Cs ∧ Cs' ≠ Cs ∧
            Δ' ∩ (⋃ e ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2}, Ec e) = ⋃₀ Cs' := by
        by_cases hcirc : ∃ S ∈ Cs, IsPLSphere 1 S ∧ Disjoint S (frontier XK.space)
        · exact h2.exists_isLoopTheoremDisk_circleStep hd h34 h8 hΔ hfin hdisj hA hCs hcirc
        · refine h2.exists_isLoopTheoremDisk_arcStep hd h34 hΔ hfin hdisj hA (fun S hS => ?_)
            hCne
          exact (hCs S hS).resolve_left fun hS' => hcirc ⟨S, hS, hS'⟩
      obtain ⟨Δ', Cs', hΔ', hsub, hne, hA'⟩ := hstep
      have hlt : Cs'.ncard < n :=
        hn ▸ Set.ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩) hfin
      exact ih _ hlt hΔ' (hfin.subset hsub) rfl (hdisj.subset hsub) hA'
        (fun S hS => hCs S (hsub hS))

end Descent

section Leaves

variable {K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))}
  {N N' : Set (EuclideanSpace ℝ (Fin 3))}
  {C Cpp : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))}
  {D Dbd Ec Eint Ebd : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3))}
  {h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {XK : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))}
  {AK : EuclideanSpace ℝ (Fin 3) → Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))}

theorem section33_not_isLoopTheoremDisk
    (hd : IsHandleDecompositionOfTube K N C D Dbd h N' Ec Eint Ebd Cpp)
    (h2 : IsPolyhedralTubeNeighborhood K h N' Ec Eint Ebd XK)
    (h34 : HasSinglePolygonTraces K h Ec XK.space)
    (h7 : HasNoHandleLoopTheoremDisk K h N' Cpp XK.space)
    (h8 : ∀ v₁ ∈ K.vertices, ∀ e₁ ∈ K.faces, e₁.card = 2 →
      ∀ (Δ : Set (EuclideanSpace ℝ (Fin 3))) (r : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)),
        IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ → Δ ⊆ Cpp v₁ ∩ interior N' →
        Δ ∩ Ec e₁ = r '' stdSimplexBoundary 2 →
        (∃ DJ DJint : Set (EuclideanSpace ℝ (Fin 3)),
          IsTopologicalCellWithInterior 2 DJ DJint ∧ DJ ⊆ Ec e₁ ∧
            DJ \ DJint = r '' stdSimplexBoundary 2 ∧ h (e₁.centroid ℝ id) ∈ DJint) →
        (∀ e ∈ K.faces, e.card = 2 → e ≠ e₁ → Disjoint Δ (Ec e)) →
        (Δ ∩ h '' K.space).Nonempty) :
    ∀ Δ : Set (EuclideanSpace ℝ (Fin 3)),
      ¬ IsLoopTheoremDisk (h '' K.space) N' (frontier XK.space) Δ := by
  intro Δ hΔ
  obtain ⟨Δ₁, Cs, hΔ₁, hfin, hdisj, hA, hCs⟩ := h2.exists_isLoopTheoremDisk_levelSet hd hΔ
  obtain ⟨Δ₂, hΔ₂, hdis⟩ := h2.exists_isLoopTheoremDisk_disjoint_of_decomposition hd h34 h8
    Cs.ncard hΔ₁ hfin rfl hdisj hA hCs
  obtain ⟨y, hyΔ, hyA⟩ := h7.inter_pseudoCells_nonempty hd hΔ₂
  exact Set.disjoint_left.mp hdis hyΔ hyA

end Leaves

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/NotLoopTheoremDisk.lean ======
