-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/PseudoCellBallPush.lean, DifferentialGeometry/Topology/PiecewiseLinear/PseudoCellDiskPatchPush.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.BallFrontier
import Submission.DG.Topology.PiecewiseLinear.ChartPush
import Submission.DG.Topology.PiecewiseLinear.PseudoCellFlatChart
import Submission.DG.Topology.PiecewiseLinear.PseudoCellDiskNeighborhood
import Submission.DG.Topology.PiecewiseLinear.SurfaceSplitLocalTrace
import Submission.DG.Topology.PiecewiseLinear.GeneralPosition

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PseudoCellBallPush.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem exists_side_of_regular_closed_chart {C U : Set E3}
    {V : Set (ℝ × ℝ × ℝ)} {φ : E3 → ℝ × ℝ × ℝ}
    (hCc : IsClosed C) (hreg : closure (interior C) = C)
    (hφ : IsPLHomeomorphOn φ U V) (hU : IsOpen U) {x : E3} (hx : x ∈ U)
    (hxC : x ∈ frontier C) {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (φ x) r ⊆ V)
    (hUC : ∀ y ∈ U, y ∈ frontier C ↔ (φ y).2.2 = (φ x).2.2) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ y ∈ U, φ y ∈ Metric.ball (φ x) r →
      (y ∈ C ↔ 0 ≤ s * ((φ y).2.2 - (φ x).2.2)) := by
  let g := Function.invFunOn φ U
  have hg : IsPLHomeomorphOn g V U := hφ.symm
  have hgφ : ∀ y ∈ U, g (φ y) = y := fun y hy => hφ.bijOn.invOn_invFunOn.1 hy
  have hφg : ∀ w ∈ V, φ (g w) = w := fun w hw => hφ.bijOn.invOn_invFunOn.2 hw
  let c₀ := (φ x).2.2
  let B := Metric.ball (φ x) r
  have hBV : B ⊆ V := Metric.ball_subset_closedBall.trans hball
  have hhalf : ∀ t : ℝ,
      IsPreconnected (g '' (B ∩ {w | 0 < t * (w.2.2 - c₀)})) ∧
      g '' (B ∩ {w | 0 < t * (w.2.2 - c₀)}) ⊆ interior C ∪ Cᶜ := by
    intro t
    have hlin : IsLinearMap ℝ fun w : ℝ × ℝ × ℝ => t * w.2.2 :=
      ⟨fun a b => by simp [mul_add], fun c a => by simp; ring⟩
    have hconv : Convex ℝ (B ∩ {w : ℝ × ℝ × ℝ | 0 < t * (w.2.2 - c₀)}) := by
      refine (convex_ball _ _).inter ?_
      have heq : {w : ℝ × ℝ × ℝ | 0 < t * (w.2.2 - c₀)} =
          {w | t * c₀ < t * w.2.2} := by
        ext w
        simp only [mem_ofPred_eq]
        constructor <;> intro hw <;> nlinarith
      rw [heq]
      exact convex_halfSpace_gt hlin _
    refine ⟨hconv.isPreconnected.image g
      (hg.isPiecewiseAffineOn.continuousOn.mono (inter_subset_left.trans hBV)), ?_⟩
    rintro _ ⟨w, ⟨hwB, hw⟩, rfl⟩
    by_cases hwC : g w ∈ C
    · left
      apply (mem_interior_iff_notMem_frontier hwC).mpr
      intro hwfr
      have hz := (hUC (g w) (hg.bijOn.mapsTo (hBV hwB))).mp hwfr
      rw [hφg w (hBV hwB)] at hz
      change w.2.2 = c₀ at hz
      simp only [mem_ofPred_eq, hz, sub_self, mul_zero, lt_self_iff_false] at hw
    · exact Or.inr hwC
  have hside : ∀ t : ℝ,
      g '' (B ∩ {w | 0 < t * (w.2.2 - c₀)}) ⊆ interior C ∨
      g '' (B ∩ {w | 0 < t * (w.2.2 - c₀)}) ⊆ Cᶜ := by
    intro t
    exact (hhalf t).1.subset_or_subset isOpen_interior hCc.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) (hhalf t).2
  have hBg : U ∩ φ ⁻¹' B ∈ 𝓝 x := Filter.inter_mem (hU.mem_nhds hx)
    ((hφ.isPiecewiseAffineOn.continuousAt hU hx).preimage_mem_nhds
      (Metric.ball_mem_nhds _ hr))
  have hhalfmem : ∀ z ∈ U, φ z ∈ B → ∀ t : ℝ, 0 < t * ((φ z).2.2 - c₀) →
      z ∈ g '' (B ∩ {w | 0 < t * (w.2.2 - c₀)}) := fun z hz hzB t ht =>
    ⟨φ z, ⟨hzB, ht⟩, hgφ z hz⟩
  have hxcl : x ∈ closure (interior C) := hreg.symm ▸ hCc.frontier_subset hxC
  obtain ⟨y, ⟨hyU, hyB⟩, hyC⟩ := mem_closure_iff_nhds.mp hxcl _ hBg
  obtain ⟨y', ⟨hy'U, hy'B⟩, hy'C⟩ := mem_closure_iff_nhds.mp
    (frontier_eq_closure_inter_closure.subset hxC).2 _ hBg
  have hy0 : (φ y).2.2 ≠ c₀ := fun hz =>
    Set.disjoint_left.mp disjoint_interior_frontier hyC ((hUC y hyU).mpr hz)
  have hy'0 : (φ y').2.2 ≠ c₀ := fun hz =>
    hy'C (hCc.frontier_subset ((hUC y' hy'U).mpr hz))
  have hsign : ∀ a : ℝ, a ≠ 0 → ∃ t : ℝ, (t = 1 ∨ t = -1) ∧ 0 < t * a := by
    intro a ha
    rcases lt_or_gt_of_ne ha with hlt | hgt
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  obtain ⟨t, ht, hty⟩ := hsign _ (sub_ne_zero.mpr hy0)
  have ht0 : t ≠ 0 := by rcases ht with rfl | rfl <;> norm_num
  have hpos : g '' (B ∩ {w | 0 < t * (w.2.2 - c₀)}) ⊆ interior C := by
    rcases hside t with h | h
    · exact h
    · exact (h (hhalfmem y hyU hyB t hty) (interior_subset hyC)).elim
  have hy't : ¬ 0 < t * ((φ y').2.2 - c₀) := fun hz =>
    hy'C (interior_subset (hpos (hhalfmem y' hy'U hy'B t hz)))
  have hy'neg : 0 < -t * ((φ y').2.2 - c₀) := by
    have hne := mul_ne_zero ht0 (sub_ne_zero.mpr hy'0)
    have := lt_of_le_of_ne (not_lt.mp hy't) hne
    linarith
  have hneg : g '' (B ∩ {w | 0 < -t * (w.2.2 - c₀)}) ⊆ Cᶜ := by
    rcases hside (-t) with h | h
    · exact (hy'C (interior_subset (h (hhalfmem y' hy'U hy'B (-t) hy'neg)))).elim
    · exact h
  refine ⟨t, ht, fun z hz hzB => ⟨fun hzC => ?_, fun hz0 => ?_⟩⟩
  · by_contra hn
    have hn' : 0 < -t * ((φ z).2.2 - c₀) := by linarith [not_le.mp hn]
    exact hneg (hhalfmem z hz hzB (-t) hn') hzC
  · rcases hz0.lt_or_eq with hpos' | hzero
    · exact interior_subset (hpos (hhalfmem z hz hzB t hpos'))
    · have h0 : (φ z).2.2 = c₀ := by
        have := (mul_eq_zero.mp hzero.symm).resolve_left ht0
        linarith
      exact hCc.frontier_subset ((hUC z hz).mpr h0)

theorem IsPseudoCell.exists_push_of_ball_frontier {Ec Eint Ebd C Z O : Set E3} {P : E3}
    (hpc : IsPseudoCell Ec Eint Ebd P) (hC : IsPLBall 3 C) (hZ : IsCompact Z)
    (hZE : Z ⊆ Eint \ {P}) (hO : IsOpen O) (hZO : Z ⊆ O)
    (hfront : O ∩ Ec = O ∩ frontier C) :
    ∃ Φ : E3 → E3, IsPLHomeomorphOn Φ univ univ ∧ (∀ y, y ∉ O → Φ y = y) ∧
      ∀ y ∈ C, Φ y ∈ C ∧ (Φ y ∈ Ec → y ∉ Z ∧ Φ y = y) := by
  have hloc : ∀ x ∈ Z, ∃ (Ψ : E3 → E3) (W : Set E3),
      IsPLHomeomorphOn Ψ univ univ ∧ W ∈ 𝓝 x ∧
      (∀ y, y ∉ O → Ψ y = y) ∧ (∀ y, Ψ y ∈ (∅ : Set E3) ↔ y ∈ (∅ : Set E3)) ∧
      ∀ y ∈ C, Ψ y ∈ C ∧ (Ψ y ∈ Ec → y ∈ Ec ∧ y ∉ W ∧ Ψ y = y) := by
    intro x hx
    obtain ⟨U, V, φ, hU, hV, hxU, hUO, hφ, hE⟩ :=
      hpc.exists_flatChart (hZE hx).1 (hZE hx).2 (hO.mem_nhds (hZO hx))
    have hxE : x ∈ Ec := hpc.carrierEq.symm ▸ Or.inl (hZE hx).1
    have hφx : (φ x).2.2 = 0 := (hE x hxU).mp hxE
    have hUE : ∀ y ∈ U, y ∈ Ec ↔ (φ y).2.2 = (φ x).2.2 := by
      intro y hy
      rw [hφx]
      exact hE y hy
    have hUC : ∀ y ∈ U, y ∈ frontier C ↔ (φ y).2.2 = (φ x).2.2 := by
      intro y hy
      rw [← hUE y hy]
      exact ⟨fun hyC => (hfront.symm.subset ⟨hUO hy, hyC⟩).2,
        fun hyE => (hfront.subset ⟨hUO hy, hyE⟩).2⟩
    obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hV (φ x) (hφ.bijOn.mapsTo hxU)
    have hr : 0 < ε / 2 := half_pos hε
    have hball : Metric.closedBall (φ x) (ε / 2) ⊆ V :=
      (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεV
    obtain ⟨s, hs, hside⟩ := exists_side_of_regular_closed_chart hC.isPolyhedron.isClosed
      hC.closure_interior hφ hU hxU ((hfront.subset ⟨hZO hx, hxE⟩).2) hr hball hUC
    obtain ⟨Ψ, W, hΨ, hW, hΨU, hΨX, hΨC⟩ :=
      exists_isPLHomeomorphOn_push_of_chart hU hφ hxU hr hball hs
        (fun y hy _ => hUE y hy) hside (X := ∅) (by intros; rfl)
    exact ⟨Ψ, W, hΨ, hW, fun y hy => hΨU y fun hyU => hy (hUO hyU), hΨX, hΨC⟩
  obtain ⟨Φ, hΦ, hΦO, -, hΦC⟩ := exists_isPLHomeomorphOn_push_of_forall hZ hloc
  exact ⟨Φ, hΦ, hΦO, hΦC⟩

theorem IsPseudoCell.exists_disk_push_of_ball_frontier {Ec Eint Ebd C Z O Δ : Set E3}
    {P : E3} (hpc : IsPseudoCell Ec Eint Ebd P) (hC : IsPLBall 3 C) (hZ : IsCompact Z)
    (hZE : Z ⊆ Eint \ {P}) (hO : IsOpen O) (hZO : Z ⊆ O)
    (hfront : O ∩ Ec = O ∩ frontier C) {r : (Fin 3 → ℝ) → E3}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ)
    (hΔC : Δ ∩ O ⊆ C) (hΔZ : Δ ∩ O ∩ Ec ⊆ Z)
    (hbdO : Disjoint (r '' stdSimplexBoundary 2) O) :
    ∃ (Δ' : Set E3) (q : (Fin 3 → ℝ) → E3),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ' ∧
      q '' stdSimplexBoundary 2 = r '' stdSimplexBoundary 2 ∧
      Δ' ⊆ Δ ∪ O ∧ Δ' ∩ Ec = (Δ \ O) ∩ Ec := by
  obtain ⟨Φ, hΦ, hΦO, hΦC⟩ := hpc.exists_push_of_ball_frontier hC hZ hZE hO hZO hfront
  have hmapO : ∀ y ∈ O, Φ y ∈ O := by
    intro y hy
    by_contra hn
    have hyy := hΦ.bijOn.injOn (mem_univ y) (mem_univ (Φ y)) (hΦO (Φ y) hn).symm
    exact hn (hyy ▸ hy)
  have hΦΔ := hΦ.restrict (show IsPLBall 2 Δ from ⟨r, hr⟩).isPolyhedron (subset_univ Δ)
  have hfix : EqOn Φ id (r '' stdSimplexBoundary 2) :=
    fun y hy => hΦO y (Set.disjoint_left.mp hbdO hy)
  refine ⟨Φ '' Δ, Φ ∘ r, hr.trans hΦΔ, ?_, ?_, ?_⟩
  · rw [image_comp, hfix.image_eq, image_id]
  · rintro _ ⟨y, hy, rfl⟩
    by_cases hyO : y ∈ O
    · exact Or.inr (hmapO y hyO)
    · rw [hΦO y hyO]
      exact Or.inl hy
  · ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hxE⟩
      by_cases hxO : x ∈ O
      · obtain ⟨hxZ, hfixx⟩ := (hΦC x (hΔC ⟨hx, hxO⟩)).2 hxE
        rw [hfixx] at hxE
        exact (hxZ (hΔZ ⟨⟨hx, hxO⟩, hxE⟩)).elim
      · rw [hΦO x hxO] at hxE ⊢
        exact ⟨⟨hx, hxO⟩, hxE⟩
    · rintro ⟨⟨hy, hyO⟩, hyE⟩
      exact ⟨⟨y, hy, hΦO y hyO⟩, hyE⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PseudoCellBallPush.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PseudoCellDiskPatchPush.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsPseudoCell.exists_disk_push_of_coincident_patch {Ec Eint Ebd Γ D T Ω : Set E3}
    {P : E3} (hpc : IsPseudoCell Ec Eint Ebd P) {r : (Fin 3 → ℝ) → E3}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Γ)
    (hD : IsPLBall 2 D) (hDΓ : D ⊆ r '' openSimplex (stdVertices 1))
    (hDE : D ⊆ Eint \ {P}) (hT : IsClosed T) (hDT : Disjoint D T)
    (hΓE : Γ ∩ Ec ⊆ D ∪ T) (hΩ : IsOpen Ω) (hΓΩ : Γ ⊆ Ω) :
    ∃ (Γ' : Set E3) (q : (Fin 3 → ℝ) → E3),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Γ' ∧
      q '' stdSimplexBoundary 2 = r '' stdSimplexBoundary 2 ∧
      Γ' ⊆ Ω ∧ Γ' ∩ Ec = (Γ \ D) ∩ Ec := by
  let _ : DecidableEq E3 := fun a b => Classical.propDecidable (a = b)
  have hΓ : IsPLBall 2 Γ := ⟨r, hr⟩
  let J := r '' stdSimplexBoundary 2
  have hJ : IsClosed J := hr.isPLSphere_image_stdSimplexBoundary.isPolyhedron.isClosed
  have hDsub : D ⊆ Γ := hDΓ.trans ((image_mono
    (openSimplex_stdVertices_subset_stdSimplex (n := 1))).trans hr.image_eq.subset)
  have hDJ : Disjoint D J := by
    apply disjoint_left.mpr
    intro x hx hxJ
    have := hDΓ hx
    rw [hr.image_openSimplex_stdVertices] at this
    exact this.2 hxJ
  let W := (Ω ∩ Tᶜ) ∩ Jᶜ
  have hW : IsOpen W := (hΩ.inter hT.isOpen_compl).inter hJ.isOpen_compl
  have hDW : D ⊆ W := fun x hx =>
    ⟨⟨hΓΩ (hDsub hx), disjoint_left.mp hDT hx⟩, disjoint_left.mp hDJ hx⟩
  obtain ⟨M, s, hs, hME, hMW, hDM, hag⟩ :=
    hpc.exists_disk_neighborhood hD hDE hW hDW
  have hM : IsPLBall 2 M := ⟨s, hs⟩
  have hDsubM : D ⊆ M := hDM.trans ((image_mono
    (openSimplex_stdVertices_subset_stdSimplex (n := 1))).trans hs.image_eq.subset)
  have hMEc : M ⊆ Ec := fun x hx => hpc.carrierEq.symm ▸ Or.inl (hME hx).1
  have hΓM : Γ ∩ M = D := by
    apply Subset.antisymm
    · intro x hx
      exact (hΓE ⟨hx.1, hMEc hx.2⟩).resolve_right (hMW hx.2).1.2
    · exact subset_inter hDsub hDsubM
  let V := {x | ∀ᶠ y in 𝓝 x, y ∈ M ↔ y ∈ Ec} ∩ W
  have hV : IsOpen V := isOpen_setOfPred_eventually_nhds.inter hW
  have hDV : D ⊆ V := fun x hx => ⟨hag x hx, hDW hx⟩
  have hdim : Module.finrank ℝ E3 = 3 := by simp
  obtain ⟨F, hF, hFcard, hFM⟩ := exists_affineIndependent_openSimplex_superset 3 hdim
    (hΓ.isPolyhedron.isCompact.union hM.isPolyhedron.isCompact).isBounded
  let K := simplexComplex F hF
  let _ : Finite K.faces := (simplexComplex_faces_finite F hF).to_subtype
  have hKspace : K.space = convexHull ℝ (F : Set E3) :=
    simplexComplex_space F hF (Finset.card_pos.mp (by omega))
  have hKball : IsPLBall 3 K.space := hKspace.symm ▸
    isPLBall_convexHull_of_affineIndependent F hF hFcard
  have hK := hKball.isCombinatorialManifoldWithBoundary
  have hint : interior K.space = openSimplex F := by
    rw [hKspace, interior_convexHull_eq_openSimplex hF (by omega)]
  have hΓint : Γ ⊆ interior K.space :=
    (subset_union_left.trans hFM).trans hint.symm.subset
  have hMint : M ⊆ interior K.space :=
    (subset_union_right.trans hFM).trans hint.symm.subset
  have hDint : D ⊆ interior K.space := hDsub.trans hΓint
  have hUnhds : V ∩ interior K.space ∈ 𝓝ˢ[K.space] D :=
    mem_nhdsSetWithin.mpr ⟨V ∩ interior K.space, hV.inter isOpen_interior,
      subset_inter hDV hDint, inter_subset_left⟩
  have hUdis : Disjoint (V ∩ interior K.space) (boundaryComplex 3 K).space := by
    rw [← frontier_space_eq_boundaryComplex_space_of_finrank hdim K hK]
    exact disjoint_interior_frontier.mono_left inter_subset_right
  have hlocal : Γ ∪ M ∈ 𝓝ˢ[Γ ∪ M] D :=
    mem_nhdsSetWithin.mpr ⟨univ, isOpen_univ, subset_univ D, inter_subset_right⟩
  obtain ⟨N, B, g, q₁, A₁, Δ₁, C', hBfin, -, hB, hDN, -, -,
      hNnhds, -, hg, -, -, -, hΔ₁, -, hfront, hinter, -, -, -, -, -, hΓB, -, -, -, -, -⟩ :=
    hK.exists_surface_split_local_traces_with_side_trace hD hr hs hDΓ hDM
      hDsub hDsubM hΓM (hΓint.trans interior_subset) (hMint.trans interior_subset)
      subset_union_left subset_union_right hlocal hUnhds hUdis
  let _ : Finite B.faces := hBfin.to_subtype
  have hNnhds' : ∀ x ∈ D, N ∈ 𝓝 x := by
    intro x hx
    have h := hNnhds x hx
    rwa [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp (hDint hx))] at h
  have hDΔ₁ : Disjoint D Δ₁ := by
    apply disjoint_left.mpr
    intro x hx hxΔ₁
    have hxg : x ∈ g '' stdSimplexBoundary 2 :=
      hinter.subset ⟨⟨hDsubM hx, hDN hx⟩, hxΔ₁⟩
    apply hg.notMem_image_stdSimplexBoundary_of_mem_nhdsWithin hpc.isOpenCell
      (hDE hx).1 ?_ hxg
    apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    refine ⟨N ∩ {y | y ∈ M ↔ y ∈ Ec}, Filter.inter_mem (hNnhds' x hx) (hag x hx), ?_⟩
    rintro y ⟨⟨hyN, hy⟩, hyE⟩
    exact ⟨hy.mpr (hpc.carrierEq.symm ▸ Or.inl hyE), hyN⟩
  let O := (interior N ∩ V) \ Δ₁
  have hO : IsOpen O := (isOpen_interior.inter hV).sdiff hΔ₁.isPolyhedron.isClosed
  have hDO : D ⊆ O := fun x hx =>
    ⟨⟨mem_interior_iff_mem_nhds.mpr (hNnhds' x hx), hDV hx⟩,
      disjoint_left.mp hDΔ₁ hx⟩
  have hOV : O ⊆ V := inter_subset_left.trans inter_subset_right
  have hON : O ⊆ N := (inter_subset_left.trans inter_subset_left).trans interior_subset
  have hfrontO : O ∩ Ec = O ∩ frontier B.space := by
    rw [frontier_space_eq_boundaryComplex_space_of_finrank hdim B
      hB.isCombinatorialManifoldWithBoundary, hfront]
    ext x
    constructor
    · rintro ⟨hxO, hxE⟩
      exact ⟨hxO, Or.inl ⟨(hOV hxO).1.self_of_nhds.mpr hxE, hON hxO⟩⟩
    · rintro ⟨hxO, hx | hx⟩
      · exact ⟨hxO, hMEc hx.1⟩
      · exact (hxO.2 hx).elim
  have hΓC : Γ ∩ O ⊆ B.space := fun x hx =>
    (hΓB.symm.subset ⟨hx.1, hON hx.2⟩).2
  have hΓD : Γ ∩ O ∩ Ec ⊆ D := fun x hx =>
    (hΓE ⟨hx.1.1, hx.2⟩).resolve_right (hOV hx.1.2).2.1.2
  have hJO : Disjoint (r '' stdSimplexBoundary 2) O :=
    disjoint_left.mpr fun x hxJ hxO => (hOV hxO).2.2 hxJ
  obtain ⟨Γ', q, hq, hqb, hΓ'sub, htrace⟩ :=
    hpc.exists_disk_push_of_ball_frontier hB hD.isPolyhedron.isCompact hDE hO hDO
      hfrontO hr hΓC hΓD hJO
  refine ⟨Γ', q, hq, hqb, hΓ'sub.trans (union_subset hΓΩ ?_), ?_⟩
  · exact hOV.trans (fun _ hx => hx.2.1.1)
  · rw [htrace]
    ext x
    constructor
    · rintro ⟨⟨hxΓ, hxO⟩, hxE⟩
      exact ⟨⟨hxΓ, fun hxD => hxO (hDO hxD)⟩, hxE⟩
    · rintro ⟨⟨hxΓ, hxD⟩, hxE⟩
      exact ⟨⟨hxΓ, fun hxO => hxD (hΓD ⟨⟨hxΓ, hxO⟩, hxE⟩)⟩, hxE⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PseudoCellDiskPatchPush.lean ======
