-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34SecondTraceTransport.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34TargetCrosscutCancellation.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CollaredSheetAnnuliBoundary.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SquareShellArcs.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SquareShellCrosscutTools.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34ExpandedSquareCrosscuts.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamBaseArcs.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SynchronizedBaseArcs.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SynchronizedCrosscutNeighborhood.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamFillingTraceMotion.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34BandForbiddenBoundary.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentBandForbiddenBoundary.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentFillingCrossingNeighborhood.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentPairedFillingSeamNeighborhood.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentSeamMarkedBandFilling.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentCarrierBandStep.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34TargetDiskCancellation
import Submission.DG.Topology.PiecewiseLinear.Section34CapDeletion
import Submission.DG.Topology.PiecewiseLinear.Section34SupportedVertexModification
import Submission.DG.Topology.PiecewiseLinear.Section34SquareCrosscutCancellation
import Submission.DG.Topology.PiecewiseLinear.Section34CollaredSheetAnnuliActual
import Submission.DG.Topology.PiecewiseLinear.PLHomeomorphTopology
import Submission.DG.Topology.PiecewiseLinear.CircleFourPoints
import Submission.DG.Topology.PiecewiseLinear.Section34SeamCorrectionComposition
import Submission.DG.Topology.PiecewiseLinear.Section34SeamCorrectionPlacement
import Submission.DG.Topology.PiecewiseLinear.Section34CylindricalLocalChart
import Submission.DG.Topology.PiecewiseLinear.Section34SynchronizedFillingEnlargement
import Submission.DG.Topology.PiecewiseLinear.Section34ExpandedSquareCrossingChartsSwap
import Submission.DG.Topology.PiecewiseLinear.Section34CollarSheetLocalization
import Submission.DG.Topology.PiecewiseLinear.Section34InnerTubeRims
import Submission.DG.Topology.PiecewiseLinear.Section34CarrierCancellationDescent
import Submission.DG.Topology.PiecewiseLinear.Section34ActualFillingCrossingNeighborhood
import Submission.DG.Topology.PiecewiseLinear.Section34CurrentFillingBoundaryCollar
import Submission.DG.Topology.PiecewiseLinear.Section34CrossingPreservation
import Submission.DG.Topology.PiecewiseLinear.Section34FaceAlignedBandFilling
import Submission.DG.Topology.PiecewiseLinear.Section34SeamMarkedBandFilling
import Submission.DG.Topology.PiecewiseLinear.Section34CurrentCollaredFillingCylinder
import Submission.DG.Topology.PiecewiseLinear.Section34CurrentCarrierBandFilling

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SecondTraceTransport.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphInto.invFunOn_second_trace_family
    {M ι : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P) {A B : Set M} (hAP : A ⊆ u '' P)
    {Γ : ι → Set M} (hΓ : ∀ i, IsPolyhedralSphere (n := 3) 1 (Γ i))
    (hdis : Pairwise fun i j => Disjoint (Γ i) (Γ j)) (hfull : A ∩ B = ⋃ i, Γ i) :
    (∀ i, IsPLSphere 1 (Function.invFunOn u P '' Γ i)) ∧
      (Pairwise fun i j => Disjoint (Function.invFunOn u P '' Γ i)
        (Function.invFunOn u P '' Γ j)) ∧
      (P ∩ u ⁻¹' B) ∩ (Function.invFunOn u P '' A) =
        ⋃ i, Function.invFunOn u P '' Γ i := by
  let τ := Function.invFunOn u P
  have hright : RightInvOn τ u (u '' P) := hu.injOn.bijOn_image.invOn_invFunOn.2
  have hτmap : MapsTo τ (u '' P) P := hu.injOn.bijOn_image.surjOn.mapsTo_invFunOn
  have hΓP (i : ι) : Γ i ⊆ u '' P :=
    (subset_iUnion Γ i).trans (hfull.symm.subset.trans (inter_subset_left.trans hAP))
  refine ⟨fun i => hu.isPLSphere_invFunOn_image (hΓ i) (hΓP i), ?_, ?_⟩
  · intro i j hij
    refine disjoint_left.mpr ?_
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have heq : y = x := (hright (hΓP j hy)).symm.trans
      ((congrArg u hyx).trans (hright (hΓP i hx)))
    exact disjoint_left.mp (hdis hij) hx (heq ▸ hy)
  · change (P ∩ u ⁻¹' B) ∩ (τ '' A) = ⋃ i, τ '' Γ i
    rw [← image_iUnion, ← hfull]
    ext x
    constructor
    · rintro ⟨⟨hxP, hxB⟩, a, ha, hax⟩
      have hxa : u x = a := hax ▸ hright (hAP ha)
      exact ⟨a, ⟨ha, hxa ▸ hxB⟩, hax⟩
    · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
      refine ⟨⟨hτmap (hAP ha), ?_⟩, a, ha, rfl⟩
      change u (τ a) ∈ B
      rw [hright (hAP ha)]
      exact hb

theorem IsPLHomeomorphInto.exists_second_trace_motion_of_model_motion
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P S : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P) (hP : IsPolyhedron P)
    (hS : IsCompact S) (hSP : S ⊆ interior P)
    {A B : Set M} (hAP : A ⊆ u '' P) {Γ : ι → Set M}
    (hfull : A ∩ B = ⋃ i, Γ i) (I : Set ι)
    (H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
    (hH : IsPLHomeomorphOn H univ univ) (hfix : EqOn H id Sᶜ)
    (hkeep : ∀ i : I, Disjoint S (Function.invFunOn u P '' Γ i.1))
    (htrace : H '' (P ∩ u ⁻¹' B) ∩ (Function.invFunOn u P '' A) =
      ⋃ i : I, Function.invFunOn u P '' Γ i.1) :
    ∃ ψ : M ≃ₜ M, IsCompact (u '' S) ∧ EqOn ψ id (u '' S)ᶜ ∧
      IsPLOn 3 3 ψ (interior (u '' P)) ∧
      (∀ i : I, Disjoint (u '' S) (Γ i.1)) ∧
      (∀ i : I, ∀ x ∈ Γ i.1, ψ =ᶠ[𝓝 x] id) ∧ A ∩ ψ '' B = ⋃ i : I, Γ i.1 := by
  let τ := Function.invFunOn u P
  have hleft : LeftInvOn τ u P := hu.injOn.leftInvOn_invFunOn
  have hright : RightInvOn τ u (u '' P) := hu.injOn.bijOn_image.invOn_invFunOn.2
  have hΓP (i : ι) : Γ i ⊆ u '' P :=
    (subset_iUnion Γ i).trans (hfull.symm.subset.trans (inter_subset_left.trans hAP))
  have hback (i : ι) : u '' (τ '' Γ i) = Γ i := by
    rw [image_image]
    exact (image_congr fun x hx => hright (hΓP i hx)).trans (image_id' (Γ i))
  obtain ⟨ψ, hoff, hconj, hψ⟩ := hu.exists_supported_model_motion hP hS hSP H hH hfix
  have hHP : H '' P = P :=
    image_eq_of_homeomorph_eqOn_compl_of_subset H hfix (hSP.trans interior_subset)
  have hK : IsCompact (u '' S) :=
    hS.image_of_continuousOn (hu.continuousOn.mono (hSP.trans interior_subset))
  have hdis (i : I) : Disjoint (u '' S) (Γ i.1) := by
    refine disjoint_left.mpr ?_
    rintro z ⟨x, hx, rfl⟩ hxΓ
    apply disjoint_left.mp (hkeep i) hx
    exact ⟨u x, hxΓ, hleft (interior_subset (hSP hx))⟩
  refine ⟨ψ, hK, hoff, hψ, hdis, ?_, ?_⟩
  · intro i x hx
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds (disjoint_right.mp (hdis i) hx)]
      with y hy
    exact hoff hy
  · rw [hu.inter_image_eq_of_model_conjugacy H ψ hHP hconj hAP, inter_comm,
      htrace, image_iUnion]
    congr 1
    funext i
    exact hback i.1

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SecondTraceTransport.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34TargetCrosscutCancellation.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem pullback_trace {E M : Type*} {u : E → M} {P S T : Set E}
    (hu : InjOn u P) (hSP : S ⊆ P) (hTS : T ⊆ S) {B : Set M}
    (htrace : u '' S ∩ B = u '' T) : (P ∩ u ⁻¹' B) ∩ S = T := by
  ext x
  constructor
  · rintro ⟨⟨hxP, hxB⟩, hxS⟩
    have hxT : u x ∈ u '' T := htrace ▸ ⟨mem_image_of_mem u hxS, hxB⟩
    obtain ⟨z, hz, hzx⟩ := hxT
    exact hu (hSP (hTS hz)) hxP hzx ▸ hz
  · intro hx
    have hxB : u x ∈ B := (htrace.symm ▸ mem_image_of_mem u hx).2
    exact ⟨⟨hSP (hTS hx), hxB⟩, hTS hx⟩

theorem IsPLHomeomorphInto.exists_second_trace_motion_of_two_interior_crossings
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P S : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P) (hP : IsPolyhedron P)
    (hS : IsCompact S) (hSP : S ⊆ interior P) {A B : Set M} (hAP : A ⊆ u '' P)
    {N J L : Set (ℝ × ℝ)} (hN : IsPLBall 2 N) {γ δ : ℝ → ℝ × ℝ}
    (hγ : IsPLHomeomorphOn γ (Icc 0 1) J) (hJN : J ⊆ N)
    (hJends : J ∩ frontier N = {γ 0, γ 1})
    (hδ : IsPLHomeomorphOn δ (Icc 0 1) L) (hLN : L ⊆ N)
    (hLends : L ∩ frontier N = {δ 0, δ 1})
    (p : Fin 2 → ℝ × ℝ) (hpN : ∀ i, p i ∈ interior N) (hpne : p 0 ≠ p 1)
    (htrace : J ∩ L = {p 0, p 1})
    (e : Fin 2 → OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (ε : Fin 2 → ℝ) (hε : ∀ i, 0 < ε i)
    (hsource : ∀ i, Ioo (-ε i) (ε i) ×ˢ Ioo (-ε i) (ε i) ⊆ (e i).source)
    (hcenter : ∀ i, e i (0, 0) = p i)
    (hcurve : ∀ i, ∀ z ∈ Ioo (-ε i) (ε i) ×ˢ Ioo (-ε i) (ε i),
      e i z ∈ L ↔ z.2 = 0)
    (haxis : ∀ i, ∀ s ∈ Ioo (-ε i) (ε i), e i (0, s) ∈ J)
    {f : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : IsCylindricalDiagram f N S) (hends : ∀ x ∈ N, f (x, 0) = f (x, 1))
    (hfront : frontier S ⊆ f '' (frontier N ×ˢ Icc (0 : ℝ) 1))
    (hB : u '' S ∩ B = (u ∘ f) '' (J ×ˢ Icc (0 : ℝ) 1))
    (hA : u '' S ∩ A = (u ∘ f) '' (L ×ˢ Icc (0 : ℝ) 1))
    {ι : Type*} [Finite ι] {Γ : ι → Set M}
    (hΓ : ∀ i, IsPolyhedralSphere (n := 3) 1 (Γ i))
    (hΓdis : Pairwise fun i j => Disjoint (Γ i) (Γ j)) (hfull : A ∩ B = ⋃ i, Γ i) :
    ∃ (I : Set ι) (ψ : M ≃ₜ M), Nat.card I < Nat.card ι ∧
      IsCompact (u '' S) ∧ EqOn ψ id (u '' S)ᶜ ∧
      IsPLOn 3 3 ψ (interior (u '' P)) ∧
      (∀ i : I, Disjoint (u '' S) (Γ i.1)) ∧
      (∀ i : I, ∀ x ∈ Γ i.1, ψ =ᶠ[𝓝 x] id) ∧ A ∩ ψ '' B = ⋃ i : I, Γ i.1 := by
  let τ := Function.invFunOn u P
  have hSP' : S ⊆ P := hSP.trans interior_subset
  have hJS : f '' (J ×ˢ Icc (0 : ℝ) 1) ⊆ S := by
    rw [← hf.image_eq]
    exact image_mono (prod_mono hJN Subset.rfl)
  have hLS : f '' (L ×ˢ Icc (0 : ℝ) 1) ⊆ S := by
    rw [← hf.image_eq]
    exact image_mono (prod_mono hLN Subset.rfl)
  have hX : (P ∩ u ⁻¹' B) ∩ S = f '' (J ×ˢ Icc (0 : ℝ) 1) :=
    pullback_trace hu.injOn hSP' hJS (hB.trans (image_comp u f _))
  have hYeq : τ '' A = P ∩ u ⁻¹' A := by
    have hleft : LeftInvOn τ u P := hu.injOn.leftInvOn_invFunOn
    have hright : RightInvOn τ u (u '' P) := hu.injOn.bijOn_image.invOn_invFunOn.2
    have hmap : MapsTo τ (u '' P) P := hu.injOn.bijOn_image.surjOn.mapsTo_invFunOn
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨hmap (hAP ha), ?_⟩
      change u (τ a) ∈ A
      rwa [hright (hAP ha)]
    · rintro ⟨hxP, hxA⟩
      exact ⟨u x, hxA, hleft hxP⟩
  have hY : (τ '' A) ∩ S = f '' (L ×ˢ Icc (0 : ℝ) 1) := by
    rw [hYeq]
    exact pullback_trace hu.injOn hSP' hLS (hA.trans (image_comp u f _))
  obtain ⟨hmodelΓ, hmodelDis, hmodelFull⟩ :=
    hu.invFunOn_second_trace_family hAP hΓ hΓdis hfull
  obtain ⟨I, H, hlt, hH, hfix, hkeep, -, hmodelTrace⟩ :=
    exists_strict_square_cylindrical_cancellation_of_two_interior_crossings
      hN hγ hJN hJends hδ hLN hLends p hpN hpne htrace e ε hε hsource hcenter
      hcurve haxis hf hends hfront hX hY hmodelΓ hmodelDis hmodelFull
  obtain ⟨ψ, hcompact, hoff, hPL, hdis, hgerms, hfinal⟩ :=
    hu.exists_second_trace_motion_of_model_motion hP hS hSP hAP hfull I H
      hH hfix hkeep hmodelTrace
  exact ⟨I, ψ, hlt, hcompact, hoff, hPL, hdis, hgerms, hfinal⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34TargetCrosscutCancellation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CollaredSheetAnnuliBoundary.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem section34_square_shell_top_frontier {c : ℝ} (hc : 0 ≤ c) :
    (fun p : ℝ × ℝ => section34SquareShellFlatten c (p, c)) ''
      frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) =
        frontier (Icc (-c) (1 + c) ×ˢ Icc (-c) (1 + c)) := by
  let η := fun t : ℝ => (1 + 2 * c) * t + -c
  have hη : IsPLHomeomorphOn η (Icc (0 : ℝ) 1) (Icc (-c) (1 + c)) :=
    isPLHomeomorphOn_mul_add_Icc (by linarith) (by ring) (by ring)
  have htop (x : ℝ) (hx : 0 ≤ x) : section34SquareShellScalar c x c = η x := by
    unfold section34SquareShellScalar
    rw [max_eq_right (by nlinarith [mul_nonneg hc hx])]
    dsimp only [η]
    ring
  have heq : EqOn (fun p : ℝ × ℝ => section34SquareShellFlatten c (p, c))
      (Prod.map η η) (frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) := by
    intro p hp
    have hp' := (isClosed_Icc.prod isClosed_Icc).frontier_subset hp
    exact Prod.ext (htop p.1 hp'.1.1) (htop p.2 hp'.2.1)
  exact (image_congr heq).trans ((hη.prodMap hη).image_frontier rfl
    (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc))

theorem IsCylindricalDiagram.frontier_eq_top_collar
    {R V : Set (EuclideanSpace ℝ (Fin 3))}
    {g H : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ρ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)} {c : ℝ}
    (hH : IsCylindricalDiagram H (Icc (-c) (1 + c) ×ˢ Icc (-c) (1 + c)) V)
    (hc : 0 < c)
    (hfront : frontier R = g ''
      (frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1))
    (hshell : ∀ p ∈ frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1),
      ∀ s ∈ Icc (0 : ℝ) 1, H (section34SquareShellFlatten c (p, c), s) = ρ (g (p, s), c)) :
    frontier V = ρ '' (frontier R ×ˢ {c}) := by
  have hbase : IsPLBall 2 (Icc (-c) (1 + c) ×ˢ Icc (-c) (1 + c)) :=
    isPLBall_two_prod (isPLBall_Icc (by linarith)) (isPLBall_Icc (by linarith))
  rw [hH.frontier_eq_image_base_frontier hbase (by simp) (by simp)]
  apply Subset.antisymm
  · rintro _ ⟨⟨q, s⟩, ⟨hq, hs⟩, rfl⟩
    obtain ⟨p, hp, rfl⟩ := (section34_square_shell_top_frontier hc.le).symm.subset hq
    exact ⟨(g (p, s), c), ⟨hfront.symm.subset ⟨(p, s), ⟨hp, hs⟩, rfl⟩, rfl⟩,
      (hshell p hp s hs).symm⟩
  · rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    change t = c at ht
    subst t
    obtain ⟨⟨p, s⟩, ⟨hp, hs⟩, rfl⟩ := hfront.subset hx
    exact ⟨(section34SquareShellFlatten c (p, c), s),
      ⟨(section34_square_shell_top_frontier hc.le).subset (mem_image_of_mem _ hp), hs⟩,
      hshell p hp s hs⟩

theorem inter_frontier_of_image_trace
    {E M : Type*} [TopologicalSpace E] {u : E → M} {P V X K : Set E} {A : Set M}
    (hu : InjOn u P) (hV : IsClosed V) (hVP : V ⊆ P) (hXP : X ⊆ P) (hKP : K ⊆ P)
    (hX : u '' X = u '' V ∩ A) (hK : u '' K = u '' frontier V ∩ A) :
    X ∩ frontier V = K := by
  apply (hu.image_eq_image_iff (inter_subset_left.trans hXP) hKP).mp
  rw [hu.image_inter hXP (hV.frontier_subset.trans hVP), hX, hK]
  ext y
  have hs : u '' frontier V ⊆ u '' V := image_mono hV.frontier_subset
  simp only [mem_inter_iff]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hs h.1, h.2⟩, h.1⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CollaredSheetAnnuliBoundary.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SquareShellArcs.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem isPLHomeomorphOn_square_shell_path {c : ℝ} (hc : 0 < c)
    {γ : ℝ → ℝ × ℝ} (hγ : IsPiecewiseAffineOn γ (Icc 0 c))
    (hγbd : MapsTo γ (Icc 0 c) (frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) :
    let η := fun t : ℝ => section34SquareShellFlatten c (γ t, t)
    IsPLHomeomorphOn η (Icc 0 c) (η '' Icc 0 c) ∧
      η '' Icc 0 c ⊆ Icc (-c) (1 + c) ×ˢ Icc (-c) (1 + c) ∧
      η 0 = γ 0 ∧
      (η '' Icc 0 c) ∩ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = {γ 0} ∧
      (η '' Icc 0 c) ∩ frontier (Icc (-c) (1 + c) ×ˢ Icc (-c) (1 + c)) = {η c} := by
  let Q := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let η := fun t : ℝ => section34SquareShellFlatten c (γ t, t)
  have hσ := isPLHomeomorphOn_section34SquareShellFlatten hc
  have hγQ (t) (ht : t ∈ Icc (0 : ℝ) c) : γ t ∈ Q :=
    (isClosed_Icc.prod isClosed_Icc).frontier_subset (hγbd ht)
  have hgraph : IsPiecewiseAffineOn (fun t : ℝ => (γ t, t)) (Icc 0 c) :=
    hγ.prod_mk isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id.isPiecewiseAffineOn
  have hηpa : IsPiecewiseAffineOn η (Icc 0 c) := by
    simpa only [η, Function.comp_def, preimage_univ, inter_univ] using
      (isPiecewiseAffineOn_section34SquareShellFlatten c).comp hgraph
  have hηinj : InjOn η (Icc 0 c) := by
    intro s hs t ht heq
    exact congrArg Prod.snd (hσ.bijOn.injOn
      (Or.inr ⟨hγbd hs, hs⟩) (Or.inr ⟨hγbd ht, ht⟩) heq)
  have hzero : η 0 = γ 0 :=
    section34_square_shell_flatten_zero hc.le (hγQ 0 ⟨le_rfl, hc.le⟩)
  refine ⟨isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
    isHPolytope_Icc.isPolyhedron hηpa hηinj.bijOn_image,
    ?_, hzero, ?_, ?_⟩
  · rintro y ⟨t, ht, rfl⟩
    exact hσ.bijOn.mapsTo (Or.inr ⟨hγbd ht, ht⟩)
  · apply Subset.antisymm
    · rintro y ⟨⟨t, ht, rfl⟩, hy⟩
      have heq : section34SquareShellFlatten c (γ t, t) =
          section34SquareShellFlatten c (η t, 0) :=
        (section34_square_shell_flatten_zero hc.le hy).symm
      have ht0 : t = 0 := congrArg Prod.snd
        (hσ.bijOn.injOn (Or.inr ⟨hγbd ht, ht⟩)
          (show (η t, (0 : ℝ)) ∈ Q ×ˢ {0} ∪ frontier Q ×ˢ Icc 0 c from
            Or.inl ⟨hy, rfl⟩) heq)
      exact (congrArg η ht0).trans hzero
    · intro y hy
      have hy0 : y = γ 0 := hy
      rw [hy0]
      exact ⟨⟨0, ⟨le_rfl, hc.le⟩, hzero⟩, hγQ 0 ⟨le_rfl, hc.le⟩⟩
  · apply Subset.antisymm
    · rintro y ⟨⟨t, ht, rfl⟩, hy⟩
      obtain ⟨p, hp, heq⟩ := (section34_square_shell_top_frontier hc.le).symm.subset hy
      have htc : t = c := congrArg Prod.snd
        (hσ.bijOn.injOn (Or.inr ⟨hγbd ht, ht⟩)
          (Or.inr ⟨hp, hc.le, le_rfl⟩) heq.symm)
      exact congrArg η htc
    · intro y hy
      have hyc : y = η c := hy
      rw [hyc]
      exact ⟨mem_image_of_mem η ⟨hc.le, le_rfl⟩,
        (section34_square_shell_top_frontier hc.le).subset
          ⟨γ c, hγbd ⟨hc.le, le_rfl⟩, rfl⟩⟩

theorem square_shell_path_inter_of_pointwise_ne {c : ℝ} (hc : 0 < c)
    {γ δ : ℝ → ℝ × ℝ}
    (hγ : MapsTo γ (Icc 0 c) (frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)))
    (hδ : MapsTo δ (Icc 0 c) (frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)))
    (hzero : γ 0 = δ 0) (hne : ∀ t ∈ Ioc (0 : ℝ) c, γ t ≠ δ t) :
    (fun t : ℝ => section34SquareShellFlatten c (γ t, t)) '' Icc 0 c ∩
      (fun t : ℝ => section34SquareShellFlatten c (δ t, t)) '' Icc 0 c = {γ 0} := by
  have hσ := isPLHomeomorphOn_section34SquareShellFlatten hc
  have hγ0 : γ 0 ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    (isClosed_Icc.prod isClosed_Icc).frontier_subset (hγ ⟨le_rfl, hc.le⟩)
  have hz := section34_square_shell_flatten_zero hc.le hγ0
  apply Subset.antisymm
  · rintro y ⟨⟨s, hs, hsy⟩, ⟨t, ht, hty⟩⟩
    have heq := hσ.bijOn.injOn (Or.inr ⟨hγ hs, hs⟩) (Or.inr ⟨hδ ht, ht⟩)
      (hsy.trans hty.symm)
    have hst : s = t := congrArg Prod.snd heq
    have heq' : γ s = δ s := by simpa only [hst] using congrArg Prod.fst heq
    have hs0 : s = 0 := le_antisymm (not_lt.mp fun h => hne s ⟨h, hs.2⟩ heq') hs.1
    exact hsy.symm.trans (hs0 ▸ hz)
  · intro y hy
    have hy0 : y = γ 0 := hy
    rw [hy0]
    exact ⟨⟨0, ⟨le_rfl, hc.le⟩, hz⟩,
      ⟨0, ⟨le_rfl, hc.le⟩, by simpa only [← hzero] using hz⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SquareShellArcs.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SquareShellCrosscutTools.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem square_shell_paths_disjoint_of_disjoint_base_images {c : ℝ} (hc : 0 < c)
    {γ δ : ℝ → ℝ × ℝ}
    (hγ : MapsTo γ (Icc 0 c) (frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)))
    (hδ : MapsTo δ (Icc 0 c) (frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)))
    (hdis : Disjoint (γ '' Icc 0 c) (δ '' Icc 0 c)) :
    Disjoint ((fun t : ℝ => section34SquareShellFlatten c (γ t, t)) '' Icc 0 c)
      ((fun t : ℝ => section34SquareShellFlatten c (δ t, t)) '' Icc 0 c) := by
  apply disjoint_left.mpr
  rintro y ⟨s, hs, hsy⟩ ⟨t, ht, hty⟩
  have heq := (isPLHomeomorphOn_section34SquareShellFlatten hc).bijOn.injOn
    (Or.inr ⟨hγ hs, hs⟩) (Or.inr ⟨hδ ht, ht⟩) (hsy.trans hty.symm)
  exact disjoint_left.mp hdis (mem_image_of_mem _ hs)
    ⟨t, ht, (congrArg Prod.fst heq).symm⟩

theorem exists_PL_arc_of_two_external_arcs
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A P U₀ U₁ : Set E} {δ η₀ η₁ : ℝ → E} {c : ℝ} (hc : 0 < c)
    (hδ : IsPLHomeomorphOn δ (Icc 0 1) A) (hAP : A ⊆ P)
    (hη₀ : IsPLHomeomorphOn η₀ (Icc 0 c) U₀)
    (hη₁ : IsPLHomeomorphOn η₁ (Icc 0 c) U₁)
    (hzero₀ : η₀ 0 = δ 0) (hzero₁ : η₁ 0 = δ 1)
    (hU₀ : U₀ ∩ P = {δ 0}) (hU₁ : U₁ ∩ P = {δ 1}) (hdis : Disjoint U₀ U₁) :
    ∃ α : ℝ → E, IsPLHomeomorphOn α (Icc 0 1) (A ∪ (U₀ ∪ U₁)) ∧
      α 0 = η₀ c ∧ α 1 = η₁ c := by
  have hscale : IsPLHomeomorphOn (fun t : ℝ => c * t) (Icc 0 1) (Icc 0 c) := by
    simpa only [add_zero] using
      (isPLHomeomorphOn_mul_add_Icc hc (show c * 0 + 0 = 0 by ring)
        (show c * 1 + 0 = c by ring))
  have hα₀ := isPLHomeomorphOn_comp_one_sub (hscale.trans hη₀)
  have hα₁ := hscale.trans hη₁
  have hmeet₀ : U₀ ∩ A = {δ 0} := Subset.antisymm
    (fun _ h => hU₀.subset ⟨h.1, hAP h.2⟩)
    (fun _ h => by
      have heq : _ = δ 0 := h
      rw [heq]
      exact ⟨(hU₀.symm.subset rfl).1, hδ.bijOn.mapsTo (by norm_num)⟩)
  have hmeet₁ : A ∩ U₁ = {δ 1} := Subset.antisymm
    (fun _ h => hU₁.subset ⟨h.2, hAP h.1⟩)
    (fun _ h => by
      have heq : _ = δ 1 := h
      rw [heq]
      exact ⟨hδ.bijOn.mapsTo (by norm_num), (hU₁.symm.subset rfl).1⟩)
  obtain ⟨l, hl, hlzero, -, hlone⟩ := exists_isPLHomeomorphOn_Icc_concat hα₀ hδ
    (by simp only [Function.comp_apply, sub_self, mul_zero, hzero₀])
    (by simpa only [Function.comp_apply, sub_self, mul_zero, hzero₀] using hmeet₀)
  have hmeet : (U₀ ∪ A) ∩ U₁ = {l 1} := by
    rw [union_inter_distrib_right, hdis.inter_eq, empty_union, hmeet₁, hlone]
  obtain ⟨α, hα, hαzero, -, hαone⟩ := exists_isPLHomeomorphOn_Icc_concat hl hα₁
    (by simpa only [Function.comp_apply, mul_zero, hzero₁] using hlone.symm) hmeet
  refine ⟨α, ?_, ?_, ?_⟩
  · simpa only [union_assoc, union_left_comm U₀ A U₁] using hα
  · simpa only [Function.comp_apply, sub_zero, mul_one] using hαzero.trans hlzero
  · simpa only [Function.comp_apply, mul_one] using hαone

theorem inter_two_external_arc_unions
    {E : Type*} {A B P U₀ U₁ V₀ V₁ : Set E} {p₀ p₁ : E}
    (hAP : A ⊆ P) (hBP : B ⊆ P) (hAB : A ∩ B = {p₀, p₁})
    (hU₀ : U₀ ∩ P = {p₀}) (hU₁ : U₁ ∩ P = {p₁})
    (hV₀ : V₀ ∩ P = {p₀}) (hV₁ : V₁ ∩ P = {p₁})
    (h₀ : U₀ ∩ V₀ = {p₀}) (h₁ : U₁ ∩ V₁ = {p₁})
    (h01 : Disjoint U₀ V₁) (h10 : Disjoint U₁ V₀) :
    (A ∪ (U₀ ∪ U₁)) ∩ (B ∪ (V₀ ∪ V₁)) = {p₀, p₁} := by
  apply Subset.antisymm
  · rintro x ⟨ha | hu₀ | hu₁, hb | hv₀ | hv₁⟩
    · exact hAB.subset ⟨ha, hb⟩
    · exact Or.inl (hV₀.subset ⟨hv₀, hAP ha⟩)
    · exact Or.inr (hV₁.subset ⟨hv₁, hAP ha⟩)
    · exact Or.inl (hU₀.subset ⟨hu₀, hBP hb⟩)
    · exact Or.inl (h₀.subset ⟨hu₀, hv₀⟩)
    · exact (disjoint_left.mp h01 hu₀ hv₁).elim
    · exact Or.inr (hU₁.subset ⟨hu₁, hBP hb⟩)
    · exact (disjoint_left.mp h10 hu₁ hv₀).elim
    · exact Or.inr (h₁.subset ⟨hu₁, hv₁⟩)
  · intro x hx
    obtain ⟨hxA, hxB⟩ := hAB.symm.subset hx
    exact ⟨Or.inl hxA, Or.inl hxB⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SquareShellCrosscutTools.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ExpandedSquareCrosscuts.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem half_path_data {γ : ℝ → ℝ × ℝ} {c d : ℝ} (hc : c ≤ 2 * d)
    (hγ : IsPiecewiseAffineOn γ (Icc (-d) d))
    (hbd : γ '' Icc (-d) d ⊆ frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) (b : Bool) :
    let σ := fun r : ℝ => if b then -r / 2 else r / 2
    IsPiecewiseAffineOn (γ ∘ σ) (Icc 0 c) ∧
      MapsTo (γ ∘ σ) (Icc 0 c) (frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) ∧
      MapsTo σ (Icc 0 c) (Icc (-d) d) := by
  let σ := fun r : ℝ => if b then -r / 2 else r / 2
  have hmaps : MapsTo σ (Icc 0 c) (Icc (-d) d) := by
    intro r hr
    cases b <;> simp only [σ, Bool.false_eq_true, ↓reduceIte, mem_Icc] <;>
      constructor <;> linarith [hr.1, hr.2]
  have hσ : IsPiecewiseAffineOn σ (Icc 0 c) := by
    have h := isPiecewiseAffineOn_of_affine_of_isHPolytope (P := Icc (0 : ℝ) c)
      ((if b then (-1 / 2 : ℝ) else 1 / 2) • AffineMap.id ℝ ℝ) isHPolytope_Icc
    apply h.congr
    intro r _
    change (if b then -r / 2 else r / 2) = (if b then (-1 / 2 : ℝ) else 1 / 2) * r
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
  have hinter : Icc (0 : ℝ) c ∩ σ ⁻¹' Icc (-d) d = Icc 0 c := inter_eq_left.mpr hmaps
  exact ⟨hinter ▸ hγ.comp hσ, fun r hr => hbd (mem_image_of_mem γ (hmaps hr)), hmaps⟩

theorem exists_expanded_square_crosscuts
    {A B : Set (ℝ × ℝ)} {δ ε : ℝ → ℝ × ℝ}
    (hδ : IsPLHomeomorphOn δ (Icc 0 1) A) (hε : IsPLHomeomorphOn ε (Icc 0 1) B)
    (hεzero : ε 0 = δ 0) (hεone : ε 1 = δ 1)
    (hA : A ⊆ frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hB : B ⊆ frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hAB : A ∩ B = {δ 0, δ 1}) {γ : Fin 2 → ℝ → ℝ × ℝ} {c d : ℝ}
    (hc : 0 < c) (hcd : c ≤ 2 * d)
    (hγ : ∀ k, IsPLHomeomorphOn (γ k) (Icc (-d) d) (γ k '' Icc (-d) d))
    (hγbd : ∀ k, γ k '' Icc (-d) d ⊆ frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hγzero : γ 0 0 = δ 0) (hγone : γ 1 0 = δ 1)
    (hdis : Disjoint (γ 0 '' Icc (-d) d) (γ 1 '' Icc (-d) d)) :
    let ηX := fun (k : Fin 2) (r : ℝ) => section34SquareShellFlatten c (γ k (-r / 2), r)
    let ηY := fun (k : Fin 2) (r : ℝ) => section34SquareShellFlatten c (γ k (r / 2), r)
    let X := A ∪ (ηX 0 '' Icc 0 c ∪ ηX 1 '' Icc 0 c)
    let Y := B ∪ (ηY 0 '' Icc 0 c ∪ ηY 1 '' Icc 0 c)
    let Q := Icc (-c) (1 + c) ×ˢ Icc (-c) (1 + c)
    ∃ α β : ℝ → ℝ × ℝ, IsPLHomeomorphOn α (Icc 0 1) X ∧
      IsPLHomeomorphOn β (Icc 0 1) Y ∧
      α 0 = ηX 0 c ∧ α 1 = ηX 1 c ∧ β 0 = ηY 0 c ∧ β 1 = ηY 1 c ∧
      X ⊆ Q ∧ Y ⊆ Q ∧
      X ∩ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = A ∧
      Y ∩ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = B ∧
      X ∩ frontier Q = {α 0, α 1} ∧ Y ∩ frontier Q = {β 0, β 1} ∧
      X ∩ Y = {δ 0, δ 1} := by
  let P := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let Q := Icc (-c) (1 + c) ×ˢ Icc (-c) (1 + c)
  let σ := fun (b : Bool) (r : ℝ) => if b then -r / 2 else r / 2
  let η := fun (b : Bool) (k : Fin 2) (r : ℝ) =>
    section34SquareShellFlatten c (γ k (σ b r), r)
  let T := fun b k => η b k '' Icc 0 c
  have hhalf (b : Bool) (k : Fin 2) :=
    half_path_data hcd (hγ k).isPiecewiseAffineOn (hγbd k) b
  have harc (b : Bool) (k : Fin 2) :=
    isPLHomeomorphOn_square_shell_path hc (hhalf b k).1 (hhalf b k).2.1
  have hηzero (b : Bool) (k : Fin 2) : η b k 0 = γ k 0 := by
    simpa only [η, σ, Function.comp_apply, neg_zero, zero_div, ite_self] using (harc b k).2.2.1
  have hTP (b : Bool) (k : Fin 2) : T b k ∩ P = {γ k 0} := by
    simpa only [T, η, σ, Function.comp_apply, neg_zero, zero_div, ite_self, P] using
      (harc b k).2.2.2.1
  have hTQ (b : Bool) (k : Fin 2) : T b k ⊆ Q := (harc b k).2.1
  have hTfront (b : Bool) (k : Fin 2) : T b k ∩ frontier Q = {η b k c} :=
    (harc b k).2.2.2.2
  have h01 (b b' : Bool) : Disjoint (T b 0) (T b' 1) := by
    apply square_shell_paths_disjoint_of_disjoint_base_images hc
      (hhalf b 0).2.1 (hhalf b' 1).2.1
    have hs₀ : (γ 0 ∘ σ b) '' Icc 0 c ⊆ γ 0 '' Icc (-d) d := by
      rintro _ ⟨r, hr, rfl⟩
      exact mem_image_of_mem (γ 0) ((hhalf b 0).2.2 hr)
    have hs₁ : (γ 1 ∘ σ b') '' Icc 0 c ⊆ γ 1 '' Icc (-d) d := by
      rintro _ ⟨r, hr, rfl⟩
      exact mem_image_of_mem (γ 1) ((hhalf b' 1).2.2 hr)
    exact hdis.mono hs₀ hs₁
  have hsame (k : Fin 2) : T true k ∩ T false k = {γ k 0} := by
    have hz : (γ k ∘ σ true) 0 = (γ k ∘ σ false) 0 := by simp [σ]
    have hne : ∀ r ∈ Ioc (0 : ℝ) c, (γ k ∘ σ true) r ≠ (γ k ∘ σ false) r := by
      intro r hr heq
      have heq' := (hγ k).bijOn.injOn ((hhalf true k).2.2 ⟨hr.1.le, hr.2⟩)
        ((hhalf false k).2.2 ⟨hr.1.le, hr.2⟩) heq
      change -r / 2 = r / 2 at heq'
      linarith [hr.1]
    have h := square_shell_path_inter_of_pointwise_ne hc (hhalf true k).2.1
      (hhalf false k).2.1 hz hne
    simpa only [T, η, σ, Function.comp_apply, neg_zero, zero_div, ite_self] using h
  have hAP : A ⊆ P := hA.trans (isClosed_Icc.prod isClosed_Icc).frontier_subset
  have hBP : B ⊆ P := hB.trans (isClosed_Icc.prod isClosed_Icc).frontier_subset
  obtain ⟨α, hα, hαzero, hαone⟩ := exists_PL_arc_of_two_external_arcs hc hδ hAP
    (harc true 0).1 (harc true 1).1 ((hηzero true 0).trans hγzero)
    ((hηzero true 1).trans hγone)
    (hγzero ▸ hTP true 0) (hγone ▸ hTP true 1) (h01 true true)
  obtain ⟨β, hβ, hβzero, hβone⟩ := exists_PL_arc_of_two_external_arcs hc hε hBP
    (harc false 0).1 (harc false 1).1 ((hηzero false 0).trans (hγzero.trans hεzero.symm))
    ((hηzero false 1).trans (hγone.trans hεone.symm))
    ((hγzero.trans hεzero.symm) ▸ hTP false 0)
    ((hγone.trans hεone.symm) ▸ hTP false 1) (h01 false false)
  have hPQ : P ⊆ interior Q := by
    rw [interior_prod_eq, interior_Icc]
    rintro p hp
    exact ⟨by constructor <;> linarith [hp.1.1, hp.1.2],
      by constructor <;> linarith [hp.2.1, hp.2.2]⟩
  have hAfront : A ∩ frontier Q = ∅ := by
    apply disjoint_iff_inter_eq_empty.mp
    exact disjoint_sdiff_self_right.mono_left (hAP.trans hPQ)
  have hBfront : B ∩ frontier Q = ∅ := by
    apply disjoint_iff_inter_eq_empty.mp
    exact disjoint_sdiff_self_right.mono_left (hBP.trans hPQ)
  refine ⟨α, β, hα, hβ, hαzero, hαone, hβzero, hβone,
    union_subset (hAP.trans (hPQ.trans interior_subset)) (union_subset (hTQ true 0) (hTQ true 1)),
    union_subset (hBP.trans (hPQ.trans interior_subset)) (union_subset (hTQ false 0) (hTQ false 1)),
    ?_, ?_, ?_, ?_, ?_⟩
  · change (A ∪ (T true 0 ∪ T true 1)) ∩ P = A
    rw [union_inter_distrib_right, union_inter_distrib_right,
      inter_eq_self_of_subset_left hAP, hTP, hTP, hγzero, hγone]
    exact union_eq_self_of_subset_right (union_subset (singleton_subset_iff.mpr
      (hδ.bijOn.mapsTo (by norm_num))) (singleton_subset_iff.mpr (hδ.bijOn.mapsTo (by norm_num))))
  · change (B ∪ (T false 0 ∪ T false 1)) ∩ P = B
    rw [union_inter_distrib_right, union_inter_distrib_right,
      inter_eq_self_of_subset_left hBP, hTP, hTP, hγzero, hγone, ← hεzero, ← hεone]
    exact union_eq_self_of_subset_right (union_subset (singleton_subset_iff.mpr
      (hε.bijOn.mapsTo (by norm_num))) (singleton_subset_iff.mpr (hε.bijOn.mapsTo (by norm_num))))
  · change (A ∪ (T true 0 ∪ T true 1)) ∩ frontier Q = {α 0, α 1}
    rw [union_inter_distrib_right, union_inter_distrib_right, hAfront, empty_union,
      hTfront, hTfront, hαzero, hαone, singleton_union]
    rfl
  · change (B ∪ (T false 0 ∪ T false 1)) ∩ frontier Q = {β 0, β 1}
    rw [union_inter_distrib_right, union_inter_distrib_right, hBfront, empty_union,
      hTfront, hTfront, hβzero, hβone, singleton_union]
    rfl
  · exact inter_two_external_arc_unions hAP hBP hAB
      (hγzero ▸ hTP true 0) (hγone ▸ hTP true 1)
      (hγzero ▸ hTP false 0) (hγone ▸ hTP false 1)
      (hγzero ▸ hsame 0) (hγone ▸ hsame 1) (h01 true false) (h01 false true).symm

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ExpandedSquareCrosscuts.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamBaseArcs.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem IsPLHomeomorphOn.seam_base_arc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {θ : ℝ × ℝ → E}
    (hθ : IsPLHomeomorphOn θ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) K.space)
    {e : ℝ} (he1 : e ≤ 1) :
    let γ := fun t : ℝ => θ (t / 2 + 1 / 2, 0)
    IsPLHomeomorphOn γ (Icc (-e) e) (γ '' Icc (-e) e) ∧
      γ '' Icc (-e) e ⊆ (boundaryComplex 2 K).space := by
  let I := Icc (-e / 2 + 1 / 2) (e / 2 + 1 / 2)
  have hI : I ⊆ Icc (0 : ℝ) 1 := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hη : IsPLHomeomorphOn (fun t : ℝ => t / 2 + 1 / 2) (Icc (-e) e) I := by
    simpa only [I, div_eq_mul_inv, mul_comm, one_mul] using
      (isPLHomeomorphOn_mul_add_Icc (m := (1 / 2 : ℝ)) (c := 1 / 2)
        (a := -e) (b := e) (by norm_num) rfl rfl)
  have hθ' := hθ.restrict (isHPolytope_Icc.isPolyhedron.prod
    (isHPolytope_singleton (0 : ℝ)).isPolyhedron)
    (prod_mono hI (singleton_subset_iff.mpr (by norm_num)))
  have hγ := (hη.trans
    (isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_prod_const (0 : ℝ))).trans hθ'
  have hbd : θ '' frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) =
      (boundaryComplex 2 K).space := by
    obtain ⟨q, hq⟩ := isPLBall_unit_square
    rw [← hq.image_stdSimplexBoundary_eq_frontier_real_prod, ← image_comp]
    exact (hq.trans hθ).image_stdSimplexBoundary_eq_boundaryComplex K rfl
  refine ⟨hγ.image_eq.symm ▸ hγ, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  apply hbd.subset
  refine ⟨(t / 2 + 1 / 2, 0), ?_, rfl⟩
  rw [frontier_prod_eq, isClosed_Icc.closure_eq, frontier_Icc (zero_le_one' ℝ)]
  refine Or.inl ⟨?_, by simp⟩
  constructor <;> linarith [ht.1, ht.2]

theorem IsCylindricalDiagram.base_side_of_corrected_seam_matching
    {E F Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P A : Set E} {R : Set F} {C : Set Q} {T : Set ℝ}
    {g : E × ℝ → F} (hg : IsCylindricalDiagram g P R)
    (hends : ∀ p ∈ P, g (p, 0) = g (p, 1)) (hAP : A ⊆ P)
    {H : F → F} (hH : InjOn H R) (hHA : H '' (g '' (A ×ˢ Icc (0 : ℝ) 1)) =
      g '' (A ×ˢ Icc (0 : ℝ) 1))
    {κ : Q × E → F} {ν : Q → Q} {ρ : Q × ℝ → F} {γ : ℝ → E} {z : Q}
    (hνz : ν z ∈ C) (hγ : MapsTo γ T P)
    (hκ : ∀ p ∈ P, κ (z, p) = g (p, 0))
    (hmatch : ∀ t ∈ T, H (κ (z, γ t)) = ρ (ν z, t))
    (hside : ρ '' (C ×ˢ T) ⊆ g '' (A ×ˢ Icc (0 : ℝ) 1)) : MapsTo γ T A := by
  intro t ht
  have hx : (γ t, (0 : ℝ)) ∈ P ×ˢ Icc (0 : ℝ) 1 := ⟨hγ ht, by norm_num⟩
  have hmem : H (g (γ t, 0)) ∈ g '' (A ×ˢ Icc (0 : ℝ) 1) := by
    rw [← hκ (γ t) (hγ ht), hmatch t ht]
    exact hside ⟨(ν z, t), ⟨hνz, ht⟩, rfl⟩
  obtain ⟨y, hy, heq⟩ := hHA.symm.subset hmem
  have hyR : y ∈ R := hg.image_eq.subset (image_mono (prod_mono_left hAP) hy)
  have heq' := hH hyR (hg.image_eq.subset (mem_image_of_mem g hx)) heq
  exact (hg.mem_image_base_iff_of_equal_ends hends hx hAP).mp (heq' ▸ hy)

theorem ContinuousWithinAt.exists_common_disjoint_symmetric_arcs
    {E : Type*} [TopologicalSpace E] [T2Space E] {γ₀ γ₁ : ℝ → E} {e₀ e₁ : ℝ}
    (he₀ : 0 < e₀) (he₁ : 0 < e₁)
    (hγ₀ : ContinuousWithinAt γ₀ (Icc (-e₀) e₀) 0)
    (hγ₁ : ContinuousWithinAt γ₁ (Icc (-e₁) e₁) 0) (hne : γ₀ 0 ≠ γ₁ 0) :
    ∃ d : ℝ, 0 < d ∧ d ≤ e₀ ∧ d ≤ e₁ ∧
      Disjoint (γ₀ '' Icc (-d) d) (γ₁ '' Icc (-d) d) := by
  obtain ⟨U, V, hU, hV, hxU, hxV, hUV⟩ := t2_separation hne
  obtain ⟨d₀, hd₀, hd₀e, hγ₀U⟩ := ContinuousWithinAt.exists_symmetric_interval_mapsTo he₀ hγ₀
    (mapsTo_univ _ _) (by simpa only [nhdsWithin_univ] using hU.mem_nhds hxU)
  obtain ⟨d₁, hd₁, hd₁e, hγ₁V⟩ := ContinuousWithinAt.exists_symmetric_interval_mapsTo he₁ hγ₁
    (mapsTo_univ _ _) (by simpa only [nhdsWithin_univ] using hV.mem_nhds hxV)
  refine ⟨min d₀ d₁, lt_min hd₀ hd₁, (min_le_left _ _).trans hd₀e,
    (min_le_right _ _).trans hd₁e, hUV.mono ?_ ?_⟩
  · exact (image_mono (Icc_subset_Icc (neg_le_neg (min_le_left _ _))
      (min_le_left _ _))).trans hγ₀U.image_subset
  · exact (image_mono (Icc_subset_Icc (neg_le_neg (min_le_right _ _))
      (min_le_right _ _))).trans hγ₁V.image_subset

open Classical in
theorem IsCylindricalDiagram.signed_sides_of_seam_matching
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P A B : Set E} {R : Set F} {g : E × ℝ → F}
    (hg : IsCylindricalDiagram g P R) (hends : ∀ p ∈ P, g (p, 0) = g (p, 1))
    (hAP : A ⊆ P) (hBP : B ⊆ P)
    {H : F → F} (hH : InjOn H R)
    (hHA : H '' (g '' (A ×ˢ Icc (0 : ℝ) 1)) = g '' (A ×ˢ Icc (0 : ℝ) 1))
    (hHB : H '' (g '' (B ×ˢ Icc (0 : ℝ) 1)) = g '' (B ×ˢ Icc (0 : ℝ) 1))
    {θ : ℝ × ℝ → E}
    (hθ : IsPLHomeomorphOn θ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) P)
    {κ : (Fin 3 → ℝ) × E → F} {ν : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {ρ : (Fin 3 → ℝ) × ℝ → F} {d e s : ℝ}
    (hde : d ≤ e) (hes : e ≤ s) (he1 : e ≤ 1)
    (hκ : ∀ p ∈ P, ∀ t ∈ Icc (0 : ℝ) 1, κ (stdTriangleLoop t, p) = g (p, t))
    (hν : MapsTo ν (stdSimplexBoundary 2) (stdSimplexBoundary 2))
    (hmatch : ∀ z ∈ stdSimplexBoundary 2, ∀ t ∈ Icc (-e) e,
      H (κ (z, θ (t / 2 + 1 / 2, 0))) = ρ (ν z, t))
    (hpos : ρ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) s) ⊆
      g '' (A ×ˢ Icc (0 : ℝ) 1))
    (hneg : ρ '' (stdSimplexBoundary 2 ×ˢ Icc (-s) 0) ⊆
      g '' (B ×ˢ Icc (0 : ℝ) 1)) :
    (fun t : ℝ => θ (t / 2 + 1 / 2, 0)) '' Icc 0 d ⊆ A ∧
      (fun t : ℝ => θ (t / 2 + 1 / 2, 0)) '' Icc (-d) 0 ⊆ B := by
  have hz : stdTriangleLoop 0 ∈ stdSimplexBoundary 2 :=
    stdTriangleLoop_image.subset (mem_image_of_mem _ (by norm_num))
  have hpath {t : ℝ} (ht : t ∈ Icc (-e) e) : θ (t / 2 + 1 / 2, 0) ∈ P := by
    apply hθ.bijOn.mapsTo
    refine ⟨?_, by norm_num⟩
    constructor <;> linarith [ht.1, ht.2]
  have hκzero (p) (hp : p ∈ P) : κ (stdTriangleLoop 0, p) = g (p, 0) :=
    hκ p hp 0 (by norm_num)
  constructor
  · have hsub : Icc (0 : ℝ) d ⊆ Icc (-e) e := by
      intro t ht
      constructor <;> linarith [ht.1, ht.2]
    exact (hg.base_side_of_corrected_seam_matching hends hAP hH hHA
      (hν hz) (fun _ ht => hpath (hsub ht)) hκzero
      (fun t ht => hmatch _ hz t (hsub ht))
      ((image_mono (prod_mono_right (Icc_subset_Icc le_rfl (hde.trans hes)))).trans
        hpos)).image_subset
  · have hsub : Icc (-d) (0 : ℝ) ⊆ Icc (-e) e := by
      intro t ht
      constructor <;> linarith [ht.1, ht.2]
    exact (hg.base_side_of_corrected_seam_matching hends hBP hH hHB
      (hν hz) (fun _ ht => hpath (hsub ht)) hκzero
      (fun t ht => hmatch _ hz t (hsub ht))
      ((image_mono (prod_mono_right (Icc_subset_Icc (neg_le_neg (hde.trans hes)) le_rfl))).trans
        hneg)).image_subset

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamBaseArcs.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SynchronizedBaseArcs.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphOn.square_seam_base_arc {θ : ℝ × ℝ → ℝ × ℝ}
    (hθ : IsPLHomeomorphOn θ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) {e : ℝ} (he1 : e ≤ 1) :
    let γ := fun t : ℝ => θ (t / 2 + 1 / 2, 0)
    IsPLHomeomorphOn γ (Icc (-e) e) (γ '' Icc (-e) e) ∧
      γ '' Icc (-e) e ⊆ frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  let I := Icc (-e / 2 + 1 / 2) (e / 2 + 1 / 2)
  have hI : I ⊆ Icc (0 : ℝ) 1 := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hη : IsPLHomeomorphOn (fun t : ℝ => t / 2 + 1 / 2) (Icc (-e) e) I := by
    simpa only [I, div_eq_mul_inv, mul_comm, one_mul] using
      (isPLHomeomorphOn_mul_add_Icc (m := (1 / 2 : ℝ)) (c := 1 / 2)
        (a := -e) (b := e) (by norm_num) rfl rfl)
  have hθ' := hθ.restrict (isHPolytope_Icc.isPolyhedron.prod
    (isHPolytope_singleton (0 : ℝ)).isPolyhedron)
    (prod_mono hI (singleton_subset_iff.mpr (by norm_num)))
  have hγ := (hη.trans
    (isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_prod_const (0 : ℝ))).trans hθ'
  have hbd := hθ.image_frontier rfl (isClosed_Icc.prod isClosed_Icc)
    (isClosed_Icc.prod isClosed_Icc)
  refine ⟨hγ.image_eq.symm ▸ hγ, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  apply hbd.subset
  refine ⟨(t / 2 + 1 / 2, 0), ?_, rfl⟩
  rw [frontier_prod_eq, isClosed_Icc.closure_eq, frontier_Icc (zero_le_one' ℝ)]
  refine Or.inl ⟨?_, by simp⟩
  constructor <;> linarith [ht.1, ht.2]

theorem IsCylindricalDiagram.mapsTo_carrier_of_signed_seam_formula
    {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (ℝ × ℝ) × ℝ → E} {C : Set E} (hf : IsCylindricalDiagram f spliceSquare C)
    {g : B × ℝ → E} {γ : ℝ → B} {ν : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hν : MapsTo ν (stdSimplexBoundary 2) (stdSimplexBoundary 2)) {a b : Bool} {e : ℝ}
    (he : e ≤ 1)
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1,
      ν (stdTriangleLoop s) = stdTriangleLoop q →
      ∀ t ∈ Icc (0 : ℝ) e, g (γ t, s) = f (t • fourSpokeModelLeaf (if a then 0 else 2), q))
    (hneg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1,
      ν (stdTriangleLoop s) = stdTriangleLoop q → ∀ t ∈ Icc (-e) 0,
        g (γ t, s) = f ((-t) • fourSpokeModelLeaf (if b then 1 else 3), q)) :
    ∀ s ∈ Icc (0 : ℝ) 1, MapsTo (fun t => g (γ t, s)) (Icc (-e) e) C := by
  intro s hs t ht
  change g (γ t, s) ∈ C
  obtain ⟨q, hq, heq⟩ := stdTriangleLoop_image.symm.subset
    (hν (stdTriangleLoop_image.subset (mem_image_of_mem _ hs)))
  have hspoke (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (k : Fin 4) :
      r • fourSpokeModelLeaf k ∈ spliceSquare := by
    apply segment_zero_fourSpokeModelLeaf_subset k
    rw [segment_eq_image]
    exact ⟨r, hr, by simp⟩
  by_cases ht0 : 0 ≤ t
  · rw [hpos s hs q hq heq.symm t ⟨ht0, ht.2⟩]
    exact hf.image_eq.subset (mem_image_of_mem f ⟨hspoke t ⟨ht0, ht.2.trans he⟩ _, hq⟩)
  · rw [hneg s hs q hq heq.symm t ⟨ht.1, (not_le.mp ht0).le⟩]
    exact hf.image_eq.subset (mem_image_of_mem f
      ⟨hspoke (-t) ⟨by linarith, by linarith [ht.1]⟩ _, hq⟩)

theorem synchronized_base_arcs
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : (ℝ × ℝ) × ℝ → E} {f : Fin 2 → (ℝ × ℝ) × ℝ → E}
    {C : Fin 2 → Set E} {θ : Fin 2 → ℝ × ℝ → ℝ × ℝ} {a : Fin 2 → ℝ × ℝ}
    {e : Fin 2 → ℝ} {ν : Fin 2 → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {α β : Fin 2 → Bool}
    (hθ : ∀ k, IsPLHomeomorphOn (θ k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) (hcore : ∀ k, θ k (1 / 2, 0) = a k)
    (he : ∀ k, 0 < e k) (he1 : ∀ k, e k ≤ 1 / 2)
    (hν : ∀ k, MapsTo (ν k) (stdSimplexBoundary 2) (stdSimplexBoundary 2))
    (hf : ∀ k, IsCylindricalDiagram (f k) spliceSquare (C k)) (hdis : Disjoint (C 0) (C 1))
    (hpos : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1,
      ν k (stdTriangleLoop s) = stdTriangleLoop q → ∀ t ∈ Icc (0 : ℝ) (e k),
        g (θ k (t / 2 + 1 / 2, 0), s) =
          f k (t • fourSpokeModelLeaf (if α k then 0 else 2), q))
    (hneg : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1,
      ν k (stdTriangleLoop s) = stdTriangleLoop q → ∀ t ∈ Icc (-e k) 0,
        g (θ k (t / 2 + 1 / 2, 0), s) =
          f k ((-t) • fourSpokeModelLeaf (if β k then 1 else 3), q)) :
    let d := min (e 0) (e 1)
    let γ := fun (k : Fin 2) (t : ℝ) => θ k (t / 2 + 1 / 2, 0)
    0 < d ∧ (∀ k, d ≤ e k) ∧
      (∀ k, IsPLHomeomorphOn (γ k) (Icc (-d) d) (γ k '' Icc (-d) d)) ∧
      (∀ k, γ k '' Icc (-d) d ⊆ frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) ∧
      (∀ k, γ k 0 = a k) ∧ Disjoint (γ 0 '' Icc (-d) d) (γ 1 '' Icc (-d) d) := by
  let d := min (e 0) (e 1)
  let γ := fun (k : Fin 2) (t : ℝ) => θ k (t / 2 + 1 / 2, 0)
  have hde (k : Fin 2) : d ≤ e k := by
    fin_cases k
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hd1 : d ≤ 1 := (hde 0).trans ((he1 0).trans (by norm_num))
  have hγ (k : Fin 2) := (hθ k).square_seam_base_arc hd1
  have hcarrier (k : Fin 2) : MapsTo (fun t => g (γ k t, 0)) (Icc (-d) d) (C k) :=
    ((hf k).mapsTo_carrier_of_signed_seam_formula (hν k)
      ((he1 k).trans (by norm_num)) (hpos k) (hneg k) 0 (by norm_num)).mono_left
        (Icc_subset_Icc (neg_le_neg (hde k)) (hde k))
  refine ⟨lt_min (he 0) (he 1), hde, fun k => (hγ k).1, fun k => (hγ k).2, ?_, ?_⟩
  · intro k
    simpa only [γ, zero_div, zero_add] using hcore k
  · apply disjoint_left.mpr
    rintro p ⟨s, hs, hsp⟩ ⟨t, ht, htp⟩
    have hleft := hcarrier 0 hs
    have hright := hcarrier 1 ht
    change γ 0 s = p at hsp
    change γ 1 t = p at htp
    change g (γ 0 s, 0) ∈ C 0 at hleft
    change g (γ 1 t, 0) ∈ C 1 at hright
    rw [hsp] at hleft
    rw [htp] at hright
    exact disjoint_left.mp hdis hleft hright

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SynchronizedBaseArcs.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SynchronizedCrosscutNeighborhood.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem Section34SeamMarkedBandFilling.exists_crosscut_neighborhood_avoiding
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {Cc Cp Cq As Bs S T D F J₀ J₁ : Set M}
    (h : Section34SeamMarkedBandFilling Cc Cp Cq As Bs S T D F J₀ J₁)
    {Z : Set M} (hZ : IsClosed Z) (hZsheet : Z ⊆ As ∪ Bs)
    (hZfaces : Disjoint Z (D ∪ F)) :
    ∃ (P V : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → M)
      (N X Y : Set (ℝ × ℝ)) (H : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3))
      (δ ε : ℝ → ℝ × ℝ) (p : Fin 2 → ℝ × ℝ)
      (e : Fin 2 → OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (r : Fin 2 → ℝ),
      (IsPLBall 3 P ∧ IsPLHomeomorphInto 3 u P ∧ u '' P = Cc ∧
      V ⊆ interior P ∧ u '' V ⊆ interior S ∧ IsPLBall 2 N ∧ IsCombinatorialSolidTorus V ∧
      IsCylindricalDiagram H N V ∧ (∀ z ∈ N, H (z, 0) = H (z, 1)) ∧
      frontier V = H '' (frontier N ×ˢ Icc (0 : ℝ) 1) ∧
      IsPLHomeomorphOn δ (Icc 0 1) X ∧ IsPLHomeomorphOn ε (Icc 0 1) Y ∧
      X ⊆ N ∧ Y ⊆ N ∧ X ∩ frontier N = {δ 0, δ 1} ∧
      Y ∩ frontier N = {ε 0, ε 1} ∧ X ∩ Y = {p 0, p 1} ∧
      p 0 ≠ p 1 ∧ (∀ k, p k ∈ interior N) ∧
      (∀ k, (u ∘ H) '' ({p k} ×ˢ Icc (0 : ℝ) 1) = ![J₀, J₁] k) ∧
      u '' V ∩ As = (u ∘ H) '' (X ×ˢ Icc (0 : ℝ) 1) ∧
      u '' V ∩ Bs = (u ∘ H) '' (Y ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ k, 0 < r k ∧ IsPLHomeomorphOn (e k) (e k).source (e k).target ∧
        e k (0, 0) = p k ∧ Ioo (-r k) (r k) ×ˢ Ioo (-r k) (r k) ⊆ (e k).source ∧
        (∀ z ∈ Ioo (-r k) (r k) ×ˢ Ioo (-r k) (r k), e k z ∈ X ↔ z.2 = 0) ∧
        ∀ s ∈ Ioo (-r k) (r k), e k (0, s) ∈ Y)) ∧
      Disjoint (u '' V) Z := by
  obtain ⟨P, u, R, g, H, a, A₀, A₁, δ₀, δ₁, C, f, α, β, ρ, L, W, c, θ, b, ν,
    ⟨hP, hu, hcell, -, -, -, _, _, _, hδ₀, hδ₁, hδ₀₀, hδ₀₁, hδ₁₀, hδ₁₁,
    hcover, hinter, _, _, hCdis, hfamily, hc, _, hVP, hsupport, _, _, _,
    hH, hHends, hHeq, _, hframe, _, _, htraceA, htraceB⟩, havoid⟩ :=
      h.exists_synchronized_enlargement_avoiding hZ hZsheet hZfaces
  let Q := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let N := Icc (-c) (1 + c) ×ˢ Icc (-c) (1 + c)
  let d := min (b 0) (b 1)
  let γ := fun (k : Fin 2) (t : ℝ) => θ k (t / 2 + 1 / 2, 0)
  let η₀ := fun (k : Fin 2) (t : ℝ) => section34SquareShellFlatten c (γ k (-t / 2), t)
  let η₁ := fun (k : Fin 2) (t : ℝ) => section34SquareShellFlatten c (γ k (t / 2), t)
  let X := A₀ ∪ (η₀ 0 '' Icc 0 c ∪ η₀ 1 '' Icc 0 c)
  let Y := A₁ ∪ (η₁ 0 '' Icc 0 c ∪ η₁ 1 '' Icc 0 c)
  obtain ⟨_, hdb, hγ, hγbd, hγzero, hdis⟩ := synchronized_base_arcs
    (fun k => (hframe k).1) (fun k => (hframe k).2.1)
    (fun k => (hframe k).2.2.1) (fun k => (hframe k).2.2.2.1)
    (fun k => (hframe k).2.2.2.2.2.1.bijOn.mapsTo)
    (fun k => (hfamily k).1) hCdis
    (fun k => (hframe k).2.2.2.2.2.2.2.2.2.2.1)
    (fun k => (hframe k).2.2.2.2.2.2.2.2.2.2.2)
  change ∀ k, γ k 0 = a k at hγzero
  have hcd : c ≤ 2 * d := by
    have h : c / 2 ≤ d := le_min (hframe 0).2.2.2.2.1 (hframe 1).2.2.2.2.1
    linarith
  have hAbd : A₀ ⊆ frontier Q := subset_union_left.trans hcover.subset
  have hBbd : A₁ ⊆ frontier Q := subset_union_right.trans hcover.subset
  obtain ⟨δ, ε, hδ, hε, -, -, -, -, hXN, hYN, -, -, hXends, hYends, hXY⟩ :=
    exists_expanded_square_crosscuts hδ₀ hδ₁ (hδ₁₀.trans hδ₀₀.symm)
      (hδ₁₁.trans hδ₀₁.symm) hAbd hBbd (hinter.trans (by rw [hδ₀₀, hδ₀₁]))
      hc hcd hγ hγbd ((hγzero 0).trans hδ₀₀.symm)
      ((hγzero 1).trans hδ₀₁.symm) hdis
  have hpos (k : Fin 2) : γ k '' Icc (0 : ℝ) d ⊆ A₀ :=
    (image_mono (Icc_subset_Icc le_rfl (hdb k))).trans (hframe k).2.2.2.2.2.2.2.1
  have hneg (k : Fin 2) : γ k '' Icc (-d) 0 ⊆ A₁ :=
    (image_mono (Icc_subset_Icc (neg_le_neg (hdb k)) le_rfl)).trans
      (hframe k).2.2.2.2.2.2.2.2.1
  have hpair : A₀ ∩ A₁ = {γ 0 0, γ 1 0} := by rw [hγzero, hγzero]; exact hinter
  have hex := exists_swapped_axis_charts_of_expanded_square_paths hc hcd hγ hγbd hdis
    hAbd hpair hpos hneg
  choose e r hr he hcenter hsource hcurve haxis using hex
  have hN : IsPLBall 2 N :=
    isPLBall_two_prod (isPLBall_Icc (by linarith)) (isPLBall_Icc (by linarith))
  have hQint : Q ⊆ interior N := by
    rw [interior_prod_eq, interior_Icc]
    rintro p hp
    exact ⟨by constructor <;> linarith [hp.1.1, hp.1.2],
      by constructor <;> linarith [hp.2.1, hp.2.2]⟩
  have haQ (k : Fin 2) : a k ∈ Q := by
    rw [← hγzero k]
    exact (isClosed_Icc.prod isClosed_Icc).frontier_subset
      (hγbd k (mem_image_of_mem _ (by constructor <;> linarith [hc, hcd])))
  have hane : a 0 ≠ a 1 := by
    intro heq
    have hh := hδ₀.bijOn.injOn (by norm_num : (0 : ℝ) ∈ Icc 0 1)
      (by norm_num : (1 : ℝ) ∈ Icc 0 1) (hδ₀₀.trans (heq.trans hδ₀₁.symm))
    norm_num at hh
  have hunion (T : Fin 2 → Set (ℝ × ℝ)) : (⋃ k, T k) = T 0 ∪ T 1 := by
    ext x
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨k, hk⟩
      fin_cases k
      · exact Or.inl hk
      · exact Or.inr hk
    · rintro (hx | hx)
      · exact ⟨0, hx⟩
      · exact ⟨1, hx⟩
  refine ⟨P, R.space ∪ W, u, N, X, Y, H, δ, ε, a, e, r, ?_, havoid⟩
  refine ⟨hP, hu, hcell, hVP, hsupport, hN, hH.isCombinatorialSolidTorus hN (by simp),
    hH, hHends, hH.frontier_eq_image_base_frontier hN (by simp) (by simp),
    hδ, hε, hXN, hYN, hXends, hYends, ?_, hane, fun k => hQint (haQ k), ?_, ?_, ?_, ?_⟩
  · simpa only [hδ₀₀, hδ₀₁] using hXY
  · intro k
    rw [image_comp, (hHeq.mono (prod_mono_left (singleton_subset_iff.mpr (haQ k)))).image_eq,
      ← image_comp]
    exact (hframe k).2.2.2.2.2.2.2.2.2.1
  · simpa only [hunion] using htraceA
  · simpa only [hunion] using htraceB
  · intro k
    exact ⟨hr k, he k, (hcenter k).trans (hγzero k), hsource k, hcurve k, haxis k⟩

open Classical in
theorem Section34SeamMarkedBandFilling.exists_crosscut_neighborhood
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {Cc Cp Cq As Bs S T D F J₀ J₁ : Set M}
    (h : Section34SeamMarkedBandFilling Cc Cp Cq As Bs S T D F J₀ J₁) :
    ∃ (P V : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → M)
      (N X Y : Set (ℝ × ℝ)) (H : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3))
      (δ ε : ℝ → ℝ × ℝ) (p : Fin 2 → ℝ × ℝ)
      (e : Fin 2 → OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (r : Fin 2 → ℝ),
      IsPLBall 3 P ∧ IsPLHomeomorphInto 3 u P ∧ u '' P = Cc ∧
      V ⊆ interior P ∧ u '' V ⊆ interior S ∧ IsPLBall 2 N ∧ IsCombinatorialSolidTorus V ∧
      IsCylindricalDiagram H N V ∧ (∀ z ∈ N, H (z, 0) = H (z, 1)) ∧
      frontier V = H '' (frontier N ×ˢ Icc (0 : ℝ) 1) ∧
      IsPLHomeomorphOn δ (Icc 0 1) X ∧ IsPLHomeomorphOn ε (Icc 0 1) Y ∧
      X ⊆ N ∧ Y ⊆ N ∧ X ∩ frontier N = {δ 0, δ 1} ∧
      Y ∩ frontier N = {ε 0, ε 1} ∧ X ∩ Y = {p 0, p 1} ∧
      p 0 ≠ p 1 ∧ (∀ k, p k ∈ interior N) ∧
      (∀ k, (u ∘ H) '' ({p k} ×ˢ Icc (0 : ℝ) 1) = ![J₀, J₁] k) ∧
      u '' V ∩ As = (u ∘ H) '' (X ×ˢ Icc (0 : ℝ) 1) ∧
      u '' V ∩ Bs = (u ∘ H) '' (Y ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ k, 0 < r k ∧ IsPLHomeomorphOn (e k) (e k).source (e k).target ∧
        e k (0, 0) = p k ∧ Ioo (-r k) (r k) ×ˢ Ioo (-r k) (r k) ⊆ (e k).source ∧
        (∀ z ∈ Ioo (-r k) (r k) ×ˢ Ioo (-r k) (r k), e k z ∈ X ↔ z.2 = 0) ∧
        ∀ s ∈ Ioo (-r k) (r k), e k (0, s) ∈ Y) := by
  obtain ⟨P, V, u, N, X, Y, H, δ, ε, p, e, r, hdata, -⟩ :=
    h.exists_crosscut_neighborhood_avoiding isClosed_empty (empty_subset _) (empty_disjoint _)
  exact ⟨P, V, u, N, X, Y, H, δ, ε, p, e, r, hdata⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SynchronizedCrosscutNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamFillingTraceMotion.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem Section34SeamMarkedBandFilling.exists_second_trace_motion_avoiding
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {Cc Cp Cq As Bs S T D F J₀ J₁ : Set M}
    (h : Section34SeamMarkedBandFilling Cc Cp Cq As Bs S T D F J₀ J₁)
    (hAs : As ⊆ Cc) {ι : Type*} [Finite ι] {Γ : ι → Set M}
    (hΓ : ∀ i, IsPolyhedralSphere (n := 3) 1 (Γ i))
    (hΓdis : Pairwise fun i j => Disjoint (Γ i) (Γ j)) (hfull : As ∩ Bs = ⋃ i, Γ i)
    {Z : Set M} (hZ : IsClosed Z) (hZsheet : Z ⊆ As ∪ Bs)
    (hZfaces : Disjoint Z (D ∪ F)) :
    ∃ (I : Set ι) (ψ : M ≃ₜ M) (K : Set M), Nat.card I < Nat.card ι ∧
      IsCompact K ∧ K ⊆ interior S ∧ EqOn ψ id Kᶜ ∧ IsPLOn 3 3 ψ (interior Cc) ∧
      J₀ ∪ J₁ ⊆ K ∧ (∀ i : I, Disjoint K (Γ i.1)) ∧
      (∀ i : I, ∀ x ∈ Γ i.1, ψ =ᶠ[𝓝 x] id) ∧ As ∩ ψ '' Bs = ⋃ i : I, Γ i.1 ∧
      Disjoint K Z ∧ K ∩ (As ∩ Bs) = J₀ ∪ J₁ := by
  obtain ⟨P, V, u, N, X, Y, H, δ, ε, p, e, r,
    ⟨hP, hu, hcell, hVP, hVS, hN, -, hH, hends, hfront,
    hδ, hε, hXN, hYN, hXends, hYends, hXY, hpne, hpN, hPg, hfirst, hsecond,
    hcharts⟩, havoid⟩ := h.exists_crosscut_neighborhood_avoiding hZ hZsheet hZfaces
  have hV : IsCompact V := by
    rw [← hH.image_eq]
    exact (hN.isPolyhedron.isCompact.prod isCompact_Icc).image_of_continuousOn
      hH.isPiecewiseAffineOn.continuousOn
  obtain ⟨I, ψ, hlt, hcompact, hfix, hPL, hkeep, hgerms, hfinal⟩ :=
    hu.exists_second_trace_motion_of_two_interior_crossings hP.isPolyhedron hV hVP
      (hAs.trans hcell.symm.subset) hN hε hYN hYends hδ hXN hXends p hpN hpne
      ((inter_comm Y X).trans hXY) e r (fun k => (hcharts k).1)
      (fun k => (hcharts k).2.2.2.1) (fun k => (hcharts k).2.2.1)
      (fun k => (hcharts k).2.2.2.2.1) (fun k => (hcharts k).2.2.2.2.2)
      hH hends hfront.subset hsecond hfirst hΓ hΓdis hfull
  have hXP : H '' (X ×ˢ Icc (0 : ℝ) 1) ⊆ P :=
    ((image_mono (prod_mono_left hXN)).trans hH.image_eq.subset).trans
      (hVP.trans interior_subset)
  have hYP : H '' (Y ×ˢ Icc (0 : ℝ) 1) ⊆ P :=
    ((image_mono (prod_mono_left hYN)).trans hH.image_eq.subset).trans
      (hVP.trans interior_subset)
  have hsupportTrace : u '' V ∩ (As ∩ Bs) = J₀ ∪ J₁ := by
    calc
      u '' V ∩ (As ∩ Bs) = (u '' V ∩ As) ∩ (u '' V ∩ Bs) := by
        ext x
        simp only [mem_inter_iff]
        tauto
      _ = u '' (H '' (X ×ˢ Icc (0 : ℝ) 1) ∩ H '' (Y ×ˢ Icc (0 : ℝ) 1)) := by
        rw [hfirst, hsecond, image_comp, image_comp, hu.injOn.image_inter hXP hYP]
      _ = (u ∘ H) '' ((X ∩ Y) ×ˢ Icc (0 : ℝ) 1) := by
        rw [hH.inter_images_base_regions hends hXN hYN, image_comp]
      _ = J₀ ∪ J₁ := by
        rw [hXY, ← singleton_union, union_prod, image_union, hPg 0, hPg 1]
        rfl
  refine ⟨I, ψ, u '' V, hlt, hcompact, hVS, hfix, hcell ▸ hPL, ?_, hkeep, hgerms,
    hfinal, havoid, hsupportTrace⟩
  have hsub (k : Fin 2) : ![J₀, J₁] k ⊆ u '' V := by
    rw [← hPg k, image_comp, ← hH.image_eq]
    exact image_mono (image_mono (prod_mono_left
      (singleton_subset_iff.mpr (interior_subset (hpN k)))))
  exact union_subset (hsub 0) (hsub 1)

theorem Section34SeamMarkedBandFilling.exists_second_trace_motion
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {Cc Cp Cq As Bs S T D F J₀ J₁ : Set M}
    (h : Section34SeamMarkedBandFilling Cc Cp Cq As Bs S T D F J₀ J₁)
    (hAs : As ⊆ Cc) {ι : Type*} [Finite ι] {Γ : ι → Set M}
    (hΓ : ∀ i, IsPolyhedralSphere (n := 3) 1 (Γ i))
    (hΓdis : Pairwise fun i j => Disjoint (Γ i) (Γ j)) (hfull : As ∩ Bs = ⋃ i, Γ i) :
    ∃ (I : Set ι) (ψ : M ≃ₜ M) (K : Set M), Nat.card I < Nat.card ι ∧
      IsCompact K ∧ K ⊆ interior S ∧ EqOn ψ id Kᶜ ∧ IsPLOn 3 3 ψ (interior Cc) ∧
      J₀ ∪ J₁ ⊆ K ∧ (∀ i : I, Disjoint K (Γ i.1)) ∧
      (∀ i : I, ∀ x ∈ Γ i.1, ψ =ᶠ[𝓝 x] id) ∧ As ∩ ψ '' Bs = ⋃ i : I, Γ i.1 := by
  obtain ⟨I, ψ, K, hlt, hK, hKS, hfix, hPL, hJ, hkeep, hgerms, htrace, -⟩ :=
    h.exists_second_trace_motion_avoiding hAs hΓ hΓdis hfull isClosed_empty
      (empty_subset _) (empty_disjoint _)
  exact ⟨I, ψ, K, hlt, hK, hKS, hfix, hPL, hJ, hkeep, hgerms, htrace⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamFillingTraceMotion.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34BandForbiddenBoundary.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem section34_band_forbidden_boundary
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') {i j : ℕ} {D F : Set M₂}
    (hfill : Section34FaceAlignedBandFilling
      (G (ends e).1 '' Cc (ends e).1) (G (ends e).1 '' Cp (ends e).1)
      (G (ends e).1 '' CpBd (ends e).1) (G (ends e).2 '' CpBd (ends e).2) (Tp e) D F
      (Pg e i) (Pg e j))
    (hFA : F ⊆ G (ends e).1 '' Aa e)
    (hDT : D ⊆ G (ends e).2 '' Bb e ∩ interior (Tp e)) :
    let Z := (G (ends e).1 '' (Ab₀ e ∪ Ab₁ e) ∪ G (ends e).2 '' (Bb₀ e ∪ Bb₁ e)) ∪
      closure (G (ends e).2 '' CpBd (ends e).2 \ G (ends e).2 '' Bb e)
    IsClosed Z ∧ Z ⊆ G (ends e).1 '' CpBd (ends e).1 ∪ G (ends e).2 '' CpBd (ends e).2 ∧
      Disjoint Z (D ∪ F) := by
  obtain ⟨hF, hD, -⟩ := hfill.face_annuli_and_intersection
  obtain ⟨P, u, R, g, a, A₀, A₁, δ₀, δ₁, -, -, -, -, -, -, -, -, -, -, -, hRT,
    hfirst, hsecond, -⟩ := hfill
  obtain ⟨-, -, -, -, hCp, -, -, -, -, -, -, -, -, -, hAa, hBb, -⟩ := id hprep
  obtain ⟨-, -, -, -, -, -, -, -, hBrim, -, hGp, -⟩ := id hpack
  have hcellA := (hCp (ends e).1).image (hGp (ends e).1)
  have hcellB := (hCp (ends e).2).image (hGp (ends e).2)
  have hAB : G (ends e).1 '' Aa e ⊆ G (ends e).1 '' CpBd (ends e).1 :=
    image_mono ((hAa e).1 ▸ inter_subset_left)
  have hBB : G (ends e).2 '' Bb e ⊆ G (ends e).2 '' CpBd (ends e).2 :=
    image_mono (hBb e).1
  obtain ⟨hannA, hannB⟩ := section34_piercing_annuli hprep hpack e
  have hrims := section34_first_rims_subset_inner_frontier hprep hpack e
  have hendsD : Pg e i ∪ Pg e j ⊆ D := union_subset hD.first_subset hD.second_subset
  have hJdis : Disjoint (Pg e i ∪ Pg e j) (G (ends e).1 '' (Ab₀ e ∪ Ab₁ e)) :=
    disjoint_interior_frontier.mono (hendsD.trans (hDT.trans inter_subset_right)) hrims
  obtain ⟨hc⟩ := hcellA.nonempty_chartedSpace_boundary
  let _ := hc
  have hFrim : Disjoint F (G (ends e).1 '' (Ab₀ e ∪ Ab₁ e)) := by
    rw [image_union] at hJdis ⊢
    exact hF.disjoint_ends_of_subset_within hannA hAB hFA hJdis
  have hDrim : Disjoint D (G (ends e).1 '' (Ab₀ e ∪ Ab₁ e)) :=
    disjoint_interior_frontier.mono (hDT.trans inter_subset_right) hrims
  have hT : D ∪ F ⊆ Tp e := by
    rintro x (hxD | hxF)
    · exact interior_subset (hDT hxD).2
    · exact hRT (hfirst.symm.subset hxF).2
  have hBrim' : Disjoint (D ∪ F) (G (ends e).2 '' (Bb₀ e ∪ Bb₁ e)) :=
    (hBrim e).2.symm.mono_left hT
  have hcontact : (D ∪ F) ∩ G (ends e).2 '' CpBd (ends e).2 ⊆
      G (ends e).2 '' Bb e := by
    rintro x ⟨hxD | hxF, hxB⟩
    · exact (hDT hxD).1
    · exact (hDT (hsecond.subset ⟨hxB, (hfirst.symm.subset hxF).2⟩)).1
  have houtside := hcellB.disjoint_closure_sdiff_of_annular_contact
    hannB hBB hcontact (by rwa [← image_union])
  have hBs : IsClosed (G (ends e).2 '' CpBd (ends e).2) :=
    hcellB.boundary_eq_frontier ▸ isClosed_frontier
  have hArimB : G (ends e).1 '' (Ab₀ e ∪ Ab₁ e) ⊆ G (ends e).1 '' CpBd (ends e).1 := by
    rw [image_union]
    exact (union_subset hannA.first_subset hannA.second_subset).trans hAB
  have hBrimB : G (ends e).2 '' (Bb₀ e ∪ Bb₁ e) ⊆ G (ends e).2 '' CpBd (ends e).2 := by
    rw [image_union]
    exact (union_subset hannB.first_subset hannB.second_subset).trans hBB
  refine ⟨?_, ?_, ?_⟩
  · exact (((by rw [image_union]; exact (hannA.ends_isCompact.1.union
      hannA.ends_isCompact.2).isClosed) :
      IsClosed (G (ends e).1 '' (Ab₀ e ∪ Ab₁ e))).union
      (by rw [image_union]; exact (hannB.ends_isCompact.1.union
        hannB.ends_isCompact.2).isClosed)).union isClosed_closure
  · exact union_subset (union_subset (hArimB.trans subset_union_left)
      (hBrimB.trans subset_union_right))
      ((closure_minimal sdiff_subset hBs).trans subset_union_right)
  · exact disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨(disjoint_union_left.mpr ⟨hDrim, hFrim⟩).symm, hBrim'.symm⟩, houtside.symm⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34BandForbiddenBoundary.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentBandForbiddenBoundary.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem band_forbidden_boundary_of_annular_contacts
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {X Y As Bs A A₀ A₁ B B₀ B₁ R D F J₀ J₁ : Set M}
    (hcellA : IsPLCellOn 3 X As) (hcellB : IsPLCellOn 3 Y Bs)
    (hA : IsAnnulusOn A A₀ A₁) (hB : IsAnnulusOn B B₀ B₁)
    (hAAs : A ⊆ As) (hBBs : B ⊆ Bs)
    (hF : IsAnnulusOn F J₀ J₁) (hD : IsAnnulusOn D J₀ J₁)
    (hFA : F ⊆ A) (hDB : D ⊆ B)
    (hJA : Disjoint (J₀ ∪ J₁) (A₀ ∪ A₁))
    (hJB : Disjoint (J₀ ∪ J₁) (B₀ ∪ B₁))
    (hfirst : As ∩ R = F) (hsecond : Bs ∩ R = D) :
    let Z := ((A₀ ∪ A₁) ∪ (B₀ ∪ B₁)) ∪ closure (Bs \ B)
    IsClosed Z ∧ Z ⊆ As ∪ Bs ∧ Disjoint Z (D ∪ F) := by
  obtain ⟨hcA⟩ := hcellA.nonempty_chartedSpace_boundary
  obtain ⟨hcB⟩ := hcellB.nonempty_chartedSpace_boundary
  let _ := hcA
  let _ := hcB
  have hFrim := hF.disjoint_ends_of_subset_within hA hAAs hFA hJA
  have hDrim := hD.disjoint_ends_of_subset_within hB hBBs hDB hJB
  have hArim : A₀ ∪ A₁ ⊆ As :=
    (union_subset hA.first_subset hA.second_subset).trans hAAs
  have hBrim : B₀ ∪ B₁ ⊆ Bs :=
    (union_subset hB.first_subset hB.second_subset).trans hBBs
  have hDArim : Disjoint D (A₀ ∪ A₁) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact disjoint_left.mp hFrim
      (hfirst.subset ⟨hArim hy, (hsecond.symm.subset hx).2⟩) hy
  have hFBrim : Disjoint F (B₀ ∪ B₁) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact disjoint_left.mp hDrim
      (hsecond.subset ⟨hBrim hy, (hfirst.symm.subset hx).2⟩) hy
  have hcontact : (D ∪ F) ∩ Bs ⊆ B := by
    rintro x ⟨hx | hx, hxB⟩
    · exact hDB hx
    · exact hDB (hsecond.subset ⟨hxB, (hfirst.symm.subset hx).2⟩)
  have hBrim' := disjoint_union_left.mpr ⟨hDrim, hFBrim⟩
  have houtside := hcellB.disjoint_closure_sdiff_of_annular_contact hB hBBs hcontact hBrim'
  have hBs : IsClosed Bs := hcellB.boundary_eq_frontier ▸ isClosed_frontier
  refine ⟨?_, ?_, ?_⟩
  · exact (((hA.ends_isCompact.1.union hA.ends_isCompact.2).isClosed).union
      (hB.ends_isCompact.1.union hB.ends_isCompact.2).isClosed).union isClosed_closure
  · exact union_subset (union_subset (hArim.trans subset_union_left)
      (hBrim.trans subset_union_right))
      ((closure_minimal sdiff_subset hBs).trans subset_union_right)
  · exact disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨(disjoint_union_left.mpr ⟨hDArim, hFrim⟩).symm, hBrim'.symm⟩, houtside.symm⟩

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem section34_current_band_forbidden_boundary
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    {i j : ℕ} (hi : i < cnt e) (hj : j < cnt e) {D F T : Set M₂}
    (Ψ : M₂ ≃ₜ M₂) (hfix : EqOn Ψ id (Pg e i ∪ Pg e j))
    (hcellB : IsPLCellOn 3 (Ψ '' (G (ends e).2 '' Cp (ends e).2))
      (Ψ '' (G (ends e).2 '' CpBd (ends e).2)))
    (hfill : Section34FaceAlignedBandFilling
      (G (ends e).1 '' Cc (ends e).1) (G (ends e).1 '' Cp (ends e).1)
      (G (ends e).1 '' CpBd (ends e).1) (Ψ '' (G (ends e).2 '' CpBd (ends e).2))
      T D F (Pg e i) (Pg e j))
    (hFA : F ⊆ G (ends e).1 '' Aa e) (hDB : D ⊆ Ψ '' (G (ends e).2 '' Bb e)) :
    let Z := (G (ends e).1 '' (Ab₀ e ∪ Ab₁ e) ∪
      Ψ '' (G (ends e).2 '' (Bb₀ e ∪ Bb₁ e))) ∪
      closure (Ψ '' (G (ends e).2 '' CpBd (ends e).2) \ Ψ '' (G (ends e).2 '' Bb e))
    IsClosed Z ∧ Z ⊆ G (ends e).1 '' CpBd (ends e).1 ∪
      Ψ '' (G (ends e).2 '' CpBd (ends e).2) ∧ Disjoint Z (D ∪ F) := by
  obtain ⟨hF, hD, -⟩ := hfill.face_annuli_and_intersection
  obtain ⟨P, u, R, g, a, A₀, A₁, δ₀, δ₁, -, -, -, -, -, -, -, -, -, -, -, -, hfirst,
    hsecond, -⟩ := hfill
  obtain ⟨-, -, -, -, hCp, -, -, -, -, -, -, -, -, -, hAa, hBb, -⟩ := id hprep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hGp, -, -, -, -, -, -, hPg, -⟩ := id hpack
  obtain ⟨hannA, hannB⟩ := section34_piercing_annuli hprep hpack e
  have hAsub : Aa e ⊆ CpBd (ends e).1 := (hAa e).1 ▸ inter_subset_left
  have hAcp := hAsub.trans (hCp (ends e).1).boundary_subset
  have hBcp := (hBb e).1.trans (hCp (ends e).2).boundary_subset
  have hendsA (k : ℕ) (hk : k < cnt e) :
      Disjoint (Pg e k) (G (ends e).1 '' (Ab₀ e ∪ Ab₁ e)) := by
    refine disjoint_left.mpr ?_
    rintro y hy ⟨z, hz, hzy⟩
    obtain ⟨x, hx, hxy⟩ := ((hPg e k hk).2 hy).1
    have hzCp := hAcp ((union_subset (hAa e).2.first_subset (hAa e).2.second_subset) hz)
    have heq := (hGp (ends e).1).injOn (hAcp hx.1) hzCp (hxy.trans hzy.symm)
    exact hx.2 (heq.symm ▸ hz)
  have hendsB (k : ℕ) (hk : k < cnt e) :
      Disjoint (Pg e k) (G (ends e).2 '' (Bb₀ e ∪ Bb₁ e)) := by
    refine disjoint_left.mpr ?_
    rintro y hy ⟨z, hz, hzy⟩
    obtain ⟨x, hx, hxy⟩ := ((hPg e k hk).2 hy).2
    have hzCp := hBcp ((union_subset (hBb e).2.first_subset (hBb e).2.second_subset) hz)
    have heq := (hGp (ends e).2).injOn (hBcp hx.1) hzCp (hxy.trans hzy.symm)
    exact hx.2 (heq.symm ▸ hz)
  have hJA := disjoint_union_left.mpr ⟨hendsA i hi, hendsA j hj⟩
  have hJB := disjoint_union_left.mpr ⟨hendsB i hi, hendsB j hj⟩
  have hJB' : Disjoint (Pg e i ∪ Pg e j)
      (Ψ '' (G (ends e).2 '' (Bb₀ e ∪ Bb₁ e))) := by
    refine disjoint_left.mpr ?_
    rintro y hy ⟨z, hz, hzy⟩
    have hzy' : z = y := Ψ.injective (hzy.trans (hfix hy).symm)
    exact disjoint_left.mp hJB hy (hzy' ▸ hz)
  have hannB' := hannB.image_of_continuousOn_injOn Ψ.continuous.continuousOn Ψ.injective.injOn
  have hz := band_forbidden_boundary_of_annular_contacts
    ((hCp (ends e).1).image (hGp (ends e).1)) hcellB hannA hannB'
    (image_mono hAsub) (image_mono (image_mono (hBb e).1)) hF hD hFA hDB
    (by simpa only [image_union] using hJA) (by simpa only [image_union] using hJB')
    hfirst hsecond
  simpa only [image_union] using hz

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentBandForbiddenBoundary.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentFillingCrossingNeighborhood.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem exists_section34_current_filling_seam_neighborhood
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') {i : ℕ} (hi : i < cnt e)
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M₂}
    (hP : IsPLBall 3 P) (hu : IsPLHomeomorphInto 3 u P)
    (hmodel : u '' P = G (ends e).1 '' Cc (ends e).1)
    (Ψ : M₂ ≃ₜ M₂) (hfix : ∀ x ∈ Pg e i, Ψ =ᶠ[𝓝 x] id)
    (hcellB : IsPLCellOn 3 (Ψ '' (G (ends e).2 '' Cp (ends e).2))
      (Ψ '' (G (ends e).2 '' CpBd (ends e).2)))
    {R : Set (EuclideanSpace ℝ (Fin 3))} (hRint : R ⊆ interior P)
    (hclosedR : IsClosed R) (hregR : closure (interior R) = R)
    (hconnR : IsConnected (interior R)) {D F : Set M₂}
    (hfront : u '' frontier R = D ∪ F)
    (hcontactA : G (ends e).1 '' CpBd (ends e).1 ∩ u '' R = F)
    (hcontactB : Ψ '' (G (ends e).2 '' CpBd (ends e).2) ∩ u '' R = D)
    (hJDF : Pg e i ⊆ D ∩ F)
    {O : Set M₂} (hO : IsOpen O) (hJO : Pg e i ⊆ O) :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 3)))
      (f : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)) (a b : Bool),
      IsPolyhedron C ∧ C ⊆ interior P ∧ IsCylindricalDiagram f spliceSquare C ∧
      (∀ x ∈ spliceSquare, f (x, 0) = f (x, 1)) ∧
      u '' (f '' section34MarkedAxis) = Pg e i ∧
      u '' (f '' (section34MarkedRibbon 0 ∪ section34MarkedRibbon 2)) =
        u '' C ∩ G (ends e).1 '' CpBd (ends e).1 ∧
      u '' (f '' (section34MarkedRibbon 1 ∪ section34MarkedRibbon 3)) =
        u '' C ∩ Ψ '' (G (ends e).2 '' CpBd (ends e).2) ∧
      (∀ j : Fin 4, u '' (f '' section34MarkedRibbon j) = u '' C ∩
        ![G (ends e).1 '' CpBd (ends e).1 ∩ Ψ '' (G (ends e).2 '' Cp (ends e).2),
          Ψ '' (G (ends e).2 '' CpBd (ends e).2) ∩ G (ends e).1 '' Cp (ends e).1,
          G (ends e).1 '' CpBd (ends e).1 \ interior (Ψ '' (G (ends e).2 '' Cp (ends e).2)),
          Ψ '' (G (ends e).2 '' CpBd (ends e).2) \ interior (G (ends e).1 '' Cp (ends e).1)] j) ∧
      u '' C ⊆ O ∧ Pg e i ⊆ interior (u '' C) ∧
      f '' (section34CrossingQuadrant a b ×ˢ Icc (0 : ℝ) 1) = C ∩ R := by
  let V : Set M₂ := interior {x | Ψ x = x}
  have hJV : Pg e i ⊆ V := fun x hx => mem_interior_iff_mem_nhds.mpr (hfix x hx)
  have hVfix : EqOn Ψ id V := fun _ hx =>
    interior_subset (s := {x | Ψ x = x}) hx
  obtain ⟨C, f, hC, hCP, hf, hends, haxis, hfirst, hsecond, hpages, hCV, hJC⟩ :=
    exists_section34_actual_crossing_neighborhood_in_model hprep hpack e hi hP hu hmodel
      (hO.inter isOpen_interior) (subset_inter hJO hJV)
  have hmem (B : Set M₂) {x : M₂} (hx : x ∈ u '' C) : x ∈ Ψ '' B ↔ x ∈ B := by
    have heq := Set.ext_iff.mp (Homeomorph.image_inter_of_eqOn Ψ (B := B) hVfix) x
    exact ⟨fun h => (heq.mp ⟨h, (hCV hx).2⟩).1,
      fun h => (heq.mpr ⟨h, (hCV hx).2⟩).1⟩
  have hsecondCurrent : u '' (f '' (section34MarkedRibbon 1 ∪ section34MarkedRibbon 3)) =
      u '' C ∩ Ψ '' (G (ends e).2 '' CpBd (ends e).2) := by
    rw [hsecond]
    ext x
    exact and_congr_right (fun hx => (hmem _ hx).symm)
  have hpagesCurrent (j : Fin 4) : u '' (f '' section34MarkedRibbon j) = u '' C ∩
      ![G (ends e).1 '' CpBd (ends e).1 ∩ Ψ '' (G (ends e).2 '' Cp (ends e).2),
        Ψ '' (G (ends e).2 '' CpBd (ends e).2) ∩ G (ends e).1 '' Cp (ends e).1,
        G (ends e).1 '' CpBd (ends e).1 \ interior (Ψ '' (G (ends e).2 '' Cp (ends e).2)),
        Ψ '' (G (ends e).2 '' CpBd (ends e).2) \ interior (G (ends e).1 '' Cp (ends e).1)] j := by
    rw [hpages j]
    ext x
    apply and_congr_right
    intro hx
    fin_cases j
    · exact Iff.rfl.and (hmem _ hx).symm
    · exact (hmem _ hx).symm.and Iff.rfl
    · change (x ∈ G (ends e).1 '' CpBd (ends e).1 ∧
          x ∉ interior (G (ends e).2 '' Cp (ends e).2)) ↔ _
      rw [← Ψ.image_interior]
      exact Iff.rfl.and (hmem _ hx).symm.not
    · exact (hmem _ hx).symm.and Iff.rfl
  obtain ⟨-, -, -, -, hCp, -⟩ := id hprep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hGp, -⟩ := id hpack
  have hcellA := (hCp (ends e).1).image (hGp (ends e).1)
  obtain ⟨-, hX, hY, -, -, -, -, -, -, -, -, hRX, hRY, hfrontR, hJR⟩ :=
    hu.filling_regions_of_cell_contacts hcellA hcellB hRint hclosedR hregR hconnR
      hfront hcontactA hcontactB hJDF
  have hregA : closure (interior (G (ends e).1 '' Cp (ends e).1)) =
      G (ends e).1 '' Cp (ends e).1 := by
    rw [← hcellA.sdiff_boundary_eq_interior]
    exact hcellA.closure_sdiff_boundary
  have hregB : closure (interior (Ψ '' (G (ends e).2 '' Cp (ends e).2))) =
      Ψ '' (G (ends e).2 '' Cp (ends e).2) := by
    rw [← hcellB.sdiff_boundary_eq_interior]
    exact hcellB.closure_sdiff_boundary
  have hfirst' := hfirst
  have hsecond' := hsecondCurrent
  have hpages' := hpagesCurrent
  rw [hcellA.boundary_eq_frontier] at hfirst' hpages'
  rw [hcellB.boundary_eq_frontier] at hsecond' hpages'
  obtain ⟨hmfirst, hmsecond, hmpages⟩ := hu.crossing_traces_of_image hP.isPolyhedron.isClosed
    hCP hf hcellA.isCompact.isClosed hcellB.isCompact.isClosed hregA hregB
    hfirst' hsecond' hpages'
  have haxisC : f '' section34MarkedAxis ⊆ C :=
    (image_mono ((section34_marked_axis_subset_ribbon 0).trans
      (section34_marked_ribbon_subset_cylinder 0))).trans hf.image_eq.subset
  have haxisR : f '' section34MarkedAxis ⊆ R := by
    intro x hx
    have hux := haxis.subset (mem_image_of_mem u hx)
    have hxR := hJR (mem_image_of_mem (Function.invFunOn u P) hux)
    rwa [hu.injOn.leftInvOn_invFunOn (interior_subset (hCP (haxisC hx)))] at hxR
  have haxisInt : f '' section34MarkedAxis ⊆ interior C := by
    intro x hx
    have hux := hJC (haxis.subset (mem_image_of_mem u hx))
    rw [← hu.image_interior_of_isCompact_subset_interior hC.isCompact hCP] at hux
    obtain ⟨y, hy, heq⟩ := hux
    have hyx := hu.injOn (interior_subset (hCP (interior_subset hy)))
      (interior_subset (hCP (haxisC hx))) heq
    exact hyx ▸ hy
  obtain ⟨a, b, -, -, hquadrant⟩ := hf.exists_filling_quadrant hends hmfirst hmsecond hmpages
    hX hY haxisInt haxisR hclosedR hregR hconnR.isPreconnected hRX hRY hfrontR
  exact ⟨C, f, a, b, hC, hCP, hf, hends, haxis, hfirst, hsecondCurrent, hpagesCurrent,
    hCV.trans inter_subset_left, hJC, hquadrant⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentFillingCrossingNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentPairedFillingSeamNeighborhood.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem exists_section34_current_paired_filling_seam_neighborhoods
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    {i j : ℕ} (hi : i < cnt e) (hj : j < cnt e) (hij : i ≠ j)
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M₂}
    (hP : IsPLBall 3 P) (hu : IsPLHomeomorphInto 3 u P)
    (hmodel : u '' P = G (ends e).1 '' Cc (ends e).1)
    (Ψ : M₂ ≃ₜ M₂) (hfix : ∀ x ∈ Pg e i ∪ Pg e j, Ψ =ᶠ[𝓝 x] id)
    (hcellB : IsPLCellOn 3 (Ψ '' (G (ends e).2 '' Cp (ends e).2))
      (Ψ '' (G (ends e).2 '' CpBd (ends e).2)))
    {R : Set (EuclideanSpace ℝ (Fin 3))} (hRint : R ⊆ interior P)
    (hclosedR : IsClosed R) (hregR : closure (interior R) = R)
    (hconnR : IsConnected (interior R)) {D F : Set M₂}
    (hfront : u '' frontier R = D ∪ F)
    (hcontactA : G (ends e).1 '' CpBd (ends e).1 ∩ u '' R = F)
    (hcontactB : Ψ '' (G (ends e).2 '' CpBd (ends e).2) ∩ u '' R = D)
    (hJDF : Pg e i ∪ Pg e j ⊆ D ∩ F)
    {O : Set M₂} (hO : IsOpen O) (hJO : Pg e i ∪ Pg e j ⊆ O) :
    ∃ (N : Fin 2 → Set M₂) (C : Fin 2 → Set (EuclideanSpace ℝ (Fin 3)))
      (f : Fin 2 → (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)) (a b : Fin 2 → Bool),
      (∀ k, IsOpen (N k) ∧ Pg e (![i, j] k) ⊆ N k ∧ N k ⊆ O) ∧
      Disjoint (N 0) (N 1) ∧ Disjoint (C 0) (C 1) ∧
      Disjoint (u '' C 0) (u '' C 1) ∧ ∀ k,
      IsPolyhedron (C k) ∧ C k ⊆ interior P ∧ IsCylindricalDiagram (f k) spliceSquare (C k) ∧
      (∀ x ∈ spliceSquare, f k (x, 0) = f k (x, 1)) ∧
      u '' (f k '' section34MarkedAxis) = Pg e (![i, j] k) ∧
      u '' (f k '' (section34MarkedRibbon 0 ∪ section34MarkedRibbon 2)) =
        u '' C k ∩ G (ends e).1 '' CpBd (ends e).1 ∧
      u '' (f k '' (section34MarkedRibbon 1 ∪ section34MarkedRibbon 3)) =
        u '' C k ∩ Ψ '' (G (ends e).2 '' CpBd (ends e).2) ∧
      (∀ l : Fin 4, u '' (f k '' section34MarkedRibbon l) = u '' C k ∩
        ![G (ends e).1 '' CpBd (ends e).1 ∩ Ψ '' (G (ends e).2 '' Cp (ends e).2),
          Ψ '' (G (ends e).2 '' CpBd (ends e).2) ∩ G (ends e).1 '' Cp (ends e).1,
          G (ends e).1 '' CpBd (ends e).1 \ interior (Ψ '' (G (ends e).2 '' Cp (ends e).2)),
          Ψ '' (G (ends e).2 '' CpBd (ends e).2) \ interior (G (ends e).1 '' Cp (ends e).1)] l) ∧
      u '' C k ⊆ N k ∧ Pg e (![i, j] k) ⊆ interior (u '' C k) ∧
      f k '' (section34CrossingQuadrant (a k) (b k) ×ˢ Icc (0 : ℝ) 1) = C k ∩ R := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hpoly, hdis, -⟩ := id hpack
  have hclosed (k : ℕ) (hk : k < cnt e) : IsClosed (Pg e k) := by
    obtain ⟨Q, -⟩ := (hpoly e k hk).1
    exact Q.piece.isCompact.isClosed
  obtain ⟨V₀, V₁, hV₀, hV₁, hJV₀, hJV₁, hVdis⟩ :=
    normal_separation (hclosed i hi) (hclosed j hj) (hdis e i hi j hj hij)
  let N : Fin 2 → Set M₂ := ![O ∩ V₀, O ∩ V₁]
  have hN (k : Fin 2) : IsOpen (N k) ∧ Pg e (![i, j] k) ⊆ N k ∧ N k ⊆ O := by
    fin_cases k
    · exact ⟨hO.inter hV₀, fun x hx => ⟨hJO (Or.inl hx), hJV₀ hx⟩, inter_subset_left⟩
    · exact ⟨hO.inter hV₁, fun x hx => ⟨hJO (Or.inr hx), hJV₁ hx⟩, inter_subset_left⟩
  have hNdis : Disjoint (N 0) (N 1) := hVdis.mono inter_subset_right inter_subset_right
  have hindex (k : Fin 2) : ![i, j] k < cnt e := by
    fin_cases k
    · exact hi
    · exact hj
  have hfaces (k : Fin 2) : Pg e (![i, j] k) ⊆ D ∩ F := by
    fin_cases k
    · exact subset_union_left.trans hJDF
    · exact subset_union_right.trans hJDF
  have hfix' (k : Fin 2) : ∀ x ∈ Pg e (![i, j] k), Ψ =ᶠ[𝓝 x] id := by
    fin_cases k
    · exact fun x hx => hfix x (Or.inl hx)
    · exact fun x hx => hfix x (Or.inr hx)
  have hex (k : Fin 2) := exists_section34_current_filling_seam_neighborhood hprep hpack e
    (hindex k) hP hu hmodel Ψ (hfix' k) hcellB hRint hclosedR hregR hconnR
    hfront hcontactA hcontactB (hfaces k) (hN k).1 (hN k).2.1
  choose C f a b hcf using hex
  have hCN (k : Fin 2) : u '' C k ⊆ N k := by
    obtain ⟨-, -, -, -, -, -, -, -, hCN, -⟩ := hcf k
    exact hCN
  have htarget : Disjoint (u '' C 0) (u '' C 1) := hNdis.mono (hCN 0) (hCN 1)
  exact ⟨N, C, f, a, b, hN, hNdis,
    disjoint_left.mpr (fun x hx hy => disjoint_left.mp htarget
      (mem_image_of_mem u hx) (mem_image_of_mem u hy)), htarget, hcf⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentPairedFillingSeamNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentSeamMarkedBandFilling.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem section34_current_seam_marked_band_filling
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    {i j : ℕ} (hi : i < cnt e) (hj : j < cnt e) (hij : i ≠ j) {D F : Set M₂}
    (Ψ : M₂ ≃ₜ M₂) (hfix : ∀ x ∈ Pg e i ∪ Pg e j, Ψ =ᶠ[𝓝 x] id)
    (hcellB : IsPLCellOn 3 (Ψ '' (G (ends e).2 '' Cp (ends e).2))
      (Ψ '' (G (ends e).2 '' CpBd (ends e).2)))
    (hfill : Section34FaceAlignedBandFilling
      (G (ends e).1 '' Cc (ends e).1) (G (ends e).1 '' Cp (ends e).1)
      (G (ends e).1 '' CpBd (ends e).1) (Ψ '' (G (ends e).2 '' CpBd (ends e).2))
      (interior (Sp e)) D F
      (Pg e i) (Pg e j)) :
    Section34SeamMarkedBandFilling
      (G (ends e).1 '' Cc (ends e).1) (G (ends e).1 '' Cp (ends e).1)
      (Ψ '' (G (ends e).2 '' Cp (ends e).2))
      (G (ends e).1 '' CpBd (ends e).1) (Ψ '' (G (ends e).2 '' CpBd (ends e).2))
      (Sp e) (interior (Sp e)) D F (Pg e i) (Pg e j) := by
  have hseams := hfill.seams_subset_faces
  obtain ⟨hF, hD, hDF⟩ := hfill.face_annuli_and_intersection
  obtain ⟨P, u, R, g, a, A₀, A₁, δ₀, δ₁, hP, hu, hcell, hRfin, hR, hRP, hsolid,
    hg, hends, hside, hfront, hT, hfirst, hsecond, hcontact, hposition, ha, hinj,
    hzero, hone, hδ₀, hδ₁, hδ₀₀, hδ₀₁, hδ₁₀, hδ₁₁, hcover, hinter, hface₀, hface₁⟩ := id hfill
  let _ : Finite R.faces := hRfin.to_subtype
  obtain ⟨-, -, -, -, hCp, -, -, -, -, -, -, -, hSnCc, -⟩ := id hprep
  obtain ⟨-, -, -, htube, -, -, -, -, -, -, hGp, -⟩ := id hpack
  have hcellA := (hCp (ends e).1).image (hGp (ends e).1)
  have hSpP : Sp e ⊆ u '' P := by
    rw [hcell, (htube e).1]
    exact image_mono (hSnCc e _ (Or.inl rfl))
  have hRint : R.space ⊆ interior P := by
    intro x hx
    have hux : u x ∈ interior (u '' P) := interior_mono hSpP (hT ⟨x, hx, rfl⟩)
    rw [← hu.image_interior] at hux
    obtain ⟨y, hy, hyx⟩ := hux
    exact hu.injOn (interior_subset hy) (hRP hx) hyx ▸ hy
  have hclosedR : IsClosed R.space := (isPolyhedron_space R).isClosed
  have hregR : closure (interior R.space) = R.space :=
    (closure_minimal interior_subset hclosedR).antisymm
      (hR.subset_closure_interior_space (by simp))
  have hconnR : IsConnected (interior R.space) :=
    (isConnected_interior_space_and_compl (Set.toFinite R.faces) hR
      (hsolid.1.isConnected_frontier hclosedR) hsolid.1.interior_nonempty).1
  have hJO : Pg e i ∪ Pg e j ⊆ interior (Sp e) := by
    intro x hx
    exact hT (hsecond.symm.subset (hseams hx).1).2
  obtain ⟨N, C, f, α, β, hN, -, hCdis, htarget, hcf⟩ :=
    exists_section34_current_paired_filling_seam_neighborhoods hprep hpack e hi hj hij hP hu
      hcell Ψ hfix hcellB hRint hclosedR hregR hconnR hfront hfirst hsecond hseams
      isOpen_interior hJO
  have hfamily : ∀ k,
      IsPolyhedron (C k) ∧ C k ⊆ interior P ∧
      IsCylindricalDiagram (f k) spliceSquare (C k) ∧
      (∀ x ∈ spliceSquare, f k (x, 0) = f k (x, 1)) ∧
      u '' (f k '' section34MarkedAxis) = ![Pg e i, Pg e j] k ∧
      u '' (f k '' (section34MarkedRibbon 0 ∪ section34MarkedRibbon 2)) =
        u '' C k ∩ G (ends e).1 '' CpBd (ends e).1 ∧
      u '' (f k '' (section34MarkedRibbon 1 ∪ section34MarkedRibbon 3)) =
        u '' C k ∩ Ψ '' (G (ends e).2 '' CpBd (ends e).2) ∧
      (∀ l : Fin 4, u '' (f k '' section34MarkedRibbon l) = u '' C k ∩
        ![G (ends e).1 '' CpBd (ends e).1 ∩ Ψ '' (G (ends e).2 '' Cp (ends e).2),
          Ψ '' (G (ends e).2 '' CpBd (ends e).2) ∩ G (ends e).1 '' Cp (ends e).1,
          G (ends e).1 '' CpBd (ends e).1 \ interior (Ψ '' (G (ends e).2 '' Cp (ends e).2)),
          Ψ '' (G (ends e).2 '' CpBd (ends e).2) \ interior (G (ends e).1 '' Cp (ends e).1)] l) ∧
      u '' C k ⊆ interior (Sp e) ∧ ![Pg e i, Pg e j] k ⊆ interior (u '' C k) ∧
      f k '' (section34CrossingQuadrant (α k) (β k) ×ˢ Icc (0 : ℝ) 1) = C k ∩ R.space := by
    intro k
    have hindex : Pg e (![i, j] k) = ![Pg e i, Pg e j] k := by fin_cases k <;> rfl
    obtain ⟨hC, hCP, hf, hfends, haxis, hA, hB, hpages, hCN, hJC, hquad⟩ := hcf k
    rw [hindex] at haxis hJC
    exact ⟨hC, hCP, hf, hfends, haxis, hA, hB, hpages, hCN.trans (hN k).2.2, hJC, hquad⟩
  obtain ⟨c, L, W, ρ, H, hcollar⟩ :=
    exists_collared_filling_cylinder_of_cell_contacts hcellA hcellB hP hu R hR
      hsolid.1 hRint hT hfront hfirst hsecond hseams hF hD hDF
      (fun k => (hfamily k).1) (fun k => (hfamily k).2.1)
      (fun k => (hfamily k).2.2.1) (fun k => (hfamily k).2.2.2.2.1)
      (fun k => (hfamily k).2.2.2.2.2.1) (fun k => (hfamily k).2.2.2.2.2.2.1)
      (fun k => (hfamily k).2.2.2.2.2.2.2.1)
      (fun k => (hfamily k).2.2.2.2.2.2.2.2.2.1)
      (fun k => (hfamily k).2.2.2.1) α β
      (fun k => (hfamily k).2.2.2.2.2.2.2.2.2.2) hCdis hg hends hside
  have hcorrection := exists_actual_paired_seam_correction hu.injOn R hR hRP hg hends
    hside hfirst hsecond hδ₀ hδ₁ hδ₀₀ hδ₀₁ hδ₁₀ hδ₁₁ hcover hinter hface₀ hface₁
    (by
      intro k
      fin_cases k
      · exact hzero
      · exact hone)
    (fun k => (hfamily k).2.1.trans interior_subset)
    (fun k => (hfamily k).2.2.1) (fun k => (hfamily k).2.2.2.1)
    (fun k => (hfamily k).2.2.2.2.1) (fun k => (hfamily k).2.2.2.2.2.1)
    (fun k => (hfamily k).2.2.2.2.2.2.1) α β
    (fun k => (hfamily k).2.2.2.2.2.2.2.2.2.2)
  obtain ⟨hbase, hH, hHends, hHeq, hshell, hsupport, hc, hc1, hLfin, hL,
    hLB, hJL, hLnhds, haxisModel, hW, hWP, hWSp, hρ, hρzero, htrace,
    hpositive, hread, hfull, hlevels⟩ := hcollar
  exact ⟨P, u, R, g, a, A₀, A₁, δ₀, δ₁, hP, hu, hcell, hRfin, hR, hRP, hsolid,
    hg, hends, hside, hfront, hT, hfirst, hsecond, hcontact, hposition, ha, hinj,
    hzero, hone, hδ₀, hδ₁, hδ₀₀, hδ₀₁, hδ₁₀, hδ₁₁, hcover, hinter, hface₀, hface₁,
    C, f, α, β, hCdis, htarget, hfamily, c, L, W, ρ, H,
    hbase, hH, hHends, hHeq, hshell, hsupport, hc, hc1, hLfin, hL,
    hLB, hJL, hLnhds, haxisModel, hW, hWP, hWSp, hρ, hρzero, htrace,
    hpositive, hread, hfull, hlevels, hcorrection⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentSeamMarkedBandFilling.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentCarrierBandStep.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem exists_section34_current_carrier_band_step
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') (I : Set (Fin (cnt e)))
    (hlt : 1 < Nat.card I) (Ψ : M₂ ≃ₜ M₂) {K : Set M₂}
    (hK : IsCompact K) (hKS : K ⊆ interior (Sp e)) (hfix : EqOn Ψ id Kᶜ)
    (hΨ : IsPLOn 3 3 Ψ (interior (G (ends e).1 '' Cc (ends e).1)))
    (hrim : Disjoint K (G (ends e).2 '' (Bb₀ e ∪ Bb₁ e)))
    (hout : Disjoint K
      (closure (G (ends e).2 '' CpBd (ends e).2 \ G (ends e).2 '' Bb e)))
    (hkeep : ∀ i : I, Disjoint K (Pg e i.1.val))
    (hcarry : ∀ i : I, CarriesFundamentalGroupOnto (Pg e i.1.val) (Sp e))
    (htrace : G (ends e).1 '' CpBd (ends e).1 ∩ Ψ '' (G (ends e).2 '' CpBd (ends e).2) =
      ⋃ i : I, Pg e i.1.val) :
    ∃ (J : Set I) (Φ : M₂ ≃ₜ M₂) (K₁ : Set M₂), Nat.card J < Nat.card I ∧
      IsCompact K₁ ∧ K₁ ⊆ interior (Sp e) ∧ EqOn Φ id K₁ᶜ ∧
      IsPLOn 3 3 Φ (interior (G (ends e).1 '' Cc (ends e).1)) ∧
      Disjoint K₁ (G (ends e).1 '' (Ab₀ e ∪ Ab₁ e)) ∧
      Disjoint K₁ (G (ends e).2 '' (Bb₀ e ∪ Bb₁ e)) ∧
      Disjoint K₁ (closure (G (ends e).2 '' CpBd (ends e).2 \ G (ends e).2 '' Bb e)) ∧
      (∀ j : J, Disjoint K₁ (Pg e j.1.1.val)) ∧
      (∀ j : J, ∀ x ∈ Pg e j.1.1.val, Φ =ᶠ[𝓝 x] id) ∧
      G (ends e).1 '' CpBd (ends e).1 ∩ Φ '' (Ψ '' (G (ends e).2 '' CpBd (ends e).2)) =
        ⋃ j : J, Pg e j.1.1.val := by
  obtain ⟨i, j, hij, D, F, hFA, hDB, hfill⟩ :=
    exists_section34_current_carrier_band_filling hprep hpack e I hlt Ψ hK hKS hfix hΨ
      hrim hkeep hcarry htrace
  obtain ⟨-, -, hCpCc, -, hCp, -, -, -, -, -, -, -, hSnCc, -⟩ := id hprep
  obtain ⟨-, -, -, htube, -, -, -, -, -, -, hGp, -, -, -, -, -, -, hPg, hdis, -⟩ := id hpack
  have hSpCc : Sp e ⊆ G (ends e).1 '' Cc (ends e).1 := by
    rw [(htube e).1]
    exact image_mono (hSnCc e _ (Or.inl rfl))
  have hcellB := ((hCp (ends e).2).image (hGp (ends e).2)).image_of_supported_isPLOn
    Ψ hΨ isOpen_interior hK.isClosed (hKS.trans (interior_mono hSpCc)) hfix
  have hseams : Disjoint K (Pg e i.1.val ∪ Pg e j.1.val) :=
    disjoint_union_right.mpr ⟨hkeep i, hkeep j⟩
  have hnear : ∀ x ∈ Pg e i.1.val ∪ Pg e j.1.val, Ψ =ᶠ[𝓝 x] id := by
    intro x hx
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds
      (disjoint_right.mp hseams hx)] with y hy
    exact hfix hy
  have hij' : i.1.val ≠ j.1.val := fun heq => hij (Subtype.ext (Fin.ext heq))
  have hmarked := section34_current_seam_marked_band_filling hprep hpack e
    i.1.isLt j.1.isLt hij' Ψ hnear hcellB hfill
  obtain ⟨hZ, hZsheet, hZfaces⟩ := section34_current_band_forbidden_boundary hprep hpack e
    i.1.isLt j.1.isLt Ψ (fun _ hx => hfix (disjoint_right.mp hseams hx))
    hcellB hfill hFA hDB
  have hBrim : Ψ '' (G (ends e).2 '' (Bb₀ e ∪ Bb₁ e)) =
      G (ends e).2 '' (Bb₀ e ∪ Bb₁ e) :=
    (image_congr fun _ hx => hfix (disjoint_right.mp hrim hx)).trans (image_id' _)
  have houtside : Ψ '' (G (ends e).2 '' CpBd (ends e).2) \
      Ψ '' (G (ends e).2 '' Bb e) =
      G (ends e).2 '' CpBd (ends e).2 \ G (ends e).2 '' Bb e := by
    rw [← image_sdiff Ψ.injective]
    exact (image_congr fun _ hx => hfix
      (disjoint_right.mp hout (subset_closure hx))).trans (image_id' _)
  rw [hBrim, houtside] at hZ hZsheet hZfaces
  have hAs : G (ends e).1 '' CpBd (ends e).1 ⊆ G (ends e).1 '' Cc (ends e).1 :=
    image_mono ((hCp _).boundary_subset.trans (hCpCc _).2.1)
  have hpair : Pairwise fun k l : I => Disjoint (Pg e k.1.val) (Pg e l.1.val) :=
    fun k l hkl => hdis e k.1.val k.1.isLt l.1.val l.1.isLt
      (fun heq => hkl (Subtype.ext (Fin.ext heq)))
  obtain ⟨J, Φ, K₁, hlt', hK₁, hK₁S, hfix₁, hΦ, -, hkeep₁, hgerms, htrace₁, havoid, -⟩ :=
    hmarked.exists_second_trace_motion_avoiding hAs
      (fun k : I => (hPg e k.1.val k.1.isLt).1) hpair htrace hZ hZsheet hZfaces
  obtain ⟨havoidRims, havoidOut⟩ := disjoint_union_right.mp havoid
  obtain ⟨havoidA, havoidB⟩ := disjoint_union_right.mp havoidRims
  exact ⟨J, Φ, K₁, hlt', hK₁, hK₁S, hfix₁, hΦ, havoidA, havoidB, havoidOut,
    hkeep₁, hgerms, htrace₁⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentCarrierBandStep.lean ======
