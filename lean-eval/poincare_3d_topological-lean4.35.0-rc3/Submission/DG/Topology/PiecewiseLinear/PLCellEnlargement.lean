-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/LocallyFiniteOpenEnlargements.lean, DifferentialGeometry/Topology/PiecewiseLinear/SupportedPLCellExtension.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CellEnlargements.lean, DifferentialGeometry/Topology/PiecewiseLinear/SupportedPLPieceConjugate.lean, DifferentialGeometry/Topology/PiecewiseLinear/SupportedPLPrismShift.lean, DifferentialGeometry/Topology/PiecewiseLinear/PLCellEnlargement.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.LocallyFinite
import Submission.DG.Topology.PiecewiseLinear.ControlledInwardPush
import Mathlib.Topology.Instances.Real.Lemmas
import Submission.DG.Topology.PiecewiseLinear.PLCellOnBoundary
import Submission.DG.Topology.Connected.TwoSided
import Submission.DG.Topology.PiecewiseLinear.IsPLHomeomorphIntoMonoOfIsPLCellOn
import Submission.DG.Topology.PiecewiseLinear.StageTransport
import Submission.DG.Topology.PiecewiseLinear.PieceTransition
import Submission.DG.Topology.PiecewiseLinear.Section34PiercedBallHeightMove
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.AdaptedCapSource
import Submission.DG.Topology.PiecewiseLinear.PLCellOnPolyhedralBall
import Submission.DG.Topology.PiecewiseLinear.PolyhedralManifoldTopology
import Submission.DG.Topology.PiecewiseLinear.BicollarManifold

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LocallyFiniteOpenEnlargements.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology

theorem exists_locallyFinite_open_supersets {X ι : Type*} [TopologicalSpace X]
    [ParacompactSpace X] {F : ι → Set X} (hF : LocallyFinite F) :
    ∃ V : ι → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, F i ⊆ V i) ∧ LocallyFinite V := by
  classical
  choose A hA hfin using hF
  choose O hOA hO hxO using fun x => mem_nhds_iff.mp (hA x)
  obtain ⟨B, hB, hcover, hBloc, hBO⟩ := precise_refinement_set isClosed_univ O hO
    (fun x _ => mem_iUnion.mpr ⟨x, hxO x⟩)
  let V : ι → Set X := fun i => ⋃ x ∈ {x | (F i ∩ B x).Nonempty}, B x
  refine ⟨V, fun _ => isOpen_iUnion fun x => isOpen_iUnion fun _ => hB x, ?_, ?_⟩
  · intro i x hx
    obtain ⟨y, hy⟩ := mem_iUnion.mp (hcover (mem_univ x))
    exact mem_iUnion₂.mpr ⟨y, ⟨x, hx, hy⟩, hy⟩
  · intro x
    obtain ⟨N, hN, hfinite⟩ := hBloc x
    refine ⟨N, hN, (hfinite.biUnion fun y _ => hfin y).subset ?_⟩
    rintro i ⟨z, hz, hzN⟩
    obtain ⟨y, ⟨v, hvF, hvB⟩, hzB⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion₂.mpr ⟨y, ⟨z, hzB, hzN⟩, ⟨v, hvF, hOA y (hBO y hvB)⟩⟩

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LocallyFiniteOpenEnlargements.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SupportedPLCellExtension.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private noncomputable def supportedPieceExtension {M : Type*} (W : Set M) (F : M → M) :
    M → M := by
  classical
  exact W.piecewise F id

private theorem isPL_supportedPieceExtension {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {W K : Set M} {F : M → M} (hK : IsClosed K) (hKW : K ⊆ interior W)
    (hF : IsPLOn n n F W) (hfix : EqOn F id (W \ K)) :
    IsPL n n (supportedPieceExtension W F) := by
  classical
  intro x
  by_cases hx : x ∈ interior W
  · apply piecewiseAffineProperty_localInvariantProp.liftPropAt_congr_of_eventuallyEq
      ((hF.mono_of_isOpen isOpen_interior interior_subset).isPLAt_of_isOpen
        isOpen_interior hx)
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    exact piecewise_eq_of_mem W F id (interior_subset hy)
  · have hxK : x ∉ K := fun hxK => hx (hKW hxK)
    apply piecewiseAffineProperty_localInvariantProp.liftPropAt_congr_of_eventuallyEq
      (isPL_id (M := M) x)
    filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
    by_cases hyW : y ∈ W
    · change W.piecewise F id y = id y
      rw [piecewise_eq_of_mem W F id hyW]
      exact hfix ⟨hyW, hy⟩
    · exact piecewise_eq_of_notMem W F id hyW

theorem exists_supported_isPL_homeomorph_extension {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {W K : Set M} {F G : M → M}
    (hK : IsClosed K) (hKW : K ⊆ interior W)
    (hF : IsPLOn n n F W) (hG : IsPLOn n n G W)
    (hFW : MapsTo F W W) (hGW : MapsTo G W W)
    (hGF : LeftInvOn G F W) (hFG : LeftInvOn F G W)
    (hfix : EqOn F id (W \ K)) :
    ∃ φ : M ≃ₜ M, IsPL n n φ ∧ IsPL n n φ.symm ∧
      EqOn φ F W ∧ EqOn φ.symm G W ∧ EqOn φ id Kᶜ := by
  classical
  have hGfix : EqOn G id (W \ K) := by
    intro x hx
    have ht := hGF hx.1
    rwa [hfix hx] at ht
  let f := supportedPieceExtension W F
  let g := supportedPieceExtension W G
  have hfp : IsPL n n f := isPL_supportedPieceExtension hK hKW hF hfix
  have hgp : IsPL n n g := isPL_supportedPieceExtension hK hKW hG hGfix
  have hgf : Function.LeftInverse g f := by
    intro x
    by_cases hx : x ∈ W
    · change W.piecewise G id (W.piecewise F id x) = x
      rw [piecewise_eq_of_mem W F id hx, piecewise_eq_of_mem W G id (hFW hx)]
      exact hGF hx
    · change W.piecewise G id (W.piecewise F id x) = x
      rw [piecewise_eq_of_notMem W F id hx]
      exact piecewise_eq_of_notMem W G id hx
  have hfg : Function.RightInverse g f := by
    intro x
    by_cases hx : x ∈ W
    · change W.piecewise F id (W.piecewise G id x) = x
      rw [piecewise_eq_of_mem W G id hx, piecewise_eq_of_mem W F id (hGW hx)]
      exact hFG hx
    · change W.piecewise F id (W.piecewise G id x) = x
      rw [piecewise_eq_of_notMem W G id hx]
      exact piecewise_eq_of_notMem W F id hx
  let φ : M ≃ₜ M :=
    { toEquiv := ⟨f, g, hgf, hfg⟩
      continuous_toFun := continuous_iff_continuousAt.mpr fun x => by
        simpa only [continuousWithinAt_univ] using (hfp x).continuousWithinAt
      continuous_invFun := continuous_iff_continuousAt.mpr fun x => by
        simpa only [continuousWithinAt_univ] using (hgp x).continuousWithinAt }
  refine ⟨φ, hfp, hgp, ?_, ?_, ?_⟩
  · intro x hx
    exact piecewise_eq_of_mem W F id hx
  · intro x hx
    exact piecewise_eq_of_mem W G id hx
  · intro x hx
    by_cases hxW : x ∈ W
    · change W.piecewise F id x = id x
      rw [piecewise_eq_of_mem W F id hxW]
      exact hfix ⟨hxW, hx⟩
    · exact piecewise_eq_of_notMem W F id hxW

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SupportedPLCellExtension.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CellEnlargements.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem PLPieceIn.isPLOn_conjugate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} {X : Type*}
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    {W : Set X} (T : PLPieceIn E n X W) {τ : E → E}
    (hτ : IsPiecewiseAffineOn τ T.complex.space) (hmap : MapsTo τ T.complex.space T.complex.space) :
    IsPLOn n n (T.map ∘ τ ∘ Function.invFunOn T.map T.complex.space) W := by
  obtain ⟨R⟩ := T.exists_pLPiece
  let q := Function.invFunOn T.map T.complex.space ∘ R.piece.map
  have hq : IsPLHomeomorphOn q R.piece.complex.space T.complex.space :=
    R.piece.isPLHomeomorphOn_transition T
  have hpa : IsPiecewiseAffineOn (τ ∘ q) R.piece.complex.space := by
    have hp := hτ.comp hq.isPiecewiseAffineOn
    have hs : R.piece.complex.space ⊆ q ⁻¹' T.complex.space := hq.bijOn.mapsTo
    rwa [inter_eq_left.mpr hs] at hp
  have hpl := T.isPLOn_comp hpa (hmap.comp hq.bijOn.mapsTo)
  apply R.piece.isPLOn_of_eqOn_comp_invFunOn hpl
  intro x hx
  dsimp [q, Function.comp_def]
  rw [R.piece.bijOn.invOn_invFunOn.2 hx]

theorem bicollar_sides_of_regular_closed {X : Type*} [TopologicalSpace X]
    {C W : Set X} {ρ : X × ℝ → X} (hC : IsClosed C)
    (hregular : closure (interior C) = C) (hS : IsConnected (frontier C))
    (hW : W ∈ 𝓝ˢ (frontier C))
    (hρ : ContinuousOn ρ (frontier C ×ˢ Icc (-1 : ℝ) 1))
    (hbij : BijOn ρ (frontier C ×ˢ Icc (-1 : ℝ) 1) W)
    (hzero : ∀ x ∈ frontier C, ρ (x, 0) = x) :
    (ρ '' (frontier C ×ˢ Ico (-1 : ℝ) 0) ⊆ interior C ∧
      ρ '' (frontier C ×ˢ Ioc (0 : ℝ) 1) ⊆ Cᶜ) ∨
    (ρ '' (frontier C ×ˢ Ico (-1 : ℝ) 0) ⊆ Cᶜ ∧
      ρ '' (frontier C ×ˢ Ioc (0 : ℝ) 1) ⊆ interior C) := by
  let P := ρ '' (frontier C ×ˢ Ico (-1 : ℝ) 0)
  let Q := ρ '' (frontier C ×ˢ Ioc (0 : ℝ) 1)
  have hneg : frontier C ×ˢ Ico (-1 : ℝ) 0 ⊆ frontier C ×ˢ Icc (-1 : ℝ) 1 :=
    fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.le.trans zero_le_one⟩
  have hpos : frontier C ×ˢ Ioc (0 : ℝ) 1 ⊆ frontier C ×ˢ Icc (-1 : ℝ) 1 :=
    fun _ hx => ⟨hx.1, (by norm_num : (-1 : ℝ) ≤ 0).trans hx.2.1.le, hx.2.2⟩
  have havoid (z : X × ℝ) (hz : z ∈ frontier C ×ˢ Icc (-1 : ℝ) 1)
      (ht : z.2 ≠ 0) : ρ z ∉ frontier C := by
    intro hzC
    have heq := hbij.injOn hz ⟨hzC, by norm_num, by norm_num⟩ (hzero _ hzC).symm
    exact ht (congrArg Prod.snd heq)
  have hcover : P ∪ Q = W \ frontier C := by
    apply Subset.antisymm
    · rintro y (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · exact ⟨hbij.mapsTo (hneg hz), havoid z (hneg hz) hz.2.2.ne⟩
      · exact ⟨hbij.mapsTo (hpos hz), havoid z (hpos hz) hz.2.1.ne'⟩
    · rintro y ⟨hyW, hyC⟩
      obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hbij.surjOn hyW
      have ht0 : t ≠ 0 := by
        rintro rfl
        rw [hzero x hx] at hyC
        exact hyC hx
      rcases lt_or_gt_of_ne ht0 with h | h
      · exact Or.inl ⟨(x, t), ⟨hx, ht.1, h⟩, rfl⟩
      · exact Or.inr ⟨(x, t), ⟨hx, h, ht.2⟩, rfl⟩
  have hside {A : Set X} (hA : IsPreconnected A) (hAS : A ⊆ (frontier C)ᶜ) :
      A ⊆ interior C ∨ A ⊆ Cᶜ := by
    apply hA.subset_or_subset isOpen_interior hC.isOpen_compl
      (Set.disjoint_left.mpr fun x hx hn => hn (interior_subset hx))
    intro x hx
    by_cases hxC : x ∈ C
    · left
      by_contra hxI
      exact hAS hx ⟨subset_closure hxC, hxI⟩
    · exact Or.inr hxC
  have hP := hside ((hS.prod (isConnected_Ico (by norm_num : (-1 : ℝ) < 0))).image
    ρ (hρ.mono hneg)).isPreconnected
    (fun x hx => (hcover.subset (Or.inl hx)).2)
  have hQ := hside ((hS.prod (isConnected_Ioc zero_lt_one)).image
    ρ (hρ.mono hpos)).isPreconnected
    (fun x hx => (hcover.subset (Or.inr hx)).2)
  obtain ⟨x, hx⟩ := hS.nonempty
  have hxW := mem_nhdsSet_iff_forall.mp hW x hx
  have hinside : (W ∩ interior C).Nonempty := by
    apply mem_closure_iff_nhds.mp (hregular.symm ▸ hC.frontier_subset hx) W hxW
  have houtside : (W ∩ Cᶜ).Nonempty := by
    have hxout : x ∈ closure Cᶜ := by
      rw [frontier_eq_closure_inter_closure] at hx
      exact hx.2
    exact mem_closure_iff_nhds.mp hxout W hxW
  rcases hP with hP | hP <;> rcases hQ with hQ | hQ
  · obtain ⟨y, hyW, hyC⟩ := houtside
    have hy : y ∈ P ∪ Q := hcover.symm.subset ⟨hyW, fun hy => hyC (hC.frontier_subset hy)⟩
    exact (hyC (interior_subset (hy.elim (fun hp => hP hp) (fun hq => hQ hq)))).elim
  · exact Or.inl ⟨hP, hQ⟩
  · exact Or.inr ⟨hP, hQ⟩
  · obtain ⟨y, hyW, hyC⟩ := hinside
    have hy : y ∈ P ∪ Q := hcover.symm.subset ⟨hyW, fun hy => hy.2 hyC⟩
    exact (hy.elim (fun hp => hP hp) (fun hq => hQ hq) (interior_subset hyC)).elim

theorem subset_interior_image_of_bicollar_shift {X : Type*} [TopologicalSpace X]
    {C W : Set X} {ρ : X × ℝ → X} {β : ℝ → ℝ} (f : X ≃ₜ X)
    (hW : frontier C ⊆ W) (hbij : BijOn ρ (frontier C ×ˢ Icc (-1 : ℝ) 1) W)
    (hnegative : ρ '' (frontier C ×ˢ Ico (-1 : ℝ) 0) ⊆ interior C)
    (hpositive : ρ '' (frontier C ×ˢ Ioc (0 : ℝ) 1) ⊆ Cᶜ)
    (hβ : StrictMono β) (hβzero : 0 < β 0)
    (hβsurj : SurjOn β (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1))
    (hmove : ∀ x ∈ frontier C, ∀ t ∈ Icc (-1 : ℝ) 1, f (ρ (x, t)) = ρ (x, β t))
    (hfix : EqOn f id Wᶜ) : C ⊆ interior (f '' C) := by
  have himage : f '' interior C ⊆ interior (f '' C) :=
    interior_maximal (image_mono interior_subset) (f.isOpenMap _ isOpen_interior)
  intro y hy
  apply himage
  by_cases hyW : y ∈ W
  · obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hbij.surjOn hyW
    have ht0 : t ≤ 0 := le_of_not_gt fun h =>
      hpositive ⟨(x, t), ⟨hx, h, ht.2⟩, rfl⟩ hy
    obtain ⟨s, hs, hst⟩ := hβsurj ht
    have hs0 : s < 0 := by
      by_contra hnot
      have hle := hβ.monotone (le_of_not_gt hnot)
      linarith
    refine ⟨ρ (x, s), hnegative ⟨(x, s), ⟨hx, hs.1, hs0⟩, rfl⟩, ?_⟩
    rw [hmove x hx s hs, hst]
  · refine ⟨y, ?_, hfix hyW⟩
    by_contra hyI
    exact hyW (hW ⟨subset_closure hy, hyI⟩)

theorem IsPLCellOn.enlargement_of_bicollar_shift
    {X : Type*} [MetricSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    {C B W O : Set X} {ρ : X × ℝ → X} {β : ℝ → ℝ}
    (hC : IsPLCellOn 3 C B) (f : X ≃ₜ X) (hf : IsPL 3 3 f) (hfi : IsPL 3 3 f.symm)
    (hCO : C ⊆ O) (hWO : W ⊆ O) (hW : frontier C ⊆ W)
    (hbij : BijOn ρ (frontier C ×ˢ Icc (-1 : ℝ) 1) W)
    (hnegative : ρ '' (frontier C ×ˢ Ico (-1 : ℝ) 0) ⊆ interior C)
    (hpositive : ρ '' (frontier C ×ˢ Ioc (0 : ℝ) 1) ⊆ Cᶜ)
    (hβ : StrictMono β) (hβzero : 0 < β 0)
    (hβsurj : SurjOn β (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1))
    (hmove : ∀ x ∈ frontier C, ∀ t ∈ Icc (-1 : ℝ) 1, f (ρ (x, t)) = ρ (x, β t))
    (hfix : EqOn f id Wᶜ) :
    IsPLCellOn 3 (f '' C) (frontier (f '' C)) ∧ C ⊆ interior (f '' C) ∧ f '' C ⊆ O := by
  have hfu : IsPLHomeomorphInto 3 f univ := by
    refine ⟨fun x _ => hf x, f.injective.injOn, fun y _ => ⟨f.symm, ?_, ?_⟩⟩
    · rw [image_univ, f.surjective.range_eq]
      exact hfi y
    · exact fun x _ => f.symm_apply_apply x
  have hcell := hC.image (hfu.mono_of_isPLCellOn hC (subset_univ _))
  refine ⟨hcell.boundary_eq_frontier ▸ hcell,
    subset_interior_image_of_bicollar_shift f hW hbij hnegative hpositive hβ hβzero
      hβsurj hmove hfix, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  by_cases hxW : x ∈ W
  · apply hWO
    by_contra hnot
    have heq : f x = x := f.injective (hfix hnot)
    exact hnot (heq.symm ▸ hxW)
  · simpa only [hfix hxW, id_eq] using hCO hx

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CellEnlargements.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SupportedPLPieceConjugate.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem PLPieceIn.exists_supported_conjugate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {W : Set M} (T : PLPieceIn E n M W)
    {τ : E → E} (hτ : IsPLHomeomorphOn τ T.complex.space T.complex.space)
    {K : Set E} (hK : IsCompact K) (hKP : K ⊆ T.complex.space)
    (hKW : T.map '' K ⊆ interior W) (hfix : EqOn τ id (T.complex.space \ K)) :
    ∃ φ : M ≃ₜ M, IsPL n n φ ∧ IsPL n n φ.symm ∧
      (∀ x ∈ T.complex.space, φ (T.map x) = T.map (τ x)) ∧
      EqOn φ id (T.map '' K)ᶜ := by
  classical
  let q := Function.invFunOn T.map T.complex.space
  let σ := Function.invFunOn τ T.complex.space
  let F := T.map ∘ τ ∘ q
  let G := T.map ∘ σ ∘ q
  have hq : MapsTo q W T.complex.space := T.bijOn.surjOn.mapsTo_invFunOn
  have hσ : MapsTo σ T.complex.space T.complex.space := hτ.symm.bijOn.mapsTo
  have hF : IsPLOn n n F W := T.isPLOn_conjugate hτ.isPiecewiseAffineOn hτ.bijOn.mapsTo
  have hG : IsPLOn n n G W := T.isPLOn_conjugate hτ.symm.isPiecewiseAffineOn hσ
  have hFW : MapsTo F W W := T.bijOn.mapsTo.comp (hτ.bijOn.mapsTo.comp hq)
  have hGW : MapsTo G W W := T.bijOn.mapsTo.comp (hσ.comp hq)
  have hGF : LeftInvOn G F W := by
    intro x hx
    dsimp [G, F, q, σ, Function.comp_def]
    rw [T.bijOn.invOn_invFunOn.1 (hτ.bijOn.mapsTo (hq hx)),
      hτ.bijOn.invOn_invFunOn.1 (hq hx), T.bijOn.invOn_invFunOn.2 hx]
  have hFG : LeftInvOn F G W := by
    intro x hx
    dsimp [G, F, q, σ, Function.comp_def]
    rw [T.bijOn.invOn_invFunOn.1 (hσ (hq hx)),
      hτ.bijOn.invOn_invFunOn.2 (hq hx), T.bijOn.invOn_invFunOn.2 hx]
  have hFfix : EqOn F id (W \ T.map '' K) := by
    intro x hx
    have hqK : q x ∉ K := fun h => hx.2 ⟨q x, h, T.bijOn.invOn_invFunOn.2 hx.1⟩
    dsimp [F, Function.comp_def]
    rw [hfix ⟨hq hx.1, hqK⟩]
    exact T.bijOn.invOn_invFunOn.2 hx.1
  obtain ⟨φ, hφ, hφi, hφF, -, hφfix⟩ := exists_supported_isPL_homeomorph_extension
    (hK.image_of_continuousOn (T.continuousOn.mono hKP)).isClosed hKW hF hG hFW hGW
      hGF hFG hFfix
  refine ⟨φ, hφ, hφi, ?_, hφfix⟩
  intro x hx
  rw [hφF (T.bijOn.mapsTo hx)]
  dsimp [F, q, Function.comp_def]
  rw [T.bijOn.invOn_invFunOn.1 hx]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SupportedPLPieceConjugate.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SupportedPLPrismShift.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem PLPieceIn.exists_supported_prism_shift {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {W : Set M} (T : PLPieceIn (E × ℝ) n M W)
    {P : Set E} (hP : IsPolyhedron P) (hTP : T.complex.space = P ×ˢ Icc (-1 : ℝ) 1)
    (hzero : ∀ x ∈ P, T.map (x, 0) ∈ interior W) :
    ∃ (φ : M ≃ₜ M) (β : ℝ → ℝ), IsPL n n φ ∧ IsPL n n φ.symm ∧
      StrictMono β ∧ 0 < β 0 ∧ BijOn β (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) ∧
      (∀ x ∈ P, ∀ t ∈ Icc (-1 : ℝ) 1, φ (T.map (x, t)) = T.map (x, β t)) ∧
      EqOn φ id Wᶜ := by
  have hcont : ContinuousOn T.map (P ×ˢ Icc (-1 : ℝ) 1) := hTP ▸ T.continuousOn
  obtain ⟨a, ha, ha1, hslab⟩ := exists_pos_forall_prod_Icc_mem_of_isCompact
    hP.isCompact hcont isOpen_interior hzero
  let g : E → ℝ := fun _ => a / 4
  let τ := piercingHeightMove g a
  have hg : IsPiecewiseAffineOn g univ :=
    isPiecewiseAffineOn_of_affine (AffineMap.const ℝ E (a / 4)) isOpen_univ
  have hτ : IsPLHomeomorphOn τ T.complex.space T.complex.space := by
    rw [hTP]
    exact isPLHomeomorphOn_piercingHeightMove_self hg ha1 hP
  let K := P ×ˢ Icc (-a) a
  have hKP : K ⊆ T.complex.space := by
    rw [hTP]
    exact prod_mono Subset.rfl (Icc_subset_Icc (by linarith) ha1)
  have hK : IsCompact K := hP.isCompact.prod isCompact_Icc
  have hKW : T.map '' K ⊆ interior W := by
    rintro y ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    exact hslab x hx t ht
  have hfix : EqOn τ id (T.complex.space \ K) := by
    rintro ⟨x, t⟩ ⟨hx, hn⟩
    apply piercingHeightMove_eq_self
    have hxP : x ∈ P := (hTP.subset hx).1
    by_cases hl : t ≤ -a
    · exact Or.inl hl
    · exact Or.inr (le_of_not_gt fun hu => hn ⟨hxP, (lt_of_not_ge hl).le, hu.le⟩)
  obtain ⟨φ, hφ, hφi, hφτ, hφfix⟩ := T.exists_supported_conjugate hτ hK hKP hKW hfix
  let β := fun t => (piercingHeightMove (fun _ : ℝ => a / 4) a (0, t)).2
  have hβ : StrictMono β := piercingHeightMove_strictMono _ _ _
  have hβzero : β 0 = a / 4 := by
    exact congrArg Prod.snd (piercingHeightMove_apply_zero ha.le
      (show |a / 4| ≤ a / 2 by rw [abs_of_pos (by positivity)]; linarith)
        (x := (0 : ℝ)))
  have hβsurj : SurjOn β (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) := by
    intro t ht
    have himage := piercingHeightMove_image_prism (fun _ : ℝ => a / 4) ha1 ({0} : Set ℝ)
    obtain ⟨⟨x, s⟩, ⟨hx, hs⟩, heq⟩ := himage.symm.subset (show (0, t) ∈
      ({0} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 from ⟨rfl, ht⟩)
    have hx0 : x = 0 := hx
    subst x
    exact ⟨s, hs, congrArg Prod.snd heq⟩
  have hβmap : MapsTo β (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) := by
    intro t ht
    have himage := piercingHeightMove_image_prism (fun _ : ℝ => a / 4) ha1 ({0} : Set ℝ)
    exact (himage.subset ⟨(0, t), ⟨rfl, ht⟩, rfl⟩).2
  refine ⟨φ, β, hφ, hφi, hβ, hβzero ▸ (by positivity),
    ⟨hβmap, hβ.injective.injOn, hβsurj⟩, ?_, ?_⟩
  · intro x hx t ht
    exact hφτ (x, t) (hTP.symm.subset ⟨hx, ht⟩)
  · intro x hx
    exact hφfix fun h => hx (interior_subset (hKW h))

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SupportedPLPrismShift.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PLCellEnlargement.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem subset_interior_symm_image_of_bicollar_shift {X : Type*} [TopologicalSpace X]
    {C W : Set X} {ρ : X × ℝ → X} {β : ℝ → ℝ} (f : X ≃ₜ X)
    (hW : frontier C ⊆ W) (hbij : BijOn ρ (frontier C ×ˢ Icc (-1 : ℝ) 1) W)
    (hnegative : ρ '' (frontier C ×ˢ Ico (-1 : ℝ) 0) ⊆ Cᶜ)
    (hpositive : ρ '' (frontier C ×ˢ Ioc (0 : ℝ) 1) ⊆ interior C)
    (hβ : StrictMono β) (hβzero : 0 < β 0)
    (hβmap : MapsTo β (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1))
    (hmove : ∀ x ∈ frontier C, ∀ t ∈ Icc (-1 : ℝ) 1, f (ρ (x, t)) = ρ (x, β t))
    (hfix : EqOn f id Wᶜ) : C ⊆ interior (f.symm '' C) := by
  have himage : f.symm '' interior C ⊆ interior (f.symm '' C) :=
    interior_maximal (image_mono interior_subset) (f.symm.isOpenMap _ isOpen_interior)
  intro y hy
  apply himage
  refine ⟨f y, ?_, f.symm_apply_apply y⟩
  by_cases hyW : y ∈ W
  · obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hbij.surjOn hyW
    have ht0 : 0 ≤ t := le_of_not_gt fun h =>
      hnegative ⟨(x, t), ⟨hx, ht.1, h⟩, rfl⟩ hy
    rw [hmove x hx t ht]
    exact hpositive ⟨(x, β t), ⟨hx, hβzero.trans_le (hβ.monotone ht0),
      (hβmap ht).2⟩, rfl⟩
  · rw [hfix hyW]
    by_contra hyI
    exact hyW (hW ⟨subset_closure hy, hyI⟩)

theorem IsPLCellOn.exists_enlargement {M : Type*} [TopologicalSpace M]
    [TopologicalSpace.MetrizableSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [HasGroupoid M (plGroupoid 3)]
    {C B O : Set M} (hC : IsPLCellOn 3 C B) (hO : IsOpen O) (hCO : C ⊆ O) :
    ∃ D : Set M, IsPLCellOn 3 D (frontier D) ∧ C ⊆ interior D ∧ D ⊆ O := by
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  have hball := hC.isPolyhedralBall
  have hregular := hball.closure_interior
  have hclosed := hC.isCompact.isClosed
  have hS : IsPolyhedralSphere (n := 3) 2 (frontier C) :=
    hC.boundary_eq_frontier ▸ hC.isPolyhedralSphere_boundary
  have hconn : IsConnected (frontier C) := by
    obtain ⟨T, hT⟩ := hS
    rw [← T.piece.bijOn.image_eq]
    exact hT.isConnected.image T.piece.map T.piece.continuousOn
  obtain ⟨T, W, R, η, hWO, hW, hRP, hη, hηzero⟩ :=
    hS.isPolyhedralManifold.exists_bicollar
      hball.isPolyhedralManifoldWithBoundary.isTwoSided_frontier
      (hO.mem_nhdsSet.mpr (hclosed.frontier_subset.trans hCO))
  let q := Function.invFunOn T.piece.map T.piece.complex.space
  have hq : BijOn q (frontier C) T.piece.complex.space :=
    T.piece.bijOn.invOn_invFunOn.symm.bijOn T.piece.bijOn.surjOn.mapsTo_invFunOn
      T.piece.bijOn.mapsTo
  have hqeq (x : frontier C) : q x = (T.piece.homeomorph.symm x : _) := by
    apply T.piece.bijOn.injOn (hq.mapsTo x.2) (T.piece.homeomorph.symm x).2
    exact (T.piece.bijOn.invOn_invFunOn.2 x.2).trans
      (congrArg Subtype.val (T.piece.homeomorph.apply_symm_apply x)).symm
  have hqcont : ContinuousOn q (frontier C) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_subtype_val.comp T.piece.homeomorph.symm.continuous).congr
      fun x => (hqeq x).symm
  let ρ : M × ℝ → M := fun z => R.map (q z.1, z.2)
  have hρ : ContinuousOn ρ (frontier C ×ˢ Icc (-1 : ℝ) 1) := by
    apply R.continuousOn.comp (hqcont.prodMap continuousOn_id)
    intro z hz
    exact hRP.symm.subset ⟨hq.mapsTo hz.1, hz.2⟩
  have hρbij : BijOn ρ (frontier C ×ˢ Icc (-1 : ℝ) 1) W := by
    have hprod := hq.prodMap (bijOn_id (Icc (-1 : ℝ) 1))
    rw [← hRP] at hprod
    exact R.bijOn.comp hprod
  have hzero : ∀ x ∈ frontier C, ρ (x, 0) = x := by
    intro x hx
    have heq := hη ⟨q x, hq.mapsTo hx⟩ ⟨0, by norm_num⟩
    have hqx := T.piece.bijOn.invOn_invFunOn.2 hx
    dsimp [ρ]
    rw [← heq, hηzero]
    exact hqx
  have hRzero : ∀ x ∈ T.piece.complex.space, R.map (x, 0) ∈ interior W := by
    intro x hx
    have heq := (hη ⟨x, hx⟩ ⟨0, by norm_num⟩).symm.trans
      (hηzero ⟨T.piece.map x, T.piece.bijOn.mapsTo hx⟩)
    rw [heq]
    exact (subset_interior_iff_mem_nhdsSet.mpr hW) (T.piece.bijOn.mapsTo hx)
  obtain ⟨φ, β, hφ, hφi, hβ, hβzero, hβbij, hmove, hfix⟩ :=
    R.exists_supported_prism_shift T.piece.isPolyhedron_space hRP hRzero
  have hmoveρ : ∀ x ∈ frontier C, ∀ t ∈ Icc (-1 : ℝ) 1,
      φ (ρ (x, t)) = ρ (x, β t) := fun x hx t ht => hmove (q x) (hq.mapsTo hx) t ht
  have hWC : frontier C ⊆ W := (subset_interior_iff_mem_nhdsSet.mpr hW).trans interior_subset
  rcases bicollar_sides_of_regular_closed hclosed hregular hconn hW hρ hρbij hzero with
    ⟨hneg, hpos⟩ | ⟨hneg, hpos⟩
  · exact ⟨φ '' C, hC.enlargement_of_bicollar_shift φ hφ hφi hCO hWO hWC hρbij
      hneg hpos hβ hβzero hβbij.surjOn hmoveρ hfix⟩
  · have hinside := subset_interior_symm_image_of_bicollar_shift φ hWC hρbij hneg hpos
      hβ hβzero hβbij.mapsTo hmoveρ hfix
    have hφu : IsPLHomeomorphInto 3 φ.symm univ := by
      refine ⟨fun x _ => hφi x, φ.symm.injective.injOn, fun y _ => ⟨φ, ?_, ?_⟩⟩
      · rw [image_univ, φ.symm.surjective.range_eq]
        exact hφ y
      · exact fun x _ => φ.apply_symm_apply x
    have hcell := hC.image (hφu.mono_of_isPLCellOn hC (subset_univ _))
    refine ⟨φ.symm '' C, hcell.boundary_eq_frontier ▸ hcell, hinside, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    by_cases hyW : φ.symm x ∈ W
    · exact hWO hyW
    · have heq : φ.symm x = x := by
        have h := hfix hyW
        simpa only [φ.apply_symm_apply, id_eq] using h.symm
      rw [heq]
      exact hCO hx

theorem exists_locallyFinite_isPLCellOn_enlargements {M ι : Type*} [TopologicalSpace M]
    [TopologicalSpace.MetrizableSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [HasGroupoid M (plGroupoid 3)]
    {C B O : ι → Set M} {U : Set M} (hU : IsOpen U)
    (hC : ∀ i, IsPLCellOn 3 (C i) (B i)) (hCU : ∀ i, C i ⊆ U)
    (hLF : LocallyFinite fun i => (Subtype.val : U → M) ⁻¹' C i)
    (hO : ∀ i, IsOpen (O i)) (hCO : ∀ i, C i ⊆ O i) :
    ∃ D : ι → Set M, (∀ i, IsPLCellOn 3 (D i) (frontier (D i))) ∧
      (∀ i, C i ⊆ interior (D i)) ∧ (∀ i, D i ⊆ U ∩ O i) ∧
      LocallyFinite fun i => (Subtype.val : U → M) ⁻¹' D i := by
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨V, hV, hCV, hVLF⟩ := DifferentialGeometry.Topology.exists_locallyFinite_open_supersets hLF
  have hex (i : ι) : ∃ D : Set M, IsPLCellOn 3 D (frontier D) ∧
      C i ⊆ interior D ∧ D ⊆ (Subtype.val '' V i) ∩ O i := by
    apply (hC i).exists_enlargement ((hU.isOpenMap_subtype_val _ (hV i)).inter (hO i))
    intro x hx
    exact ⟨⟨⟨x, hCU i hx⟩, hCV i hx, rfl⟩, hCO i hx⟩
  choose D hD hCD hDO using hex
  refine ⟨D, hD, hCD, ?_, hVLF.subset ?_⟩
  · intro i x hx
    obtain ⟨⟨y, -, rfl⟩, hyO⟩ := hDO i hx
    exact ⟨y.2, hyO⟩
  · intro i x hx
    obtain ⟨y, hy, heq⟩ := (hDO i hx).1
    exact Subtype.val_injective heq ▸ hy

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PLCellEnlargement.lean ======
