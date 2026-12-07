-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainRimTails.lean, DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainOpenCellCap.lean, DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainOpenCell.lean, DifferentialGeometry/Topology/PiecewiseLinear/PseudoCellBallPair.lean, DifferentialGeometry/Topology/PiecewiseLinear/IsTopologicalSphereImageSplitRim.lean, DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainRimRetraction.lean, DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainRimTubePrism.lean, DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainRim.lean, DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainPseudoCell.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.FreeFaceArc
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Submission.DG.Topology.PiecewiseLinear.AnnularChainRimGenerators
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Submission.DG.Topology.PiecewiseLinear.CircleParametrization
import Submission.DG.Topology.PiecewiseLinear.PseudoCellFlatChart
import Submission.DG.Topology.PiecewiseLinear.BallReplacement
import Submission.DG.Topology.PiecewiseLinear.PseudoCell
import Submission.DG.Topology.FundamentalGroup.Retraction
import Submission.DG.Topology.VanKampen.CellAttachmentFundamentalGroup
import Submission.DG.Topology.PiecewiseLinear.AnnularChainRimPrism
import Submission.DG.Topology.PiecewiseLinear.TubeCenteredPrismCoordinates
import Submission.DG.Topology.PiecewiseLinear.AnnularChainRimTransfer
import Submission.DG.Topology.PiecewiseLinear.NonseparatingPolygonCarrier
import Submission.DG.Topology.PiecewiseLinear.AnnularChainTopology

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainRimTails.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsTube.isCompact_closure_interior_pair
    {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3}
    {C : E3 → Set E3} {D Dbd : Finset E3 → Set E3} {h : E3 → E3}
    (ht : IsTube K N C D Dbd h N') {u v : E3}
    (hu : u ∈ K.vertices) (hv : v ∈ K.vertices) :
    IsCompact (closure (interior (h '' C u ∪ h '' C v))) := by
  have hCu := (ht.dualBall u hu).isPolyhedron.isCompact.image_of_continuousOn
    (ht.continuousOn.mono (ht.dualCell_subset hu))
  have hCv := (ht.dualBall v hv).isPolyhedron.isCompact.image_of_continuousOn
    (ht.continuousOn.mono (ht.dualCell_subset hv))
  have hpair := hCu.union hCv
  exact hpair.of_isClosed_subset isClosed_closure
    (closure_minimal interior_subset hpair.isClosed)

variable {φ : E3 → E3} {Pt : ℤ → E3}
  {Dp Dpint J A S T S'' T'' : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' : E3}

theorem IsCanonicalTower.iInter_closure_upper_eq
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') :
    (⋂ m : ℤ, closure (⋃ i, ⋃ (_ : m ≤ i), φ '' S i)) = Dbdimg := by
  apply Subset.antisymm
  · intro x hx
    by_contra hxrim
    have hmem (m : ℤ) : x ∈ ⋃ i, ⋃ (_ : m ≤ i), φ '' S i := by
      have hm := mem_iInter.mp hx m
      rw [htw.closureUpper] at hm
      exact hm.resolve_right hxrim
    obtain ⟨i, -, hxi⟩ := mem_iUnion₂.mp (hmem 0)
    obtain ⟨j, hij, hxj⟩ := mem_iUnion₂.mp (hmem (i + 2))
    exact Set.disjoint_left.mp (htw.apart i j (by
      have h := neg_le_abs (i - j)
      omega)) hxi hxj
  · intro x hx
    apply mem_iInter.mpr
    intro m
    rw [htw.closureUpper]
    exact Or.inr hx

theorem IsCanonicalTower.iInter_closure_lower_eq
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P') :
    (⋂ m : ℤ, closure (⋃ i, ⋃ (_ : i ≤ m), φ '' S i)) = {P'} := by
  apply Subset.antisymm
  · intro x hx
    by_contra hxcenter
    have hmem (m : ℤ) : x ∈ ⋃ i, ⋃ (_ : i ≤ m), φ '' S i := by
      have hm := mem_iInter.mp hx m
      rw [htw.closureLower] at hm
      exact hm.resolve_right hxcenter
    obtain ⟨i, -, hxi⟩ := mem_iUnion₂.mp (hmem 0)
    obtain ⟨j, hji, hxj⟩ := mem_iUnion₂.mp (hmem (i - 2))
    exact Set.disjoint_left.mp (htw.apart i j (by
      have h := le_abs_self (i - j)
      omega)) hxi hxj
  · intro x hx
    apply mem_iInter.mpr
    intro m
    rw [htw.closureLower]
    exact Or.inr hx

theorem IsCanonicalTower.exists_upper_tail_subset
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (hI : IsCompact (closure I)) {U : Set E3} (hU : IsOpen U) (hrim : Dbdimg ⊆ U) :
    ∃ m : ℤ, ∀ i, m ≤ i → φ '' S i ⊆ U := by
  have hempty : (closure I \ U) ∩
      (⋂ m : ℤ, closure (⋃ i, ⋃ (_ : m ≤ i), φ '' S i)) = ∅ := by
    rw [htw.iInter_closure_upper_eq]
    exact eq_empty_iff_forall_notMem.mpr fun x hx => hx.1.2 (hrim hx.2)
  have hdir : Directed (· ⊇ ·)
      (fun m : ℤ => closure (⋃ i, ⋃ (_ : m ≤ i), φ '' S i)) := by
    intro m n
    refine ⟨max m n, closure_mono ?_, closure_mono ?_⟩
    · exact iUnion₂_mono' fun i hi => ⟨i, (le_max_left m n).trans hi, subset_rfl⟩
    · exact iUnion₂_mono' fun i hi => ⟨i, (le_max_right m n).trans hi, subset_rfl⟩
  obtain ⟨m, hm⟩ := (hI.inter_right hU.isClosed_compl).elim_directed_family_closed
    (fun m : ℤ => closure (⋃ i, ⋃ (_ : m ≤ i), φ '' S i))
    (fun _ => isClosed_closure) (Set.disjoint_iff_inter_eq_empty.mpr hempty) hdir
  refine ⟨m, fun i hi x hx => ?_⟩
  by_contra hxU
  have hxmem : x ∈ (closure I \ U) ∩ closure (⋃ j, ⋃ (_ : m ≤ j), φ '' S j) :=
    ⟨⟨subset_closure (htw.subsetInterior i hx), hxU⟩,
      subset_closure (mem_iUnion₂.mpr ⟨i, hi, hx⟩)⟩
  exact Set.disjoint_left.mp hm hxmem.1 hxmem.2

theorem IsCanonicalTower.exists_lower_tail_subset
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (hI : IsCompact (closure I)) {U : Set E3} (hU : IsOpen U) (hP : P' ∈ U) :
    ∃ m : ℤ, ∀ i, i ≤ m → φ '' S i ⊆ U := by
  have hempty : (closure I \ U) ∩
      (⋂ m : ℤ, closure (⋃ i, ⋃ (_ : i ≤ m), φ '' S i)) = ∅ := by
    rw [htw.iInter_closure_lower_eq]
    exact eq_empty_iff_forall_notMem.mpr fun x hx =>
      hx.1.2 (mem_singleton_iff.mp hx.2 ▸ hP)
  have hdir : Directed (· ⊇ ·)
      (fun m : ℤ => closure (⋃ i, ⋃ (_ : i ≤ m), φ '' S i)) := by
    intro m n
    refine ⟨min m n, closure_mono ?_, closure_mono ?_⟩
    · exact iUnion₂_mono' fun i hi => ⟨i, hi.trans (min_le_left m n), subset_rfl⟩
    · exact iUnion₂_mono' fun i hi => ⟨i, hi.trans (min_le_right m n), subset_rfl⟩
  obtain ⟨m, hm⟩ := (hI.inter_right hU.isClosed_compl).elim_directed_family_closed
    (fun m : ℤ => closure (⋃ i, ⋃ (_ : i ≤ m), φ '' S i))
    (fun _ => isClosed_closure) (Set.disjoint_iff_inter_eq_empty.mpr hempty) hdir
  refine ⟨m, fun i hi x hx => ?_⟩
  by_contra hxU
  have hxmem : x ∈ (closure I \ U) ∩ closure (⋃ j, ⋃ (_ : j ≤ m), φ '' S j) :=
    ⟨⟨subset_closure (htw.subsetInterior i hx), hxU⟩,
      subset_closure (mem_iUnion₂.mpr ⟨i, hi, hx⟩)⟩
  exact Set.disjoint_left.mp hm hxmem.1 hxmem.2

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainRimTails.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainOpenCellCap.lean ======
section


open Set Topology Filter

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E R X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace R] [TopologicalSpace X] [T2Space X]

theorem nonempty_homeomorph_of_cylinder_ends
    {U : Set X} {P : X} (c : (R × ℝ) ≃ₜ U)
    (a : Metric.sphere (0 : E) 1 ≃ₜ R) (hP : P ∉ U)
    (hlower : ∀ V : Set X, IsOpen V → P ∈ V →
      ∃ b : ℝ, ∀ z : R × ℝ, z.2 ≤ b → (c z : X) ∈ V)
    (hupper : ∀ b : ℝ,
      P ∉ closure ((fun z => (c z : X)) '' (univ ×ˢ Ici b))) :
    Nonempty (E ≃ₜ ↥(U ∪ {P})) := by
  classical
  let r : ({0}ᶜ : Set E) ≃ₜ (R × ℝ) :=
    (homeomorphUnitSphereProd E).trans (a.prodCongr Real.expOrderIso.toHomeomorph.symm)
  have hr (x : ({0}ᶜ : Set E)) : (r x).2 = Real.log ‖(x : E)‖ := by
    change Real.expOrderIso.symm ((homeomorphUnitSphereProd E x).2) = _
    rw [Real.log_of_pos (norm_pos_iff.mpr x.property)]
    congr 1
    apply Subtype.ext
    exact homeomorphUnitSphereProd_apply_snd_coe E x
  let F : E → X := fun x => if hx : x = 0 then P else c (r ⟨x, hx⟩)
  have hF₀ : F 0 = P := dite_eq_left rfl
  have hF (x : ({0}ᶜ : Set E)) : F x = c (r x) := by
    exact dite_eq_right (show (x : E) ≠ 0 from x.property)
  have hFU (x : E) : F x ∈ U ∪ {P} := by
    by_cases hx : x = 0
    · subst x
      exact Or.inr hF₀
    · apply Or.inl
      rw [hF ⟨x, hx⟩]
      exact (c (r ⟨x, hx⟩)).property
  let f : E → ↥(U ∪ {P}) := fun x => ⟨F x, hFU x⟩
  let j : U → ↥(U ∪ {P}) := Set.inclusion subset_union_left
  have hf (x : ({0}ᶜ : Set E)) : f x = j (c (r x)) := Subtype.ext (hF x)
  have hfinj : Function.Injective f := by
    intro x y hxy
    have heq : F x = F y := congrArg Subtype.val hxy
    by_cases hx : x = 0
    · subst x
      by_contra hy
      have hy' : y ≠ 0 := Ne.symm hy
      have hyU : F y ∈ U := by
        rw [hF ⟨y, hy'⟩]
        exact (c (r ⟨y, hy'⟩)).property
      exact hP ((heq.symm.trans hF₀) ▸ hyU)
    · by_cases hy : y = 0
      · subst y
        have hxU : F x ∈ U := by
          rw [hF ⟨x, hx⟩]
          exact (c (r ⟨x, hx⟩)).property
        exact False.elim (hP ((heq.trans hF₀) ▸ hxU))
      · have hc : c (r ⟨x, hx⟩) = c (r ⟨y, hy⟩) := by
          apply Subtype.ext
          exact (hF ⟨x, hx⟩).symm.trans (heq.trans (hF ⟨y, hy⟩))
        exact congrArg Subtype.val (r.injective (c.injective hc))
  have hfsurj : Function.Surjective f := by
    intro y
    rcases y.property with hy | hy
    · refine ⟨(r.symm (c.symm ⟨y, hy⟩) : E), ?_⟩
      rw [hf, r.apply_symm_apply, c.apply_symm_apply]
    · refine ⟨0, Subtype.ext ?_⟩
      exact hF₀.trans (mem_singleton_iff.mp hy).symm
  let e : E ≃ ↥(U ∪ {P}) := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
  have hFcont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst x
      rw [continuousAt_def, hF₀]
      intro V hV
      obtain ⟨V', hV'V, hV'open, hPV'⟩ := mem_nhds_iff.mp hV
      obtain ⟨b, hb⟩ := hlower V' hV'open hPV'
      apply Filter.mem_of_superset (Metric.ball_mem_nhds (0 : E) (Real.exp_pos b))
      intro y hy
      by_cases hy₀ : y = 0
      · subst y
        exact hV'V (hF₀ ▸ hPV')
      · apply hV'V
        rw [hF ⟨y, hy₀⟩]
        apply hb
        rw [hr, Real.log_le_iff_le_exp (norm_pos_iff.mpr hy₀)]
        exact (by simpa only [Metric.mem_ball, dist_zero_right] using hy :
          ‖y‖ < Real.exp b).le
    · have hc : Continuous (F ∘ (Subtype.val : ({0}ᶜ : Set E) → E)) := by
        have heq : F ∘ (Subtype.val : ({0}ᶜ : Set E) → E) =
            fun z => (c (r z) : X) := funext hF
        rw [heq]
        exact continuous_subtype_val.comp (c.continuous.comp r.continuous)
      exact isOpen_compl_singleton.isOpenEmbedding_subtypeVal.continuousAt_iff.mp
        (hc.continuousAt (x := ⟨x, hx⟩))
  have hecont : Continuous e := hFcont.subtype_mk _
  have hjopen : IsOpenEmbedding j := by
    refine ⟨IsEmbedding.inclusion subset_union_left, ?_⟩
    have hrange : range j = (Subtype.val : ↥(U ∪ {P}) → X) ⁻¹' {P}ᶜ := by
      ext y
      constructor
      · rintro ⟨z, rfl⟩ hy
        exact hP (mem_singleton_iff.mp hy ▸ z.property)
      · intro hy
        have hyU : (y : X) ∈ U := y.property.resolve_right hy
        exact ⟨⟨y, hyU⟩, rfl⟩
    rw [hrange]
    exact isOpen_compl_singleton.preimage continuous_subtype_val
  have hinv (y : U) : e.symm (j y) = (r.symm (c.symm y) : E) := by
    apply e.symm_apply_eq.mpr
    symm
    change f _ = j y
    rw [hf, r.apply_symm_apply, c.apply_symm_apply]
  have hinv₀ : e.symm (f 0) = 0 := e.symm_apply_apply 0
  have hinvcont : Continuous e.symm := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : (y : X) = P
    · have hy₀ : y = f 0 := Subtype.ext (hy.trans hF₀.symm)
      subst y
      rw [ContinuousAt, hinv₀, Metric.tendsto_nhds]
      intro ε hε
      let V : Set X := (closure ((fun z => (c z : X)) '' (univ ×ˢ Ici (Real.log ε))))ᶜ
      have hV : V ∈ 𝓝 P := isOpen_compl_iff.mpr isClosed_closure |>.mem_nhds
        (hupper (Real.log ε))
      have hpre : (Subtype.val : ↥(U ∪ {P}) → X) ⁻¹' V ∈ 𝓝 (f 0) := by
        apply continuous_subtype_val.continuousAt
        simpa only [f, Subtype.coe_mk, hF₀] using hV
      filter_upwards [hpre] with y hyV
      rw [dist_zero_right]
      by_contra hn
      have hxnorm : ε ≤ ‖e.symm y‖ := not_lt.mp hn
      have hx : e.symm y ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (hε.trans_le hxnorm))
      have hheight : Real.log ε ≤ (r ⟨e.symm y, hx⟩).2 := by
        rw [hr, Real.log_le_log_iff hε (norm_pos_iff.mpr hx)]
        exact hxnorm
      apply hyV
      apply subset_closure
      refine ⟨r ⟨e.symm y, hx⟩, ⟨mem_univ _, hheight⟩, ?_⟩
      have h := congrArg Subtype.val (e.apply_symm_apply y)
      exact (hF ⟨e.symm y, hx⟩).symm.trans h
    · have hyU : (y : X) ∈ U := y.property.resolve_right hy
      have hc : Continuous (e.symm ∘ j) := by
        have heq : e.symm ∘ j = fun z => (r.symm (c.symm z) : E) := funext hinv
        rw [heq]
        exact continuous_subtype_val.comp (r.symm.continuous.comp c.symm.continuous)
      exact hjopen.continuousAt_iff.mp (hc.continuousAt (x := ⟨y, hyU⟩))
  exact ⟨⟨e, hecont, hinvcont⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainOpenCellCap.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainOpenCell.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {φ : E3 → E3} {Pt : ℤ → E3}
  {Dp Dpint J A S T S'' T'' H B Jlo Jhi : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' : E3}

theorem IsAnnularChain.locallyFinite_annuli
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (hch : IsAnnularChain H B Jlo Jhi (fun i => φ '' S i) S'' T'' P') :
    LocallyFinite (fun i =>
      (Subtype.val : (⋃ j, H j ∪ B j) → E3) ⁻¹' (H i ∪ B i)) := by
  intro x
  have hxI : (x : E3) ∈ I := hch.annularChain_subset_interior htw (Or.inl x.property)
  have hxP : (x : E3) ≠ P' := by
    intro heq
    obtain ⟨i, hi⟩ := mem_iUnion.mp x.property
    exact hch.centerNotMem i (heq ▸ hi)
  obtain ⟨U, hU, hF⟩ := htw.locallyFinite x hxI hxP
  let F : Set ℤ := {j | ((φ '' S j) ∩ U).Nonempty}
  have hfinite (k : ℤ) : {i : ℤ | 2 * i + k ∈ F}.Finite := by
    change ((fun i : ℤ => 2 * i + k) ⁻¹' F).Finite
    apply Set.Finite.preimage (s := F) ?_ hF
    intro i _ j _ hij
    dsimp at hij
    omega
  let L : Set ℤ := {i | 2 * i ∈ F} ∪
    {i | 2 * i + 1 ∈ F} ∪ {i | 2 * i + 2 ∈ F}
  have hL : L.Finite := by
    have h₀ : {i : ℤ | 2 * i ∈ F}.Finite := by simpa using hfinite 0
    exact (h₀.union (hfinite 1)).union (hfinite 2)
  refine ⟨Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt hU, hL.subset ?_⟩
  rintro i ⟨y, hy, hyU⟩
  rcases hy with hyH | hyB
  · exact Or.inl (Or.inl ⟨y, hch.halfSubsetTorus i hyH, hyU⟩)
  · rcases hch.bridgeSubset i hyB with (h₀ | h₁) | h₂
    · exact Or.inl (Or.inl ⟨y, h₀, hyU⟩)
    · exact Or.inl (Or.inr ⟨y, h₁, hyU⟩)
    · exact Or.inr ⟨y, h₂, hyU⟩

theorem IsAnnularChain.exists_cylinder_homeomorph
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (hch : IsAnnularChain H B Jlo Jhi (fun i => φ '' S i) S'' T'' P') :
    ∃ c : (stdSimplexBoundary 2 × ℝ) ≃ₜ (⋃ i, H i ∪ B i),
      ∀ i : ℤ, (fun p => (c p : E3)) '' (univ ×ˢ Icc (i : ℝ) ((i : ℝ) + 1)) =
        H i ∪ B i := by
  classical
  have hcompact : IsCompact (stdSimplexBoundary 2) := by
    have hc : IsClosed (⋃ i : Fin 3, {x : Fin 3 → ℝ | x i = 0}) :=
      isClosed_iUnion_of_finite fun i => isClosed_eq (continuous_apply i) continuous_const
    convert (Convexity.StdSimplex.isCompact_coordinateSet ℝ (Fin 3)).inter_right hc using 1
    ext x
    simp [stdSimplexBoundary]
  let : CompactSpace (stdSimplexBoundary 2) := isCompact_iff_compactSpace.mp hcompact
  have ha (i : ℤ) : IsPLAnnulusWithEnds (H i ∪ B i) (Jhi (i - 1)) (Jhi i) :=
    (hch.half i).union (hch.bridge i) (hch.halfInterBridge i)
  choose e he₀ he₁ using fun i => (ha i).exists_homeomorph
  have hseam₀ (i : ℤ) : range (fun x => (e i (x, 1) : E3)) =
      range (fun x => (e (i + 1) (x, 0) : E3)) := by
    rw [he₁, he₀]
    congr 1
    omega
  obtain ⟨e', hseam, hrange⟩ := exists_compatible_annulus_homeomorphs e hseam₀
  have hinter (i : ℤ) : (H i ∪ B i) ∩ (H (i + 1) ∪ B (i + 1)) = Jhi i := by
    ext x
    constructor
    · rintro ⟨hH | hB, hH' | hB'⟩
      · exact False.elim (Set.disjoint_left.mp (hch.halfDisjoint i (i + 1) (by omega))
          hH hH')
      · exact False.elim (Set.disjoint_left.mp
          (hch.halfBridgeDisjoint i (i + 1) (by omega) (by omega)) hH hB')
      · exact hch.bridgeInterHalf i ▸ ⟨hB, hH'⟩
      · exact False.elim (Set.disjoint_left.mp (hch.bridgeDisjoint i (i + 1) (by omega))
          hB hB')
    · intro hx
      have hx' : x ∈ B i ∩ H (i + 1) := (hch.bridgeInterHalf i).symm ▸ hx
      exact ⟨Or.inr hx'.1, Or.inl hx'.2⟩
  have hdisj (i j : ℤ) (hij : 2 ≤ |i - j|) :
      Disjoint (H i ∪ B i) (H j ∪ B j) := by
    rw [le_abs] at hij
    apply Set.disjoint_left.mpr
    rintro x (hx | hx) (hy | hy)
    · exact Set.disjoint_left.mp (hch.halfDisjoint i j (by omega)) hx hy
    · exact Set.disjoint_left.mp (hch.halfBridgeDisjoint i j (by omega) (by omega)) hx hy
    · exact Set.disjoint_left.mp (hch.halfBridgeDisjoint j i (by omega) (by omega)) hy hx
    · exact Set.disjoint_left.mp (hch.bridgeDisjoint i j (by omega)) hx hy
  obtain ⟨c, hc⟩ := exists_annulus_chain_cylinder_homeomorph e' hseam
    (fun i => (hinter i).trans ((hrange i 1).trans (he₁ i)).symm) hdisj
    (hch.locallyFinite_annuli htw)
  refine ⟨c, fun i => ?_⟩
  ext y
  constructor
  · rintro ⟨⟨x, t⟩, ⟨_, ht⟩, rfl⟩
    let s : unitInterval := ⟨t - i, by constructor <;> linarith [ht.1, ht.2]⟩
    have ht' : t = (i : ℝ) + s := by dsimp [s]; ring
    change (c (x, t) : E3) ∈ H i ∪ B i
    rw [ht', hc]
    exact (e' i (x, s)).property
  · intro hy
    obtain ⟨⟨x, s⟩, hs⟩ := (e' i).surjective ⟨y, hy⟩
    refine ⟨(x, (i : ℝ) + s), ⟨mem_univ _, ?_⟩,
      (hc i x s).trans (congrArg Subtype.val hs)⟩
    constructor <;> linarith [s.property.1, s.property.2]

theorem IsAnnularChain.exists_lower_annuli_subset
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (hch : IsAnnularChain H B Jlo Jhi (fun i => φ '' S i) S'' T'' P')
    (hI : IsCompact (closure I)) {V : Set E3} (hV : IsOpen V) (hP : P' ∈ V) :
    ∃ m : ℤ, ∀ i, i ≤ m → H i ∪ B i ⊆ V := by
  obtain ⟨n, hn⟩ := htw.exists_lower_tail_subset hI hV hP
  refine ⟨min 0 (n - 2), fun i hi x hx => ?_⟩
  have hi₀ : i ≤ 0 := hi.trans (min_le_left _ _)
  have hin : i ≤ n - 2 := hi.trans (min_le_right _ _)
  rcases hx with hx | hx
  · exact hn (2 * i) (by omega) (hch.halfSubsetTorus i hx)
  · rcases hch.bridgeSubset i hx with (h₀ | h₁) | h₂
    · exact hn (2 * i) (by omega) h₀
    · exact hn (2 * i + 1) (by omega) h₁
    · exact hn (2 * i + 2) (by omega) h₂

theorem IsAnnularChain.notMem_closure_upper_annuli
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (hch : IsAnnularChain H B Jlo Jhi (fun i => φ '' S i) S'' T'' P')
    (hP : P' ∉ Dbdimg) (m : ℤ) :
    P' ∉ closure (⋃ i, ⋃ (_ : m ≤ i), H i ∪ B i) := by
  have hn : ∃ n : ℤ, P' ∉ closure (⋃ i, ⋃ (_ : n ≤ i), φ '' S i) := by
    by_contra hn
    push Not at hn
    exact hP (htw.iInter_closure_upper_eq ▸ mem_iInter.mpr hn)
  obtain ⟨n, hn⟩ := hn
  let k : ℤ := max 0 n
  let F : Set E3 := ⋃ i ∈ Icc m k, H i ∪ B i
  have hFclosed : IsClosed F := (finite_Icc m k).isClosed_biUnion fun i _ =>
    (hch.half_isPolyhedron i).isClosed.union (hch.bridge_isPolyhedron i).isClosed
  have hPF : P' ∉ F := by
    intro hp
    obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp hp
    exact hch.centerNotMem i hi
  have hsub : (⋃ i, ⋃ (_ : m ≤ i), H i ∪ B i) ⊆
      F ∪ closure (⋃ i, ⋃ (_ : n ≤ i), φ '' S i) := by
    intro x hx
    obtain ⟨i, hmi, hi⟩ := mem_iUnion₂.mp hx
    by_cases hik : i ≤ k
    · exact Or.inl (mem_iUnion₂.mpr ⟨i, ⟨hmi, hik⟩, hi⟩)
    · have hi₀ : 0 ≤ i := (le_max_left 0 n).trans (not_le.mp hik).le
      have hni : n ≤ i := (le_max_right 0 n).trans (not_le.mp hik).le
      apply Or.inr
      apply subset_closure
      rcases hi with hi | hi
      · exact mem_iUnion₂.mpr ⟨2 * i, by omega, hch.halfSubsetTorus i hi⟩
      · rcases hch.bridgeSubset i hi with (h₀ | h₁) | h₂
        · exact mem_iUnion₂.mpr ⟨2 * i, by omega, h₀⟩
        · exact mem_iUnion₂.mpr ⟨2 * i + 1, by omega, h₁⟩
        · exact mem_iUnion₂.mpr ⟨2 * i + 2, by omega, h₂⟩
  intro hp
  exact (closure_minimal hsub (hFclosed.union isClosed_closure) hp).elim hPF hn

theorem IsAnnularChain.isOpenTopologicalCell
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (hch : IsAnnularChain H B Jlo Jhi (fun i => φ '' S i) S'' T'' P')
    (hI : IsCompact (closure I)) (hP : P' ∉ Dbdimg) :
    IsOpenTopologicalCell 2 (annularChain H B P') := by
  classical
  obtain ⟨c, hc⟩ := hch.exists_cylinder_homeomorph htw
  obtain ⟨J₀, ρ, hJ₀, _, _, _⟩ := hch.half 0
  obtain ⟨a₀⟩ := nonempty_homeomorph_loopCircle_of_isPLSphere_one hJ₀
  obtain ⟨q, hq⟩ := hJ₀
  let b : loopCircle ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).trans
      (Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by
        change z ∈ Metric.sphere (0 : ℂ) 1 ↔
          Complex.orthonormalBasisOneI.repr z ∈ Metric.sphere 0 1
        rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm,
          Complex.orthonormalBasisOneI.repr.norm_map])
  let a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ stdSimplexBoundary 2 :=
    b.symm.trans (a₀.trans hq.homeomorph.symm)
  have hPc : P' ∉ ⋃ i, H i ∪ B i := by
    intro hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    exact hch.centerNotMem i hi
  have hband (z : stdSimplexBoundary 2 × ℝ) :
      (c z : E3) ∈ H ⌊z.2⌋ ∪ B ⌊z.2⌋ := by
    apply (hc ⌊z.2⌋).subset
    exact mem_image_of_mem _ ⟨mem_univ _, Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  have hlower : ∀ V : Set E3, IsOpen V → P' ∈ V →
      ∃ b : ℝ, ∀ z : stdSimplexBoundary 2 × ℝ, z.2 ≤ b → (c z : E3) ∈ V := by
    intro V hV hPV
    obtain ⟨m, hm⟩ := hch.exists_lower_annuli_subset htw hI hV hPV
    refine ⟨m, fun z hz => hm ⌊z.2⌋ ?_ (hband z)⟩
    exact_mod_cast (Int.floor_le z.2).trans hz
  have hupper : ∀ b : ℝ,
      P' ∉ closure ((fun z => (c z : E3)) '' (univ ×ˢ Ici b)) := by
    intro b hp
    apply hch.notMem_closure_upper_annuli htw hP ⌊b⌋
    apply closure_mono ?_ hp
    rintro y ⟨z, hz, rfl⟩
    exact mem_iUnion₂.mpr ⟨⌊z.2⌋, Int.floor_mono hz.2, hband z⟩
  obtain ⟨e⟩ := nonempty_homeomorph_of_cylinder_ends c a hPc hlower hupper
  exact ⟨e.symm.trans Homeomorph.unitBall⟩

theorem IsTube.image_centroid_notMem_image_splitRim
    {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3}
    {C : E3 → Set E3} {D Dbd : Finset E3 → Set E3} {h : E3 → E3}
    (ht : IsTube K N C D Dbd h N') {e : Finset E3}
    (he : e ∈ K.faces) (hcard : e.card = 2) :
    h (e.centroid ℝ id) ∉ h '' Dbd e := by
  have hc : e.centroid ℝ id ∈ D e ∩ K.space := by
    rw [ht.splitMidpoint he hcard]
    exact mem_singleton _
  have hcN : e.centroid ℝ id ∈ interior N :=
    (subset_interior_iff_mem_nhdsSet.mpr ht.isNeighborhood) hc.2
  rintro ⟨x, hx, heq⟩
  have hxfr : x ∈ frontier N := ((ht.splitProper e he hcard).symm.subset hx).2
  have hxc : x = e.centroid ℝ id := ht.injOn
    (ht.isClosed.closure_eq ▸ frontier_subset_closure hxfr) (interior_subset hcN) heq
  exact disjoint_left.mp disjoint_interior_frontier hcN (hxc ▸ hxfr)

theorem IsTube.isOpenTopologicalCell_annularChain
    {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3}
    {C : E3 → Set E3} {D Dbd : Finset E3 → Set E3} {h : E3 → E3} {u v : E3}
    (ht : IsTube K N C D Dbd h N') (hu : u ∈ K.vertices)
    (hv : v ∈ K.vertices) (huv : u ≠ v)
    (he : ({u, v} : Finset E3) ∈ K.faces)
    (hP' : P' = h (({u, v} : Finset E3).centroid ℝ id))
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T''
      (h '' D {u, v}) (h '' Dbd {u, v}) W (interior (h '' C u ∪ h '' C v)) P')
    (hch : IsAnnularChain H B Jlo Jhi (fun i => φ '' S i) S'' T'' P') :
    IsOpenTopologicalCell 2 (annularChain H B P') := by
  apply hch.isOpenTopologicalCell htw (ht.isCompact_closure_interior_pair hu hv)
  rw [hP']
  exact ht.image_centroid_notMem_image_splitRim he (Finset.card_pair huv)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainOpenCell.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PseudoCellBallPair.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsPseudoCell.exists_isPLBall_neighborhood_pair {Ec Eint Ebd : Set E3} {P : E3}
    (hpc : IsPseudoCell Ec Eint Ebd P) {x : E3} (hx : x ∈ Eint \ {P}) {O : Set E3}
    (hO : O ∈ 𝓝 x) :
    ∃ Q₁ Q₂ DQ : Set E3, IsPLBall 3 Q₁ ∧ IsPLBall 3 Q₂ ∧ Q₁ ∩ Q₂ = DQ ∧
      IsPLBall 2 DQ ∧ DQ ⊆ Eint \ {P} ∧ Q₁ ∪ Q₂ ∈ 𝓝 x ∧ Q₁ ∪ Q₂ ⊆ O ∧
      (Q₁ ∪ Q₂) ∩ Ec = DQ := by
  let _ : DecidableEq E3 := fun a b => Classical.propDecidable (a = b)
  obtain ⟨L, hLfin, hL, hag⟩ := exists_isCombinatorialManifoldWithBoundary_two_eventually_mem_iff
    (ι := Unit) {()} (M := fun _ => Eint) (Cc := fun _ => {x}) (P := fun _ => P)
    (fun _ _ => hpc.isOpenCell) (fun _ _ => hpc.regular)
    (fun i _ j _ hij => (hij (Subsingleton.elim i j)).elim)
    (fun _ _ => isCompact_singleton) (fun _ _ => singleton_subset_iff.mpr hx)
  have : Finite L.faces := hLfin.to_subtype
  have hagx : ∀ᶠ y in 𝓝 x, y ∈ L.space ↔ y ∈ Eint :=
    hag () (Finset.mem_singleton_self _) x (mem_singleton x)
  have hxL : x ∈ L.space := hagx.self_of_nhds.mpr hx.1
  have hxB : x ∉ (boundaryComplex 2 L).space := by
    intro hxB
    obtain ⟨R, hRL, hRfin, hxR⟩ := exists_isSubdivision_singleton_mem L hxL
    have : Finite R.faces := hRfin.to_subtype
    obtain ⟨ψ⟩ := hpc.isOpenCell
    have hsph := isPLSphere_one_geometricLink_of_homeomorph R Metric.isOpen_ball ψ hxR
      (by rw [hRL.space_eq]; exact hagx)
    have hball := (isPLBall_geometricLink_iff_mem_boundaryComplex_of_isSubdivision (n := 1)
      L R hL hRL hxR).mpr hxB
    exact hball.not_isPLSphere hsph
  obtain ⟨W₀, hW₀p, hW₀, hxW₀⟩ := eventually_nhds_iff.mp hagx
  have hbdc : IsClosed Ebd := by
    obtain ⟨φ⟩ := hpc.isSphere
    exact (isCompact_iff_compactSpace.mpr φ.symm.compactSpace).isClosed
  have hxbd : x ∉ Ebd := fun h => Set.disjoint_left.mp hpc.disjointRim hx.1 h
  have hdim : Module.finrank ℝ E3 = 3 := by simp
  obtain ⟨T, hT, hTcard, hLT⟩ := exists_affineIndependent_openSimplex_superset 3 hdim
    (isPolyhedron_space L).isCompact.isBounded
  let K := simplexComplex T hT
  let _ : Finite K.faces := (simplexComplex_faces_finite T hT).to_subtype
  have hKspace : K.space = convexHull ℝ (T : Set E3) :=
    simplexComplex_space T hT (Finset.card_pos.mp (by omega))
  have hKball : IsPLBall 3 K.space := hKspace.symm ▸
    isPLBall_convexHull_of_affineIndependent T hT hTcard
  have hK := hKball.isCombinatorialManifoldWithBoundary
  have hint : interior K.space = openSimplex T := by
    rw [hKspace, interior_convexHull_eq_openSimplex hT (by omega)]
  have hLint : L.space ⊆ interior K.space := hLT.trans hint.symm.subset
  have hxKB : x ∉ (boundaryComplex 3 K).space := by
    rw [← frontier_space_eq_boundaryComplex_space_of_finrank hdim K hK]
    exact fun h => h.2 (hLint hxL)
  have hU : O ∩ W₀ ∩ Ebdᶜ ∩ ({P} : Set E3)ᶜ ∈ 𝓝[K.space] x :=
    mem_nhdsWithin_of_mem_nhds (Filter.inter_mem
      (Filter.inter_mem (Filter.inter_mem hO (hW₀.mem_nhds hxW₀))
        (hbdc.isOpen_compl.mem_nhds hxbd))
      (isClosed_singleton.isOpen_compl.mem_nhds hx.2))
  obtain ⟨C, -, hCsub, hCnhds, hDQ, a, -, b, -, -, -, hQa, hQb, hQab, hQint⟩ :=
    exists_isPLBall_neighborhood_pair_sdiff_of_isCombinatorialManifoldWithBoundary hK hL
      (hLint.trans interior_subset) ⟨hxL, hxB⟩ hxKB hU
  rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp (hLint hxL))] at hCnhds
  refine ⟨closure (connectedComponentIn (C \ L.space) a),
    closure (connectedComponentIn (C \ L.space) b), C ∩ L.space,
    hQa, hQb, hQint, hDQ, ?_, hQab.symm ▸ hCnhds, ?_, ?_⟩
  · intro y hy
    exact ⟨(hW₀p y (hCsub hy.1).2.1.1.2).mp hy.2, (hCsub hy.1).2.2⟩
  · rw [hQab]
    exact fun y hy => (hCsub hy).2.1.1.1
  · rw [hQab]
    ext y
    constructor
    · intro hy
      refine ⟨hy.1, (hW₀p y (hCsub hy.1).2.1.1.2).mpr ?_⟩
      rw [hpc.carrierEq] at hy
      exact hy.2.resolve_right (hCsub hy.1).2.1.2
    · intro hy
      exact ⟨hy.1, hpc.carrierEq.symm ▸
        Or.inl ((hW₀p y (hCsub hy.1).2.1.1.2).mp hy.2)⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PseudoCellBallPair.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/IsTopologicalSphereImageSplitRim.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3} {C : E3 → Set E3}
  {D Dbd : Finset E3 → Set E3} {h : E3 → E3}

theorem isTopologicalSphere_image_splitRim (ht : IsTube K N C D Dbd h N') {e : Finset E3}
    (he : e ∈ K.faces) (hc : e.card = 2) : IsTopologicalSphere 1 (h '' Dbd e) := by
  classical
  have hfin : K.vertices.Finite :=
    Set.Finite.preimage Finset.singleton_injective.injOn ht.facesFinite
  have hNclosed : IsClosed N := by
    rw [ht.unionEq]
    exact hfin.isClosed_biUnion fun v hv => (ht.dualBall v hv).isPolyhedron.isClosed
  have hDbdN : Dbd e ⊆ N := by
    rw [← ht.splitProper e he hc]
    intro x hx
    rw [← hNclosed.closure_eq]
    exact frontier_subset_closure hx.2
  have hemb : IsEmbedding ((Dbd e).domRestrict h) := by
    have hemb' : IsEmbedding ((N.domRestrict h) ∘ Set.inclusion hDbdN) :=
      ht.isEmbedding.comp (Topology.IsEmbedding.inclusion hDbdN)
    convert hemb' using 1
    ext x
    rfl
  obtain ⟨r, hr, hDbd⟩ := ht.splitCell e he hc
  have hS : IsPLSphere 1 (Dbd e) := by
    rw [hDbd]
    exact hr.isPLSphere_image_stdSimplexBoundary
  obtain ⟨a⟩ := nonempty_homeomorph_loopCircle_of_isPLSphere_one hS
  let b : Dbd e ≃ₜ h '' Dbd e :=
    hemb.toHomeomorph.trans (Homeomorph.setCongr (Set.range_domRestrict h (Dbd e)))
  let c : loopCircle ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).trans
      (Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by
        change z ∈ Metric.sphere (0 : ℂ) 1 ↔
          Complex.orthonormalBasisOneI.repr z ∈ Metric.sphere 0 1
        rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm,
          Complex.orthonormalBasisOneI.repr.norm_map])
  exact ⟨b.symm.trans (a.symm.trans c)⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/IsTopologicalSphereImageSplitRim.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainRimRetraction.lean ======
section


open scoped ContinuousMap

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem fundamentalGroup_map_surjective_of_path
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x x₀ : X} (p : Path x x₀)
    (h₀ : Function.Surjective (FundamentalGroup.map f x₀)) :
    Function.Surjective (FundamentalGroup.map f x) := by
  let eX := FundamentalGroup.fundamentalGroupMulEquivOfPath p
  let eY := FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map f.continuous)
  intro a
  obtain ⟨b, hb⟩ := h₀ (eY a)
  refine ⟨eX.symm b, eY.injective ?_⟩
  rw [DifferentialGeometry.Topology.fundamentalGroup_map_changeBasepoint]
  simpa only [eX, MulEquiv.apply_symm_apply] using hb

theorem surjective_fundamentalGroup_map_of_continuous_section
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X]
    (f : C(X, Y)) (s : C(Y, X)) (hs : Function.RightInverse s f) (x : X) :
    Function.Surjective (FundamentalGroup.map f x) := by
  have hsection := DifferentialGeometry.Topology.fundamentalGroup_mapOfEq_leftInverse
    s f hs (f x)
  have hsurj : Function.Surjective (FundamentalGroup.mapOfEq f (hs (f x))) :=
    fun a => ⟨FundamentalGroup.map s (f x) a, hsection a⟩
  have hbase : Function.Surjective (FundamentalGroup.map f (s (f x))) := by
    let e := (CategoryTheory.eqToIso (congrArg FundamentalGroupoid.mk (hs (f x)))).conj
    intro a
    obtain ⟨b, hb⟩ := hsurj (e a)
    exact ⟨b, e.injective hb⟩
  exact fundamentalGroup_map_surjective_of_path f
    (PathConnectedSpace.somePath x (s (f x))) hbase

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainRimRetraction.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainRimTubePrism.lean ======
section


open Set Topology
open DifferentialGeometry.Simplex

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Triangle" => Convexity.StdSimplex.coordinateSet ℝ (Fin 3)
local notation "Interval" => Icc (-1 : ℝ) 1

theorem IsTube.exists_centered_product_homeomorph
    {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3}
    {C : E3 → Set E3} {D Dbd : Finset E3 → Set E3} {h : E3 → E3} {u v : E3}
    (ht : IsTube K N C D Dbd h N') (hu : u ∈ K.vertices)
    (hv : v ∈ K.vertices) (huv : u ≠ v)
    (he : ({u, v} : Finset E3) ∈ K.faces) :
    ∃ e : (Triangle × Interval) ≃ₜ ↥(h '' C u ∪ h '' C v),
      range (fun p : Triangle => (e (p, ⟨0, by norm_num⟩) : E3)) = h '' D {u, v} ∧
      range (fun b : boundary (Fin 3) => (e (b.val, ⟨0, by norm_num⟩) : E3)) =
        h '' Dbd {u, v} ∧
      (e (Convexity.StdSimplex.coordinateBarycenter, ⟨0, by norm_num⟩) : E3) =
        h (({u, v} : Finset E3).centroid ℝ id) := by
  obtain ⟨ρ, hρ, hρP, hρD, hρR, -, -⟩ := ht.exists_centered_prism_coordinates hu hv huv he
  let e₀ := (Homeomorph.Set.prod (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (Icc (-1 : ℝ) 1)).symm.trans
    hρ.homeomorph
  let e₁ := (ht.isEmbedding_dualBall_pair hu hv).toHomeomorph.trans
    (Homeomorph.setCongr ((Set.range_domRestrict h (C u ∪ C v)).trans (image_union h _ _)))
  let e := e₀.trans e₁
  have heval (p : Triangle) (t : Interval) :
      (e (p, t) : E3) = h (ρ (p.val, t.val)) := rfl
  refine ⟨e, ?_, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨p, rfl⟩
      change h (ρ (p.val, 0)) ∈ h '' D {u, v}
      exact ⟨ρ (p.val, 0), hρD ▸ mem_image_of_mem ρ ⟨p.property, rfl⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨⟨p, t⟩, ⟨hp, ht⟩, hpt⟩ := hρD.symm.subset hy
      change t = 0 at ht
      subst t
      refine ⟨⟨p, hp⟩, ?_⟩
      exact (heval _ _).trans (congrArg h hpt)
  · ext x
    constructor
    · rintro ⟨b, rfl⟩
      change h (ρ (b.val.val, 0)) ∈ h '' Dbd {u, v}
      exact ⟨ρ (b.val.val, 0), hρR ▸ mem_image_of_mem ρ ⟨⟨b.val.property, b.property⟩, rfl⟩,
        rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨⟨p, t⟩, ⟨hp, ht⟩, hpt⟩ := hρR.symm.subset hy
      change t = 0 at ht
      subst t
      refine ⟨⟨⟨p, hp.1⟩, hp.2⟩, ?_⟩
      exact (heval _ _).trans (congrArg h hpt)
  · rw [heval]
    have hb : (Convexity.StdSimplex.coordinateBarycenter : Triangle).val = stdCenter 1 := by
      ext i
      norm_num [Convexity.StdSimplex.coordinateBarycenter, stdCenter]
    change h (ρ ((Convexity.StdSimplex.coordinateBarycenter : Triangle).val, 0)) = _
    rw [hb, hρP]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainRimTubePrism.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainRim.lean ======
section


open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Simplex

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "CircleModel" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

variable {φ : E3 → E3} {Pt : ℤ → E3}
  {Dp Dpint J A S T S'' T'' H B Jlo Jhi : ℤ → Set E3}
  {Dimg Dbdimg W I : Set E3} {P' : E3}

private theorem rim_subset_closure_of_prism
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' Dimg Dbdimg W I P')
    (hch : IsAnnularChain H B Jlo Jhi (fun i => φ '' S i) S'' T'' P')
    (hcompact : IsCompact (closure I)) {Q : Set E3} (hIQ : I ⊆ Q)
    (e : (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) × Icc (-1 : ℝ) 1) ≃ₜ Q)
    (hD : range (fun p => (e (p, ⟨0, by norm_num⟩) : E3)) = Dimg)
    (hR : range (fun b : boundary (Fin 3) => (e (b.val, ⟨0, by norm_num⟩) : E3)) = Dbdimg)
    (hP : (e (Convexity.StdSimplex.coordinateBarycenter, ⟨0, by norm_num⟩) : E3) = P')
    (eR : Dbdimg ≃ₜ CircleModel) : Dbdimg ⊆ closure (annularChain H B P') := by
  classical
  obtain ⟨U, r, hU, hrim, d, hd, s, hs⟩ := exists_prism_rim_retraction e hD hR hP
  obtain ⟨c, hc⟩ := htw.exists_annuli_cylinder_homeomorph
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank', finrank_euclideanSpace_fin]
    norm_num
  have hcircle := isPathConnected_sphere hrank (0 : EuclideanSpace ℝ (Fin 2)) zero_le_one
  have : PathConnectedSpace CircleModel := isPathConnected_iff_pathConnectedSpace.mp hcircle
  have : PathConnectedSpace ↥(Dimg \ (Dbdimg ∪ {P'})) :=
    c.surjective.pathConnectedSpace c.continuous
  have hrd (x : ↥(Dimg \ (Dbdimg ∪ {P'}))) :
      Function.Surjective (FundamentalGroup.map (r.comp d) x) :=
    surjective_fundamentalGroup_map_of_continuous_section (r.comp d) s hs x
  intro x hx
  rw [mem_closure_iff]
  intro O hO hxO
  let xr : Dbdimg := ⟨x, hx⟩
  let V : Set U := r ⁻¹' {xr}ᶜ ∪
    (fun y : U => ((y : Q) : E3)) ⁻¹' O
  have hV : IsOpen V := (isOpen_compl_singleton.preimage r.continuous).union
    (hO.preimage (continuous_subtype_val.comp continuous_subtype_val))
  have hUV : IsOpen ((Subtype.val : U → Q) '' V) := hU.isOpenMap_subtype_val V hV
  obtain ⟨V₀, hV₀, hV₀eq⟩ := isOpen_induced_iff.mp hUV
  have hRV₀ : Dbdimg ⊆ V₀ := by
    intro z hz
    obtain ⟨y, hy, hry⟩ := hrim ⟨z, hz⟩
    have hyV : y ∈ V := by
      by_cases hzx : z = x
      · right
        change ((y : Q) : E3) ∈ O
        change ((y : Q) : E3) = z at hy
        rw [hy, hzx]
        exact hxO
      · left
        change r y ≠ xr
        rw [hry]
        exact fun h => hzx (congrArg Subtype.val h)
    have hyV₀ : (y : Q) ∈ (Subtype.val : Q → E3) ⁻¹' V₀ :=
      hV₀eq.symm.subset ⟨y, hyV, rfl⟩
    change ((y : Q) : E3) = z at hy
    change ((y : Q) : E3) ∈ V₀ at hyV₀
    simpa only [hy] using hyV₀
  obtain ⟨m, hm⟩ := htw.exists_upper_tail_subset hcompact hV₀ hRV₀
  let j : ℤ := max m 0
  have hmj : m ≤ 2 * j := by dsimp [j]; omega
  have hSQ : φ '' S (2 * j) ⊆ Q := (htw.subsetInterior _).trans hIQ
  have hSV : ∀ y : φ '' S (2 * j), (⟨y.val, hSQ y.property⟩ : Q) ∈
      (Subtype.val : U → Q) '' V := by
    intro y
    apply hV₀eq.subset
    exact hm (2 * j) hmj y.property
  have hinner : S'' (2 * j) ⊆ φ '' S (2 * j) := by
    simpa using ((htw.config (2 * j)).innerSubset (0 : Fin 3)).trans interior_subset
  have hinnerQ : S'' (2 * j) ⊆ Q := hinner.trans hSQ
  have hinnerU (y : S'' (2 * j)) : (⟨y.val, hinnerQ y.property⟩ : Q) ∈ U := by
    obtain ⟨z, -, hz⟩ := hSV ⟨y.val, hinner y.property⟩
    exact hz ▸ z.property
  let q : C(S'' (2 * j), U) :=
    ⟨fun y => ⟨⟨y.val, hinnerQ y.property⟩, hinnerU y⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  have hJinner : φ '' J (2 * j) ⊆ S'' (2 * j) := by
    simpa using (htw.config (2 * j)).image_circle_subset (0 : Fin 3) (0 : Fin 4) (Or.inl rfl)
  let a : C(φ '' J (2 * j), S'' (2 * j)) :=
    ⟨Set.inclusion hJinner, continuous_inclusion hJinner⟩
  let aD : C(φ '' J (2 * j), ↥(Dimg \ (Dbdimg ∪ {P'}))) :=
    ⟨Set.inclusion (htw.circle_image_subset_punctured_disk (2 * j)),
      continuous_inclusion _⟩
  have hqa : q.comp a = d.comp aD := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    apply Subtype.ext
    exact (hd (aD z)).symm
  obtain ⟨z₀, hz₀⟩ := hcircle.nonempty
  have hcJ : (c (⟨z₀, hz₀⟩, (2 * j : ℤ))) ∈
      (Subtype.val : ↥(Dimg \ (Dbdimg ∪ {P'})) → E3) ⁻¹' (φ '' J (2 * j)) := by
    change (c (⟨z₀, hz₀⟩, (2 * j : ℤ)) : E3) ∈ φ '' J (2 * j)
    rw [← hc (2 * j)]
    exact mem_range_self _
  let z : φ '' J (2 * j) := ⟨c (⟨z₀, hz₀⟩, (2 * j : ℤ)), hcJ⟩
  have hfa : Function.Surjective (FundamentalGroup.map ((r.comp q).comp a) z) := by
    have heq : (r.comp q).comp a = (r.comp d).comp aD := by
      rw [ContinuousMap.comp_assoc, hqa, ← ContinuousMap.comp_assoc]
    rw [heq, fundamentalGroup_map_continuousMap_comp, MonoidHom.coe_comp]
    exact (hrd (aD z)).comp (htw.circle_fundamentalGroup_bijective (2 * j) _ z).2
  have htorus : IsTopologicalSolidTorus (S'' (2 * j)) := by
    simpa using ((htw.config (2 * j)).isPolyhedralSolidTorus (0 : Fin 3)).1
  have : PathConnectedSpace (S'' (2 * j)) :=
    isPathConnected_iff_pathConnectedSpace.mp htorus.isPathConnected
  have : CompactSpace (S'' (2 * j)) := (Classical.choice htorus).symm.compactSpace
  have hclosed : IsClosed (S'' (2 * j)) :=
    (isCompact_iff_compactSpace.mpr inferInstance).isClosed
  have hlo : Jlo j ⊆ S'' (2 * j) := by
    have hbd : T'' (2 * j) = frontier (S'' (2 * j)) := by
      simpa using (htw.config (2 * j)).boundaryEq (0 : Fin 3)
    exact (hch.loSubset j).trans (hbd ▸ hclosed.frontier_subset)
  let g : C(Jlo j, S'' (2 * j)) := ⟨Set.inclusion hlo, continuous_inclusion hlo⟩
  obtain ⟨eH, -, heH⟩ := (hch.half j).exists_homeomorph
  let b₀ : stdSimplexBoundary 2 :=
    ⟨Pi.single (0 : Fin 3) 1, Convexity.StdSimplex.single_mem_coordinateSet ℝ 0, ⟨1, by simp⟩⟩
  let y₀ : Jlo j := ⟨eH (b₀, 1), heH ▸ mem_range_self b₀⟩
  have hfg := surjective_fundamentalGroup_map_comp_of_surjective_comp a g (r.comp q) z y₀
    hfa (hch.loGenerator j hlo y₀)
  have honto := surjective_of_fundamentalGroup_map_surjective_to_homeomorphic_circle
    eR ((r.comp q).comp g) y₀ hfg
  obtain ⟨y, hy⟩ := honto xr
  obtain ⟨w, hw, hwy⟩ := hSV ⟨y.val, hinner (hlo y.property)⟩
  have hwq : w = q (g y) := by
    apply Subtype.ext
    exact hwy
  have hyO : (y : E3) ∈ O := by
    rcases hw with hw | hw
    · change r w ≠ xr at hw
      exact False.elim (hw (hwq ▸ hy))
    · exact congrArg Subtype.val hwy ▸ hw
  have hychain : (y : E3) ∈ annularChain H B P' := by
    left
    apply mem_iUnion.mpr
    refine ⟨j, Or.inl ?_⟩
    exact ((hch.halfInterBridge j).symm.subset y.property).1
  exact ⟨y, hyO, hychain⟩

theorem IsTube.splitRim_subset_closure_annularChain
    {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3}
    {C : E3 → Set E3} {D Dbd : Finset E3 → Set E3} {h : E3 → E3} {u v : E3}
    (ht : IsTube K N C D Dbd h N') (hu : u ∈ K.vertices)
    (hv : v ∈ K.vertices) (huv : u ≠ v)
    (he : ({u, v} : Finset E3) ∈ K.faces)
    (hP' : P' = h (({u, v} : Finset E3).centroid ℝ id))
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T''
      (h '' D {u, v}) (h '' Dbd {u, v}) W (interior (h '' C u ∪ h '' C v)) P')
    (hch : IsAnnularChain H B Jlo Jhi (fun i => φ '' S i) S'' T'' P') :
    h '' Dbd {u, v} ⊆ closure (annularChain H B P') := by
  obtain ⟨e, hD, hR, hP⟩ := ht.exists_centered_product_homeomorph hu hv huv he
  obtain ⟨eR⟩ := isTopologicalSphere_image_splitRim ht he (Finset.card_pair huv)
  exact rim_subset_closure_of_prism htw hch (ht.isCompact_closure_interior_pair hu hv)
    interior_subset e hD hR (hP.trans hP'.symm) eR

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainRim.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainPseudoCell.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3} {C : E3 → Set E3}
  {D Dbd : Finset E3 → Set E3} {h : E3 → E3} {u v : E3} {W : Set E3} {P' : E3}
  {φ : E3 → E3} {Pt : ℤ → E3} {Dp Dpint J A S T S'' T'' H B Jlo Jhi : ℤ → Set E3}

open Classical in
theorem isOpenTopologicalCell_annularChain (ht : IsTube K N C D Dbd h N') (hu : u ∈ K.vertices)
    (hv : v ∈ K.vertices) (huv : u ≠ v) (he : ({u, v} : Finset E3) ∈ K.faces)
    (hP' : P' = h (({u, v} : Finset E3).centroid ℝ id))
    (htw : IsCanonicalTower φ Pt Dp Dpint J A S T S'' T'' (h '' D {u, v}) (h '' Dbd {u, v}) W
      (interior (h '' C u ∪ h '' C v)) P')
    (hch : IsAnnularChain H B Jlo Jhi (fun i => φ '' S i) S'' T'' P')
    (hsep : Separates (((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹' annularChain H B P')
      (((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹' {h u})
      (((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹' {h v})) :
    IsOpenTopologicalCell 2 (annularChain H B P') ∧
    IsLocallyPolyhedral (annularChain H B P' \ {P'}) ∧
    closure (annularChain H B P') = annularChain H B P' ∪ h '' Dbd {u, v} ∧
    ∀ x ∈ annularChain H B P' \ {P'}, ∃ Q₁ Q₂ DQ : Set E3,
      IsPLBall 3 Q₁ ∧ IsPLBall 3 Q₂ ∧ Q₁ ∩ Q₂ = DQ ∧ IsPLBall 2 DQ ∧
      DQ ⊆ annularChain H B P' \ {P'} ∧ Q₁ ∪ Q₂ ∈ 𝓝 x ∧
      Q₁ ∪ Q₂ ⊆ interior (h '' C u ∪ h '' C v) ∧
      (Q₁ ∪ Q₂) ∩ (annularChain H B P' ∪ h '' Dbd {u, v}) = DQ := by
  have hR := ht.splitRim_subset_closure_annularChain hu hv huv he hP' htw hch
  have hcell := ht.isOpenTopologicalCell_annularChain hu hv huv he hP' htw hch
  have hlp := hch.locallyPolyhedral_off_center htw
  have hsub := hch.annularChain_subset_interior htw
  have hclosed : IsClosed (((↑) : interior (h '' C u ∪ h '' C v) → E3) ⁻¹'
      annularChain H B P') := by
    obtain ⟨U, V, hU, hV, -, hcover, -, -⟩ := hsep
    rw [← isOpen_compl_iff, ← hcover]
    exact hU.union hV
  have hcover : closure (annularChain H B P') ⊆
      interior (h '' C u ∪ h '' C v) ∪ h '' Dbd {u, v} :=
    (hch.closure_annularChain_subset htw).trans (union_subset_union hsub subset_rfl)
  have hbound : closure (annularChain H B P') ⊆
      annularChain H B P' ∪ h '' Dbd {u, v} := by
    intro x hx
    rcases hcover hx with hxI | hxR
    · apply Or.inl
      apply isClosed_preimage_val.mp hclosed
      exact ⟨hxI, by simpa only [inter_eq_right.mpr hsub] using hx⟩
    · exact Or.inr hxR
  have hclos : closure (annularChain H B P') =
      annularChain H B P' ∪ h '' Dbd {u, v} :=
    Subset.antisymm hbound (union_subset subset_closure hR)
  have hpair : h '' C u ∪ h '' C v ⊆ N' := by
    rw [ht.imageEq]
    exact union_subset (image_mono (ht.dualCell_subset hu))
      (image_mono (ht.dualCell_subset hv))
  have hdis : Disjoint (annularChain H B P') (h '' Dbd {u, v}) :=
    (ht.disjoint_image_rim_interior he (Finset.card_pair huv)).symm.mono_left
      (hsub.trans (interior_mono hpair))
  have hpc : IsPseudoCell (annularChain H B P' ∪ h '' Dbd {u, v})
      (annularChain H B P') (h '' Dbd {u, v}) P' :=
    ⟨rfl, hcell, isTopologicalSphere_image_splitRim ht he (Finset.card_pair huv),
      hdis, hclos, Or.inr rfl, hlp⟩
  refine ⟨hcell, hlp, hclos, fun x hx => ?_⟩
  exact hpc.exists_isPLBall_neighborhood_pair hx (isOpen_interior.mem_nhds (hsub hx.1))

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/AnnularChainPseudoCell.lean ======
