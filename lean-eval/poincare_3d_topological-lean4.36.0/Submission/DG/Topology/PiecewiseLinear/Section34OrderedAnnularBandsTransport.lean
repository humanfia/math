-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34EssentialCircleOrderTransport.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34OrderedAnnularBandsTransport.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34EssentialCircleOrder
import Submission.DG.Topology.PiecewiseLinear.Section34PiercingEssentialTrace
import Submission.DG.Topology.PiecewiseLinear.Section34OrderedAnnularBands
import Submission.DG.Topology.PiecewiseLinear.PLCellPullback

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34EssentialCircleOrderTransport.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.exists_ordered_disk_caps_of_essential_family {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B A A₀ A₁ : Set M} (hS : IsPLCellOn 3 S B) (hA : IsAnnulusOn A A₀ A₁)
    (hAB : A ⊆ B) (C : Set (Set M)) (hC : C.Finite)
    (hCsph : ∀ J ∈ C, IsPolyhedralSphere (n := 3) 1 J) (hCA : ∀ J ∈ C, J ⊆ A)
    (hCend : ∀ J ∈ C, Disjoint J (A₀ ∪ A₁)) (hCdisj : C.PairwiseDisjoint id)
    (hCess : ∀ J ∈ C, ¬ ∃ D : Set M, IsPLCellOn 2 D J ∧ D ⊆ A) :
    ∃ (e : Fin C.ncard ≃ C) (D₀ D₁ : Fin C.ncard → Set M),
      (∀ i, IsPLCellOn 2 (D₀ i) (e i).val ∧ IsPLCellOn 2 (D₁ i) (e i).val ∧
        D₀ i ∪ D₁ i = B ∧ D₀ i ∩ D₁ i = (e i).val ∧
        A₀ ⊆ D₀ i ∧ A₁ ⊆ D₁ i) ∧
      StrictMono D₀ ∧ StrictAnti D₁ ∧
      (∀ i j, i < j → Disjoint (D₀ i) (D₁ j)) ∧
      (∀ i j, (e i).val ⊆ D₀ j ↔ i ≤ j) ∧
      (∀ i j, (e i).val ⊆ D₁ j ↔ j ≤ i) := by
  classical
  obtain ⟨P, r, u, hr, hu, -, hB⟩ := hS
  have hP : IsPLBall 3 P := ⟨r, hr⟩
  have hfront : frontier P ⊆ P := hP.isPolyhedron.isClosed.frontier_subset
  rw [hr.image_stdSimplexBoundary_eq_frontier] at hB
  have hAP : A ⊆ u '' P := hAB.trans (hB ▸ image_mono hfront)
  let τ := Function.invFunOn u P
  have hleft : LeftInvOn τ u P := hu.injOn.leftInvOn_invFunOn
  have hright : RightInvOn τ u (u '' P) := hu.injOn.bijOn_image.invOn_invFunOn.2
  have hτc : ContinuousOn τ (u '' P) := (hu.isPLOn_inverse hleft).continuousOn
  have hτi : InjOn τ (u '' P) := by
    intro x hx y hy hxy
    rw [← hright hx, ← hright hy, hxy]
  have hA' := hA.image_of_continuousOn_injOn (hτc.mono hAP) (hτi.mono hAP)
  have hA'S : τ '' A ⊆ frontier P := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ : x ∈ u '' frontier P := hB ▸ hAB hx
    rw [hleft (hfront hz)]
    exact hz
  have hback (X : Set M) (hXA : X ⊆ A) : u '' (τ '' X) = X := by
    rw [image_image]
    exact (image_congr fun x hx => hright (hAP (hXA hx))).trans (image_id' X)
  have hdisj {X Y : Set M} (hXA : X ⊆ A) (hYA : Y ⊆ A) (hXY : Disjoint X Y) :
      Disjoint (τ '' X) (τ '' Y) := by
    refine disjoint_left.mpr ?_
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have heq := hτi (hAP (hXA hx)) (hAP (hYA hy)) hxy.symm
    exact disjoint_left.mp hXY hx (heq ▸ hy)
  have hess {X : Set M} (hXA : X ⊆ A)
      (hXess : ¬ ∃ D : Set M, IsPLCellOn 2 D X ∧ D ⊆ A) :
      ¬ ∃ (D : Set (EuclideanSpace ℝ (Fin 3)))
        (q : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)),
        IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ τ '' A ∧
          q '' stdSimplexBoundary 2 = τ '' X := by
    rintro ⟨D, q, hq, hDA, hqb⟩
    have hDP := (hDA.trans hA'S).trans hfront
    have hpoly : IsPolyhedron D := IsPLBall.isPolyhedron ⟨q, hq⟩
    have huD : IsPLHomeomorphInto 3 u D :=
      (hu.isPLOn.mono_of_isPolyhedron hpoly hDP).isPLHomeomorphInto_model
        hpoly.isCompact (hu.injOn.mono hDP)
    have hc := (isPLCellOn_id_of_isPLBall hq).image huD
    rw [hqb, hback X hXA] at hc
    exact hXess ⟨u '' D, hc, hback A Subset.rfl ▸ image_mono hDA⟩
  let C' := (fun J : Set M => τ '' J) '' C
  have himg : InjOn (fun J : Set M => τ '' J) C := by
    intro J hJ L hL hJL
    change τ '' J = τ '' L at hJL
    rw [← hback J (hCA J hJ), ← hback L (hCA L hL), hJL]
  have hC'sph : ∀ J ∈ C', IsPLSphere 1 J := by
    rintro _ ⟨J, hJ, rfl⟩
    exact hu.isPLSphere_invFunOn_image (hCsph J hJ) ((hCA J hJ).trans hAP)
  have hC'A : ∀ J ∈ C', J ⊆ τ '' A := by
    rintro _ ⟨J, hJ, rfl⟩
    exact image_mono (hCA J hJ)
  have hendA := union_subset hA.first_subset hA.second_subset
  have hC'end : ∀ J ∈ C', Disjoint J (τ '' A₀ ∪ τ '' A₁) := by
    rintro _ ⟨J, hJ, rfl⟩
    rw [← image_union]
    exact hdisj (hCA J hJ) hendA (hCend J hJ)
  have hC'disj : C'.PairwiseDisjoint id := by
    rintro _ ⟨J, hJ, rfl⟩ _ ⟨L, hL, rfl⟩ hJL
    exact hdisj (hCA J hJ) (hCA L hL)
      (hCdisj hJ hL (fun h => hJL (congrArg (fun K => τ '' K) h)))
  have hC'ess : ∀ J ∈ C', ¬ ∃ (D : Set (EuclideanSpace ℝ (Fin 3)))
      (q : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ τ '' A ∧
        q '' stdSimplexBoundary 2 = J := by
    rintro _ ⟨J, hJ, rfl⟩
    exact hess (hCA J hJ) (hCess J hJ)
  have hex := hP.isPLSphere_frontier.exists_ordered_disk_caps_of_essential_family
    hA' hA'S C' (hC.image _) hC'sph hC'A hC'end hC'disj hC'ess
  have hcard : C'.ncard = C.ncard := himg.ncard_image
  rw [hcard] at hex
  obtain ⟨e', D₀, D₁, r₀, r₁, hcaps, hmono, hanti, hdis, hpos₀, hpos₁⟩ := hex
  let β : C ≃ C' := Equiv.Set.imageOfInjOn (fun J : Set M => τ '' J) C himg
  let e := e'.trans β.symm
  have he (i : Fin C.ncard) : τ '' (e i).val = (e' i).val :=
    congrArg Subtype.val (β.apply_symm_apply (e' i))
  have hDP₀ (i : Fin C.ncard) : D₀ i ⊆ P := by
    obtain ⟨-, -, -, -, hcover, -⟩ := hcaps i
    exact (hcover ▸ subset_union_left).trans hfront
  have hDP₁ (i : Fin C.ncard) : D₁ i ⊆ P := by
    obtain ⟨-, -, -, -, hcover, -⟩ := hcaps i
    exact (hcover ▸ subset_union_right).trans hfront
  have hcircle (i : Fin C.ncard) : u '' (e' i).val = (e i).val := by
    rw [← he i, hback _ (hCA (e i).val (e i).property)]
  have hcell {D : Set (EuclideanSpace ℝ (Fin 3))}
      {q : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)} (i : Fin C.ncard)
      (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D) (hDP : D ⊆ P)
      (hqb : q '' stdSimplexBoundary 2 = (e' i).val) :
      IsPLCellOn 2 (u '' D) (e i).val := by
    have hpoly : IsPolyhedron D := IsPLBall.isPolyhedron ⟨q, hq⟩
    have huD : IsPLHomeomorphInto 3 u D :=
      (hu.isPLOn.mono_of_isPolyhedron hpoly hDP).isPLHomeomorphInto_model
        hpoly.isCompact (hu.injOn.mono hDP)
    have hc := (isPLCellOn_id_of_isPLBall hq).image huD
    rwa [hqb, hcircle i] at hc
  have hJP (i : Fin C.ncard) : (e' i).val ⊆ P :=
    ((hC'A (e' i).val (e' i).property).trans hA'S).trans hfront
  refine ⟨e, (fun i => u '' D₀ i), (fun i => u '' D₁ i), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨hr₀, hr₁, hb₀, hb₁, hcover, hmeet, hend₀, hend₁⟩ := hcaps i
    refine ⟨hcell i hr₀ (hDP₀ i) hb₀, hcell i hr₁ (hDP₁ i) hb₁, ?_, ?_, ?_, ?_⟩
    · rw [← image_union, hcover, ← hB]
    · rw [← hu.injOn.image_inter (hDP₀ i) (hDP₁ i), hmeet, hcircle i]
    · exact hback A₀ hA.first_subset ▸ image_mono hend₀
    · exact hback A₁ hA.second_subset ▸ image_mono hend₁
  · intro i j hij
    exact (hu.injOn.image_ssubset_image_iff (hDP₀ i) (hDP₀ j)).mpr (hmono hij)
  · intro i j hij
    exact (hu.injOn.image_ssubset_image_iff (hDP₁ j) (hDP₁ i)).mpr (hanti hij)
  · intro i j hij
    rw [disjoint_iff_inter_eq_empty, ← hu.injOn.image_inter (hDP₀ i) (hDP₁ j),
      (hdis i j hij).inter_eq, image_empty]
  · intro i j
    rw [← hcircle i, hu.injOn.image_subset_image_iff (hJP i) (hDP₀ j), hpos₀]
  · intro i j
    rw [← hcircle i, hu.injOn.image_subset_image_iff (hJP i) (hDP₁ j), hpos₁]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34EssentialCircleOrderTransport.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34OrderedAnnularBandsTransport.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.exists_lateral_annulus_eq_inter_of_disk_caps {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B D₀ D₁ F₀ F₁ J L : Set M} (hS : IsPLCellOn 3 S B)
    (hD : IsPLCellOn 2 D₀ J) (hF : IsPLCellOn 2 F₁ L)
    (hDU : D₀ ∪ D₁ = B) (hDI : D₀ ∩ D₁ = J)
    (hFU : F₀ ∪ F₁ = B) (hFI : F₀ ∩ F₁ = L) (hdis : Disjoint D₀ F₁) :
    ∃ (P : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → M)
      (f : (Fin 3 → ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)),
      IsPLBall 3 P ∧ IsPLHomeomorphInto 3 u P ∧ u '' P = S ∧
      IsPLHomeomorphOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
        (f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∧
      f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ P ∧
      (u ∘ f) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) = D₁ ∩ F₀ ∧
      (u ∘ f) '' (stdSimplexBoundary 2 ×ˢ {0}) = J ∧
      (u ∘ f) '' (stdSimplexBoundary 2 ×ˢ {1}) = L := by
  obtain ⟨P, r, u, hr, hu, hS, hB⟩ := hS
  have hP : IsPLBall 3 P := ⟨r, hr⟩
  have hfront : frontier P ⊆ P := hP.isPolyhedron.isClosed.frontier_subset
  rw [hr.image_stdSimplexBoundary_eq_frontier] at hB
  have hBP : B ⊆ u '' P := hB ▸ image_mono hfront
  have hD₀B : D₀ ⊆ B := hDU ▸ subset_union_left
  have hD₁B : D₁ ⊆ B := hDU ▸ subset_union_right
  have hF₀B : F₀ ⊆ B := hFU ▸ subset_union_left
  have hF₁B : F₁ ⊆ B := hFU ▸ subset_union_right
  let τ := Function.invFunOn u P
  have hleft : LeftInvOn τ u P := hu.injOn.leftInvOn_invFunOn
  have hright : RightInvOn τ u (u '' P) := hu.injOn.bijOn_image.invOn_invFunOn.2
  have hτi : InjOn τ (u '' P) := by
    intro x hx y hy hxy
    rw [← hright hx, ← hright hy, hxy]
  have hτB : τ '' B = frontier P := by
    rw [hB, image_image]
    exact (image_congr fun x hx => hleft (hfront hx)).trans (image_id' _)
  have hback (X : Set M) (hXB : X ⊆ B) : u '' (τ '' X) = X := by
    rw [image_image]
    exact (image_congr fun x hx => hright (hBP (hXB hx))).trans (image_id' X)
  obtain ⟨q, hq, hqb⟩ := hD.exists_isPLHomeomorphOn_invFunOn hu (hD₀B.trans hBP)
  obtain ⟨v, hv, hvb⟩ := hF.exists_isPLHomeomorphOn_invFunOn hu (hF₁B.trans hBP)
  have hDU' : τ '' D₀ ∪ τ '' D₁ = frontier P := by
    rw [← image_union, hDU, hτB]
  have hFU' : τ '' F₀ ∪ τ '' F₁ = frontier P := by
    rw [← image_union, hFU, hτB]
  have hDI' : τ '' D₀ ∩ τ '' D₁ = τ '' J := by
    rw [← hτi.image_inter (hD₀B.trans hBP) (hD₁B.trans hBP), hDI]
  have hFI' : τ '' F₀ ∩ τ '' F₁ = τ '' L := by
    rw [← hτi.image_inter (hF₀B.trans hBP) (hF₁B.trans hBP), hFI]
  obtain ⟨f, hf, hf₀, hf₁⟩ :=
    hP.isPLSphere_frontier.exists_lateral_annulus_eq_inter_of_disk_caps
      hq hv hqb.symm hvb.symm hDU' hDI' hFU' hFI'
      (hdis.image hτi (hD₀B.trans hBP) (hF₁B.trans hBP))
  have hfP : f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ P := by
    rw [hf.image_eq]
    exact (inter_subset_left.trans (hDU' ▸ subset_union_right)).trans hfront
  refine ⟨P, u, f, hP, hu, hS.symm, hf.image_eq.symm ▸ hf, hfP, ?_, ?_, ?_⟩
  · rw [image_comp, hf.image_eq,
      ← hτi.image_inter (hD₁B.trans hBP) (hF₀B.trans hBP),
      hback _ (inter_subset_left.trans hD₁B)]
  · rw [image_comp, hf₀, hback J (hD.boundary_subset.trans hD₀B)]
  · rw [image_comp, hf₁, hback L (hF.boundary_subset.trans hF₁B)]

theorem IsPLCellOn.exists_ordered_lateral_bands_of_essential_family {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B A A₀ A₁ : Set M} (hS : IsPLCellOn 3 S B) (hA : IsAnnulusOn A A₀ A₁)
    (hAB : A ⊆ B) (C : Set (Set M)) (hC : C.Finite)
    (hCsph : ∀ J ∈ C, IsPolyhedralSphere (n := 3) 1 J) (hCA : ∀ J ∈ C, J ⊆ A)
    (hCend : ∀ J ∈ C, Disjoint J (A₀ ∪ A₁)) (hCdisj : C.PairwiseDisjoint id)
    (hCess : ∀ J ∈ C, ¬ ∃ D : Set M, IsPLCellOn 2 D J ∧ D ⊆ A) :
    ∃ e : Fin C.ncard ≃ C, ∀ i j, i < j →
      ∃ (P : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → M)
        (f : (Fin 3 → ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)),
      IsPLBall 3 P ∧ IsPLHomeomorphInto 3 u P ∧ u '' P = S ∧
      IsPLHomeomorphOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
        (f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∧
      f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ P ∧
      (u ∘ f) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ A ∧
      (u ∘ f) '' (stdSimplexBoundary 2 ×ˢ {0}) = (e i).val ∧
      (u ∘ f) '' (stdSimplexBoundary 2 ×ˢ {1}) = (e j).val ∧
      (∀ k, (e k).val ⊆ (u ∘ f) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ↔
        i ≤ k ∧ k ≤ j) ∧
      (j.val = i.val + 1 →
        Disjoint ((u ∘ f) '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) (⋃₀ C)) := by
  obtain ⟨e, D₀, D₁, hcap, -, -, hdis, hleft, hright⟩ :=
    hS.exists_ordered_disk_caps_of_essential_family hA hAB C hC hCsph hCA hCend hCdisj hCess
  refine ⟨e, ?_⟩
  intro i j hij
  obtain ⟨P, u, f, hP, hu, himageS, hf, hfP, hfimage, hf₀, hf₁⟩ :=
    hS.exists_lateral_annulus_eq_inter_of_disk_caps
      (hcap i).1 (hcap j).2.1 (hcap i).2.2.1 (hcap i).2.2.2.1
      (hcap j).2.2.1 (hcap j).2.2.2.1 (hdis i j hij)
  have hmaps : MapsTo f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) P :=
    fun x hx => hfP ⟨x, hx, rfl⟩
  have hcont : ContinuousOn (u ∘ f) (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) :=
    hu.continuousOn.comp hf.isPiecewiseAffineOn.continuousOn hmaps
  have hinj : InjOn (u ∘ f) (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) :=
    hu.injOn.comp hf.bijOn.injOn hmaps
  have hsubB : D₁ i ∩ D₀ j ⊆ B :=
    inter_subset_left.trans ((hcap i).2.2.1 ▸ subset_union_right)
  have hsubA : D₁ i ∩ D₀ j ⊆ A := by
    have hconn := ((isConnected_stdSimplexBoundary 0).prod
      (isConnected_Icc (zero_le_one : (0 : ℝ) ≤ 1))).image (u ∘ f) hcont
    rw [hfimage] at hconn
    apply hS.subset_annulus_of_isPreconnected_of_disjoint_boundary hA hAB hsubB
      hconn.isPreconnected
    · have hne : (e i).val.Nonempty := by
        obtain ⟨T, hT⟩ := hCsph (e i).val (e i).property
        exact T.piece.bijOn.image_eq ▸ hT.nonempty.image T.piece.map
      obtain ⟨x, hx⟩ := hne
      refine ⟨x, ⟨((hcap i).2.2.2.1.superset hx).2,
        (hleft i j).mpr hij.le hx⟩, hCA (e i).val (e i).property hx⟩
    · refine disjoint_left.mpr fun x hx hxrim => ?_
      rcases hxrim with hx₀ | hx₁
      · exact disjoint_left.mp (hCend (e i).val (e i).property)
          ((hcap i).2.2.2.1.subset ⟨(hcap i).2.2.2.2.1 hx₀, hx.1⟩) (Or.inl hx₀)
      · exact disjoint_left.mp (hCend (e j).val (e j).property)
          ((hcap j).2.2.2.1.subset ⟨hx.2, (hcap j).2.2.2.2.2 hx₁⟩) (Or.inr hx₁)
  refine ⟨P, u, f, hP, hu, himageS, hf, hfP, hfimage ▸ hsubA, hf₀, hf₁, ?_, ?_⟩
  · intro k
    rw [hfimage]
    exact subset_inter_of_ordered_caps_iff hleft hright i j k
  · intro hadj
    have htrace : (⋃ k, (e k).val) = ⋃₀ C := by
      apply Subset.antisymm
      · exact iUnion_subset fun k => subset_sUnion_of_mem (e k).property
      · rintro x ⟨J, hJ, hxJ⟩
        obtain ⟨k, hk⟩ := e.surjective ⟨J, hJ⟩
        exact mem_iUnion.mpr ⟨k, (congrArg Subtype.val hk).symm ▸ hxJ⟩
    rw [← htrace]
    exact disjoint_open_lateral_trace_of_adjacent_caps
      (fun k => (hcap k).2.2.2.1) hdis hadj hinj hfimage hf₀ hf₁

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34OrderedAnnularBandsTransport.lean ======
