-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PlanarJordan/ArcGap.lean, DifferentialGeometry/Topology/PiecewiseLinear/DiskCrosscut.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Order.Compact
import Submission.DG.External.Schoenflies.Subarc
import Submission.DG.Topology.PiecewiseLinear.PolygonalArc
import Submission.DG.Topology.PiecewiseLinear.PolygonalSchoenflies
import Submission.DG.Topology.PiecewiseLinear.BallFrontier
import Submission.DG.Topology.PlanarJordan.CompactRegion

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/ArcGap.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PlanarJordan

theorem exists_isArcBetween_sdiff_pair_subset_compl
    {A F : Set Schoenflies.Plane} {p q : Schoenflies.Plane}
    (hA : Schoenflies.IsArcBetween A p q) (hF : IsClosed F)
    (hp : p ∈ F) (hq : q ∈ F) (hne : ¬A ⊆ F) :
    ∃ (B : Set Schoenflies.Plane) (a b : Schoenflies.Plane),
      Schoenflies.IsArcBetween B a b ∧ B ⊆ A ∧ a ∈ F ∧ b ∈ F ∧ B \ {a, b} ⊆ Fᶜ := by
  obtain ⟨f, hc, hi, hfA, hf0, hf1⟩ := hA
  obtain ⟨x, hxA, hxF⟩ := Set.not_subset.mp hne
  obtain ⟨t, ht, rfl⟩ := hfA.symm ▸ hxA
  have hleft : IsCompact (Icc 0 t ∩ f ⁻¹' F) :=
    isCompact_Icc.of_isClosed_subset
      ((hc.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed isClosed_Icc hF)
      inter_subset_left
  have hright : IsCompact (Icc t 1 ∩ f ⁻¹' F) :=
    isCompact_Icc.of_isClosed_subset
      ((hc.mono (Icc_subset_Icc_left ht.1)).preimage_isClosed_of_isClosed isClosed_Icc hF)
      inter_subset_left
  obtain ⟨a, ha, hmax⟩ := hleft.exists_isGreatest ⟨0, ⟨le_rfl, ht.1⟩, by simpa using hf0.symm ▸ hp⟩
  obtain ⟨b, hb, hmin⟩ := hright.exists_isLeast ⟨1, ⟨ht.2, le_rfl⟩, by simpa using hf1.symm ▸ hq⟩
  have hat : a < t := lt_of_le_of_ne ha.1.2 (fun heq => hxF (heq ▸ ha.2))
  have htb : t < b := lt_of_le_of_ne hb.1.1 (fun heq => hxF (heq.symm ▸ hb.2))
  have hab : a < b := hat.trans htb
  have haI : a ∈ Icc (0 : ℝ) 1 := ⟨ha.1.1, ha.1.2.trans ht.2⟩
  have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨ht.1.trans hb.1.1, hb.1.2⟩
  have hBI : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc haI.1 hbI.2
  have hB : Schoenflies.IsArcBetween (f '' Icc a b) (f a) (f b) := by
    simpa only [uIcc_of_le hab.le] using Schoenflies.isArcBetween_subarc_of_injOn_I
      hc hi haI hbI hab.ne
  refine ⟨f '' Icc a b, f a, f b, hB, (image_mono hBI).trans hfA.subset, ha.2, hb.2, ?_⟩
  rintro y ⟨⟨u, hu, rfl⟩, hends⟩ huF
  have hau : a < u := lt_of_le_of_ne hu.1 (fun heq => hends (Or.inl (congrArg f heq.symm)))
  have hub : u < b := lt_of_le_of_ne hu.2 (fun heq => hends (Or.inr (congrArg f heq)))
  rcases le_total u t with hut | htu
  · exact (not_le_of_gt hau) (hmax ⟨⟨ha.1.1.trans hu.1, hut⟩, huF⟩)
  · exact (not_le_of_gt hub) (hmin ⟨⟨htu, hu.2.trans hb.1.2⟩, huF⟩)

end DifferentialGeometry.Topology.PlanarJordan
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/ArcGap.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/DiskCrosscut.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLBall.interior_eq_inside_frontier {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : IsPLBall 2 C) : interior C = Schoenflies.inside (frontier C) :=
  PlanarJordan.interior_eq_inside_frontier_of_isCompact hC.isPolyhedron.isCompact
    (isJordanCurve_of_isPLSphere_one hC.isPLSphere_frontier) hC.interior_nonempty

theorem IsPLBall.isConnected_interior {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : IsPLBall 2 C) : IsConnected (interior C) := by
  rw [hC.interior_eq_inside_frontier]
  exact (Schoenflies.jordan_curve_theorem
    (isJordanCurve_of_isPLSphere_one hC.isPLSphere_frontier)).isConnected_inside

theorem IsPLHomeomorphOn.isCrosscut_of_image_Ioo_subset_interior
    {D A : Set (EuclideanSpace ℝ (Fin 2))}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsPLHomeomorphOn γ (Icc 0 1) A) (hD : IsPLBall 2 D)
    (hleft : γ 0 ∈ frontier D) (hright : γ 1 ∈ frontier D)
    (hopen : γ '' Ioo 0 1 ⊆ interior D) :
    Schoenflies.IsCrosscut (frontier D) A (γ 0) (γ 1) := by
  have harc : Schoenflies.IsArcBetween A (γ 0) (γ 1) :=
    ⟨γ, hγ.isPiecewiseAffineOn.continuousOn, hγ.bijOn.injOn,
      hγ.image_eq, rfl, rfl⟩
  have hA : IsPLBall 1 A :=
    (isPLBall_Icc (by norm_num)).of_isPLHomeomorphOn hγ
  refine ⟨isJordanCurve_of_isPLSphere_one hD.isPLSphere_frontier, harc,
    hA.isPolyhedron.isPolygonal_of_isArcBetween harc, hleft, hright, ?_⟩
  have hdiff : A \ {γ 0, γ 1} = γ '' Ioo 0 1 := by
    rw [← hγ.image_eq, ← Schoenflies.openArc_eq_diff hγ.bijOn.injOn]
    rfl
  rw [hdiff, ← hD.interior_eq_inside_frontier]
  exact hopen

theorem isCrosscut_of_subset_side
    {D U A C : Set (EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)}
    (hD : IsPLBall 2 D) (hU : IsPLBall 2 U)
    (h : Schoenflies.IsCrosscut (frontier D) C p q)
    (hCU : C ⊆ U) (hfront : frontier U = (U ∩ frontier D) ∪ A)
    (hdisjoint : Disjoint C A) :
    Schoenflies.IsCrosscut (frontier U) C p q := by
  refine ⟨isJordanCurve_of_isPLSphere_one hU.isPLSphere_frontier,
    h.arc, h.polygonal, ?_, ?_, ?_⟩
  · rw [hfront]
    exact Or.inl ⟨hCU h.arc.left_mem, h.left_mem⟩
  · rw [hfront]
    exact Or.inl ⟨hCU h.arc.right_mem, h.right_mem⟩
  · rw [← hU.interior_eq_inside_frontier]
    intro z hz
    apply (mem_interior_iff_notMem_frontier (hCU hz.1)).mpr
    intro hzfront
    rw [hfront] at hzfront
    rcases hzfront with hzfront | hzA
    · have hzint : z ∈ interior D := by
        rw [hD.interior_eq_inside_frontier]
        exact h.sdiff_subset hz
      exact hzfront.2.2 hzint
    · exact Set.disjoint_left.mp hdisjoint hz.1 hzA

theorem exists_isCrosscut_subset_frontier_of_isPLBall_two
    {C D : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsPLBall 2 C) (hD : IsPLBall 2 D)
    (hCD : C ⊆ D) (htrace : (frontier C ∩ frontier D).Nontrivial)
    (hne : ¬frontier C ⊆ frontier D) :
    ∃ (A : Set (EuclideanSpace ℝ (Fin 2))) (p q : EuclideanSpace ℝ (Fin 2)),
      IsPLBall 1 A ∧ A ⊆ frontier C ∧ Schoenflies.IsCrosscut (frontier D) A p q := by
  obtain ⟨p, hp, q, hq, hpq⟩ := htrace
  obtain ⟨A, B, hcut, _, _⟩ := exists_isCutPair_isPLBall_of_isPLSphere_one
    hC.isPLSphere_frontier hp.1 hq.1 hpq
  have hbad : ¬A ⊆ frontier D ∨ ¬B ⊆ frontier D := by
    by_contra h
    push Not at h
    exact hne (hcut.union_eq.symm.subset.trans (union_subset h.1 h.2))
  have hgap (P : Set (EuclideanSpace ℝ (Fin 2)))
      (harc : Schoenflies.IsArcBetween P p q) (hPC : P ⊆ frontier C)
      (hPF : ¬P ⊆ frontier D) :
      ∃ (A : Set (EuclideanSpace ℝ (Fin 2))) (p q : EuclideanSpace ℝ (Fin 2)),
        IsPLBall 1 A ∧ A ⊆ frontier C ∧ Schoenflies.IsCrosscut (frontier D) A p q := by
    obtain ⟨Q, a, b, hQ, hQP, ha, hb, hQoff⟩ :=
      PlanarJordan.exists_isArcBetween_sdiff_pair_subset_compl harc isClosed_frontier hp.2 hq.2 hPF
    have hQC : Q ⊆ frontier C := hQP.trans hPC
    have hPL := isPLBall_of_isArc_subset_isPLSphere hC.isPLSphere_frontier hQ.isArc hQC
    refine ⟨Q, a, b, hPL, hQC,
      isJordanCurve_of_isPLSphere_one hD.isPLSphere_frontier, hQ,
      hPL.isPolyhedron.isPolygonal_of_isArcBetween hQ, ha, hb, ?_⟩
    rw [← hD.interior_eq_inside_frontier]
    intro x hx
    have hxD : x ∈ D := hCD (hC.isPolyhedron.isClosed.closure_eq ▸ frontier_subset_closure (hQC
        hx.1))
    exact (mem_interior_iff_notMem_frontier hxD).mpr (hQoff hx)
  exact hbad.elim (hgap A hcut.fst hcut.fst_subset) (hgap B hcut.snd hcut.snd_subset)

theorem exists_isPLBall_pair_with_boundary_arcs_of_isCrosscut
    {D A : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsPLBall 2 D) (hA : IsPLBall 1 A)
    {p q : EuclideanSpace ℝ (Fin 2)} (h : Schoenflies.IsCrosscut (frontier D) A p q) :
    ∃ U V : Set (EuclideanSpace ℝ (Fin 2)),
      IsPLBall 2 U ∧ IsPLBall 2 V ∧ U ∪ V = D ∧ U ∩ V = A ∧
      frontier U ⊆ frontier D ∪ A ∧ frontier V ⊆ frontier D ∪ A ∧
      A ⊆ frontier U ∧ A ⊆ frontier V ∧
      IsPLBall 1 (U ∩ frontier D) ∧ IsPLBall 1 (V ∩ frontier D) ∧
      ∀ C : Set (EuclideanSpace ℝ (Fin 2)), IsPLBall 2 C → C ⊆ D →
        Disjoint (interior C) A → C ⊆ U ∨ C ⊆ V := by
  have hpq : p ≠ q := by
    obtain ⟨f, _, hi, _, hf0, hf1⟩ := h.arc
    intro hpq
    exact zero_ne_one (hi Schoenflies.zero_mem_I Schoenflies.one_mem_I
      (hf0.trans (hpq.trans hf1.symm)))
  obtain ⟨B, C, hcut, hB, hC⟩ := exists_isCutPair_isPLBall_of_isPLSphere_one
    hD.isPLSphere_frontier h.left_mem h.right_mem hpq
  have hBU := isPLSphere_one_union_of_isCrosscut hD.isPLSphere_frontier hA h hcut
  have hCV := isPLSphere_one_union_of_isCrosscut hD.isPLSphere_frontier hA h hcut.symm
  let U := closure (Schoenflies.inside (B ∪ A))
  let V := closure (Schoenflies.inside (C ∪ A))
  have hU : IsPLBall 2 U := isPLBall_closure_inside_of_isPLSphere_one hBU
  have hV : IsPLBall 2 V := isPLBall_closure_inside_of_isPLSphere_one hCV
  have hUF : frontier U = B ∪ A := frontier_closure_inside_of_isPLSphere_one hBU
  have hVF : frontier V = C ∪ A := frontier_closure_inside_of_isPLSphere_one hCV
  refine ⟨U, V, hU, hV, ?_, PlanarJordan.closure_inside_inter_of_isCrosscut h hcut,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show U ∪ V = closure (Schoenflies.inside (frontier D)) from
      PlanarJordan.closure_inside_union_of_isCrosscut h hcut, ← hD.interior_eq_inside_frontier]
    exact hD.closure_interior
  · rw [hUF]
    exact union_subset_union_left A hcut.fst_subset
  · rw [hVF]
    exact union_subset_union_left A hcut.snd_subset
  · rw [hUF]
    exact subset_union_right
  · rw [hVF]
    exact subset_union_right
  · change IsPLBall 1 (closure (Schoenflies.inside (B ∪ A)) ∩ frontier D)
    rw [h.closure_side_inter (fun _ => Schoenflies.jordan_curve_theorem) hcut]
    exact hB
  · change IsPLBall 1 (closure (Schoenflies.inside (C ∪ A)) ∩ frontier D)
    rw [h.closure_side_inter (fun _ => Schoenflies.jordan_curve_theorem) hcut.symm]
    exact hC
  · intro E hE hED hEA
    have hjordan : ∀ S : Set Schoenflies.Plane, Schoenflies.IsJordanCurve S →
        Schoenflies.IsSeparating S := fun _ => Schoenflies.jordan_curve_theorem
    have hcover : interior E ⊆ Schoenflies.inside (B ∪ A) ∪ Schoenflies.inside (C ∪ A) := by
      rw [← h.inside_diff_eq hjordan hcut h.hasArcCollars, ← hD.interior_eq_inside_frontier]
      exact fun x hx => ⟨interior_mono hED hx, disjoint_left.mp hEA hx⟩
    have hsplit := IsPreconnected.subset_or_subset
      (hjordan _ (isJordanCurve_of_isPLSphere_one hBU)).isOpen_inside
      (hjordan _ (isJordanCurve_of_isPLSphere_one hCV)).isOpen_inside
      (h.disjoint_sides hjordan hcut) hcover hE.isConnected_interior.isPreconnected
    have hclose (P : Set (EuclideanSpace ℝ (Fin 2))) (hEP : interior E ⊆ P) :
        E ⊆ closure P := hE.closure_interior.symm.subset.trans (closure_mono hEP)
    exact hsplit.imp (hclose _) (hclose _)

theorem exists_isPLBall_pair_of_isCrosscut
    {D A : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsPLBall 2 D) (hA : IsPLBall 1 A)
    {p q : EuclideanSpace ℝ (Fin 2)} (h : Schoenflies.IsCrosscut (frontier D) A p q) :
    ∃ U V : Set (EuclideanSpace ℝ (Fin 2)),
      IsPLBall 2 U ∧ IsPLBall 2 V ∧ U ∪ V = D ∧ U ∩ V = A ∧
      frontier U ⊆ frontier D ∪ A ∧ frontier V ⊆ frontier D ∪ A ∧
      A ⊆ frontier U ∧ A ⊆ frontier V ∧
      ∀ C : Set (EuclideanSpace ℝ (Fin 2)), IsPLBall 2 C → C ⊆ D →
        Disjoint (interior C) A → C ⊆ U ∨ C ⊆ V := by
  obtain ⟨U, V, hU, hV, hu, hi, hfU, hfV, hAU, hAV, _, _, hside⟩ :=
    exists_isPLBall_pair_with_boundary_arcs_of_isCrosscut hD hA h
  exact ⟨U, V, hU, hV, hu, hi, hfU, hfV, hAU, hAV, hside⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/DiskCrosscut.lean ======
