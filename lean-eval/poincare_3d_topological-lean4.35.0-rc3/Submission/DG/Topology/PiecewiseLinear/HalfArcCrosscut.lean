-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/ArcComplementAccess.lean, DifferentialGeometry/Topology/PiecewiseLinear/ArcFirstBoundary.lean, DifferentialGeometry/Topology/PiecewiseLinear/HalfArcCrosscut.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.DiskCrosscutExtension
import Submission.DG.External.Schoenflies.JordanClosed
import Submission.DG.External.Schoenflies.AccessibleJoin
import Submission.DG.Topology.PiecewiseLinear.CircleArcs
import Submission.DG.Topology.PiecewiseLinear.IntervalHomeomorph
import Submission.DG.Topology.PiecewiseLinear.CircleFourPoints
import Submission.DG.Topology.PiecewiseLinear.PolygonalArcBall
import Submission.DG.External.Schoenflies.SquareCycle
import Submission.DG.External.Schoenflies.MatchedArc

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ArcComplementAccess.lean ======
section


open Set Metric

namespace Schoenflies

theorem PolyArc.polyAccessible_compl_start {n : ℕ} (A : PolyArc n) :
    PolyAccessible A.carrierᶜ (A.vertex 0) := by
  let K := ⋃ i ∈ (Finset.Icc 1 n : Finset ℕ), A.edge i
  have hK : IsCompact K :=
    (Finset.finite_toSet _).isCompact_biUnion fun i _ => A.isCompact_edge (i := i)
  have hpK : A.vertex 0 ∉ K := by
    simp only [K, mem_iUnion, exists_prop, Finset.mem_Icc]
    rintro ⟨i, hi, hx⟩
    exact A.vertex_notMem_edge (by omega) hi.2 (by omega) (by omega) hx
  obtain ⟨ε, hε, hball⟩ := isOpen_iff.mp hK.isClosed.isOpen_compl _ hpK
  have hnegative (c : ℝ) (hc : c < 0) : A.pt 0 c ∉ A.edge 0 := by
    intro hx
    obtain ⟨d, hd, hcd⟩ := A.mem_edge_iff.mp hx
    rw [A.pt_eq, A.pt_eq, add_right_inj] at hcd
    have hdir : A.tang 0 ≠ 0 := by
      intro hz
      have hh := A.isDirection_tang (i := 0)
      simp [Plane.IsDirection, hz] at hh
    have heq : c = d := (smul_left_injective ℝ hdir) hcd
    linarith [hd.1]
  have havoid (c : ℝ) (hc : c < 0) (hsize : |c| < ε) : A.pt 0 c ∈ A.carrierᶜ := by
    intro hx
    obtain ⟨i, hi, hxi⟩ := A.mem_carrier_iff.mp hx
    by_cases hi0 : i = 0
    · subst i
      exact hnegative c hc hxi
    · have hxball : A.pt 0 c ∈ ball (A.vertex 0) ε := by
        rw [mem_ball, A.dist_pt_vertex]
        exact hsize
      exact hball hxball (mem_iUnion₂.mpr ⟨i, Finset.mem_Icc.mpr ⟨by omega, hi⟩, hxi⟩)
  have hq := havoid (-ε / 2) (by linarith) (by rw [abs_of_neg (by linarith)]; linarith)
  refine PolyAccessible.of_openSegment hq ?_
  rintro x ⟨a, b, ha, hb, hab, rfl⟩
  have heq : a • A.vertex 0 + b • A.pt 0 (-ε / 2) = A.pt 0 (b * (-ε / 2)) := by
    rw [A.pt_eq, A.pt_eq]
    match_scalars <;> nlinarith
  rw [heq]
  apply havoid
  · exact mul_neg_of_pos_of_neg hb (by linarith)
  · rw [abs_of_neg (mul_neg_of_pos_of_neg hb (by linarith))]
    nlinarith

theorem IsArcBetween.polyAccessible_compl_left {A : Set Plane} {a b : Plane}
    (hA : IsArcBetween A a b) (hpoly : IsPolygonal A) : PolyAccessible Aᶜ a := by
  obtain ⟨n, P, hP, hp, -⟩ := isPolyArcCarrier_of_isPolygonal hA hpoly
  simpa only [hP, hp] using P.polyAccessible_compl_start

end Schoenflies
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ArcComplementAccess.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ArcFirstBoundary.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLHomeomorphOn.exists_initial_subarc_to_frontier
    {γ : ℝ → E} {P D : Set E} (hγ : IsPLHomeomorphOn γ (Icc 0 1) P)
    (hD : IsClosed D) (h0 : γ 0 ∈ interior D) (h1 : γ 1 ∉ interior D) :
    ∃ (R : Set E) (δ : ℝ → E), IsPLHomeomorphOn δ (Icc 0 1) R ∧
      R ⊆ P ∩ D ∧ δ 0 = γ 0 ∧ δ 1 ∈ frontier D ∧
      R ∩ frontier D = {δ 1} := by
  have hc := hγ.isPiecewiseAffineOn.continuousOn
  have hT : IsCompact (Icc (0 : ℝ) 1 ∩ γ ⁻¹' (interior D)ᶜ) :=
    isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isOpen_interior.isClosed_compl)
      inter_subset_left
  obtain ⟨t, ht, hmin⟩ := hT.exists_isLeast ⟨1, by norm_num, h1⟩
  have ht0 : 0 < t := lt_of_le_of_ne ht.1.1 fun heq => ht.2 (heq ▸ h0)
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc le_rfl ht.1.2
  have hbefore : ∀ u ∈ Ico (0 : ℝ) t, γ u ∈ interior D := by
    intro u hu
    by_contra h
    exact hu.2.not_ge (hmin ⟨⟨hu.1, hu.2.le.trans ht.1.2⟩, h⟩)
  have hclosed : IsClosed (Icc (0 : ℝ) t ∩ γ ⁻¹' D) :=
    (hc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc hD
  have hinside : Icc (0 : ℝ) t ⊆ γ ⁻¹' D := by
    have hcl := closure_minimal
      (show Ico (0 : ℝ) t ⊆ Icc 0 t ∩ γ ⁻¹' D from fun u hu =>
        ⟨⟨hu.1, hu.2.le⟩, show γ u ∈ D from interior_subset (hbefore u hu)⟩) hclosed
    rw [closure_Ico ht0.ne] at hcl
    exact hcl.trans inter_subset_right
  have htfr : γ t ∈ frontier D := by
    rw [hD.frontier_eq]
    exact ⟨hinside ⟨ht0.le, le_rfl⟩, ht.2⟩
  let R := γ '' Icc (0 : ℝ) t
  have hR : IsPLHomeomorphOn γ (Icc 0 t) R :=
    hγ.restrict (isPLBall_Icc ht0).isPolyhedron hsub
  obtain ⟨φ, hφ, hφ0, hφ1⟩ :=
    exists_isPLHomeomorphOn_Icc_map_endpoints zero_lt_one ht0
  refine ⟨R, γ ∘ φ, hφ.trans hR, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨hγ.bijOn.mapsTo (hsub hu), hinside hu⟩
  · simp only [Function.comp_apply, hφ0]
  · simpa only [Function.comp_apply, hφ1] using htfr
  · simp only [Function.comp_apply, hφ1]
    apply Subset.antisymm
    · rintro _ ⟨⟨u, hu, rfl⟩, hufr⟩
      have hut : u = t := by
        by_contra hne
        exact hufr.2 (hbefore u ⟨hu.1, lt_of_le_of_ne hu.2 hne⟩)
      simp only [hut, mem_singleton_iff]
    · rintro _ rfl
      exact ⟨⟨t, ⟨ht0.le, le_rfl⟩, rfl⟩, htfr⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ArcFirstBoundary.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/HalfArcCrosscut.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem IsPLHomeomorphOn.exists_crosscut_extension_of_boundary_singleton
    {D A : Set Plane} (hD : IsPLBall 2 D) {η : ℝ → Plane}
    (hη : IsPLHomeomorphOn η (Icc 0 1) A) (hAD : A ⊆ D)
    (hmeet : A ∩ frontier D = {η 0}) :
    ∃ (Q R : Set Plane) (γ : ℝ → Plane),
      IsPLHomeomorphOn γ (Icc 0 1) Q ∧ Q = A ∪ R ∧ Q ⊆ D ∧
      A ∩ R = {η 1} ∧ γ 0 = η 0 ∧ γ (1 / 2) = η 1 ∧
      γ '' Icc (0 : ℝ) (1 / 2) = A ∧ Q ∩ frontier D = {γ 0, γ 1} := by
  have hA : IsPLBall 1 A := (isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hη
  have harc : Schoenflies.IsArcBetween A (η 0) (η 1) :=
    ⟨η, hη.isPiecewiseAffineOn.continuousOn, hη.bijOn.injOn, hη.image_eq, rfl, rfl⟩
  have hη0 : η 0 ∈ A := hη.bijOn.mapsTo (by norm_num)
  have hη1 : η 1 ∈ A := hη.bijOn.mapsTo (by norm_num)
  have h1int : η 1 ∈ interior D := by
    apply (mem_interior_iff_notMem_frontier (hAD hη1)).mpr
    intro hfr
    exact harc.ne (hmeet.subset ⟨hη1, hfr⟩).symm
  obtain ⟨z, hz⟩ := (ne_univ_iff_exists_notMem D).mp hD.isPolyhedron.isCompact.ne_univ
  have hzA : z ∉ A := fun h => hz (hAD h)
  have h1z : η 1 ≠ z := fun heq => hz (heq ▸ hAD hη1)
  obtain ⟨P, hPpoly, hParc, hPavoid⟩ := Schoenflies.exists_simple_arc_of_polyAccessible
    hA.isPolyhedron.isClosed.isOpen_compl (Schoenflies.arc_complement harc.isArc).isPreconnected
    h1z (harc.reverse.polyAccessible_compl_left (isPolygonal_of_isPLBall_one hA))
    (Schoenflies.polyAccessible_of_mem hzA)
  obtain ⟨δ, hδ, hδ0, hδ1⟩ := exists_isPLHomeomorphOn_Icc_of_isArcBetween
    (isPLBall_one_of_isArcBetween_of_isPolygonal hParc hPpoly) hParc
  obtain ⟨R, α, hα, hRPD, hα0, hα1, hRfr⟩ := hδ.exists_initial_subarc_to_frontier
    hD.isPolyhedron.isClosed (hδ0.symm ▸ h1int)
    (by rw [hδ1]; exact fun h => hz (interior_subset h))
  have hαstart : α 0 = η 1 := hα0.trans hδ0
  have hAR : A ∩ R = {η 1} := by
    apply Subset.antisymm
    · rintro x ⟨hxA, hxR⟩
      by_contra hx1
      have hxz : x ≠ z := fun heq => hzA (heq ▸ hxA)
      exact hPavoid ⟨(hRPD hxR).1, by simp only [mem_insert_iff, mem_singleton_iff]; tauto⟩ hxA
    · rintro _ rfl
      exact ⟨hη1, hαstart ▸ hα.bijOn.mapsTo (by norm_num)⟩
  obtain ⟨γ, hγ, hγ0, hγmid, hγ1⟩ :=
    exists_isPLHomeomorphOn_Icc_concat hη hα hαstart hAR
  refine ⟨A ∪ R, R, γ, hγ, rfl, union_subset hAD (hRPD.trans inter_subset_right),
    hAR, hγ0, hγmid, ?_, ?_⟩
  · have hγarc : Schoenflies.IsArcBetween (A ∪ R) (γ 0) (γ 1) :=
      ⟨γ, hγ.isPiecewiseAffineOn.continuousOn, hγ.bijOn.injOn, hγ.image_eq, rfl, rfl⟩
    have hprefix : Schoenflies.IsArcBetween (γ '' Icc (0 : ℝ) (1 / 2)) (η 0) (η 1) := by
      simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), hγ0, hγmid] using
        Schoenflies.isArcBetween_subarc_of_injOn_I hγ.isPiecewiseAffineOn.continuousOn
          hγ.bijOn.injOn (by norm_num : (0 : ℝ) ∈ Icc 0 1)
          (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1) (by norm_num : (0 : ℝ) ≠ 1 / 2)
    exact (harc.eq_of_subset_arc hprefix hγarc subset_union_left
      ((image_mono (Icc_subset_Icc le_rfl (by norm_num))).trans hγ.image_eq.subset)).symm
  · rw [union_inter_distrib_right, hmeet, hRfr, hγ0, hγ1]
    rfl

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/HalfArcCrosscut.lean ======
