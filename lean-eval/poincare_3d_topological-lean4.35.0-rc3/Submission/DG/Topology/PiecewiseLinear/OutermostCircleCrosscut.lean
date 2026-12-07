-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/ArcSubinterval.lean, DifferentialGeometry/Topology/PiecewiseLinear/DiskCrosscutContainment.lean, DifferentialGeometry/Topology/PiecewiseLinear/InnermostBoundaryDisk.lean, DifferentialGeometry/Topology/PiecewiseLinear/OutermostCircleCrosscut.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.CircleFourPoints
import Submission.DG.Topology.PiecewiseLinear.FourArcSphere
import Submission.DG.Topology.PiecewiseLinear.LoopTheoremDiskCircleStep
import Submission.DG.Topology.PiecewiseLinear.CircleDiskSubarc
import Submission.DG.Topology.PiecewiseLinear.SurfaceDiskSeparation
import Submission.DG.Topology.PiecewiseLinear.BigonBoundaryCrossing
import Submission.DG.Topology.PiecewiseLinear.DiskCrosscutPair

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ArcSubinterval.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_subarc_between_points {A : Set E} {η : ℝ → E}
    (hη : IsPLHomeomorphOn η (Icc 0 1) A) {p q : E} (hp : p ∈ A) (hq : q ∈ A) (hpq : p ≠ q) :
    ∃ (C : Set E) (γ : ℝ → E), IsPLHomeomorphOn γ (Icc 0 1) C ∧
      γ 0 = p ∧ γ 1 = q ∧ C ⊆ A ∧
      (C = A → ({p, q} : Set E) = {η 0, η 1}) ∧ (η 0 ∈ C → η 1 ∈ C → C = A) := by
  have hordered : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∃ (C : Set E) (γ : ℝ → E), IsPLHomeomorphOn γ (Icc 0 1) C ∧
        γ 0 = η a ∧ γ 1 = η b ∧ C ⊆ A ∧
        (C = A → ({η a, η b} : Set E) = {η 0, η 1}) ∧
        (η 0 ∈ C → η 1 ∈ C → C = A) := by
    intro a b ha0 hab hb1
    let C := η '' Icc a b
    let γ := fun t : ℝ => η ((b - a) * t + a)
    have hγ : IsPLHomeomorphOn γ (Icc 0 1) C :=
      isPLHomeomorphOn_comp_mul_add_Icc hη ha0 hab hb1
    have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha0 hb1
    have hlimits : η 0 ∈ C → η 1 ∈ C → a = 0 ∧ b = 1 := by
      rintro ⟨u, hu, huη⟩ ⟨v, hv, hvη⟩
      have hu0 := hη.bijOn.injOn (hsub hu) (by norm_num) huη
      have hv1 := hη.bijOn.injOn (hsub hv) (by norm_num) hvη
      rw [hu0] at hu
      rw [hv1] at hv
      exact ⟨le_antisymm hu.1 ha0, le_antisymm hb1 hv.2⟩
    refine ⟨C, γ, hγ, ?_, ?_, (image_mono hsub).trans hη.image_eq.subset, ?_, ?_⟩
    · change η ((b - a) * 0 + a) = η a
      rw [mul_zero, zero_add]
    · change η ((b - a) * 1 + a) = η b
      rw [mul_one, sub_add_cancel]
    · intro hCA
      have h0C : η 0 ∈ C := hCA.symm ▸ hη.bijOn.mapsTo (by norm_num)
      have h1C : η 1 ∈ C := hCA.symm ▸ hη.bijOn.mapsTo (by norm_num)
      obtain ⟨ha, hb⟩ := hlimits h0C h1C
      rw [ha, hb]
    · intro h0C h1C
      obtain ⟨ha, hb⟩ := hlimits h0C h1C
      change η '' Icc a b = A
      rw [ha, hb, hη.image_eq]
  obtain ⟨a, ha, hηa⟩ := hη.bijOn.surjOn hp
  obtain ⟨b, hb, hηb⟩ := hη.bijOn.surjOn hq
  have hab : a ≠ b := fun h => hpq (hηa.symm.trans ((congrArg η h).trans hηb))
  rcases hab.lt_or_gt with hab | hba
  · obtain ⟨C, γ, hγ, hγ0, hγ1, hCA, hends, hfull⟩ := hordered a b ha.1 hab hb.2
    refine ⟨C, γ, hγ, hγ0.trans hηa, hγ1.trans hηb, hCA, ?_, hfull⟩
    intro h
    simpa only [hηa, hηb] using hends h
  · obtain ⟨C, γ, hγ, hγ0, hγ1, hCA, hends, hfull⟩ := hordered b a hb.1 hba ha.2
    refine ⟨C, fun t => γ (1 - t), isPLHomeomorphOn_comp_one_sub hγ, ?_, ?_, hCA, ?_, hfull⟩
    · simpa only [sub_zero] using hγ1.trans hηa
    · simpa only [sub_self] using hγ0.trans hηb
    · intro h
      exact (Set.pair_comm p q).trans (by simpa only [hηa, hηb] using hends h)

theorem exists_subarc_between_interior_points {A : Set E} {η : ℝ → E}
    (hη : IsPLHomeomorphOn η (Icc 0 1) A) {p q : E}
    (hp : p ∈ A \ {η 0, η 1}) (hq : q ∈ A \ {η 0, η 1}) (hpq : p ≠ q) :
    ∃ (C : Set E) (γ : ℝ → E), IsPLHomeomorphOn γ (Icc 0 1) C ∧
      γ 0 = p ∧ γ 1 = q ∧ C ⊆ A \ {η 0, η 1} := by
  have hordered : ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      ∃ (C : Set E) (γ : ℝ → E), IsPLHomeomorphOn γ (Icc 0 1) C ∧
        γ 0 = η a ∧ γ 1 = η b ∧ C ⊆ A \ {η 0, η 1} := by
    intro a b ha hab hb
    have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.le hb.le
    refine ⟨η '' Icc a b, fun t => η ((b - a) * t + a),
      isPLHomeomorphOn_comp_mul_add_Icc hη ha.le hab hb.le, ?_, ?_, ?_⟩
    · change η ((b - a) * 0 + a) = η a
      rw [mul_zero, zero_add]
    · change η ((b - a) * 1 + a) = η b
      rw [mul_one, sub_add_cancel]
    · rintro x ⟨t, ht, rfl⟩
      refine ⟨hη.bijOn.mapsTo (hsub ht), ?_⟩
      rintro (h0 | h1)
      · have ht0 := hη.bijOn.injOn (hsub ht) (by norm_num) h0
        exact (ha.trans_le ht.1).ne' ht0
      · have ht1 := hη.bijOn.injOn (hsub ht) (by norm_num) h1
        exact (ht.2.trans_lt hb).ne ht1
  obtain ⟨a, ha, hηa⟩ := hη.bijOn.surjOn hp.1
  obtain ⟨b, hb, hηb⟩ := hη.bijOn.surjOn hq.1
  have ha0 : 0 < a := lt_of_le_of_ne ha.1 (by
    intro h0
    exact hp.2 (Or.inl (hηa.symm.trans (congrArg η h0.symm))))
  have ha1 : a < 1 := lt_of_le_of_ne ha.2 (by
    intro h1
    exact hp.2 (Or.inr (hηa.symm.trans (congrArg η h1))))
  have hb0 : 0 < b := lt_of_le_of_ne hb.1 (by
    intro h0
    exact hq.2 (Or.inl (hηb.symm.trans (congrArg η h0.symm))))
  have hb1 : b < 1 := lt_of_le_of_ne hb.2 (by
    intro h1
    exact hq.2 (Or.inr (hηb.symm.trans (congrArg η h1))))
  have hab : a ≠ b := fun h => hpq (hηa.symm.trans ((congrArg η h).trans hηb))
  rcases hab.lt_or_gt with hab | hba
  · obtain ⟨C, γ, hγ, hγ0, hγ1, hC⟩ := hordered a b ha0 hab hb1
    exact ⟨C, γ, hγ, hγ0.trans hηa, hγ1.trans hηb, hC⟩
  · obtain ⟨C, γ, hγ, hγ0, hγ1, hC⟩ := hordered b a hb0 hba ha1
    refine ⟨C, fun t => γ (1 - t), isPLHomeomorphOn_comp_one_sub hγ, ?_, ?_, hC⟩
    · simpa only [sub_zero] using hγ1.trans hηa
    · simpa only [sub_self] using hγ0.trans hηb

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ArcSubinterval.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/DiskCrosscutContainment.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLHomeomorphOn.exists_disk_subset_of_circle_subset {D₀ J : Set E}
    {q₀ : (Fin 3 → ℝ) → E} (hq₀ : IsPLHomeomorphOn q₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀)
    (hJ : IsPLSphere 1 J) (hJD₀ : J ⊆ D₀) :
    ∃ (D : Set E) (q : (Fin 3 → ℝ) → E), IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧
      D ⊆ D₀ ∧ q '' stdSimplexBoundary 2 = J := by
  obtain ⟨Pl, ρ, hPl, hρ, -⟩ := hq₀.exists_planarModel
  let σ := Function.invFunOn ρ Pl
  have hσ : IsPLHomeomorphOn σ D₀ Pl := hρ.symm
  have hJp : IsPLSphere 1 (σ '' J) :=
    hJ.of_isPLHomeomorphOn (hσ.restrict hJ.isPolyhedron hJD₀)
  have hPlinside : closure (Schoenflies.inside (frontier Pl)) = Pl :=
    PlanarJordan.closure_inside_frontier_eq_of_isCompact hPl.isPolyhedron.isCompact
      (isJordanCurve_of_isPLSphere_one hPl.isPLSphere_frontier) hPl.interior_nonempty
  have hinside := PlanarJordan.inside_subset_of_subset_closure_inside
    (Schoenflies.jordan_curve_theorem (isJordanCurve_of_isPLSphere_one hPl.isPLSphere_frontier))
    (Schoenflies.jordan_curve_theorem (isJordanCurve_of_isPLSphere_one hJp))
    (by rw [hPlinside]; exact (image_mono hJD₀).trans hσ.image_eq.subset)
  let Q := closure (Schoenflies.inside (σ '' J))
  have hQ : IsPLBall 2 Q := isPLBall_closure_inside_of_isPLSphere_one hJp
  have hQPl : Q ⊆ Pl := (closure_mono hinside).trans hPlinside.subset
  have hQpoly := hQ.isPolyhedron
  obtain ⟨r, hr⟩ := hQ
  have hρJ : ρ '' (σ '' J) = J := by
    rw [image_image]
    exact (image_congr fun y hy => hρ.bijOn.invOn_invFunOn.2 (hJD₀ hy)).trans (image_id' J)
  refine ⟨ρ '' Q, ρ ∘ r, hr.trans (hρ.restrict hQpoly hQPl),
    (image_mono hQPl).trans hρ.image_eq.subset, ?_⟩
  rw [image_comp, hr.image_stdSimplexBoundary_eq_frontier (n := 1),
    frontier_closure_inside_of_isPLSphere_one hJp, hρJ]

theorem IsPLHomeomorphOn.disk_inter_boundary_subset_boundary {D D₀ : Set E}
    {q q₀ : (Fin 3 → ℝ) → E} (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hq₀ : IsPLHomeomorphOn q₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀) (hDD₀ : D ⊆ D₀) :
    D ∩ (q₀ '' stdSimplexBoundary 2) ⊆ q '' stdSimplexBoundary 2 := by
  obtain ⟨Pl, ρ, hPl, hρ, hρbd⟩ := hq₀.exists_planarModel
  let σ := Function.invFunOn ρ Pl
  have hσ : IsPLHomeomorphOn σ D₀ Pl := hρ.symm
  have hD : IsPLBall 2 D := ⟨q, hq⟩
  have hq' := hq.trans (hσ.restrict hD.isPolyhedron hDD₀)
  have hDpPl : σ '' D ⊆ Pl := (image_mono hDD₀).trans hσ.image_eq.subset
  rintro x ⟨hxD, hxJ₀⟩
  have hxPl : σ x ∈ frontier Pl := by
    obtain ⟨z, hz, hzx⟩ := hρbd.symm.subset hxJ₀
    rw [← hzx]
    change Function.invFunOn ρ Pl (ρ z) ∈ frontier Pl
    rw [hρ.bijOn.invOn_invFunOn.1 (hPl.isPolyhedron.isClosed.frontier_subset hz)]
    exact hz
  have hxDp : σ x ∈ frontier (σ '' D) :=
    ⟨subset_closure (mem_image_of_mem σ hxD), fun hxint => hxPl.2 (interior_mono hDpPl hxint)⟩
  rw [← hq'.image_stdSimplexBoundary_eq_frontier (n := 1)] at hxDp
  obtain ⟨a, ha, hax⟩ := hxDp
  have hax' : q a = x := hσ.bijOn.injOn (hDD₀ (hq.bijOn.mapsTo ha.1)) (hDD₀ hxD) hax
  exact ⟨a, ha, hax'⟩

theorem IsPLHomeomorphOn.exists_disk_between_proper_arc_and_boundary_arc {D₀ A B : Set E}
    {q₀ : (Fin 3 → ℝ) → E} (hq₀ : IsPLHomeomorphOn q₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀)
    {γ δ : ℝ → E} (hγ : IsPLHomeomorphOn γ (Icc 0 1) A)
    (hδ : IsPLHomeomorphOn δ (Icc 0 1) B) (hδ0 : δ 0 = γ 0) (hδ1 : δ 1 = γ 1)
    (hAD₀ : A ⊆ D₀) (hBJ₀ : B ⊆ q₀ '' stdSimplexBoundary 2)
    (hAJ₀ : A ∩ (q₀ '' stdSimplexBoundary 2) = {γ 0, γ 1}) :
    ∃ (D : Set E) (q : (Fin 3 → ℝ) → E), IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧
      D ⊆ D₀ ∧ q '' stdSimplexBoundary 2 = A ∪ B ∧ D ∩ (q₀ '' stdSimplexBoundary 2) = B := by
  have hendsB : ({γ 0, γ 1} : Set E) ⊆ B := by
    rw [← hδ0, ← hδ1]
    exact pair_subset (hδ.bijOn.mapsTo (by norm_num)) (hδ.bijOn.mapsTo (by norm_num))
  have hAB : A ∩ B = {γ 0, γ 1} := Subset.antisymm
    (fun x hx => hAJ₀.subset ⟨hx.1, hBJ₀ hx.2⟩)
    (fun x hx => ⟨(pair_subset (hγ.bijOn.mapsTo (by norm_num))
      (hγ.bijOn.mapsTo (by norm_num))) hx, hendsB hx⟩)
  have hJ : IsPLSphere 1 (A ∪ B) :=
    isPLSphere_one_union_of_isPLHomeomorphOn_Icc hγ hδ hδ0 hδ1 hAB
  have hJ₀D₀ : q₀ '' stdSimplexBoundary 2 ⊆ D₀ := by
    rw [← hq₀.image_eq]
    exact image_mono fun x hx => hx.1
  obtain ⟨D, q, hq, hDD₀, hqJ⟩ := hq₀.exists_disk_subset_of_circle_subset hJ
    (union_subset hAD₀ (hBJ₀.trans hJ₀D₀))
  have hsmall := hq.disk_inter_boundary_subset_boundary hq₀ hDD₀
  refine ⟨D, q, hq, hDD₀, hqJ, Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hxD, hxJ₀⟩
    have hxJ := hqJ.subset (hsmall ⟨hxD, hxJ₀⟩)
    rcases hxJ with hxA | hxB
    · exact hendsB (hAJ₀.subset ⟨hxA, hxJ₀⟩)
    · exact hxB
  · intro x hxB
    obtain ⟨a, ha, hax⟩ := hqJ.symm.subset (Or.inr hxB)
    exact ⟨hax ▸ hq.bijOn.mapsTo ha.1, hBJ₀ hxB⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/DiskCrosscutContainment.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/InnermostBoundaryDisk.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_innermost_disk_with_boundary_subarc
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces] (hL : IsCombinatorialManifold 2 L)
    {D₀ B₀ R₀ : Set E} {q₀ : (Fin 3 → ℝ) → E}
    (hq₀ : IsPLHomeomorphOn q₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀)
    (hD₀L : D₀ ⊆ L.space) {β₀ δ₀ : ℝ → E}
    (hβ₀ : IsPLHomeomorphOn β₀ (Icc 0 1) B₀) (hδ₀ : IsPLHomeomorphOn δ₀ (Icc 0 1) R₀)
    (hδ₀0 : δ₀ 0 = β₀ 0) (hδ₀1 : δ₀ 1 = β₀ 1)
    (hB₀R₀ : B₀ ∩ R₀ = {β₀ 0, β₀ 1}) (hq₀B : q₀ '' stdSimplexBoundary 2 = B₀ ∪ R₀)
    {ι : Type*} {F : ι → Set E} (hF : ∀ i, IsPLSphere 1 (F i)) (hFL : ∀ i, F i ⊆ L.space)
    (hdis : Pairwise fun i j => Disjoint (F i) (F j))
    (hfinite : (R₀ ∩ ⋃ i, F i).Finite) (hno : ∀ i, ¬ F i ⊆ D₀)
    (i₀ : ι) (hB₀F : B₀ ⊆ F i₀) :
    ∃ (i : ι) (B R D : Set E) (q : (Fin 3 → ℝ) → E) (β δ : ℝ → E),
      IsPLHomeomorphOn β (Icc 0 1) B ∧ IsPLHomeomorphOn δ (Icc 0 1) R ∧
      δ 0 = β 0 ∧ δ 1 = β 1 ∧ B ⊆ F i ∧ R ⊆ R₀ ∧ B ∩ R = {β 0, β 1} ∧
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ D₀ ∧ D ∩ R₀ = R ∧
      q '' stdSimplexBoundary 2 = B ∪ R ∧ ∀ j, Disjoint (D \ (B ∪ R)) (F j) := by
  classical
  let Z := ⋃ i, F i
  let P := fun (i : ι) (B R D : Set E) (q : (Fin 3 → ℝ) → E) (β δ : ℝ → E) =>
    IsPLHomeomorphOn β (Icc 0 1) B ∧ IsPLHomeomorphOn δ (Icc 0 1) R ∧
      δ 0 = β 0 ∧ δ 1 = β 1 ∧ B ⊆ F i ∧ R ⊆ R₀ ∧ B ∩ R = {β 0, β 1} ∧
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ D₀ ∧ D ∩ R₀ = R ∧
      q '' stdSimplexBoundary 2 = B ∪ R
  have hR₀D₀ : R₀ ⊆ D₀ := by
    intro x hx
    obtain ⟨a, ha, hax⟩ := hq₀B.symm.subset (Or.inr hx)
    exact hax ▸ hq₀.bijOn.mapsTo ha.1
  have hinit : P i₀ B₀ R₀ D₀ q₀ β₀ δ₀ :=
    ⟨hβ₀, hδ₀, hδ₀0, hδ₀1, hB₀F, Subset.rfl, hB₀R₀, hq₀, Subset.rfl,
      inter_eq_right.mpr hR₀D₀, hq₀B⟩
  have hex : ∃ n, ∃ (i : ι) (B R D : Set E) (q : (Fin 3 → ℝ) → E) (β δ : ℝ → E),
      P i B R D q β δ ∧ (R ∩ Z).ncard = n := ⟨_, i₀, B₀, R₀, D₀, q₀, β₀, δ₀, hinit, rfl⟩
  obtain ⟨i, B, R, D, q, β, δ, hdata, hn⟩ := Nat.find_spec hex
  obtain ⟨hβ, hδ, hδ0, hδ1, hBF, hRR₀, hBR, hq, hDD₀, hDR₀, hqB⟩ := hdata
  have hBD : B ⊆ D := by
    intro x hx
    obtain ⟨a, ha, hax⟩ := hqB.symm.subset (Or.inl hx)
    exact hax ▸ hq.bijOn.mapsTo ha.1
  have hRJ : R ⊆ q '' stdSimplexBoundary 2 := subset_union_right.trans hqB.symm.subset
  refine ⟨i, B, R, D, q, β, δ, hβ, hδ, hδ0, hδ1, hBF, hRR₀, hBR,
    hq, hDD₀, hDR₀, hqB, fun j => ?_⟩
  apply Set.disjoint_left.mpr
  rintro x ⟨hxD, hxJ⟩ hxF
  have hD : IsPLBall 2 D := ⟨q, hq⟩
  have hboundary : D ∩ closure (L.space \ D) = B ∪ R :=
    (hL.inter_closure_sdiff_disk L hq (hDD₀.trans hD₀L)).trans hqB
  have hrel : Disjoint (F j) B ∨ B ⊆ F j := by
    by_cases hji : j = i
    · exact Or.inr (hji.symm ▸ hBF)
    · exact Or.inl ((hdis hji).mono_right hBF)
  have hjfin : (F j ∩ R).Finite := hfinite.subset fun y hy =>
    ⟨hRR₀ hy.2, mem_iUnion.mpr ⟨j, hy.1⟩⟩
  have hjnot : ¬ F j ⊆ D := fun hjD => hno j (hjD.trans hDD₀)
  obtain ⟨A, α, hα, hAFD, hα0R, hα1R, hAR, hopen, -⟩ :=
    exists_crossing_subarc_ending_on_boundary_arc (hF j) (hFL j) hD.isPolyhedron.isClosed
      hboundary hβ hBR hrel hjfin hjnot ⟨hxF, hxD, hxJ⟩
  have hαne : α 0 ≠ α 1 := fun heq => zero_ne_one
    (hα.bijOn.injOn (by norm_num) (by norm_num) heq)
  obtain ⟨R', δ', hδ', hδ'0, hδ'1, hR'R, hfullends, hfull⟩ :=
    exists_subarc_between_points hδ hα0R hα1R hαne
  have hendsR' : ({α 0, α 1} : Set E) ⊆ R' := by
    rw [← hδ'0, ← hδ'1]
    exact pair_subset (hδ'.bijOn.mapsTo (by norm_num)) (hδ'.bijOn.mapsTo (by norm_num))
  have hAJ : A ∩ (q '' stdSimplexBoundary 2) = {α 0, α 1} := by
    apply Subset.antisymm
    · rintro y ⟨hyA, hyJ⟩
      by_contra hy
      exact (hopen ⟨hyA, hy⟩).2 (hqB.subset hyJ)
    · intro y hy
      exact ⟨(pair_subset (hα.bijOn.mapsTo (by norm_num)) (hα.bijOn.mapsTo (by norm_num))) hy,
        hRJ ((pair_subset hα0R hα1R) hy)⟩
  obtain ⟨D', q', hq', hD'D, hq'B, hD'J⟩ :=
    hq.exists_disk_between_proper_arc_and_boundary_arc
      hα hδ' hδ'0 hδ'1 (fun y hy => (hAFD hy).2) (hR'R.trans hRJ) hAJ
  have hAR' : A ∩ R' = {α 0, α 1} := Subset.antisymm
    (fun y hy => hAR.subset ⟨hy.1, hR'R hy.2⟩)
    (fun y hy => ⟨(pair_subset (hα.bijOn.mapsTo (by norm_num))
      (hα.bijOn.mapsTo (by norm_num))) hy, hendsR' hy⟩)
  have hD'R₀ : D' ∩ R₀ = R' := by
    apply Subset.antisymm
    · rintro y ⟨hyD', hyR₀⟩
      exact hD'J.subset ⟨hyD', hRJ (hDR₀.subset ⟨hD'D hyD', hyR₀⟩)⟩
    · intro y hyR'
      obtain ⟨a, ha, hay⟩ := hq'B.symm.subset (Or.inr hyR')
      exact ⟨hay ▸ hq'.bijOn.mapsTo ha.1, hRR₀ (hR'R hyR')⟩
  have hproper : R' ≠ R := by
    intro hEq
    have hends : ({α 0, α 1} : Set E) = {β 0, β 1} := by
      simpa only [hδ0, hδ1] using hfullends hEq
    have hα0B : α 0 ∈ B := (pair_subset (hβ.bijOn.mapsTo (by norm_num))
      (hβ.bijOn.mapsTo (by norm_num))) (hends.subset (by simp))
    have hji : j = i := by
      by_contra hji
      exact Set.disjoint_left.mp (hdis hji)
        (hAFD (hα.bijOn.mapsTo (by norm_num))).1 (hBF hα0B)
    have hAB : A ∩ B = {α 0, α 1} := by
      apply Subset.antisymm
      · rintro y ⟨hyA, hyB⟩
        by_contra hy
        exact (hopen ⟨hyA, hy⟩).2 (Or.inl hyB)
      · intro y hy
        exact ⟨(pair_subset (hα.bijOn.mapsTo (by norm_num))
          (hα.bijOn.mapsTo (by norm_num))) hy,
          (pair_subset (hβ.bijOn.mapsTo (by norm_num))
            (hβ.bijOn.mapsTo (by norm_num))) (hends.subset hy)⟩
    have hcircle : IsPLSphere 1 (A ∪ B) := by
      rcases Set.pair_eq_pair_iff.mp hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact isPLSphere_one_union_of_isPLHomeomorphOn_Icc hα hβ h0.symm h1.symm hAB
      · apply isPLSphere_one_union_of_isPLHomeomorphOn_Icc hα
          (isPLHomeomorphOn_comp_one_sub hβ) _ _ hAB
        · simpa only [sub_zero] using h0.symm
        · simpa only [sub_self] using h1.symm
    have hAFi : A ⊆ F i := fun y hy => hji ▸ (hAFD hy).1
    have hEqF := eq_of_subset_of_isPLSphere_one hcircle (hF i) (union_subset hAFi hBF)
    exact hno i (hEqF.symm.subset.trans
      ((union_subset (fun y hy => (hAFD hy).2) hBD).trans hDD₀))
  have hδ0Z : δ 0 ∈ Z := by
    rw [hδ0]
    exact mem_iUnion.mpr ⟨i, hBF (hβ.bijOn.mapsTo (by norm_num))⟩
  have hδ1Z : δ 1 ∈ Z := by
    rw [hδ1]
    exact mem_iUnion.mpr ⟨i, hBF (hβ.bijOn.mapsTo (by norm_num))⟩
  obtain ⟨z, hzR, hzZ, hzR'⟩ : ∃ z, z ∈ R ∧ z ∈ Z ∧ z ∉ R' := by
    by_cases h0 : δ 0 ∈ R'
    · exact ⟨δ 1, hδ.bijOn.mapsTo (by norm_num), hδ1Z, fun h1 => hproper (hfull h0 h1)⟩
    · exact ⟨δ 0, hδ.bijOn.mapsTo (by norm_num), hδ0Z, h0⟩
  have hfin : (R ∩ Z).Finite := hfinite.subset fun y hy => ⟨hRR₀ hy.1, hy.2⟩
  have hlt : (R' ∩ Z).ncard < (R ∩ Z).ncard := Set.ncard_lt_ncard
    (ssubset_of_subset_not_subset (fun y hy => ⟨hR'R hy.1, hy.2⟩)
      (fun h => hzR' (h ⟨hzR, hzZ⟩).1)) hfin
  have hnew : P j A R' D' q' α δ' :=
    ⟨hα, hδ', hδ'0, hδ'1, fun y hy => (hAFD hy).1, hR'R.trans hRR₀, hAR',
      hq', hD'D.trans hDD₀, hD'R₀, hq'B⟩
  have hmin := Nat.find_min' hex ⟨j, A, R', D', q', α, δ', hnew, rfl⟩
  omega

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/InnermostBoundaryDisk.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/OutermostCircleCrosscut.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem HasPLCurveCrossingOnAt.swap {S A B : Set E} {x : E}
    (hc : HasPLCurveCrossingOnAt S A B x) : HasPLCurveCrossingOnAt S B A x := by
  obtain ⟨U, V, φ, T, P, Q, hU, hV, hxU, hφ, hφx, hT, hP, hQ, hPT, hQT, hPQ, hloc⟩ := hc
  refine ⟨U, V, φ, T, Q, P, hU, hV, hxU, hφ, hφx, hT, hQ, hP, hQT, hPT,
    (inf_comm Q P).trans hPQ, ?_⟩
  filter_upwards [hloc] with y hy using ⟨hy.1, hy.2.2, hy.2.1⟩

variable [FiniteDimensional ℝ E]

theorem exists_boundary_arc_avoiding_disjoint_circles
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces] (hL : IsCombinatorialManifold 2 L)
    {D J : Set E} {q : (Fin 3 → ℝ) → E} (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hDJ : q '' stdSimplexBoundary 2 = J) (hDL : D ⊆ L.space)
    {ι : Type*} {F : ι → Set E} (hF : ∀ i, IsPLSphere 1 (F i)) (hFL : ∀ i, F i ⊆ L.space)
    (hdis : Pairwise fun i j => Disjoint (F i) (F j))
    (hfinite : (J ∩ ⋃ i, F i).Finite) (hno : ∀ i, ¬ F i ⊆ D)
    (hcross : ∀ i, ∀ x ∈ J ∩ F i, HasPLCurveCrossingOnAt L.space J (F i) x)
    (hmeet : (J ∩ ⋃ i, F i).Nonempty) :
    ∃ (i : ι) (B : Set E) (η : ℝ → E), IsPLHomeomorphOn η (Icc 0 1) B ∧
      B ⊆ J ∧ ({η 0, η 1} : Set E) ⊆ F i ∧ B ∩ (⋃ j, F j) = {η 0, η 1} := by
  obtain ⟨p, hpJ, hpF⟩ := hmeet
  obtain ⟨i₀, hpi₀⟩ := mem_iUnion.mp hpF
  have hcl := (hcross i₀ p ⟨hpJ, hpi₀⟩).swap.mem_closure_inter_diskInterior hq hDL
    (Filter.Eventually.of_forall fun _ => by rw [hDJ])
  rw [hDJ] at hcl
  have hnon : (F i₀ ∩ (D \ J)).Nonempty := by
    by_contra hnon
    rw [Set.not_nonempty_iff_eq_empty.mp hnon, closure_empty] at hcl
    exact hcl
  obtain ⟨x, hxF, hxD, hxJ⟩ := hnon
  have hDclosed := (show IsPLBall 2 D from ⟨q, hq⟩).isPolyhedron.isClosed
  have hboundary := (hL.inter_closure_sdiff_disk L hq hDL).trans hDJ
  obtain ⟨A₀, α₀, hα₀, hA₀F, hxA₀, hα₀0, hα₀1⟩ :=
    exists_arc_through_point_with_endpoints_outside (hF i₀) hDclosed (hno i₀) hxF
  have hA₀fin : (A₀ ∩ J).Finite := hfinite.subset fun y hy =>
    ⟨hy.2, mem_iUnion.mpr ⟨i₀, hA₀F hy.1⟩⟩
  obtain ⟨A, α, hα, hAA₀, hα0J, hα1J, hAJ, -, -⟩ :=
    exists_crossing_subarc_of_finite_boundary_intersection hα₀ (hA₀F.trans (hFL i₀))
      hDclosed hboundary hA₀fin (Or.inr hα₀0) (Or.inr hα₀1) ⟨hxA₀, hxD, hxJ⟩
  have hAD : A ⊆ D := fun y hy => (hAA₀ hy).2
  have hAF : A ⊆ F i₀ := fun y hy => hA₀F (hAA₀ hy).1
  obtain ⟨D₀, _, R₀, _, q₀, _, δ₀, _, hq₀, _, hδ₀, _, hδ₀0, hδ₀1, _, _,
      hDunion, _, hq₀A, _, hD₀J, _, hRunion, _⟩ :=
    exists_disk_pair_with_boundary_arcs_of_proper_arc hq hα hAD (by rw [hDJ]; exact hAJ)
  have hD₀D : D₀ ⊆ D := subset_union_left.trans hDunion.subset
  have hR₀J : R₀ ⊆ J := subset_union_left.trans (hRunion.trans hDJ).subset
  have hAR₀ : A ∩ R₀ = {α 0, α 1} := by
    apply Subset.antisymm
    · exact fun y hy => hAJ.subset ⟨hy.1, hR₀J hy.2⟩
    · intro y hy
      have hyR : y ∈ R₀ := by
        rw [← hδ₀0, ← hδ₀1] at hy
        exact (pair_subset (hδ₀.bijOn.mapsTo (by norm_num))
          (hδ₀.bijOn.mapsTo (by norm_num))) hy
      exact ⟨(pair_subset (hα.bijOn.mapsTo (by norm_num))
        (hα.bijOn.mapsTo (by norm_num))) hy, hyR⟩
  obtain ⟨i, A', B, D', q', β, η, hβ, hη, hη0, hη1, hA'F, hBR₀, hA'B,
      hq', hD'D₀, _, hq'B, hclean⟩ :=
    exists_innermost_disk_with_boundary_subarc L hL hq₀ (hD₀D.trans hDL)
      hα hδ₀ hδ₀0 hδ₀1 hAR₀ hq₀A hF hFL hdis
      (hfinite.subset fun y hy => ⟨hR₀J hy.1, hy.2⟩)
      (fun j hj => hno j (hj.trans hD₀D)) i₀ hAF
  have hBJ : B ⊆ J := hBR₀.trans hR₀J
  have hends : ({η 0, η 1} : Set E) ⊆ F i := by
    rw [hη0, hη1]
    exact (pair_subset (hβ.bijOn.mapsTo (by norm_num))
      (hβ.bijOn.mapsTo (by norm_num))).trans hA'F
  refine ⟨i, B, η, hη, hBJ, hends, Subset.antisymm ?_ ?_⟩
  · rintro y ⟨hyB, hyF⟩
    by_contra hyends
    obtain ⟨j, hyj⟩ := mem_iUnion.mp hyF
    have hyA' : y ∉ A' := by
      intro hy
      exact hyends (by simpa only [hη0, hη1] using hA'B.subset ⟨hy, hyB⟩)
    have hcc := (hcross j y ⟨hBJ hyB, hyj⟩).swap
    have hlocB := hcc.eventually_mem_arc_iff hη hBJ ⟨hyB, hyends⟩
    have hclosedA' := ((isPLBall_Icc (by norm_num : (0 : ℝ) < 1)).of_isPLHomeomorphOn
      hβ).isPolyhedron.isClosed
    have hlocbd : ∀ᶠ z in 𝓝 y, z ∈ q' '' stdSimplexBoundary 2 ↔ z ∈ J := by
      filter_upwards [hclosedA'.isOpen_compl.mem_nhds hyA', hlocB] with z hz hzB
      rw [hq'B]
      exact (or_iff_right hz).trans hzB
    have hcy := hcc.mem_closure_inter_diskInterior hq' ((hD'D₀.trans hD₀D).trans hDL) hlocbd
    rw [hq'B, (hclean j).symm.inter_eq, closure_empty] at hcy
    exact hcy
  · intro y hy
    exact ⟨(pair_subset (hη.bijOn.mapsTo (by norm_num))
      (hη.bijOn.mapsTo (by norm_num))) hy, mem_iUnion.mpr ⟨i, hends hy⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/OutermostCircleCrosscut.lean ======
