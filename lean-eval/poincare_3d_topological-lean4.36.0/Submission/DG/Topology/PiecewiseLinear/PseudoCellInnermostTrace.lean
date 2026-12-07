-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/PseudoCellCentralTrace.lean, DifferentialGeometry/Topology/PiecewiseLinear/PseudoCellInnermostTrace.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.PseudoCellChartDisks
import Submission.DG.Topology.PiecewiseLinear.ConsecutiveCellUnion

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PseudoCellCentralTrace.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem central_trace_enclosing_curve (𝒞 : Finset (Set Schoenflies.Plane))
    (h𝒞 : ∀ γ ∈ 𝒞, Schoenflies.IsJordanCurve γ)
    (hdisj : ∀ γ ∈ 𝒞, ∀ γ' ∈ 𝒞, γ ≠ γ' → Disjoint γ γ') {C : Set Schoenflies.Plane}
    (hC : IsCompact C) (hCo : IsOpen (C \ ⋃ γ ∈ 𝒞, γ))
    {c : Schoenflies.Plane} (hc : c ∈ C) (hc𝒞 : ∀ γ ∈ 𝒞, c ∉ γ) :
    ∃ γ ∈ 𝒞, c ∈ Schoenflies.inside γ := by
  classical
  have hcU : c ∉ ⋃ γ ∈ 𝒞, γ := by
    simp only [mem_iUnion, not_exists]
    exact fun γ hγ => hc𝒞 γ hγ
  have hkey : ∀ A : Set Schoenflies.Plane, IsPreconnected A → Disjoint A (⋃ γ ∈ 𝒞, γ) →
      c ∈ A → A ⊆ C := by
    intro A hA hAU hcA
    have hsub := hA.subset_left_of_subset_union hCo hC.isClosed.isOpen_compl
      (Set.disjoint_left.mpr fun z hz hz' => hz' hz.1)
      (fun z hz => by
        by_cases hzC : z ∈ C
        · exact Or.inl ⟨hzC, Set.disjoint_left.mp hAU hz⟩
        · exact Or.inr hzC)
      ⟨c, hcA, hc, hcU⟩
    exact hsub.trans sdiff_subset
  by_contra hnone
  push Not at hnone
  have hA := isPreconnected_compl_union_iUnion_closure_inside 𝒞 h𝒞 hdisj isClosed_empty
    (by rw [compl_empty]; exact isPreconnected_univ) (fun γ _ => Set.empty_disjoint _)
  rw [empty_union] at hA
  have hcA : c ∈ (⋃ γ ∈ 𝒞, closure (Schoenflies.inside γ))ᶜ := by
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    intro γ hγ hcγ
    rw [closure_inside_eq_union (h𝒞 γ hγ)] at hcγ
    rcases hcγ with h | h
    · exact hnone γ hγ h
    · exact hc𝒞 γ hγ h
  have hAU : Disjoint (⋃ γ ∈ 𝒞, closure (Schoenflies.inside γ))ᶜ (⋃ γ ∈ 𝒞, γ) := by
    rw [Set.disjoint_compl_left_iff_subset]
    exact iUnion₂_mono fun γ hγ => by
      rw [closure_inside_eq_union (h𝒞 γ hγ)]
      exact subset_union_right
  have hsub := hkey _ hA hAU hcA
  have hcpt : IsCompact (C ∪ ⋃ γ ∈ 𝒞, closure (Schoenflies.inside γ)) :=
    hC.union (𝒞.isCompact_biUnion fun γ hγ =>
      (Schoenflies.jordan_curve_theorem (h𝒞 γ hγ)).isBounded_inside.isCompact_closure)
  obtain ⟨z, hz⟩ := (Set.ne_univ_iff_exists_notMem _).mp hcpt.ne_univ
  exact hz (Or.inl (hsub fun hz' => hz (Or.inr hz')))

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsTopologicalCellWithInterior.chart_closure_inside_subset
    {Dc Dcint J : Set E3} (hDc : IsTopologicalCellWithInterior 2 Dc Dcint)
    {Ψ : E3 → Schoenflies.Plane} {Φ : Schoenflies.Plane → E3}
    (hΨc : ContinuousOn Ψ Dc) (hΨi : InjOn Ψ Dc) (hΦΨ : ∀ x ∈ Dc, Φ (Ψ x) = x)
    (hJ : IsPLSphere 1 J) (hJD : J ⊆ Dc) :
    Φ '' closure (Schoenflies.inside (Ψ '' J)) ⊆ Dc := by
  have hJor := isJordanCurve_image_of_isPLSphere_one hJ hJD hΨc hΨi
  have hDc' := hDc.image_of_injOn hΨc hΨi
  obtain ⟨θ⟩ := hDc'.isTopologicalCell
  have : CompactSpace (Metric.closedBall (0 : Schoenflies.Plane) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have hDcpt : IsCompact (Ψ '' Dc) := isCompact_iff_compactSpace.mpr θ.symm.compactSpace
  have hDjor := PlanarJordan.isJordanCurve_frontier_of_homeomorphClosedBall θ
  have hDeq := PlanarJordan.closure_inside_frontier_eq_of_isCompact hDcpt hDjor
    (interior_nonempty_of_homeomorphClosedBall θ)
  have hclD : closure (Schoenflies.inside (Ψ '' J)) ⊆ Ψ '' Dc := by
    rw [← hDeq]
    apply closure_mono
    exact PlanarJordan.inside_subset_of_subset_closure_inside
      (Schoenflies.jordan_curve_theorem hDjor) (Schoenflies.jordan_curve_theorem hJor)
      (hDeq.symm ▸ image_mono hJD)
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨x, hx, rfl⟩ := hclD hp
  rw [hΦΨ x hx]
  exact hx

theorem IsPseudoCell.exists_central_disk_of_finite_trace
    {Ec Eint Ebd Bl Dc Dcint : Set E3} {P : E3} (hE : IsPseudoCell Ec Eint Ebd P)
    (hBl : IsPLBall 3 Bl) (hP : P ∈ interior Bl)
    (hDc : IsTopologicalCellWithInterior 2 Dc Dcint) (hDcE : Dc ⊆ Eint)
    (hBE : Bl ∩ Ec ⊆ Dc) {n : ℕ} {G : Fin n → Set E3}
    (hG : ∀ i, IsPLSphere 1 (G i)) (hdisj : Pairwise fun i j => Disjoint (G i) (G j))
    (htrace : frontier Bl ∩ Ec = ⋃ i, G i) :
    ∃ (i : Fin n) (DJ DJint : Set E3), IsTopologicalCellWithInterior 2 DJ DJint ∧
      DJ ⊆ Dc ∧ DJ \ DJint = G i ∧ P ∈ DJint := by
  classical
  have hEEc : Eint ⊆ Ec := by
    rw [hE.carrierEq]
    exact subset_union_left
  have hBlc := hBl.isPolyhedron.isClosed
  obtain ⟨Ψ, Φ, hΨc, hΦc, hΨb, hΦb, hΦΨ, hΨΦ, hΨo⟩ :=
    hE.isOpenCell.exists_planarChart
  have hΨi : InjOn Ψ Eint := fun x hx y hy hxy => by
    rw [← hΦΨ x hx, ← hΦΨ y hy, hxy]
  have hΦi : InjOn Φ (Metric.ball 0 1) := fun p hp q hq hpq => by
    rw [← hΨΦ p hp, ← hΨΦ q hq, hpq]
  have hGT : ∀ i, G i ⊆ frontier Bl ∩ Ec := by
    intro i x hx
    rw [htrace]
    exact mem_iUnion.mpr ⟨i, hx⟩
  have hGD : ∀ i, G i ⊆ Dc := fun i x hx =>
    hBE ⟨hBlc.frontier_subset (hGT i hx).1, (hGT i hx).2⟩
  have hGE : ∀ i, G i ⊆ Eint := fun i => (hGD i).trans hDcE
  let 𝒞 : Finset (Set Schoenflies.Plane) := Finset.univ.image fun i : Fin n => Ψ '' G i
  have hU𝒞 : (⋃ γ ∈ 𝒞, γ) = Ψ '' (Ec ∩ frontier Bl) := by
    simp only [𝒞, Finset.set_biUnion_finset_image, Finset.mem_univ, iUnion_true]
    rw [← image_iUnion, ← htrace, inter_comm]
  have hEX : Eint ∩ Bl = Ec ∩ Bl := by
    apply Subset.antisymm
    · exact inter_subset_inter_left Bl hEEc
    · exact fun x hx => ⟨hDcE (hBE ⟨hx.2, hx.1⟩), hx.2⟩
  have hTE : Ec ∩ frontier Bl ⊆ Eint ∩ Bl := fun x hx =>
    ⟨hDcE (hBE ⟨hBlc.frontier_subset hx.2, hx.1⟩), hBlc.frontier_subset hx.2⟩
  let Cp : Set Schoenflies.Plane := Ψ '' (Eint ∩ Bl)
  have hCp : IsCompact Cp := by
    refine IsCompact.image_of_continuousOn ?_ (hΨc.mono inter_subset_left)
    rw [hEX]
    exact hBl.isPolyhedron.isCompact.inter_left hE.isClosed
  have hCo : IsOpen (Cp \ ⋃ γ ∈ 𝒞, γ) := by
    have heq : Cp \ ⋃ γ ∈ 𝒞, γ = Ψ '' (interior Bl ∩ Eint) := by
      rw [hU𝒞]
      ext p
      constructor
      · rintro ⟨⟨y, ⟨hyE, hyB⟩, rfl⟩, hpT⟩
        exact ⟨y, ⟨(mem_interior_iff_notMem_frontier hyB).mpr fun hfr =>
          hpT ⟨y, ⟨hEEc hyE, hfr⟩, rfl⟩, hyE⟩, rfl⟩
      · rintro ⟨y, ⟨hyi, hyE⟩, rfl⟩
        refine ⟨⟨y, ⟨hyE, interior_subset hyi⟩, rfl⟩, ?_⟩
        rintro ⟨z, hz, hzy⟩
        have hzy' := hΨi (hTE hz).1 hyE hzy
        rw [hzy'] at hz
        exact hz.2.2 hyi
    rw [heq]
    exact hΨo _ isOpen_interior
  have hJor : ∀ i, Schoenflies.IsJordanCurve (Ψ '' G i) := fun i =>
    isJordanCurve_image_of_isPLSphere_one (hG i) (hGE i) hΨc hΨi
  have h𝒞 : ∀ γ ∈ 𝒞, Schoenflies.IsJordanCurve γ := by
    intro γ hγ
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hγ
    exact hJor i
  have h𝒞d : ∀ γ ∈ 𝒞, ∀ γ' ∈ 𝒞, γ ≠ γ' → Disjoint γ γ' := by
    intro γ hγ γ' hγ' hne
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hγ
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hγ'
    have hij : i ≠ j := fun h => hne (h ▸ rfl)
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have hyx' := hΨi (hGE j hy) (hGE i hx) hyx
    rw [hyx'] at hy
    exact Set.disjoint_left.mp (hdisj hij) hx hy
  have hcC : Ψ P ∈ Cp := ⟨P, ⟨hE.centerMem, interior_subset hP⟩, rfl⟩
  have hc𝒞 : ∀ γ ∈ 𝒞, Ψ P ∉ γ := by
    intro γ hγ hPγ
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hγ
    obtain ⟨x, hx, hxP⟩ := hPγ
    have hxP' := hΨi (hGE i hx) hE.centerMem hxP
    exact (hGT i hx).1.2 (hxP'.symm ▸ hP)
  obtain ⟨γ, hγ, hcγ⟩ := central_trace_enclosing_curve 𝒞 h𝒞 h𝒞d hCp hCo hcC hc𝒞
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hγ
  have hclb : closure (Schoenflies.inside (Ψ '' G i)) ⊆ Metric.ball 0 1 :=
    closure_inside_subset_ball (hJor i) (image_subset_iff.mpr fun x hx => hΨb (hGE i hx))
  refine ⟨i, Φ '' closure (Schoenflies.inside (Ψ '' G i)),
    Φ '' Schoenflies.inside (Ψ '' G i),
    (isTopologicalCellWithInterior_closure_inside (hJor i)).image_of_injOn
      (hΦc.mono hclb) (hΦi.mono hclb), ?_, ?_, ⟨Ψ P, hcγ, hΦΨ P hE.centerMem⟩⟩
  · exact hDc.chart_closure_inside_subset (hΨc.mono hDcE) (hΨi.mono hDcE)
      (fun x hx => hΦΨ x (hDcE hx)) (hG i) (hGD i)
  · rw [← (hΦi.mono hclb).image_sdiff_subset subset_closure,
      closure_inside_eq_union (hJor i), union_sdiff_left,
      sdiff_eq_left.mpr (Set.disjoint_left.mpr fun p hp hpi =>
        Schoenflies.inside_subset_compl hpi hp), image_image]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change Φ (Ψ x) ∈ G i
      rw [hΦΨ x (hGE i hx)]
      exact hx
    · intro hy
      exact ⟨y, hy, hΦΨ y (hGE i hy)⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PseudoCellCentralTrace.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PseudoCellInnermostTrace.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsTopologicalCellWithInterior.mem_inside_image_boundary
    {D I : Set E3} (hD : IsTopologicalCellWithInterior 2 D I)
    {Ψ : E3 → Schoenflies.Plane} (hΨc : ContinuousOn Ψ D) (hΨi : InjOn Ψ D)
    {P : E3} (hP : P ∈ I) : Ψ P ∈ Schoenflies.inside (Ψ '' (D \ I)) := by
  have hID : I ⊆ D := by
    obtain ⟨φ, rfl⟩ := hD
    rintro _ ⟨w, -, rfl⟩
    exact w.2
  have himg := hD.image_of_injOn hΨc hΨi
  obtain ⟨θ⟩ := himg.isTopologicalCell
  have hcpt := isCompact_of_homeomorphClosedBall θ
  have hJ := PlanarJordan.isJordanCurve_frontier_of_homeomorphClosedBall θ
  have hi := PlanarJordan.interior_eq_inside_frontier_of_isCompact hcpt hJ
    (interior_nonempty_of_homeomorphClosedBall θ)
  have hfr : frontier (Ψ '' D) = Ψ '' (D \ I) := by
    rw [frontier, hcpt.isClosed.closure_eq, himg.interior_eq, ← hΨi.image_sdiff_subset hID]
  rw [← hfr, ← hi, himg.interior_eq]
  exact ⟨P, hP, rfl⟩

theorem IsPseudoCell.exists_innermost_disk_of_noncentral_trace
    {Ec Eint Ebd Dc Dcint Δ : Set E3} {P : E3} (hE : IsPseudoCell Ec Eint Ebd P)
    (hDc : IsTopologicalCellWithInterior 2 Dc Dcint) (hDcE : Dc ⊆ Eint)
    {n : ℕ} {G : Fin n → Set E3} (hG : ∀ i, IsPLSphere 1 (G i))
    (hdisj : Pairwise fun i j => Disjoint (G i) (G j)) (htrace : Δ ∩ Ec = ⋃ i, G i)
    (hGD : ∀ i, G i ⊆ Dc) (hGP : ∀ i, P ∉ G i) {i₀ : Fin n}
    (hnot : ¬ ∃ DJ DJint : Set E3, IsTopologicalCellWithInterior 2 DJ DJint ∧ DJ ⊆ Dc ∧
      DJ \ DJint = G i₀ ∧ P ∈ DJint) :
    ∃ (i : Fin n) (D : Set E3) (r : (Fin 3 → ℝ) → E3),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ r '' stdSimplexBoundary 2 = G i ∧
      D ⊆ Dc ∧ D ⊆ Eint \ {P} ∧ D ∩ Δ = G i ∧
      ¬ ∃ DJ DJint : Set E3, IsTopologicalCellWithInterior 2 DJ DJint ∧ DJ ⊆ Dc ∧
        DJ \ DJint = G i ∧ P ∈ DJint := by
  classical
  have hEEc : Eint ⊆ Ec := by
    rw [hE.carrierEq]
    exact subset_union_left
  obtain ⟨Ψ, Φ, hΨc, hΦc, hΨb, hΦb, hΦΨ, hΨΦ, -⟩ :=
    hE.isOpenCell.exists_planarChart
  have hΨi : InjOn Ψ Eint := fun x hx y hy hxy => by
    rw [← hΦΨ x hx, ← hΦΨ y hy, hxy]
  have hΦi : InjOn Φ (Metric.ball 0 1) := fun p hp q hq hpq => by
    rw [← hΨΦ p hp, ← hΨΦ q hq, hpq]
  have hGE : ∀ i, G i ⊆ Eint := fun i => (hGD i).trans hDcE
  have hGM : ∀ i, G i ⊆ Eint \ {P} := by
    intro i x hx
    exact ⟨hGE i hx, fun hxP => hGP i (mem_singleton_iff.mp hxP ▸ hx)⟩
  have hGΔ : ∀ i, G i ⊆ Δ := by
    intro i x hx
    have h : x ∈ Δ ∩ Ec := htrace.symm ▸ mem_iUnion.mpr ⟨i, hx⟩
    exact h.1
  have hJor : ∀ i, Schoenflies.IsJordanCurve (Ψ '' G i) := fun i =>
    isJordanCurve_image_of_isPLSphere_one (hG i) (hGE i) hΨc hΨi
  have hclb : ∀ i, closure (Schoenflies.inside (Ψ '' G i)) ⊆ Metric.ball 0 1 := fun i =>
    closure_inside_subset_ball (hJor i) (image_subset_iff.mpr fun x hx => hΨb (hGE i hx))
  let H : Finset (Fin n) := Finset.univ.filter fun i => Ψ P ∉ Schoenflies.inside (Ψ '' G i)
  have hi₀ : i₀ ∈ H := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hin => hnot ?_⟩
    refine ⟨Φ '' closure (Schoenflies.inside (Ψ '' G i₀)),
      Φ '' Schoenflies.inside (Ψ '' G i₀),
      (isTopologicalCellWithInterior_closure_inside (hJor i₀)).image_of_injOn
        (hΦc.mono (hclb i₀)) (hΦi.mono (hclb i₀)), ?_, ?_,
      ⟨Ψ P, hin, hΦΨ P hE.centerMem⟩⟩
    · exact hDc.chart_closure_inside_subset (hΨc.mono hDcE) (hΨi.mono hDcE)
        (fun x hx => hΦΨ x (hDcE hx)) (hG i₀) (hGD i₀)
    · rw [← (hΦi.mono (hclb i₀)).image_sdiff_subset subset_closure,
        closure_inside_eq_union (hJor i₀), union_sdiff_left,
        sdiff_eq_left.mpr (Set.disjoint_left.mpr fun p hp hpi =>
          Schoenflies.inside_subset_compl hpi hp), image_image]
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        change Φ (Ψ x) ∈ G i₀
        rw [hΦΨ x (hGE i₀ hx)]
        exact hx
      · intro hy
        exact ⟨y, hy, hΦΨ y (hGE i₀ hy)⟩
  obtain ⟨i, hmin⟩ := H.exists_minimalFor (fun i => Schoenflies.inside (Ψ '' G i)) ⟨i₀, hi₀⟩
  have hgood := (Finset.mem_filter.mp hmin.1).2
  have hPcl : Ψ P ∉ closure (Schoenflies.inside (Ψ '' G i)) := by
    rw [closure_inside_eq_union (hJor i)]
    rintro (hin | ⟨y, hy, hyP⟩)
    · exact hgood hin
    · exact hGP i (hΨi (hGE i hy) hE.centerMem hyP ▸ hy)
  have hcl : closure (Schoenflies.inside (Ψ '' G i)) ⊆ Ψ '' (Eint \ {P}) := by
    intro p hp
    refine ⟨Φ p, ⟨hΦb (hclb i hp), fun hpP => hPcl ?_⟩, hΨΦ p (hclb i hp)⟩
    rw [← mem_singleton_iff.mp hpP, hΨΦ p (hclb i hp)]
    exact hp
  obtain ⟨r, hr, hrim, hDM, hDmem⟩ :=
    exists_isPLHomeomorphOn_chart_closure_inside hE.regular (hΨc.mono sdiff_subset)
      (hΦc.mono (image_subset_iff.mpr fun x hx => hΨb hx.1))
      (fun x hx => hΦΨ x hx.1) (hG i) (hGM i) hcl
  refine ⟨i, Φ '' closure (Schoenflies.inside (Ψ '' G i)), r, hr, hrim,
    hDc.chart_closure_inside_subset (hΨc.mono hDcE) (hΨi.mono hDcE)
      (fun x hx => hΦΨ x (hDcE hx)) (hG i) (hGD i), hDM, ?_, ?_⟩
  · apply Subset.antisymm
    · rintro y ⟨hyD, hyΔ⟩
      have hyM := hDM hyD
      have hytrace : y ∈ ⋃ j, G j := htrace ▸ (show y ∈ Δ ∩ Ec from ⟨hyΔ, hEEc hyM.1⟩)
      obtain ⟨j, hyj⟩ := mem_iUnion.mp hytrace
      by_cases hji : j = i
      · exact hji ▸ hyj
      exfalso
      have hdisjG : Disjoint (Ψ '' G j) (Ψ '' G i) := by
        refine Set.disjoint_left.mpr ?_
        rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
        have hwz' := hΨi (hGE i hw) (hGE j hz) hwz
        exact Set.disjoint_left.mp (hdisj hji) hz (hwz' ▸ hw)
      have hyin : Ψ y ∈ Schoenflies.inside (Ψ '' G i) := by
        have h := (hDmem y hyM).mp hyD
        rw [closure_inside_eq_union (hJor i)] at h
        exact h.resolve_right fun hyc => Set.disjoint_left.mp hdisjG ⟨y, hyj, rfl⟩ hyc
      have hGin : Ψ '' G j ⊆ Schoenflies.inside (Ψ '' G i) := by
        rcases subset_inside_or_subset_outside (hJor i)
            ((hG j).isConnected_one.isPreconnected.image Ψ (hΨc.mono (hGE j))) hdisjG with
          hsub | hsub
        · exact hsub
        · exact absurd (hsub ⟨y, hyj, rfl⟩)
            (Set.disjoint_left.mp Schoenflies.disjoint_inside_outside hyin)
      have hle : Schoenflies.inside (Ψ '' G j) ⊆ Schoenflies.inside (Ψ '' G i) :=
        subset_closure.trans
          (closure_inside_subset_inside_of_subset_inside (hJor i) (hJor j) hGin)
      have hjH : j ∈ H := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun hin => hgood (hle hin)⟩
      have hge := hmin.2 hjH hle
      exact Schoenflies.inside_subset_compl (hge (hGin ⟨y, hyj, rfl⟩)) ⟨y, hyj, rfl⟩
    · intro y hy
      refine ⟨?_, hGΔ i hy⟩
      rw [← hrim] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact hr.bijOn.mapsTo hx.1
  · rintro ⟨DJ, DJint, hDJ, hDJD, hrim', hPDJ⟩
    have h := hDJ.mem_inside_image_boundary (hΨc.mono (hDJD.trans hDcE))
      (hΨi.mono (hDJD.trans hDcE)) hPDJ
    rw [hrim'] at h
    exact hgood h

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PseudoCellInnermostTrace.lean ======
