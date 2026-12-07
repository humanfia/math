-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/HeightExtension.lean, DifferentialGeometry/Topology/PiecewiseLinear/LevelConvexification.lean, DifferentialGeometry/Topology/PiecewiseLinear/TriangleConvexification.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.SimplexCornerChart
import Submission.DG.Topology.PiecewiseLinear.ConeNeighborhood
import Submission.DG.Topology.PiecewiseLinear.HeightChange
import Submission.DG.Topology.PiecewiseLinear.FiberCoordinates
import Submission.DG.Topology.PiecewiseLinear.PointedConvexification

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/HeightExtension.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_isPLHomeomorphOn_extension_coneComplex_union_preserving_height
    {L B : Geometry.SimplicialComplex ℝ E} [Finite L.faces]
    (hB : B.faces ⊆ L.faces) {p q : E} (hp : IsConeBase p L) (hq : IsConeBase q L)
    (hinter : (coneComplex hp).space ∩ (coneComplex hq).space = L.space)
    (hfrontier : frontier ((coneComplex hp).space ∪ (coneComplex hq).space) ⊆
      (coneComplex (hp.of_faces_subset hB)).space ∪ (coneComplex (hq.of_faces_subset hB)).space)
    {f : E → E} (hf : IsPLHomeomorphOn f L.space L.space) (hfix : EqOn f id B.space)
    (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ∀ z ∈ L.space, ℓ (f z) = ℓ z) :
    ∃ h : E ≃ₜ E, IsPLHomeomorphOn h univ univ ∧ EqOn h f L.space ∧
      h '' (coneComplex hp).space = (coneComplex hp).space ∧
      h '' (coneComplex hq).space = (coneComplex hq).space ∧
      EqOn h id ((coneComplex hp).space ∪ (coneComplex hq).space)ᶜ ∧
      (∀ x, ℓ (h x) = ℓ x) := by
  obtain ⟨h, hh, hhf, hhP, hhQ, hhfix, hhp, hhq, hPrad, hQrad⟩ :=
    exists_isPLHomeomorphOn_extension_coneComplex_union_radial hB hp hq hinter hfrontier hf hfix
  have hcone {r : E} (hr : IsConeBase r L) (hrfix : h r = r)
      (hrad : ∀ z ∈ L.space, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        h (r + s • (z - r)) = r + s • (f z - r)) :
      ∀ x ∈ (coneComplex hr).space, ℓ (h x) = ℓ x := by
    intro x hx
    rcases (mem_coneComplex_space_iff hr).mp hx with rfl | ⟨z, hz, s, hs, hs', rfl⟩
    · rw [hrfix]
    · rw [hrad z hz s hs.le hs']
      simp only [map_add, map_smul, map_sub, hℓ z hz]
  refine ⟨h, hh, hhf, hhP, hhQ, hhfix, fun x => ?_⟩
  by_cases hx : x ∈ (coneComplex hp).space ∪ (coneComplex hq).space
  · exact hx.elim (hcone hp hhp hPrad x) (hcone hq hhq hQrad x)
  · rw [hhfix hx, id_eq]

open Classical in
theorem exists_isPLHomeomorphOn_extension_coneComplex_union_of_subset_fiber
    {L B : Geometry.SimplicialComplex ℝ E} [Finite L.faces]
    (hB : B.faces ⊆ L.faces) {p q : E} (hp : IsConeBase p L) (hq : IsConeBase q L)
    (hinter : (coneComplex hp).space ∩ (coneComplex hq).space = L.space)
    (hfrontier : frontier ((coneComplex hp).space ∪ (coneComplex hq).space) ⊆
      (coneComplex (hp.of_faces_subset hB)).space ∪ (coneComplex (hq.of_faces_subset hB)).space)
    {f : E → E} (hf : IsPLHomeomorphOn f L.space L.space) (hfix : EqOn f id B.space)
    (ℓ : E →ₗ[ℝ] ℝ) {r : ℝ} (hL : L.space ⊆ {x | ℓ x = r}) :
    ∃ h : E ≃ₜ E, IsPLHomeomorphOn h univ univ ∧ EqOn h f L.space ∧
      EqOn h id ((coneComplex hp).space ∪ (coneComplex hq).space)ᶜ ∧
      (∀ x, ℓ (h x) = ℓ x) ∧ (∀ S : Set E, heightIndex (h '' S) ℓ = heightIndex S ℓ) := by
  obtain ⟨h, hh, hhf, -, -, hhfix, hhℓ⟩ :=
    exists_isPLHomeomorphOn_extension_coneComplex_union_preserving_height hB hp hq hinter
      hfrontier hf hfix ℓ (fun z hz => (hL (hf.bijOn.mapsTo hz)).trans (hL hz).symm)
  exact ⟨h, hh, hhf, hhfix, hhℓ, fun _ => heightIndex_image h hh hhℓ⟩

omit [FiniteDimensional ℝ E] in
theorem exists_lt_gt_linearMap_of_isOpen (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    {W : Set E} (hW : IsOpen W) {x : E} (hx : x ∈ W) :
    ∃ p ∈ W, ∃ q ∈ W, ℓ p < ℓ x ∧ ℓ x < ℓ q := by
  obtain ⟨u, hu⟩ : ∃ u : E, ℓ u ≠ 0 := by
    by_contra h
    push Not at h
    exact hℓ (LinearMap.ext h)
  let v := (ℓ u)⁻¹ • u
  have hv : ℓ v = 1 := by simp only [v, map_smul, smul_eq_mul, inv_mul_cancel₀ hu]
  have hminus : Continuous (fun t : ℝ => x - t • v) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hplus : Continuous (fun t : ℝ => x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hnear : {t : ℝ | x - t • v ∈ W ∧ x + t • v ∈ W} ∈ 𝓝 0 := by
    have hm := hminus.continuousAt.preimage_mem_nhds
      (show W ∈ 𝓝 (x - (0 : ℝ) • v) by simpa only [zero_smul, sub_zero] using hW.mem_nhds hx)
    have hp := hplus.continuousAt.preimage_mem_nhds
      (show W ∈ 𝓝 (x + (0 : ℝ) • v) by simpa only [zero_smul, add_zero] using hW.mem_nhds hx)
    exact Filter.inter_mem hm hp
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnear
  have hhalf : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  obtain ⟨hpW, hqW⟩ := hball hhalf
  refine ⟨x - (ε / 2) • v, hpW, x + (ε / 2) • v, hqW, ?_, ?_⟩
  · simp only [map_sub, map_smul, smul_eq_mul, hv, mul_one]
    linarith
  · simp only [map_add, map_smul, smul_eq_mul, hv, mul_one]
    linarith

open Classical in
theorem exists_isPLHomeomorphOn_extension_preserving_height_of_eqOn_compl
    (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) {r : ℝ}
    {L B : Geometry.SimplicialComplex ℝ E} [Finite L.faces]
    (hB : B.faces ⊆ L.faces) (hL : L.space ⊆ {x | ℓ x = r})
    (hbase : ∀ z ∈ L.space, z ∉ B.space → L.space ∈ 𝓝[{x | ℓ x = r}] z)
    {f : E → E} (hf : IsPLHomeomorphOn f L.space L.space) (hfix : EqOn f id B.space)
    {W : Set E} (hW : Convex ℝ W) (hWopen : IsOpen W) (hfW : EqOn f id (L.space \ W)) :
    ∃ h : E ≃ₜ E, IsPLHomeomorphOn h univ univ ∧ EqOn h f L.space ∧ EqOn h id Wᶜ ∧
      (∀ x, ℓ (h x) = ℓ x) ∧ (∀ S : Set E, heightIndex (h '' S) ℓ = heightIndex S ℓ) := by
  rcases (L.space ∩ W).eq_empty_or_nonempty with hempty | ⟨z, hz, hzW⟩
  · have hid : IsPLHomeomorphOn (Homeomorph.refl E) univ univ := by
      refine ⟨bijOn_id univ, isPiecewiseAffineOn_id isOpen_univ, ?_⟩
      exact (isPiecewiseAffineOn_id isOpen_univ).congr fun _ hx =>
        (bijOn_id univ).invOn_invFunOn.1 hx
    refine ⟨Homeomorph.refl E, hid, ?_, fun _ _ => rfl, fun _ => rfl,
      fun _ => heightIndex_image _ hid (fun _ => rfl)⟩
    intro x hx
    exact (hfW ⟨hx, fun hxW => (show x ∈ (∅ : Set E) from hempty ▸ ⟨hx, hxW⟩).elim⟩).symm
  · obtain ⟨p, hpW, q, hqW, hp, hq⟩ := exists_lt_gt_linearMap_of_isOpen ℓ hℓ hWopen hzW
    have hzheight : ℓ z = r := hL hz
    rw [hzheight] at hp hq
    let hpL := isConeBase_of_subset_fiber ℓ L hL hp.ne
    let hqL := isConeBase_of_subset_fiber ℓ L hL hq.ne'
    obtain ⟨h, hh, hhf, -, -, hhfix, hhp, hhq, hPrad, hQrad⟩ :=
      exists_isPLHomeomorphOn_extension_coneComplex_union_radial hB hpL hqL
        (coneComplex_space_inter_of_subset_fiber ℓ hL hpL hqL hp hq)
        (frontier_coneComplex_union_subset_of_mem_nhdsWithin ℓ hB hL hpL hqL hp hq hbase) hf hfix
    have hcone {a : E} (haL : IsConeBase a L) (haW : a ∈ W) (ha : h a = a)
        (hrad : ∀ y ∈ L.space, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
          h (a + s • (y - a)) = a + s • (f y - a)) {x : E} (hx : x ∈ (coneComplex haL).space) :
        ℓ (h x) = ℓ x ∧ (x ∉ W → h x = x) := by
      rcases (mem_coneComplex_space_iff haL).mp hx with rfl | ⟨y, hy, s, hs, hs', rfl⟩
      · exact ⟨congrArg ℓ ha, fun hnot => (hnot haW).elim⟩
      · rw [hrad y hy s hs.le hs']
        have hfy : ℓ (f y) = ℓ y := (hL (hf.bijOn.mapsTo hy)).trans (hL hy).symm
        refine ⟨by simp only [map_add, map_sub, map_smul, hfy], ?_⟩
        intro hxW
        have hyW : y ∉ W := by
          intro hyW
          apply hxW
          simpa only [AffineMap.lineMap_apply_module', add_comm] using
            hW.lineMap_mem haW hyW ⟨hs.le, hs'⟩
        rw [hfW ⟨hy, hyW⟩, id_eq]
    have hproperties : ∀ x, ℓ (h x) = ℓ x ∧ (x ∉ W → h x = x) := by
      intro x
      by_cases hx : x ∈ (coneComplex hpL).space ∪ (coneComplex hqL).space
      · exact hx.elim (hcone hpL hpW hhp hPrad) (hcone hqL hqW hhq hQrad)
      · exact ⟨congrArg ℓ (hhfix hx), fun _ => hhfix hx⟩
    exact ⟨h, hh, hhf, fun x hx => (hproperties x).2 hx, fun x => (hproperties x).1,
      fun _ => heightIndex_image h hh (fun x => (hproperties x).1)⟩
open Classical in
theorem exists_isPLHomeomorphOn_extension_preserving_height
    (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) {r : ℝ}
    {L B : Geometry.SimplicialComplex ℝ E} [Finite L.faces]
    (hB : B.faces ⊆ L.faces) (hL : L.space ⊆ {x | ℓ x = r})
    (hbase : ∀ z ∈ L.space, z ∉ B.space → L.space ∈ 𝓝[{x | ℓ x = r}] z)
    {f : E → E} (hf : IsPLHomeomorphOn f L.space L.space) (hfix : EqOn f id B.space)
    {W : Set E} (hW : Convex ℝ W) (hWopen : IsOpen W) (hLW : L.space ⊆ W) :
    ∃ h : E ≃ₜ E, IsPLHomeomorphOn h univ univ ∧ EqOn h f L.space ∧ EqOn h id Wᶜ ∧
      (∀ x, ℓ (h x) = ℓ x) ∧ (∀ S : Set E, heightIndex (h '' S) ℓ = heightIndex S ℓ) := by
  exact exists_isPLHomeomorphOn_extension_preserving_height_of_eqOn_compl ℓ hℓ hB hL hbase
    hf hfix hW hWopen (fun _ hx => (hx.2 (hLW hx.1)).elim)
end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/HeightExtension.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LevelConvexification.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_isPLHomeomorphOn_convex_image_strict_separation_of_subset_fiber
    (hdimE : Module.finrank ℝ E = 3) (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    {D : Set E} (hD : IsPLBall 2 D) {r : ℝ} (hDr : D ⊆ {x | ℓ x = r})
    {p : E} (hpr : ℓ p = r) (hp : D ∉ 𝓝[{x | ℓ x = r}] p)
    {W : Set E} (hW : Convex ℝ W) (hWopen : IsOpen W) (hDW : D ⊆ W) :
    ∃ (h : E ≃ₜ E) (m : E →ₗ[ℝ] ℝ), IsPLHomeomorphOn h univ univ ∧ EqOn h id Wᶜ ∧
      (∀ x, ℓ (h x) = ℓ x) ∧ Convex ℝ (h '' D) ∧
      m ≠ 0 ∧ (∀ x ∈ h '' D \ {h p}, m (h p) < m x) ∧
      (∀ S : Set E, heightIndex (h '' S) ℓ = heightIndex S ℓ) := by
  classical
  obtain ⟨e, π, hleft, hfixed, -⟩ := exists_affine_coordinates_of_linear_fiber hdimE ℓ hℓ r
  obtain ⟨T, hT, hTcard, hDpT, hTr, hTspan⟩ :=
    exists_affineIndependent_openSimplex_superset_of_subset_fiber hdimE ℓ hℓ
      (hD.isPolyhedron.isCompact.insert p).isBounded (by
        rintro x (rfl | hx)
        · exact hpr
        · exact hDr hx)
  have hDT : D ⊆ openSimplex T := fun x hx => hDpT (mem_insert_of_mem p hx)
  have hpT : p ∈ openSimplex T := hDpT (mem_insert p D)
  let P : Set E := convexHull ℝ (T : Set E)
  let Q : Finset (EuclideanSpace ℝ (Fin 2)) := T.image π
  let C₀ : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ (Q : Set _)
  have hP : IsPolyhedron P := isPolyhedron_convexHull_of_affineIndependent T hT
  have hDP : D ⊆ P := hDT.trans (openSimplex_subset_convexHull T)
  have hπinj : InjOn π P := by
    intro x hx y hy hxy
    exact ((hfixed x).mpr (hTr hx)).symm.trans ((congrArg e hxy).trans ((hfixed y).mpr (hTr hy)))
  have hQ : AffineIndependent ℝ ((↑) : Q → EuclideanSpace ℝ (Fin 2)) :=
    affineIndependent_image_of_injOn_convexHull π.toAffineMap hT hπinj
  have hQcard : Q.card = 3 := by
    rw [Finset.card_image_of_injOn (hπinj.mono (subset_convexHull ℝ _)), hTcard]
  have hQint : interior C₀ = openSimplex Q := interior_convexHull_eq_openSimplex hQ (by
    simpa only [finrank_euclideanSpace, Fintype.card_fin] using hQcard)
  have hC₀ : IsPolyhedron C₀ := isPolyhedron_convexHull_of_affineIndependent Q hQ
  have hπP : π '' P = C₀ := by
    change π.toAffineMap '' convexHull ℝ (T : Set E) = convexHull ℝ ((T.image π : Finset _) : Set _)
    rw [AffineMap.image_convexHull, Finset.coe_image]
    rfl
  have hπpl : IsPLHomeomorphOn π P C₀ :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hP
      ((isPiecewiseAffineOn_of_affine π.toAffineMap isOpen_univ).mono_of_isPolyhedron hP
          (subset_univ _))
      ⟨fun x hx => hπP ▸ mem_image_of_mem π hx, hπinj, fun y hy => hπP.symm ▸ hy⟩
  have hepl : IsPLHomeomorphOn e C₀ P := hπpl.symm.congr (by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hπpl.bijOn.surjOn hy
    exact ((hfixed x).mpr (hTr hx)).trans (hπpl.bijOn.invOn_invFunOn.1 hx).symm)
  have hπopen : π '' openSimplex T = openSimplex Q := by
    have h := image_openSimplex_affineMap π.toAffineMap T (hπinj.mono (subset_convexHull ℝ _))
    simp only [LinearMap.coe_toAffineMap] at h
    convert h using 1
    congr 1
    ext y
    simp only [Q, Finset.mem_image]
  have hDπ : IsPLBall 2 (π '' D) :=
    hD.of_isPLHomeomorphOn (hπpl.restrict hD.isPolyhedron hDP)
  let U := interior C₀ ∩ e ⁻¹' W
  have hU : IsOpen U := isOpen_interior.inter
    (hWopen.preimage e.continuous_of_finiteDimensional)
  have hDU : π '' D ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hQint, ← hπopen]
      exact mem_image_of_mem π (hDT hx)
    · change e (π x) ∈ W
      rw [(hfixed x).mpr (hDr hx)]
      exact hDW hx
  have hπp : π p ∉ interior (π '' D) := by
    intro hπp
    apply hp
    have hcont : Filter.Tendsto π (𝓝[{x | ℓ x = r}] p) (𝓝 (π p)) :=
      π.continuous_of_finiteDimensional.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [hcont (mem_interior_iff_mem_nhds.mp hπp), self_mem_nhdsWithin] with y hy hyr
    obtain ⟨x, hx, hxy⟩ := hy
    have heq := congrArg e hxy
    rw [(hfixed x).mpr (hDr hx), (hfixed y).mpr hyr] at heq
    exact heq ▸ hx
  obtain ⟨g, C, m, hg, hgfix, hgD, hC, hm, hsep⟩ :=
    exists_isPLHomeomorphOn_convex_image_strict_separation hDπ hπp hU hDU
  have hgfixC : EqOn g id C₀ᶜ := hgfix.mono
    (compl_subset_compl.mpr (inter_subset_left.trans interior_subset))
  have hgCbij : BijOn g C₀ C₀ := by
    simpa only [compl_compl] using ((bijOn_id C₀ᶜ).congr hgfixC.symm).compl g.bijective
  have hgC : IsPLHomeomorphOn g C₀ C₀ := by
    have h := hg.restrict hC₀ (subset_univ _)
    rwa [hgCbij.image_eq] at h
  let f : E → E := fun x => e (g (π x))
  have hf : IsPLHomeomorphOn f P P := hπpl.trans (hgC.trans hepl)
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  let L := simplexComplex T hT
  let B := simplexBoundary T hT
  have hLspace : L.space = P := simplexComplex_space T hT hTne
  let _ : Finite L.faces := (simplexComplex_faces_finite T hT).to_subtype
  have hB : B.faces ⊆ L.faces := simplexBoundary_faces_subset_simplexComplex T hT
  have hBP : B.space ⊆ P := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := B.mem_space_iff.mp hx
    exact convexHull_mono (Finset.coe_subset.mpr hs.1) hxs
  have hfix : EqOn f id B.space := by
    intro x hx
    have hxP := hBP hx
    have hxU : π x ∉ U := by
      rintro ⟨hxint, -⟩
      rw [hQint, ← hπopen] at hxint
      obtain ⟨y, hy, hyx⟩ := hxint
      have heq := hπinj (openSimplex_subset_convexHull T hy) hxP hyx
      have hxopen : x ∈ openSimplex T := heq ▸ hy
      rw [openSimplex_eq_sdiff_simplexBoundary T hT] at hxopen
      exact hxopen.2 hx
    change e (g (π x)) = x
    rw [hgfix hxU, id_eq]
    exact (hfixed x).mpr (hTr hxP)
  have hfW : EqOn f id (L.space \ W) := by
    rintro x ⟨hx, hxW⟩
    have hxP : x ∈ P := hLspace ▸ hx
    have hxU : π x ∉ U := by
      rintro ⟨-, hyW⟩
      apply hxW
      change e (π x) ∈ W at hyW
      rwa [(hfixed x).mpr (hTr hxP)] at hyW
    change e (g (π x)) = x
    rw [hgfix hxU, id_eq]
    exact (hfixed x).mpr (hTr hxP)
  have hbase : ∀ x ∈ L.space, x ∉ B.space → L.space ∈ 𝓝[{y | ℓ y = r}] x := by
    intro x hx hxB
    have hxP : x ∈ P := hLspace ▸ hx
    have hxopen : x ∈ openSimplex T := by
      rw [openSimplex_eq_sdiff_simplexBoundary T hT]
      exact ⟨hxP, hxB⟩
    have hgerm := (eventually_mem_convexHull_iff_sub_mem_vectorSpan hT hxopen).filter_mono
      (nhdsWithin_le_nhds (s := {y | ℓ y = r}))
    filter_upwards [hgerm, self_mem_nhdsWithin] with y hy hyl
    rw [hLspace]
    apply hy.mpr
    rw [hTspan, LinearMap.mem_ker, map_sub]
    exact sub_eq_zero.mpr (hyl.trans (hTr hxP).symm)
  have hfL : IsPLHomeomorphOn f L.space L.space := by rwa [hLspace]
  obtain ⟨h, hh, hhf, hhfix, hhℓ, hhInd⟩ :=
    exists_isPLHomeomorphOn_extension_preserving_height_of_eqOn_compl ℓ hℓ hB
      (hLspace.trans_le hTr) hbase hfL hfix hW hWopen hfW
  have himage : h '' D = e '' C := by
    rw [(hhf.mono (hDP.trans_eq hLspace.symm)).image_eq]
    change (e ∘ g ∘ π) '' D = e '' C
    rw [image_comp, image_comp, hgD]
  have hhp : h p = e (g (π p)) := hhf (hLspace.symm ▸ openSimplex_subset_convexHull T hpT)
  have hmπ : m.comp π ≠ 0 := by
    intro hzero
    apply hm
    ext y
    have h := congrArg (fun l : E →ₗ[ℝ] ℝ => l (e y)) hzero
    simpa only [LinearMap.comp_apply, hleft y, LinearMap.zero_apply] using h
  refine ⟨h, m.comp π, hh, hhfix, hhℓ, ?_, hmπ, ?_, hhInd⟩
  · rw [himage]
    exact hC.affine_image e
  · rintro x ⟨hx, hxp⟩
    rw [himage] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hyp : y ≠ g (π p) := by
      intro heq
      apply hxp
      change e y = h p
      rw [heq, hhp]
    change m (π (h p)) < m (π (e y))
    rw [hhp, hleft, hleft]
    exact hsep y ⟨hy, hyp⟩

theorem exists_isPLHomeomorphOn_convex_image_of_subset_fiber
    (hdimE : Module.finrank ℝ E = 3) (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    {D : Set E} (hD : IsPLBall 2 D) {r : ℝ} (hDr : D ⊆ {x | ℓ x = r})
    {W : Set E} (hW : Convex ℝ W) (hWopen : IsOpen W) (hDW : D ⊆ W) :
    ∃ h : E ≃ₜ E, IsPLHomeomorphOn h univ univ ∧ EqOn h id Wᶜ ∧
      (∀ x, ℓ (h x) = ℓ x) ∧ Convex ℝ (h '' D) ∧
      (∀ S : Set E, heightIndex (h '' S) ℓ = heightIndex S ℓ) := by
  obtain ⟨e, π, hleft, -, he⟩ := exists_affine_coordinates_of_linear_fiber hdimE ℓ hℓ r
  have hcompact := hD.isPolyhedron.isCompact.image π.continuous_of_finiteDimensional
  obtain ⟨z, hz⟩ := (Set.ne_univ_iff_exists_notMem _).mp hcompact.ne_univ
  have hpD : e z ∉ D := fun hx => hz ⟨e z, hx, hleft z⟩
  have hp : D ∉ 𝓝[{x | ℓ x = r}] (e z) :=
    fun h => hpD (mem_of_mem_nhdsWithin (he z) h)
  obtain ⟨h, -, hh, hfix, hheight, hconvex, -, -, hindex⟩ :=
    exists_isPLHomeomorphOn_convex_image_strict_separation_of_subset_fiber hdimE ℓ hℓ hD hDr
      (he z) hp hW hWopen hDW
  exact ⟨h, hh, hfix, hheight, hconvex, hindex⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LevelConvexification.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/TriangleConvexification.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_isPLHomeomorphOn_triangle_image_strict_separation
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsPLBall 2 D)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∉ interior D)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hDU : D ⊆ U) :
    ∃ (h : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2))
      (T : Finset (EuclideanSpace ℝ (Fin 2)))
      (ℓ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ),
      T.card = 3 ∧ AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin 2)) ∧
      IsPLHomeomorphOn h univ univ ∧ EqOn h id Uᶜ ∧
      h '' D = convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ℓ ≠ 0 ∧ ∀ x ∈ convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) \ {h p},
        ℓ (h p) < ℓ x := by
  classical
  obtain ⟨g, C, hC, hg, hgD, hgfront, hgfix⟩ :=
    exists_isPLHomeomorphOn_straighten_of_isPLBall_two hD hU hDU
  have hCtriangle := hC
  obtain ⟨v, hv, hCv⟩ := hC
  let T : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image v
  have hTrange : (T : Set (EuclideanSpace ℝ (Fin 2))) = Set.range v := by simp [T]
  have hT : AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin 2)) :=
    AffineIndependent.mono (t := Set.range v) hv.range (by rw [hTrange])
  have hcard : T.card = 3 := by
    rw [Finset.card_image_of_injective _ hv.injective]
    simp
  have hCT : C = convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [hCv, hTrange]
  have hCU : C ⊆ U := by
    rintro y hy
    obtain ⟨x, hx, rfl⟩ := hgD.symm ▸ hy
    by_contra hxU
    have hgg : g (g x) = g x := hgfix hxU
    have heq : g x = x := g.injective hgg
    exact hxU (heq.symm ▸ hDU hx)
  by_cases hpD : p ∈ D
  · have hpfront : p ∈ frontier D := by
      rw [hD.isPolyhedron.isCompact.isClosed.frontier_eq]
      exact ⟨hpD, hp⟩
    have hgp : g p ∈ frontier C := hgfront ▸ mem_image_of_mem g hpfront
    have hspan : affineSpan ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ := by
      have h := hT.affineSpan_eq_top_iff_card_eq_finrank_add_one
      rw [Subtype.range_coe] at h
      exact h.mpr (by simpa using hcard)
    have hboundary : (simplexBoundary T hT).space =
        frontier (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2)))) := by
      rw [simplexBoundary_space T hT (by omega),
        frontier_convexHull_eq_biUnion_erase T hT hspan]
    obtain ⟨k, hk, hkC, hkp, hkfix⟩ :=
      exists_isPLHomeomorphOn_simplex_boundary_mem_vertices T hT (by omega) hspan
        (by rwa [hboundary, ← hCT]) hU (by rwa [← hCT])
    obtain ⟨ℓ, hℓ, hsep⟩ :=
      exists_linearMap_lt_on_convexHull_sdiff_singleton T hT (by omega) hkp
    have himage : (g.trans k) '' D = convexHull ℝ (T : Set _) := by
      change (k ∘ g) '' D = _
      rw [image_comp, hgD, hCT, hkC]
    refine ⟨g.trans k, T, ℓ, hcard, hT, hg.trans hk, ?_, himage, hℓ, hsep⟩
    intro x hx
    change k (g x) = x
    rw [hgfix hx, id_eq, hkfix hx, id_eq]
  · have hgp : g p ∉ C := by
      rw [← hgD]
      exact fun ⟨x, hx, hxp⟩ => hpD (g.injective hxp ▸ hx)
    obtain ⟨ℓ, u, hpu, hu⟩ := geometric_hahn_banach_point_closed hCtriangle.convex
      hCtriangle.isCompact.isClosed hgp
    have hCne : C.Nonempty := by
      rw [hCv]
      exact ⟨v 0, subset_convexHull ℝ _ (mem_range_self 0)⟩
    have hℓ : ℓ.toLinearMap ≠ 0 := by
      intro h
      obtain ⟨y, hy⟩ := hCne
      have hlt := hpu.trans (hu y hy)
      change ℓ.toLinearMap (g p) < ℓ.toLinearMap y at hlt
      simp only [h, LinearMap.zero_apply, lt_self_iff_false] at hlt
    refine ⟨g, T, ℓ.toLinearMap, hcard, hT, hg, hgfix, ?_, hℓ, ?_⟩
    · exact hgD.trans hCT
    · intro x hx
      apply hpu.trans
      apply hu x
      exact hCT ▸ hx.1

theorem exists_isPLHomeomorphOn_triangle_image_strict_separation_of_subset_fiber
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdimE : Module.finrank ℝ E = 3) (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    {D : Set E} (hD : IsPLBall 2 D) {r : ℝ} (hDr : D ⊆ {x | ℓ x = r})
    {p : E} (hpr : ℓ p = r) (hp : D ∉ 𝓝[{x | ℓ x = r}] p)
    {W : Set E} (hW : Convex ℝ W) (hWopen : IsOpen W) (hDW : D ⊆ W) :
    ∃ (h : E ≃ₜ E) (m : E →ₗ[ℝ] ℝ)
      (e : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] E)
      (T : Finset (EuclideanSpace ℝ (Fin 2))),
      IsPLHomeomorphOn h univ univ ∧ EqOn h id Wᶜ ∧
      (∀ x, ℓ (h x) = ℓ x) ∧ T.card = 3 ∧
      AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin 2)) ∧
      Function.Injective e ∧ h '' D = e '' convexHull ℝ (T : Set _) ∧
      m ≠ 0 ∧ (∀ x ∈ h '' D \ {h p}, m (h p) < m x) ∧
      ∀ S : Set E, heightIndex (h '' S) ℓ = heightIndex S ℓ := by
  classical
  obtain ⟨e, π, hleft, hfixed, -⟩ :=
    exists_affine_coordinates_of_linear_fiber hdimE ℓ hℓ r
  obtain ⟨Q, hQ, hQcard, hDpQ, hQr, hQspan⟩ :=
    exists_affineIndependent_openSimplex_superset_of_subset_fiber hdimE ℓ hℓ
      (hD.isPolyhedron.isCompact.insert p).isBounded (by
        rintro x (rfl | hx)
        · exact hpr
        · exact hDr hx)
  have hDQ : D ⊆ openSimplex Q := fun x hx => hDpQ (mem_insert_of_mem p hx)
  have hpQ : p ∈ openSimplex Q := hDpQ (mem_insert p D)
  let P : Set E := convexHull ℝ (Q : Set E)
  let R : Finset (EuclideanSpace ℝ (Fin 2)) := Q.image π
  let C₀ : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ (R : Set _)
  have hP : IsPolyhedron P := isPolyhedron_convexHull_of_affineIndependent Q hQ
  have hDP : D ⊆ P := hDQ.trans (openSimplex_subset_convexHull Q)
  have hπinj : InjOn π P := by
    intro x hx y hy hxy
    exact ((hfixed x).mpr (hQr hx)).symm.trans
      ((congrArg e hxy).trans ((hfixed y).mpr (hQr hy)))
  have hR : AffineIndependent ℝ ((↑) : R → EuclideanSpace ℝ (Fin 2)) :=
    affineIndependent_image_of_injOn_convexHull π.toAffineMap hQ hπinj
  have hRcard : R.card = 3 := by
    rw [Finset.card_image_of_injOn (hπinj.mono (subset_convexHull ℝ _)), hQcard]
  have hRint : interior C₀ = openSimplex R := interior_convexHull_eq_openSimplex hR (by
    simpa only [finrank_euclideanSpace, Fintype.card_fin] using hRcard)
  have hC₀ : IsPolyhedron C₀ := isPolyhedron_convexHull_of_affineIndependent R hR
  have hπP : π '' P = C₀ := by
    change π.toAffineMap '' convexHull ℝ (Q : Set E) =
      convexHull ℝ ((Q.image π : Finset _) : Set _)
    rw [AffineMap.image_convexHull, Finset.coe_image]
    rfl
  have hπpl : IsPLHomeomorphOn π P C₀ :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hP
      ((isPiecewiseAffineOn_of_affine π.toAffineMap isOpen_univ).mono_of_isPolyhedron
        hP (subset_univ _))
      ⟨fun x hx => hπP ▸ mem_image_of_mem π hx, hπinj,
        fun y hy => hπP.symm ▸ hy⟩
  have hepl : IsPLHomeomorphOn e C₀ P := hπpl.symm.congr (by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hπpl.bijOn.surjOn hy
    exact ((hfixed x).mpr (hQr hx)).trans
      (hπpl.bijOn.invOn_invFunOn.1 hx).symm)
  have hπopen : π '' openSimplex Q = openSimplex R := by
    have h := image_openSimplex_affineMap π.toAffineMap Q
      (hπinj.mono (subset_convexHull ℝ _))
    simp only [LinearMap.coe_toAffineMap] at h
    convert h using 1
    congr 1
    ext y
    simp only [R, Finset.mem_image]
  have hDπ : IsPLBall 2 (π '' D) :=
    hD.of_isPLHomeomorphOn (hπpl.restrict hD.isPolyhedron hDP)
  let U := interior C₀ ∩ e ⁻¹' W
  have hU : IsOpen U := isOpen_interior.inter
    (hWopen.preimage e.continuous_of_finiteDimensional)
  have hDU : π '' D ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hRint, ← hπopen]
      exact mem_image_of_mem π (hDQ hx)
    · change e (π x) ∈ W
      rw [(hfixed x).mpr (hDr hx)]
      exact hDW hx
  have hπp : π p ∉ interior (π '' D) := by
    intro hπp
    apply hp
    have hcont : Filter.Tendsto π (𝓝[{x | ℓ x = r}] p) (𝓝 (π p)) :=
      π.continuous_of_finiteDimensional.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    filter_upwards [hcont (mem_interior_iff_mem_nhds.mp hπp), self_mem_nhdsWithin]
      with y hy hyr
    obtain ⟨x, hx, hxy⟩ := hy
    have heq := congrArg e hxy
    rw [(hfixed x).mpr (hDr hx), (hfixed y).mpr hyr] at heq
    exact heq ▸ hx
  obtain ⟨g, T, m, hTcard, hT, hg, hgfix, hgD, hm, hsep⟩ :=
    exists_isPLHomeomorphOn_triangle_image_strict_separation hDπ hπp hU hDU
  have hgfixC : EqOn g id C₀ᶜ := hgfix.mono
    (compl_subset_compl.mpr (inter_subset_left.trans interior_subset))
  have hgCbij : BijOn g C₀ C₀ := by
    simpa only [compl_compl] using
      ((bijOn_id C₀ᶜ).congr hgfixC.symm).compl g.bijective
  have hgC : IsPLHomeomorphOn g C₀ C₀ := by
    have h := hg.restrict hC₀ (subset_univ _)
    rwa [hgCbij.image_eq] at h
  let f : E → E := fun x => e (g (π x))
  have hf : IsPLHomeomorphOn f P P := hπpl.trans (hgC.trans hepl)
  have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
  let L := simplexComplex Q hQ
  let B := simplexBoundary Q hQ
  have hLspace : L.space = P := simplexComplex_space Q hQ hQne
  let _ : Finite L.faces := (simplexComplex_faces_finite Q hQ).to_subtype
  have hB : B.faces ⊆ L.faces := simplexBoundary_faces_subset_simplexComplex Q hQ
  have hBP : B.space ⊆ P := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := B.mem_space_iff.mp hx
    exact convexHull_mono (Finset.coe_subset.mpr hs.1) hxs
  have hfix : EqOn f id B.space := by
    intro x hx
    have hxP := hBP hx
    have hxU : π x ∉ U := by
      rintro ⟨hxint, -⟩
      rw [hRint, ← hπopen] at hxint
      obtain ⟨y, hy, hyx⟩ := hxint
      have heq := hπinj (openSimplex_subset_convexHull Q hy) hxP hyx
      have hxopen : x ∈ openSimplex Q := heq ▸ hy
      rw [openSimplex_eq_sdiff_simplexBoundary Q hQ] at hxopen
      exact hxopen.2 hx
    change e (g (π x)) = x
    rw [hgfix hxU, id_eq]
    exact (hfixed x).mpr (hQr hxP)
  have hfW : EqOn f id (L.space \ W) := by
    rintro x ⟨hx, hxW⟩
    have hxP : x ∈ P := hLspace ▸ hx
    have hxU : π x ∉ U := by
      rintro ⟨-, hyW⟩
      apply hxW
      change e (π x) ∈ W at hyW
      rwa [(hfixed x).mpr (hQr hxP)] at hyW
    change e (g (π x)) = x
    rw [hgfix hxU, id_eq]
    exact (hfixed x).mpr (hQr hxP)
  have hbase : ∀ x ∈ L.space, x ∉ B.space →
      L.space ∈ 𝓝[{y | ℓ y = r}] x := by
    intro x hx hxB
    have hxP : x ∈ P := hLspace ▸ hx
    have hxopen : x ∈ openSimplex Q := by
      rw [openSimplex_eq_sdiff_simplexBoundary Q hQ]
      exact ⟨hxP, hxB⟩
    have hgerm := (eventually_mem_convexHull_iff_sub_mem_vectorSpan hQ hxopen).filter_mono
      (nhdsWithin_le_nhds (s := {y | ℓ y = r}))
    filter_upwards [hgerm, self_mem_nhdsWithin] with y hy hyl
    rw [hLspace]
    apply hy.mpr
    rw [hQspan, LinearMap.mem_ker, map_sub]
    exact sub_eq_zero.mpr (hyl.trans (hQr hxP).symm)
  have hfL : IsPLHomeomorphOn f L.space L.space := by rwa [hLspace]
  obtain ⟨h, hh, hhf, hhfix, hhℓ, hhInd⟩ :=
    exists_isPLHomeomorphOn_extension_preserving_height_of_eqOn_compl ℓ hℓ hB
      (hLspace.trans_le hQr) hbase hfL hfix hW hWopen hfW
  have himage : h '' D = e '' convexHull ℝ (T : Set _) := by
    rw [(hhf.mono (hDP.trans_eq hLspace.symm)).image_eq]
    change (e ∘ g ∘ π) '' D = e '' convexHull ℝ (T : Set _)
    rw [image_comp, image_comp, hgD]
  have hhp : h p = e (g (π p)) :=
    hhf (hLspace.symm ▸ openSimplex_subset_convexHull Q hpQ)
  have hmπ : m.comp π ≠ 0 := by
    intro hzero
    apply hm
    ext y
    have h := congrArg (fun l : E →ₗ[ℝ] ℝ => l (e y)) hzero
    simpa only [LinearMap.comp_apply, hleft y, LinearMap.zero_apply] using h
  refine ⟨h, m.comp π, e, T, hh, hhfix, hhℓ, hTcard, hT, hleft.injective,
    himage, hmπ, ?_, hhInd⟩
  rintro x ⟨hx, hxp⟩
  rw [himage] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hyp : y ≠ g (π p) := by
    intro heq
    apply hxp
    change e y = h p
    rw [heq, hhp]
  change m (π (h p)) < m (π (e y))
  rw [hhp, hleft, hleft]
  exact hsep y ⟨hy, hyp⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/TriangleConvexification.lean ======
