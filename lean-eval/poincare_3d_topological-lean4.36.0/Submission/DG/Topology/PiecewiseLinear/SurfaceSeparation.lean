-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/TransverseSegment.lean, DifferentialGeometry/Topology/PiecewiseLinear/OpenPLPath.lean, DifferentialGeometry/Topology/PiecewiseLinear/CircleMap.lean, DifferentialGeometry/Topology/PiecewiseLinear/SingleIntersectionCircle.lean, DifferentialGeometry/Topology/PiecewiseLinear/SurfaceSeparation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.GeneralPosition
import Submission.DG.Topology.PiecewiseLinear.ManifoldConnectivity
import Submission.DG.Topology.PiecewiseLinear.PLPath
import Submission.DG.Topology.PiecewiseLinear.CircleArcs
import Submission.DG.Topology.PiecewiseLinear.Pasting
import Submission.DG.Topology.PiecewiseLinear.BoundaryCrossingObstruction

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/TransverseSegment.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_transverse_segment_at_openSimplex
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {s : Finset E} (hs : s ∈ K.faces)
    (hmax : ∀ u ∈ K.faces, s ⊆ u → u.card ≤ s.card) {x : E} (hx : x ∈ openSimplex s)
    (hdim : Module.finrank ℝ E = s.card) :
    ∃ v : E, ∃ r : ℝ, 0 < r ∧ v ∉ vectorSpan ℝ (s : Set E) ∧
      Submodule.span ℝ {v} ⊔ vectorSpan ℝ (s : Set E) = ⊤ ∧
        ∀ t ∈ Icc (-r) r, x + t • v ∈ K.space ↔ t = 0 := by
  obtain ⟨z, hz⟩ := K.nonempty_of_mem_faces hs
  let _ : Nonempty s := ⟨⟨z, hz⟩⟩
  have hrange : range ((↑) : s → E) = (s : Set E) := by ext y; simp
  have hrank : Module.finrank ℝ (vectorSpan ℝ (s : Set E)) + 1 = s.card := by
    have h := (K.indep hs).finrank_vectorSpan_add_one
    change Module.finrank ℝ (vectorSpan ℝ (range ((↑) : s → E))) + 1 = Fintype.card s at h
    rw [hrange] at h
    simpa only [Fintype.card_coe] using h
  have hproper : vectorSpan ℝ (s : Set E) ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top, hdim] at hrank
    omega
  obtain ⟨v, hv⟩ := SetLike.exists_not_mem_of_ne_top (vectorSpan ℝ (s : Set E)) hproper rfl
  have hsup : Submodule.span ℝ {v} ⊔ vectorSpan ℝ (s : Set E) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [sup_comm, Submodule.finrank_sup_span_singleton hv, hrank, hdim]
  have hlocal := eventually_mem_space_iff_sub_mem_vectorSpan K hs hmax hx
  have htend : Filter.Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa only [zero_smul, add_zero] using
      (show Continuous (fun t : ℝ => x + t • v) by fun_prop).tendsto 0
  have hline : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ K.space ↔ t = 0 := by
    filter_upwards [htend.eventually hlocal] with t ht
    rw [ht, add_sub_cancel_left]
    constructor
    · intro h
      by_contra ht0
      exact hv ((Submodule.smul_mem_iff _ ht0).mp h)
    · rintro rfl
      simpa only [zero_smul] using (vectorSpan ℝ (s : Set E)).zero_mem
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hline
  refine ⟨v, δ / 2, half_pos hδ, hv, hsup, fun t ht => hball ?_⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
  exact (abs_le.mpr ht).trans_lt (by linarith)

open Classical in
theorem IsCombinatorialManifold.exists_transverse_segment
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hdim : Module.finrank ℝ E = 3)
    (hne : K.space.Nonempty) :
    ∃ s ∈ K.faces, ∃ x ∈ openSimplex s, ∃ v : E, ∃ r : ℝ,
      s.card = 3 ∧ 0 < r ∧ v ∉ vectorSpan ℝ (s : Set E) ∧
        Submodule.span ℝ {v} ⊔ vectorSpan ℝ (s : Set E) = ⊤ ∧
          ∀ t ∈ Icc (-r) r, x + t • v ∈ K.space ↔ t = 0 := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨a, ha, _⟩ := K.mem_space_iff.mp hp
  obtain ⟨s, hs, _, hcard⟩ :=
    hK.isCombinatorialManifoldWithBoundary.exists_face_superset_card_eq ha
  have hmax : ∀ u ∈ K.faces, s ⊆ u → u.card ≤ s.card := by
    intro u hu _
    rw [hcard]
    exact hK.card_le K hu
  have hx := centroid_mem_openSimplex (K.nonempty_of_mem_faces hs)
  obtain ⟨v, r, hr, hv, hspan, hline⟩ :=
    exists_transverse_segment_at_openSimplex K hs hmax hx (hdim.trans hcard.symm)
  exact ⟨s, hs, s.centroid ℝ id, hx, v, r, hcard, hr, hv, hspan, hline⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/TransverseSegment.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/OpenPLPath.lean ======
section


open Set Metric Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_isPLPath_of_isOpen {S : Set E} (hS : IsOpen S)
    (hconn : IsPreconnected S) (x y : S) : ∃ γ : Path x y, IsPLPath γ := by
  let R : Set S := {z | ∃ γ : Path x z, IsPLPath γ}
  have hRopen : IsOpen R := by
    apply Metric.isOpen_iff.mpr
    rintro z ⟨γ, hγ⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hS z z.property
    refine ⟨δ, hδ, fun w hw => ?_⟩
    have hseg : segment ℝ (z : E) (w : E) ⊆ S :=
      ((convex_ball (z : E) δ).segment_subset (mem_ball_self hδ) hw).trans hball
    exact ⟨γ.trans (segmentPath z w hseg), hγ.trans (isPLPath_segmentPath z w hseg)⟩
  have hRcompl : IsOpen Rᶜ := by
    apply Metric.isOpen_iff.mpr
    intro z hz
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hS z z.property
    refine ⟨δ, hδ, fun w hw => ?_⟩
    rintro ⟨γ, hγ⟩
    have hseg : segment ℝ (w : E) (z : E) ⊆ S :=
      ((convex_ball (z : E) δ).segment_subset hw (mem_ball_self hδ)).trans hball
    exact hz ⟨γ.trans (segmentPath w z hseg), hγ.trans (isPLPath_segmentPath w z hseg)⟩
  have hx : x ∈ R := by
    refine ⟨Path.refl x, isPLPath_of_forall_eq _ (z := (x : E)) ?_⟩
    intro t ht
    rw [Path.extend_apply _ ht]
    rfl
  let _ : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hconn
  have heq : R = univ := (show IsClopen R from ⟨isOpen_compl_iff.mp hRcompl, hRopen⟩).eq_univ ⟨x,
      hx⟩
  exact (heq.symm ▸ mem_univ y : y ∈ R)

theorem exists_piecewiseAffine_path_of_isOpen {S : Set E} (hS : IsOpen S)
    (hconn : IsPreconnected S) {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ∃ f : ℝ → E, IsPiecewiseAffineOn f (Icc 0 1) ∧ f 0 = x ∧ f 1 = y ∧
      MapsTo f (Icc 0 1) S := by
  obtain ⟨γ, hγ⟩ := exists_isPLPath_of_isOpen hS hconn (⟨x, hx⟩ : S) ⟨y, hy⟩
  exact ⟨fun t => (γ.extend t : E), hγ, by simp, by simp, fun t _ => (γ.extend t).property⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/OpenPLPath.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CircleMap.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open Classical in
theorem exists_piecewiseAffineOn_circle_of_paths
    {S : Set E} (hS : IsPLSphere 1 S) {p q : E} (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q)
    {f g : ℝ → F} (hf : IsPiecewiseAffineOn f (Icc 0 1))
    (hg : IsPiecewiseAffineOn g (Icc 0 1)) (h0 : f 0 = g 0) (h1 : f 1 = g 1) :
    ∃ (A B : Set E) (γ δ : ℝ → E) (H : E → F),
      IsPLHomeomorphOn γ (Icc 0 1) A ∧ IsPLHomeomorphOn δ (Icc 0 1) B ∧
        γ 0 = p ∧ γ 1 = q ∧ δ 0 = p ∧ δ 1 = q ∧ A ∪ B = S ∧ A ∩ B = {p, q} ∧
          IsPiecewiseAffineOn H S ∧ (∀ t ∈ Icc 0 1, H (γ t) = f t) ∧
            ∀ t ∈ Icc 0 1, H (δ t) = g t := by
  obtain ⟨A, B, γ, δ, hγ, hδ, hγ0, hγ1, hδ0, hδ1, hunion, hinter⟩ :=
    exists_arc_decomposition_of_isPLSphere_one hS hp hq hpq
  let a := Function.invFunOn γ (Icc 0 1)
  let b := Function.invFunOn δ (Icc 0 1)
  have ha : IsPiecewiseAffineOn (f ∘ a) A := by
    have h := hf.comp hγ.isPiecewiseAffineOn_invFunOn
    rwa [show A ∩ Function.invFunOn γ (Icc 0 1) ⁻¹' Icc 0 1 = A from
      inter_eq_left.mpr hγ.symm.bijOn.mapsTo] at h
  have hb : IsPiecewiseAffineOn (g ∘ b) B := by
    have h := hg.comp hδ.isPiecewiseAffineOn_invFunOn
    rwa [show B ∩ Function.invFunOn δ (Icc 0 1) ⁻¹' Icc 0 1 = B from
      inter_eq_left.mpr hδ.symm.bijOn.mapsTo] at h
  have ha0 : a p = 0 := hγ0 ▸ hγ.bijOn.invOn_invFunOn.1 (by norm_num)
  have ha1 : a q = 1 := hγ1 ▸ hγ.bijOn.invOn_invFunOn.1 (by norm_num)
  have hb0 : b p = 0 := hδ0 ▸ hδ.bijOn.invOn_invFunOn.1 (by norm_num)
  have hb1 : b q = 1 := hδ1 ▸ hδ.bijOn.invOn_invFunOn.1 (by norm_num)
  have hcommon : EqOn (f ∘ a) (g ∘ b) (A ∩ B) := by
    rw [hinter]
    rintro x (rfl | rfl)
    · simpa only [Function.comp_apply, ha0, hb0] using h0
    · simpa only [Function.comp_apply, ha1, hb1] using h1
  let H := A.piecewise (f ∘ a) (g ∘ b)
  have hI : IsPLBall 1 (Icc (0 : ℝ) 1) := isPLBall_Icc (by norm_num)
  have hH : IsPiecewiseAffineOn H S := by
    rw [← hunion]
    exact ha.piecewise_of_isClosed hb (hI.of_isPLHomeomorphOn hγ).isPolyhedron.isClosed
      (hI.of_isPLHomeomorphOn hδ).isPolyhedron.isClosed hcommon
  refine ⟨A, B, γ, δ, H, hγ, hδ, hγ0, hγ1, hδ0, hδ1, hunion, hinter, hH, ?_, ?_⟩
  · intro t ht
    rw [show H (γ t) = f (a (γ t)) from piecewise_eq_of_mem A _ _ (hγ.bijOn.mapsTo ht)]
    exact congrArg f (hγ.bijOn.invOn_invFunOn.1 ht)
  · intro t ht
    have hright : H (δ t) = g (b (δ t)) := by
      by_cases hx : δ t ∈ A
      · rw [show H (δ t) = f (a (δ t)) from piecewise_eq_of_mem A _ _ hx]
        exact hcommon ⟨hx, hδ.bijOn.mapsTo ht⟩
      · exact piecewise_eq_of_notMem A _ _ hx
    rw [hright]
    exact congrArg g (hδ.bijOn.invOn_invFunOn.1 ht)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CircleMap.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SingleIntersectionCircle.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open Classical in
theorem exists_piecewiseAffineOn_circle_single_intersection
    {S : Set E} (hS : IsPLSphere 1 S) {p q : E} (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q)
    {T : Set F} (hT : IsClosed T) (hconn : IsPreconnected Tᶜ)
    {x v : F} {r : ℝ} (hr : 0 < r)
    (hline : ∀ t ∈ Icc (-r) r, x + t • v ∈ T ↔ t = 0) :
    ∃ (A B : Set E) (γ δ : ℝ → E) (H : E → F),
      IsPLHomeomorphOn γ (Icc 0 1) A ∧ IsPLHomeomorphOn δ (Icc 0 1) B ∧
        A ∪ B = S ∧ A ∩ B = {γ 0, γ 1} ∧ IsPiecewiseAffineOn H univ ∧
          (∀ t ∈ Icc 0 1, H (γ t) = x + (r * t - r / 2) • v) ∧
            MapsTo H B Tᶜ ∧ S ∩ H ⁻¹' T = {γ (1 / 2)} := by
  let a := x + (-r / 2) • v
  let b := x + (r / 2) • v
  have ha : a ∈ Tᶜ := by
    intro h
    have := (hline (-r / 2) ⟨by linarith, by linarith⟩).mp h
    linarith
  have hb : b ∈ Tᶜ := by
    intro h
    have := (hline (r / 2) ⟨by linarith, by linarith⟩).mp h
    linarith
  obtain ⟨g, hg, hg0, hg1, hgT⟩ := exists_piecewiseAffine_path_of_isOpen
    hT.isOpen_compl hconn ha hb
  let f := AffineMap.lineMap (k := ℝ) a b
  have hf : IsPiecewiseAffineOn f (Icc 0 1) :=
    isPiecewiseAffineOn_of_affine_of_isHPolytope f isHPolytope_Icc
  have hfval : ∀ t, f t = x + (r * t - r / 2) • v := by
    intro t
    change AffineMap.lineMap (k := ℝ) (x + (-r / 2) • v) (x + (r / 2) • v) t = _
    rw [AffineMap.lineMap_apply_module, smul_add, smul_add, smul_smul, smul_smul,
      add_add_add_comm, ← add_smul, sub_add_cancel, one_smul, ← add_smul]
    congr 2
    ring
  obtain ⟨A, B, γ, δ, H, hγ, hδ, hγ0, hγ1, _, _, hunion, hinter, hH, hHγ, hHδ⟩ :=
    exists_piecewiseAffineOn_circle_of_paths hS hp hq hpq hf hg
      (by simpa only [f, AffineMap.lineMap_apply_zero] using hg0.symm)
      (by simpa only [f, AffineMap.lineMap_apply_one] using hg1.symm)
  obtain ⟨G, _, hG, _, hfix, _, _⟩ :=
    hH.exists_lipschitz_extension hS.isPolyhedron isOpen_univ (subset_univ S)
  have hGA : ∀ t ∈ Icc 0 1, G (γ t) = x + (r * t - r / 2) • v := by
    intro t ht
    rw [hfix (hunion.subset (Or.inl (hγ.bijOn.mapsTo ht))), hHγ t ht, hfval]
  have hGB : MapsTo G B Tᶜ := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := hδ.bijOn.surjOn hz
    rw [hfix (hunion.subset (Or.inr (hδ.bijOn.mapsTo ht))), hHδ t ht]
    exact hgT ht
  refine ⟨A, B, γ, δ, G, hγ, hδ, hunion, by simpa only [hγ0, hγ1] using hinter,
    hG, hGA, hGB, ?_⟩
  ext z
  constructor
  · rintro ⟨hz, hzT⟩
    rcases hunion.symm.subset hz with hzA | hzB
    · obtain ⟨t, ht, rfl⟩ := hγ.bijOn.surjOn hzA
      rw [mem_preimage, hGA t ht] at hzT
      have htr : r * t - r / 2 ∈ Icc (-r) r := by
        constructor <;> nlinarith [ht.1, ht.2]
      have ht0 := (hline _ htr).mp hzT
      have htval : t = 1 / 2 := by nlinarith
      simp only [htval, mem_singleton_iff]
    · exact (hGB hzB hzT).elim
  · rintro rfl
    refine ⟨hunion.subset (Or.inl (hγ.bijOn.mapsTo (by norm_num))), ?_⟩
    rw [mem_preimage, hGA _ (by norm_num)]
    have heq : r * (1 / 2) - r / 2 = 0 := by ring
    rw [heq]
    exact (hline 0 ⟨by linarith, hr.le⟩).mpr rfl

open Classical in
omit [FiniteDimensional ℝ E] in
theorem exists_translate_circle_single_intersection_avoiding_finite
    {A B S Z : Set E} {γ : ℝ → E} {H : E → F}
    (hγ : IsPLHomeomorphOn γ (Icc 0 1) A) (hB : IsCompact B) (hunion : A ∪ B = S)
    (hH : Continuous H) {T : Set F} (hT : IsClosed T) (hHB : MapsTo H B Tᶜ)
    {x v : F} {r : ℝ} (hr : 0 < r)
    (hA : ∀ t ∈ Icc 0 1, H (γ t) = x + (r * t - r / 2) • v)
    (hline : ∀ t ∈ Icc (-r) r, x + t • v ∈ T ↔ t = 0) (hZ : Z.Finite) :
    ∃ a t : ℝ, t ∈ Ioo 0 1 ∧ γ t ∉ Z ∧ a = r / 2 - r * t ∧
      MapsTo (fun z => H z + a • v) B Tᶜ ∧
        S ∩ (fun z => H z + a • v) ⁻¹' T = {γ t} := by
  have hevent : ∀ᶠ t : ℝ in nhds (1 / 2), ∀ z ∈ B, H z + (r / 2 - r * t) • v ∈ Tᶜ := by
    apply hB.eventually_forall_of_forall_eventually
    intro z hz
    have hc : Continuous (fun w : ℝ × E => H w.2 + (r / 2 - r * w.1) • v) := by fun_prop
    have heq : r / 2 - r * (1 / 2) = 0 := by ring
    exact
      (hc.tendsto (1 / 2, z)).eventually (hT.isOpen_compl.mem_nhds (by
        simpa only [heq, zero_smul, add_zero] using hHB hz))
  have hnhds : {t : ℝ | (∀ z ∈ B, H z + (r / 2 - r * t) • v ∈ Tᶜ) ∧ t ∈ Ioo 0 1} ∈
      nhds (1 / 2) := Filter.inter_mem hevent (isOpen_Ioo.mem_nhds (by norm_num))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hbad : (Function.invFunOn γ (Icc 0 1) '' Z).Finite := hZ.image _
  obtain ⟨t, ht, havoid⟩ := ((Set.Ioo_infinite
    (show (1 / 2 : ℝ) - ε < 1 / 2 + ε by linarith)).sdiff hbad).nonempty
  have htball : t ∈ Metric.ball (1 / 2 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨hBt, ht01⟩ := hball htball
  have htcc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht01
  have htZ : γ t ∉ Z := by
    intro h
    exact havoid ⟨γ t, h, hγ.bijOn.invOn_invFunOn.1 htcc⟩
  refine ⟨r / 2 - r * t, t, ht01, htZ, rfl, hBt, ?_⟩
  have hvalue : ∀ u ∈ Icc 0 1,
      H (γ u) + (r / 2 - r * t) • v = x + (r * (u - t)) • v := by
    intro u hu
    rw [hA u hu, add_assoc, ← add_smul]
    congr 2
    ring
  ext z
  constructor
  · rintro ⟨hz, hzT⟩
    rcases hunion.symm.subset hz with hzA | hzB
    · obtain ⟨u, hu, rfl⟩ := hγ.bijOn.surjOn hzA
      rw [mem_preimage, hvalue u hu] at hzT
      have hrut : r * (u - t) ∈ Icc (-r) r := by
        constructor <;> nlinarith [hu.1, hu.2, ht01.1, ht01.2]
      have heq := (hline _ hrut).mp hzT
      have hut : u = t := by nlinarith
      simp only [hut, mem_singleton_iff]
    · exact (hBt z hzB hzT).elim
  · rintro rfl
    refine ⟨hunion.subset (Or.inl (hγ.bijOn.mapsTo htcc)), ?_⟩
    rw [mem_preimage, hvalue t htcc, sub_self, mul_zero]
    exact (hline 0 ⟨by linarith, hr.le⟩).mpr rfl

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SingleIntersectionCircle.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SurfaceSeparation.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open Classical in
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem affineIndependent_of_card_eq_two_of_injOn
    {s : Finset E} (hs : s.card = 2) {f : E → F} (hf : InjOn f (s : Set E)) :
    AffineIndependent ℝ (fun x : s => f x) := by
  apply (affineIndependent_image_iff s f).mpr
  refine ⟨hf, ?_⟩
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
  have hne : f a ≠ f b := fun h => hab (hf (by simp) (by simp) h)
  have hrange : range (![f a, f b] : Fin 2 → F) = (Finset.image f {a, b} : Set F) := by
    ext y
    simp [or_comm]
  have h := (affineIndependent_of_ne ℝ hne).range
  change AffineIndependent ℝ ((↑) : range (![f a, f b] : Fin 2 → F) → F) at h
  rw [hrange] at h
  exact h

open Classical in
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem span_singleton_le_vectorSpan_image_of_affine_line
    {s : Finset E} (hs : s.card = 2) {f : E → F} (hf : InjOn f (s : Set E))
    {x v : F} (hline : ∀ y ∈ s, ∃ a : ℝ, f y = x + a • v) :
    Submodule.span ℝ {v} ≤ vectorSpan ℝ (s.image f : Set F) := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
  obtain ⟨α, hα⟩ := hline a (by simp)
  obtain ⟨β, hβ⟩ := hline b (by simp)
  have hne : α - β ≠ 0 := by
    intro h
    have heq : f a = f b := by rw [hα, hβ, sub_eq_zero.mp h]
    exact hab (hf (by simp) (by simp) heq)
  rw [Submodule.span_le, Set.singleton_subset_iff]
  change v ∈ vectorSpan ℝ (Finset.image f {a, b} : Set F)
  apply (Submodule.smul_mem_iff _ hne).mp
  have h := vsub_mem_vectorSpan ℝ
    (show f a ∈ (Finset.image f {a, b} : Set F) by simp)
    (show f b ∈ (Finset.image f {a, b} : Set F) by simp)
  simpa only [vsub_eq_sub, hα, hβ, add_sub_add_left_eq_sub, ← sub_smul] using h

private theorem injOn_of_affine_line_parameter {A : Set E} {γ : ℝ → E} {H : E → F}
    (hγ : IsPLHomeomorphOn γ (Icc 0 1) A) {x v : F} {r : ℝ} (hr : r ≠ 0) (hv : v ≠ 0)
    (hH : ∀ t ∈ Icc 0 1, H (γ t) = x + (r * t - r / 2) • v) : InjOn H A := by
  intro a ha b hb hab
  obtain ⟨u, hu, rfl⟩ := hγ.bijOn.surjOn ha
  obtain ⟨w, hw, rfl⟩ := hγ.bijOn.surjOn hb
  rw [hH u hu, hH w hw] at hab
  have heq : (r * u - r / 2) • v = (r * w - r / 2) • v := add_left_cancel hab
  have hc : r * u - r / 2 = r * w - r / 2 := (smul_left_injective ℝ hv) heq
  have huw : u = w := mul_left_cancel₀ hr (by linarith : r * u = r * w)
  rw [huw]

open Classical in
private theorem exists_pair_of_isPLSphere {S : Set E} (hS : IsPLSphere 1 S) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q := by
  obtain ⟨f, hf⟩ := hS
  have hp : (Pi.single (0 : Fin 3) (1 : ℝ)) ∈ stdSimplexBoundary 2 :=
    ⟨Convexity.StdSimplex.single_mem_coordinateSet ℝ _, 1, by simp⟩
  have hq : (Pi.single (1 : Fin 3) (1 : ℝ)) ∈ stdSimplexBoundary 2 :=
    ⟨Convexity.StdSimplex.single_mem_coordinateSet ℝ _, 0, by simp⟩
  refine ⟨_, hf.bijOn.mapsTo hp, _, hf.bijOn.mapsTo hq, ?_⟩
  intro heq
  have h := congrFun (hf.bijOn.injOn hp hq heq) 0
  norm_num at h

open Classical in
private theorem not_isPreconnected_compl_of_disk [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (D : Geometry.SimplicialComplex ℝ E) [Finite D.faces] (hDball : IsPLBall 2 D.space)
    (L : Geometry.SimplicialComplex ℝ F) [Finite L.faces]
    (hL : IsCombinatorialManifold 2 L) (hdim : Module.finrank ℝ F = 3)
    (hne : L.space.Nonempty) : ¬ IsPreconnected L.spaceᶜ := by
  intro hconn
  obtain ⟨t, ht, x, hx, v, r, htcard, hr, hv, hspan, hline⟩ :=
    hL.exists_transverse_segment L hdim hne
  have hv0 : v ≠ 0 := fun heq => hv (heq ▸ (vectorSpan ℝ (t : Set F)).zero_mem)
  have hDman := hDball.isCombinatorialManifoldWithBoundary
  let S := (boundaryComplex 2 D).space
  have hS : IsPLSphere 1 S := isPLSphere_boundaryComplex_space_of_isPLBall D hDball
  obtain ⟨p, hp, q, hq, hpq⟩ := exists_pair_of_isPLSphere hS
  obtain ⟨A, B, γ, δ, H, hγ, hδ, hunion, _, hH, hHA, hHB, _⟩ :=
    exists_piecewiseAffineOn_circle_single_intersection hS hp hq hpq
      (isPolyhedron_space L).isClosed hconn hr hline
  have hI : IsPLBall 1 (Icc (0 : ℝ) 1) := isPLBall_Icc (by norm_num)
  have hA := (hI.of_isPLHomeomorphOn hγ).isPolyhedron
  have hB := (hI.of_isPLHomeomorphOn hδ).isPolyhedron
  have hAD : A ⊆ D.space := (subset_union_left.trans hunion.subset).trans
    (boundaryComplex_space_subset 2 D)
  obtain ⟨D', hD', hD'fin, hAff⟩ :=
    (hH.mono_of_isPolyhedron (isPolyhedron_space D) (subset_univ
        _)).exists_isSubdivision_affineOn_faces D
  let _ : Finite D'.faces := hD'fin.to_subtype
  obtain ⟨R, hR, hRfin, hcover⟩ := exists_isSubdivision_subcomplexes D'
    (fun _ : Unit => A) (fun _ => hA) (fun _ => hAD.trans hD'.space_eq.symm.subset)
  let _ : Finite R.faces := hRfin.to_subtype
  have hRD := hR.trans hD'
  have hRman := hDman.of_isSubdivision hRD
  have hRS : (boundaryComplex 2 R).space = S := boundaryComplex_space_of_isSubdivision D R hDman hRD
  have hRAff : ∀ s ∈ R.faces, ∃ f : E →ᵃ[ℝ] F,
      EqOn H f (convexHull ℝ (s : Set E)) := by
    intro s hs
    obtain ⟨u, hu, hsu⟩ := hR.exists_face_subset hs
    obtain ⟨f, hf⟩ := hAff u hu
    exact ⟨f, hf.mono hsu⟩
  obtain ⟨a, u, hu, huZ, ha, hBavoid, htrace⟩ :=
    exists_translate_circle_single_intersection_avoiding_finite hγ hB.isCompact hunion
      (continuousOn_univ.mp hH.continuousOn) (isPolyhedron_space L).isClosed hHB hr hHA hline
      (SimplicialComplex.finite_vertices R)
  let φ : E → F := fun z => H z + a • v
  have hφAff : ∀ s ∈ R.faces, ∃ f : E →ᵃ[ℝ] F,
      EqOn φ f (convexHull ℝ (s : Set E)) := by
    intro s hs
    obtain ⟨f, hf⟩ := hRAff s hs
    refine ⟨f + AffineMap.const ℝ _ (a • v), fun z hz => ?_⟩
    change H z + a • v = f z + a • v
    rw [hf hz]
  have hsimp : EqOn (simplicialMap R φ) φ R.space := simplicialMap_eq_of_forall_affineOn R φ hφAff
  have hzA : γ u ∈ A := hγ.bijOn.mapsTo (Ioo_subset_Icc_self hu)
  have hzS : γ u ∈ S := hunion.subset (Or.inl hzA)
  have hzR : γ u ∈ (boundaryComplex 2 R).space := hRS.symm ▸ hzS
  obtain ⟨s, hs, hzs⟩ := exists_face_mem_openSimplex (boundaryComplex 2 R) hzR
  have hsR := boundaryComplex_faces_subset 2 R hs
  have hscard : s.card = 2 := by
    obtain ⟨w, _, hsw, hwcard, _⟩ := hs.2
    have hle := (Finset.card_le_card hsw).trans hwcard
    have hpos := Finset.card_pos.mpr (R.nonempty_of_mem_faces hsR)
    by_contra hnecard
    have hsone : s.card = 1 := by omega
    obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hsone
    have heq : γ u = z := by
      simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using
        openSimplex_subset_convexHull _ hzs
    apply huZ
    change {γ u} ∈ R.faces
    simpa only [heq] using hsR
  have hsA : convexHull ℝ (s : Set E) ⊆ A := by
    have hzA' := hzA
    rw [hcover ()] at hzA'
    obtain ⟨w, ⟨hw, hwA⟩, hzw⟩ := mem_iUnion₂.mp hzA'
    exact (convexHull_mono (Finset.coe_subset.mpr
      (face_subset_of_mem_openSimplex_of_mem_convexHull R hsR hw hzs hzw))).trans hwA
  have hHin : InjOn H A := injOn_of_affine_line_parameter hγ hr.ne' hv0 hHA
  have hφin : InjOn φ (s : Set E) := by
    intro z hz w hw heq
    exact hHin (hsA (subset_convexHull ℝ _ hz)) (hsA (subset_convexHull ℝ _ hw))
      (add_right_cancel heq)
  have hind := affineIndependent_of_card_eq_two_of_injOn hscard hφin
  have hvspan : Submodule.span ℝ {v} ≤ vectorSpan ℝ (s.image φ : Set F) := by
    apply span_singleton_le_vectorSpan_image_of_affine_line (x := x) hscard hφin
    intro z hz
    obtain ⟨b, hb, rfl⟩ := hγ.bijOn.surjOn (hsA (subset_convexHull ℝ _ hz))
    refine ⟨r * b - r / 2 + a, ?_⟩
    change H (γ b) + a • v = _
    rw [hHA b hb, add_assoc, ← add_smul]
  have htrans : vectorSpan ℝ (s.image φ : Set F) ⊔ vectorSpan ℝ (t : Set F) = ⊤ := by
    apply top_unique
    rw [← hspan]
    exact sup_le_sup hvspan le_rfl
  have hφz : simplicialMap R φ (γ u) = x := by
    rw [hsimp (boundaryComplex_space_subset 2 R hzR)]
    change H (γ u) + a • v = x
    rw [hHA u (Ioo_subset_Icc_self hu), add_assoc, ← add_smul, ha]
    have heq : r * u - r / 2 + (r / 2 - r * u) = 0 := by ring
    rw [heq, zero_smul, add_zero]
  have htrace' : (boundaryComplex 2 R).space ∩ simplicialMap R φ ⁻¹' L.space = {γ u} := by
    rw [← htrace]
    ext z
    constructor
    · rintro ⟨hz, hzL⟩
      refine ⟨hRS ▸ hz, ?_⟩
      change φ z ∈ L.space
      rwa [mem_preimage, hsimp (boundaryComplex_space_subset 2 R hz)] at hzL
    · rintro ⟨hz, hzL⟩
      have hz' : z ∈ (boundaryComplex 2 R).space := hRS.symm ▸ hz
      refine ⟨hz', ?_⟩
      change simplicialMap R φ z ∈ L.space
      rw [hsimp (boundaryComplex_space_subset 2 R hz')]
      exact hzL
  exact boundary_preimage_ne_singleton_of_transverse_openSimplex R L φ hRman hL hdim
    hs hscard ht htcard hzs (hφz.symm ▸ hx) hind htrans htrace'

open Classical in
theorem IsCombinatorialManifold.not_isPreconnected_compl [FiniteDimensional ℝ F]
    (L : Geometry.SimplicialComplex ℝ F) [Finite L.faces]
    (hL : IsCombinatorialManifold 2 L) (hdim : Module.finrank ℝ F = 3)
    (hne : L.space.Nonempty) : ¬ IsPreconnected L.spaceᶜ := by
  let D := simplexComplex (stdVertices 1) (stdVertices_affineIndependent 1)
  let _ : Finite D.faces := (simplexComplex_faces_finite _ _).to_subtype
  have hDspace : D.space = Convexity.StdSimplex.coordinateSet ℝ (Fin 3) := by
    rw [simplexComplex_space _ _ (Finset.card_pos.mp (by rw [card_stdVertices]; norm_num)),
      convexHull_stdVertices]
  have hDball : IsPLBall 2 D.space := hDspace.symm ▸ isPLBall_stdSimplex 2
  exact not_isPreconnected_compl_of_disk D hDball L hL hdim hne

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SurfaceSeparation.lean ======
