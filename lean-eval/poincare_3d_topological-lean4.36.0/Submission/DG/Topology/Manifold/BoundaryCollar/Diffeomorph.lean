-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Compactness/Strip.lean, DifferentialGeometry/Topology/Manifold/Diffeomorph/Restriction.lean, DifferentialGeometry/Topology/Manifold/BoundaryCollar/LocalFlow.lean, DifferentialGeometry/Topology/Manifold/BoundaryCollar/ManifoldLocalFlow.lean, DifferentialGeometry/Topology/Manifold/BoundaryCollar/UniformInwardFlow.lean, DifferentialGeometry/Topology/Manifold/Boundary/SmoothMap.lean, DifferentialGeometry/Topology/Manifold/BoundaryCollar/ProductLift.lean, DifferentialGeometry/Topology/Manifold/BoundaryCollar/FlowEmbedding.lean, DifferentialGeometry/Topology/Manifold/BoundaryCollar/FlowDiffeomorph.lean, DifferentialGeometry/Topology/Manifold/BoundaryCollar/Diffeomorph.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Geometry.Manifold.Diffeomorph
import Submission.DG.Topology.Manifold.BoundaryCollar.FlowInverse
import Submission.DG.Topology.Manifold.BoundaryCollar.InwardField
import Submission.DG.Geometry.Boundary.Metric.Induced
import Mathlib.Geometry.Manifold.Instances.Icc
import Submission.DG.Geometry.Boundary.Model.EuclideanHalfSpace

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Compactness/Strip.lean ======
section


open Set Function Topology Filter
set_option autoImplicit false
namespace DifferentialGeometry.Topology

theorem exists_shorter_strip_image_subset
    {B M : Type*} [TopologicalSpace B] [CompactSpace B] [TopologicalSpace M]
    {ε : ℝ} (hε : 0 < ε) {c : B × Icc (0 : ℝ) ε → M} (hc : Continuous c)
    {W : Set M} (hW : IsOpen W)
    (hzero : ∀ b, c (b, ⟨0, ⟨le_rfl, hε.le⟩⟩) ∈ W) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ c '' {q | (q.2 : ℝ) < δ} ⊆ W := by
  let zero : Icc (0 : ℝ) ε := ⟨0, ⟨le_rfl, hε.le⟩⟩
  obtain ⟨U, V, _, hV, hBU, h0V, hUV⟩ := generalized_tube_lemma
    (isCompact_univ : IsCompact (univ : Set B)) (isCompact_singleton : IsCompact {zero})
    (hW.preimage hc) (by
      rintro ⟨b, t⟩ ⟨_, ht⟩
      rw [mem_singleton_iff] at ht
      change t = zero at ht
      subst t
      exact hzero b)
  obtain ⟨R, hR, hRV⟩ := IsInducing.subtypeVal.isOpen_iff.mp hV
  have h0R : (0 : ℝ) ∈ R := by
    have hh : zero ∈ V := h0V (mem_singleton _)
    rw [← hRV] at hh
    exact hh
  obtain ⟨r, hr, hrR⟩ := Metric.mem_nhds_iff.mp (hR.mem_nhds h0R)
  let δ := min (ε / 2) (r / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨δ, hδ, hδε, ?_⟩
  rintro y ⟨⟨b, t⟩, ht, rfl⟩
  apply hUV ⟨hBU (mem_univ b), ?_⟩
  rw [← hRV]
  apply hrR
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg t.2.1]
  exact lt_of_lt_of_le (show (t : ℝ) < δ from ht) (le_trans (min_le_right _ _) (by linarith))

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Compactness/Strip.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/Diffeomorph/Restriction.lean ======
section


open Set Function Manifold Topology TopologicalSpace
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.Manifold.Diffeomorph

theorem exists_restrict_opens
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {F G N : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [TopologicalSpace G] [TopologicalSpace N] [ChartedSpace G N]
    {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
    {Ω : Opens M} {W : Opens N} (e : Diffeomorph I J Ω W ∞)
    (S : Opens M) (hSΩ : S ≤ Ω) :
    ∃ (Y : Opens N) (hYW : Y ≤ W),
      (Y : Set N) = Subtype.val '' (e '' (Subtype.val ⁻¹' (S : Set M))) ∧
      ∃ d : Diffeomorph I J S Y ∞,
        (∀ q : S, (d q : N) = (e ⟨q.val, hSΩ q.property⟩ : N)) ∧
        ∀ y : Y, (d.symm y : M) = (e.symm ⟨y.val, hYW y.property⟩ : M) := by
  let f : S → N := fun q => (e ⟨q.val, hSΩ q.property⟩ : N)
  have hfopen : IsOpenEmbedding f := W.isOpenEmbedding'.comp
    (e.toHomeomorph.isOpenEmbedding.comp (Opens.isOpenEmbedding_of_le hSΩ))
  let Y : Opens N := ⟨range f, hfopen.isOpen_range⟩
  have hYW : Y ≤ W := by
    rintro y ⟨q, rfl⟩
    exact (e ⟨q.val, hSΩ q.property⟩).property
  let d : S ≃ₜ Y := hfopen.isEmbedding.toHomeomorph
  have hd (q : S) : (d q : N) = f q := rfl
  let g : Y → Ω := fun y => e.symm ⟨y.val, hYW y.property⟩
  have hg : ContMDiff J I ∞ g := by
    apply e.symm.contMDiff.comp
    apply (ContMDiff.subtypeVal_comp_iff W _).mp
    exact contMDiff_subtype_val
  have hdinv (y : Y) : (d.symm y : M) = (g y : M) := by
    have heq : e ⟨(d.symm y).val, hSΩ (d.symm y).property⟩ = ⟨y.val, hYW y.property⟩ := by
      apply Subtype.ext
      change f (d.symm y) = y.val
      rw [← hd, d.apply_symm_apply]
    exact (congrArg Subtype.val (e.symm_apply_eq.mpr heq.symm)).symm
  have hdf : ContMDiff I J ∞ d := by
    apply (ContMDiff.subtypeVal_comp_iff Y d).mp
    change ContMDiff I J ∞ f
    have hj : ContMDiff I I ∞ (fun q : S => (⟨q.val, hSΩ q.property⟩ : Ω)) := by
      apply (ContMDiff.subtypeVal_comp_iff Ω _).mp
      exact contMDiff_subtype_val
    exact (contMDiff_subtype_val (U := W)).comp (e.contMDiff.comp hj)
  have hdi : ContMDiff J I ∞ d.symm := by
    apply (ContMDiff.subtypeVal_comp_iff S d.symm).mp
    have hh := (contMDiff_subtype_val (U := Ω)).comp hg
    exact hh.congr hdinv
  refine ⟨Y, hYW, ?_, ⟨d.toEquiv, hdf, hdi⟩, hd, hdinv⟩
  ext y
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨e ⟨q.val, hSΩ q.property⟩, ⟨⟨q.val, hSΩ q.property⟩, q.property, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨⟨q.val, hq⟩, rfl⟩

end DifferentialGeometry.Manifold.Diffeomorph
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/Diffeomorph/Restriction.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/BoundaryCollar/LocalFlow.lean ======
section


open Set Function Manifold Filter
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Manifold.BoundaryCollar

theorem exists_inward_halfSpace_localFlow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} (hU : IsOpen U) {z : E} (hz : (0, z) ∈ U)
    {f : ℝ × E → ℝ × E}
    (hf : ContDiffOn ℝ ∞ f ((Ici (0 : ℝ) ×ˢ (univ : Set E)) ∩ U))
    (hpos : 0 < (f (0, z)).1) :
    ∃ Φ : (ℝ × E) × ℝ → ℝ × E, ContDiff ℝ ∞ Φ ∧
      (∀ x, Φ (x, 0) = x) ∧
      (∀ x s t, Φ (Φ (x, s), t) = Φ (x, s + t)) ∧
      (∀ t, Injective (fun x => Φ (x, t))) ∧
      ∃ W : Set (ℝ × E), IsOpen W ∧ (0, z) ∈ W ∧ W ⊆ U ∧
        ∃ ε : ℝ, 0 < ε ∧
          ∀ x ∈ W, 0 ≤ x.1 → ∀ t ∈ Icc (0 : ℝ) ε,
            Φ (x, t) ∈ U ∧ 0 ≤ (Φ (x, t)).1 ∧
            HasDerivAt (fun s => Φ (x, s)) (f (Φ (x, t))) t ∧
            (0 < t → 0 < (Φ (x, t)).1) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨g, hg, hgK, hgf⟩ := exists_contDiff_halfSpace_extension hU hz hf
  obtain ⟨Φ, hΦ, hzero, hadd, hinj, hder⟩ := exists_complete_smooth_flow g hg hgK
  have hgpos : 0 < (g (0, z)).1 := by
    rw [hgf.eq_of_nhdsWithin (by simp)]
    exact hpos
  obtain ⟨A, hA, hAgf⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hgf
  have hspeed : {x | 0 < (g x).1} ∈ 𝓝 ((0 : ℝ), z) :=
    (isOpen_lt continuous_const (hg.continuous.fst)).mem_nhds hgpos
  have hstay : {p | Φ p ∈ U ∩ A ∩ {x | 0 < (g x).1}} ∈ 𝓝 (((0 : ℝ), z), (0 : ℝ)) := by
    apply hΦ.continuous.continuousAt.preimage_mem_nhds
    rw [hzero]
    exact inter_mem (inter_mem (hU.mem_nhds hz) hA) hspeed
  obtain ⟨B, hB, T, hT, hBT⟩ := mem_nhds_prod_iff.mp hstay
  obtain ⟨W, hWB, hW, hzW⟩ := mem_nhds_iff.mp (inter_mem hB (hU.mem_nhds hz))
  obtain ⟨r, hr, hrT⟩ := Metric.mem_nhds_iff.mp hT
  let ε := r / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall : ∀ x ∈ W, ∀ t ∈ Icc (0 : ℝ) ε,
      Φ (x, t) ∈ U ∩ A ∩ {y | 0 < (g y).1} := by
    intro x hx t ht
    apply hBT ⟨(hWB hx).1, hrT ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    dsimp [ε] at ht
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨Φ, hΦ, hzero, hadd, hinj, W, hW, hzW, fun x hx => (hWB hx).2, ε, hε, ?_⟩
  intro x hx hxpos t ht
  have hmono : StrictMonoOn (fun s => (Φ (x, s)).1) (Icc (0 : ℝ) ε) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((hΦ.continuous.comp (continuous_const.prodMk continuous_id)).fst.continuousOn)
    intro s hs
    have hds := (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt s (hder x s)
    change HasDerivAt (fun s => (Φ (x, s)).1) (g (Φ (x, s))).1 s at hds
    change 0 < deriv (fun s => (Φ (x, s)).1) s
    rw [hds.deriv]
    exact (hsmall x hx s (interior_subset hs)).2
  have hn : 0 ≤ (Φ (x, t)).1 := by
    have hh := hmono.monotoneOn (show (0 : ℝ) ∈ Icc (0 : ℝ) ε from ⟨le_rfl, hε.le⟩) ht ht.1
    rw [hzero] at hh
    exact hxpos.trans hh
  refine ⟨(hsmall x hx t ht).1.1, hn, ?_, ?_⟩
  · rw [← hAgf ⟨(hsmall x hx t ht).1.2, hn, mem_univ _⟩]
    exact hder x t
  · intro htpos
    have hh := hmono (show (0 : ℝ) ∈ Icc (0 : ℝ) ε from ⟨le_rfl, hε.le⟩) ht htpos
    change (Φ (x, 0)).1 < (Φ (x, t)).1 at hh
    rw [hzero] at hh
    exact hxpos.trans_lt hh

end DifferentialGeometry.Manifold.BoundaryCollar
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/BoundaryCollar/LocalFlow.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/BoundaryCollar/ManifoldLocalFlow.lean ======
section


open Set Function Topology Filter Manifold
open scoped ContDiff
set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Manifold.BoundaryCollar

theorem exists_inward_manifold_localFlow
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    {p : M} (hp : (𝓡∂ (n + 1)).IsBoundaryPoint p)
    {V : (y : M) → TangentSpace (𝓡∂ (n + 1)) y}
    (hV : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
      (fun y => (⟨y, V y⟩ : TangentBundle (𝓡∂ (n + 1)) M)))
    (hpos : 0 < (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))) (V p)) :
    ∃ O : TopologicalSpace.Opens M, p ∈ O ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ Φ : M × ℝ → M,
      ContMDiffOn ((𝓡∂ (n + 1)).prod 𝓘(ℝ, ℝ)) (𝓡∂ (n + 1)) ∞ Φ
        ((O : Set M) ×ˢ Icc (0 : ℝ) ε) ∧
      (∀ y ∈ O, Φ (y, 0) = y) ∧
      (∀ y ∈ O, IsMIntegralCurveOn (fun t => Φ (y, t)) V (Icc (0 : ℝ) ε)) ∧
      (∀ y ∈ O, ∀ t ∈ Ioc (0 : ℝ) ε, (𝓡∂ (n + 1)).IsInteriorPoint (Φ (y, t))) ∧
      (∀ t ∈ Icc (0 : ℝ) ε, InjOn (fun y => Φ (y, t)) O) ∧
      ∀ y ∈ O, ∀ s ∈ Icc (0 : ℝ) ε, ∀ t : ℝ,
        Φ (Φ (y, s), t) = Φ (y, s + t) := by
  let I := 𝓡∂ (n + 1)
  let e := extChartAt I p
  let A := normalSplit n
  let C : M → ℝ × EuclideanSpace ℝ (Fin n) := fun y => A (e y)
  obtain ⟨U, hU, h0U, hf, htarget, hnormal⟩ := exists_normalChartField_neighborhood hp hV hpos
  obtain ⟨F, hF, hFzero, hFadd, hFinj, W, hW, h0W, _, ε, hε, hflow⟩ :=
    exists_inward_halfSpace_localFlow hU h0U hf hnormal
  have hC : ContMDiffOn I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ∞ C e.source :=
    A.contDiff.contMDiff.comp_contMDiffOn (by
      simpa only [e, extChartAt_source] using (contMDiffOn_extChartAt (I := I) (x := p) (n := ∞)))
  let O : TopologicalSpace.Opens M :=
    ⟨e.source ∩ C ⁻¹' W, hC.continuousOn.isOpen_inter_preimage
      (by simpa only [e, extChartAt_source] using
        (chartAt (EuclideanHalfSpace (n + 1)) p).open_source) hW⟩
  have hpO : p ∈ O := by
    refine ⟨mem_extChartAt_source p, ?_⟩
    change A (e p) ∈ W
    rw [normalSplit_extChartAt_boundary hp]
    exact h0W
  have hCpos (y : M) : 0 ≤ (C y).1 := chartHeight_nonneg (n := n + 1) p y
  let G : M × ℝ → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun q => A.symm (F (C q.1, q.2))
  let Φ : M × ℝ → M := fun q => e.symm (G q)
  have hGtarget : ∀ y ∈ O, ∀ t ∈ Icc (0 : ℝ) ε, G (y, t) ∈ e.target := by
    intro y hy t ht
    obtain ⟨hu, hn, _, _⟩ := hflow (C y) hy.2 (hCpos y) t ht
    exact htarget _ ⟨⟨hn, mem_univ _⟩, hu⟩
  have hΦsource : ∀ y ∈ O, ∀ t ∈ Icc (0 : ℝ) ε, Φ (y, t) ∈ e.source := by
    intro y hy t ht
    exact e.map_target (hGtarget y hy t ht)
  have hΦcoord : ∀ y ∈ O, ∀ t ∈ Icc (0 : ℝ) ε, e (Φ (y, t)) = G (y, t) := by
    intro y hy t ht
    exact e.right_inv (hGtarget y hy t ht)
  have hG : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ G
      ((O : Set M) ×ˢ Icc (0 : ℝ) ε) := by
    have hpair := (hC.mono (show (O : Set M) ⊆ e.source from inter_subset_left)).prodMap
      ((contMDiff_id (I := 𝓘(ℝ, ℝ))).contMDiffOn (s := Icc (0 : ℝ) ε))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hpair
    exact A.symm.contDiff.contMDiff.comp_contMDiffOn
      (hF.contMDiff.comp_contMDiffOn hpair)
  have hΦ : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ Φ
      ((O : Set M) ×ˢ Icc (0 : ℝ) ε) :=
    (contMDiffOn_extChartAt_symm p).comp hG (fun q hq => hGtarget q.1 hq.1 q.2 hq.2)
  refine ⟨O, hpO, ε, hε, Φ, hΦ, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    change e.symm (A.symm (F (C y, 0))) = y
    rw [hFzero, A.symm_apply_apply]
    exact e.left_inv hy.1
  · intro y hy
    apply isMIntegralCurveOn_of_chartField I p V (γ := fun t => G (y, t))
      (fun t ht => hGtarget y hy t ht)
    intro t ht
    have hd := (hflow (C y) hy.2 (hCpos y) t ht).2.2.1
    have hh := A.symm.hasFDerivAt.comp_hasDerivAt t hd
    have he : A.symm (normalChartField p V (F (C y, t))) =
        chartField I p V (G (y, t)) := A.symm_apply_apply _
    change HasDerivAt (fun s => G (y, s)) (A.symm (normalChartField p V (F (C y, t)))) t at hh
    rw [he] at hh
    exact hh.hasDerivWithinAt
  · intro y hy t ht
    have hn := (hflow (C y) hy.2 (hCpos y) t ⟨ht.1.le, ht.2⟩).2.2.2 ht.1
    have hc : 0 < chartHeight (n := n + 1) p (Φ (y, t)) := by
      change 0 < (e (Φ (y, t))) 0
      rw [hΦcoord y hy t ⟨ht.1.le, ht.2⟩]
      exact hn
    by_contra hi
    have hb := (I.isBoundaryPoint_iff_not_isInteriorPoint (Φ (y, t))).mpr hi
    have hz := (chartHeight_eq_zero_iff p (by
      simpa only [e, extChartAt_source] using hΦsource y hy t ⟨ht.1.le, ht.2⟩)).mpr hb
    exact hc.ne' hz
  · intro t ht y hy z hz he
    apply e.injOn hy.1 hz.1
    apply A.injective
    apply hFinj t
    have hh := congrArg (fun q => A (e q)) he
    rw [hΦcoord y hy t ht, hΦcoord z hz t ht] at hh
    simpa only [G, A.apply_symm_apply] using hh
  · intro y hy s hs t
    have hc : C (Φ (y, s)) = F (C y, s) := by
      change A (e (Φ (y, s))) = F (C y, s)
      rw [hΦcoord y hy s hs]
      exact A.apply_symm_apply _
    change e.symm (A.symm (F (C (Φ (y, s)), t))) = e.symm (A.symm (F (C y, s + t)))
    rw [hc, hFadd]

end DifferentialGeometry.Manifold.BoundaryCollar
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/BoundaryCollar/ManifoldLocalFlow.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/BoundaryCollar/UniformInwardFlow.lean ======
section


open Set Function Filter Manifold
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Manifold.BoundaryCollar

private theorem finite_positive_time {α : Type*} (a : Finset α) (f : α → ℝ)
    (hf : ∀ x, 0 < f x) : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ a, ε ≤ f x := by
  classical
  induction a using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert x a _ ih =>
    obtain ⟨ε, hε, ha⟩ := ih
    refine ⟨min (f x) ε, lt_min (hf x) hε, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ha y hy)

private theorem integralCurveOn_congr_eqOn
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) {V : (y : M) → TangentSpace I y}
    {γ η : ℝ → M} {s : Set ℝ} (hγ : IsMIntegralCurveOn γ V s)
    (he : EqOn η γ s) : IsMIntegralCurveOn η V s := by
  intro t ht
  have hd := (hγ t ht).congr_mono he (he ht) subset_rfl
  apply hd.congr_mfderiv
  exact congrArg (fun v : E => (1 : ℝ →L[ℝ] ℝ).smulRight v)
    (congrArg (show M → E from V) (he ht).symm)

theorem exists_uniform_boundary_flow_of_inward
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    [T2Space M]
    {V : (y : M) → TangentSpace (𝓡∂ (n + 1)) y}
    (hV : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
      (fun y => (⟨y, V y⟩ : TangentBundle (𝓡∂ (n + 1)) M)))
    (hpos : ∀ p : BoundaryManifold (𝓡∂ (n + 1)) M,
      0 < (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))) (V p))
    (hK : IsCompact ((𝓡∂ (n + 1)).boundary M)) :
    ∃ U : TopologicalSpace.Opens M, (𝓡∂ (n + 1)).boundary M ⊆ U ∧
      ∃ ε : ℝ, 0 < ε ∧ ∃ F : M × ℝ → M,
        ContMDiffOn ((𝓡∂ (n + 1)).prod 𝓘(ℝ, ℝ)) (𝓡∂ (n + 1)) ∞ F
          ((U : Set M) ×ˢ Icc (0 : ℝ) ε) ∧
        (∀ y ∈ U, F (y, 0) = y) ∧
        (∀ y ∈ U, IsMIntegralCurveOn (fun t => F (y, t)) V (Icc (0 : ℝ) ε)) ∧
        (∀ y ∈ U, ∀ t ∈ Ioc (0 : ℝ) ε, (𝓡∂ (n + 1)).IsInteriorPoint (F (y, t))) ∧
        ∀ t ∈ Icc (0 : ℝ) ε, InjOn (fun y => F (y, t)) U := by
  classical
  let I := 𝓡∂ (n + 1)
  have hlocal := fun p : BoundaryManifold (𝓡∂ (n + 1)) M =>
    exists_inward_manifold_localFlow p.2 hV (hpos p)
  choose O hO τ hτ Φ hΦ hzero hcurve hi _ _ using hlocal
  obtain ⟨a, ha⟩ := hK.elim_finite_subcover (fun p => (O p : Set M))
    (fun p => (O p).isOpen) (by
      intro y hy
      exact mem_iUnion.mpr ⟨⟨y, hy⟩, hO ⟨y, hy⟩⟩)
  obtain ⟨ε, hε, hετ⟩ := finite_positive_time a τ hτ
  let U : TopologicalSpace.Opens M :=
    ⟨⋃ p ∈ a, (O p : Set M), isOpen_iUnion fun p => isOpen_iUnion fun _ => (O p).isOpen⟩
  have hindex : ∀ y ∈ U, ∃ p, p ∈ a ∧ y ∈ O p := by
    intro y hy
    change y ∈ ⋃ p ∈ a, (O p : Set M) at hy
    obtain ⟨p, hyp⟩ := mem_iUnion.mp hy
    obtain ⟨hp, hyp⟩ := mem_iUnion.mp hyp
    exact ⟨p, hp, hyp⟩
  let F : M × ℝ → M := fun q => if hy : q.1 ∈ U then
    Φ (hindex q.1 hy).choose q else q.1
  have hsub (p) (hp : p ∈ a) : Icc (0 : ℝ) ε ⊆ Icc (0 : ℝ) (τ p) :=
    Icc_subset_Icc le_rfl (hετ p hp)
  have hagree (p) (hp : p ∈ a) (y : M) (hy : y ∈ O p) :
      EqOn (fun t => F (y, t)) (fun t => Φ p (y, t)) (Icc (0 : ℝ) ε) := by
    have hyU : y ∈ U := mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨hp, hy⟩⟩
    let q := (hindex y hyU).choose
    have hq : q ∈ a ∧ y ∈ O q := (hindex y hyU).choose_spec
    have heq := isMIntegralCurveOn_Icc_unique_of_interior hV hε
      ((hcurve q y hq.2).mono (hsub q hq.1)) ((hcurve p y hy).mono (hsub p hp))
      (fun t ht => hi q y hq.2 t ⟨ht.1, ht.2.le.trans (hετ q hq.1)⟩)
      ((hzero q y hq.2).trans (hzero p y hy).symm)
    intro t ht
    change (if h : y ∈ U then Φ (hindex y h).choose (y, t) else y) = Φ p (y, t)
    rw [dite_eq_left hyU]
    exact heq ht
  have hF : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ F
      ((U : Set M) ×ˢ Icc (0 : ℝ) ε) := by
    intro q hq
    obtain ⟨p, hp, hqp⟩ := hindex q.1 hq.1
    have hOevent : ∀ᶠ r : M × ℝ in 𝓝 q, r.1 ∈ O p :=
      ((O p).isOpen.preimage continuous_fst).mem_nhds hqp
    have hmem : (O p : Set M) ×ˢ Icc (0 : ℝ) (τ p) ∈
        𝓝[(U : Set M) ×ˢ Icc (0 : ℝ) ε] q := by
      filter_upwards [hOevent.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hr hrU
      exact ⟨hr, hsub p hp hrU.2⟩
    have hbase := ((hΦ p) q ⟨hqp, hsub p hp hq.2⟩).mono_of_mem_nhdsWithin hmem
    apply hbase.congr_of_eventuallyEq_of_mem _ hq
    filter_upwards [hOevent.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hr hrU
    exact hagree p hp r.1 hr hrU.2
  have hFzero : ∀ y ∈ U, F (y, 0) = y := by
    intro y hy
    obtain ⟨p, hp, hyp⟩ := hindex y hy
    exact (hagree p hp y hyp ⟨le_rfl, hε.le⟩).trans (hzero p y hyp)
  have hFcurve : ∀ y ∈ U, IsMIntegralCurveOn (fun t => F (y, t)) V (Icc (0 : ℝ) ε) := by
    intro y hy
    obtain ⟨p, hp, hyp⟩ := hindex y hy
    exact integralCurveOn_congr_eqOn I ((hcurve p y hyp).mono (hsub p hp)) (hagree p hp y hyp)
  have hFint : ∀ y ∈ U, ∀ t ∈ Ioc (0 : ℝ) ε, I.IsInteriorPoint (F (y, t)) := by
    intro y hy t ht
    obtain ⟨p, hp, hyp⟩ := hindex y hy
    have he : F (y, t) = Φ p (y, t) := hagree p hp y hyp ⟨ht.1.le, ht.2⟩
    rw [he]
    exact hi p y hyp t ⟨ht.1, ht.2.trans (hετ p hp)⟩
  refine ⟨U, ha, ε, hε, F, hF, hFzero, hFcurve, hFint, ?_⟩
  intro t ht y hy z hz he
  by_cases ht0 : t = 0
  · simpa only [ht0, hFzero y hy, hFzero z hz] using he
  · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have hts : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) ε := Icc_subset_Icc le_rfl ht.2
    have heq := isMIntegralCurveOn_Icc_unique_of_interior_of_eq_right hV htp
      ((hFcurve y hy).mono hts) ((hFcurve z hz).mono hts)
      (fun s hs => hFint y hy s ⟨hs.1, hs.2.le.trans ht.2⟩) he
    simpa only [hFzero y hy, hFzero z hz] using heq ⟨le_rfl, htp.le⟩

theorem exists_uniform_positive_boundary_flow
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (hK : IsCompact ((𝓡∂ (n + 1)).boundary M)) :
    ∃ V : (y : M) → TangentSpace (𝓡∂ (n + 1)) y,
      ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
        (fun y => (⟨y, V y⟩ : TangentBundle (𝓡∂ (n + 1)) M)) ∧
      IsCompact (tsupport V) ∧
      (∀ p : BoundaryManifold (𝓡∂ (n + 1)) M,
        0 < (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))) (V p)) ∧
      ∃ U : TopologicalSpace.Opens M, (𝓡∂ (n + 1)).boundary M ⊆ U ∧
        ∃ ε : ℝ, 0 < ε ∧ ∃ F : M × ℝ → M,
          ContMDiffOn ((𝓡∂ (n + 1)).prod 𝓘(ℝ, ℝ)) (𝓡∂ (n + 1)) ∞ F
            ((U : Set M) ×ˢ Icc (0 : ℝ) ε) ∧
          (∀ y ∈ U, F (y, 0) = y) ∧
          (∀ y ∈ U, IsMIntegralCurveOn (fun t => F (y, t)) V (Icc (0 : ℝ) ε)) ∧
          (∀ y ∈ U, ∀ t ∈ Ioc (0 : ℝ) ε, (𝓡∂ (n + 1)).IsInteriorPoint (F (y, t))) ∧
          ∀ t ∈ Icc (0 : ℝ) ε, InjOn (fun y => F (y, t)) U := by
  obtain ⟨V, hV, hVK, hnormal⟩ := exists_smooth_inwardField hK
  have hpos := fun p => (hnormal p).1
  exact ⟨V, hV, hVK, hpos, exists_uniform_boundary_flow_of_inward hV hpos hK⟩

end DifferentialGeometry.Manifold.BoundaryCollar
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/BoundaryCollar/UniformInwardFlow.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/Boundary/SmoothMap.lean ======
section


open Set Function Filter Manifold Topology
open scoped ContDiff
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.Manifold.Boundary

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [hI : HasSmoothBoundary E H I] [IsManifold I ∞ M]

theorem extChartAt_boundary_eq_proj (p q : BoundaryManifold I M)
    (hq : (q : M) ∈ (chartAt H (p : M)).source) :
    extChartAt hI.boundaryI p q = hI.projE (extChartAt I (p : M) (q : M)) := by
  let : Nonempty hI.boundaryH := ⟨chartAt hI.boundaryH p p⟩
  have hc : chartAt hI.boundaryH p = BoundaryManifold.boundaryChart (I := I) p :=
    BoundaryManifold.defaultBoundaryChart_eq_boundaryChart p
  change hI.boundaryI (chartAt hI.boundaryH p q) = hI.projE (I (chartAt H (p : M) (q : M)))
  rw [hc, ← BoundaryManifold.inclH_boundaryChart_apply p q hq]
  exact (hI.proj_inclH_compat _).symm

variable {F G X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] [TopologicalSpace X] [ChartedSpace G X]
  {J : ModelWithCorners ℝ F G}

theorem contMDiffWithinAt_boundary_iff {k : ℕ∞ω} (hk : k ≤ ∞)
    {f : X → BoundaryManifold I M} {s : Set X} {x : X} :
    ContMDiffWithinAt J hI.boundaryI k f s x ↔
      ContMDiffWithinAt J I k (fun y => (f y : M)) s x := by
  constructor
  · intro h
    exact ((boundaryInclusion_contMDiff (I := I) (M := M)).of_le hk).contMDiffAt.comp_contMDiffWithinAt x h
  · intro h
    apply contMDiffWithinAt_iff_target.mpr
    refine ⟨IsInducing.subtypeVal.continuousWithinAt_iff.mpr h.continuousWithinAt, ?_⟩
    have hcoord := (contMDiffWithinAt_iff_target.mp h).2
    have hproj := (hI.projE_contDiff.contMDiff.of_le hk).contMDiffAt.comp_contMDiffWithinAt x hcoord
    apply hproj.congr_of_eventuallyEq
    · have hevent : ∀ᶠ y in 𝓝[s] x, (f y : M) ∈ (chartAt H (f x : M)).source :=
        h.continuousWithinAt ((chartAt H (f x : M)).open_source.mem_nhds (mem_chart_source _ _))
      filter_upwards [hevent] with y hy
      exact extChartAt_boundary_eq_proj (f x) (f y) hy
    · exact extChartAt_boundary_eq_proj (f x) (f x) (mem_chart_source _ _)


theorem contMDiffAt_boundary_iff {k : ℕ∞ω} (hk : k ≤ ∞)
    {f : X → BoundaryManifold I M} {x : X} :
    ContMDiffAt J hI.boundaryI k f x ↔ ContMDiffAt J I k (fun y => (f y : M)) x :=
  contMDiffWithinAt_boundary_iff hk


theorem contMDiffOn_boundary_iff {k : ℕ∞ω} (hk : k ≤ ∞)
    {f : X → BoundaryManifold I M} {s : Set X} :
    ContMDiffOn J hI.boundaryI k f s ↔ ContMDiffOn J I k (fun y => (f y : M)) s := by
  exact forall₂_congr fun _ _ => contMDiffWithinAt_boundary_iff hk


theorem contMDiff_boundary_iff {k : ℕ∞ω} (hk : k ≤ ∞)
    {f : X → BoundaryManifold I M} :
    ContMDiff J hI.boundaryI k f ↔ ContMDiff J I k (fun y => (f y : M)) := by
  exact forall_congr' fun _ => contMDiffAt_boundary_iff hk

end DifferentialGeometry.Manifold.Boundary
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/Boundary/SmoothMap.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/BoundaryCollar/ProductLift.lean ======
section


open Set Function Manifold Topology
open scoped ContDiff
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.Manifold.BoundaryCollar

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [hI : HasSmoothBoundary E H I] [IsManifold I ∞ M]
  {F G X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] [TopologicalSpace X] [ChartedSpace G X]
  {J : ModelWithCorners ℝ F G} {ε : ℝ} [Fact ((0 : ℝ) < ε)]

theorem contMDiffAt_boundary_product_iff {k : ℕ∞ω} (hk : k ≤ ∞)
    {f : X → BoundaryManifold I M × Icc (0 : ℝ) ε} {x : X} :
    ContMDiffAt J (hI.boundaryI.prod (𝓡∂ 1)) k f x ↔
      ContMDiffAt J (I.prod 𝓘(ℝ, ℝ)) k
        (fun y => ((f y).1.val, (f y).2.val)) x := by
  constructor
  · intro h
    have hf := (DifferentialGeometry.Manifold.Boundary.contMDiffAt_boundary_iff hk).mp h.fst
    have ht := (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := ε) (n := k)).contMDiffAt.comp x h.snd
    exact hf.prodMk ht
  · intro h
    have hf := (DifferentialGeometry.Manifold.Boundary.contMDiffAt_boundary_iff hk).mpr h.fst
    have ht : ContMDiffAt J (𝓡∂ 1) k (fun y => (f y).2) x := by
      apply (ContMDiffAt.iff_comp_isImmersionAtOfComplement (f := fun y : X => (f y).2)
        (isImmersionOfComplement_subtypeVal_Icc (x := (0 : ℝ)) (y := ε) (n := k) (f x).2)).mpr
      exact ⟨IsInducing.subtypeVal.continuousAt_iff.mpr h.snd.continuousAt, h.snd⟩
    exact hf.prodMk ht


theorem contMDiff_boundary_product_iff {k : ℕ∞ω} (hk : k ≤ ∞)
    {f : X → BoundaryManifold I M × Icc (0 : ℝ) ε} :
    ContMDiff J (hI.boundaryI.prod (𝓡∂ 1)) k f ↔
      ContMDiff J (I.prod 𝓘(ℝ, ℝ)) k (fun y => ((f y).1.val, (f y).2.val)) := by
  exact forall_congr' fun _ => contMDiffAt_boundary_product_iff hk

end DifferentialGeometry.Manifold.BoundaryCollar
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/BoundaryCollar/ProductLift.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/BoundaryCollar/FlowEmbedding.lean ======
section


open Set Function Manifold
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.Manifold.BoundaryCollar

private theorem time_le_of_boundary_flow_eq
    {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [T2Space M]
    {V : (y : M) → TangentSpace (𝓡∂ n) y}
    (hV : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞
      (fun y => (⟨y, V y⟩ : TangentBundle (𝓡∂ n) M)))
    {U : Set M} {ε : ℝ} {F : M × ℝ → M}
    (hzero : ∀ y ∈ U, F (y, 0) = y)
    (hcurve : ∀ y ∈ U, IsMIntegralCurveOn (fun t => F (y, t)) V (Icc (0 : ℝ) ε))
    (hi : ∀ y ∈ U, ∀ t ∈ Ioc (0 : ℝ) ε, (𝓡∂ n).IsInteriorPoint (F (y, t)))
    {p q : M} (hpU : p ∈ U) (hqU : q ∈ U) (hq : (𝓡∂ n).IsBoundaryPoint q)
    {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) ε) (hs : s ∈ Icc (0 : ℝ) ε)
    (he : F (p, t) = F (q, s)) : t ≤ s := by
  by_contra hn
  have hst : s < t := lt_of_not_ge hn
  have hqnot := ((𝓡∂ n).isBoundaryPoint_iff_not_isInteriorPoint q).mp hq
  by_cases hs0 : s = 0
  · rw [hs0, hzero q hqU] at he
    have hpint := hi p hpU t ⟨by linarith [hs.1], ht.2⟩
    rw [he] at hpint
    exact hqnot hpint
  · have hsp : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
    have hshift := ((hcurve p hpU).comp_add (t - s)).mono
      (show Icc (0 : ℝ) s ⊆ {u | u + (t - s) ∈ Icc (0 : ℝ) ε} from by
        intro u hu
        change 0 ≤ u + (t - s) ∧ u + (t - s) ≤ ε
        constructor <;> linarith [hu.1, hu.2, ht.2])
    have hfinal : ((fun u => F (p, u)) ∘ (fun u => u + (t - s))) s = F (q, s) := by
      change F (p, s + (t - s)) = F (q, s)
      rwa [show s + (t - s) = t by ring]
    have heq := isMIntegralCurveOn_Icc_unique_of_interior_of_eq_right hV hsp hshift
      ((hcurve q hqU).mono (Icc_subset_Icc le_rfl hs.2))
      (fun u hu => hi p hpU (u + (t - s)) ⟨by linarith [hu.1], by linarith [hu.2, ht.2]⟩)
      hfinal
    have he0 := heq (show (0 : ℝ) ∈ Icc (0 : ℝ) s from ⟨le_rfl, hsp.le⟩)
    change F (p, 0 + (t - s)) = F (q, 0) at he0
    rw [zero_add, hzero q hqU] at he0
    have hpint := hi p hpU (t - s) ⟨by linarith, by linarith [hs.1, ht.2]⟩
    rw [he0] at hpint
    exact hqnot hpint

theorem boundary_flow_injective
    {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [T2Space M]
    {V : (y : M) → TangentSpace (𝓡∂ n) y}
    (hV : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞
      (fun y => (⟨y, V y⟩ : TangentBundle (𝓡∂ n) M)))
    {U : Set M} (hKU : (𝓡∂ n).boundary M ⊆ U) {ε : ℝ} {F : M × ℝ → M}
    (hzero : ∀ y ∈ U, F (y, 0) = y)
    (hcurve : ∀ y ∈ U, IsMIntegralCurveOn (fun t => F (y, t)) V (Icc (0 : ℝ) ε))
    (hi : ∀ y ∈ U, ∀ t ∈ Ioc (0 : ℝ) ε, (𝓡∂ n).IsInteriorPoint (F (y, t))) :
    Injective (fun q : BoundaryManifold (𝓡∂ n) M × Icc (0 : ℝ) ε =>
      F ((q.1 : M), (q.2 : ℝ))) := by
  rintro ⟨p, t⟩ ⟨q, s⟩ he
  have hts : (t : ℝ) = s := le_antisymm
    (time_le_of_boundary_flow_eq hV hzero hcurve hi (hKU p.2) (hKU q.2) q.2 t.2 s.2 he)
    (time_le_of_boundary_flow_eq hV hzero hcurve hi (hKU q.2) (hKU p.2) p.2 s.2 t.2 he.symm)
  have hts' : t = s := Subtype.ext hts
  subst s
  have hpq : (p : M) = q := by
    by_cases ht0 : (t : ℝ) = 0
    · simpa only [ht0, hzero p (hKU p.2), hzero q (hKU q.2)] using he
    · have htp : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
      have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) ε := Icc_subset_Icc le_rfl t.2.2
      have heq := isMIntegralCurveOn_Icc_unique_of_interior_of_eq_right hV htp
        ((hcurve p (hKU p.2)).mono hsub) ((hcurve q (hKU q.2)).mono hsub)
        (fun s hs => hi p (hKU p.2) s ⟨hs.1, hs.2.le.trans t.2.2⟩) he
      simpa only [hzero p (hKU p.2), hzero q (hKU q.2)] using heq ⟨le_rfl, htp.le⟩
  exact Prod.ext (Subtype.ext hpq) rfl

end DifferentialGeometry.Manifold.BoundaryCollar
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/BoundaryCollar/FlowEmbedding.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/BoundaryCollar/FlowDiffeomorph.lean ======
section


open Set Function Filter Manifold Topology TopologicalSpace
open scoped ContDiff
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.Manifold.BoundaryCollar

theorem exists_boundary_flow_diffeomorph
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    [T2Space M] (hK : IsCompact ((𝓡∂ (n + 1)).boundary M))
    {V : (y : M) → TangentSpace (𝓡∂ (n + 1)) y}
    (hV : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
      (fun y => (⟨y, V y⟩ : TangentBundle (𝓡∂ (n + 1)) M)))
    (hpos : ∀ p : BoundaryManifold (𝓡∂ (n + 1)) M,
      0 < (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))) (V p))
    {U : Opens M} (hKU : (𝓡∂ (n + 1)).boundary M ⊆ U)
    {ε : ℝ} [Fact ((0 : ℝ) < ε)] {F : M × ℝ → M}
    (hF : ContMDiffOn ((𝓡∂ (n + 1)).prod 𝓘(ℝ, ℝ)) (𝓡∂ (n + 1)) ∞ F
      ((U : Set M) ×ˢ Icc (0 : ℝ) ε))
    (hzero : ∀ q ∈ U, F (q, 0) = q)
    (hcurve : ∀ q ∈ U, IsMIntegralCurveOn (fun t => F (q, t)) V (Icc (0 : ℝ) ε))
    (hi : ∀ q ∈ U, ∀ t ∈ Ioc (0 : ℝ) ε, (𝓡∂ (n + 1)).IsInteriorPoint (F (q, t))) :
    ∃ W : Opens M, (𝓡∂ (n + 1)).boundary M ⊆ W ∧
      ∃ Ω : Opens (BoundaryManifold (𝓡∂ (n + 1)) M × Icc (0 : ℝ) ε),
        (∀ p, (p, ⟨0, ⟨le_rfl, (Fact.out : (0 : ℝ) < ε).le⟩⟩) ∈ Ω) ∧
        ∃ e : Diffeomorph ((HasSmoothBoundary.boundaryModel (𝓡∂ (n + 1))).prod (𝓡∂ 1))
          (𝓡∂ (n + 1)) Ω W ∞,
          ∀ q : Ω, (e q : M) = F ((q.val.1 : M), (q.val.2 : ℝ)) := by
  classical
  have hε : 0 < ε := Fact.out
  let I := 𝓡∂ (n + 1)
  let B := BoundaryManifold I M
  let J := (HasSmoothBoundary.boundaryModel I).prod (𝓡∂ 1)
  let c : B × Icc (0 : ℝ) ε → M := fun q => F ((q.1 : M), (q.2 : ℝ))
  have hc : ContMDiff J I ∞ c := hF.comp_contMDiff
    ((boundaryInclusion_contMDiff (I := I) (M := M)).prodMap
      (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := ε)))
    (fun q => ⟨hKU q.1.2, q.2.2⟩)
  have hcinj : Injective c := boundary_flow_injective hV hKU hzero hcurve hi
  let : CompactSpace B := isCompact_iff_compactSpace.mp hK
  have hemb := hc.continuous.isClosedEmbedding hcinj
  have hlocal (p : B) := exists_smooth_boundary_flow_rightInverse p.2 hV (hpos p)
    U.isOpen (hKU p.2) hε hzero hcurve hi
  choose O hpO R hR hright using hlocal
  let W : Opens M := ⟨⋃ p : B, (O p : Set M), isOpen_iUnion (fun p => (O p).isOpen)⟩
  have hKW : I.boundary M ⊆ W := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, hpO ⟨p, hp⟩⟩
  have hWrange : (W : Set M) ⊆ range c := by
    intro y hy
    obtain ⟨p, hyp⟩ := mem_iUnion.mp hy
    have hh := hright p y hyp
    refine ⟨(⟨(R p y).1, hh.2.1⟩, ⟨(R p y).2, hh.2.2.1.1, hh.2.2.1.2.le⟩), ?_⟩
    exact hh.2.2.2
  let Ω : Opens (B × Icc (0 : ℝ) ε) := ⟨c ⁻¹' W, W.isOpen.preimage hc.continuous⟩
  let e : Ω ≃ₜ W := hemb.isEmbedding.homeomorphOfSubsetRange hWrange
  have heq (q : Ω) : (e q : M) = c q.val := rfl
  have hinverse (y : W) : c (e.symm y).val = y.val := by
    rw [← heq, e.apply_symm_apply]
  have he : ContMDiff J I ∞ e := by
    apply (ContMDiff.subtypeVal_comp_iff W e).mp
    exact hc.comp contMDiff_subtype_val
  have hinv : ContMDiff I J ∞ e.symm := by
    apply (ContMDiff.subtypeVal_comp_iff Ω e.symm).mp
    intro y
    apply (contMDiffAt_boundary_product_iff (I := I) le_rfl).mpr
    obtain ⟨p, hyp⟩ := mem_iUnion.mp y.property
    have hRy : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) ∞ (R p) y.val :=
      (hR p y.val hyp).contMDiffAt ((O p).isOpen.mem_nhds hyp)
    have hs := hRy.comp y (contMDiff_subtype_val (U := W)).contMDiffAt
    apply hs.congr_of_eventuallyEq
    have hevent : ∀ᶠ z : W in 𝓝 y, z.val ∈ O p :=
      continuous_subtype_val.continuousAt.eventually ((O p).isOpen.mem_nhds hyp)
    filter_upwards [hevent] with z hz
    have hh := hright p z.val hz
    let q : B × Icc (0 : ℝ) ε :=
      (⟨(R p z.val).1, hh.2.1⟩, ⟨(R p z.val).2, hh.2.2.1.1, hh.2.2.1.2.le⟩)
    have hq : (e.symm z).val = q := hcinj ((hinverse z).trans hh.2.2.2.symm)
    change (((e.symm z).val.1 : M), ((e.symm z).val.2 : ℝ)) = R p z.val
    rw [hq]
  refine ⟨W, hKW, Ω, ?_, ⟨e.toEquiv, he, hinv⟩, ?_⟩
  · intro p
    change c (p, ⟨0, ⟨le_rfl, hε.le⟩⟩) ∈ W
    have hz : c (p, ⟨0, ⟨le_rfl, hε.le⟩⟩) = p.val := hzero p.val (hKU p.2)
    rw [hz]
    exact hKW p.2
  · exact heq

end DifferentialGeometry.Manifold.BoundaryCollar
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/BoundaryCollar/FlowDiffeomorph.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/BoundaryCollar/Diffeomorph.lean ======
section


open Set Function Manifold Topology TopologicalSpace
open scoped ContDiff
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.Manifold.BoundaryCollar

theorem exists_boundary_flow_collar_diffeomorph
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    [T2Space M] (hK : IsCompact ((𝓡∂ (n + 1)).boundary M))
    {V : (y : M) → TangentSpace (𝓡∂ (n + 1)) y}
    (hV : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
      (fun y => (⟨y, V y⟩ : TangentBundle (𝓡∂ (n + 1)) M)))
    (hpos : ∀ p : BoundaryManifold (𝓡∂ (n + 1)) M,
      0 < (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))) (V p))
    {U : Opens M} (hKU : (𝓡∂ (n + 1)).boundary M ⊆ U)
    {ε : ℝ} [Fact ((0 : ℝ) < ε)] {F : M × ℝ → M}
    (hF : ContMDiffOn ((𝓡∂ (n + 1)).prod 𝓘(ℝ, ℝ)) (𝓡∂ (n + 1)) ∞ F
      ((U : Set M) ×ˢ Icc (0 : ℝ) ε))
    (hzero : ∀ q ∈ U, F (q, 0) = q)
    (hcurve : ∀ q ∈ U, IsMIntegralCurveOn (fun t => F (q, t)) V (Icc (0 : ℝ) ε))
    (hi : ∀ q ∈ U, ∀ t ∈ Ioc (0 : ℝ) ε, (𝓡∂ (n + 1)).IsInteriorPoint (F (q, t)))
    (N : Opens M) (hKN : (𝓡∂ (n + 1)).boundary M ⊆ N) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧
      let S : Opens (BoundaryManifold (𝓡∂ (n + 1)) M × Icc (0 : ℝ) ε) :=
        ⟨{q | (q.2 : ℝ) < δ},
          isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const⟩
      ∃ Y : Opens M, (𝓡∂ (n + 1)).boundary M ⊆ Y ∧ Y ≤ N ∧
        ∃ d : Diffeomorph ((HasSmoothBoundary.boundaryModel (𝓡∂ (n + 1))).prod (𝓡∂ 1))
          (𝓡∂ (n + 1)) S Y ∞,
          ∀ q : S, (d q : M) = F ((q.val.1 : M), (q.val.2 : ℝ)) := by
  have hε : 0 < ε := Fact.out
  obtain ⟨W, _, Ω, hzΩ, e, he⟩ :=
    exists_boundary_flow_diffeomorph hK hV hpos hKU hF hzero hcurve hi
  let I := 𝓡∂ (n + 1)
  let B := BoundaryManifold I M
  let c : B × Icc (0 : ℝ) ε → M := fun q => F ((q.1 : M), (q.2 : ℝ))
  have hc : ContMDiff ((HasSmoothBoundary.boundaryModel I).prod (𝓡∂ 1)) I ∞ c :=
    hF.comp_contMDiff ((boundaryInclusion_contMDiff (I := I) (M := M)).prodMap
      (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := ε)))
      (fun q => ⟨hKU q.1.2, q.2.2⟩)
  let : CompactSpace B := isCompact_iff_compactSpace.mp hK
  have hzeroN (p : B) : (p, ⟨0, ⟨le_rfl, hε.le⟩⟩) ∈ (Ω : Set _) ∩ c ⁻¹' N := by
    refine ⟨hzΩ p, ?_⟩
    change F (p.val, 0) ∈ N
    rw [hzero p.val (hKU p.2)]
    exact hKN p.2
  obtain ⟨δ, hδ, hδε, hsmall⟩ := DifferentialGeometry.Topology.exists_shorter_strip_image_subset hε
    (continuous_id : Continuous (id : B × Icc (0 : ℝ) ε → B × Icc (0 : ℝ) ε))
    (Ω.isOpen.inter (N.isOpen.preimage hc.continuous)) hzeroN
  let S : Opens (B × Icc (0 : ℝ) ε) :=
    ⟨{q | (q.2 : ℝ) < δ}, isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const⟩
  have hSΩ : S ≤ Ω := fun q hq => (hsmall ⟨q, hq, rfl⟩).1
  obtain ⟨Y, _, _, d, hd, _⟩ := DifferentialGeometry.Manifold.Diffeomorph.exists_restrict_opens e S hSΩ
  have hdF (q : S) : (d q : M) = c q.val := (hd q).trans (he _)
  have hd0 (p : B) : (d ⟨(p, ⟨0, ⟨le_rfl, hε.le⟩⟩), hδ⟩ : M) = p.val := by
    rw [hdF]
    exact hzero p.val (hKU p.2)
  refine ⟨δ, hδ, hδε, Y, ?_, ?_, d, hdF⟩
  · intro p hp
    have hh : (d ⟨(⟨p, hp⟩, ⟨0, ⟨le_rfl, hε.le⟩⟩), hδ⟩ : M) = p := hd0 ⟨p, hp⟩
    rw [← hh]
    exact (d ⟨(⟨p, hp⟩, ⟨0, ⟨le_rfl, hε.le⟩⟩), hδ⟩).property
  · intro y hy
    let q := d.symm ⟨y, hy⟩
    have hq : (d q : M) = y := congrArg Subtype.val (d.apply_symm_apply ⟨y, hy⟩)
    rw [← hq, hdF]
    exact (hsmall ⟨q.val, q.property, rfl⟩).2

theorem exists_boundary_collar_diffeomorph
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (hK : IsCompact ((𝓡∂ (n + 1)).boundary M)) :
    ∃ (ε : ℝ) (hε : 0 < ε),
      let : Fact ((0 : ℝ) < ε) := ⟨hε⟩
      ∃ (δ : ℝ) (hδ : 0 < δ), δ < ε ∧
        let S : Opens (BoundaryManifold (𝓡∂ (n + 1)) M × Icc (0 : ℝ) ε) :=
          ⟨{q | (q.2 : ℝ) < δ},
            isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const⟩
        ∃ W : Opens M, (𝓡∂ (n + 1)).boundary M ⊆ W ∧
          ∃ e : Diffeomorph ((HasSmoothBoundary.boundaryModel (𝓡∂ (n + 1))).prod (𝓡∂ 1))
            (𝓡∂ (n + 1)) S W ∞,
            (∀ p, (e ⟨(p, ⟨0, ⟨le_rfl, hε.le⟩⟩), hδ⟩ : M) =
              boundaryInclusion (𝓡∂ (n + 1)) M p) ∧
            ∀ q : S, 0 < (q.val.2 : ℝ) → (𝓡∂ (n + 1)).IsInteriorPoint (e q : M) := by
  obtain ⟨V, hV, _, hpos, U, hKU, ε, hε, F, hF, hzero, hcurve, hi, _⟩ :=
    exists_uniform_positive_boundary_flow hK
  refine ⟨ε, hε, ?_⟩
  let : Fact ((0 : ℝ) < ε) := ⟨hε⟩
  obtain ⟨δ, hδ, hδε, Y, hKY, _, d, hd⟩ :=
    exists_boundary_flow_collar_diffeomorph hK hV hpos hKU hF hzero hcurve hi ⊤
      (fun _ _ => trivial)
  refine ⟨δ, hδ, hδε, Y, hKY, d, ?_, ?_⟩
  · intro p
    rw [hd]
    exact hzero p.val (hKU p.2)
  · intro q hq
    rw [hd]
    exact hi q.val.1.val (hKU q.val.1.2) q.val.2.val ⟨hq, q.val.2.property.2⟩

end DifferentialGeometry.Manifold.BoundaryCollar
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/BoundaryCollar/Diffeomorph.lean ======
