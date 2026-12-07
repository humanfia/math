-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/BoundaryCollar/ClosedStripDiffeomorph.lean, DifferentialGeometry/Topology/Manifold/BoundaryCollar/CollarStrip.lean, DifferentialGeometry/Topology/Manifold/BoundaryCollar/Homeomorph.lean, DifferentialGeometry/Topology/PiecewiseLinear/BoundaryIsotopyExtension.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Manifold.BoundaryCollar.Diffeomorph

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/BoundaryCollar/ClosedStripDiffeomorph.lean ======
section


open Set Function Manifold Topology TopologicalSpace
open scoped ContDiff
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.Manifold.BoundaryCollar

theorem exists_closed_boundary_collar_diffeomorph
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (hK : IsCompact ((𝓡∂ (n + 1)).boundary M)) :
    ∃ (ε : ℝ) (hε : 0 < ε),
      let _ : Fact ((0 : ℝ) < ε) := ⟨hε⟩
      ∃ c : C(BoundaryManifold (𝓡∂ (n + 1)) M × Icc (0 : ℝ) ε, M),
        IsClosedEmbedding c ∧
        ContMDiff ((HasSmoothBoundary.boundaryModel (𝓡∂ (n + 1))).prod (𝓡∂ 1))
          (𝓡∂ (n + 1)) ∞ c ∧
        (∀ p, c (p, ⟨0, ⟨le_rfl, hε.le⟩⟩) = boundaryInclusion (𝓡∂ (n + 1)) M p) ∧
        (∀ q, 0 < q.2.val → (𝓡∂ (n + 1)).IsInteriorPoint (c q)) ∧
        ∃ (δ : ℝ) (_ : 0 < δ), δ < ε ∧
          let S : Opens (BoundaryManifold (𝓡∂ (n + 1)) M × Icc (0 : ℝ) ε) :=
            ⟨{q | q.2.val < δ}, isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const⟩
          ∃ Y : Opens M, (𝓡∂ (n + 1)).boundary M ⊆ Y ∧
            (Y : Set M) = c '' {q | q.2.val < δ} ∧
            ∃ e : Diffeomorph ((HasSmoothBoundary.boundaryModel (𝓡∂ (n + 1))).prod (𝓡∂ 1))
                (𝓡∂ (n + 1)) S Y ∞,
              ∀ q : S, (e q : M) = c q.val := by
  obtain ⟨V, hV, _, hpos, U, hKU, ε, hε, F, hF, hzero, hcurve, hi, _⟩ :=
    exists_uniform_positive_boundary_flow hK
  refine ⟨ε, hε, ?_⟩
  let _ : Fact ((0 : ℝ) < ε) := ⟨hε⟩
  let I := 𝓡∂ (n + 1)
  let B := BoundaryManifold I M
  let J := (HasSmoothBoundary.boundaryModel I).prod (𝓡∂ 1)
  let cfun : B × Icc (0 : ℝ) ε → M := fun q => F ((q.1 : M), (q.2 : ℝ))
  have hcs : ContMDiff J I ∞ cfun := hF.comp_contMDiff
    ((boundaryInclusion_contMDiff (I := I) (M := M)).prodMap
      (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := ε)))
    (fun q => ⟨hKU q.1.2, q.2.2⟩)
  let c : C(B × Icc (0 : ℝ) ε, M) := ⟨cfun, hcs.continuous⟩
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp hK
  have hc : IsClosedEmbedding c := hcs.continuous.isClosedEmbedding
    (boundary_flow_injective hV hKU hzero hcurve hi)
  obtain ⟨δ, hδ, hδε, Y, hKY, _, e, he⟩ :=
    exists_boundary_flow_collar_diffeomorph hK hV hpos hKU hF hzero hcurve hi ⊤
      (fun _ _ => trivial)
  refine ⟨c, hc, hcs, (fun p => hzero p.val (hKU p.2)),
    (fun q hq => hi q.1.val (hKU q.1.2) q.2.val ⟨hq, q.2.property.2⟩),
    δ, hδ, hδε, Y, hKY, ?_, e, he⟩
  ext y
  constructor
  · intro hy
    let q := e.symm ⟨y, hy⟩
    exact ⟨q.val, q.property, (he q).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩))⟩
  · rintro ⟨q, hq, rfl⟩
    change F (q.1.val, q.2.val) ∈ Y
    rw [← he ⟨q, hq⟩]
    exact (e ⟨q, hq⟩).property

end DifferentialGeometry.Manifold.BoundaryCollar
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/BoundaryCollar/ClosedStripDiffeomorph.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/BoundaryCollar/CollarStrip.lean ======
section


open Set Function Filter Manifold
open scoped Topology ContDiff
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.Manifold.BoundaryCollar

theorem exists_smooth_boundary_collar_strip
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (hK : IsCompact ((𝓡∂ (n + 1)).boundary M)) :
    ∃ (ε : ℝ) (hε : 0 < ε),
      let : Fact ((0 : ℝ) < ε) := ⟨hε⟩
      ∃ c : BoundaryManifold (𝓡∂ (n + 1)) M × Icc (0 : ℝ) ε → M,
        Topology.IsClosedEmbedding c ∧
        ContMDiff ((HasSmoothBoundary.boundaryModel (𝓡∂ (n + 1))).prod (𝓡∂ 1))
          (𝓡∂ (n + 1)) ∞ c ∧
        (∀ p, c (p, ⟨0, ⟨le_rfl, hε.le⟩⟩) = boundaryInclusion (𝓡∂ (n + 1)) M p) ∧
        (∀ p (t : Icc (0 : ℝ) ε), 0 < (t : ℝ) → (𝓡∂ (n + 1)).IsInteriorPoint (c (p, t))) ∧
        ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧
          IsOpen (c '' {q | (q.2 : ℝ) < δ}) ∧
          (𝓡∂ (n + 1)).boundary M ⊆ c '' {q | (q.2 : ℝ) < δ} := by
  obtain ⟨ε, hε, c, hc, hcs, hc0, hi, δ, hδ, hδε, Y, hKY, hY, _, _⟩ :=
    exists_closed_boundary_collar_diffeomorph hK
  refine ⟨ε, hε, c, hc, hcs, hc0, (fun p t ht => hi (p, t) ht),
    δ, hδ, hδε, ?_, ?_⟩
  · exact hY ▸ Y.isOpen
  · exact hY ▸ hKY

end DifferentialGeometry.Manifold.BoundaryCollar
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/BoundaryCollar/CollarStrip.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/BoundaryCollar/Homeomorph.lean ======
section


open Set Function Filter Manifold Topology
open scoped ContDiff
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.Manifold.BoundaryCollar


def halfOpenStrip {B M : Type*} {ε δ : ℝ} (c : B × Icc (0 : ℝ) ε → M)
    (hδε : δ ≤ ε) : B × Ico (0 : ℝ) δ → M :=
  fun q => c (q.1, ⟨q.2, q.2.2.1, q.2.2.2.le.trans hδε⟩)


theorem range_halfOpenStrip {B M : Type*} {ε δ : ℝ}
    (c : B × Icc (0 : ℝ) ε → M) (hδε : δ ≤ ε) :
    range (halfOpenStrip c hδε) = c '' {q | (q.2 : ℝ) < δ} := by
  ext y
  constructor
  · rintro ⟨⟨b, t⟩, rfl⟩
    exact ⟨(b, ⟨t, t.2.1, t.2.2.le.trans hδε⟩), t.2.2, rfl⟩
  · rintro ⟨⟨b, t⟩, ht, rfl⟩
    exact ⟨(b, ⟨t, t.2.1, ht⟩), rfl⟩


theorem isEmbedding_halfOpenStrip {B M : Type*} [TopologicalSpace B] [TopologicalSpace M]
    {ε δ : ℝ} {c : B × Icc (0 : ℝ) ε → M} (hc : IsEmbedding c) (hδε : δ ≤ ε) :
    IsEmbedding (halfOpenStrip c hδε) := by
  have hsub : Ico (0 : ℝ) δ ⊆ Icc (0 : ℝ) ε := fun _ ht => ⟨ht.1, ht.2.le.trans hδε⟩
  exact hc.comp (IsEmbedding.id.prodMap (IsEmbedding.inclusion hsub))

theorem exists_boundary_collar_homeomorph
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (hK : IsCompact ((𝓡∂ (n + 1)).boundary M)) :
    ∃ (δ : ℝ) (hδ : 0 < δ) (U : TopologicalSpace.Opens M),
      (𝓡∂ (n + 1)).boundary M ⊆ U ∧
      ∃ e : (BoundaryManifold (𝓡∂ (n + 1)) M × Ico (0 : ℝ) δ) ≃ₜ U,
        (∀ p, (e (p, ⟨0, ⟨le_rfl, hδ⟩⟩) : M) = boundaryInclusion (𝓡∂ (n + 1)) M p) ∧
        ∀ p (t : Ico (0 : ℝ) δ), 0 < (t : ℝ) →
          (𝓡∂ (n + 1)).IsInteriorPoint (e (p, t) : M) := by
  obtain ⟨ε, hε, hc⟩ := exists_smooth_boundary_collar_strip hK
  let : Fact ((0 : ℝ) < ε) := ⟨hε⟩
  obtain ⟨c, hclosed, _, hzero, hi, δ, hδ, hδε, hopen, hboundary⟩ := hc
  let f := halfOpenStrip c hδε.le
  have hf : IsEmbedding f := isEmbedding_halfOpenStrip hclosed.isEmbedding hδε.le
  let U : TopologicalSpace.Opens M := ⟨range f, by rw [range_halfOpenStrip]; exact hopen⟩
  refine ⟨δ, hδ, U, ?_, hf.toHomeomorph, ?_, ?_⟩
  · intro p hp
    change p ∈ range f
    rw [range_halfOpenStrip]
    exact hboundary hp
  · intro p
    change c (p, ⟨0, ⟨le_rfl, hε.le⟩⟩) = boundaryInclusion (𝓡∂ (n + 1)) M p
    exact hzero p
  · intro p t ht
    exact hi p ⟨t, t.2.1, t.2.2.le.trans hδε.le⟩ ht

end DifferentialGeometry.Manifold.BoundaryCollar
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/BoundaryCollar/Homeomorph.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BoundaryIsotopyExtension.lean ======
section


open Set Topology Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

theorem exists_homeomorph_of_boundary_isotopy
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    (G : ℝ → BoundaryManifold (𝓡∂ 3) M ≃ₜ BoundaryManifold (𝓡∂ 3) M)
    (hG : Continuous (fun p : ℝ × BoundaryManifold (𝓡∂ 3) M => G p.1 p.2))
    (hGi : Continuous (fun p : ℝ × BoundaryManifold (𝓡∂ 3) M => (G p.1).symm p.2))
    (hG0 : G 0 = Homeomorph.refl _) :
    ∃ θ : M ≃ₜ M, θ '' (𝓡∂ 3).boundary M = (𝓡∂ 3).boundary M ∧
      ∀ b : BoundaryManifold (𝓡∂ 3) M, θ b.val = (G 1 b).val := by
  classical
  let B := BoundaryManifold (𝓡∂ 3) M
  have hK : IsCompact ((𝓡∂ 3).boundary M) :=
    ((𝓡∂ 3).isClosed_boundary (n := ∞) (by simp)).isCompact
  have hBc : CompactSpace B := isCompact_iff_compactSpace.mp hK
  obtain ⟨δ, hδ, U, -, e, he0, -⟩ :=
    DifferentialGeometry.Manifold.BoundaryCollar.exists_boundary_collar_homeomorph
      (n := 2) (M := M) hK
  let φ : ℝ → ℝ := fun t => max 0 (1 - 2 * t / δ)
  have hφc : Continuous φ := continuous_const.max
    (continuous_const.sub ((continuous_const.mul continuous_id).div_const δ))
  have hφ0 : φ 0 = 1 := by simp [φ]
  have hφ1 : ∀ t : ℝ, δ / 2 < t → φ t = 0 := by
    intro t ht
    apply max_eq_left
    have h1 : 1 < 2 * t / δ := by
      rw [lt_div_iff₀ hδ]
      linarith
    linarith
  let F : B × Ico (0 : ℝ) δ → B × Ico (0 : ℝ) δ := fun q => (G (φ q.2) q.1, q.2)
  let Fi : B × Ico (0 : ℝ) δ → B × Ico (0 : ℝ) δ := fun q => ((G (φ q.2)).symm q.1, q.2)
  have hFc : Continuous F :=
    (hG.comp ((hφc.comp (continuous_subtype_val.comp continuous_snd)).prodMk
      continuous_fst)).prodMk continuous_snd
  have hFic : Continuous Fi :=
    (hGi.comp ((hφc.comp (continuous_subtype_val.comp continuous_snd)).prodMk
      continuous_fst)).prodMk continuous_snd
  have hFFi : ∀ q, F (Fi q) = q := by
    intro q
    exact Prod.ext ((G (φ q.2)).apply_symm_apply q.1) rfl
  have hFiF : ∀ q, Fi (F q) = q := by
    intro q
    exact Prod.ext ((G (φ q.2)).symm_apply_apply q.1) rfl
  have hFid : ∀ q : B × Ico (0 : ℝ) δ, δ / 2 < (q.2 : ℝ) → F q = q ∧ Fi q = q := by
    intro q hq
    have h := hφ1 _ hq
    have hG0' : G (φ q.2) = Homeomorph.refl B := by rw [h, hG0]
    constructor
    · refine Prod.ext ?_ rfl
      change G (φ q.2) q.1 = q.1
      rw [hG0']
      rfl
    · refine Prod.ext ?_ rfl
      change (G (φ q.2)).symm q.1 = q.1
      rw [hG0']
      rfl
  let T : Set M := (fun q => (e q : M)) '' {q : B × Ico (0 : ℝ) δ | (q.2 : ℝ) ≤ δ / 2}
  have hTc : IsClosed T := by
    have hcomp : IsCompact {q : B × Ico (0 : ℝ) δ | (q.2 : ℝ) ≤ δ / 2} := by
      have heq : {q : B × Ico (0 : ℝ) δ | (q.2 : ℝ) ≤ δ / 2} =
          univ ×ˢ ((Subtype.val : Ico (0 : ℝ) δ → ℝ) ⁻¹' Icc 0 (δ / 2)) := by
        ext q
        simp only [mem_ofPred_eq, mem_prod, mem_univ, mem_preimage, mem_Icc, true_and]
        exact ⟨fun h => ⟨q.2.2.1, h⟩, fun h => h.2⟩
      rw [heq]
      refine isCompact_univ.prod ?_
      have hemb : IsClosedEmbedding (fun t : Icc (0 : ℝ) (δ / 2) =>
          (⟨t.val, t.2.1, by linarith [t.2.2]⟩ : Ico (0 : ℝ) δ)) :=
        (Continuous.subtype_mk continuous_subtype_val _).isClosedEmbedding (by
          intro a b h
          exact Subtype.ext (congrArg (fun x : Ico (0 : ℝ) δ => x.val) h))
      have hrange : range (fun t : Icc (0 : ℝ) (δ / 2) =>
          (⟨t.val, t.2.1, by linarith [t.2.2]⟩ : Ico (0 : ℝ) δ)) =
          (Subtype.val : Ico (0 : ℝ) δ → ℝ) ⁻¹' Icc 0 (δ / 2) := by
        ext t
        constructor
        · rintro ⟨s, rfl⟩
          exact s.2
        · intro ht
          exact ⟨⟨t.val, ht⟩, rfl⟩
      rw [← hrange]
      exact isCompact_range hemb.continuous
    exact (hcomp.image (continuous_subtype_val.comp e.continuous)).isClosed
  have hTU : ∀ m ∈ T, m ∈ (U : Set M) := by
    rintro _ ⟨q, -, rfl⟩
    exact (e q).2
  let θf : M → M := fun m => if h : m ∈ (U : Set M) then (e (F (e.symm ⟨m, h⟩)) : M) else m
  let θi : M → M := fun m => if h : m ∈ (U : Set M) then (e (Fi (e.symm ⟨m, h⟩)) : M) else m
  have hθf_on : ∀ q, θf (e q) = e (F q) := by
    intro q
    simp only [θf, Subtype.coe_eta, e.symm_apply_apply]
    exact dite_eq_left (e q).2
  have hθi_on : ∀ q, θi (e q) = e (Fi q) := by
    intro q
    simp only [θi, Subtype.coe_eta, e.symm_apply_apply]
    exact dite_eq_left (e q).2
  have hθf_off : ∀ m, m ∉ T → θf m = m := by
    intro m hm
    by_cases hU : m ∈ (U : Set M)
    · have hq : ¬ ((e.symm ⟨m, hU⟩).2 : ℝ) ≤ δ / 2 := by
        intro h
        apply hm
        refine ⟨e.symm ⟨m, hU⟩, h, ?_⟩
        change (e (e.symm ⟨m, hU⟩) : M) = m
        rw [e.apply_symm_apply]
      simp only [θf, dite_eq_left hU]
      rw [(hFid _ (not_le.mp hq)).1, e.apply_symm_apply]
    · simp only [θf, dite_eq_right hU]
  have hθi_off : ∀ m, m ∉ T → θi m = m := by
    intro m hm
    by_cases hU : m ∈ (U : Set M)
    · have hq : ¬ ((e.symm ⟨m, hU⟩).2 : ℝ) ≤ δ / 2 := by
        intro h
        apply hm
        refine ⟨e.symm ⟨m, hU⟩, h, ?_⟩
        change (e (e.symm ⟨m, hU⟩) : M) = m
        rw [e.apply_symm_apply]
      simp only [θi, dite_eq_left hU]
      rw [(hFid _ (not_le.mp hq)).2, e.apply_symm_apply]
    · simp only [θi, dite_eq_right hU]
  have hcont : ∀ (H : B × Ico (0 : ℝ) δ → B × Ico (0 : ℝ) δ), Continuous H →
      ∀ θ : M → M, (∀ q, θ (e q) = e (H q)) → (∀ m, m ∉ T → θ m = m) → Continuous θ := by
    intro H hH θ hon hoff
    rw [continuous_iff_continuousAt]
    intro m
    by_cases hm : m ∈ T
    · have hU := hTU m hm
      have hloc : ContinuousAt (fun m' : M => if h : m' ∈ (U : Set M) then
          (e (H (e.symm ⟨m', h⟩)) : M) else m') m := by
        have hc : ContinuousOn (fun m' : M => if h : m' ∈ (U : Set M) then
            (e (H (e.symm ⟨m', h⟩)) : M) else m') (U : Set M) := by
          rw [continuousOn_iff_continuous_domRestrict]
          have h2 : Continuous (fun m' : (U : Set M) => (e (H (e.symm m')) : M)) :=
            continuous_subtype_val.comp (e.continuous.comp (hH.comp e.symm.continuous))
          refine h2.congr fun m' => ?_
          simp only [Set.domRestrict_apply, dite_eq_left m'.2, Subtype.coe_eta]
        exact hc.continuousAt (U.isOpen.mem_nhds hU)
      apply hloc.congr_of_eventuallyEq
      filter_upwards [U.isOpen.mem_nhds hU] with m' hm'
      have h1 := hon (e.symm ⟨m', hm'⟩)
      rw [e.apply_symm_apply] at h1
      rw [dite_eq_left hm']
      exact h1
    · apply continuousAt_id.congr_of_eventuallyEq
      filter_upwards [hTc.isOpen_compl.mem_nhds hm] with m' hm'
      exact hoff m' hm'
  have hθfc : Continuous θf := hcont F hFc θf hθf_on hθf_off
  have hθic : Continuous θi := hcont Fi hFic θi hθi_on hθi_off
  have hleft : ∀ m, θi (θf m) = m := by
    intro m
    by_cases hU : m ∈ (U : Set M)
    · have hm : m = e (e.symm ⟨m, hU⟩) := by rw [e.apply_symm_apply]
      rw [hm, hθf_on, hθi_on, hFiF]
    · have h1 : θf m = m := by simp only [θf, dite_eq_right hU]
      rw [h1]
      simp only [θi, dite_eq_right hU]
  have hright : ∀ m, θf (θi m) = m := by
    intro m
    by_cases hU : m ∈ (U : Set M)
    · have hm : m = e (e.symm ⟨m, hU⟩) := by rw [e.apply_symm_apply]
      rw [hm, hθi_on, hθf_on, hFFi]
    · have h1 : θi m = m := by simp only [θi, dite_eq_right hU]
      rw [h1]
      simp only [θf, dite_eq_right hU]
  let θ : M ≃ₜ M :=
    { toFun := θf
      invFun := θi
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hθfc
      continuous_invFun := hθic }
  have hb : ∀ b : B, θ b.val = (G 1 b).val := by
    intro b
    have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) δ := ⟨le_rfl, hδ⟩
    have h1 := he0 b
    have h2 := he0 (G 1 b)
    change θf b.val = _
    have hbv : b.val = (e (b, ⟨0, h0⟩) : M) := h1.symm
    rw [hbv, hθf_on]
    have hF : F (b, ⟨0, h0⟩) = (G 1 b, ⟨0, h0⟩) := by
      refine Prod.ext ?_ rfl
      change G (φ 0) b = G 1 b
      rw [hφ0]
    rw [hF]
    exact h2
  refine ⟨θ, ?_, hb⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h := hb ⟨x, hx⟩
    change θ x ∈ _
    rw [show x = (⟨x, hx⟩ : B).val from rfl, h]
    exact (G 1 ⟨x, hx⟩).2
  · intro hy
    obtain ⟨b, hb'⟩ := (G 1).surjective (⟨y, hy⟩ : B)
    refine ⟨b.val, b.2, ?_⟩
    rw [hb, hb']

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BoundaryIsotopyExtension.lean ======
