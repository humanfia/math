-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/RelativeDiffeomorphPasting.lean, DifferentialGeometry/Topology/PlanarJordan/PartialBoundaryGermExtension.lean, DifferentialGeometry/Topology/PlanarJordan/SurfaceDiskReplacement.lean, DifferentialGeometry/Topology/PlanarJordan/FiniteDiskReplacement.lean, DifferentialGeometry/Topology/Planar/TriangleSmoothCore.lean, DifferentialGeometry/Topology/Manifold/SurfaceTriangleReplacement.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Submission.DG.Topology.Homeomorph.ClosedExtension
import Submission.DG.Topology.PlanarJordan.BoundaryGermExtension
import Submission.DG.Topology.PlanarJordan.CompactRegion
import Submission.DG.Topology.Homeomorph.SubsetImage
import Submission.DG.Topology.Manifold.PartialChartEmbedding
import Submission.DG.Topology.Manifold.InjectiveLocalDiffeomorph
import Submission.DG.Topology.Planar.TriangleRounding
import Submission.DG.Topology.Compactness.Nonvanishing
import Submission.DG.Topology.Embedding.Sphere
import Submission.DG.Topology.PlanarJordan.InnermostDisk

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/RelativeDiffeomorphPasting.lean ======
section


open Set
open scoped ContDiff

namespace Homeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H G M N : Type*} [TopologicalSpace H] [TopologicalSpace G]
  [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace G N]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G} {n : ℕ∞ω}

private theorem isLocalDiffeomorphAt_of_eqOn_open {f g : M → N} {x : M} {U : Set M}
    (hg : IsLocalDiffeomorphAt I J n g x) (hU : IsOpen U) (hx : x ∈ U)
    (heq : EqOn f g U) : IsLocalDiffeomorphAt I J n f x := by
  obtain ⟨φ, hxφ, hφ⟩ := hg
  let ψ : PartialDiffeomorph I J M N n := {
    __ := φ.toOpenPartialHomeomorph.restrOpen U hU
    contMDiffOn_toFun := φ.contMDiffOn_toFun.mono inter_subset_left
    contMDiffOn_invFun := φ.contMDiffOn_invFun.mono inter_subset_left }
  exact ⟨ψ, ⟨hxφ, hx⟩, fun y hy => (heq hy.2).trans (hφ hy.1)⟩

theorem exists_pasting_of_partialDiffeomorph (h : M ≃ₜ N)
    (φ : PartialDiffeomorph I J M N n) {K U : Set M} (hK : IsClosed K)
    (hsource : K ⊆ φ.source) (himage : φ '' K = h '' K)
    (hU : IsOpen U) (hfrontier : frontier K ⊆ U) (heq : EqOn φ h U) :
    ∃ g : M ≃ₜ N, EqOn g φ K ∧ EqOn g h (interior K)ᶜ ∧ EqOn g h U ∧
      g '' K = h '' K ∧
      (∀ x, IsLocalDiffeomorphAt I J n h x → IsLocalDiffeomorphAt I J n g x) ∧
      ∃ W : Set M, IsOpen W ∧ K ⊆ W ∧ W ⊆ φ.source ∧ EqOn g φ W ∧
        IsLocalDiffeomorphOn I J n g W := by
  let A : K ≃ₜ h '' K :=
    φ.toOpenPartialHomeomorph.homeomorphOfImageSubsetSource hsource himage
  let B : K ≃ₜ h '' K := h.image K
  let q : K ≃ₜ K := A.trans B.symm
  have hfix : ∀ x : K, (x : M) ∈ frontier K → q x = x := by
    intro x hx
    apply B.injective
    change B (B.symm (A x)) = B x
    rw [B.apply_symm_apply]
    exact Subtype.ext (heq (hfrontier hx))
  let g := (q.extendById hK hfix).trans h
  have hgK : EqOn g φ K := by
    intro x hx
    change h (q.extendById hK hfix x) = φ x
    rw [q.extendById_apply_of_mem hK hfix hx]
    exact congrArg Subtype.val (B.apply_symm_apply (A ⟨x, hx⟩))
  have hgout : EqOn g h (interior K)ᶜ := by
    intro x hx
    change h (q.extendById hK hfix x) = h x
    rw [q.extendById_eqOn_compl_interior hK hfix hx, id_eq]
  have hgU : EqOn g h U := by
    intro x hx
    by_cases hxK : x ∈ K
    · exact (hgK hxK).trans (heq hx)
    · exact hgout (fun hi => hxK (interior_subset hi))
  let W := interior K ∪ (U ∩ φ.source)
  have hW : IsOpen W := isOpen_interior.union (hU.inter φ.open_source)
  have hKW : K ⊆ W := by
    intro x hx
    by_cases hi : x ∈ interior K
    · exact Or.inl hi
    · exact Or.inr ⟨hfrontier ⟨subset_closure hx, hi⟩, hsource hx⟩
  have hWs : W ⊆ φ.source := fun _ hx =>
    hx.elim (fun hi => hsource (interior_subset hi)) (fun hu => hu.2)
  have hgW : EqOn g φ W := by
    intro x hx
    rcases hx with hi | hu
    · exact hgK (interior_subset hi)
    · exact (hgU hu.1).trans (heq hu.1).symm
  have hgdiff : IsLocalDiffeomorphOn I J n g W := fun x =>
    isLocalDiffeomorphAt_of_eqOn_open (φ.isLocalDiffeomorphAt I J n (hWs x.property))
      hW x.property hgW
  refine ⟨g, hgK, hgout, hgU, (image_congr hgK).trans himage, ?_,
    W, hW, hKW, hWs, hgW, hgdiff⟩
  intro x hx
  by_cases hxK : x ∈ K
  · exact hgdiff ⟨x, hKW hxK⟩
  · exact isLocalDiffeomorphAt_of_eqOn_open hx hK.isOpen_compl hxK
      (fun y hy => hgout (fun hi => hy (interior_subset hi)))

end Homeomorph
end
-- ====== end DifferentialGeometry/Topology/Manifold/RelativeDiffeomorphPasting.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/PartialBoundaryGermExtension.lean ======
section


open Set Metric
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.PlanarJordan

open Schoenflies (Plane)

theorem exists_diffeomorph_eqOn_neighborhood_of_localDiffeomorphOn
    (e : OpenPartialHomeomorph Plane Plane)
    {γ : AddCircle (1 : ℝ) → Plane}
    (hγ : _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) ∞ γ)
    (hsource : closure (Schoenflies.inside (range γ)) ⊆ e.source)
    {U : Set Plane} (hU : IsOpen U) (hcurve : range γ ⊆ U) (hUs : U ⊆ e.source)
    (hlocal : IsLocalDiffeomorphOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ e U) :
    ∃ Q : Plane ≃ₘ[ℝ] Plane,
      Q '' closure (Schoenflies.inside (range γ)) =
        e '' closure (Schoenflies.inside (range γ)) ∧
      ∃ V : Set Plane, IsOpen V ∧ range γ ⊆ V ∧ V ⊆ U ∧ EqOn Q e V := by
  obtain ⟨c, hcs, -, hceq⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_partialDiffeomorph_of_injOn
      hU hlocal (e.injOn.mono hUs)
  have hγc : range γ ⊆ c.source := by rw [hcs]; exact hcurve
  let δ : AddCircle (1 : ℝ) → Plane := c ∘ γ
  have hδ : _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) ∞ δ :=
    DifferentialGeometry.Topology.isSmoothEmbedding_comp_partialDiffeomorph c hγ hγc
  let C := closure (Schoenflies.inside (range γ))
  obtain ⟨D, hDsphere, -, hDball⟩ := smooth_schoenflies hγ
  have hC : IsCompact C := by
    rw [show C = D '' closedBall (0 : Plane) 1 from hDball.symm]
    exact (isCompact_closedBall (0 : Plane) 1).image D.continuous
  have hfr : frontier C = range γ := by
    rw [show C = D '' closedBall (0 : Plane) 1 from hDball.symm]
    change frontier (D.toHomeomorph '' closedBall (0 : Plane) 1) = range γ
    rw [← D.toHomeomorph.image_frontier, frontier_closedBall _ one_ne_zero]
    exact hDsphere
  have hne : (interior C).Nonempty := by
    rw [show C = D '' closedBall (0 : Plane) 1 from hDball.symm]
    change (interior (D.toHomeomorph '' closedBall (0 : Plane) 1)).Nonempty
    rw [← D.toHomeomorph.image_interior, interior_closedBall _ one_ne_zero]
    exact (nonempty_ball.mpr one_pos).image D
  have hδrange : range δ = e '' range γ := by
    rw [show δ = (c : Plane → Plane) ∘ γ from rfl, range_comp]
    exact image_congr (fun x _ => congrFun hceq x)
  have htargetfr : frontier (e '' C) = range δ := by
    rw [← e.image_frontier_of_isCompact hC hsource, hfr, hδrange]
  have htargetC : IsCompact (e '' C) :=
    hC.image_of_continuousOn (e.continuousOn.mono hsource)
  have htargetne : (interior (e '' C)).Nonempty := by
    rw [← e.image_interior_of_subset_source hsource]
    exact hne.image e
  have htargetJ : Schoenflies.IsJordanCurve (frontier (e '' C)) := by
    rw [htargetfr]
    exact isJordanCurve_range_of_isEmbedding_addCircle one_ne_zero hδ.isEmbedding
  have htarget : closure (Schoenflies.inside (range δ)) = e '' C := by
    rw [← htargetfr]
    exact closure_inside_frontier_eq_of_isCompact htargetC htargetJ htargetne
  have hc : c.toOpenPartialHomeomorph.IsImage C
      (closure (Schoenflies.inside (range δ))) := by
    intro x hx
    change c x ∈ closure (Schoenflies.inside (range δ)) ↔ x ∈ C
    rw [htarget, congrFun hceq x]
    exact e.isImage_image_of_subset_source hsource (hUs (hcs ▸ hx))
  obtain ⟨Q, -, hQ, V, hV, hγV, hVc, hQV⟩ :=
    exists_diffeomorph_eqOn_neighborhood_of_jordan_curve hγ hδ c hc hγc
  exact ⟨Q, hQ.trans htarget, V, hV, hγV,
    fun x hx => hcs ▸ hVc hx, fun x hx => (hQV hx).trans (congrFun hceq x)⟩

end DifferentialGeometry.Topology.PlanarJordan
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/PartialBoundaryGermExtension.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/SurfaceDiskReplacement.lean ======
section


open Set
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.PlanarJordan

open Schoenflies (Plane)

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  [TopologicalSpace M] [TopologicalSpace N] [T2Space M]
  [ChartedSpace H M] [ChartedSpace G N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}

theorem exists_homeomorph_smoothing_disk_in_charts
    (h : M ≃ₜ N)
    (a : PartialDiffeomorph I 𝓘(ℝ, Plane) M Plane ∞)
    (b : PartialDiffeomorph J 𝓘(ℝ, Plane) N Plane ∞)
    {K : Set M} (hK : IsCompact K) (hKa : K ⊆ a.source) (hKb : h '' K ⊆ b.source)
    {γ : AddCircle (1 : ℝ) → Plane}
    (hγ : _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) ∞ γ)
    (hcoord : a '' K = closure (Schoenflies.inside (range γ)))
    {U : Set M} (hU : IsOpen U) (hfrontier : frontier K ⊆ U)
    (hlocal : IsLocalDiffeomorphOn I J ∞ h U) :
    ∃ g : M ≃ₜ N,
      EqOn g h (interior K)ᶜ ∧ g '' K = h '' K ∧
      (∀ x, IsLocalDiffeomorphAt I J ∞ h x → IsLocalDiffeomorphAt I J ∞ g x) ∧
      ∃ V : Set M, IsOpen V ∧ frontier K ⊆ V ∧ V ⊆ U ∧ EqOn g h V ∧
        ∃ W : Set M, IsOpen W ∧ K ⊆ W ∧ W ⊆ a.source ∧
          g '' W ⊆ b.source ∧ IsLocalDiffeomorphOn I J ∞ g W := by
  have ha {x : M} (hx : x ∈ a.source) : a.symm (a x) = x := a.left_inv hx
  have hb {y : N} (hy : y ∈ b.source) : b.symm (b y) = y := b.left_inv hy
  let e := (a.symm.toOpenPartialHomeomorph.trans h.toOpenPartialHomeomorph).trans
    b.toOpenPartialHomeomorph
  have he (z : Plane) : e z = b (h (a.symm z)) := rfl
  have hCsource : closure (Schoenflies.inside (range γ)) ⊆ e.source := by
    rw [← hcoord]
    rintro z ⟨x, hx, rfl⟩
    change ((a x ∈ a.target ∧ True) ∧ h (a.symm (a x)) ∈ b.source)
    refine ⟨⟨a.map_source (hKa hx), trivial⟩, ?_⟩
    rw [ha (hKa hx)]
    exact hKb (mem_image_of_mem h hx)
  have hfr : a '' frontier K = range γ := by
    calc
      a '' frontier K = frontier (a '' K) :=
        a.toOpenPartialHomeomorph.image_frontier_of_isCompact hK hKa
      _ = range γ := by
        rw [hcoord]
        exact frontier_closure_inside
          (isJordanCurve_range_of_isEmbedding_addCircle one_ne_zero hγ.isEmbedding)
  let O := e.source ∩ (a.target ∩ a.symm ⁻¹' U)
  have hO : IsOpen O := e.open_source.inter
    (a.toOpenPartialHomeomorph.isOpen_inter_preimage_symm hU)
  have hγO : range γ ⊆ O := by
    rw [← hfr]
    rintro z ⟨x, hx, rfl⟩
    have hxa := hKa (hK.isClosed.frontier_subset hx)
    refine ⟨hCsource (hcoord ▸ mem_image_of_mem a (hK.isClosed.frontier_subset hx)),
      a.map_source hxa, ?_⟩
    change a.symm (a x) ∈ U
    rw [ha hxa]
    exact hfrontier hx
  have hlocalO : IsLocalDiffeomorphOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ e O := by
    rintro ⟨z, hz⟩
    obtain ⟨d, hzd, hd⟩ := hlocal ⟨a.symm z, hz.2.2⟩
    let c := (a.symm.trans d).trans b
    have hzbs : h (a.symm z) ∈ b.source := hz.1.2
    refine ⟨c, ⟨⟨hz.2.1, hzd⟩, ?_⟩, ?_⟩
    · change d (a.symm z) ∈ b.source
      rw [← hd hzd]
      exact hzbs
    · intro y hy
      change b (h (a.symm y)) = b (d (a.symm y))
      exact congrArg b (hd hy.1.2)
  obtain ⟨Q, hQimage, A, hA, hγA, hAO, hQA⟩ :=
    exists_diffeomorph_eqOn_neighborhood_of_localDiffeomorphOn e hγ hCsource
      hO hγO inter_subset_left hlocalO
  have heimage : e '' (a '' K) = b '' (h '' K) := by
    ext z
    constructor
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      rw [he, ha (hKa hx)]
      exact mem_image_of_mem b (mem_image_of_mem h hx)
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨a x, mem_image_of_mem a hx, ?_⟩
      rw [he, ha (hKa hx)]
  have hQK : Q '' (a '' K) = b '' (h '' K) := by
    rw [hcoord, hQimage, ← hcoord, heimage]
  let φ := (a.trans Q.toPartialDiffeomorph).trans b.symm
  have hφsource : K ⊆ φ.source := by
    intro x hx
    refine ⟨⟨hKa hx, mem_univ _⟩, ?_⟩
    have hq : Q (a x) ∈ b '' (h '' K) := hQK.subset
      (mem_image_of_mem Q (mem_image_of_mem a hx))
    obtain ⟨y, hy, hyq⟩ := hq
    change Q (a x) ∈ b.target
    rw [← hyq]
    exact b.map_source (hKb hy)
  have hφimage : φ '' K = h '' K := by
    have hcomp : φ '' K = b.symm '' (Q '' (a '' K)) := by
      rw [image_image, image_image]
      rfl
    rw [hcomp, hQK]
    apply Subset.antisymm
    · rintro y ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      rwa [hb (hKb hx)]
    · intro x hx
      exact ⟨b x, mem_image_of_mem b hx, hb (hKb hx)⟩
  let V := a.source ∩ a ⁻¹' A
  have hV : IsOpen V := a.toOpenPartialHomeomorph.isOpen_inter_preimage hA
  have hKV : frontier K ⊆ V := by
    intro x hx
    exact ⟨hKa (hK.isClosed.frontier_subset hx), hγA (hfr.subset (mem_image_of_mem a hx))⟩
  have hVU : V ⊆ U := by
    intro x hx
    have h := (hAO hx.2).2.2
    change a.symm (a x) ∈ U at h
    rwa [ha hx.1] at h
  have hφh : EqOn φ h V := by
    intro x hx
    change b.symm (Q (a x)) = h x
    rw [hQA hx.2, he, ha hx.1]
    apply hb
    have hbs := (hAO hx.2).1.2
    change h (a.symm (a x)) ∈ b.source at hbs
    simpa only [ha hx.1] using hbs
  obtain ⟨g, -, hgout, hgV, hgK, hgpreserve, W, hW, hKW, hWs, hgW, hlocalW⟩ :=
    h.exists_pasting_of_partialDiffeomorph φ hK.isClosed hφsource hφimage hV hKV hφh
  refine ⟨g, hgout, hgK, hgpreserve, V, hV, hKV, hVU, hgV,
    W, hW, hKW, fun x hx => (hWs hx).1.1, ?_, hlocalW⟩
  rintro y ⟨x, hx, rfl⟩
  rw [hgW hx]
  exact (φ.map_source (hWs hx)).1

end DifferentialGeometry.Topology.PlanarJordan
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/SurfaceDiskReplacement.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/FiniteDiskReplacement.lean ======
section


open Set
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.PlanarJordan

open Schoenflies (Plane)

variable {E F H G M N ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  [TopologicalSpace M] [TopologicalSpace N] [T2Space M]
  [ChartedSpace H M] [ChartedSpace G N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}

theorem exists_homeomorph_smoothing_finite_disjoint_disks [Finite ι]
    (h : M ≃ₜ N)
    (a : ι → PartialDiffeomorph I 𝓘(ℝ, Plane) M Plane ∞)
    (b : ι → PartialDiffeomorph J 𝓘(ℝ, Plane) N Plane ∞)
    (K : ι → Set M) (hK : ∀ i, IsCompact (K i))
    (hdisjoint : Pairwise fun i j => Disjoint (K i) (K j))
    (hKa : ∀ i, K i ⊆ (a i).source) (hKb : ∀ i, h '' K i ⊆ (b i).source)
    (γ : ι → AddCircle (1 : ℝ) → Plane)
    (hγ : ∀ i, _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) ∞ (γ i))
    (hcoord : ∀ i, a i '' K i = closure (Schoenflies.inside (range (γ i))))
    (U : ι → Set M) (hU : ∀ i, IsOpen (U i))
    (hfrontier : ∀ i, frontier (K i) ⊆ U i)
    (hlocal : ∀ i, IsLocalDiffeomorphOn I J ∞ h (U i)) :
    ∃ g : M ≃ₜ N,
      EqOn g h (⋃ i, interior (K i))ᶜ ∧
      (∀ i, g '' K i = h '' K i) ∧
      (∀ x, IsLocalDiffeomorphAt I J ∞ h x → IsLocalDiffeomorphAt I J ∞ g x) ∧
      ∀ i, IsLocalDiffeomorphOn I J ∞ g (K i) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have step (s : Finset ι) : ∃ g : M ≃ₜ N,
      EqOn g h (⋃ i ∈ s, interior (K i))ᶜ ∧
      (∀ i, g '' K i = h '' K i) ∧
      (∀ x, IsLocalDiffeomorphAt I J ∞ h x → IsLocalDiffeomorphAt I J ∞ g x) ∧
      ∀ i ∈ s, IsLocalDiffeomorphOn I J ∞ g (K i) := by
    induction s using Finset.induction_on with
    | empty =>
        exact ⟨h, fun _ _ => rfl, fun _ => rfl, fun _ hx => hx, by simp⟩
    | @insert i s hi ih =>
        obtain ⟨g, hgeq, hgimage, hgpreserve, hgsmooth⟩ := ih
        have hgchart : g '' K i ⊆ (b i).source := by rw [hgimage]; exact hKb i
        have hgU : IsLocalDiffeomorphOn I J ∞ g (U i) :=
          fun x => hgpreserve x (hlocal i x)
        obtain ⟨g', hgeq', hgimage', hgpreserve', V, hV, hKV, hVU, hgV,
          W, hW, hKW, hWa, hWb, hgW⟩ :=
          exists_homeomorph_smoothing_disk_in_charts g (a i) (b i) (hK i) (hKa i)
            hgchart (hγ i) (hcoord i) (hU i) (hfrontier i) hgU
        refine ⟨g', ?_, ?_, fun x hx => hgpreserve' x (hgpreserve x hx), ?_⟩
        · intro x hx
          have hxi : x ∉ interior (K i) := fun hxi =>
            hx (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨Finset.mem_insert_self _ _, hxi⟩⟩)
          have hxs : x ∉ ⋃ j ∈ s, interior (K j) := by
            intro hxs
            obtain ⟨j, hjx⟩ := mem_iUnion.mp hxs
            obtain ⟨hj, hxj⟩ := mem_iUnion.mp hjx
            exact hx (mem_iUnion.mpr ⟨j, mem_iUnion.mpr
              ⟨Finset.mem_insert_of_mem hj, hxj⟩⟩)
          exact (hgeq' hxi).trans (hgeq hxs)
        · intro j
          by_cases hij : i = j
          · subst j
            exact hgimage'.trans (hgimage i)
          · have heq : EqOn g' g (K j) := by
              intro x hxj
              apply hgeq'
              intro hxi
              exact Set.disjoint_left.mp (hdisjoint hij) (interior_subset hxi) hxj
            exact (image_congr heq).trans (hgimage j)
        · intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hjs
          · exact fun x => hgW ⟨x, hKW x.property⟩
          · exact fun x => hgpreserve' x (hgsmooth j hjs x)
  obtain ⟨g, hgeq, hgimage, hgpreserve, hgsmooth⟩ := step Finset.univ
  exact ⟨g, by simpa using hgeq, hgimage, hgpreserve,
    fun i => hgsmooth i (Finset.mem_univ i)⟩

theorem exists_diffeomorph_eqOn_compl_finite_disjoint_disks [Finite ι]
    (h : M ≃ₜ N)
    (a : ι → PartialDiffeomorph I 𝓘(ℝ, Plane) M Plane ∞)
    (b : ι → PartialDiffeomorph J 𝓘(ℝ, Plane) N Plane ∞)
    (K : ι → Set M) (hK : ∀ i, IsCompact (K i))
    (hdisjoint : Pairwise fun i j => Disjoint (K i) (K j))
    (hKa : ∀ i, K i ⊆ (a i).source) (hKb : ∀ i, h '' K i ⊆ (b i).source)
    (γ : ι → AddCircle (1 : ℝ) → Plane)
    (hγ : ∀ i, _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) ∞ (γ i))
    (hcoord : ∀ i, a i '' K i = closure (Schoenflies.inside (range (γ i))))
    (U : ι → Set M) (hU : ∀ i, IsOpen (U i))
    (hfrontier : ∀ i, frontier (K i) ⊆ U i)
    (hlocal : ∀ i, IsLocalDiffeomorphOn I J ∞ h (U i))
    (houtside : IsLocalDiffeomorphOn I J ∞ h (⋃ i, K i)ᶜ) :
    ∃ D : Diffeomorph I J M N ∞,
      EqOn D h (⋃ i, interior (K i))ᶜ ∧ ∀ i, D '' K i = h '' K i := by
  obtain ⟨g, hgeq, hgimage, hgpreserve, hgsmooth⟩ :=
    exists_homeomorph_smoothing_finite_disjoint_disks h a b K hK hdisjoint hKa hKb
      γ hγ hcoord U hU hfrontier hlocal
  have hg : IsLocalDiffeomorph I J ∞ g := by
    intro x
    by_cases hx : x ∈ ⋃ i, K i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact hgsmooth i ⟨x, hi⟩
    · exact hgpreserve x (houtside ⟨x, hx⟩)
  exact ⟨hg.diffeomorphOfBijective g.bijective, hgeq, hgimage⟩

end DifferentialGeometry.Topology.PlanarJordan
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/FiniteDiskReplacement.lean ======

-- ====== begin DifferentialGeometry/Topology/Planar/TriangleSmoothCore.lean ======
section


open Set Metric
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.Planar

open Schoenflies (Plane)

theorem neg_coord_le_roundedTriangleFunction (b : AffineBasis (Fin 3) ℝ Plane)
    {ε : ℝ} (hε : 0 < ε) (i : Fin 3) (x : Plane) :
    -b.coord i x ≤ roundedTriangleFunction b ε x := by
  have h01 : Real.smoothMax ε (-b.coord 0 x) (-b.coord 1 x) ≤
      roundedTriangleFunction b ε x :=
    (le_max_left _ _).trans (Real.smoothMax.max_le hε _ _)
  fin_cases i
  · exact ((le_max_left _ _).trans (Real.smoothMax.max_le hε _ _)).trans h01
  · exact ((le_max_right _ _).trans (Real.smoothMax.max_le hε _ _)).trans h01
  · exact (le_max_right _ _).trans (Real.smoothMax.max_le hε _ _)

theorem roundedTriangleFunction_le_of_le_coord (b : AffineBasis (Fin 3) ℝ Plane)
    {ε m : ℝ} (hε : 0 < ε) {x : Plane} (hx : ∀ i, m ≤ b.coord i x) :
    roundedTriangleFunction b ε x ≤ -m + 2 * ε := by
  have h01 : Real.smoothMax ε (-b.coord 0 x) (-b.coord 1 x) ≤ -m + ε :=
    (Real.smoothMax.le_max_add hε _ _).trans
      (add_le_add (max_le (neg_le_neg (hx 0)) (neg_le_neg (hx 1))) (le_refl ε))
  have h2 : -b.coord 2 x ≤ -m + ε := by linarith [hx 2]
  have h := (Real.smoothMax.le_max_add hε
    (Real.smoothMax ε (-b.coord 0 x) (-b.coord 1 x)) (-b.coord 2 x)).trans
      (add_le_add (max_le h01 h2) (le_refl ε))
  change Real.smoothMax ε (Real.smoothMax ε (-b.coord 0 x) (-b.coord 1 x))
    (-b.coord 2 x) ≤ -m + 2 * ε
  linarith

theorem exists_diffeomorph_closedBall_subset_triangle
    (b : AffineBasis (Fin 3) ℝ Plane) {K : Set Plane}
    (hK : IsCompact K) (hKt : K ⊆ interior (convexHull ℝ (range b))) :
    ∃ D : Plane ≃ₘ[ℝ] Plane,
      K ⊆ D '' ball 0 1 ∧ D '' closedBall 0 1 ⊆ interior (convexHull ℝ (range b)) := by
  have hpos (x : Plane) (hx : x ∈ K) (i : Fin 3) : 0 < b.coord i x := by
    have h := hKt hx
    rw [b.interior_convexHull] at h
    exact h i
  have hi (i : Fin 3) : ∃ δ > 0, ∀ x ∈ K, δ < b.coord i x := by
    obtain ⟨δ, hδ, hb⟩ := DifferentialGeometry.Topology.exists_pos_lt_norm_of_isCompact hK
      (b.coord i).continuous_of_finiteDimensional.continuousOn
      (fun x hx => (hpos x hx i).ne')
    exact ⟨δ, hδ, fun x hx => by
      simpa only [Real.norm_eq_abs, abs_of_pos (hpos x hx i)] using hb x hx⟩
  choose δ hδ hb using hi
  let m := min (1 / 12 : ℝ) (min (δ 0) (min (δ 1) (δ 2)))
  have hm : 0 < m := lt_min (by norm_num) (lt_min (hδ 0) (lt_min (hδ 1) (hδ 2)))
  have hm12 : m ≤ 1 / 12 := min_le_left _ _
  have hmi (i : Fin 3) : m ≤ δ i := by
    fin_cases i
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let ε := m / 8
  have hε : 0 < ε := div_pos hm (by norm_num)
  let f := fun x => roundedTriangleFunction b ε x + m / 2
  have hsub : {x | f x ≤ 0} ⊆ interior (convexHull ℝ (range b)) := by
    intro x hx
    rw [b.interior_convexHull]
    intro i
    have hc := neg_coord_le_roundedTriangleFunction b hε i x
    change roundedTriangleFunction b ε x + m / 2 ≤ 0 at hx
    linarith
  let c := Finset.univ.centroid ℝ b
  have hc (i : Fin 3) : b.coord i c = 1 / 3 := by
    change b.coord i (Finset.univ.centroid ℝ b) = _
    rw [b.coord_apply_centroid (Finset.mem_univ i)]
    norm_num
  have hneg : f c < 0 := by
    have h := roundedTriangleFunction_le_of_le_coord b hε (fun i => (hc i).ge)
    change roundedTriangleFunction b ε c + m / 2 < 0
    dsimp [ε] at h
    linarith
  have hbounded := ((finite_range b).isCompact_convexHull ℝ).isBounded.subset
    (hsub.trans interior_subset)
  obtain ⟨D, -, -, hclosed, hopen, -⟩ := Diffeomorph.exists_diffeomorph_convex_sublevel
    ((convexOn_roundedTriangleFunction b hε).add (convexOn_const (m / 2) convex_univ))
    ((contDiff_roundedTriangleFunction b ε).add contDiff_const) hbounded hneg
  refine ⟨D, ?_, ?_⟩
  · rw [hopen]
    intro x hx
    have h := roundedTriangleFunction_le_of_le_coord b hε
      (fun i => (hmi i).trans (hb i x hx).le)
    change roundedTriangleFunction b ε x + m / 2 < 0
    dsimp [ε] at h
    linarith
  · rw [hclosed]
    exact hsub

theorem exists_smooth_jordan_disk_subset_triangle
    (b : AffineBasis (Fin 3) ℝ Plane) {K : Set Plane}
    (hK : IsCompact K) (hKt : K ⊆ interior (convexHull ℝ (range b))) :
    ∃ γ : AddCircle (1 : ℝ) → Plane,
      Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) ∞ γ ∧
      K ⊆ Schoenflies.inside (range γ) ∧
      closure (Schoenflies.inside (range γ)) ⊆ interior (convexHull ℝ (range b)) := by
  obtain ⟨D, hKD, hDt⟩ := exists_diffeomorph_closedBall_subset_triangle b hK hKt
  obtain ⟨γ, hγ, hrange⟩ := exists_isSmoothEmbedding_addCircle_range_eq_sphere
    (E := Plane) (by simp) 0 zero_lt_one
  refine ⟨D ∘ γ, hγ.diffeomorph_comp D, ?_, ?_⟩
  · rw [range_comp, hrange]
    have h := PlanarJordan.image_ball_eq_inside_image_sphere D.toHomeomorph 0 zero_lt_one
    simp only [Diffeomorph.coe_toHomeomorph] at h
    rw [← h]
    exact hKD
  · rw [range_comp, hrange]
    have h := PlanarJordan.image_closedBall_eq_closure_inside_image_sphere
      D.toHomeomorph 0 zero_lt_one
    simp only [Diffeomorph.coe_toHomeomorph] at h
    rw [← h]
    exact hDt

theorem exists_smooth_jordan_core_triangle
    (b : AffineBasis (Fin 3) ℝ Plane) {U : Set Plane}
    (hU : IsOpen U) (hboundary : frontier (convexHull ℝ (range b)) ⊆ U) :
    ∃ γ : AddCircle (1 : ℝ) → Plane,
      Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) ∞ γ ∧
      closure (Schoenflies.inside (range γ)) ⊆ interior (convexHull ℝ (range b)) ∧
      convexHull ℝ (range b) \ Schoenflies.inside (range γ) ⊆ U := by
  have hC : IsCompact (convexHull ℝ (range b)) := (finite_range b).isCompact_convexHull ℝ
  have hK : IsCompact (convexHull ℝ (range b) \ U) := hC.diff hU
  have hKt : convexHull ℝ (range b) \ U ⊆ interior (convexHull ℝ (range b)) := by
    intro x hx
    by_contra hint
    exact hx.2 (hboundary ⟨subset_closure hx.1, hint⟩)
  obtain ⟨γ, hγ, hinside, hclosed⟩ := exists_smooth_jordan_disk_subset_triangle b hK hKt
  refine ⟨γ, hγ, hclosed, ?_⟩
  intro x hx
  by_contra hxU
  exact hx.2 (hinside ⟨hx.1, hxU⟩)

end DifferentialGeometry.Topology.Planar
end
-- ====== end DifferentialGeometry/Topology/Planar/TriangleSmoothCore.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SurfaceTriangleReplacement.lean ======
section


open Set
open scoped ContDiff Manifold

namespace Homeomorph

open Schoenflies (Plane)
open DifferentialGeometry.Topology.PlanarJordan

variable {E F H G M N ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [ChartedSpace H M] [ChartedSpace G N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}

theorem exists_diffeomorph_of_smooth_triangle_boundaries [Finite ι]
    (h : M ≃ₜ N) (a : PartialDiffeomorph I 𝓘(ℝ, Plane) M Plane ∞)
    (b : ι → PartialDiffeomorph J 𝓘(ℝ, Plane) N Plane ∞)
    (t : ι → AffineBasis (Fin 3) ℝ Plane)
    (hta : ∀ i, convexHull ℝ (range (t i)) ⊆ a.target)
    (htb : ∀ i, h '' (a.symm '' convexHull ℝ (range (t i))) ⊆ (b i).source)
    (hdisjoint : Pairwise fun i j => Disjoint
      (interior (convexHull ℝ (range (t i)))) (interior (convexHull ℝ (range (t j)))))
    {U : Set M} (hU : IsOpen U) (hlocal : IsLocalDiffeomorphOn I J ∞ h U)
    (hboundary : ∀ i, a.symm '' frontier (convexHull ℝ (range (t i))) ⊆ U)
    (houtside : IsLocalDiffeomorphOn I J ∞ h
      (⋃ i, a.symm '' convexHull ℝ (range (t i)))ᶜ) :
    ∃ D : Diffeomorph I J M N ∞,
      EqOn D h (⋃ i, a.symm '' interior (convexHull ℝ (range (t i))))ᶜ := by
  classical
  let C (i : ι) := convexHull ℝ (range (t i))
  have hC (i : ι) : IsCompact (C i) := (finite_range (t i)).isCompact_convexHull ℝ
  let W := a.target ∩ a.symm ⁻¹' U
  have hW : IsOpen W := a.toOpenPartialHomeomorph.isOpen_inter_preimage_symm hU
  have hCW (i : ι) : frontier (C i) ⊆ W := fun x hx =>
    ⟨hta i ((hC i).isClosed.frontier_subset hx), hboundary i ⟨x, hx, rfl⟩⟩
  have hcores (i : ι) :=
    DifferentialGeometry.Topology.Planar.exists_smooth_jordan_core_triangle (t i) hW (hCW i)
  choose γ hγ hQsub hrest using hcores
  let Q (i : ι) := closure (Schoenflies.inside (range (γ i)))
  let K (i : ι) := a.symm '' Q i
  have hQt (i : ι) : Q i ⊆ a.target := (hQsub i).trans (interior_subset.trans (hta i))
  have hQ (i : ι) : IsCompact (Q i) :=
    (hC i).of_isClosed_subset isClosed_closure ((hQsub i).trans interior_subset)
  have hK (i : ι) : IsCompact (K i) := (hQ i).image_of_continuousOn
    (a.symm.toOpenPartialHomeomorph.continuousOn.mono (hQt i))
  have hKa (i : ι) : K i ⊆ a.source := by
    rintro _ ⟨x, hx, rfl⟩
    exact a.map_target (hQt i hx)
  have hKCi (i : ι) : K i ⊆ a.symm '' interior (C i) := image_mono (hQsub i)
  have hKC (i : ι) : K i ⊆ a.symm '' C i := (hKCi i).trans (image_mono interior_subset)
  have hKb (i : ι) : h '' K i ⊆ (b i).source := (image_mono (hKC i)).trans (htb i)
  have haright (v : Plane) (hv : v ∈ a.target) : a (a.symm v) = v := a.right_inv hv
  have hcoord (i : ι) : a '' K i = Q i := by
    ext z
    constructor
    · rintro ⟨x, ⟨v, hv, rfl⟩, rfl⟩
      rw [haright v (hQt i hv)]
      exact hv
    · intro hz
      exact ⟨a.symm z, ⟨z, hz, rfl⟩, haright z (hQt i hz)⟩
  have hdis : Pairwise fun i j => Disjoint (K i) (K j) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro x ⟨v, hv, hvx⟩ ⟨w, hw, hwx⟩
    have hvw : v = w := a.symm.toOpenPartialHomeomorph.injOn
      (hQt i hv) (hQt j hw) (hvx.trans hwx.symm)
    exact disjoint_left.mp (hdisjoint hij) (hQsub i hv) (hvw.symm ▸ hQsub j hw)
  have hJ (i : ι) : Schoenflies.IsJordanCurve (range (γ i)) :=
    isJordanCurve_range_of_isEmbedding_addCircle one_ne_zero (hγ i).isEmbedding
  have hfront (i : ι) : frontier (K i) = a.symm '' range (γ i) := by
    change frontier (a.symm.toOpenPartialHomeomorph '' Q i) =
      a.symm.toOpenPartialHomeomorph '' range (γ i)
    rw [← a.symm.toOpenPartialHomeomorph.image_frontier_of_isCompact (hQ i) (hQt i)]
    rw [show frontier (Q i) = range (γ i) from frontier_closure_inside (hJ i)]
  have hγQ (i : ι) : range (γ i) ⊆ Q i := by
    rw [← frontier_closure_inside (hJ i)]
    exact isClosed_closure.frontier_subset
  have hKU (i : ι) : frontier (K i) ⊆ U := by
    rw [hfront i]
    rintro _ ⟨v, hv, rfl⟩
    have hvC : v ∈ C i := interior_subset (hQsub i (hγQ i hv))
    exact (hrest i ⟨hvC, fun hvIn => Schoenflies.inside_subset_compl hvIn hv⟩).2
  have houtK : IsLocalDiffeomorphOn I J ∞ h (⋃ i, K i)ᶜ := by
    intro x
    by_cases hx : (x : M) ∈ ⋃ i, a.symm '' C i
    · obtain ⟨i, v, hvC, hvx⟩ := mem_iUnion.mp hx
      have hvIn : v ∉ Schoenflies.inside (range (γ i)) := by
        intro hvIn
        exact x.property (mem_iUnion.mpr ⟨i, v, subset_closure hvIn, hvx⟩)
      exact hlocal ⟨x, hvx ▸ (hrest i ⟨hvC, hvIn⟩).2⟩
    · exact houtside ⟨x, hx⟩
  obtain ⟨D, hD, -⟩ := exists_diffeomorph_eqOn_compl_finite_disjoint_disks h
    (fun _ => a) b K hK hdis hKa hKb γ hγ hcoord (fun _ => U)
    (fun _ => hU) hKU (fun _ => hlocal) houtK
  refine ⟨D, fun x hx => hD ?_⟩
  intro hxK
  obtain ⟨i, hi⟩ := mem_iUnion.mp hxK
  exact hx (mem_iUnion.mpr ⟨i, hKCi i (interior_subset hi)⟩)

end Homeomorph
end
-- ====== end DifferentialGeometry/Topology/Manifold/SurfaceTriangleReplacement.lean ======
