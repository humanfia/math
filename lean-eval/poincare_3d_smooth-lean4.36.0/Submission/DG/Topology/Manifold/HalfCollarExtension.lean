-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/HalfClosedIntervalLocalDiffeomorph.lean, DifferentialGeometry/Topology/Manifold/ProductBoundaryExtension.lean, DifferentialGeometry/Topology/Manifold/HalfClosedIntervalExtension.lean, DifferentialGeometry/Topology/Manifold/CompactProductBoundaryExtension.lean, DifferentialGeometry/Topology/Manifold/HalfCollarExtension.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Manifold.HalfClosedInterval
import Submission.DG.Topology.Manifold.ImmersionDifferential
import Submission.DG.Topology.Manifold.InverseFunction
import Submission.DG.Topology.Manifold.HalfSpaceExtension
import Submission.DG.Topology.Manifold.PartialDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Order.ProjIcc
import Submission.DG.Topology.Manifold.SmoothExtension
import Submission.DG.Topology.Manifold.CompactBicollar

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/HalfClosedIntervalLocalDiffeomorph.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

variable {F HS S E HM M : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace HS] {J : ModelWithCorners ℝ F HS} [J.Boundaryless]
  [TopologicalSpace S] [ChartedSpace HS S] [IsManifold J ∞ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]

theorem isLocalDiffeomorphAt_of_eqOn_halfClosedInterval
    {r w : ℝ} (hr : 0 < r) (hrw : r < w)
    (c : S × Ico (0 : ℝ) w → M) (Φ : S × ℝ → M)
    {U : Set (S × ℝ)} (hU : IsOpen U) (hzero : ∀ s, (s, (0 : ℝ)) ∈ U)
    (hΦ : ContMDiffOn (J.prod 𝓘(ℝ)) I ∞ Φ U)
    (heq : ∀ (s : S) (t : ℝ) (ht : t ∈ Icc 0 r),
      Φ (s, t) = c (s, ⟨t, ht.1, ht.2.trans_lt hrw⟩))
    (hc : letI := halfClosedIntervalChartedSpace (hr.trans hrw)
      ∀ s, Function.Bijective (mfderiv (J.prod (𝓡∂ 1)) I c
        (s, ⟨0, le_rfl, hr.trans hrw⟩))) :
    ∀ s, IsLocalDiffeomorphAt (J.prod 𝓘(ℝ)) I ∞ Φ (s, 0) := by
  let := halfClosedIntervalChartedSpace (hr.trans hrw)
  let e : S × Ico (0 : ℝ) w → S × ℝ := Prod.map id Subtype.val
  have hs : Manifold.IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ) ∞
      (Subtype.val : Ico (0 : ℝ) w → ℝ) :=
    isSmoothEmbedding_halfClosedInterval_inclusion (hr.trans hrw)
  have he : ContMDiff (J.prod (𝓡∂ 1)) (J.prod 𝓘(ℝ)) ∞ e :=
    contMDiff_id.prodMap hs.contMDiff
  intro s
  let x : S × Ico (0 : ℝ) w := (s, ⟨0, le_rfl, hr.trans hrw⟩)
  have hBe : Function.Bijective (mfderiv (J.prod (𝓡∂ 1)) (J.prod 𝓘(ℝ)) e x) := by
    have hBs : Function.Bijective (mfderiv (𝓡∂ 1) 𝓘(ℝ)
        (Subtype.val : Ico (0 : ℝ) w → ℝ) x.2) :=
      bijective_mfderiv_of_isImmersionAt (𝓡∂ 1) 𝓘(ℝ) Subtype.val x.2
        (hs.isImmersion.isImmersionAt x.2) (by simp)
    rw [mfderiv_prodMap mdifferentiableAt_id (hs.contMDiff.mdifferentiable (by simp) _),
      mfderiv_id]
    exact Function.bijective_id.prodMap hBs
  have hnear : Φ ∘ e =ᶠ[𝓝 x] c := by
    have hstrip : {q : S × Ico (0 : ℝ) w | q.2.val < r} ∈ 𝓝 x :=
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const).mem_nhds hr
    filter_upwards [hstrip] with q hq
    exact heq q.1 q.2.val ⟨q.2.property.1, hq.le⟩
  have hΦx : MDifferentiableAt (J.prod 𝓘(ℝ)) I Φ (e x) :=
    (hΦ.contMDiffAt (hU.mem_nhds (hzero s))).mdifferentiableAt (by simp)
  have hD := hnear.mfderiv_eq (I := J.prod (𝓡∂ 1)) (I' := I)
  rw [mfderiv_comp x hΦx (he.mdifferentiable (by simp) x)] at hD
  have hBcomp : Function.Bijective
      ((mfderiv (J.prod 𝓘(ℝ)) I Φ (e x)) ∘
        (mfderiv (J.prod (𝓡∂ 1)) (J.prod 𝓘(ℝ)) e x)) := by
    change Function.Bijective ((mfderiv (J.prod 𝓘(ℝ)) I Φ (e x)).comp
      (mfderiv (J.prod (𝓡∂ 1)) (J.prod 𝓘(ℝ)) e x))
    rw [hD]
    exact hc s
  have hB : Function.Bijective (mfderiv (J.prod 𝓘(ℝ)) I Φ (s, 0)) :=
    (Function.Bijective.of_comp_iff _ hBe).mp hBcomp
  let L : (F × ℝ) →L[ℝ] E := mfderiv (J.prod 𝓘(ℝ)) I Φ (s, 0)
  let A : (F × ℝ) ≃L[ℝ] E :=
    (LinearEquiv.ofBijective L.toLinearMap hB).toContinuousLinearEquiv
  exact DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
    hU (hzero s) hΦ ⟨A, rfl⟩

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/HalfClosedIntervalLocalDiffeomorph.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/ProductBoundaryExtension.lean ======
section


set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

variable {F HS S E HM M : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace HS] {J : ModelWithCorners ℝ F HS} [J.Boundaryless]
  [TopologicalSpace S] [ChartedSpace HS S] [IsManifold J ∞ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]

theorem exists_contMDiffOn_extension_across_product_boundary
    {f : S × ℝ → M} {U : Set (S × ℝ)} {p : S}
    (hU : IsOpen U) (hp : (p, (0 : ℝ)) ∈ U)
    (hf : ContMDiffOn (J.prod 𝓘(ℝ)) I ∞ f (U ∩ (univ ×ˢ Ici (0 : ℝ)))) :
    ∃ V : Set (S × ℝ), IsOpen V ∧ (p, (0 : ℝ)) ∈ V ∧ V ⊆ U ∧
      ∃ g : S × ℝ → M, ContMDiffOn (J.prod 𝓘(ℝ)) I ∞ g V ∧
        EqOn g f (V ∩ (univ ×ˢ Ici (0 : ℝ))) := by
  let e := PartialDiffeomorph.extendedChart (I := J) p
  let φ := PartialDiffeomorph.prod e (Diffeomorph.refl 𝓘(ℝ) ℝ ∞).toPartialDiffeomorph
  have hps : (p, (0 : ℝ)) ∈ φ.source := by
    exact ⟨mem_extChartAt_source p, mem_univ _⟩
  let A := φ.target ∩ φ.invFun ⁻¹' U
  have hA : IsOpen A := φ.toOpenPartialHomeomorph.isOpen_inter_preimage_symm hU
  have hpA : (e p, (0 : ℝ)) ∈ A := by
    refine ⟨φ.map_source hps, ?_⟩
    change φ.invFun (φ (p, 0)) ∈ U
    rw [φ.left_inv' hps]
    exact hp
  have hφi : ContMDiffOn 𝓘(ℝ, F × ℝ) (J.prod 𝓘(ℝ)) ∞ φ.invFun φ.target := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact φ.contMDiffOn_invFun
  have hφ : ContMDiffOn (J.prod 𝓘(ℝ)) 𝓘(ℝ, F × ℝ) ∞ φ φ.source := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact φ.contMDiffOn_toFun
  have hfc : ContMDiffOn 𝓘(ℝ, F × ℝ) I ∞ (f ∘ φ.invFun)
      (A ∩ (univ ×ˢ Ici (0 : ℝ))) := by
    apply hf.comp (hφi.mono (fun _ (hx : _ ∈ A ∩ (univ ×ˢ Ici (0 : ℝ))) => hx.1.1))
    intro x hx
    exact ⟨hx.1.2, hx.2⟩
  obtain ⟨W, hW, hpW, hWA, g, hg, heq⟩ :=
    exists_contMDiffOn_extension_across_halfSpace_boundary hA hpA hfc
  let V := φ.source ∩ φ ⁻¹' W
  have hV : IsOpen V := φ.toOpenPartialHomeomorph.isOpen_inter_preimage hW
  have hpV : (p, (0 : ℝ)) ∈ V := ⟨hps, hpW⟩
  have hVU : V ⊆ U := by
    intro x hx
    have hxU := (hWA hx.2).2
    change φ.invFun (φ x) ∈ U at hxU
    rwa [φ.left_inv' hx.1] at hxU
  refine ⟨V, hV, hpV, hVU, g ∘ φ, ?_, ?_⟩
  · exact hg.comp (hφ.mono inter_subset_left) (fun _ hx => hx.2)
  · intro x hx
    change g (φ x) = f x
    rw [heq ⟨hx.1.2, hx.2⟩]
    change f (φ.invFun (φ x)) = f x
    rw [φ.left_inv' hx.1.1]

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/ProductBoundaryExtension.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/HalfClosedIntervalExtension.lean ======
section


set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

private def clampToIco {a b r : ℝ} (har : a ≤ r) (hrb : r < b) (t : ℝ) : Ico a b :=
  ⟨(projIcc a r har t).val, (projIcc a r har t).property.1,
    (projIcc a r har t).property.2.trans_lt hrb⟩

private theorem continuous_clampToIco {a b r : ℝ} (har : a ≤ r) (hrb : r < b) :
    Continuous (clampToIco har hrb) := by
  exact (continuous_subtype_val.comp continuous_projIcc).subtype_mk _

private theorem clampToIco_val_of_mem {a b r t : ℝ} (har : a ≤ r) (hrb : r < b)
    (ht : t ∈ Icc a r) : (clampToIco har hrb t).val = t :=
  congrArg Subtype.val (projIcc_of_mem (h := har) ht)

private theorem contMDiffOn_clampToIco {a b r : ℝ} (har : a ≤ r) (hrb : r < b)
    (n : ℕ∞ω) :
    letI := halfClosedIntervalChartedSpace (har.trans_lt hrb)
    ContMDiffOn 𝓘(ℝ) (𝓡∂ 1) n (clampToIco har hrb) (Icc a r) := by
  let := halfClosedIntervalChartedSpace (har.trans_lt hrb)
  intro t ht
  rw [contMDiffWithinAt_iff_target]
  refine ⟨(continuous_clampToIco har hrb).continuousWithinAt, ?_⟩
  let L : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm
  have hL : ContMDiff 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) n
      (fun z : ℝ => L (z - a)) :=
    L.toContinuousLinearMap.contMDiff.comp (contMDiff_id.sub contMDiff_const)
  apply hL.contMDiffAt.contMDiffWithinAt.congr_of_mem ?_ ht
  intro z hz
  ext j
  fin_cases j
  change (extChartAt (𝓡∂ 1) (clampToIco har hrb t) (clampToIco har hrb z)) 0 = _
  rw [halfClosedInterval_extChartAt_apply, clampToIco_val_of_mem har hrb hz]
  simp [L]

variable {F HS S E HM M : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace HS] {J : ModelWithCorners ℝ F HS}
  [TopologicalSpace S] [ChartedSpace HS S]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM}
  [TopologicalSpace M] [ChartedSpace HM M] {n : ℕ∞ω}

theorem exists_contMDiffOn_extension_prod_Icc {a b r : ℝ} (har : a ≤ r) (hrb : r < b)
    (c : S × Ico a b → M)
    (hc : letI := halfClosedIntervalChartedSpace (har.trans_lt hrb)
      ContMDiff (J.prod (𝓡∂ 1)) I n c) :
    ∃ g : C(S × ℝ, M), ContMDiffOn (J.prod 𝓘(ℝ)) I n g (univ ×ˢ Icc a r) ∧
      ∀ (s : S) (t : ℝ) (ht : t ∈ Icc a r),
        g (s, t) = c (s, ⟨t, ht.1, ht.2.trans_lt hrb⟩) := by
  let := halfClosedIntervalChartedSpace (har.trans_lt hrb)
  let κ := clampToIco har hrb
  let g : C(S × ℝ, M) := ⟨fun p => c (p.1, κ p.2),
    hc.continuous.comp (continuous_fst.prodMk
      ((continuous_clampToIco har hrb).comp continuous_snd))⟩
  have hκ : ContMDiffOn (J.prod 𝓘(ℝ)) (𝓡∂ 1) n
      (fun p : S × ℝ => κ p.2) (univ ×ˢ Icc a r) :=
    (contMDiffOn_clampToIco har hrb n).comp contMDiffOn_snd (fun _ hp => hp.2)
  refine ⟨g, hc.comp_contMDiffOn (contMDiffOn_fst.prodMk hκ), ?_⟩
  intro s t ht
  change c (s, clampToIco har hrb t) = c (s, ⟨t, ht.1, ht.2.trans_lt hrb⟩)
  exact congrArg (fun q : Ico a b => c (s, q))
    (Subtype.ext (clampToIco_val_of_mem har hrb ht))

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/HalfClosedIntervalExtension.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/CompactProductBoundaryExtension.lean ======
section


set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

variable {F HS S E HM M : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace HS] {J : ModelWithCorners ℝ F HS} [J.Boundaryless]
  [TopologicalSpace S] [ChartedSpace HS S] [IsManifold J ∞ S]
  [T2Space S] [CompactSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]

theorem exists_contMDiffOn_extension_prod_Ico {r w : ℝ}
    (hr : 0 ≤ r) (hrw : r < w) (c : S × Ico (0 : ℝ) w → M)
    (hc : letI := Manifold.halfClosedIntervalChartedSpace (hr.trans_lt hrw)
      ContMDiff (J.prod (𝓡∂ 1)) I ∞ c) :
    ∃ Φ : C(S × ℝ, M), ∃ N : Set (S × ℝ), IsOpen N ∧
      (univ ×ˢ Icc (0 : ℝ) r) ⊆ N ∧ ContMDiffOn (J.prod 𝓘(ℝ)) I ∞ Φ N ∧
      ∀ (s : S) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) r),
        Φ (s, t) = c (s, ⟨t, ht.1, ht.2.trans_lt hrw⟩) := by
  let a := (r + w) / 2
  have hra : r < a := by dsimp only [a]; linarith
  have ha : 0 < a := hr.trans_lt hra
  have haw : a < w := by dsimp only [a]; linarith
  obtain ⟨g, hg, hgc⟩ := Manifold.exists_contMDiffOn_extension_prod_Icc ha.le haw c hc
  let K : Set (S × ℝ) := univ ×ˢ Icc (0 : ℝ) r
  have hK : IsCompact K := isCompact_univ.prod isCompact_Icc
  have hloc : ∀ x ∈ K, ∃ U : S × ℝ → M, ∃ V : Set (S × ℝ),
      IsOpen V ∧ x ∈ V ∧ ContMDiffOn (J.prod 𝓘(ℝ)) I ∞ U V ∧ EqOn U g (K ∩ V) := by
    intro x hx
    by_cases ht : x.2 = 0
    · let A : Set (S × ℝ) := univ ×ˢ Iio a
      have hA : IsOpen A := isOpen_univ.prod isOpen_Iio
      have hxA : (x.1, (0 : ℝ)) ∈ A := ⟨mem_univ _, ha⟩
      have hgA : ContMDiffOn (J.prod 𝓘(ℝ)) I ∞ g
          (A ∩ (univ ×ˢ Ici (0 : ℝ))) :=
        hg.mono (fun y hy => ⟨mem_univ _, hy.2.2, hy.1.2.le⟩)
      obtain ⟨V, hV, hxV, _, U, hU, heq⟩ :=
        exists_contMDiffOn_extension_across_product_boundary hA hxA hgA
      refine ⟨U, V, hV, ?_, hU, ?_⟩
      · exact (show x = (x.1, (0 : ℝ)) from Prod.ext rfl ht).symm ▸ hxV
      · intro y hy
        exact heq ⟨hy.2, mem_univ _, hy.1.2.1⟩
    · have htpos : 0 < x.2 := lt_of_le_of_ne hx.2.1 (Ne.symm ht)
      let V : Set (S × ℝ) := univ ×ˢ Ioo (0 : ℝ) a
      refine ⟨g, V, isOpen_univ.prod isOpen_Ioo,
        ⟨mem_univ _, htpos, hx.2.2.trans_lt hra⟩,
        hg.mono (fun y hy => ⟨mem_univ _, hy.2.1.le, hy.2.2.le⟩), ?_⟩
      exact fun _ _ => rfl
  obtain ⟨Φ, hΦ, hΦg, N, hN, hKN, hΦN⟩ :=
    exists_contMDiffOn_eqOn_of_locally_extendable (J := J.prod 𝓘(ℝ)) (I := I)
      (n := ⊤) g.continuous hK hloc
  refine ⟨⟨Φ, hΦ⟩, N, hN, hKN, hΦN, ?_⟩
  intro s t ht
  exact (hΦg ⟨mem_univ _, ht⟩).trans (hgc s t ⟨ht.1, ht.2.trans hra.le⟩)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/CompactProductBoundaryExtension.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/HalfCollarExtension.lean ======
section


set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

variable {F HS S E HM M : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace HS] {J : ModelWithCorners ℝ F HS} [J.Boundaryless]
  [TopologicalSpace S] [ChartedSpace HS S] [IsManifold J ∞ S]
  [T2Space S] [CompactSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M] [T2Space M]

theorem exists_smoothTwoSidedCollar_of_halfClosedInterval
    {w : ℝ} (hw : 0 < w) (c : S × Ico (0 : ℝ) w → M)
    (hc : letI := Manifold.halfClosedIntervalChartedSpace hw
      ContMDiff (J.prod (𝓡∂ 1)) I ∞ c)
    (hinj : Function.Injective (fun s => c (s, ⟨0, le_rfl, hw⟩)))
    (hderiv : letI := Manifold.halfClosedIntervalChartedSpace hw
      ∀ s, Function.Bijective (mfderiv (J.prod (𝓡∂ 1)) I c (s, ⟨0, le_rfl, hw⟩))) :
    ∃ d : SmoothTwoSidedCollar J I (fun s => c (s, ⟨0, le_rfl, hw⟩)),
      ∃ hwidth : d.radius ≤ w, ∀ p (hp : 0 ≤ p.2.val),
        d.toFun p = c (p.1, ⟨p.2.val, hp, p.2.property.2.trans_le hwidth⟩) := by
  let r := w / 2
  have hr : 0 < r := half_pos hw
  have hrw : r < w := half_lt_self hw
  obtain ⟨Φ, N, hN, hKN, hΦ, heq⟩ :=
    exists_contMDiffOn_extension_prod_Ico hr.le hrw c hc
  have hzero : ∀ s, (s, (0 : ℝ)) ∈ N :=
    fun s => hKN ⟨mem_univ s, le_rfl, hr.le⟩
  have hloc := Manifold.isLocalDiffeomorphAt_of_eqOn_halfClosedInterval
    hr hrw c Φ hN hzero hΦ heq hderiv
  obtain ⟨d, hdr, hd⟩ := exists_smoothTwoSidedCollar_eq_of_localDiffeomorphAt_zero
    hinj Φ Φ.continuous (fun s => heq s 0 ⟨le_rfl, hr.le⟩) hloc r hr
  refine ⟨d, hdr.trans hrw.le, ?_⟩
  intro p hp
  exact (hd p).trans (heq p.1 p.2.val ⟨hp, p.2.property.2.le.trans hdr⟩)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/HalfCollarExtension.lean ======
