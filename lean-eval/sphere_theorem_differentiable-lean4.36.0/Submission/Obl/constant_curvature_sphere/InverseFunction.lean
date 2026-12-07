import Mathlib

open Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.constant_curvature_sphere

section Euclidean

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The inverse function theorem supplies a smooth local diffeomorphism on an open set. -/
theorem isLocalDiffeomorphAt_of_contDiffOn {f : E → F} {u : Set E} {x : E}
    (hu : IsOpen u) (hx : x ∈ u) (hf : ContDiffOn ℝ ∞ f u)
    (hd : (fderiv ℝ f x).IsInvertible) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x := by
  let v := u ∩ {y | (fderiv ℝ f y).IsInvertible}
  have hv : IsOpen v := (hf.continuousOn_fderiv_of_isOpen hu (by simp)).isOpen_inter_preimage
    hu ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have hxv : x ∈ v := ⟨hx, hd⟩
  have hfx : ContDiffAt ℝ ∞ f x := (hf x hx).contDiffAt (hu.mem_nhds hx)
  obtain ⟨d, hd⟩ := hd
  have hfd : HasFDerivAt f (d : E →L[ℝ] F) x := by
    rw [hd]
    exact (hfx.differentiableAt (by simp)).hasFDerivAt
  let e := (hfx.toOpenPartialHomeomorph f hfd (by simp)).restr v
  have hes : e.source ⊆ v := by
    intro y hy
    exact hv.interior_eq ▸ hy.2
  have heq : (e : E → F) = f := rfl
  have hxe : x ∈ e.source := by
    exact ⟨hfx.mem_toOpenPartialHomeomorph_source hfd (by simp), (by rwa [hv.interior_eq])⟩
  let φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) E F ∞ :=
    { e with
      contMDiffOn_toFun := by
        intro y hy
        have hyu : y ∈ u := (hes hy).1
        exact ((hf y hyu).contDiffAt (hu.mem_nhds hyu)).contMDiffAt.contMDiffWithinAt
      contMDiffOn_invFun := by
        intro y hy
        have hyv := hes (e.map_target hy)
        have hfc : ContDiffAt ℝ ∞ f (e.symm y) :=
          (hf _ hyv.1).contDiffAt (hu.mem_nhds hyv.1)
        obtain ⟨d', hd'⟩ := hyv.2
        have hfd' : HasFDerivAt e (d' : E →L[ℝ] F) (e.symm y) := by
          rw [heq, hd']
          exact (hfc.differentiableAt (by simp)).hasFDerivAt
        exact (e.contDiffAt_symm hy hfd' hfc).contMDiffAt.contMDiffWithinAt }
  exact ⟨φ, hxe, fun _ _ ↦ rfl⟩

end Euclidean

section Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace K N]

/-- Restrict a partial diffeomorphism to an open subset of its source. -/
noncomputable def restrictPartialDiffeomorph (φ : PartialDiffeomorph I J M N ∞)
    (u : Set M) : PartialDiffeomorph I J M N ∞ :=
  { φ.toOpenPartialHomeomorph.restr u with
    contMDiffOn_toFun := φ.contMDiffOn_toFun.mono inter_subset_left
    contMDiffOn_invFun := φ.contMDiffOn_invFun.mono inter_subset_left }

/-- Being a local diffeomorphism depends only on the germ of a function. -/
theorem isLocalDiffeomorphAt_congr {f g : M → N} {x : M}
    (hf : IsLocalDiffeomorphAt I J ∞ f x) (he : f =ᶠ[𝓝 x] g) :
    IsLocalDiffeomorphAt I J ∞ g x := by
  obtain ⟨φ, hxφ, heφ⟩ := hf
  obtain ⟨u, hu, huo, hxu⟩ := mem_nhds_iff.mp he
  refine ⟨restrictPartialDiffeomorph φ u, ?_, ?_⟩
  · exact ⟨hxφ, by rwa [huo.interior_eq]⟩
  · intro y hy
    exact (hu (huo.interior_eq ▸ hy.2)).symm.trans (heφ hy.1)

variable [I.Boundaryless] [IsManifold I ∞ M]

/-- A boundaryless extended chart is a smooth partial diffeomorphism. -/
noncomputable def extChartPartialDiffeomorph (x : M) :
    PartialDiffeomorph I 𝓘(ℝ, E) M E ∞ where
  toPartialEquiv := extChartAt I x
  open_source := isOpen_extChartAt_source x
  open_target := isOpen_extChartAt_target x
  contMDiffOn_toFun := by
    simpa only [extChartAt_source] using (contMDiffOn_extChartAt (I := I) (x := x) (n := ∞))
  contMDiffOn_invFun := contMDiffOn_extChartAt_symm x

variable [J.Boundaryless] [IsManifold J ∞ N] [CompleteSpace E]

/-- The inverse function theorem in boundaryless manifold charts. -/
theorem isLocalDiffeomorphAt_of_invertible_mfderiv {f : M → N}
    (hf : ContMDiff I J ∞ f) (x : M) (hd : (mfderiv I J f x).IsInvertible) :
    IsLocalDiffeomorphAt I J ∞ f x := by
  let a := extChartPartialDiffeomorph (I := I) x
  let b := extChartPartialDiffeomorph (I := J) (f x)
  let g : E → F := extChartAt J (f x) ∘ f ∘ (extChartAt I x).symm
  let u := (extChartAt I x).target ∩
    (f ∘ (extChartAt I x).symm) ⁻¹' (extChartAt J (f x)).source
  have hc := hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := I) x)
  have hu : IsOpen u := hc.continuousOn.isOpen_inter_preimage
    (isOpen_extChartAt_target x) (isOpen_extChartAt_source (f x))
  have hxu : extChartAt I x x ∈ u := by
    simp only [u, mem_inter_iff, mem_preimage, Function.comp_apply, extChartAt_to_inv]
    exact ⟨(extChartAt I x).map_source (mem_extChartAt_source x), mem_extChartAt_source (f x)⟩
  have hg : ContDiffOn ℝ ∞ g u := by
    simpa only [g, u, extChartAt_source] using
      ((contMDiffOn_extChartAt (I := J) (x := f x) (n := ∞)).comp' hc).contDiffOn
  have hdf : MDifferentiableAt I J f x := (hf x).mdifferentiableAt (by simp)
  have hgd : (fderiv ℝ g (extChartAt I x x)).IsInvertible := by
    obtain ⟨d, hd⟩ := hd
    refine ⟨((tangentSpaceCastModel I x).symm.trans d).trans
      (tangentSpaceCastModel J (f x)), ?_⟩
    ext v
    have h := congrArg (tangentSpaceCastModel J (f x))
      (DFunLike.congr_fun hd ((tangentSpaceCastModel I x).symm v))
    simpa [mfderiv, hdf, I.range_eq_univ, g, writtenInExtChartAt] using h
  have hga := isLocalDiffeomorphAt_of_contDiffOn hu hxu hg hgd
  have ha : IsLocalDiffeomorphAt I 𝓘(ℝ, E) ∞ a x :=
    a.isLocalDiffeomorphAt _ _ _ (mem_extChartAt_source x)
  have hb : IsLocalDiffeomorphAt 𝓘(ℝ, F) J ∞ b.symm (g (a x)) := by
    apply b.symm.isLocalDiffeomorphAt
    change g (extChartAt I x x) ∈ (extChartAt J (f x)).target
    simpa only [g, Function.comp_apply, extChartAt_to_inv] using
      (extChartAt J (f x)).map_source (mem_extChartAt_source (f x))
  have hlocal := (ha.comp 𝓘(ℝ, F) F hga).comp J N hb
  apply isLocalDiffeomorphAt_congr hlocal
  have hn₁ : ∀ᶠ y in 𝓝 x, y ∈ (extChartAt I x).source := extChartAt_source_mem_nhds x
  have hn₂ : ∀ᶠ y in 𝓝 x, f y ∈ (extChartAt J (f x)).source :=
    hf.continuous.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (f x))
  filter_upwards [hn₁, hn₂] with y hy₁ hy₂
  change (extChartAt J (f x)).symm (g (extChartAt I x y)) = f y
  simp only [g, Function.comp_apply, (extChartAt I x).left_inv hy₁,
    (extChartAt J (f x)).left_inv hy₂]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Between manifolds of equal finite dimension, a smooth immersion is a local diffeomorphism. -/
theorem isLocalDiffeomorph_of_injective_mfderiv {f : M → N}
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) (hf : ContMDiff I J ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv I J f x)) : IsLocalDiffeomorph I J ∞ f := by
  intro x
  have hdim' : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ (TangentSpace J (f x)) :=
    (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq.trans
      (hdim.trans (tangentSpaceCastModel J (f x)).toLinearEquiv.finrank_eq.symm)
  have hbij : Function.Bijective (mfderiv I J f x) :=
    ⟨hinj x, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim').mp (hinj x)⟩
  apply isLocalDiffeomorphAt_of_invertible_mfderiv hf x
  exact ⟨(LinearEquiv.ofBijective (mfderiv I J f x).toLinearMap hbij).toContinuousLinearEquiv, rfl⟩

end Manifold

end Submission.Obl.constant_curvature_sphere
