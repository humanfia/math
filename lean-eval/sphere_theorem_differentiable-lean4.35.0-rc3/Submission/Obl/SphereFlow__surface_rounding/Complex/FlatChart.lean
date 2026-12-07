import Submission.Obl.SphereFlow__surface_rounding.Complex.ConformalFlat
import Submission.Obl.constant_curvature_sphere.InverseFunction

/-!
# Euclidean charts of a locally flat surface metric

Near a point of the flat region of a smooth torsion-free metric connection on a surface, the
local Euclidean frame of `FlatFrame.lean` gives two functions `a₁, a₂` with `daᵢ = ⟨·, Vᵢ⟩` for
parallel orthonormal fields `V₁, V₂`. The map `z = a₁ + i a₂` is then a local diffeomorphism into
`ℂ` whose differential is a linear isometry: a Euclidean chart of the flat metric.
-/

open Bundle CovariantDerivative VectorField LeanEval.Geometry.SphereTheorem Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__surface_rounding.Complex

open Submission.Obl.constant_curvature_sphere

section Constancy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth real function whose derivative vanishes on an open set is locally constant there. -/
theorem isOpen_inter_preimage_of_mvfderiv_eq_zero {q : M → ℝ} {W : Set M} (hW : IsOpen W)
    (hq : ContMDiffOn I 𝓘(ℝ) ∞ q W) (hq' : ∀ x ∈ W, mvfderiv I q x = 0) (c : ℝ) :
    IsOpen (W ∩ q ⁻¹' {c}) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hxW, hxc⟩
  let φ := extChartAt I x
  let s := φ.target ∩ φ.symm ⁻¹' W
  have hs : IsOpen s :=
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hW
  let f := q ∘ φ.symm
  have hfs : ∀ z ∈ s, MDifferentiableAt I 𝓘(ℝ) q (φ.symm z) := fun z hz ↦
    ((hq _ hz.2).contMDiffAt (hW.mem_nhds hz.2)).mdifferentiableAt (by simp)
  have hφs : ∀ z ∈ s, MDifferentiableAt 𝓘(ℝ, E) I φ.symm z := fun z hz ↦
    (((contMDiffOn_extChartAt_symm (n := ∞) x) z hz.1).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds hz.1)).mdifferentiableAt (by simp)
  have hf : DifferentiableOn ℝ f s := by
    intro z hz
    have h := (hfs z hz).comp z (hφs z hz)
    exact (mdifferentiableAt_iff_differentiableAt.mp h).differentiableWithinAt
  have hf' : s.EqOn (fderiv ℝ f) 0 := by
    intro z hz
    have hc := mvfderiv_comp z (hfs z hz) (hφs z hz)
    rw [hq' _ hz.2, ContinuousLinearMap.zero_comp, mvfderiv_eq_fderiv] at hc
    ext v
    have := DFunLike.congr_fun hc ((NormedSpace.fromTangentSpace z).symm v)
    simpa using this
  have ho := hs.isOpen_inter_preimage_of_fderiv_eq_zero hf hf' {c}
  have hnbhd : φ ⁻¹' (s ∩ f ⁻¹' {c}) ∩ φ.source ∈ 𝓝 x := by
    apply inter_mem _ (extChartAt_source_mem_nhds x)
    apply (continuousAt_extChartAt x).preimage_mem_nhds
    apply ho.mem_nhds
    refine ⟨⟨φ.map_source (mem_extChartAt_source x), ?_⟩, ?_⟩
    · simpa only [mem_preimage, φ, extChartAt_to_inv] using hxW
    · simpa only [mem_preimage, f, Function.comp_apply, φ, extChartAt_to_inv] using hxc
  apply mem_of_superset hnbhd
  rintro y ⟨⟨⟨_, hyW⟩, hyc⟩, hys⟩
  refine ⟨?_, ?_⟩
  · simpa only [mem_preimage, φ.left_inv hys] using hyW
  · simpa only [mem_preimage, f, Function.comp_apply, φ.left_inv hys] using hyc

end Constancy

section InverseFunction

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K} [I.Boundaryless] [J.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]

/-- The inverse function theorem for maps smooth only on an open set. -/
theorem isLocalDiffeomorphAt_of_contMDiffOn {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I J ∞ f U) {x : M} (hx : x ∈ U)
    (hd : (mfderiv I J f x).IsInvertible) :
    IsLocalDiffeomorphAt I J ∞ f x := by
  let a := extChartPartialDiffeomorph (I := I) x
  let b := extChartPartialDiffeomorph (I := J) (f x)
  let g : E → F := extChartAt J (f x) ∘ f ∘ (extChartAt I x).symm
  have hfc : ContinuousOn f U := hf.continuousOn
  let U' := U ∩ f ⁻¹' (extChartAt J (f x)).source
  have hU' : IsOpen U' := hfc.isOpen_inter_preimage hU (isOpen_extChartAt_source (f x))
  let u := (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U'
  have hu : IsOpen u := (continuousOn_extChartAt_symm x).isOpen_inter_preimage
    (isOpen_extChartAt_target x) hU'
  have hxu : extChartAt I x x ∈ u := by
    refine ⟨(extChartAt I x).map_source (mem_extChartAt_source x), ?_⟩
    simp only [mem_preimage, extChartAt_to_inv]
    exact ⟨hx, mem_extChartAt_source (f x)⟩
  have hc : ContMDiffOn 𝓘(ℝ, E) J ∞ (f ∘ (extChartAt I x).symm) u := by
    apply hf.comp ((contMDiffOn_extChartAt_symm x).mono inter_subset_left)
    intro z hz
    exact hz.2.1
  have hg : ContDiffOn ℝ ∞ g u := by
    have h := (contMDiffOn_extChartAt (I := J) (x := f x) (n := ∞)).comp hc
      (fun z hz ↦ by simpa only [extChartAt_source, Function.comp_apply, mem_preimage] using hz.2.2)
    simpa only [g] using h.contDiffOn
  have hdf : MDifferentiableAt I J f x :=
    ((hf x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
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
    (hfc.continuousAt (hU.mem_nhds hx)).preimage_mem_nhds (extChartAt_source_mem_nhds (f x))
  filter_upwards [hn₁, hn₂] with y hy₁ hy₂
  change (extChartAt J (f x)).symm (g (extChartAt I x y)) = f y
  simp only [g, Function.comp_apply, (extChartAt I x).left_inv hy₁,
    (extChartAt J (f x)).left_inv hy₂]

end InverseFunction

end Submission.Obl.SphereFlow__surface_rounding.Complex
