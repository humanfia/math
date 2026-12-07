-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Boundary/ModelExtension.lean, DifferentialGeometry/Geometry/Boundary/ModelInverse.lean, DifferentialGeometry/Geometry/Boundary/FullRankFactorization.lean, DifferentialGeometry/Geometry/Boundary/EmbeddingFrontier.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Boundary.ModelCoordinates
import Submission.DG.Analysis.Calculus.SmoothExtension.BorelHalfLine.Parametric
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Submission.DG.Analysis.Calculus.Inverse.LocalInverse
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Submission.DG.Topology.Manifold.ConnectedInterior
import Submission.DG.Topology.Manifold.OpenSubtype

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Boundary/ModelExtension.lean ======
section


noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold

namespace DifferentialGeometry.Geometry.Boundary

open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

variable {E H F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [HasSmoothBoundary E H I]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem exists_contDiffOn_extension_of_model
    {f : E → F} {U : Set E} {y : E} (hU : IsOpen U) (hyU : y ∈ U)
    (hy : y ∈ frontier (range I)) (hf : ContDiffOn ℝ ∞ f (U ∩ range I)) :
    ∃ V : Set E, IsOpen V ∧ y ∈ V ∧ V ⊆ U ∧
      ∃ g : E → F, ContDiffOn ℝ ∞ g V ∧ EqOn g f (V ∩ range I) := by
  rw [← range_modelBoundaryParam I] at hy
  obtain ⟨p, rfl⟩ := hy
  obtain ⟨e, hp, he, hi, heq⟩ := exists_modelBoundary_coordinates I p
  have hezero : e (p, 0) = modelBoundaryParam I p := by simp [heq]
  let D := e.source ∩ e ⁻¹' U
  have hD : IsOpen D := he.continuousOn.isOpen_inter_preimage e.open_source hU
  have hpD : (p, (0 : ℝ)) ∈ D := ⟨hp, by simpa only [mem_preimage, hezero] using hyU⟩
  obtain ⟨A, J, hA, hpA, hJ, h0J, hAJ⟩ := mem_nhds_prod_iff'.mp (hD.mem_nhds hpD)
  obtain ⟨r, hr, hrJ⟩ := Metric.mem_nhds_iff.mp (hJ.mem_nhds h0J)
  let ρ := r / 2
  have hρ : 0 < ρ := half_pos hr
  have hstrip : A ×ˢ Icc (0 : ℝ) ρ ⊆ D := by
    intro z hz
    apply hAJ
    refine ⟨hz.1, hrJ ?_⟩
    change dist z.2 0 < r
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hz.2.1]
    exact lt_of_le_of_lt hz.2.2 (half_lt_self hr)
  have hfe : ContDiffOn ℝ ∞ (f ∘ e) (A ×ˢ Icc (0 : ℝ) ρ) := by
    apply hf.comp (he.mono (fun z hz ↦ (hstrip hz).1))
    intro z hz
    refine ⟨(hstrip hz).2, ?_⟩
    rw [heq]
    exact (modelBoundaryParam_add_mem_range_iff I z.1 z.2).2 hz.2.1
  obtain ⟨gext, W₀, hW₀, hgext, hext⟩ := DifferentialGeometry.Analysis.borel_interval_extend_param
    (fun t x ↦ f (e (x, t))) ρ hρ A p (by simpa only [hA.interior_eq] using hpA)
    (hfe.comp (contDiffOn_snd.prodMk contDiffOn_fst) (fun z hz ↦ ⟨hz.2, hz.1⟩))
  obtain ⟨W, hWW₀, hW, hpW⟩ := mem_nhds_iff.mp hW₀
  let V := (e.target ∩ e.symm ⁻¹' (W ×ˢ Ioo (-ρ) ρ)) ∩ U
  have hV : IsOpen V :=
    (hi.continuousOn.isOpen_inter_preimage e.open_target (hW.prod isOpen_Ioo)).inter hU
  have hyp : e.symm (modelBoundaryParam I p) = (p, 0) := by
    rw [← hezero, e.left_inv hp]
  have hyV : modelBoundaryParam I p ∈ V := by
    refine ⟨⟨hezero ▸ e.map_source hp, ?_⟩, hyU⟩
    change e.symm (modelBoundaryParam I p) ∈ W ×ˢ Ioo (-ρ) ρ
    rw [hyp]
    exact ⟨hpW, neg_neg_of_pos hρ, hρ⟩
  let g : E → F := fun z ↦ gext (e.symm z).2 (e.symm z).1
  have hg : ContDiffOn ℝ ∞ g V := by
    exact hgext.comp ((hi.mono (t := V) (fun z hz ↦ hz.1.1)).snd.prodMk
      (hi.mono (t := V) (fun z hz ↦ hz.1.1)).fst)
      (fun z hz ↦ ⟨mem_univ _, hWW₀ hz.1.2.1⟩)
  refine ⟨V, hV, hyV, fun z hz ↦ hz.2, g, hg, ?_⟩
  intro z hz
  have hnonneg : 0 ≤ (e.symm z).2 := by
    apply (modelBoundaryParam_add_mem_range_iff I (e.symm z).1 (e.symm z).2).1
    rw [← heq, e.right_inv hz.1.1.1]
    exact hz.2
  change gext (e.symm z).2 (e.symm z).1 = f z
  rw [hext _ ⟨hnonneg, hz.1.1.2.2.2.le⟩ _ (hWW₀ hz.1.1.2.1), e.right_inv hz.1.1.1]

end DifferentialGeometry.Geometry.Boundary
end
end
-- ====== end DifferentialGeometry/Geometry/Boundary/ModelExtension.lean ======

-- ====== begin DifferentialGeometry/Geometry/Boundary/ModelInverse.lean ======
section


noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold

namespace DifferentialGeometry.Geometry.Boundary

open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

variable {E H F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [HasSmoothBoundary E H I]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_localInverse_of_model
    {f : E → F} {U : Set E} {y : E} (hU : IsOpen U) (hyU : y ∈ U)
    (hy : y ∈ range I) (hf : ContDiffOn ℝ ∞ f (U ∩ range I))
    (hinj : Function.Injective (fderivWithin ℝ f (range I) y))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) :
    ∃ e : OpenPartialHomeomorph E F,
      y ∈ e.source ∧ e.source ⊆ U ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      EqOn e f (e.source ∩ range I) := by
  have hex : ∃ V : Set E, IsOpen V ∧ y ∈ V ∧ V ⊆ U ∧
      ∃ g : E → F, ContDiffOn ℝ ∞ g V ∧ EqOn g f (V ∩ range I) := by
    by_cases hb : y ∈ frontier (range I)
    · exact exists_contDiffOn_extension_of_model I hU hyU hb hf
    · have hi : y ∈ interior (range I) := (mem_interior_iff_notMem_frontier hy).mpr hb
      exact ⟨U ∩ interior (range I), hU.inter isOpen_interior, ⟨hyU, hi⟩,
        inter_subset_left, f, hf.mono (inter_subset_inter_right U interior_subset),
        fun _ _ ↦ rfl⟩
  obtain ⟨V, hV, hyV, hVU, g, hg, heq⟩ := hex
  have hevent : g =ᶠ[𝓝[range I] y] f := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hyV), self_mem_nhdsWithin]
      with z hz hzI
    exact heq ⟨hz, hzI⟩
  have hdg := ((hg.contDiffAt (hV.mem_nhds hyV)).differentiableAt (by simp)).hasFDerivAt
  have hdf : fderiv ℝ g y = fderivWithin ℝ f (range I) y :=
    (hdg.hasFDerivWithinAt.congr_of_eventuallyEq hevent.symm (heq ⟨hyV, hy⟩).symm).fderivWithin
      (I.uniqueDiffOn y hy) |>.symm
  let A := fderivWithin ℝ f (range I) y
  let L : E ≃L[ℝ] F := (A.toLinearMap.linearEquivOfInjective hinj hdim).toContinuousLinearEquiv
  have hd : HasFDerivAt g (L : E →L[ℝ] F) y := by
    change HasFDerivAt g A y
    rwa [hdf] at hdg
  obtain ⟨e, hye, heV, he, hi, heg⟩ :=
    DifferentialGeometry.Analysis.exists_localInverse_of_hasFDerivAt_equiv hg hV hyV hd
  exact ⟨e, hye, heV.trans hVU, he, hi, fun z hz ↦ (heg z).trans (heq ⟨heV hz.1, hz.2⟩)⟩

end DifferentialGeometry.Geometry.Boundary
end
end
-- ====== end DifferentialGeometry/Geometry/Boundary/ModelInverse.lean ======

-- ====== begin DifferentialGeometry/Geometry/Boundary/FullRankFactorization.lean ======
section


noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff

namespace DifferentialGeometry.Geometry.Boundary

open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

variable {E H M F G N E' H' P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [HasSmoothBoundary E H I] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] [TopologicalSpace N] [ChartedSpace G N]
  {J : ModelWithCorners ℝ F G} [IsManifold J ∞ N]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] [TopologicalSpace P] [ChartedSpace H' P]
  {K : ModelWithCorners ℝ E' H'}

set_option backward.isDefEq.respectTransparency false in
private theorem factorization_euclidean
    {f : M → F} {S : Set M} {g : P → M} {z : P}
    (hS : IsOpen S) (hz : g z ∈ S) (hf : ContMDiffOn I 𝓘(ℝ, F) ∞ f S)
    (hinj : Function.Injective (mfderiv I 𝓘(ℝ, F) f (g z)))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (hg : ContinuousAt g z) (hfg : ContMDiffAt K 𝓘(ℝ, F) ∞ (f ∘ g) z) :
    ContMDiffAt K I ∞ g z := by
  let x := g z
  let p := extChartAt I x
  let D := p.target ∩ p.symm ⁻¹' S
  have hpx : p x ∈ p.target := mem_extChartAt_target x
  have hDx : D ∈ 𝓝[range I] p x := by
    apply inter_mem (extChartAt_target_mem_nhdsWithin x)
    apply mem_nhdsWithin_of_mem_nhds
    have hh := (continuousAt_extChartAt_symm (I := I) x).preimage_mem_nhds
      (hS.mem_nhds (by simpa only [extChartAt_to_inv] using hz))
    simpa only [p, extChartAt_to_inv] using hh
  obtain ⟨U, hU, hxU, hUD⟩ := mem_nhdsWithin.mp hDx
  have hcoords : ContDiffOn ℝ ∞ (f ∘ p.symm) (U ∩ range I) := by
    apply ContMDiffOn.contDiffOn
    apply hf.comp ((contMDiffOn_extChartAt_symm x).mono (fun y hy ↦ (hUD hy).1))
    exact fun y hy ↦ (hUD hy).2
  have hdf := (hf.contMDiffAt (hS.mem_nhds hz)).mdifferentiableAt (by simp)
  have hinj' : Function.Injective (fderivWithin ℝ (f ∘ p.symm) (range I) (p x)) := by
    rw [hdf.mfderiv] at hinj
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp] at hinj
    intro v w hvw
    exact hinj hvw
  obtain ⟨e, hxe, _, _, hi, heq⟩ := exists_localInverse_of_model I hU hxU
    (extChartAt_target_subset_range x hpx) hcoords hinj' hdim
  have hefx : e (p x) = f x := by
    rw [heq ⟨hxe, extChartAt_target_subset_range x hpx⟩]
    simp only [Function.comp_apply, p, extChartAt_to_inv]
  have hfe : f x ∈ e.target := hefx ▸ e.map_source hxe
  have hcoord : ContMDiffAt K 𝓘(ℝ, E) ∞ (e.symm ∘ (f ∘ g)) z :=
    (hi.contDiffAt (e.open_target.mem_nhds hfe)).contMDiffAt.comp z hfg
  have hevent : e.symm ∘ (f ∘ g) =ᶠ[𝓝 z] p ∘ g := by
    have hpg : ContinuousAt (p ∘ g) z := (continuousAt_extChartAt x).comp hg
    filter_upwards [hpg.preimage_mem_nhds (e.open_source.mem_nhds hxe),
      hg.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) x)] with w hwe hwp
    have hwI := extChartAt_target_subset_range x (p.map_source hwp)
    have hh := heq ⟨hwe, hwI⟩
    simp only [Function.comp_apply, p.left_inv hwp] at hh
    change e.symm (f (g w)) = p (g w)
    rw [← hh]
    exact e.left_inv hwe
  exact contMDiffAt_iff_target.mpr ⟨hg, hcoord.congr_of_eventuallyEq hevent.symm⟩

set_option backward.isDefEq.respectTransparency false in
theorem contMDiffAt_iff_comp_of_injective_mfderiv
    {f : M → N} (hf : ContMDiff I J ∞ f) {g : P → M} {z : P}
    (hinj : Function.Injective (mfderiv I J f (g z)))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) :
    ContMDiffAt K I ∞ g z ↔ ContinuousAt g z ∧ ContMDiffAt K J ∞ (f ∘ g) z := by
  constructor
  · exact fun hg ↦ ⟨hg.continuousAt, hf.contMDiffAt.comp z hg⟩
  · rintro ⟨hg, hfg⟩
    let q := extChartAt J (f (g z))
    let S := f ⁻¹' q.source
    have hS : IsOpen S := (isOpen_extChartAt_source _).preimage hf.continuous
    have hz : g z ∈ S := mem_extChartAt_source _
    have hq : ContMDiffOn J 𝓘(ℝ, F) ∞ q q.source := by
      simpa only [q, extChartAt_source] using contMDiffOn_extChartAt (I := J) (x := f (g z))
    have hqf : ContMDiffOn I 𝓘(ℝ, F) ∞ (q ∘ f) S :=
      hq.comp hf.contMDiffOn (fun _ hx ↦ hx)
    have hqi : Function.Injective (mfderiv J 𝓘(ℝ, F) q (f (g z))) :=
      (isInvertible_mfderiv_extChartAt (mem_extChartAt_source (f (g z)))).bijective.1
    have hqfi : Function.Injective (mfderiv I 𝓘(ℝ, F) (q ∘ f) (g z)) := by
      rw [mfderiv_comp (g z) ((contMDiffAt_extChartAt (n := ∞)).mdifferentiableAt (by simp))
        (hf.mdifferentiableAt (by simp))]
      exact hqi.comp hinj
    exact factorization_euclidean hS hz hqf hqfi hdim hg
      (contMDiffAt_extChartAt.comp z hfg)

theorem contMDiff_iff_comp_of_fullRank_embedding
    {f : M → N} (hf : ContMDiff I J ∞ f) (hemb : IsEmbedding f)
    (hinj : ∀ x, Function.Injective (mfderiv I J f x))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) (g : P → M) :
    ContMDiff K I ∞ g ↔ ContMDiff K J ∞ (f ∘ g) := by
  constructor
  · exact hf.comp
  · intro hfg z
    exact (contMDiffAt_iff_comp_of_injective_mfderiv hf (hinj (g z)) hdim).mpr
      ⟨(hemb.continuous_iff.mpr hfg.continuous).continuousAt, hfg z⟩

end DifferentialGeometry.Geometry.Boundary
end
end
-- ====== end DifferentialGeometry/Geometry/Boundary/FullRankFactorization.lean ======

-- ====== begin DifferentialGeometry/Geometry/Boundary/EmbeddingFrontier.lean ======
section


noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Boundary

open DifferentialGeometry
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

variable {E H W F H' M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace W] [ChartedSpace H W] [HasSmoothBoundary E H I] [IsManifold I ∞ W]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  [BoundarylessManifold J M]

omit [HasSmoothBoundary E H I] [IsManifold I ∞ W] [IsManifold J ∞ M]
  [BoundarylessManifold J M] in
theorem mem_interior_range_of_injective_mfderiv
    (ι : W → M) {w : W} (hι : ContMDiffAt I J ∞ ι w)
    (hinj : Function.Injective (mfderiv I J ι w))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (hw : I.IsInteriorPoint w) : ι w ∈ interior (range ι) := by
  let p := extChartAt I w
  let q := extChartAt J (ι w)
  let g : E → F := q ∘ ι ∘ p.symm
  have hmodel : range I ∈ 𝓝 (p w) := mem_interior_iff_mem_nhds.mp hw
  have hg : ContDiffAt ℝ ∞ g (p w) :=
    (contMDiffAt_iff.mp hι).2.contDiffAt hmodel
  let D : E →L[ℝ] F := mfderiv I J ι w
  let A : E ≃L[ℝ] F := (D.toLinearMap.linearEquivOfInjective hinj hdim).toContinuousLinearEquiv
  have hd : HasFDerivAt g (A : E →L[ℝ] F) (p w) :=
    (hι.mdifferentiableAt (by decide)).hasMFDerivAt.2.hasFDerivAt hmodel
  have hmap : Filter.map g (𝓝 (p w)) = 𝓝 (q (ι w)) := by
    rw [(hg.hasStrictFDerivAt' hd (by simp)).map_nhds_eq_of_equiv]
    simp only [g, p, Function.comp_apply, extChartAt_to_inv]
  let U := p.target ∩ (ι ∘ p.symm) ⁻¹' q.source
  have hU : U ∈ 𝓝 (p w) := by
    apply inter_mem (mem_interior_iff_mem_nhds.mp (I.isInteriorPoint_iff.mp hw))
    have hιp : ContinuousAt ι (p.symm (p w)) := by
      simpa only [p, extChartAt_to_inv] using hι.continuousAt
    have hcont : ContinuousAt (ι ∘ p.symm) (p w) :=
      hιp.comp (continuousAt_extChartAt_symm w)
    apply hcont.preimage_mem_nhds
    simpa only [p, Function.comp_apply, extChartAt_to_inv] using
      (extChartAt_source_mem_nhds (I := J) (ι w))
  have himage : g '' U ∈ 𝓝 (q (ι w)) := by
    rw [← hmap]
    exact Filter.image_mem_map hU
  have hnear := (continuousAt_extChartAt (I := J) (ι w)).preimage_mem_nhds himage
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hnear, extChartAt_source_mem_nhds (I := J) (ι w)] with y hy hys
  obtain ⟨z, hz, hzy⟩ := hy
  exact ⟨p.symm z, q.injOn hz.2 hys hzy⟩

theorem isInteriorPoint_of_mem_interior_range_of_fullRank_embedding
    (ι : W → M) (hι : ContMDiff I J ∞ ι) (hemb : IsEmbedding ι)
    (hinj : ∀ w, Function.Injective (mfderiv I J ι w))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {w : W} (hw : ι w ∈ interior (range ι)) : I.IsInteriorPoint w := by
  classical
  let V : TopologicalSpace.Opens M := ⟨interior (range ι), isOpen_interior⟩
  have hpre (y : V) : ∃ x : W, ι x = (y : M) := by
    have hy : (y : M) ∈ range ι := interior_subset y.property
    exact hy
  choose g hg using hpre
  have hcomp : ι ∘ g = (Subtype.val : V → M) := funext hg
  have hgs : ContMDiff J I ∞ g := by
    apply (contMDiff_iff_comp_of_fullRank_embedding hι hemb hinj hdim g).mpr
    rw [hcomp]
    exact contMDiff_subtype_val
  let y : V := ⟨ι w, hw⟩
  have hgy : g y = w := hemb.injective (hg y)
  have hchain : (mfderiv I J ι (g y)).comp (mfderiv J I g y) =
      ContinuousLinearMap.id ℝ F := by
    rw [← mfderiv_comp y (hι.mdifferentiable (by decide) (g y))
      (hgs.mdifferentiable (by decide) y), hcomp, mfderiv_subtype_val]
  have hgi : Function.Injective (mfderiv J I g y) := by
    intro v z hvz
    have heq := congrArg (mfderiv I J ι (g y)) hvz
    change ((mfderiv I J ι (g y)).comp (mfderiv J I g y)) v =
      ((mfderiv I J ι (g y)).comp (mfderiv J I g y)) z at heq
    rw [hchain] at heq
    exact heq
  let A : F →L[ℝ] E := mfderiv J I g y
  have hsurj : Function.Surjective (mfderiv J I g y) :=
    (A.toLinearMap.linearEquivOfInjective hgi hdim.symm).surjective
  have hi := (hgs.mdifferentiable (by decide) y).isInteriorPoint_of_surjective_mfderiv
    hsurj (BoundarylessManifold.isInteriorPoint (I := J) (x := y))
  rwa [hgy] at hi

theorem image_interior_eq_of_fullRank_embedding
    (ι : W → M) (hι : ContMDiff I J ∞ ι) (hemb : IsEmbedding ι)
    (hinj : ∀ w, Function.Injective (mfderiv I J ι w))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) :
    ι '' I.interior W = interior (range ι) := by
  apply Subset.antisymm
  · rintro _ ⟨w, hw, rfl⟩
    exact mem_interior_range_of_injective_mfderiv ι (hι w) (hinj w) hdim hw
  · intro y hy
    have hmem : y ∈ range ι := interior_subset hy
    obtain ⟨w, rfl⟩ := hmem
    exact ⟨w, isInteriorPoint_of_mem_interior_range_of_fullRank_embedding
      ι hι hemb hinj hdim hy, rfl⟩

theorem image_boundary_eq_frontier_of_fullRank_closedEmbedding
    (ι : W → M) (hι : ContMDiff I J ∞ ι) (hemb : IsClosedEmbedding ι)
    (hinj : ∀ w, Function.Injective (mfderiv I J ι w))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) :
    ι '' I.boundary W = frontier (range ι) := by
  rw [← I.compl_interior, image_compl_eq_range_sdiff_image hemb.injective,
    image_interior_eq_of_fullRank_embedding ι hι hemb.isEmbedding hinj hdim,
    frontier, hemb.isClosed_range.closure_eq]

theorem closure_interior_range_of_fullRank_closedEmbedding
    (ι : W → M) (hι : ContMDiff I J ∞ ι) (hemb : IsClosedEmbedding ι)
    (hinj : ∀ w, Function.Injective (mfderiv I J ι w))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) :
    closure (interior (range ι)) = range ι := by
  have hd : closure (I.interior W) = univ := dense_iff_closure_eq.mp
    (DifferentialGeometry.Topology.Manifold.dense_manifold_interior (I := I) (M := W))
  rw [← image_interior_eq_of_fullRank_embedding ι hι hemb.isEmbedding hinj hdim,
    hemb.isClosedMap.closure_image_eq_of_continuous hι.continuous, hd, image_univ]

theorem isPreconnected_interior_range_of_fullRank_embedding [PreconnectedSpace W]
    (ι : W → M) (hι : ContMDiff I J ∞ ι) (hemb : IsEmbedding ι)
    (hinj : ∀ w, Function.Injective (mfderiv I J ι w))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) :
    IsPreconnected (interior (range ι)) := by
  rw [← image_interior_eq_of_fullRank_embedding ι hι hemb hinj hdim]
  exact (DifferentialGeometry.Topology.Manifold.isPreconnected_manifold_interior (I := I) (M := W)).image
    ι hι.continuous.continuousOn

end DifferentialGeometry.Geometry.Boundary
end
end
-- ====== end DifferentialGeometry/Geometry/Boundary/EmbeddingFrontier.lean ======
