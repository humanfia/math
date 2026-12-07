import Submission.C1Reparametrization
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Topology.Path

open scoped Manifold ContDiff Topology

namespace Submission

open Set

noncomputable section

/-- A path with a globally `C¹` constant extension whose tangent vanishes at both endpoints.
This is the invariant needed to concatenate finitely many injective coordinate arcs without a
corner at their common vertices. -/
structure C1FlatPath
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M]
    {x y : M} (p : Path x y) : Prop where
  contMDiff_extend : ContMDiff 𝓘(ℝ) I 1 p.extend
  fderiv_zero :
    fderiv ℝ (extChartAt I (p.extend 0) ∘ p.extend) 0 = 0
  fderiv_one :
    fderiv ℝ (extChartAt I (p.extend 1) ∘ p.extend) 1 = 0

/-- A zero manifold derivative remains zero after reading the map in the target chart at the
basepoint. -/
theorem fderiv_extChartAt_comp_eq_zero_of_mfderiv_eq_zero
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {f : ℝ → M} {a : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ) I 1 f a)
    (hzero : mfderiv 𝓘(ℝ) I f a = 0) :
    fderiv ℝ (extChartAt I (f a) ∘ f) a = 0 := by
  have hchart : ContMDiffAt I 𝓘(ℝ, E) 1 (extChartAt I (f a)) (f a) :=
    contMDiffAt_extChartAt
  have hchartMD := hchart.mdifferentiableAt one_ne_zero
  have hfMD := hf.mdifferentiableAt one_ne_zero
  have h := mfderiv_comp a hchartMD hfMD
  rw [hzero, ContinuousLinearMap.comp_zero, mfderiv_eq_fderiv] at h
  apply ContinuousLinearMap.ext_ring
  exact DFunLike.congr_fun h (1 : ℝ)

/-- Glue two globally `C¹` real-parameterized manifold maps at a cut when their values and their
derivatives in the common target chart agree.  Away from the cut this is locality; at the cut it
is the one-dimensional Fréchet splice `contDiffAt_one_if_le` transported through the target
chart. -/
theorem contMDiffAt_one_if_le
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {f g : ℝ → M} {a : ℝ}
    (hf : ContMDiff 𝓘(ℝ) I 1 f) (hg : ContMDiff 𝓘(ℝ) I 1 g)
    (hvalue : f a = g a)
    (hderiv :
      fderiv ℝ (extChartAt I (f a) ∘ f) a =
        fderiv ℝ (extChartAt I (f a) ∘ g) a) :
    ContMDiffAt 𝓘(ℝ) I 1 (fun t => if t ≤ a then f t else g t) a := by
  rw [contMDiffAt_iff_target]
  constructor
  · exact (hf.continuous.if_le hg.continuous continuous_id continuous_const
      (fun x hx => by
        have hxa : x = a := hx
        simpa only [hxa] using hvalue)).continuousAt
  · rw [contMDiffAt_iff_contDiffAt]
    have hfChart : ContDiffAt ℝ 1 (extChartAt I (f a) ∘ f) a := by
      exact ((contMDiffAt_extChartAt (I := I) (x := f a)).comp a (hf a)).contDiffAt
    have hgChart : ContDiffAt ℝ 1 (extChartAt I (f a) ∘ g) a := by
      have hchartAtG :
          ContMDiffAt I 𝓘(ℝ, E) 1 (extChartAt I (f a)) (g a) := by
        simpa only [← hvalue] using
          (contMDiffAt_extChartAt (I := I) (x := g a) :
            ContMDiffAt I 𝓘(ℝ, E) 1 (extChartAt I (g a)) (g a))
      exact (hchartAtG.comp a (hg a)).contDiffAt
    apply (contDiffAt_one_if_le hfChart hgChart
      (congrArg (extChartAt I (f a)) hvalue) hderiv).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun t => by
      by_cases ht : t ≤ a <;> simp [ht]

/-- Global version of `contMDiffAt_one_if_le`: only the gluing point needs a derivative
calculation; every other point lies in one open branch. -/
theorem contMDiff_one_if_le
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {f g : ℝ → M} {a : ℝ}
    (hf : ContMDiff 𝓘(ℝ) I 1 f) (hg : ContMDiff 𝓘(ℝ) I 1 g)
    (hvalue : f a = g a)
    (hderiv :
      fderiv ℝ (extChartAt I (f a) ∘ f) a =
        fderiv ℝ (extChartAt I (f a) ∘ g) a) :
    ContMDiff 𝓘(ℝ) I 1 (fun t => if t ≤ a then f t else g t) := by
  intro x
  rcases lt_trichotomy x a with hxa | hxa | hax
  · apply (hf x).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hxa] with y hy
    rw [if_pos hy.le]
  · subst x
    exact contMDiffAt_one_if_le hf hg hvalue hderiv
  · apply (hg x).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hax] with y hy
    rw [if_neg (not_le.mpr hy)]

namespace C1FlatPath

variable
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {x y z : M} {p : Path x y} {q : Path y z}

omit [IsManifold I 1 M] in
/-- Reversing an endpoint-flat `C¹` path preserves endpoint flatness. -/
theorem symm (hp : C1FlatPath I p) : C1FlatPath I p.symm := by
  let r : ℝ → ℝ := fun t => 1 - t
  have hr : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 r := by
    rw [contMDiff_iff_contDiff]
    dsimp only [r]
    fun_prop
  have heq : p.symm.extend = p.extend ∘ r := by
    funext t
    exact p.extend_symm_apply t
  have hcoordOne : ContDiffAt ℝ 1
      (extChartAt I (p.extend 1) ∘ p.extend) 1 := by
    exact (((contMDiffAt_extChartAt (I := I) (x := p.extend 1)).comp 1
      (hp.contMDiff_extend 1))).contDiffAt
  have hcoordZero : ContDiffAt ℝ 1
      (extChartAt I (p.extend 0) ∘ p.extend) 0 := by
    exact (((contMDiffAt_extChartAt (I := I) (x := p.extend 0)).comp 0
      (hp.contMDiff_extend 0))).contDiffAt
  have hcoordOneDiff : DifferentiableAt ℝ
      (extChartAt I (p.extend 1) ∘ p.extend) (r 0) := by
    simpa only [r, sub_zero] using hcoordOne.differentiableAt_one
  have hcoordZeroDiff : DifferentiableAt ℝ
      (extChartAt I (p.extend 0) ∘ p.extend) (r 1) := by
    simpa only [r, sub_self] using hcoordZero.differentiableAt_one
  refine ⟨(hp.contMDiff_extend.comp hr).congr (fun t => congrFun heq t), ?_, ?_⟩
  · rw [heq]
    rw [show (extChartAt I ((p.extend ∘ r) 0) ∘ (p.extend ∘ r)) =
        (extChartAt I (p.extend 1) ∘ p.extend) ∘ r by
      funext t
      simp only [Function.comp_apply, r, sub_zero]]
    rw [fderiv_comp 0 hcoordOneDiff
      ((hr 0).contDiffAt.differentiableAt_one)]
    simp only [r, sub_zero]
    rw [hp.fderiv_one, ContinuousLinearMap.zero_comp]
  · rw [heq]
    rw [show (extChartAt I ((p.extend ∘ r) 1) ∘ (p.extend ∘ r)) =
        (extChartAt I (p.extend 0) ∘ p.extend) ∘ r by
      funext t
      simp only [Function.comp_apply, r, sub_self]]
    rw [fderiv_comp 1 hcoordZeroDiff
      ((hr 1).contDiffAt.differentiableAt_one)]
    simp only [r, sub_self]
    rw [hp.fderiv_zero, ContinuousLinearMap.zero_comp]

/-- Concatenating two endpoint-flat `C¹` paths yields another endpoint-flat `C¹` path.  The
zero tangent on both sides is precisely the compatibility condition at the midpoint. -/
theorem trans (hp : C1FlatPath I p) (hq : C1FlatPath I q) :
    C1FlatPath I (p.trans q) := by
  let l : ℝ → ℝ := fun t => 2 * t
  let r : ℝ → ℝ := fun t => 2 * t - 1
  let f : ℝ → M := p.extend ∘ l
  let g : ℝ → M := q.extend ∘ r
  have hl : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 l := by
    rw [contMDiff_iff_contDiff]
    dsimp only [l]
    fun_prop
  have hr : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 r := by
    rw [contMDiff_iff_contDiff]
    dsimp only [r]
    fun_prop
  have hf : ContMDiff 𝓘(ℝ) I 1 f := hp.contMDiff_extend.comp hl
  have hg : ContMDiff 𝓘(ℝ) I 1 g := hq.contMDiff_extend.comp hr
  have hpCoord (t : ℝ) : ContDiffAt ℝ 1
      (extChartAt I (p.extend t) ∘ p.extend) t := by
    exact (((contMDiffAt_extChartAt (I := I) (x := p.extend t)).comp t
      (hp.contMDiff_extend t))).contDiffAt
  have hqCoord (t : ℝ) : ContDiffAt ℝ 1
      (extChartAt I (q.extend t) ∘ q.extend) t := by
    exact (((contMDiffAt_extChartAt (I := I) (x := q.extend t)).comp t
      (hq.contMDiff_extend t))).contDiffAt
  have hFZero : fderiv ℝ (extChartAt I (f 0) ∘ f) 0 = 0 := by
    rw [show (extChartAt I (f 0) ∘ f) =
        (extChartAt I (p.extend 0) ∘ p.extend) ∘ l by
      funext t
      simp only [Function.comp_apply, f, l, mul_zero]]
    rw [fderiv_comp 0 (by
        convert (hpCoord 0).differentiableAt_one using 1
        norm_num [l])
      ((hl 0).contDiffAt.differentiableAt_one)]
    rw [show l 0 = 0 by norm_num [l], hp.fderiv_zero,
      ContinuousLinearMap.zero_comp]
  have hFHalf : fderiv ℝ (extChartAt I (f (1 / 2)) ∘ f) (1 / 2) = 0 := by
    rw [show (extChartAt I (f (1 / 2)) ∘ f) =
        (extChartAt I (p.extend 1) ∘ p.extend) ∘ l by
      funext t
      simp only [Function.comp_apply, f, l]
      norm_num]
    rw [fderiv_comp (1 / 2) (by
        convert (hpCoord 1).differentiableAt_one using 1
        norm_num [l])
      ((hl (1 / 2)).contDiffAt.differentiableAt_one)]
    rw [show l (1 / 2) = 1 by norm_num [l], hp.fderiv_one,
      ContinuousLinearMap.zero_comp]
  have hGHalf : fderiv ℝ (extChartAt I (g (1 / 2)) ∘ g) (1 / 2) = 0 := by
    rw [show (extChartAt I (g (1 / 2)) ∘ g) =
        (extChartAt I (q.extend 0) ∘ q.extend) ∘ r by
      funext t
      simp only [Function.comp_apply, g, r]
      norm_num]
    rw [fderiv_comp (1 / 2) (by
        convert (hqCoord 0).differentiableAt_one using 1
        norm_num [r])
      ((hr (1 / 2)).contDiffAt.differentiableAt_one)]
    rw [show r (1 / 2) = 0 by norm_num [r], hq.fderiv_zero,
      ContinuousLinearMap.zero_comp]
  have hGOne : fderiv ℝ (extChartAt I (g 1) ∘ g) 1 = 0 := by
    rw [show (extChartAt I (g 1) ∘ g) =
        (extChartAt I (q.extend 1) ∘ q.extend) ∘ r by
      funext t
      simp only [Function.comp_apply, g, r]
      norm_num]
    rw [fderiv_comp 1 (by
        convert (hqCoord 1).differentiableAt_one using 1
        norm_num [r])
      ((hr 1).contDiffAt.differentiableAt_one)]
    rw [show r 1 = 1 by norm_num [r], hq.fderiv_one,
      ContinuousLinearMap.zero_comp]
  have hvalue : f (1 / 2) = g (1 / 2) := by
    dsimp only [f, g, l, r, Function.comp_apply]
    norm_num
  have hderiv :
      fderiv ℝ (extChartAt I (f (1 / 2)) ∘ f) (1 / 2) =
        fderiv ℝ (extChartAt I (f (1 / 2)) ∘ g) (1 / 2) := by
    rw [hFHalf]
    have hcenter : f (1 / 2) = g (1 / 2) := hvalue
    rw [hcenter, hGHalf]
  have hpiece : ContMDiff 𝓘(ℝ) I 1
      (fun t => if t ≤ 1 / 2 then f t else g t) :=
    contMDiff_one_if_le hf hg hvalue hderiv
  have heq : (p.trans q).extend = fun t => if t ≤ 1 / 2 then f t else g t := by
    funext t
    by_cases ht : t ≤ 1 / 2
    · rw [if_pos ht, Path.extend_trans_of_le_half p q ht]
      rfl
    · rw [if_neg ht, Path.extend_trans_of_half_le p q (le_of_not_ge ht)]
      rfl
  refine ⟨hpiece.congr (fun t => congrFun heq t), ?_, ?_⟩
  · have hzero : (p.trans q).extend 0 = f 0 := by
      rw [congrFun heq 0, if_pos (by norm_num)]
    have hev :
        (extChartAt I ((p.trans q).extend 0) ∘ (p.trans q).extend) =ᶠ[𝓝 0]
          (extChartAt I (f 0) ∘ f) := by
      rw [hzero]
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
      simp only [Function.comp_apply]
      rw [congrFun heq t, if_pos ht.le]
    rw [hev.fderiv_eq, hFZero]
  · have hone : (p.trans q).extend 1 = g 1 := by
      rw [congrFun heq 1, if_neg (by norm_num)]
    have hev :
        (extChartAt I ((p.trans q).extend 1) ∘ (p.trans q).extend) =ᶠ[𝓝 1]
          (extChartAt I (g 1) ∘ g) := by
      rw [hone]
      filter_upwards [Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)] with t ht
      simp only [Function.comp_apply]
      rw [congrFun heq t, if_neg (not_le.mpr ht)]
    rw [hev.fderiv_eq, hGOne]

omit [IsManifold I 1 M] in
/-- Endpoint casts alter only the dependent endpoint indices, not the flattened path. -/
theorem cast (hp : C1FlatPath I p) {x' y' : M}
    (hx : x' = x) (hy : y' = y) : C1FlatPath I (p.cast hx hy) := by
  have heq := p.extend_cast hx hy
  refine ⟨hp.contMDiff_extend.congr (fun t =>
    congrArg (fun F : C(ℝ, M) => F t) heq), ?_, ?_⟩
  · rw [heq]
    exact hp.fderiv_zero
  · rw [heq]
    exact hp.fderiv_one

end C1FlatPath

end

end Submission
