import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Submission.SphereTheorem.GlobalGeodesic

open scoped Bundle ContDiff Manifold Topology
open Bundle ContDiff Set VectorField CovariantDerivative

namespace Submission.SphereTheorem

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [I.Boundaryless]

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem mvfderiv_eq_fderiv_chart_pullback
    {f : M → ℝ} {x : M} (hf : MDiffAt f x) (v : TangentSpace I x) :
    mvfderiv I f x v =
      fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) v := by
  have hsymm : MDiffAt (extChartAt I x).symm (extChartAt I x x) := by
    rw [← mdifferentiableWithinAt_univ, ← I.range_eq_univ]
    exact mdifferentiableWithinAt_extChartAt_symm (mem_extChartAt_target x)
  have hsymmDeriv :
      mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x x) =
        ContinuousLinearMap.id ℝ _ := by
    rw [← mfderivWithin_univ, ← I.range_eq_univ,
      mfderivWithin_range_extChartAt_symm]
  have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, E)) (I' := I) (I'' := 𝓘(ℝ))
    (f := (extChartAt I x).symm) (g := f) (x := extChartAt I x x)
    (by simpa using hf) hsymm v
  rw [hsymmDeriv] at hcomp
  rw [show (extChartAt I x).symm (extChartAt I x x) = x by simp] at hcomp
  change mfderiv I 𝓘(ℝ) f x v = _
  simpa only [mfderiv_eq_fderiv, ContinuousLinearMap.id_apply] using! hcomp.symm

noncomputable def chartPullbackVectorField
    (x : M) (X : Π y : M, TangentSpace I y) :
    Π q : E, TangentSpace 𝓘(ℝ, E) q :=
  mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm X (range I)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] in
set_option backward.isDefEq.respectTransparency false in
theorem chartPullbackVectorField_apply_center
    (x : M) (X : Π y : M, TangentSpace I y) :
    chartPullbackVectorField (I := I) x X (extChartAt I x x) = X x := by
  simp only [chartPullbackVectorField, mpullbackWithin_apply]
  rw [mfderivWithin_extChartAt_symm_inverse_apply]
  rw [show (extChartAt I x).symm (extChartAt I x x) = x by simp]

omit [FiniteDimensional ℝ E] in
theorem chartPullbackVectorField_contDiffAt
    {x : M} {X : Π y : M, TangentSpace I y}
    (hX : CMDiff ∞ (T% X)) :
    ContDiffAt ℝ 1 (chartPullbackVectorField (I := I) x X) (extChartAt I x x) := by
  have hpull := contMDiffWithinAt_mpullbackWithin_extChartAt_symm
    (I := I) (s := Set.univ) (x := x) (m := (1 : ℕ∞ω)) (n := (2 : ℕ∞ω))
    (hX.contMDiffAt.of_le (by exact ENat.LEInfty.out)).contMDiffWithinAt
    uniqueMDiffOn_univ (by simp)
    (by norm_num [minSmoothness_of_isRCLikeNormedField])
  have htarget : (extChartAt I x).target ∈ 𝓝 (extChartAt I x x) :=
    (isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)
  have hpullAt := hpull.contMDiffAt (by simpa using htarget)
  exact (contMDiffAt_vectorSpace_iff_contDiffAt.mp hpullAt)

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem chart_directionalDerivative_eventuallyEq
    {f : M → ℝ} {x : M} {Y : Π y : M, TangentSpace I y}
    (hf : CMDiff 2 f) :
    (fun q : E => mvfderiv I f ((extChartAt I x).symm q)
        (Y ((extChartAt I x).symm q))) =ᶠ[𝓝 (extChartAt I x x)]
      (fun q => fderiv ℝ (f ∘ (extChartAt I x).symm) q
        (chartPullbackVectorField (I := I) x Y q)) := by
  filter_upwards [(isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)] with q hq
  let y := (extChartAt I x).symm q
  have hySource : y ∈ (extChartAt I x).source := (extChartAt I x).map_target hq
  have hqEq : extChartAt I x y = q := (extChartAt I x).right_inv hq
  have hsymm : MDiffAt (extChartAt I x).symm q := by
    rw [← mdifferentiableWithinAt_univ, ← I.range_eq_univ]
    exact mdifferentiableWithinAt_extChartAt_symm hq
  have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, E)) (I' := I) (I'' := 𝓘(ℝ))
    (f := (extChartAt I x).symm) (g := f) (x := q)
    (hf.mdifferentiableAt (by norm_num)) hsymm
    (chartPullbackVectorField (I := I) x Y q)
  have hinverse :
      mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm q
        (chartPullbackVectorField (I := I) x Y q) = Y y := by
    change mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm q
      ((mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I) q).inverse (Y y)) = Y y
    rw [← mfderivWithin_univ, ← I.range_eq_univ]
    exact (((isInvertible_mfderivWithin_extChartAt_symm hq).inverse_apply_eq).mp rfl).symm
  rw [hinverse] at hcomp
  change mfderiv I 𝓘(ℝ) f y (Y y) = _
  simpa only [mfderiv_eq_fderiv] using! hcomp.symm

omit [FiniteDimensional ℝ E] in
theorem directionalDerivative_mdifferentiableAt
    {f : M → ℝ} {x : M} {Y : Π y : M, TangentSpace I y}
    (hf : CMDiff 2 f) (hY : CMDiff ∞ (T% Y)) :
    MDiffAt (fun y => mvfderiv I f y (Y y)) x := by
  let f' := f ∘ (extChartAt I x).symm
  let Y' := chartPullbackVectorField (I := I) x Y
  have hsymm : CMDiffAt 2 (extChartAt I x).symm (extChartAt I x x) := by
    rw [← contMDiffWithinAt_univ, ← I.range_eq_univ]
    exact contMDiffWithinAt_extChartAt_symm_range_self (n := (2 : ℕ∞ω)) x
  have hcompMD := hf.contMDiffAt.comp_of_eq hsymm
    (show (extChartAt I x).symm (extChartAt I x x) = x by simp)
  have hf' : ContDiffAt ℝ 2 f' (extChartAt I x x) :=
    (by simpa only [f'] using hcompMD.contDiffAt)
  have hY' : ContDiffAt ℝ 1 Y' (extChartAt I x x) :=
    chartPullbackVectorField_contDiffAt (I := I) hY
  have hdir : DifferentiableAt ℝ
      (fun q => fderiv ℝ f' q (Y' q)) (extChartAt I x x) :=
    ((hf'.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).clm_apply hY').differentiableAt
      one_ne_zero
  have heq := chart_directionalDerivative_eventuallyEq (I := I) (Y := Y) (x := x) hf
  rw [mdifferentiableAt_iff_source_of_mem_source (I' := 𝓘(ℝ)) (x := x)
    (x' := x) (by simp), I.range_eq_univ, mdifferentiableWithinAt_univ,
    mdifferentiableAt_iff_differentiableAt]
  exact heq.differentiableAt_iff.mpr hdir

omit [FiniteDimensional ℝ E] in
set_option backward.isDefEq.respectTransparency false in
theorem mvfderiv_apply_mlieBracket
    {f : M → ℝ} {X Y : Π y : M, TangentSpace I y} {x : M}
    (hf : CMDiff 2 f) (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    mvfderiv I f x (mlieBracket I X Y x) =
      mvfderiv I (fun y => mvfderiv I f y (Y y)) x (X x) -
        mvfderiv I (fun y => mvfderiv I f y (X y)) x (Y x) := by
  let f' := f ∘ (extChartAt I x).symm
  let X' := chartPullbackVectorField (I := I) x X
  let Y' := chartPullbackVectorField (I := I) x Y
  have hsymm : CMDiffAt 2 (extChartAt I x).symm (extChartAt I x x) := by
    rw [← contMDiffWithinAt_univ, ← I.range_eq_univ]
    exact contMDiffWithinAt_extChartAt_symm_range_self (n := (2 : ℕ∞ω)) x
  have hcompMD := hf.contMDiffAt.comp_of_eq hsymm
    (show (extChartAt I x).symm (extChartAt I x x) = x by simp)
  have hf' : ContDiffAt ℝ 2 f' (extChartAt I x x) :=
    (by simpa only [f'] using hcompMD.contDiffAt)
  have hX' : DifferentiableAt ℝ X' (extChartAt I x x) :=
    (chartPullbackVectorField_contDiffAt (I := I) hX).differentiableAt one_ne_zero
  have hY' : DifferentiableAt ℝ Y' (extChartAt I x x) :=
    (chartPullbackVectorField_contDiffAt (I := I) hY).differentiableAt one_ne_zero
  have hcalc := fderiv_apply_lieBracket hf'
    (by norm_num [minSmoothness_of_isRCLikeNormedField]) hY' hX'
  letI : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) (extChartAt I x x)) :=
    inferInstanceAs (NormedAddCommGroup E)
  letI : NormedSpace ℝ (TangentSpace 𝓘(ℝ, E) (extChartAt I x x)) :=
    inferInstanceAs (NormedSpace ℝ E)
  have hbracket : mlieBracket I X Y x = lieBracket ℝ X' Y' (extChartAt I x x) := by
    change (mfderiv I 𝓘(ℝ, E) (extChartAt I x) x).inverse
      (lieBracketWithin (E := E) ℝ X' Y'
        ((extChartAt I x).symm ⁻¹' Set.univ ∩ range I) (extChartAt I x x)) =
        lieBracket (E := E) ℝ X' Y' (extChartAt I x x)
    rw [I.range_eq_univ, preimage_univ, univ_inter, lieBracketWithin_univ]
    rw [(isInvertible_mfderiv_extChartAt (mem_extChartAt_source x)).inverse_apply_eq,
      mfderiv_extChartAt_self]
    rfl
  rw [hbracket, mvfderiv_eq_fderiv_chart_pullback (I := I)
    (hf.mdifferentiableAt (by norm_num))]
  have heqY := chart_directionalDerivative_eventuallyEq (I := I) (Y := Y) (x := x) hf
  have heqX := chart_directionalDerivative_eventuallyEq (I := I) (Y := X) (x := x) hf
  have hderY : fderiv ℝ
      ((fun y => mvfderiv I f y (Y y)) ∘ (extChartAt I x).symm)
      (extChartAt I x x) =
      fderiv ℝ (fun q => fderiv ℝ (f ∘ (extChartAt I x).symm) q
        (chartPullbackVectorField (I := I) x Y q)) (extChartAt I x x) :=
    heqY.fderiv_eq
  have hderX : fderiv ℝ
      ((fun y => mvfderiv I f y (X y)) ∘ (extChartAt I x).symm)
      (extChartAt I x x) =
      fderiv ℝ (fun q => fderiv ℝ (f ∘ (extChartAt I x).symm) q
        (chartPullbackVectorField (I := I) x X q)) (extChartAt I x x) :=
    heqX.fderiv_eq
  have hXcenter : X' (extChartAt I x x) = X x :=
    chartPullbackVectorField_apply_center (I := I) x X
  have hYcenter : Y' (extChartAt I x x) = Y x :=
    chartPullbackVectorField_apply_center (I := I) x Y
  rw [hXcenter, hYcenter] at hcalc
  rw [mvfderiv_eq_fderiv_chart_pullback (I := I)
      (directionalDerivative_mdifferentiableAt (I := I) hf hY),
    mvfderiv_eq_fderiv_chart_pullback (I := I)
      (directionalDerivative_mdifferentiableAt (I := I) hf hX),
    hderY, hderX]
  simpa only [f', X', Y'] using! hcalc

end Submission.SphereTheorem
