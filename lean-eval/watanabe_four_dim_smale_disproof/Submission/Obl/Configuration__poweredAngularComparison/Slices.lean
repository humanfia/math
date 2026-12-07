import Submission.Obl.Configuration__poweredAngularComparison.Weighted

/-! Coordinate faces of a form and the absolute convergence of its time slices. -/

namespace Submission.Obl.Configuration__poweredAngularComparison.GapSector

open Set Filter MeasureTheory
open Submission.Lib CubicalGraphStokes SectorCutoffIntegration
open scoped Topology ContDiff

noncomputable section

variable {n : ℕ}

def faceMap (i : Fin (n+1)) (t : ℝ) (x : Coords n) : Coords (n+1) := i.insertNth t x

def faceLinear (i : Fin (n+1)) : Coords n →L[ℝ] Coords (n+1) :=
  ContinuousLinearMap.pi (i.insertNth 0 (fun j ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j))

theorem smooth_faceMap (i : Fin (n+1)) (t : ℝ) : ContDiff ℝ ∞ (faceMap i t) := by
  apply contDiff_pi.mpr
  intro j
  cases j using i.succAboveCases with
  | x => simpa only [faceMap,Fin.insertNth_apply_same] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : Coords n ↦ t))
  | p j => simpa only [faceMap,Fin.insertNth_apply_succAbove] using
      (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j (n := ∞))

theorem deriv_faceMap (i : Fin (n+1)) (t : ℝ) (x : Coords n) :
    fderiv ℝ (faceMap i t) x = faceLinear i := by
  apply HasFDerivAt.fderiv
  apply hasFDerivAt_pi.mpr
  intro j
  cases j using i.succAboveCases with
  | x => simpa only [faceMap,Fin.insertNth_apply_same] using hasFDerivAt_const (𝕜 := ℝ) t x
  | p j => simpa only [faceMap,Fin.insertNth_apply_succAbove] using
      (hasFDerivAt_apply j x (𝕜 := ℝ))

theorem faceLinear_frame (i : Fin (n+1)) (j : Fin n) :
    faceLinear i (coordinateFrame j) = coordinateFrame (i.succAbove j) := by
  funext k
  cases k using i.succAboveCases with
  | x => simp [faceLinear,coordinateFrame]
  | p k => simp [faceLinear,coordinateFrame,Pi.single_apply]

def traceValue (A : Field) (t : ℝ) (x : Coords 18) : ℝ := A (faceMap 0 t x) ((0 : Fin 19).removeNth coordinateFrame)

theorem faceMap_time (t : ℝ) (x : Coords 18) : faceMap 0 t x = Fin.cons t x := Fin.insertNth_zero' ..

theorem ratios_time (t : ℝ) (x : Coords 18) : ratios 3 (faceMap 0 t x) = ratios 2 x := by
  funext k
  rw [faceMap_time]
  unfold ratios
  rw [show k.natAdd 3 = (k.natAdd 2).succ by apply Fin.ext; simp; omega, Fin.cons_succ]

theorem front_time_zero (t : ℝ) (x : Coords 18) : front 3 (faceMap 0 t x) 0 = t := by
  change (faceMap 0 t x) 0 = t
  simp [faceMap]

theorem front_time_succ (t : ℝ) (x : Coords 18) (i : Fin 2) :
    front 3 (faceMap 0 t x) i.succ = front 2 x i := by
  unfold front
  rw [faceMap_time, show i.succ.castAdd 16 = (i.castAdd 16).succ by rfl, Fin.cons_succ]

theorem closedDomain_time {t : ℝ} (ht : t ∈ Icc 0 1) {x : Coords 18} (hx : x ∈ closedDomain 2) :
    faceMap 0 t x ∈ closedDomain 3 := by
  intro i
  cases i using Fin.cases with
  | zero => rw [front_time_zero]; exact ht
  | succ i => rw [front_time_succ]; exact hx i

theorem chart_time (O : Order) (t : ℝ) :
    faceMap 0 t ∘ chart 2 O = chart 3 O ∘ faceMap 0 t := by
  funext x j
  cases j using Fin.addCases (m := 3) (n := 16) with
  | left i =>
    change front 3 (faceMap 0 t (chart 2 O x)) i = chart 3 O (faceMap 0 t x) (i.castAdd 16)
    rw [chart_front]
    cases i using Fin.cases with
    | zero => simp [front_time_zero]
    | succ i => rw [front_time_succ,front_time_succ]; exact chart_front .. 
  | right j =>
    change ratios 3 (faceMap 0 t (chart 2 O x)) j = chart 3 O (faceMap 0 t x) (j.natAdd 3)
    obtain ⟨⟨v,d⟩,rfl⟩ := (finProdFinEquiv : Fin 4 × Fin 4 ≃ Fin 16).surjective j
    rw [ratios_time,chart_spatial,ratios_time]
    exact chart_spatial ..

theorem closed_box_iff {m : ℕ} {x : Coords (m+16)} : x ∈ Icc 0 (upper m) ↔
    x ∈ closedDomain m ∧ ∀ i, ratios m x i ∈ Icc 0 2 := by
  constructor
  · intro h
    exact ⟨fun i ↦ by simpa [front,upper] using And.intro (h.1 (i.castAdd 16)) (h.2 (i.castAdd 16)),
      fun i ↦ by simpa [ratios,upper] using And.intro (h.1 (i.natAdd m)) (h.2 (i.natAdd m))⟩
  · rintro ⟨hh,hk⟩
    constructor <;> intro j <;> cases j using Fin.addCases with
    | left i => first | simpa [upper,front] using (hh i).1 | simpa [upper,front] using (hh i).2
    | right i => first | simpa [upper,ratios] using (hk i).1 | simpa [upper,ratios] using (hk i).2

theorem time_box {t : ℝ} (ht : t ∈ Icc 0 1) {x : Coords 18} (hx : x ∈ Icc 0 (upper 2)) :
    faceMap 0 t x ∈ Icc 0 (upper 3) := by
  rw [closed_box_iff] at hx ⊢
  exact ⟨closedDomain_time ht hx.1, ratios_time t x ▸ hx.2⟩

theorem trace_pull_chart (A : Field) (O : Order) (t : ℝ) {x : Coords 18}
    (hx : ∀ k, 0 < ratios 2 x k) :
    traceValue (pullForm (chart 3 O) A) t x =
      (fderiv ℝ (chart 2 O) x).det * traceValue A t (chart 2 O x) := by
  let f := faceMap (0 : Fin 19) t
  let L := faceLinear (0 : Fin 19)
  have hh := congrArg (fun g : Coords 18 → Coords 19 ↦ fderiv ℝ g x) (chart_time O t)
  rw [fderiv_comp _ ((smooth_faceMap (0 : Fin 19) t).differentiable (by simp) _)
    ((smoothAt_chart 2 O hx).differentiableAt (by simp)),
    fderiv_comp _ ((smoothAt_chart 3 O (ratios_time t x ▸ hx)).differentiableAt (by simp))
      ((smooth_faceMap (0 : Fin 19) t).differentiable (by simp) _),deriv_faceMap,deriv_faceMap] at hh
  let B := (A (f (chart 2 O x))).compContinuousLinearMap L
  have ht' := top_pullback_apply (fderiv ℝ (chart 2 O) x) B
  have hframe : ((0 : Fin 19).removeNth coordinateFrame) = L ∘ coordinateFrame :=
    funext fun i ↦ (faceLinear_frame _ i).symm
  unfold traceValue pullForm
  have he : faceMap 0 t (chart 2 O x) = chart 3 O (faceMap 0 t x) := congrFun (chart_time O t) x
  rw [hframe, ← he]
  change (A (f (chart 2 O x))) ((fderiv ℝ (chart 3 O) (f x) ∘ L) ∘ coordinateFrame) =
    (fderiv ℝ (chart 2 O) x).det * B coordinateFrame
  rw [← ht']
  apply congrArg (A (f (chart 2 O x)))
  funext i
  exact (DFunLike.congr_fun hh (coordinateFrame i)).symm

theorem integrableOn_traceValue {A : Field} (hA : GoodField A)
    (hchart : ∀ O, ∃ B, chartConditions O A B) {t : ℝ} (ht : t ∈ Icc 0 1) :
    IntegrableOn (traceValue A t) (domain 2) := by
  classical
  let := finite_orders
  have h : ∀ O, IntegrableOn (traceValue A t) (chart 2 O '' box 2) := by
    intro O
    obtain ⟨B,hB,he,_⟩ := hchart O
    have hs {x} (hx : x ∈ box 2) := smoothAt_chart 2 O (fun i ↦ ((mem_box.mp hx).2 i).1)
    have hi := (chart_injOn 2 O).mono (s₁ := box 2) (by intro x hx i; exact ((mem_box.mp hx).2 i).1)
    rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (box_isOpen 2).measurableSet
      (fun x hx ↦ ((hs hx).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt) hi]
    let z := (0 : Fin 19).removeNth coordinateFrame
    have hb : ContinuousOn (traceValue B t) (Icc 0 (upper 2)) := fun x hx ↦
      ((ContinuousAlternatingMap.apply ℝ _ ℝ z).continuous.continuousAt.comp
        ((hB _ (time_box ht hx)).continuousAt.comp (smooth_faceMap _ t).continuous.continuousAt)).continuousWithinAt
    have hbound : IntegrableOn (traceValue B t) (box 2) := (hb.integrableOn_compact isCompact_Icc).mono_set (box_subset_closed 2)
    have htval {x} (hx : x ∈ box 2) : traceValue B t x =
        (fderiv ℝ (chart 2 O) x).det * traceValue A t (chart 2 O x) := by
      have hp (k) := ((mem_box.mp hx).2 k).1
      rw [← trace_pull_chart A O t hp]
      exact congrArg (fun F ↦ F z) (he ⟨time_box ht (box_subset_closed 2 hx),ratios_time t x ▸ hp⟩)
    have hden : ContinuousOn (fun x ↦ |(fderiv ℝ (chart 2 O) x).det| • traceValue A t (chart 2 O x)) (box 2) := by
      intro x hx
      have hr := regular_chart 3 O (ratios_time t x ▸ (fun k ↦ ((mem_box.mp hx).2 k).1))
      have he' : faceMap 0 t (chart 2 O x) = chart 3 O (faceMap 0 t x) := congrFun (chart_time O t) x
      rw [← he'] at hr
      have ha := hA _ (closedDomain_time ht (domain_subset_closedDomain 2 (mapsTo_chart 2 O hx))) hr
      have htime : ContinuousAt (fun y ↦ faceMap (0 : Fin 19) t (chart 2 O y)) x :=
        (smooth_faceMap (0 : Fin 19) t).continuous.continuousAt.comp (hs hx).continuousAt
      have hal : ContinuousAt (A ∘ (fun y ↦ faceMap (0 : Fin 19) t (chart 2 O y))) x := ha.1.continuousAt.comp (f := fun y ↦ faceMap (0 : Fin 19) t (chart 2 O y)) htime
      have htrace : ContinuousAt (fun y ↦ traceValue A t (chart 2 O y)) x :=
        (ContinuousAlternatingMap.apply ℝ _ ℝ z).continuous.continuousAt.comp (f := A ∘ (fun y ↦ faceMap (0 : Fin 19) t (chart 2 O y))) hal
      exact (((ContinuousLinearMap.continuous_det.continuousAt.comp
        ((hs hx).continuousAt_fderiv (by simp))).abs).smul htrace).continuousWithinAt
    apply Integrable.mono hbound (hden.aestronglyMeasurable (box_isOpen 2).measurableSet)
    filter_upwards [ae_restrict_mem (μ := volume) (box_isOpen 2).measurableSet] with x hx
    simp [htval hx, Real.norm_eq_abs]
  apply (integrableOn_finite_iUnion.mpr h).mono_set_ae
  filter_upwards [ae_chart_cover 2] with x h hx
  exact mem_iUnion.mpr (h hx)

end
end Submission.Obl.Configuration__poweredAngularComparison.GapSector
