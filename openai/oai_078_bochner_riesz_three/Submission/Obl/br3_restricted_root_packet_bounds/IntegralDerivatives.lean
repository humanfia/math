import Mathlib

/-!
Differentiation of a compact parameter integral with uniform derivative
bounds. This is used for the divided difference of the phase gradient.
-/

namespace Submission.Obl.br3_restricted_root_packet_bounds

open MeasureTheory Set Filter
open scoped ContDiff Topology

set_option backward.isDefEq.respectTransparency false

variable {T E G : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Iterating the derivative in one variable preserves joint smoothness. -/
theorem contDiff_partial_iteratedFDeriv (F : T → E → G)
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) (n : ℕ) :
    ContDiff ℝ ∞ (fun q : T × E => iteratedFDeriv ℝ n (F q.1) q.2) := by
  induction n with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E G).symm.contDiff.comp hF
  | succ n ih =>
    have haux : ContDiff ℝ ∞ (fun q : (T × E) × E =>
        iteratedFDeriv ℝ n (F q.1.1) q.2) := by
      exact ih.comp ((contDiff_fst.fst).prodMk contDiff_snd)
    have hd : ContDiff ℝ ∞ (fun q : T × E =>
        fderiv ℝ (fun x => iteratedFDeriv ℝ n (F q.1) x) q.2) :=
      haux.fderiv contDiff_snd (by simp)
    exact (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (n + 1) => E) G).symm.contDiff.comp hd

variable [CompleteSpace G]

/-- Uniform bounds let every derivative pass through the integral over
`[0,1]`. All parameter values outside that interval are irrelevant. -/
theorem iteratedFDeriv_intervalIntegral (F : ℝ → E → G)
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) (B : ℕ → ℝ)
    (hB : ∀ n x t, t ∈ Icc (0 : ℝ) 1 →
      ‖iteratedFDeriv ℝ n (F t) x‖ ≤ B n) (n : ℕ) (x : E) :
    iteratedFDeriv ℝ n (fun y => ∫ t in (0 : ℝ)..1, F t y) x =
      ∫ t in (0 : ℝ)..1, iteratedFDeriv ℝ n (F t) x := by
  have hc (k : ℕ) : Continuous (fun q : ℝ × E => iteratedFDeriv ℝ k (F q.1) q.2) :=
    (contDiff_partial_iteratedFDeriv F hF k).continuous
  have hct (k : ℕ) (y : E) : Continuous (fun t => iteratedFDeriv ℝ k (F t) y) :=
    (hc k).comp (continuous_id.prodMk continuous_const)
  have hslice (t : ℝ) : ContDiff ℝ ∞ (F t) :=
    hF.comp (contDiff_const.prodMk contDiff_id)
  induction n generalizing x with
  | zero =>
    exact ((continuousMultilinearCurryFin0 ℝ E G).symm.toLinearIsometry.intervalIntegral_comp_comm
      (fun t => F t x)).symm
  | succ n ih =>
    let : NormedAddCommGroup (E [×n]→L[ℝ] G) := inferInstance
    let : NormedSpace ℝ (E [×n]→L[ℝ] G) := inferInstance
    let : NormedAddCommGroup (E →L[ℝ] E [×n]→L[ℝ] G) := inferInstance
    let : CompleteSpace (E →L[ℝ] E [×n]→L[ℝ] G) := inferInstance
    have hfD (y : E) : Continuous (fun t => fderiv ℝ (iteratedFDeriv ℝ n (F t)) y) := by
      simp only [fderiv_iteratedFDeriv, Function.comp_apply]
      exact (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (n + 1) => E) G).continuous.comp (hct (n + 1) y)
    have hd : HasFDerivAt
        (fun y => ∫ t in (0 : ℝ)..1, iteratedFDeriv ℝ n (F t) y)
        (∫ t in (0 : ℝ)..1, fderiv ℝ (iteratedFDeriv ℝ n (F t)) x) x := by
      apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
        (𝕜 := ℝ) (μ := volume) (a := (0 : ℝ)) (b := 1)
        (F := fun y t => iteratedFDeriv ℝ n (F t) y)
        (F' := fun y t => fderiv ℝ (iteratedFDeriv ℝ n (F t)) y)
        (s := Set.univ) (bound := fun _ => B (n + 1)) (by simp)
      · exact Eventually.of_forall fun y => (hct n y).aestronglyMeasurable
      · exact (hct n x).intervalIntegrable 0 1
      · exact (hfD x).aestronglyMeasurable
      · apply Eventually.of_forall
        intro t ht y hy
        rw [fderiv_iteratedFDeriv, Function.comp_apply, LinearIsometryEquiv.norm_map]
        apply hB
        have ht' : t ∈ Ioc (0 : ℝ) 1 := by simpa [uIoc_of_le zero_le_one] using ht
        exact Ioc_subset_Icc_self ht'
      · exact intervalIntegrable_const
      · apply Eventually.of_forall
        intro t ht y hy
        exact ((hslice t).differentiable_iteratedFDeriv (m := n) (by exact WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)) y).hasFDerivAt
    have heq : iteratedFDeriv ℝ n (fun y => ∫ t in (0 : ℝ)..1, F t y) =
        fun y => ∫ t in (0 : ℝ)..1, iteratedFDeriv ℝ n (F t) y := funext ih
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, heq, hd.fderiv]
    exact ((continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (n + 1) => E) G).symm.toLinearIsometry.intervalIntegral_comp_comm
        (fun t => fderiv ℝ (iteratedFDeriv ℝ n (F t)) x)).symm

/-- The compact parameter integral inherits the same derivative majorant. -/
theorem norm_iteratedFDeriv_intervalIntegral_le (F : ℝ → E → G)
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) (B : ℕ → ℝ)
    (hB : ∀ n x t, t ∈ Icc (0 : ℝ) 1 →
      ‖iteratedFDeriv ℝ n (F t) x‖ ≤ B n) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y => ∫ t in (0 : ℝ)..1, F t y) x‖ ≤ B n := by
  rw [iteratedFDeriv_intervalIntegral F hF B hB]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (C := B n)
    (f := fun t => iteratedFDeriv ℝ n (F t) x) (fun t ht =>
      hB n x t (by
        have ht' : t ∈ Ioc (0 : ℝ) 1 := by simpa [uIoc_of_le zero_le_one] using ht
        exact Ioc_subset_Icc_self ht'))
  simpa using h

/-- A contraction followed by an affine translation does not enlarge any
order of derivative of a uniformly bounded smooth class. -/
theorem norm_iteratedFDeriv_comp_affine_le (M : T → G) (hM : ContDiff ℝ ∞ M)
    (L : E →L[ℝ] T) (hL : ‖L‖ ≤ 1) (w : T) (B : ℕ → ℝ)
    (hB : ∀ n q, ‖iteratedFDeriv ℝ n M q‖ ≤ B n) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y => M (w + L y)) x‖ ≤ B n := by
  have ht : ContDiff ℝ ∞ (fun q : T => M (w + q)) :=
    hM.comp (contDiff_const.add contDiff_id)
  have heq : (fun y => M (w + L y)) = (fun q : T => M (w + q)) ∘ L := rfl
  rw [heq, L.iteratedFDeriv_comp_right ht x (by simp)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ n (fun q : T => M (w + q)) (L x)‖ *
        ∏ _ : Fin n, ‖L‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ n (fun q : T => M (w + q)) (L x)‖ * 1 := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hL)
    _ = ‖iteratedFDeriv ℝ n M (w + L x)‖ := by
      rw [iteratedFDeriv_comp_add_left, mul_one]
    _ ≤ _ := hB n _

end Submission.Obl.br3_restricted_root_packet_bounds
