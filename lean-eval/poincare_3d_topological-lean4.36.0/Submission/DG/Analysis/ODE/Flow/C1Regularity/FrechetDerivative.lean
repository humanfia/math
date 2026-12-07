-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/ODE/Flow/LinearODE/Variational.lean, DifferentialGeometry/Analysis/ODE/Flow/Defs.lean, DifferentialGeometry/Analysis/ODE/Flow/C1Regularity/VariationalSolutionOperator.lean, DifferentialGeometry/Analysis/ODE/Flow/C1Regularity/FrechetDerivative.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/ODE/Flow/LinearODE/Variational.lean ======
section


noncomputable section

open Set Function Filter Metric
open scoped Topology NNReal

namespace DifferentialGeometry
namespace Analysis
namespace ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def IsVariationalSolutionOn
    (f : ℝ → E → E) (α : ℝ → E) (δ : E) (t₀ : ℝ) (y : ℝ → E) (s : Set ℝ) : Prop :=
  y t₀ = δ ∧
    ∀ t ∈ s, HasDerivWithinAt y ((fderiv ℝ (f t) (α t)) (y t)) s t

def IsVariationalSolution
    (f : ℝ → E → E) (α : ℝ → E) (δ : E) (t₀ : ℝ) (y : ℝ → E) : Prop :=
  y t₀ = δ ∧
    ∀ t : ℝ, HasDerivAt y ((fderiv ℝ (f t) (α t)) (y t)) t

namespace IsVariationalSolutionOn

variable {f : ℝ → E → E} {α : ℝ → E} {δ : E} {t₀ : ℝ} {y : ℝ → E} {s : Set ℝ}

lemma initial (hy : IsVariationalSolutionOn f α δ t₀ y s) : y t₀ = δ := hy.1

lemma hasDerivWithinAt (hy : IsVariationalSolutionOn f α δ t₀ y s) :
    ∀ t ∈ s, HasDerivWithinAt y ((fderiv ℝ (f t) (α t)) (y t)) s t := hy.2

lemma mono {s' : Set ℝ} (hy : IsVariationalSolutionOn f α δ t₀ y s) (hs : s' ⊆ s) :
    IsVariationalSolutionOn f α δ t₀ y s' :=
  ⟨hy.1, fun t ht => (hy.2 t (hs ht)).mono hs⟩

lemma continuousOn (hy : IsVariationalSolutionOn f α δ t₀ y s) : ContinuousOn y s :=
  fun t ht => (hy.2 t ht).continuousWithinAt

lemma hasDerivAt_of_isOpen (hy : IsVariationalSolutionOn f α δ t₀ y s) (hs : IsOpen s)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivAt y ((fderiv ℝ (f t) (α t)) (y t)) t :=
  (hy.2 t ht).hasDerivAt (hs.mem_nhds ht)

end IsVariationalSolutionOn

namespace IsVariationalSolution

variable {f : ℝ → E → E} {α : ℝ → E} {δ : E} {t₀ : ℝ} {y : ℝ → E}

lemma initial (hy : IsVariationalSolution f α δ t₀ y) : y t₀ = δ := hy.1

lemma hasDerivAt (hy : IsVariationalSolution f α δ t₀ y) :
    ∀ t : ℝ, HasDerivAt y ((fderiv ℝ (f t) (α t)) (y t)) t := hy.2

lemma toIsVariationalSolutionOn (hy : IsVariationalSolution f α δ t₀ y) (s : Set ℝ) :
    IsVariationalSolutionOn f α δ t₀ y s :=
  ⟨hy.1, fun t _ => (hy.2 t).hasDerivWithinAt⟩

lemma continuous (hy : IsVariationalSolution f α δ t₀ y) : Continuous y :=
  continuous_iff_continuousAt.mpr (fun t => (hy.2 t).continuousAt)

end IsVariationalSolution

section Linearization

variable {f : ℝ → E → E} {α : ℝ → E} {s : Set ℝ} {u : Set E}

lemma fderiv_eq_comp_inr {f : ℝ → E → E} {p : ℝ × E}
    (hdiff_joint : DifferentiableAt ℝ (uncurry f) p) :
    fderiv ℝ (f p.1) p.2
      = (fderiv ℝ (uncurry f) p).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
  have hfd_joint : HasFDerivAt (uncurry f) (fderiv ℝ (uncurry f) p) p :=
    hdiff_joint.hasFDerivAt
  have hg : HasFDerivAt (fun y : E => ((p.1 : ℝ), y))
      (ContinuousLinearMap.inr ℝ ℝ E) p.2 := by
    have h1 : HasFDerivAt (fun _ : E => (p.1 : ℝ)) (0 : E →L[ℝ] ℝ) p.2 :=
      hasFDerivAt_const _ _
    have h2 : HasFDerivAt (fun y : E => y) (ContinuousLinearMap.id ℝ E) p.2 :=
      hasFDerivAt_id _
    have h3 := h1.prodMk h2
    have : (0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)
        = ContinuousLinearMap.inr ℝ ℝ E := by
      ext y <;> simp
    rw [this] at h3
    exact h3
  have hp_eq : ((p.1 : ℝ), p.2) = p := by ext <;> rfl
  have hfd_joint' :
      HasFDerivAt (uncurry f) (fderiv ℝ (uncurry f) p)
        ((fun y : E => ((p.1 : ℝ), y)) p.2) := by
    change HasFDerivAt (uncurry f) (fderiv ℝ (uncurry f) p) ((p.1, p.2))
    rw [hp_eq]
    exact hfd_joint
  have hcomp_raw :
      HasFDerivAt ((uncurry f) ∘ (fun y : E => ((p.1 : ℝ), y)))
        ((fderiv ℝ (uncurry f) p).comp (ContinuousLinearMap.inr ℝ ℝ E)) p.2 :=
    HasFDerivAt.comp p.2 hfd_joint' hg
  have huncurry_eq : (uncurry f) ∘ (fun y : E => ((p.1 : ℝ), y)) = f p.1 := by
    funext y; rfl
  rw [huncurry_eq] at hcomp_raw
  exact hcomp_raw.fderiv

lemma continuousOn_partialFDeriv_uncurry
    (hf : ContDiffOn ℝ 1 (uncurry f) (s ×ˢ u)) (hs : IsOpen s) (hu : IsOpen u) :
    ContinuousOn (fun p : ℝ × E => fderiv ℝ (f p.1) p.2) (s ×ˢ u) := by
  have hprod_open : IsOpen (s ×ˢ u) := hs.prod hu
  have hf_full :
      ContinuousOn (fun p : ℝ × E => fderiv ℝ (uncurry f) p) (s ×ˢ u) :=
    hf.continuousOn_fderiv_of_isOpen hprod_open le_rfl
  have hpartial_eq :
      EqOn (fun p : ℝ × E => fderiv ℝ (f p.1) p.2)
        (fun p : ℝ × E =>
          (fderiv ℝ (uncurry f) p).comp (ContinuousLinearMap.inr ℝ ℝ E))
        (s ×ˢ u) := by
      intro p hp
      have hp_open : (s ×ˢ u) ∈ 𝓝 p := hprod_open.mem_nhds hp
      have hdiff_joint : DifferentiableAt ℝ (uncurry f) p :=
        ((hf.contDiffAt hp_open).differentiableAt one_ne_zero)
      exact fderiv_eq_comp_inr hdiff_joint
  have hcomp_cont :
      ContinuousOn (fun p : ℝ × E =>
        (fderiv ℝ (uncurry f) p).comp (ContinuousLinearMap.inr ℝ ℝ E)) (s ×ˢ u) := by
    have hpostL : Continuous
        (fun M : (ℝ × E) →L[ℝ] E => M.comp (ContinuousLinearMap.inr ℝ ℝ E)) := by
      exact Continuous.clm_comp_const continuous_id (ContinuousLinearMap.inr ℝ ℝ E)
    exact hpostL.comp_continuousOn hf_full
  exact hcomp_cont.congr hpartial_eq

lemma continuousOn_fderiv_along_curve
    (hf : ContDiffOn ℝ 1 (uncurry f) (s ×ˢ u)) (hs : IsOpen s) (hu : IsOpen u)
    (hα : ContinuousOn α s) (hmem : ∀ t ∈ s, α t ∈ u) :
    ContinuousOn (fun t => fderiv ℝ (f t) (α t)) s := by
  have hpartial := continuousOn_partialFDeriv_uncurry hf hs hu
  have hcont_curve : ContinuousOn (fun t : ℝ => (t, α t)) s :=
    continuousOn_id.prodMk hα
  have hmaps : MapsTo (fun t : ℝ => (t, α t)) s (s ×ˢ u) := fun t ht => ⟨ht, hmem t ht⟩
  exact hpartial.comp hcont_curve hmaps

lemma exists_bound_fderiv_along_curve_Icc {tmin tmax : ℝ}
    (hf : ContDiffOn ℝ 1 (uncurry f) (s ×ˢ u)) (hs : IsOpen s) (hu : IsOpen u)
    (hα : ContinuousOn α s) (hmem : ∀ t ∈ s, α t ∈ u)
    (hsub : Icc tmin tmax ⊆ s) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc tmin tmax, ‖fderiv ℝ (f t) (α t)‖ ≤ M := by
  rcases le_or_gt tmin tmax with hle | hlt
  · have hcont : ContinuousOn (fun t => fderiv ℝ (f t) (α t)) s :=
      continuousOn_fderiv_along_curve hf hs hu hα hmem
    have hcont' : ContinuousOn (fun t => fderiv ℝ (f t) (α t)) (Icc tmin tmax) :=
      hcont.mono hsub
    have hcont_norm : ContinuousOn (fun t => ‖fderiv ℝ (f t) (α t)‖) (Icc tmin tmax) :=
      continuous_norm.comp_continuousOn hcont'
    have hcpt : IsCompact (Icc tmin tmax) := isCompact_Icc
    have hne : (Icc tmin tmax).Nonempty := ⟨tmin, left_mem_Icc.mpr hle⟩
    rcases hcpt.exists_isMaxOn hne hcont_norm with ⟨t₁, _, ht₁_max⟩
    exact ⟨‖fderiv ℝ (f t₁) (α t₁)‖, norm_nonneg _, fun t ht => ht₁_max ht⟩
  · refine ⟨0, le_rfl, fun t ht => ?_⟩
    exact absurd (lt_of_le_of_lt ht.1 (lt_of_le_of_lt ht.2 hlt)) (lt_irrefl _)

end Linearization

section Uniqueness

variable {f : ℝ → E → E} {α : ℝ → E} {δ : E} {t₀ : ℝ}

theorem IsVariationalSolutionOn.unique_Ioo {a b : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    {y₁ y₂ : ℝ → E}
    (h₁ : IsVariationalSolutionOn f α δ t₀ y₁ (Ioo a b))
    (h₂ : IsVariationalSolutionOn f α δ t₀ y₂ (Ioo a b))
    (hcont : ContinuousOn (fun t => fderiv ℝ (f t) (α t)) (Ioo a b)) :
    EqOn y₁ y₂ (Ioo a b) := by
  intro t ht
  set A : ℝ → E →L[ℝ] E := fun t => fderiv ℝ (f t) (α t) with hA_def
  let v : ℝ → E → E := fun t y => (A t) y
  set a' := (a + min t t₀) / 2 with ha'
  set b' := (b + max t t₀) / 2 with hb'
  have hmin_lt : a < min t t₀ := lt_min ht.1 ht₀.1
  have hmax_lt : max t t₀ < b := max_lt ht.2 ht₀.2
  have hmin_le_t : min t t₀ ≤ t := min_le_left _ _
  have hmin_le_t₀ : min t t₀ ≤ t₀ := min_le_right _ _
  have ht_le_max : t ≤ max t t₀ := le_max_left _ _
  have ht₀_le_max : t₀ ≤ max t t₀ := le_max_right _ _
  have ha'_lt_min : a' < min t t₀ := by rw [ha']; linarith
  have ha_lt_a' : a < a' := by rw [ha']; linarith
  have hmax_lt_b' : max t t₀ < b' := by rw [hb']; linarith
  have hb'_lt_b : b' < b := by rw [hb']; linarith
  have hsub : Ioo a' b' ⊆ Ioo a b := fun s hs =>
    ⟨lt_trans ha_lt_a' hs.1, lt_trans hs.2 hb'_lt_b⟩
  have ht_mem' : t ∈ Ioo a' b' :=
    ⟨lt_of_lt_of_le ha'_lt_min hmin_le_t, lt_of_le_of_lt ht_le_max hmax_lt_b'⟩
  have ht₀_mem' : t₀ ∈ Ioo a' b' :=
    ⟨lt_of_lt_of_le ha'_lt_min hmin_le_t₀, lt_of_le_of_lt ht₀_le_max hmax_lt_b'⟩
  have hab_le : a' ≤ b' := le_of_lt (lt_trans ha'_lt_min (lt_of_le_of_lt hmin_le_t
    (lt_of_lt_of_le ht_mem'.2 (le_refl _))))
  have hIcc_sub : Icc a' b' ⊆ Ioo a b := fun s hs =>
    ⟨lt_of_lt_of_le ha_lt_a' hs.1, lt_of_le_of_lt hs.2 hb'_lt_b⟩
  have hbd : ∃ M : ℝ, 0 ≤ M ∧ ∀ τ ∈ Icc a' b', ‖A τ‖ ≤ M := by
    have hcont' : ContinuousOn A (Icc a' b') := hcont.mono hIcc_sub
    have hcont_norm : ContinuousOn (fun τ => ‖A τ‖) (Icc a' b') :=
      continuous_norm.comp_continuousOn hcont'
    have hcpt : IsCompact (Icc a' b') := isCompact_Icc
    have hne : (Icc a' b').Nonempty := ⟨a', left_mem_Icc.mpr hab_le⟩
    rcases hcpt.exists_isMaxOn hne hcont_norm with ⟨τ₁, _, hτ₁_max⟩
    exact ⟨‖A τ₁‖, norm_nonneg _, fun τ hτ => hτ₁_max hτ⟩
  obtain ⟨M, hM_nn, hMbd⟩ := hbd
  let K : ℝ≥0 := ⟨M, hM_nn⟩
  have hv_lip : ∀ τ ∈ Ioo a' b', LipschitzOnWith K (v τ) univ := by
    intro τ hτ
    have hlip : LipschitzWith K (A τ) :=
      (A τ).lipschitzWith_of_opNorm_le (hMbd τ (Ioo_subset_Icc_self hτ))
    exact (LipschitzWith.lipschitzOnWith (s := (univ : Set E)) hlip)
  have hy₁_d : ∀ τ ∈ Ioo a' b',
      HasDerivAt y₁ ((A τ) (y₁ τ)) τ := by
    intro τ hτ
    exact (h₁.2 τ (hsub hτ)).hasDerivAt (isOpen_Ioo.mem_nhds (hsub hτ))
  have hy₂_d : ∀ τ ∈ Ioo a' b',
      HasDerivAt y₂ ((A τ) (y₂ τ)) τ := by
    intro τ hτ
    exact (h₂.2 τ (hsub hτ)).hasDerivAt (isOpen_Ioo.mem_nhds (hsub hτ))
  exact (ODE_solution_unique_of_mem_Ioo (v := v) (s := fun _ => univ) (K := K)
    hv_lip ht₀_mem'
    (fun τ hτ => ⟨hy₁_d τ hτ, mem_univ _⟩)
    (fun τ hτ => ⟨hy₂_d τ hτ, mem_univ _⟩)
    (by rw [h₁.1, h₂.1])) ht_mem'

end Uniqueness

section Existence

variable [CompleteSpace E]

theorem exists_isVariationalSolutionOn_Ioo_local
    {f : ℝ → E → E} {α : ℝ → E} {s : Set ℝ} {u : Set E}
    (hf : ContDiffOn ℝ 1 (uncurry f) (s ×ˢ u)) (hs : IsOpen s) (hu : IsOpen u)
    (hα : ContinuousOn α s) (hmem : ∀ t ∈ s, α t ∈ u)
    (t₀ : ℝ) (ht₀ : t₀ ∈ s) (δ : E) :
    ∃ ε : ℝ, 0 < ε ∧ Ioo (t₀ - ε) (t₀ + ε) ⊆ s ∧
      ∃ y : ℝ → E, IsVariationalSolutionOn f α δ t₀ y (Ioo (t₀ - ε) (t₀ + ε)) := by
  have hA_cont : ContinuousOn (fun t => fderiv ℝ (f t) (α t)) s :=
    continuousOn_fderiv_along_curve hf hs hu hα hmem
  rcases Metric.mem_nhds_iff.mp (hs.mem_nhds ht₀) with ⟨ε₀, hε₀, hball⟩
  set ε := ε₀ / 2 with hε_def
  have hε : 0 < ε := by positivity
  have hε_lt : ε < ε₀ := half_lt_self hε₀
  have hIcc_sub_ball : Icc (t₀ - ε) (t₀ + ε) ⊆ Metric.ball t₀ ε₀ := by
    intro τ hτ
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    refine ⟨?_, ?_⟩
    · linarith [hτ.1, hε_lt]
    · linarith [hτ.2, hε_lt]
  have hIcc_sub_s : Icc (t₀ - ε) (t₀ + ε) ⊆ s := hIcc_sub_ball.trans hball
  obtain ⟨M, hM_nn, hMbd⟩ :=
    exists_bound_fderiv_along_curve_Icc hf hs hu hα hmem hIcc_sub_s
  set A : ℝ → E →L[ℝ] E := fun t => fderiv ℝ (f t) (α t) with hA_def
  set v : ℝ → E → E := fun t y => (A t) y with hv_def
  set r : ℝ := ‖δ‖ with hr_def
  have hr_nn : 0 ≤ r := norm_nonneg _
  set a : ℝ := r + 1 with ha_def
  have ha_pos : 0 < a := by linarith
  set ε' : ℝ := min ε (1 / (M * a + 1)) with hε'_def
  have hε' : 0 < ε' := by
    apply lt_min hε
    apply div_pos one_pos
    have : 0 ≤ M * a := mul_nonneg hM_nn (le_of_lt ha_pos)
    linarith
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  have hMa_eps' : M * a * ε' ≤ 1 := by
    have h1 : ε' ≤ 1 / (M * a + 1) := min_le_right _ _
    have hMa_nn : 0 ≤ M * a := mul_nonneg hM_nn (le_of_lt ha_pos)
    have hMa1_pos : 0 < M * a + 1 := by linarith
    have h2 : M * a * ε' ≤ M * a * (1 / (M * a + 1)) :=
      mul_le_mul_of_nonneg_left h1 hMa_nn
    have h3 : M * a * (1 / (M * a + 1)) = M * a / (M * a + 1) := by ring
    have h4 : M * a / (M * a + 1) ≤ 1 := by
      rw [div_le_one hMa1_pos]; linarith
    linarith
  let tmin : ℝ := t₀ - ε'
  let tmax : ℝ := t₀ + ε'
  have htmin_le_tmax : tmin ≤ tmax := by
    change t₀ - ε' ≤ t₀ + ε'; linarith
  let t₀Icc : Icc tmin tmax := ⟨t₀, by exact ⟨by change t₀ - ε' ≤ t₀; linarith,
    by change t₀ ≤ t₀ + ε'; linarith⟩⟩
  have hIcc_sub_eps : Icc tmin tmax ⊆ Icc (t₀ - ε) (t₀ + ε) := by
    intro τ hτ
    refine ⟨?_, ?_⟩
    · exact le_trans (by change t₀ - ε ≤ t₀ - ε'; linarith) hτ.1
    · exact le_trans hτ.2 (by change t₀ + ε' ≤ t₀ + ε; linarith)
  let aN : ℝ≥0 := ⟨a, le_of_lt ha_pos⟩
  let rN : ℝ≥0 := ⟨r, hr_nn⟩
  let LN : ℝ≥0 := ⟨M * a, mul_nonneg hM_nn (le_of_lt ha_pos)⟩
  let KN : ℝ≥0 := ⟨M, hM_nn⟩
  have hpl : IsPicardLindelof v t₀Icc (0 : E) aN rN LN KN := by
    refine
    { lipschitzOnWith := ?_,
      continuousOn := ?_,
      norm_le := ?_,
      mul_max_le := ?_ }
    · intro τ hτ
      have hτ_eps : τ ∈ Icc (t₀ - ε) (t₀ + ε) := hIcc_sub_eps hτ
      have hlip : LipschitzWith KN (A τ) :=
        (A τ).lipschitzWith_of_opNorm_le (hMbd τ hτ_eps)
      exact LipschitzWith.lipschitzOnWith (s := closedBall (0 : E) aN) hlip
    · intro y _
      have hsub : Icc tmin tmax ⊆ s := hIcc_sub_eps.trans hIcc_sub_s
      have hA_cont' : ContinuousOn A (Icc tmin tmax) := hA_cont.mono hsub
      have happly : Continuous (fun B : E →L[ℝ] E => B y) :=
        (ContinuousLinearMap.apply ℝ E y).continuous
      exact happly.comp_continuousOn hA_cont'
    · intro τ hτ y hy
      have hτ_eps : τ ∈ Icc (t₀ - ε) (t₀ + ε) := hIcc_sub_eps hτ
      have hA_norm : ‖A τ‖ ≤ M := hMbd τ hτ_eps
      have hy_norm : ‖y‖ ≤ a := by
        rw [mem_closedBall_zero_iff] at hy
        change ‖y‖ ≤ a at hy
        exact hy
      change ‖v τ y‖ ≤ (LN : ℝ)
      calc ‖v τ y‖ = ‖(A τ) y‖ := rfl
        _ ≤ ‖A τ‖ * ‖y‖ := (A τ).le_opNorm y
        _ ≤ M * a := mul_le_mul hA_norm hy_norm (norm_nonneg _) hM_nn
    · change (LN : ℝ) * max (tmax - t₀) (t₀ - tmin) ≤ (aN : ℝ) - (rN : ℝ)
      have hmax_eq : max (tmax - t₀) (t₀ - tmin) = ε' := by
        have h1 : tmax - t₀ = ε' := by change (t₀ + ε') - t₀ = ε'; ring
        have h2 : t₀ - tmin = ε' := by change t₀ - (t₀ - ε') = ε'; ring
        rw [h1, h2]; exact max_self _
      rw [hmax_eq]
      have hLrhs : (aN : ℝ) - (rN : ℝ) = 1 := by change a - r = 1; rw [ha_def]; ring
      rw [hLrhs]
      change M * a * ε' ≤ 1
      exact hMa_eps'
  have hδ_mem : δ ∈ closedBall (0 : E) rN := by
    rw [mem_closedBall_zero_iff]
    change ‖δ‖ ≤ r
    rfl
  obtain ⟨y, hy_initial, hy_deriv⟩ :=
    hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt hδ_mem
  refine ⟨ε', hε', ?_, y, hy_initial, ?_⟩
  · intro τ hτ
    apply hIcc_sub_s
    refine ⟨le_of_lt ?_, le_of_lt ?_⟩
    · exact lt_of_le_of_lt (by change t₀ - ε ≤ t₀ - ε'; linarith) hτ.1
    · exact lt_of_lt_of_le hτ.2 (by change t₀ + ε' ≤ t₀ + ε; linarith)
  · intro τ hτ
    have hτ_Icc : τ ∈ Icc tmin tmax :=
      ⟨le_of_lt hτ.1, le_of_lt hτ.2⟩
    have hd := hy_deriv τ hτ_Icc
    have hsub_set : Ioo (t₀ - ε') (t₀ + ε') ⊆ Icc tmin tmax :=
      Ioo_subset_Icc_self
    have hd' := hd.mono hsub_set
    have hτ_open : Ioo (t₀ - ε') (t₀ + ε') ∈ 𝓝 τ := isOpen_Ioo.mem_nhds hτ
    exact (hd'.hasDerivAt hτ_open).hasDerivWithinAt

end Existence

section Linearity

variable {f : ℝ → E → E} {α : ℝ → E} {t₀ : ℝ}

theorem IsVariationalSolutionOn.linear_combination
    {δ₁ δ₂ : E} {c₁ c₂ : ℝ} {y₁ y₂ : ℝ → E} {s : Set ℝ}
    (h₁ : IsVariationalSolutionOn f α δ₁ t₀ y₁ s)
    (h₂ : IsVariationalSolutionOn f α δ₂ t₀ y₂ s) :
    IsVariationalSolutionOn f α (c₁ • δ₁ + c₂ • δ₂) t₀
      (fun t => c₁ • y₁ t + c₂ • y₂ t) s := by
  refine ⟨?_, ?_⟩
  · simp [h₁.1, h₂.1]
  · intro t ht
    have hd₁ := h₁.2 t ht
    have hd₂ := h₂.2 t ht
    have hd_sum : HasDerivWithinAt (fun t => c₁ • y₁ t + c₂ • y₂ t)
        (c₁ • ((fderiv ℝ (f t) (α t)) (y₁ t)) + c₂ • ((fderiv ℝ (f t) (α t)) (y₂ t))) s t :=
      (hd₁.const_smul c₁).add (hd₂.const_smul c₂)
    have hlin :
        (fderiv ℝ (f t) (α t)) (c₁ • y₁ t + c₂ • y₂ t)
          = c₁ • ((fderiv ℝ (f t) (α t)) (y₁ t))
              + c₂ • ((fderiv ℝ (f t) (α t)) (y₂ t)) := by
      simp [map_add]
    rw [hlin]
    exact hd_sum

theorem IsVariationalSolutionOn.const_smul
    {δ : E} {c : ℝ} {y : ℝ → E} {s : Set ℝ}
    (h : IsVariationalSolutionOn f α δ t₀ y s) :
    IsVariationalSolutionOn f α (c • δ) t₀ (fun t => c • y t) s := by
  have h₂ : IsVariationalSolutionOn f α (0 : E) t₀ (fun _ => (0 : E)) s := by
    refine ⟨by simp, ?_⟩
    intro t _
    have hz : ((fderiv ℝ (f t) (α t)) (0 : E)) = 0 := by simp
    rw [hz]
    exact hasDerivWithinAt_const t s (0 : E)
  have hcomb := h.linear_combination (c₁ := c) (c₂ := 0) h₂
  simpa using hcomb

theorem IsVariationalSolutionOn.add
    {δ₁ δ₂ : E} {y₁ y₂ : ℝ → E} {s : Set ℝ}
    (h₁ : IsVariationalSolutionOn f α δ₁ t₀ y₁ s)
    (h₂ : IsVariationalSolutionOn f α δ₂ t₀ y₂ s) :
    IsVariationalSolutionOn f α (δ₁ + δ₂) t₀ (fun t => y₁ t + y₂ t) s := by
  have hcomb := h₁.linear_combination (c₁ := 1) (c₂ := 1) h₂
  simpa using hcomb

theorem IsVariationalSolutionOn.zero
    {s : Set ℝ} :
    IsVariationalSolutionOn f α (0 : E) t₀ (fun _ => (0 : E)) s := by
  refine ⟨by simp, ?_⟩
  intro t _
  have hz : ((fderiv ℝ (f t) (α t)) (0 : E)) = 0 := by simp
  rw [hz]
  exact hasDerivWithinAt_const t s (0 : E)

end Linearity

end ODE
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/ODE/Flow/LinearODE/Variational.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/Flow/Defs.lean ======
section



noncomputable section

open Set Function Filter Metric Asymptotics
open scoped Topology NNReal

namespace DifferentialGeometry
namespace Analysis
namespace ODE
namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

structure IsLocalFlow (f : ℝ → E → E) (t₀ : ℝ) (x₀ : E) (r : ℝ≥0) (tmin tmax : ℝ)
    (Φ : E × ℝ → E) : Prop where
  minTime_le_initial : tmin ≤ t₀
  initial_le_maxTime : t₀ ≤ tmax
  apply_initial : ∀ x ∈ closedBall x₀ r, Φ ⟨x, t₀⟩ = x
  hasDerivWithinAt : ∀ x ∈ closedBall x₀ r, ∀ t ∈ Icc tmin tmax,
    HasDerivWithinAt (fun s => Φ ⟨x, s⟩) (f t (Φ ⟨x, t⟩)) (Icc tmin tmax) t
  continuousOn : ContinuousOn Φ (closedBall x₀ r ×ˢ Icc tmin tmax)
  exists_lipschitz : ∃ L' : ℝ≥0, ∀ t ∈ Icc tmin tmax,
    LipschitzOnWith L' (fun x : E => Φ ⟨x, t⟩) (closedBall x₀ r)

namespace IsLocalFlow

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

omit [CompleteSpace E] in
lemma t₀_mem_Icc (h : IsLocalFlow f t₀ x₀ r tmin tmax Φ) : t₀ ∈ Icc tmin tmax :=
  ⟨h.minTime_le_initial, h.initial_le_maxTime⟩

omit [CompleteSpace E] in
lemma orbit_continuousOn (h : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (x : E) (hx : x ∈ closedBall x₀ r) :
    ContinuousOn (fun t : ℝ => Φ ⟨x, t⟩) (Icc tmin tmax) :=
  fun t ht => (h.hasDerivWithinAt x hx t ht).continuousWithinAt

end IsLocalFlow

omit [CompleteSpace E] in
lemma exists_isPicardLindelof_of_contDiffAt
    (f : ℝ → E → E) {t₀ : ℝ} {x₀ : E}
    (hf : ContDiffAt ℝ 1 (uncurry f) (t₀, x₀)) :
    ∃ (ε : ℝ) (hε : 0 < ε) (a r L K : ℝ≥0) (_ : 0 < r),
      IsPicardLindelof f (tmin := t₀ - ε) (tmax := t₀ + ε)
        ⟨t₀, by simp [le_of_lt hε]⟩ x₀ a r L K := by
  obtain ⟨K₀, sNhd, hsNhd, hl⟩ := hf.exists_lipschitzOnWith
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp hsNhd
  set Lf := K₀ * ρ + ‖uncurry f (t₀, x₀)‖ + 1 with hLf_def
  have hLf_pos : 0 < Lf := by positivity
  have hLf_nn : 0 ≤ Lf := le_of_lt hLf_pos
  set a₀ : ℝ := ρ / 4 with ha₀_def
  have ha₀_pos : 0 < a₀ := by positivity
  have ha₀_nn : 0 ≤ a₀ := le_of_lt ha₀_pos
  have ha₀_le_half : a₀ ≤ ρ / 2 := by
    rw [ha₀_def]; linarith
  have hpair_in_sNhd :
      ∀ (p : ℝ × E), dist p (t₀, x₀) ≤ ρ / 2 → p ∈ sNhd := by
    intro p hp
    apply hρ_sub
    rw [Metric.mem_ball]
    linarith
  have hb_uncurry : ∀ (p : ℝ × E), dist p (t₀, x₀) ≤ ρ / 2 → ‖uncurry f p‖ ≤ Lf := by
    intro p hp
    have hp_in : p ∈ sNhd := hpair_in_sNhd p hp
    have h_base : (t₀, x₀) ∈ sNhd := hρ_sub (mem_ball_self hρ_pos)
    calc ‖uncurry f p‖
        ≤ ‖uncurry f p - uncurry f (t₀, x₀)‖ + ‖uncurry f (t₀, x₀)‖ := norm_le_norm_sub_add _ _
      _ ≤ K₀ * dist p (t₀, x₀) + ‖uncurry f (t₀, x₀)‖ := by
          gcongr
          rw [dist_eq_norm]
          exact hl.norm_sub_le hp_in h_base
      _ ≤ K₀ * ρ + ‖uncurry f (t₀, x₀)‖ := by gcongr; linarith
      _ ≤ Lf := le_add_of_nonneg_right zero_le_one
  have hpair_in_iff :
      ∀ (t : ℝ) (x : E), t ∈ Icc (t₀ - a₀) (t₀ + a₀) → dist x x₀ ≤ a₀ →
        dist ((t, x) : ℝ × E) (t₀, x₀) ≤ ρ / 2 := by
    intro t x ht hx
    rw [Prod.dist_eq]
    have htd : dist t t₀ ≤ a₀ := by
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hmx : max (dist t t₀) (dist x x₀) ≤ a₀ := max_le htd hx
    linarith
  let aN : ℝ≥0 := ⟨a₀, ha₀_nn⟩
  let rN : ℝ≥0 := ⟨a₀ / 2, by positivity⟩
  let LN : ℝ≥0 := ⟨Lf, hLf_nn⟩
  have hb' : ∀ t ∈ Icc (t₀ - a₀) (t₀ + a₀), ∀ x ∈ closedBall x₀ aN, ‖f t x‖ ≤ Lf := by
    intro t ht x hx
    have hx' : dist x x₀ ≤ a₀ := by
      have : dist x x₀ ≤ (aN : ℝ) := mem_closedBall.mp hx
      change dist x x₀ ≤ a₀ at this
      exact this
    have h_dist : dist ((t, x) : ℝ × E) (t₀, x₀) ≤ ρ / 2 := hpair_in_iff t x ht hx'
    exact hb_uncurry (t, x) h_dist
  have hLip : ∀ t ∈ Icc (t₀ - a₀) (t₀ + a₀),
      LipschitzOnWith K₀ (f t) (closedBall x₀ aN) := by
    intro t ht
    refine LipschitzOnWith.of_dist_le_mul ?_
    intro x hx y hy
    have hxd : dist x x₀ ≤ a₀ := by
      have : dist x x₀ ≤ (aN : ℝ) := mem_closedBall.mp hx
      change dist x x₀ ≤ a₀ at this
      exact this
    have hyd : dist y x₀ ≤ a₀ := by
      have : dist y x₀ ≤ (aN : ℝ) := mem_closedBall.mp hy
      change dist y x₀ ≤ a₀ at this
      exact this
    have hpx_d : dist ((t, x) : ℝ × E) (t₀, x₀) ≤ ρ / 2 := hpair_in_iff t x ht hxd
    have hpy_d : dist ((t, y) : ℝ × E) (t₀, x₀) ≤ ρ / 2 := hpair_in_iff t y ht hyd
    have hpx_in : ((t, x) : ℝ × E) ∈ sNhd := hpair_in_sNhd _ hpx_d
    have hpy_in : ((t, y) : ℝ × E) ∈ sNhd := hpair_in_sNhd _ hpy_d
    have hdist : dist ((t, x) : ℝ × E) (t, y) = dist x y := by
      rw [Prod.dist_eq]; simp [dist_self]
    have hdle : dist (uncurry f (t, x)) (uncurry f (t, y)) ≤ K₀ * dist ((t, x) : ℝ × E) (t, y) :=
      hl.dist_le_mul _ hpx_in _ hpy_in
    rw [hdist] at hdle
    change dist (uncurry f (t, x)) (uncurry f (t, y)) ≤ K₀ * dist x y
    exact hdle
  have hcontT : ∀ x ∈ closedBall x₀ aN,
      ContinuousOn (fun t => f t x) (Icc (t₀ - a₀) (t₀ + a₀)) := by
    intro x hx
    have hxd : dist x x₀ ≤ a₀ := by
      have : dist x x₀ ≤ (aN : ℝ) := mem_closedBall.mp hx
      change dist x x₀ ≤ a₀ at this
      exact this
    have h_cont : ContinuousOn (uncurry f) sNhd := hl.continuousOn
    have hcomp : ContinuousOn (fun t : ℝ => (t, x)) (Icc (t₀ - a₀) (t₀ + a₀)) :=
      continuousOn_id.prodMk continuousOn_const
    have hmaps : MapsTo (fun t : ℝ => (t, x)) (Icc (t₀ - a₀) (t₀ + a₀))
        sNhd := fun t ht => hpair_in_sNhd _ (hpair_in_iff t x ht hxd)
    exact h_cont.comp hcomp hmaps
  set ε := min a₀ (a₀ / (2 * (Lf + 1))) with hε_def
  have hε_pos : 0 < ε := by
    apply lt_min ha₀_pos
    apply div_pos ha₀_pos
    have : (0 : ℝ) < Lf + 1 := by linarith
    linarith
  have hε_le_a : ε ≤ a₀ := min_le_left _ _
  have hε_le_quotient : ε ≤ a₀ / (2 * (Lf + 1)) := min_le_right _ _
  have hLf_eps : Lf * ε ≤ a₀ / 2 := by
    have h1 : Lf * ε ≤ Lf * (a₀ / (2 * (Lf + 1))) :=
      mul_le_mul_of_nonneg_left hε_le_quotient hLf_nn
    have h2 : Lf * (a₀ / (2 * (Lf + 1))) = (Lf / (Lf + 1)) * (a₀ / 2) := by
      field_simp
    have h3 : Lf / (Lf + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have h4 : (Lf / (Lf + 1)) * (a₀ / 2) ≤ 1 * (a₀ / 2) :=
      mul_le_mul_of_nonneg_right h3 (by linarith)
    linarith
  have hsub_t : Icc (t₀ - ε) (t₀ + ε) ⊆ Icc (t₀ - a₀) (t₀ + a₀) := by
    intro t ht
    refine ⟨by linarith [ht.1, hε_le_a], by linarith [ht.2, hε_le_a]⟩
  refine ⟨ε, hε_pos, aN, rN, LN, K₀, ?_, ?_⟩
  · change (0 : ℝ) < a₀ / 2
    positivity
  refine
  { lipschitzOnWith := ?_,
    continuousOn := ?_,
    norm_le := ?_,
    mul_max_le := ?_ }
  · intro t ht
    exact hLip t (hsub_t ht)
  · intro x hx
    exact (hcontT x hx).mono hsub_t
  · intro t ht x hx
    exact hb' t (hsub_t ht) x hx
  · change (LN : ℝ) * max ((t₀ + ε) - t₀) (t₀ - (t₀ - ε)) ≤ (aN : ℝ) - (rN : ℝ)
    have hmax : max ((t₀ + ε) - t₀) (t₀ - (t₀ - ε)) = ε := by
      have h1 : (t₀ + ε) - t₀ = ε := by ring
      have h2 : t₀ - (t₀ - ε) = ε := by ring
      rw [h1, h2, max_self]
    have h_a_sub_r : (aN : ℝ) - (rN : ℝ) = a₀ / 2 := by
      change a₀ - a₀ / 2 = a₀ / 2; ring
    rw [hmax, h_a_sub_r]
    change Lf * ε ≤ a₀ / 2
    exact hLf_eps

omit [CompleteSpace E] in
lemma exists_isPicardLindelof_of_contDiffOn_univ
    (f : ℝ → E → E) (hf : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    (t₀ : ℝ) (x₀ : E) :
    ∃ (ε : ℝ) (hε : 0 < ε) (a r L K : ℝ≥0) (_ : 0 < r),
      IsPicardLindelof f (tmin := t₀ - ε) (tmax := t₀ + ε)
        ⟨t₀, by simp [le_of_lt hε]⟩ x₀ a r L K :=
  exists_isPicardLindelof_of_contDiffAt f
    (hf.contDiffAt (IsOpen.mem_nhds isOpen_univ (mem_univ _)))

theorem exists_isLocalFlow_of_contDiffAt
    (f : ℝ → E → E) {t₀ : ℝ} {x₀ : E}
    (hf : ContDiffAt ℝ 1 (uncurry f) (t₀, x₀)) :
    ∃ (r : ℝ≥0) (ε : ℝ) (_ : 0 < r) (_ : 0 < ε) (Φ : E × ℝ → E),
      IsLocalFlow f t₀ x₀ r (t₀ - ε) (t₀ + ε) Φ := by
  obtain ⟨ε, hε, a, r, _, _, hr, hpl⟩ := exists_isPicardLindelof_of_contDiffAt f hf
  obtain ⟨Φlip, hΦ₁, L', hΦ_lip⟩ :=
    hpl.exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith
  set Φ : E × ℝ → E := uncurry Φlip with hΦ_def
  have hΦ_cont : ContinuousOn Φ (closedBall x₀ r ×ˢ Icc (t₀ - ε) (t₀ + ε)) := by
    apply continuousOn_prod_of_continuousOn_lipschitzOnWith _ L' _ hΦ_lip
    exact fun x hx => HasDerivWithinAt.continuousOn (hΦ₁ x hx).2
  refine ⟨r, ε, hr, hε, Φ, ?_⟩
  refine
  { minTime_le_initial := by linarith,
    initial_le_maxTime := by linarith,
    apply_initial := fun x hx => (hΦ₁ x hx).1,
    hasDerivWithinAt := fun x hx t ht => (hΦ₁ x hx).2 t ht,
    continuousOn := hΦ_cont,
    exists_lipschitz := ⟨L', hΦ_lip⟩ }

theorem exists_isLocalFlow_of_contDiffOn_univ
    (f : ℝ → E → E) (hf : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    (t₀ : ℝ) (x₀ : E) :
    ∃ (r : ℝ≥0) (ε : ℝ) (_ : 0 < r) (_ : 0 < ε) (Φ : E × ℝ → E),
      IsLocalFlow f t₀ x₀ r (t₀ - ε) (t₀ + ε) Φ :=
  exists_isLocalFlow_of_contDiffAt f
    (hf.contDiffAt (IsOpen.mem_nhds isOpen_univ (mem_univ _)))

theorem exists_isIntegralCurveAt_of_contDiffAt
    {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E}
    (hf : ContDiffAt ℝ 1 (uncurry f) (t₀, x₀)) :
    ∃ γ : ℝ → E, IsIntegralCurveAt γ f t₀ ∧ γ t₀ = x₀ := by
  obtain ⟨r, ε, hr, hε, Φ, hΦ⟩ := exists_isLocalFlow_of_contDiffAt f hf
  refine ⟨fun t => Φ (x₀, t), ?_, hΦ.apply_initial x₀ (mem_closedBall_self hr.le)⟩
  apply IsIntegralCurveOn.isIntegralCurveAt (s := Icc (t₀ - ε) (t₀ + ε))
  · exact hΦ.hasDerivWithinAt x₀ (mem_closedBall_self hr.le)
  · exact Icc_mem_nhds (by linarith) (by linarith)

namespace IsLocalFlow

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

omit [CompleteSpace E] in
lemma continuousOn_fderiv_along_orbit
    (hflow : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    (x : E) (hx : x ∈ closedBall x₀ r) :
    ContinuousOn (fun t => fderiv ℝ (f t) (Φ ⟨x, t⟩)) (Icc tmin tmax) := by
  have hpartial : ContinuousOn (fun p : ℝ × E => fderiv ℝ (f p.1) p.2)
      (Set.univ : Set (ℝ × E)) := by
    have h := continuousOn_partialFDeriv_uncurry (f := f)
      (s := (Set.univ : Set ℝ)) (u := (Set.univ : Set E))
      (by rwa [Set.univ_prod_univ]) isOpen_univ isOpen_univ
    rwa [Set.univ_prod_univ] at h
  have horbit : ContinuousOn (fun t : ℝ => (t, Φ ⟨x, t⟩)) (Icc tmin tmax) :=
    continuousOn_id.prodMk (hflow.orbit_continuousOn x hx)
  have hmaps : MapsTo (fun t : ℝ => (t, Φ ⟨x, t⟩)) (Icc tmin tmax) Set.univ :=
    fun _ _ => mem_univ _
  exact hpartial.comp horbit hmaps

omit [CompleteSpace E] in
lemma exists_norm_fderiv_le_along_orbit
    (hflow : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    (x : E) (hx : x ∈ closedBall x₀ r) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc tmin tmax, ‖fderiv ℝ (f t) (Φ ⟨x, t⟩)‖ ≤ M := by
  have hcont := hflow.continuousOn_fderiv_along_orbit hf x hx
  have hcontN : ContinuousOn (fun t => ‖fderiv ℝ (f t) (Φ ⟨x, t⟩)‖) (Icc tmin tmax) :=
    continuous_norm.comp_continuousOn hcont
  rcases isCompact_Icc.exists_isMaxOn ⟨t₀, hflow.t₀_mem_Icc⟩ hcontN with ⟨t₁, _, ht₁_max⟩
  exact ⟨‖fderiv ℝ (f t₁) (Φ ⟨x, t₁⟩)‖, norm_nonneg _, fun t ht => ht₁_max ht⟩

theorem exists_variationalSolutionOn_Ioo_along_orbit
    (hflow : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    (ht₀_Ioo : t₀ ∈ Ioo tmin tmax)
    (x : E) (hx : x ∈ closedBall x₀ r) (δ : E) :
    ∃ ε' : ℝ, 0 < ε' ∧ Ioo (t₀ - ε') (t₀ + ε') ⊆ Ioo tmin tmax ∧
      ∃ y : ℝ → E, IsVariationalSolutionOn f (fun s => Φ ⟨x, s⟩) δ t₀ y
        (Ioo (t₀ - ε') (t₀ + ε')) := by
  have hcontα : ContinuousOn (fun s : ℝ => Φ ⟨x, s⟩) (Ioo tmin tmax) :=
    (hflow.orbit_continuousOn x hx).mono Ioo_subset_Icc_self
  have hf_open : ContDiffOn ℝ 1 (uncurry f)
      ((Ioo tmin tmax) ×ˢ (Set.univ : Set E)) := hf.mono (subset_univ _)
  obtain ⟨ε', hε', hsub_s, y, hy⟩ :=
    exists_isVariationalSolutionOn_Ioo_local
      (f := f) (α := fun s => Φ ⟨x, s⟩) (s := Ioo tmin tmax) (u := Set.univ)
      hf_open isOpen_Ioo isOpen_univ hcontα (fun _ _ => mem_univ _) t₀ ht₀_Ioo δ
  exact ⟨ε', hε', hsub_s, y, hy⟩

end IsLocalFlow

end Flow
end ODE
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/ODE/Flow/Defs.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/Flow/C1Regularity/VariationalSolutionOperator.lean ======
section



noncomputable section


open Set Function Filter Metric Asymptotics Real
open scoped Topology NNReal

namespace DifferentialGeometry
namespace Analysis
namespace ODE
namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

section IccToIciIic

variable {y : ℝ → E} {y' : E} {a b τ : ℝ}

omit [CompleteSpace E] in
lemma hasDerivWithinAt_Ici_of_Icc
    (h : HasDerivWithinAt y y' (Icc a b) τ) (hτ : τ ∈ Ico a b) :
    HasDerivWithinAt y y' (Ici τ) τ := by
  apply h.mono_of_mem_nhdsWithin
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  refine ⟨Ioo (a - 1) b, Ioo_mem_nhds (by linarith [hτ.1]) hτ.2, ?_⟩
  intro s hs
  refine ⟨hτ.1.trans hs.2, le_of_lt hs.1.2⟩

omit [CompleteSpace E] in
lemma hasDerivWithinAt_Iic_of_Icc
    (h : HasDerivWithinAt y y' (Icc a b) τ) (hτ : τ ∈ Ioc a b) :
    HasDerivWithinAt y y' (Iic τ) τ := by
  apply h.mono_of_mem_nhdsWithin
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  refine ⟨Ioo a (b + 1), Ioo_mem_nhds hτ.1 (by linarith [hτ.2]), ?_⟩
  intro s hs
  refine ⟨le_of_lt hs.1.1, hs.2.trans hτ.2⟩

end IccToIciIic

section UniformExistence

variable {f : ℝ → E → E} {α : ℝ → E} {t₀ : ℝ}

theorem exists_isVariationalSolutionOn_Icc_of_short
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hA_cont : ContinuousOn (fun t => fderiv ℝ (f t) (α t)) (Icc (t₀ - T) (t₀ + T)))
    (hA_bd : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f t) (α t)‖ ≤ M)
    (δ : E) :
    ∃ y : ℝ → E, IsVariationalSolutionOn f α δ t₀ y (Icc (t₀ - T) (t₀ + T)) := by
  set A : ℝ → E →L[ℝ] E := fun t => fderiv ℝ (f t) (α t) with hA_def
  set v : ℝ → E → E := fun t y => (A t) y with hv_def
  set r₀ : ℝ := ‖δ‖ with hr₀_def
  have hr₀_nn : 0 ≤ r₀ := norm_nonneg _
  have h1mMT_pos : 0 < 1 - M * T := by linarith
  set a₀ : ℝ := (r₀ + 1) / (1 - M * T) with ha₀_def
  have ha₀_pos : 0 < a₀ := div_pos (by linarith [hr₀_nn]) h1mMT_pos
  have ha₀_nn : 0 ≤ a₀ := le_of_lt ha₀_pos
  have hMaT_le : M * a₀ * T ≤ a₀ - r₀ := by
    have hkey : a₀ * (1 - M * T) = r₀ + 1 := by
      rw [ha₀_def]; field_simp
    have h1 : a₀ - M * a₀ * T = r₀ + 1 := by
      have : a₀ - M * a₀ * T = a₀ * (1 - M * T) := by ring
      rw [this, hkey]
    linarith
  let tmin : ℝ := t₀ - T
  let tmax : ℝ := t₀ + T
  have htmin_le_t₀ : tmin ≤ t₀ := by change t₀ - T ≤ t₀; linarith
  have ht₀_le_tmax : t₀ ≤ tmax := by change t₀ ≤ t₀ + T; linarith
  let t₀Icc : Icc tmin tmax := ⟨t₀, ⟨htmin_le_t₀, ht₀_le_tmax⟩⟩
  let aN : ℝ≥0 := ⟨a₀, ha₀_nn⟩
  let rN : ℝ≥0 := ⟨r₀, hr₀_nn⟩
  let LN : ℝ≥0 := ⟨M * a₀, mul_nonneg hM ha₀_nn⟩
  let KN : ℝ≥0 := ⟨M, hM⟩
  have hpl : IsPicardLindelof v t₀Icc (0 : E) aN rN LN KN := by
    refine
    { lipschitzOnWith := ?_,
      continuousOn := ?_,
      norm_le := ?_,
      mul_max_le := ?_ }
    · intro t ht
      have hAτ_bd : ‖A t‖ ≤ M := hA_bd t ht
      have hlip : LipschitzWith KN (A t) := (A t).lipschitzWith_of_opNorm_le hAτ_bd
      exact hlip.lipschitzOnWith (s := closedBall (0 : E) aN)
    · intro y _
      have happly : Continuous (fun B : E →L[ℝ] E => B y) :=
        (ContinuousLinearMap.apply ℝ E y).continuous
      exact happly.comp_continuousOn hA_cont
    · intro t ht y hy
      have hAt_bd : ‖A t‖ ≤ M := hA_bd t ht
      have hy_norm : ‖y‖ ≤ a₀ := by
        have hy' : ‖y‖ ≤ (aN : ℝ) := by
          simpa [mem_closedBall_zero_iff] using hy
        change ‖y‖ ≤ (aN : ℝ)
        exact hy'
      change ‖v t y‖ ≤ (LN : ℝ)
      calc ‖v t y‖ = ‖(A t) y‖ := rfl
        _ ≤ ‖A t‖ * ‖y‖ := (A t).le_opNorm y
        _ ≤ M * a₀ := mul_le_mul hAt_bd hy_norm (norm_nonneg _) hM
    · change (LN : ℝ) * max (tmax - t₀) (t₀ - tmin) ≤ (aN : ℝ) - (rN : ℝ)
      have hmax_eq : max (tmax - t₀) (t₀ - tmin) = T := by
        have h1 : tmax - t₀ = T := by change (t₀ + T) - t₀ = T; ring
        have h2 : t₀ - tmin = T := by change t₀ - (t₀ - T) = T; ring
        rw [h1, h2]; exact max_self _
      rw [hmax_eq]
      change M * a₀ * T ≤ a₀ - r₀
      exact hMaT_le
  have hδ_mem : δ ∈ closedBall (0 : E) rN := by
    rw [mem_closedBall_zero_iff]; change ‖δ‖ ≤ r₀; rfl
  obtain ⟨y, hy_initial, hy_deriv⟩ :=
    hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt hδ_mem
  exact ⟨y, hy_initial, fun τ hτ => hy_deriv τ hτ⟩

end UniformExistence

section GronwallBound

variable {f : ℝ → E → E} {α : ℝ → E} {t₀ : ℝ}

omit [CompleteSpace E] in
theorem IsVariationalSolutionOn.norm_le_exp_of_mem_Icc
    {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    {δ : E} {y : ℝ → E}
    (hy : IsVariationalSolutionOn f α δ t₀ y (Icc (t₀ - T) (t₀ + T)))
    (hA_bd : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f t) (α t)‖ ≤ M) :
    ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖y t‖ ≤ ‖δ‖ * exp (M * T) := by
  intro t ht
  set A : ℝ → E →L[ℝ] E := fun t => fderiv ℝ (f t) (α t) with hA_def
  rcases le_or_gt t₀ t with htge | htlt
  · have hsub_R : Icc t₀ (t₀ + T) ⊆ Icc (t₀ - T) (t₀ + T) := Icc_subset_Icc_left (by linarith)
    have hy_contR : ContinuousOn y (Icc t₀ (t₀ + T)) := hy.continuousOn.mono hsub_R
    have hy_dR : ∀ τ ∈ Ico t₀ (t₀ + T),
        HasDerivWithinAt y ((A τ) (y τ)) (Ici τ) τ := by
      intro τ hτ
      have hτ_in : τ ∈ Icc (t₀ - T) (t₀ + T) := hsub_R ⟨hτ.1, le_of_lt hτ.2⟩
      have hd := hy.2 τ hτ_in
      have hτ_Ico : τ ∈ Ico (t₀ - T) (t₀ + T) := ⟨hτ_in.1, hτ.2⟩
      exact hasDerivWithinAt_Ici_of_Icc hd hτ_Ico
    have hbound : ∀ τ ∈ Ico t₀ (t₀ + T), ‖(A τ) (y τ)‖ ≤ M * ‖y τ‖ + 0 := by
      intro τ hτ
      have hτ_in : τ ∈ Icc (t₀ - T) (t₀ + T) := hsub_R ⟨hτ.1, le_of_lt hτ.2⟩
      calc ‖(A τ) (y τ)‖ ≤ ‖A τ‖ * ‖y τ‖ := (A τ).le_opNorm _
        _ ≤ M * ‖y τ‖ := by have := hA_bd τ hτ_in; gcongr
        _ = M * ‖y τ‖ + 0 := by ring
    have hinit : ‖y t₀‖ ≤ ‖δ‖ := by rw [hy.1]
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := y) (f' := fun τ => (A τ) (y τ))
      (δ := ‖δ‖) (K := M) (ε := 0)
      hy_contR hy_dR hinit hbound
    have hht_R : t ∈ Icc t₀ (t₀ + T) := ⟨htge, ht.2⟩
    have hgr_t := hgr t hht_R
    rw [gronwallBound_ε0] at hgr_t
    have hexp_mono : exp (M * (t - t₀)) ≤ exp (M * T) := by
      apply exp_le_exp.mpr
      have : t - t₀ ≤ T := by linarith [ht.2]
      nlinarith [hM, this]
    calc ‖y t‖ ≤ ‖δ‖ * exp (M * (t - t₀)) := hgr_t
      _ ≤ ‖δ‖ * exp (M * T) := by
        apply mul_le_mul_of_nonneg_left hexp_mono (norm_nonneg _)
  · have hsub_L : Icc (t₀ - T) t₀ ⊆ Icc (t₀ - T) (t₀ + T) := Icc_subset_Icc_right (by linarith)
    have hy_contL : ContinuousOn y (Icc (t₀ - T) t₀) := hy.continuousOn.mono hsub_L
    have hy_dL : ∀ τ ∈ Ioc (t₀ - T) t₀,
        HasDerivWithinAt y ((A τ) (y τ)) (Iic τ) τ := by
      intro τ hτ
      have hτ_in : τ ∈ Icc (t₀ - T) (t₀ + T) := hsub_L ⟨le_of_lt hτ.1, hτ.2⟩
      have hd := hy.2 τ hτ_in
      have hτ_Ioc : τ ∈ Ioc (t₀ - T) (t₀ + T) := ⟨hτ.1, by linarith [hτ.2]⟩
      exact hasDerivWithinAt_Iic_of_Icc hd hτ_Ioc
    let φ : ℝ → ℝ := fun s => 2 * t₀ - s
    let z : ℝ → E := y ∘ φ
    have hφ_cont : Continuous φ := by
      change Continuous (fun s : ℝ => 2 * t₀ - s); fun_prop
    have hz_cont : ContinuousOn z (Icc t₀ (t₀ + T)) := by
      apply hy_contL.comp hφ_cont.continuousOn
      intro s hs
      have h1 : t₀ ≤ s := hs.1
      have h2 : s ≤ t₀ + T := hs.2
      refine ⟨?_, ?_⟩
      · change t₀ - T ≤ 2 * t₀ - s; linarith
      · change 2 * t₀ - s ≤ t₀; linarith
    have hz_d : ∀ τ ∈ Ico t₀ (t₀ + T),
        HasDerivWithinAt z (-(A (2 * t₀ - τ)) (y (2 * t₀ - τ))) (Ici τ) τ := by
      intro τ hτ
      have hreflect_τ : 2 * t₀ - τ ∈ Ioc (t₀ - T) t₀ :=
        ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      have hy_d_τ := hy_dL (2 * t₀ - τ) hreflect_τ
      have hφ : HasDerivWithinAt φ (-1 : ℝ) (Ici τ) τ := by
        have h1 : HasDerivAt φ (-1 : ℝ) τ := by
          have h2 : HasDerivAt (fun s : ℝ => 2 * t₀ - s) (-1 : ℝ) τ := by
            exact (hasDerivAt_id' τ).const_sub (2 * t₀)
          exact h2
        exact h1.hasDerivWithinAt
      have hmaps : MapsTo φ (Ici τ) (Iic (2 * t₀ - τ)) := by
        intro s hs
        have hs_le : τ ≤ s := hs
        change 2 * t₀ - s ≤ 2 * t₀ - τ
        linarith
      have hcomp := HasDerivWithinAt.scomp (g₁ := y)
        (h := φ) τ hy_d_τ hφ hmaps
      change HasDerivWithinAt z _ (Ici τ) τ
      convert hcomp using 1
      module
    have hbound : ∀ τ ∈ Ico t₀ (t₀ + T),
        ‖-(A (2 * t₀ - τ)) (y (2 * t₀ - τ))‖ ≤ M * ‖z τ‖ + 0 := by
      intro τ hτ
      have hreflect : 2 * t₀ - τ ∈ Icc (t₀ - T) (t₀ + T) := by
        refine ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      rw [norm_neg]
      change ‖(A (2 * t₀ - τ)) (y (2 * t₀ - τ))‖ ≤ M * ‖z τ‖ + 0
      calc ‖(A (2 * t₀ - τ)) (y (2 * t₀ - τ))‖
          ≤ ‖A (2 * t₀ - τ)‖ * ‖y (2 * t₀ - τ)‖ := (A (2 * t₀ - τ)).le_opNorm _
        _ ≤ M * ‖z τ‖ := by
            have := hA_bd (2 * t₀ - τ) hreflect
            change _ * _ ≤ M * ‖y (2 * t₀ - τ)‖
            gcongr
        _ = M * ‖z τ‖ + 0 := by ring
    have hzinit : ‖z t₀‖ ≤ ‖δ‖ := by
      change ‖y (2 * t₀ - t₀)‖ ≤ ‖δ‖
      have h0 : 2 * t₀ - t₀ = t₀ := by ring
      rw [h0, hy.1]
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := z) (f' := fun τ => -(A (2 * t₀ - τ)) (y (2 * t₀ - τ)))
      (δ := ‖δ‖) (K := M) (ε := 0)
      hz_cont hz_d hzinit hbound
    set τ' := 2 * t₀ - t with hτ'_def
    have hτ'_in : τ' ∈ Icc t₀ (t₀ + T) := ⟨by linarith [htlt.le], by linarith [ht.1]⟩
    have hgr_τ' := hgr τ' hτ'_in
    rw [gronwallBound_ε0] at hgr_τ'
    have hexp_mono : exp (M * (τ' - t₀)) ≤ exp (M * T) := by
      apply exp_le_exp.mpr
      have : τ' - t₀ ≤ T := by change 2 * t₀ - t - t₀ ≤ T; linarith [ht.1]
      nlinarith [hM, this]
    have hz_eq : z τ' = y t := by
      change y (2 * t₀ - τ') = y t
      have : 2 * t₀ - τ' = t := by change 2 * t₀ - (2 * t₀ - t) = t; ring
      rw [this]
    rw [hz_eq] at hgr_τ'
    calc ‖y t‖ ≤ ‖δ‖ * exp (M * (τ' - t₀)) := hgr_τ'
      _ ≤ ‖δ‖ * exp (M * T) := by
        apply mul_le_mul_of_nonneg_left hexp_mono (norm_nonneg _)

end GronwallBound

section LinearMap

variable {f : ℝ → E → E} {α : ℝ → E} {t₀ : ℝ}

omit [CompleteSpace E] in
theorem IsVariationalSolutionOn.unique_Icc
    {T : ℝ} (hT : 0 < T)
    (hA_cont : ContinuousOn (fun t => fderiv ℝ (f t) (α t)) (Icc (t₀ - T) (t₀ + T)))
    {δ : E} {y₁ y₂ : ℝ → E}
    (h₁ : IsVariationalSolutionOn f α δ t₀ y₁ (Icc (t₀ - T) (t₀ + T)))
    (h₂ : IsVariationalSolutionOn f α δ t₀ y₂ (Icc (t₀ - T) (t₀ + T))) :
    EqOn y₁ y₂ (Icc (t₀ - T) (t₀ + T)) := by
  intro t ht
  have hcomb := h₁.linear_combination (c₁ := 1) (c₂ := -1) h₂
  have hdiff : IsVariationalSolutionOn f α (0 : E) t₀ (fun s => y₁ s - y₂ s)
      (Icc (t₀ - T) (t₀ + T)) := by
    have hsimp : (1 : ℝ) • δ + (-1 : ℝ) • δ = (0 : E) := by simp
    have hfun_eq : (fun s => (1 : ℝ) • y₁ s + (-1 : ℝ) • y₂ s) = fun s => y₁ s - y₂ s := by
      funext s
      rw [one_smul]
      module
    rw [hsimp, hfun_eq] at hcomb
    exact hcomb
  obtain ⟨M, hM_nn, hMbd⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ τ ∈ Icc (t₀ - T) (t₀ + T),
      ‖fderiv ℝ (f τ) (α τ)‖ ≤ M := by
    have hcont_norm : ContinuousOn (fun τ => ‖fderiv ℝ (f τ) (α τ)‖)
        (Icc (t₀ - T) (t₀ + T)) :=
      continuous_norm.comp_continuousOn hA_cont
    have hcpt : IsCompact (Icc (t₀ - T) (t₀ + T)) := isCompact_Icc
    have hne : (Icc (t₀ - T) (t₀ + T)).Nonempty := ⟨t₀, ⟨by linarith, by linarith⟩⟩
    rcases hcpt.exists_isMaxOn hne hcont_norm with ⟨τ₁, _, hτ₁_max⟩
    exact ⟨‖fderiv ℝ (f τ₁) (α τ₁)‖, norm_nonneg _, fun τ hτ => hτ₁_max hτ⟩
  have hbd := IsVariationalSolutionOn.norm_le_exp_of_mem_Icc (le_of_lt hT) hM_nn hdiff hMbd t ht
  rw [norm_zero, zero_mul] at hbd
  have hzero : y₁ t - y₂ t = 0 := norm_le_zero_iff.mp hbd
  exact sub_eq_zero.mp hzero

def variationalSolutionFun
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hA_cont : ContinuousOn (fun t => fderiv ℝ (f t) (α t)) (Icc (t₀ - T) (t₀ + T)))
    (hA_bd : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f t) (α t)‖ ≤ M) :
    E → ℝ → E :=
  fun δ => (exists_isVariationalSolutionOn_Icc_of_short hT hM hMT hA_cont hA_bd δ).choose

lemma variationalSolutionFun_isSolution
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hA_cont : ContinuousOn (fun t => fderiv ℝ (f t) (α t)) (Icc (t₀ - T) (t₀ + T)))
    (hA_bd : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f t) (α t)‖ ≤ M) (δ : E) :
    IsVariationalSolutionOn f α δ t₀
      (variationalSolutionFun hT hM hMT hA_cont hA_bd δ)
      (Icc (t₀ - T) (t₀ + T)) :=
  (exists_isVariationalSolutionOn_Icc_of_short hT hM hMT hA_cont hA_bd δ).choose_spec

lemma variationalSolutionFun_linear
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hA_cont : ContinuousOn (fun t => fderiv ℝ (f t) (α t)) (Icc (t₀ - T) (t₀ + T)))
    (hA_bd : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f t) (α t)‖ ≤ M)
    (c₁ c₂ : ℝ) (δ₁ δ₂ : E) {t : ℝ} (ht : t ∈ Icc (t₀ - T) (t₀ + T)) :
    variationalSolutionFun hT hM hMT hA_cont hA_bd (c₁ • δ₁ + c₂ • δ₂) t
      = c₁ • variationalSolutionFun hT hM hMT hA_cont hA_bd δ₁ t
        + c₂ • variationalSolutionFun hT hM hMT hA_cont hA_bd δ₂ t := by
  set vSolution := variationalSolutionFun hT hM hMT hA_cont hA_bd with hvSolution
  set y₁ := vSolution δ₁ with hy₁
  set y₂ := vSolution δ₂ with hy₂
  set y₁₂ := vSolution (c₁ • δ₁ + c₂ • δ₂) with hy₁₂
  have h₁ : IsVariationalSolutionOn f α δ₁ t₀ y₁ (Icc (t₀ - T) (t₀ + T)) :=
    variationalSolutionFun_isSolution hT hM hMT hA_cont hA_bd δ₁
  have h₂ : IsVariationalSolutionOn f α δ₂ t₀ y₂ (Icc (t₀ - T) (t₀ + T)) :=
    variationalSolutionFun_isSolution hT hM hMT hA_cont hA_bd δ₂
  have h₁₂_alt : IsVariationalSolutionOn f α (c₁ • δ₁ + c₂ • δ₂) t₀
      (fun s => c₁ • y₁ s + c₂ • y₂ s) (Icc (t₀ - T) (t₀ + T)) :=
    h₁.linear_combination (c₁ := c₁) (c₂ := c₂) h₂
  have h₁₂ : IsVariationalSolutionOn f α (c₁ • δ₁ + c₂ • δ₂) t₀ y₁₂
      (Icc (t₀ - T) (t₀ + T)) :=
    variationalSolutionFun_isSolution hT hM hMT hA_cont hA_bd (c₁ • δ₁ + c₂ • δ₂)
  exact (IsVariationalSolutionOn.unique_Icc hT hA_cont h₁₂ h₁₂_alt) ht

lemma variationalSolutionFun_norm_le
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hA_cont : ContinuousOn (fun t => fderiv ℝ (f t) (α t)) (Icc (t₀ - T) (t₀ + T)))
    (hA_bd : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f t) (α t)‖ ≤ M)
    (δ : E) {t : ℝ} (ht : t ∈ Icc (t₀ - T) (t₀ + T)) :
    ‖variationalSolutionFun hT hM hMT hA_cont hA_bd δ t‖ ≤ exp (M * T) * ‖δ‖ := by
  have hsol := variationalSolutionFun_isSolution hT hM hMT hA_cont hA_bd δ
  have hbd := IsVariationalSolutionOn.norm_le_exp_of_mem_Icc
    (le_of_lt hT) hM hsol hA_bd t ht
  rw [mul_comm (‖δ‖) (exp (M * T))] at hbd
  exact hbd

def variationalLinearMapAt
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hA_cont : ContinuousOn (fun t => fderiv ℝ (f t) (α t)) (Icc (t₀ - T) (t₀ + T)))
    (hA_bd : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f t) (α t)‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc (t₀ - T) (t₀ + T)) :
    E →L[ℝ] E := by
  let L : E →ₗ[ℝ] E :=
  { toFun := fun δ => variationalSolutionFun hT hM hMT hA_cont hA_bd δ t,
    map_add' := fun δ₁ δ₂ => by
      have h := variationalSolutionFun_linear hT hM hMT hA_cont hA_bd 1 1 δ₁ δ₂ ht
      simpa using h,
    map_smul' := fun c δ => by
      have h0 :
          variationalSolutionFun hT hM hMT hA_cont hA_bd ((0 : ℝ) • δ + (0 : ℝ) • δ) t
            = (0 : ℝ) • variationalSolutionFun hT hM hMT hA_cont hA_bd δ t
              + (0 : ℝ) • variationalSolutionFun hT hM hMT hA_cont hA_bd δ t :=
        variationalSolutionFun_linear hT hM hMT hA_cont hA_bd 0 0 δ δ ht
      have h := variationalSolutionFun_linear hT hM hMT hA_cont hA_bd c 0 δ δ ht
      have h_lhs_eq : c • δ + (0 : ℝ) • δ = c • δ := by simp
      have h_rhs_eq : c • variationalSolutionFun hT hM hMT hA_cont hA_bd δ t
            + (0 : ℝ) • variationalSolutionFun hT hM hMT hA_cont hA_bd δ t
          = c • variationalSolutionFun hT hM hMT hA_cont hA_bd δ t := by simp
      rw [h_lhs_eq] at h
      rw [h_rhs_eq] at h
      exact h }
  refine L.mkContinuous (exp (M * T)) (fun δ => ?_)
  exact variationalSolutionFun_norm_le hT hM hMT hA_cont hA_bd δ ht

@[simp]
lemma variationalLinearMapAt_apply
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hA_cont : ContinuousOn (fun t => fderiv ℝ (f t) (α t)) (Icc (t₀ - T) (t₀ + T)))
    (hA_bd : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f t) (α t)‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc (t₀ - T) (t₀ + T)) (δ : E) :
    variationalLinearMapAt hT hM hMT hA_cont hA_bd ht δ
      = variationalSolutionFun hT hM hMT hA_cont hA_bd δ t := rfl

end LinearMap

end Flow
end ODE
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/ODE/Flow/C1Regularity/VariationalSolutionOperator.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/Flow/C1Regularity/FrechetDerivative.lean ======
section



noncomputable section

open Set Function Filter Metric Asymptotics Real
open scoped Topology NNReal Uniformity

namespace DifferentialGeometry
namespace Analysis
namespace ODE
namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

section GronwallBoundEstimate

lemma gronwallBound_zero_le {K ε x : ℝ} (hK : 0 < K) (hε : 0 ≤ ε) (hx : 0 ≤ x) :
    gronwallBound 0 K ε x ≤ ε * x * exp (K * x) := by
  have hKne : K ≠ 0 := ne_of_gt hK
  have h_unfold : gronwallBound 0 K ε x = ε / K * (exp (K * x) - 1) := by
    rw [gronwallBound_of_K_ne_0 hKne]
    change 0 * exp (K * x) + ε / K * (exp (K * x) - 1) = ε / K * (exp (K * x) - 1)
    ring
  rw [h_unfold]
  set y := K * x with hy_def
  have hy_nn : 0 ≤ y := mul_nonneg (le_of_lt hK) hx
  have h_exp_bound : exp y - 1 ≤ y * exp y := by
    rcases eq_or_lt_of_le hy_nn with hy_zero | hy_pos
    · rw [← hy_zero]; simp
    · have h_int : ∫ s in (0 : ℝ)..y, exp s = exp y - 1 := by
        rw [integral_exp, exp_zero]
      have hint_bd : ∫ s in (0 : ℝ)..y, exp s ≤ ∫ _ in (0 : ℝ)..y, exp y := by
        apply intervalIntegral.integral_mono_on hy_nn
        · exact Continuous.intervalIntegrable Real.continuous_exp 0 y
        · exact intervalIntegrable_const
        · intro s hs; exact Real.exp_le_exp.mpr hs.2
      rw [intervalIntegral.integral_const, sub_zero] at hint_bd
      have hsmul : (y : ℝ) • (exp y : ℝ) = y * exp y := rfl
      rw [hsmul] at hint_bd
      linarith [h_int, hint_bd]
  have hεK_nn : 0 ≤ ε / K := div_nonneg hε (le_of_lt hK)
  have h_step : ε / K * (exp y - 1) ≤ ε / K * (y * exp y) :=
    mul_le_mul_of_nonneg_left h_exp_bound hεK_nn
  have h_simplify : ε / K * (y * exp y) = ε * x * exp y := by
    rw [hy_def]; field_simp
  linarith

end GronwallBoundEstimate

section ResidualEstimate

variable {f : ℝ → E → E}

omit [CompleteSpace E] in
lemma norm_residual_le_of_diffOn
    (t : ℝ) (x v : E) {S : Set E} (hS : Convex ℝ S)
    (hf_diff : ∀ z ∈ S, DifferentiableAt ℝ (f t) z)
    (hx : x ∈ S) (hxv : x + v ∈ S)
    {C : ℝ}
    (hC : ∀ z ∈ S, ‖fderiv ℝ (f t) z - fderiv ℝ (f t) x‖ ≤ C) :
    ‖f t (x + v) - f t x - (fderiv ℝ (f t) x) v‖ ≤ C * ‖v‖ := by
  have hCalc :
      ‖f t (x + v) - f t x - (fderiv ℝ (f t) x) ((x + v) - x)‖ ≤ C * ‖(x + v) - x‖ := by
    refine hS.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := f t) (f' := fun z => fderiv ℝ (f t) z) (φ := fderiv ℝ (f t) x) ?_ ?_ hx hxv
    · intro z hz
      exact ((hf_diff z hz).hasFDerivAt).hasFDerivWithinAt
    · intro z hz
      exact hC z hz
  simpa using hCalc

end ResidualEstimate

section UniformPartial

variable {f : ℝ → E → E}

omit [CompleteSpace E] in
lemma exists_uniform_partial_fderiv_of_contDiffOn_univ
    (hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    {a b : ℝ} (α : ℝ → E) (hα : ContinuousOn α (Icc a b))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ τ ∈ Icc a b, ∀ z : E, ‖z - α τ‖ < δ →
      ‖fderiv ℝ (f τ) z - fderiv ℝ (f τ) (α τ)‖ < ε := by
  set K_graph : Set (ℝ × E) := (fun τ : ℝ => (τ, α τ)) '' Icc a b with hK_graph_def
  have hK_graph_compact : IsCompact K_graph := by
    apply IsCompact.image_of_continuousOn isCompact_Icc
    exact continuousOn_id.prodMk hα
  set F : ℝ × E → (E →L[ℝ] E) := fun p => fderiv ℝ (f p.1) p.2 with hF_def
  have hF_cont : Continuous F := by
    have h := continuousOn_partialFDeriv_uncurry (f := f)
      (s := (Set.univ : Set ℝ)) (u := (Set.univ : Set E))
      (by rwa [Set.univ_prod_univ]) isOpen_univ isOpen_univ
    rw [Set.univ_prod_univ] at h
    exact continuousOn_univ.mp h
  have hF_contAt : ∀ p ∈ K_graph, ContinuousAt F p :=
    fun p _ => hF_cont.continuousAt
  have hr_uniform : { x : (E →L[ℝ] E) × (E →L[ℝ] E) | dist x.1 x.2 < ε } ∈ 𝓤 (E →L[ℝ] E) :=
    Metric.dist_mem_uniformity hε
  have h := hK_graph_compact.uniformContinuousAt_of_continuousAt F hF_contAt hr_uniform
  rcases Metric.mem_uniformity_dist.mp h with ⟨δ, hδ_pos, hδ⟩
  refine ⟨δ, hδ_pos, ?_⟩
  intro τ hτ z hz
  set p₁ : ℝ × E := (τ, α τ)
  set p₂ : ℝ × E := (τ, z)
  have hp₁_K : p₁ ∈ K_graph := ⟨τ, hτ, rfl⟩
  have h_dist : dist p₁ p₂ < δ := by
    rw [Prod.dist_eq]
    have h1 : dist τ τ = 0 := dist_self _
    rw [h1]
    have h2 : max 0 (dist (α τ) z) = dist (α τ) z := by
      apply max_eq_right
      exact dist_nonneg
    rw [h2]
    rw [dist_comm, dist_eq_norm]
    exact hz
  have hdistF := hδ h_dist hp₁_K
  change dist (F p₁) (F p₂) < ε at hdistF
  rw [dist_eq_norm] at hdistF
  change ‖fderiv ℝ (f τ) z - fderiv ℝ (f τ) (α τ)‖ < ε
  have h_neg :
      fderiv ℝ (f τ) z - fderiv ℝ (f τ) (α τ)
        = -(fderiv ℝ (f τ) (α τ) - fderiv ℝ (f τ) z) := by abel
  rw [h_neg, norm_neg]
  exact hdistF

end UniformPartial

section MainTheorem

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}


theorem hasFDerivAt_flow_at_initial_of_isLocalFlow
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hsub : Icc (t₀ - T) (t₀ + T) ⊆ Icc tmin tmax)
    (hA_bd : ∀ τ ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f τ) (Φ ⟨x₀, τ⟩)‖ ≤ M)
    (hr : 0 < r)
    {t : ℝ} (ht : t ∈ Icc (t₀ - T) (t₀ + T)) :
    HasFDerivAt (fun x => Φ ⟨x, t⟩)
      (variationalLinearMapAt (f := f) (α := fun s => Φ ⟨x₀, s⟩) (t₀ := t₀)
        hT hM hMT
        ((hΦ.continuousOn_fderiv_along_orbit hf_C1 x₀
          (Metric.mem_closedBall_self (le_of_lt (by exact_mod_cast hr)))).mono hsub)
        hA_bd ht) x₀ := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hx₀_in_ball : x₀ ∈ closedBall x₀ r := Metric.mem_closedBall_self (le_of_lt hr')
  set hA_cont :=
    (hΦ.continuousOn_fderiv_along_orbit hf_C1 x₀ hx₀_in_ball).mono hsub with hA_cont_def
  set A : ℝ → E →L[ℝ] E := fun s => fderiv ℝ (f s) (Φ ⟨x₀, s⟩) with hA_def
  set vSolution := variationalSolutionFun (f := f) (α := fun s => Φ ⟨x₀, s⟩) (t₀ := t₀)
    hT hM hMT hA_cont hA_bd with hvSolution_def
  set Lmap := variationalLinearMapAt (f := f) (α := fun s => Φ ⟨x₀, s⟩) (t₀ := t₀)
    hT hM hMT hA_cont hA_bd ht with hLmap_def
  obtain ⟨L, hL_lip⟩ := hΦ.exists_lipschitz
  have hL_nn : (0 : ℝ) ≤ L := L.coe_nonneg
  have hΦ_lip_diff : ∀ s ∈ Icc tmin tmax, ∀ x ∈ closedBall x₀ r,
      ‖Φ ⟨x, s⟩ - Φ ⟨x₀, s⟩‖ ≤ L * ‖x - x₀‖ := by
    intro s hs x hx
    have := (hL_lip s hs).dist_le_mul x hx x₀ hx₀_in_ball
    rw [dist_eq_norm, dist_eq_norm] at this
    exact this
  have horbit_cont' : ContinuousOn (fun s : ℝ => Φ ⟨x₀, s⟩) (Icc (t₀ - T) (t₀ + T)) :=
    (hΦ.orbit_continuousOn x₀ hx₀_in_ball).mono hsub
  obtain ⟨δ_K, hδ_K_pos, hδ_K⟩ :=
    exists_uniform_partial_fderiv_of_contDiffOn_univ hf_C1
      (α := fun s => Φ ⟨x₀, s⟩) horbit_cont' 1 one_pos
  set δ_K_strict : ℝ := δ_K / 2 with hδ_K_strict_def
  have hδ_K_strict_pos : 0 < δ_K_strict := by positivity
  have hδ_K_strict_lt : δ_K_strict < δ_K := by linarith
  have hK_bd : ∀ τ ∈ Icc (t₀ - T) (t₀ + T), ∀ z : E, ‖z - Φ ⟨x₀, τ⟩‖ ≤ δ_K_strict →
      ‖fderiv ℝ (f τ) z‖ ≤ M + 1 := by
    intro τ hτ z hz
    have h_diff := hδ_K τ hτ z (lt_of_le_of_lt hz hδ_K_strict_lt)
    have hnorm_add := norm_add_le (fderiv ℝ (f τ) z - fderiv ℝ (f τ) (Φ ⟨x₀, τ⟩))
      (fderiv ℝ (f τ) (Φ ⟨x₀, τ⟩))
    simp at hnorm_add
    linarith [hA_bd τ hτ, h_diff]
  set K_lip : ℝ := M + 1 with hK_lip_def
  have hK_lip_pos : 0 < K_lip := by have : (0 : ℝ) ≤ M := hM; linarith
  have hK_lip_nn : 0 ≤ K_lip := le_of_lt hK_lip_pos
  have hf_diff_pt : ∀ τ : ℝ, ∀ z : E, DifferentiableAt ℝ (f τ) z := by
    intro τ z
    have hDiff_joint : DifferentiableAt ℝ (uncurry f) (τ, z) :=
      (hf_C1.contDiffAt (IsOpen.mem_nhds isOpen_univ (mem_univ _))).differentiableAt one_ne_zero
    have hg : DifferentiableAt ℝ (fun y : E => (τ, y)) z :=
      (differentiableAt_const τ).prodMk differentiableAt_id
    have hcomp : DifferentiableAt ℝ ((uncurry f) ∘ (fun y : E => (τ, y))) z :=
      hDiff_joint.comp z hg
    exact hcomp
  have hf_lip_ball : ∀ τ ∈ Icc (t₀ - T) (t₀ + T),
      LipschitzOnWith ⟨K_lip, hK_lip_nn⟩ (f τ)
        (closedBall (Φ ⟨x₀, τ⟩) δ_K_strict) := by
    intro τ hτ
    apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le (fun z _ => hf_diff_pt τ z) ?_
      (convex_closedBall _ _)
    intro z hz
    have h_norm_le : ‖z - Φ ⟨x₀, τ⟩‖ ≤ δ_K_strict := by
      have := Metric.mem_closedBall.mp hz
      rw [dist_eq_norm] at this; exact this
    change ‖fderiv ℝ (f τ) z‖₊ ≤ (⟨K_lip, hK_lip_nn⟩ : NNReal)
    exact NNReal.coe_le_coe.mp (hK_bd τ hτ z h_norm_le)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set CE := exp (M * T) with hCE_def
  have hCE_pos : 0 < CE := exp_pos _
  have hCE_nn : 0 ≤ CE := le_of_lt hCE_pos
  set GfactorR : ℝ := T * exp (K_lip * T) with hGfactorR_def
  have hGfactorR_pos : 0 < GfactorR := by
    have : 0 < exp (K_lip * T) := exp_pos _
    have hT_pos : 0 < T := hT
    positivity
  set Cmul : ℝ := GfactorR * CE + 1 with hCmul_def
  have hCmul_pos : 0 < Cmul := by
    have : 0 ≤ GfactorR * CE := mul_nonneg (le_of_lt hGfactorR_pos) hCE_nn
    linarith
  set ε_target : ℝ := c / Cmul with hε_target_def
  have hε_target_pos : 0 < ε_target := div_pos hc hCmul_pos
  have hε_target_le_one : ε_target * GfactorR * CE < c := by
    have h1 : ε_target * Cmul = c := by
      rw [hε_target_def]; field_simp
    have h2 : ε_target * GfactorR * CE = ε_target * (GfactorR * CE) := by ring
    have h3 : ε_target * (GfactorR * CE) < ε_target * Cmul := by
      apply mul_lt_mul_of_pos_left _ hε_target_pos
      rw [hCmul_def]; linarith
    linarith
  obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ :=
    exists_uniform_partial_fderiv_of_contDiffOn_univ hf_C1
      (α := fun s => Φ ⟨x₀, s⟩) horbit_cont' ε_target hε_target_pos
  set Lpos : ℝ := L + 1 with hLpos_def
  have hLpos_pos : 0 < Lpos := by linarith
  set CEpos : ℝ := CE + 1 with hCEpos_def
  have hCEpos_pos : 0 < CEpos := by linarith
  set δ_final : ℝ :=
    min (min (r : ℝ) (δ_K_strict / Lpos))
        (min (δ_K_strict / CEpos) (δ_uc / CEpos)) with hδ_final_def
  have hδ_final_pos : 0 < δ_final := by
    refine lt_min (lt_min hr' ?_) (lt_min ?_ ?_)
    · exact div_pos hδ_K_strict_pos hLpos_pos
    · exact div_pos hδ_K_strict_pos hCEpos_pos
    · exact div_pos hδ_uc_pos hCEpos_pos
  refine Filter.eventually_iff_exists_mem.mpr
    ⟨Metric.ball (0 : E) δ_final, Metric.ball_mem_nhds _ hδ_final_pos, fun h hh => ?_⟩
  rw [mem_ball_zero_iff] at hh
  have hh_nn : 0 ≤ ‖h‖ := norm_nonneg _
  have hh_lt_r : ‖h‖ < (r : ℝ) :=
    lt_of_lt_of_le (lt_of_lt_of_le hh (min_le_left _ _)) (min_le_left _ _)
  have hh_le_r : ‖h‖ ≤ (r : ℝ) := le_of_lt hh_lt_r
  have hxh_mem_ball : x₀ + h ∈ closedBall x₀ r := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hh_le_r
  have mk_bd : ∀ {coef target scale : ℝ}, 0 ≤ coef → coef ≤ scale → 0 < scale →
      ‖h‖ < target / scale → coef * ‖h‖ < target := by
    intros coef target scale hcoef_nn hcoef_le hscale_pos hbd
    have h1 : coef * ‖h‖ ≤ scale * ‖h‖ := mul_le_mul_of_nonneg_right hcoef_le hh_nn
    have h2 : scale * ‖h‖ < scale * (target / scale) := mul_lt_mul_of_pos_left hbd hscale_pos
    have h3 : scale * (target / scale) = target := by
      field_simp
    linarith
  have h_L_le_Lpos : L ≤ Lpos := by rw [hLpos_def]; linarith
  have h_CE_le_CEpos : CE ≤ CEpos := by rw [hCEpos_def]; linarith
  have hh_L_bd : L * ‖h‖ < δ_K_strict :=
    mk_bd hL_nn h_L_le_Lpos hLpos_pos
      (lt_of_lt_of_le (lt_of_lt_of_le hh (min_le_left _ _)) (min_le_right _ _))
  have hh_L_bd_le : L * ‖h‖ ≤ δ_K_strict := le_of_lt hh_L_bd
  have hh_CE_bd : CE * ‖h‖ < δ_K_strict :=
    mk_bd hCE_nn h_CE_le_CEpos hCEpos_pos
      (lt_of_lt_of_le (lt_of_lt_of_le hh (min_le_right _ _)) (min_le_left _ _))
  have hh_CE_bd_le : CE * ‖h‖ ≤ δ_K_strict := le_of_lt hh_CE_bd
  have hh_CE_lt_δuc : CE * ‖h‖ < δ_uc :=
    mk_bd hCE_nn h_CE_le_CEpos hCEpos_pos
      (lt_of_lt_of_le (lt_of_lt_of_le hh (min_le_right _ _)) (min_le_right _ _))
  set y_h : ℝ → E := vSolution h with hy_h_def
  have hy_h_solution :
      IsVariationalSolutionOn f (fun s => Φ ⟨x₀, s⟩) h t₀ y_h (Icc (t₀ - T) (t₀ + T)) :=
    variationalSolutionFun_isSolution hT hM hMT hA_cont hA_bd h
  have hy_h_initial : y_h t₀ = h := hy_h_solution.1
  have hy_h_bd : ∀ s ∈ Icc (t₀ - T) (t₀ + T), ‖y_h s‖ ≤ CE * ‖h‖ := by
    intro s hs
    exact variationalSolutionFun_norm_le hT hM hMT hA_cont hA_bd h hs
  have hy_h_cont : ContinuousOn y_h (Icc (t₀ - T) (t₀ + T)) := hy_h_solution.continuousOn
  set α_h : ℝ → E := fun s => Φ ⟨x₀ + h, s⟩ with hα_h_def
  set β_h : ℝ → E := fun s => Φ ⟨x₀, s⟩ + y_h s with hβ_h_def
  have hα_h_initial : α_h t₀ = x₀ + h := hΦ.apply_initial (x₀ + h) hxh_mem_ball
  have hβ_h_initial : β_h t₀ = x₀ + h := by
    change Φ ⟨x₀, t₀⟩ + y_h t₀ = x₀ + h
    rw [hΦ.apply_initial x₀ hx₀_in_ball, hy_h_initial]
  have hα_h_deriv_full : ∀ s ∈ Icc tmin tmax,
      HasDerivWithinAt α_h (f s (α_h s)) (Icc tmin tmax) s :=
    fun s hs => hΦ.hasDerivWithinAt (x₀ + h) hxh_mem_ball s hs
  have hα_h_cont : ContinuousOn α_h (Icc tmin tmax) :=
    hΦ.orbit_continuousOn (x₀ + h) hxh_mem_ball
  have hα_h_cont' : ContinuousOn α_h (Icc (t₀ - T) (t₀ + T)) := hα_h_cont.mono hsub
  have hΦc_deriv_full : ∀ s ∈ Icc tmin tmax,
      HasDerivWithinAt (fun s => Φ ⟨x₀, s⟩) (f s (Φ ⟨x₀, s⟩)) (Icc tmin tmax) s :=
    fun s hs => hΦ.hasDerivWithinAt x₀ hx₀_in_ball s hs
  have hα_h_close : ∀ s ∈ Icc (t₀ - T) (t₀ + T),
      ‖α_h s - Φ ⟨x₀, s⟩‖ ≤ L * ‖h‖ := by
    intro s hs
    have hs' : s ∈ Icc tmin tmax := hsub hs
    have h1 : ‖α_h s - Φ ⟨x₀, s⟩‖ ≤ L * ‖(x₀ + h) - x₀‖ :=
      hΦ_lip_diff s hs' (x₀ + h) hxh_mem_ball
    have h2 : (x₀ + h) - x₀ = h := by abel
    rw [h2] at h1; exact h1
  have hα_h_mem_ball : ∀ s ∈ Icc (t₀ - T) (t₀ + T),
      α_h s ∈ closedBall (Φ ⟨x₀, s⟩) δ_K_strict := by
    intro s hs
    rw [mem_closedBall, dist_eq_norm]
    exact le_trans (hα_h_close s hs) hh_L_bd_le
  have hβ_h_mem_ball : ∀ s ∈ Icc (t₀ - T) (t₀ + T),
      β_h s ∈ closedBall (Φ ⟨x₀, s⟩) δ_K_strict := by
    intro s hs
    rw [mem_closedBall, dist_eq_norm]
    change ‖Φ ⟨x₀, s⟩ + y_h s - Φ ⟨x₀, s⟩‖ ≤ δ_K_strict
    have heq : Φ ⟨x₀, s⟩ + y_h s - Φ ⟨x₀, s⟩ = y_h s := by abel
    rw [heq]; exact le_trans (hy_h_bd s hs) hh_CE_bd_le
  have hβ_h_deriv : ∀ s ∈ Icc (t₀ - T) (t₀ + T),
      HasDerivWithinAt β_h (f s (Φ ⟨x₀, s⟩) + A s (y_h s))
        (Icc (t₀ - T) (t₀ + T)) s := by
    intro s hs
    have hs' : s ∈ Icc tmin tmax := hsub hs
    have h1 := (hΦc_deriv_full s hs').mono hsub
    have h2 := hy_h_solution.2 s hs
    exact h1.add h2
  have hβ_h_cont : ContinuousOn β_h (Icc (t₀ - T) (t₀ + T)) := by
    apply ContinuousOn.add (horbit_cont') hy_h_cont
  have h_residual_bound : ∀ s ∈ Icc (t₀ - T) (t₀ + T),
      ‖f s (Φ ⟨x₀, s⟩) + A s (y_h s) - f s (β_h s)‖ ≤ ε_target * ‖y_h s‖ := by
    intro s hs
    set ρ_segment : ℝ := CE * ‖h‖ with hρ_segment_def
    have hρ_segment_nn : 0 ≤ ρ_segment := mul_nonneg hCE_nn hh_nn
    set S_segment : Set E := closedBall (Φ ⟨x₀, s⟩) ρ_segment with hS_segment_def
    have hS_segment_convergence : Convex ℝ S_segment := convex_closedBall _ _
    have hf_diff : ∀ z ∈ S_segment, DifferentiableAt ℝ (f s) z := fun z _ => hf_diff_pt s z
    have hx_segment : Φ ⟨x₀, s⟩ ∈ S_segment := Metric.mem_closedBall_self hρ_segment_nn
    have hxv_segment : Φ ⟨x₀, s⟩ + y_h s ∈ S_segment := by
      rw [hS_segment_def, mem_closedBall, dist_eq_norm]
      change ‖Φ ⟨x₀, s⟩ + y_h s - Φ ⟨x₀, s⟩‖ ≤ ρ_segment
      have heq : Φ ⟨x₀, s⟩ + y_h s - Φ ⟨x₀, s⟩ = y_h s := by abel
      rw [heq, hρ_segment_def]; exact hy_h_bd s hs
    have hC : ∀ z ∈ S_segment, ‖fderiv ℝ (f s) z - fderiv ℝ (f s) (Φ ⟨x₀, s⟩)‖ ≤ ε_target := by
      intro z hz
      have h_norm_le : ‖z - Φ ⟨x₀, s⟩‖ ≤ ρ_segment := by
        have := Metric.mem_closedBall.mp hz
        rw [dist_eq_norm] at this; exact this
      have h_norm_lt : ‖z - Φ ⟨x₀, s⟩‖ < δ_uc :=
        lt_of_le_of_lt h_norm_le hh_CE_lt_δuc
      exact le_of_lt (hδ_uc s hs z h_norm_lt)
    have h_residual : ‖f s (Φ ⟨x₀, s⟩ + y_h s) - f s (Φ ⟨x₀, s⟩)
        - (fderiv ℝ (f s) (Φ ⟨x₀, s⟩)) (y_h s)‖ ≤ ε_target * ‖y_h s‖ :=
      norm_residual_le_of_diffOn s (Φ ⟨x₀, s⟩) (y_h s) hS_segment_convergence hf_diff hx_segment hxv_segment hC
    have h_eq : f s (Φ ⟨x₀, s⟩) + A s (y_h s) - f s (β_h s)
        = -(f s (Φ ⟨x₀, s⟩ + y_h s) - f s (Φ ⟨x₀, s⟩) - (fderiv ℝ (f s) (Φ ⟨x₀, s⟩)) (y_h s)) := by
      change f s (Φ ⟨x₀, s⟩) + (fderiv ℝ (f s) (Φ ⟨x₀, s⟩)) (y_h s)
        - f s (Φ ⟨x₀, s⟩ + y_h s)
          = -(f s (Φ ⟨x₀, s⟩ + y_h s) - f s (Φ ⟨x₀, s⟩) - (fderiv ℝ (f s) (Φ ⟨x₀, s⟩)) (y_h s))
      abel
    rw [h_eq, norm_neg]
    exact h_residual
  set s_set : ℝ → Set E := fun τ => closedBall (Φ ⟨x₀, τ⟩) δ_K_strict with hs_set_def
  have h_diff_right : ∀ τ ∈ Icc t₀ (t₀ + T),
      ‖α_h τ - β_h τ‖ ≤ GfactorR * (ε_target * CE * ‖h‖) := by
    intro τ hτ
    have hsub_R : Icc t₀ (t₀ + T) ⊆ Icc (t₀ - T) (t₀ + T) := Icc_subset_Icc_left (by linarith)
    have hsub_R_full : Icc t₀ (t₀ + T) ⊆ Icc tmin tmax := hsub_R.trans hsub
    have hv_lip : ∀ τ ∈ Ico t₀ (t₀ + T),
        LipschitzOnWith ⟨K_lip, hK_lip_nn⟩ (f τ) (s_set τ) := fun τ hτ =>
      hf_lip_ball τ (hsub_R ⟨hτ.1, le_of_lt hτ.2⟩)
    have hα_h_cont_R : ContinuousOn α_h (Icc t₀ (t₀ + T)) := hα_h_cont.mono hsub_R_full
    have hβ_h_cont_R : ContinuousOn β_h (Icc t₀ (t₀ + T)) := hβ_h_cont.mono hsub_R
    have h_tmax_ge : t₀ + T ≤ tmax := by
      have : Icc (t₀ - T) (t₀ + T) ⊆ Icc tmin tmax := hsub
      have h_in : (t₀ + T) ∈ Icc (t₀ - T) (t₀ + T) :=
        Set.right_mem_Icc.mpr (by linarith)
      exact (this h_in).2
    have hα_h_deriv_R : ∀ τ ∈ Ico t₀ (t₀ + T),
        HasDerivWithinAt α_h (f τ (α_h τ)) (Ici τ) τ := by
      intro τ hτR
      have hτ_full : τ ∈ Icc tmin tmax := hsub_R_full ⟨hτR.1, le_of_lt hτR.2⟩
      have hτ_Ico : τ ∈ Ico tmin tmax :=
        ⟨hτ_full.1, lt_of_lt_of_le hτR.2 h_tmax_ge⟩
      exact hasDerivWithinAt_Ici_of_Icc (hα_h_deriv_full τ hτ_full) hτ_Ico
    have hβ_h_deriv_R : ∀ τ ∈ Ico t₀ (t₀ + T),
        HasDerivWithinAt β_h (f τ (Φ ⟨x₀, τ⟩) + A τ (y_h τ)) (Ici τ) τ := by
      intro τ hτR
      have hτ_sub : τ ∈ Icc (t₀ - T) (t₀ + T) := hsub_R ⟨hτR.1, le_of_lt hτR.2⟩
      have hτ_Ico_sub : τ ∈ Ico (t₀ - T) (t₀ + T) := ⟨hτ_sub.1, hτR.2⟩
      exact hasDerivWithinAt_Ici_of_Icc (hβ_h_deriv τ hτ_sub) hτ_Ico_sub
    have hf_bound : ∀ τ ∈ Ico t₀ (t₀ + T), dist (f τ (α_h τ)) (f τ (α_h τ)) ≤ 0 := by
      intro _ _; rw [dist_self]
    have hfs : ∀ τ ∈ Ico t₀ (t₀ + T), α_h τ ∈ s_set τ := by
      intro τ hτR
      exact hα_h_mem_ball τ (hsub_R ⟨hτR.1, le_of_lt hτR.2⟩)
    set εg : ℝ := ε_target * CE * ‖h‖ with hεg_def
    have hεg_nn : 0 ≤ εg := by
      have : 0 ≤ ε_target * CE := mul_nonneg (le_of_lt hε_target_pos) hCE_nn
      exact mul_nonneg this hh_nn
    have hg_bound : ∀ τ ∈ Ico t₀ (t₀ + T),
        dist (f τ (Φ ⟨x₀, τ⟩) + A τ (y_h τ)) (f τ (β_h τ)) ≤ εg := by
      intro τ hτR
      have hτ_sub : τ ∈ Icc (t₀ - T) (t₀ + T) := hsub_R ⟨hτR.1, le_of_lt hτR.2⟩
      have h_res := h_residual_bound τ hτ_sub
      have h_ybd := hy_h_bd τ hτ_sub
      have h_combine : ε_target * ‖y_h τ‖ ≤ εg := by
        rw [hεg_def, mul_assoc]
        exact mul_le_mul_of_nonneg_left h_ybd (le_of_lt hε_target_pos)
      rw [dist_eq_norm]
      exact le_trans h_res h_combine
    have hgs : ∀ τ ∈ Ico t₀ (t₀ + T), β_h τ ∈ s_set τ := by
      intro τ hτR
      exact hβ_h_mem_ball τ (hsub_R ⟨hτR.1, le_of_lt hτR.2⟩)
    have ha_initial : dist (α_h t₀) (β_h t₀) ≤ 0 := by
      rw [hα_h_initial, hβ_h_initial, dist_self]
    have hG := dist_le_of_approx_trajectories_ODE_of_mem
      (v := f) (s := s_set) (K := ⟨K_lip, hK_lip_nn⟩)
      (f := α_h) (g := β_h) (f' := fun τ => f τ (α_h τ))
      (g' := fun τ => f τ (Φ ⟨x₀, τ⟩) + A τ (y_h τ))
      (εf := 0) (εg := εg) (δ := 0)
      hv_lip hα_h_cont_R hα_h_deriv_R hf_bound hfs
      hβ_h_cont_R hβ_h_deriv_R hg_bound hgs ha_initial τ hτ
    rw [dist_eq_norm] at hG
    have h_zero_add : (0 : ℝ) + εg = εg := zero_add _
    rw [h_zero_add] at hG
    have hτ_sub_t₀_nn : 0 ≤ τ - t₀ := by linarith [hτ.1]
    have hτ_sub_t₀_le : τ - t₀ ≤ T := by linarith [hτ.2]
    have h_GB :=
      gronwallBound_zero_le (K := K_lip) (ε := εg) (x := τ - t₀)
        hK_lip_pos hεg_nn hτ_sub_t₀_nn
    have h_mono : εg * (τ - t₀) * exp (K_lip * (τ - t₀)) ≤ εg * T * exp (K_lip * T) := by
      have h1 : εg * (τ - t₀) ≤ εg * T := mul_le_mul_of_nonneg_left hτ_sub_t₀_le hεg_nn
      have h2 : exp (K_lip * (τ - t₀)) ≤ exp (K_lip * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ_sub_t₀_le hK_lip_nn)
      exact mul_le_mul h1 h2 (le_of_lt (exp_pos _)) (mul_nonneg hεg_nn (le_of_lt hT))
    have h_GB' : gronwallBound 0 K_lip εg (τ - t₀) ≤ εg * T * exp (K_lip * T) :=
      le_trans h_GB h_mono
    have h_eq_factor : εg * T * exp (K_lip * T) = GfactorR * εg := by
      rw [hGfactorR_def]; ring
    rw [h_eq_factor] at h_GB'
    exact le_trans hG h_GB'
  have h_diff_left : ∀ τ ∈ Icc (t₀ - T) t₀,
      ‖α_h τ - β_h τ‖ ≤ GfactorR * (ε_target * CE * ‖h‖) := by
    intro τ hτ
    let ψ : ℝ → ℝ := fun s => 2 * t₀ - s
    set αR : ℝ → E := α_h ∘ ψ with hαR_def
    set βR : ℝ → E := β_h ∘ ψ with hβR_def
    set vR : ℝ → E → E := fun τ x => -f (2 * t₀ - τ) x with hvR_def
    set sR : ℝ → Set E := fun τ => closedBall (Φ ⟨x₀, 2 * t₀ - τ⟩) δ_K_strict with hsR_def
    have hsub_full : Icc t₀ (t₀ + T) ⊆ Icc (t₀ - T) (t₀ + T) := Icc_subset_Icc_left (by linarith)
    have hψ_reflect_in_sub : ∀ s ∈ Icc t₀ (t₀ + T), 2 * t₀ - s ∈ Icc (t₀ - T) (t₀ + T) := by
      intro s hs
      refine ⟨by linarith [hs.2], by linarith [hs.1, hT.le]⟩
    have hψ_deriv : ∀ s, HasDerivAt ψ (-1 : ℝ) s := fun s => by
      have h1 : HasDerivAt (fun s => 2 * t₀ - s) (-1 : ℝ) s := by
        have hraw := (hasDerivAt_const s (2 * t₀)).sub (hasDerivAt_id s)
        have hfun : ((fun _ : ℝ => 2 * t₀) - id) = fun r : ℝ => 2 * t₀ - r := by
          funext r
          rfl
        rw [hfun] at hraw
        simpa only [zero_sub] using hraw
      exact h1
    have h_neg_lip_one : LipschitzWith 1 (Neg.neg : E → E) := LipschitzWith.id.neg
    have hvR_lip : ∀ τ' ∈ Ico t₀ (t₀ + T),
        LipschitzOnWith ⟨K_lip, hK_lip_nn⟩ (vR τ') (sR τ') := by
      intro τ' hτ'R
      have hτ'_sub : 2 * t₀ - τ' ∈ Icc (t₀ - T) (t₀ + T) :=
        hψ_reflect_in_sub τ' ⟨hτ'R.1, le_of_lt hτ'R.2⟩
      have h_lip := hf_lip_ball (2 * t₀ - τ') hτ'_sub
      have h_eq : vR τ' = (Neg.neg : E → E) ∘ f (2 * t₀ - τ') := rfl
      rw [h_eq]
      have h_coe : (⟨K_lip, hK_lip_nn⟩ : ℝ≥0) = 1 * ⟨K_lip, hK_lip_nn⟩ := by
        rw [one_mul]
      rw [h_coe]
      exact h_neg_lip_one.comp_lipschitzOnWith h_lip
    have hψ_cont : Continuous ψ := by
      have h_id : Continuous (id : ℝ → ℝ) := continuous_id
      have h_const : Continuous (fun _ : ℝ => 2 * t₀) := continuous_const
      have : Continuous (fun s : ℝ => 2 * t₀ - s) := h_const.sub h_id
      exact this
    have hψ_cont_R : ContinuousOn ψ (Icc t₀ (t₀ + T)) := hψ_cont.continuousOn
    have hψ_maps_full : MapsTo ψ (Icc t₀ (t₀ + T)) (Icc tmin tmax) := by
      intro s hs
      exact hsub (hψ_reflect_in_sub s hs)
    have hαR_cont_R : ContinuousOn αR (Icc t₀ (t₀ + T)) := hα_h_cont.comp hψ_cont_R hψ_maps_full
    have hψ_maps_sub : MapsTo ψ (Icc t₀ (t₀ + T)) (Icc (t₀ - T) (t₀ + T)) :=
      hψ_reflect_in_sub
    have hβR_cont_R : ContinuousOn βR (Icc t₀ (t₀ + T)) := hβ_h_cont.comp hψ_cont_R hψ_maps_sub
    have hαR_deriv_R : ∀ τ' ∈ Ico t₀ (t₀ + T),
        HasDerivWithinAt αR (vR τ' (αR τ')) (Ici τ') τ' := by
      intro τ' hτ'R
      have hτ'_full : 2 * t₀ - τ' ∈ Icc tmin tmax :=
        hsub (hψ_reflect_in_sub τ' ⟨hτ'R.1, le_of_lt hτ'R.2⟩)
      have hτ'_Ioc_full : 2 * t₀ - τ' ∈ Ioc tmin tmax := by
        refine ⟨?_, hτ'_full.2⟩
        have hτ'_gt : 2 * t₀ - τ' > t₀ - T := by linarith [hτ'R.2]
        have minTime_le_initial : tmin ≤ t₀ - T :=
          (hsub (Set.left_mem_Icc.mpr (by linarith : t₀ - T ≤ t₀ + T))).1
        linarith
      have h_d := hΦ.hasDerivWithinAt (x₀ + h) hxh_mem_ball (2 * t₀ - τ') hτ'_full
      have h_d_left :
          HasDerivWithinAt α_h (f (2 * t₀ - τ') (α_h (2 * t₀ - τ'))) (Iic (2 * t₀ - τ'))
            (2 * t₀ - τ') :=
        hasDerivWithinAt_Iic_of_Icc h_d hτ'_Ioc_full
      have hψ_dwa : HasDerivWithinAt ψ (-1 : ℝ) (Ici τ') τ' :=
        (hψ_deriv τ').hasDerivWithinAt
      have hψ_maps' : MapsTo ψ (Ici τ') (Iic (2 * t₀ - τ')) := by
        intro s hs
        have hs_ge : τ' ≤ s := hs
        change 2 * t₀ - s ≤ 2 * t₀ - τ'
        linarith
      have h_comp := HasDerivWithinAt.scomp (g₁ := α_h) (h := ψ)
        τ' h_d_left hψ_dwa hψ_maps'
      have h_simplify : (-1 : ℝ) • f (2 * t₀ - τ') (α_h (2 * t₀ - τ'))
          = vR τ' (αR τ') := by
        change (-1 : ℝ) • f (2 * t₀ - τ') (α_h (2 * t₀ - τ'))
          = -f (2 * t₀ - τ') (α_h (2 * t₀ - τ'))
        rw [neg_one_smul]
      rw [h_simplify] at h_comp
      exact h_comp
    have hβR_deriv_R : ∀ τ' ∈ Ico t₀ (t₀ + T),
        HasDerivWithinAt βR (-(f (2 * t₀ - τ') (Φ ⟨x₀, 2 * t₀ - τ'⟩) + A (2 * t₀ - τ')
          (y_h (2 * t₀ - τ'))))
          (Ici τ') τ' := by
      intro τ' hτ'R
      have hτ'_sub : 2 * t₀ - τ' ∈ Icc (t₀ - T) (t₀ + T) :=
        hψ_reflect_in_sub τ' ⟨hτ'R.1, le_of_lt hτ'R.2⟩
      have hτ'_Ioc_sub : 2 * t₀ - τ' ∈ Ioc (t₀ - T) (t₀ + T) := by
        refine ⟨?_, hτ'_sub.2⟩
        linarith [hτ'R.2]
      have h_d := hβ_h_deriv (2 * t₀ - τ') hτ'_sub
      have h_d_left :
          HasDerivWithinAt β_h (f (2 * t₀ - τ') (Φ ⟨x₀, 2 * t₀ - τ'⟩) + A (2 * t₀ - τ')
            (y_h (2 * t₀ - τ')))
            (Iic (2 * t₀ - τ')) (2 * t₀ - τ') :=
        hasDerivWithinAt_Iic_of_Icc h_d hτ'_Ioc_sub
      have hψ_dwa : HasDerivWithinAt ψ (-1 : ℝ) (Ici τ') τ' :=
        (hψ_deriv τ').hasDerivWithinAt
      have hψ_maps' : MapsTo ψ (Ici τ') (Iic (2 * t₀ - τ')) := by
        intro s hs
        have hs_ge : τ' ≤ s := hs
        change 2 * t₀ - s ≤ 2 * t₀ - τ'
        linarith
      have h_comp := HasDerivWithinAt.scomp (g₁ := β_h) (h := ψ)
        τ' h_d_left hψ_dwa hψ_maps'
      have h_simplify :
          (-1 : ℝ) • (f (2 * t₀ - τ') (Φ ⟨x₀, 2 * t₀ - τ'⟩)
              + A (2 * t₀ - τ') (y_h (2 * t₀ - τ')))
            = -(f (2 * t₀ - τ') (Φ ⟨x₀, 2 * t₀ - τ'⟩)
              + A (2 * t₀ - τ') (y_h (2 * t₀ - τ'))) := by
        rw [neg_one_smul]
      rw [h_simplify] at h_comp
      exact h_comp
    have hf_bound : ∀ τ' ∈ Ico t₀ (t₀ + T), dist (vR τ' (αR τ')) (vR τ' (αR τ')) ≤ 0 := by
      intro _ _; rw [dist_self]
    have hfs : ∀ τ' ∈ Ico t₀ (t₀ + T), αR τ' ∈ sR τ' := by
      intro τ' hτ'R
      change α_h (2 * t₀ - τ') ∈ closedBall (Φ ⟨x₀, 2 * t₀ - τ'⟩) δ_K_strict
      exact hα_h_mem_ball (2 * t₀ - τ') (hψ_reflect_in_sub τ' ⟨hτ'R.1, le_of_lt hτ'R.2⟩)
    set εg : ℝ := ε_target * CE * ‖h‖ with hεg_def
    have hεg_nn : 0 ≤ εg := by
      have : 0 ≤ ε_target * CE := mul_nonneg (le_of_lt hε_target_pos) hCE_nn
      exact mul_nonneg this hh_nn
    have hg_bound : ∀ τ' ∈ Ico t₀ (t₀ + T),
        dist (-(f (2 * t₀ - τ') (Φ ⟨x₀, 2 * t₀ - τ'⟩) + A (2 * t₀ - τ') (y_h (2 * t₀ - τ'))))
            (vR τ' (βR τ')) ≤ εg := by
      intro τ' hτ'R
      have hτ'_sub : 2 * t₀ - τ' ∈ Icc (t₀ - T) (t₀ + T) :=
        hψ_reflect_in_sub τ' ⟨hτ'R.1, le_of_lt hτ'R.2⟩
      have h_res := h_residual_bound (2 * t₀ - τ') hτ'_sub
      have h_ybd := hy_h_bd (2 * t₀ - τ') hτ'_sub
      have h_combine : ε_target * ‖y_h (2 * t₀ - τ')‖ ≤ εg := by
        rw [hεg_def, mul_assoc]
        exact mul_le_mul_of_nonneg_left h_ybd (le_of_lt hε_target_pos)
      change dist _ (-f (2 * t₀ - τ') (β_h (2 * t₀ - τ'))) ≤ εg
      rw [dist_eq_norm]
      have h_diff_eq :
          -(f (2 * t₀ - τ') (Φ ⟨x₀, 2 * t₀ - τ'⟩) + A (2 * t₀ - τ') (y_h (2 * t₀ - τ')))
            - (-f (2 * t₀ - τ') (β_h (2 * t₀ - τ')))
            = -(f (2 * t₀ - τ') (Φ ⟨x₀, 2 * t₀ - τ'⟩) + A (2 * t₀ - τ') (y_h (2 * t₀ - τ'))
                - f (2 * t₀ - τ') (β_h (2 * t₀ - τ'))) := by abel
      rw [h_diff_eq, norm_neg]
      exact le_trans h_res h_combine
    have hgs : ∀ τ' ∈ Ico t₀ (t₀ + T), βR τ' ∈ sR τ' := by
      intro τ' hτ'R
      change β_h (2 * t₀ - τ') ∈ closedBall (Φ ⟨x₀, 2 * t₀ - τ'⟩) δ_K_strict
      exact hβ_h_mem_ball (2 * t₀ - τ') (hψ_reflect_in_sub τ' ⟨hτ'R.1, le_of_lt hτ'R.2⟩)
    have ha_initial : dist (αR t₀) (βR t₀) ≤ 0 := by
      change dist (α_h (2 * t₀ - t₀)) (β_h (2 * t₀ - t₀)) ≤ 0
      have h_simp : 2 * t₀ - t₀ = t₀ := by ring
      rw [h_simp, hα_h_initial, hβ_h_initial, dist_self]
    set s_eval : ℝ := 2 * t₀ - τ with hs_eval_def
    have hs_eval_mem : s_eval ∈ Icc t₀ (t₀ + T) := by
      refine ⟨?_, ?_⟩
      · rw [hs_eval_def]; linarith [hτ.2]
      · rw [hs_eval_def]; linarith [hτ.1]
    have hG := dist_le_of_approx_trajectories_ODE_of_mem
      (v := vR) (s := sR) (K := ⟨K_lip, hK_lip_nn⟩)
      (f := αR) (g := βR) (f' := fun τ' => vR τ' (αR τ'))
      (g' := fun τ' => -(f (2 * t₀ - τ') (Φ ⟨x₀, 2 * t₀ - τ'⟩)
        + A (2 * t₀ - τ') (y_h (2 * t₀ - τ'))))
      (εf := 0) (εg := εg) (δ := 0)
      hvR_lip hαR_cont_R hαR_deriv_R hf_bound hfs
      hβR_cont_R hβR_deriv_R hg_bound hgs ha_initial s_eval hs_eval_mem
    rw [dist_eq_norm] at hG
    have h_zero_add : (0 : ℝ) + εg = εg := zero_add _
    rw [h_zero_add] at hG
    have hαR_eval : αR s_eval = α_h τ := by
      change α_h (2 * t₀ - s_eval) = α_h τ
      have : 2 * t₀ - s_eval = τ := by rw [hs_eval_def]; ring
      rw [this]
    have hβR_eval : βR s_eval = β_h τ := by
      change β_h (2 * t₀ - s_eval) = β_h τ
      have : 2 * t₀ - s_eval = τ := by rw [hs_eval_def]; ring
      rw [this]
    rw [hαR_eval, hβR_eval] at hG
    have hs_diff_nn : 0 ≤ s_eval - t₀ := by rw [hs_eval_def]; linarith [hτ.2]
    have hs_diff_le : s_eval - t₀ ≤ T := by rw [hs_eval_def]; linarith [hτ.1]
    have h_GB :=
      gronwallBound_zero_le (K := K_lip) (ε := εg) (x := s_eval - t₀)
        hK_lip_pos hεg_nn hs_diff_nn
    have h_mono : εg * (s_eval - t₀) * exp (K_lip * (s_eval - t₀)) ≤ εg * T * exp (K_lip * T) := by
      have h1 : εg * (s_eval - t₀) ≤ εg * T := mul_le_mul_of_nonneg_left hs_diff_le hεg_nn
      have h2 : exp (K_lip * (s_eval - t₀)) ≤ exp (K_lip * T) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left hs_diff_le hK_lip_nn
      exact mul_le_mul h1 h2 (le_of_lt (exp_pos _)) (mul_nonneg hεg_nn (le_of_lt hT))
    have h_GB' : gronwallBound 0 K_lip εg (s_eval - t₀) ≤ εg * T * exp (K_lip * T) :=
      le_trans h_GB h_mono
    have h_eq_factor : εg * T * exp (K_lip * T) = GfactorR * εg := by
      rw [hGfactorR_def]; ring
    rw [h_eq_factor] at h_GB'
    exact le_trans hG h_GB'
  have h_diff_full : ∀ τ ∈ Icc (t₀ - T) (t₀ + T),
      ‖α_h τ - β_h τ‖ ≤ GfactorR * (ε_target * CE * ‖h‖) := by
    intro τ hτ
    rcases le_or_gt τ t₀ with hle | hgt
    · exact h_diff_left τ ⟨hτ.1, hle⟩
    · exact h_diff_right τ ⟨le_of_lt hgt, hτ.2⟩
  have h_final_bd : ‖α_h t - β_h t‖ ≤ GfactorR * (ε_target * CE * ‖h‖) := h_diff_full t ht
  have h_lhs : α_h t - β_h t = Φ ⟨x₀ + h, t⟩ - Φ ⟨x₀, t⟩ - Lmap h := by
    change Φ ⟨x₀ + h, t⟩ - (Φ ⟨x₀, t⟩ + y_h t) = _
    have : Lmap h = vSolution h t := rfl
    rw [this]; abel
  rw [h_lhs] at h_final_bd
  have h_bound_le : GfactorR * (ε_target * CE * ‖h‖) ≤ c * ‖h‖ := by
    have h1 : GfactorR * (ε_target * CE * ‖h‖) = (ε_target * GfactorR * CE) * ‖h‖ := by ring
    rw [h1]
    apply mul_le_mul_of_nonneg_right (le_of_lt hε_target_le_one) hh_nn
  exact le_trans h_final_bd h_bound_le

end MainTheorem

end Flow
end ODE
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/ODE/Flow/C1Regularity/FrechetDerivative.lean ======
