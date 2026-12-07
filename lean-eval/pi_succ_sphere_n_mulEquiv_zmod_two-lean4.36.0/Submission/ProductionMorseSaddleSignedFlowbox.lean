import Submission.LevelOrbit

/-!
# Signed local flow coordinates

The ordinary flow-box theorem records only the absolute size of the local
flow time.  For oriented saddle-arc recovery we also need its sign.  Near a
fiber point, the sign of the flow time is the sign of displacement against
the oriented unit kernel vector at that point.
-/

set_option autoImplicit false

noncomputable section

open Set Function Metric
open scoped RealInnerProductSpace

namespace Submission

variable {n : ℕ}

/-- Signed refinement of `TamedField.exists_flowbox`.  The local flow time
has the same sign as displacement in the oriented tangent direction at the
base point. -/
theorem TamedField.exists_signed_flowbox {X : FramedLevelSet n}
    (V : TamedField X)
    {q : EuclideanSpace ℝ (Fin (n + 1))} (hq : q ∈ X.fiber)
    {c : ℝ} (hc : 0 < c) :
    ∃ r > 0, ∀ x ∈ X.fiber ∩ ball q r, ∃ s : ℝ,
      |s| < c ∧ V.flow q s = x ∧
      (0 < s ↔ 0 < ⟪tauField X.g q, x - q⟫) ∧
      (s < 0 ↔ ⟪tauField X.g q, x - q⟫ < 0) := by
  let τ : EuclideanSpace ℝ (Fin (n + 1)) := tauField X.g q
  let h : ℝ → ℝ := fun s => ⟪τ, V.flow q s - q⟫
  let h' : ℝ → ℝ := fun s => ⟪τ, V.v (V.flow q s)⟫
  have hder : ∀ s, HasDerivAt h (h' s) s := by
    intro s
    have h₁ : HasDerivAt (fun _ : ℝ => τ) 0 s := hasDerivAt_const s τ
    have h₂ : HasDerivAt (fun u => V.flow q u - q)
        (V.v (V.flow q s)) s :=
      (V.hasDerivAt_flow q s).sub_const q
    simpa [h, h'] using h₁.inner ℝ h₂
  have h'cont : Continuous h' := by
    exact continuous_const.inner
      (V.smooth.continuous.comp (V.continuous_flow q))
  have h'zero : h' 0 = 1 := by
    dsimp [h', τ]
    rw [V.flow_zero, V.v_eq_tau_of_mem_fiber hq,
      real_inner_self_eq_norm_sq,
      norm_tauField (X.fiber_subset_regularSet hq)]
    norm_num
  have hopen : IsOpen {s : ℝ | 0 < h' s} :=
    isOpen_lt continuous_const h'cont
  have hzero : (0 : ℝ) ∈ {s : ℝ | 0 < h' s} := by
    change 0 < h' 0
    rw [h'zero]
    norm_num
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  let d : ℝ := min (ε / 2) (c / 2)
  have hd : 0 < d := by
    dsimp [d]
    exact lt_min (by linarith) (by linarith)
  have hdc : d < c := by
    dsimp [d]
    exact (min_le_right _ _).trans_lt (by linarith)
  have hdε : d < ε := by
    dsimp [d]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hmono : StrictMonoOn h (Ioo (-d) d) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo (-d) d)
    · exact fun s hs => (hder s).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ioo] at hs
      rw [(hder s).deriv]
      apply hεsub
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact (abs_lt.mpr hs).trans (by simpa using hdε)
  obtain ⟨r, hr, hbox⟩ := V.exists_flowbox hq hd
  refine ⟨r, hr, ?_⟩
  intro x hx
  obtain ⟨s, hs, hsx⟩ := hbox x hx
  refine ⟨s, hs.trans hdc, hsx, ?_, ?_⟩
  · have hsI : s ∈ Ioo (-d) d := (abs_lt.mp hs)
    have hzeroI : (0 : ℝ) ∈ Ioo (-d) d := by
      constructor <;> linarith
    have hhzero : h 0 = 0 := by
      simp [h, V.flow_zero]
    constructor
    · intro hspos
      have hlt := hmono hzeroI hsI hspos
      rw [hhzero] at hlt
      simpa [h, hsx] using hlt
    · intro hdisp
      by_contra hnpos
      have hsle : s ≤ 0 := le_of_not_gt hnpos
      rcases hsle.eq_or_lt with hseq | hsneg
      · subst s
        have hxq : x = q := by simpa using hsx.symm
        subst x
        simp at hdisp
      · have hlt := hmono hsI hzeroI hsneg
        rw [hhzero] at hlt
        have : ⟪tauField X.g q, x - q⟫ < 0 := by
          simpa [h, τ, hsx] using hlt
        linarith
  · have hsI : s ∈ Ioo (-d) d := (abs_lt.mp hs)
    have hzeroI : (0 : ℝ) ∈ Ioo (-d) d := by
      constructor <;> linarith
    have hhzero : h 0 = 0 := by
      simp [h, V.flow_zero]
    constructor
    · intro hsneg
      have hlt := hmono hsI hzeroI hsneg
      rw [hhzero] at hlt
      simpa [h, τ, hsx] using hlt
    · intro hdisp
      by_contra hnneg
      have hsge : 0 ≤ s := le_of_not_gt hnneg
      rcases hsge.eq_or_lt with hseq | hspos
      · subst s
        have hxq : x = q := by simpa using hsx.symm
        subst x
        simp at hdisp
      · have hlt := hmono hzeroI hsI hspos
        rw [hhzero] at hlt
        have : 0 < ⟪tauField X.g q, x - q⟫ := by
          simpa [h, τ, hsx] using hlt
        linarith

end Submission
