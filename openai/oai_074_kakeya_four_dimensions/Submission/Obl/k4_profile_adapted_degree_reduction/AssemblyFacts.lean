import Submission.Obl.k4_profile_adapted_degree_reduction.Defs
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.CurrentCellSupport

/-!
# Small facts of the frozen data used by the incoherent assembly (x1100)

The planar velocity of almost every original incidence is at most `K k`. The clock of an
original level is at least `(κ₁ s_i - δ₀) L` in units of `log N`.
-/

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory Set
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource (planarVelocity)

noncomputable section

/-- **Velocities are bounded almost everywhere** under the original incidence law. -/
theorem ae_planarVelocity_le {N K : ℕ → ℝ} {L d S η : ℝ} {W : ℕ → ℕ}
    {ω : (k : ℕ) → Fin (W k) → ℝ} {ν : (k : ℕ) → Fin (W k) → Measure Ln}
    {E : (k : ℕ) → Fin (W k) → Set Ev} {P : (k : ℕ) → Fin (W k) → Po}
    {B : (k : ℕ) → Fin (W k) → ℝ} {f : ℝ → ℝ}
    {g : (k : ℕ) → Fin (W k) → ℝ → Ob → ENNReal}
    {G : (k : ℕ) → Fin (W k) → ℝ → (Ob × (Fin 2 → ℤ)) → ENNReal}
    (hp : pb N K L d S η W ω ν E P B f g G) (k : ℕ) (w : Fin (W k)) :
    ∀ᵐ z ∂(((ν k w).prod volume).restrict (E k w)), ‖planarVelocity z.1‖ ≤ K k := by
  rcases hp with ⟨_, _, _, _, _, _, _, _, ⟨M, D, hfmt⟩, _⟩
  have hk := (hfmt k).2.2.2.1 w
  have hae : ∀ᵐ l ∂(ν k w), ∀ t ∈ Icc (0 : ℝ) 1, ‖y l t‖ + ‖v l‖ ≤ K k ∧ _ :=
    hk.2.2.2.2.2.2.2.2.2.2.2.1
  have hae' : ∀ᵐ l ∂(ν k w), ‖planarVelocity l‖ ≤ K k := by
    filter_upwards [hae] with l hl
    have h := (hl 0 ⟨le_rfl, zero_le_one⟩).1
    have hy := norm_nonneg (y l 0)
    change ‖v l‖ ≤ K k
    linarith
  exact ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae hae')

/-- **The clock of an original level.** -/
theorem clock_lower {Nk L κ₁ δ₀ σ κ : ℝ} {W m Mp Dp C : ℕ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {f : ℝ → ℝ}
    {s r : ℕ → ℝ} {T : ℕ → ℕ} {nw : ℕ → ℝ}
    {lev : Fin C → ℕ} {par : Fin C → Fin C} {γ : Fin C → Fin W}
    {j : Fin C → ℕ} {c u : Fin C → P2} {Q : Fin C → Matrix (Fin 2) (Fin 2) ℝ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {lst : ℕ → Fin W → Ob → Finset (Fin C)}
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C lev par γ j c u Q R A F lst)
    (hN : 1 < Nk) {i : ℕ} (hi : i < m) :
    (κ₁*s i-δ₀)*L ≤ Real.log ((2 : ℝ)^T i)/Real.log Nk := by
  have h := (hpath.2.2.2.2.1 i hi).2.2.1
  have hN0 : 0 < Nk := zero_lt_one.trans hN
  have hlogN : 0 < Real.log Nk := Real.log_pos hN
  rw [le_div_iff₀ hlogN]
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) h
  rw [Real.log_rpow hN0] at hlog
  exact hlog

/-- **The query window and the class depth.** With `Qd = min L ((s_F + gain + δ₀) L)`, the
deep level `F` at `4 gain/κ₁ ≤ s_F - s_i ≤ 5 gain/κ₁` above the atlas level `i`: -/
theorem depth_window {L gain δ₀ κ₁ si sF ri rF : ℝ} (hL : 0 < L) (hκ₁ : 0 < κ₁)
    (hκ₁1 : κ₁ ≤ 1) (hg : 0 < gain) (hgκ : gain ≤ κ₁/512) (hδ0 : 0 < δ₀)
    (hδg : δ₀ ≤ gain/100) (hsi_hi : si ≤ 1/2)
    (hsg1 : 4*gain/κ₁ ≤ sF-si) (hsg2 : sF-si ≤ 5*gain/κ₁)
    (hri : |ri-si*L| ≤ δ₀*L) (hrF : |rF-sF*L| ≤ δ₀*L) :
    gain*L ≤ min L ((sF+gain+δ₀)*L)-ri ∧
    min L ((sF+gain+δ₀)*L)-ri ≤ 100*gain*L/κ₁^2 ∧
    rF ≤ L ∧ gain*L ≤ min L ((sF+gain+δ₀)*L)-rF ∧
    min L ((sF+gain+δ₀)*L)-rF ≤ L/8 ∧ 2*min L ((sF+gain+δ₀)*L)-rF ≤ L := by
  rw [abs_le] at hri hrF
  have hgk : gain/κ₁ ≤ 1/512 := by rw [div_le_iff₀ hκ₁]; linarith
  have e5 : 5*gain/κ₁ = 5*(gain/κ₁) := by ring
  have e4 : 4*gain/κ₁ = 4*(gain/κ₁) := by ring
  rw [e4] at hsg1
  rw [e5] at hsg2
  have h5 : 5*(gain/κ₁) ≤ 5/512 := by linarith
  have h4 : 0 ≤ 4*(gain/κ₁) := by positivity
  have hgs : gain ≤ 1/512 := by linarith
  have hδs : δ₀ ≤ 1/51200 := by linarith
  have hsF : sF ≤ 1/2+5/512 := by linarith
  have hQup : min L ((sF+gain+δ₀)*L) ≤ (sF+gain+δ₀)*L := min_le_right _ _
  have hQup' : min L ((sF+gain+δ₀)*L) ≤ L := min_le_left _ _
  -- products with L
  have p1 : (gain+si+δ₀)*L ≤ 1*L := mul_le_mul_of_nonneg_right (by linarith) hL.le
  have p2 : (si)*L ≤ sF*L := mul_le_mul_of_nonneg_right (by linarith) hL.le
  have p3 : (gain+sF+δ₀)*L ≤ 1*L := mul_le_mul_of_nonneg_right (by linarith) hL.le
  have p4 : (gain+2*δ₀)*L ≤ (1/8)*L := mul_le_mul_of_nonneg_right (by linarith) hL.le
  have p5 : (sF+2*gain+3*δ₀)*L ≤ 1*L := mul_le_mul_of_nonneg_right (by linarith) hL.le
  have p6 : (sF+δ₀)*L ≤ 1*L := mul_le_mul_of_nonneg_right (by linarith) hL.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [le_sub_iff_add_le]
    apply le_min
    · nlinarith
    · nlinarith
  · have hκ2 : κ₁^2 ≤ κ₁ := by nlinarith
    have hX1 : gain/κ₁ ≤ gain/κ₁^2 := div_le_div_of_nonneg_left hg.le (by positivity) hκ2
    have hX2 : gain ≤ gain/κ₁^2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have h : sF-si+gain+2*δ₀ ≤ 100*(gain/κ₁^2) := by
      linarith
    have hm := mul_le_mul_of_nonneg_right h hL.le
    have e3 : 100*gain*L/κ₁^2 = 100*(gain/κ₁^2)*L := by ring
    rw [e3]
    nlinarith
  · nlinarith
  · rw [le_sub_iff_add_le]
    apply le_min
    · nlinarith
    · nlinarith
  · nlinarith
  · nlinarith

/-- **The atlas fit precision is finer than the query depth.** -/
theorem query_le_fit_depth {L gain δ₀ κ₁ e si sF ri clock : ℝ} (hL : 0 < L) (hκ₁ : 0 < κ₁)
    (hκ₁1 : κ₁ ≤ 1) (he : 0 < e) (he8 : e ≤ 1/8) (hg : 0 < gain)
    (hgeκ : gain ≤ e*κ₁^2/64) (hδ0 : 0 < δ₀) (hδg : δ₀ ≤ gain/100) (hsi_lo : 1/4 ≤ si)
    (hsg2 : sF-si ≤ 5*gain/κ₁) (hri : |ri-si*L| ≤ δ₀*L) (hclock : (κ₁*si-δ₀)*L ≤ clock) :
    min L ((sF+gain+δ₀)*L) ≤ ri+e*clock := by
  rw [abs_le] at hri
  have e5 : 5*gain/κ₁ = 5*(gain/κ₁) := by ring
  rw [e5] at hsg2
  have hgk : gain/κ₁ ≤ e*κ₁/64 := by
    rw [div_le_iff₀ hκ₁]
    nlinarith
  have hg1 : gain ≤ e*κ₁/64 := by
    have : e*κ₁^2 ≤ e*κ₁ := by nlinarith
    linarith
  have hδ1 : δ₀ ≤ e*κ₁/6400 := by linarith
  have hkey : sF+gain+δ₀ ≤ (si-δ₀)+e*(κ₁*si-δ₀) := by
    have h1 : e*κ₁/4 ≤ e*(κ₁*si) := by nlinarith
    have h2 : e*δ₀ ≤ δ₀ := by nlinarith
    nlinarith
  have hp := mul_le_mul_of_nonneg_right hkey hL.le
  have hc := mul_le_mul_of_nonneg_left hclock he.le
  calc min L ((sF+gain+δ₀)*L) ≤ (sF+gain+δ₀)*L := min_le_right _ _
    _ ≤ ((si-δ₀)+e*(κ₁*si-δ₀))*L := hp
    _ = (si*L-δ₀*L)+e*((κ₁*si-δ₀)*L) := by ring
    _ ≤ ri+e*clock := by linarith

/-- **Powers of `N` eventually exceed any constant.** -/
theorem eventually_const_le_rpow {N : ℕ → ℝ} (hN : Filter.Tendsto N Filter.atTop Filter.atTop)
    {ε : ℝ} (hε : 0 < ε) (C : ℝ) : ∀ᶠ k in Filter.atTop, C ≤ N k ^ ε := by
  have h := (tendsto_rpow_atTop hε).comp hN
  exact h.eventually_ge_atTop C

end

end Submission.Obl.k4_profile_adapted_degree_reduction
