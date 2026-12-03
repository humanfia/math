-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Scalar/UniformMenu.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Scalar/UniformMenu.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.Narrow.Scalar.TransferS
import Submission.Obl.br3_ren_wang.Narrow.Scalar.Qualitative
import Submission.Obl.br3_ren_wang.Narrow.Scalar.Generic
import Submission.Obl.br3_ren_wang.Narrow.Menu.ControlledWindowFiniteGrid

/-!
# The uniform finite scalar selection for o209

Own code of session x0827 (o209). There is one `e > 0` and one `n₀` such that every finite
original profile with horizon `n ≥ n₀`, error `ε ≤ e` and point excess `θ` has a finite gain
`e` in one of three shapes:

* `FinS1`: a soft head and a full tube;
* `FinS2`: soft, a full middle window, soft;
* `FinB`: soft, an affine controlled B window, soft.

The pencil certificates carry slack `ψ(g) n` for any monotone positive allowance `ψ`. The B
window keeps a chord tolerance `ε` and a slope interval `[lo, hi]`; both are fixed before the
profiles. The proof chains the following steps:

* the qualitative selection `shapes_of_contProfile`, from o005/x0114's complete menu;
* the pointwise transfers `finS1_of_close` and `finS2_of_close`;
* o005/x0114's `controlledPointWindowGain_on_fine_grids_with_lengths` (ported);
* the generic compactness `uniform_of_transfer`.
-/

namespace Submission.Obl.br3_ren_wang.Narrow.Scalar

open Submission.Obl.br3_ren_wang.Narrow (FiniteOriginalProfiles)
open Submission.Lib.BR3ChartChainCuts (cutCost)

namespace M
export Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional
  (controlledJoinedCost controlledPointWindowGain_on_fine_grids_with_lengths)
end M

/-- The finite controlled B gain: an affine window `[a, b]` with chord slope `D ∈ [lo, hi]` and
chord tolerance `ε`, between two soft windows. The gain `e n` holds at every natural cut. -/
def FinB (s d γ e eB ε lo hi : ℝ) (n : ℕ) (h : ℕ → ℝ) : Prop :=
  ∃ (a b : ℕ) (D : ℝ), a < b ∧ b < n ∧ e * n ≤ (b : ℝ) - a ∧ e * n ≤ (n : ℝ) - b ∧
    lo ≤ D ∧ D ≤ hi ∧ D * ((b : ℝ) - a) = h b - h a ∧
    (∀ t : ℕ, t ≤ b - a → |h (a + t) - h a - D * t| ≤ ε * ((b : ℝ) - a)) ∧
    ∀ p q u v : ℕ, p ≤ q → q ≤ a → b ≤ u → u ≤ v → v ≤ n →
      ((d + s) / 2 - γ + e) * n ≤
        windowCostNat h (s / 2 - γ) 0 a p q + ((D + s) / 2 - γ + eB) * ((b : ℝ) - a) +
          windowCostNat h (s / 2 - γ) b n u v

/-- The finite menu. -/
def FinMenu (s d γ e : ℝ) (ψ : ℝ → ℝ) (eB ε lo hi : ℝ) (n : ℕ) (h f : ℕ → ℝ) : Prop :=
  FinS1 s d γ e ψ n h f ∨ FinS2 s d γ e ψ n h f ∨ FinB s d γ e eB ε lo hi n h

/-- The S1 branch is a pointwise transfer. -/
theorem pointwiseTransfer_S1 {s d γ θ : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (ψ : ℝ → ℝ) (hψ : ∀ x : ℝ, 0 < x → 0 < ψ x)
    (hψmono : ∀ x y : ℝ, 0 < x → x ≤ y → ψ x ≤ ψ y)
    {H F : ℝ → ℝ} (hprof : ContProfile s d θ H F) (hgain : S1Gain H F s d γ) :
    PointwiseTransfer s d (fun r N hh ff => FinS1 s d γ r ψ N hh ff) H F := by
  obtain ⟨a, c, α, β, e, ha, hc, hac, hα, hα1, hβ, hβ1, he, hcoarse, hcert, hcost⟩ := hgain
  obtain ⟨gs, hgs_def⟩ : ∃ g : ℝ, g = min (min (min (e / 2) (s / 2)) (min (α / 2) (c / 2)))
      (min (β / 2) ((1 - a - c) / 2)) := ⟨_, rfl⟩
  have hgs0 : 0 < gs := by
    rw [hgs_def]
    exact lt_min (lt_min (lt_min (by positivity) (by positivity))
      (lt_min (by positivity) (by positivity))) (lt_min (by positivity) (by linarith))
  have hψpos := hψ (gs / 2) (by positivity)
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = min (min (min (e / 362) ((1 - a - c) / 4))
      (min (α / 4) (β / 4))) (min (gs / 2) (ψ (gs / 2) / 5)) := ⟨_, rfl⟩
  have hσ : 0 < σ := by
    rw [hσdef]
    exact lt_min (lt_min (lt_min (by positivity) (by linarith)) (lt_min (by positivity)
      (by positivity))) (lt_min (by positivity) (by positivity))
  have hσ1 : σ ≤ e / 362 := by
    rw [hσdef]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hσ2 : σ ≤ (1 - a - c) / 4 := by
    rw [hσdef]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hσ3 : σ ≤ α / 4 := by
    rw [hσdef]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hσ4 : σ ≤ β / 4 := by
    rw [hσdef]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hσ6 : σ ≤ gs / 2 := by
    rw [hσdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hσ5 : 5 * σ ≤ ψ (gs / 2) := by
    have : σ ≤ ψ (gs / 2) / 5 := by
      rw [hσdef]; exact (min_le_right _ _).trans (min_le_right _ _)
    linarith
  rw [hgs_def] at hσ5 hσ6
  refine ⟨σ, hσ, ?_⟩
  intro r hr hrσ N hh ff ε hN hP hNσ hεσ hclose
  exact finS1_of_close hs0.le hs1 hγ0 hγ1 hprof ha hc hac hα hα1 hβ hβ1 he hcoarse hcert hcost
    ψ hψmono hN hP hr hrσ hNσ hεσ hclose hσ1 hσ2 hσ3 hσ4 hσ6 hσ5

/-- The S2 branch is a pointwise transfer. -/
theorem pointwiseTransfer_S2 {s d γ θ : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (ψ : ℝ → ℝ) (hψ : ∀ x : ℝ, 0 < x → 0 < ψ x)
    (hψmono : ∀ x y : ℝ, 0 < x → x ≤ y → ψ x ≤ ψ y)
    {H F : ℝ → ℝ} (hprof : ContProfile s d θ H F) (hgain : S2Gain H F s d γ) :
    PointwiseTransfer s d (fun r N hh ff => FinS2 s d γ r ψ N hh ff) H F := by
  obtain ⟨a₁, a₂, α, e, ha₁, ha₁₂, ha₂, hα, hα1, he, hcert, hcost⟩ := hgain
  obtain ⟨gs, hgs_def⟩ : ∃ g : ℝ, g = min (min (e / 2) (s / 2)) (min (α / 2) ((a₂ - a₁) / 2)) :=
    ⟨_, rfl⟩
  have hgs0 : 0 < gs := by
    rw [hgs_def]
    exact lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by linarith))
  have hψpos := hψ (gs / 2) (by positivity)
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = min (min (e / 90) ((a₂ - a₁) / 4))
      (min (α / 4) (min (gs / 2) (ψ (gs / 2) / 5))) := ⟨_, rfl⟩
  have hσ : 0 < σ := by
    rw [hσdef]
    exact lt_min (lt_min (by positivity) (by linarith))
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hσ1 : σ ≤ e / 90 := by rw [hσdef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hσ2 : σ ≤ (a₂ - a₁) / 4 := by
    rw [hσdef]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hσ3 : σ ≤ α / 4 := by rw [hσdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hσ6 : σ ≤ gs / 2 := by
    rw [hσdef]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hσ5 : 5 * σ ≤ ψ (gs / 2) := by
    have : σ ≤ ψ (gs / 2) / 5 := by
      rw [hσdef]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  rw [hgs_def] at hσ5 hσ6
  refine ⟨σ, hσ, ?_⟩
  intro r hr hrσ N hh ff ε hN hP hNσ hεσ hclose
  exact finS2_of_close hs0.le hs1 hγ0 hγ1 hprof ha₁ ha₁₂ ha₂ hα hα1 he hcert hcost ψ hψmono hN
    hP hr hrσ hNσ hεσ hclose hσ1 hσ2 hσ3 hσ6 hσ5

/-- The controlled B branch is a pointwise transfer. -/
theorem pointwiseTransfer_B {s d γ θ ε₀ ε eB lo hi : ℝ}
    (hε₀ : 0 ≤ ε₀) (hε : ε₀ < ε) (hlo : lo < d) (hhi : d + ε₀ < hi)
    {H F : ℝ → ℝ} (hprof : ContProfile s d θ H F)
    (hgain : M.ControlledPointWindowGain H s d γ ε₀ eB) :
    PointwiseTransfer s d (fun r N hh _ff => FinB s d γ r eB ε lo hi N hh) H F := by
  have hlip : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |H u - H v| ≤ 2 * |u - v| :=
    fun u hu v hv => hprof.abs_sub_le hu.1 hu.2 hv.1 hv.2
  obtain ⟨e, δ, ell, n₀, he, hδ, hell, hn₀, hgrid⟩ :=
    M.controlledPointWindowGain_on_fine_grids_with_lengths (by norm_num : (0 : ℝ) ≤ 2) hε₀ hlip
      hgain hε hlo hhi
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = min (min δ e) (min ell (1 / (n₀ : ℝ))) := ⟨_, rfl⟩
  have hσ : 0 < σ := by
    rw [hσdef]
    have : (0 : ℝ) < n₀ := Nat.cast_pos.mpr hn₀
    exact lt_min (lt_min hδ he) (lt_min hell (by positivity))
  refine ⟨σ, hσ, ?_⟩
  intro r hr hrσ N hh ff εf hN hP hNσ hεσ hclose
  have hσδ : σ ≤ δ := by rw [hσdef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hσe : σ ≤ e := by rw [hσdef]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hσl : σ ≤ ell := by rw [hσdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hσn : σ ≤ 1 / (n₀ : ℝ) := by rw [hσdef]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hn₀N : n₀ ≤ N := by
    have h1 : 1 / (N : ℝ) ≤ 1 / (n₀ : ℝ) := hNσ.trans hσn
    have h2 : (n₀ : ℝ) ≤ N := by
      have hn₀R : (0 : ℝ) < n₀ := Nat.cast_pos.mpr hn₀
      rwa [one_div_le_one_div hNR hn₀R] at h1
    exact_mod_cast h2
  have hcl : ∀ t ∈ Set.Icc (0 : ℝ) 1, |lipExt N 2 hh t - H t| ≤ δ :=
    fun t ht => ((hclose t ht.1 ht.2).1).trans hσδ
  obtain ⟨a, b, hab, hbN, hlen1, hlen2, D, hDlo, hDhi, hD, hchord, hcost⟩ :=
    hgrid (lipExt N 2 hh) hcl N hn₀N
  have hgridv : ∀ j : ℕ, j ≤ N → lipExt N 2 hh ((j : ℝ) / N) = hh j / N :=
    fun j hj => hExt_grid hP hN hj
  have hadd : ∀ x y : ℕ, (x : ℝ) / N + (y : ℝ) / N = ((x + y : ℕ) : ℝ) / N := by
    intro x y; push_cast; ring
  refine ⟨a, b, D, hab, hbN, ?_, ?_, hDlo, hDhi, ?_, ?_, ?_⟩
  · have : r * N ≤ ell * N := mul_le_mul_of_nonneg_right (hrσ.trans hσl) hNR.le
    linarith
  · have : r * N ≤ ell * N := mul_le_mul_of_nonneg_right (hrσ.trans hσl) hNR.le
    linarith
  · rw [hgridv b hbN.le, hgridv a (hab.le.trans hbN.le)] at hD
    have e1 : D * ((b : ℝ) / N - (a : ℝ) / N) = D * ((b : ℝ) - a) / N := by ring
    rw [e1, div_sub_div_same, div_left_inj' hNR.ne'] at hD
    exact hD
  · intro t ht
    have hab' : a + t ≤ N := by omega
    have ht0 : (0 : ℝ) ≤ (t : ℝ) / N := by positivity
    have ht1 : (t : ℝ) / N ≤ (b : ℝ) / N - (a : ℝ) / N := by
      rw [div_sub_div_same]
      apply div_le_div_of_nonneg_right _ hNR.le
      have : t + a ≤ b := by omega
      have : (t : ℝ) + a ≤ b := by exact_mod_cast this
      linarith
    have hc := hchord ((t : ℝ) / N) ⟨ht0, ht1⟩
    rw [hadd, hgridv _ hab', hgridv a (hab.le.trans hbN.le)] at hc
    have e1 : hh (a + t) / N - hh a / N - D * ((t : ℝ) / N) =
        (hh (a + t) - hh a - D * t) / N := by ring
    have e2 : ε * ((b : ℝ) / N - (a : ℝ) / N) = ε * ((b : ℝ) - a) / N := by ring
    rw [e1, e2, abs_div, abs_of_pos hNR, div_le_div_iff_of_pos_right hNR] at hc
    exact hc
  · intro p q u v hpq hqa hbu huv hvN
    have hpN : p ≤ N := by omega
    have hqN : q ≤ N := by omega
    have hcst := hcost ((p : ℝ) / N) ((q : ℝ) / N) ((u : ℝ) / N) ((v : ℝ) / N) (by positivity)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hpq) hNR.le)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hqa) hNR.le)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hbu) hNR.le)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr huv) hNR.le)
      (by rw [div_le_one hNR]; exact_mod_cast hvN)
    have h1 := windowCostNat_scaled hN hh (lipExt N 2 hh) (s / 2 - γ) (x := 0) (y := a) (u := p)
      (v := q) (by simpa using hgridv 0 (Nat.zero_le N)) (hgridv p hpN) (hgridv q hqN)
    have h2 := windowCostNat_scaled hN hh (lipExt N 2 hh) (s / 2 - γ) (x := b) (y := N) (u := u)
      (v := v) (hgridv b hbN.le) (hgridv u (by omega)) (hgridv v hvN)
    have hNN : ((N : ℕ) : ℝ) / N = 1 := div_self hNR.ne'
    rw [hNN] at h2
    simp only [Nat.cast_zero, zero_div] at h1
    have hj : M.controlledJoinedCost (lipExt N 2 hh) s γ eB ((a : ℝ) / N) ((b : ℝ) / N) D
        ((p : ℝ) / N) ((q : ℝ) / N) ((u : ℝ) / N) ((v : ℝ) / N) =
        windowCost (lipExt N 2 hh) (s / 2 - γ) 0 ((a : ℝ) / N) ((p : ℝ) / N) ((q : ℝ) / N) +
          ((D + s) / 2 - γ + eB) * ((b : ℝ) / N - (a : ℝ) / N) +
          windowCost (lipExt N 2 hh) (s / 2 - γ) ((b : ℝ) / N) 1 ((u : ℝ) / N)
            ((v : ℝ) / N) := rfl
    rw [hj] at hcst
    rw [h1, h2]
    have e1 : ((D + s) / 2 - γ + eB) * ((b : ℝ) - a) =
        N * (((D + s) / 2 - γ + eB) * ((b : ℝ) / N - (a : ℝ) / N)) := by field_simp
    rw [e1]
    have hmul := mul_le_mul_of_nonneg_left hcst hNR.le
    have hre : r ≤ e := hrσ.trans hσe
    have : ((d + s) / 2 - γ + r) * N ≤ N * ((d + s) / 2 - γ + e) := by nlinarith
    linarith

theorem PointwiseTransfer.mono {s d : ℝ} {G₁ G₂ : ℝ → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → Prop}
    {H F : ℝ → ℝ} (h : PointwiseTransfer s d G₁ H F)
    (himp : ∀ r N hh ff, G₁ r N hh ff → G₂ r N hh ff) : PointwiseTransfer s d G₂ H F := by
  obtain ⟨σ, hσ, hT⟩ := h
  exact ⟨σ, hσ, fun r hr hrσ N hh ff ε hN hP hNσ hεσ hcl =>
    himp r N hh ff (hT r hr hrσ N hh ff ε hN hP hNσ hεσ hcl)⟩

/-- **The uniform finite scalar selection of o209.** One gain `e > 0` and one horizon `n₀` work
for every finite original profile with point excess `θ`. The B tolerances `ε₀ < ε`, the slope
interval `lo < d`, `d + ε₀ < hi`, the B gain `eB ≥ ε₀`, and the slack allowance `ψ` are all fixed
before the profiles. -/
theorem uniform_fin_menu {s d γ θ ε₀ ε eB lo hi : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hsd : s ≤ d)
    (hds : d + s ≤ 2) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hθ : 0 < θ) (hε₀ : 0 < ε₀) (hε : ε₀ < ε)
    (heB : 0 < eB) (hε₀B : ε₀ ≤ eB) (hlo : lo < d) (hhi : d + ε₀ < hi)
    (ψ : ℝ → ℝ) (hψ : ∀ x : ℝ, 0 < x → 0 < ψ x)
    (hψmono : ∀ x y : ℝ, 0 < x → x ≤ y → ψ x ≤ ψ y) :
    ∃ e : ℝ, 0 < e ∧ ∃ n₀ : ℕ, ∀ (n : ℕ) (h f : ℕ → ℝ) (εp : ℝ), n₀ ≤ n → εp ≤ e →
      FiniteOriginalProfiles s d εp (εp * n) n h f → (∃ k ≤ n, d * k + θ * n ≤ h k) →
      FinMenu s d γ e ψ eB ε lo hi n h f := by
  have hd0 : 0 ≤ d := le_trans hs.le hsd
  have hd2 : d ≤ 2 := by linarith
  apply uniform_of_transfer hs.le hs1 hd0 hd2
    (fun r N hh ff => FinMenu s d γ r ψ eB ε lo hi N hh ff)
  intro H F hprof
  rcases shapes_of_contProfile hs hγ hsd hds hθ hε₀ heB hε₀B hprof with h1 | h2 | h3
  · exact (pointwiseTransfer_S1 hs hs1 hγ.le hγ1 ψ hψ hψmono hprof h1).mono
      (fun r N hh ff hg => Or.inl hg)
  · exact (pointwiseTransfer_S2 hs hs1 hγ.le hγ1 ψ hψ hψmono hprof h2).mono
      (fun r N hh ff hg => Or.inr (Or.inl hg))
  · exact (pointwiseTransfer_B hε₀.le hε hlo hhi hprof h3).mono
      (fun r N hh ff hg => Or.inr (Or.inr hg))

/-! ## Realization-facing consequences -/

/-- S1 chart floor. Suppose the finite S1 bound holds at every natural cut, an actual head
realizes some head cut, and the actual inner floors `X u` dominate the full inner cost at some
inner cut pair. Then `Imin = (t + g) n - head` is at most `cutCost β` of the floors at every
chart cut pair. -/
theorem s1_chart_floor {n : ℕ} {h : ℕ → ℝ} {s d γ g α β : ℝ} {a c : ℕ} (hβ : 0 < β)
    (hall : ∀ oP oQ u v p q r z : ℕ, FinCutsIn n a c oP oQ u v p q r z →
      ((d + s) / 2 - γ + g) * n ≤ finS1Cost n h s γ α β a c oP oQ u v p q r z)
    {head : ℝ} (hhead : ∃ oP oQ : ℕ, oP ≤ oQ ∧ oQ ≤ a ∧ windowCostNat h (s / 2 - γ) 0 a oP oQ ≤ head)
    (X : ℕ → ℝ)
    (hX : ∀ u : ℕ, a + c + u ≤ n → ∃ p q : ℕ, u ≤ p ∧ p ≤ q ∧ q ≤ u + c ∧
      innerFullNat h α γ a c u p q ≤ X u) :
    ∀ u v : ℕ, u ≤ v → a + c + v ≤ n →
      ((d + s) / 2 - γ + g) * n - head ≤
        cutCost β γ ((v : ℝ) - u) (X u) (X v) ((n : ℝ) - a - c - v) := by
  intro u v huv hv
  obtain ⟨oP, oQ, hPQ, hQa, hhd⟩ := hhead
  obtain ⟨p, q, hup, hpq, hq, hXu⟩ := hX u (by omega)
  obtain ⟨r, z, hvr, hrz, hz, hXv⟩ := hX v hv
  have hc := hall oP oQ u v p q r z ⟨hPQ, hQa, huv, hv, hup, hpq, hq, hvr, hrz, hz⟩
  unfold finS1Cost tubeOuterCost at hc
  have hcentral := central_le_cutCost (γ := γ) (L := (v : ℝ) - u)
    (A := innerFullNat h α γ a c u p q) (B := innerFullNat h α γ a c v r z)
    (tail := (n : ℝ) - a - c - v) hβ
  have hmono := Submission.Lib.BR3ChartChainCuts.cutCost_mono (p := β) (γ := γ)
    (L := (v : ℝ) - u) (tail := (n : ℝ) - a - c - v) hXu hXv
  linarith

/-- S2 total. Each of the three actual windows realizes its own cut cost at some cut; then their
sum is at least `(t + g) n`. -/
theorem s2_total {n : ℕ} {h : ℕ → ℝ} {s d γ g α : ℝ} {a₁ a₂ : ℕ}
    (hall : ∀ oP oQ p q u v : ℕ, FinCuts2In n a₁ a₂ oP oQ p q u v →
      ((d + s) / 2 - γ + g) * n ≤ finS2Cost n h s γ α a₁ a₂ oP oQ p q u v)
    {W₁ W₂ W₃ : ℝ}
    (h1 : ∃ oP oQ : ℕ, oP ≤ oQ ∧ oQ ≤ a₁ ∧ windowCostNat h (s / 2 - γ) 0 a₁ oP oQ ≤ W₁)
    (h2 : ∃ p q : ℕ, a₁ ≤ p ∧ p ≤ q ∧ q ≤ a₂ ∧
      cutCost α γ ((q : ℝ) - p) (h p - h a₁) (h q - h a₁) ((a₂ : ℝ) - q) ≤ W₂)
    (h3 : ∃ u v : ℕ, a₂ ≤ u ∧ u ≤ v ∧ v ≤ n ∧ windowCostNat h (s / 2 - γ) a₂ n u v ≤ W₃) :
    ((d + s) / 2 - γ + g) * n ≤ W₁ + W₂ + W₃ := by
  obtain ⟨oP, oQ, hPQ, hQa, hw1⟩ := h1
  obtain ⟨p, q, hp, hpq, hq, hw2⟩ := h2
  obtain ⟨u, v, hu, huv, hv, hw3⟩ := h3
  have hc := hall oP oQ p q u v ⟨hPQ, hQa, hp, hpq, hq, hu, huv, hv⟩
  unfold finS2Cost at hc
  linarith

end Submission.Obl.br3_ren_wang.Narrow.Scalar
