import Submission.Obl.k4_profile_adapted_degree_reduction.TemplateWidth
import Submission.Obl.k4_profile_adapted_degree_reduction.TemplateEnvelopes

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4PotentialStripAtlas
open Submission.Lib.K4PotentialStripAtlas.Narrowing
open Submission.Lib.K4PotentialPlaneMenus

noncomputable section

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- The actual chart predicate supplies the normalized velocity bound in
both gauges for every original assigned line, before any source restriction. -/
theorem AtlasData.Valid.native_gauge_velocity_bound
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hj : ∀ b, j (d.Χ b) < 2 ^ T d.i) (hκ : 1 ≤ Nk^α)
    (b : Fin d.C₂) (i : Fin 2) (l : Ln) (hl : l ∈ d.A₂ b) :
    |((PlaneTemplateRefinement.nativeFrame
      (GaugeTemplateParents.gauge (d.stripParent T γ j R hj b) i)).normTraj l).2 3| ≤
        2 * Nk^α := by
  have hh := GaugeTemplateParents.gauge_valid (hd.stripParent_valid hj b) i
  have hl' : l ∈ (GaugeTemplateParents.gauge (d.stripParent T γ j R hj b) i).trajectories := by
    unfold GaugeTemplateParents.gauge
    split_ifs <;> exact hl
  exact (PlaneTemplateRefinement.chart_native_bounds _ hh hκ l hl').1

set_option maxHeartbeats 1000000 in
/-- Fixed powers choose the entire geometric refinement.  The format budget
`40*M` is fixed before `α,τ`; only four elementary positive-power margins
remain, in addition to the original covered mass and actual terminal list. -/
theorem AtlasData.Valid.wi_of_template_power_budgets
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hj : ∀ b, j (d.Χ b) < 2 ^ T d.i) (hq : 1 ≤ q)
    {n M Mi Di : ℕ} {τ g : ℝ}
    (hN : 2 ≤ Nk) (hL : 0 ≤ L) (hB : ∀ w, 0 ≤ B w)
    (hg : 0 < g) (hgdef : g = gain*L) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hαg : α ≤ g) (hατ : α ≤ τ) (hτ : 0 < τ)
    (hM1 : 1 ≤ M) (hMf : Mf ≤ M) (hgM : 3*g ≤ (M : ℝ))
    (hn : (n : ℝ) ≤ Nk^M) (hclock : (2 : ℝ)^T d.i ≤ Nk^M)
    (hD : 2*((q : ℝ)+1)^2+2 ≤ Nk^M)
    (hMi : 40*M ≤ Mi) (hDi : max (max Df q) 1 ≤ Di)
    (h4 : 4 ≤ Nk^τ) (hK4 : 4*Nk^α ≤ Nk^(2*g))
    (hsize : 10*Nk^(2*α) ≤ Nk^τ)
    (hmult : (162*(q : ℝ))*Nk^(2*α) ≤ Nk^τ)
    (hdet : 5*Nk^(2*α) ≤ Nk^g)
    (P : Fin d.C₂ → Fin 2 → MvPolynomial (Fin 3) ℝ)
    (hP : ∀ b i, (P b i).totalDegree ≤ q) (slope : Fin n → ℝ)
    (ε : Fin d.C₂ → Fin 2 → ℝ)
    (hlist : ∀ w o,
      ((templateTerminalList (d.stripParent T γ j R hj) P q slope ε (Nk^(2*g))
        (FiniteSlopePalette.codeRange (Nk^(2*g)) (2*Nk^α)) B (δ Nk L) w o).card : ℝ) ≤
          Nk^α*(18*(q : ℝ)))
    (hdepth : r d.i + 2*gain*L ≤ L)
    (hmass : ENNReal.ofReal (Nk^(-τ)) ≤ ∑ b, ENNReal.ofReal (ω (γ (d.Χ b))) *
      ((ν (γ (d.Χ b))).prod volume) (d.F₂ b ∩ Prod.fst ⁻¹'
        (⋃ i, GaugeTemplateParents.templateSet (d.stripParent T γ j R hj) P q slope ε (Nk^(2*g))
          (FiniteSlopePalette.codeRange (Nk^(2*g)) (2*Nk^α)) b i))) :
    wi Nk L W ω ν E B m r T nw gain Mi Di τ := by
  classical
  have hN1 : 1 ≤ Nk := by linarith
  have hN0 : 0 < Nk := by linarith
  let H0 := Nk^M
  let U := Nk^α
  let K := Nk^(2*g)
  let codes := FiniteSlopePalette.codeRange K (2*U)
  let bins := ⌈Nk^(3*g)⌉₊
  have hH : 2 ≤ H0 := by
    have hh : Nk ≤ Nk^M := by simpa only [pow_one] using pow_le_pow_right₀ hN1 hM1
    exact hN.trans hh
  have hH1 : 1 ≤ H0 := by linarith
  have hU1 : 1 ≤ U := Real.one_le_rpow hN1 hα
  have hK1 : 1 ≤ K := Real.one_le_rpow hN1 (by positivity)
  have hK0 : 0 < K := by positivity
  have hUH : U ≤ H0 := by
    calc Nk^α ≤ Nk^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hα1
      _ ≤ Nk^M := by simpa only [Real.rpow_one, pow_one] using pow_le_pow_right₀ hN1 hM1
  have hKH : K ≤ H0 := by
    change Nk^(2*g) ≤ Nk^M
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have h3H : Nk^(3*g) ≤ H0 := by
    change Nk^(3*g) ≤ Nk^M
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN1 hgM
  have hbins : (bins : ℝ) ≤ 2*H0 := by
    have hh := (Nat.ceil_lt_add_one (Real.rpow_nonneg hN0.le (3*g))).le
    linarith
  have hc : (codes.card : ℝ) ≤ 225*H0^4 := template_codes_envelope hH hK1 hU1 hKH hUH
  have hx : Nk^Mf ≤ H0 := pow_le_pow_right₀ hN1 hMf
  obtain ⟨hbudget, hcenter, hentry, hfmt, hcard⟩ := template_format_envelope hH
    (show 0 ≤ Nk^Mf by positivity) hx (Nat.cast_nonneg n) hn
    (show 0 ≤ 2*((q : ℝ)+1)^2+2 by positivity) hD
    (Nat.cast_nonneg codes.card) hc (Nat.cast_nonneg bins) hbins
  have hH16 : H0^16 = Nk^(16*M) := by dsimp only [H0]; rw [← pow_mul]; congr 1; omega
  have hH40 : H0^40 ≤ Nk^Mi := by
    have he : H0^40 = Nk^(40*M) := by dsimp only [H0]; rw [← pow_mul]; congr 1; omega
    rw [he]
    exact pow_le_pow_right₀ hN1 hMi
  have hκτ : U ≤ Nk^τ := Real.rpow_le_rpow_of_exponent_le hN1 hατ
  have hbinrange : U ≤ (bins : ℝ)*K⁻¹ := by
    have hh : Nk^(3*g)*K⁻¹ = Nk^g := by
      dsimp only [K]
      rw [← Real.rpow_neg hN0.le, ← Real.rpow_add hN0]
      congr 1
      ring
    calc
      U ≤ Nk^g := Real.rpow_le_rpow_of_exponent_le hN1 hαg
      _ = Nk^(3*g)*K⁻¹ := hh.symm
      _ ≤ (bins : ℝ)*K⁻¹ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  have hbox : (bins : ℝ)*K⁻¹ + 2*(3+4*U) ≤ 16*H0 := by
    have hi : K⁻¹ ≤ 1 := (inv_le_one₀ hK0).mpr hK1
    have hh : (bins : ℝ)*K⁻¹ ≤ 2*H0 := by
      exact (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg bins)).trans (by simpa only [mul_one] using hbins)
    nlinarith
  have hsize' : U*(2*(U+(1+(⌈1+2*U⌉₊ : ℝ))*K⁻¹)) ≤ Nk^τ := by
    have hh := local_frame_slack_bound hU1 (by positivity : 0 ≤ 2*U) hK1
      (by change 2*(2*Nk^α) ≤ Nk^(2*g); linarith [hK4])
    have he : U^2 = Nk^(2*α) := by
      dsimp only [U]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
      congr 1
      ring
    exact hh.trans (by simpa only [he] using hsize)
  have hmult' : (Nk^α*(18*(q : ℝ)))*(2*(⌈1+2*U⌉₊ : ℝ)+1) ≤ Nk^τ := by
    have hh := ceil_one_add_le (by positivity : 0 ≤ 2*U)
    have ht : 2*(⌈1+2*U⌉₊ : ℝ)+1 ≤ 9*U := by nlinarith
    have he : U*U = Nk^(2*α) := by
      dsimp only [U]
      rw [← Real.rpow_add hN0]
      congr 1
      ring
    calc
      _ ≤ (U*(18*(q : ℝ)))*(9*U) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = (162*(q : ℝ))*Nk^(2*α) := by rw [← he]; ring
      _ ≤ _ := hmult
  have hdet' : U*(1+(⌈1+2*U⌉₊ : ℝ))*K⁻¹ ≤ Nk^(-(gain*L)) := by
    have hh := local_determinant_factor_bound hU1 (by positivity : 0 ≤ 2*U) le_rfl hK0
    have he : U^2 = Nk^(2*α) := by
      dsimp only [U]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
      congr 1
      ring
    calc
      _ ≤ 5*U^2*K⁻¹ := hh
      _ ≤ Nk^g*K⁻¹ := mul_le_mul_of_nonneg_right (by simpa only [he] using hdet) (by positivity)
      _ = Nk^(-g) := by
        dsimp only [K]
        rw [← Real.rpow_neg hN0.le, ← Real.rpow_add hN0]
        congr 1
        ring
      _ = _ := by rw [hgdef]
  refine hd.wi_of_gauge_templates (M' := 16*M) (H₁ := H0^16) (H₂ := 16*H0)
    (Hoff := 3+4*U) hj hq P hP slope ε K codes bins hN1 hL hB hK0 hU1 hκτ h4
    (by simpa only [hH16, Nat.cast_mul, Nat.cast_ofNat] using hbudget)
    (by omega) hlist (fun b i l hl => hd.native_gauge_velocity_bound hj hU1 b i l hl)
    hbinrange (fun c hc => by
      have hh := offset_le_of_codeRange hK1 (by positivity : 0 ≤ 2*U) hc
      linarith)
    (one_le_pow₀ hH1) (by nlinarith) (hclock.trans ?_) (by rw [← hH16]) hbox
    (hcenter.trans hH40) ?_ hsize' (by rw [← hH16]; linarith [hfmt.trans hH40])
    (by omega) hDi ?_ (by simpa only [one_mul] using hmult') hdet' hdepth hmass
  · simpa only [pow_one, hH16] using pow_le_pow_right₀ hH1 (by norm_num : 1 ≤ 16)
  · apply le_trans _ (hentry.trans hH40)
    rw [← hH16]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (local_frame_entry_factor_bound hU1 (by positivity : 0 ≤ 2*U) hK1
      (by change 2*(2*Nk^α) ≤ Nk^(2*g); linarith [hK4])).trans
    gcongr
  · apply le_trans _ (hcard.trans hH40)
    have hcount := hd.2.2.2.2.2.1.trans hx
    simp only [one_mul]
    gcongr

end
end Submission.Obl.k4_profile_adapted_degree_reduction
