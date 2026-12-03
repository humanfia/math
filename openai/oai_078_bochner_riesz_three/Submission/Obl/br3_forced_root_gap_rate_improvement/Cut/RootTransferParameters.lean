/-
Adapted from this LOT tree, obligation o139, session x0595, branch x0595 at
6d23a5f, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/RootTransferParameters.lean
(the session's own notes there credit x0504/x0506/x0476 for inherited parts).
Only the namespace and the module paths were changed (Systems/Interface -> Model).
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.RootAnalysisGap

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

/-- All fixed factors in the root prediction and cover alphabets. -/
noncomputable def rootCoverLogConstant (R C : ℝ) : ℝ :=
  (3 / 2 : ℝ) * Real.log 2 + 6 * Real.log (4 * R + 11) +
    2 * Real.log (8 * R + 29) + (3 / 2 : ℝ) * Real.log (2 * C)

/-- The actual integer prediction and cover alphabets cost at most eight
logarithmic units of the enlargement and one class constant. -/
theorem originalRootCoverError_le {R T C : ℝ} (hR : 0 ≤ R) (hT : 1 ≤ T) (_hC : 0 < C) :
    originalRootCoverError R T C ≤ 8 * Real.log T + rootCoverLogConstant R C := by
  let r := T + 2 * R + 2
  let c := 4 * R + 11
  let d := 8 * R + 29
  let F := (2 * r + 1) ^ 2 * (2 * (r + 2) + 1) ^ 2
  let L := ⌈F⌉₊
  let M := ⌈2 * r + 7⌉₊
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hc : 1 ≤ c := by dsimp [c]; linarith
  have hd : 0 < d := by dsimp [d]; linarith
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hcT : 1 ≤ c * T := one_le_mul_of_one_le_of_one_le hc hT
  have hf₁ : 2 * r + 1 ≤ c * T := by
    have hh := mul_nonneg hR (sub_nonneg.mpr hT)
    dsimp [r, c]
    nlinarith
  have hf₂ : 2 * (r + 2) + 1 ≤ c * T := by
    have hh := mul_nonneg hR (sub_nonneg.mpr hT)
    dsimp [r, c]
    nlinarith
  have hF1 : 1 ≤ F := by
    have h1 : 1 ≤ (2 * r + 1) ^ 2 := by nlinarith
    have h2 : 1 ≤ (2 * (r + 2) + 1) ^ 2 := by nlinarith
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hF : F ≤ (c * T) ^ 4 := by
    calc
      _ ≤ (c * T) ^ 2 * (c * T) ^ 2 := by
        dsimp [F]
        gcongr
      _ = _ := by ring
  have hL : (L : ℝ) ≤ 2 * (c * T) ^ 4 := by
    have hceil : (L : ℝ) < F + 1 := Nat.ceil_lt_add_one (by linarith : 0 ≤ F)
    have hone : 1 ≤ (c * T) ^ 4 := one_le_pow₀ hcT
    linarith
  have hL0 : (0 : ℝ) < L := zero_lt_one.trans_le (hF1.trans (Nat.le_ceil _))
  have hM : (M : ℝ) ≤ 2 * r + 8 := by
    have hh := Nat.ceil_lt_add_one (by linarith : 0 ≤ 2 * r + 7)
    dsimp [M]
    linarith
  have hQ : 2 * (M : ℝ) + 1 ≤ d * T := by
    have hh := mul_nonneg hR (sub_nonneg.mpr hT)
    dsimp [d, r] at *
    nlinarith
  have hQ0 : 0 < 2 * (M : ℝ) + 1 := by positivity
  have hlogL : Real.log (L : ℝ) ≤ Real.log 2 + 4 * Real.log c + 4 * Real.log T := by
    have hh := Real.log_le_log hL0 hL
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ (by positivity : c * T ≠ 0)),
      Real.log_pow, Real.log_mul (by positivity : c ≠ 0) hT0.ne'] at hh
    norm_num at hh
    nlinarith
  have hlogQ : Real.log (((2 * M + 1) ^ 4 : ℕ) : ℝ) ≤
      4 * Real.log d + 4 * Real.log T := by
    push_cast
    have hh := Real.log_le_log (pow_pos hQ0 4) (pow_le_pow_left₀ hQ0.le hQ 4)
    rw [Real.log_pow, Real.log_pow, Real.log_mul hd.ne' hT0.ne'] at hh
    norm_num at hh
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    nlinarith
  change (3 / 2 : ℝ) * Real.log (L : ℝ) +
    (1 / 2 : ℝ) * Real.log (((2 * M + 1) ^ 4 : ℕ) : ℝ) +
      (3 / 2 : ℝ) * Real.log (2 * C) ≤ _
  dsimp only [rootCoverLogConstant]
  change _ ≤ 8 * Real.log T +
    ((3 / 2 : ℝ) * Real.log 2 + 6 * Real.log c + 2 * Real.log d +
      (3 / 2 : ℝ) * Real.log (2 * C))
  nlinarith

/-- The enlargement exponent is chosen before the tail order; its
constant is then allowed to fix the precision threshold. -/
theorem exists_root_tail_order {δ A : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ C : ℝ, 0 < C → ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        C / (ε ^ (-δ)) ^ (2 * (N + 1)) ≤ ε ^ A / 2 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (A / (2 * δ))
  have hN' := (div_lt_iff₀ (by positivity : 0 < 2 * δ)).mp hN
  let p := δ * (2 * (N + 1) : ℕ) - A
  have hp : 0 < p := by dsimp [p]; push_cast; nlinarith
  refine ⟨N, ?_⟩
  intro C hC
  refine ⟨Real.exp (-(Real.log (2 * C) / p)), Real.exp_pos _, ?_⟩
  intro ε hε hεsmall
  have hlog := Real.log_lt_log hε hεsmall
  rw [Real.log_exp] at hlog
  have hcost : Real.log (2 * C) / p < -Real.log ε := by linarith
  have hcost' := (div_lt_iff₀ hp).mp hcost
  have hbase := Real.rpow_pos_of_pos hε (-δ)
  apply (Real.log_le_log_iff (div_pos hC (pow_pos hbase _))
    (div_pos (Real.rpow_pos_of_pos hε A) (by norm_num))).mp
  rw [Real.log_div hC.ne' (pow_ne_zero _ hbase.ne'), Real.log_pow,
    Real.log_rpow hε,
    Real.log_div (Real.rpow_pos_of_pos hε A).ne' (by norm_num), Real.log_rpow hε]
  rw [Real.log_mul (by norm_num) hC.ne'] at hcost'
  dsimp [p] at hcost'
  push_cast at hcost' ⊢
  nlinarith

/-- The original-coefficient gap transfers uniformly to every actual
root analysis law. All enlargement, decay-order, floor and cover choices
precede the precision and every physical finite family or current law. -/
theorem PacketSystem.exists_uniform_root_analysis_gap_bound (B : ClassBounds) (hR : 0 ≤ B.R)
    (ha₀ : 0 < B.a₀)
    (hA : ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ k,
      B.A k ≤ A₀ ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : PacketSystem, S.InClass B → S.t = 0 → S.ε < ε₀ →
      ∀ γ K α κ : ℝ, 0 ≤ γ → γ ≤ 1 → 0 ≤ κ → κ ≤ 3 →
        S.RootBoundedS γ K → K = PacketSystem.rootLevel S γ →
        PacketSystem.RootGap S γ α κ →
      ∀ (k : ℕ) (p : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture),
        S.EndpointLaw p D →
        (∀ O j, 0 < p O j → S.HP / 2 - α ≤ (D j).b) →
        S.scoreNat γ p D ≤ (K - κ + η) * S.ℓ := by
  let δ := η / 32
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N, htail⟩ := exists_root_tail_order (A := 4 * B.Hhi + 4) hδ
  obtain ⟨C, Cₗ, hC, hCₗ, hgap⟩ :=
    PacketSystem.exists_root_analysis_gap_bound B hR ha₀ hA N
  obtain ⟨εT, hεT, htailT⟩ := htail C hC
  let L := max ((3 / 2 : ℝ) * Real.log Cₗ)
    (max (4 * rootCoverLogConstant B.R C / η) (3 * Real.log 2 / η))
  refine ⟨min εT (Real.exp (-L)), lt_min hεT (Real.exp_pos _), ?_⟩
  intro S hS ht hε γ K α κ hγ hγ1 hκ hκ3 hK hcanonical hroot k p D hp hwidth
  have hell := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ell_pos hS
  have hlarge : L < S.ℓ := by
    have hh := Real.log_lt_log hS.1 (hε.trans_le (min_le_right _ _))
    rw [Real.log_exp, Submission.Obl.br3_packet_preliminary_rate.PacketSystem.log_eps_eq hS] at hh
    linarith
  have hlow : (3 / 2 : ℝ) * Real.log Cₗ ≤ S.ℓ :=
    (le_max_left _ _).trans hlarge.le
  have hcoverConstant : rootCoverLogConstant B.R C ≤ (η / 4) * S.ℓ := by
    have hh : 4 * rootCoverLogConstant B.R C / η ≤ S.ℓ :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hlarge.le
    rw [div_le_iff₀ hη] at hh
    nlinarith
  have htag : (3 / 2 : ℝ) * Real.log 2 ≤ (η / 2) * S.ℓ := by
    have hh : 3 * Real.log 2 / η ≤ S.ℓ :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hlarge.le
    rw [div_le_iff₀ hη] at hh
    nlinarith
  let T := S.ε ^ (-δ)
  have hT : 1 ≤ T := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hS.1 hS.2.1.le
    (by linarith : -δ ≤ 0)
  have hcover := originalRootCoverError_le hR hT hC
  have hlogT : Real.log T = δ * S.ℓ := by
    dsimp [T]
    rw [Real.log_rpow hS.1, Submission.Obl.br3_packet_preliminary_rate.PacketSystem.log_eps_eq hS]
    ring
  rw [hlogT] at hcover
  have hcoverBudget : originalRootCoverError B.R T C ≤ (η / 2) * S.ℓ := by
    dsimp [δ] at hcover
    nlinarith
  have htailBudget : C / T ^ (2 * (N + 1)) ≤ S.ε ^ (4 * B.Hhi + 4) / 2 :=
    htailT S.ε hS.1 (hε.trans_le (min_le_left _ _))
  have hfinal := hgap S hS ht hlow T γ K α κ (η / 2) hT hγ hγ1 hκ hκ3
    (by positivity : 0 ≤ η / 2) hK hcanonical hroot htailBudget hcoverBudget k p D hp hwidth
  nlinarith

end Submission.Obl.br3_forced_root_gap_rate_improvement
