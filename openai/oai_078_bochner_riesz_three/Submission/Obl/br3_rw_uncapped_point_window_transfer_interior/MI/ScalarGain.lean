/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/MI/ScalarGain.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.UniformGeometry
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.JoinedWindows

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI

open Finset
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos log_mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection
open scoped Classical

theorem log_inv_wmesh (N a b : ℕ) :
    Real.log (1 / wmesh N a b) =
      ((N : ℝ) * Real.log 2) * (b - a : ℕ) + Real.log 4 := by
  rw [one_div, Real.log_inv, wmesh,
    Real.log_div (mesh_pos _ _).ne' (by norm_num), log_mesh]
  ring

theorem window_lengths_sum (J : ℕ) (lev : ℕ → ℕ) :
    (∑ i ∈ range J, ((lev (i + 1) : ℝ) - lev i)) = (lev J : ℝ) - lev 0 := by
  induction J with
  | zero => simp
  | succ J ih => rw [sum_range_succ, ih]; ring

/-- Omitting windows never increases their total length. The initial
occupied level may be positive and may have more than one root. -/
theorem active_lengths_le (J H : ℕ) (lev : ℕ → ℕ)
    (hmono : ∀ i < J, lev i ≤ lev (i + 1)) (hH : lev J ≤ H)
    (active : ℕ → Prop) [DecidablePred active] :
    (∑ i ∈ (range J).filter active, ((lev (i + 1) : ℝ) - lev i)) ≤ H := by
  have hsum : (∑ i ∈ (range J).filter active, ((lev (i + 1) : ℝ) - lev i)) ≤
      ∑ i ∈ range J, ((lev (i + 1) : ℝ) - lev i) := by
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro i hi _
    exact sub_nonneg.mpr (Nat.cast_le.mpr (hmono i (mem_range.mp hi)))
  rw [window_lengths_sum] at hsum
  have hH' : (lev J : ℝ) ≤ H := Nat.cast_le.mpr hH
  linarith only [hsum, hH', Nat.cast_nonneg (α := ℝ) (lev 0)]

/-- Uniform output and bad-mass losses convert the actual window logarithms
to a weighted length sum. The positive `log 4` in each window mesh is kept
on the favourable side, so no finite constant is lost here. -/
theorem active_log_sum_lower (N J H : ℕ) (lev : ℕ → ℕ)
    (hmono : ∀ i < J, lev i ≤ lev (i + 1)) (hH : lev J ≤ H)
    (active : ℕ → Prop) [DecidablePred active] (rate α bad : ℕ → ℝ)
    {a B β : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hα0 : ∀ i < J, active i → 0 ≤ α i)
    (hαa : ∀ i < J, active i → α i ≤ a)
    (hαrate : ∀ i < J, active i → α i ≤ rate i)
    (hrate : ∀ i < J, active i → rate i ≤ B)
    (hbad0 : ∀ i < J, active i → 0 ≤ bad i)
    (hbadβ : ∀ i < J, active i → bad i ≤ β) :
    ((N : ℝ) * Real.log 2) *
        ((∑ i ∈ (range J).filter active, rate i * ((lev (i + 1) : ℝ) - lev i)) -
          (a + B * β) * H) ≤
      ∑ i ∈ range J, if active i then
        (rate i - α i) * Real.log (1 / wmesh N (lev i) (lev (i + 1))) * (1 - bad i)
        else 0 := by
  let A : ℝ := (N : ℝ) * Real.log 2
  let loss := a + B * β
  have hA : 0 ≤ A := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  have hloss : 0 ≤ loss := add_nonneg ha (mul_nonneg hB hβ)
  have hterm : ∀ i ∈ (range J).filter active,
      A * (rate i - loss) * ((lev (i + 1) : ℝ) - lev i) ≤
        (rate i - α i) * Real.log (1 / wmesh N (lev i) (lev (i + 1))) * (1 - bad i) := by
    intro i hi
    obtain ⟨hiJ, hia⟩ := mem_filter.mp hi
    have hiJ' := mem_range.mp hiJ
    have hlen : 0 ≤ (lev (i + 1) : ℝ) - lev i :=
      sub_nonneg.mpr (Nat.cast_le.mpr (hmono i hiJ'))
    have hdiff : 0 ≤ rate i - α i := sub_nonneg.mpr (hαrate i hiJ' hia)
    have hdiffB : rate i - α i ≤ B := by
      linarith only [hrate i hiJ' hia, hα0 i hiJ' hia]
    have hprod : (rate i - α i) * bad i ≤ B * β :=
      mul_le_mul hdiffB (hbadβ i hiJ' hia) (hbad0 i hiJ' hia) hB
    have hcoef : rate i - loss ≤ (rate i - α i) * (1 - bad i) := by
      dsimp [loss]
      nlinarith only [hprod, hαa i hiJ' hia]
    have hcoef0 : 0 ≤ (rate i - α i) * (1 - bad i) :=
      mul_nonneg hdiff (sub_nonneg.mpr ((hbadβ i hiJ' hia).trans hβ1))
    have hmain := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcoef hA) hlen
    have hconst := mul_nonneg hcoef0 (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4))
    rw [log_inv_wmesh, Nat.cast_sub (hmono i hiJ')]
    dsimp [A] at hmain
    nlinarith only [hmain, hconst]
  have hsum := sum_le_sum hterm
  have heq : (∑ i ∈ (range J).filter active,
      A * (rate i - loss) * ((lev (i + 1) : ℝ) - lev i)) =
      A * ((∑ i ∈ (range J).filter active, rate i * ((lev (i + 1) : ℝ) - lev i)) -
        loss * ∑ i ∈ (range J).filter active, ((lev (i + 1) : ℝ) - lev i)) := by
    simp_rw [show ∀ i : ℕ, A * (rate i - loss) * ((lev (i + 1) : ℝ) - lev i) =
        A * (rate i * ((lev (i + 1) : ℝ) - lev i)) -
          (A * loss) * ((lev (i + 1) : ℝ) - lev i) by intro i; ring]
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
    ring
  rw [heq] at hsum
  have hlength := mul_le_mul_of_nonneg_left
    (active_lengths_le J H lev hmono hH active) hloss
  have hscaled := mul_le_mul_of_nonneg_left hlength hA
  conv_rhs at hsum => rw [sum_filter]
  change A * (_ - loss * H) ≤ _
  linarith only [hsum, hscaled]

/-- The frozen fine-depth inequality bounds every original power loss by
its normalized number of grid blocks. -/
theorem original_precision_le_depth {N n : ℕ} {ρ : ℝ}
    (_hρ : 0 < ρ) (hscale : mesh N n ≤ ρ) :
    Real.log (1 / ρ) ≤ ((N : ℝ) * Real.log 2) * n := by
  have hh := Real.log_le_log (mesh_pos N n) hscale
  rw [log_mesh] at hh
  rw [one_div, Real.log_inv]
  nlinarith only [hh]

/-- Original source losses in the cap error split into a term proportional
to the retained horizon and a fixed term for the omitted terminal blocks. -/
theorem reserved_source_error_bound {N n H : ℕ} {ρ u C : ℝ}
    (hN : 0 < N) (hρ : 0 < ρ) (hscale : mesh N n ≤ ρ)
    (hnH : n ≤ H + 3) (hu : 0 ≤ u) :
    (u * Real.log (1 / ρ) + C) / ((N : ℝ) * Real.log 2) ≤
      u * (H + 3) + C / ((N : ℝ) * Real.log 2) := by
  have hA : 0 < (N : ℝ) * Real.log 2 :=
    mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos (by norm_num))
  have hdepth : (n : ℝ) ≤ H + 3 := by exact_mod_cast hnH
  have hlog := (original_precision_le_depth hρ hscale).trans
    (mul_le_mul_of_nonneg_left hdepth hA.le)
  have hmul := mul_le_mul_of_nonneg_left hlog hu
  apply (div_le_iff₀ hA).mpr
  rw [add_mul, div_mul_cancel₀ _ hA.ne']
  nlinarith only [hmul]

/-- Convert a logarithmic gain on a horizon at most three blocks before
the original depth to the original scale. Only the coefficient depends
on the discarded terminal blocks. -/
theorem power_bound_of_reserved_log {N n H : ℕ} {ρ M L b C : ℝ}
    (hρ : 0 < ρ) (hM : 0 < M) (hL : 0 < L) (hb : 0 ≤ b)
    (hscale : mesh N n ≤ ρ) (hnH : n ≤ H + 3)
    (hlog : Real.log M + b * ((N : ℝ) * Real.log 2) * H - C ≤ Real.log L) :
    Real.exp (-C - 3 * b * ((N : ℝ) * Real.log 2)) * ρ ^ (-b) * M ≤ L := by
  have hA : 0 ≤ (N : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  have hρlog := Real.log_le_log (mesh_pos N n) hscale
  rw [log_mesh] at hρlog
  have hdepth : (n : ℝ) ≤ H + 3 := by exact_mod_cast hnH
  have hdepthA := mul_le_mul_of_nonneg_left hdepth hA
  have hρlog' : -((N : ℝ) * Real.log 2) * (H + 3) ≤ Real.log ρ := by
    nlinarith only [hρlog, hdepthA]
  have hscaled := mul_le_mul_of_nonneg_left hρlog' hb
  apply (Real.log_le_log_iff (by positivity) hL).mp
  rw [Real.log_mul (by positivity) hM.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_rpow hρ]
  nlinarith only [hlog, hscaled]

/-- The scalar conclusion of the active-window product. A positive gain
in the weighted length sum survives uniformly small per-window output and
bad-mass losses, and yields the original power bound with an explicit
positive coefficient. -/
theorem power_bound_of_active_product {N n J H : ℕ} {ρ M L t g C : ℝ}
    (hρ : 0 < ρ) (hM : 0 < M) (hL : 0 < L) (ht : 0 ≤ t) (hg : 0 < g)
    (hscale : mesh N n ≤ ρ) (hnH : n ≤ H + 3)
    (lev : ℕ → ℕ) (hmono : ∀ i < J, lev i ≤ lev (i + 1)) (hH : lev J ≤ H)
    (active : ℕ → Prop) [DecidablePred active] (rate α bad : ℕ → ℝ)
    {a B β : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hα0 : ∀ i < J, active i → 0 ≤ α i)
    (hαa : ∀ i < J, active i → α i ≤ a)
    (hαrate : ∀ i < J, active i → α i ≤ rate i)
    (hrate : ∀ i < J, active i → rate i ≤ B)
    (hbad0 : ∀ i < J, active i → 0 ≤ bad i)
    (hbadβ : ∀ i < J, active i → bad i ≤ β)
    (hloss : a + B * β ≤ g / 2)
    (hsum : (t + g) * H - C ≤
      ∑ i ∈ (range J).filter active, rate i * ((lev (i + 1) : ℝ) - lev i))
    (hlog : Real.log M + (∑ i ∈ range J, if active i then
      (rate i - α i) * Real.log (1 / wmesh N (lev i) (lev (i + 1))) * (1 - bad i)
      else 0) - J ≤ Real.log L) :
    Real.exp (-(((N : ℝ) * Real.log 2) * C + J) -
        3 * (t + g / 2) * ((N : ℝ) * Real.log 2)) * ρ ^ (-(t + g / 2)) * M ≤ L := by
  have hA : 0 ≤ (N : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  have hwindow := active_log_sum_lower N J H lev hmono hH active rate α bad
    ha hB hβ hβ1 hα0 hαa hαrate hrate hbad0 hbadβ
  have hsumA := mul_le_mul_of_nonneg_left hsum hA
  have hsmall := mul_le_mul_of_nonneg_right hloss (Nat.cast_nonneg (α := ℝ) H)
  have hsmallA := mul_le_mul_of_nonneg_left hsmall hA
  apply power_bound_of_reserved_log hρ hM hL (by linarith : 0 ≤ t + g / 2) hscale hnH
  nlinarith only [hwindow, hsumA, hsmallA, hlog]

/-- The selected incidence exponent on the marked profile array. -/
noncomputable def joinedRate (K : ℕ) (c ε v s γ e : ℝ) (i : ℕ) : ℝ :=
  (joinedDimension K c ε v s i + s) / 2 - γ + if i = K then e else 0

/-- The exact profile, root and cap losses imply a gain in the sum over
long windows. The point profile error `E₀` and paired-cap error `E` remain
explicit, ready to be bounded by their original source tolerances. -/
theorem joined_long_rate_sum_lower {f : ℕ → ℝ} {o a b H K₁ K₂ : ℕ}
    {c ε s d γ e δ ω ℓ E₀ E : ℝ}
    (hl : SuperlinearPartition f o a K₁ c ε)
    (hr : SuperlinearPartition f b H K₂ c ε) (hab : a < b)
    (hε : 0 ≤ ε) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hγ : 0 ≤ γ)
    (he : 0 ≤ e) (he1 : e ≤ 1) (hℓ : 0 ≤ ℓ) (hE : 0 ≤ E)
    (hv2 : chordSlope f a b ≤ 2)
    (hprofile : d * H - E₀ ≤ f H - f 0)
    (horigin : f o - f 0 ≤ 2 * o) (ho : (o : ℝ) ≤ ω * H)
    (hlength : δ * H ≤ (b : ℝ) - a)
    (hcapL : ∀ i : ℕ, i < K₁ →
      ((c + ε * i) - (2 - s)) * ((hl.cut (i + 1) : ℝ) - hl.cut i) ≤ E)
    (hcapR : ∀ i : ℕ, i < K₂ →
      ((c + ε * i) - (2 - s)) * ((hr.cut (i + 1) : ℝ) - hr.cut i) ≤ E) :
    (((d + s) / 2 - γ) + e * δ - 2 * ω - ε / 2 -
        3 * (K₁ + K₂ + 1 : ℕ) * ℓ) * H - E₀ / 2 - (K₁ + K₂ : ℕ) * E / 2 ≤
      ∑ i ∈ (range (K₁ + K₂ + 1)).filter
        (fun i => ℓ * H < (joinedLevels hl.cut hr.cut K₁ (i + 1) : ℝ) -
          joinedLevels hl.cut hr.cut K₁ i),
        joinedRate K₁ c ε (chordSlope f a b) s γ e i *
          ((joinedLevels hl.cut hr.cut K₁ (i + 1) : ℝ) - joinedLevels hl.cut hr.cut K₁ i) := by
  let J := K₁ + K₂ + 1
  let lev := joinedLevels hl.cut hr.cut K₁
  let rate := joinedRate K₁ c ε (chordSlope f a b) s γ e
  have hfull := joined_incidence_sum_lower (γ := γ) (e := e) hl hr hab hE hcapL hcapR
  change _ ≤ ∑ i ∈ range J, rate i * ((lev (i + 1) : ℝ) - lev i) at hfull
  have hlong := long_window_sum_lower J lev rate (h := ℓ * H) (C := 3)
    (by norm_num) (joinedLevels_mono hl hr hab.le) (fun i _ =>
      joined_rate_le_three hv2 hs hs1 hγ he1)
  rw [max_eq_left (mul_nonneg hℓ (Nat.cast_nonneg _))] at hlong
  have hfdiff : d * H - E₀ - 2 * o ≤ f H - f o := by
    linarith only [hprofile, horigin]
  have hcoeff := mul_le_mul_of_nonneg_right
    (show 1 + s / 2 - γ ≤ 2 by linarith only [hs1, hγ]) (Nat.cast_nonneg (α := ℝ) o)
  have horiginCost := mul_le_mul_of_nonneg_left ho (by norm_num : (0 : ℝ) ≤ 2)
  have hcore : ((d + s) / 2 - γ) * H - E₀ / 2 - 2 * ω * H ≤
      (f H - f o + s * ((H : ℝ) - o)) / 2 - γ * ((H : ℝ) - o) := by
    nlinarith only [hfdiff, hcoeff, horiginCost]
  have hgain := mul_le_mul_of_nonneg_left hlength he
  have hab' : (a : ℝ) ≤ b := Nat.cast_le.mpr hab.le
  have hrem : ((a : ℝ) - o) + ((H : ℝ) - b) ≤ H := by
    linarith only [hab', Nat.cast_nonneg (α := ℝ) o]
  have herror := mul_le_mul_of_nonneg_left hrem
    (div_nonneg hε (by norm_num : (0 : ℝ) ≤ 2))
  change _ ≤ ∑ i ∈ (range J).filter (fun i => ℓ * H < (lev (i + 1) : ℝ) - lev i),
    rate i * ((lev (i + 1) : ℝ) - lev i)
  dsimp only [J] at hlong
  nlinarith only [hfull, hlong, hcore, hgain, herror]

/-- Substitute the source-tolerance bounds for the profile and cap errors.
All terms depending on the horizon are paid by one explicit scalar budget;
the remaining root and terminal terms affect only the final coefficient. -/
theorem joined_long_rate_sum_with_gain {f : ℕ → ℝ} {o a b H K₁ K₂ : ℕ}
    {c ε s d γ e δ ω ℓ E₀ E η τ C₀ C₁ : ℝ}
    (hl : SuperlinearPartition f o a K₁ c ε)
    (hr : SuperlinearPartition f b H K₂ c ε) (hab : a < b)
    (hε : 0 ≤ ε) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hγ : 0 ≤ γ)
    (he : 0 ≤ e) (he1 : e ≤ 1) (hℓ : 0 ≤ ℓ) (hE : 0 ≤ E)
    (hv2 : chordSlope f a b ≤ 2)
    (hprofile : d * H - E₀ ≤ f H - f 0)
    (horigin : f o - f 0 ≤ 2 * o) (ho : (o : ℝ) ≤ ω * H)
    (hlength : δ * H ≤ (b : ℝ) - a)
    (hcapL : ∀ i : ℕ, i < K₁ →
      ((c + ε * i) - (2 - s)) * ((hl.cut (i + 1) : ℝ) - hl.cut i) ≤ E)
    (hcapR : ∀ i : ℕ, i < K₂ →
      ((c + ε * i) - (2 - s)) * ((hr.cut (i + 1) : ℝ) - hr.cut i) ≤ E)
    (hE₀ : E₀ ≤ η * (H + 3) + C₀) (hEcap : E ≤ (τ + η) * (H + 3) + C₁)
    (hbudget : η / 2 + 2 * ω + ε / 2 + (K₁ + K₂ : ℕ) / 2 * (τ + η) +
      3 * (K₁ + K₂ + 1 : ℕ) * ℓ ≤ e * δ / 2) :
    (((d + s) / 2 - γ) + e * δ / 2) * H -
        ((3 * η + C₀) / 2 + (K₁ + K₂ : ℕ) * (3 * (τ + η) + C₁) / 2) ≤
      ∑ i ∈ (range (K₁ + K₂ + 1)).filter
        (fun i => ℓ * H < (joinedLevels hl.cut hr.cut K₁ (i + 1) : ℝ) -
          joinedLevels hl.cut hr.cut K₁ i),
        joinedRate K₁ c ε (chordSlope f a b) s γ e i *
          ((joinedLevels hl.cut hr.cut K₁ (i + 1) : ℝ) - joinedLevels hl.cut hr.cut K₁ i) := by
  have hsum := joined_long_rate_sum_lower hl hr hab hε hs hs1 hγ he he1 hℓ hE hv2
    hprofile horigin ho hlength hcapL hcapR
  have hcap := mul_le_mul_of_nonneg_left hEcap
    (div_nonneg (Nat.cast_nonneg (α := ℝ) (K₁ + K₂)) (by norm_num : (0 : ℝ) ≤ 2))
  have hbudgetH := mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg (α := ℝ) H)
  nlinarith only [hsum, hE₀, hcap, hbudgetH]

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
