/-
Adapted from: here:o063
Written in this workspace using the accepted finite probability and root APIs.
-/

import Mathlib
import Submission.Lib.BR3ApertureCoherence.FiniteConditioning

namespace Submission.Lib.BR3ApertureCoherence

open scoped Classical
open Finset Filter Topology
open Submission.Lib.BR3PacketFinite.Information

/-- A fixed finite logarithmic partition of the angles larger than
`rho^E`. The additional `none` class records the complementary event. -/
noncomputable def angleBandTag (ρ E ξ s : ℝ) : Option (Fin (⌊E / ξ⌋₊ + 1)) :=
  if ρ ^ E ≤ s then some ⟨min ⌊Real.logb ρ s / ξ⌋₊ ⌊E / ξ⌋₊,
    Nat.lt_succ_of_le (min_le_right _ _)⟩ else none

theorem angleBandTag_ne_none_iff (ρ E ξ s : ℝ) :
    angleBandTag ρ E ξ s ≠ none ↔ ρ ^ E ≤ s := by
  simp only [angleBandTag]
  split_ifs <;> simp_all

/-- Every positive angle up to one in a retained class belongs to the
claimed exact logarithmic band; its lower depth never exceeds `E`. -/
theorem angleBandTag_geometry {ρ E ξ s : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hξ : 0 < ξ) (hs : s ≤ 1) (j : Fin (⌊E / ξ⌋₊ + 1))
    (htag : angleBandTag ρ E ξ s = some j) :
    0 ≤ (j.val : ℝ) * ξ ∧ (j.val : ℝ) * ξ ≤ E ∧
      ρ ^ ((j.val : ℝ) * ξ + ξ) ≤ s ∧ s ≤ ρ ^ ((j.val : ℝ) * ξ) := by
  have hfar : ρ ^ E ≤ s := (angleBandTag_ne_none_iff ρ E ξ s).mp (by rw [htag]; simp)
  have hspos : 0 < s := (Real.rpow_pos_of_pos hρ E).trans_le hfar
  let v := Real.logb ρ s
  have hv : 0 ≤ v := Real.logb_nonneg_of_base_lt_one hρ hρ1 hspos hs
  have hvE : v ≤ E := (Real.logb_le_iff_le_rpow_of_base_lt_one hρ hρ1 hspos).mpr hfar
  have hfloor : ⌊v / ξ⌋₊ ≤ ⌊E / ξ⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right hvE hξ.le)
  have hj : j.val = ⌊v / ξ⌋₊ := by
    dsimp only [v] at hfloor
    simp only [angleBandTag, hfar, ite_true, min_eq_left hfloor] at htag
    exact (congrArg Fin.val (Option.some.inj htag)).symm
  have hlow : (j.val : ℝ) * ξ ≤ v := by
    rw [hj]
    exact (le_div_iff₀ hξ).mp (Nat.floor_le (div_nonneg hv hξ.le))
  have hhigh : v < (j.val : ℝ) * ξ + ξ := by
    rw [hj]
    have hh := (div_lt_iff₀ hξ).mp (Nat.lt_floor_add_one (v / ξ))
    nlinarith
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hξ.le, hlow.trans hvE, ?_, ?_⟩
  · exact (Real.logb_le_iff_le_rpow_of_base_lt_one hρ hρ1 hspos).mp hhigh.le
  · exact (Real.le_logb_iff_rpow_le_of_base_lt_one hρ hρ1 hspos).mp hlow

/-- The retained tag mass is exactly the original angular event mass,
including its boundary. No loss from an overlapping band cover occurs. -/
theorem angleBandTag_event_mass {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (s : Ω → ℝ) (ρ E ξ : ℝ) :
    (∑ j : Fin (⌊E / ξ⌋₊ + 1),
      fiberMass p (fun ω => angleBandTag ρ E ξ (s ω)) (some j)) =
      ∑ ω, if ρ ^ E ≤ s ω then p ω else 0 := by
  unfold fiberMass
  rw [sum_comm]
  apply sum_congr rfl
  intro ω _
  by_cases hh : ρ ^ E ≤ s ω
  · simp [angleBandTag, hh]
  · simp [angleBandTag, hh]

/-- Conditioning the actual current law on a retained band gives a
normalized law supported on that same band, without changing samples. -/
theorem angleBandTag_conditional_support {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (s : Ω → ℝ) (ρ E ξ : ℝ)
    (q : Option (Fin (⌊E / ξ⌋₊ + 1)) → Ω → ℝ)
    (hjoint : ∀ ω j, (if angleBandTag ρ E ξ (s ω) = j then p ω else 0) =
      fiberMass p (fun ω => angleBandTag ρ E ξ (s ω)) j * q j ω)
    (j : Fin (⌊E / ξ⌋₊ + 1))
    (hmass : 0 < fiberMass p (fun ω => angleBandTag ρ E ξ (s ω)) (some j)) :
    ∀ ω, 0 < q (some j) ω → angleBandTag ρ E ξ (s ω) = some j := by
  intro ω hω
  by_contra hh
  have hz := hjoint ω (some j)
  rw [ite_eq_right hh] at hz
  exact (mul_pos hmass hω).ne' hz.symm

/-- Summing fixed-band obstructions charges the logarithmic restriction
cost to the entropy of the band partition. The total bad mass is bounded
without selecting a class or imposing a lower bound on each class mass. -/
theorem weighted_band_mass_bound {J : Type*} [Fintype J]
    (π deficit : J → ℝ) (hπ : ∀ j, 0 ≤ π j) (hπsum : ∑ j, π j = 1)
    (hd : ∀ j, 0 ≤ deficit j) (B : Finset J)
    {ell gain error budget : ℝ} (hell : 0 < ell)
    (hbudget : ∑ j, π j * deficit j ≤ budget)
    (hband : ∀ j ∈ B, 0 < π j → gain ≤ deficit j + error + Real.log (1 / π j) / ell) :
    (gain - error) * (∑ j ∈ B, π j) ≤ budget + Real.log (Fintype.card J) / ell := by
  have hpoint (j : J) (hj : j ∈ B) :
      π j * (gain - error) ≤ π j * deficit j + Real.negMulLog (π j) / ell := by
    by_cases hpos : 0 < π j
    · have hh := mul_le_mul_of_nonneg_left (hband j hj hpos) (hπ j)
      have hlog : π j * Real.log (1 / π j) = Real.negMulLog (π j) := by
        rw [one_div, Real.log_inv, Real.negMulLog_eq_neg]
        ring
      calc
        π j * (gain - error) ≤ π j * deficit j + (π j * Real.log (1 / π j)) / ell := by
          linear_combination hh
        _ = _ := by rw [hlog]
    · have hz : π j = 0 := le_antisymm (le_of_not_gt hpos) (hπ j)
      simp [hz]
  have hs := sum_le_sum (fun j hj => hpoint j hj)
  simp only [sum_add_distrib, ← sum_div, ← sum_mul] at hs
  have hdef : (∑ j ∈ B, π j * deficit j) ≤ budget := by
    apply le_trans _ hbudget
    exact sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun j _ _ => mul_nonneg (hπ j) (hd j))
  have hmass (j : J) : π j ≤ 1 := by
    rw [← hπsum]
    exact single_le_sum (fun j _ => hπ j) (mem_univ j)
  have hentropy : (∑ j ∈ B, Real.negMulLog (π j)) ≤ Real.log (Fintype.card J) := by
    have hsub := sum_le_sum_of_subset_of_nonneg (subset_univ B)
      (fun j _ _ => Real.negMulLog_nonneg (hπ j) (hmass j))
    have he := Submission.Lib.BR3Transport.massEntropy_le π hπ
    simp only [hπsum, one_mul, Real.negMulLog_one, add_zero] at he
    exact hsub.trans he
  have hh := hs.trans (add_le_add hdef (div_le_div_of_nonneg_right hentropy hell.le))
  simpa only [mul_comm] using hh

theorem weighted_band_mass_le {J : Type*} [Fintype J]
    (π deficit : J → ℝ) (hπ : ∀ j, 0 ≤ π j) (hπsum : ∑ j, π j = 1)
    (hd : ∀ j, 0 ≤ deficit j) (B : Finset J)
    {ell gain error budget : ℝ} (hell : 0 < ell) (hgap : error < gain)
    (hbudget : ∑ j, π j * deficit j ≤ budget)
    (hband : ∀ j ∈ B, 0 < π j → gain ≤ deficit j + error + Real.log (1 / π j) / ell) :
    (∑ j ∈ B, π j) ≤ (budget + Real.log (Fintype.card J) / ell) / (gain - error) := by
  apply (le_div_iff₀ (sub_pos.mpr hgap)).mpr
  simpa only [mul_comm] using weighted_band_mass_bound π deficit hπ hπsum hd B hell hbudget hband

/-- A fixed finite band partition and a vanishing mean deficit imply
coherence in probability, provided the fixed-band gain stays positive.
The band events and their probability laws may vary with the precision. -/
theorem weighted_band_mass_tendsto_zero {J : Type*} [Fintype J]
    (π deficit : ℕ → J → ℝ) (B : ℕ → Finset J) (ell error budget : ℕ → ℝ)
    (hπ : ∀ l j, 0 ≤ π l j) (hπsum : ∀ l, ∑ j, π l j = 1)
    (hd : ∀ l j, 0 ≤ deficit l j) (hell : ∀ l, 0 < ell l)
    (helllim : Tendsto ell atTop atTop) (hbudgetlim : Tendsto budget atTop (𝓝 0))
    {gain error₀ : ℝ} (herrorlim : Tendsto error atTop (𝓝 error₀)) (hgap : error₀ < gain)
    (hbudget : ∀ l, ∑ j, π l j * deficit l j ≤ budget l)
    (hband : ∀ l j, j ∈ B l → 0 < π l j →
      gain ≤ deficit l j + error l + Real.log (1 / π l j) / ell l) :
    Tendsto (fun l => ∑ j ∈ B l, π l j) atTop (𝓝 0) := by
  have hzero : Tendsto (fun l => Real.log (Fintype.card J) / ell l) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop helllim
  have hlimit : Tendsto (fun l => (budget l + Real.log (Fintype.card J) / ell l) /
      (gain - error l)) atTop (𝓝 0) := by
    have hh := (hbudgetlim.add hzero).div (tendsto_const_nhds.sub herrorlim) (sub_pos.mpr hgap).ne'
    convert hh using 1
    simp
  apply squeeze_zero'
    (Filter.Eventually.of_forall (fun l => sum_nonneg (fun j _ => hπ l j))) _ hlimit
  filter_upwards [herrorlim.eventually (gt_mem_nhds hgap)] with l hl
  exact weighted_band_mass_le (π l) (deficit l) (hπ l) (hπsum l) (hd l) (B l)
    (hell l) hl (hbudget l) (hband l)

/-- Applying the band-mass estimate to the actual angular partition gives
vanishing probability of the original angular event, on finite sample
spaces that may vary with the precision. -/
theorem angle_event_tendsto_zero_of_band_bounds
    {Ω : ℕ → Type*} [∀ l, Fintype (Ω l)]
    (p : ∀ l, Ω l → ℝ) (angle : ∀ l, Ω l → ℝ) (ρ : ℕ → ℝ) (E ξ : ℝ)
    (hp : ∀ l ω, 0 ≤ p l ω) (hprob : ∀ l, ∑ ω, p l ω = 1)
    (deficit : ℕ → Option (Fin (⌊E / ξ⌋₊ + 1)) → ℝ)
    (ell error budget : ℕ → ℝ)
    (hd : ∀ l j, 0 ≤ deficit l j) (hell : ∀ l, 0 < ell l)
    (helllim : Tendsto ell atTop atTop) (hbudgetlim : Tendsto budget atTop (𝓝 0))
    {gain error₀ : ℝ} (herrorlim : Tendsto error atTop (𝓝 error₀)) (hgap : error₀ < gain)
    (hbudget : ∀ l,
      ∑ j, fiberMass (p l) (fun ω => angleBandTag (ρ l) E ξ (angle l ω)) j * deficit l j ≤ budget l)
    (hband : ∀ l (j : Fin (⌊E / ξ⌋₊ + 1)),
      0 < fiberMass (p l) (fun ω => angleBandTag (ρ l) E ξ (angle l ω)) (some j) →
      gain ≤ deficit l (some j) + error l +
        Real.log (1 / fiberMass (p l) (fun ω => angleBandTag (ρ l) E ξ (angle l ω)) (some j)) / ell l) :
    Tendsto (fun l => ∑ ω, if (ρ l) ^ E ≤ angle l ω then p l ω else 0) atTop (𝓝 0) := by
  classical
  let π := fun l => fiberMass (p l) (fun ω => angleBandTag (ρ l) E ξ (angle l ω))
  let B : Finset (Option (Fin (⌊E / ξ⌋₊ + 1))) := univ.filter (fun j => j.isSome)
  have hπ (l) (j) : 0 ≤ π l j := sum_nonneg fun ω _ => by split_ifs <;> simp [hp l ω]
  have hπsum (l) : ∑ j, π l j = 1 := by
    have hh := fiber_sum_mul (p l) (fun ω => angleBandTag (ρ l) E ξ (angle l ω)) (fun _ => (1 : ℝ))
    simpa only [mul_one, hprob] using hh
  have hband' (l) (j) (hj : j ∈ B) (hmass : 0 < π l j) :
      gain ≤ deficit l j + error l + Real.log (1 / π l j) / ell l := by
    cases j with
    | none => simp [B] at hj
    | some j => exact hband l j hmass
  have hlimit := weighted_band_mass_tendsto_zero π deficit (fun _ => B) ell error budget
    hπ hπsum hd hell helllim hbudgetlim herrorlim hgap hbudget hband'
  have hmass (l) : (∑ j ∈ B, π l j) =
      ∑ ω, if (ρ l) ^ E ≤ angle l ω then p l ω else 0 := by
    simp [B, sum_filter, Fintype.sum_option]
    exact angleBandTag_event_mass (p l) (angle l) (ρ l) E ξ
  simpa only [hmass] using hlimit

end Submission.Lib.BR3ApertureCoherence
