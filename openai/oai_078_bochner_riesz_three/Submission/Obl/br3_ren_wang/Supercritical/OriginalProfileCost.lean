import Submission.Obl.br3_ren_wang.Supercritical.OrdinaryChain
import Submission.Obl.br3_ren_wang.Supercritical.OriginalPencilPrefixes
import Submission.Obl.br3_ren_wang.ProfileChainCost
import Submission.Lib.BR3AffineGain.SamplingCore.Scales

namespace Submission.Obl.br3_ren_wang.Supercritical

open Finset MeasureTheory
open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3HalfProfile (envelope)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_mono)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection (gridLogProfile)
open MI

/-- Actual supplied incidence rates yield the full point-profile cut
cost on the ORIGINAL union. Short and overly fine windows are charged
by their total logarithmic length. The source tolerance precedes `N`.
No pencil-prefix or information estimate is assumed separately. -/
theorem uniform_original_profile_cost
    (K : ℕ) (D : ℕ → ℝ) {s k ℓ εP εI : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hk : 0 ≤ k) (hkhalf : k ≤ 1 / 2)
    (hD0 : ∀ i < K, 0 ≤ D i)
    (hDmono : ∀ i j : ℕ, i ≤ j → j < K → D i ≤ D j)
    (hR : ∀ i < K, RFrozen s (min 2 (D i)) (envelope k (D i)))
    (hℓ : 0 < ℓ) (hεP : 0 ≤ εP) (hεI : 0 < εI) :
    ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, 0 < N → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
      ∀ n : ℕ, mesh N n ≤ ρ / 4 →
      ∀ (d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      RegularSource ρ η s d N n P m T →
      ∀ lev : ℕ → ℕ,
      (∀ i j : ℕ, i ≤ j → j ≤ K → lev i ≤ lev j) →
      (∀ i : ℕ, i ≤ K → lev i ≤ n) →
      (∀ i : ℕ, i < K → ∀ j : ℕ, lev i ≤ j → j ≤ lev (i + 1) →
        D i * ((j : ℝ) - lev i) ≤ gridLogProfile N P j - gridLogProfile N P (lev i)) →
      (∀ i : ℕ, i < K → gridLogProfile N P (lev (i + 1)) - gridLogProfile N P (lev i) ≤
        (D i + εP) * ((lev (i + 1) : ℝ) - lev i)) →
      ∃ u v : ℕ, u ≤ v ∧ v ≤ K ∧
        Real.log (m : ℝ) + ((N : ℝ) * Real.log 2) *
          ((gridLogProfile N P (lev u) + gridLogProfile N P (lev v)) / 2 -
            gridLogProfile N P (lev 0) + k * ((lev v : ℝ) - lev u) +
              ((lev K : ℝ) - lev v) - (εP + εI) * ((lev K : ℝ) - lev 0)) -
          (K : ℝ) * (1 + εI * Real.log 4) -
          (∑ i ∈ range K, if ρ ≤ mesh N (lev (i + 1)) ∧
              wmesh N (lev i) (lev (i + 1)) ≤ ρ ^ ℓ then 0 else
            ((N : ℝ) * Real.log 2) * ((lev (i + 1) : ℝ) - lev i)) ≤
          Real.log ((P.biUnion T).card : ℝ) := by
  classical
  have hr0 (i : ℕ) (hi : i < K) : 0 ≤ envelope k (D i) :=
    le_min (hD0 i hi) (le_min zero_le_one (by linarith [hD0 i hi]))
  have hr1 (i : ℕ) : envelope k (D i) ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨η₀, hη₀, hfamily⟩ := uniform_finite_window_rates K (fun _ => s)
    (fun i => min 2 (D i)) (fun i => envelope k (D i)) (fun _ _ => hs) (fun _ _ => hs1)
    (fun i hi => le_min (by norm_num) (hD0 i hi)) (fun _ _ => min_le_left _ _)
    hr0 (fun i _ => (hr1 i).trans (by norm_num)) hR hℓ hεI
  obtain ⟨Δp, hΔp, hprefixBudget⟩ := Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
    (half_pos hη₀) (show (0 : ℝ) < 18 by norm_num)
  refine ⟨η₀ / 2, half_pos hη₀, ?_⟩
  intro N hN
  obtain ⟨Δw, hΔw, hw⟩ := hfamily N hN
  refine ⟨min Δw Δp, lt_min hΔw hΔp, ?_⟩
  intro ρ hρ hρΔ hρ1 n hscale d P m T src lev hlev hlevn hlower hupper
  have hP := src.cfg.1
  have hm := src.cfg.2.2.2.2.1
  have hcard : ∀ x ∈ P, (T x).card = m := fun x hx => (src.cfg.2.2.2.2.2 x hx).1
  haveI := incΩ_nonempty hP hm hcard
  haveI := incLaw_prob hP hm hcard
  have src₀ := src.mono_eta hρ hρ1.le (show η₀ / 2 ≤ η₀ by linarith)
  let L := (N : ℝ) * Real.log 2
  have hL : 0 < L := mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos (by norm_num))
  let good (i : ℕ) : Prop := ρ ≤ mesh N (lev (i + 1)) ∧ wmesh N (lev i) (lev (i + 1)) ≤ ρ ^ ℓ
  let bad (i : ℕ) : ℝ := if good i then 0 else L * ((lev (i + 1) : ℝ) - lev i)
  let C := 1 + εI * Real.log 4
  let W (i : ℕ) : ℝ :=
    L * (((lev (i + 1) : ℝ) - lev i) * envelope k (D i)) -
      (εI * L) * ((lev (i + 1) : ℝ) - lev i) - C - bad i
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hmono (i : ℕ) (hi : i < K) : lev i ≤ lev (i + 1) := hlev i (i + 1) (by omega) (by omega)
  have hlen (i : ℕ) (hi : i < K) : 0 ≤ (lev (i + 1) : ℝ) - lev i :=
    sub_nonneg.mpr (Nat.cast_le.mpr (hmono i hi))
  have hW (i : ℕ) (hi : i < K) : W i ≤ information (incLaw P T m) (lineLab P T)
      (cLab N (lev (i + 1)) P T) (cLab N (lev i) P T) := by
    by_cases hg : good i
    · have hpref (x : Plane) (hx : x ∈ P) (j : ℕ) (hj : j ≤ lev (i + 1) - lev i) :
          (((T x).image (Submission.Obl.br3_rw_regularize.blockGrid N 0)).card : ℝ) ≤
            ρ ^ (-η₀) * (mesh N j) ^ s * ((T x).image (Submission.Obl.br3_rw_regularize.blockGrid N j)).card :=
        src.original_pencil_prefix_allowance hρ hρ1 (by positivity) hs hs1 le_rfl
          (hprefixBudget ρ hρ (hρΔ.trans_le (min_le_right _ _))) x hx j
          (hg.1.trans (mesh_mono N (by omega)))
      have hiw := hw i hi ρ hρ (hρΔ.trans_le (min_le_left _ _)) hρ1 n (lev i) (lev (i + 1))
        (hmono i hi) (hlevn _ (by omega)) hscale hg.1 hg.2 s d P m T hs hs1 src₀
        (by
          intro j haj hjb
          exact (mul_le_mul_of_nonneg_right (min_le_right 2 (D i))
            (sub_nonneg.mpr (Nat.cast_le.mpr haj))).trans (hlower i hi j haj hjb)) hpref inferInstance
      have hlog : Real.log (1 / wmesh N (lev i) (lev (i + 1))) =
          L * ((lev (i + 1) : ℝ) - lev i) + Real.log 4 := by
        rw [log_inv_wmesh, Nat.cast_sub (hmono i hi)]
      rw [hlog] at hiw
      have hproc := window_information_le_original (N := N) (P := P) (T := T)
        (incLaw P T m) (lev i) (lev (i + 1))
      have hprice := mul_nonneg (hr0 i hi) hlog4
      dsimp only [W, C, bad]
      rw [if_pos hg]
      nlinarith only [hiw, hproc, hprice]
    · have hi0 := information_nonneg (incLaw P T m) (X := lineLab P T)
        (Y := cLab N (lev (i + 1)) P T) (Z := cLab N (lev i) P T)
        Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
      have hp := mul_le_mul_of_nonneg_right (hr1 i) (mul_nonneg hL.le (hlen i hi))
      have he := mul_nonneg hεI.le (mul_nonneg hL.le (hlen i hi))
      dsimp only [W, bad]
      rw [if_neg hg]
      nlinarith only [hi0, hp, he, hC]
  have hchain := retained_prefix_chain_ge hP hm hcard (fun _ => unif P m)
    (fun _ => (unif_pos hP hm).le) (sum_unif hP hm hcard) zero_lt_one
    (by intro ω; simp) K lev hmono W hW
  simp only [Real.log_one, sub_zero] at hchain
  have htotal := window_lengths_sum K lev
  have hsumW : (∑ i ∈ range K, W i) =
      L * (∑ i ∈ range K, ((lev (i + 1) : ℝ) - lev i) * envelope k (D i)) -
        εI * L * ((lev K : ℝ) - lev 0) - (K : ℝ) * C - ∑ i ∈ range K, bad i := by
    dsimp only [W]
    rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      sum_const, card_range, nsmul_eq_mul, htotal]
  rw [hsumW] at hchain
  let H : ℝ → ℝ := fun t => gridLogProfile N P ⌊t⌋₊
  have hH (a : ℕ) : H (a : ℝ) = gridLogProfile N P a := by simp [H]
  obtain ⟨u, v, huv, hvK, hcost⟩ := ProfileFunctional.cut_cost_of_monotone_partition H
    (fun i => (lev i : ℝ)) D K hk hkhalf hεP
    (fun i j hij hj => Nat.cast_le.mpr (hlev i j hij hj)) hDmono
    (by intro i hi; simpa only [hH] using hupper i hi)
  dsimp only [ProfileFunctional.windowCost] at hcost
  simp only [hH] at hcost
  have hscaled := mul_le_mul_of_nonneg_left hcost hL.le
  refine ⟨u, v, huv, hvK, ?_⟩
  change Real.log (m : ℝ) + L * _ - (K : ℝ) * C - (∑ i ∈ range K, bad i) ≤ _
  nlinarith only [hscaled, hchain]

end Submission.Obl.br3_ren_wang.Supercritical
