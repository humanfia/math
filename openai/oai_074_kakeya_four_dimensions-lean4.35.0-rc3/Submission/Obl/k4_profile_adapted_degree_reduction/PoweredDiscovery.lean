import Submission.Obl.k4_profile_adapted_degree_reduction.ActualDiscoveryInput
import Submission.Obl.k4_profile_adapted_degree_reduction.DiscoveryErrorPowers
import Submission.Obl.k4_profile_adapted_degree_reduction.DiscoveryConditioningPowers

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory MvPolynomial Filter
open Submission.Lib.K4ChartLifting Submission.Lib.K4PotentialPlaneMenus
open ConicEngine

noncomputable section

set_option maxHeartbeats 1200000 in
/-- Uniformly before every path and atlas, the original high-tail
hypothesis supplies the complete coefficient-independent engine discovery
input at one fixed gain power and one fixed fraction of fit precision. -/
theorem eventually_powered_discovery (q : ℕ) (hq : 2 ≤ q)
    (Cmk : ℝ) (hCmk : 0 < Cmk) (hMK : Submission.Lib.K4ContinuousKakeya.FiniteMK 3 Cmk)
    {α g t : ℝ} (hα : 0 < α) (hαg : α ≤ g) (hg : 0 < g) (ht : 0 < t)
    (hgt : (2*(q : ℝ)+1)*g ≤ t/(8*(q : ℝ))) :
    ∀ᶠ N : ℝ in atTop, ∀ (W C : ℕ) (d : AtlasData W C)
      (L : ℝ) (ω : Fin W → ℝ) (ν : Fin W → Measure Ln)
      (E : Fin W → Set Ev) (B : Fin W → ℝ) (m : ℕ) (s r : ℕ → ℝ)
      (T : ℕ → ℕ) (nw : ℕ → ℝ) (gain κ e : ℝ) (Mf Df : ℕ)
      (lev : Fin C → ℕ) (γ : Fin C → Fin W) (j : Fin C → ℕ)
      (R : Fin C → Po) (A : Fin C → Set Ln) (F : Fin C → Set Ev) (H : Fin W → Set Ev)
      [∀ w, IsFiniteMeasure (ν w)] [∀ w, IsFiniteMeasure (originalLaw ν E w)],
      d.Valid N L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H →
      (∀ w, 0 < B w) → (∀ a, j (d.Χ a) < 2^T d.i) →
      t ≤ (e/2)*(Real.log ((2 : ℝ)^T d.i)/Real.log N) →
      (∀ a : Fin d.C₂, (d.F₂ a).Nonempty →
        δ N (r d.i+(e/2)*(Real.log ((2 : ℝ)^T d.i)/Real.log N)) <
          4*2^q*N^((2*q : ℝ)*α)*d.higherMass T j a) →
      ∃ meshMax : ℝ, 0 < meshMax ∧ meshMax ≤ 1/4 ∧
        ∀ mesh : ℝ, 0 < mesh → mesh ≤ meshMax →
        ∀ (a : Fin d.C₂) (aL : ℝ) (Source : Set Ev),
          d.FineOriginalPiece N α e g q r T j γ R H B ν E aL mesh a Source →
          let Fr := d.frameOf T j a
          let delta := δ N (r d.i)
          let Kbox := 4*N^α
          let Qn := HiddenNative.test Fr delta (B (γ (d.Χ a))) (R (d.Χ a))
          let Pn := delta⁻¹ • NormalizedPotentialTests.normPotential Fr (d.P₂ a)
          ∃ fineCenter : ℝ,
            (∃ p ∈ Source, p ∈ d.F₂ a ∧
              |eval (graphPoint p.1 p.2) (R (d.Χ a))-
                eval (fun i : Fin 3 => graphPoint p.1 p.2 i.castSucc) (d.P₂ a)-fineCenter| ≤
                  5*d.originalFitError N r T α e) ∧
            ∃ input : BoxEngineInput q (HiddenNative.quadA Qn)
              (toBox Kbox (HiddenNative.quadB Qn)) (toBox Kbox (HiddenNative.quadC Qn))
              (toBox Kbox Pn+MvPolynomial.C (fineCenter/delta))
              (N^((discoveryConditionCost q : ℝ)*g)) (N^(-t/(16*(q : ℝ)))),
              input.heightCap ≤ (B (γ (d.Χ a))/delta)*(2*N^Mf) := by
  have hQ : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ0 : (0 : ℝ) < q := by linarith
  have hg4 : 4*g ≤ t := by
    have hh := (le_div_iff₀ (show 0 < 8*(q : ℝ) by positivity)).mp hgt
    have hcoeff : 4 ≤ (2*(q : ℝ)+1)*(8*(q : ℝ)) := by nlinarith
    have hg' := mul_le_mul_of_nonneg_right hcoeff hg.le
    nlinarith only [hh,hg']
  have hVelocity := eventually_velocity_discovery_error q hq hg ht hgt
  have hErrors := eventually_discovery_test_errors q hq hg ht hg4
  have hCondition := eventually_discovery_conditioning q hq Cmk hCmk hα.le hg hαg
  have hStrip := (tendsto_rpow_atTop (show 0 < 20*α by positivity)).eventually_ge_atTop (2000 : ℝ)
  filter_upwards [eventually_ge_atTop (2 : ℝ),hVelocity,hErrors,hCondition,hStrip]
    with N hN2 hVelocity hErrors hCondition hStrip
  have hN : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have htheta : 2*ENNReal.ofReal (N^(-20*α)) ≤ 1/1000 := by
    have hh : 2*N^(-20*α) ≤ (1 : ℝ)/1000 := by
      rw [show -20*α = -(20*α) by ring,Real.rpow_neg hN0.le,← div_eq_mul_inv]
      exact (div_le_iff₀ (by positivity : 0 < N^(20*α))).mpr (by linarith)
    simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),ENNReal.ofReal_ofNat,
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 1000),ENNReal.ofReal_one]
      using ENNReal.ofReal_le_ofReal hh
  intro W C d L ω ν E B m s r T nw gain κ e Mf Df lev γ j R A F H _ _ hd hB hj hClock hHigh
  let eps := N^(-t)
  let eta := N^(-t/(16*(q : ℝ)))
  have heps : 0 < eps := Real.rpow_pos_of_pos hN0 _
  have heps1 : eps ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN (by linarith)
  have heta : 0 < eta := Real.rpow_pos_of_pos hN0 _
  have heta1 : eta ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  obtain ⟨meshMax,hmMax,hm4,hFactory⟩ :=
    hd.exists_actual_discovery_input_mesh hq hN hB hα.le hj Cmk hCmk hMK htheta heps
  refine ⟨meshMax,hmMax,hm4,?_⟩
  intro mesh hm hsmall a aL Source hFine
  have hNonempty : (d.F₂ a).Nonempty := by
    obtain ⟨cf,Sf,Uf,Λf,hSf,hUf,hΛf,hSfS,hUfF,hSfUf,hΛfA,hSfL,hPos,hRest⟩ := hFine
    obtain ⟨p,hp⟩ := nonempty_of_measure_ne_zero hPos
    exact ⟨p,(hUfF (hSfUf hp)).1⟩
  have hHigha := hHigh a hNonempty
  have hMass : 0 < d.higherMass T j a := by
    have hh : 0 < δ N (r d.i+(e/2)*(Real.log ((2 : ℝ)^T d.i)/Real.log N)) := by dsimp only [δ]; positivity
    exact pos_of_mul_pos_right (hh.trans hHigha) (by positivity)
  have hgapScale : 1 ≤ N^(t/(4*(q : ℝ))) := Real.one_le_rpow hN (by positivity)
  obtain ⟨hRow,hCubic,hFit⟩ := hErrors α (r d.i) e
    (Real.log ((2 : ℝ)^T d.i)/Real.log N) hα.le hαg hClock
  have hFit0 : 0 ≤ 5*d.originalFitError N r T α e/δ N (r d.i)+eps := by
    dsimp only [AtlasData.originalFitError,δ,eps]
    positivity
  have hFit1 : 5*d.originalFitError N r T α e/δ N (r d.i)+eps ≤ 1 := hFit.trans heta1
  exact hFactory mesh hm hsmall a aL Source hFine hMass (N^(t/(4*(q : ℝ)))) hgapScale
    (N^((discoveryConditionCost q : ℝ)*g)) eta hCondition.hA4 heta
    hCondition.hnorm hCondition.hfloor hCondition.hdet hCondition.hcap hCondition.hcoeff
    (hCondition.hpotential _ hFit0 hFit1)
    (hCondition.hdisc eps _ heps.le heps1 hFit0 hFit1)
    hRow hCubic hFit
    (fun k _ hk => hVelocity α (r d.i) e (Real.log ((2 : ℝ)^T d.i)/Real.log N)
      (d.higherMass T j a) hα.le hαg hClock hHigha k hk)

end
end Submission.Obl.k4_profile_adapted_degree_reduction
