import Submission.Obl.k4_profile_adapted_degree_reduction.BroadOriginalGroups
import Submission.Obl.k4_profile_adapted_degree_reduction.NativeNarrowWidth
import Submission.Obl.k4_profile_adapted_degree_reduction.GroupedNarrowSources
import Submission.Obl.k4_profile_adapted_degree_reduction.NarrowMassBudget

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory Filter
open Submission.Lib.K4PotentialStripAtlas

noncomputable section

set_option maxHeartbeats 1600000 in
/-- Actual original group preparation and its narrow/broad mass partition.
The narrow alternative is the full frozen Width exit. The broad alternative
contains original same-group events and the unchanged original mass floor. -/
theorem eventually_native_group_dichotomy (q : ℕ) (hq : 2 ≤ q)
    (Mf Df Mt Mi Di : ℕ) {g t τ α u S ζ c : ℝ}
    (hg : 0 < g) (hgap : (narrowPowerCost q : ℝ)*g < t)
    (hτ : 0 < τ) (hα : 0 < α) (hα1 : α ≤ 1) (hατ : 23*α < τ)
    (hαg : 2*α < g) (hu : 0 < u) (hαu : α ≤ u) (hug : u ≤ g)
    (hball : 60*α+2*ζ < S*u) (hc : 20*α ≤ c)
    (hMi : 40*narrowFormatPower Mf Mt q g ≤ Mi) (hDi : max (max Df q) 1 ≤ Di) :
    ∀ᶠ Nk : ℝ in atTop,
    ∀ {L : ℝ} {W C : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
      {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
      {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ e : ℝ}
      {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
      {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
      {H : Fin W → Set Ev} [∀ w, IsFiniteMeasure (originalLaw ν E w)] (d : AtlasData W C),
    d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H →
    0 ≤ L → (∀ w, 0 < B w) → ∀ hj : (∀ b, j (d.Χ b) < 2^T d.i),
    (∀ w, MeasurableSet (H w)) → (2 : ℝ)^T d.i ≤ Nk^Mt →
    g = gain*L → r d.i+2*gain*L ≤ L →
    r d.i+e*(Real.log ((2 : ℝ)^T d.i)/Real.log Nk) ≤ L →
    t ≤ (e/2)*(Real.log ((2 : ℝ)^T d.i)/Real.log Nk) →
    (∀ b, (d.F₂ b).Nonempty →
      δ Nk (r d.i+(e/2)*(Real.log ((2 : ℝ)^T d.i)/Real.log Nk)) <
        4*2^q*Nk^((2*q : ℝ)*α)*d.higherMass T j b) →
    0 < κ → κ ≤ Nk^α →
    (∑ w, ENNReal.ofReal (ω w)*originalLaw ν E w univ ≤ 1) →
    ∀ (density : Fin W → Ob → ENNReal), (∀ w, Measurable (density w)) →
    (∀ w, Measure.map (obs (B w) (δ Nk L)) (originalLaw ν E w) =
      (volume.prod Measure.count).withDensity (density w)) →
    ∀ (angle : Fin W → (Ob × (Fin 2 → ℤ)) → ENNReal), (∀ w, Measurable (angle w)) →
    (∀ w, Measure.map (fun p : Ev =>
      (obs (B w) (δ Nk L) p, fun a => ⌊v p.1 a/δ Nk u⌋)) (originalLaw ν E w) =
      ((volume.prod Measure.count).prod Measure.count).withDensity (angle w)) →
    ∀ (fL : ℝ) (bad : Fin W → Set Ev), (∀ w, MeasurableSet (bad w)) →
    (∑ w, ENNReal.ofReal (ω w)*originalLaw ν E w (bad w) ≤
      2*ENNReal.ofReal (Nk^(-c))) →
    (∀ w p, p ∉ bad w →
      angle w (obs (B w) (δ Nk L) p, fun a => ⌊v p.1 a/δ Nk u⌋) ≤
        ENNReal.ofReal (Nk^(-fL-S*u+ζ)) ∧
      ENNReal.ofReal (Nk^(-fL-ζ)) ≤ density w (obs (B w) (δ Nk L) p)) →
    wi Nk L W ω ν E B m r T nw gain Mi Di τ ∨
      d.BroadOriginalGroups Nk α e g q hq r T j γ R H B ω ν E hj (δ Nk L) bad := by
  have hW := eventually_wi_of_native_template_mass q hq Mf Df Mt Mi Di hg hgap hτ hα.le
    hα1 (hαu.trans hug) (by linarith) hαg hu.le hug hMi hDi
  have hScale := eventually_narrow_power_scales q hu hug
  have hBall := eventually_narrow_ball_power_budget q hball
  have hMass := eventually_group_mass_budgets hα hατ
  have hShare := eventually_many_strip_share (2*q+1) hα
  filter_upwards [eventually_ge_atTop (2 : ℝ), hW, hScale, hBall, hMass, hShare,
    (tendsto_rpow_atTop hα).eventually_ge_atTop (8 : ℝ),
    (tendsto_rpow_atTop (by linarith : 0 < 14*α)).eventually_ge_atTop (512 : ℝ)]
    with Nk hN2 hW hScale hBall hMass hShare h8 h512
  have hN : 1 ≤ Nk := by linarith
  have hN0 : 0 < Nk := by linarith
  intro L W C ω ν E B m s r T nw gain κ e lev γ j R A F H hfin d hd hL hB hj hH hclock
    hgdef hdepth hwindow hfitClock hlarge hκ hκcap htotal density hdensity hmap
    angle hangle hmapG fL bad hbad hbadmass hgood
  letI := hfin
  have hcost0 : 0 < (narrowPowerCost q : ℝ) := by
    unfold narrowPowerCost
    positivity
  have ht : 0 < t := (mul_pos hcost0 hg).trans hgap
  have heclock : 0 ≤ e*(Real.log ((2 : ℝ)^T d.i)/Real.log Nk) := by linarith
  let mesh := Nk^(-(narrowPowerCost q : ℝ)*g)
  let width := 4*d.originalFitError Nk r T α e
  let θ := ENNReal.ofReal (Nk^(-20*α))
  obtain ⟨G, U, hG, hPrep, hUfloor⟩ := hd.prepared_native_group_floor hN hα.le hB hj hH
    hwindow heclock bad hbad mesh hc hκ hκcap h8 h512 htotal hbadmass
  let mask := d.groupNarrowMask G ν E T j γ B (δ Nk L) mesh mesh θ U
  have hm : ∀ a, MeasurableSet (mask a) :=
    d.groupNarrowMask_measurable G ν E T j γ B (δ Nk L) mesh mesh θ U
  have hsplit := d.groupMass_half G ω ν E γ U mask hm (by positivity) hUfloor
  have he : (Nk^(-2*α)*κ⁻¹/64)/2 = Nk^(-2*α)*κ⁻¹/128 := by ring
  rw [he] at hsplit
  have sf := hScale α hα.le hαu
  have hθ : θ ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hN0 _))
  have hag : ENNReal.ofReal (Nk^(-fL-ζ)) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hN0 _))
  rcases hsplit with hNarrow | hBroad
  · left
    have hcover := hd.grouped_narrow_template_mass hq hN (fun w => (hB w).le) hα.le hj
      (fun _ => True) hH width G sf.velocity_pos sf.mesh_pos sf.mesh_pos.le sf.palette_pos
      sf.row_one sf.round_one sf.row sf.small sf.separation sf.velocity_scale
      density hdensity hmap angle hangle hmapG bad θ
      (ENNReal.ofReal (Nk^(-fL-S*u+ζ))) (ENNReal.ofReal (Nk^(-fL-ζ))) θ θ
      hθ hag hgood U hPrep (hBall fL)
    apply hW d hd hL (fun w => (hB w).le) hj hclock hgdef hdepth hfitClock hlarge
    exact (narrow_group_mass_floor hN0 hκ hκcap hMass.1).trans
      ((mul_le_mul' le_rfl hNarrow).trans hcover.1)
  · right
    refine ⟨hfin, ?_⟩
    obtain ⟨V, hV, hVmass, hUnion⟩ := hd.grouped_broad_many_sources (2*q+1) hq hN
      (fun w => (hB w).le) hα.le hj (fun _ => True) width G U
      (fun a => (hPrep a).1) (fun a => (hPrep a).2.1) sf.mesh_pos sf.mesh_pos θ hShare
    refine ⟨G, U, V, hPrep, ?_, ?_, hUnion⟩
    · intro a
      exact ⟨(hV a).1, fun p hp => ((hV a).2.1 hp).1, (hV a).2.2.1, (hV a).2.1, (hV a).2.2.2⟩
    · apply (broad_group_mass_floor hN0 hκ hκcap hMass.2.1).trans
      exact hBroad.trans_eq hVmass.symm

end
end Submission.Obl.k4_profile_adapted_degree_reduction
