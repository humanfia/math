import Submission.Obl.k4_profile_adapted_degree_reduction.BroadOriginalGroups
import Submission.Obl.k4_profile_adapted_degree_reduction.CoherentSource
import Submission.Obl.k4_profile_adapted_degree_reduction.NarrowErrorMonotone
import Submission.Obl.k4_profile_adapted_degree_reduction.GroupedNarrowSources
import Submission.Obl.k4_profile_adapted_degree_reduction.NarrowMassBudget

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory Filter
open Submission.Lib.K4PotentialStripAtlas

noncomputable section

set_option maxHeartbeats 1600000 in
/-- The real original preparation at an ARBITRARILY SMALL geometric step.
The narrow alternative retains one coherent strip per fragment, ready for
an actual atlas upgrade. The broad alternative retains original groups. -/
theorem eventually_native_group_step_dichotomy (q : ℕ) (hq : 2 ≤ q)
    (Mf Df : ℕ) {g t α u S ζ c : ℝ}
    (hg : 0 < g) (hgap : (narrowPowerCost q : ℝ)*g < t)
    (hα : 0 < α) (hα1 : α ≤ 1)
    (hαg : 2*α < g) (hu : 0 < u) (hαu : α ≤ u) (hug : u ≤ g)
    (hball : 60*α+2*ζ < S*u) (hc : 20*α ≤ c) :
    ∀ᶠ Nk : ℝ in atTop,
    ∀ {L : ℝ} {W C : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
      {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
      {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ e : ℝ}
      {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
      {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
      {H : Fin W → Set Ev} [∀ w, IsFiniteMeasure (originalLaw ν E w)] (d : AtlasData W C),
    d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H →
    0 ≤ L → (∀ w, 0 < B w) → ∀ hj : (∀ b, j (d.Χ b) < 2^T d.i),
    (∀ w, MeasurableSet (H w)) →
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
    ∀ baseMesh : ℝ, 0 < baseMesh → baseMesh ≤ Nk^(-(narrowPowerCost q : ℝ)*g) →
    d.CoherentSource Nk (32*α) κ ((1+2*Nk^α)/(Nk^(2*g))) T j γ H ω ν ∨
      d.BroadOriginalGroupsAt Nk α e g q hq r T j γ R H B ω ν E hj (δ Nk L) baseMesh bad := by
  have hNF := eventually_narrow_nonflat q hq (globalTemplateMenuConstant_pos q hq) hg hgap
  have hK4 := Submission.Obl.k4_fixed_budget_quadratic_recovery.eventually_const_mul_rpow_le
    4 (show α < 2*g by linarith)
  have hScale := eventually_narrow_power_scales q hu hug
  have hBall := eventually_narrow_ball_power_budget q hball
  have hShare := eventually_many_strip_share (2*q+1) hα
  filter_upwards [eventually_ge_atTop (2 : ℝ), hNF, hK4, hScale, hBall, hShare,
    (tendsto_rpow_atTop hα).eventually_ge_atTop (128 : ℝ),
    (tendsto_rpow_atTop (by linarith : 0 < 10*α)).eventually_ge_atTop (8*(18*q : ℕ)),
    (tendsto_rpow_atTop (by linarith : 0 < 14*α)).eventually_ge_atTop (512 : ℝ)]
    with Nk hN2 hNF hK4 hScale hBall hShare h128 hMenuMass h512
  have hN : 1 ≤ Nk := by linarith
  have hN0 : 0 < Nk := by linarith
  intro L W C ω ν E B m s r T nw gain κ e lev γ j R A F H hfin d hd hL hB hj hH
    hwindow hfitClock hlarge hκ hκcap htotal density hdensity hmap
    angle hangle hmapG fL bad hbad hbadmass hgood baseMesh hbaseMesh hbaseLe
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
    hwindow heclock bad hbad baseMesh hc hκ hκcap (by linarith : 8 ≤ Nk^α) h512 htotal hbadmass
  let mask := d.groupNarrowMask G ν E T j γ B (δ Nk L) baseMesh mesh θ U
  have hm : ∀ a, MeasurableSet (mask a) :=
    d.groupNarrowMask_measurable G ν E T j γ B (δ Nk L) baseMesh mesh θ U
  have hsplit := d.groupMass_half G ω ν E γ U mask hm (by positivity) hUfloor
  have he : (Nk^(-2*α)*κ⁻¹/64)/2 = Nk^(-2*α)*κ⁻¹/128 := by ring
  rw [he] at hsplit
  have sf := hScale α hα.le hαu
  have hθ : θ ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hN0 _))
  have hag : ENNReal.ofReal (Nk^(-fL-ζ)) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hN0 _))
  rcases hsplit with hNarrow | hBroad
  · left
    have hsmall : 2*(baseMesh+4*mesh+4*Nk^α*
        (⌈Nk^(((narrowPowerCost q : ℝ)+1)*g)⌉₊ : ℝ)⁻¹) ≤ 1 := by
      apply le_trans _ sf.small
      dsimp only [mesh]
      linarith
    have hcover := hd.grouped_narrow_template_mass hq hN (fun w => (hB w).le) hα.le hj
      (fun _ => True) hH width G sf.velocity_pos hbaseMesh sf.mesh_pos.le sf.palette_pos
      sf.row_one sf.round_one sf.row hsmall sf.separation sf.velocity_scale
      density hdensity hmap angle hangle hmapG bad θ
      (ENNReal.ofReal (Nk^(-fL-S*u+ζ))) (ENNReal.ofReal (Nk^(-fL-ζ))) θ θ
      hθ hag hgood U hPrep (hBall fL)
    have hexp : Nk^(-20*α)*(Nk^(-2*α)*κ⁻¹/128) = Nk^(-22*α)*κ⁻¹/128 := by
      have he : Nk^(-20*α)*Nk^(-2*α) = Nk^(-22*α) := by
        rw [← Real.rpow_add hN0]
        congr 1
        ring
      calc
        _ = (Nk^(-20*α)*Nk^(-2*α))*κ⁻¹/128 := by ring
        _ = _ := by rw [he]
    have hfloor : ENNReal.ofReal (Nk^(-22*α)*κ⁻¹/128) ≤
        ∑ b, ENNReal.ofReal (ω (γ (d.Χ b))) * ∑ i,
          ((ν (γ (d.Χ b))).prod volume)
            ((Submission.Lib.K4PotentialStripAtlas.GaugeTemplateParents.parent
              (d.stripParent T γ j R hj) (d.nativePotential T j) q
              (Submission.Lib.K4PotentialStripAtlas.FiniteSlopePalette.slope
                ⌈Nk^(((narrowPowerCost q : ℝ)+1)*g)⌉₊)
              (fun b _ => d.narrowError q hq Nk α e r T j (Nk^(3*u)) baseMesh mesh
                ⌈Nk^(((narrowPowerCost q : ℝ)+1)*g)⌉₊ b)
              (Nk^(2*g))
              (Submission.Lib.K4PotentialStripAtlas.FiniteSlopePalette.codeRange (Nk^(2*g)) (2*Nk^α))
              (b,i)).incidences ∩ H (γ (d.Χ b))) := by
      rw [← hexp, ENNReal.ofReal_mul (by positivity : 0 ≤ Nk^(-20*α))]
      exact (mul_le_mul' le_rfl hNarrow).trans hcover.2
    let ε := fun b => d.narrowError q hq Nk α e r T j (Nk^(3*u)) baseMesh mesh
      ⌈Nk^(((narrowPowerCost q : ℝ)+1)*g)⌉₊ b
    have hε b : 0 ≤ ε b := by
      have hCert := (narrowCertificateConstant_pos q hq).le
      have hM := Submission.Lib.K4ChartLifting.coeffL1_nonneg
        (Submission.Lib.K4PotentialPlaneMenus.PlaneTailTransport.higherPart (d.nativePotential T j b 0))
      dsimp only [ε,AtlasData.narrowError,AtlasData.originalFitError,δ,AtlasData.higherMass]
      positivity
    have hNFbase b (hb : (d.F₂ b).Nonempty) :
        globalTemplateMenuConstant q hq*(Nk^(2*g))^(2*q*(q+1))*
          (1+2*Nk^α)^(2*q*(q+1))*ε b < d.higherMass T j b := by
      have hCg := globalTemplateMenuConstant_pos q hq
      have hm := d.narrowError_mono_baseMesh (strip := mesh) q hq hN0.le α e r T j
        (by positivity : 0 ≤ Nk^(3*u)) hbaseLe
        ⌈Nk^(((narrowPowerCost q : ℝ)+1)*g)⌉₊ b
      exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans_lt
        (hNF d r T j hα.le (hαu.trans hug) hu.le hug hfitClock b (hlarge b hb))
    obtain ⟨V,normals,offsets,hVm,hVF,hnorm,hstrip,hVM⟩ :=
      hd.coherent_sources_of_template_mass hq hN hα.le hj sf.palette_pos sf.round_one hK4 ε hε
        hNFbase hH hfloor
    exact ⟨V,normals,offsets,hVm,hVF,hnorm,hstrip,
      coherent_menu_mass_floor hN0 hα.le hκ (by omega) hMenuMass hVM⟩
  · right
    refine ⟨hfin, ?_⟩
    obtain ⟨V, hV, hVmass, hUnion⟩ := hd.grouped_broad_many_sources (2*q+1) hq hN
      (fun w => (hB w).le) hα.le hj (fun _ => True) width G U
      (fun a => (hPrep a).1) (fun a => (hPrep a).2.1) hbaseMesh sf.mesh_pos θ hShare
    refine ⟨G, U, V, hPrep, ?_, ?_, hUnion⟩
    · intro a
      exact ⟨(hV a).1, fun p hp => ((hV a).2.1 hp).1, (hV a).2.2.1, (hV a).2.1, (hV a).2.2.2⟩
    · apply (broad_group_mass_floor hN0 hκ hκcap h128).trans
      exact hBroad.trans_eq hVmass.symm

end
end Submission.Obl.k4_profile_adapted_degree_reduction
