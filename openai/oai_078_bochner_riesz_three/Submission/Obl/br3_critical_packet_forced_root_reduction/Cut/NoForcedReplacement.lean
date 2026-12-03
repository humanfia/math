import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.CapReplacement
import Submission.Obl.br3_critical_packet_forced_root_reduction.EndpointSample
import Submission.Obl.br3_critical_packet_forced_root_reduction.PhysicalFloor

namespace Submission.Obl.br3_critical_packet_forced_root_reduction.Cut

open scoped BigOperators

/-- In the absence of a fixed forced root gap, sufficiently saturated
duration-one tests give exact isotropic half-duration tests. The required
incoming saturation precedes EVERY analytic class. -/
theorem no_forced_uniform_isotropic_replacement {γ β : ℝ}
    (hnot : ¬ ForcedSaturation γ β) (hG : PacketGrowth γ β)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) {tol : ℝ} (htol : 0 < tol) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : ClassBounds, B.Valid → 1 ≤ B.Hhi →
      ∃ (Bₑ : ClassBounds) (ε₀ : ℝ), Bₑ.Valid ∧ 0 < ε₀ ∧
      ∀ T : ScoreTest, T.Valid B γ → T.system.ε < ε₀ → T.system.t = 1 →
      T.HasPhysicalFloor B → T.deficit γ β ≤ δ →
      ∃ U : ScoreTest, U.Valid Bₑ γ ∧ PacketSystem.SameInput T.system U.system ∧
        U.system.t = (1 / 2 : ℝ) ∧ U.rootBound = T.rootBound ∧
        (∀ O a, 0 < U.law O a →
          (U.aperture a).b = (T.system.HP - 1 / 2) / 2 ∧
          (U.aperture a).a = (T.system.HP - 1 / 2) / 2) ∧ U.deficit γ β ≤ tol := by
  classical
  let ζ := tol / 10
  have hζ : 0 < ζ := div_pos htol (by norm_num)
  have hζeq : 10 * ζ = tol := by dsimp [ζ]; ring
  obtain ⟨η, hη, hcapClasses⟩ := no_forced_composition_cap_threshold hnot hG hγ hζ
    (show (0 : ℝ) < 1 by norm_num)
  let δ := min (tol / 100) (η / 100)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδtol : δ ≤ tol / 100 := min_le_left _ _
  have hδη : δ ≤ η / 100 := min_le_right _ _
  let err := min δ (ζ / 4)
  have herr : 0 < err := lt_min hδ (by positivity)
  have herrδ : err ≤ δ := min_le_left _ _
  have herrζ : err ≤ ζ / 4 := min_le_right _ _
  refine ⟨δ, hδ, ?_⟩
  intro B hB hHhi
  obtain ⟨B', Bₑ, εC, hB', hBₑ, hεC, hcomp⟩ :=
    uniform_high_floor_composition γ hγ hγ1 B hB (1 / 4) (1 / 4)
      (4 * B.Hhi + 2) err (by norm_num) (by linarith) (by norm_num) herr
  obtain ⟨εcap, hεcap, hcap⟩ := hcapClasses B' hB'
  let ν := err / (B.Hhi + 1)
  have hν : 0 < ν := div_pos herr (by linarith)
  have hνerr : ν ≤ err := by
    apply (div_le_iff₀ (by linarith : 0 < B.Hhi + 1)).mpr
    nlinarith
  obtain ⟨εL, hεL, hGL⟩ := PacketGrowth.deficit_ge hG hB' hν
  obtain ⟨εE, hεE, hGE⟩ := PacketGrowth.deficit_ge hG hBₑ hν
  obtain ⟨εD, hεD, hGD⟩ := ExtendedLaw.condition_deficit_le hG hB hν
  obtain ⟨εbin, hεbin, hbin⟩ := Submission.Lib.BR3Transport.exists_precision_threshold
    (C := (3 / 2 : ℝ) * Real.log 2) herr
  refine ⟨Bₑ, min εC (min εcap (min εL (min εE (min εD (min εbin 1))))), hBₑ,
    lt_min hεC (lt_min hεcap (lt_min hεL (lt_min hεE (lt_min hεD
      (lt_min hεbin (by norm_num)))))), ?_⟩
  intro T hT hε ht hfloor hdef
  rcases lt_min_iff.mp hε with ⟨hεC', hε⟩
  rcases lt_min_iff.mp hε with ⟨hεcap', hε⟩
  rcases lt_min_iff.mp hε with ⟨hεL', hε⟩
  rcases lt_min_iff.mp hε with ⟨hεE', hε⟩
  rcases lt_min_iff.mp hε with ⟨hεD', hεbin'⟩
  let x := ExtendedLaw.ofEndpointLaw hT.2.2
  have hx : x.toTest T.rootBound = T := ExtendedLaw.ofEndpointLaw_toTest hT.2.2 T.rootBound
  have htotal : 0 < ∑ ω, x.probability ω := by rw [x.total]; norm_num
  obtain ⟨ω, -, hω⟩ := (Finset.sum_pos_iff_of_nonneg (fun ω _ => x.nonneg ω)).mp htotal
  have henergy : 0 < ∑ i, ‖T.system.co i‖ ^ 2 :=
    Submission.Obl.br3_packet_preliminary_rate.PacketSystem.energy_pos_of_mass_pos (x.support ω hω).2.2
  have hd : T.system.t - (1 / 2 : ℝ) = 1 / 2 := by rw [ht]; norm_num
  obtain ⟨A, hrel, hiso, hgeom, hlower, hconditionable⟩ :=
    hcomp T.system hT.1 hεC' henergy hfloor (1 / 2) (by norm_num)
      (by rw [hd]; norm_num) T.labels T.aperture _ x T.rootBound hT.2.1
  have hlocal (U : ScoreTest) (hU : U.Valid B' γ) (he : U.system.ε = T.system.ε)
      (htu : U.system.t = T.system.t - 1 / 2) :
      U.nscore γ ≤ U.rootBound + (β + ν) * (T.system.t - 1 / 2) := by
    have he' : U.system.ε < εL := by rw [he]; exact hεL'
    have hh := hGL U hU he'
    unfold ScoreTest.deficit at hh
    rw [htu] at hh
    nlinarith
  have hνd : ν * (T.system.t - 1 / 2) ≤ err := by rw [hd]; nlinarith [hν.le]
  have hbefore : A.Kstar 0 ≤ T.rootBound + β * (1 / 2 : ℝ) + 2 * err := by
    obtain ⟨U, hU, hsame, htu, hKu, hlow⟩ := hrel.2.1
    have he' : U.system.ε < εE := by
      rw [PacketSystem.ε_of_sameInput hsame]
      exact hεE'
    have htime : U.system.t = (1 / 2 : ℝ) := by
      change U.system.t = T.system.t - (T.system.t - 1 / 2) at htu
      convert htu using 1 <;> ring
    have hh := hGE U hU he'
    unfold ScoreTest.deficit at hh
    rw [htime, hKu] at hh
    change -(ν * (1 / 2 : ℝ)) ≤ T.rootBound + β * (1 / 2 : ℝ) - U.nscore γ at hh
    nlinarith only [hlow, hh, hνerr, hν.le]
  have hcap' (j : Fin A.nJ) (hj : 0 < A.p j)
      (hsat : (A.loc j).deficit γ β ≤ η * (T.system.t - 1 / 2)) :
      A.g j ≤ T.system.HP - 1 / 2 + ζ := by
    have hg := hcap (x.toTest T.rootBound) A (T.system.t - 1 / 2) err
      hεcap' hrel.1 hgeom (by rw [hd]; norm_num) (by linarith) j hj hsat
      (by linarith [hlower j])
    change A.g j < T.system.HP - (T.system.t - (T.system.t - 1 / 2)) + ζ at hg
    have hid : T.system.t - (T.system.t - (1 / 2 : ℝ)) = 1 / 2 := by ring
    rw [hid] at hg
    exact hg.le
  have hθ : 0 < η * (T.system.t - 1 / 2) + err := by rw [hd]; positivity
  have hbadBudget : (x.toTest T.rootBound).deficit γ β + 5 * err ≤
      (η * (T.system.t - 1 / 2) + err) / 2 := by
    rw [hx, hd]
    linarith
  have hconditional : ∀ (event : (Fin T.system.m × Fin T.labels) → Prop)
      [DecidablePred event] (hevent : 0 < x.eventMass event),
      ((x.condition event hevent).toTest T.rootBound).deficit γ β ≤
        (((x.toTest T.rootBound).deficit γ β +
          (3 / 2 : ℝ) * Real.log 2 / T.system.ℓ + ν * T.system.t) / x.eventMass event) :=
    hGD T.system hT.1 hεD' T.rootBound hT.2.1 T.labels T.aperture _ x
  have hbin' : (3 / 2 : ℝ) * Real.log 2 / T.system.ℓ ≤ err :=
    (hbin T.system.ε hT.1.1 hεbin').le
  have hconditionalBudget : (x.toTest T.rootBound).deficit γ β +
      (3 / 2 : ℝ) * Real.log 2 / T.system.ℓ + ν * T.system.t ≤ δ + 2 * err := by
    rw [hx, ht]
    nlinarith only [hdef, hbin', hνerr]
  obtain ⟨U, hU, hsame, htu, hKu, hshape, hdefU⟩ :=
    isotropic_replacement_on_current_event x T.rootBound hT.1 (by norm_num)
      (by rw [ht]; norm_num) A hrel hconditionable hbefore hνd hlocal hcap' hθ hbadBudget
      (show 0 ≤ δ + 2 * err by positivity) hconditional hconditionalBudget
  refine ⟨U, hU, hsame, htu, hKu, hshape, ?_⟩
  nlinarith only [hdefU, hνd, herrδ, hδtol, hζeq, htol.le]

end Submission.Obl.br3_critical_packet_forced_root_reduction.Cut
