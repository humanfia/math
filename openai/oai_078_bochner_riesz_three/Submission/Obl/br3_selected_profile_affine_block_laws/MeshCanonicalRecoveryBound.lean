/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshCanonicalRecoveryBound.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MeshCanonicalRecoveryBound.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MeshCanonicalAngles
import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedObservationRecoveryLimit
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshOriginalLabelPrediction

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset MeasureTheory Filter
open scoped Topology FiniteApertureMesh
open PhysicalProfile
open Submission.Lib.BR3PacketFinite.Information (conditional tableMeasure)

namespace FiniteApertureMesh

variable {I : Type} [Fintype I] {n m : ℕ} {γ ρ L : ℝ}
  {V A : Fin n → ℂ} {c : Fin m → ℝ}
  {originalLaw : (Fin n × Fin m) → ℝ} {stages : I → Option ℕ}
  (M : FiniteApertureMesh γ ρ L V A c originalLaw stages)

noncomputable def canonicalObservation (aspect : ℝ) (i : I) :=
  matchedGridObservation ρ aspect (M.observation i).b (stageDuration ρ (stages i))
    (fun ω => c (M.source ω).2) M.originalSlope (fun ω => (M.source ω).1) V A

noncomputable def canonicalLabel (aspect : ℝ) (i : I) :=
  finiteGridTag (matchedLabelGrid ρ aspect (stageDuration ρ (stages i))
    (fun ω => c (M.source ω).2) M.originalSlope)

noncomputable def originalAngleBadMass (i : I) (d : ℝ) : ℝ :=
  ∑ ω, if ρ ^ d ≤ |(M.originalFrame (M.source ω).2 *
    star ((M.observation i).obs.r ((M.observation i).obs.label ω))).im| then M.p ω else 0

theorem originalAngleBadMass_nonneg (i : I) (d : ℝ) : 0 ≤ M.originalAngleBadMass i d := by
  exact sum_nonneg fun ω _ => ite_nonneg (M.nonneg ω) le_rfl

theorem clock_eq_scalarRepresentative_some (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (i : I) {N : ℕ} (hi : stages i = some N) (ω : M.Ω) (hω : 0 < M.p ω) :
    (M.observation i).obs.c ((M.observation i).obs.label ω) =
      scalarDepthRepresentative ρ (stageDuration ρ (stages i)) (c (M.source ω).2) := by
  simpa only [hi, stageTime, stageDuration, scalarDepthRepresentative,
    parameterDepthLevel_dyadicTimeDepth hρ hρ1, scalarDepthBin_dyadicTimeDepth hρ hρ1,
    dyadicTimeRep] using M.clock i ω hω

/-- A finite recovery bound on the actual mesh. The full canonical
label is kept, angular exceptions cost their original probability, and
the only depth loss is the distance from a strict normal subdepth. -/
theorem canonical_recovery_normalized_bound {aspect d B : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hell : 1 ≤ Real.log (1 / ρ))
    (haspect : 0 ≤ aspect) (hLB : L ≤ B) (i : I) {N : ℕ} (hi : stages i = some N)
    (hd : 0 ≤ d) (hda : (M.observation i).b + d ≤ (M.observation i).a)
    (hdepth : d ≤ aspect * stageDuration ρ (stages i))
    (htime : ∀ j, |c j| ≤ 1)
    (hchart : ∀ ω, 0 < M.p ω →
      |(M.originalFrame (M.source ω).2).im| ≤ |(M.originalFrame (M.source ω).2).re|) :
    conditional M.sampleMeasure (M.canonicalObservation aspect i) (M.observation i).obs.label /
        Real.log (1 / ρ) ≤
      conditional M.sampleMeasure (M.canonicalLabel aspect i) (M.observation i).obs.label /
        Real.log (1 / ρ) + 4 * max 0 (aspect * stageDuration ρ (stages i) - d) +
        (Real.log 2 + 4 * Real.log 1029) / Real.log (1 / ρ) +
        M.originalAngleBadMass i d *
          (6 * (B + (1 + aspect)) + 6 * Real.log 2 + 4 * Real.log 17 + 2 * Real.log 3) := by
  classical
  let v := stageDuration ρ (stages i)
  let G := M.observation i
  let D := max 0 (aspect * v - d)
  let C := 6 * (B + (1 + aspect)) + 6 * Real.log 2 + 4 * Real.log 17 + 2 * Real.log 3
  let good := fun ω : M.Ω => |(M.originalFrame (M.source ω).2 * star (G.obs.r (G.obs.label ω))).im| < ρ ^ d
  have he : 0 < Real.log (1 / ρ) := by linarith only [hell]
  have hD : 0 ≤ D := le_max_left _ _
  have hbad : (∑ ω, if good ω then 0 else M.p ω) = M.originalAngleBadMass i d := by
    simp only [good, originalAngleBadMass, lt_iff_not_ge, ite_not, G]
  have hrec := matchedGridObservation_recovery_entropy hρ hρ1 haspect G.bounds.1
    (M.time_range i).1.le hd hda (by simpa only [G, sub_self] using hD)
    (show G.b + aspect * v - (G.b + d) ≤ D by dsimp only [D]; linarith only [le_max_right (0 : ℝ) (aspect * v - d)])
    M.p (fun ω => (M.source ω).1) G.obs.label V A (fun ω => c (M.source ω).2) M.originalSlope
    G.obs.c G.obs.r G.obs.z G.obs.w M.nonneg M.prob M.originalSlope_abs
    (fun j => (G.obs.shape j).2.2.2.2) (M.clock_eq_scalarRepresentative_some hρ hρ1 i hi)
    (fun ω hω => by simpa only [G.b_eq, G.a_eq] using G.obs.compat ω hω) good
    (fun ω hω hg => M.canonical_prefix_angle_le hρ hρ1.le i hd hdepth ω (hchart ω hω) hg.le)
  rw [hbad] at hrec
  have hcap : Real.log (Fintype.card (MatchedGridAlphabet ρ aspect G.b v
      (fun ω => c (M.source ω).2) M.originalSlope (fun ω => (M.source ω).1) V A)) /
      Real.log (1 / ρ) ≤ C := by
    have hh := matchedGridAlphabet_normalized_card_bound hρ hρ1 haspect G.bounds.1
      (M.time_range i).1.le hell (fun ω => c (M.source ω).2) M.originalSlope
      (fun ω => (M.source ω).1) V A G.obs.norm (fun ω => htime _) M.originalSlope_abs
    have hb : G.b ≤ B := by
      have ht := (M.time_range i).1.le
      have hba := G.bounds.2.1
      have htop := G.bounds.2.2
      linarith only [ht, hba, htop, hLB]
    have hv : (1 + aspect) * v ≤ 1 + aspect := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (M.time_range i).2 (by linarith only [haspect])
    dsimp only [C]
    linarith only [hh, hb, hv]
  have hgrid := gridRecoveryRadius_log_bound hρ hρ1 (by norm_num : (0 : ℝ) ≤ 256) hD 4
  norm_num only [Nat.cast_ofNat, show (4 : ℝ) * 256 + 5 = 1029 by norm_num] at hgrid
  have hgrid' : Real.log (((2 * gridRecoveryRadius ρ 256 D + 1) ^ 4 : ℕ) : ℝ) /
      Real.log (1 / ρ) ≤ 4 * D + 4 * Real.log 1029 / Real.log (1 / ρ) := by
    apply (div_le_iff₀ he).mpr
    have heq : (4 * D + 4 * Real.log 1029 / Real.log (1 / ρ)) * Real.log (1 / ρ) =
        4 * (D * Real.log (1 / ρ) + Real.log 1029) := by
      rw [add_mul, div_mul_cancel₀ _ he.ne']
      ring
    rw [heq]
    exact hgrid
  have hprod := mul_le_mul_of_nonneg_left hcap (M.originalAngleBadMass_nonneg i d)
  have hdiv := div_le_div_of_nonneg_right hrec he.le
  change conditional (tableMeasure M.p) _ _ / Real.log (1 / ρ) ≤ _
  simp only [add_div, mul_div_assoc] at hdiv hgrid' hprod ⊢
  dsimp only [sampleMeasure, canonicalObservation, canonicalLabel, D, C, v, G] at hdiv hgrid' hprod ⊢
  linarith only [hdiv, hgrid', hprod]

end FiniteApertureMesh

end Submission.Obl.br3_selected_profile_affine_block_laws
