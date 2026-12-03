/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/AnisotropicConditional.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.AnisotropicObservation
import Submission.Obl.br3_selected_profile_affine_block_laws.ColumnCompletion
import Submission.Obl.br3_selected_profile_affine_block_laws.AnisotropicResidualAperture
import Submission.Obl.br3_selected_profile_affine_block_laws.TimeDepth
import Submission.Obl.br3_selected_profile_affine_block_laws.AspectRootBounds

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport Submission.Lib.BR3RootSupremum
open Submission.Lib.BR3RateModel
open Submission.Obl.br3_fixed_shape_cap_standardization
open Submission.Obl.br3_particle_predictable_angle_localization
open Submission.Obl.br3_isotropic_uniform_rate_gap

attribute [local instance] anisotropicObservationDecidableEq

variable {γ ρ t L b a : ℝ}

abbrev AnisoCell (F : ApertureTable γ ρ t L b a) (N : ℕ) (d : ℝ) :=
  AnisotropicObservation N (ρ ^ d) (ρ ^ b) F.V F.A₀ F.c F.r

noncomputable def anisoObservation (F : ApertureTable γ ρ t L b a) (N : ℕ) (d : ℝ) :=
  anisotropicObservation N (ρ ^ d) (ρ ^ b) F.V F.A₀ F.c F.r

noncomputable def anisoConditionalTable (F : ApertureTable γ ρ t L b a) (N : ℕ) (d : ℝ)
    (q : AnisoCell F N d) (i : Fin F.n) (j : Fin F.m) : ℝ :=
  Obs.condLaw (Function.uncurry F.p) (anisoObservation F N d) q (i, j)

noncomputable def anisoConditionalParticle (F : ApertureTable γ ρ t L b a) (N : ℕ) (d : ℝ)
    (q : AnisoCell F N d) (i : Fin F.n) : ℝ := ∑ j, anisoConditionalTable F N d q i j

noncomputable def anisoTimeCenter (F : ApertureTable γ ρ t L b a) (N : ℕ) (d : ℝ)
    (q : AnisoCell F N d) : ℝ := (q.val.1.1 : ℝ) / (2 : ℝ) ^ N

noncomputable def anisoFrame (F : ApertureTable γ ρ t L b a) (N : ℕ) (d : ℝ)
    (q : AnisoCell F N d) : ℂ := angleFrame (ρ ^ d) F.r q.val.1.2

noncomputable def anisoVelocityCenter (F : ApertureTable γ ρ t L b a) (N : ℕ) (d : ℝ)
    (q : AnisoCell F N d) : ℂ :=
  anisotropicCellOrigin (ρ ^ d) (ρ ^ b) (anisoFrame F N d q) q.val.2.1

noncomputable def anisoPositionCenter (F : ApertureTable γ ρ t L b a) (N : ℕ) (d : ℝ)
    (q : AnisoCell F N d) : ℂ :=
  anisotropicCellOrigin (ρ ^ d) (ρ ^ b * dyadicTimeWidth N) (anisoFrame F N d q) q.val.2.2

noncomputable def anisoLocalVelocity (F : ApertureTable γ ρ t L b a) (N : ℕ) (d : ℝ)
    (q : AnisoCell F N d) (i : Fin F.n) : ℂ :=
  anisotropicCoordinates (ρ ^ b) (ρ ^ d) (anisoFrame F N d q) (anisoVelocityCenter F N d q) (F.V i)

noncomputable def anisoLocalPosition (F : ApertureTable γ ρ t L b a) (N : ℕ) (d : ℝ)
    (q : AnisoCell F N d) (i : Fin F.n) : ℂ :=
  anisotropicCoordinates (ρ ^ (b + dyadicTimeDepth ρ N)) (ρ ^ d)
    (anisoFrame F N d q) (anisoPositionCenter F N d q) (F.A₀ i + anisoTimeCenter F N d q • F.V i)

theorem anisoConditionalTable_nonneg (F : ApertureTable γ ρ t L b a) (N : ℕ) (d : ℝ)
    (q : AnisoCell F N d) (i : Fin F.n) (j : Fin F.m) : 0 ≤ anisoConditionalTable F N d q i j :=
  Obs.condLaw_nonneg (P := Function.uncurry F.p) (fun ω => F.nonneg ω.1 ω.2) _ _ _

theorem anisoConditionalTable_prob (F : ApertureTable γ ρ t L b a) (N : ℕ) (d : ℝ)
    (q : AnisoCell F N d) (hq : 0 < fiberMass (Function.uncurry F.p) (anisoObservation F N d) q) :
    (∑ i, ∑ j, anisoConditionalTable F N d q i j) = 1 := by
  simpa only [anisoConditionalTable, Fintype.sum_prod_type] using Obs.sum_condLaw
    (P := Function.uncurry F.p) (anisoObservation F N d) hq.ne'

theorem anisoConditionalTable_support (F : ApertureTable γ ρ t L b a) (N : ℕ) (d : ℝ)
    (q : AnisoCell F N d) (hq : 0 < fiberMass (Function.uncurry F.p) (anisoObservation F N d) q)
    (i : Fin F.n) (j : Fin F.m) (hij : 0 < anisoConditionalTable F N d q i j) :
    anisoObservation F N d (i, j) = q ∧ 0 < F.p i j :=
  (condLaw_pos_iff (Function.uncurry F.p) (anisoObservation F N d) q hq (i, j)).mp hij

theorem anisoConditionalTable_prefix (F : ApertureTable γ ρ t L b a) (N : ℕ) (d : ℝ)
    (q : AnisoCell F N d) (hq : 0 < fiberMass (Function.uncurry F.p) (anisoObservation F N d) q)
    (i : Fin F.n) (j : Fin F.m) (hij : 0 < anisoConditionalTable F N d q i j) :
    anisotropicPrefix N (ρ ^ d) F.c F.r j = q.val.1 :=
  congrArg (fun q => q.val.1) (anisoConditionalTable_support F N d q hq i j hij).1

theorem anisoFrame_norm (F : ApertureTable γ ρ t L b a) (N : ℕ) (d : ℝ) (q : AnisoCell F N d) :
    ‖anisoFrame F N d q‖ = 1 := angleFrame_norm _ F.r (fun j => (F.time j).2) _

theorem anisoPrefix_time {d : ℝ} (F : ApertureTable γ ρ t L b a) (N : ℕ)
    (q : AnisoCell F N d) (j : Fin F.m) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hprefix : anisotropicPrefix N (ρ ^ d) F.c F.r j = q.val.1) :
    0 ≤ F.c j - anisoTimeCenter F N d q ∧
      F.c j - anisoTimeCenter F N d q ≤ ρ ^ dyadicTimeDepth ρ N := by
  have htime := congrArg Prod.fst hprefix
  change dyadicTimeCell N (F.c j) = q.val.1.1 at htime
  have heq : anisoTimeCenter F N d q = dyadicTimeRep N (F.c j) := by
    unfold anisoTimeCenter dyadicTimeRep
    rw [htime]
  rw [heq, dyadicTimeDepth_width hρ hρ1]
  have hh := dyadicTimeRep_bounds N (F.c j)
  exact ⟨by linarith, by linarith⟩

theorem anisoPrefix_angle {d : ℝ} (F : ApertureTable γ ρ t L b a) (N : ℕ)
    (q : AnisoCell F N d) (j : Fin F.m) (hρ : 0 < ρ)
    (hprefix : anisotropicPrefix N (ρ ^ d) F.c F.r j = q.val.1) :
    |(F.r j * star (anisoFrame F N d q)).im| ≤ 48 * ρ ^ d := by
  have hangle := congrArg Prod.snd hprefix
  have hrr : F.r j * star (F.r j) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', (F.time j).2]
    norm_num
  have hsin : |(F.r j * star (F.r j)).im| ≤ 16 * ρ ^ d := by
    rw [hrr]
    simp only [Complex.one_im, abs_zero]
    positivity
  unfold anisoFrame
  rw [← hangle]
  exact angleFrame_sine (F.time j).2 hsin (angleFrame_close (Real.rpow_pos_of_pos hρ d) F.r j)

/-- Every positive conditional particle row lies in the ACTUAL exact
coarse cap, in the same frame for velocity and current position. -/
theorem anisoConditional_coarse_rectangle {d : ℝ} (F : ApertureTable γ ρ t L b a) (N : ℕ)
    (q : AnisoCell F N d) (hq : 0 < fiberMass (Function.uncurry F.p) (anisoObservation F N d) q)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (i : Fin F.n) (hi : 0 < anisoConditionalParticle F N d q i) :
    InRectangle (F.V i) (anisoVelocityCenter F N d q) (anisoFrame F N d q) (ρ ^ b) (ρ ^ (b + d)) ∧
    InRectangle (F.A₀ i + anisoTimeCenter F N d q • F.V i) (anisoPositionCenter F N d q)
      (anisoFrame F N d q) (ρ ^ (b + dyadicTimeDepth ρ N)) (ρ ^ (b + d + dyadicTimeDepth ρ N)) := by
  obtain ⟨j, _, hij⟩ := (sum_pos_iff_of_nonneg
    (fun j _ => anisoConditionalTable_nonneg F N d q i j)).mp hi
  have htag := (anisoConditionalTable_support F N d q hq i j hij).1
  rw [← htag]
  let Q := angleFrame (ρ ^ d) F.r (gridIndex (16 * ρ ^ d) (F.r j))
  let c₀ := dyadicTimeRep N (F.c j)
  have hQ : Q ≠ 0 := by
    intro hh
    have hn := angleFrame_norm (ρ ^ d) F.r (fun j => (F.time j).2) (gridIndex (16 * ρ ^ d) (F.r j))
    change ‖Q‖ = 1 at hn
    simp only [hh, norm_zero] at hn
    exact zero_ne_one hn
  have hv := anisotropicCell_rectangle (Real.rpow_pos_of_pos hρ d) (Real.rpow_pos_of_pos hρ b) (v := F.V i) hQ
  have ha := anisotropicCell_rectangle (Real.rpow_pos_of_pos hρ d)
    (mul_pos (Real.rpow_pos_of_pos hρ b) (dyadicTimeWidth_pos N)) (v := F.A₀ i + c₀ • F.V i) hQ
  change InRectangle (F.V i)
      (anisotropicCellOrigin (ρ ^ d) (ρ ^ b) Q (gridIndex (ρ ^ b) (stretch (ρ ^ d) Q 0 (F.V i)))) Q
        (ρ ^ b) (ρ ^ (b + d)) ∧
    InRectangle (F.A₀ i + c₀ • F.V i)
      (anisotropicCellOrigin (ρ ^ d) (ρ ^ b * dyadicTimeWidth N) Q
        (gridIndex (ρ ^ b * dyadicTimeWidth N) (stretch (ρ ^ d) Q 0 (F.A₀ i + c₀ • F.V i)))) Q
      (ρ ^ (b + dyadicTimeDepth ρ N)) (ρ ^ (b + d + dyadicTimeDepth ρ N))
  simpa only [Real.rpow_add hρ, dyadicTimeDepth_width hρ hρ1, mul_assoc, mul_left_comm, mul_comm] using And.intro hv ha

/-- Each positive ACTUAL coarse cell produces a normalized residual
aperture with exact fixed aspect and duration. The original conditional
law, its particle marginal, and repeated-time fibers are retained. -/
theorem exists_anisoConditional_residual {d : ℝ} (F : ApertureTable γ ρ t L b a) (N : ℕ)
    (q : AnisoCell F N d) (hq : 0 < fiberMass (Function.uncurry F.p) (anisoObservation F N d) q)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hd : 0 ≤ d) (hde : d ≤ a - b) :
    ∃ G : ApertureData ρ (t - dyadicTimeDepth ρ N) (a - b - d + (t - dyadicTimeDepth ρ N)),
      G.n = F.n ∧ HEq G.μ (anisoConditionalParticle F N d q) ∧
      HEq G.V (supportedAnisotropicCoordinates (anisoConditionalParticle F N d q)
        (ρ ^ b) (ρ ^ d) (anisoFrame F N d q) (anisoVelocityCenter F N d q) F.V) ∧
      HEq G.A₀ (supportedAnisotropicCoordinates (anisoConditionalParticle F N d q)
        (ρ ^ (b + dyadicTimeDepth ρ N)) (ρ ^ d) (anisoFrame F N d q) (anisoPositionCenter F N d q)
        (fun i => F.A₀ i + anisoTimeCenter F N d q • F.V i)) ∧
      (∀ j, G.b j = 0) ∧ (∀ j, G.a j = a - b - d) ∧
      apertureTableScore γ ρ (fun _ => b) (fun _ => a) F.c (anisoConditionalTable F N d q) ≤
        apertureWeight γ b (b + d) + G.score γ + 7 * Real.log 16 / Real.log (1 / ρ) := by
  let P := anisoConditionalTable F N d q
  let μ := anisoConditionalParticle F N d q
  have hp : ∀ i j, 0 ≤ P i j := anisoConditionalTable_nonneg F N d q
  have hp1 : (∑ i, ∑ j, P i j) = 1 := anisoConditionalTable_prob F N d q hq
  let sel := completeColumn P hp hp1
  let c' (j : Fin F.m) := F.c (sel j)
  let R' (j : Fin F.m) := F.r (sel j)
  let z' (j : Fin F.m) := F.z (sel j)
  let w' (j : Fin F.m) := F.w (sel j)
  have hprefix (j : Fin F.m) : anisotropicPrefix N (ρ ^ d) F.c F.r (sel j) = q.val.1 := by
    have hcol := completeColumn_positive P hp hp1 j
    obtain ⟨i, _, hij⟩ := (sum_pos_iff_of_nonneg (fun i _ => hp i (sel j))).mp hcol
    exact anisoConditionalTable_prefix F N d q hq i (sel j) hij
  have htime (j : Fin F.m) : 0 ≤ c' j - anisoTimeCenter F N d q ∧
      c' j - anisoTimeCenter F N d q ≤ ρ ^ dyadicTimeDepth ρ N :=
    anisoPrefix_time F N q (sel j) hρ hρ1 (hprefix j)
  have hangle (j : Fin F.m) : |(R' j * star (anisoFrame F N d q)).im| ≤ 48 * ρ ^ d :=
    anisoPrefix_angle F N q (sel j) hρ (hprefix j)
  have hcompat (i : Fin F.n) (j : Fin F.m) (hij : 0 < P i j) :
      InRectangle (F.V i) (z' j) (R' j) (ρ ^ b) (ρ ^ (b + (a - b))) ∧
      InRectangle (F.A₀ i + c' j • F.V i) (w' j) (R' j)
        (ρ ^ (b + t)) (ρ ^ (b + (a - b) + t)) := by
    have hsel : sel j = j := completeColumn_eq_of_positive P hp hp1 i j hij
    have hh := F.width i j (anisoConditionalTable_support F N d q hq i j hij).2
    dsimp only [c', R', z', w']
    rw [hsel]
    simpa only [show b + (a - b) = a by ring] using hh
  obtain ⟨G, hn, hμ, hV, hA, hB, hAf, hscore⟩ := exists_anisotropic_residual_aperture
    (γ := γ) (b := b) (r := dyadicTimeDepth ρ N) hρ hρ1 hd hde
    P μ F.V F.A₀ c' R' z' w' (anisoFrame F N d q) (anisoVelocityCenter F N d q)
    (anisoPositionCenter F N d q) hp hp1 (fun _ => rfl) (anisoFrame_norm F N d q)
    (fun j => (F.time (sel j)).2) htime (fun j k => F.sep (sel j) (sel k)) hangle
    (fun i hi => anisoConditional_coarse_rectangle F N q hq hρ hρ1 i hi) hcompat
  simp only [show b + (a - b) = a by ring] at hscore
  rw [constant_transportScore_eq_apertureTableScore P μ c' hp hp1 (fun _ => rfl) γ ρ b a] at hscore
  change apertureTableScore γ ρ (fun _ => b) (fun _ => a) (fun j => F.c (completeColumn P hp hp1 j)) P ≤ _ at hscore
  rw [completeColumn_score P hp hp1 γ ρ b a F.c] at hscore
  exact ⟨G, hn, hμ, hV, hA, hB, hAf, hscore⟩

theorem rootSupremum_eq_of_heq {n m : ℕ} {ρ γ L : ℝ}
    {μ : Fin n → ℝ} {μ' : Fin m → ℝ} {V A : Fin n → ℂ} {V' A' : Fin m → ℂ}
    (hn : n = m) (hμ : HEq μ μ') (hV : HEq V V') (hA : HEq A A') :
    rootSupremum ρ γ L μ V A = rootSupremum ρ γ L μ' V' A' := by
  subst m
  rw [eq_of_heq hμ, eq_of_heq hV, eq_of_heq hA]

/-- The actual conditional score satisfies the residual root estimate.
The local estimate may retain its exact fixed-aspect restriction. -/
theorem anisoConditional_root_bound {β κ d : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ) (q : AnisoCell F N d)
    (hq : 0 < fiberMass (Function.uncurry F.p) (anisoObservation F N d) q)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hd : 0 ≤ d) (hde : d ≤ a - b)
    (Hlocal : ∀ G : ApertureData ρ (t - dyadicTimeDepth ρ N) (a - b - d + (t - dyadicTimeDepth ρ N)),
      (∀ j, G.b j = 0) → (∀ j, G.a j = a - b - d) →
      G.score γ ≤ rootSupremum ρ γ (a - b - d + (t - dyadicTimeDepth ρ N)) G.μ G.V G.A₀ +
        β * (t - dyadicTimeDepth ρ N) + κ) :
    apertureTableScore γ ρ (fun _ => b) (fun _ => a) F.c (anisoConditionalTable F N d q) ≤
      apertureWeight γ b (b + d) +
        rootSupremum ρ γ (a - b - d + (t - dyadicTimeDepth ρ N))
          (anisoConditionalParticle F N d q) (anisoLocalVelocity F N d q) (anisoLocalPosition F N d q) +
        β * (t - dyadicTimeDepth ρ N) + κ + 7 * Real.log 16 / Real.log (1 / ρ) := by
  obtain ⟨G, hn, hμ, hV, hA, hB, hAf, hscore⟩ := exists_anisoConditional_residual F N q hq hρ hρ1 hd hde
  have hh := Hlocal G hB hAf
  have hr : rootSupremum ρ γ (a - b - d + (t - dyadicTimeDepth ρ N)) G.μ G.V G.A₀ =
      rootSupremum ρ γ (a - b - d + (t - dyadicTimeDepth ρ N))
        (anisoConditionalParticle F N d q) (anisoLocalVelocity F N d q) (anisoLocalPosition F N d q) := by
    rw [rootSupremum_eq_of_heq hn hμ hV hA]
    apply rootSupremum_congr_coordinates
    · intro i hi
      simp only [supportedAnisotropicCoordinates, anisoLocalVelocity, ite_eq_left hi]
    · intro i hi
      simp only [supportedAnisotropicCoordinates, anisoLocalPosition, ite_eq_left hi]
  rw [hr] at hh
  linarith only [hscore, hh]

/-- The original compact-aspect finite estimate supplies the local root
bound uniformly BEFORE all coarse-cell and particle alphabets. -/
theorem uniform_anisoConditional_root_on_aspect {γ β E K τ κ : ℝ}
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hτ : 0 < τ) (hτK : τ ≤ K) (hκ : 0 < κ)
    (H : FiniteBound γ β E) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (ρ : ℝ) (hρ : 0 < ρ) (hsmall : ρ < min ρ₀ 1),
      ∀ (t L b a d : ℝ) (F : ApertureTable γ ρ t L b a) (N : ℕ) (q : AnisoCell F N d),
      0 < fiberMass (Function.uncurry F.p) (anisoObservation F N d) q →
      0 ≤ d → d ≤ a - b → τ ≤ t - dyadicTimeDepth ρ N →
      a - b - d + (t - dyadicTimeDepth ρ N) ≤ K →
      (a - b - d) / (t - dyadicTimeDepth ρ N) ≤ E →
      apertureTableScore γ ρ (fun _ => b) (fun _ => a) F.c (anisoConditionalTable F N d q) ≤
        apertureWeight γ b (b + d) +
          rootSupremum ρ γ (a - b - d + (t - dyadicTimeDepth ρ N))
            (anisoConditionalParticle F N d q) (anisoLocalVelocity F N d q) (anisoLocalPosition F N d q) +
          β * (t - dyadicTimeDepth ρ N) + κ + 7 * Real.log 16 / Real.log (1 / ρ) := by
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := finiteBound_uniform_fixed_aspect_root hγ hγ1 hτ hτK hκ H
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ hρ hsmall t L b a d F N q hq hd hde htime hhor haspect
  have hρ1 : ρ < 1 := hsmall.trans_le (min_le_right _ _)
  apply anisoConditional_root_bound F N q hq hρ hρ1 hd hde
  intro G hB hA
  have hμ (i : Fin G.n) : 0 ≤ G.μ i := by
    rw [G.row]
    exact sum_nonneg (fun j _ => G.nonneg i j)
  have hμ1 : ∑ i, G.μ i = 1 := by simp_rw [G.row]; exact G.prob
  have Hroot := rootBound_twice_horizon (L := a - b - d + (t - dyadicTimeDepth ρ N))
    hρ hρ1 hγ hγ1 G.μ G.V G.A₀ hμ hμ1
  exact Hρ ρ hρ hsmall _ _ htime (by linarith) hhor G
    ⟨0, a - b - d, hB, hA, le_rfl, by linarith, by linarith, by simpa only [sub_zero] using haspect⟩
    _ (rootBound_rootSupremum Hroot)

end Submission.Obl.br3_selected_profile_affine_block_laws
