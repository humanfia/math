/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshMinimality.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MeshMinimality.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MeshInformation
import Submission.Obl.br3_selected_profile_affine_block_laws.ScalarShapePath
import Submission.Obl.br3_selected_profile_affine_block_laws.ApertureMinimality

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology Set
open Submission.Lib.BR3RateModel
open scoped FiniteApertureMesh

/-- Least-aspect exclusion applies to actual varying binary durations
and horizons, before they are replaced by their limits. -/
theorem saturated_aperture_aspect_ge_variable {γ β m t b a K : ℝ} (ht : 0 < t)
    (Hbelow : ∀ E : ℝ, 0 ≤ E → E < m →
      ∃ δ : ℝ, 0 < δ ∧ FiniteBound γ (β - δ) E)
    (e T L B A : ℕ → ℝ) (he : ∀ n, 0 < e n)
    (helim : Tendsto e atTop (𝓝 0)) (hT : Tendsto T atTop (𝓝 t))
    (hB : Tendsto B atTop (𝓝 b)) (hA : Tendsto A atTop (𝓝 a))
    (hshape : ∀ n, 0 ≤ B n ∧ B n ≤ A n ∧ A n + T n ≤ L n ∧ L n ≤ K)
    (F : ∀ n, ApertureTable γ (e n) (T n) (L n) (B n) (A n))
    (hsat : Tendsto (fun n => (F n).score - (F n).level) atTop (𝓝 (β * t))) :
    m * t ≤ a - b := by
  have hba : b ≤ a := le_of_tendsto_of_tendsto hB hA
    (Eventually.of_forall fun n => (hshape n).2.1)
  have htK : t ≤ K := le_of_tendsto hT (Eventually.of_forall fun n => by
    have hh := hshape n
    linarith only [hh.1, hh.2.1, hh.2.2.1, hh.2.2.2])
  by_contra! hsmall
  have hratio : (a - b) / t < m := (div_lt_iff₀ ht).mpr hsmall
  let E : ℝ := ((a - b) / t + m) / 2
  have hratioE : (a - b) / t < E := by dsimp [E]; linarith only [hratio]
  have hE : 0 ≤ E := (div_nonneg (sub_nonneg.mpr hba) ht.le).trans hratioE.le
  have hEm : E < m := by dsimp [E]; linarith only [hratio]
  obtain ⟨δ, hδ, Hδ⟩ := Hbelow E hE hEm
  let κ : ℝ := δ * t / 4
  have hκ : 0 < κ := div_pos (mul_pos hδ ht) (by norm_num)
  obtain ⟨e₀, he₀, H₀⟩ := aperture_bound_on_aspect
    (K := K) (τ := t / 2) hκ (by positivity) (by linarith only [htK, ht]) Hδ
  have hratioLim := (hA.sub hB).div hT ht.ne'
  have hratioSmall := (hratioLim.eventually (gt_mem_nhds hratioE)).mono fun _ h => h.le
  have hsmallPrec := helim.eventually (gt_mem_nhds (lt_min he₀ zero_lt_one))
  have hduration := (hT.eventually (lt_mem_nhds (show t / 2 < t by linarith))).mono fun _ h => h.le
  have hbound : ∀ᶠ n in atTop, (F n).score - (F n).level ≤ (β - δ) * T n + κ := by
    filter_upwards [hratioSmall, hsmallPrec, hduration] with n hEn hen htn
    have hh := H₀ (e n) (he n) hen (T n) (L n) (B n) (A n) htn
      (by linarith only [(hshape n).1, (hshape n).2.1, (hshape n).2.2.1])
      (hshape n).2.2.2 (hshape n).1 (hshape n).2.1 (hshape n).2.2.1 hEn (F n)
    linarith only [hh]
  have hc : Tendsto (fun _ : ℕ => κ) atTop (𝓝 κ) := tendsto_const_nhds
  have hh := le_of_tendsto_of_tendsto hsat ((hT.const_mul (β - δ)).add hc) hbound
  dsimp only [κ] at hh
  nlinarith only [hh, mul_pos hδ ht]

namespace DyadicShapeTimeLimits

variable {γ β m : ℝ} {F : CriticalInput γ β m} {S : CriticalDyadicMeshes F}
  (R : DyadicShapeTimeLimits S)

theorem aspect_lower_dyadic
    (Hbelow : ∀ E : ℝ, 0 ≤ E → E < m →
      ∃ δ : ℝ, 0 < δ ∧ FiniteBound γ (β - δ) E)
    (q : DyadicTimeIndex) : m * dyadicIndexTime q ≤ R.shape.a q - R.shape.b q := by
  let M := fun n => S.mesh (R.shape.index n)
  let i := fun n => dyadicObservationIndex q (R.shape.index n)
  let t := fun n => stageDuration (F.seq.ρ (S.index (R.shape.index n)))
    (roundedClockStages (F.seq.ρ (S.index (R.shape.index n)))
      (dyadicMenuTime (R.shape.index n)) (i n))
  let G := fun n => ((M n).observation (i n)).obs.toConstantTable
    (M n).nonneg (M n).prob ((M n).observation (i n)).b_eq
    ((M n).observation (i n)).a_eq (M n).cap
  have hscore (n : ℕ) : (G n).score = ((M n).observation (i n)).score γ :=
    ((M n).observation (i n)).obs.toConstantTable_score (M n).nonneg (M n).prob
      ((M n).observation (i n)).b_eq ((M n).observation (i n)).a_eq (M n).cap
  have hsat : Tendsto (fun n => (G n).score - (G n).level) atTop
      (𝓝 (β * dyadicIndexTime q)) := by
    have hh := ((S.score_at_dyadic_tendsto q).comp R.shape.index_strict.tendsto_atTop).sub
      (S.level_tendsto.comp R.shape.index_strict.tendsto_atTop)
    have hl : Tendsto (fun n => ((M n).observation (i n)).score γ - (M n).level)
        atTop (𝓝 (β * dyadicIndexTime q)) := by
      simpa only [Function.comp_def, add_sub_cancel_left] using hh
    exact hl.congr' (Eventually.of_forall fun n =>
      congrArg (fun x => x - (M n).level) (hscore n).symm)
  apply saturated_aperture_aspect_ge_variable (K := 1 + m) (dyadicIndexTime_mem q).1 Hbelow
    (fun n => F.seq.ρ (S.index (R.shape.index n))) t
    (fun n => 1 + F.seq.a (S.index (R.shape.index n)))
    (fun n => ((M n).observation (i n)).b) (fun n => ((M n).observation (i n)).a)
    (fun n => F.seq.precision_pos (S.index (R.shape.index n)))
    ((F.seq.precision_tendsto.comp S.index_strict.tendsto_atTop).comp
      R.shape.index_strict.tendsto_atTop)
    ((S.duration_at_dyadic_tendsto q).comp R.shape.index_strict.tendsto_atTop)
    (R.shape.b_tendsto q) (R.shape.a_tendsto q) _ G hsat
  intro n
  exact ⟨((M n).observation (i n)).bounds.1,
    ((M n).observation (i n)).bounds.2.1, ((M n).observation (i n)).bounds.2.2,
    by linarith only [F.seq.aspect_le (S.index (R.shape.index n))]⟩

theorem time_lower (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) : β * u / 2 ≤ R.time u := by
  obtain ⟨q, _, hq⟩ := dyadic_lower_approximation hu.1 hu.2
  have hl := ((hq.const_mul β).div_const 2)
  have hr := R.time_lipschitz.continuous.continuousAt.tendsto.comp hq
  exact le_of_tendsto_of_tendsto hl hr (Eventually.of_forall fun n => R.time_lower_dyadic (q n))

end DyadicShapeTimeLimits

namespace ScalarShapePath

variable {γ β m : ℝ} {F : CriticalInput γ β m} {S : CriticalDyadicMeshes F}
  {R : DyadicShapeTimeLimits S} (P : ScalarShapePath R.shape)

theorem aspect_lower
    (Hbelow : ∀ E : ℝ, 0 ≤ E → E < m →
      ∃ δ : ℝ, 0 < δ ∧ FiniteBound γ (β - δ) E)
    (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) : m * u ≤ P.a u - P.b u := by
  obtain ⟨q, hq, hlim⟩ := dyadic_lower_approximation hu.1 hu.2
  have hh := le_of_tendsto_of_tendsto (hlim.const_mul (m + 1)) tendsto_const_nhds
    (Eventually.of_forall fun n => show (m + 1) * dyadicIndexTime (q n) ≤
      P.a u + u - P.b u from by
      have hb := P.b_antitone (hq n).le
      have ha := P.a_time_monotone (hq n).le
      dsimp only at ha
      rw [P.b_dyadic] at hb
      rw [P.a_dyadic] at ha
      nlinarith only [hb, ha, R.aspect_lower_dyadic Hbelow (q n)])
  nlinarith only [hh]

end ScalarShapePath

end Submission.Obl.br3_selected_profile_affine_block_laws
