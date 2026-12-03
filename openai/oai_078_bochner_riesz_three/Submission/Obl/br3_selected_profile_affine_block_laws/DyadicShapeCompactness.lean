/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/DyadicShapeCompactness.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/DyadicShapeCompactness.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.CriticalDyadicMeshes
import Submission.Lib.BR3Homogenization.ProfileSelection

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology Set
open Submission.Lib.BR3RateModel Submission.Lib.BR3DepthProfiles
open scoped FiniteApertureMesh

abbrev DyadicTimeIndex := Σ r : ℕ, Fin (dyadicMenuSize r + 1)

noncomputable def dyadicIndexTime (q : DyadicTimeIndex) : ℝ := dyadicMenuTime q.1 q.2

def dyadicObservationIndex (q : DyadicTimeIndex) (n : ℕ) : Fin (dyadicMenuSize n + 1) :=
  if h : q.1 ≤ n then dyadicMenuEmbed h q.2 else Fin.last (dyadicMenuSize n)

theorem dyadicObservationTime_exact (q : DyadicTimeIndex) (n : ℕ) (hn : q.1 ≤ n) :
    dyadicMenuTime n (dyadicObservationIndex q n) = dyadicIndexTime q := by
  simp only [dyadicObservationIndex, dite_eq_left hn, dyadicMenuTime_embed, dyadicIndexTime]

theorem roundedClockStages_order_of_duration_lt {k : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (u : Fin (k + 1) → ℝ)
    {i j : Fin (k + 1)} (hij : i < j)
    (ht : stageDuration ρ (roundedClockStages ρ u i) <
      stageDuration ρ (roundedClockStages ρ u j)) :
    StageLT (roundedClockStages ρ u i) (roundedClockStages ρ u j) := by
  classical
  have hi : i ≠ Fin.last k := by
    intro heq
    exact not_lt_of_ge (Fin.le_last j) (heq ▸ hij)
  by_cases hj : j = Fin.last k
  · simp only [roundedClockStages, hi, hj, ite_false, ite_true, StageLT]
  · simp only [roundedClockStages, hi, hj, ite_false, StageLT]
    by_contra! hle
    have hdepth : dyadicTimeDepth ρ (dyadicTimeLevel ρ (u j)) ≤
        dyadicTimeDepth ρ (dyadicTimeLevel ρ (u i)) := by
      unfold dyadicTimeDepth
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (Real.log_nonneg (by norm_num)))
        (Real.log_pos ((one_lt_div hρ).mpr hρ1)).le
    simp only [roundedClockStages, hi, hj, ite_false, stageDuration] at ht
    exact not_lt_of_ge hdepth ht

theorem dyadicObservationTime_tendsto (q : DyadicTimeIndex) :
    Tendsto (fun n => dyadicMenuTime n (dyadicObservationIndex q n)) atTop (𝓝 (dyadicIndexTime q)) := by
  have heq : (fun n => dyadicMenuTime n (dyadicObservationIndex q n)) =ᶠ[atTop]
      (fun _ => dyadicIndexTime q) := by
    filter_upwards [eventually_ge_atTop q.1] with n hn
    exact dyadicObservationTime_exact q n hn
  exact tendsto_const_nhds.congr' heq.symm

namespace CriticalDyadicMeshes

variable {γ β m : ℝ} {F : CriticalInput γ β m} (S : CriticalDyadicMeshes F)

noncomputable def bSample (n : ℕ) (q : DyadicTimeIndex) : ℝ :=
  ((S.mesh n).observation (dyadicObservationIndex q n)).b

noncomputable def aSample (n : ℕ) (q : DyadicTimeIndex) : ℝ :=
  ((S.mesh n).observation (dyadicObservationIndex q n)).a

theorem shapeSample_bounds (n : ℕ) (q : DyadicTimeIndex) :
    S.bSample n q ∈ Icc 0 (1 + m) ∧ S.aSample n q ∈ Icc 0 (1 + m) ∧
      S.bSample n q ≤ S.aSample n q := by
  let O := (S.mesh n).observation (dyadicObservationIndex q n)
  have ht := (S.mesh n).time_range (dyadicObservationIndex q n)
  have hL := F.seq.aspect_le (S.index n)
  change O.b ∈ Icc 0 (1 + m) ∧ O.a ∈ Icc 0 (1 + m) ∧ O.b ≤ O.a
  refine ⟨⟨O.bounds.1, ?_⟩, ⟨O.bounds.1.trans O.bounds.2.1, ?_⟩, O.bounds.2.1⟩
  · linarith only [O.bounds.2.1, O.bounds.2.2, ht.1, hL]
  · linarith only [O.bounds.2.2, ht.1, hL]

theorem score_at_dyadic_tendsto (q : DyadicTimeIndex) :
    Tendsto (fun n => ((S.mesh n).observation (dyadicObservationIndex q n)).score γ)
      atTop (𝓝 (F.τ + β * dyadicIndexTime q)) :=
  S.score_tendsto (dyadicObservationIndex q) (dyadicObservationTime_tendsto q)

theorem duration_at_dyadic_tendsto (q : DyadicTimeIndex) :
    Tendsto (fun n => stageDuration (F.seq.ρ (S.index n))
      (roundedClockStages (F.seq.ρ (S.index n)) (dyadicMenuTime n) (dyadicObservationIndex q n)))
      atTop (𝓝 (dyadicIndexTime q)) :=
  S.duration_tendsto (dyadicObservationIndex q) (dyadicObservationTime_tendsto q)

end CriticalDyadicMeshes

/-- A common convergent subsequence of both shape coordinates at all
dyadic times, still attached to the same actual finite mesh sequence. -/
structure DyadicShapeLimits {γ β m : ℝ} {F : CriticalInput γ β m} (S : CriticalDyadicMeshes F) where
  index : ℕ → ℕ
  index_strict : StrictMono index
  b : DyadicTimeIndex → ℝ
  a : DyadicTimeIndex → ℝ
  bounds : ∀ q, b q ∈ Icc 0 (1 + m) ∧ a q ∈ Icc 0 (1 + m) ∧ b q ≤ a q
  b_tendsto : ∀ q, Tendsto (fun n => S.bSample (index n) q) atTop (𝓝 (b q))
  a_tendsto : ∀ q, Tendsto (fun n => S.aSample (index n) q) atTop (𝓝 (a q))

theorem exists_dyadic_shape_limits {γ β m : ℝ} {F : CriticalInput γ β m}
    (S : CriticalDyadicMeshes F) : Nonempty (DyadicShapeLimits S) := by
  classical
  let center : ℕ → ℕ → ℝ := fun n code =>
    match Encodable.decode (α := DyadicTimeIndex × Bool) code with
    | none => 0
    | some (q, false) => S.bSample n q
    | some (q, true) => S.aSample n q
  have hm : 0 ≤ m := (F.seq.aspect_pos 0).le.trans (F.seq.aspect_le 0)
  have hcenter (n code : ℕ) : center n code ∈ Icc 0 (1 + m) := by
    dsimp only [center]
    split
    · exact ⟨le_rfl, by linarith only [hm]⟩
    · exact (S.shapeSample_bounds n _).1
    · exact (S.shapeSample_bounds n _).2.1
  obtain ⟨d, hd, φ, hφ, hlim⟩ :=
    Submission.Lib.BR3Homogenization.ProfileSelection.exists_profile_subsequence
      center (fun _ => 1 + m) hcenter
  let b := fun q : DyadicTimeIndex => d (Encodable.encode (q, false))
  let a := fun q : DyadicTimeIndex => d (Encodable.encode (q, true))
  have hb (q : DyadicTimeIndex) : Tendsto (fun n => S.bSample (φ n) q) atTop (𝓝 (b q)) := by
    simpa only [center, Encodable.encodek] using hlim (Encodable.encode (q, false))
  have ha (q : DyadicTimeIndex) : Tendsto (fun n => S.aSample (φ n) q) atTop (𝓝 (a q)) := by
    simpa only [center, Encodable.encodek] using hlim (Encodable.encode (q, true))
  refine ⟨⟨φ, hφ, b, a, ?_, hb, ha⟩⟩
  intro q
  exact ⟨hd _, hd _, le_of_tendsto_of_tendsto (hb q) (ha q)
    (Eventually.of_forall fun n => (S.shapeSample_bounds (φ n) q).2.2)⟩

namespace DyadicShapeLimits

variable {γ β m : ℝ} {F : CriticalInput γ β m} {S : CriticalDyadicMeshes F}
  (R : DyadicShapeLimits S)

theorem equal_time {q t : DyadicTimeIndex} (hqt : dyadicIndexTime q = dyadicIndexTime t) :
    R.b q = R.b t ∧ R.a q = R.a t := by
  have heq : ∀ᶠ n in atTop, dyadicObservationIndex q n = dyadicObservationIndex t n := by
    filter_upwards [eventually_ge_atTop (max q.1 t.1)] with n hn
    apply (dyadicMenuTime_strictMono n).injective
    exact (dyadicObservationTime_exact q n ((le_max_left _ _).trans hn)).trans
      (hqt.trans (dyadicObservationTime_exact t n ((le_max_right _ _).trans hn)).symm)
  have hev := R.index_strict.tendsto_atTop.eventually heq
  have hb : (fun n => S.bSample (R.index n) q) =ᶠ[atTop]
      (fun n => S.bSample (R.index n) t) := by
    filter_upwards [hev] with n hn
    exact congrArg (fun i => ((S.mesh (R.index n)).observation i).b) hn
  have ha : (fun n => S.aSample (R.index n) q) =ᶠ[atTop]
      (fun n => S.aSample (R.index n) t) := by
    filter_upwards [hev] with n hn
    exact congrArg (fun i => ((S.mesh (R.index n)).observation i).a) hn
  exact ⟨tendsto_nhds_unique ((R.b_tendsto q).congr' hb) (R.b_tendsto t),
    tendsto_nhds_unique ((R.a_tendsto q).congr' ha) (R.a_tendsto t)⟩

theorem nesting_strict {q t : DyadicTimeIndex} (hqt : dyadicIndexTime q < dyadicIndexTime t) :
    R.b t ≤ R.b q ∧ R.a q + dyadicIndexTime q ≤ R.a t + dyadicIndexTime t := by
  let tq := fun n => stageDuration (F.seq.ρ (S.index n))
    (roundedClockStages (F.seq.ρ (S.index n)) (dyadicMenuTime n) (dyadicObservationIndex q n))
  let tt := fun n => stageDuration (F.seq.ρ (S.index n))
    (roundedClockStages (F.seq.ρ (S.index n)) (dyadicMenuTime n) (dyadicObservationIndex t n))
  have htime : ∀ᶠ n in atTop, tq n < tt n := by
    have hh := (S.duration_at_dyadic_tendsto t).sub (S.duration_at_dyadic_tendsto q)
    have hp := hh.eventually (lt_mem_nhds (sub_pos.mpr hqt))
    filter_upwards [hp] with n hn
    exact sub_pos.mp hn
  have hnest : ∀ᶠ n in atTop, S.bSample n t ≤ S.bSample n q ∧
      S.aSample n q + tq n ≤ S.aSample n t + tt n := by
    filter_upwards [htime, eventually_ge_atTop (max q.1 t.1)] with n hn hlarge
    have hu : dyadicMenuTime n (dyadicObservationIndex q n) <
        dyadicMenuTime n (dyadicObservationIndex t n) := by
      rw [dyadicObservationTime_exact q n ((le_max_left _ _).trans hlarge),
        dyadicObservationTime_exact t n ((le_max_right _ _).trans hlarge)]
      exact hqt
    have hi := (dyadicMenuTime_strictMono n).lt_iff_lt.mp hu
    have hs := roundedClockStages_order_of_duration_lt (F.seq.precision_pos (S.index n))
      (F.seq.precision_lt_one (S.index n)) (dyadicMenuTime n) hi hn
    exact (S.mesh n).nesting _ _ hs
  have hev := R.index_strict.tendsto_atTop.eventually hnest
  constructor
  · exact le_of_tendsto_of_tendsto (R.b_tendsto t) (R.b_tendsto q) (hev.mono fun _ h => h.1)
  · exact le_of_tendsto_of_tendsto
      ((R.a_tendsto q).add ((S.duration_at_dyadic_tendsto q).comp R.index_strict.tendsto_atTop))
      ((R.a_tendsto t).add ((S.duration_at_dyadic_tendsto t).comp R.index_strict.tendsto_atTop))
      (hev.mono fun _ h => h.2)

theorem nesting {q t : DyadicTimeIndex} (hqt : dyadicIndexTime q ≤ dyadicIndexTime t) :
    R.b t ≤ R.b q ∧ R.a q + dyadicIndexTime q ≤ R.a t + dyadicIndexTime t := by
  rcases lt_or_eq_of_le hqt with h | h
  · exact R.nesting_strict h
  · obtain ⟨hb, ha⟩ := R.equal_time h
    exact ⟨hb.symm.le, by rw [ha, h]⟩

end DyadicShapeLimits

end Submission.Obl.br3_selected_profile_affine_block_laws
