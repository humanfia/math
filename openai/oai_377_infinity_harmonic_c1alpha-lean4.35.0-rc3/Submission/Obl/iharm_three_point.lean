import Mathlib
import ChallengeDeps
import Submission.Lib.IHarmBasic
import Submission.Obl.iharm_three_point_localization
import Submission.Obl.iharm_three_point_second_variation
set_option linter.unusedVariables false

/-!
# `Submission.iharm_three_point`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.iharm_three_point`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/iharm_three_point/`
belong to this obligation.
-/

theorem Submission.iharm_three_point : (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (N : ℕ) (U : Fin N → Set V) (g : Fin N → V → ℝ) (ξ : Fin N → (V →L[ℝ] ℝ) → V) (Ψ : (Fin N → V) → ℝ) (zh : Fin N → V) (c : Fin N → ℝ), (∀ j, IsOpen (U j)) → (∀ j, ContinuousOn (g j) (U j)) → (∀ j, Continuous (ξ j)) → (∀ j, ∀ z ∈ U j, ∀ φ : V → ℝ, ContDiffAt ℝ 2 φ z → φ z = g j z → (∀ᶠ y in nhds z, g j y ≤ φ y) → 0 ≤ fderiv ℝ (fderiv ℝ φ) z (ξ j (fderiv ℝ φ z)) (ξ j (fderiv ℝ φ z))) → (∀ j, zh j ∈ U j) → ContDiffAt ℝ 2 Ψ zh → (∀ᶠ z in nhds zh, Finset.univ.sum (fun j => g j (z j)) - Ψ z ≤ Finset.univ.sum (fun j => g j (zh j)) - Ψ zh) → 0 ≤ fderiv ℝ (fderiv ℝ Ψ) zh (fun j => c j • ξ j (fderiv ℝ (fun y => Ψ (Function.update zh j y)) (zh j))) (fun j => c j • ξ j (fderiv ℝ (fun y => Ψ (Function.update zh j y)) (zh j)))) → ∀ (n : ℕ) (L δ : ℝ), 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∀ (U : EuclideanSpace ℝ (Fin n) → ℝ) (P : EuclideanSpace ℝ (Fin n)) (a : ℝ), IsInfinityHarmonic (Metric.ball 0 1) U → (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, |U x - U y| ≤ L * ‖x - y‖) → (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, |U x - inner ℝ P x - a| ≤ ε) → ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4), ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4), |U x + U y - 2 * U ((1 / 2 : ℝ) • (x + y))| ≤ δ * ‖x - y‖ := by
  intro SR n L δ hδ
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨C, hC, B, hB, hBlower, hloc⟩ :=
    Submission.iharm_three_point_localization E L δ hδ
  obtain ⟨ρ, hρ, hcalc⟩ :=
    Submission.iharm_three_point_second_variation E δ C hδ hC B hB hBlower
  obtain ⟨ε, hε, hcontact⟩ := hloc ρ hρ
  refine ⟨ε, hε, ?_⟩
  have hpositive : ∀ (U : E → ℝ) (P : E) (a : ℝ),
      IsInfinityHarmonic (Metric.ball 0 1) U →
      (∀ x ∈ Metric.ball (0 : E) 1, ∀ y ∈ Metric.ball (0 : E) 1,
        |U x - U y| ≤ L * ‖x - y‖) →
      (∀ x ∈ Metric.ball (0 : E) 1, |U x - inner ℝ P x - a| ≤ ε) →
      ∀ x ∈ Metric.ball (0 : E) (1 / 4),
      ∀ y ∈ Metric.ball (0 : E) (1 / 4),
      U x + U y - 2 * U ((1 / 2 : ℝ) • (x + y)) ≤ δ * ‖x - y‖ := by
    intro U P a hU hLip hflat x hx y hy
    by_contra hviolate
    have hstrict := lt_of_not_ge hviolate
    let Ψ : (Fin 3 → E) → ℝ := fun v =>
      inner ℝ P (v 0) + inner ℝ P (v 1) - 2 * inner ℝ P (v 2) +
        (B ((1 / 2 : ℝ) • (v 0 + v 1)) *
          (‖v 0 - v 1‖ - ‖v 0 - v 1‖ * Real.sqrt ‖v 0 - v 1‖ / 8) +
          ‖v 2 - (1 / 2 : ℝ) • (v 0 + v 1)‖ ^ 2 / ‖v 0 - v 1‖ ^ 2)
    obtain ⟨zh, hzh, hP, hc, hr, hrρ, hh, hmax⟩ :=
      hcontact U P a Ψ rfl hU.1 hLip hflat x hx y hy hstrict
    obtain ⟨hΨ, hnegative⟩ := hcalc P zh Ψ rfl hP hc hr hrρ hh
    let g : Fin 3 → E → ℝ := ![U, U, fun z => -2 * U z]
    let ξ : Fin 3 → (E →L[ℝ] ℝ) → E :=
      fun _ => (InnerProductSpace.toDual ℝ E).symm
    let coeff : Fin 3 → ℝ := fun j => if j = 2 then -1 / 2 else 1
    have hg : ∀ j, IsInfinityHarmonic (Metric.ball 0 1) (g j) := by
      intro j
      fin_cases j
      · exact hU
      · exact hU
      · have hscaled := Submission.Lib.IHarmBasic.infinityHarmonic_smul_add hU (-2) 0
        simpa [g] using hscaled
    have hsum (v : Fin 3 → E) :
        Finset.univ.sum (fun j => g j (v j)) = U (v 0) + U (v 1) - 2 * U (v 2) := by
      simp [Fin.sum_univ_succ, g]
      ring
    have hSR := SR E 3 (fun _ => Metric.ball 0 1) g ξ Ψ zh coeff
      (fun _ => Metric.isOpen_ball)
      (fun j => (hg j).1)
      (fun _ => (InnerProductSpace.toDual ℝ E).symm.continuous)
      (by
        intro j z hz φ hφ htouch hupper
        exact ((hg j).2 z hz φ hφ htouch).1 hupper)
      hzh hΨ (by simpa only [hsum] using (show ∀ᶠ v in nhds zh,
        U (v 0) + U (v 1) - 2 * U (v 2) - Ψ v ≤
          U (zh 0) + U (zh 1) - 2 * U (zh 2) - Ψ zh from hmax))
    exact (not_lt_of_ge hSR) hnegative
  intro U P a hU hLip hflat x hx y hy
  apply abs_le.mpr
  constructor
  · have hnegLip : ∀ z ∈ Metric.ball (0 : E) 1, ∀ w ∈ Metric.ball (0 : E) 1,
        |(-U z) - (-U w)| ≤ L * ‖z - w‖ := by
      intro z hz w hw
      simpa only [neg_sub_neg, abs_sub_comm] using hLip z hz w hw
    have hnegflat : ∀ z ∈ Metric.ball (0 : E) 1,
        |(-U z) - inner ℝ (-P) z - (-a)| ≤ ε := by
      intro z hz
      convert hflat z hz using 1
      rw [inner_neg_left]
      rw [show -U z - -inner ℝ P z - -a = -(U z - inner ℝ P z - a) by ring,
        abs_neg]
    have h := hpositive (fun z => -U z) (-P) (-a)
      (Submission.Lib.IHarmBasic.infinityHarmonic_neg hU) hnegLip hnegflat x hx y hy
    linarith
  · exact hpositive U P a hU hLip hflat x hx y hy
