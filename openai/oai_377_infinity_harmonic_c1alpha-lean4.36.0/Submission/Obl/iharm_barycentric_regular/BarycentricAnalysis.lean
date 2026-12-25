import Submission.Obl.iharm_barycentric_regular.BarycentricAttainment
import Submission.Obl.iharm_barycentric_regular.DualCutoffs

/-!
Written on o011 branch x0029 for this child of Proposition 5.4.
 Dual value formulas and continuity with parameters. -/

open scoped BigOperators Topology
open Set Filter

namespace Submission.Obl.iharm_barycentric_regular

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

noncomputable def dualValue (g : E → ℝ) (x : E) : ℝ :=
  sInf (Set.range (dualEnvelope g x))

lemma dualValue_eq_of_minimizer {g : E → ℝ} {x p : E}
    (hmin : ∀ q, dualEnvelope g x p ≤ dualEnvelope g x q) :
    dualValue g x = dualEnvelope g x p := by
  apply le_antisymm
  · exact csInf_le ⟨dualEnvelope g x p, by rintro _ ⟨q, rfl⟩; exact hmin q⟩ ⟨p, rfl⟩
  · exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨q, rfl⟩; exact hmin q)

lemma barycentricEnvelope_eq_dualValue {s : ℝ} {f : E → ℝ} (hc : Continuous f)
    (hdecay : ∃ a b : ℝ, 0 < b ∧ ∀ y, f y - ‖y‖ ^ 2 / (2 * s) ≤ a - b * ‖y‖ ^ 2)
    (x : E) :
    barycentricEnvelope s f x =
      dualValue (fun y => f y - ‖y‖ ^ 2 / (2 * s)) x + ‖x‖ ^ 2 / (2 * s) := by
  obtain ⟨p₀, n, θ, y, hpos, hsum, hmean, hext, hmajor, harg⟩ :=
    barycentricEnvelope_attainment_and_majorant hc hdecay x
  obtain ⟨a, b, hb, hbound⟩ := hdecay
  let g := fun y => f y - ‖y‖ ^ 2 / (2 * s)
  have hg : Continuous g := by fun_prop
  obtain ⟨p, hmin⟩ := dualEnvelope_exists_min hg hb hbound x
  rw [dualValue_eq_of_minimizer hmin]
  have hupper : dualEnvelope g x p₀ ≤ barycentricEnvelope s f x - ‖x‖ ^ 2 / (2 * s) := by
    exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨z, rfl⟩; exact hmajor z)
  have hlower := barycentricEnvelope_le_of_majorant f x p (dualEnvelope g x p)
    (le_dualEnvelope hg hb hbound x p)
  have hmin' := hmin p₀
  change barycentricEnvelope s f x = dualEnvelope g x p + ‖x‖ ^ 2 / (2 * s)
  linarith

lemma continuousAt_dualValue_family {D : Type*} [TopologicalSpace D]
    {G : D → E → ℝ} (hc : Continuous (Function.uncurry G)) (d₀ : D) (x₀ : E)
    (hlocal : ∃ U ∈ 𝓝 d₀, ∃ a b B : ℝ, 0 < b ∧
      ∀ d ∈ U, (∀ y, G d y ≤ a - b * ‖y‖ ^ 2) ∧
        (∀ y, ‖y‖ ≤ ‖x₀‖ + 2 → B ≤ G d y)) :
    ContinuousAt (fun q : D × E => dualValue (G q.1) q.2) (d₀, x₀) := by
  obtain ⟨U, hU, a, b, B, hb, hbounds⟩ := hlocal
  let X := ‖x₀‖ + 1
  obtain ⟨P, R, hP, hR, hXR, hrestrict⟩ := dualEnvelope_compact_minimax (E := E) a b B X hb
  let F : (D × E) → E → ℝ := fun q p =>
    sSup ((fun y => G q.1 y - inner ℝ p (y - q.2)) '' Metric.closedBall (0 : E) R)
  have hF : Continuous (Function.uncurry F) :=
    (isCompact_closedBall (0 : E) R).continuous_sSup (by fun_prop)
  let H := fun q : D × E => sInf (F q '' Metric.closedBall (0 : E) P)
  have hH : Continuous H := (isCompact_closedBall (0 : E) P).continuous_sInf hF
  have heq : (fun q : D × E => dualValue (G q.1) q.2) =ᶠ[𝓝 (d₀, x₀)] H := by
    have hU' : ∀ᶠ q : D × E in 𝓝 (d₀, x₀), q.1 ∈ U :=
      continuous_fst.continuousAt.tendsto.eventually hU
    have hx' : ∀ᶠ q : D × E in 𝓝 (d₀, x₀), q.2 ∈ Metric.ball x₀ 1 := by
      have hmem : Metric.ball x₀ 1 ∈ 𝓝 x₀ := by
        rw [Metric.mem_nhds_iff]
        exact ⟨1, by norm_num, fun y hy => hy⟩
      exact continuous_snd.continuousAt.tendsto.eventually hmem
    filter_upwards [hU', hx'] with q hqU hqx
    have hqx' : ‖q.2 - x₀‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hqx
    have hqX : ‖q.2‖ ≤ X := by
      have h := norm_add_le (q.2 - x₀) x₀
      rw [sub_add_cancel] at h
      dsimp [X]
      linarith
    have hGc : Continuous (G q.1) := hc.comp (continuous_const.prodMk continuous_id)
    obtain ⟨p, hp, hmin, hformula, _⟩ := hrestrict (G q.1) hGc (hbounds q.1 hqU).1
      (by intro y hy; apply (hbounds q.1 hqU).2 y; dsimp [X] at hy; linarith) q.2 hqX
    exact (dualValue_eq_of_minimizer hmin).trans hformula
  exact (continuousAt_congr heq).2 hH.continuousAt

end Submission.Obl.iharm_barycentric_regular
