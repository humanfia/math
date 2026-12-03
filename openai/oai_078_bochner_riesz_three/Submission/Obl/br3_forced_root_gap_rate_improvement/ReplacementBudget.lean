import Submission.Obl.br3_forced_root_gap_rate_improvement.IsotropicReplacement
import Submission.Lib.BR3PacketCut.ApertureReplacement

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information

namespace ExtendedLaw

variable {S : PacketSystem} {k : ℕ} {D : Fin k → Aperture}
  {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- The mean weight of the actual occupied aperture, without adjoining any
auxiliary sample label to the physical aperture alphabet. -/
noncomputable def meanWeight (p : ExtendedLaw S D Ω) (γ : ℝ) : ℝ :=
  ∑ ω, p.probability ω * apWeight γ (D (p.label ω)).b (D (p.label ω)).a

/-- A comparison of physical scores on the same observation law gives the
exact replacement-entropy inequality. -/
theorem replacement_entropy_of_score_bound (p : ExtendedLaw S D Ω)
    {k' : ℕ} {D' : Fin k' → Aperture} (q : ExtendedLaw S D' Ω)
    (hprob : q.probability = p.probability) (hsite : q.site = p.site)
    {γ β K err : ℝ} (hℓ : 0 < S.ℓ)
    (hupper : q.score γ ≤ (K + β * S.t + err) * S.ℓ) :
    conditional (tableMeasure p.probability) p.site q.label -
        conditional (tableMeasure p.probability) p.site p.label +
        S.ℓ * (q.meanWeight γ - p.meanWeight γ) ≤
      2 * ((p.toTest K).deficit γ β + err) * S.ℓ := by
  have hp := p.score_eq γ
  have hq := q.score_eq γ
  change p.score γ = _ + _ + _ + (S.ℓ / 2) * p.meanWeight γ at hp
  change q.score γ = _ + _ + _ + (S.ℓ / 2) * q.meanWeight γ at hq
  rw [hprob, hsite] at hq
  have hd : (p.toTest K).deficit γ β * S.ℓ =
      (K + β * S.t) * S.ℓ - p.score γ := by
    change (K + β * S.t - p.score γ / S.ℓ) * S.ℓ = _
    field_simp [hℓ.ne']
  linarith

/-- A single growth threshold controls every literal isotropic replacement
of every full finite sample extension. -/
theorem isotropic_replacement_entropy_le {γ β : ℝ} (hG : PacketGrowth γ β)
    {B : ClassBounds} (hB : B.Valid) {ν : ℝ} (hν : 0 < ν) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (S : PacketSystem), S.InClass B → S.ε < ε₀ →
      ∀ K : ℝ, S.RootBoundedS γ K →
      ∀ (k : ℕ) (D : Fin k → Aperture) (Ω : Type) [Fintype Ω]
        [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (p : ExtendedLaw S D Ω)
        (r : ℝ) (M : IsotropicMenu S r) (hr : 0 ≤ r) (hrmax : r ≤ (S.HP - S.t) / 2),
      conditional (tableMeasure p.probability) p.site (fun ω => M.index (p.site ω)) -
          conditional (tableMeasure p.probability) p.site p.label +
          S.ℓ * (2 * r - p.meanWeight γ) ≤
        2 * ((p.toTest K).deficit γ β + ν * S.t) * S.ℓ := by
  obtain ⟨ε₀, hε₀, hupper⟩ := hG B hB ν hν
  refine ⟨ε₀, hε₀, ?_⟩
  intro S hS hε K hK k D Ω _ _ _ p r M hr hrmax
  let q := p.replaceIsotropic M hS.1 hr hrmax
  have hq : q.score γ ≤ (K + β * S.t + ν * S.t) * S.ℓ := by
    have heq : (K + β * S.t + ν * S.t) * S.ℓ = (K + (β + ν) * S.t) * S.ℓ := by ring
    rw [heq]
    exact hupper S hS hε K hK M.count q.physicalTable M.apertures q.physical_endpointLaw
  have hw : q.meanWeight γ = 2 * r := by
    change (∑ ω, p.probability ω * apWeight γ r r) = _
    have hweight : apWeight γ r r = 2 * r := by unfold apWeight; ring
    rw [hweight, ← Finset.sum_mul, p.total, one_mul]
  have h := p.replacement_entropy_of_score_bound q rfl rfl (PacketSystem.logPrecision_pos hS) hq
  rwa [hw] at h

/-- Uniformly controlled replacement losses force the coarse entropy on
the very same current physical marginal. Geometric reconstruction lists
are left as their exact conditional entropies. -/
theorem coarse_entropy_of_isotropic_replacement (p : ExtendedLaw S D Ω)
    {P : Type*} [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P]
    (coarse : Ω → P) {r γ error : ℝ} (M : IsotropicMenu S r)
    (hreplace : conditional (tableMeasure p.probability) p.site
        (fun ω => M.index (p.site ω)) - conditional (tableMeasure p.probability) p.site p.label +
        S.ℓ * (2 * r - p.meanWeight γ) ≤ 2 * error) :
    S.ℓ * (2 * r - p.meanWeight γ) - 2 * error -
        conditional (tableMeasure p.probability) p.site coarse ≤
      conditional (tableMeasure p.probability) coarse p.label := by
  letI := tableMeasure_probability p.probability p.nonneg p.total
  exact Submission.Lib.BR3PacketCut.coarse_entropy_of_aperture_replacement
    (tableMeasure p.probability) (measurable_of_finite _) (measurable_of_finite _)
    (measurable_of_finite _) (measurable_of_finite _) hreplace

/-- The small isotropic replacement bounds current-law information, with
all three geometric list costs explicitly visible. -/
theorem coarse_information_of_isotropic_replacement (p : ExtendedLaw S D Ω)
    {P B : Type*} [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (coarse : Ω → P) (base : Ω → B) {r γ error : ℝ} (M : IsotropicMenu S r)
    (hreplace : conditional (tableMeasure p.probability) p.site
        (fun ω => M.index (p.site ω)) - conditional (tableMeasure p.probability) p.site p.label +
        S.ℓ * (2 * r - p.meanWeight γ) ≤ 2 * error) :
    information (tableMeasure p.probability) coarse p.label base ≤
      S.ℓ * (p.meanWeight γ - 2 * r) + 2 * error +
        conditional (tableMeasure p.probability) (fun ω => M.index (p.site ω)) base +
        conditional (tableMeasure p.probability) base p.label +
        conditional (tableMeasure p.probability) coarse (fun ω => (p.site ω, base ω)) := by
  letI := tableMeasure_probability p.probability p.nonneg p.total
  apply Submission.Lib.BR3PacketCut.coarse_information_of_aperture_replacement
    (tableMeasure p.probability) (measurable_of_finite _) (measurable_of_finite _)
    (measurable_of_finite _) (measurable_of_finite _) (measurable_of_finite _)
  linarith

end ExtendedLaw

end Submission.Obl.br3_forced_root_gap_rate_improvement
