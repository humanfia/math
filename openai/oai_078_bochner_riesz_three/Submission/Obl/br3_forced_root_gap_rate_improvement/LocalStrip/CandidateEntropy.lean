import Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip.FineStripEntropy
import Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip.QueryLists
import Submission.Obl.br3_forced_root_gap_rate_improvement.SampleCandidates

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip

open scoped BigOperators Classical
open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information

/-- Revealing a candidate query and then its fine observation costs the
query entropy plus the fine entropy with its endpoint aperture. -/
theorem conditional_fine_query_split {Ω X Q T D : Type*}
    [MeasurableSpace Ω] [Fintype X] [Fintype Q] [Fintype T] [Fintype D]
    [MeasurableSpace X] [MeasurableSpace Q] [MeasurableSpace T] [MeasurableSpace D]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Q]
    [MeasurableSingletonClass T] [MeasurableSingletonClass D]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Ω → X) (query : Ω → Q) (atom : Ω → T) (ap : Ω → D)
    (hx : Measurable x) (hq : Measurable query) (ht : Measurable atom) (hd : Measurable ap) :
    conditional μ x (fun ω => (atom ω, ap ω)) ≤
      conditional μ query (fun ω => (ap ω, atom ω)) +
      conditional μ x (fun ω => (query ω, ap ω)) := by
  have htri := conditional_triangle μ hx hq (ht.prodMk hd)
  have hmono := conditional_monotone μ hx ht (hq.prodMk hd)
  have hperm := conditional_comp_injective μ hx (hq.prodMk (ht.prodMk hd))
    (fun z : Q × T × D => (z.2.1, z.1, z.2.2)) (by
      intro a b he
      simp only [Prod.mk.injEq] at he
      exact Prod.ext he.2.1 (Prod.ext he.1 he.2.2))
  change conditional μ x (fun ω => (atom ω, query ω, ap ω)) =
    conditional μ x (fun ω => (query ω, atom ω, ap ω)) at hperm
  rw [hperm] at hmono
  have hswap := conditional_comp_injective μ hq (hd.prodMk ht) Prod.swap Prod.swap_injective
  change conditional μ query (fun ω => (atom ω, ap ω)) =
    conditional μ query (fun ω => (ap ω, atom ω)) at hswap
  rw [hswap] at htri
  linarith

/-- On the ACTUAL uniform candidate extension, a source atom and the
native time box determine the current candidate query with its literal
finite tail-distance cost. All old stochastic labels remain present. -/
theorem candidate_query_entropy {S : PacketSystem} {k : ℕ} {D : Fin k → Aperture}
    {Ω C : Type*} [Fintype Ω] [Fintype C]
    [MeasurableSpace Ω] [MeasurableSpace C]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass C]
    (hρ : 0 < S.ρ0) (width : ℝ) (j : Fin 16) (off : Fin 4 → ℝ)
    (N : FiniteMenu (query S width j off))
    (p : ExtendedLaw S D Ω) (F : Finset (Fin S.n)) (Rc : ℝ)
    (hne : ∀ ω, 0 < p.probability ω →
      (candidates S width j off Rc F (query S width j off (p.site ω))).Nonempty)
    (clock : Ω → C) (box : C → ℤ)
    (hclock : ∀ ω, 0 < p.probability ω → box (clock ω) = S.box (S.c (p.site ω)))
    (n : ℕ) (hn : (Rc + S.ρ0) / S.ρ0 + 1 ≤ n) :
    let pc := p.candidateExtension (fun ω => query S width j off (p.site ω))
      (candidates S width j off Rc F) hne
    conditional (tableMeasure pc.probability) (fun z => N.index (p.site z.1))
      (fun z => (clock z.1, z.2)) ≤ 2 * Real.log (2 * n + 1 : ℕ) := by
  intro pc
  apply encoded_query_entropy hρ width j off N pc.probability pc.nonneg pc.total
    (fun z => p.site z.1) Prod.snd (fun z => clock z.1) box ?_ F ?_ n hn
  · intro z hz
    exact hclock z.1 (p.candidateExtension_support _ _ hne hz).1
  · intro z hz
    exact (p.candidateExtension_support _ _ hne hz).2

/-- The actual fine strip label is predicted from a uniformly sampled
candidate and the physical endpoint aperture. Every grid, source membership,
normal and finite-list entropy effect is derived on the complete current law. -/
theorem candidate_fine_strip_entropy
    {S : PacketSystem} {B : ClassBounds} (hS : S.InClass B)
    {h η Cp : ℝ} (hh : 0 ≤ h) (hη : 0 ≤ η) (hCp : 0 ≤ Cp) (ht : S.t = 2 * h)
    (width : ℝ) (j : Fin 16) (off : Fin 4 → ℝ)
    (normals : (Fin 4 → ℤ) → ℂ) (hnormals : ∀ q, ‖normals q‖ = 1)
    (origin : Query → Fin 2 → ℝ)
    (N : FiniteMenu (query S width j off))
    (M : FiniteMenu (fineStripKey S width j off
      (fun q => complexRealFrame (normals q) (hnormals q)) origin))
    {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (p : ExtendedLaw S D Ω)
    (F : Finset (Fin S.n)) (Rc : ℝ)
    (hne : ∀ ω, 0 < p.probability ω →
      (candidates S width j off Rc F (query S width j off (p.site ω))).Nonempty)
    (hshape : ∀ ω, 0 < p.probability ω → (S.HP - S.t) / 2 - η ≤ (D (p.label ω)).a)
    (halign : ∀ ω, 0 < p.probability ω →
      |(apertureFrame (D (p.label ω)) / normals (query S width j off (p.site ω)).1).im| ≤
        Cp * S.ε ^ (4 * h))
    (n : ℕ) (hn : (Rc + S.ρ0) / S.ρ0 + 1 ≤ n) :
    let pc := p.candidateExtension (fun ω => query S width j off (p.site ω))
      (candidates S width j off Rc F) hne
    conditional (tableMeasure pc.probability) (fun z => M.index (p.site z.1))
      (fun z => (z.2, p.label z.1)) ≤
      2 * Real.log (2 * n + 1 : ℕ) + 2 * (η * S.ℓ + Real.log (9 + 4 * Cp)) := by
  intro pc
  have hpc : IsProbabilityMeasure (tableMeasure pc.probability) :=
    tableMeasure_probability pc.probability pc.nonneg pc.total
  have hQ := candidate_query_entropy
    (Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_pos hS)
    width j off N p F Rc hne p.label (fun a => (D a).k)
    (fun ω hω => (p.support ω hω).2.1.1.symm) n hn
  have hZ := fine_strip_entropy_given_query_aperture hS hh hη hCp ht width j off
    normals hnormals origin N M pc
    (fun z hz => hshape z.1 (p.candidateExtension_support _ _ hne hz).1)
    (fun z hz => halign z.1 (p.candidateExtension_support _ _ hne hz).1)
  have hsplit := conditional_fine_query_split (tableMeasure pc.probability)
    (fun z => M.index (p.site z.1)) (fun z => N.index (p.site z.1)) Prod.snd
    (fun z => p.label z.1) Measurable.of_discrete Measurable.of_discrete
    Measurable.of_discrete Measurable.of_discrete
  exact hsplit.trans (add_le_add hQ hZ)

end Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip
