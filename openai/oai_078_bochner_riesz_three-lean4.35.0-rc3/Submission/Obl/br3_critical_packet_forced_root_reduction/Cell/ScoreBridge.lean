import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.LogSum

/-!
# From the endpoint score to the candidate fiber expression (isotropic cut)

The observation part `H(O) + ½ H(O|D) + (3/2) 𝔼 log m_O` of an endpoint score is
bounded by the localizer entropy and the fiber expression
`H(Z|J) + ½ H(Z|D,J) + (3/2) 𝔼 log m_Z` of paper equation
(repayment-candidate-expression). Here `J` is the selected localizer (with its
tags), `Z` the fine output label (which records `J`), the original masses are
dominated by candidate masses (winner floor and candidate truncation), and `m_Z`
bounds the candidate masses summed over every site of a fiber. The only further
cost is the entropy of `J` given the aperture, bounded by a list.
-/

open MeasureTheory Finset
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3PacketScore

namespace Submission.Obl.br3_critical_packet_forced_root_reduction.Cell


variable {Ω O D J Z : Type*} [Fintype Ω] [Fintype O] [Fintype D] [Fintype J] [Fintype Z]
  [DecidableEq O] [DecidableEq D] [DecidableEq J] [DecidableEq Z]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace O] [MeasurableSingletonClass O]
  [MeasurableSpace D] [MeasurableSingletonClass D]
  [MeasurableSpace J] [MeasurableSingletonClass J]
  [MeasurableSpace Z] [MeasurableSingletonClass Z]

/-- **Score bridge** (entropy form of the localizer cost). The observation part of an endpoint score is bounded by the
localizer entropy and the candidate fiber expression. `Z` refines the localizer `J`
and is determined by `(J, O)`; candidate masses aggregated over every site of a
fiber are at most `mZ`. -/
theorem observation_part_le_fiber_expression_core (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hsum : ∑ ω, p ω = 1)
    (Os : Ω → O) (Ds : Ω → D) (Js : Ω → J) (Zs : Ω → Z)
    (jz : Z → J) (zf : J → O → Z)
    (hjz : ∀ ω, Js ω = jz (Zs ω)) (hzf : ∀ ω, Zs ω = zf (Js ω) (Os ω))
    (mass : O → ℝ) (mc : J → O → ℝ) (mZ : Z → ℝ) {Cm ηJ : ℝ}
    (hCm0 : 0 < Cm) (hmc : ∀ j o, 0 ≤ mc j o)
    (hmass : ∀ ω, 0 < p ω → 0 < mass (Os ω) ∧ mass (Os ω) ≤ Cm * mc (Js ω) (Os ω))
    (hfiber : ∀ z, ∑ o, (if zf (jz z) o = z then mc (jz z) o else 0) ≤ mZ z)
    (hJD : conditional (tableMeasure p) Js Ds ≤ ηJ) :
    let μ := tableMeasure p
    entropy μ Os + (1 / 2 : ℝ) * conditional μ Os Ds +
        (3 / 2 : ℝ) * ∑ ω, p ω * Real.log (mass (Os ω)) ≤
      entropy μ Js + conditional μ Zs Js +
        (1 / 2 : ℝ) * conditional μ Zs (fun ω => (Ds ω, Js ω)) +
        (3 / 2 : ℝ) * ∑ ω, p ω * Real.log (mZ (Zs ω)) +
        (1 / 2 : ℝ) * ηJ + (3 / 2 : ℝ) * Real.log Cm := by
  intro μ
  have hμ : IsProbabilityMeasure μ := tableMeasure_probability p hp hsum
  have mO : Measurable Os := Measurable.of_discrete
  have mD : Measurable Ds := Measurable.of_discrete
  have mJ : Measurable Js := Measurable.of_discrete
  have mZ' : Measurable Zs := Measurable.of_discrete
  -- positivity facts on the support
  have hCm : ∀ ω, 0 < p ω → 0 < Cm * mc (Js ω) (Os ω) := fun ω hω =>
    (hmass ω hω).1.trans_le (hmass ω hω).2
  have hmcpos : ∀ ω, 0 < p ω → 0 < mc (Js ω) (Os ω) := by
    intro ω hω
    have h := hCm ω hω
    rcases (hmc (Js ω) (Os ω)).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at h; exact absurd h (lt_irrefl 0)
    · exact h0
  -- (1) H(O) ≤ H(J) + H(O|J)
  have h1 : entropy μ Os ≤ entropy μ Js + conditional μ Os Js := by
    have := entropy_comp_le μ (mO.prodMk mJ) Prod.fst
    unfold conditional
    change entropy μ Os ≤ _ at this
    linarith
  -- (2) H(O|D) ≤ H(J|D) + H(O|D,J)
  have h2 : conditional μ Os Ds ≤ conditional μ Js Ds +
      conditional μ Os (fun ω => (Ds ω, Js ω)) := by
    have hc := conditional_chain μ mO mJ mD
    have hm := entropy_comp_le μ ((mO.prodMk mJ).prodMk mD)
      (fun q => (q.1.1, q.2))
    have hassoc : conditional μ Os (fun ω => (Js ω, Ds ω)) =
        conditional μ Os (fun ω => (Ds ω, Js ω)) := by
      have := conditional_comp_injective μ mO (mD.prodMk mJ) Prod.swap Prod.swap_injective
      exact this
    have hm' : entropy μ (fun ω => (Os ω, Ds ω)) ≤
        entropy μ (fun ω => ((Os ω, Js ω), Ds ω)) := hm
    have hle : conditional μ Os Ds ≤ conditional μ (fun ω => (Os ω, Js ω)) Ds := by
      unfold conditional
      linarith
    rw [hc, hassoc] at hle
    linarith
  -- (3) H(O|J) = H(Z|J) + H(O|Z)
  have hOJ : entropy μ (fun ω => (Os ω, Js ω)) = entropy μ (fun ω => (Os ω, Zs ω)) :=
    entropy_eq_of_maps μ (mO.prodMk mJ) (mO.prodMk mZ')
      (fun q => (q.1, zf q.2 q.1)) (fun q => (q.1, jz q.2))
      (fun ω => by simp [hzf ω]) (fun ω => by simp [hjz ω])
  have hZJ : entropy μ (fun ω => (Zs ω, Js ω)) = entropy μ Zs :=
    entropy_eq_of_maps μ (mZ'.prodMk mJ) mZ' (fun q => q.1) (fun z => (z, jz z))
      (fun ω => rfl) (fun ω => by simp [hjz ω])
  have h3 : conditional μ Os Js = conditional μ Zs Js + conditional μ Os Zs := by
    unfold conditional
    rw [hOJ, hZJ]
    ring
  -- (4) H(O|D,J) ≤ H(Z|D,J) + H(O|Z)
  have h4 : conditional μ Os (fun ω => (Ds ω, Js ω)) ≤
      conditional μ Zs (fun ω => (Ds ω, Js ω)) + conditional μ Os Zs := by
    have hmap : entropy μ (fun ω => (Os ω, (Ds ω, Js ω))) =
        entropy μ (fun ω => ((Os ω, Zs ω), (Ds ω, Js ω))) :=
      entropy_eq_of_maps μ (mO.prodMk (mD.prodMk mJ)) ((mO.prodMk mZ').prodMk (mD.prodMk mJ))
        (fun q => ((q.1, zf q.2.2 q.1), q.2)) (fun q => (q.1.1, q.2))
        (fun ω => by simp [hzf ω]) (fun ω => rfl)
    have hchain := conditional_chain μ mO mZ' (mD.prodMk mJ)
    have hmono := conditional_monotone μ mO (mD.prodMk mJ) mZ'
    have hswap : conditional μ Os (fun ω => (Zs ω, (Ds ω, Js ω))) =
        conditional μ Os (fun ω => ((Ds ω, Js ω), Zs ω)) := by
      have := conditional_comp_injective μ mO ((mD.prodMk mJ).prodMk mZ') Prod.swap
        Prod.swap_injective
      exact this
    have heq : conditional μ Os (fun ω => (Ds ω, Js ω)) =
        conditional μ (fun ω => (Os ω, Zs ω)) (fun ω => (Ds ω, Js ω)) := by
      unfold conditional
      rw [hmap]
    rw [heq, hchain, hswap]
    linarith
  -- (5) log-sum over the candidate fibers
  have h5 : conditional μ Os Zs + ∑ ω, p ω * Real.log (mc (Js ω) (Os ω)) ≤
      ∑ ω, p ω * Real.log (mZ (Zs ω)) := by
    have hls := conditional_add_log_le p hp hsum Os Zs
      (fun z o => if zf (jz z) o = z then mc (jz z) o else 0) mZ
      (fun z o => by split_ifs; exact hmc _ _; exact le_rfl)
      (fun ω hω => by
        show 0 < if zf (jz (Zs ω)) (Os ω) = Zs ω then mc (jz (Zs ω)) (Os ω) else 0
        rw [← hjz ω, if_pos (hzf ω).symm]
        exact hmcpos ω hω)
      hfiber
    have hval : ∀ ω, (if zf (jz (Zs ω)) (Os ω) = Zs ω then mc (jz (Zs ω)) (Os ω) else 0) =
        mc (Js ω) (Os ω) := by
      intro ω
      rw [← hjz ω, if_pos (hzf ω).symm]
    simp only [hval] at hls
    exact hls
  -- (6) the original masses
  have h6 : ∑ ω, p ω * Real.log (mass (Os ω)) ≤
      Real.log Cm + ∑ ω, p ω * Real.log (mc (Js ω) (Os ω)) := by
    have hpt : ∀ ω, p ω * Real.log (mass (Os ω)) ≤
        p ω * Real.log Cm + p ω * Real.log (mc (Js ω) (Os ω)) := by
      intro ω
      rcases (hp ω).eq_or_lt with h0 | hω
      · simp [← h0]
      · rw [← mul_add, ← Real.log_mul hCm0.ne' (hmcpos ω hω).ne']
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_log (hmass ω hω).1 (hmass ω hω).2) hω.le
    have := Finset.sum_le_sum (s := Finset.univ) fun ω _ => hpt ω
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul] at this
    exact this
  have h7 : conditional μ Js Ds ≤ ηJ := hJD
  have hOZ := conditional_nonneg μ mO mZ'
  nlinarith [h1, h2, h3, h4, h5, h6, h7]


/-- **Score bridge.** The observation part of an endpoint score is bounded by the
localizer entropy and the candidate fiber expression. `Z` refines the localizer `J`
and is determined by `(J, O)`; candidate masses aggregated over every site of a
fiber are at most `mZ`; the localizer is listed by the aperture. -/
theorem observation_part_le_fiber_expression (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hsum : ∑ ω, p ω = 1)
    (Os : Ω → O) (Ds : Ω → D) (Js : Ω → J) (Zs : Ω → Z)
    (jz : Z → J) (zf : J → O → Z)
    (hjz : ∀ ω, Js ω = jz (Zs ω)) (hzf : ∀ ω, Zs ω = zf (Js ω) (Os ω))
    (mass : O → ℝ) (mc : J → O → ℝ) (mZ : Z → ℝ) {Cm CJ : ℝ}
    (hCm0 : 0 < Cm) (hCJ0 : 0 < CJ) (hmc : ∀ j o, 0 ≤ mc j o)
    (hmass : ∀ ω, 0 < p ω → 0 < mass (Os ω) ∧ mass (Os ω) ≤ Cm * mc (Js ω) (Os ω))
    (hfiber : ∀ z, ∑ o, (if zf (jz z) o = z then mc (jz z) o else 0) ≤ mZ z)
    (Jlist : D → Finset J) (hJlist : ∀ ω, 0 < p ω → Js ω ∈ Jlist (Ds ω))
    (hJcard : ∀ d, ((Jlist d).card : ℝ) ≤ CJ) :
    let μ := tableMeasure p
    entropy μ Os + (1 / 2 : ℝ) * conditional μ Os Ds +
        (3 / 2 : ℝ) * ∑ ω, p ω * Real.log (mass (Os ω)) ≤
      entropy μ Js + conditional μ Zs Js +
        (1 / 2 : ℝ) * conditional μ Zs (fun ω => (Ds ω, Js ω)) +
        (3 / 2 : ℝ) * ∑ ω, p ω * Real.log (mZ (Zs ω)) +
        (1 / 2 : ℝ) * Real.log CJ + (3 / 2 : ℝ) * Real.log Cm := by
  have h7 : conditional (tableMeasure p) Js Ds ≤ Real.log CJ := by
    have hl := conditional_le_mean_log_lists p hp hsum Js Ds Jlist hJlist
    refine hl.trans ?_
    have hpt : ∀ ω, p ω * Real.log ((Jlist (Ds ω)).card : ℝ) ≤ p ω * Real.log CJ := by
      intro ω
      rcases (hp ω).eq_or_lt with h0 | hω
      · simp [← h0]
      · apply mul_le_mul_of_nonneg_left _ hω.le
        have hc : 0 < (Jlist (Ds ω)).card := Finset.card_pos.mpr ⟨_, hJlist ω hω⟩
        exact Real.log_le_log (by exact_mod_cast hc) (hJcard _)
    have := Finset.sum_le_sum (s := Finset.univ) fun ω _ => hpt ω
    rw [← Finset.sum_mul, hsum, one_mul] at this
    exact this
  exact observation_part_le_fiber_expression_core p hp hsum Os Ds Js Zs jz zf hjz hzf
    mass mc mZ hCm0 hmc hmass hfiber h7

end Submission.Obl.br3_critical_packet_forced_root_reduction.Cell
