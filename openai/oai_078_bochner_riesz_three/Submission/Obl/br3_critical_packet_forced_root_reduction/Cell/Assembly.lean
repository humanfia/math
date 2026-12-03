import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.ScoreBridge
import Submission.Lib.BR3PacketAssembly
import Submission.Lib.BR3PacketCredit

/-!
# Assembly of the cell (isotropic) repayment estimate

Paper, Proposition 11.4 in the isotropic case (`d = 2`), as a finite statement.
The endpoint law `p` lives on a finite sample space `Ω` with the site `O`, the
aperture label `D`, the time label `C`, the selected localizer `J`, the fine output
label `Z` (which records the candidate query `Q = rq Z` and `J`), and the incoming
labels `P₀, W₀`. The candidate extension `μ₁` adjoins an atom uniformly in the
candidate set of the query; the faithful extension `μ₂` resamples the coarsened
aperture `Ȳ` given the line cell `F` and `J`.

The physical inputs enter only through:
* the original masses dominated by candidate masses, and the candidate masses
  summed over fibers bounded by `m_Z` (score bridge);
* the aggregate and pointwise coherence bounds on `m_Z` (Lemma 11.5);
* geometric lists (query from time/atom/localizer, fine label from
  atom/aperture/localizer, the incoming coarse label, and the coarsened aperture);
* the faithful classical bound under `μ₂` (positive transport, per localizer);
* the incoming conditional-probability credit, and the weight change `2h`;
* the saturation input `B_r + 2βh - Δ ≤ P_t`.

The conclusion is the credit increment `k ≥ k_f + (4β - 2γ) h - 2Δ - err`.
All lists, masses and errors are explicit.
-/

open MeasureTheory Finset
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3PacketScore
open Submission.Lib.BR3PacketAssembly

namespace Submission.Obl.br3_critical_packet_forced_root_reduction.Cell

open scoped Classical

section Resampled

variable {Ω P G : Type*} [Fintype Ω] [Fintype P] [Fintype G]

/-- The resampled label has the law of the old label. -/
theorem resampled_expectation_new (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (coarse : Ω → P) (old : Ω → G) (f : G → ℝ) :
    ∑ z, resampledTable p coarse old z * f z.2 = ∑ ω, p ω * f (old ω) := by
  have hspec := (Submission.Lib.BR3PacketCredit.resampledLaw_spec p coarse old hp).2.2.1
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hcol : ∀ g, ∑ ω, resampledTable p coarse old (ω, g) =
      ∑ ω, if old ω = g then p ω else 0 := by
    intro g
    have h1 : ∑ ω, resampledTable p coarse old (ω, g) =
        ∑ c, ∑ ω, if coarse ω = c then resampledTable p coarse old (ω, g) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ω _
      rw [Finset.sum_ite_eq]
      simp
    rw [h1]
    simp only [resampledTable]
    simp_rw [hspec]
    simp only [Submission.Lib.BR3Transport.fiberMass]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases ho : old ω = g
    · simp [ho, Prod.mk.injEq]
    · simp [ho, Prod.mk.injEq]
  have : ∀ g, ∑ ω, resampledTable p coarse old (ω, g) * f g =
      ∑ ω, (if old ω = g then p ω else 0) * f g := by
    intro g
    rw [← Finset.sum_mul, hcol, Finset.sum_mul]
  simp_rw [this]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  rw [Finset.sum_eq_single (old ω)]
  · simp
  · intro g _ hg
    simp [Ne.symm hg]
  · simp

end Resampled

section Main

variable {Ω O D C J Z Q T F G P W : Type*}
  [Fintype Ω] [Fintype O] [Fintype D] [Fintype C] [Fintype J] [Fintype Z] [Fintype Q]
  [Fintype T] [Fintype F] [Fintype G] [Fintype P] [Fintype W]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace O] [MeasurableSingletonClass O]
  [MeasurableSpace D] [MeasurableSingletonClass D]
  [MeasurableSpace C] [MeasurableSingletonClass C]
  [MeasurableSpace J] [MeasurableSingletonClass J]
  [MeasurableSpace Z] [MeasurableSingletonClass Z]
  [MeasurableSpace Q] [MeasurableSingletonClass Q]
  [MeasurableSpace T] [MeasurableSingletonClass T]
  [MeasurableSpace F] [MeasurableSingletonClass F]
  [MeasurableSpace G] [MeasurableSingletonClass G]
  [MeasurableSpace P] [MeasurableSingletonClass P]
  [MeasurableSpace W] [MeasurableSingletonClass W]

/-- **Repayment assembly, entropy form.** The geometric costs are conditional
entropies under the candidate extension.

**Repayment assembly (paper, Proposition 11.4).** The cell (isotropic) case is
`dd = 2`; the strip case is `dd = 1`.
See the module docstring for the meaning of the labels. All entropies are in natural
units; the conclusion is normalized by `ℓ`. -/
theorem iso_repayment_assembly_core
    -- the endpoint law and its labels
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (Os : Ω → O) (Ds : Ω → D) (Cs : Ω → C) (Js : Ω → J) (Zs : Ω → Z)
    (P₀ : Ω → P) (W₀ : Ω → W)
    (jz : Z → J) (zf : J → O → Z) (rq : Z → Q) (jq : Q → J)
    (hjz : ∀ ω, Js ω = jz (Zs ω)) (hzf : ∀ ω, Zs ω = zf (Js ω) (Os ω))
    (hjq : ∀ z, jq (rq z) = jz z)
    -- candidates and retained classes
    (cand : Q → Finset T) (cls : J → Finset T)
    (hne : ∀ ω, 0 < p ω → (cand (rq (Zs ω))).Nonempty)
    (hsub : ∀ ω, 0 < p ω → cand (rq (Zs ω)) ⊆ cls (Js ω))
    -- scale and numerical parameters
    {ℓ β γ h k kf α Δ dd : ℝ} (hℓ : 0 < ℓ)
    -- masses (score bridge)
    (mass : O → ℝ) (mc : J → O → ℝ) (mZ : Z → ℝ) (mbin : J → ℝ) {Cm ηJ : ℝ}
    (hCm : 0 < Cm) (hmc : ∀ j o, 0 ≤ mc j o)
    (hmass : ∀ ω, 0 < p ω → 0 < mass (Os ω) ∧ mass (Os ω) ≤ Cm * mc (Js ω) (Os ω))
    (hfiber : ∀ z, ∑ o, (if zf (jz z) o = z then mc (jz z) o else 0) ≤ mZ z)
    (hJD : conditional (tableMeasure p) Js Ds ≤ ηJ)
    -- coherence (Lemma 11.5)
    {Ca Cp e₃ e₄ : ℝ} (hCa : 0 < Ca) (hCp : 0 < Cp)
    (hmbin : ∀ ω, 0 < p ω → 0 < mbin (Js ω))
    (hagg : ∀ q, ∑ z, (if rq z = q then mZ z else 0) ≤
      Ca * ((cand q).card : ℝ) * mbin (jq q))
    (hmZnn : ∀ z, 0 ≤ mZ z)
    (hpt : ∀ ω, 0 < p ω → mZ (Zs ω) ≤ Cp * ((cand (rq (Zs ω))).card : ℝ) * mbin (Js ω))
    (hlogCa : Real.log Ca ≤ e₃) (hlogCp : Real.log Cp ≤ (k - dd * h) * ℓ + e₄)
    -- geometric entropy costs under the candidate extension
    {η₁ η₂ : ℝ}
    (hQ1 : conditional (tableMeasure (candidateTable p (fun ω => rq (Zs ω)) cand))
      (fun z => rq (Zs z.1)) (fun z => (Cs z.1, z.2, Js z.1)) ≤ η₁)
    (hZ1 : conditional (tableMeasure (candidateTable p (fun ω => rq (Zs ω)) cand))
      (fun z => Zs z.1) (fun z => (z.2, Ds z.1, Js z.1)) ≤ η₂)
    -- the faithful extension
    (Fc : Ω × T → F) (Yb : Ω × T → G)
    (cD : D → C) (cG : G → C) (cFJ : F × J → C) (fl : T × C × J → F)
    (hCD : ∀ ω, 0 < p ω → Cs ω = cD (Ds ω))
    (hCY : ∀ ω t, 0 < p ω → t ∈ cand (rq (Zs ω)) → Cs ω = cG (Yb (ω, t)))
    (hCFJ : ∀ ω t, 0 < p ω → t ∈ cand (rq (Zs ω)) → Cs ω = cFJ (Fc (ω, t), Js ω))
    (hF : ∀ ω t, 0 < p ω → t ∈ cand (rq (Zs ω)) → Fc (ω, t) = fl (t, Cs ω, Js ω))
    -- incoming credit and its entropy costs
    (hcredit : ∀ ω, 0 < p ω →
      fiberMass p (fun v => (W₀ v, P₀ v)) (W₀ ω, P₀ ω) ≤
        Real.exp (-((kf - α) * ℓ)) * fiberMass p P₀ (P₀ ω))
    {η₀ ηD ηX ηY : ℝ}
    (hcoarse1 : conditional (tableMeasure (candidateTable p (fun ω => rq (Zs ω)) cand))
      (fun z => (Fc z, Js z.1)) (fun z => P₀ z.1) ≤ η₀)
    (hpredD1 : conditional (tableMeasure (candidateTable p (fun ω => rq (Zs ω)) cand))
      (fun z => W₀ z.1) (fun z => (Ds z.1, Fc z, Js z.1)) ≤ ηD)
    (hpredX1 : conditional (tableMeasure (candidateTable p (fun ω => rq (Zs ω)) cand))
      (fun z => W₀ z.1) (fun z => (z.2, Fc z, Js z.1)) ≤ ηX)
    (hY1 : conditional (tableMeasure (candidateTable p (fun ω => rq (Zs ω)) cand))
      Yb (fun z => (Ds z.1, Cs z.1, Js z.1)) ≤ ηY)
    -- weights, cap maxima and the classical bound under the faithful law
    (wD : D → ℝ) (wG : G → ℝ) (g : J → ℝ) {eT eW : ℝ}
    (hweight : ∀ ω t, 0 < p ω → t ∈ cand (rq (Zs ω)) →
      wD (Ds ω) - wG (Yb (ω, t)) ≤ dd * h + eW)
    (hclassical :
      let q₂ := resampledTable (candidateTable p (fun ω => rq (Zs ω)) cand)
        (fun z => (Fc z, Js z.1)) Yb
      let μ₂ := tableMeasure q₂
      (∑ z, q₂ z * wG z.2) +
          (conditional μ₂ (fun z => z.1.2) (fun z => (z.2, Js z.1.1)) +
            2 * conditional μ₂ (fun z => Cs z.1.1) (fun z => (z.1.2, Js z.1.1))) / ℓ ≤
        (∑ ω, p ω * g (Js ω)) + 2 * γ * h + eT)
    -- the saturation input
    (hsat :
      let μ := tableMeasure p
      ((entropy μ Js + ∑ ω, p ω * Real.log ((cls (Js ω)).card : ℝ) +
            (3 / 2 : ℝ) * ∑ ω, p ω * Real.log (mbin (Js ω))) / ℓ +
          (1 / 2 : ℝ) * ∑ ω, p ω * g (Js ω) + 2 * β * h - Δ) * ℓ ≤
        entropy μ Os + (1 / 2 : ℝ) * conditional μ Os Ds +
          (3 / 2 : ℝ) * ∑ ω, p ω * Real.log (mass (Os ω)) +
          (ℓ / 2) * ∑ ω, p ω * wD (Ds ω)) :
    kf + (4 * β - 2 * γ) * h - 2 * Δ -
        (2 * (((1 / 2 : ℝ) * ηJ + (3 / 2 : ℝ) * Real.log Cm + η₁ +
            (1 / 2 : ℝ) * η₂ + e₃ + (1 / 2 : ℝ) * e₄) / ℓ) + eT +
          (α + (η₀ + ηD + ηX + ηY) / ℓ) + eW) ≤ k := by
  classical
  set Qs : Ω → Q := fun ω => rq (Zs ω) with hQs
  have hμ : IsProbabilityMeasure (tableMeasure p) := tableMeasure_probability p hp hsum
  have hspec := Submission.Lib.BR3PacketCredit.uniformCandidateLaw_spec p Qs cand hp hsum hne
  set q₁ := candidateTable p Qs cand with hq₁def
  have hq₁ : ∀ z, 0 ≤ q₁ z := fun z => hspec.1 z.1 z.2
  have hq₁sum : ∑ z, q₁ z = 1 := by
    simpa only [Fintype.sum_prod_type, q₁, candidateTable] using hspec.2.2.1
  have hμ₁ : IsProbabilityMeasure (tableMeasure q₁) := tableMeasure_probability q₁ hq₁ hq₁sum
  have hsupp : ∀ z, 0 < q₁ z → 0 < p z.1 ∧ z.2 ∈ cand (Qs z.1) := fun z hz =>
    candidateTable_pos p Qs cand hz
  -- expectations of old functions under the candidate extension
  have hexp₁ : ∀ f : Ω → ℝ, ∑ z, q₁ z * f z.1 = ∑ ω, p ω * f ω := by
    intro f
    simpa only [Fintype.sum_prod_type, q₁, candidateTable] using hspec.2.2.2.1 f
  -- positivity on the support
  have hcandpos : ∀ ω, 0 < p ω → (0 : ℝ) < (cand (Qs ω)).card := fun ω hω =>
    Nat.cast_pos.mpr (hne ω hω).card_pos
  have hmcpos : ∀ ω, 0 < p ω → 0 < mc (Js ω) (Os ω) := by
    intro ω hω
    have h := (hmass ω hω).1.trans_le (hmass ω hω).2
    rcases (hmc (Js ω) (Os ω)).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at h; exact absurd h (lt_irrefl 0)
    · exact h0
  have hmZpos : ∀ ω, 0 < p ω → 0 < mZ (Zs ω) := by
    intro ω hω
    refine lt_of_lt_of_le ?_ (hfiber (Zs ω))
    have hterm : (if zf (jz (Zs ω)) (Os ω) = Zs ω then mc (jz (Zs ω)) (Os ω) else 0) =
        mc (Js ω) (Os ω) := by
      rw [← hjz ω, if_pos (hzf ω).symm]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun o =>
      if zf (jz (Zs ω)) o = Zs ω then mc (jz (Zs ω)) o else 0)
      (fun o _ => by split_ifs; exact hmc _ _; exact le_rfl) (Finset.mem_univ (Os ω)))
    simp only [hterm]
    exact hmcpos ω hω
  -- (A) the score bridge
  have hbridge := observation_part_le_fiber_expression_core p hp hsum Os Ds Js Zs jz zf hjz hzf
    mass mc mZ hCm hmc hmass hfiber hJD
  -- (B) the coherence logarithmic bounds
  set Bc : ℝ := ∑ ω, p ω * Real.log ((cand (Qs ω)).card : ℝ) with hBc
  set logm : ℝ := ∑ ω, p ω * Real.log (mbin (Js ω)) with hlogm
  set M : ℝ := ∑ ω, p ω * Real.log (mZ (Zs ω)) with hM
  have hBexp : ∀ c : ℝ, 0 < c → ∑ ω, p ω * Real.log (c * ((cand (Qs ω)).card : ℝ) *
      mbin (Js ω)) = Real.log c + Bc + logm := by
    intro c hc
    have hpt' : ∀ ω, p ω * Real.log (c * ((cand (Qs ω)).card : ℝ) * mbin (Js ω)) =
        p ω * Real.log c + p ω * Real.log ((cand (Qs ω)).card : ℝ) +
          p ω * Real.log (mbin (Js ω)) := by
      intro ω
      rcases (hp ω).eq_or_lt with h0 | hω
      · simp [← h0]
      · rw [Real.log_mul (mul_pos hc (hcandpos ω hω)).ne' (hmbin ω hω).ne',
          Real.log_mul hc.ne' (hcandpos ω hω).ne']
        ring
    simp_rw [hpt', Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
    rfl
  have hB1 : conditional (tableMeasure p) Zs Qs + M ≤ Real.log Ca + Bc + logm := by
    have h := conditional_add_log_le p hp hsum Zs Qs
      (fun q z => if rq z = q then mZ z else 0)
      (fun q => Ca * ((cand q).card : ℝ) * mbin (jq q))
      (fun q z => by split_ifs; exact hmZnn z; exact le_rfl)
      (fun ω hω => by simp only [Qs, if_true]; exact hmZpos ω hω) hagg
    have hval : ∀ ω, (if rq (Zs ω) = Qs ω then mZ (Zs ω) else 0) = mZ (Zs ω) := by
      intro ω; simp [Qs]
    have hjqv : ∀ ω, jq (Qs ω) = Js ω := by
      intro ω; simp only [Qs, hjq, ← hjz]
    simp only [hval, hjqv] at h
    rw [hBexp Ca hCa] at h
    exact h
  have hB2 : M ≤ Real.log Cp + Bc + logm := by
    rw [← hBexp Cp hCp]
    exact sum_mul_log_le p _ _ hp hmZpos hpt
  -- (C) the coherent entropy repayment under the candidate extension
  have hagg1 : conditional (tableMeasure q₁) (fun z => Zs z.1) (fun z => Qs z.1) + M ≤
      Bc + logm + e₃ := by
    rw [conditional_candidate_old p hp hsum Qs cand hne Zs Qs]; linarith
  have hpt1 : M ≤ Bc + logm + k * ℓ - dd * (h * ℓ) + e₄ := by
    have : Real.log Cp ≤ k * ℓ - dd * (h * ℓ) + e₄ := by nlinarith
    linarith
  have hcoh := candidate_coherent_entropy_repayment p hp hsum Qs cand hne Zs Ds Cs Js rq
    (fun ω => rfl) (M := M) (logm := logm) (w := ℓ * ∑ ω, p ω * wD (Ds ω))
    (k := k * ℓ) (d := dd) (h := h * ℓ) hQ1 hZ1 hagg1 hpt1
  rw [conditional_candidate_old p hp hsum Qs cand hne Zs Js,
    conditional_candidate_old p hp hsum Qs cand hne Zs (fun ω => (Ds ω, Js ω))] at hcoh
  -- (D) candidates lie in the retained class
  have hTJ : conditional (tableMeasure q₁) Prod.snd (fun z => Js z.1) ≤
      ∑ ω, p ω * Real.log ((cls (Js ω)).card : ℝ) := by
    have h := conditional_le_mean_log_lists q₁ hq₁ hq₁sum Prod.snd (fun z => Js z.1) cls
      (fun z hz => hsub z.1 (hsupp z hz).1 (hsupp z hz).2)
    rw [hexp₁ (fun ω => Real.log ((cls (Js ω)).card : ℝ))] at h
    exact h
  -- (E) the incoming credit under the faithful resampling
  have hcred1 : kf * ℓ - α * ℓ ≤
      conditional (tableMeasure q₁) (fun z => W₀ z.1) (fun z => P₀ z.1) := by
    rw [conditional_candidate_old p hp hsum Qs cand hne W₀ P₀]
    have h := conditional_ge_of_fiber_bound p hp hsum W₀ P₀
      (Real.exp_pos (-((kf - α) * ℓ))) hcredit
    rw [Real.log_exp] at h
    linarith
  have hinc := resampling_incoming_conditional_entropy q₁ hq₁ hq₁sum Prod.snd
    (fun z => Ds z.1) Yb (fun z => Cs z.1) Fc (fun z => Js z.1) (fun z => P₀ z.1)
    (fun z => W₀ z.1) cD cG cFJ fl
    (fun z hz => hCD z.1 (hsupp z hz).1)
    (fun z hz => hCY z.1 z.2 (hsupp z hz).1 (hsupp z hz).2)
    (fun z hz => hCFJ z.1 z.2 (hsupp z hz).1 (hsupp z hz).2)
    (fun z hz => hF z.1 z.2 (hsupp z hz).1 (hsupp z hz).2)
    hcred1 hcoarse1 hpredD1 hpredX1
  simp only at hinc
  set q₂ := resampledTable q₁ (fun z => (Fc z, Js z.1)) Yb with hq₂def
  have hq₂ : ∀ z, 0 ≤ q₂ z := resampledTable_nonneg q₁ hq₁ _ Yb
  -- old variables keep their entropies under the resampling
  have hHTD : conditional (tableMeasure q₂) (fun z => z.1.2)
      (fun z => (Ds z.1.1, Js z.1.1)) =
      conditional (tableMeasure q₁) Prod.snd (fun z => (Ds z.1, Js z.1)) :=
    conditional_resampling_old q₁ hq₁ (fun z => (Fc z, Js z.1)) Yb Prod.snd
      (fun z => (Ds z.1, Js z.1))
  have hS : conditional (tableMeasure q₂) (fun z => Cs z.1.1)
      (fun z => (z.1.2, Js z.1.1)) =
      conditional (tableMeasure q₁) (fun z => Cs z.1) (fun z => (z.2, Js z.1)) :=
    conditional_resampling_old q₁ hq₁ (fun z => (Fc z, Js z.1)) Yb (fun z => Cs z.1)
      (fun z => (z.2, Js z.1))
  -- (F) the weight change
  have hwG : ∑ z, q₂ z * wG z.2 = ∑ z, q₁ z * wG (Yb z) :=
    resampled_expectation_new q₁ hq₁ _ Yb wG
  have hwD : ∑ z, q₁ z * wD (Ds z.1) = ∑ ω, p ω * wD (Ds ω) := hexp₁ (fun ω => wD (Ds ω))
  have hwgap : ∑ ω, p ω * wD (Ds ω) - ∑ z, q₂ z * wG z.2 ≤ dd * h + eW := by
    rw [hwG, ← hwD, ← Finset.sum_sub_distrib]
    have hpt' : ∀ z, q₁ z * wD (Ds z.1) - q₁ z * wG (Yb z) ≤ q₁ z * (dd * h + eW) := by
      intro z
      rcases (hq₁ z).eq_or_lt with h0 | hz
      · simp [← h0]
      · rw [← mul_sub]
        exact mul_le_mul_of_nonneg_left
          (hweight z.1 z.2 (hsupp z hz).1 (hsupp z hz).2) hz.le
    calc ∑ z, (q₁ z * wD (Ds z.1) - q₁ z * wG (Yb z)) ≤ ∑ z, q₁ z * (dd * h + eW) :=
          Finset.sum_le_sum fun z _ => hpt' z
      _ = dd * h + eW := by rw [← Finset.sum_mul, hq₁sum, one_mul]
  -- (G) the classical bound in natural units
  simp only at hclassical
  rw [hS] at hclassical
  -- (H) combine in natural units
  set HJ := entropy (tableMeasure p) Js with hHJ
  set logN := ∑ ω, p ω * Real.log ((cls (Js ω)).card : ℝ) with hlogN
  set wDe := ∑ ω, p ω * wD (Ds ω) with hwDe
  set wGe := ∑ z, q₂ z * wG z.2 with hwGe
  set ge := ∑ ω, p ω * g (Js ω) with hge
  set HTG2 := conditional (tableMeasure q₂) (fun z => z.1.2) (fun z => (z.2, Js z.1.1))
    with hHTG2
  set S1 := conditional (tableMeasure q₁) (fun z => Cs z.1) (fun z => (z.2, Js z.1)) with hS1
  set HTD1 := conditional (tableMeasure q₁) Prod.snd (fun z => (Ds z.1, Js z.1)) with hHTD1
  set Pobs := entropy (tableMeasure p) Os + (1 / 2 : ℝ) * conditional (tableMeasure p) Os Ds +
    (3 / 2 : ℝ) * ∑ ω, p ω * Real.log (mass (Os ω)) with hPobs
  have hsat' : HJ + logN + (3 / 2 : ℝ) * logm + ((1 / 2 : ℝ) * ge + 2 * β * h - Δ) * ℓ ≤
      Pobs + (ℓ / 2) * wDe := by
    have e : ((HJ + logN + (3 / 2 : ℝ) * logm) / ℓ + (1 / 2 : ℝ) * ge + 2 * β * h - Δ) * ℓ =
        HJ + logN + (3 / 2 : ℝ) * logm + ((1 / 2 : ℝ) * ge + 2 * β * h - Δ) * ℓ := by
      field_simp <;> ring
    have := hsat
    simp only at this
    rw [e] at this
    exact this
  have hclass' : wGe * ℓ + HTG2 + 2 * S1 ≤ (ge + 2 * γ * h + eT) * ℓ := by
    have e : (wGe + (HTG2 + 2 * S1) / ℓ) * ℓ = wGe * ℓ + HTG2 + 2 * S1 := by
      field_simp <;> ring
    have h' := mul_le_mul_of_nonneg_right hclassical hℓ.le
    rw [e] at h'
    exact h'
  rw [hHTD] at hinc
  have hkey : kf * ℓ + (4 * β - 2 * γ) * h * ℓ - 2 * Δ * ℓ -
      (2 * ((1 / 2 : ℝ) * ηJ + (3 / 2 : ℝ) * Real.log Cm + η₁ +
          (1 / 2 : ℝ) * η₂ + e₃ + (1 / 2 : ℝ) * e₄) + eT * ℓ +
        (α * ℓ + (η₀ + ηD + ηX + ηY)) + eW * ℓ) ≤
      k * ℓ := by
    have hw := mul_le_mul_of_nonneg_right hwgap hℓ.le
    ring_nf at hbridge hcoh hinc hsat' hclass' hw ⊢
    linarith
  have e : (kf + (4 * β - 2 * γ) * h - 2 * Δ -
      (2 * (((1 / 2 : ℝ) * ηJ + (3 / 2 : ℝ) * Real.log Cm + η₁ +
          (1 / 2 : ℝ) * η₂ + e₃ + (1 / 2 : ℝ) * e₄) / ℓ) + eT +
        (α + (η₀ + ηD + ηX + ηY) / ℓ) + eW)) * ℓ =
      kf * ℓ + (4 * β - 2 * γ) * h * ℓ - 2 * Δ * ℓ -
      (2 * ((1 / 2 : ℝ) * ηJ + (3 / 2 : ℝ) * Real.log Cm + η₁ +
          (1 / 2 : ℝ) * η₂ + e₃ + (1 / 2 : ℝ) * e₄) + eT * ℓ +
        (α * ℓ + (η₀ + ηD + ηX + ηY)) + eW * ℓ) := by
    field_simp <;> ring
  rw [← e] at hkey
  exact le_of_mul_le_mul_right hkey hℓ

/-- **Repayment assembly (paper, Proposition 11.4).** The cell (isotropic) case is
`dd = 2`; the strip case is `dd = 1`.
See the module docstring for the meaning of the labels. All entropies are in natural
units; the conclusion is normalized by `ℓ`. -/
theorem iso_repayment_assembly
    -- the endpoint law and its labels
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (Os : Ω → O) (Ds : Ω → D) (Cs : Ω → C) (Js : Ω → J) (Zs : Ω → Z)
    (P₀ : Ω → P) (W₀ : Ω → W)
    (jz : Z → J) (zf : J → O → Z) (rq : Z → Q) (jq : Q → J)
    (hjz : ∀ ω, Js ω = jz (Zs ω)) (hzf : ∀ ω, Zs ω = zf (Js ω) (Os ω))
    (hjq : ∀ z, jq (rq z) = jz z)
    -- candidates and retained classes
    (cand : Q → Finset T) (cls : J → Finset T)
    (hne : ∀ ω, 0 < p ω → (cand (rq (Zs ω))).Nonempty)
    (hsub : ∀ ω, 0 < p ω → cand (rq (Zs ω)) ⊆ cls (Js ω))
    -- scale and numerical parameters
    {ℓ β γ h k kf α Δ dd : ℝ} (hℓ : 0 < ℓ)
    -- masses (score bridge)
    (mass : O → ℝ) (mc : J → O → ℝ) (mZ : Z → ℝ) (mbin : J → ℝ) {Cm CJ : ℝ}
    (hCm : 0 < Cm) (hCJ : 0 < CJ) (hmc : ∀ j o, 0 ≤ mc j o)
    (hmass : ∀ ω, 0 < p ω → 0 < mass (Os ω) ∧ mass (Os ω) ≤ Cm * mc (Js ω) (Os ω))
    (hfiber : ∀ z, ∑ o, (if zf (jz z) o = z then mc (jz z) o else 0) ≤ mZ z)
    (Jlist : D → Finset J) (hJlist : ∀ ω, 0 < p ω → Js ω ∈ Jlist (Ds ω))
    (hJcard : ∀ d, ((Jlist d).card : ℝ) ≤ CJ)
    -- coherence (Lemma 11.5)
    {Ca Cp e₃ e₄ : ℝ} (hCa : 0 < Ca) (hCp : 0 < Cp)
    (hmbin : ∀ ω, 0 < p ω → 0 < mbin (Js ω))
    (hagg : ∀ q, ∑ z, (if rq z = q then mZ z else 0) ≤
      Ca * ((cand q).card : ℝ) * mbin (jq q))
    (hmZnn : ∀ z, 0 ≤ mZ z)
    (hpt : ∀ ω, 0 < p ω → mZ (Zs ω) ≤ Cp * ((cand (rq (Zs ω))).card : ℝ) * mbin (Js ω))
    (hlogCa : Real.log Ca ≤ e₃) (hlogCp : Real.log Cp ≤ (k - dd * h) * ℓ + e₄)
    -- geometric lists for the candidate extension
    (Qlist : C × T × J → Finset Q) (Zlist : T × D × J → Finset Z) {CQ CZ : ℝ}
    (hQlist : ∀ ω t, 0 < p ω → t ∈ cand (rq (Zs ω)) →
      rq (Zs ω) ∈ Qlist (Cs ω, t, Js ω))
    (hQcard : ∀ x, ((Qlist x).card : ℝ) ≤ CQ)
    (hZlist : ∀ ω t, 0 < p ω → t ∈ cand (rq (Zs ω)) → Zs ω ∈ Zlist (t, Ds ω, Js ω))
    (hZcard : ∀ x, ((Zlist x).card : ℝ) ≤ CZ)
    -- the faithful extension
    (Fc : Ω × T → F) (Yb : Ω × T → G)
    (cD : D → C) (cG : G → C) (cFJ : F × J → C) (fl : T × C × J → F)
    (hCD : ∀ ω, 0 < p ω → Cs ω = cD (Ds ω))
    (hCY : ∀ ω t, 0 < p ω → t ∈ cand (rq (Zs ω)) → Cs ω = cG (Yb (ω, t)))
    (hCFJ : ∀ ω t, 0 < p ω → t ∈ cand (rq (Zs ω)) → Cs ω = cFJ (Fc (ω, t), Js ω))
    (hF : ∀ ω t, 0 < p ω → t ∈ cand (rq (Zs ω)) → Fc (ω, t) = fl (t, Cs ω, Js ω))
    -- incoming credit and its lists
    (hcredit : ∀ ω, 0 < p ω →
      fiberMass p (fun v => (W₀ v, P₀ v)) (W₀ ω, P₀ ω) ≤
        Real.exp (-((kf - α) * ℓ)) * fiberMass p P₀ (P₀ ω))
    (FJlist : P → Finset (F × J)) (WDlist : D × F × J → Finset W)
    (WXlist : T × F × J → Finset W) (Ylist : D × C × J → Finset G)
    {C0 CWD CWX CY : ℝ}
    (hFJlist : ∀ ω t, 0 < p ω → t ∈ cand (rq (Zs ω)) →
      (Fc (ω, t), Js ω) ∈ FJlist (P₀ ω))
    (hFJcard : ∀ x, ((FJlist x).card : ℝ) ≤ C0)
    (hWDlist : ∀ ω t, 0 < p ω → t ∈ cand (rq (Zs ω)) →
      W₀ ω ∈ WDlist (Ds ω, Fc (ω, t), Js ω))
    (hWDcard : ∀ x, ((WDlist x).card : ℝ) ≤ CWD)
    (hWXlist : ∀ ω t, 0 < p ω → t ∈ cand (rq (Zs ω)) →
      W₀ ω ∈ WXlist (t, Fc (ω, t), Js ω))
    (hWXcard : ∀ x, ((WXlist x).card : ℝ) ≤ CWX)
    (hYlist : ∀ ω t, 0 < p ω → t ∈ cand (rq (Zs ω)) →
      Yb (ω, t) ∈ Ylist (Ds ω, Cs ω, Js ω))
    (hYcard : ∀ x, ((Ylist x).card : ℝ) ≤ CY)
    -- weights, cap maxima and the classical bound under the faithful law
    (wD : D → ℝ) (wG : G → ℝ) (g : J → ℝ) {eT eW : ℝ}
    (hweight : ∀ ω t, 0 < p ω → t ∈ cand (rq (Zs ω)) →
      wD (Ds ω) - wG (Yb (ω, t)) ≤ dd * h + eW)
    (hclassical :
      let q₂ := resampledTable (candidateTable p (fun ω => rq (Zs ω)) cand)
        (fun z => (Fc z, Js z.1)) Yb
      let μ₂ := tableMeasure q₂
      (∑ z, q₂ z * wG z.2) +
          (conditional μ₂ (fun z => z.1.2) (fun z => (z.2, Js z.1.1)) +
            2 * conditional μ₂ (fun z => Cs z.1.1) (fun z => (z.1.2, Js z.1.1))) / ℓ ≤
        (∑ ω, p ω * g (Js ω)) + 2 * γ * h + eT)
    -- the saturation input
    (hsat :
      let μ := tableMeasure p
      ((entropy μ Js + ∑ ω, p ω * Real.log ((cls (Js ω)).card : ℝ) +
            (3 / 2 : ℝ) * ∑ ω, p ω * Real.log (mbin (Js ω))) / ℓ +
          (1 / 2 : ℝ) * ∑ ω, p ω * g (Js ω) + 2 * β * h - Δ) * ℓ ≤
        entropy μ Os + (1 / 2 : ℝ) * conditional μ Os Ds +
          (3 / 2 : ℝ) * ∑ ω, p ω * Real.log (mass (Os ω)) +
          (ℓ / 2) * ∑ ω, p ω * wD (Ds ω)) :
    kf + (4 * β - 2 * γ) * h - 2 * Δ -
        (2 * (((1 / 2 : ℝ) * Real.log CJ + (3 / 2 : ℝ) * Real.log Cm + Real.log CQ +
            (1 / 2 : ℝ) * Real.log CZ + e₃ + (1 / 2 : ℝ) * e₄) / ℓ) + eT +
          (α + (Real.log C0 + Real.log CWD + Real.log CWX + Real.log CY) / ℓ) + eW) ≤ k := by
  classical
  set Qs : Ω → Q := fun ω => rq (Zs ω) with hQs
  have hμ : IsProbabilityMeasure (tableMeasure p) := tableMeasure_probability p hp hsum
  have hspec := Submission.Lib.BR3PacketCredit.uniformCandidateLaw_spec p Qs cand hp hsum hne
  set q₁ := candidateTable p Qs cand with hq₁def
  have hq₁ : ∀ z, 0 ≤ q₁ z := fun z => hspec.1 z.1 z.2
  have hq₁sum : ∑ z, q₁ z = 1 := by
    simpa only [Fintype.sum_prod_type, q₁, candidateTable] using hspec.2.2.1
  have hμ₁ : IsProbabilityMeasure (tableMeasure q₁) := tableMeasure_probability q₁ hq₁ hq₁sum
  have hsupp : ∀ z, 0 < q₁ z → 0 < p z.1 ∧ z.2 ∈ cand (Qs z.1) := fun z hz =>
    candidateTable_pos p Qs cand hz
  -- expectations of old functions under the candidate extension
  have hexp₁ : ∀ f : Ω → ℝ, ∑ z, q₁ z * f z.1 = ∑ ω, p ω * f ω := by
    intro f
    simpa only [Fintype.sum_prod_type, q₁, candidateTable] using hspec.2.2.2.1 f
  -- positivity on the support
  have hcandpos : ∀ ω, 0 < p ω → (0 : ℝ) < (cand (Qs ω)).card := fun ω hω =>
    Nat.cast_pos.mpr (hne ω hω).card_pos
  have hmcpos : ∀ ω, 0 < p ω → 0 < mc (Js ω) (Os ω) := by
    intro ω hω
    have h := (hmass ω hω).1.trans_le (hmass ω hω).2
    rcases (hmc (Js ω) (Os ω)).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at h; exact absurd h (lt_irrefl 0)
    · exact h0
  have hmZpos : ∀ ω, 0 < p ω → 0 < mZ (Zs ω) := by
    intro ω hω
    refine lt_of_lt_of_le ?_ (hfiber (Zs ω))
    have hterm : (if zf (jz (Zs ω)) (Os ω) = Zs ω then mc (jz (Zs ω)) (Os ω) else 0) =
        mc (Js ω) (Os ω) := by
      rw [← hjz ω, if_pos (hzf ω).symm]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun o =>
      if zf (jz (Zs ω)) o = Zs ω then mc (jz (Zs ω)) o else 0)
      (fun o _ => by split_ifs; exact hmc _ _; exact le_rfl) (Finset.mem_univ (Os ω)))
    simp only [hterm]
    exact hmcpos ω hω
  -- (A) the score bridge
  have hbridge := observation_part_le_fiber_expression p hp hsum Os Ds Js Zs jz zf hjz hzf
    mass mc mZ hCm hCJ hmc hmass hfiber Jlist hJlist hJcard
  -- (B) the coherence logarithmic bounds
  set Bc : ℝ := ∑ ω, p ω * Real.log ((cand (Qs ω)).card : ℝ) with hBc
  set logm : ℝ := ∑ ω, p ω * Real.log (mbin (Js ω)) with hlogm
  set M : ℝ := ∑ ω, p ω * Real.log (mZ (Zs ω)) with hM
  have hBexp : ∀ c : ℝ, 0 < c → ∑ ω, p ω * Real.log (c * ((cand (Qs ω)).card : ℝ) *
      mbin (Js ω)) = Real.log c + Bc + logm := by
    intro c hc
    have hpt' : ∀ ω, p ω * Real.log (c * ((cand (Qs ω)).card : ℝ) * mbin (Js ω)) =
        p ω * Real.log c + p ω * Real.log ((cand (Qs ω)).card : ℝ) +
          p ω * Real.log (mbin (Js ω)) := by
      intro ω
      rcases (hp ω).eq_or_lt with h0 | hω
      · simp [← h0]
      · rw [Real.log_mul (mul_pos hc (hcandpos ω hω)).ne' (hmbin ω hω).ne',
          Real.log_mul hc.ne' (hcandpos ω hω).ne']
        ring
    simp_rw [hpt', Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
    rfl
  have hB1 : conditional (tableMeasure p) Zs Qs + M ≤ Real.log Ca + Bc + logm := by
    have h := conditional_add_log_le p hp hsum Zs Qs
      (fun q z => if rq z = q then mZ z else 0)
      (fun q => Ca * ((cand q).card : ℝ) * mbin (jq q))
      (fun q z => by split_ifs; exact hmZnn z; exact le_rfl)
      (fun ω hω => by simp only [Qs, if_true]; exact hmZpos ω hω) hagg
    have hval : ∀ ω, (if rq (Zs ω) = Qs ω then mZ (Zs ω) else 0) = mZ (Zs ω) := by
      intro ω; simp [Qs]
    have hjqv : ∀ ω, jq (Qs ω) = Js ω := by
      intro ω; simp only [Qs, hjq, ← hjz]
    simp only [hval, hjqv] at h
    rw [hBexp Ca hCa] at h
    exact h
  have hB2 : M ≤ Real.log Cp + Bc + logm := by
    rw [← hBexp Cp hCp]
    exact sum_mul_log_le p _ _ hp hmZpos hpt
  -- (C) the coherent entropy repayment under the candidate extension
  have hQ1 : conditional (tableMeasure q₁) (fun z => Qs z.1)
      (fun z => (Cs z.1, z.2, Js z.1)) ≤ Real.log CQ :=
    conditional_le_log_of_lists q₁ hq₁ hq₁sum _ _ Qlist
      (fun z hz => hQlist z.1 z.2 (hsupp z hz).1 (hsupp z hz).2) hQcard
  have hZ1 : conditional (tableMeasure q₁) (fun z => Zs z.1)
      (fun z => (z.2, Ds z.1, Js z.1)) ≤ Real.log CZ :=
    conditional_le_log_of_lists q₁ hq₁ hq₁sum _ _ Zlist
      (fun z hz => hZlist z.1 z.2 (hsupp z hz).1 (hsupp z hz).2) hZcard
  have hagg1 : conditional (tableMeasure q₁) (fun z => Zs z.1) (fun z => Qs z.1) + M ≤
      Bc + logm + e₃ := by
    rw [conditional_candidate_old p hp hsum Qs cand hne Zs Qs]; linarith
  have hpt1 : M ≤ Bc + logm + k * ℓ - dd * (h * ℓ) + e₄ := by
    have : Real.log Cp ≤ k * ℓ - dd * (h * ℓ) + e₄ := by nlinarith
    linarith
  have hcoh := candidate_coherent_entropy_repayment p hp hsum Qs cand hne Zs Ds Cs Js rq
    (fun ω => rfl) (M := M) (logm := logm) (w := ℓ * ∑ ω, p ω * wD (Ds ω))
    (k := k * ℓ) (d := dd) (h := h * ℓ) hQ1 hZ1 hagg1 hpt1
  rw [conditional_candidate_old p hp hsum Qs cand hne Zs Js,
    conditional_candidate_old p hp hsum Qs cand hne Zs (fun ω => (Ds ω, Js ω))] at hcoh
  -- (D) candidates lie in the retained class
  have hTJ : conditional (tableMeasure q₁) Prod.snd (fun z => Js z.1) ≤
      ∑ ω, p ω * Real.log ((cls (Js ω)).card : ℝ) := by
    have h := conditional_le_mean_log_lists q₁ hq₁ hq₁sum Prod.snd (fun z => Js z.1) cls
      (fun z hz => hsub z.1 (hsupp z hz).1 (hsupp z hz).2)
    rw [hexp₁ (fun ω => Real.log ((cls (Js ω)).card : ℝ))] at h
    exact h
  -- (E) the incoming credit under the faithful resampling
  have hcred1 : kf * ℓ - α * ℓ ≤
      conditional (tableMeasure q₁) (fun z => W₀ z.1) (fun z => P₀ z.1) := by
    rw [conditional_candidate_old p hp hsum Qs cand hne W₀ P₀]
    have h := conditional_ge_of_fiber_bound p hp hsum W₀ P₀
      (Real.exp_pos (-((kf - α) * ℓ))) hcredit
    rw [Real.log_exp] at h
    linarith
  have hcoarse1 : conditional (tableMeasure q₁) (fun z => (Fc z, Js z.1))
      (fun z => P₀ z.1) ≤ Real.log C0 :=
    conditional_le_log_of_lists q₁ hq₁ hq₁sum _ _ FJlist
      (fun z hz => hFJlist z.1 z.2 (hsupp z hz).1 (hsupp z hz).2) hFJcard
  have hpredD1 : conditional (tableMeasure q₁) (fun z => W₀ z.1)
      (fun z => (Ds z.1, Fc z, Js z.1)) ≤ Real.log CWD :=
    conditional_le_log_of_lists q₁ hq₁ hq₁sum _ _ WDlist
      (fun z hz => hWDlist z.1 z.2 (hsupp z hz).1 (hsupp z hz).2) hWDcard
  have hpredX1 : conditional (tableMeasure q₁) (fun z => W₀ z.1)
      (fun z => (z.2, Fc z, Js z.1)) ≤ Real.log CWX :=
    conditional_le_log_of_lists q₁ hq₁ hq₁sum _ _ WXlist
      (fun z hz => hWXlist z.1 z.2 (hsupp z hz).1 (hsupp z hz).2) hWXcard
  have hY1 : conditional (tableMeasure q₁) Yb (fun z => (Ds z.1, Cs z.1, Js z.1)) ≤
      Real.log CY :=
    conditional_le_log_of_lists q₁ hq₁ hq₁sum _ _ Ylist
      (fun z hz => hYlist z.1 z.2 (hsupp z hz).1 (hsupp z hz).2) hYcard
  have hinc := resampling_incoming_conditional_entropy q₁ hq₁ hq₁sum Prod.snd
    (fun z => Ds z.1) Yb (fun z => Cs z.1) Fc (fun z => Js z.1) (fun z => P₀ z.1)
    (fun z => W₀ z.1) cD cG cFJ fl
    (fun z hz => hCD z.1 (hsupp z hz).1)
    (fun z hz => hCY z.1 z.2 (hsupp z hz).1 (hsupp z hz).2)
    (fun z hz => hCFJ z.1 z.2 (hsupp z hz).1 (hsupp z hz).2)
    (fun z hz => hF z.1 z.2 (hsupp z hz).1 (hsupp z hz).2)
    hcred1 hcoarse1 hpredD1 hpredX1
  simp only at hinc
  set q₂ := resampledTable q₁ (fun z => (Fc z, Js z.1)) Yb with hq₂def
  have hq₂ : ∀ z, 0 ≤ q₂ z := resampledTable_nonneg q₁ hq₁ _ Yb
  -- old variables keep their entropies under the resampling
  have hHTD : conditional (tableMeasure q₂) (fun z => z.1.2)
      (fun z => (Ds z.1.1, Js z.1.1)) =
      conditional (tableMeasure q₁) Prod.snd (fun z => (Ds z.1, Js z.1)) :=
    conditional_resampling_old q₁ hq₁ (fun z => (Fc z, Js z.1)) Yb Prod.snd
      (fun z => (Ds z.1, Js z.1))
  have hS : conditional (tableMeasure q₂) (fun z => Cs z.1.1)
      (fun z => (z.1.2, Js z.1.1)) =
      conditional (tableMeasure q₁) (fun z => Cs z.1) (fun z => (z.2, Js z.1)) :=
    conditional_resampling_old q₁ hq₁ (fun z => (Fc z, Js z.1)) Yb (fun z => Cs z.1)
      (fun z => (z.2, Js z.1))
  -- (F) the weight change
  have hwG : ∑ z, q₂ z * wG z.2 = ∑ z, q₁ z * wG (Yb z) :=
    resampled_expectation_new q₁ hq₁ _ Yb wG
  have hwD : ∑ z, q₁ z * wD (Ds z.1) = ∑ ω, p ω * wD (Ds ω) := hexp₁ (fun ω => wD (Ds ω))
  have hwgap : ∑ ω, p ω * wD (Ds ω) - ∑ z, q₂ z * wG z.2 ≤ dd * h + eW := by
    rw [hwG, ← hwD, ← Finset.sum_sub_distrib]
    have hpt' : ∀ z, q₁ z * wD (Ds z.1) - q₁ z * wG (Yb z) ≤ q₁ z * (dd * h + eW) := by
      intro z
      rcases (hq₁ z).eq_or_lt with h0 | hz
      · simp [← h0]
      · rw [← mul_sub]
        exact mul_le_mul_of_nonneg_left
          (hweight z.1 z.2 (hsupp z hz).1 (hsupp z hz).2) hz.le
    calc ∑ z, (q₁ z * wD (Ds z.1) - q₁ z * wG (Yb z)) ≤ ∑ z, q₁ z * (dd * h + eW) :=
          Finset.sum_le_sum fun z _ => hpt' z
      _ = dd * h + eW := by rw [← Finset.sum_mul, hq₁sum, one_mul]
  -- (G) the classical bound in natural units
  simp only at hclassical
  rw [hS] at hclassical
  -- (H) combine in natural units
  set HJ := entropy (tableMeasure p) Js with hHJ
  set logN := ∑ ω, p ω * Real.log ((cls (Js ω)).card : ℝ) with hlogN
  set wDe := ∑ ω, p ω * wD (Ds ω) with hwDe
  set wGe := ∑ z, q₂ z * wG z.2 with hwGe
  set ge := ∑ ω, p ω * g (Js ω) with hge
  set HTG2 := conditional (tableMeasure q₂) (fun z => z.1.2) (fun z => (z.2, Js z.1.1))
    with hHTG2
  set S1 := conditional (tableMeasure q₁) (fun z => Cs z.1) (fun z => (z.2, Js z.1)) with hS1
  set HTD1 := conditional (tableMeasure q₁) Prod.snd (fun z => (Ds z.1, Js z.1)) with hHTD1
  set Pobs := entropy (tableMeasure p) Os + (1 / 2 : ℝ) * conditional (tableMeasure p) Os Ds +
    (3 / 2 : ℝ) * ∑ ω, p ω * Real.log (mass (Os ω)) with hPobs
  have hsat' : HJ + logN + (3 / 2 : ℝ) * logm + ((1 / 2 : ℝ) * ge + 2 * β * h - Δ) * ℓ ≤
      Pobs + (ℓ / 2) * wDe := by
    have e : ((HJ + logN + (3 / 2 : ℝ) * logm) / ℓ + (1 / 2 : ℝ) * ge + 2 * β * h - Δ) * ℓ =
        HJ + logN + (3 / 2 : ℝ) * logm + ((1 / 2 : ℝ) * ge + 2 * β * h - Δ) * ℓ := by
      field_simp <;> ring
    have := hsat
    simp only at this
    rw [e] at this
    exact this
  have hclass' : wGe * ℓ + HTG2 + 2 * S1 ≤ (ge + 2 * γ * h + eT) * ℓ := by
    have e : (wGe + (HTG2 + 2 * S1) / ℓ) * ℓ = wGe * ℓ + HTG2 + 2 * S1 := by
      field_simp <;> ring
    have h' := mul_le_mul_of_nonneg_right hclassical hℓ.le
    rw [e] at h'
    exact h'
  rw [hHTD] at hinc
  have hkey : kf * ℓ + (4 * β - 2 * γ) * h * ℓ - 2 * Δ * ℓ -
      (2 * ((1 / 2 : ℝ) * Real.log CJ + (3 / 2 : ℝ) * Real.log Cm + Real.log CQ +
          (1 / 2 : ℝ) * Real.log CZ + e₃ + (1 / 2 : ℝ) * e₄) + eT * ℓ +
        (α * ℓ + (Real.log C0 + Real.log CWD + Real.log CWX + Real.log CY)) + eW * ℓ) ≤
      k * ℓ := by
    have hw := mul_le_mul_of_nonneg_right hwgap hℓ.le
    ring_nf at hbridge hcoh hinc hsat' hclass' hw ⊢
    linarith
  have e : (kf + (4 * β - 2 * γ) * h - 2 * Δ -
      (2 * (((1 / 2 : ℝ) * Real.log CJ + (3 / 2 : ℝ) * Real.log Cm + Real.log CQ +
          (1 / 2 : ℝ) * Real.log CZ + e₃ + (1 / 2 : ℝ) * e₄) / ℓ) + eT +
        (α + (Real.log C0 + Real.log CWD + Real.log CWX + Real.log CY) / ℓ) + eW)) * ℓ =
      kf * ℓ + (4 * β - 2 * γ) * h * ℓ - 2 * Δ * ℓ -
      (2 * ((1 / 2 : ℝ) * Real.log CJ + (3 / 2 : ℝ) * Real.log Cm + Real.log CQ +
          (1 / 2 : ℝ) * Real.log CZ + e₃ + (1 / 2 : ℝ) * e₄) + eT * ℓ +
        (α * ℓ + (Real.log C0 + Real.log CWD + Real.log CWX + Real.log CY)) + eW * ℓ) := by
    field_simp <;> ring
  rw [← e] at hkey
  exact le_of_mul_le_mul_right hkey hℓ

end Main

end Submission.Obl.br3_critical_packet_forced_root_reduction.Cell
