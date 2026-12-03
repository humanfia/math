import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.Conditioning
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.EarlyBoundary
import Submission.Obl.br3_forced_root_gap_rate_improvement.UniformNormalPrediction

/-!
# The prepared start of a cut

From a chain state at time `t` (a test of deficit at most `δ` with an incoming credit on an
extended law of its table) and the literal menu of possible earlier contributors, construct
the actual conditioned law on which the cut is prepared (paper Section 11, "Constructing the
finite cut", up to the fixed normal table):

1. the early elongated event (`forced_elongated_event_early`, probability `≥ 1/2`);
2. a smaller-depth bin of width `η` (`exists_good_tag`, the weighted tag rule: probability
   `≥ 1/(2N)` with `N` the number of bins, deficit controlled by the average);
3. the physical buffer of every possible contributor (`exists_physical_buffered_event`,
   `≥ 3/4`), which fixes the grid shift and the finite menu of coarse keys;
4. the uniform normal predictor on that menu (`exists_uniform_normal_predictor`, `≥ 3/4`);
5. the incoming credit retained on the good key fibers (`exists_retained_condition`).

The output law is `x.condition E` on the state's own sample space; it exposes the event
mass, the conditioned deficit (`≤ 100 δ`), the shape, buffer and predicted-normal properties
on its support, and the retained pointwise credit (factor `128 N / 9`).
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Chain

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information (fiberMass)
open Submission.Lib.BR3PacketScore

/-- The smaller-depth bin of an aperture (bins of width `η` up to depth `u`). -/
noncomputable def depthBinTag (η u : ℝ) {k : ℕ} (D : Fin k → Aperture) (j : Fin k) :
    Fin (⌊u / η⌋₊ + 1) :=
  ⟨min ⌊(D j).b / η⌋₊ ⌊u / η⌋₊, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem depthBinTag_spec {η u : ℝ} (hη : 0 < η) {k : ℕ} {D : Fin k → Aperture} {j : Fin k}
    (hb0 : 0 ≤ (D j).b) (hbu : (D j).b ≤ u) {n : Fin (⌊u / η⌋₊ + 1)}
    (hn : depthBinTag η u D j = n) :
    (n : ℝ) * η ≤ (D j).b ∧ (D j).b ≤ (n : ℝ) * η + η := by
  have hle : ⌊(D j).b / η⌋₊ ≤ ⌊u / η⌋₊ :=
    Nat.floor_mono (div_le_div_of_nonneg_right hbu hη.le)
  have hval : (n : ℕ) = ⌊(D j).b / η⌋₊ := by
    rw [← hn]
    show min ⌊(D j).b / η⌋₊ ⌊u / η⌋₊ = ⌊(D j).b / η⌋₊
    exact min_eq_left hle
  have hx : 0 ≤ (D j).b / η := div_nonneg hb0 hη.le
  have h1 := Nat.floor_le hx
  have h2 := Nat.lt_floor_add_one ((D j).b / η)
  rw [← hval] at h1 h2
  constructor
  · rw [le_div_iff₀ hη] at h1; linarith
  · rw [div_lt_iff₀ hη] at h2; linarith

/-- One conditioning step of the deficit bookkeeping. -/
theorem deficit_step {d D L δ t p q : ℝ} (hlo : -(δ * t) ≤ d) (hd : d ≤ D) (hL0 : 0 ≤ L)
    (hL : L ≤ δ) (hδ : 0 ≤ δ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hq : 0 < q) (hqp : q ≤ p) :
    (d + L + δ * t) / p ≤ (D + 2 * δ) / q := by
  have hnum0 : 0 ≤ d + L + δ * t := by linarith
  have hδt : δ * t ≤ δ := by nlinarith
  have hnum : d + L + δ * t ≤ D + 2 * δ := by linarith
  exact div_le_div₀ (by linarith) hnum hq hqp

/-- **The prepared start of a cut, from the elongated event.** -/
theorem exists_prepared_start_core {γ β α h η : ℝ}
    (hG : PacketGrowth γ β)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hh : 0 < h) (hη : 0 < η) {lam : ℝ} (hlamh : lam ≤ h)
    (hmargin : 40 * h + 4 * η < 2 * γ * (α / 4)) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ B : ClassBounds, B.Valid →
      ∀ C : ℝ, 1 ≤ C → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ T : ScoreTest, T.Valid B γ →
        T.system.ε < ε₀ → 2 * h ≤ T.system.t → T.system.t ≤ 1 →
        (1 / 2 : ℝ) ≤ T.eventProb (fun _ j =>
          (T.system.HP - T.system.t) / 2 - lam - lam ≤ (T.aperture j).a ∧
          (T.aperture j).a ≤ (T.system.HP - T.system.t) / 2 ∧
          α / 4 ≤ (T.aperture j).a - (T.aperture j).b) → T.deficit γ β ≤ δ →
        ∀ (Ω : Type) [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
          (x : ExtendedLaw T.system T.aperture Ω), x.physicalTable = T.law →
        ∀ {Key Wt : Type} [DecidableEq Key] [DecidableEq Wt] (key : Ω → Key)
          (fine : Ω → Wt) {uc : ℝ}, 0 ≤ uc →
          (∀ ω, 0 < x.probability ω →
            fiberMass x.probability (fun v => (fine v, key v)) (fine ω, key ω) ≤
              uc * fiberMass x.probability key (key ω)) →
        ∀ {Tm : Type} [Fintype Tm] (cT : Tm → ℝ) (VT YT : Tm → E2)
          (possible : Ω → Tm → Prop) {θ : ℝ}, θ ≤ h →
          (∀ ω i, possible ω i →
            cT i = PacketSystem.earlierCenter T.system (T.system.t - 2 * h)
              (T.system.c (x.site ω)) ∧
            ‖VT i - T.system.W (x.site ω)‖ ≤
              C * T.system.ε ^ ((T.system.HP - T.system.t) / 2) ∧
            ‖YT i + (T.system.c (x.site ω) - cT i) • VT i - T.system.Y (x.site ω)‖ ≤
              C * T.system.ε ^ ((T.system.t - 2 * h) + (T.system.HP - T.system.t) / 2 +
                h - θ)) →
        ∃ (j : Fin 16) (b₀ : ℝ)
          (M : BufferedMenu T.system cT VT YT C (T.system.t - 2 * h)
            ((T.system.HP - T.system.t) / 2) j)
          (predict : Fin M.count → Fin T.labels)
          (E : Ω → Prop) (_ : DecidablePred E) (hE : 0 < x.eventMass E),
          (∃ n : ℕ, n ≤ ⌊((T.system.HP - T.system.t) / 2) / η⌋₊ ∧ b₀ = (n : ℝ) * η) ∧
          9 / (128 * ((⌊((T.system.HP - T.system.t) / 2) / η⌋₊ : ℝ) + 1)) ≤ x.eventMass E ∧
          ((x.condition E hE).toTest T.rootBound).deficit γ β ≤ 100 * δ ∧
          (∀ ω, 0 < (x.condition E hE).probability ω →
            b₀ ≤ (T.aperture (x.label ω)).b ∧ (T.aperture (x.label ω)).b ≤ b₀ + η ∧
            (T.system.HP - T.system.t) / 2 - 2 * lam ≤ (T.aperture (x.label ω)).a ∧
            (T.aperture (x.label ω)).a ≤ (T.system.HP - T.system.t) / 2 ∧
            α / 4 ≤ (T.aperture (x.label ω)).a - (T.aperture (x.label ω)).b ∧
            (∀ i, possible ω i → M.source i = M.output (x.site ω)) ∧
            apertureNormalsNear T.system.ε (4 * h) T.aperture
              (predict (M.output (x.site ω))) (x.label ω)) ∧
          (∀ ω, 0 < (x.condition E hE).probability ω →
            fiberMass (x.condition E hE).probability (fun v => (fine v, key v))
                (fine ω, key ω) ≤
              (uc * (128 * ((⌊((T.system.HP - T.system.t) / 2) / η⌋₊ : ℝ) + 1) / 9)) *
                fiberMass (x.condition E hE).probability key (key ω)) := by
  classical
  obtain ⟨δpr, hδpr, hpred⟩ := ExtendedLaw.exists_uniform_normal_predictor (h := h) (η := η)
    (e₀ := α / 4) hG hγ0 hγ1 hh hη.le hmargin
  refine ⟨δpr / 24, by positivity, ?_⟩
  intro δ hδ hδ₀ B hB C hC
  obtain ⟨εpr, hεpr, hpred'⟩ := hpred B hB C hC
  obtain ⟨εG, hεG, hup⟩ := hG B hB δ hδ
  obtain ⟨εc, hεc, hcond⟩ := ExtendedLaw.condition_deficit_le hG hB hδ
  -- precision for the logarithmic costs
  set Nmax : ℝ := B.Hhi / (2 * η) + 2 with hNmax
  set L : ℝ := max ((3 / 2) * Real.log 2 / δ) (Real.log Nmax / δ) with hL
  refine ⟨min (min εpr εpr) (min (min εG εc) (Real.exp (-L))), by positivity, ?_⟩
  intro T hT hε hrt ht1 hel1 hdef Ω _ _ _ x hx Key Wt _ _ key fine uc huc hcredit Tm _
    cT VT YT possible θ hθ hprox
  -- basic facts
  have hS := hT.1
  have hK := hT.2.1
  have hε0 : 0 < T.system.ε := hS.1
  have hℓ : 0 < T.system.ℓ := PacketSystem.ℓ_pos_of_inClass hS
  have ht0 : 0 < T.system.t := PacketSystem.duration_pos hB hS
  have hεpr : T.system.ε < εpr := hε.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hεG : T.system.ε < εG :=
    hε.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hεc : T.system.ε < εc :=
    hε.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hεL : T.system.ε < Real.exp (-L) :=
    hε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hLℓ : L < T.system.ℓ := by
    have hh' := Real.log_lt_log hε0 hεL
    rw [Real.log_exp, Submission.Obl.br3_packet_preliminary_rate.PacketSystem.log_eps_eq hS]
      at hh'
    linarith
  have hlog2 : (3 / 2 : ℝ) * Real.log 2 / T.system.ℓ ≤ δ := by
    rw [div_le_iff₀ hℓ]
    have : (3 / 2 : ℝ) * Real.log 2 / δ < T.system.ℓ := (le_max_left _ _).trans_lt hLℓ
    rw [div_lt_iff₀ hδ] at this
    linarith
  set N : ℕ := ⌊((T.system.HP - T.system.t) / 2) / η⌋₊ + 1 with hNdef
  have hN1 : (1 : ℝ) ≤ N := by rw [hNdef]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌊((T.system.HP - T.system.t) / 2) / η⌋₊]
  have hNmaxN : (N : ℝ) ≤ Nmax := by
    have hHP : T.system.HP ≤ B.Hhi := hS.2.2.2.2.1
    have hfl : (⌊((T.system.HP - T.system.t) / 2) / η⌋₊ : ℝ) ≤
        ((T.system.HP - T.system.t) / 2) / η := Nat.floor_le (by
          apply div_nonneg _ hη.le
          have := hS.2.2.2.2.2.2.1
          linarith)
    have h2 : ((T.system.HP - T.system.t) / 2) / η ≤ B.Hhi / (2 * η) := by
      rw [div_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    rw [hNdef, hNmax]
    push_cast
    linarith
  have hlogN : Real.log N / T.system.ℓ ≤ δ := by
    rw [div_le_iff₀ hℓ]
    have h1 : Real.log N ≤ Real.log Nmax := Real.log_le_log (by linarith) hNmaxN
    have : Real.log Nmax / δ < T.system.ℓ := (le_max_right _ _).trans_lt hLℓ
    rw [div_lt_iff₀ hδ] at this
    linarith
  -- the uniform lower deficit bound
  have hlowT : ∀ T' : ScoreTest, T'.system = T.system →
      T'.Valid B γ → -(δ * T.system.t) ≤ T'.deficit γ β := by
    intro T' hsys hT'
    have hℓ' : 0 < T'.system.ℓ := PacketSystem.ℓ_pos_of_inClass hT'.1
    have hsc := hup T'.system hT'.1 (by rw [hsys]; exact hεG) T'.rootBound
      hT'.2.1 T'.labels T'.law T'.aperture hT'.2.2
    have h1 := ScoreTest.deficit_ge_of_score_le (T := T') (γ := γ) (β := β) (η := δ) hℓ' hsc
    rw [hsys] at h1
    exact h1
  have hxT : x.toTest T.rootBound = T := by
    unfold ExtendedLaw.toTest
    rw [hx]
  -- 1. the early elongated event
  let Ael : Ω → Prop := fun ω =>
    (T.system.HP - T.system.t) / 2 - lam - lam ≤ (T.aperture (x.label ω)).a ∧
      (T.aperture (x.label ω)).a ≤ (T.system.HP - T.system.t) / 2 ∧
      α / 4 ≤ (T.aperture (x.label ω)).a - (T.aperture (x.label ω)).b
  have hAel : (1 / 2 : ℝ) ≤ x.eventMass Ael := by
    have := eventMass_eq_eventProb x hx (fun _ j =>
      (T.system.HP - T.system.t) / 2 - lam - lam ≤ (T.aperture j).a ∧
        (T.aperture j).a ≤ (T.system.HP - T.system.t) / 2 ∧
        α / 4 ≤ (T.aperture j).a - (T.aperture j).b)
    rw [this]
    exact hel1
  have hAel0 : 0 < x.eventMass Ael := lt_of_lt_of_le (by norm_num) hAel
  have hL2 : 0 ≤ (3 / 2 : ℝ) * Real.log 2 / T.system.ℓ := by positivity
  let x₁ := x.condition Ael hAel0
  have hd₁ : (x₁.toTest T.rootBound).deficit γ β ≤ 6 * δ := by
    have h1 := hcond T.system hS hεc T.rootBound hK T.labels T.aperture Ω x Ael hAel0
    rw [hxT] at h1
    have h2 := deficit_step (hlowT T rfl hT) hdef hL2 hlog2 hδ.le ht0.le ht1
      (by norm_num : (0 : ℝ) < 1 / 2) hAel
    have h3 : (δ + 2 * δ) / (1 / 2 : ℝ) = 6 * δ := by ring
    rw [h3] at h2
    exact h1.trans h2
  -- 2. the smaller-depth bin (weighted tag rule)
  have hT₁ : (x₁.toTest T.rootBound).Valid B γ := ExtendedLaw.toTest_valid x₁ hS hK
  let tag : Fin T.system.m → Fin T.labels → Fin N := fun _ j =>
    depthBinTag η ((T.system.HP - T.system.t) / 2) T.aperture j
  have hNe : Nonempty (Fin N) := ⟨⟨0, by rw [hNdef]; omega⟩⟩
  obtain ⟨n, hnprob, hndef⟩ := exists_good_tag hT₁ tag (by positivity : (0 : ℝ) ≤ 6 * δ) hδ
    hd₁ (by
      intro n hn
      have hv := ScoreTest.valid_condTag hT₁ tag hn
      have h1 := hlowT ((x₁.toTest T.rootBound).condTag tag n) rfl hv
      have hδt : δ * T.system.t ≤ δ := by nlinarith only [hδ, ht1]
      linarith only [h1, hδt])
  rw [Fintype.card_fin] at hnprob hndef
  let Abin : Ω → Prop := fun ω => tag (x₁.site ω) (x₁.label ω) = n
  have hAbin1 : x₁.eventMass Abin = (x₁.toTest T.rootBound).tagProb tag n :=
    eventMass_tag_eq (T := x₁.toTest T.rootBound) x₁ rfl tag n
  have hAbin0 : 0 < x₁.eventMass Abin := by
    rw [hAbin1]
    exact lt_of_lt_of_le (by positivity) hnprob
  have hd₂' : ((x₁.condition Abin hAbin0).toTest T.rootBound).deficit γ β ≤ 16 * δ := by
    have e3 : ((x₁.condition Abin hAbin0).toTest T.rootBound).deficit γ β =
        ((x₁.toTest T.rootBound).condTag tag n).deficit γ β := by
      exact congrArg (fun T' : ScoreTest => T'.deficit γ β)
        (condition_tag_toTest' (T := x₁.toTest T.rootBound) x₁ rfl tag n Abin
          (fun _ => Iff.rfl) hAbin0)
    rw [e3]
    refine hndef.trans ?_
    change 2 * (6 * δ) + δ + 3 * Real.log N / T.system.ℓ ≤ 16 * δ
    have : 3 * Real.log N / T.system.ℓ ≤ 3 * δ := by
      have h3 : 3 * Real.log N / T.system.ℓ = 3 * (Real.log N / T.system.ℓ) := by ring
      rw [h3]
      linarith only [hlogN]
    linarith only [this]
  -- the law conditioned on both
  let A₂ : Ω → Prop := fun ω => Ael ω ∧ Abin ω
  have hA₂ : x.eventMass A₂ = x₁.eventMass Abin * x.eventMass Ael := by
    have := eventMass_condition x Ael hAel0 Abin
    rw [this, div_mul_cancel₀ _ hAel0.ne']
  have hA₂0 : 0 < x.eventMass A₂ := by rw [hA₂]; positivity
  let x₂ := x.condition A₂ hA₂0
  have hd₂ : (x₂.toTest T.rootBound).deficit γ β ≤ 16 * δ := by
    rw [← toTest_condition_condition x Ael hAel0 Abin hAbin0 hA₂0]
    exact hd₂'
  -- 3. the physical buffer
  obtain ⟨j, Abuf, hAbuf, hbufkey⟩ := ExtendedLaw.exists_physical_buffered_event x₂ hS cT VT YT
    possible (C := C) (r := T.system.t - 2 * h) (u := (T.system.HP - T.system.t) / 2) (h := h)
    (θ := θ) (by linarith) hθ (fun ω i hi => hprox ω i hi)
  let Abuf' : Ω → Prop := fun ω => ω ∈ Abuf
  have hAbuf0 : 0 < x₂.eventMass Abuf' := lt_of_lt_of_le (by norm_num) hAbuf
  let A₃ : Ω → Prop := fun ω => A₂ ω ∧ Abuf' ω
  have hA₃ : x.eventMass A₃ = x₂.eventMass Abuf' * x.eventMass A₂ := by
    have := eventMass_condition x A₂ hA₂0 Abuf'
    rw [this, div_mul_cancel₀ _ hA₂0.ne']
  have hA₃0 : 0 < x.eventMass A₃ := by rw [hA₃]; positivity
  let x₃ := x.condition A₃ hA₃0
  have hd₃ : (x₃.toTest T.rootBound).deficit γ β ≤ 24 * δ := by
    rw [← toTest_condition_condition x A₂ hA₂0 Abuf' hAbuf0 hA₃0]
    have h1 := hcond T.system hS hεc T.rootBound hK T.labels T.aperture Ω x₂ Abuf' hAbuf0
    have h2 := deficit_step (hlowT (x₂.toTest T.rootBound) rfl (ExtendedLaw.toTest_valid x₂ hS hK)) hd₂ hL2 hlog2
      hδ.le ht0.le ht1 (by norm_num : (0 : ℝ) < 3 / 4) hAbuf
    have h3 : (16 * δ + 2 * δ) / (3 / 4 : ℝ) = 24 * δ := by ring
    rw [h3] at h2
    exact h1.trans h2
  -- 4. the menu and the uniform normal predictor
  let M : BufferedMenu T.system cT VT YT C (T.system.t - 2 * h)
      ((T.system.HP - T.system.t) / 2) j :=
    finiteMenu (bufferedUnionKey T.system cT VT YT C (T.system.t - 2 * h)
      ((T.system.HP - T.system.t) / 2) j)
  have hsupp₃ : ∀ ω, 0 < x₃.probability ω → A₃ ω ∧ 0 < x.probability ω :=
    fun ω hω => x.condition_support A₃ hA₃0 hω
  have hbin_spec : ∀ ω, 0 < x.probability ω → Abin ω →
      (n : ℝ) * η ≤ (T.aperture (x.label ω)).b ∧
        (T.aperture (x.label ω)).b ≤ (n : ℝ) * η + η := by
    intro ω hω hb
    obtain ⟨hadm, -, -⟩ := x.support ω hω
    exact depthBinTag_spec hη hadm.1 (hadm.2.1.trans hadm.2.2) hb
  obtain ⟨ω₃, hω₃⟩ : ∃ ω, 0 < x₃.probability ω := by
    by_contra hcon
    push Not at hcon
    have h1 := x₃.total
    have h2 : (∑ ω, x₃.probability ω) ≤ 0 := Finset.sum_nonpos (fun ω _ => hcon ω)
    linarith
  obtain ⟨⟨⟨hel₃, hbin₃⟩, -⟩, hpos₃⟩ := hsupp₃ ω₃ hω₃
  have hb₃ := hbin_spec ω₃ hpos₃ hbin₃
  have hadm₃ := (x.support ω₃ hpos₃).1
  have hb₀0 : 0 ≤ (n : ℝ) * η := by positivity
  have hb₀u : (n : ℝ) * η ≤ (T.system.HP - T.system.t) / 2 :=
    hb₃.1.trans (hadm₃.2.1.trans hadm₃.2.2)
  have he₀ : α / 4 ≤ (T.system.HP - T.system.t) / 2 - (n : ℝ) * η := by
    have := hel₃.2.2
    have := hel₃.2.1
    linarith [hb₃.1]
  obtain ⟨predict, hApred⟩ := hpred' T.system hS hεpr T.rootBound hK (T.system.t - 2 * h)
    ((T.system.HP - T.system.t) / 2) ((n : ℝ) * η) (by linarith) (by ring) rfl hb₀0 hb₀u he₀
    Tm cT VT YT j M T.labels T.aperture Ω x₃
    (hd₃.trans (by linarith [hδ₀])) (by
      intro ω hω
      obtain ⟨⟨⟨hel', hbin'⟩, -⟩, hpos'⟩ := hsupp₃ ω hω
      have hb' := hbin_spec ω hpos' hbin'
      refine ⟨hb'.1, hb'.2, ?_⟩
      change (T.system.HP - T.system.t) / 2 - 2 * h ≤ (T.aperture (x.label ω)).a
      have := hel'.1
      linarith [hlamh])
  let Apred : Ω → Prop := fun ω => apertureNormalsNear T.system.ε (4 * h) T.aperture
    (predict (M.output (x.site ω))) (x.label ω)
  have hApred' : (3 / 4 : ℝ) ≤ x₃.eventMass Apred := by
    rw [eventMass_congr x₃ Apred _ (fun _ => Iff.rfl)]
    exact hApred
  have hApred0 : 0 < x₃.eventMass Apred := lt_of_lt_of_le (by norm_num) hApred'
  let A₄ : Ω → Prop := fun ω => A₃ ω ∧ Apred ω
  have hA₄ : x.eventMass A₄ = x₃.eventMass Apred * x.eventMass A₃ := by
    have := eventMass_condition x A₃ hA₃0 Apred
    rw [this, div_mul_cancel₀ _ hA₃0.ne']
  have hA₄0 : 0 < x.eventMass A₄ := by rw [hA₄]; positivity
  let x₄ := x.condition A₄ hA₄0
  have hd₄ : (x₄.toTest T.rootBound).deficit γ β ≤ 35 * δ := by
    rw [← toTest_condition_condition x A₃ hA₃0 Apred hApred0 hA₄0]
    have h1 := hcond T.system hS hεc T.rootBound hK T.labels T.aperture Ω x₃ Apred hApred0
    have h2 := deficit_step (hlowT (x₃.toTest T.rootBound) rfl (ExtendedLaw.toTest_valid x₃ hS hK)) hd₃ hL2 hlog2
      hδ.le ht0.le ht1 (by norm_num : (0 : ℝ) < 3 / 4) hApred'
    have h3 : (24 * δ + 2 * δ) / (3 / 4 : ℝ) ≤ 35 * δ := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith only [hδ]
    exact h1.trans (h2.trans h3)
  have hNpos : (0 : ℝ) < N := by linarith
  have hA₄mass : 9 / (64 * (N : ℝ)) ≤ x.eventMass A₄ := by
    rw [hA₄, hA₃, hA₂, hAbin1]
    have h1 : 1 / (2 * (N : ℝ)) ≤ (x₁.toTest T.rootBound).tagProb tag n := hnprob
    have h2 : (9 / (64 * (N : ℝ))) = (3 / 4) * ((3 / 4) * ((1 / (2 * (N : ℝ))) * (1 / 2))) := by
      field_simp; ring
    rw [h2]
    have hp1 : (0 : ℝ) ≤ 1 / (2 * (N : ℝ)) := by positivity
    apply mul_le_mul hApred' _ (by positivity) (by positivity)
    apply mul_le_mul hAbuf _ (by positivity) (by positivity)
    exact mul_le_mul h1 hAel (by norm_num) (h1.trans' hp1 |>.trans le_rfl |> fun _ => by
      exact (hp1.trans h1))
  -- 5. retention of the incoming credit
  obtain ⟨good, hgdec, hE, hEmass, hcred'⟩ := exists_retained_condition x key fine huc
    hcredit A₄ hA₄0 (z := 1 / 2) (by norm_num) (by norm_num)
  have hEratio : 0 < x₄.eventMass (fun ω => good (key ω)) := by
    rw [eventMass_condition x A₄ hA₄0]
    exact div_pos hE hA₄0
  have hEratio' : (1 / 2 : ℝ) ≤ x₄.eventMass (fun ω => good (key ω)) := by
    rw [eventMass_condition x A₄ hA₄0, le_div_iff₀ hA₄0]
    linarith
  refine ⟨j, (n : ℝ) * η, M, predict, _, _, hE, ⟨n, Nat.lt_succ_iff.mp n.isLt, rfl⟩,
    ?_, ?_, ?_, ?_⟩
  · -- the mass
    have h1 : 9 / (64 * (N : ℝ)) * (1 - 1 / 2) ≤ x.eventMass A₄ * (1 - 1 / 2) :=
      mul_le_mul_of_nonneg_right hA₄mass (by norm_num)
    have h2 : 9 / (128 * ((⌊((T.system.HP - T.system.t) / 2) / η⌋₊ : ℝ) + 1)) =
        9 / (64 * (N : ℝ)) * (1 - 1 / 2) := by
      rw [hNdef]; push_cast; field_simp; ring
    rw [h2]
    exact h1.trans hEmass
  · -- the deficit
    rw [← toTest_condition_condition x A₄ hA₄0 (fun ω => good (key ω)) hEratio hE]
    have h1 := hcond T.system hS hεc T.rootBound hK T.labels T.aperture Ω x₄
      (fun ω => good (key ω)) hEratio
    have h2 := deficit_step (hlowT (x₄.toTest T.rootBound) rfl (ExtendedLaw.toTest_valid x₄ hS hK)) hd₄ hL2 hlog2
      hδ.le ht0.le ht1 (by norm_num : (0 : ℝ) < 1 / 2) hEratio'
    have h3 : (35 * δ + 2 * δ) / (1 / 2 : ℝ) ≤ 100 * δ := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith only [hδ]
    exact h1.trans (h2.trans h3)
  · -- the support
    intro ω hω
    obtain ⟨⟨⟨⟨⟨hel', hbin'⟩, hbuf'⟩, hpred''⟩, -⟩, hpos'⟩ :=
      x.condition_support _ hE hω
    have hb' := hbin_spec ω hpos' hbin'
    refine ⟨hb'.1, hb'.2, by linarith [hel'.1], hel'.2.1, hel'.2.2, ?_, hpred''⟩
    intro i hi
    exact BufferedMenu.source_eq_output M (hbufkey ω hbuf' i hi)
  · -- the retained credit
    intro ω hω
    refine (hcred' ω hω).trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · have hpA : 0 < x.eventMass A₄ * (1 / 2) := by positivity
      rw [div_le_iff₀ hpA]
      have h1 : uc * (128 * ((⌊((T.system.HP - T.system.t) / 2) / η⌋₊ : ℝ) + 1) / 9) *
          (x.eventMass A₄ * (1 / 2)) ≥ uc * (128 * (N : ℝ) / 9) * (9 / (64 * (N : ℝ)) * (1 / 2)) := by
        have hN' : ((⌊((T.system.HP - T.system.t) / 2) / η⌋₊ : ℝ) + 1) = (N : ℝ) := by
          rw [hNdef]; push_cast; ring
        rw [hN']
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right hA₄mass (by norm_num)
      have h2 : uc * (128 * (N : ℝ) / 9) * (9 / (64 * (N : ℝ)) * (1 / 2)) = uc := by
        field_simp; ring
      linarith
    · exact Finset.sum_nonneg fun v _ => by
        split_ifs
        · exact (x.condition _ hE).nonneg v
        · exact le_rfl

/-- **The prepared start of a cut.** -/
theorem exists_prepared_start {γ β α κ h η : ℝ}
    (hG : PacketGrowth γ β) (hrel : CompositionRelForcedContract γ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hβ : γ / 2 < β) (hκ : 0 < κ) (hκ3 : κ ≤ 3) (hα : 0 < α)
    (hh : 0 < h) (hη : 0 < η) {lam : ℝ} (hlam : 0 < lam) (hlamh : lam ≤ h)
    (h2lam : lam + lam ≤ α / 4)
    (hmargin : 40 * h + 4 * η < 2 * γ * (α / 4)) {rmin : ℝ} (hrmin : 0 < rmin) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ B : ClassBounds, B.Valid →
      ∀ C : ℝ, 1 ≤ C → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ T : ScoreTest, T.Valid B γ →
        T.system.ε < ε₀ → rmin ≤ T.system.t - 2 * h → T.system.t ≤ min α (κ / 4) →
        T.rootBound = PacketSystem.rootLevel T.system γ →
        PacketSystem.RootGap T.system γ α κ → T.deficit γ β ≤ δ →
        ∀ (Ω : Type) [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
          (x : ExtendedLaw T.system T.aperture Ω), x.physicalTable = T.law →
        ∀ {Key Wt : Type} [DecidableEq Key] [DecidableEq Wt] (key : Ω → Key)
          (fine : Ω → Wt) {uc : ℝ}, 0 ≤ uc →
          (∀ ω, 0 < x.probability ω →
            fiberMass x.probability (fun v => (fine v, key v)) (fine ω, key ω) ≤
              uc * fiberMass x.probability key (key ω)) →
        ∀ {Tm : Type} [Fintype Tm] (cT : Tm → ℝ) (VT YT : Tm → E2)
          (possible : Ω → Tm → Prop) {θ : ℝ}, θ ≤ h →
          (∀ ω i, possible ω i →
            cT i = PacketSystem.earlierCenter T.system (T.system.t - 2 * h)
              (T.system.c (x.site ω)) ∧
            ‖VT i - T.system.W (x.site ω)‖ ≤
              C * T.system.ε ^ ((T.system.HP - T.system.t) / 2) ∧
            ‖YT i + (T.system.c (x.site ω) - cT i) • VT i - T.system.Y (x.site ω)‖ ≤
              C * T.system.ε ^ ((T.system.t - 2 * h) + (T.system.HP - T.system.t) / 2 +
                h - θ)) →
        ∃ (j : Fin 16) (b₀ : ℝ)
          (M : BufferedMenu T.system cT VT YT C (T.system.t - 2 * h)
            ((T.system.HP - T.system.t) / 2) j)
          (predict : Fin M.count → Fin T.labels)
          (E : Ω → Prop) (_ : DecidablePred E) (hE : 0 < x.eventMass E),
          (∃ n : ℕ, n ≤ ⌊((T.system.HP - T.system.t) / 2) / η⌋₊ ∧ b₀ = (n : ℝ) * η) ∧
          9 / (128 * ((⌊((T.system.HP - T.system.t) / 2) / η⌋₊ : ℝ) + 1)) ≤ x.eventMass E ∧
          ((x.condition E hE).toTest T.rootBound).deficit γ β ≤ 100 * δ ∧
          (∀ ω, 0 < (x.condition E hE).probability ω →
            b₀ ≤ (T.aperture (x.label ω)).b ∧ (T.aperture (x.label ω)).b ≤ b₀ + η ∧
            (T.system.HP - T.system.t) / 2 - 2 * lam ≤ (T.aperture (x.label ω)).a ∧
            (T.aperture (x.label ω)).a ≤ (T.system.HP - T.system.t) / 2 ∧
            α / 4 ≤ (T.aperture (x.label ω)).a - (T.aperture (x.label ω)).b ∧
            (∀ i, possible ω i → M.source i = M.output (x.site ω)) ∧
            apertureNormalsNear T.system.ε (4 * h) T.aperture
              (predict (M.output (x.site ω))) (x.label ω)) ∧
          (∀ ω, 0 < (x.condition E hE).probability ω →
            fiberMass (x.condition E hE).probability (fun v => (fine v, key v))
                (fine ω, key ω) ≤
              (uc * (128 * ((⌊((T.system.HP - T.system.t) / 2) / η⌋₊ : ℝ) + 1) / 9)) *
                fiberMass (x.condition E hE).probability key (key ω)) := by
  obtain ⟨δel, hδel, hel⟩ := forced_elongated_event_early hγ0 hγ1 hβ hG hrel
    (α := α) (κ := κ) (h := lam) (rmin := rmin) (μ := lam) hlam hrmin hlam hκ hκ3 hα
  obtain ⟨δc, hδc, Hc⟩ := exists_prepared_start_core (α := α) hG hγ0 hγ1 hh hη hlamh hmargin
  refine ⟨min δel δc, lt_min hδel hδc, ?_⟩
  intro δ hδ hδ₀ B hB C hC
  obtain ⟨εel, hεel, hel'⟩ := hel B hB
  obtain ⟨εc, hεc, Hc'⟩ := Hc δ hδ (hδ₀.trans (min_le_right _ _)) B hB C hC
  refine ⟨min εel εc, lt_min hεel hεc, ?_⟩
  intro T hT hε hrt ht hcan hgap hdef
  have ht1 : T.system.t ≤ 1 := ht.trans ((min_le_right _ _).trans (by linarith))
  exact Hc' T hT (hε.trans_le (min_le_right _ _)) (by linarith [hrmin]) ht1
    (hel' T hT (hε.trans_le (min_le_left _ _)) (by linarith) ht h2lam hcan hgap
      (hdef.trans (hδ₀.trans (min_le_left _ _)))) hdef

end Submission.Obl.br3_forced_root_gap_rate_improvement.Chain
