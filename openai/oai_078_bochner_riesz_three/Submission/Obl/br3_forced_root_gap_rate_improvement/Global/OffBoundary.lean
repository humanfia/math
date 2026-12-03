-- Adapted from this LOT tree, obligation o139, session x0595, branch x0595 at 6d23a5f
-- (uniform-in-class form; earlier from session x0506, commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8)
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Global/OffBoundary.lean
-- Earlier provenance is retained below. The accepted o110 model is unchanged.

/-
Adapted from this LOT tree, obligation o133, session x0476, branch x0476
at af0f2896985e6bdce002d543f8a78aa79a492903, file Submission/Obl/br3_critical_rate_exclusion_of_normal_strip_l2/Global/OffBoundary.lean.
The model is imported from accepted o110; these are the inherited finite
composition and selection calculations. The physical contracts are not asserted.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.Composition
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.Selection
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.ForcedComposition

/-!
# Exclusion of a fixed uncertainty slack (paper, Lemma 10.3)

From the composition contract with its off-boundary local transport bound:
a fixed-shape test with `a + 2h ≤ u_r - 2R` (`r = t - 2h`) has deficit at least
`(2β - γ) h` up to errors (`deficit_ge_of_offBoundary`). Consequently, in a saturated
test the labels with `a ≤ u_t - h - μ` carry small probability
(`offBoundary_prob_small`).
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators

namespace CompositionData

variable {T : ScoreTest} (C : CompositionData T)

theorem A_le_Aall {γ : ℝ} {B' : ClassBounds} {d bstar R : ℝ} (hℓ : 0 < T.system.ℓ)
    (hbase : C.IsBase γ B' d bstar R) (J : Fin C.nJ) (hJ : 0 < C.p J) :
    C.A J ≤ C.Aall J := by
  obtain ⟨-, -, -, hN1, hNN, -, -⟩ := hbase.2.2.1 J hJ
  unfold A Aall
  have hlog : Real.log (C.N J) ≤ Real.log (C.Nall J) :=
    Real.log_le_log (by linarith) hNN
  have := div_le_div_of_nonneg_right hlog hℓ.le
  linarith

/-- A weighted sum over the localizers is monotone on the support of `p`. -/
theorem sum_p_mul_le {γ : ℝ} {B' : ClassBounds} {d bstar R : ℝ}
    (hbase : C.IsBase γ B' d bstar R) (f g : Fin C.nJ → ℝ)
    (hfg : ∀ J, 0 < C.p J → f J ≤ g J) :
    ∑ J, C.p J * f J ≤ ∑ J, C.p J * g J := by
  apply Finset.sum_le_sum
  intro J _
  rcases (hbase.1 J).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · exact mul_le_mul_of_nonneg_left (hfg J hpos) hpos.le

/-- The split, the local root comparison and the local growth bound give the
endpoint bound `P_t ≤ K* + Λ + 2R` whenever every local score is at most
`A_J + Λ + R`. -/
theorem nscore_le_Kstar {γ : ℝ} {B' : ClassBounds} {d bstar R Λ : ℝ} (hℓ : 0 < T.system.ℓ)
    (hbase : C.IsBase γ B' d bstar R)
    (hloc : ∀ J, 0 < C.p J → (C.loc J).nscore γ ≤ C.A J + Λ + R) :
    T.nscore γ ≤ C.Kstar bstar + Λ + 2 * R := by
  have hsplit := hbase.2.2.2
  have h1 := C.sum_p_mul_le hbase (fun J => (C.loc J).nscore γ) (fun J => C.A J + Λ + R) hloc
  have h2 := C.sum_p_mul_le hbase (fun J => C.A J) (fun J => C.Aall J)
    (C.A_le_Aall hℓ hbase)
  have hsum := hbase.2.1
  have h3 : ∑ J, C.p J * (C.A J + Λ + R) = ∑ J, C.p J * C.A J + (Λ + R) := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum]
    ring
  unfold Kstar
  linarith

/-- **Lemma 10.3, finite form.** An off-boundary cut of duration `2h`, together
with the universal bound for the earlier whole-class test, gives
`deficit ≥ (2β - γ) h - ν (t - 2h) - 3R`. -/
theorem deficit_ge_of_offBoundary {γ β ν h : ℝ} {B' Bₑ : ClassBounds} {bstar R : ℝ}
    (hℓ : 0 < T.system.ℓ) (hrel : C.IsRel γ B' Bₑ (2 * h) bstar R)
    (hoff : C.OffBoundary γ (2 * h) R)
    (hearlier : ∀ T' : ScoreTest, T'.Valid Bₑ γ → (PacketSystem.SameInput T.system) T'.system →
      -(ν * T'.system.t) ≤ T'.deficit γ β) :
    2 * β * h - γ * h - ν * (T.system.t - 2 * h) - 3 * R ≤ T.deficit γ β := by
  have hloc : ∀ J, 0 < C.p J → (C.loc J).nscore γ ≤ C.A J + γ * h + R := by
    intro J hJ
    have := hoff J hJ
    have e : γ * (2 * h) / 2 = γ * h := by ring
    rw [e] at this
    exact this
  have hP := C.nscore_le_Kstar hℓ hrel.1 hloc
  obtain ⟨Tall, hTall, hsame, ht, hK, hlow⟩ := hrel.2.1
  have hG := hearlier Tall hTall hsame
  have hG' : Tall.nscore γ ≤ T.rootBound + β * (T.system.t - 2 * h) +
      ν * (T.system.t - 2 * h) := by
    have e : Tall.deficit γ β = Tall.rootBound + β * Tall.system.t - Tall.nscore γ := rfl
    rw [e, ht, hK] at hG
    linarith
  have e2 : T.deficit γ β = T.rootBound + β * T.system.t - T.nscore γ := rfl
  rw [e2]
  have e3 : β * (T.system.t - 2 * h) = β * T.system.t - 2 * β * h := by ring
  linarith

end CompositionData

/-- **Saturated tests live near the uncertainty boundary** (Lemma 10.3).
For a fixed class, a cut length `2h`, an earlier-time margin `rmin`, a depth margin
`μ > 0` and a target probability `ϑ > 0`, there are a deficit tolerance and a
precision threshold below which every test of the class with deficit at most the
tolerance gives probability at most `ϑ` to its labels with `a ≤ u_t - h - μ`. -/
theorem offBoundary_prob_small_uniform {γ β : ℝ} (hβ : γ / 2 < β) (hG : PacketGrowth γ β)
    (hC : CompositionRelForcedContract γ) {h rmin μ ϑ : ℝ}
    (hh : 0 < h) (hrmin : 0 < rmin) (hμ : 0 < μ) (hϑ : 0 < ϑ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : ClassBounds, B.Valid →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ T : ScoreTest, T.Valid B γ → T.system.ε < ε₀ →
      rmin ≤ T.system.t - 2 * h → T.deficit γ β ≤ δ →
      T.eventProb (fun _ j => (T.aperture j).a ≤ (T.system.HP - T.system.t) / 2 - h - μ) ≤ ϑ := by
  classical
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = (2 * β - γ) * h := ⟨_, rfl⟩
  have hc₀pos : 0 < c₀ := by rw [hc₀]; exact mul_pos (by linarith) hh
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = c₀ / 3 := ⟨_, rfl⟩
  have hcpos : 0 < c := by rw [hc]; positivity
  refine ⟨ϑ * c / 3, by positivity, ?_⟩
  intro B hB
  obtain ⟨H₁, hH₁⟩ : ∃ H₁ : ℝ, H₁ = B.Hhi := ⟨_, rfl⟩
  have hH₁pos : 0 < H₁ := hH₁ ▸ hB.2.1.trans_le (hB.2.2.1.trans hB.2.2.2.1)
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = min (μ / 2) (c₀ / 12) := ⟨_, rfl⟩
  have hR : 0 < R := hRdef ▸ lt_min (by linarith) (by linarith)
  have hRμ : R ≤ μ / 2 := hRdef ▸ min_le_left _ _
  have hRc : R ≤ c₀ / 12 := hRdef ▸ min_le_right _ _
  obtain ⟨mn, hmn⟩ : ∃ mn : ℝ, mn = min (c₀ / 4) (ϑ * c / 3) := ⟨_, rfl⟩
  have hmn_pos : 0 < mn := hmn ▸ lt_min (by linarith) (by positivity)
  have hmn1 : mn ≤ c₀ / 4 := hmn ▸ min_le_left _ _
  have hmn2 : mn ≤ ϑ * c / 3 := hmn ▸ min_le_right _ _
  obtain ⟨ν, hνdef⟩ : ∃ ν : ℝ, ν = mn / (H₁ + 1) := ⟨_, rfl⟩
  have hν : 0 < ν := hνdef ▸ div_pos hmn_pos (by linarith)
  have hνH : ν * H₁ ≤ mn := by
    rw [hνdef, div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0 : ℝ) < H₁ + 1)]
    exact mul_le_mul_of_nonneg_left (by linarith) hmn_pos.le
  have hνH1 : ν * H₁ ≤ c₀ / 4 := hνH.trans hmn1
  have hνH2 : ν * H₁ ≤ ϑ * c / 3 := hνH.trans hmn2
  have hνH0 : 0 ≤ ν * H₁ := by positivity
  obtain ⟨B', Bₑ, hB', hBₑ, -, -, εC, hεC, hcontract⟩ :=
    hC B hB (2 * h) (by linarith) rmin hrmin R hR
  obtain ⟨εB, hεB, hGB⟩ := (PacketGrowth.deficit_ge hG) hB hν
  obtain ⟨εE, hεE, hGE⟩ := (PacketGrowth.deficit_ge hG) hBₑ hν
  -- the tag alphabet
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈H₁ / (2 * R)⌉₊ := ⟨_, rfl⟩
  have hRM : H₁ / 2 ≤ R * M := by
    have h1 : H₁ / (2 * R) ≤ (M : ℝ) := hM ▸ Nat.le_ceil _
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨card, hcard⟩ : ∃ card : ℝ,
      card = (Fintype.card (Option (Fin (M + 1) × Fin (M + 1))) : ℝ) := ⟨_, rfl⟩
  have hcard1 : 1 ≤ card := by
    rw [hcard]
    exact_mod_cast Fintype.card_pos
  have hlogcard : 0 ≤ Real.log card := Real.log_nonneg hcard1
  -- the precision threshold making the tag entropy cost small
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : ℝ, L₀ = (3 / 2 : ℝ) * Real.log card / (ϑ * c / 3) := ⟨_, rfl⟩
  have hL0' : (3 / 2 : ℝ) * Real.log card = L₀ * (ϑ * c / 3) := by
    rw [hL₀]; field_simp
  obtain ⟨εℓ, hεℓ⟩ : ∃ εℓ : ℝ, εℓ = Real.exp (-L₀) := ⟨_, rfl⟩
  have hεℓpos : 0 < εℓ := hεℓ ▸ Real.exp_pos _
  refine ⟨min (min εC εB) (min εE εℓ),
    lt_min (lt_min hεC hεB) (lt_min hεE hεℓpos), ?_⟩
  intro T hT hε ht hdef
  have hεC' : T.system.ε < εC := hε.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hεB' : T.system.ε < εB := hε.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hεE' : T.system.ε < εE := hε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεℓ' : T.system.ε < εℓ := hε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hℓ := PacketSystem.ℓ_pos_of_inClass hT.1
  have hHP : T.system.HP ≤ H₁ := hH₁ ▸ hT.1.2.2.2.2.1
  have htH : T.system.t ≤ H₁ := hT.1.2.2.2.2.2.2.1.trans hHP
  -- ℓ is large
  have hℓL : L₀ < T.system.ℓ := by
    have hε0 := hT.1.1
    have hlt : Real.log T.system.ε < -L₀ := by
      rw [← Real.log_exp (-L₀)]
      exact Real.log_lt_log hε0 (hεℓ ▸ hεℓ')
    have hl : T.system.ℓ = -Real.log T.system.ε := by
      unfold PacketSystem.ℓ
      rw [one_div, Real.log_inv]
    linarith
  have hlogterm : (3 / 2 : ℝ) * Real.log card / T.system.ℓ ≤ ϑ * c / 3 := by
    rw [div_le_iff₀ hℓ, hL0']
    have hpos : 0 ≤ ϑ * c / 3 := by positivity
    have := mul_le_mul_of_nonneg_right hℓL.le hpos
    linarith
  -- the tag
  let off : Fin T.labels → Prop := fun j =>
    (T.aperture j).a ≤ (T.system.HP - T.system.t) / 2 - h - μ
  let tag : Fin T.system.m → Fin T.labels → Option (Fin (M + 1) × Fin (M + 1)) :=
    fun _ j => if off j then some (depthBin R M (T.aperture j).b, depthBin R M (T.aperture j).a)
      else none
  have hevent : T.eventProb (fun O j => off j) =
      T.eventProb (fun O j => (tag O j).isSome = true) := by
    unfold ScoreTest.eventProb
    apply Finset.sum_congr rfl
    intro O _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : off j <;> simp [tag, hj]
  change T.eventProb (fun O j => off j) ≤ ϑ
  rw [hevent, ScoreTest.eventProb_eq_bad_tag_sum tag (fun x => x.isSome = true)]
  -- every conditional law: deficit at least `-ν H₁`
  have hall : ∀ x, 0 < T.tagProb tag x → -(ν * H₁) ≤ (T.condTag tag x).deficit γ β := by
    intro x hx
    have hv := ScoreTest.valid_condTag hT tag hx
    have h1 := hGB (T.condTag tag x) hv hεB'
    have h2 : ν * T.system.t ≤ ν * H₁ := mul_le_mul_of_nonneg_left htH hν.le
    change -(ν * T.system.t) ≤ _ at h1
    linarith
  -- off-boundary conditional laws: deficit at least `c₀ / 3`
  have hbad : ∀ x, x.isSome = true → 0 < T.tagProb tag x →
      c ≤ (T.condTag tag x).deficit γ β := by
    intro x hxs hx
    obtain ⟨⟨ib, ia⟩, rfl⟩ := Option.isSome_iff_exists.mp hxs
    have hv := ScoreTest.valid_condTag hT tag hx
    -- support of the conditional law
    have hsupp : ∀ O j, 0 < (T.condTag tag (some (ib, ia))).law O j →
        tag O j = some (ib, ia) ∧ 0 < T.law O j := by
      intro O j hpos
      change 0 < Submission.Lib.BR3PacketScore.tagTable T.law tag (some (ib, ia)) O j at hpos
      unfold Submission.Lib.BR3PacketScore.tagTable at hpos
      split_ifs at hpos with htag
      · exact ⟨htag, (div_pos_iff_of_pos_right hx).mp hpos⟩
      · exact absurd hpos (lt_irrefl 0)
    have hlabel : ∀ O j, 0 < (T.condTag tag (some (ib, ia))).law O j →
        off j ∧ depthBin R M (T.aperture j).b = ib ∧ depthBin R M (T.aperture j).a = ia ∧
        T.system.Admissible (T.aperture j) := by
      intro O j hpos
      obtain ⟨htag, hlaw⟩ := hsupp O j hpos
      have hadm := (hT.2.2.2.2 O j hlaw).1
      by_cases hoffj : off j
      · simp only [tag, hoffj, ite_true, Option.some.injEq, Prod.mk.injEq] at htag
        exact ⟨hoffj, htag.1, htag.2, hadm⟩
      · simp [tag, hoffj] at htag
    -- some support point
    have hex : ∃ O j, 0 < (T.condTag tag (some (ib, ia))).law O j := by
      by_contra hne
      push Not at hne
      have h1 := hv.2.2.2.1
      have : (∑ O, ∑ j, (T.condTag tag (some (ib, ia))).law O j) ≤ 0 :=
        Finset.sum_nonpos fun O _ => Finset.sum_nonpos fun j _ => hne O j
      linarith
    obtain ⟨O₀, j₀, hpos₀⟩ := hex
    obtain ⟨hoff₀, -, hia₀, hadm₀⟩ := hlabel O₀ j₀ hpos₀
    obtain ⟨bstar, hbstar⟩ : ∃ bstar : ℝ, bstar = R * (ib : ℕ) := ⟨_, rfl⟩
    obtain ⟨astar, hastar⟩ : ∃ astar : ℝ, astar = R * (ia : ℕ) := ⟨_, rfl⟩
    have hbstar0 : 0 ≤ bstar := by rw [hbstar]; positivity
    -- the shape bounds on the support
    have hshape : ∀ O j, 0 < (T.condTag tag (some (ib, ia))).law O j →
        bstar ≤ (T.aperture j).b ∧ (T.aperture j).b ≤ bstar + R ∧
        astar ≤ (T.aperture j).a ∧ (T.aperture j).a ≤ astar + R := by
      intro O j hpos
      obtain ⟨-, hib, hia, hadm⟩ := hlabel O j hpos
      have hb0 := hadm.1
      have ha0 : 0 ≤ (T.aperture j).a := hadm.1.trans hadm.2.1
      have haH : (T.aperture j).a ≤ R * M := by
        have := hadm.2.2
        have ht0 : 0 ≤ T.system.t := (PacketSystem.t_pos_of_inClass hB hT.1).le
        linarith
      have hbH : (T.aperture j).b ≤ R * M := hadm.2.1.trans haH
      rw [hbstar, hastar, ← hib, ← hia]
      exact ⟨depthBin_le hR hb0 M, le_depthBin_add hR hbH, depthBin_le hR ha0 M,
        le_depthBin_add hR haH⟩
    obtain ⟨C, hrel, hoffC⟩ := hcontract bstar hbstar0 (T.condTag tag (some (ib, ia))) hv
      hεC' ht (fun O j hpos => (hshape O j hpos).1)
    have hastar_le : astar + 2 * h + 2 * R ≤ (T.system.HP - (T.system.t - 2 * h)) / 2 := by
      have h1 : astar ≤ (T.aperture j₀).a := by
        rw [hastar, ← hia₀]
        exact depthBin_le hR (hadm₀.1.trans hadm₀.2.1) M
      have h2 := hoff₀
      simp only [off] at h2
      linarith
    have hoffB := hoffC astar (fun O j hpos => ⟨(hshape O j hpos).2.1, (hshape O j hpos).2.2.1,
      (hshape O j hpos).2.2.2⟩) hastar_le
    have hearlier : ∀ T' : ScoreTest, T'.Valid Bₑ γ →
        (PacketSystem.SameInput (T.condTag tag (some (ib, ia))).system) T'.system →
        -(ν * T'.system.t) ≤ T'.deficit γ β := by
      intro T' hT' hsame
      apply hGE T' hT'
      rw [PacketSystem.ε_of_sameInput hsame]
      exact hεE'
    have hd := C.deficit_ge_of_offBoundary hℓ hrel hoffB hearlier
    change 2 * β * h - γ * h - ν * (T.system.t - 2 * h) - 3 * R ≤ _ at hd
    have hνt : ν * (T.system.t - 2 * h) ≤ ν * H₁ :=
      mul_le_mul_of_nonneg_left (by linarith) hν.le
    have hc₀' : 2 * β * h - γ * h = c₀ := by rw [hc₀]; ring
    linarith
  have hsel := ScoreTest.bad_tag_prob_le hT tag (fun x => x.isSome = true)
    (c := c) (ω := ν * H₁) (δ := ϑ * c / 3) (by positivity) hdef hall hbad
  refine hsel.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have hϑω : 0 ≤ ϑ * (ν * H₁) := mul_nonneg hϑ.le hνH0
  rw [← hcard]
  linarith

/-- Class-specific form of the uniform uncertainty-slack selection. -/
theorem offBoundary_prob_small {γ β : ℝ} (hβ : γ / 2 < β) (hG : PacketGrowth γ β)
    (hC : CompositionRelForcedContract γ) {B : ClassBounds} (hB : B.Valid) {h rmin μ ϑ : ℝ}
    (hh : 0 < h) (hrmin : 0 < rmin) (hμ : 0 < μ) (hϑ : 0 < ϑ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ T : ScoreTest, T.Valid B γ → T.system.ε < ε₀ →
      rmin ≤ T.system.t - 2 * h → T.deficit γ β ≤ δ →
      T.eventProb (fun _ j => (T.aperture j).a ≤ (T.system.HP - T.system.t) / 2 - h - μ) ≤ ϑ := by
  obtain ⟨δ, hδ, hclasses⟩ := offBoundary_prob_small_uniform hβ hG hC hh hrmin hμ hϑ
  obtain ⟨ε₀, hε₀, htests⟩ := hclasses B hB
  exact ⟨δ, hδ, ε₀, hε₀, htests⟩

end Submission.Obl.br3_forced_root_gap_rate_improvement
