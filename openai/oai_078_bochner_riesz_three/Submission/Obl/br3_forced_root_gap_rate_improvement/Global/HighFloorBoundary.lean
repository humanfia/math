-- High-floor variant of the owned Global/OffBoundary and Global/EarlyBoundary proofs.
-- Their original provenance: this LOT tree, o139, x0595, commit 6d23a5f; earlier
-- o139 x0506 bb4ed41dae14dc461623b104317f3f4c1eecbcc8 and o133 x0476
-- af0f2896985e6bdce002d543f8a78aa79a492903 (Global/OffBoundary.lean).

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.UniformForced
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.OffBoundary
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.EarlyBoundary

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators

/-- **Saturated tests live near the uncertainty boundary** (Lemma 10.3).
For a fixed class, a cut length `2h`, an earlier-time margin `rmin`, a depth margin
`μ > 0` and a target probability `ϑ > 0`, there are a deficit tolerance and a
precision threshold below which every test of the class with deficit at most the
tolerance gives probability at most `ϑ` to its labels with `a ≤ u_t - h - μ`. -/
theorem offBoundary_prob_small_uniform_high_floor {γ β : ℝ} (hβ : γ / 2 < β) (hG : PacketGrowth γ β)
    (hC : CompositionRelHighFloorContract γ) {h rmin μ ϑ : ℝ}
    (hh : 0 < h) (hrmin : 0 < rmin) (hμ : 0 < μ) (hϑ : 0 < ϑ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : ClassBounds, B.Valid → ∀ floorPower : ℝ,
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ T : ScoreTest, T.Valid B γ → T.system.ε < ε₀ →
      rmin ≤ T.system.t - 2 * h →
      (∀ O, T.system.ε ^ floorPower * (∑ i, ‖T.system.co i‖ ^ 2) ≤ T.system.mass O) →
      T.deficit γ β ≤ δ →
      T.eventProb (fun _ j => (T.aperture j).a ≤ (T.system.HP - T.system.t) / 2 - h - μ) ≤ ϑ := by
  classical
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = (2 * β - γ) * h := ⟨_, rfl⟩
  have hc₀pos : 0 < c₀ := by rw [hc₀]; exact mul_pos (by linarith) hh
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = c₀ / 3 := ⟨_, rfl⟩
  have hcpos : 0 < c := by rw [hc]; positivity
  refine ⟨ϑ * c / 3, by positivity, ?_⟩
  intro B hB floorPower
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
  obtain ⟨B', Bₑ, hB', hBₑ, εC, hεC, hcontract⟩ :=
    hC B hB floorPower (2 * h) (by linarith) rmin hrmin R hR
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
  intro T hT hε ht hfloor hdef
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
      hεC' ht hfloor (fun O j hpos => (hshape O j hpos).1)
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


/-- The forced elongated event at early times needs only positive-time
composition. The original root gap is used through its physical transfer. -/
theorem forced_elongated_event_early_high_floor {γ β : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hβ : γ / 2 < β) (hG : PacketGrowth γ β) (hrel : CompositionRelHighFloorContract γ)
    {α κ h rmin μ : ℝ}
    (hh : 0 < h) (hrmin : 0 < rmin) (hμ : 0 < μ)
    (hκ : 0 < κ) (hκ3 : κ ≤ 3) (hα : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : ClassBounds, B.Valid → ∀ floorPower : ℝ,
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ T : ScoreTest,
      T.Valid B γ → T.system.ε < ε₀ →
      (∀ O, T.system.ε ^ floorPower * (∑ i, ‖T.system.co i‖ ^ 2) ≤ T.system.mass O) →
      rmin ≤ T.system.t - 2 * h → T.system.t ≤ min α (κ / 4) → h + μ ≤ α / 4 →
      T.rootBound = PacketSystem.rootLevel T.system γ →
      PacketSystem.RootGap T.system γ α κ →
      T.deficit γ β ≤ δ →
      (1 / 2 : ℝ) ≤ T.eventProb (fun _ j =>
        (T.system.HP - T.system.t) / 2 - h - μ ≤ (T.aperture j).a ∧
        (T.aperture j).a ≤ (T.system.HP - T.system.t) / 2 ∧
        α / 4 ≤ (T.aperture j).a - (T.aperture j).b) := by
  have hβ0 : 0 ≤ β := by linarith
  obtain ⟨δ₁, hδ₁, hslackClasses⟩ := offBoundary_prob_small_uniform_high_floor hβ hG hrel
    hh hrmin hμ (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨δ₂, hδ₂, hwideClasses⟩ := rootGap_prob_small_early hG hγ hγ1 hβ0
    (α := α) hκ hκ3 (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro B hB floorPower
  obtain ⟨ε₁, hε₁, hslack⟩ := hslackClasses B hB floorPower
  obtain ⟨ε₂, hε₂, hwide⟩ := hwideClasses B hB
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro T hT hε hfloor hr ht hsmall hcan hgap hdef
  have hslack' := hslack T hT (hε.trans_le (min_le_left _ _)) hr hfloor
    (hdef.trans (min_le_left _ _))
  have hwide' := hwide T hT (hε.trans_le (min_le_right _ _))
    (ht.trans (min_le_right _ _)) hcan hgap (hdef.trans (min_le_right _ _))
  convert ScoreTest.elongated_event_prob_ge hT (ht.trans (min_le_left _ _)) hsmall
    hslack' hwide' using 1 <;> norm_num


end Submission.Obl.br3_forced_root_gap_rate_improvement
