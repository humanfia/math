/-
Adapted from this LOT tree, obligation o139, session x0504, branch x0504,
commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Global/Forced.lean.
Earlier source attribution, where present, is preserved below.
-/

/-
Adapted from this LOT tree, obligation o133, session x0476, branch x0476
at af0f2896985e6bdce002d543f8a78aa79a492903, file Submission/Obl/br3_critical_rate_exclusion_of_normal_strip_l2/Global/Forced.lean.
The model is imported from accepted o110; these are the inherited finite
composition and selection calculations. The physical contracts are not asserted.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.Global.OffBoundary

/-!
# The forced alternative (paper, Proposition 10.4, first case)

If the input has a root gap (every nearly isotropic coefficient-root test scores
at least `κ` below the root level), then a saturated test gives small probability
to labels whose smaller depth is nearly isotropic, `b ≥ H_P/2 - ν`.
The proof composes down to the root with `b* = max 0 (H_P/2 - ν)`: the retained
earlier root test then uses only nearly isotropic apertures and nearly attains the
root level.
-/

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators

namespace CompositionData

variable {T : ScoreTest} (C : CompositionData T)

/-- The sharp form of the endpoint bound, keeping the retained-count loss. -/
theorem nscore_le_Kstar_sub {γ : ℝ} {B' : ClassBounds} {d bstar R Λ : ℝ}
    (hbase : C.IsBase γ B' d bstar R)
    (hloc : ∀ J, 0 < C.p J → (C.loc J).nscore γ ≤ C.A J + Λ + R) :
    T.nscore γ ≤ C.Kstar bstar - (∑ J, C.p J * C.d1 J) + Λ + 2 * R := by
  have hsplit := hbase.2.2.2
  have h1 := C.sum_p_mul_le hbase (fun J => (C.loc J).nscore γ) (fun J => C.A J + Λ + R) hloc
  have hsum := hbase.2.1
  have h3 : ∑ J, C.p J * (C.A J + Λ + R) = ∑ J, C.p J * C.A J + (Λ + R) := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum]
    ring
  have h4 : ∑ J, C.p J * C.Aall J - ∑ J, C.p J * C.d1 J = ∑ J, C.p J * C.A J := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro J _
    unfold d1
    ring
  unfold Kstar
  linarith

/-- **Root composition of a saturated branch.** If the local tests obey the growth
bound `P_J ≤ K_J + (β + ν') t` and the retained root test is nearly isotropic, the
root gap `κ` bounds the deficit below: `deficit ≥ (2/3) κ - ν' t - 3R`. -/
theorem deficit_ge_of_rootGap {γ β ν' ν κ : ℝ} {B' : ClassBounds} {bstar R : ℝ}
    (hℓ : 0 < T.system.ℓ) (hroot : C.IsRoot γ B' bstar R)
    (hK : T.system.RootBoundedS γ T.rootBound)
    (hlevel : T.rootBound = (PacketSystem.rootLevel T.system) γ)
    (hgap : (PacketSystem.RootGap T.system) γ ν κ) (hb : T.system.HP / 2 - ν ≤ bstar)
    (hlocal : ∀ J, 0 < C.p J →
      (C.loc J).nscore γ ≤ (C.loc J).rootBound + (β + ν') * T.system.t) :
    (2 / 3 : ℝ) * κ - ν' * T.system.t - 3 * R ≤ T.deficit γ β := by
  have hbase := hroot.1
  have hloc : ∀ J, 0 < C.p J → (C.loc J).nscore γ ≤ C.A J + (β + ν') * T.system.t + R := by
    intro J hJ
    have h1 := hlocal J hJ
    have h2 := (hbase.2.2.1 J hJ).2.2.2.2.2.2
    linarith
  have hP := C.nscore_le_Kstar_sub hbase hloc
  obtain ⟨Qa, hQa, hQa'⟩ := hroot.2.1
  obtain ⟨Qr, hQr, hQrw, hQr'⟩ := hroot.2.2
  have hQaK : Qa.score γ / T.system.ℓ ≤ T.rootBound := by
    rw [div_le_iff₀ hℓ]
    exact RootTest.score_le_of_rootBounded hQa hK
  have hQrgap : Qr.score γ / T.system.ℓ ≤ T.rootBound - κ := by
    rw [div_le_iff₀ hℓ, hlevel]
    exact hgap Qr hQr (fun i j hij => hb.trans (hQrw i j hij))
  have e : T.deficit γ β = T.rootBound + β * T.system.t - T.nscore γ := rfl
  rw [e]
  have e2 : (β + ν') * T.system.t = β * T.system.t + ν' * T.system.t := by ring
  linarith

end CompositionData

/-- **Forced alternative, first step.** For a fixed class and root gap `(ν, κ)`, a
saturated test whose root bound is the root level gives probability at most `ϑ`
to its nearly isotropic labels `b ≥ H_P/2 - ν`. -/
theorem rootGap_prob_small {γ β : ℝ} (hG : PacketGrowth γ β)
    (hC : CompositionRootContract γ) {B : ClassBounds} (hB : B.Valid) {ν κ ϑ : ℝ}
    (hκ : 0 < κ) (hϑ : 0 < ϑ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ T : ScoreTest, T.Valid B γ → T.system.ε < ε₀ →
      T.rootBound = (PacketSystem.rootLevel T.system) γ → (PacketSystem.RootGap T.system) γ ν κ → T.deficit γ β ≤ δ →
      T.eventProb (fun _ j => T.system.HP / 2 - ν ≤ (T.aperture j).b) ≤ ϑ := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = κ / 3 := ⟨_, rfl⟩
  have hcpos : 0 < c := by rw [hc]; positivity
  obtain ⟨H₁, hH₁⟩ : ∃ H₁ : ℝ, H₁ = B.Hhi := ⟨_, rfl⟩
  have hH₁pos : 0 < H₁ := hH₁ ▸ hB.2.1.trans_le (hB.2.2.1.trans hB.2.2.2.1)
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = κ / 27 := ⟨_, rfl⟩
  have hRpos : 0 < R := by rw [hR]; positivity
  obtain ⟨mn, hmn⟩ : ∃ mn : ℝ, mn = min (κ / 9) (ϑ * c / 3) := ⟨_, rfl⟩
  have hmn_pos : 0 < mn := hmn ▸ lt_min (by positivity) (by positivity)
  have hmn1 : mn ≤ κ / 9 := hmn ▸ min_le_left _ _
  have hmn2 : mn ≤ ϑ * c / 3 := hmn ▸ min_le_right _ _
  obtain ⟨ν', hν'def⟩ : ∃ ν' : ℝ, ν' = mn / (H₁ + 1) := ⟨_, rfl⟩
  have hν' : 0 < ν' := hν'def ▸ div_pos hmn_pos (by linarith)
  have hν'H : ν' * H₁ ≤ mn := by
    rw [hν'def, div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0 : ℝ) < H₁ + 1)]
    exact mul_le_mul_of_nonneg_left (by linarith) hmn_pos.le
  have hν'H0 : 0 ≤ ν' * H₁ := by positivity
  obtain ⟨B', hB', -, εC, hεC, hcontract⟩ := hC B hB R hRpos
  obtain ⟨εB, hεB, hGB⟩ := (PacketGrowth.deficit_ge hG) hB hν'
  obtain ⟨εL, hεL, hGL⟩ := hG B' hB' ν' hν'
  -- the precision making `(3/2) log 2 / ℓ` small
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : ℝ, L₀ = (3 / 2 : ℝ) * Real.log 2 / (ϑ * c / 3) := ⟨_, rfl⟩
  have hL0' : (3 / 2 : ℝ) * Real.log 2 = L₀ * (ϑ * c / 3) := by
    rw [hL₀]; field_simp
  obtain ⟨εℓ, hεℓ⟩ : ∃ εℓ : ℝ, εℓ = Real.exp (-L₀) := ⟨_, rfl⟩
  have hεℓpos : 0 < εℓ := hεℓ ▸ Real.exp_pos _
  refine ⟨ϑ * c / 3, by positivity, min (min εC εB) (min εL εℓ),
    lt_min (lt_min hεC hεB) (lt_min hεL hεℓpos), ?_⟩
  intro T hT hε hlevel hgap hdef
  have hεC' : T.system.ε < εC := hε.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hεB' : T.system.ε < εB := hε.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hεL' : T.system.ε < εL := hε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεℓ' : T.system.ε < εℓ := hε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hℓ := PacketSystem.ℓ_pos_of_inClass hT.1
  have hHP : T.system.HP ≤ H₁ := hH₁ ▸ hT.1.2.2.2.2.1
  have htH : T.system.t ≤ H₁ := hT.1.2.2.2.2.2.2.1.trans hHP
  have hℓL : L₀ < T.system.ℓ := by
    have hε0 := hT.1.1
    have hlt : Real.log T.system.ε < -L₀ := by
      rw [← Real.log_exp (-L₀)]
      exact Real.log_lt_log hε0 (hεℓ ▸ hεℓ')
    have hl : T.system.ℓ = -Real.log T.system.ε := by
      unfold PacketSystem.ℓ
      rw [one_div, Real.log_inv]
    linarith
  have hlogterm : (3 / 2 : ℝ) * Real.log 2 / T.system.ℓ ≤ ϑ * c / 3 := by
    rw [div_le_iff₀ hℓ, hL0']
    have hpos : 0 ≤ ϑ * c / 3 := by positivity
    have := mul_le_mul_of_nonneg_right hℓL.le hpos
    linarith
  -- the binary tag
  let iso : Fin T.labels → Prop := fun j => T.system.HP / 2 - ν ≤ (T.aperture j).b
  let tag : Fin T.system.m → Fin T.labels → Bool := fun _ j => decide (iso j)
  have hevent : T.eventProb (fun _ j => iso j) =
      T.eventProb (fun O j => tag O j = true) := by
    unfold ScoreTest.eventProb
    apply Finset.sum_congr rfl
    intro O _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : iso j <;> simp [tag, hj]
  change T.eventProb (fun _ j => iso j) ≤ ϑ
  rw [hevent, ScoreTest.eventProb_eq_bad_tag_sum tag (fun x => x = true)]
  have hall : ∀ x, 0 < T.tagProb tag x → -(ν' * H₁) ≤ (T.condTag tag x).deficit γ β := by
    intro x hx
    have hv := ScoreTest.valid_condTag hT tag hx
    have h1 := hGB (T.condTag tag x) hv hεB'
    have h2 : ν' * T.system.t ≤ ν' * H₁ := mul_le_mul_of_nonneg_left htH hν'.le
    change -(ν' * T.system.t) ≤ _ at h1
    linarith
  have hbad : ∀ x, x = true → 0 < T.tagProb tag x → c ≤ (T.condTag tag x).deficit γ β := by
    intro x hxt hx
    subst hxt
    have hv := ScoreTest.valid_condTag hT tag hx
    have hsupp : ∀ O j, 0 < (T.condTag tag true).law O j → iso j ∧ 0 < T.law O j := by
      intro O j hpos
      change 0 < Submission.Lib.BR3PacketScore.tagTable T.law tag true O j at hpos
      unfold Submission.Lib.BR3PacketScore.tagTable at hpos
      split_ifs at hpos with htag
      · refine ⟨?_, (div_pos_iff_of_pos_right hx).mp hpos⟩
        simpa [tag] using htag
      · exact absurd hpos (lt_irrefl 0)
    obtain ⟨bstar, hbstar⟩ : ∃ bstar : ℝ, bstar = max 0 (T.system.HP / 2 - ν) := ⟨_, rfl⟩
    have hbstar0 : 0 ≤ bstar := hbstar ▸ le_max_left _ _
    have hbstar1 : T.system.HP / 2 - ν ≤ bstar := hbstar ▸ le_max_right _ _
    have hge : ∀ O j, 0 < (T.condTag tag true).law O j → bstar ≤ (T.aperture j).b := by
      intro O j hpos
      obtain ⟨hiso, hlaw⟩ := hsupp O j hpos
      have hadm := (hT.2.2.2.2 O j hlaw).1
      rw [hbstar]
      exact max_le hadm.1 hiso
    obtain ⟨C, hroot⟩ := hcontract bstar hbstar0 (T.condTag tag true) hv hεC' hge
    have hlocal : ∀ J, 0 < C.p J →
        (C.loc J).nscore γ ≤ (C.loc J).rootBound + (β + ν') * T.system.t := by
      intro J hJ
      obtain ⟨hvJ, htJ, hεJ, -⟩ := hroot.1.2.2.1 J hJ
      have hlt : (C.loc J).system.ε < εL := by rw [hεJ]; exact hεL'
      have h1 := hGL (C.loc J).system hvJ.1 hlt (C.loc J).rootBound hvJ.2.1 (C.loc J).labels
        (C.loc J).law (C.loc J).aperture hvJ.2.2
      have hℓJ := PacketSystem.ℓ_pos_of_inClass hvJ.1
      have h2 : (C.loc J).nscore γ ≤ (C.loc J).rootBound + (β + ν') * (C.loc J).system.t := by
        unfold ScoreTest.nscore
        rw [div_le_iff₀ hℓJ]
        exact h1
      rw [htJ] at h2
      exact h2
    have hd := C.deficit_ge_of_rootGap hℓ hroot hT.2.1 hlevel hgap hbstar1 hlocal
    change (2 / 3 : ℝ) * κ - ν' * T.system.t - 3 * R ≤ _ at hd
    have hνt : ν' * T.system.t ≤ ν' * H₁ := mul_le_mul_of_nonneg_left htH hν'.le
    rw [hc]
    rw [hR] at hd
    linarith
  have hsel := ScoreTest.bad_tag_prob_le hT tag (fun x => x = true)
    (c := c) (ω := ν' * H₁) (δ := ϑ * c / 3) (by positivity) hdef hall hbad
  refine hsel.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have hϑω : 0 ≤ ϑ * (ν' * H₁) := mul_nonneg hϑ.le hν'H0
  have hcard : (Fintype.card Bool : ℝ) = 2 := by simp
  rw [hcard]
  linarith

end Submission.Obl.br3_critical_packet_forced_root_reduction
