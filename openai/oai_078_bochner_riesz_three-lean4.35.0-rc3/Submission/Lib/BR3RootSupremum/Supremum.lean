/-
Adapted from: here:o063
Finite root suprema, conditional compositions, and limiting saturation.
Written in this workspace. No saturated predecessor or coherent path is asserted.
-/

import Submission.Lib.BR3CapRoot
import Submission.Lib.BR3RootSupremum.Horizons
import Submission.Lib.BR3RootSupremum.Mixtures

namespace Submission.Lib.BR3RootSupremum

open Finset Filter Topology
open Submission.Lib.BR3Transport
open Submission.Lib.BR3RateModel
open Submission.Lib.BR3CapRoot

/-- A finite stochastic root observation, including its exact cap geometry. -/
structure RootObservation {n : ℕ} (ρ γ L : ℝ) (μ : Fin n → ℝ)
    (V A₀ : Fin n → ℂ) where
  k : ℕ
  q : Fin n → Fin k → ℝ
  b : Fin k → ℝ
  a : Fin k → ℝ
  r : Fin k → ℂ
  z : Fin k → ℂ
  w : Fin k → ℂ
  nonneg : ∀ i j, 0 ≤ q i j
  row : ∀ i, ∑ j, q i j = μ i
  shape : ∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j ≤ L ∧ ‖r j‖ = 1
  compat : ∀ i j, 0 < q i j →
    InRectangle (V i) (z j) (r j) (ρ ^ b j) (ρ ^ a j) ∧
    InRectangle (A₀ i) (w j) (r j) (ρ ^ b j) (ρ ^ a j)

noncomputable def RootObservation.score {n : ℕ} {ρ γ L : ℝ}
    {μ : Fin n → ℝ} {V A₀ : Fin n → ℂ}
    (O : RootObservation ρ γ L μ V A₀) : ℝ :=
  ∑ i, ∑ j, O.q i j * (apertureWeight γ (O.b j) (O.a j) -
    Real.log (O.q i j / (μ i * ∑ l, O.q l j)) / Real.log (1 / ρ))

/-- Recording the exact particle gives a root observation even when its
entropy is large. No alphabet bound is needed for nonemptiness. -/
noncomputable def RootObservation.identity {n : ℕ} {ρ γ L : ℝ}
    (μ : Fin n → ℝ) (V A₀ : Fin n → ℂ) (hμ : ∀ i, 0 ≤ μ i) (hL : 0 ≤ L) :
    RootObservation ρ γ L μ V A₀ := by
  classical
  refine {
    k := n
    q := fun i j => if i = j then μ i else 0
    b := fun _ => 0
    a := fun _ => 0
    r := fun _ => 1
    z := V
    w := A₀
    nonneg := fun i j => by
      split_ifs
      · exact hμ i
      · exact le_rfl
    row := fun i => by simp
    shape := fun j => ⟨le_rfl, le_rfl, hL, by simp⟩
    compat := ?_
  }
  intro i j hij
  by_cases heq : i = j
  · subst j
    simp [InRectangle]
  · simp [heq] at hij

/-- The supremum ranges over all finite root alphabets and all admissible
stochastic kernels. It makes no assertion that a maximizer is attained. -/
noncomputable def rootSupremum {n : ℕ} (ρ γ L : ℝ) (μ : Fin n → ℝ)
    (V A₀ : Fin n → ℂ) : ℝ :=
  sSup (Set.range (fun O : RootObservation ρ γ L μ V A₀ => O.score))

theorem RootObservation.score_le {n : ℕ} {ρ γ L h : ℝ}
    {μ : Fin n → ℝ} {V A₀ : Fin n → ℂ}
    (O : RootObservation ρ γ L μ V A₀) (Hroot : RootBound ρ γ L μ V A₀ h) :
    O.score ≤ h :=
  Hroot O.k O.q O.b O.a O.r O.z O.w O.nonneg O.row O.shape O.compat

theorem RootObservation.score_eq {n : ℕ} {ρ γ L : ℝ}
    {μ : Fin n → ℝ} {V A₀ : Fin n → ℂ} (O : RootObservation ρ γ L μ V A₀) :
    O.score = (∑ i, ∑ j, O.q i j * apertureWeight γ (O.b j) (O.a j)) -
      tableInformation O.q / Real.log (1 / ρ) := by
  rw [tableInformation_eq_sum O.q O.nonneg]
  simp_rw [O.row]
  simp only [RootObservation.score, mul_sub, ← mul_div_assoc, sum_sub_distrib, sum_div]

theorem rootScores_bddAbove {n : ℕ} {ρ γ L h : ℝ}
    {μ : Fin n → ℝ} {V A₀ : Fin n → ℂ} (Hroot : RootBound ρ γ L μ V A₀ h) :
    BddAbove (Set.range (fun O : RootObservation ρ γ L μ V A₀ => O.score)) := by
  refine ⟨h, ?_⟩
  rintro _ ⟨O, rfl⟩
  exact O.score_le Hroot

theorem rootSupremum_le {n : ℕ} {ρ γ L h : ℝ}
    {μ : Fin n → ℝ} {V A₀ : Fin n → ℂ}
    (hμ : ∀ i, 0 ≤ μ i) (hL : 0 ≤ L) (Hroot : RootBound ρ γ L μ V A₀ h) :
    rootSupremum ρ γ L μ V A₀ ≤ h := by
  have hne : (Set.range (fun O : RootObservation ρ γ L μ V A₀ => O.score)).Nonempty :=
    ⟨(RootObservation.identity μ V A₀ hμ hL).score, Set.mem_range_self _⟩
  apply csSup_le hne
  rintro _ ⟨O, rfl⟩
  exact O.score_le Hroot

/-- A finite upper root bound ensures that the supremum is itself an upper
root bound. This is a bound on every test, not an attainment assertion. -/
theorem rootBound_rootSupremum {n : ℕ} {ρ γ L h : ℝ}
    {μ : Fin n → ℝ} {V A₀ : Fin n → ℂ} (Hroot : RootBound ρ γ L μ V A₀ h) :
    RootBound ρ γ L μ V A₀ (rootSupremum ρ γ L μ V A₀) := by
  intro k q b a r z w hq hrow hshape hcompat
  let O : RootObservation ρ γ L μ V A₀ :=
    ⟨k, q, b, a, r, z, w, hq, hrow, hshape, hcompat⟩
  exact le_csSup (rootScores_bddAbove Hroot) (Set.mem_range_self O)

/-- Every positive error admits one finite observation within that error
of the supremum. The number of labels may depend on the observation. -/
theorem exists_rootObservation_near_supremum {n : ℕ} {ρ γ L h η : ℝ}
    {μ : Fin n → ℝ} {V A₀ : Fin n → ℂ}
    (hμ : ∀ i, 0 ≤ μ i) (hL : 0 ≤ L) (hη : 0 < η)
    (Hroot : RootBound ρ γ L μ V A₀ h) :
    ∃ O : RootObservation ρ γ L μ V A₀,
      rootSupremum ρ γ L μ V A₀ - η < O.score := by
  have hne : (Set.range (fun O : RootObservation ρ γ L μ V A₀ => O.score)).Nonempty :=
    ⟨(RootObservation.identity μ V A₀ hμ hL).score, Set.mem_range_self _⟩
  have hlt : rootSupremum ρ γ L μ V A₀ - η < rootSupremum ρ γ L μ V A₀ := by
    linarith
  obtain ⟨_, ⟨O, rfl⟩, hO⟩ := (lt_csSup_iff (rootScores_bddAbove Hroot) hne).mp hlt
  exact ⟨O, hO⟩

theorem rootSupremum_mono_horizon {n : ℕ} {ρ γ L₁ L₂ h : ℝ}
    {μ : Fin n → ℝ} {V A₀ : Fin n → ℂ}
    (hμ : ∀ i, 0 ≤ μ i) (hL₁ : 0 ≤ L₁) (hL : L₁ ≤ L₂)
    (Hroot : RootBound ρ γ L₂ μ V A₀ h) :
    rootSupremum ρ γ L₁ μ V A₀ ≤ rootSupremum ρ γ L₂ μ V A₀ :=
  rootSupremum_le hμ hL₁ (rootBound_mono_horizon hL (rootBound_rootSupremum Hroot))

/-- The root benchmark changes by at most twice the horizon change. -/
theorem rootSupremum_horizon_le {n : ℕ} {ρ γ L₁ L₂ h : ℝ}
    {μ : Fin n → ℝ} {V A₀ : Fin n → ℂ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hμ : ∀ i, 0 ≤ μ i) (hμsum : ∑ i, μ i = 1)
    (hL₁ : 0 ≤ L₁) (hL : L₁ ≤ L₂) (Hroot : RootBound ρ γ L₂ μ V A₀ h) :
    rootSupremum ρ γ L₂ μ V A₀ ≤ rootSupremum ρ γ L₁ μ V A₀ + 2 * (L₂ - L₁) := by
  apply rootSupremum_le hμ (hL₁.trans hL)
  apply rootBound_extend_horizon hρ hρ1 hγ hγ1 hL₁ hL hμsum
  exact rootBound_rootSupremum (rootBound_mono_horizon hL Hroot)

/-- Conditional root suprema compose, paying exactly the particle
information in the retained conditioning label. Every part may use its own
finite root alphabet. -/
theorem conditional_rootSupremum_le {n : ℕ} {J : Type*} [Fintype J]
    {ρ γ L h : ℝ} {μ : Fin n → ℝ} {V A₀ : Fin n → ℂ}
    (π : J → ℝ) (μ' : J → Fin n → ℝ) (h' : J → ℝ)
    (hπ : ∀ j, 0 ≤ π j) (hπsum : ∑ j, π j = 1)
    (hμ' : ∀ j i, 0 ≤ μ' j i) (hμ'sum : ∀ j, ∑ i, μ' j i = 1)
    (hmix : ∀ i, ∑ j, π j * μ' j i = μ i) (hL : 0 ≤ L)
    (Hroot : RootBound ρ γ L μ V A₀ h)
    (Hlocal : ∀ j, RootBound ρ γ L (μ' j) V A₀ (h' j)) :
    (∑ j, π j * rootSupremum ρ γ L (μ' j) V A₀) ≤
      rootSupremum ρ γ L μ V A₀ +
        tableInformation (fun i j => π j * μ' j i) / Real.log (1 / ρ) := by
  classical
  apply le_of_forall_pos_le_add
  intro ε hε
  choose O hO using fun j => exists_rootObservation_near_supremum (hμ' j) hL hε (Hlocal j)
  have hprob (j : J) : (∑ i, ∑ k, (O j).q i k) = 1 := by
    simp_rw [(O j).row]
    exact hμ'sum j
  have hrow (i : Fin n) : (∑ j, π j * ∑ k, (O j).q i k) = μ i := by
    simp_rw [(O _).row]
    exact hmix i
  have hh := conditional_root_score_le π (fun j => (O j).q)
    (fun j => (O j).b) (fun j => (O j).a) (fun j => (O j).r)
    (fun j => (O j).z) (fun j => (O j).w)
    hπ (fun j => (O j).nonneg) hprob hrow (fun j => (O j).shape)
    (fun j => (O j).compat) (rootBound_rootSupremum Hroot)
  simp_rw [← RootObservation.score_eq, (O _).row] at hh
  have hpoint (j : J) : π j * rootSupremum ρ γ L (μ' j) V A₀ ≤
      π j * ((O j).score + ε) :=
    mul_le_mul_of_nonneg_left (by linarith [hO j]) (hπ j)
  have hs := sum_le_sum (s := univ) (fun j _ => hpoint j)
  simp only [mul_add, sum_add_distrib, ← sum_mul, hπsum, one_mul] at hs
  exact hs.trans (add_le_add hh le_rfl)

theorem finite_rootSupremum_le {γ ρ a : ℝ} (F : FiniteCapData γ ρ a)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 ≤ a) :
    rootSupremum ρ γ (1 + a) F.μ F.V F.A₀ ≤ F.h := by
  have hμ (i : Fin F.n) : 0 ≤ F.μ i := by
    rw [F.row]
    exact sum_nonneg (fun j _ => F.nonneg i j)
  exact rootSupremum_le hμ (by linarith) (rootBound_of_finiteCapData F hρ hρ1)

/-- For a sequence approaching the universal rate, the supplied cap level
and the supremum over all finite stochastic root observations coincide in
the limit. The precision choice remains independent of all alphabet sizes. -/
theorem cap_root_gap_tendsto (Hreg : FiniteCapRegularization)
    {γ β E : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hE : 0 ≤ E)
    (Hbase : FiniteBound γ β E) {ρ a : ℕ → ℝ}
    (F : ∀ l, FiniteCapData γ (ρ l) (a l))
    (hρ : ∀ l, 0 < ρ l) (hρ1 : ∀ l, ρ l < 1)
    (hρlim : Tendsto ρ atTop (𝓝 0))
    (ha : ∀ l, 0 ≤ a l) (haE : ∀ l, a l ≤ E)
    (hexcess : Tendsto (fun l => (F l).excess) atTop (𝓝 β)) :
    Tendsto (fun l => (F l).h -
      rootSupremum (ρ l) γ (1 + a l) (F l).μ (F l).V (F l).A₀) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := near_extremizer_root_level Hreg hγ hγ1 hE
    (show 0 < ε / 2 by positivity) Hbase
  have hsmall : ∀ᶠ l in atTop, ρ l < min ρ₀ 1 :=
    hρlim.eventually (gt_mem_nhds (lt_min hρ₀ zero_lt_one))
  have hnear : ∀ᶠ l in atTop, β - ε / 2 < (F l).excess :=
    hexcess.eventually (lt_mem_nhds (by linarith : β - ε / 2 < β))
  filter_upwards [hsmall, hnear] with l hsmall hnear
  have Hroot := rootBound_of_finiteCapData (F l) (hρ l) (hρ1 l)
  have Hsup := rootBound_rootSupremum Hroot
  have hlower := Hρ (ρ l) (hρ l) hsmall (a l) (ha l) (haE l) (F l)
    (ε / 2) _ hnear Hsup
  have hupper := finite_rootSupremum_le (F l) (hρ l) (hρ1 l) (ha l)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hupper)]
  linarith

/-- Replacing cap level by the actual root supremum preserves the limiting
extremal rate on the same finite systems. -/
theorem capScore_sub_rootSupremum_tendsto (Hreg : FiniteCapRegularization)
    {γ β E : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hE : 0 ≤ E)
    (Hbase : FiniteBound γ β E) {ρ a : ℕ → ℝ}
    (F : ∀ l, FiniteCapData γ (ρ l) (a l))
    (hρ : ∀ l, 0 < ρ l) (hρ1 : ∀ l, ρ l < 1)
    (hρlim : Tendsto ρ atTop (𝓝 0))
    (ha : ∀ l, 0 ≤ a l) (haE : ∀ l, a l ≤ E)
    (hexcess : Tendsto (fun l => (F l).excess) atTop (𝓝 β)) :
    Tendsto (fun l => capScore γ (ρ l) (a l) (F l).c (F l).p -
      rootSupremum (ρ l) γ (1 + a l) (F l).μ (F l).V (F l).A₀) atTop (𝓝 β) := by
  have hgap := cap_root_gap_tendsto Hreg hγ hγ1 hE Hbase F hρ hρ1 hρlim ha haE hexcess
  have hlim := hexcess.add hgap
  simp only [add_zero] at hlim
  convert hlim using 1
  ext l
  rw [capScore_eq_excess]
  ring

/-- A saturated sequence carries actual finite root observations whose
scores approach its cap levels, on the same precisions and particle laws. -/
theorem exists_saturated_root_observations (Hreg : FiniteCapRegularization)
    {γ β E : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hE : 0 ≤ E)
    (Hbase : FiniteBound γ β E) {ρ a : ℕ → ℝ}
    (F : ∀ l, FiniteCapData γ (ρ l) (a l))
    (hρ : ∀ l, 0 < ρ l) (hρ1 : ∀ l, ρ l < 1)
    (hρlim : Tendsto ρ atTop (𝓝 0))
    (ha : ∀ l, 0 ≤ a l) (haE : ∀ l, a l ≤ E)
    (hexcess : Tendsto (fun l => (F l).excess) atTop (𝓝 β)) :
    ∃ O : ∀ l, RootObservation (ρ l) γ (1 + a l) (F l).μ (F l).V (F l).A₀,
      Tendsto (fun l => (F l).h - (O l).score) atTop (𝓝 0) := by
  classical
  let η : ℕ → ℝ := fun l => 1 / ((l : ℝ) + 1)
  have hη (l : ℕ) : 0 < η l := by dsimp [η]; positivity
  have hηlim : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex (l : ℕ) : ∃ O : RootObservation (ρ l) γ (1 + a l) (F l).μ (F l).V (F l).A₀,
      rootSupremum (ρ l) γ (1 + a l) (F l).μ (F l).V (F l).A₀ - η l < O.score := by
    apply exists_rootObservation_near_supremum (hη := hη l)
      (hL := by linarith [ha l])
    · intro i
      rw [(F l).row]
      exact sum_nonneg (fun j _ => (F l).nonneg i j)
    · exact rootBound_of_finiteCapData (F l) (hρ l) (hρ1 l)
  choose O hO using hex
  refine ⟨O, ?_⟩
  have hgap := cap_root_gap_tendsto Hreg hγ hγ1 hE Hbase F hρ hρ1 hρlim ha haE hexcess
  apply squeeze_zero (fun l => ?_) (fun l => ?_)
    (show Tendsto (fun l => (F l).h -
      rootSupremum (ρ l) γ (1 + a l) (F l).μ (F l).V (F l).A₀ + η l) atTop (𝓝 0) by
        simpa only [add_zero] using hgap.add hηlim)
  · exact sub_nonneg.mpr ((O l).score_le (rootBound_of_finiteCapData (F l) (hρ l) (hρ1 l)))
  · linarith [hO l]

end Submission.Lib.BR3RootSupremum
