import Submission.Lib.BR3CapRoot.CapRelation

namespace Submission.Lib.BR3CapRoot

open Finset
open Submission.Lib.BR3Transport
open Submission.Lib.BR3RateModel (FiniteCapData CapMassBound)

/-- The abstract finite regularization interface. The accepted o039 theorem
can be passed here; keeping it as a parameter avoids an obligation import. -/
def FiniteCapRegularization : Prop := ∀ δ W : ℝ, 0 < δ → 0 ≤ W → ∀ N : ℕ, 0 < N → ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e < min e₀ 1 → ∀ n m : ℕ, ∀ (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (ω c : Fin m → ℝ) (h : ℝ) (R : Finset (Fin n) → ℝ → Prop) (F : (Fin n → Fin m → ℝ) → ℝ), (∀ i j, 0 ≤ p i j) → (∑ i, ∑ j, p i j) = 1 → (∀ i, μ i = ∑ j, p i j) → (∀ S v, R S v → 0 ≤ v ∧ v ≤ W) → (∀ S T v, T ⊆ S → R S v → R T v) → (∃ d : Fin N → Finset (Fin n), (∀ j, R (d j) 0) ∧ ∀ i, ∃ j, i ∈ d j) → (∀ k : ℕ, ∀ (q : Fin n → Fin k → ℝ) (v : Fin k → ℝ), (∀ i j, 0 ≤ q i j) → (∀ i, ∑ j, q i j = μ i) → (∀ j, R (Finset.univ.filter (fun i => 0 < q i j)) (v j)) → (∑ i, ∑ j, q i j * (v j - Real.log (q i j / (μ i * ∑ l, q l j)) / Real.log (1 / e))) ≤ h) → (∀ q, F q = (∑ j, (∑ i, q i j) * ω j) - (∑ i, ∑ j, q i j * (Real.log (q i j / ((∑ l, q i l) * ∑ l, q l j)) + 2 * Real.log ((∑ l, if c l = c j then q i l else 0) / (∑ l, q i l)))) / Real.log (1 / e)) → ∃ k : ℕ, ∃ (π : Fin k → ℝ) (q : Fin k → Fin n → Fin m → ℝ) (H : Fin k → ℝ), (∀ l, 0 < π l) ∧ (∑ l, π l) = 1 ∧ (∀ l i j, 0 ≤ q l i j) ∧ (∀ l, (∑ i, ∑ j, q l i j) = 1) ∧ (∀ i j, p i j = ∑ l, π l * q l i j) ∧ (∀ l S v, R S v → ∑ i ∈ S, (∑ j, q l i j) ≤ e ^ (v - H l)) ∧ (∑ l, π l * H l) ≤ h + δ ∧ F p ≤ ∑ l, π l * F (q l)

/-- The finite transport score as a function of a table and its actual marginals. -/
noncomputable def capScore {n m : ℕ} (γ ρ a : ℝ) (c : Fin m → ℝ)
    (q : Fin n → Fin m → ℝ) : ℝ :=
  (∑ j, (∑ i, q i j) * ((1 - γ) * a)) -
    Submission.Lib.BR3RateModel.logTransport q (fun i => ∑ j, q i j)
      (fun j => ∑ i, q i j) c / Real.log (1 / ρ)

/-- The accepted abstract regularization applies to all geometric caps.
The precision threshold is independent of the finite alphabet sizes. -/
theorem geometric_cap_regularization (Hreg : FiniteCapRegularization) {γ E δ : ℝ}
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hE : 0 ≤ E) (hδ : 0 < δ) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 →
      ∀ a : ℝ, 0 ≤ a → a ≤ E → ∀ F : FiniteCapData γ ρ a,
      ∀ hroot : ℝ, RootBound ρ γ (1 + a) F.μ F.V F.A₀ hroot →
      ∃ k : ℕ, ∃ (π : Fin k → ℝ) (q : Fin k → Fin F.n → Fin F.m → ℝ) (H : Fin k → ℝ),
        (∀ l, 0 < π l) ∧ (∑ l, π l) = 1 ∧
        (∀ l i j, 0 ≤ q l i j) ∧ (∀ l, (∑ i, ∑ j, q l i j) = 1) ∧
        (∀ i j, F.p i j = ∑ l, π l * q l i j) ∧
        (∀ l, CapMassBound ρ γ (1 + a) (fun i => ∑ j, q l i j) F.V F.A₀ (H l)) ∧
        (∑ l, π l * H l) ≤ hroot + δ ∧
        capScore γ ρ a F.c F.p ≤ ∑ l, π l * capScore γ ρ a F.c (q l) ∧
        ∀ l i j, 0 < q l i j → 0 < F.p i j := by
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := Hreg δ (2 * (1 + E)) hδ
    (by linarith) 16 (by norm_num)
  refine ⟨ρ₀, hρ₀, fun ρ hρ hρsmall a ha haE F hroot Hroot => ?_⟩
  let R : Finset (Fin F.n) → ℝ → Prop := CapRelation ρ γ (1 + a) F.V F.A₀
  have hweight (S : Finset (Fin F.n)) (v : ℝ) (hv : R S v) :
      0 ≤ v ∧ v ≤ 2 * (1 + E) := by
    have hh := capRelation_weight hγ hγ1 hv
    exact ⟨hh.1, hh.2.trans (by linarith)⟩
  have hdown (S T : Finset (Fin F.n)) (v : ℝ) (hTS : T ⊆ S)
      (hv : R S v) : R T v := capRelation_down hTS hv
  have hcover : ∃ d : Fin 16 → Finset (Fin F.n),
      (∀ j, R (d j) 0) ∧ ∀ i, ∃ j, i ∈ d j :=
    capRelation_zero_cover (by linarith) F.V F.A₀ F.norm
  have hroot' (k : ℕ) (q : Fin F.n → Fin k → ℝ) (v : Fin k → ℝ)
      (hq : ∀ i j, 0 ≤ q i j) (hrow : ∀ i, ∑ j, q i j = F.μ i)
      (hv : ∀ j, R (univ.filter (fun i => 0 < q i j)) (v j)) :
      (∑ i, ∑ j, q i j * (v j -
        Real.log (q i j / (F.μ i * ∑ l, q l j)) / Real.log (1 / ρ))) ≤ hroot :=
    capRelation_root_test F.μ F.V F.A₀ Hroot k q v hq hrow hv
  obtain ⟨k, π, q, H, hπ, hπsum, hq, hqsum, hmix, hcaps, hH, hscore⟩ :=
    Hρ ρ hρ hρsmall F.n F.m F.p F.μ (fun _ => (1 - γ) * a) F.c hroot R
      (capScore γ ρ a F.c) F.nonneg F.prob F.row hweight hdown hcover hroot' (fun _ => rfl)
  refine ⟨k, π, q, H, hπ, hπsum, hq, hqsum, hmix, ?_, hH, hscore, ?_⟩
  · intro l B A r Z W hB hBA hAL hr
    have hh := hcaps l (univ.filter (fun i =>
      |((F.V i - Z) * r).re| ≤ ρ ^ B ∧ |((F.V i - Z) * r).im| ≤ ρ ^ A ∧
      |((F.A₀ i - W) * r).re| ≤ ρ ^ B ∧ |((F.A₀ i - W) * r).im| ≤ ρ ^ A))
      (apertureWeight γ B A) ?_
    · exact hh
    · refine ⟨B, A, r, Z, W, hB, hBA, hAL, hr, rfl, ?_⟩
      intro i hi
      simpa only [InRectangle, and_assoc] using (mem_filter.mp hi).2
  · intro l i j hij
    have hterm : 0 < π l * q l i j := mul_pos (hπ l) hij
    have hle := single_le_sum (s := univ) (f := fun t => π t * q t i j)
      (fun t _ => mul_nonneg (hπ t).le (hq t i j)) (mem_univ l)
    rw [← hmix] at hle
    exact hterm.trans_le hle

/-- A normalized frozen test's score is its cap level plus its excess. -/
theorem capScore_eq_excess {γ ρ a : ℝ} (F : FiniteCapData γ ρ a) :
    capScore γ ρ a F.c F.p = F.excess + F.h := by
  have hν : (∑ j, F.ν j) = 1 := by simp_rw [F.col]; rw [sum_comm, F.prob]
  unfold capScore FiniteCapData.excess
  simp_rw [← F.row, ← F.col]
  rw [← sum_mul, hν, one_mul]
  ring

/-- A uniform finite cap estimate is also uniform against the stochastic
root benchmark. The same cap parameter and fixed aspect range are retained. -/
theorem finiteBound_root_uniform (Hreg : FiniteCapRegularization) {γ β E κ : ℝ}
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hE : 0 ≤ E) (hκ : 0 < κ)
    (Hbase : Submission.Lib.BR3RateModel.FiniteBound γ β E) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 →
      ∀ a : ℝ, 0 ≤ a → a ≤ E → ∀ F : FiniteCapData γ ρ a,
      ∀ hroot : ℝ, RootBound ρ γ (1 + a) F.μ F.V F.A₀ hroot →
        capScore γ ρ a F.c F.p ≤ hroot + β + κ := by
  obtain ⟨ρr, hρr, Hr⟩ := geometric_cap_regularization Hreg hγ hγ1 hE
    (δ := κ / 2) (by positivity)
  obtain ⟨ρb, hρb, Hb⟩ := Hbase (κ / 2) (by positivity)
  refine ⟨min ρr ρb, lt_min hρr hρb, fun ρ hρ hρsmall a ha haE F hroot Hroot => ?_⟩
  have hsmallr : ρ < min ρr 1 := hρsmall.trans_le (min_le_min_right 1 (min_le_left _ _))
  have hsmallb : ρ < min ρb 1 := hρsmall.trans_le (min_le_min_right 1 (min_le_right _ _))
  obtain ⟨k, π, q, H, hπ, hπsum, hq, hqsum, hmix, hcaps, hH, hscore, hsupport⟩ :=
    Hr ρ hρ hsmallr a ha haE F hroot Hroot
  let D (l : Fin k) : FiniteCapData γ ρ a :=
    { n := F.n, m := F.m, p := q l,
      μ := fun i => ∑ j, q l i j, ν := fun j => ∑ i, q l i j,
      V := F.V, A₀ := F.A₀, c := F.c, r := F.r, z := F.z, w := F.w, h := H l,
      nonneg := hq l, prob := hqsum l, row := fun _ => rfl, col := fun _ => rfl,
      norm := F.norm, time := F.time, sep := F.sep,
      compat := fun i j hij => F.compat i j (hsupport l i j hij), cap := hcaps l }
  have hcomponent (l : Fin k) : capScore γ ρ a F.c (q l) ≤ H l + β + κ / 2 := by
    have hb := Hb ρ hρ hsmallb a ha haE (D l)
    have heq := capScore_eq_excess (D l)
    change capScore γ ρ a F.c (q l) = (D l).excess + H l at heq
    linarith only [hb, heq]
  calc
    capScore γ ρ a F.c F.p ≤ ∑ l, π l * capScore γ ρ a F.c (q l) := hscore
    _ ≤ ∑ l, π l * (H l + β + κ / 2) :=
      sum_le_sum (fun l _ => mul_le_mul_of_nonneg_left (hcomponent l) (hπ l).le)
    _ = (∑ l, π l * H l) + β + κ / 2 := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, hπsum, one_mul]
    _ ≤ hroot + β + κ := by linarith only [hH]

/-- Near-extremizers make their supplied cap level tight against every
stochastic root upper level. No maximizing root observation is assumed. -/
theorem near_extremizer_root_level (Hreg : FiniteCapRegularization) {γ β E κ : ℝ}
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hE : 0 ≤ E) (hκ : 0 < κ)
    (Hbase : Submission.Lib.BR3RateModel.FiniteBound γ β E) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 →
      ∀ a : ℝ, 0 ≤ a → a ≤ E → ∀ F : FiniteCapData γ ρ a,
      ∀ η hroot : ℝ, β - η < F.excess → RootBound ρ γ (1 + a) F.μ F.V F.A₀ hroot →
        F.h - η - κ < hroot := by
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := finiteBound_root_uniform Hreg hγ hγ1 hE hκ Hbase
  refine ⟨ρ₀, hρ₀, fun ρ hρ hρsmall a ha haE F η hroot hnear Hroot => ?_⟩
  have hh := Hρ ρ hρ hρsmall a ha haE F hroot Hroot
  rw [capScore_eq_excess] at hh
  linarith only [hh, hnear]

/-- A near-extremizer has an actual finite stochastic root observation
within its prescribed small error of the cap level. -/
theorem near_extremizer_root_observation (Hreg : FiniteCapRegularization) {γ β E κ : ℝ}
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hE : 0 ≤ E) (hκ : 0 < κ)
    (Hbase : Submission.Lib.BR3RateModel.FiniteBound γ β E) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 →
      ∀ a : ℝ, 0 ≤ a → a ≤ E → ∀ F : FiniteCapData γ ρ a,
      ∀ η : ℝ, β - η < F.excess →
      ∃ k : ℕ, ∃ (q : Fin F.n → Fin k → ℝ) (b A : Fin k → ℝ) (r z w : Fin k → ℂ),
        (∀ i j, 0 ≤ q i j) ∧ (∀ i, ∑ j, q i j = F.μ i) ∧
        (∀ j, 0 ≤ b j ∧ b j ≤ A j ∧ A j ≤ 1 + a ∧ ‖r j‖ = 1) ∧
        (∀ i j, 0 < q i j →
          InRectangle (F.V i) (z j) (r j) (ρ ^ b j) (ρ ^ A j) ∧
          InRectangle (F.A₀ i) (w j) (r j) (ρ ^ b j) (ρ ^ A j)) ∧
        F.h - η - κ < (∑ i, ∑ j, q i j *
          (apertureWeight γ (b j) (A j) -
            Real.log (q i j / (F.μ i * ∑ l, q l j)) / Real.log (1 / ρ))) := by
  classical
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := near_extremizer_root_level Hreg hγ hγ1 hE hκ Hbase
  refine ⟨ρ₀, hρ₀, fun ρ hρ hρsmall a ha haE F η hnear => ?_⟩
  have hnot : ¬ RootBound ρ γ (1 + a) F.μ F.V F.A₀ (F.h - η - κ) := by
    intro Hroot
    exact (lt_irrefl _) (Hρ ρ hρ hρsmall a ha haE F η _ hnear Hroot)
  unfold RootBound at hnot
  push Not at hnot
  exact hnot

end Submission.Lib.BR3CapRoot
