import Mathlib

/-!
# Finite cap rate models, aspect reductions, and projection transfer

Adapted from: here:o059
Written by session x0221, using the frozen finite cap statement and the
supplied paper's order of limits. The score and cap predicates below are
written explicitly, so this general module imports no obligation.
No matched path, geometric trace, or sharp transport theorem is asserted.
-/

namespace Submission.Lib.BR3RateModel

open Finset

/-- The common oriented cap bound, with a specified horizon. -/
def CapMassBound {n : ℕ} (ρ γ L : ℝ) (μ : Fin n → ℝ) (V A₀ : Fin n → ℂ) (h : ℝ) : Prop :=
  ∀ B A : ℝ, ∀ R Z W : ℂ, 0 ≤ B → B ≤ A → A ≤ L → ‖R‖ = 1 →
    ∑ i ∈ univ.filter (fun i =>
      |((V i - Z) * R).re| ≤ ρ ^ B ∧ |((V i - Z) * R).im| ≤ ρ ^ A ∧
      |((A₀ i - W) * R).re| ≤ ρ ^ B ∧ |((A₀ i - W) * R).im| ≤ ρ ^ A), μ i ≤
      ρ ^ ((1 + γ) * B + (1 - γ) * A - h)

/-- The information term, aggregating columns with the same actual time. -/
noncomputable def logTransport {n m : ℕ} (p : Fin n → Fin m → ℝ)
    (μ : Fin n → ℝ) (ν c : Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, p i j * (Real.log (p i j / (μ i * ν j)) +
    2 * Real.log ((∑ k, if c k = c j then p i k else 0) / μ i))



open Finset

/-- All the data and hypotheses of one finite normalized transport test. -/
structure FiniteCapData (γ ρ a : ℝ) where
  n : ℕ
  m : ℕ
  p : Fin n → Fin m → ℝ
  μ : Fin n → ℝ
  ν : Fin m → ℝ
  V : Fin n → ℂ
  A₀ : Fin n → ℂ
  c : Fin m → ℝ
  r : Fin m → ℂ
  z : Fin m → ℂ
  w : Fin m → ℂ
  h : ℝ
  nonneg : ∀ i j, 0 ≤ p i j
  prob : (∑ i, ∑ j, p i j) = 1
  row : ∀ i, μ i = ∑ j, p i j
  col : ∀ j, ν j = ∑ i, p i j
  norm : ∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2
  time : ∀ j, c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1
  sep : ∀ j k, c j ≠ c k → ρ ≤ |c j - c k|
  compat : ∀ i j, 0 < p i j →
    |((V i - z j) * r j).re| ≤ 1 ∧ |((V i - z j) * r j).im| ≤ ρ ^ a ∧
    |((A₀ i + c j • V i - w j) * r j).re| ≤ ρ ∧
    |((A₀ i + c j • V i - w j) * r j).im| ≤ ρ ^ (a + 1)
  cap : CapMassBound ρ γ (1 + a) μ V A₀ h

/-- The finite score after subtracting the supplied root level. -/
noncomputable def FiniteCapData.excess {γ ρ a : ℝ} (F : FiniteCapData γ ρ a) : ℝ :=
  (1 - γ) * a - logTransport F.p F.μ F.ν F.c / Real.log (1 / ρ) - F.h

/-- The closed finite estimate at rate `β`, with its original order of quantifiers. -/
def FiniteBound (γ β E : ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 →
    ∀ a : ℝ, 0 ≤ a → a ≤ E →
    ∀ F : FiniteCapData γ ρ a, F.excess ≤ β + κ



/-- The expanded finite formula is exactly the one defining the rate predicate. -/
theorem finiteBound_iff_expanded (γ β E : ℝ) :
    FiniteBound γ β E ↔ ∀ κ : ℝ, 0 < κ → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 → ∀ a : ℝ, 0 ≤ a → a ≤ E → ∀ n m : ℕ, ∀ (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (ν : Fin m → ℝ) (V A₀ : Fin n → ℂ) (c : Fin m → ℝ) (r z w : Fin m → ℂ) (h : ℝ), (∀ i j, 0 ≤ p i j) → (∑ i, ∑ j, p i j) = 1 → (∀ i, μ i = ∑ j, p i j) → (∀ j, ν j = ∑ i, p i j) → (∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2) → (∀ j, c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1) → (∀ j k, c j ≠ c k → ρ ≤ |c j - c k|) → (∀ i j, 0 < p i j → |((V i - z j) * r j).re| ≤ 1 ∧ |((V i - z j) * r j).im| ≤ ρ ^ a ∧ |((A₀ i + c j • V i - w j) * r j).re| ≤ ρ ∧ |((A₀ i + c j • V i - w j) * r j).im| ≤ ρ ^ (a + 1)) → (∀ B A : ℝ, ∀ R Z W : ℂ, 0 ≤ B → B ≤ A → A ≤ 1 + a → ‖R‖ = 1 → ∑ i ∈ Finset.univ.filter (fun i => |((V i - Z) * R).re| ≤ ρ ^ B ∧ |((V i - Z) * R).im| ≤ ρ ^ A ∧ |((A₀ i - W) * R).re| ≤ ρ ^ B ∧ |((A₀ i - W) * R).im| ≤ ρ ^ A), μ i ≤ ρ ^ ((1 + γ) * B + (1 - γ) * A - h)) → (1 - γ) * a - (∑ i, ∑ j, p i j * (Real.log (p i j / (μ i * ν j)) + 2 * Real.log ((∑ k, if c k = c j then p i k else 0) / μ i))) / Real.log (1 / ρ) ≤ h + β + κ := by
  constructor
  · intro H κ hκ
    obtain ⟨ρ₀, hρ₀, Hρ⟩ := H κ hκ
    refine ⟨ρ₀, hρ₀, ?_⟩
    intro ρ hρ hρ₀ a ha haE n m p μ ν V A₀ c r z w h hp hprob hrow hcol hnorm
      htime hsep hcompat hcap
    let F : FiniteCapData γ ρ a :=
      ⟨n, m, p, μ, ν, V, A₀, c, r, z, w, h,
        hp, hprob, hrow, hcol, hnorm, htime, hsep, hcompat, hcap⟩
    have hh := Hρ ρ hρ hρ₀ a ha haE F
    change (1 - γ) * a - logTransport p μ ν c / Real.log (1 / ρ) - h ≤ β + κ at hh
    change (1 - γ) * a - logTransport p μ ν c / Real.log (1 / ρ) ≤ _
    linarith
  · intro H κ hκ
    obtain ⟨ρ₀, hρ₀, Hρ⟩ := H κ hκ
    refine ⟨ρ₀, hρ₀, fun ρ hρ hρ₀ a ha haE F => ?_⟩
    have hh := Hρ ρ hρ hρ₀ a ha haE F.n F.m F.p F.μ F.ν F.V F.A₀ F.c F.r F.z F.w F.h
      F.nonneg F.prob F.row F.col F.norm F.time F.sep F.compat F.cap
    change (1 - γ) * a - logTransport F.p F.μ F.ν F.c / Real.log (1 / ρ) ≤ _ at hh
    dsimp only [FiniteCapData.excess]
    linarith


theorem FiniteBound.mono_rate {γ β β' E : ℝ} (H : FiniteBound γ β E)
    (hβ : β ≤ β') : FiniteBound γ β' E := by
  intro κ hκ
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := H κ hκ
  refine ⟨ρ₀, hρ₀, fun ρ hρ hρ₀ a ha haE F => ?_⟩
  exact (Hρ ρ hρ hρ₀ a ha haE F).trans (add_le_add hβ le_rfl)

theorem FiniteBound.mono_aspect {γ β E E' : ℝ} (H : FiniteBound γ β E)
    (hE : E' ≤ E) : FiniteBound γ β E' := by
  intro κ hκ
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := H κ hκ
  exact ⟨ρ₀, hρ₀, fun ρ hρ hρ₀ a ha haE => Hρ ρ hρ hρ₀ a ha (haE.trans hE)⟩

/-- The arbitrary positive loss makes the set of rates closed from above.
The chosen precision is allowed to depend on the approximating rate. -/
theorem finiteBound_of_arbitrarily_close_rates {γ β E : ℝ}
    (H : ∀ ε : ℝ, 0 < ε → ∃ β' : ℝ, β' ≤ β + ε ∧ FiniteBound γ β' E) :
    FiniteBound γ β E := by
  intro κ hκ
  obtain ⟨β', hβ', Hβ'⟩ := H (κ / 2) (by positivity)
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := Hβ' (κ / 2) (by positivity)
  refine ⟨ρ₀, hρ₀, fun ρ hρ hρ₀ a ha haE F => ?_⟩
  have hh := Hρ ρ hρ hρ₀ a ha haE F
  linarith

/-- Every precision threshold has a finite witness to failure at one fixed
positive loss. All geometric hypotheses are part of the witness. -/
structure Violation (γ β E κ ε : ℝ) where
  ρ : ℝ
  a : ℝ
  data : FiniteCapData γ ρ a
  precision_pos : 0 < ρ
  precision_lt : ρ < min ε 1
  aspect_nonneg : 0 ≤ a
  aspect_le : a ≤ E
  score_gt : β + κ < data.excess

theorem not_finiteBound_iff {γ β E : ℝ} :
    ¬ FiniteBound γ β E ↔
      ∃ κ : ℝ, 0 < κ ∧ ∀ ε : ℝ, 0 < ε → Nonempty (Violation γ β E κ ε) := by
  classical
  constructor
  · intro H
    unfold FiniteBound at H
    push Not at H
    obtain ⟨κ, hκ, Hκ⟩ := H
    refine ⟨κ, hκ, fun ε hε => ?_⟩
    obtain ⟨ρ, hρ, hρε, a, ha, haE, F, hF⟩ := Hκ ε hε
    exact ⟨⟨ρ, a, F, hρ, hρε, ha, haE, hF⟩⟩
  · rintro ⟨κ, hκ, Hκ⟩ H
    obtain ⟨ρ₀, hρ₀, Hρ⟩ := H κ hκ
    obtain ⟨F⟩ := Hκ ρ₀ hρ₀
    exact (not_lt_of_ge (Hρ F.ρ F.precision_pos F.precision_lt
      F.a F.aspect_nonneg F.aspect_le F.data)) F.score_gt

/-- Failure of a universal improvement allows a compact aspect interval
depending on each requested rate decrement. -/
theorem not_universal_improvement_iff {γ β : ℝ} :
    (¬ ∃ δ : ℝ, 0 < δ ∧ ∀ E : ℝ, 0 ≤ E → FiniteBound γ (β - δ) E) ↔
      ∀ δ : ℝ, 0 < δ → ∃ E : ℝ, 0 ≤ E ∧ ¬ FiniteBound γ (β - δ) E := by
  push Not
  rfl

/-- Coarsening the aspect leaves the finite law unchanged, enlarges both
normal widths, and reduces the cap horizon. -/
def FiniteCapData.coarsen {γ ρ a a' : ℝ} (F : FiniteCapData γ ρ a)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (haa' : a' ≤ a) : FiniteCapData γ ρ a' where
  n := F.n
  m := F.m
  p := F.p
  μ := F.μ
  ν := F.ν
  V := F.V
  A₀ := F.A₀
  c := F.c
  r := F.r
  z := F.z
  w := F.w
  h := F.h
  nonneg := F.nonneg
  prob := F.prob
  row := F.row
  col := F.col
  norm := F.norm
  time := F.time
  sep := F.sep
  compat := by
    intro i j hij
    obtain ⟨h1, h2, h3, h4⟩ := F.compat i j hij
    exact ⟨h1, h2.trans (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 haa'), h3,
      h4.trans (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith))⟩
  cap := by
    intro B A R Z W hB hBA hA hR
    exact F.cap B A R Z W hB hBA (by linarith) hR

theorem FiniteCapData.coarsen_excess {γ ρ a a' : ℝ} (F : FiniteCapData γ ρ a)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (haa' : a' ≤ a) :
    (F.coarsen hρ hρ1 haa').excess = F.excess - (1 - γ) * (a - a') := by
  dsimp [FiniteCapData.excess, FiniteCapData.coarsen]
  ring

/-- A bound on one compact aspect range extends to a larger range with
only the exact linear loss in the aspect reward. -/
theorem FiniteBound.extend_aspect {γ β E ε : ℝ}
    (H : FiniteBound γ β E) (hγ : γ ≤ 1) (hE : 0 ≤ E) (hε : 0 ≤ ε) :
    FiniteBound γ (β + (1 - γ) * ε) (E + ε) := by
  intro κ hκ
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := H κ hκ
  refine ⟨ρ₀, hρ₀, fun ρ hρ hρ₀ a ha haE F => ?_⟩
  have hρ1 : ρ ≤ 1 := (hρ₀.trans_le (min_le_right _ _)).le
  by_cases haE' : a ≤ E
  · have hh := Hρ ρ hρ hρ₀ a ha haE' F
    have hgain : 0 ≤ (1 - γ) * ε := mul_nonneg (by linarith) hε
    linarith
  · have hEa : E ≤ a := (lt_of_not_ge haE').le
    have hh := Hρ ρ hρ hρ₀ E hE le_rfl (F.coarsen hρ hρ1 hEa)
    rw [F.coarsen_excess hρ hρ1 hEa] at hh
    have hgain : (1 - γ) * (a - E) ≤ (1 - γ) * ε :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith

/-- A positive rate gap persists on a strictly larger compact aspect range. -/
theorem FiniteBound.extend_gap {γ β E δ : ℝ}
    (H : FiniteBound γ (β - δ) E) (hγ : γ < 1) (hE : 0 ≤ E) (hδ : 0 < δ) :
    ∃ E' : ℝ, E < E' ∧ FiniteBound γ (β - δ / 2) E' := by
  let ε := δ / (2 * (1 - γ))
  have hε : 0 < ε := div_pos hδ (by linarith)
  refine ⟨E + ε, by linarith, ?_⟩
  have hh := H.extend_aspect hγ.le hE hε.le
  have hrate : (β - δ) + (1 - γ) * ε = β - δ / 2 := by
    have hne : 1 - γ ≠ 0 := ne_of_gt (by linarith)
    dsimp [ε]
    field_simp [hne]
    <;> ring
  rwa [hrate] at hh

/-- A finite configuration with positive aspect and score close to `β`.
The upper aspect bound is fixed before the precision is chosen. -/
structure NearExtremizer (γ β A E η ε : ℝ) where
  ρ : ℝ
  a : ℝ
  data : FiniteCapData γ ρ a
  precision_pos : 0 < ρ
  precision_lt : ρ < min ε 1
  aspect_gt : A < a
  aspect_nonneg : 0 ≤ a
  aspect_le : a ≤ E
  score_lower : β - η < data.excess
  score_upper : data.excess ≤ β + η

/-- A finite failure at a rate above the supplied gap forces witnesses
outside that gap's aspect range. -/
theorem near_extremizers_of_rate_failure {γ β A E δ η θ : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hθη : θ ≤ η) (hθδ : θ < δ / 2)
    (Hbase : FiniteBound γ β E)
    (Hgap : FiniteBound γ (β - δ) A)
    (Hfail : ¬ FiniteBound γ (β - θ) E) :
    ∀ ε : ℝ, 0 < ε → Nonempty (NearExtremizer γ β A E η ε) := by
  obtain ⟨κ, hκ, Hκ⟩ := not_finiteBound_iff.mp Hfail
  obtain ⟨ρb, hρb, Hb⟩ := Hbase η hη
  obtain ⟨ρg, hρg, Hg⟩ := Hgap (δ / 2) (by positivity)
  intro ε hε
  obtain ⟨F⟩ := Hκ (min ε (min ρb ρg)) (lt_min hε (lt_min hρb hρg))
  have hρ : F.ρ < min ε (min ρb ρg) := F.precision_lt.trans_le (min_le_left _ _)
  have hρ1 : F.ρ < 1 := F.precision_lt.trans_le (min_le_right _ _)
  have hρb' : F.ρ < min ρb 1 := lt_min
    (hρ.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hρ1
  have hρg' : F.ρ < min ρg 1 := lt_min
    (hρ.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hρ1
  have hlower : β - η < F.data.excess := by
    have hh := F.score_gt
    linarith
  have hupper : F.data.excess ≤ β + η :=
    Hb F.ρ F.precision_pos hρb' F.a F.aspect_nonneg F.aspect_le F.data
  have haspect : A < F.a := by
    by_contra h
    have haA : F.a ≤ A := le_of_not_gt h
    have hh := Hg F.ρ F.precision_pos hρg' F.a F.aspect_nonneg haA F.data
    have hl := F.score_gt
    linarith
  exact ⟨⟨F.ρ, F.a, F.data, F.precision_pos,
    lt_min (hρ.trans_le (min_le_left _ _)) hρ1, haspect, F.aspect_nonneg,
    F.aspect_le, hlower, hupper⟩⟩

/-- Failure of improvement at the given rate yields arbitrarily accurate
finite witnesses outside the whole aspect neighborhood of the supplied gap.
No common precision threshold over the aspect ranges is required. -/
theorem near_extremizers_of_no_improvement {γ β A δ : ℝ}
    (_hA : 0 < A) (hδ : 0 < δ)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E)
    (Hgap : FiniteBound γ (β - δ) A)
    (Hfail : ¬ ∃ δ' : ℝ, 0 < δ' ∧
      ∀ E : ℝ, 0 ≤ E → FiniteBound γ (β - δ') E) :
    ∀ η : ℝ, 0 < η → ∃ E : ℝ, 0 ≤ E ∧
      ∀ ε : ℝ, 0 < ε → Nonempty (NearExtremizer γ β A E η ε) := by
  intro η hη
  let θ := min η (δ / 4)
  have hθ : 0 < θ := lt_min hη (by positivity)
  have hθη : θ ≤ η := min_le_left _ _
  have hθδ : θ < δ / 2 := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨E, hE, HE⟩ := not_universal_improvement_iff.mp Hfail θ hθ
  exact ⟨E, hE, near_extremizers_of_rate_failure hδ hη hθη hθδ (Hbase E hE) Hgap HE⟩

/-- On a single critical compact range the witnesses remain in that range. -/
theorem near_extremizers_on_critical_range {γ β A E δ : ℝ}
    (hδ : 0 < δ) (Hbase : FiniteBound γ β E)
    (Hgap : FiniteBound γ (β - δ) A)
    (Hcritical : ∀ θ : ℝ, 0 < θ → ¬ FiniteBound γ (β - θ) E) :
    ∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε →
      Nonempty (NearExtremizer γ β A E η ε) := by
  intro η hη
  let θ := min η (δ / 4)
  have hθ : 0 < θ := lt_min hη (by positivity)
  have hθη : θ ≤ η := min_le_left _ _
  have hθδ : θ < δ / 2 := (min_le_right _ _).trans_lt (by linarith)
  exact near_extremizers_of_rate_failure hδ hη hθη hθδ Hbase Hgap (Hcritical θ hθ)

/-- On this range the rate cannot be decreased by any positive amount. -/
def CriticalAspect (γ β E : ℝ) : Prop :=
  0 ≤ E ∧ ∀ δ : ℝ, 0 < δ → ¬ FiniteBound γ (β - δ) E

/-- Once the geometric compactification supplies a critical compact aspect
range, there is a least one. The given gap makes this least aspect positive.
This statement does not supply geometric compactification. -/
theorem exists_least_critical_aspect {γ β A δ : ℝ}
    (hγ : γ < 1) (hA : 0 < A) (hδ : 0 < δ)
    (Hgap : FiniteBound γ (β - δ) A)
    (Hnonempty : ∃ E : ℝ, CriticalAspect γ β E) :
    ∃ m : ℝ, 0 < m ∧ A < m ∧ CriticalAspect γ β m ∧
      (∀ E : ℝ, CriticalAspect γ β E → m ≤ E) ∧
      ∀ E : ℝ, 0 ≤ E → E < m → ∃ δ' : ℝ, 0 < δ' ∧ FiniteBound γ (β - δ') E := by
  classical
  let S : Set ℝ := {E | CriticalAspect γ β E}
  have hS : S.Nonempty := Hnonempty
  have hbdd : BddBelow S := ⟨0, fun E hE => hE.1⟩
  let m := sInf S
  have hAm : A ≤ m := by
    apply le_csInf hS
    intro E hE
    by_contra h
    have hEA : E ≤ A := (lt_of_not_ge h).le
    exact hE.2 δ hδ (Hgap.mono_aspect hEA)
  have hm : 0 < m := hA.trans_le hAm
  have hleast : ∀ E : ℝ, CriticalAspect γ β E → m ≤ E :=
    fun E hE => csInf_le hbdd hE
  have hcritical : CriticalAspect γ β m := by
    refine ⟨hm.le, fun δ' hδ' Hm => ?_⟩
    obtain ⟨m', hmm', Hm'⟩ := Hm.extend_gap hγ hm.le hδ'
    have hbound : m' ≤ m := by
      apply le_csInf hS
      intro E hE
      by_contra h
      have hEm' : E ≤ m' := (lt_of_not_ge h).le
      exact hE.2 (δ' / 2) (by positivity) (Hm'.mono_aspect hEm')
    exact (not_lt_of_ge hbound) hmm'
  have hAm' : A < m := by
    by_contra h
    have hmA : m = A := le_antisymm (le_of_not_gt h) hAm
    exact hcritical.2 δ hδ (hmA ▸ Hgap)
  refine ⟨m, hm, hAm', hcritical, hleast, fun E hE hEm => ?_⟩
  by_contra H
  push Not at H
  have hEcrit : CriticalAspect γ β E := ⟨hE, H⟩
  exact (not_lt_of_ge (hleast E hEcrit)) hEm

/-- Failure on one fixed compact aspect range has a least positive critical
aspect. Finite witnesses can be chosen with aspect and score arbitrarily
close to that same number and rate, before choosing the precision.
No limiting path or geometric trace is asserted. -/
theorem least_aspect_finite_witnesses {γ β A δ E₀ : ℝ}
    (hγ : γ < 1) (hA : 0 < A) (hδ : 0 < δ)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E)
    (Hgap : FiniteBound γ (β - δ) A)
    (Hcritical : CriticalAspect γ β E₀) :
    ∃ m : ℝ, 0 < m ∧ A < m ∧ m ≤ E₀ ∧ CriticalAspect γ β m ∧
      (∀ E : ℝ, 0 ≤ E → E < m →
        ∃ δ' : ℝ, 0 < δ' ∧ FiniteBound γ (β - δ') E) ∧
      ∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε →
        Nonempty (NearExtremizer γ β (m - η) m η ε) := by
  obtain ⟨m, hm, hAm, Hm, Hleast, Hbelow⟩ :=
    exists_least_critical_aspect hγ hA hδ Hgap ⟨E₀, Hcritical⟩
  refine ⟨m, hm, hAm, Hleast E₀ Hcritical, Hm, Hbelow, ?_⟩
  intro η hη ε hε
  let a₀ := max A (m - η)
  have ha₀ : 0 ≤ a₀ := hA.le.trans (le_max_left _ _)
  have ha₀m : a₀ < m := max_lt hAm (by linarith)
  obtain ⟨δ', hδ', Hδ'⟩ := Hbelow a₀ ha₀ ha₀m
  obtain ⟨F⟩ := near_extremizers_on_critical_range hδ'
    (Hbase m hm.le) Hδ' Hm.2 η hη ε hε
  exact ⟨⟨F.ρ, F.a, F.data, F.precision_pos, F.precision_lt,
    (le_max_right A (m - η)).trans_lt F.aspect_gt,
    F.aspect_nonneg, F.aspect_le, F.score_lower, F.score_upper⟩⟩

/-- The weighted planar projection hypothesis, exactly as frozen in o059. -/
def ProjectionHypothesis : Prop :=
  ∀ d s α : ℝ, 0 < d → d ≤ 2 → 0 < s → s ≤ 1 → 0 < α → ∃ η ρ₁ : ℝ, 0 < η ∧ 0 < ρ₁ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₁ → ∀ (X : Finset (EuclideanSpace ℝ (Fin 2))) (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (B : Finset ℕ) (ν a : ℕ → ℝ) (G : Finset (EuclideanSpace ℝ (Fin 2) × ℕ)) (M : ℕ), (∀ x ∈ X, 0 ≤ μ x ∧ |x 0| ≤ 1 ∧ |x 1| ≤ 1) → ∑ x ∈ X, μ x = 1 → (∀ b ∈ B, 0 ≤ ν b ∧ |a b| ≤ 1) → ∑ b ∈ B, ν b = 1 → (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → ∑ x ∈ X.filter (fun x => dist x z ≤ r), μ x ≤ ρ ^ (-η) * r ^ d) → (∀ t r : ℝ, ρ ≤ r → r ≤ 1 → ∑ b ∈ B.filter (fun b => |a b - t| ≤ r), ν b ≤ ρ ^ (-η) * r ^ s) → ρ ^ η ≤ ∑ p ∈ G.filter (fun p => p.1 ∈ X ∧ p.2 ∈ B), μ p.1 * ν p.2 → (∀ b ∈ B, ∃ S : Finset ℝ, S.card ≤ M ∧ ∀ x ∈ X, (x, b) ∈ G → ∃ c ∈ S, |x 1 - a b * x 0 - c| ≤ ρ) → ρ ^ (-(min 1 (min d ((d + s) / 2))) + α) ≤ (M : ℝ)

open Finset

/-- A weighted finite configuration to which the projection hypothesis applies. -/
structure ProjectionConfiguration (ρ η d s : ℝ) where
  X : Finset (EuclideanSpace ℝ (Fin 2))
  μ : EuclideanSpace ℝ (Fin 2) → ℝ
  B : Finset ℕ
  ν : ℕ → ℝ
  slope : ℕ → ℝ
  G : Finset (EuclideanSpace ℝ (Fin 2) × ℕ)
  M : ℕ
  point_support : ∀ x ∈ X, 0 ≤ μ x ∧ |x 0| ≤ 1 ∧ |x 1| ≤ 1
  point_prob : ∑ x ∈ X, μ x = 1
  parameter_support : ∀ b ∈ B, 0 ≤ ν b ∧ |slope b| ≤ 1
  parameter_prob : ∑ b ∈ B, ν b = 1
  point_frostman : ∀ z : EuclideanSpace ℝ (Fin 2), ∀ r : ℝ,
    ρ ≤ r → r ≤ 1 →
    ∑ x ∈ X.filter (fun x => dist x z ≤ r), μ x ≤ ρ ^ (-η) * r ^ d
  parameter_frostman : ∀ t r : ℝ, ρ ≤ r → r ≤ 1 →
    ∑ b ∈ B.filter (fun b => |slope b - t| ≤ r), ν b ≤ ρ ^ (-η) * r ^ s
  retained_mass : ρ ^ η ≤
    ∑ p ∈ G.filter (fun p => p.1 ∈ X ∧ p.2 ∈ B), μ p.1 * ν p.2
  projection_cover : ∀ b ∈ B, ∃ S : Finset ℝ, S.card ≤ M ∧
    ∀ x ∈ X, (x, b) ∈ G → ∃ c ∈ S, |x 1 - slope b * x 0 - c| ≤ ρ

theorem ProjectionHypothesis.lower_bound (H : ProjectionHypothesis)
    {d s α : ℝ} (hd : 0 < d) (hd2 : d ≤ 2)
    (hs : 0 < s) (hs1 : s ≤ 1) (hα : 0 < α) :
    ∃ η ρ₁ : ℝ, 0 < η ∧ 0 < ρ₁ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < ρ₁ →
      ∀ F : ProjectionConfiguration ρ η d s,
        ρ ^ (-min 1 (min d ((d + s) / 2)) + α) ≤ (F.M : ℝ) := by
  obtain ⟨η, ρ₁, hη, hρ₁, Hρ⟩ := H d s α hd hd2 hs hs1 hα
  refine ⟨η, ρ₁, hη, hρ₁, fun ρ hρ hρ₁ F => ?_⟩
  exact Hρ ρ hρ hρ₁ F.X F.μ F.B F.ν F.slope F.G F.M
    F.point_support F.point_prob F.parameter_support F.parameter_prob
    F.point_frostman F.parameter_frostman F.retained_mass F.projection_cover

/-- The strict version of matched-clock rate transfer. A source increment
`d > 0` rules out a target rate `t < min 1 (d+s)` when the joint point law
has exponent `d+t` and the projected fibers have at most `ρ^(-t)` cells. -/
theorem ProjectionHypothesis.strict_rate_transfer (H : ProjectionHypothesis)
    {d t s : ℝ} (hd : 0 < d) (ht : 0 ≤ t) (hdt : d + t ≤ 2)
    (hs : 0 < s) (hs1 : s ≤ 1) (ht1 : t < 1) (htds : t < d + s) :
    ∃ η ρ₁ : ℝ, 0 < η ∧ 0 < ρ₁ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < ρ₁ →
      ∀ F : ProjectionConfiguration ρ η (d + t) s,
        ¬ (F.M : ℝ) ≤ ρ ^ (-t) := by
  let q := min 1 (min (d + t) ((d + t + s) / 2))
  have htq : t < q := lt_min ht1 (lt_min (by linarith) (by linarith))
  let α := (q - t) / 2
  have hα : 0 < α := by dsimp [α]; linarith
  obtain ⟨η, ρ₁, hη, hρ₁, Hρ⟩ := H.lower_bound (by linarith) hdt hs hs1 hα
  refine ⟨η, min ρ₁ 1, hη, lt_min hρ₁ zero_lt_one, fun ρ hρ hρ₁ F hM => ?_⟩
  have hlower : ρ ^ (-q + α) ≤ (F.M : ℝ) :=
    Hρ ρ hρ (hρ₁.trans_le (min_le_left _ _)) F
  have hsmall : ρ < 1 := hρ₁.trans_le (min_le_right _ _)
  have hstrict : ρ ^ (-t) < ρ ^ (-q + α) := by
    apply Real.rpow_lt_rpow_of_exponent_gt hρ hsmall
    dsimp [α]
    linarith
  exact (not_lt_of_ge (hlower.trans hM)) hstrict

/-- Rate transfer survives fixed small errors in both Frostman exponents
and in the upper bound on the number of projected cells. -/
theorem ProjectionHypothesis.robust_rate_transfer (H : ProjectionHypothesis)
    {d t s : ℝ} (hd : 0 < d) (ht : 0 ≤ t) (hdt : d + t ≤ 2)
    (hs : 0 < s) (hs1 : s ≤ 1) (ht1 : t < 1) (htds : t < d + s) :
    ∃ ε η ρ₁ : ℝ, 0 < ε ∧ 0 < η ∧ 0 < ρ₁ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < ρ₁ →
      ∀ F : ProjectionConfiguration ρ η (d + t - ε) (s - ε),
        ¬ (F.M : ℝ) ≤ ρ ^ (-t - ε) := by
  let q := min d (min s (min (1 - t) (d + s - t)))
  have hq : 0 < q := lt_min hd (lt_min hs (lt_min (by linarith) (by linarith)))
  let ε := q / 16
  have hε : 0 < ε := div_pos hq (by norm_num)
  have hεd : 16 * ε ≤ d := by
    have hh : q ≤ d := min_le_left _ _
    dsimp [ε]
    linarith
  have hεs : 16 * ε ≤ s := by
    have hh : q ≤ s := (min_le_right _ _).trans (min_le_left _ _)
    dsimp [ε]
    linarith
  have hε1 : 16 * ε ≤ 1 - t := by
    have hh : q ≤ 1 - t :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    dsimp [ε]
    linarith
  have hεgap : 16 * ε ≤ d + s - t := by
    have hh : q ≤ d + s - t :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    dsimp [ε]
    linarith
  obtain ⟨η, ρ₁, hη, hρ₁, Hρ⟩ := H.strict_rate_transfer
    (d := d - 2 * ε) (t := t + ε) (s := s - ε)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  rw [show (d - 2 * ε) + (t + ε) = d + t - ε by ring] at Hρ
  refine ⟨ε, η, ρ₁, hε, hη, hρ₁, fun ρ hρ hρ₁ F hM => ?_⟩
  apply Hρ ρ hρ hρ₁ F
  simpa only [neg_add, sub_eq_add_neg] using hM

end Submission.Lib.BR3RateModel
