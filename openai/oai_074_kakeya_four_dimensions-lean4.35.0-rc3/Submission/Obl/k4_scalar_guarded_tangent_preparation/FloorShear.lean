import Mathlib

namespace Submission.Obl.k4_scalar_guarded_tangent_preparation

open MeasureTheory Set
open scoped ENNReal

/-- Subtracting a real offset creates only the two adjacent carry labels. -/
theorem floor_sub_two_choices (a b : ℝ) :
    (⌊a - b⌋ : ℤ) = ⌊a⌋ - ⌊b⌋ ∨ (⌊a - b⌋ : ℤ) = ⌊a⌋ - ⌊b⌋ - 1 := by
  have h₁ := Int.le_floor_add (a - b) b
  have h₂ := Int.le_floor_add_floor (a - b) b
  rw [sub_add_cancel] at h₁ h₂
  omega

/-- A base-dependent integer translation preserves the original counting
reference in each fiber. -/
theorem counted_shift_preserving
    {B : Type*} [MeasurableSpace B] (μ : Measure B) [SFinite μ]
    (c : B → ℤ) (hc : Measurable c) :
    MeasurePreserving (fun p : B × ℤ => (p.1, p.2 - c p.1))
      (μ.prod Measure.count) (μ.prod Measure.count) := by
  apply (MeasurePreserving.id μ).skew_product (g := fun (b : B) (z : ℤ) => z - c b)
    (measurable_snd.sub (hc.comp measurable_fst))
  apply Filter.Eventually.of_forall
  intro b
  simpa only [sub_eq_add_neg] using
    (map_add_right_eq_self (Measure.count : Measure ℤ) (-c b))

/-- The same count-preserving shift may precede any measured base change. -/
theorem counted_shift_map
    {B B' : Type*} [MeasurableSpace B] [MeasurableSpace B']
    (μ : Measure B) [SFinite μ] (ν : Measure B') (F : B → B') (hF : Measurable F)
    (J : ℝ≥0∞) (hbase : μ.map F = J • ν) (c : B → ℤ) (hc : Measurable c) :
    (μ.prod Measure.count).map (fun p : B × ℤ => (F p.1, p.2 - c p.1)) =
      J • (ν.prod Measure.count) := by
  have hshift : Measurable (fun p : B × ℤ => (p.1, p.2 - c p.1)) :=
    measurable_fst.prodMk (measurable_snd.sub (hc.comp measurable_fst))
  have hFprod : Measurable (Prod.map F (id : ℤ → ℤ)) := hF.prodMap measurable_id
  calc
    _ = ((μ.prod Measure.count).map (fun p : B × ℤ => (p.1, p.2 - c p.1))).map
        (Prod.map F (id : ℤ → ℤ)) := (Measure.map_map hFprod hshift).symm
    _ = (μ.prod Measure.count).map (Prod.map F (id : ℤ → ℤ)) := by
      rw [(counted_shift_preserving μ c hc).map_eq]
    _ = (μ.map F).prod Measure.count := by
      rw [← Measure.map_prod_map μ Measure.count hF measurable_id, Measure.map_id]
    _ = _ := by rw [hbase, Measure.prod_smul_left]

/-- A map that chooses between two reference-observation readouts is
dominated by their two pushforwards; the choice is needed only a.e. -/
theorem map_le_two_readouts
    {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure Ω) (X : Ω → A) (hX : Measurable X)
    (Y : Ω → B) (hY : Measurable Y) (F G : A → B) (hF : Measurable F) (hG : Measurable G)
    (hchoice : ∀ᵐ x ∂μ, Y x = F (X x) ∨ Y x = G (X x)) :
    μ.map Y ≤ (μ.map X).map F + (μ.map X).map G := by
  apply Measure.le_iff.2
  intro S hS
  rw [Measure.add_apply, Measure.map_apply hY hS, Measure.map_apply hF hS,
    Measure.map_apply hG hS, Measure.map_apply hX (hF hS), Measure.map_apply hX (hG hS)]
  apply (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [hchoice] with x hx
  intro hxS
  rcases hx with hx | hx
  · exact Or.inl (by simpa only [Set.mem_preimage, hx] using hxS)
  · exact Or.inr (by simpa only [Set.mem_preimage, hx] using hxS)

/-- Subtracting any measurable base function before taking the hidden
floor bin costs only two in a continuous-times-counting density ceiling.
The base Jacobian and original mass normalization stay explicit. -/
theorem shifted_floor_density_ceiling
    {Ω B B' : Type*} [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace B']
    (σ : Measure Ω) (base : Ω → B) (hbase : Measurable base)
    (X : Ω → ℝ) (hX : Measurable X) (P : B → ℝ) (hP : Measurable P)
    (F : B → B') (hF : Measurable F) {a : ℝ} (_ha : 0 < a)
    (μ : Measure B) [SFinite μ] (ν : Measure B') (C J : ℝ≥0∞)
    (hμ : μ.map F = J • ν)
    (hσ : σ.map (fun x => (base x, (⌊X x / a⌋ : ℤ))) ≤ C • (μ.prod Measure.count)) :
    σ.map (fun x => (F (base x), (⌊(X x - P (base x)) / a⌋ : ℤ))) ≤
      (2 * C * J) • (ν.prod Measure.count) := by
  let c := fun b => (⌊P b / a⌋ : ℤ)
  have hc : Measurable c := (hP.div_const a).floor
  let G₀ := fun p : B × ℤ => (F p.1, p.2 - c p.1)
  let G₁ := fun p : B × ℤ => (F p.1, p.2 - (c p.1 + 1))
  have hG₀ : Measurable G₀ := (hF.comp measurable_fst).prodMk
    (measurable_snd.sub (hc.comp measurable_fst))
  have hG₁ : Measurable G₁ := (hF.comp measurable_fst).prodMk
    (measurable_snd.sub ((hc.comp measurable_fst).add_const 1))
  have hold : Measurable (fun x => (base x, (⌊X x / a⌋ : ℤ))) :=
    hbase.prodMk (hX.div_const a).floor
  have hnew : Measurable (fun x => (F (base x), (⌊(X x - P (base x)) / a⌋ : ℤ))) :=
    (hF.comp hbase).prodMk ((hX.sub (hP.comp hbase)).div_const a).floor
  have hchoice : ∀ᵐ x ∂σ,
      (F (base x), (⌊(X x - P (base x)) / a⌋ : ℤ)) = G₀ (base x, ⌊X x / a⌋) ∨
      (F (base x), (⌊(X x - P (base x)) / a⌋ : ℤ)) = G₁ (base x, ⌊X x / a⌋) := by
    apply Filter.Eventually.of_forall
    intro x
    have h := floor_sub_two_choices (X x / a) (P (base x) / a)
    rw [← sub_div] at h
    rcases h with h | h
    · exact Or.inl (Prod.ext rfl h)
    · apply Or.inr
      apply Prod.ext
      · rfl
      · dsimp only [G₁, c]
        omega
  have h₀ : (σ.map (fun x => (base x, (⌊X x / a⌋ : ℤ)))).map G₀ ≤
      (C * J) • (ν.prod Measure.count) := by
    apply (Measure.map_mono hσ hG₀).trans_eq
    rw [Measure.map_smul C hG₀.aemeasurable, counted_shift_map μ ν F hF J hμ c hc, smul_smul]
  have h₁ : (σ.map (fun x => (base x, (⌊X x / a⌋ : ℤ)))).map G₁ ≤
      (C * J) • (ν.prod Measure.count) := by
    apply (Measure.map_mono hσ hG₁).trans_eq
    rw [Measure.map_smul C hG₁.aemeasurable,
      counted_shift_map μ ν F hF J hμ (fun b => c b + 1) (hc.add_const 1), smul_smul]
  apply (map_le_two_readouts σ _ hold _ hnew G₀ G₁ hG₀ hG₁ hchoice).trans
  apply (add_le_add h₀ h₁).trans_eq
  rw [← add_smul]
  congr 1
  ring

end Submission.Obl.k4_scalar_guarded_tangent_preparation
