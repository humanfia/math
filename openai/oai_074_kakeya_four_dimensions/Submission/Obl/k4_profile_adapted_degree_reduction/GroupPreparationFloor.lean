import Submission.Obl.k4_profile_adapted_degree_reduction.GroupPreparation

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4PotentialGroupSources

noncomputable section

/-- The fixed three-code overhead fits in a doubled positive power. -/
theorem three_ceil_le_ceil_double_power {N α : ℝ} (hN : 0 < N) (hlarge : 8 ≤ N^α) :
    3 * ⌈N^α⌉₊ ≤ ⌈N^(2*α)⌉₊ := by
  have hceil : (⌈N^α⌉₊ : ℝ) ≤ N^α + 1 :=
    (Nat.ceil_lt_add_one (Real.rpow_nonneg hN.le _)).le
  have hs : (N^α)^2 = N^(2*α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    congr 1
    ring
  have hr : 3 * (⌈N^α⌉₊ : ℝ) ≤ (⌈N^(2*α)⌉₊ : ℝ) := by
    calc
      _ ≤ 3 * (N^α + 1) := by linarith
      _ ≤ (N^α)^2 := by nlinarith
      _ = N^(2*α) := hs
      _ ≤ _ := Nat.le_ceil _
  exact_mod_cast hr

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- Genuine group preparation keeps a fixed power of the original selected
mass, uniformly in the ambient intercept catalogue and future observed cells. -/
theorem AtlasData.Valid.prepared_group_floor {Z : Type*}
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [Countable Z]
    [∀ w, IsFiniteMeasure (originalLaw ν E w)]
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hα : 0 ≤ α) (hB : ∀ w, 0 < B w)
    (hj : ∀ b, j (d.Χ b) < 2 ^ T d.i)
    (keep : Fin d.C₂ → Prop) (hH : ∀ w, MeasurableSet (H w))
    {width : ℝ} (hw : 0 < width) (hsmall : δ Nk L ≤ δ Nk (r d.i))
    (hbudget : d.originalFitError Nk r T α e + 2 * Nk^α * δ Nk L ≤ width)
    (G : Finset ℤ) (hG : ∀ a p, p ∈ d.F₂ a →
      OriginalInterceptGroups.code (d.stripParent T γ j R hj a) (d.P₂ a) width p ∈ G)
    (bad : Fin W → Set Ev) (hbad : ∀ w, MeasurableSet (bad w))
    (cell : Fin d.C₂ → Ob → Z) (hcell : ∀ a, Measurable (cell a))
    {c : ℝ} (hc : 20*α ≤ c) (hκ : 0 < κ) (hκcap : κ ≤ Nk^α)
    (hlarge : 8 ≤ Nk^α) (hmargin : 512 ≤ Nk^(14*α))
    (htotal : ∑ w, ENNReal.ofReal (ω w) * originalLaw ν E w univ ≤ 1)
    (hbadmass : ∑ w, ENNReal.ofReal (ω w) * originalLaw ν E w (bad w) ≤
      2 * ENNReal.ofReal (Nk^(-c)))
    (hmass : ENNReal.ofReal (Nk^(-α) * κ⁻¹ / 32) ≤ (d.mask keep).mass ω ν γ H) :
    let S := d.groupSource T j R γ hj keep H width G
    let O := fun w => obs (B w) (δ Nk L)
    let code := fun a : Fin d.C₂ × G => cell a.1 ∘ O (γ (d.Χ a.1))
    ∃ U : (Fin d.C₂ × G) → Set Ev,
      OriginalPreparedFamily (originalLaw ν E) (fun a : Fin d.C₂ × G => γ (d.Χ a.1))
        O S code bad (ENNReal.ofReal (Nk^(-20*α))) (ENNReal.ofReal (Nk^(-20*α))) U ∧
      ENNReal.ofReal (Nk^(-2*α) * κ⁻¹ / 64) ≤
        ∑ a, ENNReal.ofReal (ω (γ (d.Χ a.1))) * originalLaw ν E (γ (d.Χ a.1)) (U a) := by
  dsimp only
  let θ := ENNReal.ofReal (Nk^(-20*α))
  obtain ⟨U, hU, hcover⟩ := hd.prepare_original_groups hN hB hj keep hH hw hsmall hbudget G hG
    bad hbad cell hcell θ θ
  refine ⟨U, hU, ?_⟩
  have hN0 : 0 < Nk := zero_lt_one.trans_le hN
  have hpow : Nk^α ≤ Nk^(2*α) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hK3 : 3 * (⌈Nk^α⌉₊ : ENNReal) ≤ (⌈Nk^(2*α)⌉₊ : ENNReal) := by
    exact_mod_cast three_ceil_le_ceil_double_power hN0 hlarge
  have hK : (⌈Nk^α⌉₊ : ENNReal) ≤ (⌈Nk^(2*α)⌉₊ : ENNReal) := by
    exact_mod_cast Nat.ceil_mono hpow
  have hM : (d.mask keep).mass ω ν γ H ≤ (⌈Nk^(2*α)⌉₊ : ENNReal) := by
    calc
      _ ≤ (⌈Nk^α⌉₊ : ENNReal) * ∑ w, ENNReal.ofReal (ω w) * originalLaw ν E w univ :=
        hd.mask_mass_le_original keep hH
      _ ≤ (⌈Nk^α⌉₊ : ENNReal) := by simpa only [mul_one] using mul_le_mul' le_rfl htotal
      _ ≤ _ := hK
  have hcover' : (d.mask keep).mass ω ν γ H ≤
      (∑ a, ENNReal.ofReal (ω (γ (d.Χ a.1))) * originalLaw ν E (γ (d.Χ a.1)) (U a)) +
      (⌈Nk^(2*α)⌉₊ : ENNReal) * θ * (∑ w, ENNReal.ofReal (ω w) * originalLaw ν E w univ) +
      (⌈Nk^(2*α)⌉₊ : ENNReal) * (∑ w, ENNReal.ofReal (ω w) * originalLaw ν E w (bad w)) +
      θ * (d.mask keep).mass ω ν γ H := by
    apply hcover.trans
    gcongr
  have hmass' : ENNReal.ofReal (Nk^(-(2*α)) * κ⁻¹ / 32) ≤ (d.mask keep).mass ω ν γ H := by
    apply le_trans _ hmass
    apply ENNReal.ofReal_le_ofReal
    gcongr
    linarith
  have hb := preparation_power_budget hN (by linarith : 0 ≤ 2*α)
    (by linarith : 10*(2*α) ≤ c) hκ (hκcap.trans hpow)
    (by convert hmargin using 1 <;> congr 1 <;> ring)
  have hexp : -10*(2*α) = -20*α := by ring
  simp only [hexp] at hb
  have hh := retain_original_prepared_mass (by positivity) hmass' hM htotal hbadmass hcover'
    (by convert hb using 1 <;> congr 1 <;> ring)
  convert hh using 1 <;> congr 1 <;> ring

end
end Submission.Obl.k4_profile_adapted_degree_reduction
