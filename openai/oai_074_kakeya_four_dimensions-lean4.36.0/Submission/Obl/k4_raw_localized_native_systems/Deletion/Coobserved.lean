/- Adapted from this LOT tree o105, session x0548, commit 6ab86148e24dd228044f997c2188e8d03c811f1b,
   Submission/Obl/k4_critical_path_framework/CoobservedLabelMass.lean. -/
import Submission.Obl.k4_raw_localized_native_systems.Deletion.UniformVelocity
import Submission.Lib.K4VelocityStrips.StripIntersections

namespace Submission.Obl.k4_raw_localized_native_systems.Deletion

open MeasureTheory Set Filter
open Submission.Obl.k4_finite_width_output_exclusion
open scoped ENNReal

/-- Two original short observed label lists control their simultaneous
incidences. Only their product size and common-velocity diameter are charged. -/
theorem uniform_coobserved_small_velocity {p : Data} (hp : Valid p) {u : ℝ}
    (hu : 0 < u) (huη : u ≤ p.η * p.L) :
    ∃ τ c : ℝ, 0 < τ ∧ τ ≤ u / 100 ∧ 0 < c ∧ ∀ᶠ k in atTop,
      ∀ (C₁ C₂ : ℕ) (κ₁ κ₂ : ℝ)
        (F₁ : Fin (p.W k) → Fin C₁ → Set Point)
        (F₂ : Fin (p.W k) → Fin C₂ → Set Point)
        (lst₁ : Fin (p.W k) → Observation → Finset (Fin C₁))
        (lst₂ : Fin (p.W k) → Observation → Finset (Fin C₂))
        (bad : Fin (p.W k) → Fin C₁ → Fin C₂ → Prop),
        0 ≤ κ₁ → 0 ≤ κ₂ → κ₁ * κ₂ ≤ p.N k ^ τ →
        (∀ γ b, MeasurableSet {o | b ∈ lst₁ γ o}) →
        (∀ γ b, MeasurableSet {o | b ∈ lst₂ γ o}) →
        (∀ γ o, ((lst₁ γ o).card : ℝ) ≤ κ₁) →
        (∀ γ o, ((lst₂ γ o).card : ℝ) ≤ κ₂) →
        (∀ γ b q, q ∈ F₁ γ b →
          b ∈ lst₁ γ (obs (p.B k γ) (δ (p.N k) p.L) q)) →
        (∀ γ b q, q ∈ F₂ γ b →
          b ∈ lst₂ γ (obs (p.B k γ) (δ (p.N k) p.L) q)) →
        (∀ γ b₁ b₂, bad γ b₁ b₂ → ∀ q ∈ F₁ γ b₁ ∩ F₂ γ b₂,
          ∀ q' ∈ F₁ γ b₁ ∩ F₂ γ b₂, dist (v q.1) (v q'.1) ≤ δ (p.N k) u) →
        (∑ γ, ENNReal.ofReal (p.ω k γ) *
          (((p.ν k γ).prod volume).restrict (p.E k γ))
            {q | ∃ b₁ b₂, q ∈ F₁ γ b₁ ∧ q ∈ F₂ γ b₂ ∧ bad γ b₁ b₂}) ≤
              ENNReal.ofReal (p.N k ^ (-c)) := by
  classical
  obtain ⟨τ, c, hτ, hτu, hc, hevent⟩ := uniform_small_velocity_labels hp hu huη
  refine ⟨τ, c, hτ, hτu, hc, ?_⟩
  filter_upwards [hevent] with k hk
  intro C₁ C₂ κ₁ κ₂ F₁ F₂ lst₁ lst₂ bad hκ₁ hκ₂ hκN
    hm₁ hm₂ hcard₁ hcard₂ hknown₁ hknown₂ hdiam
  let e : Fin C₁ × Fin C₂ ≃ Fin (C₁ * C₂) := finProdFinEquiv
  let F (γ : Fin (p.W k)) (b : Fin (C₁ * C₂)) : Set Point :=
    {q | q ∈ F₁ γ (e.symm b).1 ∧ q ∈ F₂ γ (e.symm b).2 ∧
      bad γ (e.symm b).1 (e.symm b).2}
  let lst (γ : Fin (p.W k)) (o : Observation) : Finset (Fin (C₁ * C₂)) :=
    ((lst₁ γ o).product (lst₂ γ o)).map e.toEmbedding
  have hmem (γ : Fin (p.W k)) (o : Observation) (b : Fin (C₁ * C₂)) :
      b ∈ lst γ o ↔ (e.symm b).1 ∈ lst₁ γ o ∧ (e.symm b).2 ∈ lst₂ γ o := by
    constructor
    · rintro hb
      obtain ⟨b', hb', hbb⟩ := Finset.mem_map.mp hb
      subst b
      simpa only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply] using Finset.mem_product.mp hb'
    · intro hb
      exact Finset.mem_map.mpr ⟨e.symm b, Finset.mem_product.mpr hb, e.apply_symm_apply b⟩
  have hlist (γ : Fin (p.W k)) (b : Fin (C₁ * C₂)) :
      MeasurableSet {o | b ∈ lst γ o} := by
    have heq : {o | b ∈ lst γ o} =
        {o | (e.symm b).1 ∈ lst₁ γ o} ∩ {o | (e.symm b).2 ∈ lst₂ γ o} := by
      ext o
      exact hmem γ o b
    rw [heq]
    exact (hm₁ γ _).inter (hm₂ γ _)
  have hcard (γ : Fin (p.W k)) (o : Observation) :
      ((lst γ o).card : ℝ) ≤ κ₁ * κ₂ := by
    simp only [lst, Finset.card_map]
    rw [Finset.product_eq_sprod, Finset.card_product, Nat.cast_mul]
    exact mul_le_mul (hcard₁ γ o) (hcard₂ γ o) (Nat.cast_nonneg _) hκ₁
  have hknown (γ : Fin (p.W k)) (b : Fin (C₁ * C₂)) (q : Point)
      (hq : q ∈ F γ b) :
      b ∈ lst γ (obs (p.B k γ) (δ (p.N k) p.L) q) :=
    (hmem _ _ _).mpr ⟨hknown₁ _ _ _ hq.1, hknown₂ _ _ _ hq.2.1⟩
  have hdiam' (γ : Fin (p.W k)) (b : Fin (C₁ * C₂)) (q : Point)
      (hq : q ∈ F γ b) (q' : Point) (hq' : q' ∈ F γ b) :
      dist (v q.1) (v q'.1) ≤ δ (p.N k) u :=
    hdiam γ _ _ hq.2.2 q ⟨hq.1, hq.2.1⟩ q' ⟨hq'.1, hq'.2.1⟩
  have hunion (γ : Fin (p.W k)) : (⋃ b, F γ b) =
      {q | ∃ b₁ b₂, q ∈ F₁ γ b₁ ∧ q ∈ F₂ γ b₂ ∧ bad γ b₁ b₂} := by
    ext q
    constructor
    · intro hq
      obtain ⟨b, hb⟩ := mem_iUnion.mp hq
      exact ⟨(e.symm b).1, (e.symm b).2, hb⟩
    · rintro ⟨b₁, b₂, hq⟩
      apply mem_iUnion.mpr
      refine ⟨e (b₁, b₂), ?_⟩
      change q ∈ F₁ γ (e.symm (e (b₁, b₂))).1 ∧
        q ∈ F₂ γ (e.symm (e (b₁, b₂))).2 ∧
        bad γ (e.symm (e (b₁, b₂))).1 (e.symm (e (b₁, b₂))).2
      simpa only [Equiv.symm_apply_apply] using hq
  simpa only [hunion, selected, priorMass] using
    hk (C₁ * C₂) (κ₁ * κ₂) F lst hκN hlist hcard hknown hdiam'

/-- A one-time original-law bad-angle estimate for two short listed families.
The only scale condition is that their transverse strip intersections are
smaller than the chosen angular mesh; there is no profile or time gap. -/
theorem uniform_coobserved_transverse_strips {p : Data} (hp : Valid p) {u : ℝ}
    (hu : 0 < u) (huη : u ≤ p.η * p.L) :
    ∃ τ c : ℝ, 0 < τ ∧ τ ≤ u / 100 ∧ 0 < c ∧ ∀ᶠ k in atTop,
      ∀ (C₁ C₂ : ℕ) (κ₁ κ₂ R d : ℝ)
        (F₁ : Fin (p.W k) → Fin C₁ → Set Point)
        (F₂ : Fin (p.W k) → Fin C₂ → Set Point)
        (lst₁ : Fin (p.W k) → Observation → Finset (Fin C₁))
        (lst₂ : Fin (p.W k) → Observation → Finset (Fin C₂))
        (n₁ : Fin (p.W k) → Fin C₁ → Plane)
        (n₂ : Fin (p.W k) → Fin C₂ → Plane)
        (s₁ : Fin (p.W k) → Fin C₁ → ℝ)
        (s₂ : Fin (p.W k) → Fin C₂ → ℝ),
        0 ≤ κ₁ → 0 ≤ κ₂ → κ₁ * κ₂ ≤ p.N k ^ τ → 0 < d →
        8 * R ≤ d * δ (p.N k) u →
        (∀ γ b, MeasurableSet {o | b ∈ lst₁ γ o}) →
        (∀ γ b, MeasurableSet {o | b ∈ lst₂ γ o}) →
        (∀ γ o, ((lst₁ γ o).card : ℝ) ≤ κ₁) →
        (∀ γ o, ((lst₂ γ o).card : ℝ) ≤ κ₂) →
        (∀ γ b q, q ∈ F₁ γ b →
          b ∈ lst₁ γ (obs (p.B k γ) (δ (p.N k) p.L) q)) →
        (∀ γ b q, q ∈ F₂ γ b →
          b ∈ lst₂ γ (obs (p.B k γ) (δ (p.N k) p.L) q)) →
        (∀ γ b, ‖n₁ γ b‖ = 1) → (∀ γ b, ‖n₂ γ b‖ = 1) →
        (∀ γ b q, q ∈ F₁ γ b → v q.1 ∈
          Submission.Lib.K4VelocityStrips.affineStrip (n₁ γ b) (s₁ γ b) R) →
        (∀ γ b q, q ∈ F₂ γ b → v q.1 ∈
          Submission.Lib.K4VelocityStrips.affineStrip (n₂ γ b) (s₂ γ b) R) →
        (∑ γ, ENNReal.ofReal (p.ω k γ) *
          (((p.ν k γ).prod volume).restrict (p.E k γ))
            {q | ∃ b₁ b₂, q ∈ F₁ γ b₁ ∧ q ∈ F₂ γ b₂ ∧
              d ≤ |Submission.Lib.K4VelocityStrips.stripWedge (n₁ γ b₁) (n₂ γ b₂)|}) ≤
                ENNReal.ofReal (p.N k ^ (-c)) := by
  obtain ⟨τ, c, hτ, hτu, hc, hevent⟩ := uniform_coobserved_small_velocity hp hu huη
  refine ⟨τ, c, hτ, hτu, hc, ?_⟩
  filter_upwards [hevent] with k hk
  intro C₁ C₂ κ₁ κ₂ R d F₁ F₂ lst₁ lst₂ n₁ n₂ s₁ s₂
    hκ₁ hκ₂ hκN hd hsmall hm₁ hm₂ hcard₁ hcard₂ hknown₁ hknown₂ hn₁ hn₂ hs₁ hs₂
  apply hk C₁ C₂ κ₁ κ₂ F₁ F₂ lst₁ lst₂
    (fun γ b₁ b₂ => d ≤ |Submission.Lib.K4VelocityStrips.stripWedge (n₁ γ b₁) (n₂ γ b₂)|)
    hκ₁ hκ₂ hκN hm₁ hm₂ hcard₁ hcard₂ hknown₁ hknown₂
  intro γ b₁ b₂ hbad q hq q' hq'
  apply (Submission.Lib.K4VelocityStrips.strip_intersection_diameter
    (hn₁ γ b₁) (hn₂ γ b₂) hd hbad
    (hs₁ _ _ _ hq.1) (hs₂ _ _ _ hq.2)
    (hs₁ _ _ _ hq'.1) (hs₂ _ _ _ hq'.2)).trans
  exact (div_le_iff₀ hd).mpr (by simpa only [mul_comm] using hsmall)

end Submission.Obl.k4_raw_localized_native_systems.Deletion
