import Submission.Obl.br3_isotropic_uniform_rate_gap.RegularIncrements
import Submission.Lib.BR3PacketFinite.Information

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset MeasureTheory
open Submission.Lib.BR3PacketFinite.Information

variable {Ω A B C : Type*} [MeasurableSpace Ω]
  [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  [Fintype A] [Fintype B] [Fintype C]
  [MeasurableSingletonClass A] [MeasurableSingletonClass B] [MeasurableSingletonClass C]

/-- If the coarse label is determined by the fine label, conditional mutual
information is exactly the corresponding decrease of conditional entropy. -/
theorem information_of_nested (μ : Measure Ω)
    {X : Ω → A} {Y : Ω → B} {Z : Ω → C}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (f : B → C) (hf : ∀ ω, Z ω = f (Y ω)) :
    information μ X Y Z = conditional μ X Z - conditional μ X Y := by
  have hgraph : (fun ω => (Y ω, Z ω)) = (fun b => (b, f b)) ∘ Y := by
    funext ω
    exact congrArg (fun c => (Y ω, c)) (hf ω)
  have hinj : Function.Injective (fun b : B => (b, f b)) := by
    intro b b' h
    exact congrArg Prod.fst h
  rw [information_eq_conditional, hgraph, conditional_comp_injective μ hX hY _ hinj]

/-- Conditioning on a finer deterministic label decreases conditional entropy. -/
theorem conditional_coarsening (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → A} {Y : Ω → B} {Z : Ω → C}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (f : B → C) (hf : ∀ ω, Z ω = f (Y ω)) :
    conditional μ X Y ≤ conditional μ X Z := by
  have h := information_nonneg μ hX hY hZ
  rw [information_of_nested μ hX hY hZ f hf] at h
  linarith

/-- Finite integrated-information bound for a nested observation sequence.
It also permits a common fixed conditioning label to be included in every F_k. -/
theorem information_window_sum_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → A} (F : ℕ → Ω → B) (hX : Measurable X) (hF : ∀ k, Measurable (F k))
    (hnested : ∀ i j : ℕ, i ≤ j → ∃ f : B → B, ∀ ω, F i ω = f (F j ω)) (n m : ℕ) :
    (∑ k ∈ range n, information μ X (F (k + m)) (F k)) ≤
      m * conditional μ X (F 0) := by
  let g : ℕ → ℝ := fun k => -conditional μ X (F k)
  have hg : Monotone g := by
    intro i j hij
    obtain ⟨f, hf⟩ := hnested i j hij
    exact neg_le_neg (conditional_coarsening μ hX (hF j) (hF i) f hf)
  have heq (k : ℕ) : information μ X (F (k + m)) (F k) = g (k + m) - g k := by
    obtain ⟨f, hf⟩ := hnested k (k + m) (Nat.le_add_right _ _)
    rw [information_of_nested μ hX (hF (k + m)) (hF k) f hf]
    dsimp [g]
    ring
  simp_rw [heq]
  calc
    _ ≤ m * (g (n + m) - g 0) := moving_increment_bound g hg n m
    _ ≤ m * conditional μ X (F 0) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have hc := conditional_nonneg μ hX (hF (n + m))
      dsimp [g]
      linarith

/-- A chosen nonempty population of candidate windows contains one whose
conditional mutual information is small, with its exact cardinality retained. -/
theorem exists_information_window (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → A} (F : ℕ → Ω → B) (hX : Measurable X) (hF : ∀ k, Measurable (F k))
    (hnested : ∀ i j : ℕ, i ≤ j → ∃ f : B → B, ∀ ω, F i ω = f (F j ω))
    (n m : ℕ) (S : Finset ℕ) (hS : S.Nonempty) (hSn : S ⊆ range n) :
    ∃ k ∈ S, (S.card : ℝ) * information μ X (F (k + m)) (F k) ≤
      m * conditional μ X (F 0) := by
  exact exists_small_cost_on_subset
    (fun k => information μ X (F (k + m)) (F k)) n S hS hSn
    (fun k _ => information_nonneg μ hX (hF (k + m)) (hF k))
    (information_window_sum_le μ F hX hF hnested n m)

end Submission.Obl.br3_isotropic_uniform_rate_gap
