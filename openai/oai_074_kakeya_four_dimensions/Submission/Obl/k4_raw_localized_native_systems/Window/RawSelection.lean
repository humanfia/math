import Submission.Obl.k4_raw_localized_native_systems.RawWitnesses

namespace Submission.Obl.k4_raw_localized_native_systems.Window

open MeasureTheory Set
open Submission.Obl.k4_finite_width_output_exclusion

noncomputable section

/-- Selecting whole current packets preserves the same raw earlier laws and
their shared original budgets. -/
theorem raw_support_reindex {N χ d s m : ℝ} {C C' : ℕ}
    {R : Fin C → ENNReal} {law : Fin C → Measure Point}
    {b : Fin C → Line → Fin 5 → ℝ} (h : RawSupport N χ d s m C R law b)
    (e : Fin C' ↪ Fin C) :
    RawSupport N χ d s m C' (R ∘ e) (law ∘ e) (b ∘ e) := by
  classical
  obtain ⟨hχ, hN, hpow, J, w, ρ, P, S, t₀, q, B, c, u, D, tag, A, z,
    n, center, velocity, thickness, α, hmass, hρ, hA, hdom, hsig, hpack, hgeom⟩ := h
  refine ⟨hχ, hN, hpow, J, w, ρ, P, S, t₀, q, B, c, u, D,
    tag ∘ e, A ∘ e, z ∘ e, n ∘ e, center ∘ e, velocity ∘ e,
    thickness ∘ e, α ∘ e, hmass, hρ, (fun a => hA (e a)), ?_,
    (fun a => hsig (e a)), (fun a => hpack (e a)), (fun a => hgeom (e a))⟩
  intro j
  apply le_trans _ (hdom j)
  change (∑ a, R (e a) • Measure.map (z (e a))
    ((law (e a)).restrict {p | p ∈ A (e a) ∧ tag (e a) p = j})) ≤ _
  let f := fun a => R a • Measure.map (z a) ((law a).restrict {p | p ∈ A a ∧ tag a p = j})
  change (∑ a, f (e a)) ≤ ∑ a, f a
  calc
    _ = ∑ a ∈ Finset.univ.image e, f a := by
      rw [Finset.sum_image]
      exact fun _ _ _ _ heq => e.injective heq
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => bot_le)

end
end Submission.Obl.k4_raw_localized_native_systems.Window
