import Mathlib

/-!
Inherited from o012 session x0027 (commit 80e9863).

Closedness of fixed-radius fits and selection of a localized marked sequence.
These are the deterministic parts of the limiting-law argument in Section 7.
-/

open Filter
open scoped Topology

namespace Submission.Obl.iharm_contact_propagation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A specified pair of fitting parameters, rather than existence of a fit. -/
def IsFit (v : E × ℝ → ℝ) (C0 : ℝ) (z : E × ℝ) (r : ℝ) (p : E) (a : ℝ) : Prop :=
  ∀ (h : E) (ℓ : ℝ), |ℓ| ≤ r → ‖h - ℓ • p‖ ≤ r →
    |v (z.1 + h, z.2 + ℓ) - v z - inner ℝ p h - (a - ‖p‖ ^ 2 / 2) * ℓ| ≤ C0 * r

/-- The sheared fitting box can be parameterized by a fixed set of increments. -/
lemma isFit_iff_fixed_increments {v : E × ℝ → ℝ} {C0 : ℝ} {z : E × ℝ}
    {r : ℝ} {p : E} {a : ℝ} :
    IsFit v C0 z r p a ↔
      ∀ (u : E) (ℓ : ℝ), |ℓ| ≤ r → ‖u‖ ≤ r →
        |v (z.1 + (ℓ • p + u), z.2 + ℓ) - v z -
          inner ℝ p (ℓ • p + u) - (a - ‖p‖ ^ 2 / 2) * ℓ| ≤ C0 * r := by
  constructor
  · intro hfit u ℓ hℓ hu
    apply hfit (ℓ • p + u) ℓ hℓ
    simpa only [add_sub_cancel_left] using hu
  · intro hfit h ℓ hℓ hh
    have heq : ℓ • p + (h - ℓ • p) = h := by abel
    simpa only [heq] using hfit (h - ℓ • p) ℓ hℓ hh

/-- Fits at a fixed radius form a closed set of centers and parameters. -/
lemma isClosed_setOf_isFit {v : E × ℝ → ℝ} (hv : Continuous v) (C0 r : ℝ) :
    IsClosed {q : (E × ℝ) × E × ℝ | IsFit v C0 q.1 r q.2.1 q.2.2} := by
  simp only [isFit_iff_fixed_increments, Set.ofPred_forall]
  apply isClosed_iInter
  intro u
  apply isClosed_iInter
  intro ℓ
  apply isClosed_iInter
  intro hℓ
  apply isClosed_iInter
  intro hu
  apply isClosed_le _ continuous_const
  exact ((hv.comp (by fun_prop)).sub (hv.comp continuous_fst) |>.sub
    (by fun_prop) |>.sub (by fun_prop)).abs

/-- Joint limits of centers and fitting parameters preserve a fixed-radius fit. -/
lemma isFit_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {v : E × ℝ → ℝ} (hv : Continuous v) {C0 r : ℝ}
    {z : ι → E × ℝ} {p : ι → E} {a : ι → ℝ} {z₀ : E × ℝ} {p₀ : E} {a₀ : ℝ}
    (hz : Tendsto z l (𝓝 z₀)) (hp : Tendsto p l (𝓝 p₀)) (ha : Tendsto a l (𝓝 a₀))
    (hfit : ∀ᶠ i in l, IsFit v C0 (z i) r (p i) (a i)) :
    IsFit v C0 z₀ r p₀ a₀ := by
  change (z₀, p₀, a₀) ∈ {q : (E × ℝ) × E × ℝ | IsFit v C0 q.1 r q.2.1 q.2.2}
  exact (isClosed_setOf_isFit hv C0 r).mem_of_tendsto (hz.prodMk_nhds (hp.prodMk_nhds ha)) hfit

/-- Infinitely many localized marks suffice; no dyadic condition is needed. -/
lemma select_localized_marks {v : E × ℝ → ℝ} {C0 κ K : ℝ}
    {C : ℝ → (E × ℝ → ℝ) → E × ℝ → ℝ}
    {b : E} {r : ℕ → ℝ} {x p : ℕ → E} {a : ℕ → ℝ}
    (hr : ∀ j, 0 < r j) (hrlim : Tendsto r atTop (𝓝 0))
    (hfit : ∀ j, IsFit v C0 (x j, r j) (r j) (p j) (a j))
    (hcontact : ∀ j, C (r j) v (x j, r j) - v (x j, r j) = κ ^ 2 * r j / 2)
    (hloc : ∃ᶠ j in atTop, ‖b - x j + r j • p j‖ ≤ K * r j) :
    ∃ (r' : ℕ → ℝ) (x' p' : ℕ → E) (a' : ℕ → ℝ),
      (∀ n, 0 < r' n) ∧ Tendsto r' atTop (𝓝 0) ∧
      ∀ n, IsFit v C0 (x' n, r' n) (r' n) (p' n) (a' n) ∧
        C (r' n) v (x' n, r' n) - v (x' n, r' n) = κ ^ 2 * r' n / 2 ∧
        ‖b - x' n + r' n • p' n‖ ≤ K * r' n := by
  obtain ⟨s, hs, hsloc⟩ := subseq_forall_of_frequently (x := fun j : ℕ => j)
    (p := fun j => ‖b - x j + r j • p j‖ ≤ K * r j) tendsto_id hloc
  refine ⟨r ∘ s, x ∘ s, p ∘ s, a ∘ s, (fun n => hr (s n)), hrlim.comp hs, ?_⟩
  intro n
  exact ⟨hfit (s n), hcontact (s n), hsloc n⟩

/-- It also suffices for fitting and contact to hold only at the selected indices. -/
lemma select_good_marks {v : E × ℝ → ℝ} {C0 κ K : ℝ}
    {C : ℝ → (E × ℝ → ℝ) → E × ℝ → ℝ}
    {b : E} {r : ℕ → ℝ} {x p : ℕ → E} {a : ℕ → ℝ}
    (hr : ∀ j, 0 < r j) (hrlim : Tendsto r atTop (𝓝 0))
    (hgood : ∃ᶠ j in atTop,
      IsFit v C0 (x j, r j) (r j) (p j) (a j) ∧
      C (r j) v (x j, r j) - v (x j, r j) = κ ^ 2 * r j / 2 ∧
      ‖b - x j + r j • p j‖ ≤ K * r j) :
    ∃ (r' : ℕ → ℝ) (x' p' : ℕ → E) (a' : ℕ → ℝ),
      (∀ n, 0 < r' n) ∧ Tendsto r' atTop (𝓝 0) ∧
      ∀ n, IsFit v C0 (x' n, r' n) (r' n) (p' n) (a' n) ∧
        C (r' n) v (x' n, r' n) - v (x' n, r' n) = κ ^ 2 * r' n / 2 ∧
        ‖b - x' n + r' n • p' n‖ ≤ K * r' n := by
  obtain ⟨s, hs, hsgood⟩ := subseq_forall_of_frequently (x := fun j : ℕ => j)
    (p := fun j => IsFit v C0 (x j, r j) (r j) (p j) (a j) ∧
      C (r j) v (x j, r j) - v (x j, r j) = κ ^ 2 * r j / 2 ∧
      ‖b - x j + r j • p j‖ ≤ K * r j) tendsto_id hgood
  exact ⟨r ∘ s, x ∘ s, p ∘ s, a ∘ s, (fun n => hr (s n)), hrlim.comp hs, hsgood⟩

end Submission.Obl.iharm_contact_propagation
