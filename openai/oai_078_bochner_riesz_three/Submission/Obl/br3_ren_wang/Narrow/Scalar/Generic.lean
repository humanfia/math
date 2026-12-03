-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Scalar/Generic.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Scalar/Generic.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.Narrow.Scalar.Limit

/-!
# Generic compactness: pointwise finite transfers give a uniform finite statement

Own code of session x0827 (o209). Let `FinG r n h f` be any finite gain predicate, with
threshold `r`. Suppose every exact continuum profile `(H, F)` has a radius `σ > 0` such that, for
every threshold `r ∈ (0, σ]`, `FinG r` holds on every finite original profile whose:

* horizon satisfies `1 / n ≤ σ`;
* error satisfies `ε ≤ σ`;
* Lipschitz extensions are `σ`-close to `(H, F)`.

Then one threshold `e > 0` and one `n₀` work for all finite original profiles with excess `θ`.
This is the compactness step of `Scalar.Uniform` and `Scalar.UniformA`, separated from the
branch-specific transfer. A menu of branches is handled by taking `FinG` to be the disjunction
of the branch predicates.
-/

namespace Submission.Obl.br3_ren_wang.Narrow.Scalar

open Submission.Obl.br3_ren_wang.Narrow (FiniteOriginalProfiles)
open Filter

/-- Pointwise finite transfer at an exact continuum profile. -/
def PointwiseTransfer (s d : ℝ) (FinG : ℝ → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → Prop)
    (H F : ℝ → ℝ) : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ ∀ r : ℝ, 0 < r → r ≤ σ →
    ∀ (N : ℕ) (hh ff : ℕ → ℝ) (ε : ℝ), 0 < N →
      FiniteOriginalProfiles s d ε (ε * N) N hh ff → 1 / (N : ℝ) ≤ σ → ε ≤ σ →
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        |lipExt N 2 hh x - H x| ≤ σ ∧ |lipExt N 1 ff x - F x| ≤ σ) →
      FinG r N hh ff

theorem uniform_of_transfer {s d θ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hd0 : 0 ≤ d)
    (hd2 : d ≤ 2) (FinG : ℝ → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → Prop)
    (htr : ∀ H F : ℝ → ℝ, ContProfile s d θ H F → PointwiseTransfer s d FinG H F) :
    ∃ e : ℝ, 0 < e ∧ ∃ n₀ : ℕ, ∀ (n : ℕ) (h f : ℕ → ℝ) (ε : ℝ), n₀ ≤ n → ε ≤ e →
      FiniteOriginalProfiles s d ε (ε * n) n h f → (∃ k ≤ n, d * k + θ * n ≤ h k) →
      FinG e n h f := by
  by_contra hcon
  have key : ∀ m : ℕ, ∃ (n : ℕ) (h f : ℕ → ℝ) (ε : ℝ), m + 1 ≤ n ∧
      ε ≤ 1 / ((m : ℝ) + 1) ∧ FiniteOriginalProfiles s d ε (ε * n) n h f ∧
      (∃ k ≤ n, d * k + θ * n ≤ h k) ∧ ¬ FinG (1 / ((m : ℝ) + 1)) n h f := by
    intro m
    by_contra hm
    apply hcon
    refine ⟨1 / ((m : ℝ) + 1), by positivity, m + 1, ?_⟩
    intro n h f ε hn hε hP hexc
    by_contra hfg
    exact hm ⟨n, h, f, ε, hn, hε, hP, hexc, hfg⟩
  choose n h f ε hn hε hP hexc hnot using key
  obtain ⟨H, F, φ, hφ, hprof, hconv⟩ :=
    exists_limit_profile hd0 hd2 hs0 hs1 n h f ε hn hε hP hexc
  obtain ⟨σ, hσ, hT⟩ := htr H F hprof
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hσ
  obtain ⟨m, hmconv, hmM⟩ := ((hconv σ hσ).and (eventually_ge_atTop M)).exists
  have hMφ : M ≤ φ m := hmM.trans (hφ.id_le m)
  have hsmall : 1 / ((φ m : ℝ) + 1) ≤ σ := by
    have h1 : 1 / ((φ m : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.succ_le_succ hMφ
    linarith
  have hnpos : 0 < n (φ m) := lt_of_lt_of_le (Nat.succ_pos _) (hn (φ m))
  have hNσ : 1 / (n (φ m) : ℝ) ≤ σ := by
    have h1 : 1 / (n (φ m) : ℝ) ≤ 1 / ((φ m : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast hn (φ m)
    linarith
  have hεσ : ε (φ m) ≤ σ := (hε (φ m)).trans hsmall
  exact hnot (φ m) (hT _ (by positivity) hsmall _ _ _ _ hnpos (hP (φ m)) hNσ hεσ hmconv)

end Submission.Obl.br3_ren_wang.Narrow.Scalar
