import Submission.Obl.FixedPriceModels.PathCounting
import Mathlib.Analysis.SpecificLimits.Basic

/-! The first-repeat union bound tends to zero for each fixed word length. -/

namespace Submission.Obl.FixedPriceModels

open Filter
open scoped BigOperators Topology

lemma first_repeat_bound_tendsto_zero (L : ℕ) :
    Tendsto (fun n : ℕ =>
      ∑ m : Fin L, ((m.val + 1 : ℕ) : ℝ) / n *
        ((n : ℝ) / ((n - (m.val + 1) : ℕ) : ℝ)) ^ (m.val + 1))
      atTop (nhds 0) := by
  have hr (r : ℕ) : Tendsto (fun n : ℕ => (n : ℝ) / ((n - r : ℕ) : ℝ))
      atTop (nhds 1) := by
    apply (tendsto_natCast_div_add_atTop (-(r : ℝ))).congr'
    filter_upwards [eventually_ge_atTop r] with n hn
    rw [Nat.cast_sub hn]
    simp only [sub_eq_add_neg]
  simpa using tendsto_finsetSum (Finset.univ : Finset (Fin L)) (fun m hm =>
    (tendsto_const_div_atTop_nhds_zero_nat ((m.val + 1 : ℕ) : ℝ)).mul
      ((hr (m.val + 1)).pow (m.val + 1)))

lemma probability_closed_trajectory_tendsto_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : ℕ} (hL : 0 < L)
    (q : (m : Fin L) → Fin (m.val + 1) → ι × Bool)
    (hq : ∀ m, NoBacktrack (q m))
    (f : (n : ℕ) → (ι → Equiv.Perm (Fin n)) → Fin n → ℕ → Fin n)
    (hf₀ : ∀ n p x, f n p x 0 = x)
    (hf : ∀ n p x (m : Fin L) (j : Fin (m.val + 1)),
      p (q m j).1 (edgeSource (q m) (fun k => f n p x k) j) =
        edgeTarget (q m) (fun k => f n p x k) j) :
    Tendsto (fun n : ℕ => probability
      (fun px : (ι → Equiv.Perm (Fin n)) × Fin n => f n px.1 px.2 L = px.2))
      atTop (nhds 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun _ => probability_nonneg _)) _
    (first_repeat_bound_tendsto_zero L)
  filter_upwards [eventually_gt_atTop L] with n hn
  exact probability_closed_trajectory_le hL hn q hq (f n) (hf₀ n) (hf n)

end Submission.Obl.FixedPriceModels
