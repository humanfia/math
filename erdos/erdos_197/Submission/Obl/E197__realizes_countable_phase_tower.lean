import Mathlib
import ChallengeDeps
import Submission.Lib.RankedDilation
import Submission.Obl.E197__realizes_countable_phase_tower.Samples

open Filter Set Function MeasureTheory
open scoped Topology
open Submission.Lib.RankedDilation Submission.Lib.NormalizedDilation
open Submission.Obl.E197__realizes_countable_phase_tower

theorem Submission.E197.realizes_countable_phase_tower : ∀ (e : Bool → ℕ → ℕ) (a : ℕ → Submission.Lib.RankedDilation.Model) (p : ℕ → ℕ → ℕ → ℕ) (K : ℕ → Set Submission.Lib.RankedDilation.Law), Submission.Lib.RankedDilation.AvoidingPartition e → (∀ n, Submission.Lib.RankedDilation.Model.Realizes (a n) e ∧ ∀ j, ∃ k : ℕ, (a n).scale j = (2 : ℝ) ^ k) → (∀ n, IsClosed (K n)) → (∀ n, p n 0 = id) → (∀ n u v, p n (u + v) = p (n + u) v ∘ p n u) → (∀ n k, 0 < k → Submission.Lib.RankedDilation.IsFactor (a (n + k)) (a n) (p n k) ∧ Submission.Lib.RankedDilation.projectLaw (p n k) (a (n + k)).law ∈ K n) → ∃ b : Submission.Lib.RankedDilation.Model, Submission.Lib.RankedDilation.Model.Realizes b e ∧ (∀ j, ∃ k : ℕ, b.scale j = (2 : ℝ) ^ k) ∧ ∀ n, ∃ i : ℕ → ℕ, Submission.Lib.RankedDilation.IsFactor b (a n) i ∧ Submission.Lib.RankedDilation.projectLaw i b.law ∈ K n := by
  intro e a p K he ha hclosed hid hcomp hfactor
  let link (n t : ℕ) := p n (t-n)
  have hlink {l m n : ℕ} (hl : l ≤ m) (hm : m ≤ n) : link l n = link m n ∘ link l m := by
    have h₁ : n-l = (m-l) + (n-m) := by omega
    have h₂ : l+(m-l) = m := by omega
    simp only [link, h₁, hcomp, h₂]
  have hlater {n t : ℕ} (hlt : n < t) :
      IsFactor (a t) (a n) (link n t) ∧ projectLaw (link n t) (a t).law ∈ K n := by
    have h := hfactor n (t-n) (by omega)
    simpa only [Nat.add_sub_of_le hlt.le, link] using h
  let T : Tower e := {
    stage := a
    realizes := fun n ↦ (ha n).1
    dyadic := fun n ↦ (ha n).2
    link := link
    comp := hlink
    factor := by
      intro n t h
      rcases eq_or_lt_of_le h with rfl | hlt
      · simp only [link, Nat.sub_self, hid]
        exact ⟨image_id _, rfl, fun _ _ _ ↦ rfl⟩
      · exact (hlater hlt).1
  }
  have hK (n : ℕ) : ∀ᶠ t in atTop, projectLaw (block n) (T.padLaw t) ∈ K n := by
    filter_upwards [eventually_gt_atTop n] with t ht
    change projectLaw (block n) (projectLaw (T.pad t) (a t).law) ∈ K n
    rw [projectLaw_comp, T.pad_block]
    exact (hlater ht).2
  obtain ⟨P, H, s, hs, hP, hn, hproj⟩ :=
    Submission.Lib.RankLawCompactness.exists_limit_with_closed_projections
      T.padLaw T.padHaar T.pad_normalized K hclosed block hK
  have hH : Tower.phaseMarginal P = H := ProbabilityMeasure.toMeasure_injective
    (Submission.Lib.RankInheritance.phase_marginal_of_base hn.1)
  obtain ⟨N, v, hr, hd⟩ := T.realizes_limit he hs.tendsto_atTop hP (hH.symm ▸ hn)
  refine ⟨⟨N, v, T.group, T.shift, Tower.phaseMarginal P, P, ordinary⟩, hr, hd, fun n ↦ ?_⟩
  refine ⟨block n, ⟨T.project_group n, T.shift_block n, ?_⟩, hproj n⟩
  intro x hx d
  have h : x ∈ T.groupAt n := AddSubgroup.mem_iInf.mp hx n
  exact congrFun h.2.1 d
