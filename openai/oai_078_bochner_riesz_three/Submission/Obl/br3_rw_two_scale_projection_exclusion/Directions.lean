import Submission.Obl.br3_rw_two_scale_projection_exclusion.Averaging
import Submission.Obl.br3_weighted_abc_projection.Assembly

namespace Submission.Obl.br3_rw_two_scale_projection_exclusion

open Finset

/-- The selected base fiber has a substantial set of ordered directions,
each of which retains the required fraction of good original point mass. -/
theorem select_good_directions {X I : Type*} [DecidableEq I]
    (S : Finset X) (C : Finset ℕ) (μ : X → ℝ) (ω w : ℕ → ℝ)
    (F : ℕ → Finset X) (label : ℕ → X → I) (Good : ℕ → ℕ → X → Prop)
    [∀ k l x, Decidable (Good k l x)]
    (hμ : ∀ x ∈ S, 0 ≤ μ x) (hpoint : ∑ x ∈ S, μ x = 1)
    (hω : ∀ k ∈ C, 0 ≤ ω k) (hdir : ∑ k ∈ C, ω k = 1)
    (hF : ∀ k ∈ C, F k ⊆ S) {t : ℝ} (ht : 0 < t)
    (havg : t ≤ ∑ k ∈ C, ω k *
      (∑ l ∈ C.filter (fun l => w l ≤ w k),
        ω l * (∑ x ∈ (F k).filter (Good k l), μ x))) :
    ∃ k ∈ C, 0 < ω k ∧ ∃ i ∈ (F k).image (label k),
      0 < ∑ x ∈ (F k).filter (fun x => label k x = i), μ x ∧
      ∃ J : Finset ℕ, J ⊆ C ∧ t / 8 ≤ ∑ l ∈ J, ω l ∧
        ∀ l ∈ J, w l ≤ w k ∧
          t / 8 * (∑ x ∈ (F k).filter (fun x => label k x = i), μ x) ≤
            ∑ x ∈ ((F k).filter (fun x => label k x = i)).filter (Good k l), μ x := by
  classical
  obtain ⟨k, hk, hωk, i, hi, hm, hmean⟩ := exists_base_fiber S C μ ω w F label Good
    hμ hpoint hω hdir hF ht havg
  let Y := (F k).filter (fun x => label k x = i)
  let m := ∑ x ∈ Y, μ x
  let D := C.filter (fun l => w l ≤ w k)
  let d (l : ℕ) := (∑ x ∈ Y.filter (Good k l), μ x) / m
  have hYS : Y ⊆ S := (filter_subset _ _).trans (hF k hk)
  have hd (l : ℕ) : d l ≤ 1 := by
    apply (div_le_one hm).mpr
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun x hx _ => hμ x (hYS hx))
  have hDmass : ∑ l ∈ D, ω l ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun l hl _ => hω l hl)).trans_eq hdir
  have hmean' : t / 4 * 1 ≤ ∑ l ∈ D, ω l * d l := by
    rw [mul_one]
    calc
      t / 4 ≤ (∑ l ∈ D, ω l * (∑ x ∈ Y.filter (Good k l), μ x)) / m :=
        (le_div_iff₀ hm).mpr hmean.le
      _ = ∑ l ∈ D, ω l * d l := by
        rw [sum_div]
        apply sum_congr rfl
        intro l hl
        dsimp only [d]
        ring
  have hpop := Submission.Obl.br3_weighted_abc_projection.mass_of_good
    (K := D) (ω := ω) (d := d) (X := t / 4) (Y := 1) (τ := t / 8)
    (fun l hl => hω l (mem_filter.mp hl).1) hDmass (by positivity)
    (fun l _ => hd l) (by simpa only [mul_one] using hmean')
  let J := D.filter (fun l => t / 8 ≤ d l)
  have hJmass : t / 8 ≤ ∑ l ∈ J, ω l := by
    change t / 4 ≤ 1 * (∑ l ∈ J, ω l) + t / 8 at hpop
    linarith
  refine ⟨k, hk, hωk, i, hi, hm, J,
    (filter_subset _ _).trans (filter_subset _ _), hJmass, ?_⟩
  intro l hl
  obtain ⟨hlD, hld⟩ := mem_filter.mp hl
  refine ⟨(mem_filter.mp hlD).2, ?_⟩
  exact (le_div_iff₀ hm).mp hld

end Submission.Obl.br3_rw_two_scale_projection_exclusion
