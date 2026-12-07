/- Adapted from: here:o088
 Original finite weighted ABC helpers by x0331. -/
import Submission.Lib.BR3ABCTools.ProductMass
import Submission.Lib.BR3ABCTools.CellNeighborhoods

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Submission.Lib.BR3ABCTools

/-- Sum the local product extractions before choosing a strip. Full-cell
enlargements preserve the original robust thresholds, and bounded strip visits
charge their total discarded mass only once, up to `J`. -/
theorem robust_product_mass_across_strips {X A I B : Type*}
    [DecidableEq A] [DecidableEq I] [DecidableEq B]
    (U P Q : Finset X) (μ : X → ℝ) (f : X → A) (t : X → I) (c : X → B)
    (hQP : Q ⊆ P) (hPU : P ⊆ U) (hμ : ∀ x ∈ U, 0 ≤ μ x)
    {θ N J : ℝ} (hθ : 0 ≤ θ) (hN : 0 ≤ N)
    (hvisit : ∀ x ∈ U,
      (((P.filter (fun y => c y = c x)).image t).card : ℝ) ≤ J)
    (hrobust : ∀ b ∈ U.image c,
      0 < ∑ x ∈ U.filter (fun x => c x = b), μ x →
      ∀ R : Finset X, R ⊆ P.filter (fun x => c x = b) →
      θ * (∑ x ∈ U.filter (fun x => c x = b), μ x) ≤ ∑ x ∈ R, μ x →
      N ≤ ((R.image f).card : ℝ)) :
    N * ((∑ x ∈ Q, μ x) - θ * J * (∑ x ∈ U, μ x)) ≤
      ∑ i ∈ P.image t, ∑ b ∈ U.image c,
        (∑ x ∈ P.filter (fun x => t x = i ∧ c x = b), μ x) *
          (((Q.filter (fun x => t x = i ∧ c x = b)).image f).card : ℝ) := by
  classical
  let V (i : I) := U.filter (fun x => ∃ y ∈ P, t y = i ∧ c y = c x)
  let P' (i : I) := P.filter (fun x => t x = i)
  let Q' (i : I) := Q.filter (fun x => t x = i)
  have hVU (i : I) : V i ⊆ U := Finset.filter_subset _ _
  have hPV (i : I) : P' i ⊆ V i := by
    intro x hx
    obtain ⟨hxP, hti⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hPU hxP, x, hxP, hti, rfl⟩
  have hQP' (i : I) : Q' i ⊆ P' i := Finset.filter_subset_filter _ hQP
  have hcell (i : I) (b : B) (hb : b ∈ (V i).image c) :
      (V i).filter (fun x => c x = b) = U.filter (fun x => c x = b) := by
    obtain ⟨z, hz, hcz⟩ := Finset.mem_image.mp hb
    obtain ⟨hzU, y, hyP, hti, hcy⟩ := Finset.mem_filter.mp hz
    ext x
    constructor
    · intro hx
      obtain ⟨hxV, hcx⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hVU i hxV, hcx⟩
    · intro hx
      obtain ⟨hxU, hcx⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hxU, y, hyP, hti, hcy.trans (hcz.trans hcx.symm)⟩, hcx⟩
  have hlocal (i : I) :
      N * ((∑ x ∈ Q' i, μ x) - θ * (∑ x ∈ V i, μ x)) ≤
        ∑ b ∈ U.image c,
          (∑ x ∈ P.filter (fun x => t x = i ∧ c x = b), μ x) *
            (((Q.filter (fun x => t x = i ∧ c x = b)).image f).card : ℝ) := by
    have hl := robust_fibers_product_mass (V i) (P' i) (Q' i) μ f c
      (hQP' i) (hPV i) (fun x hx => hμ x (hVU i hx)) hθ hN (by
      intro b hb hpos hmass
      have hbU : b ∈ U.image c := Finset.image_subset_image (hVU i) hb
      apply hrobust b hbU (by simpa only [hcell i b hb] using hpos)
        ((Q' i).filter (fun x => c x = b))
      · intro x hx
        obtain ⟨hxQ', hcx⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hQP (Finset.mem_filter.mp hxQ').1, hcx⟩
      · simpa only [hcell i b hb] using hmass)
    apply hl.trans
    have hle :
        (∑ b ∈ (V i).image c, (∑ x ∈ (P' i).filter (fun x => c x = b), μ x) *
          ((((Q' i).filter (fun x => c x = b)).image f).card : ℝ)) ≤
        ∑ b ∈ U.image c, (∑ x ∈ (P' i).filter (fun x => c x = b), μ x) *
          ((((Q' i).filter (fun x => c x = b)).image f).card : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_image (hVU i))
      intro b hb hnot
      exact mul_nonneg
        (Finset.sum_nonneg (fun x hx => hμ x
          (hPU (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)))
        (Nat.cast_nonneg _)
    simpa only [P', Q', Finset.filter_filter] using hle
  have hsum := Finset.sum_le_sum (fun i (_hi : i ∈ P.image t) => hlocal i)
  have hQsum : (∑ i ∈ P.image t, ∑ x ∈ Q' i, μ x) = ∑ x ∈ Q, μ x :=
    Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem t (hQP hx)) μ
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hQsum] at hsum
  have hcost : (∑ i ∈ P.image t, ∑ x ∈ V i, μ x) ≤ J * (∑ x ∈ U, μ x) :=
    sum_cell_neighborhood_mass_le U P μ t c hμ hvisit
  apply le_trans _ hsum
  apply mul_le_mul_of_nonneg_left _ hN
  have hmul := mul_le_mul_of_nonneg_left hcost hθ
  nlinarith only [hmul]

end Submission.Lib.BR3ABCTools
