/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/SoftProfiles/CellUnionCounting.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
import Submission.Lib.BR3ABCTools.FiberMass

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles

open Finset
open scoped BigOperators

/-- Local union estimates combine using the ACTUAL number of point cells
met by each reverse fibre. The supporting populations are counted exactly. -/
theorem union_bound_from_cells {X Y B : Type*}
    [DecidableEq X] [DecidableEq Y] [DecidableEq B]
    (P : Finset X) (T : X → Finset Y) (q : X → B) {H K : ℝ}
    (hlocal : ∀ b ∈ P.image q,
      H ≤ (((P.filter (fun x => q x = b)).biUnion T).card : ℝ))
    (hmult : ∀ l ∈ P.biUnion T,
      (((P.filter (fun x => l ∈ T x)).image q).card : ℝ) ≤ K) :
    H * (P.image q).card ≤ K * (P.biUnion T).card := by
  classical
  let U := fun b => (P.filter (fun x => q x = b)).biUnion T
  have hunion : (P.image q).biUnion U = P.biUnion T := by
    ext l
    simp only [U, mem_biUnion, mem_image, mem_filter]
    constructor
    · rintro ⟨b, _, x, ⟨hx, _⟩, hl⟩
      exact ⟨x, hx, hl⟩
    · rintro ⟨x, hx, hl⟩
      exact ⟨q x, ⟨x, hx, rfl⟩, x, ⟨hx, rfl⟩, hl⟩
  have hlabels (l : Y) : (P.image q).filter (fun b => l ∈ U b) =
      (P.filter (fun x => l ∈ T x)).image q := by
    ext b
    simp only [U, mem_filter, mem_image, mem_biUnion]
    constructor
    · rintro ⟨_, x, ⟨hx, hqb⟩, hl⟩
      exact ⟨x, ⟨hx, hl⟩, hqb⟩
    · rintro ⟨x, ⟨hx, hl⟩, hqb⟩
      exact ⟨⟨x, hx, hqb⟩, x, ⟨hx, hqb⟩, hl⟩
  have hsum := Submission.Lib.BR3ABCTools.sum_fiber_mass_le_of_multiplicity
    (P.image q) U (fun _ => (1 : ℝ)) (K := K) (by intro l hl; norm_num) (by
      intro l hl
      rw [hlabels]
      exact hmult l (hunion ▸ hl))
  simp only [sum_const, nsmul_eq_mul, mul_one, hunion] at hsum
  calc
    H * (P.image q).card = ∑ _b ∈ P.image q, H := by simp [mul_comm]
    _ ≤ ∑ b ∈ P.image q, ((U b).card : ℝ) := sum_le_sum hlocal
    _ ≤ _ := hsum

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles
