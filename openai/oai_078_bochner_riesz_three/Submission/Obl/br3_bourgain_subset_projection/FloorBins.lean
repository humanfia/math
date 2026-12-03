import Submission.Obl.br3_bourgain_subset_projection.SumProduct
open scoped BigOperators
namespace Submission.Obl.br3_bourgain_subset_projection
open Counting
attribute [local instance] Classical.propDecidable
theorem coverLower_le_floor_bins {X : Type*} (P : Finset X) (f : X → ℝ) {δ L : ℝ} (hδ : 0 < δ)
    (hc : CoverLower δ (f '' (↑P : Set X)) L) :
    L ≤ ((P.image (fun x => ⌊f x / δ⌋)).card : ℝ) := by
  classical
  let B := P.image (fun x => ⌊f x / δ⌋)
  let e := Fintype.equivFin ↥B
  let centers (j : Fin (Fintype.card ↥B)) : ℝ := δ * ((e.symm j : B) : ℤ)
  have hcov : Covers δ (f '' (↑P : Set X)) centers := by
    rintro y ⟨x, hx, rfl⟩
    let b : B := ⟨⌊f x / δ⌋, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
    refine Set.mem_iUnion.mpr ⟨e b, ?_⟩
    have hlo := (le_div_iff₀ hδ).mp (Int.floor_le (f x / δ))
    have hhi := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (f x / δ))
    change dist (f x) (δ * ((e.symm (e b) : B) : ℤ)) ≤ δ
    simp only [Equiv.symm_apply_apply]
    change dist (f x) (δ * (⌊f x / δ⌋ : ℤ)) ≤ δ
    rw [Real.dist_eq]
    apply abs_le.mpr
    constructor <;> nlinarith
  have h := hc (Fintype.card ↥B) centers hcov
  simpa only [Fintype.card_coe] using h
end Submission.Obl.br3_bourgain_subset_projection
