import Submission.Obl.br3_rw_local_strip_abc_exclusion.Relations

set_option autoImplicit false

namespace Submission.Obl.br3_rw_local_strip_abc_exclusion

open Finset

/-- Positive mass of rich cells supplies enough points in the common first factor. -/
theorem modelA_large {r u L θ : ℝ} {i : ℤ} (hr : 0 < r) (hθ : 0 < θ)
    (Y P Q : Finset E2) (μ : E2 → ℝ)
    (hgood : θ ≤ ∑ y ∈ Y.filter (fun y => L ≤
      ((((P ∩ Q).filter (fun x => cellOf r x = cellOf r y)).image
        (fun x => ⌊(x 1-u*x 0)/(r*r)⌋)).card : ℝ)), μ y) :
    L/3 ≤ ((modelA r u i Y P).card : ℝ) := by
  classical
  have hnonempty : (Y.filter (fun y => L ≤
      ((((P ∩ Q).filter (fun x => cellOf r x = cellOf r y)).image
        (fun x => ⌊(x 1-u*x 0)/(r*r)⌋)).card : ℝ))).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at hgood
    linarith
  obtain ⟨y, hy⟩ := hnonempty
  obtain ⟨hyY, hyL⟩ := mem_filter.mp hy
  have h1 := card_fine_le_pidx (w := u) (j := i-2) hr
    ((P ∩ Q).filter (fun x => cellOf r x = cellOf r y))
  rw [← card_abcPoint_eq hr] at h1
  have hsub : (P ∩ Q).filter (fun x => cellOf r x = cellOf r y) ⊆ nearCells r Y P := by
    intro x hx
    obtain ⟨hxPQ, hcell⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_inter.mp hxPQ).1,
      hcell ▸ mem_image_of_mem (cellOf r) hyY⟩
  have h2 : ((((P ∩ Q).filter (fun x => cellOf r x = cellOf r y)).image
      (abcPoint r u (i-2))).card : ℝ) ≤
      (((nearCells r Y P).image (abcPoint r u (i-2))).card : ℝ) := by
    exact_mod_cast card_le_card (image_subset_image hsub)
  rw [modelA, card_scaledPoint]
  linarith

/-- The ABC graph has only a fixed multiple of the own-strip fine-bin population. -/
theorem modelH_projection_card {r u v T : ℝ} {i : ℤ} (hr : 0 < r)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (u-r) u)
    (Y P Q : Finset E2) (hP : ∀ x ∈ P, x 0 ∈ Set.Icc (0 : ℝ) 1)
    (hY : ∀ y ∈ Y, ⌊(y 1-u*y 0)/r⌋ = i)
    (hQ : ∀ j : ℤ, (((Q.filter (fun x => ⌊(x 1-v*x 0)/r⌋ = j)).image
      (fun x => ⌊(x 1-v*x 0)/(r*r)⌋)).card : ℝ) ≤ T) (hT : 0 ≤ T) :
    (((modelH r u i Y P Q).image (fun p =>
      ⌊(p.1 + (u-v)/(10*r) * tagPos r false p.2)/(r/10)⌋)).card : ℝ) ≤ 42*T := by
  classical
  let S := (nearCells r Y P) ∩ Q
  let f : E2 → ℝ := fun x =>
    (scaledPoint r u (i-2) x + (u-v)/(10*r)*cpos r false (cellOf r x))/(r/10)
  let g : E2 → ℝ := fun x => (x 1-v*x 0)/(r*r)
  have heq : (modelH r u i Y P Q).image (fun p =>
      ⌊(p.1 + (u-v)/(10*r) * tagPos r false p.2)/(r/10)⌋) =
      S.image (fun x => ⌊f x⌋) := by
    unfold modelH
    rw [image_image]
    apply image_congr
    intro x hx
    simp only [Function.comp_apply, scaledPair, tagPos_encode]
    rfl
  rw [heq]
  have hc : ∀ x ∈ S, |f x - (g x + -((i-2 : ℤ) : ℝ)/r)| ≤ 2 := by
    intro x hx
    have h := abc_projection_close (w := u) (w' := v) (j := i-2) hr false
      (x := x) (by simpa using And.intro hv.2 (show u-v ≤ r by linarith [hv.1]))
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h
    have habs : |v-u| = u-v := by
      rw [abs_of_nonpos (show v-u ≤ 0 by linarith [hv.2])]
      ring
    have hf : f x = (abcPoint r u (i-2) x + |v-u|/r*cpos r false (cellOf r x))/r := by
      unfold f scaledPoint
      rw [habs]
      field_simp
    simpa only [hf, g] using h
  have hbins := card_image_floor_le_of_close S f g (-((i-2 : ℤ) : ℝ)/r) 2 hc
  norm_num at hbins
  have hcard := fine_card_le_strips S Q inter_subset_right r v T
    (Icc (i-2) (i+3))
    (fun x hx => nearCells_coarse_near hr hu hv Y P hP hY (mem_inter.mp hx).1) hQ hT
  have hj : (Icc (i-2) (i+3)).card = 6 := by rw [Int.card_Icc]; omega
  rw [hj] at hcard
  norm_num at hcard
  change ((S.image (fun x => ⌊g x⌋)).card : ℝ) ≤ _ at hcard
  linarith

end Submission.Obl.br3_rw_local_strip_abc_exclusion
