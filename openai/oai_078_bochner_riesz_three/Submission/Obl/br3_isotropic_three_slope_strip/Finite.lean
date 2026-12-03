import Submission.Obl.br3_isotropic_three_slope_strip.Geometry
import Submission.Obl.br3_isotropic_three_slope_strip.Weighted

noncomputable section

namespace Submission.Obl.br3_isotropic_three_slope_strip

open Finset
open scoped Classical

/-- The two-dimensional part of the assumed grid estimate. -/
def GridBound (C : ℝ) : Prop :=
  ∀ v : Fin 3 → Fin 2 → ℝ, (∀ j k, |v j k| ≤ 2) →
    ∀ D : ℝ, 0 < D →
      D ≤ |Matrix.det (fun i j : Fin 3 => Fin.cases (1 : ℝ) (fun k => v j k) i)| →
      ∀ E : Finset (Fin 3 → ℤ), (E.card : ℝ) ^ 2 ≤ C / D ^ 6 *
        ∏ j : Fin 3, ((E.image (fun x => fun k : Fin 2 =>
          ⌊(x k.succ : ℝ) - v j k * (x 0 : ℝ)⌋)).card : ℝ)

/-- A finite version of the strip conclusion, with the numerical conditions exposed. -/
theorem finite_strip (C : ℝ) (hC : 0 ≤ C) (hgrid : GridBound C)
    {δ t K A R : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hsmall : K ^ 3 * (2 * t) ≤ 1 / 2)
    (hgap : 16 * K ^ 6 * A ^ 2 * (C / (δ ^ 2) ^ 6 * R ^ 3) < 1)
    {n m : ℕ} (x : Fin n → Fin 3 → ℤ) (v : Fin m → Fin 2 → ℝ)
    (q : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (ν : Fin m → ℝ)
    (hx : Function.Injective x) (hv : ∀ j k, |v j k| ≤ 2)
    (hq : ∀ i j, 0 ≤ q i j) (hqsum : ∑ i, ∑ j, q i j = 1)
    (hμ : ∀ i, μ i = ∑ j, q i j) (hν : ∀ j, ν j = ∑ i, q i j)
    (hcap : ∀ i, μ i ≤ A) (hdom : ∀ i j, q i j ≤ K * μ i * ν j)
    (hproj : ∀ j, (((univ.filter (fun i => 0 < q i j)).image
      (fun i => fun k : Fin 2 => ⌊(x i k.succ : ℝ) - v j k * (x i 0 : ℝ)⌋)).card : ℝ) ≤ R) :
    ∃ (N : Fin 2 → ℝ) (b : ℝ), (∑ k, (N k) ^ 2) = 1 ∧
      t ≤ ∑ j ∈ univ.filter (fun j => |(∑ k, N k * v j k) - b| ≤ 8 * δ), ν j := by
  by_contra! hn
  have hν0 (j : Fin m) : 0 ≤ ν j := by rw [hν]; exact sum_nonneg fun i _ => hq i j
  have hνsum : ∑ j, ν j = 1 := by
    simp_rw [hν]
    rw [sum_comm]
    exact hqsum
  have hstrip (N : Fin 2 → ℝ) (b : ℝ) (hN : (∑ k, (N k) ^ 2) = 1) :
      (∑ j ∈ univ.filter (fun j => |(∑ k, N k * v j k) - b| ≤ 8 * δ), ν j) ≤ t :=
    (hn N b hN).le
  have hbad := bad_triple_mass v ν hν0 hνsum hδ ht hstrip
  obtain ⟨a, b, c, S, habc, hcard, hS⟩ := common_support_triple q μ ν
    (fun a b c => Transverse δ (v a) (v b) (v c)) hK hA hq hqsum hμ hν
    hcap hdom hbad hsmall
  let V : Fin 3 → Fin 2 → ℝ := ![v a, v b, v c]
  let E := S.image x
  have hV : ∀ j k, |V j k| ≤ 2 := by
    intro j k
    fin_cases j <;> simp only [V, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] <;> exact hv _ k
  have hdet : δ ^ 2 ≤
      |Matrix.det (fun i j : Fin 3 => Fin.cases (1 : ℝ) (fun k => V j k) i)| := by
    simpa only [triangleDet_eq] using habc.2
  have hEc : E.card = S.card := card_image_of_injective S hx
  have hPE (j : Fin 3) :
      ((E.image (fun z => fun k : Fin 2 =>
        ⌊(z k.succ : ℝ) - V j k * (z 0 : ℝ)⌋)).card : ℝ) ≤ R := by
    let l : Fin m := ![a, b, c] j
    have hVl : V j = v l := by
      fin_cases j <;> simp [V, l]
    have hSl : S ⊆ univ.filter (fun i => 0 < q i l) := by
      intro i hi
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      have hh := hS i hi
      fin_cases j
      · simpa [l] using hh.1
      · simpa [l] using hh.2.1
      · simpa [l] using hh.2.2
    calc
      _ = ((S.image (fun i => fun k : Fin 2 =>
          ⌊(x i k.succ : ℝ) - v l k * (x i 0 : ℝ)⌋)).card : ℝ) := by
        simp only [E, image_image, hVl, Function.comp_def]
      _ ≤ (((univ.filter (fun i => 0 < q i l)).image
          (fun i => fun k : Fin 2 =>
            ⌊(x i k.succ : ℝ) - v l k * (x i 0 : ℝ)⌋)).card : ℝ) := by
        exact_mod_cast card_le_card (image_subset_image hSl)
      _ ≤ R := hproj l
  have hprod : (∏ j : Fin 3, ((E.image (fun z => fun k : Fin 2 =>
      ⌊(z k.succ : ℝ) - V j k * (z 0 : ℝ)⌋)).card : ℝ)) ≤ R ^ 3 := by
    calc
      _ ≤ ∏ _j : Fin 3, R := Finset.prod_le_prod₀ (fun j _ => Nat.cast_nonneg _) (fun j _ => hPE j)
      _ = R ^ 3 := by simp
  have hgridS : (S.card : ℝ) ^ 2 ≤ C / (δ ^ 2) ^ 6 * R ^ 3 := by
    calc
      _ = (E.card : ℝ) ^ 2 := by rw [hEc]
      _ ≤ _ := (hgrid V hV (δ ^ 2) (pow_pos hδ 2) hdet E).trans
        (mul_le_mul_of_nonneg_left hprod (div_nonneg hC (by positivity)))
  have hsquare : (1 : ℝ) ^ 2 ≤ (4 * K ^ 3 * A * (S.card : ℝ)) ^ 2 :=
    pow_le_pow_left₀ zero_le_one hcard 2
  have hid : (4 * K ^ 3 * A * (S.card : ℝ)) ^ 2 =
      16 * K ^ 6 * A ^ 2 * (S.card : ℝ) ^ 2 := by ring
  rw [hid, one_pow] at hsquare
  have hh := mul_le_mul_of_nonneg_left hgridS
    (show 0 ≤ 16 * K ^ 6 * A ^ 2 by positivity)
  linarith

end Submission.Obl.br3_isotropic_three_slope_strip
