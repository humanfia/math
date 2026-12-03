/- Adapted from: here:o267
   Session x0945, commit 0ec669f1, Submission/Obl/k4_original_potential_reference_completion/QuantizedFactorMenus.lean.
   General library export; earlier provenance comments are retained below. -/
import Submission.Lib.K4PotentialPlaneMenus.Basic
import Submission.Lib.K4PotentialPlaneMenus.PolynomialFactorNets
import Submission.Lib.K4ChartLifting.NormAngular

namespace Submission.Lib.K4PotentialPlaneMenus

open Set
open scoped BigOperators

noncomputable section

/-- Quantizing both affine-line parameters costs at most nine cells per
approximate factor. Thus the local observation list has at most `9*q`
labels, independently of the fine angular grid or global template count. -/
theorem quantized_polynomial_factors_card (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} [Fintype ι]
      (P : MvPolynomial (Fin 2) ℝ), P.totalDegree ≤ q →
      ∀ (a b : ι → ℝ) (K E x y : ℝ),
      1 ≤ K → 0 ≤ E → |x| ≤ 1 → |y| ≤ 1 →
      C * K ^ (2 * q) * E < |MvPolynomial.eval ![x, y] P| →
      (∀ i, |a i| ≤ K ∧ |b i| ≤ K) →
      (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
        |MvPolynomial.eval ![t, a i * t + b i] P| ≤ E) →
      Function.Injective (fun i => (⌊K * a i⌋, ⌊K * b i⌋)) →
      Fintype.card ι ≤ 9 * q := by
  obtain ⟨C, hC, hnet⟩ := polynomial_factor_parameter_net q
  refine ⟨C, hC, ?_⟩
  intro ι inst P hP a b K E x y hK hE hx hy hlarge hcoord hfit hcode
  classical
  have hK0 : 0 < K := by linarith
  obtain ⟨S, hScard, hSgood, hSnet⟩ := hnet P hP a b (fun _ => True) K E x y hK hE hx hy
    hlarge (fun i _ => hcoord i) (fun i _ => hfit i)
  let code (i : ι) : ℤ × ℤ := (⌊K * a i⌋, ⌊K * b i⌋)
  let neighborhood (i : ι) : Finset (ℤ × ℤ) :=
    (Finset.Icc (⌊K * a i⌋ - 1) (⌊K * a i⌋ + 1)) ×ˢ
      (Finset.Icc (⌊K * b i⌋ - 1) (⌊K * b i⌋ + 1))
  have hone (z : ℤ) : (Finset.Icc (z - 1) (z + 1)).card = 3 := by
    rw [Int.card_Icc]
    omega
  have hncard (i : ι) : (neighborhood i).card = 9 := by
    simp only [neighborhood, Finset.card_product, hone]
  have hfloor (u v : ℝ) (hclose : |u - v| < K⁻¹) :
      ⌊K * u⌋ ∈ Finset.Icc (⌊K * v⌋ - 1) (⌊K * v⌋ + 1) := by
    have hs : |K * u - K * v| < 1 := by
      rw [← mul_sub, abs_mul, abs_of_pos hK0]
      exact (mul_lt_mul_of_pos_left hclose hK0).trans_eq (mul_inv_cancel₀ hK0.ne')
    have hh := Submission.Lib.K4ChartLifting.Frame.floor_close (κ := (1 : ℝ)) (by norm_num) hs.le
    norm_num only [Int.ceil_one] at hh
    rw [abs_le] at hh
    apply Finset.mem_Icc.mpr
    omega
  have hcover : Finset.univ.image code ⊆ S.biUnion neighborhood := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨j, hj, hclose⟩ := hSnet i True.intro
    apply Finset.mem_biUnion.mpr
    refine ⟨j, hj, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · exact hfloor _ _ ((le_max_left _ _).trans_lt hclose)
    · exact hfloor _ _ ((le_max_right _ _).trans_lt hclose)
  calc
    Fintype.card ι = (Finset.univ.image code).card := by
      rw [Finset.card_image_of_injective _ hcode]
      simp
    _ ≤ (S.biUnion neighborhood).card := Finset.card_le_card hcover
    _ ≤ ∑ j ∈ S, (neighborhood j).card := Finset.card_biUnion_le
    _ = S.card * 9 := by simp only [hncard, Finset.sum_const, smul_eq_mul]
    _ ≤ q * 9 := Nat.mul_le_mul_right 9 hScard
    _ = 9 * q := Nat.mul_comm _ _

end

end Submission.Lib.K4PotentialPlaneMenus
