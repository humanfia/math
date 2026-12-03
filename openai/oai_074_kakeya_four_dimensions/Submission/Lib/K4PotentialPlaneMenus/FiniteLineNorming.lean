/- Adapted from: here:o267
   Session x0945, commit 0ec669f1, Submission/Obl/k4_original_potential_reference_completion/FiniteLineNorming.lean.
   General library export; earlier provenance comments are retained below. -/
import Submission.Lib.K4PotentialPlaneMenus.Basic
import Submission.Lib.K4PotentialPlaneMenus.SeparatedInterpolation

namespace Submission.Lib.K4PotentialPlaneMenus

open Set

noncomputable section

private def lineGridSize (q : ℕ) : ℕ := (q + 1) ^ 2 + (q + 1)

private lemma lineGridSize_pos (q : ℕ) : 0 < lineGridSize q := by
  unfold lineGridSize
  omega

private def finiteLineGrid (q : ℕ) (i : Fin (lineGridSize q)) : ℝ :=
  -1 + 2 * (i : ℝ) / (lineGridSize q : ℝ)

private lemma finiteLineGrid_bound (q : ℕ) (i : Fin (lineGridSize q)) :
    |finiteLineGrid q i| ≤ 1 := by
  have hM : 0 < (lineGridSize q : ℝ) := by exact_mod_cast lineGridSize_pos q
  have hi : (i : ℝ) ≤ (lineGridSize q : ℝ) := by exact_mod_cast i.isLt.le
  have hi0 : 0 ≤ (i : ℝ) := by positivity
  apply abs_le.mpr
  dsimp only [finiteLineGrid]
  constructor
  · have := div_nonneg (show 0 ≤ 2 * (i : ℝ) by positivity) hM.le
    linarith
  · have := (div_le_iff₀ hM).mpr (show 2 * (i : ℝ) ≤ 2 * lineGridSize q by linarith)
    linarith

private lemma finiteLineGrid_separated (q : ℕ) (i j : Fin (lineGridSize q)) (hij : i ≠ j) :
    (lineGridSize q : ℝ)⁻¹ ≤ |finiteLineGrid q i - finiteLineGrid q j| := by
  have hM : 0 < (lineGridSize q : ℝ) := by exact_mod_cast lineGridSize_pos q
  have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hval : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
    rcases lt_or_gt_of_ne hv with h | h
    · have hh : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hh : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
  have heq : finiteLineGrid q i - finiteLineGrid q j =
      2 * ((i : ℝ) - (j : ℝ)) / (lineGridSize q : ℝ) := by
    dsimp only [finiteLineGrid]
    ring
  rw [heq, abs_div, abs_mul, abs_of_pos hM]
  norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [inv_eq_one_div]
  exact div_le_div_of_nonneg_right (by linarith) hM.le

private lemma finite_affine_bad_nodes_card (q : ℕ) (a b δ : ℝ) (hδ : 0 < δ)
    (hsep : δ ≤ max |a| |b|) :
    (Finset.univ.filter (fun i : Fin (lineGridSize q) =>
      |a * finiteLineGrid q i + b| < δ / (100 * (lineGridSize q : ℝ)))).card ≤ 1 := by
  classical
  have hM : 1 ≤ (lineGridSize q : ℝ) := by exact_mod_cast lineGridSize_pos q
  have hM0 : 0 < (lineGridSize q : ℝ) := by linarith
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_contra hij
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  have hd := finiteLineGrid_separated q i j hij
  have hdiff : |a| * |finiteLineGrid q i - finiteLineGrid q j| <
      δ / (50 * (lineGridSize q : ℝ)) := by
    rw [← abs_mul]
    have heq : a * (finiteLineGrid q i - finiteLineGrid q j) =
        (a * finiteLineGrid q i + b) - (a * finiteLineGrid q j + b) := by ring
    rw [heq]
    apply (abs_sub _ _).trans_lt
    have heq : δ / (50 * (lineGridSize q : ℝ)) =
        2 * (δ / (100 * (lineGridSize q : ℝ))) := by ring
    rw [heq]
    linarith
  have ha : |a| < δ / 50 := by
    have hh : |a| / (lineGridSize q : ℝ) < (δ / 50) / (lineGridSize q : ℝ) := by
      calc
        _ = |a| * (lineGridSize q : ℝ)⁻¹ := by rw [div_eq_mul_inv]
        _ ≤ _ := mul_le_mul_of_nonneg_left hd (abs_nonneg a)
        _ < _ := hdiff.trans_eq (by ring)
    exact (div_lt_div_iff_of_pos_right hM0).mp hh
  have hsmall : δ / (100 * (lineGridSize q : ℝ)) ≤ δ / 100 := by
    exact div_le_div_of_nonneg_left hδ.le (by norm_num) (by nlinarith)
  have hb : |b| < δ := by
    have htriangle : |b| ≤ |a * finiteLineGrid q i + b| + |a| * |finiteLineGrid q i| := by
      rw [← abs_mul]
      have heq : b = (a * finiteLineGrid q i + b) - a * finiteLineGrid q i := by ring
      conv_lhs => rw [heq]
      exact abs_sub _ _
    have hmul : |a| * |finiteLineGrid q i| ≤ |a| := by
      simpa using mul_le_mul_of_nonneg_left (finiteLineGrid_bound q i) (abs_nonneg a)
    linarith
  rcases le_max_iff.mp hsep with h | h <;> linarith

/-- A bounded fixed grid gives enough common transverse slices to norm a
polynomial from any degree-plus-one separated affine lines. -/
theorem finite_lines_have_separated_vertical_nodes
    (q : ℕ) (a b : Fin (q + 1) → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ i j, i ≠ j → δ ≤ max |a i - a j| |b i - b j|) :
    ∃ u : Fin (q + 1) → ℝ,
      (∀ i, |u i| ≤ 1) ∧
      (∀ i j, i ≠ j → (lineGridSize q : ℝ)⁻¹ ≤ |u i - u j|) ∧
      ∀ k i j, i ≠ j → δ / (100 * (lineGridSize q : ℝ)) ≤
        |(a i * u k + b i) - (a j * u k + b j)| := by
  classical
  let bad (i j : Fin (q + 1)) : Finset (Fin (lineGridSize q)) :=
    if i = j then ∅ else Finset.univ.filter (fun k =>
      |(a i - a j) * finiteLineGrid q k + (b i - b j)| < δ / (100 * (lineGridSize q : ℝ)))
  have hbad (i j : Fin (q + 1)) : (bad i j).card ≤ 1 := by
    by_cases hij : i = j
    · simp [bad, hij]
    · simpa only [bad, if_neg hij] using
        finite_affine_bad_nodes_card q _ _ δ hδ (hsep i j hij)
  let B := Finset.univ.biUnion (fun ij : Fin (q + 1) × Fin (q + 1) => bad ij.1 ij.2)
  have hB : B.card ≤ (q + 1) ^ 2 := by
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _ij : Fin (q + 1) × Fin (q + 1), (1 : ℕ) := by
        exact Finset.sum_le_sum (fun ij _ => hbad ij.1 ij.2)
      _ = _ := by simp [pow_two]
  have hgood : q + 1 ≤ Bᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    apply Nat.le_sub_of_add_le
    exact (Nat.add_le_add_left hB (q + 1)).trans_eq (Nat.add_comm _ _)
  obtain ⟨S, hSB, hS⟩ := Finset.exists_subset_card_eq hgood
  let e : Fin (q + 1) ≃ S := (Finset.equivFinOfCardEq hS).symm
  let u : Fin (q + 1) → ℝ := fun i => finiteLineGrid q (e i).1
  refine ⟨u, fun i => finiteLineGrid_bound q _, ?_, ?_⟩
  · intro i j hij
    apply finiteLineGrid_separated
    intro he
    exact hij (e.injective (Subtype.ext he))
  · intro k i j hij
    have hout : (e k).1 ∉ B := Finset.mem_compl.mp (hSB (e k).2)
    have hh : δ / (100 * (lineGridSize q : ℝ)) ≤
        |(a i - a j) * u k + (b i - b j)| := by
      by_contra h
      apply hout
      apply Finset.mem_biUnion.mpr
      refine ⟨(i, j), Finset.mem_univ _, ?_⟩
      dsimp only [bad]
      rw [if_neg hij]
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, by simpa only [u] using lt_of_not_ge h⟩
    convert hh using 2 <;> ring

/-- Degree-plus-one separated affine lines norm a polynomial on the unit
box, with an explicit fixed power of the parameter separation. In
particular FOUR approximate plane pencils norm a cubic. -/
theorem polynomial_bound_of_finite_line_fits (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : MvPolynomial (Fin 2) ℝ), P.totalDegree ≤ q →
      ∀ (a b : Fin (q + 1) → ℝ) (K E : ℝ), 1 ≤ K → 0 ≤ E →
      (∀ i, |a i| ≤ K) → (∀ i, |b i| ≤ K) →
      (∀ i j, i ≠ j → K⁻¹ ≤ max |a i - a j| |b i - b j|) →
      (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, |MvPolynomial.eval ![t, a i * t + b i] P| ≤ E) →
      ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 →
        |MvPolynomial.eval ![x, y] P| ≤ C * K ^ (2 * q) * E := by
  let M : ℝ := lineGridSize q
  have hM : 1 ≤ M := by dsimp only [M]; exact_mod_cast lineGridSize_pos q
  have hM0 : 0 < M := by linarith
  let C := ((q : ℝ) + 1) ^ 2 * (M * (1 + M)) ^ q * (2 * (100 * M) ^ 2) ^ q
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro P hP a b K E hK hE ha hb hsep hfit x y hx hy
  have hK0 : 0 < K := by linarith
  have hMK : 1 ≤ M * K := by
    simpa using mul_le_mul hM hK (by norm_num : (0 : ℝ) ≤ 1) hM0.le
  have hbig : 1 ≤ 100 * M * K := by nlinarith
  obtain ⟨u, hu, husep, huv⟩ := finite_lines_have_separated_vertical_nodes q a b K⁻¹
    (inv_pos.mpr hK0) hsep
  let H := ((q : ℝ) + 1) * E * (2 * (100 * M) ^ 2) ^ q * K ^ (2 * q)
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hrow (k : Fin (q + 1)) : |MvPolynomial.eval ![u k, y] P| ≤ H := by
    let p := lineRestrR P ![u k, 0] ![0, 1]
    have hp : p.natDegree ≤ q := (natDegree_lineRestrR_le _ _ _).trans hP
    have hpval (z : ℝ) : p.eval z = MvPolynomial.eval ![u k, z] P := by
      rw [eval_lineRestrR]
      apply congrArg (fun z : Fin 2 → ℝ => MvPolynomial.eval z P)
      funext i
      fin_cases i <;> simp
    have hv (i : Fin (q + 1)) : |a i * u k + b i| ≤ 100 * M * K := by
      have ht := (abs_add_le (a i * u k) (b i)).trans
        (add_le_add (show |a i * u k| ≤ K by
          rw [abs_mul]; exact (mul_le_mul (ha i) (hu k) (abs_nonneg _) hK0.le).trans_eq
            (mul_one K)) (hb i))
      nlinarith
    have hvs (i j : Fin (q + 1)) (hij : i ≠ j) :
        (100 * M * K)⁻¹ ≤ |(a i * u k + b i) - (a j * u k + b j)| := by
      convert huv k i j hij using 1
      change (100 * M * K)⁻¹ = K⁻¹ / (100 * M)
      field_simp
    have hh := polynomial_bound_of_separated_values q p hp (fun i => a i * u k + b i)
      (100 * M * K) E (by nlinarith) hE hv hvs
      (fun i => by rw [hpval]; exact hfit i (u k) (abs_le.mp (hu k))) y
    rw [hpval] at hh
    apply hh.trans
    dsimp only [H]
    calc
      _ ≤ ((q : ℝ) + 1) * E * (100 * M * K * (1 + 100 * M * K)) ^ q := by gcongr
      _ ≤ ((q : ℝ) + 1) * E * (2 * (100 * M * K) ^ 2) ^ q := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply pow_le_pow_left₀ (by positivity)
        calc
          _ ≤ (100 * M * K) * (100 * M * K + 100 * M * K) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = _ := by ring
      _ = _ := by rw [show 2 * (100 * M * K) ^ 2 = (2 * (100 * M) ^ 2) * K ^ 2 by ring,
        mul_pow, ← pow_mul]; ring
  let p := lineRestrR P ![0, y] ![1, 0]
  have hp : p.natDegree ≤ q := (natDegree_lineRestrR_le _ _ _).trans hP
  have hpval (s : ℝ) : p.eval s = MvPolynomial.eval ![s, y] P := by
    rw [eval_lineRestrR]
    apply congrArg (fun z : Fin 2 → ℝ => MvPolynomial.eval z P)
    funext i
    fin_cases i <;> simp
  have hh := polynomial_bound_of_separated_values q p hp u M H hM hH
    (fun i => (hu i).trans hM) husep (fun k => by rw [hpval]; exact hrow k) x
  rw [hpval] at hh
  apply hh.trans
  calc
    _ ≤ ((q : ℝ) + 1) * H * (M * (1 + M)) ^ q := by gcongr
    _ = _ := by dsimp only [H, C]; ring

end

end Submission.Lib.K4PotentialPlaneMenus
