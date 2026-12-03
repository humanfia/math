import Mathlib

open Set Topology Filter Polynomial MeasureTheory

private lemma putnam_1979_b6_re_sq_le_sum_re_sq
    {n : ℕ} (z : Fin n → ℂ) {w : ℂ}
    (hw : w ^ 2 = ∑ i : Fin n, (z i) ^ 2) :
    w.re ^ 2 ≤ ∑ i : Fin n, (z i).re ^ 2 := by
  let sx : ℝ := ∑ i : Fin n, (z i).re ^ 2
  let sy : ℝ := ∑ i : Fin n, (z i).im ^ 2
  let sp : ℝ := ∑ i : Fin n, (z i).re * (z i).im
  have hsx_nonneg : 0 ≤ sx := by
    dsimp [sx]
    exact Finset.sum_nonneg fun i hi => sq_nonneg _
  have hsy_nonneg : 0 ≤ sy := by
    dsimp [sy]
    exact Finset.sum_nonneg fun i hi => sq_nonneg _
  have hre : w.re ^ 2 - w.im ^ 2 = sx - sy := by
    have hwr := congrArg Complex.re hw
    simp [pow_two, Complex.re_sum, Complex.mul_re, Finset.sum_sub_distrib] at hwr
    simpa [sx, sy, pow_two] using hwr
  have him : w.re * w.im = sp := by
    have hwi := congrArg Complex.im hw
    simp [pow_two, Complex.mul_im, Finset.sum_add_distrib, mul_comm] at hwi
    nlinarith [hwi]
  have hcs : sp ^ 2 ≤ sx * sy := by
    simpa [sx, sy, sp] using
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun i => (z i).re) (fun i => (z i).im))
  by_cases hx : w.re = 0
  · simp [hx, sx, hsx_nonneg]
  · have hcs' : (w.re * w.im) ^ 2 ≤ sx * sy := by
      simpa [him] using hcs
    have hfactor : 0 ≤ (sx - w.re ^ 2) * (sx + w.im ^ 2) := by
      nlinarith [hcs', hre]
    have hpos : 0 < sx + w.im ^ 2 := by
      by_contra hnot
      have hle : sx + w.im ^ 2 ≤ 0 := le_of_not_gt hnot
      have himsq_nonneg : 0 ≤ w.im ^ 2 := sq_nonneg _
      have hresq_pos : 0 < w.re ^ 2 := sq_pos_of_ne_zero hx
      nlinarith [hsx_nonneg, hsy_nonneg, hre, hle, himsq_nonneg, hresq_pos]
    have hdiff : 0 ≤ sx - w.re ^ 2 :=
      nonneg_of_mul_nonneg_left hfactor hpos
    change w.re ^ 2 ≤ sx
    linarith

private lemma putnam_1979_b6_sum_sq_le_sq_sum_abs
    {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (∑ i, x i ^ 2) ≤ (∑ i, |x i|) ^ 2 := by
  classical
  let a : ℝ := ∑ i, |x i|
  have hle_each : ∀ i : ι, |x i| ≤ a := by
    intro i
    dsimp [a]
    exact Finset.single_le_sum (fun j hj => abs_nonneg (x j)) (Finset.mem_univ i)
  calc
    (∑ i, x i ^ 2) = ∑ i, |x i| * |x i| := by
      simp [pow_two]
    _ ≤ ∑ i, |x i| * a := by
      refine Finset.sum_le_sum ?_
      intro i hi
      exact mul_le_mul_of_nonneg_left (hle_each i) (abs_nonneg (x i))
    _ = a ^ 2 := by
      rw [← Finset.sum_mul]
      simp [a, pow_two]

/--
Let $z_i$ be complex numbers for $i = 1, 2, \dots, n$. Show that
\[
\left \lvert \mathrm{Re} \, [(z_1^2 + z_2^2 + \dots + z_n^2)^{1/2} ] \right \rvert \leq \lvert \mathrm{Re} \, z_1 \rvert + \lvert \mathrm{Re} \, z_2 \rvert + \dots + \lvert \mathrm{Re} \, z_n \rvert.
\]
-/
theorem putnam_1979_b6
(n : ℕ)
(z : Fin n → ℂ)
: (|((∑ i : Fin n, (z i) ^ 2) ^ ((1 : ℂ) / 2)).re| ≤ ∑ i : Fin n, |(z i).re|) :=
by
  let s : ℂ := ∑ i : Fin n, (z i) ^ 2
  let w : ℂ := s ^ ((1 : ℂ) / 2)
  have hw : w ^ 2 = s := by
    change (s ^ ((1 : ℂ) / 2)) ^ 2 = s
    rw [one_div]
    exact Complex.cpow_nat_inv_pow s (n := 2) (by decide : (2 : ℕ) ≠ 0)
  have hsq_re : w.re ^ 2 ≤ ∑ i : Fin n, (z i).re ^ 2 :=
    putnam_1979_b6_re_sq_le_sum_re_sq z hw
  have hsq_abs : w.re ^ 2 ≤ (∑ i : Fin n, |(z i).re|) ^ 2 :=
    hsq_re.trans (putnam_1979_b6_sum_sq_le_sq_sum_abs fun i : Fin n => (z i).re)
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, |(z i).re| :=
    Finset.sum_nonneg fun i hi => abs_nonneg _
  have hfinal := (sq_le_sq.mp hsq_abs)
  simpa [s, w, abs_of_nonneg hsum_nonneg] using hfinal
