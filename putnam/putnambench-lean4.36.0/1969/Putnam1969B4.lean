import Mathlib

open scoped Real EuclideanGeometry NNReal ENNReal
open ComplexConjugate

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private lemma sum_dist_le_one_of_eVariation_eq_one
    (Γ : ℝ → Plane)
    (hΓ : eVariationOn Γ (Set.Icc 0 1) = 1)
    {n : ℕ} {u : ℕ → ℝ} (hu : Monotone u) (hus : ∀ i, u i ∈ Set.Icc 0 1) :
    (∑ i ∈ Finset.range n, dist (Γ (u (i + 1))) (Γ (u i))) ≤ 1 := by
  have h_edist :
      (∑ i ∈ Finset.range n, edist (Γ (u (i + 1))) (Γ (u i))) ≤ (1 : ℝ≥0∞) := by
    simpa [hΓ] using eVariationOn.sum_le (f := Γ) (n := n) hu hus
  have h_toReal := ENNReal.toReal_mono (by simp) h_edist
  simpa [edist_dist, ENNReal.toReal_sum] using h_toReal

private lemma dist_le_one_of_eVariation_eq_one
    (Γ : ℝ → Plane)
    (hΓ : eVariationOn Γ (Set.Icc 0 1) = 1)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    dist (Γ x) (Γ y) ≤ 1 := by
  have h_edist : edist (Γ x) (Γ y) ≤ (1 : ℝ≥0∞) := by
    simpa [hΓ] using eVariationOn.edist_le Γ hx hy
  have h_toReal := ENNReal.toReal_mono (by simp) h_edist
  simpa [edist_dist] using h_toReal

private noncomputable def unitConjDivNorm (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨conj z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.2 <| by
    rw [norm_div, RCLike.norm_conj]
    simp [norm_ne_zero_iff.mpr hz]⟩

private lemma unitConjDivNorm_mul (z : ℂ) (hz : z ≠ 0) :
    (unitConjDivNorm z hz : ℂ) * z = (‖z‖ : ℂ) := by
  simp [unitConjDivNorm]
  calc
    conj z / (↑‖z‖ : ℂ) * z = (conj z * z) / (↑‖z‖ : ℂ) := by ring
    _ = (Complex.normSq z : ℂ) / (↑‖z‖ : ℂ) := by rw [Complex.normSq_eq_conj_mul_self]
    _ = (↑(‖z‖ ^ 2) : ℂ) / (↑‖z‖ : ℂ) := by rw [Complex.normSq_eq_norm_sq]
    _ = (‖z‖ : ℂ) := by
      norm_num [sq, norm_ne_zero_iff.mpr hz]

private lemma unitConjDivNorm_mul_im (z : ℂ) (hz : z ≠ 0) :
    (((unitConjDivNorm z hz : ℂ) * z).im = 0) := by
  rw [unitConjDivNorm_mul z hz]
  simp

private lemma abs_re_add_abs_im_le_sqrt_two_mul_norm (z : ℂ) :
    |z.re| + |z.im| ≤ Real.sqrt 2 * ‖z‖ := by
  have hsq : (|z.re| + |z.im|) ^ 2 ≤ (Real.sqrt 2 * ‖z‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.sq_norm,
      Complex.normSq_apply]
    have hnon : 0 ≤ (|z.re| - |z.im|) ^ 2 := sq_nonneg _
    have hre : |z.re| ^ 2 = z.re ^ 2 := sq_abs _
    have him : |z.im| ^ 2 = z.im ^ 2 := sq_abs _
    nlinarith
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq

private lemma complex_l1_dist_le (z w : ℂ) :
    |(z - w).re| + |(z - w).im| ≤ Real.sqrt 2 * dist z w := by
  simpa [dist_eq_norm] using abs_re_add_abs_im_le_sqrt_two_mul_norm (z - w)

private lemma dist_le_sum_abs_steps_Ico {i j : ℕ} (hij : i ≤ j) (f : ℕ → ℝ) :
    dist (f i) (f j) ≤ ∑ k ∈ Finset.Ico i j, |f (k + 1) - f k| := by
  calc
    dist (f i) (f j) ≤ ∑ k ∈ Finset.Ico i j, dist (f k) (f (k + 1)) :=
      dist_le_Ico_sum_dist f hij
    _ = ∑ k ∈ Finset.Ico i j, |f (k + 1) - f k| := by
      apply Finset.sum_congr rfl
      intro k _hk
      rw [Real.dist_eq, abs_sub_comm]

private lemma dist_le_sum_abs_steps {N i j : ℕ} (hi : i ≤ N) (hj : j ≤ N)
    (f : ℕ → ℝ) :
    dist (f i) (f j) ≤ ∑ k ∈ Finset.range N, |f (k + 1) - f k| := by
  wlog hij : i ≤ j generalizing i j with H
  · rw [dist_comm]
    exact H hj hi (le_of_not_ge hij)
  calc
    dist (f i) (f j) ≤ ∑ k ∈ Finset.Ico i j, |f (k + 1) - f k| :=
      dist_le_sum_abs_steps_Ico hij f
    _ ≤ ∑ k ∈ Finset.range N, |f (k + 1) - f k| := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro k hk
        have hk' := Finset.mem_Ico.mp hk
        exact Finset.mem_range.mpr (lt_of_lt_of_le hk'.2 hj)
      · intro k _hkr _hki
        exact abs_nonneg _

private lemma two_mul_range_le_sum_abs_steps_of_endpoints {N imin imax : ℕ}
    (himin : imin ≤ N) (himax : imax ≤ N) (f : ℕ → ℝ)
    (h0 : f 0 = 0) (hN : f N = 0)
    (hmin : f imin ≤ 0) (hmax : 0 ≤ f imax) :
    2 * (f imax - f imin) ≤ ∑ k ∈ Finset.range N, |f (k + 1) - f k| := by
  let g : ℕ → ℝ := fun k => |f (k + 1) - f k|
  have hdist0min : dist (f 0) (f imin) = - f imin := by
    rw [Real.dist_eq, h0, zero_sub, abs_of_nonneg (neg_nonneg.mpr hmin)]
  have hdistminmax : dist (f imin) (f imax) = f imax - f imin := by
    rw [Real.dist_eq, abs_of_nonpos]
    · ring
    · linarith
  by_cases hle : imin ≤ imax
  · have h0min := dist_le_sum_abs_steps_Ico (Nat.zero_le imin) f
    have hminmax := dist_le_sum_abs_steps_Ico hle f
    have hmaxN := dist_le_sum_abs_steps_Ico himax f
    have hdistmaxN : dist (f imax) (f N) = f imax := by
      rw [Real.dist_eq, hN, sub_zero, abs_of_nonneg hmax]
    have hsum :
        (∑ k ∈ Finset.Ico 0 imin, g k) + (∑ k ∈ Finset.Ico imin imax, g k) +
            (∑ k ∈ Finset.Ico imax N, g k) = ∑ k ∈ Finset.range N, g k := by
      rw [Finset.range_eq_Ico]
      calc
        (∑ k ∈ Finset.Ico 0 imin, g k) + (∑ k ∈ Finset.Ico imin imax, g k) +
            (∑ k ∈ Finset.Ico imax N, g k)
            = (∑ k ∈ Finset.Ico 0 imin, g k) +
                ((∑ k ∈ Finset.Ico imin imax, g k) +
                  (∑ k ∈ Finset.Ico imax N, g k)) := by ring
        _ = (∑ k ∈ Finset.Ico 0 imin, g k) + (∑ k ∈ Finset.Ico imin N, g k) := by
          rw [Finset.sum_Ico_consecutive g hle himax]
        _ = ∑ k ∈ Finset.Ico 0 N, g k := by
          rw [Finset.sum_Ico_consecutive g (Nat.zero_le imin) (le_trans hle himax)]
    calc
      2 * (f imax - f imin) = (-f imin) + (f imax - f imin) + f imax := by ring
      _ = dist (f 0) (f imin) + dist (f imin) (f imax) + dist (f imax) (f N) := by
        rw [hdist0min, hdistminmax, hdistmaxN]
      _ ≤ (∑ k ∈ Finset.Ico 0 imin, g k) + (∑ k ∈ Finset.Ico imin imax, g k) +
            (∑ k ∈ Finset.Ico imax N, g k) := by
        gcongr
      _ = ∑ k ∈ Finset.range N, g k := hsum
  · have hge : imax ≤ imin := le_of_not_ge hle
    have h0max := dist_le_sum_abs_steps_Ico (Nat.zero_le imax) f
    have hmaxmin := dist_le_sum_abs_steps_Ico hge f
    have hminN := dist_le_sum_abs_steps_Ico himin f
    have hdistmaxmin : dist (f imax) (f imin) = f imax - f imin := by
      rw [dist_comm]
      exact hdistminmax
    have hdist0max : dist (f 0) (f imax) = f imax := by
      rw [Real.dist_eq, h0, zero_sub, abs_neg, abs_of_nonneg hmax]
    have hdistminN : dist (f imin) (f N) = -f imin := by
      rw [Real.dist_eq, hN, sub_zero, abs_of_nonpos hmin]
    have hsum :
        (∑ k ∈ Finset.Ico 0 imax, g k) + (∑ k ∈ Finset.Ico imax imin, g k) +
            (∑ k ∈ Finset.Ico imin N, g k) = ∑ k ∈ Finset.range N, g k := by
      rw [Finset.range_eq_Ico]
      calc
        (∑ k ∈ Finset.Ico 0 imax, g k) + (∑ k ∈ Finset.Ico imax imin, g k) +
            (∑ k ∈ Finset.Ico imin N, g k)
            = (∑ k ∈ Finset.Ico 0 imax, g k) +
                ((∑ k ∈ Finset.Ico imax imin, g k) +
                  (∑ k ∈ Finset.Ico imin N, g k)) := by ring
        _ = (∑ k ∈ Finset.Ico 0 imax, g k) + (∑ k ∈ Finset.Ico imax N, g k) := by
          rw [Finset.sum_Ico_consecutive g hge himin]
        _ = ∑ k ∈ Finset.Ico 0 N, g k := by
          rw [Finset.sum_Ico_consecutive g (Nat.zero_le imax) (le_trans hge himin)]
    calc
      2 * (f imax - f imin) = f imax + (f imax - f imin) + (-f imin) := by ring
      _ = dist (f 0) (f imax) + dist (f imax) (f imin) + dist (f imin) (f N) := by
        rw [hdist0max, hdistmaxmin, hdistminN]
      _ ≤ (∑ k ∈ Finset.Ico 0 imax, g k) + (∑ k ∈ Finset.Ico imax imin, g k) +
            (∑ k ∈ Finset.Ico imin N, g k) := by
        gcongr
      _ = ∑ k ∈ Finset.range N, g k := hsum

private lemma exists_sorted_six_partition
    (txmin txmax tymin tymax : ℝ)
    (hxmin : txmin ∈ Set.Icc (0 : ℝ) 1) (hxmax : txmax ∈ Set.Icc (0 : ℝ) 1)
    (hymin : tymin ∈ Set.Icc (0 : ℝ) 1) (hymax : tymax ∈ Set.Icc (0 : ℝ) 1) :
    ∃ u : ℕ → ℝ, Monotone u ∧ (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧
      u 0 = 0 ∧ u 5 = 1 ∧
      (∃ ix ≤ 5, u ix = txmin) ∧ (∃ ix ≤ 5, u ix = txmax) ∧
      (∃ iy ≤ 5, u iy = tymin) ∧ (∃ iy ≤ 5, u iy = tymax) := by
  let ms : Multiset ℝ := (0 :: 1 :: txmin :: txmax :: tymin :: tymax :: [] : List ℝ)
  let l : List ℝ := ms.sort (· ≤ ·)
  have hlen : l.length = 6 := by simp [l, ms]
  let u : ℕ → ℝ := fun i => l.get ⟨min i 5, by rw [hlen]; omega⟩
  have hsorted : List.Pairwise (· ≤ ·) l := Multiset.pairwise_sort ms (· ≤ ·)
  have hu_mono : Monotone u := by
    intro i j hij
    dsimp [u]
    exact hsorted.rel_get_of_le (by simp [Fin.le_iff_val_le_val]; omega)
  have hall : ∀ x ∈ l, x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    have hxms : x ∈ ms := (Multiset.mem_sort (· ≤ ·)).1 hx
    simp [ms] at hxms
    rcases hxms with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact hxmin
    · exact hxmax
    · exact hymin
    · exact hymax
  have hu_mem : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    exact hall (u i) (by
      dsimp [u]
      exact List.get_mem l _)
  have h0_mem : (0 : ℝ) ∈ l := (Multiset.mem_sort (· ≤ ·)).2 (by simp [ms])
  obtain ⟨i0, hi0⟩ := List.mem_iff_get.1 h0_mem
  have hu0 : u 0 = 0 := by
    have hle0 : u 0 ≤ 0 := by
      rw [← hi0]
      dsimp [u]
      exact hsorted.rel_get_of_le (by simp [Fin.le_iff_val_le_val])
    have hge0 : 0 ≤ u 0 := (hu_mem 0).1
    exact le_antisymm hle0 hge0
  have h1_mem : (1 : ℝ) ∈ l := (Multiset.mem_sort (· ≤ ·)).2 (by simp [ms])
  obtain ⟨i1, hi1⟩ := List.mem_iff_get.1 h1_mem
  have hu5 : u 5 = 1 := by
    have hle1 : u 5 ≤ 1 := (hu_mem 5).2
    have hge1 : 1 ≤ u 5 := by
      rw [← hi1]
      dsimp [u]
      exact hsorted.rel_get_of_le (by
        simp [Fin.le_iff_val_le_val]
        omega)
    exact le_antisymm hle1 hge1
  have mem_to_u {x : ℝ} (hx : x ∈ l) : ∃ ix ≤ 5, u ix = x := by
    obtain ⟨ix, hix⟩ := List.mem_iff_get.1 hx
    have hixle : ix.1 ≤ 5 := by omega
    refine ⟨ix.1, hixle, ?_⟩
    dsimp [u]
    have hmin : min ix.1 5 = ix.1 := by omega
    have hfin : (⟨min ix.1 5, by omega⟩ : Fin l.length) = ix := by
      apply Fin.ext
      exact hmin
    have hget := congrArg (fun i : Fin l.length => l.get i) hfin
    exact hget.trans hix
  refine ⟨u, hu_mono, hu_mem, hu0, hu5, ?_, ?_, ?_, ?_⟩
  · exact mem_to_u ((Multiset.mem_sort (· ≤ ·)).2 (by simp [ms]))
  · exact mem_to_u ((Multiset.mem_sort (· ≤ ·)).2 (by simp [ms]))
  · exact mem_to_u ((Multiset.mem_sort (· ≤ ·)).2 (by simp [ms]))
  · exact mem_to_u ((Multiset.mem_sort (· ≤ ·)).2 (by simp [ms]))

private lemma complex_rotation_preserves_orientation (a : Circle) :
    Orientation.map (Fin 2) (rotation a).toLinearEquiv Complex.orientation =
      Complex.orientation := by
  change Orientation.map (Fin 2) (rotation a).toLinearEquiv Complex.basisOneI.orientation =
    Complex.basisOneI.orientation
  rw [← Complex.basisOneI.orientation_map (rotation a).toLinearEquiv]
  exact (Complex.basisOneI.orientation_comp_linearEquiv_eq_iff_det_pos
    (rotation a).toLinearEquiv).mpr (by simp)

private lemma plane_to_complex_rotation_preserves_orientation (a : Circle) :
    Orientation.map (Fin 2)
      ((Complex.orthonormalBasisOneI.repr.symm.trans (rotation a)).toLinearEquiv)
      (Module.Basis.orientation (PiLp.basisFun 2 ℝ (Fin 2))) = Complex.orientation := by
  let b : Module.Basis (Fin 2) ℝ Plane := PiLp.basisFun 2 ℝ (Fin 2)
  let L0 : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let R : ℂ ≃ₗᵢ[ℝ] ℂ := rotation a
  change Orientation.map (Fin 2) ((L0.trans R).toLinearEquiv) b.orientation =
    Complex.orientation
  rw [← b.orientation_map ((L0.trans R).toLinearEquiv)]
  change (b.map ((L0.trans R).toLinearEquiv)).orientation = Complex.orientation
  have hb0 : b.map L0.toLinearEquiv = Complex.basisOneI := by
    subst b
    subst L0
    congr
  have hbcomp :
      b.map ((L0.trans R).toLinearEquiv) = (b.map L0.toLinearEquiv).map R.toLinearEquiv := by
    rfl
  rw [hbcomp, hb0]
  exact complex_rotation_preserves_orientation a

private lemma Complex.arg_pos_mul_I {r : ℝ} (hr : 0 < r) :
    Complex.arg ((r : ℂ) * Complex.I) = Real.pi / 2 := by
  rw [Complex.arg_eq_pi_div_two_iff]
  constructor <;> simp [hr]

private lemma complex_arg_rect1 {W H : ℝ} (hW : 0 < W) (hH : 0 < H) :
    Complex.arg (conj ((W : ℂ)) * ((H : ℂ) * Complex.I)) = Real.pi / 2 := by
  have hWH : 0 < W * H := mul_pos hW hH
  rw [show conj ((W : ℂ)) * ((H : ℂ) * Complex.I) = (W * H : ℂ) * Complex.I by
    apply Complex.ext <;> simp [mul_comm, mul_left_comm]]
  simpa [map_mul] using Complex.arg_pos_mul_I hWH

private lemma complex_arg_rect2 {W H : ℝ} (hW : 0 < W) (hH : 0 < H) :
    Complex.arg (conj (-(H : ℂ) * Complex.I) * (W : ℂ)) = Real.pi / 2 := by
  have hWH : 0 < W * H := mul_pos hW hH
  rw [show conj (-(H : ℂ) * Complex.I) * (W : ℂ) = (W * H : ℂ) * Complex.I by
    apply Complex.ext <;> simp [mul_comm, mul_left_comm]]
  simpa [map_mul] using Complex.arg_pos_mul_I hWH

private lemma complex_arg_rect3 {W H : ℝ} (hW : 0 < W) (hH : 0 < H) :
    Complex.arg (conj (-(W : ℂ)) * (-(H : ℂ) * Complex.I)) = Real.pi / 2 := by
  have hWH : 0 < W * H := mul_pos hW hH
  rw [show conj (-(W : ℂ)) * (-(H : ℂ) * Complex.I) = (W * H : ℂ) * Complex.I by
    apply Complex.ext <;> simp [mul_comm, mul_left_comm]]
  simpa [map_mul] using Complex.arg_pos_mul_I hWH

private lemma complex_arg_rect4 {W H : ℝ} (hW : 0 < W) (hH : 0 < H) :
    Complex.arg (conj ((H : ℂ) * Complex.I) * (-(W : ℂ))) = Real.pi / 2 := by
  have hWH : 0 < W * H := mul_pos hW hH
  rw [show conj ((H : ℂ) * Complex.I) * (-(W : ℂ)) = (W * H : ℂ) * Complex.I by
    apply Complex.ext <;> simp [mul_comm, mul_left_comm]]
  simpa [map_mul] using Complex.arg_pos_mul_I hWH

private lemma complex_extrema_area_le_quarter
    (γ : ℝ → ℂ)
    {txmin txmax tymin tymax : ℝ}
    (hxmin_mem : txmin ∈ Set.Icc (0 : ℝ) 1)
    (hxmax_mem : txmax ∈ Set.Icc (0 : ℝ) 1)
    (hymin_mem : tymin ∈ Set.Icc (0 : ℝ) 1)
    (hymax_mem : tymax ∈ Set.Icc (0 : ℝ) 1)
    (hxmin : ∀ t ∈ Set.Icc (0 : ℝ) 1, (γ txmin).re ≤ (γ t).re)
    (_hxmax : ∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).re ≤ (γ txmax).re)
    (hymin : ∀ t ∈ Set.Icc (0 : ℝ) 1, (γ tymin).im ≤ (γ t).im)
    (hymax : ∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).im ≤ (γ tymax).im)
    (hγ0 : γ 0 = 0) (hγ1im : (γ 1).im = 0)
    (hpart : ∀ {n : ℕ} {u : ℕ → ℝ}, Monotone u → (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) →
      (∑ i ∈ Finset.range n, dist (γ (u (i + 1))) (γ (u i))) ≤ 1) :
    ((γ txmax).re - (γ txmin).re) * ((γ tymax).im - (γ tymin).im) ≤ 1 / 4 := by
  obtain ⟨u, hu_mono, hu_mem, hu0, hu5, htxmin, htxmax, htymin, htymax⟩ :=
    exists_sorted_six_partition txmin txmax tymin tymax hxmin_mem hxmax_mem hymin_mem hymax_mem
  rcases htxmin with ⟨ixmin, hixmin_le, hixmin⟩
  rcases htxmax with ⟨ixmax, hixmax_le, hixmax⟩
  rcases htymin with ⟨iymin, hiymin_le, hiymin⟩
  rcases htymax with ⟨iymax, hiymax_le, hiymax⟩
  let xseq : ℕ → ℝ := fun i => (γ (u i)).re
  let yseq : ℕ → ℝ := fun i => (γ (u i)).im
  let X : ℝ := (γ txmax).re - (γ txmin).re
  let Y : ℝ := (γ tymax).im - (γ tymin).im
  let Sx : ℝ := ∑ k ∈ Finset.range 5, |xseq (k + 1) - xseq k|
  let Sy : ℝ := ∑ k ∈ Finset.range 5, |yseq (k + 1) - yseq k|
  have hxmin_le_xmax : (γ txmin).re ≤ (γ txmax).re := hxmin txmax hxmax_mem
  have hymin_le_ymax : (γ tymin).im ≤ (γ tymax).im := hymin tymax hymax_mem
  have hX_nonneg : 0 ≤ X := sub_nonneg.mpr hxmin_le_xmax
  have hY_nonneg : 0 ≤ Y := sub_nonneg.mpr hymin_le_ymax
  have hx_dist : dist (xseq ixmin) (xseq ixmax) = X := by
    rw [Real.dist_eq]
    have hxvals : xseq ixmin = (γ txmin).re ∧ xseq ixmax = (γ txmax).re := by
      constructor <;> simp [xseq, hixmin, hixmax]
    rw [hxvals.1, hxvals.2, abs_of_nonpos]
    · ring
    · linarith
  have hX_le_Sx : X ≤ Sx := by
    have h := dist_le_sum_abs_steps hixmin_le hixmax_le xseq
    simpa [Sx, hx_dist] using h
  have hy0 : yseq 0 = 0 := by
    simp [yseq, hu0, hγ0]
  have hy5 : yseq 5 = 0 := by
    simp [yseq, hu5, hγ1im]
  have hymin_nonpos : yseq iymin ≤ 0 := by
    have h := hymin 0 (by norm_num : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    simpa [yseq, hiymin, hγ0] using h
  have hymax_nonneg : 0 ≤ yseq iymax := by
    have h := hymax 0 (by norm_num : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    simpa [yseq, hiymax, hγ0] using h
  have hYeq : yseq iymax - yseq iymin = Y := by
    simp [yseq, hiymin, hiymax, Y]
  have htwoY_le_Sy : 2 * Y ≤ Sy := by
    have h := two_mul_range_le_sum_abs_steps_of_endpoints hiymin_le hiymax_le yseq
      hy0 hy5 hymin_nonpos hymax_nonneg
    simpa [Sy, hYeq] using h
  have hsum_abs_le :
      Sx + Sy ≤ Real.sqrt 2 *
        (∑ k ∈ Finset.range 5, dist (γ (u (k + 1))) (γ (u k))) := by
    calc
      Sx + Sy =
          ∑ k ∈ Finset.range 5,
            (|xseq (k + 1) - xseq k| + |yseq (k + 1) - yseq k|) := by
        simp [Sx, Sy, Finset.sum_add_distrib]
      _ ≤ ∑ k ∈ Finset.range 5, Real.sqrt 2 * dist (γ (u (k + 1))) (γ (u k)) := by
        refine Finset.sum_le_sum ?_
        intro k _hk
        have h := complex_l1_dist_le (γ (u (k + 1))) (γ (u k))
        simpa [xseq, yseq, Complex.sub_re, Complex.sub_im] using h
      _ = Real.sqrt 2 * (∑ k ∈ Finset.range 5, dist (γ (u (k + 1))) (γ (u k))) := by
        rw [Finset.mul_sum]
  have hsum_dist_le : (∑ k ∈ Finset.range 5, dist (γ (u (k + 1))) (γ (u k))) ≤ 1 :=
    hpart hu_mono hu_mem
  have hX_twoY_le_sqrt2 : X + 2 * Y ≤ Real.sqrt 2 := by
    calc
      X + 2 * Y ≤ Sx + Sy := add_le_add hX_le_Sx htwoY_le_Sy
      _ ≤ Real.sqrt 2 *
          (∑ k ∈ Finset.range 5, dist (γ (u (k + 1))) (γ (u k))) := hsum_abs_le
      _ ≤ Real.sqrt 2 * 1 := by
        exact mul_le_mul_of_nonneg_left hsum_dist_le (Real.sqrt_nonneg 2)
      _ = Real.sqrt 2 := by ring
  have hsq : (X + 2 * Y) ^ 2 ≤ 2 := by
    have hnon : 0 ≤ X + 2 * Y := by positivity
    have h := sq_le_sq₀ hnon (Real.sqrt_nonneg 2) |>.2 hX_twoY_le_sqrt2
    simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using h
  have hprod : X * Y ≤ 1 / 4 := by
    have hsq_nonneg : 0 ≤ (X - 2 * Y) ^ 2 := sq_nonneg _
    nlinarith
  simpa [X, Y] using hprod

private lemma exists_covering_rectangle_from_complex_bounds
    [Module.Oriented ℝ Plane (Fin 2)] [Fact (Module.finrank ℝ Plane = 2)]
    (Γ : ℝ → Plane) (L : Plane ≃ₗᵢ[ℝ] ℂ) (γ : ℝ → ℂ)
    (x0 y0 W H : ℝ)
    (hγ : ∀ t, γ t = L (Γ t - Γ 0))
    (hWpos : 0 < W) (hHpos : 0 < H)
    (hre_lower : ∀ t ∈ Set.Icc (0 : ℝ) 1, x0 ≤ (γ t).re)
    (hre_upper : ∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).re ≤ x0 + W)
    (him_lower : ∀ t ∈ Set.Icc (0 : ℝ) 1, y0 ≤ (γ t).im)
    (him_upper : ∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).im ≤ y0 + H)
    (hWH : W * H = 1 / 4)
    (hLorient : Orientation.map (Fin 2) L.toLinearEquiv
      (EuclideanGeometry.o : Orientation ℝ Plane (Fin 2)) = Complex.orientation) :
    ∃ (a b c d : Plane), Γ '' (Set.Icc 0 1) ⊆
      convexHull ℝ {a, b, c, d} ∧ dist a b * dist b c = 1/4 ∧
      letI π_div_2 := Real.Angle.coe <| π / 2
      (∡ a b c = π_div_2 ∧ ∡ b c d = π_div_2 ∧ ∡ c d a = π_div_2 ∧
        ∡ d a b = π_div_2) := by
  let zLL : ℂ := (x0 : ℂ) + (y0 : ℂ) * Complex.I
  let zLR : ℂ := (x0 + W : ℂ) + (y0 : ℂ) * Complex.I
  let zUL : ℂ := (x0 : ℂ) + (y0 + H : ℂ) * Complex.I
  let zUR : ℂ := (x0 + W : ℂ) + (y0 + H : ℂ) * Complex.I
  let F : ℂ →ᵃ[ℝ] Plane := AffineMap.mk' (fun z : ℂ => Γ 0 + L.symm z)
    L.symm.toLinearEquiv.toLinearMap 0 (by
      intro z
      simp [vsub_eq_sub, add_comm])
  let a : Plane := F zLR
  let b : Plane := F zLL
  let c : Plane := F zUL
  let d : Plane := F zUR
  refine ⟨a, b, c, d, ?_, ?_, ?_⟩
  · intro p hp
    rcases hp with ⟨t, ht, rfl⟩
    have hrect : γ t ∈ Complex.Rectangle zLL zUR := by
      rw [Complex.Rectangle, Complex.mem_reProdIm]
      constructor
      · rw [Set.uIcc_of_le]
        · exact ⟨by
              have hzLLre : zLL.re = x0 := by simp [zLL]
              rw [hzLLre]
              exact hre_lower t ht,
            by
              have : (γ t).re ≤ x0 + W := hre_upper t ht
              simpa [zLL, zUR] using this⟩
        · simp [zLL, zUR, hWpos.le]
      · rw [Set.uIcc_of_le]
        · exact ⟨by
              have hzLLim : zLL.im = y0 := by simp [zLL]
              rw [hzLLim]
              exact him_lower t ht,
            by
              have : (γ t).im ≤ y0 + H := him_upper t ht
              simpa [zLL, zUR] using this⟩
        · simp [zLL, zUR, hHpos.le]
    have hghull0 : γ t ∈ convexHull ℝ ({zLL, zUL, zLR, zUR} : Set ℂ) := by
      simpa [Complex.rectangle_eq_convexHull, zLL, zLR, zUL, zUR] using hrect
    have hpF : Γ t = F (γ t) := by
      simp [F, hγ t]
    have himg : F (γ t) ∈ F '' convexHull ℝ ({zLL, zUL, zLR, zUR} : Set ℂ) :=
      ⟨γ t, hghull0, rfl⟩
    rw [F.image_convexHull] at himg
    have hset : F '' ({zLL, zUL, zLR, zUR} : Set ℂ) = ({b, c, a, d} : Set Plane) := by
      ext q
      constructor
      · rintro ⟨z, hz, hFz⟩
        rw [← hFz]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
        rcases hz with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · intro hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact ⟨zLL, by
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
              exact Or.inl trivial, rfl⟩
        · exact ⟨zUL, by
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
              exact Or.inr (Or.inl trivial), rfl⟩
        · exact ⟨zLR, by
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
              exact Or.inr (Or.inr (Or.inl trivial)), rfl⟩
        · exact ⟨zUR, by
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
              exact Or.inr (Or.inr (Or.inr trivial)), rfl⟩
    have hgoal0 : F (γ t) ∈ convexHull ℝ ({b, c, a, d} : Set Plane) := by
      simpa [hset] using himg
    have hgoal : F (γ t) ∈ convexHull ℝ ({a, b, c, d} : Set Plane) :=
      convexHull_mono (by
        intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
        rcases hq with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr rfl))) hgoal0
    simpa [hpF] using hgoal
  · have hdab : dist a b = W := by
      have hdist : dist a b = dist zLR zLL := by
        simp [a, b, F, dist_eq_norm, ← map_sub]
      rw [hdist, dist_eq_norm]
      have hz : zLR - zLL = (W : ℂ) := by
        apply Complex.ext <;> simp [zLR, zLL]
      rw [hz]
      simp [Real.norm_eq_abs, abs_of_nonneg hWpos.le]
    have hdbc : dist b c = H := by
      have hdist : dist b c = dist zLL zUL := by
        simp [b, c, F, dist_eq_norm, ← map_sub]
      rw [hdist, dist_eq_norm]
      have hz : zLL - zUL = -(H : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [zLL, zUL]
      rw [hz]
      simp [Real.norm_eq_abs, abs_of_nonneg hHpos.le]
    rw [hdab, hdbc, hWH]
  · have angle1 : ∡ a b c = Real.Angle.coe (Real.pi / 2) := by
      change (EuclideanGeometry.o.oangle (a -ᵥ b) (c -ᵥ b)) =
        Real.Angle.coe (Real.pi / 2)
      rw [Orientation.oangle_map_complex (EuclideanGeometry.o : Orientation ℝ Plane (Fin 2)) L hLorient]
      have h1 : L (a -ᵥ b) = (W : ℂ) := by simp [a, b, F, zLR, zLL, vsub_eq_sub]
      have h2 : L (c -ᵥ b) = (H : ℂ) * Complex.I := by
        simp [c, b, F, zUL, zLL, vsub_eq_sub]
        ring_nf
      rw [h1, h2, complex_arg_rect1 hWpos hHpos]
    have angle2 : ∡ b c d = Real.Angle.coe (Real.pi / 2) := by
      change (EuclideanGeometry.o.oangle (b -ᵥ c) (d -ᵥ c)) =
        Real.Angle.coe (Real.pi / 2)
      rw [Orientation.oangle_map_complex (EuclideanGeometry.o : Orientation ℝ Plane (Fin 2)) L hLorient]
      have h1 : L (b -ᵥ c) = -(H : ℂ) * Complex.I := by
        simp [b, c, F, zLL, zUL, vsub_eq_sub]
        ring_nf
      have h2 : L (d -ᵥ c) = (W : ℂ) := by simp [d, c, F, zUR, zUL, vsub_eq_sub]
      rw [h1, h2, complex_arg_rect2 hWpos hHpos]
    have angle3 : ∡ c d a = Real.Angle.coe (Real.pi / 2) := by
      change (EuclideanGeometry.o.oangle (c -ᵥ d) (a -ᵥ d)) =
        Real.Angle.coe (Real.pi / 2)
      rw [Orientation.oangle_map_complex (EuclideanGeometry.o : Orientation ℝ Plane (Fin 2)) L hLorient]
      have h1 : L (c -ᵥ d) = -(W : ℂ) := by simp [c, d, F, zUL, zUR, vsub_eq_sub]
      have h2 : L (a -ᵥ d) = -(H : ℂ) * Complex.I := by
        simp [a, d, F, zLR, zUR, vsub_eq_sub]
        ring_nf
      rw [h1, h2, complex_arg_rect3 hWpos hHpos]
    have angle4 : ∡ d a b = Real.Angle.coe (Real.pi / 2) := by
      change (EuclideanGeometry.o.oangle (d -ᵥ a) (b -ᵥ a)) =
        Real.Angle.coe (Real.pi / 2)
      rw [Orientation.oangle_map_complex (EuclideanGeometry.o : Orientation ℝ Plane (Fin 2)) L hLorient]
      have h1 : L (d -ᵥ a) = (H : ℂ) * Complex.I := by
        simp [d, a, F, zUR, zLR, vsub_eq_sub]
        ring_nf
      have h2 : L (b -ᵥ a) = -(W : ℂ) := by simp [b, a, F, zLL, zLR, vsub_eq_sub]
      rw [h1, h2, complex_arg_rect4 hWpos hHpos]
    exact ⟨angle1, angle2, angle3, angle4⟩

set_option maxHeartbeats 800000

/--
$Γ$ is a plane curve of length 1. Show that we can find a closed rectangle of area 1/4 which covers $Γ$.
-/
theorem putnam_1969_b4
    (Γ : ℝ → EuclideanSpace ℝ (Fin 2))
    --Note: the problem doesn't say what regularity conditions we should impose on `Γ` - hopefully continuity is enough.
    (Γ_cts : ContinuousOn Γ (Set.Icc 0 1))
    (hΓ : eVariationOn Γ (Set.Icc 0 1) = 1) :
    letI : Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) := ⟨Module.Basis.orientation <| PiLp.basisFun 2 ℝ (Fin 2)⟩
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
    ∃ (a b c d : EuclideanSpace ℝ (Fin 2)), Γ '' (Set.Icc 0 1) ⊆
      convexHull ℝ {a, b, c, d} ∧ dist a b * dist b c = 1/4 ∧
      --`abcd` is a rectangle
      letI π_div_2 := Real.Angle.coe <| π / 2
      (∡ a b c = π_div_2 ∧ ∡ b c d = π_div_2 ∧ ∡ c d a = π_div_2 ∧ ∡ d a b = π_div_2) :=
by
  classical
  letI : Module.Oriented ℝ Plane (Fin 2) := ⟨Module.Basis.orientation <| PiLp.basisFun 2 ℝ (Fin 2)⟩
  letI : Fact (Module.finrank ℝ Plane = 2) := ⟨finrank_euclideanSpace_fin⟩
  let L0 : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let chord : ℂ := L0 (Γ 1 - Γ 0)
  let rot : Circle := if h : chord = 0 then 1 else unitConjDivNorm chord h
  let L : Plane ≃ₗᵢ[ℝ] ℂ := L0.trans (rotation rot)
  let γ : ℝ → ℂ := fun t => L (Γ t - Γ 0)
  have hdistγ (s t : ℝ) : dist (γ s) (γ t) = dist (Γ s) (Γ t) := by
    simp [γ, dist_eq_norm, ← map_sub]
  have hγ0 : γ 0 = 0 := by simp [γ]
  have hγ1 : γ 1 = (rot : ℂ) * chord := by
    simp [γ, L, chord]
  have hγ1im : (γ 1).im = 0 := by
    rw [hγ1]
    by_cases hch : chord = 0
    · simp [rot, hch]
    · simpa [rot, hch] using unitConjDivNorm_mul_im chord hch
  have hγ_cts : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := by
    fun_prop
  have hpart {n : ℕ} {u : ℕ → ℝ} (hu : Monotone u)
      (hus : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) :
      (∑ i ∈ Finset.range n, dist (γ (u (i + 1))) (γ (u i))) ≤ 1 := by
    calc
      (∑ i ∈ Finset.range n, dist (γ (u (i + 1))) (γ (u i))) =
          ∑ i ∈ Finset.range n, dist (Γ (u (i + 1))) (Γ (u i)) := by
        apply Finset.sum_congr rfl
        intro i _hi
        exact hdistγ (u (i + 1)) (u i)
      _ ≤ 1 := sum_dist_le_one_of_eVariation_eq_one Γ hΓ hu hus
  have hIcomp : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  have hIne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  have hre_cts : ContinuousOn (fun t => (γ t).re) (Set.Icc (0 : ℝ) 1) := by
    exact Complex.continuous_re.continuousOn.comp hγ_cts (by intro x hx; exact Set.mem_univ _)
  have him_cts : ContinuousOn (fun t => (γ t).im) (Set.Icc (0 : ℝ) 1) := by
    exact Complex.continuous_im.continuousOn.comp hγ_cts (by intro x hx; exact Set.mem_univ _)
  obtain ⟨txmin, hxmin_mem, hxmin_is⟩ := hIcomp.exists_isMinOn hIne hre_cts
  obtain ⟨txmax, hxmax_mem, hxmax_is⟩ := hIcomp.exists_isMaxOn hIne hre_cts
  obtain ⟨tymin, hymin_mem, hymin_is⟩ := hIcomp.exists_isMinOn hIne him_cts
  obtain ⟨tymax, hymax_mem, hymax_is⟩ := hIcomp.exists_isMaxOn hIne him_cts
  let x0 : ℝ := (γ txmin).re
  let x1 : ℝ := (γ txmax).re
  let y0 : ℝ := (γ tymin).im
  let y1 : ℝ := (γ tymax).im
  let X : ℝ := x1 - x0
  let Y : ℝ := y1 - y0
  have hxmin_pt : ∀ t ∈ Set.Icc (0 : ℝ) 1, (γ txmin).re ≤ (γ t).re :=
    isMinOn_iff.mp hxmin_is
  have hxmax_pt : ∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).re ≤ (γ txmax).re :=
    isMaxOn_iff.mp hxmax_is
  have hymin_pt : ∀ t ∈ Set.Icc (0 : ℝ) 1, (γ tymin).im ≤ (γ t).im :=
    isMinOn_iff.mp hymin_is
  have hymax_pt : ∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).im ≤ (γ tymax).im :=
    isMaxOn_iff.mp hymax_is
  have hareaXY : X * Y ≤ 1 / 4 := by
    simpa [X, Y, x0, x1, y0, y1] using
      complex_extrema_area_le_quarter γ hxmin_mem hxmax_mem hymin_mem hymax_mem
        hxmin_pt hxmax_pt hymin_pt hymax_pt hγ0 hγ1im (by
          intro n u hu hus
          exact hpart hu hus)
  have hxmin_le_xmax : x0 ≤ x1 := by
    simpa [x0, x1] using hxmin_pt txmax hxmax_mem
  have hymin_le_ymax : y0 ≤ y1 := by
    simpa [y0, y1] using hymin_pt tymax hymax_mem
  have hX_nonneg : 0 ≤ X := sub_nonneg.mpr hxmin_le_xmax
  have hY_nonneg : 0 ≤ Y := sub_nonneg.mpr hymin_le_ymax
  have hX_le_one : X ≤ 1 := by
    have hdist_one := dist_le_one_of_eVariation_eq_one Γ hΓ hxmax_mem hxmin_mem
    have hcoord : X ≤ dist (γ txmax) (γ txmin) := by
      have habs : |(γ txmax - γ txmin).re| ≤ ‖γ txmax - γ txmin‖ :=
        Complex.abs_re_le_norm _
      have hXabs : X = |(γ txmax - γ txmin).re| := by
        have hxle' : (γ txmin).re ≤ (γ txmax).re := by
          simpa [x0, x1] using hxmin_le_xmax
        rw [Complex.sub_re, abs_of_nonneg (sub_nonneg.mpr hxle')]
      simpa [hXabs, dist_eq_norm] using habs
    exact hcoord.trans (by simpa [hdistγ] using hdist_one)
  have hγ_def : ∀ t, γ t = L (Γ t - Γ 0) := by
    intro t
    rfl
  have hLorient := plane_to_complex_rotation_preserves_orientation rot
  have hcover {W H : ℝ} (hWpos : 0 < W) (hHpos : 0 < H)
      (hWgeX : X ≤ W) (hHgeY : Y ≤ H) (hWH : W * H = 1 / 4) :
      ∃ (a b c d : Plane), Γ '' (Set.Icc 0 1) ⊆
        convexHull ℝ {a, b, c, d} ∧ dist a b * dist b c = 1/4 ∧
        letI π_div_2 := Real.Angle.coe <| π / 2
        (∡ a b c = π_div_2 ∧ ∡ b c d = π_div_2 ∧ ∡ c d a = π_div_2 ∧
          ∡ d a b = π_div_2) := by
    refine exists_covering_rectangle_from_complex_bounds Γ L γ x0 y0 W H hγ_def
      hWpos hHpos ?_ ?_ ?_ ?_ hWH hLorient
    · intro t ht
      simpa [x0] using hxmin_pt t ht
    · intro t ht
      have htmax := hxmax_pt t ht
      calc
        (γ t).re ≤ x1 := by simpa [x1] using htmax
        _ = x0 + X := by simp [X, x0, x1]
        _ ≤ x0 + W := by linarith
    · intro t ht
      simpa [y0] using hymin_pt t ht
    · intro t ht
      have htmax := hymax_pt t ht
      calc
        (γ t).im ≤ y1 := by simpa [y1] using htmax
        _ = y0 + Y := by simp [Y, y0, y1]
        _ ≤ y0 + H := by linarith
  by_cases hYzero : Y = 0
  · let W : ℝ := 1
    let H : ℝ := 1 / 4
    have hWpos : 0 < W := by norm_num [W]
    have hHpos : 0 < H := by norm_num [H]
    have hWgeX : X ≤ W := by simpa [W] using hX_le_one
    have hHgeY : Y ≤ H := by simp [hYzero, H]
    have hWH : W * H = 1 / 4 := by norm_num [W, H]
    exact hcover hWpos hHpos hWgeX hHgeY hWH
  · have hYpos : 0 < Y := lt_of_le_of_ne hY_nonneg (Ne.symm hYzero)
    let H : ℝ := Y
    let W : ℝ := 1 / (4 * Y)
    have hHpos : 0 < H := by simpa [H] using hYpos
    have hWpos : 0 < W := by positivity
    have hHgeY : Y ≤ H := by simp [H]
    have hWgeX : X ≤ W := by
      change X ≤ 1 / (4 * Y)
      rw [le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hYpos)]
      nlinarith
    have hWH : W * H = 1 / 4 := by
      change (1 / (4 * Y)) * Y = 1 / 4
      field_simp [hYpos.ne']
    exact hcover hWpos hHpos hWgeX hHgeY hWH
