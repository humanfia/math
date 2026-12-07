import Mathlib

open Metric Filter Topology Set Nat

private abbrev Putnam2008B3.E4 := EuclideanSpace ℝ (Fin 4)
private abbrev Putnam2008B3.E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def Putnam2008B3.diagMap :
    Putnam2008B3.E2 →ₗ[ℝ] Putnam2008B3.E4 where
  toFun x := WithLp.toLp 2 (fun i : Fin 4 => if i.val % 2 = 0 then x 0 else x 1)
  map_add' x y := by
    ext i
    by_cases h : i.val % 2 = 0 <;> simp [h]
  map_smul' a x := by
    ext i
    by_cases h : i.val % 2 = 0 <;> simp [h]

private lemma Putnam2008B3.diagMap_apply (x : Putnam2008B3.E2) (i : Fin 4) :
    Putnam2008B3.diagMap x i = if i.val % 2 = 0 then x 0 else x 1 := rfl

private lemma Putnam2008B3.diagMap_inj : Function.Injective Putnam2008B3.diagMap := by
  intro x y hxy
  ext j
  fin_cases j
  · have h0 := congr_arg (fun z : Putnam2008B3.E4 => z (0 : Fin 4)) hxy
    simpa [Putnam2008B3.diagMap_apply] using h0
  · have h1 := congr_arg (fun z : Putnam2008B3.E4 => z (1 : Fin 4)) hxy
    simpa [Putnam2008B3.diagMap_apply] using h1

private lemma Putnam2008B3.diagMap_range_finrank :
    Module.finrank ℝ (LinearMap.range Putnam2008B3.diagMap) = 2 := by
  rw [LinearMap.finrank_range_of_inj Putnam2008B3.diagMap_inj]
  simp [Putnam2008B3.E2]

private lemma Putnam2008B3.diagMap_norm_sq (x : Putnam2008B3.E2) :
    ‖Putnam2008B3.diagMap x‖ ^ 2 = 2 * ((x 0)^2 + (x 1)^2) := by
  rw [EuclideanSpace.norm_sq_eq]
  rw [Fin.sum_univ_four]
  simp [Putnam2008B3.diagMap_apply]
  ring

private lemma Putnam2008B3.sqrt_two_div_two_sq :
    (Real.sqrt 2 / 2 : ℝ)^2 = 1 / 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma Putnam2008B3.orthonormal_basis_vector_sum_sq
    {L : Submodule ℝ Putnam2008B3.E4} (b : OrthonormalBasis (Fin 2) ℝ L)
    (j : Fin 2) :
    (∑ i : Fin 4, ((b j : Putnam2008B3.E4) i)^2) = 1 := by
  calc
    (∑ i : Fin 4, ((b j : Putnam2008B3.E4) i)^2)
        = ∑ i : Fin 4, ‖((b j : Putnam2008B3.E4) i)‖ ^ 2 := by
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [Real.norm_eq_abs, sq_abs]
    _ = ‖(b j : Putnam2008B3.E4)‖ ^ 2 :=
          (EuclideanSpace.norm_sq_eq _).symm
    _ = ‖(b j : L)‖ ^ 2 := rfl
    _ = 1 := by rw [b.norm_eq_one]; norm_num

private lemma Putnam2008B3.exists_large_coord_of_orthonormal_pair
    {L : Submodule ℝ Putnam2008B3.E4} (b : OrthonormalBasis (Fin 2) ℝ L) :
    ∃ i : Fin 4,
      (1 / 2 : ℝ) ≤ ((b (0 : Fin 2) : Putnam2008B3.E4) i)^2 +
        ((b (1 : Fin 2) : Putnam2008B3.E4) i)^2 := by
  have hsum0 := Putnam2008B3.orthonormal_basis_vector_sum_sq b (0 : Fin 2)
  have hsum1 := Putnam2008B3.orthonormal_basis_vector_sum_sq b (1 : Fin 2)
  have hsum : (∑ i : Fin 4,
      (((b (0 : Fin 2) : Putnam2008B3.E4) i)^2 +
        ((b (1 : Fin 2) : Putnam2008B3.E4) i)^2)) = 2 := by
    rw [Finset.sum_add_distrib, hsum0, hsum1]
    norm_num
  by_contra h
  push_neg at h
  have hlt : (∑ i : Fin 4,
      (((b (0 : Fin 2) : Putnam2008B3.E4) i)^2 +
        ((b (1 : Fin 2) : Putnam2008B3.E4) i)^2)) < ∑ _i : Fin 4, (1 / 2 : ℝ) := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact Finset.univ_nonempty
    · intro i hi
      exact h i
  simp at hlt
  linarith

private lemma Putnam2008B3.orthonormal_pair_coord_vector_norm_sq
    {L : Submodule ℝ Putnam2008B3.E4} (b : OrthonormalBasis (Fin 2) ℝ L) (i : Fin 4) :
    let a : ℝ := ((b (0 : Fin 2) : Putnam2008B3.E4) i)
    let d : ℝ := ((b (1 : Fin 2) : Putnam2008B3.E4) i)
    ‖(a • b (0 : Fin 2) + d • b (1 : Fin 2) : L)‖ ^ 2 = a^2 + d^2 := by
  intro a d
  have hsum := b.sum_sq_inner_right (a • b (0 : Fin 2) + d • b (1 : Fin 2) : L)
  rw [Fin.sum_univ_two] at hsum
  rw [← hsum]
  have h0 : ‖((b (0 : Fin 2) : L) : Putnam2008B3.E4)‖ = 1 := by
    exact b.orthonormal.1 0
  have h1 : ‖((b (1 : Fin 2) : L) : Putnam2008B3.E4)‖ = 1 := by
    exact b.orthonormal.1 1
  have h01 : inner ℝ ((b (0 : Fin 2) : L) : Putnam2008B3.E4) ((b (1 : Fin 2) : L) : Putnam2008B3.E4) = 0 := by
    exact b.orthonormal.2 (show (0 : Fin 2) ≠ 1 by decide)
  have h10 : inner ℝ ((b (1 : Fin 2) : L) : Putnam2008B3.E4) ((b (0 : Fin 2) : L) : Putnam2008B3.E4) = 0 := by
    exact b.orthonormal.2 (show (1 : Fin 2) ≠ 0 by decide)
  congr 1
  · simp [inner_add_right, inner_smul_right, h0, h01]
  · simp [inner_add_right, inner_smul_right, h1, h10]

private lemma Putnam2008B3.orthonormal_pair_coord_vector_apply
    {L : Submodule ℝ Putnam2008B3.E4} (b : OrthonormalBasis (Fin 2) ℝ L) (i : Fin 4) :
    let a : ℝ := ((b (0 : Fin 2) : Putnam2008B3.E4) i)
    let d : ℝ := ((b (1 : Fin 2) : Putnam2008B3.E4) i)
    ((a • b (0 : Fin 2) + d • b (1 : Fin 2) : L) : Putnam2008B3.E4) i =
      a^2 + d^2 := by
  intro a d
  simp [a, d, pow_two]

private lemma Putnam2008B3.sqrt_half_eq_sqrt_two_div_two :
    Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 / 2 := by
  rw [← sq_eq_sq₀ (Real.sqrt_nonneg _) (div_nonneg (Real.sqrt_nonneg _) (by norm_num))]
  rw [Real.sq_sqrt (by norm_num), div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma Putnam2008B3.radius_le_of_mul_sqrt_le_half {r q : ℝ}
    (hr : 0 ≤ r) (hq : (1 / 2 : ℝ) ≤ q) (h : r * Real.sqrt q ≤ 1 / 2) :
    r ≤ Real.sqrt 2 / 2 := by
  have hsqrt : Real.sqrt (1 / 2 : ℝ) ≤ Real.sqrt q := Real.sqrt_le_sqrt hq
  have hhalf : r * Real.sqrt (1 / 2 : ℝ) ≤ 1 / 2 := by
    exact (mul_le_mul_of_nonneg_left hsqrt hr).trans h
  rw [Putnam2008B3.sqrt_half_eq_sqrt_two_div_two] at hhalf
  have hs2sq : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith

private lemma Putnam2008B3.diagonal_circle_subset_hypercube
    {H : Set Putnam2008B3.E4}
    (H_def : H = {P : Putnam2008B3.E4 | ∀ i : Fin 4, |P i| ≤ 1 / 2}) :
    sphere (0 : Putnam2008B3.E4) (Real.sqrt 2 / 2) ∩
      AffineSubspace.mk' (0 : Putnam2008B3.E4) (LinearMap.range Putnam2008B3.diagMap) ⊆ H := by
  intro P hP
  rcases hP with ⟨hPsphere, hPA⟩
  rw [H_def]
  intro i
  have hp_range : P ∈ LinearMap.range Putnam2008B3.diagMap := by
    simpa using (AffineSubspace.mem_mk'.mp hPA)
  rcases hp_range with ⟨x, rfl⟩
  have hnorm : ‖Putnam2008B3.diagMap x‖ = Real.sqrt 2 / 2 := by
    simpa [Metric.mem_sphere, dist_eq_norm] using hPsphere
  have hnormsq : ‖Putnam2008B3.diagMap x‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [hnorm, Putnam2008B3.sqrt_two_div_two_sq]
  have hsum : (x 0)^2 + (x 1)^2 = (1 / 4 : ℝ) := by
    have hdiag := Putnam2008B3.diagMap_norm_sq x
    nlinarith
  have hx0 : (x 0)^2 ≤ (1 / 2 : ℝ)^2 := by
    nlinarith [sq_nonneg (x 1)]
  have hx1 : (x 1)^2 ≤ (1 / 2 : ℝ)^2 := by
    nlinarith [sq_nonneg (x 0)]
  fin_cases i <;> simp [Putnam2008B3.diagMap_apply]
  · simpa [one_div] using abs_le_of_sq_le_sq hx0 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  · simpa [one_div] using abs_le_of_sq_le_sq hx1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  · simpa [one_div] using abs_le_of_sq_le_sq hx0 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  · simpa [one_div] using abs_le_of_sq_le_sq hx1 (by norm_num : (0 : ℝ) ≤ 1 / 2)

private lemma Putnam2008B3.radius_bound_of_sphere_subset_hypercube
    {H : Set Putnam2008B3.E4}
    (H_def : H = {P : Putnam2008B3.E4 | ∀ i : Fin 4, |P i| ≤ 1 / 2})
    {A : AffineSubspace ℝ Putnam2008B3.E4} {C : Putnam2008B3.E4} {r : ℝ}
    (hC : C ∈ A)
    (hdim : Module.finrank ℝ A.direction = 2)
    (hsub : sphere C r ∩ A ⊆ H) :
    r ≤ Real.sqrt 2 / 2 := by
  by_cases hr : 0 ≤ r
  · let b : OrthonormalBasis (Fin 2) ℝ A.direction :=
      (stdOrthonormalBasis ℝ A.direction).reindex (finCongr hdim)
    rcases Putnam2008B3.exists_large_coord_of_orthonormal_pair b with ⟨i, hi⟩
    let a : ℝ := ((b (0 : Fin 2) : Putnam2008B3.E4) i)
    let d : ℝ := ((b (1 : Fin 2) : Putnam2008B3.E4) i)
    let q : ℝ := a^2 + d^2
    let w : A.direction := a • b (0 : Fin 2) + d • b (1 : Fin 2)
    have hq_ge : (1 / 2 : ℝ) ≤ q := by simpa [q, a, d] using hi
    have hq_nonneg : 0 ≤ q := le_trans (by norm_num) hq_ge
    have hq_pos : 0 < q := by linarith
    have hw_norm_sq : ‖w‖ ^ 2 = q := by
      simpa [w, q, a, d] using Putnam2008B3.orthonormal_pair_coord_vector_norm_sq b i
    have hw_norm : ‖(w : Putnam2008B3.E4)‖ = Real.sqrt q := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg q), Real.sq_sqrt hq_nonneg]
      exact hw_norm_sq
    have hw_coord : (w : Putnam2008B3.E4) i = q := by
      simpa [w, q, a, d] using Putnam2008B3.orthonormal_pair_coord_vector_apply b i
    have hsqrtq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
    have hsqrtq_ne : Real.sqrt q ≠ 0 := hsqrtq_pos.ne'
    let s : ℝ := r / Real.sqrt q
    let v : Putnam2008B3.E4 := s • (w : Putnam2008B3.E4)
    have hv_mem : v ∈ A.direction := by
      dsimp [v, s]
      exact A.direction.smul_mem _ w.2
    have hnegv_mem : -v ∈ A.direction := A.direction.neg_mem hv_mem
    have hplusA : v +ᵥ C ∈ A := AffineSubspace.vadd_mem_of_mem_direction hv_mem hC
    have hminusA : (-v) +ᵥ C ∈ A := AffineSubspace.vadd_mem_of_mem_direction hnegv_mem hC
    have hv_norm : ‖v‖ = r := by
      dsimp [v, s]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr hsqrtq_pos.le), hw_norm]
      field_simp [hsqrtq_ne]
    have hplus_sphere : v +ᵥ C ∈ sphere C r := by
      rw [mem_sphere, dist_vadd_left, hv_norm]
    have hminus_sphere : (-v) +ᵥ C ∈ sphere C r := by
      rw [mem_sphere, dist_vadd_left, norm_neg, hv_norm]
    have hplusH : v +ᵥ C ∈ H := hsub ⟨hplus_sphere, hplusA⟩
    have hminusH : (-v) +ᵥ C ∈ H := hsub ⟨hminus_sphere, hminusA⟩
    rw [H_def] at hplusH hminusH
    have hplus_abs : |(v +ᵥ C) i| ≤ (1 / 2 : ℝ) := hplusH i
    have hminus_abs : |((-v) +ᵥ C) i| ≤ (1 / 2 : ℝ) := hminusH i
    have hv_coord : v i = r * Real.sqrt q := by
      dsimp [v, s]
      rw [hw_coord]
      field_simp [hsqrtq_ne]
      rw [Real.sq_sqrt hq_nonneg]
    have hplus_upper : v i + C i ≤ (1 / 2 : ℝ) := by
      have h := (abs_le.mp hplus_abs).2
      simpa using h
    have hminus_lower : -(1 / 2 : ℝ) ≤ -v i + C i := by
      have h := (abs_le.mp hminus_abs).1
      simpa using h
    have hmul : r * Real.sqrt q ≤ (1 / 2 : ℝ) := by
      nlinarith
    exact Putnam2008B3.radius_le_of_mul_sqrt_le_half hr hq_ge hmul
  · have hrlt : r < 0 := lt_of_not_ge hr
    have hsol_nonneg : 0 ≤ Real.sqrt 2 / 2 := by positivity
    linarith

noncomputable abbrev putnam_2008_b3_solution : ℝ := Real.sqrt 2 / 2
-- Real.sqrt 2 / 2
/--
What is the largest possible radius of a circle contained in a $4$-dimensional hypercube of side length $1$?
-/
theorem putnam_2008_b3
    (H : Set (EuclideanSpace ℝ (Fin 4)))
    (H_def : H = {P : EuclideanSpace ℝ (Fin 4) | ∀ i : Fin 4, |P i| ≤ 1 / 2})
    (contains : ℝ → Prop)
    (contains_def : ∀ r, contains r ↔
      ∃ᵉ (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 4))) (C ∈ A),
        Module.finrank ℝ A.direction = 2 ∧
        sphere C r ∩ A ⊆ H) :
    IsGreatest {r | contains r} putnam_2008_b3_solution :=
by
  constructor
  · change contains putnam_2008_b3_solution
    rw [contains_def]
    let A : AffineSubspace ℝ Putnam2008B3.E4 :=
      AffineSubspace.mk' (0 : Putnam2008B3.E4) (LinearMap.range Putnam2008B3.diagMap)
    refine ⟨A, 0, ?_, ?_, ?_⟩
    · exact AffineSubspace.self_mem_mk' _ _
    · dsimp [A]
      rw [AffineSubspace.direction_mk']
      exact Putnam2008B3.diagMap_range_finrank
    · dsimp [A]
      exact Putnam2008B3.diagonal_circle_subset_hypercube H_def
  · intro r hr
    change contains r at hr
    rw [contains_def] at hr
    rcases hr with ⟨A, C, hC, hdim, hsub⟩
    exact Putnam2008B3.radius_bound_of_sphere_subset_hypercube H_def hC hdim hsub
