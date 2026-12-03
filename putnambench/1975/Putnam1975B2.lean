import Mathlib

open Polynomial Real Complex Matrix Filter Topology
open MeasureTheory
open scoped BigOperators

private def putnam_1975_b2_cube (R : ℝ) : Set (Fin 3 → ℝ) :=
  Set.Icc (fun _ => -R) (fun _ => R)

private def putnam_1975_b2_coordMatrix
    (k : Fin 3) (normal : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => if i = k then normal j else if i = j then 1 else 0

private def putnam_1975_b2_coordBox
    (k : Fin 3) (offset thickness R : ℝ) : Set (Fin 3 → ℝ) :=
  Set.pi Set.univ fun j =>
    if j = k then Set.Ioo offset (offset + thickness) else Set.Icc (-R) R

private lemma putnam_1975_b2_coordMatrix_det
    (k : Fin 3) (normal : Fin 3 → ℝ) :
    Matrix.det (putnam_1975_b2_coordMatrix k normal) = normal k := by
  fin_cases k <;> simp [putnam_1975_b2_coordMatrix, Matrix.det_fin_three]

private lemma putnam_1975_b2_coordMatrix_apply
    (k j : Fin 3) (normal x : Fin 3 → ℝ) :
    (Matrix.toLin' (putnam_1975_b2_coordMatrix k normal) x) j =
      if j = k then normal ⬝ᵥ x else x j := by
  fin_cases k <;> fin_cases j <;>
    simp [putnam_1975_b2_coordMatrix, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

private lemma putnam_1975_b2_coordBox_volume
    (k : Fin 3) (offset thickness R : ℝ)
    (hthickness : 0 ≤ thickness) (hR : 0 ≤ R) :
    volume (putnam_1975_b2_coordBox k offset thickness R) =
      ENNReal.ofReal ((R + R) * (R + R) * thickness) := by
  fin_cases k <;>
    simp [putnam_1975_b2_coordBox, MeasureTheory.volume_pi_pi, Fin.prod_univ_three]
  all_goals
    repeat rw [← ENNReal.ofReal_mul (by positivity)]
    try congr 1
    try ring

private lemma putnam_1975_b2_cube_volume (R : ℝ) (hR : 0 ≤ R) :
    volume (putnam_1975_b2_cube R) =
      ENNReal.ofReal (((R + R) * (R + R)) * (R + R)) := by
  simp [putnam_1975_b2_cube, Real.volume_Icc_pi]
  have hRR : 0 ≤ R + R := by positivity
  rw [← ENNReal.ofReal_pow hRR 3]
  congr 1
  ring

private lemma putnam_1975_b2_exists_large_coord
    (normal : Fin 3 → ℝ) (hnormal : ‖normal‖ = 1) :
    ∃ k : Fin 3, 1 ≤ |normal k| := by
  by_contra h
  push_neg at h
  have hall : ∀ k : Fin 3, ‖normal k‖ < (1 : ℝ) := by
    intro k
    simpa [Real.norm_eq_abs] using h k
  have hnormlt : ‖normal‖ < (1 : ℝ) :=
    (pi_norm_lt_iff (show (0 : ℝ) < 1 by norm_num)).2 hall
  rw [hnormal] at hnormlt
  norm_num at hnormlt

private lemma putnam_1975_b2_slab_piece_volume
    (normal : Fin 3 → ℝ) (offset thickness R : ℝ)
    (hnormal : ‖normal‖ = 1) (hthickness : 0 < thickness) (hR : 0 ≤ R) :
    volume (putnam_1975_b2_cube R ∩
      {x : Fin 3 → ℝ | offset < normal ⬝ᵥ x ∧ normal ⬝ᵥ x < offset + thickness}) ≤
      ENNReal.ofReal (((R + R) * (R + R)) * thickness) := by
  classical
  obtain ⟨k, hk⟩ := putnam_1975_b2_exists_large_coord normal hnormal
  let L : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ :=
    Matrix.toLin' (putnam_1975_b2_coordMatrix k normal)
  let B : Set (Fin 3 → ℝ) := putnam_1975_b2_coordBox k offset thickness R
  have hsubset :
      putnam_1975_b2_cube R ∩
          {x : Fin 3 → ℝ | offset < normal ⬝ᵥ x ∧ normal ⬝ᵥ x < offset + thickness}
        ⊆ L ⁻¹' B := by
    intro x hx
    rw [Set.mem_preimage]
    change L x ∈ putnam_1975_b2_coordBox k offset thickness R
    rw [putnam_1975_b2_coordBox, Set.mem_pi]
    intro j _
    by_cases hj : j = k
    · simpa [L, putnam_1975_b2_coordMatrix_apply, hj] using hx.2
    · have hxj : x j ∈ Set.Icc (-R) R := by
        exact ⟨hx.1.1 j, hx.1.2 j⟩
      simpa [L, putnam_1975_b2_coordMatrix_apply, hj] using hxj
  have hdet_eq : LinearMap.det L = normal k := by
    simpa [L, LinearMap.det_toLin'] using putnam_1975_b2_coordMatrix_det k normal
  have hdet_ne : LinearMap.det L ≠ 0 := by
    rw [hdet_eq]
    exact abs_pos.mp (zero_lt_one.trans_le hk)
  have hfactor_real : |(LinearMap.det L)⁻¹| ≤ (1 : ℝ) := by
    rw [hdet_eq, abs_inv]
    exact inv_le_one_of_one_le₀ hk
  have hfactor : ENNReal.ofReal |(LinearMap.det L)⁻¹| ≤ (1 : ENNReal) :=
    ENNReal.ofReal_le_one.mpr hfactor_real
  calc
    volume (putnam_1975_b2_cube R ∩
        {x : Fin 3 → ℝ | offset < normal ⬝ᵥ x ∧ normal ⬝ᵥ x < offset + thickness})
        ≤ volume (L ⁻¹' B) := measure_mono hsubset
    _ = ENNReal.ofReal |(LinearMap.det L)⁻¹| * volume B := by
      exact Measure.addHaar_preimage_linearMap volume hdet_ne B
    _ ≤ volume B := mul_le_of_le_one_left (zero_le _) hfactor
    _ = ENNReal.ofReal (((R + R) * (R + R)) * thickness) := by
      exact putnam_1975_b2_coordBox_volume k offset thickness R hthickness.le hR

/--
In three-dimensional Euclidean space, define a \emph{slab} to be the open set of points lying between two parallel planes. The distance between the planes is called the \emph{thickness} of the slab. Given an infinite sequence $S_1, S_2, \dots$ of slabs of thicknesses $d_1, d_2, \dots,$ respectively, such that $\Sigma_{i=1}^{\infty} d_i$ converges, prove that there is some point in the space which is not contained in any of the slabs.
-/
theorem putnam_1975_b2
(slab : (Fin 3 → ℝ) → ℝ → ℝ → Set (Fin 3 → ℝ))
(hslab : slab = fun normal offset thickness => {x : Fin 3 → ℝ | offset < normal ⬝ᵥ x ∧ normal ⬝ᵥ x < offset + thickness})
(normals : ℕ → (Fin 3 → ℝ))
(offsets : ℕ → ℝ)
(thicknesses : ℕ → ℝ)
(hnormalsunit : ∀ i : ℕ, ‖normals i‖ = 1)
(hthicknessespos : ∀ i : ℕ, thicknesses i > 0)
(hthicknessesconv : ∃ C : ℝ, Tendsto (fun i : ℕ => ∑ j ∈ Finset.range i, thicknesses j) atTop (𝓝 C))
: Set.univ ≠ ⋃ i : ℕ, slab (normals i) (offsets i) (thicknesses i) :=
by
  classical
  intro hcover
  rcases hthicknessesconv with ⟨C, hC⟩
  have hthicknessesnonneg : ∀ i : ℕ, 0 ≤ thicknesses i := fun i => (hthicknessespos i).le
  have hthicknessesHasSum : HasSum thicknesses C :=
    (hasSum_iff_tendsto_nat_of_nonneg hthicknessesnonneg C).mpr hC
  have hthicknessesSummable : Summable thicknesses := hthicknessesHasSum.summable
  let T : ℝ := ∑' i : ℕ, thicknesses i
  have hTnonneg : 0 ≤ T := by
    dsimp [T]
    exact tsum_nonneg hthicknessesnonneg
  let R : ℝ := T + 1
  have hRpos : 0 < R := by
    dsimp [R]
    linarith
  let A : ℝ := (R + R) * (R + R)
  have hApos : 0 < A := by
    dsimp [A]
    nlinarith
  have hpiece :
      ∀ i : ℕ,
        volume (putnam_1975_b2_cube R ∩
          slab (normals i) (offsets i) (thicknesses i)) ≤
          ENNReal.ofReal (A * thicknesses i) := by
    intro i
    rw [hslab]
    simpa [A, mul_assoc] using
      putnam_1975_b2_slab_piece_volume (normals i) (offsets i) (thicknesses i) R
        (hnormalsunit i) (hthicknessespos i) hRpos.le
  have hcube_subset :
      putnam_1975_b2_cube R ⊆
        ⋃ i : ℕ, putnam_1975_b2_cube R ∩
          slab (normals i) (offsets i) (thicknesses i) := by
    intro x hx
    have hxU : x ∈ ⋃ i : ℕ, slab (normals i) (offsets i) (thicknesses i) := by
      simpa [hcover] using (Set.mem_univ x)
    rcases Set.mem_iUnion.mp hxU with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, ⟨hx, hi⟩⟩
  have hsum_bound :
      (∑' i : ℕ,
        ENNReal.ofReal (A * thicknesses i)) = ENNReal.ofReal (A * T) := by
    have hAnonnegs : ∀ i : ℕ, 0 ≤ A * thicknesses i :=
      fun i => mul_nonneg hApos.le (hthicknessesnonneg i)
    have hAsummable : Summable fun i : ℕ => A * thicknesses i :=
      hthicknessesSummable.mul_left A
    rw [← ENNReal.ofReal_tsum_of_nonneg hAnonnegs hAsummable]
    congr 1
    dsimp [T]
    exact hthicknessesSummable.tsum_mul_left A
  have hcube_le :
      volume (putnam_1975_b2_cube R) ≤ ENNReal.ofReal (A * T) := by
    calc
      volume (putnam_1975_b2_cube R)
          ≤ volume (⋃ i : ℕ, putnam_1975_b2_cube R ∩
              slab (normals i) (offsets i) (thicknesses i)) := measure_mono hcube_subset
      _ ≤ ∑' i : ℕ,
              volume (putnam_1975_b2_cube R ∩
                slab (normals i) (offsets i) (thicknesses i)) :=
            measure_iUnion_le (μ := volume) fun i : ℕ =>
              putnam_1975_b2_cube R ∩ slab (normals i) (offsets i) (thicknesses i)
      _ ≤ ∑' i : ℕ, ENNReal.ofReal (A * thicknesses i) :=
            ENNReal.tsum_le_tsum hpiece
      _ = ENNReal.ofReal (A * T) := hsum_bound
  have hcube_vol := putnam_1975_b2_cube_volume R hRpos.le
  have hENN :
      ENNReal.ofReal (A * (R + R)) ≤ ENNReal.ofReal (A * T) := by
    rw [← hcube_vol]
    simpa [A, mul_assoc] using hcube_le
  have hATnonneg : 0 ≤ A * T := mul_nonneg hApos.le hTnonneg
  have hreal : A * (R + R) ≤ A * T :=
    (ENNReal.ofReal_le_ofReal_iff hATnonneg).1 hENN
  have hRdef : R = T + 1 := rfl
  nlinarith
