import Mathlib

lemma putnam_2023_a4_int_pair_range (a b : ℝ) :
    Set.range (fun p : ℤ × ℤ => (p.1 : ℝ) * a + (p.2 : ℝ) * b) =
      (AddSubgroup.closure ({a, b} : Set ℝ) : Set ℝ) := by
  ext x
  constructor
  · rintro ⟨⟨m, n⟩, rfl⟩
    rw [← Submodule.span_int_eq_addSubgroupClosure]
    change (m : ℝ) * a + (n : ℝ) * b ∈ Submodule.span ℤ ({a, b} : Set ℝ)
    rw [Submodule.mem_span_pair]
    refine ⟨m, n, ?_⟩
    simp [zsmul_eq_mul]
  · intro hx
    rw [← Submodule.span_int_eq_addSubgroupClosure] at hx
    change x ∈ Submodule.span ℤ ({a, b} : Set ℝ) at hx
    rw [Submodule.mem_span_pair] at hx
    rcases hx with ⟨m, n, hmn⟩
    refine ⟨(m, n), ?_⟩
    simpa [zsmul_eq_mul] using hmn

lemma putnam_2023_a4_denseRange_int_pair_golden :
    DenseRange (fun p : ℤ × ℤ => (p.1 : ℝ) + (p.2 : ℝ) * Real.goldenRatio) := by
  have h :
      DenseRange
        (fun p : ℤ × ℤ => (p.1 : ℝ) * 1 + (p.2 : ℝ) * Real.goldenRatio) := by
    rw [DenseRange, putnam_2023_a4_int_pair_range (1 : ℝ) Real.goldenRatio]
    exact dense_addSubgroupClosure_pair_iff.mpr
      (by simpa [one_div] using Real.goldenRatio_irrational.inv)
  simpa using h

lemma putnam_2023_a4_denseRange_scaled_coords :
    DenseRange (fun p : Fin 3 → ℤ × ℤ =>
      fun j : Fin 3 => (2 / Real.sqrt (1 + Real.goldenRatio ^ 2)) *
        ((p j).1 + (p j).2 * Real.goldenRatio : ℝ)) := by
  let s : ℝ := Real.sqrt (1 + Real.goldenRatio ^ 2)
  have hspos : 0 < s := by positivity
  have hs0 : s ≠ 0 := ne_of_gt hspos
  have hsurj : Function.Surjective (fun x : ℝ => (2 / s) * x) := by
    intro y
    refine ⟨y / (2 / s), ?_⟩
    field_simp [hs0]
  have hscale :
      DenseRange
        (fun p : ℤ × ℤ => (2 / s) *
          ((p.1 : ℝ) + (p.2 : ℝ) * Real.goldenRatio)) := by
    exact hsurj.denseRange.comp putnam_2023_a4_denseRange_int_pair_golden
      (continuous_const.mul continuous_id)
  have hPi := DenseRange.piMap (fun _ : Fin 3 => hscale)
  simpa [Pi.map, s] using hPi

lemma putnam_2023_a4_denseRange_standard :
    DenseRange (fun p : Fin 3 → ℤ × ℤ =>
      ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (fun j : Fin 3 => (2 / Real.sqrt (1 + Real.goldenRatio ^ 2)) *
          ((p j).1 + (p j).2 * Real.goldenRatio : ℝ)) :
          EuclideanSpace ℝ (Fin 3))) := by
  have hE :
      DenseRange
        (fun x : Fin 3 → ℝ =>
          ((WithLp.equiv 2 (Fin 3 → ℝ)).symm x : EuclideanSpace ℝ (Fin 3))) := by
    simpa using
      ((PiLp.homeomorph (p := (2 : ENNReal))
        (β := fun _ : Fin 3 => ℝ)).symm.surjective.denseRange)
  have hcont :
      Continuous
        (fun x : Fin 3 → ℝ =>
          ((WithLp.equiv 2 (Fin 3 → ℝ)).symm x : EuclideanSpace ℝ (Fin 3))) := by
    simpa using
      ((PiLp.homeomorph (p := (2 : ENNReal))
        (β := fun _ : Fin 3 => ℝ)).symm.continuous)
  exact hE.comp putnam_2023_a4_denseRange_scaled_coords hcont

noncomputable def putnam_2023_a4_vertices : Fin 12 → Fin 3 → ℝ :=
  ![![1, Real.goldenRatio, 0], ![-1, Real.goldenRatio, 0],
    ![1, -Real.goldenRatio, 0], ![-1, -Real.goldenRatio, 0],
    ![Real.goldenRatio, 0, 1], ![Real.goldenRatio, 0, -1],
    ![-Real.goldenRatio, 0, 1], ![-Real.goldenRatio, 0, -1],
    ![0, 1, Real.goldenRatio], ![0, -1, Real.goldenRatio],
    ![0, 1, -Real.goldenRatio], ![0, -1, -Real.goldenRatio]]

def putnam_2023_a4_coeffs (p : Fin 3 → ℤ × ℤ) : Fin 12 → ℤ :=
  ![(p 0).1 + (p 1).2, -(p 0).1, -(p 1).2, 0,
    (p 0).2 + (p 2).1, -(p 2).1, -(p 0).2, 0,
    (p 1).1 + (p 2).2, -(p 1).1, -(p 2).2, 0]

lemma putnam_2023_a4_euclidean_coeffs_sum (p : Fin 3 → ℤ × ℤ) :
    (∑ i : Fin 12, putnam_2023_a4_coeffs p i •
        ((Real.sqrt (1 + Real.goldenRatio ^ 2))⁻¹ •
          (((WithLp.equiv 2 (Fin 3 → ℝ)).symm
            (putnam_2023_a4_vertices i)) : EuclideanSpace ℝ (Fin 3)))) =
      (((WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (fun j : Fin 3 => (2 / Real.sqrt (1 + Real.goldenRatio ^ 2)) *
          ((p j).1 + (p j).2 * Real.goldenRatio : ℝ))) :
          EuclideanSpace ℝ (Fin 3)) := by
  ext j
  fin_cases j <;>
    simp [putnam_2023_a4_coeffs, putnam_2023_a4_vertices, Fin.sum_univ_succ,
      zsmul_eq_mul, div_eq_mul_inv]
  all_goals ring

/--
Let $v_1, \ldots, v_{12}$ be unit vectors in $\mathbb{R}^3$ from the origin to the vertices of a regular icosahedron. Show that for every vector $v \in \mathbb{R}^3$ and every $\epsilon > 0$, there exist integers $a_1, \ldots, a_{12}$ such that $\|a_1v_1 + \cdots + a_{12}v_{12} - v\| < ε$.
-/
theorem putnam_2023_a4
    (v : Fin 12 → EuclideanSpace ℝ (Fin 3))
    (hv :
      letI φ : ℝ := (1 + √5) / 2
      letI e : (Fin 3 → ℝ) ≃ EuclideanSpace ℝ (Fin 3) := (WithLp.equiv _ _).symm
      letI s := √(1 + φ ^ 2)
      ∃ g : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      g ∘ v = s⁻¹ • e ∘ ![![1, φ, 0], ![-1,  φ,  0], ![ 1, -φ,  0], ![-1, -φ,  0],
                          ![φ, 0, 1], ![ φ,  0, -1], ![-φ,  0,  1], ![-φ,  0, -1],
                          ![0, 1, φ], ![ 0, -1,  φ], ![ 0,  1, -φ], ![ 0, -1, -φ]])
    (w : EuclideanSpace ℝ (Fin 3))
    (ε : ℝ) (hε : ε > 0) :
    ∃ a : Fin 12 → ℤ, ‖∑ i, a i • v i - w‖ < ε :=
  by
  let e : (Fin 3 → ℝ) ≃ EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
  let s : ℝ := Real.sqrt (1 + Real.goldenRatio ^ 2)
  rcases hv with ⟨g, hg⟩
  rcases putnam_2023_a4_denseRange_standard.exists_dist_lt (g w) hε with ⟨p, hp⟩
  refine ⟨putnam_2023_a4_coeffs p, ?_⟩
  rw [← dist_eq_norm]
  let standard : EuclideanSpace ℝ (Fin 3) :=
    ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
      (fun j : Fin 3 => (2 / Real.sqrt (1 + Real.goldenRatio ^ 2)) *
        ((p j).1 + (p j).2 * Real.goldenRatio : ℝ)))
  have hmap : g (∑ i : Fin 12, putnam_2023_a4_coeffs p i • v i) = standard := by
    calc
      g (∑ i : Fin 12, putnam_2023_a4_coeffs p i • v i)
          = ∑ i : Fin 12, putnam_2023_a4_coeffs p i • g (v i) := by
              simp [map_sum]
      _ = ∑ i : Fin 12, putnam_2023_a4_coeffs p i •
            (s⁻¹ • e (putnam_2023_a4_vertices i)) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              have hi' := congr_fun hg i
              simpa [Function.comp_apply, putnam_2023_a4_vertices, Real.goldenRatio, e, s] using
                congrArg (fun x => putnam_2023_a4_coeffs p i • x) hi'
      _ = standard := by
              simpa [standard, e, s] using putnam_2023_a4_euclidean_coeffs_sum p
  have hdist :
      dist (∑ i : Fin 12, putnam_2023_a4_coeffs p i • v i) w =
        dist (g w) standard := by
    calc
      dist (∑ i : Fin 12, putnam_2023_a4_coeffs p i • v i) w
          = dist (g (∑ i : Fin 12, putnam_2023_a4_coeffs p i • v i)) (g w) := by
              exact (g.dist_map _ _).symm
      _ = dist standard (g w) := by rw [hmap]
      _ = dist (g w) standard := dist_comm _ _
  rw [hdist]
  simpa [standard] using hp
