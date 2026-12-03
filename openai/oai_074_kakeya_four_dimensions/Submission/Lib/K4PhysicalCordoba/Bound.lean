/- Adapted from: here:o290
   Original proofs by session x1054, commit 756dc013,
   Submission/Obl/k4_profile_adapted_quadratic_completion/PhysicalCordoba/Bound.lean.
   Physical strip geometry and weighted second moments; no outside formal code. -/
import Submission.Lib.K4PhysicalCordoba.Kernel
import Submission.Lib.K4PhysicalCordoba.Intersections
import Submission.Lib.K4PhysicalCordoba.AngularSum

namespace Submission.Lib.K4PhysicalCordoba

open MeasureTheory Set

/-- True slope separation gives the physical intersection kernel. The
shadings may be arbitrary measurable subsets of the actual strips. -/
theorem shaded_strip_intersection_bound {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (a v : Fin n → ℝ)
    (hsep : ∀ i j, δ * (Nat.dist i.val j.val : ℝ) ≤ |v i - v j|)
    (E : Fin n → Set (ℝ × ℝ)) (hsub : ∀ i, E i ⊆ physicalStrip (a i) (v i) δ)
    (i j : Fin n) :
    ((volume : Measure ℝ).prod volume) (E i ∩ E j) ≤
      ENNReal.ofReal (16 * δ * angularWeight i j) := by
  by_cases hij : i = j
  · subst j
    have hbound : ((volume : Measure ℝ).prod volume) (E i ∩ E i) ≤
        ENNReal.ofReal (2 * δ) :=
      (measure_mono ((inter_subset_left : E i ∩ E i ⊆ E i).trans (hsub i))).trans
        (physicalStrip_volume_le (a i) (v i) δ)
    apply hbound.trans
    apply ENNReal.ofReal_le_ofReal
    simp only [angularWeight, Nat.dist_self, zero_add, Nat.cast_one, inv_one, mul_one]
    linarith
  · have hdist : Nat.dist i.val j.val ≠ 0 := by
      intro h
      exact hij (Fin.ext (Nat.eq_of_dist_eq_zero h))
    have hd : (1 : ℝ) ≤ (Nat.dist i.val j.val : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hdist
    have hdpos : (0 : ℝ) < (Nat.dist i.val j.val : ℝ) := by linarith
    have hsep0 : 0 < |v i - v j| :=
      lt_of_lt_of_le (mul_pos hδ hdpos) (hsep i j)
    have hvw : v i ≠ v j := sub_ne_zero.mp (abs_pos.mp hsep0)
    calc
      _ ≤ ((volume : Measure ℝ).prod volume)
          (physicalStrip (a i) (v i) δ ∩ physicalStrip (a j) (v j) δ) :=
        measure_mono (inter_subset_inter (hsub i) (hsub j))
      _ ≤ ENNReal.ofReal (8 * δ ^ 2 / |v i - v j|) :=
        physicalStrip_inter_volume_le hδ.le hvw
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ 8 * δ ^ 2 / (δ * (Nat.dist i.val j.val : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos hδ hdpos) (hsep i j)
          _ = 8 * δ / (Nat.dist i.val j.val : ℝ) := by field_simp
          _ ≤ 16 * δ / ((Nat.dist i.val j.val : ℝ) + 1) := by
            apply (div_le_div_iff₀ hdpos (by positivity)).mpr
            nlinarith [mul_nonneg hδ.le (by linarith : 0 ≤ (Nat.dist i.val j.val : ℝ) - 1)]
          _ = _ := by simp only [angularWeight, Nat.cast_add, Nat.cast_one]; ring

/-- Every actual shading family obeys the logarithmic physical row bound. -/
theorem shaded_strip_row_bound {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (a v : Fin n → ℝ)
    (hsep : ∀ i j, δ * (Nat.dist i.val j.val : ℝ) ≤ |v i - v j|)
    (E : Fin n → Set (ℝ × ℝ)) (hsub : ∀ i, E i ⊆ physicalStrip (a i) (v i) δ)
    (i : Fin n) :
    (∑ j, ((volume : Measure ℝ).prod volume) (E i ∩ E j)) ≤
      ENNReal.ofReal (32 * δ * (1 + Real.log n)) := by
  have hw (j : Fin n) : 0 ≤ angularWeight i j := by unfold angularWeight; positivity
  calc
    _ ≤ ∑ j, ENNReal.ofReal (16 * δ * angularWeight i j) :=
      Finset.sum_le_sum (fun j _ => shaded_strip_intersection_bound hδ a v hsep E hsub i j)
    _ = ENNReal.ofReal (16 * δ) * ENNReal.ofReal (∑ j, angularWeight i j) := by
      simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 16 * δ)]
      rw [← Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun j _ => hw j)]
    _ ≤ ENNReal.ofReal (16 * δ) * ENNReal.ofReal (2 * (1 + Real.log n)) :=
      mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (angularWeight_sum_le_log i))
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 16 * δ)]
      congr 1
      ring

/-- A physical two-dimensional Cordoba estimate with arbitrary weights
and arbitrary measurable shadings. Only ordinary time and genuine ordered
slope separation enter; no original source law is normalized. -/
theorem weighted_physical_cordoba {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (a v : Fin n → ℝ)
    (hsep : ∀ i j, δ * (Nat.dist i.val j.val : ℝ) ≤ |v i - v j|)
    (E : Fin n → Set (ℝ × ℝ)) (hE : ∀ i, MeasurableSet (E i))
    (hsub : ∀ i, E i ⊆ physicalStrip (a i) (v i) δ) (w : Fin n → ENNReal) :
    (∫⁻ x, (∑ i, (E i).indicator (fun _ => w i) x) ^ 2
      ∂((volume : Measure ℝ).prod volume)) ≤
      ENNReal.ofReal (64 * δ * (1 + Real.log n)) * ∑ i, (w i) ^ 2 := by
  have hb := lintegral_weighted_multiplicity_sq_le ((volume : Measure ℝ).prod volume)
    E hE (ENNReal.ofReal (32 * δ * (1 + Real.log n)))
    (shaded_strip_row_bound hδ a v hsep E hsub) w
  convert hb using 1
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 2
  ring

/-- The physical estimate applies under an explicit ceiling on the SAME
original law, without normalizing or replacing that law. -/
theorem weighted_physical_cordoba_of_dominated {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (a v : Fin n → ℝ)
    (hsep : ∀ i j, δ * (Nat.dist i.val j.val : ℝ) ≤ |v i - v j|)
    (E : Fin n → Set (ℝ × ℝ)) (hE : ∀ i, MeasurableSet (E i))
    (hsub : ∀ i, E i ⊆ physicalStrip (a i) (v i) δ) (w : Fin n → ENNReal)
    (P : Measure (ℝ × ℝ)) (c : ENNReal)
    (hP : P ≤ c • ((volume : Measure ℝ).prod volume)) :
    (∫⁻ x, (∑ i, (E i).indicator (fun _ => w i) x) ^ 2 ∂P) ≤
      c * ENNReal.ofReal (64 * δ * (1 + Real.log n)) * ∑ i, (w i) ^ 2 := by
  calc
    _ ≤ ∫⁻ x, (∑ i, (E i).indicator (fun _ => w i) x) ^ 2
        ∂(c • ((volume : Measure ℝ).prod volume)) := lintegral_mono' hP le_rfl
    _ = c * (∫⁻ x, (∑ i, (E i).indicator (fun _ => w i) x) ^ 2
        ∂((volume : Measure ℝ).prod volume)) := lintegral_smul_measure _ _
    _ ≤ c * (ENNReal.ofReal (64 * δ * (1 + Real.log n)) * ∑ i, (w i) ^ 2) :=
      mul_le_mul' le_rfl (weighted_physical_cordoba hδ a v hsep E hE hsub w)
    _ = _ := (mul_assoc _ _ _).symm

/-- Deleting high physical overlap costs only the explicit second-moment
budget under the unchanged original law. -/
theorem physical_overlap_pruning {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (a v : Fin n → ℝ)
    (hsep : ∀ i j, δ * (Nat.dist i.val j.val : ℝ) ≤ |v i - v j|)
    (E : Fin n → Set (ℝ × ℝ)) (hE : ∀ i, MeasurableSet (E i))
    (hsub : ∀ i, E i ⊆ physicalStrip (a i) (v i) δ) (w : Fin n → ENNReal)
    (P : Measure (ℝ × ℝ)) (c M : ENNReal)
    (hP : P ≤ c • ((volume : Measure ℝ).prod volume)) :
    M * (∑ i, w i * P (E i ∩ {x | M ≤ ∑ j, (E j).indicator (fun _ => w j) x})) ≤
      c * ENNReal.ofReal (64 * δ * (1 + Real.log n)) * ∑ i, (w i) ^ 2 :=
  (weighted_overlap_tail_le_second_moment P E hE w M).trans
    (weighted_physical_cordoba_of_dominated hδ a v hsep E hE hsub w P c hP)

end Submission.Lib.K4PhysicalCordoba
