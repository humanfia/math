import Submission.Obl.k4_scalar_candidate_original_return.VisibilityData
import Submission.Obl.k4_scalar_candidate_original_return.OldGraphControl
import Submission.Obl.k4_scalar_candidate_original_return.GridCells
import Submission.Obl.k4_scalar_true_atlas_terminal_lists.Basic

set_option autoImplicit false

namespace Submission.Obl.k4_scalar_candidate_original_return

open MeasureTheory Set MvPolynomial

noncomputable section

def blockDelta {w : ℕ} (q : Layer w) : ℝ := ((2 : ℝ) ^ q.T)⁻¹
def blockStart {w : ℕ} (q : Layer w) (i : Fin q.n) : ℝ := (q.time i : ℕ) * blockDelta q

lemma blockDelta_pos {w : ℕ} (q : Layer w) : 0 < blockDelta q := by dsimp [blockDelta]; positivity
lemma blockDelta_le_one {w : ℕ} (q : Layer w) : blockDelta q ≤ 1 := by
  have hh : 1 ≤ (2 : ℝ) ^ q.T := one_le_pow₀ (by norm_num)
  simpa only [blockDelta, one_div, inv_one] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hh

lemma timeBlock_eq {w : ℕ} (q : Layer w) (i : Fin q.n) :
    I q.T (q.time i) = Icc (blockStart q i) (blockStart q i + blockDelta q) := by
  change Icc (((q.time i : ℕ) : ℝ) / (2 : ℝ) ^ q.T)
    ((((q.time i : ℕ) : ℝ) + 1) / (2 : ℝ) ^ q.T) = _
  simp only [blockStart, blockDelta, div_eq_mul_inv, add_mul, one_mul]

lemma blockStart_mem {w : ℕ} (q : Layer w) (i : Fin q.n) : blockStart q i ∈ I q.T (q.time i) := by
  rw [timeBlock_eq]
  exact ⟨le_rfl, le_add_of_nonneg_right (blockDelta_pos q).le⟩

lemma blockStart_unit {w : ℕ} (q : Layer w) (i : Fin q.n) : blockStart q i ∈ Icc (0 : ℝ) 1 :=
  k4_scalar_true_atlas_terminal_lists.I_subset_unit q.T (q.time i) (blockStart_mem q i)

lemma blockPoint_mem {w : ℕ} (q : Layer w) (i : Fin q.n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    blockStart q i + blockDelta q * t ∈ I q.T (q.time i) := by
  rw [timeBlock_eq]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (blockDelta_pos q).le ht.1)
  · have hh := mul_le_mul_of_nonneg_left ht.2 (blockDelta_pos q).le
    simpa only [mul_one] using add_le_add le_rfl hh

lemma VisibilityPlank.rectangle_bound {a : TangentData} {k : ℕ} {s : ℝ}
    {q : Layer (a.W k)} {i : Fin q.n} (hb : VisibilityPlank a k s q i) :
    ∀ z ∈ Icc (0 : Fin 2 → ℝ) 1,
      |eval ![blockStart q i + blockDelta q * z 0,
        q.u i + q.v i * (blockStart q i + blockDelta q * z 0) + blockDelta q * z 1]
        (q.poly i)| ≤ a.K k := by
  intro z hz
  have ht := blockPoint_mem q i (show z 0 ∈ Icc (0 : ℝ) 1 from ⟨hz.1 0, hz.2 0⟩)
  have hw : z 1 ∈ Icc (-2 : ℝ) 2 := by
    have hlo : 0 ≤ z 1 := hz.1 1
    have hhi : z 1 ≤ 1 := hz.2 1
    constructor <;> linarith only [hlo, hhi]
  have hh := hb.graph_bound _ ht _ hw
  have hy : q.u i + q.v i * (blockStart q i + blockDelta q * z 0) + blockDelta q * z 1 =
      q.u i + (blockStart q i + blockDelta q * z 0) * q.v i + z 1 / (2 : ℝ) ^ q.T := by
    dsimp [blockDelta]
    rw [div_eq_mul_inv]
    ring
  rw [hy]
  exact hh

/-- The coefficient constant is universal, before the tangent scenario is fixed. -/
theorem visibility_old_graph_constant :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : TangentData) (k : ℕ) (s : ℝ)
      (q : Layer (a.W k)) (i : Fin q.n), VisibilityPlank a k s q i → 1 ≤ a.K k →
      ∀ d, |(q.poly i).coeff d| ≤ C * a.K k ^ 3 / blockDelta q ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := old_graph_original_coeff_bound
  refine ⟨C, hC, ?_⟩
  intro a k s q i hb hK d
  exact hbound (q.poly i) hb.degree (a.K k) (blockDelta q) (blockStart q i)
    (q.u i) (q.v i) hK (blockDelta_pos q) (blockDelta_le_one q)
    (blockStart_unit q i).1 (blockStart_unit q i).2 hb.frame hb.rectangle_bound d

lemma VisibilityPlank.delta_inverse_le {a : TangentData} {k : ℕ} {s R : ℝ}
    {q : Layer (a.W k)} {i : Fin q.n} (hb : VisibilityPlank a k s q i)
    (hN : 1 ≤ a.N k) (hK : a.K k ≤ a.N k) (hκ : a.κ ≤ 1) (hs : 0 ≤ s) (hsR : s ≤ R) :
    (blockDelta q)⁻¹ ≤ a.N k ^ (R + 1) := by
  have hpow : a.N k ^ (a.κ * s) ≤ a.N k ^ R :=
    Real.rpow_le_rpow_of_exponent_le hN ((mul_le_of_le_one_left hs hκ).trans hsR)
  calc
    _ = (2 : ℝ) ^ q.T := by simp only [blockDelta, inv_inv]
    _ ≤ a.K k * a.N k ^ (a.κ * s) := hb.time_upper
    _ ≤ a.N k * a.N k ^ R := mul_le_mul hK hpow
      (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hN) _).le (by linarith only [hN])
    _ = _ := by
      calc
        _ = a.N k ^ (1 : ℝ) * a.N k ^ R := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one hN)]; congr 1; ring


lemma VisibilityPlank.assigned_base_bounds {a : TangentData} {k : ℕ} {s : ℝ}
    {q : Layer (a.W k)} {i : Fin q.n} (hb : VisibilityPlank a k s q i)
    (hK : 1 ≤ a.K k) (p : Inc) (hp : p ∈ q.prior i ×ˢ I q.T (q.time i)) :
    ∀ e, |(![p.2, y p.1 p.2] : Fin 2 → ℝ) e| ≤ 2 * a.K k := by
  have hK0 : 0 ≤ a.K k := by linarith only [hK]
  have ht := k4_scalar_true_atlas_terminal_lists.I_subset_unit q.T (q.time i) hp.2
  have ht0 : 0 ≤ p.2 := ht.1
  have ht1 : p.2 ≤ 1 := ht.2
  have habst : |p.2| ≤ 1 := abs_le.mpr ⟨by linarith only [ht0], ht1⟩
  have hv : |q.v i * p.2| ≤ |q.v i| := by
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left habst (abs_nonneg (q.v i))
  have hcenter : |q.u i + q.v i * p.2| ≤ a.K k :=
    ((abs_add_le _ _).trans (add_le_add le_rfl hv)).trans hb.frame
  have hline : |y p.1 p.2 - (q.u i + q.v i * p.2)| ≤ a.K k * blockDelta q := by
    have heq : y p.1 p.2 - (q.u i + q.v i * p.2) = y p.1 p.2 - q.u i - p.2 * q.v i := by ring
    rw [heq]
    simpa only [blockDelta, div_eq_mul_inv] using (hb.line_bound p.1 hp.1 p.2 hp.2).1
  have hstep : a.K k * blockDelta q ≤ a.K k := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (blockDelta_le_one q) hK0
  have hy : |y p.1 p.2| ≤ 2 * a.K k := by
    calc
      _ = |(y p.1 p.2 - (q.u i + q.v i * p.2)) + (q.u i + q.v i * p.2)| := by ring_nf
      _ ≤ |y p.1 p.2 - (q.u i + q.v i * p.2)| + |q.u i + q.v i * p.2| := abs_add_le _ _
      _ ≤ a.K k * blockDelta q + a.K k := add_le_add hline hcenter
      _ ≤ _ := by linarith only [hstep]
  intro e
  fin_cases e
  · change |p.2| ≤ 2 * a.K k
    exact habst.trans (by linarith only [hK])
  · change |y p.1 p.2| ≤ 2 * a.K k
    exact hy

lemma gridCell_coordinate_bound {K h : ℝ} (hK : 1 ≤ K) (hh : 0 < h) (hh1 : h ≤ 1)
    (b : Fin 2 → ℝ) (hb : ∀ i, |b i| ≤ 2 * K) (z : Fin 2 → ℝ)
    (hz : z ∈ scalarGridCell h (fun i => ⌊b i / h⌋)) : ∀ i, |z i| ≤ 3 * K := by
  have hbb : b ∈ scalarGridCell h (fun i => ⌊b i / h⌋) := rfl
  intro i
  calc
    _ = |(z i - b i) + b i| := by ring_nf
    _ ≤ |z i - b i| + |b i| := abs_add_le _ _
    _ ≤ h + 2 * K := add_le_add (scalarGridCell_distance hh hz hbb i) (hb i)
    _ ≤ _ := by linarith only [hh1, hK]

end

end Submission.Obl.k4_scalar_candidate_original_return
