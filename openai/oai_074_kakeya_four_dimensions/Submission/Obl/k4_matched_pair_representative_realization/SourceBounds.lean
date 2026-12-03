import Submission.Obl.k4_matched_pair_representative_realization.Instance
import Submission.Obl.k4_matched_pair_representative_realization.Rescale
import Submission.Obl.k4_matched_pair_representative_realization.Interpolation
import Submission.Obl.k4_quadratic_atlas_normalization.Curvature

/-!
Whole-block bounds for a representative after its source time is fixed.
Three samples, taken toward the block midpoint, suffice for the quadratic value;
two suffice for the affine hidden derivative. These sampling conditions contain
only polynomial inequalities and can be used in the final fixed-format event.
-/


namespace Submission.Obl.k4_matched_pair_representative_realization

open Submission.Obl.k4_quadratic_atlas_normalization MvPolynomial

noncomputable def inwardSign (lo hi t₀ : ℝ) : ℝ :=
  if t₀ ≤ (lo + hi) / 2 then 1 else -1

lemma inwardSign_eq (lo hi t₀ : ℝ) :
    inwardSign lo hi t₀ = 1 ∨ inwardSign lo hi t₀ = -1 := by
  unfold inwardSign
  split_ifs <;> simp

lemma inward_sample_mem {lo hi t₀ h : ℝ} (ht₀ : t₀ ∈ Set.Icc lo hi)
    (hh : 0 ≤ h) (hwidth : 4 * h ≤ hi - lo) (i : Fin 3) :
    t₀ + (i : ℕ) * h * inwardSign lo hi t₀ ∈ Set.Icc lo hi := by
  have hi0 : (0 : ℝ) ≤ (i : ℕ) := by positivity
  have hi2 : ((i : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (show (i : ℕ) ≤ 2 by omega)
  have hih0 : 0 ≤ ((i : ℕ) : ℝ) * h := mul_nonneg hi0 hh
  have hih2 : ((i : ℕ) : ℝ) * h ≤ 2 * h := mul_le_mul_of_nonneg_right hi2 hh
  unfold inwardSign
  split_ifs with hmid
  · simp only [mul_one, Set.mem_Icc]
    constructor <;> linarith [ht₀.1, ht₀.2]
  · simp only [mul_neg_one, Set.mem_Icc]
    constructor <;> linarith [ht₀.1, ht₀.2]

lemma inward_sample_dist {lo hi t₀ h : ℝ} (hh : 0 ≤ h) (i : Fin 3) :
    |t₀ + (i : ℕ) * h * inwardSign lo hi t₀ - t₀| ≤ 2 * h := by
  have hi2 : ((i : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (show (i : ℕ) ≤ 2 by omega)
  have he : |inwardSign lo hi t₀| = 1 := by
    rcases inwardSign_eq lo hi t₀ with h | h <;> rw [h] <;> norm_num
  rw [add_sub_cancel_left, abs_mul, he, mul_one, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hh]
  exact mul_le_mul_of_nonneg_right hi2 hh

lemma block_dist_le {lo hi t₀ t : ℝ} (ht₀ : t₀ ∈ Set.Icc lo hi)
    (ht : t ∈ Set.Icc lo hi) : |t - t₀| ≤ hi - lo := by
  rw [abs_le]
  constructor <;> linarith [ht₀.1, ht₀.2, ht.1, ht.2]

lemma sample_ratio_bounds {r q h t₀ t : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hq : 0 < q) (hh : h = r / (4 * q)) (ht : |t - t₀| ≤ q⁻¹) :
    ((|t - t₀| + 2 * h) / h) ^ 2 ≤ 36 / r ^ 2 ∧
      (|t - t₀| + h) / h ≤ 5 / r := by
  subst h
  have hh : (0 : ℝ) < r / (4 * q) := by positivity
  have hratio : (|t - t₀| + 2 * (r / (4 * q))) / (r / (4 * q)) ≤ 6 / r := by
    rw [div_le_div_iff₀ hh hr]
    have hq' : |t - t₀| * q ≤ 1 := (le_div_iff₀ hq).mp (by simpa only [one_div] using ht)
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) hr.le]
  have hratio' : (|t - t₀| + r / (4 * q)) / (r / (4 * q)) ≤ 5 / r := by
    rw [div_le_div_iff₀ hh hr]
    have hq' : |t - t₀| * q ≤ 1 := (le_div_iff₀ hq).mp (by simpa only [one_div] using ht)
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) hr.le]
  constructor
  · calc _ ≤ (6 / r) ^ 2 := pow_le_pow_left₀ (by positivity) hratio 2
         _ = 36 / r ^ 2 := by ring
  · exact hratio'

lemma radius_value_identity {N : ℝ} (hN : 0 < N) (δ CK CR a : ℝ) :
    108 * (δ * N ^ (CK * a)) / (N ^ (-(CR * a))) ^ 2 =
      108 * δ * N ^ ((CK + 2 * CR) * a) := by
  rw [Real.rpow_neg hN.le, inv_pow, div_inv_eq_mul,
    ← Real.rpow_mul_natCast hN.le]
  calc _ = 108 * δ * (N ^ (CK * a) * N ^ ((CR * a) * 2)) := by ring
       _ = _ := by rw [← Real.rpow_add hN]; congr 2; ring

lemma radius_deriv_identity {N : ℝ} (hN : 0 < N) (B CK CR a : ℝ) :
    10 * (B * N ^ (CK * a)) / N ^ (-(CR * a)) =
      10 * B * N ^ ((CK + CR) * a) := by
  rw [Real.rpow_neg hN.le, div_inv_eq_mul]
  calc _ = 10 * B * (N ^ (CK * a) * N ^ (CR * a)) := by ring
       _ = _ := by rw [← Real.rpow_add hN]; congr 2; ring

lemma absorb_constant_rpow {N δ B CK CR a : ℝ} (hN : 0 < N)
    (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hlarge : 108 ≤ N ^ a) :
    108 * δ * N ^ ((CK + 2 * CR) * a) ≤ δ * N ^ ((CK + 2 * CR + 1) * a) ∧
      10 * B * N ^ ((CK + CR) * a) ≤ B * N ^ ((CK + CR + 1) * a) := by
  have hv : N ^ ((CK + 2 * CR + 1) * a) = N ^ ((CK + 2 * CR) * a) * N ^ a := by
    rw [← Real.rpow_add hN]; congr 1; ring
  have hd : N ^ ((CK + CR + 1) * a) = N ^ ((CK + CR) * a) * N ^ a := by
    rw [← Real.rpow_add hN]; congr 1; ring
  constructor
  · rw [hv]
    calc _ = 108 * (δ * N ^ ((CK + 2 * CR) * a)) := by ring
         _ ≤ N ^ a * (δ * N ^ ((CK + 2 * CR) * a)) :=
           mul_le_mul_of_nonneg_right hlarge (by positivity)
         _ = _ := by ring
  · rw [hd]
    calc _ = 10 * (B * N ^ ((CK + CR) * a)) := by ring
         _ ≤ N ^ a * (B * N ^ ((CK + CR) * a)) :=
           mul_le_mul_of_nonneg_right (by linarith) (by positivity)
         _ = _ := by ring

/-- Three inward samples in a dyadic block stay in the block and within `r / 2^T`
of the source time. -/
lemma block_inward_samples {T : ℕ} {j t₀ r : ℝ} (ht₀ : t₀ ∈ block T j)
    (hr : 0 < r) (hr1 : r ≤ 1) (i : Fin 3) :
    let h := r / (4 * (2 : ℝ) ^ T)
    let e := inwardSign (j / (2 : ℝ) ^ T) ((j + 1) / (2 : ℝ) ^ T) t₀
    t₀ + (i : ℕ) * h * e ∈ block T j ∧
      |t₀ + (i : ℕ) * h * e - t₀| ≤ r / (2 : ℝ) ^ T := by
  have hq : (0 : ℝ) < (2 : ℝ) ^ T := by positivity
  have hw : (j + 1) / (2 : ℝ) ^ T - j / (2 : ℝ) ^ T = ((2 : ℝ) ^ T)⁻¹ := by
    field_simp
    ring
  dsimp only
  constructor
  · apply inward_sample_mem ht₀ (by positivity)
    rw [hw]
    calc 4 * (r / (4 * (2 : ℝ) ^ T)) = r / (2 : ℝ) ^ T := by ring
         _ ≤ 1 / (2 : ℝ) ^ T := div_le_div_of_nonneg_right hr1 hq.le
         _ = _ := one_div _
  · calc _ ≤ 2 * (r / (4 * (2 : ℝ) ^ T)) := inward_sample_dist (by positivity) i
         _ = (r / (2 : ℝ) ^ T) / 2 := by ring
         _ ≤ r / (2 : ℝ) ^ T := by
           have := div_nonneg hr.le hq.le
           linarith

/-- The sample times are deterministic once the source time and radius are fixed. -/
noncomputable def sourceSample (T : ℕ) (j r t₀ : ℝ) (i : ℕ) : ℝ :=
  t₀ + i * (r / (4 * (2 : ℝ) ^ T)) *
    inwardSign (j / (2 : ℝ) ^ T) ((j + 1) / (2 : ℝ) ^ T) t₀

/-- The physical rescaling of a test has explicit whole-block bounds from its three
normalized sample values and hidden derivatives. -/
theorem rescale_whole_block_of_samples
    {T : ℕ} {j κ B r X Y t₀ : ℝ} {c u : EuclideanSpace ℝ (Fin 2)}
    {Q : Matrix (Fin 2) (Fin 2) ℝ} (P : MvPolynomial (Fin 4) ℝ)
    (hP : P.totalDegree ≤ 2) (l : ℕ × (Fin 6 → ℝ))
    (hB : 0 ≤ B) (hr : 0 < r) (hr1 : r ≤ 1) (ht₀ : t₀ ∈ block T j)
    (hs₀ : ∀ i : Fin 3,
      |eval (framePt T j κ c u Q B l (sourceSample T j r t₀ i)) P| ≤ X)
    (hs₁ : ∀ i : Fin 3,
      |eval (framePt T j κ c u Q B l (sourceSample T j r t₀ i))
        (pderiv (3 : Fin 4) P)| ≤ Y) :
    ∀ t ∈ block T j,
      |eval (x l t) (rescale T j κ c u Q B P)| ≤ 108 * X / r ^ 2 ∧
      |eval (x l t) (pderiv (3 : Fin 4) (rescale T j κ c u Q B P))| ≤ 10 * (B * Y) / r := by
  let R := rescale T j κ c u Q B P
  let h := r / (4 * (2 : ℝ) ^ T)
  let e := inwardSign (j / (2 : ℝ) ^ T) ((j + 1) / (2 : ℝ) ^ T) t₀
  have hh : 0 < h := by dsimp [h]; positivity
  have he : e = 1 ∨ e = -1 := inwardSign_eq _ _ _
  have hR : R.totalDegree ≤ 2 := (totalDegree_rescale_le P).trans hP
  have hX : 0 ≤ X := (abs_nonneg _).trans (hs₀ 0)
  have hY : 0 ≤ Y := (abs_nonneg _).trans (hs₁ 0)
  have hs₀' : ∀ i : Fin 3, |eval (x l (t₀ + (i : ℕ) * h * e)) R| ≤ X := by
    intro i
    rw [eval_rescale]
    exact hs₀ i
  have hs₁' : ∀ i : Fin 2,
      |eval (x l (t₀ + (i : ℕ) * h * e)) (pderiv (3 : Fin 4) R)| ≤ B * Y := by
    intro i
    rw [eval_pderiv_rescale, abs_mul, abs_of_nonneg hB]
    exact mul_le_mul_of_nonneg_left (hs₁ i.castSucc) hB
  intro t ht
  have hdt := block_dist_le ht₀ ht
  have hw : (j + 1) / (2 : ℝ) ^ T - j / (2 : ℝ) ^ T = ((2 : ℝ) ^ T)⁻¹ := by
    field_simp
    ring
  rw [hw] at hdt
  have hratio := sample_ratio_bounds hr hr1 (by positivity : (0 : ℝ) < (2 : ℝ) ^ T) rfl hdt
  constructor
  · calc _ ≤ 3 * X * ((|t - t₀| + 2 * h) / h) ^ 2 :=
           traj_three_point R hR l hh he hs₀' t
         _ ≤ 3 * X * (36 / r ^ 2) :=
           mul_le_mul_of_nonneg_left hratio.1 (by positivity)
         _ = 108 * X / r ^ 2 := by ring
  · calc _ ≤ 2 * (B * Y) * ((|t - t₀| + h) / h) :=
           traj_two_point (pderiv (3 : Fin 4) R) (totalDegree_pderiv_le_pred R 3 hR) l hh he hs₁' t
         _ ≤ 2 * (B * Y) * (5 / r) :=
           mul_le_mul_of_nonneg_left hratio.2 (by positivity)
         _ = 10 * (B * Y) / r := by ring

/-- The curvature bound of the normalized representative gives the physical second
hidden derivative bound throughout the block. -/
theorem rescale_second_deriv_bound
    {T : ℕ} {j κ B δ₀ : ℝ} {c u : EuclideanSpace ℝ (Fin 2)}
    {Q : Matrix (Fin 2) (Fin 2) ℝ} (P : MvPolynomial (Fin 4) ℝ)
    (hP : P.totalDegree ≤ 2)
    (hc : |eval (0 : Fin 4 → ℝ) (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) P))| ≤ δ₀⁻¹)
    (l : ℕ × (Fin 6 → ℝ)) (t : ℝ) :
    |eval (x l t)
      (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) (rescale T j κ c u Q B P)))| ≤ B ^ 2 / δ₀ := by
  rw [eval_pderiv_pderiv_rescale, abs_mul, abs_of_nonneg (sq_nonneg B)]
  rw [second_pderiv_eq_curvature P hP 3, eval_C] at hc ⊢
  simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hc (sq_nonneg B)

/-- The discriminant floor at the frozen source time gives the exact physical floor
required of a rough chart after enlarging its loss exponent. -/
theorem rescale_discriminant_floor
    {T : ℕ} {j κ B N a CD C₂ K t₀ : ℝ} {c u : EuclideanSpace ℝ (Fin 2)}
    {Q : Matrix (Fin 2) (Fin 2) ℝ} (P : MvPolynomial (Fin 4) ℝ)
    (hP : P.totalDegree ≤ 2) (l : ℕ × (Fin 6 → ℝ)) (hN : 1 ≤ N)
    (ha : 0 ≤ a) (hCD : CD ≤ C₂) (hK : 1 ≤ K)
    (hd : N ^ (-(CD * a)) ≤
      |eval (fun i => base T j κ c u Q l t₀ i) (disc P)|) :
    B ^ 2 / (K * N ^ (C₂ * a)) ≤
      |(eval (x l t₀) (pderiv (3 : Fin 4) (rescale T j κ c u Q B P))) ^ 2 -
        2 * eval (x l t₀)
          (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) (rescale T j κ c u Q B P))) *
          eval (x l t₀) (rescale T j κ c u Q B P)| := by
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hp : N ^ (CD * a) ≤ K * N ^ (C₂ * a) := by
    calc _ ≤ N ^ (C₂ * a) := Real.rpow_le_rpow_of_exponent_le hN (mul_le_mul_of_nonneg_right hCD ha)
         _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg hNpos.le _) hK
  have hrec : (K * N ^ (C₂ * a))⁻¹ ≤ N ^ (-(CD * a)) := by
    rw [Real.rpow_neg hNpos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hNpos _) hp
  rw [disc_rescale P hP l t₀, abs_mul, abs_of_nonneg (sq_nonneg B), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (hrec.trans hd) (sq_nonneg B)

/-- The sample bounds returned by the analytic kernel have only a fixed power cost
when extended over the whole dyadic block. -/
theorem rescale_whole_block_power_bounds
    {T : ℕ} {j κ B N a CR CK δ₀ t₀ : ℝ} {c u : EuclideanSpace ℝ (Fin 2)}
    {Q : Matrix (Fin 2) (Fin 2) ℝ} (P : MvPolynomial (Fin 4) ℝ)
    (hP : P.totalDegree ≤ 2) (l : ℕ × (Fin 6 → ℝ))
    (hN : 1 ≤ N) (ha : 0 ≤ a) (hCR : 0 ≤ CR) (hB : 0 ≤ B) (hδ : 0 ≤ δ₀)
    (hlarge : 108 ≤ N ^ a) (ht₀ : t₀ ∈ block T j)
    (hc : |eval (0 : Fin 4 → ℝ) (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) P))| ≤ δ₀⁻¹)
    (hs₀ : ∀ i : Fin 3,
      |eval (framePt T j κ c u Q B l (sourceSample T j (N ^ (-(CR * a))) t₀ i)) P| ≤
        δ₀ * N ^ (CK * a))
    (hs₁ : ∀ i : Fin 3,
      |eval (framePt T j κ c u Q B l (sourceSample T j (N ^ (-(CR * a))) t₀ i))
        (pderiv (3 : Fin 4) P)| ≤ N ^ (CK * a)) :
    ∀ t ∈ block T j,
      |eval (x l t) (rescale T j κ c u Q B P)| ≤ δ₀ * N ^ ((CK + 2 * CR + 1) * a) ∧
      |eval (x l t) (pderiv (3 : Fin 4) (rescale T j κ c u Q B P))| ≤
        B * N ^ ((CK + CR + 1) * a) ∧
      |eval (x l t)
        (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) (rescale T j κ c u Q B P)))| ≤ B ^ 2 / δ₀ := by
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hr : 0 < N ^ (-(CR * a)) := Real.rpow_pos_of_pos hNpos _
  have hr1 : N ^ (-(CR * a)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN (neg_nonpos.mpr (mul_nonneg hCR ha))
  have hwhole := rescale_whole_block_of_samples P hP l hB hr hr1 ht₀ hs₀ hs₁
  have habs := absorb_constant_rpow (CK := CK) (CR := CR) hNpos hδ hB hlarge
  intro t ht
  obtain ⟨h₀, h₁⟩ := hwhole t ht
  rw [radius_value_identity hNpos] at h₀
  rw [radius_deriv_identity hNpos] at h₁
  exact ⟨h₀.trans habs.1, h₁.trans habs.2, rescale_second_deriv_bound P hP hc l t⟩

/-- A representative satisfying the kernel's local conclusion gives those sample
bounds, and hence all three physical upper bounds on the complete time block. -/
theorem rescale_whole_block_of_short_fit
    {T : ℕ} {j κ B N a CR CK δ₀ t₀ : ℝ} {c u : EuclideanSpace ℝ (Fin 2)}
    {Q : Matrix (Fin 2) (Fin 2) ℝ} (P : MvPolynomial (Fin 4) ℝ)
    (hP : P.totalDegree ≤ 2) (l : ℕ × (Fin 6 → ℝ))
    (hN : 1 ≤ N) (ha : 0 ≤ a) (hCR : 0 ≤ CR) (hB : 0 ≤ B) (hδ : 0 ≤ δ₀)
    (hlarge : 108 ≤ N ^ a) (ht₀ : t₀ ∈ block T j)
    (hc : |eval (0 : Fin 4 → ℝ) (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) P))| ≤ δ₀⁻¹)
    (hshort : ∀ t ∈ block T j, |t - t₀| ≤ N ^ (-(CR * a)) / (2 : ℝ) ^ T →
      |eval (framePt T j κ c u Q B l t) P| ≤ δ₀ * N ^ (CK * a) ∧
      |eval (framePt T j κ c u Q B l t) (pderiv (3 : Fin 4) P)| ≤ N ^ (CK * a)) :
    ∀ t ∈ block T j,
      |eval (x l t) (rescale T j κ c u Q B P)| ≤ δ₀ * N ^ ((CK + 2 * CR + 1) * a) ∧
      |eval (x l t) (pderiv (3 : Fin 4) (rescale T j κ c u Q B P))| ≤
        B * N ^ ((CK + CR + 1) * a) ∧
      |eval (x l t)
        (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) (rescale T j κ c u Q B P)))| ≤ B ^ 2 / δ₀ := by
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hr : 0 < N ^ (-(CR * a)) := Real.rpow_pos_of_pos hNpos _
  have hr1 : N ^ (-(CR * a)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN (neg_nonpos.mpr (mul_nonneg hCR ha))
  have hs (i : Fin 3) := block_inward_samples ht₀ hr hr1 i
  exact rescale_whole_block_power_bounds P hP l hN ha hCR hB hδ hlarge ht₀ hc
    (fun i => (hshort _ (hs i).1 (hs i).2).1)
    (fun i => (hshort _ (hs i).1 (hs i).2).2)

end Submission.Obl.k4_matched_pair_representative_realization
