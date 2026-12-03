import Submission.Obl.br3_affine_block_law_closure_rules.DirectionCoding
import Submission.Lib.BR3DepthProfiles.ProfileCompactness

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Filter Set Finset
open scoped Topology
open Submission.Obl.br3_isotropic_uniform_rate_gap

/-- Dyadic depth at a real fraction of the available precision. -/
noncomputable def directionDepth (L d : ℝ) : ℕ := ⌊max d 0 * L⌋₊

theorem directionDepth_gap {L : ℝ} (hL : 0 ≤ L) (d e : ℝ) :
    |(directionDepth L d : ℝ) - directionDepth L e| ≤ L * |d - e| + 1 := by
  have hd := Nat.floor_le (mul_nonneg (le_max_right d 0) hL)
  have he := Nat.floor_le (mul_nonneg (le_max_right e 0) hL)
  have hd' := Nat.lt_floor_add_one (max d 0 * L)
  have he' := Nat.lt_floor_add_one (max e 0 * L)
  have hm : |max d 0 - max e 0| ≤ |d - e| := by
    simpa only [Real.dist_eq, dist_prod_same_right, NNReal.coe_one, one_mul] using
      lipschitzWith_max.dist_le_mul (d, (0 : ℝ)) (e, 0)
  have hm' := mul_le_mul_of_nonneg_left (abs_le.mp hm).1 hL
  have hm'' := mul_le_mul_of_nonneg_left (abs_le.mp hm).2 hL
  unfold directionDepth
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- The actual finite conditional direction entropy, normalized by log precision. -/
noncomputable def finiteDirectionProfile {Ω P : Type*} [Fintype Ω] [DecidableEq P]
    (L : ℝ) (p : Ω → ℝ) (D : Ω → ProjectiveDirection) (X : Ω → P) (d : ℝ) : ℝ :=
  Obs.condEnt p (fun ω => ProjectiveDirection.dyadicCode (directionDepth L d) (D ω)) X /
    (L * Real.log 2)

theorem finiteDirectionProfile_nonneg {Ω P : Type*} [Fintype Ω] [DecidableEq P]
    {L : ℝ} (hL : 0 ≤ L) (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (D : Ω → ProjectiveDirection) (X : Ω → P) (d : ℝ) :
    0 ≤ finiteDirectionProfile L p D X d := by
  exact div_nonneg (Obs.condEnt_nonneg hp _ _) (mul_nonneg hL (Real.log_nonneg (by norm_num)))

theorem finiteDirectionProfile_dist {Ω P : Type*} [Fintype Ω] [DecidableEq P]
    {L : ℝ} (hL : 0 < L) (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (D : Ω → ProjectiveDirection) (X : Ω → P) (d e : ℝ) :
    dist (finiteDirectionProfile L p D X d) (finiteDirectionProfile L p D X e) ≤
      dist d e + 1 / L := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < L * Real.log 2 := mul_pos hL hlog
  unfold finiteDirectionProfile
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hden, div_le_iff₀ hden]
  calc
    _ ≤ |(directionDepth L d : ℝ) - directionDepth L e| * Real.log 2 :=
      ProjectiveDirection.prefix_conditional_dist p hp hp1 D X _ _
    _ ≤ (L * |d - e| + 1) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (directionDepth_gap hL.le d e) hlog.le
    _ = (dist d e + 1 / L) * (L * Real.log 2) := by
      rw [Real.dist_eq]
      field_simp

theorem finiteDirectionProfile_zero_bound {Ω P : Type*} [Fintype Ω] [DecidableEq P]
    {L : ℝ} (hL : 0 < L) (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (D : Ω → ProjectiveDirection) (X : Ω → P) :
    |finiteDirectionProfile L p D X 0| ≤ (Real.log 6 / Real.log 2) / L := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [abs_of_nonneg (finiteDirectionProfile_nonneg hL.le p hp D X 0)]
  have hb := (ProjectiveDirection.prefix_conditional_bound p hp hp1 D X 0).2
  norm_num at hb
  have hz : directionDepth L 0 = 0 := by simp [directionDepth]
  unfold finiteDirectionProfile
  rw [hz]
  calc
    _ ≤ Real.log 6 / (L * Real.log 2) :=
      div_le_div_of_nonneg_right hb (mul_pos hL hlog).le
    _ = (Real.log 6 / Real.log 2) / L := by rw [div_div, mul_comm L]

/-- Compactness is applied to the actual finite profiles.  The single
subsequence is uniform on compact depth sets and its limit vanishes at zero. -/
theorem exists_direction_profile_limit {Ω P : ℕ → Type*}
    [∀ n, Fintype (Ω n)] [∀ n, DecidableEq (P n)]
    (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n) (hLlim : Tendsto L atTop atTop)
    (p : ∀ n, Ω n → ℝ) (hp : ∀ n ω, 0 ≤ p n ω) (hp1 : ∀ n, ∑ ω, p n ω = 1)
    (D : ∀ n, Ω n → ProjectiveDirection) (X : ∀ n, Ω n → P n) :
    ∃ F : ℝ → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ LipschitzWith 1 F ∧ F 0 = 0 ∧
      TendstoLocallyUniformly
        (fun n => finiteDirectionProfile (L (φ n)) (p (φ n)) (D (φ n)) (X (φ n))) F atTop := by
  have hLp (n : ℕ) : 0 < L n := zero_lt_one.trans_le (hL n)
  let C := Real.log 6 / Real.log 2
  have hC : 0 ≤ C := div_nonneg (Real.log_nonneg (by norm_num))
    (Real.log_nonneg (by norm_num))
  have herr : Tendsto (fun n => 1 / L n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hLlim
  have he1 (n : ℕ) : 1 / L n ≤ 1 := (div_le_one (hLp n)).mpr (hL n)
  have hB (n : ℕ) : |finiteDirectionProfile (L n) (p n) (D n) (X n) 0| ≤ C :=
    (finiteDirectionProfile_zero_bound (hLp n) (p n) (hp n) (hp1 n) (D n) (X n)).trans
      ((div_le_self hC (hL n)))
  obtain ⟨F, φ, hφ, hF, _, hlim⟩ :=
    Submission.Lib.BR3DepthProfiles.exists_approximate_profile_limit
      0 1 (fun n => finiteDirectionProfile (L n) (p n) (D n) (X n))
      (fun n => 1 / L n) 1 C (fun n => (one_div_pos.mpr (hLp n)).le) he1 herr
      (fun n d e => by
        have h := finiteDirectionProfile_dist (hLp n) (p n) (hp n) (hp1 n) (D n) (X n) d e
        simp only [Real.dist_eq] at h
        have h' := le_abs_self
          (finiteDirectionProfile (L n) (p n) (D n) (X n) d -
            finiteDirectionProfile (L n) (p n) (D n) (X n) e)
        simp only [NNReal.coe_one, one_mul]
        rw [Real.dist_eq]
        linarith) hB
  refine ⟨F, φ, hφ, hF, ?_, hlim⟩
  have hz := hlim.tendstoLocallyUniformlyOn.tendsto_at (mem_univ (0 : ℝ))
  have hz0 : Tendsto
      (fun n => finiteDirectionProfile (L (φ n)) (p (φ n)) (D (φ n)) (X (φ n)) 0)
      atTop (𝓝 0) := by
    apply squeeze_zero (fun n => finiteDirectionProfile_nonneg (hLp (φ n)).le _ (hp (φ n)) _ _ 0)
      (fun n => le_trans (le_abs_self _) (finiteDirectionProfile_zero_bound (hLp (φ n))
        _ (hp (φ n)) (hp1 (φ n)) _ _))
    simpa only [Function.comp_apply, mul_one_div, mul_zero] using
      (tendsto_const_nhds (x := C)).mul (herr.comp hφ.tendsto_atTop)
  exact tendsto_nhds_unique hz hz0

end Submission.Obl.br3_affine_block_law_closure_rules
