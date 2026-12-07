/- Adapted from: here:o267
   Session x1028, commit 44cb49b0, Submission/Obl/k4_original_potential_reference_completion/ConicRootSeparation.lean.
   General conic-factor library export; the proofs are our own. -/
import Submission.Lib.K4ConicFactorNets.QuadraticResultant

namespace Submission.Lib.K4ConicFactorNets.ConicFactors

noncomputable section

open Polynomial

/-- A non-small resultant separates ANY two bounded real root branches.
No common root selection or continuity hypothesis is needed. -/
theorem scalar_resultant_le_root_distance (a c a' c' u v K : ℝ)
    (hK : 0 ≤ K) (ha : |a| ≤ 2*K) (ha' : |a'| ≤ 2*K)
    (hu : |u| ≤ K) (hv : |v| ≤ K)
    (hroot : u^2+a*u+c = 0) (hroot' : v^2+a'*v+c' = 0) :
    |(c'-c)^2-a*(a'-a)*(c'-c)+c*(a'-a)^2| ≤ 96*K^3*|u-v| := by
  let B := a'-a
  let C := c'-c
  let L := B*u+C
  have hLid : L = (u-v)*(u+v+a') := by
    dsimp only [L,B,C]
    linear_combination hroot'-hroot
  have hid : C^2-a*B*C+c*B^2 = L^2-(2*u+a)*B*L := by
    have hh : C^2-a*B*C+c*B^2 = L^2-(2*u+a)*B*L+B^2*(u^2+a*u+c) := by
      dsimp only [L]
      ring
    rw [hh,hroot,mul_zero,add_zero]
  have hdu : |u-v| ≤ 2*K := (abs_sub _ _).trans (by linarith only [hu,hv])
  have hsum : |u+v+a'| ≤ 4*K := (abs_add_three _ _ _).trans (by linarith only [hu,hv,ha'])
  have hL : |L| ≤ 4*K*|u-v| := by
    rw [hLid,abs_mul]
    exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)).trans_eq (by ring)
  have hB : |B| ≤ 4*K := (abs_sub _ _).trans (by linarith only [ha,ha'])
  have hlin : |2*u+a| ≤ 4*K := by
    have hh : |2*u| ≤ 2*K := by
      rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left hu (by norm_num)
    exact (abs_add_le _ _).trans (by linarith only [hh,ha])
  have hdu2 : |u-v|^2 ≤ 2*K*|u-v| := by
    have hh := mul_le_mul_of_nonneg_right hdu (abs_nonneg (u-v))
    nlinarith only [hh]
  change |C^2-a*B*C+c*B^2| ≤ _
  rw [hid]
  calc
    _ ≤ |L^2| + |(2*u+a)*B*L| := abs_sub _ _
    _ = |L|^2+|2*u+a| * |B| * |L| := by rw [abs_pow,abs_mul,abs_mul]
    _ ≤ (4*K*|u-v|)^2+(4*K)*(4*K)*(4*K*|u-v|) := by gcongr
    _ ≤ 96*K^3*|u-v| := by
      have hh := mul_le_mul_of_nonneg_left hdu2 (by positivity : 0 ≤ 16*K^2)
      nlinarith only [hh]

lemma linear_eval_le_two_supNorm (p : Polynomial ℝ) (hp : p.natDegree ≤ 1)
    {K x : ℝ} (hK : 0 ≤ K) (hP : p.supNorm ≤ K) (hx : |x| ≤ 1) : |p.eval x| ≤ 2*K := by
  rw [eval_linear_coefficients p hp]
  calc
    _ ≤ |p.coeff 1| * |x| + |p.coeff 0| := by simpa only [abs_mul] using abs_add_le (p.coeff 1*x) (p.coeff 0)
    _ ≤ K*1+K := by
      gcongr
      · exact (coeff_abs_le_supNorm p 1).trans hP
      · exact (coeff_abs_le_supNorm p 0).trans hP
    _ = _ := by ring

/-- The literal degree-four polynomial used for the pairwise slice test. -/
theorem conic_resultant_eval_le_root_distance (b c b' c' : Polynomial ℝ) (x u v K : ℝ)
    (hK : 0 ≤ K) (hb : b.natDegree ≤ 1) (hb' : b'.natDegree ≤ 1)
    (hbK : b.supNorm ≤ K) (hb'K : b'.supNorm ≤ K) (hx : |x| ≤ 1)
    (hu : |u| ≤ K) (hv : |v| ≤ K)
    (hroot : u^2+b.eval x*u+c.eval x = 0)
    (hroot' : v^2+b'.eval x*v+c'.eval x = 0) :
    |(conicResultant b c (b'-b) (c'-c)).eval x| ≤ 96*K^3*|u-v| := by
  have hh := scalar_resultant_le_root_distance (b.eval x) (c.eval x) (b'.eval x) (c'.eval x)
    u v K hK (linear_eval_le_two_supNorm b hb hK hbK hx)
    (linear_eval_le_two_supNorm b' hb' hK hb'K hx) hu hv hroot hroot'
  simpa only [conicResultant,eval_sub,eval_add,eval_mul,eval_pow] using hh

end

end Submission.Lib.K4ConicFactorNets.ConicFactors
