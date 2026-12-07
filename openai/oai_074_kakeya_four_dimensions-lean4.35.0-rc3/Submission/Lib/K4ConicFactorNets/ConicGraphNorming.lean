/- Adapted from: here:o267
   Session x1028, commit 44cb49b0, Submission/Obl/k4_original_potential_reference_completion/ConicGraphNorming.lean.
   General conic-factor library export; the proofs are our own. -/
import Submission.Lib.K4ConicFactorNets.ConicSliceGrid
import Submission.Lib.K4ConicFactorNets.ConicRootSeparation
import Submission.Lib.K4PotentialPlaneMenus.SeparatedInterpolation

namespace Submission.Lib.K4ConicFactorNets.ConicFactors

noncomputable section

open MvPolynomial Polynomial Set
open Submission.Lib.K4PotentialPlaneMenus

def conicVerticalRow (P : MvPolynomial (Fin 2) ℝ) (a : ℝ) : Polynomial ℝ :=
  lineRestrR P ![a,0] ![0,1]

def conicHorizontalRow (P : MvPolynomial (Fin 2) ℝ) (a : ℝ) : Polynomial ℝ :=
  lineRestrR P ![0,a] ![1,0]

lemma eval_conicVerticalRow (P : MvPolynomial (Fin 2) ℝ) (a y : ℝ) :
    (conicVerticalRow P a).eval y = MvPolynomial.eval ![a,y] P := by
  rw [conicVerticalRow,eval_lineRestrR]
  apply congrArg (fun z : Fin 2 → ℝ => MvPolynomial.eval z P)
  funext i
  fin_cases i <;> simp

lemma eval_conicHorizontalRow (P : MvPolynomial (Fin 2) ℝ) (a x : ℝ) :
    (conicHorizontalRow P a).eval x = MvPolynomial.eval ![x,a] P := by
  rw [conicHorizontalRow,eval_lineRestrR]
  apply congrArg (fun z : Fin 2 → ℝ => MvPolynomial.eval z P)
  funext i
  fin_cases i <;> simp

/-- Norm a degree-q polynomial from q+1 bounded conic graphs. Large
pair resultants choose common separated vertical slices; root separation
then permits ordinary interpolation first in Y and then in X. -/
theorem polynomial_bound_of_conic_graph_fits (q : ℕ) (P : MvPolynomial (Fin 2) ℝ)
    (hP : P.totalDegree ≤ q) (b c : Fin (q+1) → Polynomial ℝ)
    (g : Fin (q+1) → ℝ → ℝ) (K V zeta E : ℝ)
    (hK : 1 ≤ K) (hV : 1 ≤ V) (hKV : K ≤ V) (hzeta : 0 ≤ zeta) (hE : 0 ≤ E)
    (hbudget : 96*K^3/V ≤ zeta)
    (hb : ∀ i, (b i).natDegree ≤ 1) (hc : ∀ i, (c i).natDegree ≤ 2)
    (hbK : ∀ i, (b i).supNorm ≤ K)
    (hg : ∀ i, ∀ x ∈ Icc (-1 : ℝ) 1, |g i x| ≤ K)
    (hroot : ∀ i, ∀ x ∈ Icc (-1 : ℝ) 1,
      (g i x)^2+(b i).eval x*g i x+(c i).eval x = 0)
    (hlarge : ∀ i j, i ≠ j → ∃ n, (conicSliceCount q : ℝ)^16*zeta <
      |(conicResultant (b i) (c i) (b j-b i) (c j-c i)).coeff n|)
    (hfit : ∀ i, ∀ x ∈ Icc (-1 : ℝ) 1, |MvPolynomial.eval ![x,g i x] P| ≤ E)
    (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |MvPolynomial.eval ![x,y] P| ≤ ((q : ℝ)+1)^2*E*(V*(1+V))^q*
      ((conicSliceCount q : ℝ)*(1+conicSliceCount q))^q := by
  let R := fun i j => conicResultant (b i) (c i) (b j-b i) (c j-c i)
  have hdegree (i j : Fin (q+1)) (_hij : i ≠ j) : (R i j).natDegree ≤ 4 :=
    natDegree_conicResultant _ _ _ _ (hb i) (hc i)
      ((natDegree_sub_le _ _).trans (max_le (hb j) (hb i)))
      ((natDegree_sub_le _ _).trans (max_le (hc j) (hc i)))
  obtain ⟨u,hu,husep,hgood⟩ := exists_good_conic_slices q zeta hzeta R hdegree hlarge
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hV0 : 0 < V := lt_of_lt_of_le zero_lt_one hV
  have hM : 1 ≤ (conicSliceCount q : ℝ) := by exact_mod_cast (conicSliceCount_ge_two q).trans' (by norm_num : 1 ≤ 2)
  have husepG (k i j : Fin (q+1)) (hij : i ≠ j) : V⁻¹ ≤ |g i (u k)-g j (u k)| := by
    have hres := conic_resultant_eval_le_root_distance (b i) (c i) (b j) (c j) (u k)
      (g i (u k)) (g j (u k)) K hK0.le (hb i) (hb j) (hbK i) (hbK j) (hu k)
      (hg i _ (abs_le.mp (hu k))) (hg j _ (abs_le.mp (hu k)))
      (hroot i _ (abs_le.mp (hu k))) (hroot j _ (abs_le.mp (hu k)))
    have hnum : (96*K^3)*V⁻¹ ≤ zeta := by simpa only [div_eq_mul_inv] using hbudget
    exact le_of_lt ((mul_lt_mul_iff_of_pos_left (by positivity : 0 < 96*K^3)).mp
      (hnum.trans_lt ((hgood k i j hij).trans_le hres)))
  let YB : ℝ := ((q : ℝ)+1)*E*(V*(1+V))^q
  have hYB : 0 ≤ YB := by dsimp only [YB]; positivity
  have hvertical (k : Fin (q+1)) : |MvPolynomial.eval ![u k,y] P| ≤ YB := by
    have hh := polynomial_bound_of_separated_values q (conicVerticalRow P (u k))
      ((natDegree_lineRestrR_le _ _ _).trans hP) (fun i => g i (u k)) V E hV hE
      (fun i => (hg i _ (abs_le.mp (hu k))).trans hKV) (husepG k)
      (fun i => by rw [eval_conicVerticalRow]; exact hfit i _ (abs_le.mp (hu k))) y
    rw [eval_conicVerticalRow] at hh
    exact hh.trans (by dsimp only [YB]; gcongr)
  have hh := polynomial_bound_of_separated_values q (conicHorizontalRow P y)
    ((natDegree_lineRestrR_le _ _ _).trans hP) u (conicSliceCount q) YB hM hYB
    (fun i => (hu i).trans hM) husep
    (fun k => by rw [eval_conicHorizontalRow]; exact hvertical k) x
  rw [eval_conicHorizontalRow] at hh
  calc
    _ ≤ ((q : ℝ)+1)*YB*((conicSliceCount q : ℝ)*(|x|+conicSliceCount q))^q := hh
    _ ≤ ((q : ℝ)+1)*YB*((conicSliceCount q : ℝ)*(1+conicSliceCount q))^q := by gcongr
    _ = _ := by dsimp only [YB]; ring

end

end Submission.Lib.K4ConicFactorNets.ConicFactors
