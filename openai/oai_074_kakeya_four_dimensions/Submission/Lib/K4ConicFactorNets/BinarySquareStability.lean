/- Adapted from: here:o267
   Session x1028, commit 44cb49b0, Submission/Obl/k4_original_potential_reference_completion/BinarySquareStability.lean.
   General conic-factor library export; the proofs are our own. -/
import Submission.Lib.K4ConicFactorNets.BinaryQuarticNorming
import Submission.Lib.K4ConicFactorNets.BinarySquareDiscriminant

namespace Submission.Lib.K4ConicFactorNets.ConicFactors

noncomputable section

/-- A quantitative nonsquare estimate. A nonsingular binary quadratic
cannot have a tiny product with a squared linear form equal to a square.
Every loss is a fixed power; no lower bound on one chosen linear
coefficient, and no root selection, enters the estimate. -/
theorem exists_binary_square_stability :
    ∃ C : ℝ, 0 < C ∧ ∀ (s d : Fin 3 → ℝ) (r v A eps : ℝ),
      1 ≤ A → 0 ≤ eps → (∀ i, |s i| ≤ A) → (∀ i, |d i| ≤ A) →
      |r| ≤ A → |v| ≤ A →
      (∀ i, |squareDifferenceCoefficients s d v r i| ≤ eps) →
      (binaryDisc d)^2 * (r^2+v^2)^12 ≤ C*A^46*eps := by
  let C : ℝ := 400*32^6*21^4*80
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro s d r v A eps hA heps hs hd hr hv hf
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hA7 : 1 ≤ A^7 := one_le_pow₀ hA
  have hA37 : A^3 ≤ A^7 := pow_le_pow_right₀ hA (by omega)
  let n : ℝ := r^2+v^2
  let sp := rotateBinary s r v
  let dp := n^2 • rotateBinary d r v
  let H : ℝ := 32*A^7
  let e : ℝ := 21^4*80*eps*A^4
  have hH : 1 ≤ H := by dsimp only [H]; nlinarith only [hA7]
  have he : 0 ≤ e := by dsimp only [e]; positivity
  have hn : 0 ≤ n := by dsimp only [n]; positivity
  have hr2 : r^2 ≤ A^2 := by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg r) hA0).mpr hr
  have hv2 : v^2 ≤ A^2 := by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg v) hA0).mpr hv
  have hn2 : n^2 ≤ 4*A^4 := by
    have hnmax : n ≤ 2*A^2 := by dsimp only [n]; linarith only [hr2,hv2]
    have hh := (sq_le_sq₀ hn (by positivity : 0 ≤ 2*A^2)).mpr hnmax
    nlinarith only [hh]
  have hsp (i : Fin 3) : |sp i| ≤ H := by
    have hh := rotateBinary_bound s hA0 hs hr hv i
    change |rotateBinary s r v i| ≤ 32*A^7
    nlinarith only [hh,hA37,pow_nonneg hA0 7]
  have hdp (i : Fin 3) : |dp i| ≤ H := by
    change |n^2 * rotateBinary d r v i| ≤ 32*A^7
    rw [abs_mul, abs_of_nonneg (sq_nonneg n)]
    have hh := rotateBinary_bound d hA0 hd hr hv i
    calc
      _ ≤ (4*A^4)*(6*A^3) := mul_le_mul hn2 hh (abs_nonneg _) (by positivity)
      _ ≤ 32*A^7 := by nlinarith only [pow_nonneg hA0 7]
  have hfit : ∀ i, |squareDifferenceCoefficients sp dp 0 1 i| ≤ e :=
    squareDifference_rotate_bound s d r v A eps hA0 heps hr hv hf
  have he0 : (sp 0)^2 ≤ e := by
    simpa [squareDifferenceCoefficients, abs_of_nonneg (sq_nonneg (sp 0))] using hfit 0
  have he2 : |(sp 1)^2+2*sp 0*sp 2-dp 0| ≤ e := by
    simpa [squareDifferenceCoefficients] using hfit 2
  have he3 : |2*sp 1*sp 2-dp 1| ≤ e := by
    simpa [squareDifferenceCoefficients] using hfit 3
  have he4 : |(sp 2)^2-dp 2| ≤ e := by
    simpa [squareDifferenceCoefficients] using hfit 4
  have hh := binary_discriminant_sq_le (sp 0) (sp 1) (sp 2) (dp 0) (dp 1) (dp 2) H e
    hH he (hsp 0) (hsp 1) (hsp 2) (hdp 0) (hdp 1) (hdp 2) he0 he2 he3 he4
  change (binaryDisc dp)^2 ≤ 400*H^6*e at hh
  have hdisc : binaryDisc dp = n^6*binaryDisc d := by
    dsimp only [dp]
    rw [binaryDisc_smul, binaryDisc_rotate]
    dsimp only [n]
    ring
  rw [hdisc] at hh
  convert hh using 1 <;> dsimp only [C,H,e,n] <;> ring

end

end Submission.Lib.K4ConicFactorNets.ConicFactors
