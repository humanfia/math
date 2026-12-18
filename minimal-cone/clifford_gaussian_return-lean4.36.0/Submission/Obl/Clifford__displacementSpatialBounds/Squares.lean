import Submission.Obl.Clifford__displacementSpatialBounds.Evolution

/-! # Sum of squares estimate for the parabolic operator -/
open Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordElliptic
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__displacementSpatialBounds.Flow

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : I → E → Symb E} {u v : I → E → ℝ} {K : Set E} {n : ℕ}
    {x : E} {g h : E → ℝ} {c : ℝ}

def squares (S : Finset (Fin n → E)) (g : E → ℝ) (x : E) :=
  ∑ z ∈ S, (compJet z g x)^2

def velocitySum (S : Finset (Fin n → E)) (g h : E → ℝ) (x : E) :=
  ∑ z ∈ S, 2 * compJet z g x * compJet z h x

theorem squares_sm (S : Finset (Fin n → E)) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (squares S g) x :=
  ContDiffAt.sum fun z _ => (jet_sm hg z).pow 2

theorem squares_le (S : Finset (Fin n → E)) (hg : ContDiffAt ℝ ∞ g x) :
    squares S g x ≤ (∑ z ∈ S, 2 * ‖ev z‖^2) * size n g x ^ 2 ∧
    ‖fderiv ℝ (squares S g) x‖ ≤ (∑ z ∈ S, 2 * ‖ev z‖^2) * size n g x * size (n+1) g x := by
  unfold squares
  rw [fderiv_fun_sum (fun z _ => ((jet_sm hg z).pow 2).differentiableAt (by simp)),
    Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
  constructor
  · apply Finset.sum_le_sum
    intro z _
    have h := pow_le_pow_left₀ (abs_nonneg _) (val_grad hg z).1 2
    rw [sq_abs,mul_pow] at h
    exact h.trans (by nlinarith [mul_nonneg (sq_nonneg ‖ev z‖) (sq_nonneg (size n g x))])
  · apply (norm_sum_le ..).trans
    apply Finset.sum_le_sum
    intro z _
    have h := (jet_sm hg z).differentiableAt (by simp)
    simp only [sq,fderiv_fun_mul h h]
    apply (norm_add_le ..).trans
    rw [norm_smul,Real.norm_eq_abs]
    obtain ⟨h₁,_,h₂⟩ := val_grad hg z
    have hb := mul_le_mul h₁ h₂ (norm_nonneg _) ((abs_nonneg _).trans h₁)
    exact (add_le_add hb hb).trans_eq (by ring)

theorem heat_square {a : E → Symb E} (hg : ContDiffAt ℝ ∞ g x) :
    heat a (fun y => g y ^ 2) (fun y => 2 * g y * h y) x =
      2 * a x ((fderiv ℝ g x).smulRight (fderiv ℝ g x)) + 2 * g x * heat a g h x := by
  simp only [sq,heat,Pi.add_apply,op,dd_mul hg hg,map_add,map_smul,smul_eq_mul]
  ring

theorem heat_squares {a : E → Symb E} {S : Finset (Fin n → E)}
    (hg : ContDiffAt ℝ ∞ g x) :
    heat a (squares S g) (velocitySum S g h) x =
      ∑ z ∈ S, (2 * a x ((fderiv ℝ (compJet z g) x).smulRight (fderiv ℝ (compJet z g) x)) +
        2 * compJet z g x * heat a (compJet z g) (compJet z h) x) := by
  unfold squares velocitySum
  rw [heat,Pi.add_apply,op_sum S (fun z _ => (jet_sm hg z).pow 2),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ => heat_square (jet_sm hg z)

/-- A finite collection of directions which measure a tensor and its derivative.
The constants are independent of the position and the member of the family. -/
structure Control (A : I → E → Symb E) (K : Set E) (u v : I → E → ℝ)
    (S : Finset (Fin n → E)) (a b C : ℝ) : Prop where
  pos : 0 < a
  grad : 0 < b
  const : 0 ≤ C
  lo : ∀ i, ∀ x ∈ K, a * size n (u i) x ^ 2 ≤ squares S (u i) x
  hi : ∀ i, ∀ x ∈ K, squares S (u i) x ≤ C * size n (u i) x ^ 2
  der : ∀ i, ∀ x ∈ K, ‖fderiv ℝ (squares S (u i)) x‖ ≤
    C * size n (u i) x * size (n+1) (u i) x
  est : ∀ i, ∀ x ∈ K, b * size (n+1) (u i) x ^ 2 -
    C * (1 + size n (u i) x ^ 2) ≤
      heat (A i) (squares S (u i)) (velocitySum S (u i) (v i)) x

theorem control [FiniteDimensional ℝ E] (hA : Uniform A K c)
    (hu : Near K u) (hh : ∀ z : Fin n → E, ∃ D : ℝ, 0 ≤ D ∧ ∀ i, ∀ x ∈ K,
      |heat (A i) (compJet z (u i)) (compJet z (v i)) x| ≤
        D * (1 + size n (u i) x + size (n+1) (u i) x)) :
    ∃ (S : Finset (Fin n → E)) (a b C : ℝ), Control A K u v S a b C := by
  obtain ⟨S,a,b,ha,hb,hs,hg⟩ := frame E n
  choose D hD h using hh
  let M := ∑ z ∈ S, 2 * ‖ev z‖^2
  let N := ∑ z ∈ S, 2 * (‖ev z‖ * D z)
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => by positivity
  have hN : 0 ≤ N := Finset.sum_nonneg fun z _ => by have := hD z; positivity
  have hc := hA.pos
  obtain ⟨R,hR,hr⟩ := absorb (show 0 < 2*c*b by positivity) hN
  have hsm (i) (x) (hx : x ∈ K) := (hu i x hx).self_of_nhds
  refine ⟨S,a,2*c*b/2,max M R,ha,by positivity,le_max_of_le_left hM,
    fun i x _ => hs (iteratedFDeriv ℝ n (u i) x),?_,?_,?_⟩
  · intro i x hx
    exact (squares_le S (hsm i x hx)).1.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · intro i x hx
    exact (squares_le S (hsm i x hx)).2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
        (norm_nonneg _))
  intro i x hx
  let r := size n (u i) x
  let t := size (n+1) (u i) x
  refine le_trans (sub_le_sub le_rfl
    (mul_le_mul_of_nonneg_right (le_max_right M R) (by positivity))) ((hr r t).trans ?_)
  rw [heat_squares (hsm i x hx)]
  have hl := hg (fderiv ℝ (iteratedFDeriv ℝ n (u i)) x)
  rw [norm_fderiv_iteratedFDeriv] at hl
  rw [mul_assoc (2*c)]
  apply le_trans (sub_le_sub (mul_le_mul_of_nonneg_left hl (by positivity)) le_rfl)
  unfold N
  rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro z _
  obtain ⟨h₁,h₂,_⟩ := val_grad (hsm i x hx) z
  rw [← h₂,sub_eq_add_neg]
  apply add_le_add
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA.lower i x hx _) (by norm_num)
  · apply neg_le_of_abs_le
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have he := mul_le_mul h₁ (h z i x hx) (abs_nonneg _) ((abs_nonneg _).trans h₁)
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (by unfold r t; ring)

end Submission.Obl.Clifford__displacementSpatialBounds.Flow
