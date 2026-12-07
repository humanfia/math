-- Adapted from: here:o008
import Submission.Lib.FramedWeitzenbock.SpinorJet

/-! # Pointwise Weitzenböck estimates for framed contact monopoles -/

namespace Submission.Lib.FramedWeitzenbock

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.SpinorFrame Submission.Lib.ContactMonopole
open Submission.Lib.SpinorMaximum
open scoped Manifold ContDiff

noncomputable section

private def gradientSize (v : Fin 3 → Spinor) := Real.sqrt (∑ i, spinPair (v i) (v i))

private theorem gradientSize_sq (v : Fin 3 → Spinor) : gradientSize v ^ 2 = ∑ i, spinPair (v i) (v i) :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ spinPair_nonneg (v i))

private theorem spinJet_norm_le (s : Spinor) (v : Fin 3 → Spinor) :
    ‖(s,v)‖ ≤ Real.sqrt (spinPair s s) + gradientSize v := by
  rw [Prod.norm_def]
  apply max_le
  · exact (spin_norm_le _).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  · apply le_trans _ (le_add_of_nonneg_left (Real.sqrt_nonneg _))
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    exact (spin_norm_le _).trans (Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun j _ ↦ spinPair_nonneg (v j)) (Finset.mem_univ i)))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [I.Boundaryless] [Nonempty M] [MeasurableSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- All framed solutions at sufficiently large scale satisfy the sharp
zeroth-order estimates for both contact spinor components. -/
theorem framed_spinor_bounds (g : Background a c) (h : OneForm I (M := M)) :
    ∃ T L : ℝ, 1 ≤ L ∧ ∀ r (u : Configuration I M), T ≤ r → Solves g h r u → Pointwise g L r u := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let A (x : M) := negativeSpin (g.frame.components a x)
  have hA : ContMDiff I 𝓘(ℝ,SpinEnd) ∞ A :=
    smooth_negativeSpin (fun j ↦ Submission.Lib.ReebFlow.contMDiff_oneForm_apply a (g.frame.vec j))
  obtain ⟨K,hK,hrems⟩ := spinRoughLap_remainders g h
  let C := 4*K+4*K^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hCK : 4*K ≤ C := by dsimp [C]; linarith only [sq_nonneg K]
  obtain ⟨T,L,hL,hcomp⟩ := spinor_scalar_comparison g.frame C hC
  refine ⟨max 1 T,L,hL,?_⟩
  intro r u hr hu
  have hrp : 0 < r := zero_lt_one.trans_le ((le_max_left _ _).trans hr)
  have hL0 := zero_le_one.trans hL
  let s := u.spinor
  let b := g.frame.components u.potential
  let p (x : M) := A x (s x)
  let z (x : M) := spinPair (s x) (s x)
  let y (x : M) := spinPair (p x) (p x)
  let v (x : M) (j : Fin 3) := spinCov g.frame b j s x
  let G (x : M) := gradientSize (v x)
  have hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ s := hu.1
  have hb (j : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ b x j) :=
    Submission.Lib.ReebFlow.contMDiff_oneForm_apply u.potential (g.frame.vec j)
  have hp : ContMDiff I 𝓘(ℝ,Spinor) ∞ p := spinEval_smooth hA hs
  have hyz (x : M) : 0 ≤ z x ∧ 0 ≤ y x := ⟨spinPair_nonneg _,spinPair_nonneg _⟩
  have hpz (x : M) : spinPair (p x) (s x) = y x := by
    have he := negativeSpin_pair (n := g.frame.components a x) (p x) (s x)
    rw [show p x = negativeSpin (g.frame.components a x) (s x) from rfl,
      negativeSpin_idem (g.unit x)] at he
    exact he.symm
  have hineq (x : M) :
      (G x)^2 + 2*r*z x*(z x-1)-C*z x ≤ frameScalarLap g.frame z x ∧
      2*r*(z x+1)*y x-C*Real.sqrt (y x)*(Real.sqrt (z x)+G x) ≤ frameScalarLap g.frame y x := by
    obtain ⟨e,d,he,hd,hΔ,hΔp⟩ := hrems r u hu x
    change spinRoughLap g.frame b s x = r • ((z x-1) • s x + (2:ℝ) • p x) + e at hΔ
    change spinRoughLap g.frame b p x = (r*(z x+1)) • p x + d at hΔp
    have hbound (t q : Spinor) (hq : ‖q‖ ≤ K*‖(s x,v x)‖) :
        |spinPair q t| ≤ 2*Real.sqrt (spinPair t t)*(K*(Real.sqrt (z x)+G x)) := calc
      _ ≤ 2*‖q‖*‖t‖ := spinPair_bound q t
      _ = 2*‖t‖*‖q‖ := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (spin_norm_le t) (by norm_num))
        (hq.trans (mul_le_mul_of_nonneg_left (spinJet_norm_le _ _) hK)) (norm_nonneg _)
        (by positivity)
    have hE := (neg_le_abs (spinPair e (s x))).trans (hbound (s x) e he)
    have hD := (neg_le_abs (spinPair d (p x))).trans (hbound (p x) d hd)
    change -spinPair e (s x) ≤ 2*Real.sqrt (z x)*(K*(Real.sqrt (z x)+G x)) at hE
    change -spinPair d (p x) ≤ 2*Real.sqrt (y x)*(K*(Real.sqrt (z x)+G x)) at hD
    constructor
    · change _ ≤ frameScalarLap g.frame (fun x ↦ spinPair (s x) (s x)) x
      rw [spinPair_laplacian g.frame b hb hs,hΔ]
      simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,hpz]
      change _ ≤ 2*(∑ i, spinPair (v x i) (v x i)) +
        2*(r*((z x-1)*z x+2*y x)+spinPair e (s x))
      rw [← gradientSize_sq]
      change _ ≤ 2*(G x)^2 + _
      have hroot : K^2*(Real.sqrt (z x))^2 = K^2*z x := by rw [Real.sq_sqrt (hyz x).1]
      have hroot' : K*(Real.sqrt (z x))^2 = K*z x := by rw [Real.sq_sqrt (hyz x).1]
      dsimp only [C]
      nlinarith only [hE,sq_nonneg (G x-2*K*Real.sqrt (z x)),
        hroot,hroot',mul_nonneg hrp.le (hyz x).2]
    · change _ ≤ frameScalarLap g.frame (fun x ↦ spinPair (p x) (p x)) x
      rw [spinPair_laplacian g.frame b hb hp,hΔp]
      simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul]
      have hgrad : 0 ≤ ∑ j, spinPair (spinCov g.frame b j p x) (spinCov g.frame b j p x) :=
        Finset.sum_nonneg fun _ _ ↦ spinPair_nonneg _
      have hcoef : (4*K)*(Real.sqrt (y x)*(Real.sqrt (z x)+G x)) ≤ C*(Real.sqrt (y x)*(Real.sqrt (z x)+G x)) := mul_le_mul_of_nonneg_right hCK
        (mul_nonneg (Real.sqrt_nonneg (y x)) (add_nonneg (Real.sqrt_nonneg (z x)) (Real.sqrt_nonneg _ : 0 ≤ G x)))
      change _ ≤ 2*_+2*(r*(z x+1)*y x+spinPair d (p x))
      nlinarith only [hD,hgrad,hcoef]
  have hall := hcomp r z y G ((le_max_right _ _).trans hr) (spinPair_smooth hs hs)
    (spinPair_smooth hp hp) hyz (fun x ↦ (hineq x).1) (fun x ↦ (hineq x).2)
  intro x
  have hneg := negativeSpin_square (g.unit x) (s x)
  change y x = (realPair (u.spinor x) (u.spinor x) -
    ∑ j, g.frame.components a x j * moment j (u.spinor x))/2 at hneg
  have hn := (hyz x).2.trans_eq hneg
  have hy : beta g u x^2 = y x := (Real.sq_sqrt hn).trans hneg.symm
  have hval : realPair (u.spinor x) (u.spinor x) = z x := (spinPair_value _ _).symm
  have hupper : (realPair (u.spinor x) (u.spinor x) +
      ∑ j, g.frame.components a x j * moment j (u.spinor x))/2 ≤ z x := by
    linarith only [hval,hn]
  have hz : alpha g u x^2 ≤ z x := calc
    _ ≤ (Real.sqrt (z x))^2 := (sq_le_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mpr
      (Real.sqrt_le_sqrt hupper)
    _ = _ := Real.sq_sqrt (hyz x).1
  constructor
  · have ha := hz.trans (hall x).1
    have hnon : 0 ≤ L/r := div_nonneg hL0 hrp.le
    have hsq : alpha g u x ^ 2 ≤ (1+L/r)^2 := ha.trans (by nlinarith only [hnon,sq_nonneg (L/r)])
    exact (abs_le.mp (abs_le_of_sq_le_sq hsq (by positivity))).2
  · rw [hy]
    exact (hall x).2.trans (add_le_add_left (mul_le_mul_of_nonneg_left (max_le_max_left 0
      (sub_le_sub_left hz 1)) (div_nonneg hL0 hrp.le)) _)

end
end Submission.Lib.FramedWeitzenbock
