import Mathlib
import ChallengeDeps
import Submission.Lib.ContactMonopole
import Submission.Lib.FramedMonopole
import Submission.Obl.Weinstein__hessianSpectralWindows
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.MovingCut
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Geometry
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.SpinorEdge

/-! # The spinor coupling and the real Hessian grading -/

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Obl.Weinstein__spinorCouplingGradingDifference
open Estimates Estimates.SpectralBands Estimates.HessianGradient
open Set
open scoped Manifold ContDiff

namespace Submission.Obl.Weinstein__spinorCouplingGradingDifference

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  (r : ℝ) (u : Configuration I M) (t : ℝ)

private theorem window_inclusion {l w : ℝ} (h : l ≤ w) :
    band g r u t (Ico 0 l) ≤ band g r u t (Ico 0 w) := by
  apply Submodule.span_mono
  rintro v ⟨e,he,hv⟩
  exact ⟨e,⟨he.1,he.2.trans_le h⟩,hv⟩

private theorem window_rank_eq {l w : ℝ} (h : l ≤ w) (hg : ∀ e ∈ Ico l w, inGap g r u t e) :
    windowRank g r u t l = windowRank g r u t w := by
  change Module.finrank ℝ (band g r u t (Ico 0 l)) = Module.finrank ℝ (band g r u t (Ico 0 w))
  apply congrArg (fun S : Submodule ℝ (M → Variation) ↦ Module.finrank ℝ S)
  apply le_antisymm (window_inclusion g r u t h)
  apply Submodule.span_le.mpr
  rintro v ⟨e,he,hv⟩
  by_cases hel : e < l
  · exact Submodule.subset_span ⟨e,⟨he.1,hel⟩,hv⟩
  · rw [hg e ⟨le_of_not_gt hel,he.2⟩ v hv]
    exact Submodule.zero_mem _

end Submission.Obl.Weinstein__spinorCouplingGradingDifference

/-- Uniform cost of removing the spinor at fixed connection, counted with the
half-open real grading windows on both paths. -/
theorem Submission.Weinstein.spinorCouplingGradingDifference : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ENat) : WithTop ENat) M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] (a : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (c : Submission.Lib.ContactMonopole.BoxCover I M) (g : Submission.Lib.FramedMonopole.Background a c) (h : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (L : ℝ), 1 ≤ L → ∃ S : ℝ, 0 ≤ S ∧ ∀ (r : ℝ) (u : Submission.Lib.FramedMonopole.Configuration I M) (d k : ℤ), 1 ≤ r → Submission.Lib.FramedMonopole.Solves g h r u → Submission.Lib.FramedMonopole.Pointwise g L r u → Submission.Lib.FramedMonopole.HasGrading g r u d → Submission.Lib.FramedMonopole.HasGrading g r ⟨u.potential, u.curvature, 0⟩ k → |(k : ℝ) - (d : ℝ)| ≤ S * r ^ (3 / 2 : ℝ) := by
  intro E _ _ _ H _ I M _ _ _ _ _ _ _ _ _ _ a c g h L hL
  let _ := background_data g
  let U := 2+2*L
  have hU : 0 ≤ U := by dsimp [U]; linarith
  obtain ⟨C,hC,count⟩ := DiracCounting.band_dimension g h L U hL hU
  let D := 2+4*U
  let Z := 1+D^2
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hC₀ := zero_le_one.trans hC
  refine ⟨C*Z*Real.sqrt Z,by positivity,?_⟩
  intro r u d k hr hu hp hd hk
  let B := 2*U*Real.sqrt r
  let K := 2*B+1
  let W := 1+K
  have hr₀ := zero_le_one.trans hr
  have hsr := Real.one_le_sqrt.mpr hr
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hW : 0 ≤ W := by dsimp [W,K]; positivity
  let R (s w : ℝ) : ℤ := windowRank g r (damped u s) 1 w
  have hc (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (w : ℝ) :
      FiniteDimensional ℝ (band g r (damped u s) 1 (Ico 0 w)) ∧
        (windowRank g r (damped u s) 1 w : ℝ) ≤ C*(r+w^2)*Real.sqrt (r+w^2) := by
    apply count r u 1 hr (right_mem_Icc.mpr zero_le_one) hu hp (damped u s) rfl _ w (Ico 0 w)
    · intro e he
      exact (abs_of_nonneg he.1).trans_le he.2.le
    · intro x
      have eqn : u.spinor x - (damped u s).spinor x = s • u.spinor x := by
        simp only [damped,sub_smul,one_smul,sub_sub_cancel]
      rw [eqn,norm_smul,Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (pointwise_spinor_norm g hL hr hp x)
  obtain ⟨⟨P,hP⟩,ht⟩ := grading_difference_edge g hu.1 hd hk
  have hmono (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : Monotone (R s) := by
    intro l w hlw
    let _ := (hc s hs w).1
    have hfin := Submodule.finrank_mono (window_inclusion g r (damped u s) 1 hlw)
    exact Int.ofNat_le.mpr hfin
  have H := moving_cut_sum (fun s w ↦ inGap g r (damped u s) 1 w) R (B := 2*B) (K := K)
    (by positivity) (by dsimp [K]; linarith) (fun t _ ↦ spinor_edge_cone g hL hr hu hp t)
    (fun _ _ ↦ Int.natCast_nonneg _) hmono
    (fun s _ l w hlw hg ↦ congrArg Nat.cast (window_rank_eq g r (damped u s) 1 hlw hg))
    ht P.node P.width P.first P.last P.mono (fun j ↦
      ⟨(P.gaps j _ (left_mem_Icc.mpr (P.mono j.castSucc_le_succ))).1,
        fun x hx ↦ (P.gaps j x hx).2.1⟩)
  change -R 0 W ≤ P.index R ∧ P.index R ≤ R 1 W at H
  change k-d = P.index R at hP
  rw [← hP] at H
  have low : -(windowRank g r (damped u 0) 1 W : ℝ) ≤ (k:ℝ)-d := by exact_mod_cast H.1
  have high : (k:ℝ)-d ≤ windowRank g r (damped u 1) 1 W := by exact_mod_cast H.2
  have hwidth : W ≤ D*Real.sqrt r := by
    dsimp only [W,K,B,D]
    linarith only [hsr]
  have hR : r+W^2 ≤ Z*r := by
    have hw₂ := (sq_le_sq₀ hW (hW.trans hwidth)).mpr hwidth
    rw [mul_pow, Real.sq_sqrt hr₀] at hw₂
    dsimp only [Z]
    linarith
  have scale : C*(r+W^2)*Real.sqrt (r+W^2) ≤ C*Z*Real.sqrt Z * r^(3/2:ℝ) := by
    calc
      _ ≤ C*(Z*r)*Real.sqrt (Z*r) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hR hC₀) (Real.sqrt_le_sqrt hR)
          (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by
        rw [Real.sqrt_mul hZ,show (3/2:ℝ) = 1+1/2 by norm_num,
          Real.rpow_add (zero_lt_one.trans_le hr), Real.rpow_one, ← Real.sqrt_eq_rpow]
        ring
  exact abs_le.mpr ⟨(neg_le_neg ((hc 0 (left_mem_Icc.mpr zero_le_one) W).2.trans scale)).trans low,
    high.trans ((hc 1 (right_mem_Icc.mpr zero_le_one) W).2.trans scale)⟩
