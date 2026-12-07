-- Adapted from: here:o008
import Submission.Lib.FramedWeitzenbock.DiracSquare
import Submission.Lib.FramedWeitzenbock.SpinReaction

namespace Submission.Lib.FramedWeitzenbock

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.SpinorFrame Submission.Lib.ContactMonopole
open Submission.Lib.SpinorMaximum
open Set Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

abbrev SpinorJet := Spinor × (Fin 3 → Spinor)

private theorem compact_jet_bound {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (e : M → SpinorJet → Spinor) (hc : Continuous (Function.uncurry e))
    (hs : ∀ x (k : ℝ) v, e x (k • v) = k • e x v) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x v, ‖e x v‖ ≤ K*‖v‖ := by
  obtain ⟨B,hB⟩ := (isCompact_univ.prod (isCompact_closedBall (0 : SpinorJet) 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max 0 B,le_max_left _ _,fun x v ↦ ?_⟩
  by_cases hv : v = 0
  · subst v
    have h := hs x 0 0
    simp only [zero_smul] at h
    simp [h]
  have hpos := norm_pos_iff.mpr hv
  let w := ‖v‖⁻¹ • v
  have hw : w ∈ closedBall (0 : SpinorJet) 1 := by
    simp [w,norm_smul,ne_of_gt hpos]
  have heq : ‖v‖ • w = v := by simp [w,smul_smul,hpos.ne']
  have hBw := hB (x,w) ⟨mem_univ _,hw⟩
  calc
    ‖e x v‖ = ‖‖v‖ • e x w‖ := congrArg norm ((congrArg (e x) heq.symm).trans (hs x _ w))
    _ = ‖e x w‖*‖v‖ := by rw [norm_smul,Real.norm_of_nonneg hpos.le,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hBw.trans (le_max_right _ _)) hpos.le

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] (f : Frame I M)

theorem smooth_frame_curl [CompleteSpace E] (h : OneForm I (M := M)) (j : Fin 3) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ f.curl (f.components h) x j) := by
  have hc (k : Fin 3) := Submission.Lib.ReebFlow.contMDiff_oneForm_apply h (f.vec k)
  exact ((frame_deriv_smooth f (hc _) _).sub (frame_deriv_smooth f (hc _) _)).sub
    (ContMDiff.sum fun k _ ↦ (frame_bracket_smooth f _ _ k).mul (hc k))

def diracRemainder (h : OneForm I (M := M)) (x : M) (v : SpinorJet) : Spinor :=
    (∑ i, cliffL i ((f.deriv i (diracCorrection f) x) v.1 + diracCorrection f x (v.2 i))) -
    (∑ i, cliffL i (∑ k, f.bracket (i+1) (i+2) k x • v.2 k)) -
    spinCliffImag (f.curl (f.components h) x) v.1

omit [IsManifold I ∞ M] in
private theorem continuous_spinEnd_eval {X : Type*} [TopologicalSpace X] {A : X → SpinEnd}
    {v : X → Spinor} (hA : Continuous A) (hv : Continuous v) :
    Continuous (fun x ↦ A x (v x)) := (spinEval.continuous.comp hA).clm_apply hv

theorem diracRemainder_continuous [CompleteSpace E] (h : OneForm I (M := M)) :
    Continuous (Function.uncurry (diracRemainder f h)) := by
  let U := M × SpinorJet
  let p : U → M := Prod.fst
  let s : U → Spinor := fun q ↦ q.2.1
  let ds (i : Fin 3) : U → Spinor := fun q ↦ q.2.2 i
  have hp : Continuous p := continuous_fst
  have hs : Continuous s := continuous_fst.comp continuous_snd
  have hd (i) : Continuous (ds i) := (continuous_apply i).comp (continuous_snd.comp continuous_snd)
  let Z := diracCorrection f
  have hZ : ContMDiff I 𝓘(ℝ,SpinEnd) ∞ Z := smooth_diracCorrection f
  have h₁ (i : Fin 3) : Continuous (fun q : U ↦ (f.deriv i Z (p q)) (s q)) :=
    continuous_spinEnd_eval ((frame_deriv_smooth f hZ i).continuous.comp hp) hs
  have h₂ (i : Fin 3) : Continuous (fun q : U ↦ Z (p q) (ds i q)) :=
    continuous_spinEnd_eval (hZ.continuous.comp hp) (hd i)
  have h₃ (i j : Fin 3) : Continuous (fun q : U ↦ f.bracket (i+1) (i+2) j (p q) • ds j q) :=
    ((frame_bracket_smooth f _ _ j).continuous.comp hp).smul (hd j)
  have h₄ : Continuous (fun x ↦ spinCliffImag (f.curl (f.components h) x)) :=
    (smooth_spinCliffImag (smooth_frame_curl f h)).continuous
  have h₅ : Continuous (fun q : U ↦ (spinCliffImag (f.curl (f.components h) (p q))) (s q)) :=
    continuous_spinEnd_eval (h₄.comp hp) hs
  have hleft := continuous_finsetSum Finset.univ (fun (i : Fin 3) _ ↦
    (cliffL i).continuous.comp ((h₁ i).add (h₂ i)))
  have hright := continuous_finsetSum Finset.univ (fun (i : Fin 3) _ ↦ (cliffL i).continuous.comp
    (continuous_finsetSum Finset.univ (fun (j : Fin 3) _ ↦ h₃ i j)))
  exact (hleft.sub hright).sub h₅

theorem diracRemainder_homogeneous (h : OneForm I (M := M)) (x : M) (k : ℝ) (v : SpinorJet) :
    diracRemainder f h x (k • v) = k • diracRemainder f h x v := by
  have he (A : SpinEnd) (w : Spinor) : A (k • w) = k • A w := (A.restrictScalars ℝ).map_smul k w
  have hb (i : Fin 3) :
      (∑ j, f.bracket (i+1) (i+2) j x • (k • v.2 j)) =
        k • ∑ j, f.bracket (i+1) (i+2) j x • v.2 j := by
    rw [Finset.smul_sum]
    simp only [smul_comm k]
  simp only [diracRemainder,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,he,hb,← smul_add,
    ← Finset.smul_sum,← smul_sub]

variable [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}

theorem spinRoughLap_solution [FiniteDimensional ℝ E] [I.Boundaryless]
    (g : Background a c) (h : OneForm I (M := M)) {u : Configuration I M} {r : ℝ}
    (hu : Solves g h r u) (x : M) :
    let s := u.spinor x
    let n := g.frame.components a x
    let v (j : Fin 3) := spinCov g.frame (g.frame.components u.potential) j u.spinor x
    spinRoughLap g.frame (g.frame.components u.potential) u.spinor x =
      r • ((spinPair s s-1) • s + (2:ℝ) • negativeSpin n s) +
        diracRemainder g.frame h x (s,v) := by
  dsimp only
  let f := g.frame
  let s := u.spinor x
  let v (j : Fin 3) := spinCov f (f.components u.potential) j u.spinor x
  let n := f.components a x
  let t := f.curl (f.components h) x
  have hmag : (∑ i, cliffL i (imagCoeff (f.magnetic u.curvature x i) • s)) =
      spinCliffImag (fun j ↦ r*(moment j s-n j)+t j) s := by
    simp only [map_smul,spinCliffImag,sum_apply,smul_apply,hu.2.2.2, f,s,n,t]
  rw [spinRoughLap_eq g.frame hu.2.1 hu.1 hu.2.2.1]
  dsimp only [diracRemainder]
  simp only [map_add,Finset.sum_add_distrib]
  change _ - (_ + ∑ i, cliffL i (imagCoeff (f.magnetic u.curvature x i) • s)) = _
  rw [hmag,spin_reaction_split]
  dsimp only [f,s,n,t]
  abel

omit [MeasurableSpace M] in
/-- Applying a moving endomorphism to a spinor differentiates its two
coefficients in each direction, producing only lower-order terms. -/
theorem spinRoughLap_end (A : M → SpinEnd) (hA : ContMDiff I 𝓘(ℝ,SpinEnd) ∞ A)
    {b : M → Fin 3 → ℝ} (hb : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ b x j))
    {s : M → Spinor} (hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ s) (x : M) :
    spinRoughLap f b (fun y ↦ A y (s y)) x =
      A x (spinRoughLap f b s x) +
      ∑ j, ((f.deriv j (f.deriv j A) x) (s x) + (2:ℝ) • (f.deriv j A x) (spinCov f b j s x)) := by
  have hd (j : Fin 3) := frame_deriv_smooth f hA j
  have hcov (j : Fin 3) := spinCov_smooth f hb hs j
  have he (j : Fin 3) : spinCov f b j (fun y ↦ A y (s y)) =
      fun y ↦ (f.deriv j A y) (s y) + A y (spinCov f b j s y) := funext (spinCov_end f A hA hs j)
  unfold spinRoughLap
  rw [map_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [he,spinCov_add f (spinEval_smooth (hd j) hs) (spinEval_smooth hA (hcov j)),
    spinCov_end f _ (hd j) hs,spinCov_end f A hA (hcov j)]
  rw [show (2:ℝ) = 1+1 by norm_num,add_smul,one_smul]
  abel

omit [MeasurableSpace M] in
theorem spinPair_laplacian (b : M → Fin 3 → ℝ) (hb : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ b x j))
    {s : M → Spinor} (hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ s) (x : M) :
    frameScalarLap f (fun y ↦ spinPair (s y) (s y)) x =
      2*(∑ i, spinPair (spinCov f b i s x) (spinCov f b i s x)) +
        2*spinPair (spinRoughLap f b s x) (s x) := by
  let v (i : Fin 3) := spinCov f b i s
  have dv (i : Fin 3) : ContMDiff I 𝓘(ℝ,Spinor) ∞ (v i) := spinCov_smooth f hb hs i
  have hd (i : Fin 3) : f.deriv i (fun y ↦ spinPair (s y) (s y)) =
      fun y ↦ spinPair (v i y) (s y) + spinPair (s y) (v i y) :=
    funext (spinPair_deriv f b hs hs i)
  have hsum : spinPair (spinRoughLap f b s x) (s x) =
      ∑ i, spinPair (spinCov f b i (v i) x) (s x) := by
    simp only [spinRoughLap,map_sum,sum_apply,v]
  rw [hsum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [hd,frame_deriv_add f (spinPair_smooth (dv j) hs) (spinPair_smooth hs (dv j)),
    spinPair_deriv f b (dv j) hs,spinPair_deriv f b hs (dv j),
    spinPair_comm (s x) (spinCov f b j (v j) x)]
  change _ = 2*spinPair (v j x) (v j x) + _
  ring

private def projectedRemainder (A : M → SpinEnd) (e : M → SpinorJet → Spinor)
    (x : M) (v : SpinorJet) : Spinor :=
  A x (e x v) + ∑ i, ((f.deriv i (f.deriv i A) x) v.1 + (2:ℝ) • (f.deriv i A x) (v.2 i))

omit [MeasurableSpace M] in
private theorem projectedRemainder_continuous {A : M → SpinEnd} (hA : ContMDiff I 𝓘(ℝ,SpinEnd) ∞ A)
    {e : M → SpinorJet → Spinor} (he : Continuous (Function.uncurry e)) :
    Continuous (Function.uncurry (projectedRemainder f A e)) := by
  let U := M × SpinorJet
  let p : U → M := Prod.fst
  let s : U → Spinor := fun q ↦ q.2.1
  let ds (i : Fin 3) : U → Spinor := fun q ↦ q.2.2 i
  have hp : Continuous p := continuous_fst
  have hs : Continuous s := continuous_fst.comp continuous_snd
  have hd (i) : Continuous (ds i) := (continuous_apply i).comp (continuous_snd.comp continuous_snd)
  have h₀ : Continuous (fun q : U ↦ A (p q) (e (p q) q.2)) :=
    continuous_spinEnd_eval (hA.continuous.comp hp) he
  have h₁ (i : Fin 3) : Continuous (fun q : U ↦ (f.deriv i (f.deriv i A) (p q)) (s q)) :=
    continuous_spinEnd_eval ((frame_deriv_smooth f (frame_deriv_smooth f hA i) i).continuous.comp hp) hs
  have h₂ (i : Fin 3) : Continuous (fun q : U ↦ (f.deriv i A (p q)) (ds i q)) :=
    continuous_spinEnd_eval ((frame_deriv_smooth f hA i).continuous.comp hp) (hd i)
  exact h₀.add (continuous_finsetSum Finset.univ fun i _ ↦ (h₁ i).add ((h₂ i).const_smul (2:ℝ)))

omit [MeasurableSpace M] in
private theorem projectedRemainder_homogeneous (A : M → SpinEnd) (e : M → SpinorJet → Spinor)
    (he : ∀ x (k : ℝ) v, e x (k • v) = k • e x v) (x : M) (k : ℝ) (v : SpinorJet) :
    projectedRemainder f A e x (k • v) = k • projectedRemainder f A e x v := by
  have hT (T : SpinEnd) (w : Spinor) : T (k • w) = k • T w := (T.restrictScalars ℝ).map_smul k w
  simp only [projectedRemainder,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,he,hT,smul_add,Finset.smul_sum,
    smul_comm (2:ℝ) k]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The remainders of both spinor equations are bounded uniformly in the
solution by the size of its covariant one-jet. -/
theorem spinRoughLap_remainders [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M]
    (g : Background a c) (h : OneForm I (M := M)) :
    let A := fun x ↦ negativeSpin (g.frame.components a x)
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (r : ℝ) (u : Configuration I M), Solves g h r u → ∀ x,
      let b := g.frame.components u.potential
      let s := u.spinor x
      let p := fun y ↦ A y (u.spinor y)
      let z := spinPair s s
      let J : SpinorJet := (s,fun i ↦ spinCov g.frame b i u.spinor x)
      ∃ e e' : Spinor, ‖e‖ ≤ K*‖J‖ ∧ ‖e'‖ ≤ K*‖J‖ ∧
        spinRoughLap g.frame b u.spinor x = r • ((z-1) • s + (2:ℝ) • p x) + e ∧
        spinRoughLap g.frame b p x = (r*(z+1)) • p x + e' := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let A (x : M) := negativeSpin (g.frame.components a x)
  have hA := smooth_negativeSpin (fun j ↦ Submission.Lib.ReebFlow.contMDiff_oneForm_apply a (g.frame.vec j))
  let R := diracRemainder g.frame h
  let Q := projectedRemainder g.frame A R
  have hRc := diracRemainder_continuous g.frame h
  have hRs := diracRemainder_homogeneous g.frame h
  obtain ⟨K,hK,hR⟩ := compact_jet_bound R hRc hRs
  obtain ⟨B,_,hQ⟩ := compact_jet_bound Q (projectedRemainder_continuous g.frame hA hRc)
    (projectedRemainder_homogeneous g.frame A R hRs)
  refine ⟨max K B,hK.trans (le_max_left _ _),?_⟩
  intro r u hu x
  let s := u.spinor x
  let b := g.frame.components u.potential
  let J : SpinorJet := (s,fun i ↦ spinCov g.frame b i u.spinor x)
  let z := spinPair s s
  refine ⟨R x J,Q x J,(hR x J).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg J)),
    (hQ x J).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg J)),?_,?_⟩
  · exact spinRoughLap_solution g h hu x
  · have hj : A x (A x s) = A x s := negativeSpin_idem (g.unit x) s
    have hrsm (k : ℝ) (v : Spinor) : A x (k • v) = k • A x v := ((A x).restrictScalars ℝ).map_smul k v
    have act : A x (r • ((z-1) • s + (2:ℝ) • A x s)) = (r*(z+1)) • A x s := by
      rw [hrsm,map_add,hrsm,hrsm,hj,← add_smul,smul_smul]
      congr 1
      ring
    change spinRoughLap g.frame b (fun y ↦ A y (u.spinor y)) x = _ 
    have hb (j : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ b y j) :=
      Submission.Lib.ReebFlow.contMDiff_oneForm_apply u.potential (g.frame.vec j)
    have h0 : spinRoughLap g.frame b u.spinor x = r • ((z-1) • s+(2:ℝ) • A x s)+R x J :=
      spinRoughLap_solution g h hu x
    rw [spinRoughLap_end g.frame A hA (b := b) hb hu.1 x,h0,map_add]
    change A x (r • ((z-1) • s+(2:ℝ) • A x s)) + A x (R x J) + _ = _ 
    rw [act,add_assoc]
    rfl

end
end Submission.Lib.FramedWeitzenbock
