-- Adapted from: here:o008
import Submission.Lib.FramedDiracContinuation.DiracWeight

/-! # Carleman estimate on a collar of a regular level set -/

noncomputable section

namespace Submission.Lib.FramedDiracContinuation

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.FramedWeitzenbock
open Submission.Lib.SpinorFrame (cliffL cliffL_apply)
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

def profile (k l : ℝ) (t : ℝ) := k/2*(t-l)^2 - (t-l)
def slope (k l : ℝ) (t : ℝ) := k*(t-l)-1

private theorem profile_deriv (k l t : ℝ) : HasDerivAt (profile k l) (slope k l t) t := by
  have h := (hasDerivAt_id t).sub_const l
  convert! (((h.pow 2).const_mul (k/2)).sub h) using 1
  dsimp [profile,slope]
  ring

private theorem slope_deriv (k l t : ℝ) : HasDerivAt (slope k l) k t := by
  convert! ((((hasDerivAt_id t).sub_const l).const_mul k).sub_const 1) using 1
  simp

def slopeField (ρ : C^∞⟮I,M;ℝ⟯) (k l : ℝ) : C^∞⟮I,M;ℝ⟯ :=
  composeReal (slope k l) (by unfold slope; fun_prop) ρ

def expo (ρ : C^∞⟮I,M;ℝ⟯) (k l c τ : ℝ) : C^∞⟮I,M;ℝ⟯ :=
  composeReal (fun t => Real.exp (τ*(profile k l t-c))) (by unfold profile; fun_prop) ρ

def shift (f : Frame I M) (ρ : C^∞⟮I,M;ℝ⟯) (k l : ℝ) : C^∞⟮I,M;ℝ⟯ :=
  slopeField ρ k l * normSquare (grad f ρ)

theorem shift_apply (f : Frame I M) (ρ : C^∞⟮I,M;ℝ⟯) (k l : ℝ) (x : M) :
    shift f ρ k l x = slope k l (ρ x) * normSquare (grad f ρ) x := rfl

theorem along_shift (f : Frame I M) (ρ : C^∞⟮I,M;ℝ⟯) (k l : ℝ) (x : M) :
    along f (grad f ρ) (shift f ρ k l) x = k*(normSquare (grad f ρ) x)^2 +
      slope k l (ρ x) * along f (grad f ρ) (normSquare (grad f ρ)) x := by
  have hs (i : Fin 3) : grad f (slopeField ρ k l) i x = k*grad f ρ i x :=
    grad_compose f _ ρ i x (slope_deriv ..)
  simp only [along_apply,shift,grad_prod,hs,Fin.sum_univ_three,normSquare_apply]
  change _ = _ + slopeField ρ k l x * _
  ring

omit [IsManifold I ∞ M] in
theorem tsupport_scalar (q : C^∞⟮I,M;ℝ⟯) (u : Section I M) :
    tsupport ⇑(scalar q u) ⊆ tsupport ⇑u := by
  apply closure_mono
  intro x hx h
  apply hx
  rw [scalar_apply,h,smul_zero]

omit [IsManifold I ∞ M] in
theorem tsupport_scalar_left (q : C^∞⟮I,M;ℝ⟯) (u : Section I M) :
    tsupport ⇑(scalar q u) ⊆ tsupport ⇑q := by
  apply closure_mono
  intro x hx h
  apply hx
  rw [scalar_apply,h,zero_smul]

/-- Leibniz formula for multiplication of a spinor by a real function. -/
theorem dirac_smul_at (f : Frame I M) (B : M → Fin 3 → ℝ) {z : M → ℝ} {s : M → Spinor}
    {x : M} (hz : MDifferentiableAt I 𝓘(ℝ) z x) (hs : MDifferentiableAt I 𝓘(ℝ,Spinor) s x) :
    f.dirac B (fun y => z y • s y) x =
      (∑ j, f.deriv j z x • cliff j (s x)) + z x • f.dirac B s x := by
  have hd (j : Fin 3) : f.deriv j (fun y => z y • s y) x =
      f.deriv j z x • s x + z x • f.deriv j s x := by
    exact (DFunLike.congr_fun (mvfderiv_fun_smul hz hs) (f.vec j x)).trans (add_comm ..)
  have hc (j : Fin 3) : spinCov f B j (fun y => z y • s y) x =
      f.deriv j z x • s x + z x • spinCov f B j s x := by
    simp only [spinCov, hd, smul_add, smul_comm (z x) (imagCoeff _)]
    abel
  rw [dirac_decomposition, dirac_decomposition, smul_add]
  simp only [diracPrincipal, hc, map_add, map_real_smul _ (cliffL _).continuous,
    map_real_smul _ (diracCorrection f x).continuous, Finset.smul_sum, Finset.sum_add_distrib,
    cliffL_apply, add_assoc]

theorem dirac_smul (f : Frame I M) (B : M → Fin 3 → ℝ) {z : M → ℝ} {s : M → Spinor}
    (hz : ContMDiff I 𝓘(ℝ) ∞ z) (hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ s) (x : M) :
    f.dirac B (fun y => z y • s y) x =
      (∑ j, f.deriv j z x • cliff j (s x)) + z x • f.dirac B s x :=
  dirac_smul_at f B (hz.mdifferentiable (by simp) x) (hs.mdifferentiable (by simp) x)

variable [CompleteSpace E] (f : Frame I M) (B : Fin 3 → C^∞⟮I,M;ℝ⟯)

theorem exponential_conjugation (ρ : C^∞⟮I,M;ℝ⟯) (k l c τ : ℝ) (u : Section I M) :
    normal f B (grad f ρ) (scalar (expo ρ k l c τ) u) - τ • scalar (shift f ρ k l) (scalar (expo ρ k l c τ) u) =
      scalar (expo ρ k l c τ) (normal f B (grad f ρ) u) := by
  let W := expo ρ k l c τ
  let p := grad f ρ
  apply ContMDiffMap.ext
  intro x
  let Z := symbol (fun i => p i x)
  let b (y : M) (i : Fin 3) := B i y
  let s := slope k l (ρ x)
  have hF : HasDerivAt (fun t => Real.exp (τ*(profile k l t-c))) (W x * (τ*s)) (ρ x) :=
    (((profile_deriv k l (ρ x)).sub_const c).const_mul τ).exp
  have hW (i : Fin 3) : f.deriv i W x = (W x * (τ*s)) * p i x :=
    grad_compose f _ ρ i x hF
  have hsum : (∑ i, f.deriv i W x • cliff i (u x)) = (W x * (τ*s)) • Z (u x) := by
    dsimp only [Z,symbol]
    simp only [sum_apply,smul_apply,cliffL_apply,Finset.smul_sum,smul_smul,hW]
  let V := f.dirac b u x
  have hD : dirac f B (scalar W u) x = (W x * (τ*s)) • Z (u x) + W x • V := by
    rw [dirac_apply]
    exact (dirac_smul f b W.contMDiff u.contMDiff x).trans (congrArg (·+W x • V) hsum)
  change -(Z (dirac f B (scalar W u) x)) - τ • (shift f ρ k l x • (W x • u x)) = W x • (-(Z (dirac f B u x)))
  rw [hD,dirac_apply]
  have hs (t : ℝ) (z : Spinor) : Z (t • z) = t • Z z := (Z.restrictScalars ℝ).map_smul t z
  change _ = W x • (-(Z V))
  rw [map_add,hs,hs]
  have hsq : Z (Z (u x)) = -(normSquare p x) • u x := by rw [normSquare_apply]; exact symbol_square _ _
  rw [hsq,shift_apply]
  change _ - τ • ((s * normSquare p x) • (W x • u x)) = _
  simp only [smul_smul,smul_neg,neg_add_rev,sub_eq_add_neg]
  module

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [FiniteDimensional ℝ E] [T2Space M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) [IsFiniteMeasure g.vol]

private theorem slope_bound {k l t : ℝ} (hk : 0 < k) (ht : |t-l| ≤ (2*k)⁻¹) : |slope k l t| ≤ 2 := by
  have he : k*((2*k)⁻¹) = 1/2 := by field_simp
  have h := mul_le_mul_of_nonneg_left ht hk.le
  rw [he, ← abs_of_pos hk, ← abs_mul] at h
  rcases abs_le.mp h with ⟨hl,hr⟩
  exact abs_le.mpr ⟨by unfold slope; linarith,by unfold slope; linarith⟩

/-- For each positive lower bound on the normal covector there is a convexified
weight and a collar width independent of the test spinor and the large parameter. -/
theorem collar_estimate (hdiv : DivergenceIdentity g) (ρ : C^∞⟮I,M;ℝ⟯) (l : ℝ) {m : ℝ} (hm : 0 < m) :
    ∃ k > (0:ℝ), ∃ T : ℝ, ∀ (τ : ℝ), T ≤ τ → ∀ (c : ℝ) (u : Section I M),
    (∀ x ∈ tsupport ⇑u, |ρ x-l| ≤ (2*k)⁻¹ ∧ m^2 ≤ normSquare (grad g.frame ρ) x) →
    τ*‖toL2 g.vol (scalar (expo ρ k l c τ) u)‖^2 ≤
      2*‖toL2 g.vol (scalar (expo ρ k l c τ) (normal g.frame B (grad g.frame ρ) u))‖^2 := by
  let p := grad g.frame ρ
  let G := normSquare p
  let X := along g.frame p G
  obtain ⟨C,hC,est⟩ := normal_weight_estimate B p g hdiv hm
  obtain ⟨J,hJ⟩ := isCompact_univ.exists_bound_of_continuousOn G.contMDiff.continuous.continuousOn
  obtain ⟨A,hA⟩ := isCompact_univ.exists_bound_of_continuousOn X.contMDiff.continuous.continuousOn
  let K := 2 * max 0 J
  let L := max 0 A
  let k := (C*K+2+2*L)/(m^2)^2
  have hK : 0 ≤ K := mul_nonneg (by norm_num) (le_max_left _ _)
  have hL : 0 ≤ L := le_max_left _ _
  have hk : 0 < k := div_pos (by linarith only [mul_nonneg hC hK,hL]) (by positivity)
  have hkeq : k*(m^2)^2 = C*K+2+2*L := div_mul_cancel₀ _ (by positivity)
  refine ⟨k,hk,max 0 (C + C ^ 2/4),fun τ hτ c u hu => ?_⟩
  let W := expo ρ k l c τ
  let v := scalar W u
  have hv := tsupport_scalar W u
  have him (x : M) (hx : v x ≠ 0) : x ∈ tsupport ⇑u := hv (subset_closure hx)
  have hs (x : M) (hx : v x ≠ 0) : |slope k l (ρ x)| ≤ 2 := slope_bound hk (hu x (him x hx)).1
  have hq (x : M) (hx : v x ≠ 0) : |shift g.frame ρ k l x| ≤ K := by
    rw [shift_apply,abs_mul]
    apply mul_le_mul (hs x hx) _ (abs_nonneg _) (by norm_num)
    exact (hJ x (mem_univ _)).trans (le_max_right _ _)
  have hX (x : M) (hx : v x ≠ 0) : C*K+2 ≤ along g.frame p (shift g.frame ρ k l) x := by
    rw [along_shift]
    change C*K+2 ≤ k*(G x)^2 + slope k l (ρ x)*X x
    have hlow := (sq_le_sq₀ (sq_nonneg m) ((sq_nonneg m).trans (hu x (him x hx)).2)).mpr (hu x (him x hx)).2
    have hpos := mul_le_mul_of_nonneg_left hlow hk.le
    have hab : |slope k l (ρ x)*X x| ≤ 2*L := by
      rw [abs_mul]
      exact mul_le_mul (hs x hx) ((hA x (mem_univ _)).trans (le_max_right _ _)) (abs_nonneg _) (by norm_num)
    linarith only [hkeq,hpos,neg_le_of_abs_le hab]
  have h := est (shift g.frame ρ k l) v τ K ((le_max_left ..).trans hτ) ((le_max_right ..).trans hτ) hK
    (fun x hx => (hu x (hv hx)).2) hq hX
  change τ*‖toL2 g.vol v‖^2 ≤ 2*‖toL2 g.vol _‖^2
  rw [← exponential_conjugation g.frame B ρ k l c τ u]
  exact h

end Submission.Lib.FramedDiracContinuation
