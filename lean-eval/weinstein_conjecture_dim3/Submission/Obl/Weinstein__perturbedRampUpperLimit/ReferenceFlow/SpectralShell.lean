-- Adapted from this LOT tree, o058/x0146 at fb4a70a, SpectralShell.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.FlowCoordinates
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.FlowPropagation
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpectralConfinement

/-! # Spatial and temporal estimates on finite spectral shells of weak cylinder solutions -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpectralShell

open Submission.Obl.Weinstein__hessianSpectralWindows
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open FlowCoordinates FlowPropagation UniformSpace Filter Set
open scoped Topology RealInnerProductSpace

variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {A : V →ₗ[ℝ] V}
  (b : DiscreteSpectral.Resolution A) (F : Completion V ≃ₗᵢ[ℝ] Y)

/-- Reconstruction on the smooth eigenvector core of an arbitrary finite spectral set. -/
def lift (S : Finset b.Index) : EuclideanSpace ℝ S →L[ℝ] GraphHilbert.Space A :=
  ∑ i : S, (PiLp.proj 2 (𝕜 := ℝ) (fun _ : S => ℝ) i).smulRight (GraphHilbert.testGraph A (b.vector i))

theorem lift_apply (S : Finset b.Index) (z : EuclideanSpace ℝ S) :
    lift b S z = ∑ i : S, z i • GraphHilbert.testGraph A (b.vector i) := by
  simp only [lift,sum_apply,ContinuousLinearMap.smulRight_apply,PiLp.proj_apply]

theorem included_lift (S : Finset b.Index) (z : EuclideanSpace ℝ S) :
    GraphHilbert.inclusion A (lift b S z) = ∑ i : S, z i • b.basis i := by
  simp only [lift_apply,map_sum,map_smul,GraphHilbert.inclusion_testGraph]
  exact Finset.sum_congr rfl fun i _ => congrArg (z i • ·) (b.included i)

theorem action_lift (S : Finset b.Index) (z : EuclideanSpace ℝ S) :
    GraphHilbert.action A (lift b S z) =
      GraphHilbert.inclusion A (lift b S (diagonal (fun i : S => b.value i) z)) := by
  simp only [lift_apply,map_sum,map_smul,GraphHilbert.action_testGraph,b.eigen,Completion.coe_smul,
    GraphHilbert.inclusion_testGraph,diagonal_apply,smul_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]

theorem norm_included_lift (S : Finset b.Index) (z : EuclideanSpace ℝ S) :
    ‖GraphHilbert.inclusion A (lift b S z)‖ = ‖z‖ := by
  rw [included_lift]
  have ortho := b.basis.orthonormal.comp (fun i : S => i.val) Subtype.val_injective
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq (x := ∑ i : S, z i • b.basis i),PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs,sq_abs]
  simpa only [Function.comp_apply,conj_trivial,sq]
    using ortho.inner_sum (fun i => z i) (fun i => z i) Finset.univ

theorem norm_lift (S : Finset b.Index) {K : ℝ} (hK : 0 ≤ K)
    (freq : ∀ i ∈ S, |b.value i| ≤ K) (z : EuclideanSpace ℝ S) :
    ‖lift b S z‖ ≤ (1+K)*‖z‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [GraphHilbert.completed_norm_sq,action_lift,norm_included_lift,norm_included_lift]
  have d := diagonal_bound hK (fun i : S => freq i i.2) z
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) d 2,mul_nonneg hK (sq_nonneg ‖z‖)]

/-- The purely physical weak equation in the full spectral coordinates. -/
def Equation (u f : ℝ → Y) : Prop := ∀ i t, HasDerivAt (fun s => inner ℝ (F (b.basis i)) (u s))
  (-(b.value i * inner ℝ (F (b.basis i)) (u t)) - inner ℝ (F (b.basis i)) (f t)) t

theorem derivative (u f : ℝ → Y) (eqn : Equation b F u f) (S : Finset b.Index) (t : ℝ) :
    HasDerivAt (fun s => coordinates b F S (u s))
      (-(diagonal (fun i : S => b.value i) (coordinates b F S (u t))) - coordinates b F S (f t)) t := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : S => ℝ)).symm
  let d := -(diagonal (fun i : S => b.value i) (coordinates b F S (u t))) - coordinates b F S (f t)
  have h : HasDerivAt (fun s (i : S) => inner ℝ (F (b.basis i)) (u s)) (fun i => d i) t :=
    hasDerivAt_pi.mpr (fun i => eqn i t)
  exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

/-- For uniformly bounded physical fields and forcing, every finite tail of the
weak solution decays as the inverse lower frequency cut, uniformly in time. -/
theorem tail (u f : ℝ → Y) (eqn : Equation b F u f) {B D K : ℝ}
    (forcing : ∀ t, ‖f t‖ ≤ B) (field : ∀ t, ‖u t‖ ≤ D) (hK : 0 < K)
    (S : Finset b.Index) (freq : ∀ i ∈ S, K ≤ |b.value i|) (t : ℝ) :
    ‖coordinates b F S (u t)‖ ≤ 2*B/K := by
  classical
  let a (i : b.Index) (t : ℝ) := inner ℝ (F (b.basis i)) (u t)
  let h (i : b.Index) (t : ℝ) := -inner ℝ (F (b.basis i)) (f t)
  have ode (i t) : HasDerivAt (a i) (-(b.value i)*a i t+h i t) t := by
    simpa only [a,h,neg_mul,sub_eq_add_neg] using! eqn i t
  have fb (T : Finset b.Index) (t : ℝ) : ∑ i ∈ T, (h i t)^2 ≤ B^2 := by
    simp only [h,neg_sq,← coordinates_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) ((coordinates_bound b F T _).trans (forcing t)) 2
  have ub (T : Finset b.Index) (t : ℝ) : ∑ i ∈ T, (a i t)^2 ≤ D^2 := by
    rw [← coordinates_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) ((coordinates_bound b F T _).trans (field t)) 2
  let P := S.filter (fun i => 0 ≤ b.value i)
  let N := S.filter (fun i => ¬0 ≤ b.value i)
  have hp : ∀ i ∈ P, K ≤ b.value i := by
    intro i hi
    obtain ⟨hm,hs⟩ := Finset.mem_filter.mp hi
    simpa only [abs_of_nonneg hs] using freq i hm
  have hn : ∀ i ∈ N, b.value i ≤ -K := by
    intro i hi
    obtain ⟨hm,hs⟩ := Finset.mem_filter.mp hi
    have H := freq i hm
    rw [abs_of_neg (lt_of_not_ge hs)] at H
    linarith
  have pos := SpectralConfinement.positive_block P b.value a h hK hp (fun i _ => ode i) (fb P) (ub P) t
  have neg := SpectralConfinement.negative_block N b.value a h hK hn (fun i _ => ode i) (fb N) (ub N) t
  have split : (∑ i ∈ P, (a i t)^2) + ∑ i ∈ N, (a i t)^2 = ∑ i ∈ S, (a i t)^2 :=
    Finset.sum_filter_add_sum_filter_not ..
  have hB : 0 ≤ B := (norm_nonneg _).trans (forcing t)
  apply le_of_sq_le_sq _ (by positivity)
  rw [coordinates_norm_sq,div_pow,mul_pow]
  change ∑ i ∈ S, (a i t)^2 ≤ _
  rw [← split]
  calc
    _ ≤ B^2/K^2 + B^2/K^2 := add_le_add pos neg
    _ ≤ 2^2*B^2/K^2 := by
      rw [← add_div]
      gcongr
      nlinarith only [sq_nonneg B]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Spatial interpolation on each shell and the finite coordinate equation give a
summable temporal modulus after taking the eighth power of a shell increment. -/
theorem shell_modulus (L : GraphHilbert.Space A →L[ℝ] W) {C D B : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (interp : ∀ x, ‖L x‖^4 ≤ C*‖GraphHilbert.inclusion A x‖*‖x‖^3)
    (u f : ℝ → Y) (eqn : Equation b F u f) (fbd : ∀ t, ‖f t‖ ≤ D) :
    ∃ H ≥ (0:ℝ), ∀ (S : Finset b.Index) (K : ℝ), 1 ≤ K →
      (∀ i ∈ S, |b.value i| ≤ K) → (∀ t, ‖coordinates b F S (u t)‖*K ≤ B) →
      let v (t : ℝ) := L (lift b S (coordinates b F S (u t)))
      (∀ t, ‖v t‖^8*K ≤ H) ∧ (∀ s t, ‖v t-v s‖^8*K ≤ H*|t-s|) := by
  let P := C*(4*B)^3
  have hP : 0 ≤ P := by dsimp [P]; positivity
  let H := P^2*(B^2+2*B*(B+D))
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨H,hH,?_⟩
  intro S K hK freq amp
  let z t := coordinates b F S (u t)
  have hK0 := zero_le_one.trans hK
  have main (w : EuclideanSpace ℝ S) (hw : ‖w‖*K ≤ 2*B) : ‖L (lift b S w)‖^4 ≤ P*‖w‖ := by
    have hb : ‖lift b S w‖ ≤ 4*B := by
      apply (norm_lift b S hK0 freq w).trans
      nlinarith only [hw,mul_nonneg (norm_nonneg w) (sub_nonneg.mpr hK)]
    have HH := interp (lift b S w)
    rw [norm_included_lift] at HH
    apply HH.trans
    calc
      C*‖w‖*‖lift b S w‖^3 ≤ C*‖w‖*(4*B)^3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 3) (by positivity)
      _ = P*‖w‖ := by dsimp only [P]; ring
  have derivbd (t : ℝ) :
      ‖-(diagonal (fun i : S => b.value i) (z t)) - coordinates b F S (f t)‖ ≤ B+D := by
    refine (norm_sub_le ..).trans ?_
    rw [norm_neg]
    apply add_le_add _ ((coordinates_bound b F S _).trans (fbd t))
    exact (diagonal_bound hK0 (fun i : S => freq i i.2) (z t)).trans ((mul_comm K _).le.trans (amp t))
  have lip (s t : ℝ) : ‖z t-z s‖ ≤ (B+D)*|t-s| := by
    simpa only [Real.norm_eq_abs] using (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := z) (fun v _ => (derivative b F u f eqn S v).hasDerivWithinAt) (fun v _ => derivbd v)
      (mem_univ s) (mem_univ t)
  constructor
  · intro t
    have h₁ : ‖z t‖*K ≤ B := amp t
    have hz : ‖z t‖ ≤ B := by nlinarith only [h₁,mul_nonneg (norm_nonneg (z t)) (sub_nonneg.mpr hK)]
    have four := main (z t) (by linarith only [h₁,hB])
    have h₂ := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ ‖L (lift b S (z t))‖^4) four 2
    have val := mul_le_mul_of_nonneg_right h₂ hK0
    have other := mul_le_mul hz h₁ (mul_nonneg (norm_nonneg _) hK0) hB
    have big := mul_nonneg (sq_nonneg P) (mul_nonneg (by positivity : 0 ≤ 2*B) (add_nonneg hB hD))
    dsimp only [H]
    change ‖L (lift b S (z t))‖^8*K ≤ _
    nlinarith only [val,mul_le_mul_of_nonneg_left other (sq_nonneg P),big]
  · intro s t
    let w := z t-z s
    have hw : ‖w‖*K ≤ 2*B := by
      have h := mul_le_mul_of_nonneg_right (norm_sub_le (z t) (z s)) hK0
      nlinarith only [h,amp t,amp s]
    have hfour := main w hw
    have he : ‖L (lift b S (z t))-L (lift b S (z s))‖ = ‖L (lift b S w)‖ := by rw [← map_sub,← map_sub]
    change ‖L (lift b S (z t))-L (lift b S (z s))‖^8*K ≤ _
    rw [he]
    have val := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ ‖L (lift b S w)‖^4) hfour 2) hK0
    have other := mul_le_mul (lip s t) hw (mul_nonneg (norm_nonneg _) hK0)
      (mul_nonneg (add_nonneg hB hD) (abs_nonneg (t-s)))
    change ‖w‖*(‖w‖*K) ≤ _ at other
    dsimp only [H]
    nlinarith only [val,mul_le_mul_of_nonneg_left other (sq_nonneg P),
      mul_nonneg (mul_nonneg (sq_nonneg P) (sq_nonneg B)) (abs_nonneg (t-s))]

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpectralShell
