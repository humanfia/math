-- Adapted from: here:o008
import Submission.Lib.FramedDiracContinuation.DiracEnergy

/-! # Weighted Dirac estimates on a regular level collar -/

noncomputable section

namespace Submission.Lib.FramedDiracContinuation

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.FramedWeitzenbock
open Submission.Lib.SpinorFrame (cliffL cliffL_apply)
open Set Filter MeasureTheory
open scoped Manifold ContDiff InnerProductSpace Topology
attribute [local instance] LieRing.ofAssociativeRing

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

abbrev scalar (q : C^∞⟮I,M;ℝ⟯) := mult (scalarCoeff q)

def grad (f : Frame I M) (q : C^∞⟮I,M;ℝ⟯) (i : Fin 3) : C^∞⟮I,M;ℝ⟯ :=
  ⟨f.deriv i q,frame_deriv_smooth f q.contMDiff i⟩

def along (f : Frame I M) (p : Fin 3 → C^∞⟮I,M;ℝ⟯) (q : C^∞⟮I,M;ℝ⟯) : C^∞⟮I,M;ℝ⟯ :=
  ∑ i, p i * grad f q i

def normSquare (p : Fin 3 → C^∞⟮I,M;ℝ⟯) : C^∞⟮I,M;ℝ⟯ := ∑ i, (p i)^2

omit [IsManifold I ∞ M] in
theorem normSquare_apply (p : Fin 3 → C^∞⟮I,M;ℝ⟯) (x : M) : normSquare p x = ∑ i, (p i x)^2 := by
  simp only [normSquare, Fin.sum_univ_three]
  rfl

theorem along_apply (f : Frame I M) (p : Fin 3 → C^∞⟮I,M;ℝ⟯) (q : C^∞⟮I,M;ℝ⟯) (x : M) :
    along f p q x = ∑ i, p i x * grad f q i x := by simp only [along, Fin.sum_univ_three]; rfl

theorem d_scalar (f : Frame I M) (q : C^∞⟮I,M;ℝ⟯) (i : Fin 3) : ⁅d f i,scalar q⁆ = scalar (grad f q i) := by
  rw [comm_d_mult]
  exact congrArg mult (ContMDiffMap.ext (frame_deriv_linear f
    (ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.id ℂ Spinor)) q.contMDiff i))

def composeReal (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (q : C^∞⟮I,M;ℝ⟯) : C^∞⟮I,M;ℝ⟯ :=
  ⟨F ∘ q,hF.contMDiff.comp q.contMDiff⟩

theorem grad_compose (f : Frame I M) {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (q : C^∞⟮I,M;ℝ⟯)
    (i : Fin 3) (x : M) {z : ℝ} (hz : HasDerivAt F z (q x)) :
    grad f (composeReal F hF q) i x = z * grad f q i x := by
  have h := DFunLike.congr_fun ((hz.hasFDerivAt.hasMFDerivAt.comp x
    (q.contMDiff.mdifferentiable (by simp) x).hasMFDerivAt).mfderiv) (f.vec i x)
  change grad f (composeReal F hF q) i x = grad f q i x * z at h
  exact h.trans (mul_comm _ _)

theorem grad_prod (f : Frame I M) (a b : C^∞⟮I,M;ℝ⟯) (i : Fin 3) (x : M) :
    grad f (a*b) i x = grad f a i x * b x + a x * grad f b i x :=
  frame_deriv_bilinear f (ContinuousLinearMap.mul ℝ ℝ) a.contMDiff b.contMDiff i x

variable [CompleteSpace E] (f : Frame I M) (B p : Fin 3 → C^∞⟮I,M;ℝ⟯)

/-- Skew transport differentiates scalar weights by its principal vector field. -/
theorem transport_scalar (q : C^∞⟮I,M;ℝ⟯) : ⁅transport f B p,scalar q⁆ = scalar (along f p q) := by
  obtain ⟨b,h⟩ := transport_expansion f B p
  rw [h, add_lie, mult_comm_scalar, add_zero, sum_lie]
  have hrow (i : Fin 3) : ⁅scalar (p i)*d f i,scalar q⁆ = scalar (p i)*scalar (grad f q i) := by
    rw [Ring.lie_def]
    have hcomm := mult_comm_scalar (scalarCoeff (p i)) q
    have hd := d_scalar f q i
    rw [Ring.lie_def,sub_eq_zero] at hcomm
    rw [Ring.lie_def,sub_eq_iff_eq_add] at hd
    rw [mul_assoc (scalar (p i)), hd, mul_add, ← mul_assoc, hcomm, mul_assoc]
    abel
  change (∑ i, ⁅scalar (p i) * d f i,scalar q⁆) = _
  simp_rw [hrow]
  apply LinearMap.ext
  intro u
  apply ContMDiffMap.ext
  intro x
  simp only [Fin.sum_univ_three, scalar_apply, along_apply]
  change (p 0 x • (grad f q 0 x • u x) + p 1 x • (grad f q 1 x • u x)) + p 2 x • (grad f q 2 x • u x) = _
  simp only [smul_smul, add_smul]

/-- The actual Dirac operator vanishes wherever the test field vanishes locally. -/
theorem dirac_zero_off {u : Section I M} {x : M} (hx : x ∉ tsupport ⇑u) : dirac f B u x = 0 := by
  have hz : ⇑u =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  have hd (i : Fin 3) : f.deriv i u x = 0 := by
    have hzero : ⇑u =ᶠ[𝓝 x] (fun _ => (0 : Spinor)) := hz
    simp only [Frame.deriv,hzero.mfderiv_eq,mfderiv_const]
    rfl
  rw [dirac_apply, dirac_decomposition]
  simp only [diracPrincipal,spinCov,hd,hz.self_of_nhds,Pi.zero_apply,smul_zero,add_zero,map_zero,Finset.sum_const_zero]

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] (μ : Measure M) [IsFiniteMeasure μ]

omit [IsManifold I ∞ M] [CompleteSpace E] in
theorem scalar_symm (q : C^∞⟮I,M;ℝ⟯) (u v : Section I M) :
    ⟪toL2 μ (scalar q u),toL2 μ v⟫_ℝ = ⟪toL2 μ u,toL2 μ (scalar q v)⟫_ℝ := by
  rw [inner_toL2,inner_toL2]
  exact integral_congr_ae (.of_forall fun x => by simp only [scalar_apply,map_smul,smul_apply])

omit [IsManifold I ∞ M] [CompleteSpace E] in
theorem scalar_norm (q : C^∞⟮I,M;ℝ⟯) (u : Section I M) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x, u x ≠ 0 → |q x| ≤ K) : ‖toL2 μ (scalar q u)‖ ≤ K*‖toL2 μ u‖ := by
  apply norm_of_fiber_bound _ _ _ hK
  intro x
  rw [scalar_apply]
  by_cases hx : u x = 0
  · simp [hx]
  · have hs := (sq_le_sq₀ (abs_nonneg _) hK).mpr (h x hx)
    rw [sq_abs] at hs
    simpa [map_smul,smul_apply,smul_eq_mul,pow_two,mul_assoc] using mul_le_mul_of_nonneg_right hs (spinPair_nonneg (u x))

omit [IsManifold I ∞ M] [CompleteSpace E] in
theorem scalar_lower (q : C^∞⟮I,M;ℝ⟯) (u : Section I M) {K : ℝ}
    (h : ∀ x, u x ≠ 0 → K ≤ q x) : K * ‖toL2 μ u‖^2 ≤ ⟪toL2 μ u,toL2 μ (scalar q u)⟫_ℝ := by
  rw [sq_l2, ← integral_const_mul, inner_toL2]
  apply integral_mono ((integrable_pair μ u u).const_mul _) (integrable_pair μ u (scalar q u))
  intro x
  change K * spinPair (u x) (u x) ≤ spinPair (u x) (q x • u x)
  rw [map_smul,smul_eq_mul]
  by_cases hx : u x = 0
  · simp [hx]
  · exact mul_le_mul_of_nonneg_right (h x hx) (spinPair_nonneg _)

/-- On a collar of a regular level the normal symbol has a bounded inverse. -/
theorem norm_dirac_le_normal (u : Section I M) {m : ℝ} (hm : 0 < m)
    (hp : ∀ x ∈ tsupport ⇑u, m^2 ≤ normSquare p x) :
    ‖toL2 μ (dirac f B u)‖ ≤ m⁻¹ * ‖toL2 μ (normal f B p u)‖ := by
  apply norm_of_fiber_bound _ _ _ (inv_nonneg.mpr hm.le)
  intro x
  let s := dirac f B u x
  change spinPair s s ≤ m⁻¹^2 * spinPair (-(symbol (fun i => p i x) s)) (-(symbol (fun i => p i x) s))
  simp only [map_neg,neg_apply,neg_neg,symbol_length,← normSquare_apply p x]
  by_cases hx : x ∈ tsupport ⇑u
  · have h : 1 ≤ m⁻¹^2 * normSquare p x := by
      calc
        1 = m⁻¹^2 * m^2 := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (hp x hx) (sq_nonneg _)
    simpa only [one_mul,mul_assoc] using mul_le_mul_of_nonneg_right h (spinPair_nonneg s)
  · have hs : s = 0 := dirac_zero_off f B hx
    simp [hs]

omit [IsManifold I ∞ M] [CompleteSpace E] in
private theorem test_estimate (T L Q N D : Operator I M)
    (hT : ∀ v w, ⟪toL2 μ (T v),toL2 μ w⟫_ℝ = ⟪toL2 μ v,toL2 μ (T w)⟫_ℝ)
    (hL : ∀ v w, ⟪toL2 μ (L v),toL2 μ w⟫_ℝ = -⟪toL2 μ v,toL2 μ (L w)⟫_ℝ)
    (hQ : ∀ v w, ⟪toL2 μ (Q v),toL2 μ w⟫_ℝ = ⟪toL2 μ v,toL2 μ (Q w)⟫_ℝ) (v : Section I M)
    (hN : T v + L v = N v) {A b K τ : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b) (hτ : 0 ≤ τ)
    (hc : A*(1+b) + (A*(1+b))^2/4 ≤ τ)
    (hg : ‖toL2 μ (⁅T,L⁆ v)‖ ≤ A*(‖toL2 μ v‖ + ‖toL2 μ (D v)‖))
    (hd : ‖toL2 μ (D v)‖ ≤ b*‖toL2 μ (N v)‖) (hq : ‖toL2 μ (Q v)‖ ≤ K * ‖toL2 μ v‖)
    (hp : (A*(1+b)*K+2)*‖toL2 μ v‖^2 ≤ ⟪toL2 μ v,toL2 μ (⁅L,Q⁆ v)⟫_ℝ) :
    τ*‖toL2 μ v‖^2 ≤ 2*‖toL2 μ (N v - τ • Q v)‖^2 :=
  Carleman.estimate_of_graph (toL2 μ) T L Q N D hT hL hQ v hN hA hb hτ hc hg hd hq hp

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) [IsFiniteMeasure g.vol]

/-- On all test spinors in the noncharacteristic region, the commutator constant
is independent of the scalar multiplier and the size of the collar. -/
theorem normal_weight_estimate (hdiv : DivergenceIdentity g) {m : ℝ} (hm : 0 < m) : ∃ C ≥ (0:ℝ),
    ∀ (q : C^∞⟮I,M;ℝ⟯) (v : Section I M) (τ K : ℝ), 0 ≤ τ → C + C ^ 2 / 4 ≤ τ → 0 ≤ K →
    (∀ x ∈ tsupport ⇑v, m^2 ≤ normSquare p x) → (∀ x, v x ≠ 0 → |q x| ≤ K) →
    (∀ x, v x ≠ 0 → C*K+2 ≤ along g.frame p q x) →
    τ * ‖toL2 g.vol v‖^2 ≤ 2 * ‖toL2 g.vol (normal g.frame B p v - τ • scalar q v)‖^2 := by
  let T := tangential g.frame B p
  let L := transport g.frame B p
  let N := normal g.frame B p
  obtain ⟨A,hA,hg⟩ := firstOrder_graph g hdiv B (weighted_commutator_first g.frame B p)
  let C := A*(1+m⁻¹)
  have hi := inv_pos.mpr hm
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,fun q v τ K hτ hc hK hp hq hd => ?_⟩
  have hN (u : Section I M) : T u + L u = N u := by
    change (N u - L u) + L u = N u
    exact sub_add_cancel ..
  have hpos := scalar_lower g.vol (along g.frame p q) v hd
  rw [← transport_scalar g.frame B p] at hpos
  apply test_estimate g.vol T L (scalar q) N (dirac g.frame B)
    (tangential_symm B p g hdiv) (transport_skew B p g hdiv) (scalar_symm g.vol q) v (hN v)
    hA hi.le hτ hc
  · dsimp only [T,L]
    exact hg v
  · exact norm_dirac_le_normal g.frame B p g.vol v hm hp
  · exact scalar_norm g.vol q v hK hq
  · exact hpos

end Submission.Lib.FramedDiracContinuation
