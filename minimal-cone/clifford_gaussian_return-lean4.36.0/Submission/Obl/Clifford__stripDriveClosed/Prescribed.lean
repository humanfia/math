import Submission.Obl.Clifford__stripDriveClosed.Patch

/-! # The prescribed equation in angular graph coordinates

For a twice differentiable amplitude solving the driven triangle equation, the
angular value of a local graph equals the prescription times the cube of the
length of the lifted conormal. Formulas for smooth amplitudes are transferred
through the two-jet.
-/
open Filter Set
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordTriangle Submission.Lib.CliffordTriangle.Triangle
open Submission.Lib.CliffordStripTrials
open Submission.Lib.CliffordSupport
open Submission.Lib.CliffordStripDrive (speedSq defect Solves)
open Submission.Obl.Clifford__stripRegularity
noncomputable section
namespace Submission.Obl.Clifford__stripDriveClosed

namespace Chart
open Cylinder
variable {c l r z q : ℝ} {A G U : Function2} {p : ℝ × ℝ}

/-- Squared length of the conormal of the lifted graph, from its one-jet. -/
def lsq (l : ℝ) (J : Jet) (r t q : ℝ) :=
  square r t q (Submission.Lib.CliffordAngular.Angular.speed J r t q) J.b + l*(1-r)*(Submission.Lib.CliffordAngular.Angular.drift J r t q)^2

theorem speed_alg (l r τ Q u v a b K P₁ P₂ P₃ : ℝ) (hK : K ≠ 0)
    (e1 : v*a = -v*(K*P₁) - u*K) (e2 : v*b = K - (K*P₂)*v) (e3 : K*P₃ = 1) :
    K^2 * ((⟨-u-v*P₁, 1-v*P₂, -v*P₃⟩ : Quadratic.Coeff).pair ⟨-u-v*P₁, 1-v*P₂, -v*P₃⟩ (r,τ,Q) +
        Quadratic.bias l r * ((⟨-u-v*P₁, 1-v*P₂, -v*P₃⟩ : Quadratic.Coeff).ax (r,τ,Q))^2) =
      v^2 * (square r τ Q (2*a + (Q+Q-2*a*r-b*τ)) b + l*(1-r)*(Q+Q-2*a*r-b*τ)^2) := by
  have h1 : -u-v*P₁ = v*a/K := by field_simp; linear_combination -e1
  have h2 : 1-v*P₂ = v*b/K := by field_simp; linear_combination -e2
  have h3 : -v*P₃ = -v/K := by field_simp; linear_combination -v*e3
  rw [h1,h2,h3]
  simp only [Quadratic.Coeff.pair, Quadratic.Coeff.ax, Quadratic.bias, square]
  field_simp
  ring

theorem two_T (h : Two p A U) : Two p (Quadratic.T A) (Quadratic.T U) :=
  (Two.refl contDiffAt_snd).mul h

theorem two_D (h : Two p A U) : Two p (Quadratic.D A) (Quadratic.D U) :=
  ((Two.refl contDiffAt_snd).prod ((Two.refl contDiffAt_fst).prod h)).comp
    (Two.refl (f := fun y : ℝ × ℝ × ℝ => y.1*(1-y.2.1*y.2.2^2)) (by fun_prop))

theorem two_scalar (h : Two p A U) (l : ℝ) :
    Quadratic.scalar l A p = Quadratic.scalar l U p ∧ speedSq l A p = speedSq l U p := by
  have hT := two_T h
  have hD := two_D h
  have e1 : Quadratic.T A p = Quadratic.T U p := hT.val
  have e2 : Quadratic.D A p = Quadratic.D U p := hD.val
  constructor <;>
  simp only [Quadratic.scalar, speedSq, Quadratic.normal, Quadratic.project, Quadratic.curv,
    Quadratic.data, dr, dt, e1, e2, hT.d, hT.d2, hD.d2, h.val]

theorem formula2 (ha : ContDiffAt ℝ 2 A (r,r*z)) (hr : 0 < r) (l : ℝ) :
    op l r z (jet (shape A) (r,z)) =
      √r*(1+r*A (r,r*z)^2)^3 * Quadratic.scalar l A (r,r*z) := by
  obtain ⟨U,hU,hu⟩ := approx2 ha
  have hm : ContDiffAt ℝ 2 (fun x : ℝ × ℝ => (x.1,x.1*x.2)) (r,z) := by fun_prop
  have hs : Two (r,z) (shape A) (shape U) :=
    (Two.refl (contDiffAt_fst.sqrt hr.ne')).mul ((Two.refl hm).comp hu)
  rw [hs.jet_eq, hu.val, (two_scalar hu l).1]
  exact Submission.Lib.CliffordStripModel.Scalar.formula l hr hU z

theorem Patch.speed (h : Patch A G p) (ha : ContDiff ℝ 2 A) (hr : 0 ≤ p.1) (l : ℝ) :
    (1+p.1*A p^2)^2 * speedSq l A p =
      dt (time A) p^2 * lsq l (jet G (chart A p)) p.1 (time A p) (G (chart A p)) := by
  obtain ⟨e1,e2⟩ := h.first ha
  have hK : 1+p.1*A p^2 ≠ 0 := by positivity
  have hG : G (chart A p) = p.2*(1-p.1*A p^2) := h.eq.eq_of_nhds
  have e := speed_alg l p.1 (p.2*A p) (p.2*(1-p.1*A p^2)) (dr (time A) p) (dt (time A) p)
    (dr G (chart A p)) (dt G (chart A p)) (1+p.1*A p^2) (p.2*A p^2/(1+p.1*A p^2))
    (2*p.1*A p/(1+p.1*A p^2)) (1/(1+p.1*A p^2)) hK
    (by field_simp; linear_combination dt (time A) p * e2 - dr (time A) p * e1)
    (by field_simp; linear_combination e1) (by field_simp)
  simp only [lsq, Submission.Lib.CliffordAngular.Angular.speed, Submission.Lib.CliffordAngular.Angular.drift, jet, hG, time]
  exact e

theorem Patch.prescribed {k : ℕ} {f : Function2} {t : ℝ} (h : Patch A G p)
    (ha : ContDiff ℝ 2 A) (hf : ∀ r y, f (r,-y) = -f (r,y)) (hs : Solves k f t A)
    (hp : p ∈ domain) (hv : 0 < dt (time A) p) :
    value (scale k) (jet G (chart A p)) p.1 (time A p) (G (chart A p)) =
      t * f (chart A p) *
        (√(lsq (scale k) (jet G (chart A p)) p.1 (time A p) (G (chart A p))))^3 := by
  obtain ⟨r,q⟩ := p
  have hq : |q| ≤ r := hp.1
  rcases ((abs_nonneg q).trans hq).eq_or_lt with he|hr
  · subst r
    obtain rfl := abs_nonpos_iff.mp hq
    have h0 : G (0,0) = 0 := by simpa [chart,time,target] using h.eq.eq_of_nhds
    have he : (fun s : ℝ => G (s,0)) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [(tendsto_id.prodMk_nhds (tendsto_const_nhds (x := (0:ℝ)))).eventually
        h.eq] with s hs
      simpa [chart,time,target] using hs
    have hsm : ContDiffAt ℝ 2 G (0,0) := by simpa [chart,time] using h.sm
    have hd := (hsm.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
      (f := fun s : ℝ => (s,0)) (0:ℝ) ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const _ (0:ℝ)))
    have hd' : dr G (0,0) = 0 :=
      (hd.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const _ _)
    have hf0 : f (0,0) = 0 := by
      have := hf 0 0
      rw [neg_zero] at this
      linarith
    simp only [chart,time,zero_mul,value,lsq,Submission.Lib.CliffordAngular.Angular.speed,Submission.Lib.CliffordAngular.Angular.drift,axial,jet,laplace,
      square,quadratic,difference,h0,hd',hf0]
    ring
  · obtain ⟨z,rfl⟩ : ∃ z : ℝ, q = r*z := ⟨q/r,(mul_div_cancel₀ _ hr.ne').symm⟩
    have e1 := cylinder ha h hr (scale k)
    have e2 := formula2 (z := z) ha.contDiffAt hr (scale k)
    have e3 := dt_T (z := z) ha hr
    have e4 := h.speed ha hr.le (scale k)
    have e5 : Quadratic.scalar (scale k) A (r,r*z) =
        t * f (chart A (r,r*z)) * (√(speedSq (scale k) A (r,r*z)))^3 :=
      sub_eq_zero.mp (hs (r,r*z) hp)
    set K := 1+r*A (r,r*z)^2 with hK
    set v := dt (time A) (r,r*z) with hv'
    set N := lsq (scale k) (jet G (chart A (r,r*z))) r (time A (r,r*z)) (G (chart A (r,r*z)))
    set S := speedSq (scale k) A (r,r*z)
    set V := value (scale k) (jet G (chart A (r,r*z))) r (time A (r,r*z)) (G (chart A (r,r*z)))
    have hKp : 0 < K := by positivity
    have hsr : (√r)^2 = r := Real.sq_sqrt hr.le
    have hsp : 0 < √r := Real.sqrt_pos.mpr hr
    have e6 : v^3 * V = K^3 * Quadratic.scalar (scale k) A (r,r*z) := by
      have h1 : (√r)^3 * (r * op (scale k) r z (jet (shape A) (r,z))) =
          (v*r)^3 * V := by rw [e1,← e3]; ring
      rw [e2] at h1
      have h2 : r^3 * (v^3 * V) = r^3 * (K^3 * Quadratic.scalar (scale k) A (r,r*z)) := by
        linear_combination -h1 + (r*K^3 * Quadratic.scalar (scale k) A (r,r*z)*((√r)^2+r)) * hsr
      exact mul_left_cancel₀ (pow_ne_zero 3 hr.ne') h2
    have e7 : √N = K/v * √S := by
      have hN : N = (K/v)^2 * S := by
        field_simp
        linear_combination -e4
      rw [hN,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (div_pos hKp hv).le]
    rw [e7,e5] at *
    field_simp
    linear_combination e6
end Chart
end Submission.Obl.Clifford__stripDriveClosed
