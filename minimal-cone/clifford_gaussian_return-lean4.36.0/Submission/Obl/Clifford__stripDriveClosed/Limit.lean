import Submission.Obl.Clifford__stripDriveClosed.Prescribed
import Submission.Obl.Clifford__stripSelection.StripLimit
import Submission.Obl.Clifford__stripRegularity.Descent

/-! # The driven defect under convergence of two-jets

The defect at a point is a continuous function of the parameter and of the
two-jet of the amplitude there, so it passes to limits in which the amplitudes
converge with two derivatives. It is also the same for two amplitudes that
agree on the triangle.
-/
open Filter Set
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordSupport
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordStripDrive (speedSq defect Solves)
open Submission.Obl.Clifford__stripRegularity
open Submission.Obl.Clifford__stripSelection
noncomputable section
namespace Submission.Obl.Clifford__stripDriveClosed

abbrev Data := ℝ × ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ)

/-- The driven defect as a function of the parameter and the two-jet. -/
def model (l : ℝ) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) (w : Data) : ℝ :=
  Quadratic.op l (z.1, z.2*w.2.1, z.2*(1-z.1*w.2.1^2))
      ⟨-w.2.2.2.1.1-w.2.2.2.1.2*(z.2*w.2.1^2*w.2.2.1), 1-w.2.2.2.1.2*(2*z.1*w.2.1*w.2.2.1),
        -w.2.2.2.1.2*(1*w.2.2.1)⟩
      ⟨z.2*w.2.1^2*w.2.2.1, 2*z.1*w.2.1*w.2.2.1, 1*w.2.2.1⟩
      ⟨(1-w.2.2.2.1.2*(2*z.1*w.2.1*w.2.2.1))*w.2.2.2.2.1.1 +
          (-w.2.2.2.1.2*(1*w.2.2.1))*w.2.2.2.2.2.1,
        ((1-w.2.2.2.1.2*(2*z.1*w.2.1*w.2.2.1))*w.2.2.2.2.1.2.1 +
          (-w.2.2.2.1.2*(1*w.2.2.1))*w.2.2.2.2.2.2.1) +
        ((1-w.2.2.2.1.2*(2*z.1*w.2.1*w.2.2.1))*w.2.2.2.2.1.2.2.1 +
          (-w.2.2.2.1.2*(1*w.2.2.1))*w.2.2.2.2.2.2.2.1),
        (1-w.2.2.2.1.2*(2*z.1*w.2.1*w.2.2.1))*w.2.2.2.2.1.2.2.2 +
          (-w.2.2.2.1.2*(1*w.2.2.1))*w.2.2.2.2.2.2.2.2⟩ -
    w.1 * f (z.1, z.2*w.2.1) *
      (√((⟨-w.2.2.2.1.1-w.2.2.2.1.2*(z.2*w.2.1^2*w.2.2.1), 1-w.2.2.2.1.2*(2*z.1*w.2.1*w.2.2.1),
        -w.2.2.2.1.2*(1*w.2.2.1)⟩ : Quadratic.Coeff).pair
          ⟨-w.2.2.2.1.1-w.2.2.2.1.2*(z.2*w.2.1^2*w.2.2.1), 1-w.2.2.2.1.2*(2*z.1*w.2.1*w.2.2.1),
        -w.2.2.2.1.2*(1*w.2.2.1)⟩ (z.1, z.2*w.2.1, z.2*(1-z.1*w.2.1^2)) +
        Quadratic.bias l z.1 * ((⟨-w.2.2.2.1.1-w.2.2.2.1.2*(z.2*w.2.1^2*w.2.2.1),
          1-w.2.2.2.1.2*(2*z.1*w.2.1*w.2.2.1),
        -w.2.2.2.1.2*(1*w.2.2.1)⟩ : Quadratic.Coeff).ax (z.1, z.2*w.2.1, z.2*(1-z.1*w.2.1^2)))^2))^3

theorem model_continuous (l : ℝ) {f : ℝ × ℝ → ℝ} (hf : Continuous f) (z : ℝ × ℝ) :
    Continuous (model l f z) := by
  unfold model
  simp only [Quadratic.op, Quadratic.action, Quadratic.lap, Quadratic.alongX, Quadratic.alongV,
    Quadratic.Coeff.pair, Quadratic.Coeff.ax, Quadratic.Coeff.diff, Quadratic.Coeff.shift,
    Quadratic.Curv.val, Quadratic.bias, Quadratic.drift, Quadratic.extra]
  fun_prop

/-- The two-jet data of an amplitude at a point. -/
def jetData (τ : ℝ) (B : Function2) (z : ℝ × ℝ) : Data :=
  (τ, B z, (1+z.1*B z^2)⁻¹, (dr (Quadratic.T B) z, dt (Quadratic.T B) z),
    (fderiv ℝ (fderiv ℝ (Quadratic.T B)) z (1,0) (1,0), fderiv ℝ (fderiv ℝ (Quadratic.T B)) z (1,0) (0,1),
      fderiv ℝ (fderiv ℝ (Quadratic.T B)) z (0,1) (1,0), fderiv ℝ (fderiv ℝ (Quadratic.T B)) z (0,1) (0,1)),
    (fderiv ℝ (fderiv ℝ (Quadratic.D B)) z (1,0) (1,0), fderiv ℝ (fderiv ℝ (Quadratic.D B)) z (1,0) (0,1),
      fderiv ℝ (fderiv ℝ (Quadratic.D B)) z (0,1) (1,0), fderiv ℝ (fderiv ℝ (Quadratic.D B)) z (0,1) (0,1)))

theorem defect_model (k : ℕ) (f : Function2) (τ : ℝ) (B : Function2) (z : ℝ × ℝ) :
    defect k f τ B z = model (scale k) f z (jetData τ B z) := by
  simp only [defect, Quadratic.scalar, speedSq, Quadratic.normal, Quadratic.project,
    Quadratic.curv, Quadratic.data, model, jetData, div_eq_mul_inv, add_apply, smul_apply,
    smul_eq_mul]
  rfl

theorem tendsto_defect {L : Filter ℕ} {P : ℕ → Function2} {A : Function2} {τ : ℕ → ℝ} {t : ℝ}
    {z : ℝ × ℝ} (k : ℕ) {f : ℝ × ℝ → ℝ} (hf : Continuous f) (hz : 0 ≤ z.1)
    (hτ : Tendsto τ L (𝓝 t)) (h : TwoLimit L P A (fun _ => z) z) :
    Tendsto (fun i => defect k f (τ i) (P i) z) L (𝓝 (defect k f t A z)) := by
  have hT : TwoLimit L (fun i => Quadratic.T (P i)) (Quadratic.T A) (fun _ => z) z :=
    (TwoLimit.fixed (A := Prod.snd) tendsto_const_nhds contDiffAt_snd).mul h
  have hD : TwoLimit L (fun i => Quadratic.D (P i)) (Quadratic.D A) (fun _ => z) z := by
    have h1 := (TwoLimit.fixed (A := Prod.fst) (L := L) (x := z) tendsto_const_nhds
      contDiffAt_fst).mul (h.mul h)
    have h2 := TwoLimit.comp (P := fun i (y : ℝ × ℝ) => y.1 * (P i y * P i y))
      (A := fun y : ℝ × ℝ => y.1 * (A y * A y)) (p := fun _ => z) (x := z)
      (Q := fun _ => fun a : ℝ => 1 - a) (B := fun a : ℝ => 1 - a)
      (TwoLimit.fixed h1.value (by fun_prop)) h1
    have h3 := (TwoLimit.fixed (A := Prod.snd) (L := L) (x := z) tendsto_const_nhds
      contDiffAt_snd).mul h2
    have e (B : Function2) : Quadratic.D B = fun y =>
        y.2 * ((fun a : ℝ => 1 - a) ∘ fun y : ℝ × ℝ => y.1 * (B y * B y)) y := by
      funext y
      simp [Quadratic.D, pow_two]
    simpa only [e] using h3
  have sec {g : ℕ → Function2} {G : Function2} (hg : TwoLimit L g G (fun _ => z) z)
      (v w : ℝ × ℝ) : Tendsto (fun i => fderiv ℝ (fderiv ℝ (g i)) z v w) L
        (𝓝 (fderiv ℝ (fderiv ℝ G) z v w)) := by
    have h0 := hg.second v w
    rw [show fderiv ℝ (fun y => fderiv ℝ G y w) z v = fderiv ℝ (fderiv ℝ G) z v w from
      d_eval hg.regular v w] at h0
    exact h0.congr' (hg.trials.mono fun i hi => d_eval hi v w)
  have hK : Tendsto (fun i => (1+z.1*P i z^2)⁻¹) L (𝓝 (1+z.1*A z^2)⁻¹) :=
    (((h.value.pow 2).const_mul z.1).const_add 1).inv₀ (by positivity)
  have hd : Tendsto (fun i => jetData (τ i) (P i) z) L (𝓝 (jetData t A z)) :=
    hτ.prodMk_nhds (h.value.prodMk_nhds (hK.prodMk_nhds
      (((hT.first (1,0)).prodMk_nhds (hT.first (0,1))).prodMk_nhds
        (((sec hT (1,0) (1,0)).prodMk_nhds ((sec hT (1,0) (0,1)).prodMk_nhds
          ((sec hT (0,1) (1,0)).prodMk_nhds (sec hT (0,1) (0,1))))).prodMk_nhds
        ((sec hD (1,0) (1,0)).prodMk_nhds ((sec hD (1,0) (0,1)).prodMk_nhds
          ((sec hD (0,1) (1,0)).prodMk_nhds (sec hD (0,1) (0,1)))))))))
  simp only [defect_model]
  exact ((model_continuous (scale k) hf z).tendsto _).comp hd

theorem defect_congr {A U : Function2} {p : ℝ × ℝ} (h : Two p A U) (k : ℕ) (f : Function2)
    (t : ℝ) : defect k f t A p = defect k f t U p := by
  have e : Quadratic.T A p = Quadratic.T U p := (Chart.two_T h).val
  unfold defect
  rw [(Chart.two_scalar h (scale k)).1,(Chart.two_scalar h (scale k)).2,e]

theorem fderiv_eqOn {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℝ × ℝ → F}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (h : EqOn f g domain) :
    EqOn (fderiv ℝ f) (fderiv ℝ g) domain := by
  intro p hp
  rw [← (hf p).fderivWithin (Descent.domain_unique p hp),
    ← (hg p).fderivWithin (Descent.domain_unique p hp)]
  exact fderivWithin_congr h (h hp)

theorem two_of_eqOn {f g : Function2} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (h : EqOn f g domain) {p : ℝ × ℝ} (hp : p ∈ domain) : Two p f g := by
  have h1 := fderiv_eqOn (hf.differentiable (by decide)) (hg.differentiable (by decide)) h
  have h2 := fderiv_eqOn ((hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero)
    ((hg.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) h1
  exact ⟨hf.contDiffAt,hg.contDiffAt,h hp,h1 hp,h2 hp⟩

theorem iter_eqOn {f g : Function2} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (h : EqOn f g domain) {j : ℕ} (hj : j ≤ 2) {p : ℝ × ℝ} (hp : p ∈ domain) :
    iteratedFDeriv ℝ j f p = iteratedFDeriv ℝ j g p := by
  have hj' : (j : WithTop ENat) ≤ 2 := by exact_mod_cast hj
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv Descent.domain_unique (hf.of_le hj').contDiffAt hp,
    ← iteratedFDerivWithin_eq_iteratedFDeriv Descent.domain_unique (hg.of_le hj').contDiffAt hp]
  exact h.iteratedFDerivWithin j hp

end Submission.Obl.Clifford__stripDriveClosed
