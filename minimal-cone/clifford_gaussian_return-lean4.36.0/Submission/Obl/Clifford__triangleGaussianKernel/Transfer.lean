import Submission.Lib.CliffordNewton.Symbol
import Submission.Lib.CliffordStripModel.Scalar
import Submission.Lib.CliffordSecant
import Submission.Obl.Clifford__triangleKernelEnergy.Weak

/-! # From the scalar derivative test to the nullspace of the strip energy

Along a line in triangle amplitudes the induced strip shapes vary affinely.
On a solution the prefactor in the strip operator can therefore be held
constant when we take the derivative.
-/

open Set
open scoped ContDiff
open Submission.Lib.CliffordAngular.Angular (Function2 jet)
open Submission.Lib.CliffordTriangle.Triangle
open Submission.Lib.CliffordWindow
open Submission.Lib.CliffordEnergy
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordSupport.Quadratic (scalar Triangle)
open Submission.Lib.CliffordStripModel.Scalar (formula iff_equation)
open Submission.Obl.Clifford__triangleKernelEnergy
set_option autoImplicit false

namespace Submission.Obl.Clifford__triangleGaussianKernel

variable {A V : Function2}

open Submission.Lib.CliffordNewton in
theorem scalar_line (ha : ContDiff ℝ ∞ A) (hv : ContDiff ℝ ∞ V)
    (l : ℝ) (p : Point) (hr : 0 ≤ p.1) :
    DifferentiableAt ℝ (fun s : ℝ => scalar l (A + s • V) p) 0 := by
  let f : ℝ → Args := fun s => ((l,p), entries A p + s • entries V p)
  have h : (fun s : ℝ => scalar l (A + s • V) p) = Function.uncurry symbol ∘ f := by
    funext s
    have hsm : ContDiff ℝ ∞ (s • V) := contDiff_const.smul hv
    rw [← symbol_eq (A := A + s • V) (ha.add hsm), entries_add ha hsm, entries_smul hv]
    rfl
  rw [h]
  exact ((symbol_smooth (f 0) hr).differentiableAt (by simp)).comp 0 (by unfold f; fun_prop)

theorem strip_deriv (ha : Data A) (he : Triangle 0 A) (hv : ContDiff ℝ ∞ V)
    (hk : ∀ p ∈ domain, deriv (fun s : ℝ => scalar 0 (A + s • V) p) 0 = 0)
    (p : Point) (hp : p ∈ strip) :
    HasDerivAt (fun s => op 0 p.1 p.2 (jet (Euler.bend A (amp V) s) p)) 0 0 := by
  let x := (p.1,p.1*p.2)
  have hr : 0 < p.1 := hp.1.1
  have hr' : p.1 ≤ 1 := hp.1.2.le
  have hq : |p.1*p.2| ≤ p.1 := by
    rw [abs_mul,abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (abs_le.mpr ⟨hp.2.1.le,hp.2.2.le⟩)
  have hd := (scalar_line ha.smooth hv 0 x hr.le).hasDerivAt
  rw [hk x ⟨hq,hr'⟩] at hd
  let g := fun s : ℝ => √p.1*(1+p.1*(A x+s*V x)^2)^3
  have hg : DifferentiableAt ℝ g 0 := by unfold g; fun_prop
  have h := hg.hasDerivAt.fun_mul hd
  have hx : scalar 0 A x = 0 := he _ _ hr hr' hq
  simp only [zero_smul,add_zero,hx,mul_zero] at h
  apply h.congr_of_eventuallyEq
  refine Filter.Eventually.of_forall fun s => ?_
  have hb : Euler.bend A (amp V) s = shape (A + s • V) := by
    funext y
    dsimp only [Euler.bend,amp,shape,variation,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  dsimp only
  rw [hb]
  exact formula (A := A + s • V) 0 hr (ha.smooth.add (contDiff_const.smul hv)) p.2

theorem null_energy (ha : Data A) (he : Triangle 0 A) (hv : ContDiff ℝ ∞ V)
    (hk : ∀ p ∈ domain, deriv (fun s : ℝ => scalar 0 (A + s • V) p) 0 = 0)
    {Y : Function2} (hy : ContDiff ℝ ∞ Y) :
    energy A (amp V + Y) = energy A Y :=
  Euler.energy_null ha ((iff_equation 0 ha.smooth).mp he)
    (hv.comp (contDiff_fst.prodMk (contDiff_fst.mul contDiff_snd))) (strip_deriv ha he hv hk) hy

theorem transfer_zero (hv : Continuous V) (hz : ∀ p ∈ strip, amp V p = 0) :
    ∀ x ∈ domain, V x = 0 := by
  have h : EqOn (amp V) (fun _ => (0:ℝ)) strip := hz
  have hc : Continuous (amp V) := hv.comp (continuous_fst.prodMk (continuous_fst.mul continuous_snd))
  have h' := h.closure hc continuous_const
  rw [show strip = Ioo (0:ℝ) 1 ×ˢ Ioo (-1:ℝ) 1 from rfl] at h'
  rw [closure_prod_eq,closure_Ioo zero_ne_one,closure_Ioo (by norm_num)] at h'
  rintro ⟨r,q⟩ ⟨hq,hr⟩
  change |q| ≤ r at hq
  rcases ((abs_nonneg q).trans hq).eq_or_lt with e|hpos
  · have eq : q = 0 := abs_nonpos_iff.mp (hq.trans e.ge)
    subst r q
    simpa only [amp,zero_mul] using h' (x := (0,0)) (by norm_num)
  · have hz' : |q/r| ≤ 1 := by
      rw [abs_div,abs_of_pos hpos,div_le_iff₀ hpos,one_mul]
      exact hq
    simpa only [amp,mul_div_cancel₀ _ hpos.ne'] using
      h' (x := (r,q/r)) ⟨⟨hpos.le,hr⟩,abs_le.mp hz'⟩

end Submission.Obl.Clifford__triangleGaussianKernel
