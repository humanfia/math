-- Adapted from this LOT tree, o058/x0145 at c32e000, GaugePeriodsHarmonic.lean.
-- Adapted from this LOT tree, o028/x0135 at cdfd71e, GaugePeriodsHarmonic.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.HarmonicForms
import Submission.Obl.Weinstein__boundedCoulombGauge
import Submission.Lib.FramedExterior

/-! # The period subgroup of harmonic forms and bounded gauge representatives -/

noncomputable section

namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Picard

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.FramedWeitzenbock (frame_deriv_bilinear frame_deriv_linear)
open Submission.Obl.Weinstein__hessianSpectralWindows
open MeasureTheory Set
open scoped Manifold ContDiff ComplexConjugate

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}
  (g : Background a c)

/-- The actual period condition in a unitary gauge, with periods measured in radians. -/
def IsPeriod (b : harmonicSpace g) : Prop :=
  ∃ q : M → ℂ, ContMDiff I 𝓘(ℝ,ℂ) ∞ q ∧ (∀ x, q x * star (q x) = 1) ∧
    ∀ j x, g.frame.deriv j q x = Complex.I * (b.val x j : ℂ) * q x

def periodGroup : AddSubgroup (harmonicSpace g) where
  carrier := {b | IsPeriod g b}
  zero_mem' := by
    refine ⟨fun _ => 1,contMDiff_const,fun _ => by simp,fun j x => ?_⟩
    change g.frame.deriv j (fun _ => (1 : ℂ)) x = Complex.I * (0 : ℂ) * 1
    rw [Frame.deriv,mfderiv_const]
    simp
    rfl
  add_mem' := by
    rintro b d ⟨q,hq,uq,dq⟩ ⟨z,hz,uz,dz⟩
    refine ⟨q*z,(((ContinuousLinearMap.mul ℝ ℂ).contDiff.contMDiff.comp hq).clm_apply hz),fun x => ?_,fun j x => ?_⟩
    · change q x * z x * star (q x * z x) = 1
      rw [star_mul]
      calc
        _ = (q x * star (q x)) * (z x * star (z x)) := by ring
        _ = 1 := by rw [uq,uz,one_mul]
    · have h := frame_deriv_bilinear g.frame (ContinuousLinearMap.mul ℝ ℂ) hq hz j x
      change g.frame.deriv j (q*z) x = _ at h
      rw [h]
      change g.frame.deriv j q x * z x + q x * g.frame.deriv j z x =
        Complex.I * (((b.val x j + d.val x j : ℝ) : ℂ)) * (q x * z x)
      rw [dq,dz,Complex.ofReal_add]
      ring
  neg_mem' := by
    rintro b ⟨q,hq,uq,dq⟩
    let L := Complex.conjCLE.toContinuousLinearMap
    refine ⟨fun x => L (q x),L.contDiff.contMDiff.comp hq,fun x => ?_,fun j x => ?_⟩
    · change star (q x) * star (star (q x)) = 1
      simpa only [star_star,mul_comm] using uq x
    · rw [frame_deriv_linear g.frame L hq j x,dq]
      change conj (Complex.I * (b.val x j : ℂ) * q x) = Complex.I * ((-(b.val x j) : ℝ) : ℂ) * conj (q x)
      simp [map_mul, Complex.conj_ofReal, Complex.conj_I]

abbrev periodLattice : Submodule ℤ (harmonicSpace g) := (periodGroup g).toIntSubmodule

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [I.Boundaryless] [Fact (Module.finrank ℝ E = 3)] [BorelSpace M]

/-- A common bound on the physical L² norm suffices for one harmonic representative of
every coset of the unitary gauge periods. -/
theorem bounded_harmonic_representatives :
    ∃ A : ℝ, ∀ b : harmonicSpace g, ∃ t : harmonicSpace g,
      b-t ∈ periodLattice g ∧ ‖harmonicLp g t‖ ^ 2 ≤ A := by
  let := FiniteDimensional.completeSpace ℝ E
  let (x : M) : ContinuousAdd (TangentSpace I x →L[ℝ] ℝ) := inferInstanceAs (ContinuousAdd (E →L[ℝ] ℝ))
  obtain ⟨A,hA⟩ := Submission.Weinstein.boundedCoulombGauge E H I M a c g 0
  refine ⟨A,fun b => ?_⟩
  let P := harmonicPotential g b
  let F := Submission.Lib.FramedExterior.frameExteriorDerivative g.frame P
  have hd : IsExteriorDerivative I P F :=
    Submission.Lib.FramedExterior.isExteriorDerivative_frame g.frame P
  let w : Configuration I M := ⟨P,F,0⟩
  have zeroField (x : M) (j : Fin 3) : g.frame.magnetic F x j = 0 := by
    rw [Submission.Lib.FramedExterior.magnetic_eq_curl g.frame hd,show g.frame.components P = b.val from
      harmonic_components g b]
    exact congrFun (((mem_harmonic g _).mp b.property).2.1 x) j
  obtain ⟨v,⟨q,hq,uq,_,_,hconn⟩,div,energy⟩ := hA w hd (fun x j => by
    change |g.frame.magnetic F x j| ≤ 0; rw [zeroField,abs_zero])
  have hP : v.potential = P + phaseConnection hq := by
    ext x V
    exact hconn x V
  have hdv : IsExteriorDerivative I v.potential F :=
    hP ▸ exterior_add_phaseConnection hq uq hd
  have sm : ContMDiff I 𝓘(ℝ,Fin 3 → ℝ) ∞ (g.frame.components v.potential) :=
    contMDiff_pi_module_iff.mpr fun j => Submission.Lib.ReebFlow.contMDiff_oneForm_apply v.potential (g.frame.vec j)
  let B : C(M,Fin 3 → ℝ) := ⟨g.frame.components v.potential,sm.continuous⟩
  have hB : B ∈ harmonicSpace g := by
    apply (mem_harmonic g B).mpr
    refine ⟨sm,fun x => ?_,div⟩
    funext j
    exact (Submission.Lib.FramedExterior.magnetic_eq_curl g.frame hdv x j).symm.trans (zeroField x j)
  let t : harmonicSpace g := ⟨B,hB⟩
  refine ⟨t,?_,(norm_sq_L2 g t).trans_le energy⟩
  refine ⟨q,hq,uq,fun j x => ?_⟩
  have he := hconn x (g.frame.vec j x)
  have hb : g.frame.components P x j = b.val x j := congrFun (congrFun (harmonic_components g b) x) j
  have hv : phaseConnection hq x (g.frame.vec j x) = t.val x j - b.val x j := by
    change v.potential x (g.frame.vec j x) = P x (g.frame.vec j x) + phaseConnection hq x (g.frame.vec j x) at he
    change P x (g.frame.vec j x) = b.val x j at hb
    change _ = v.potential x (g.frame.vec j x) - b.val x j
    linarith
  change mvfderiv I q x (g.frame.vec j x) = Complex.I * (((b.val x j - t.val x j : ℝ) : ℂ)) * q x
  rw [unit_phase_derivative hq uq,hv,Complex.ofReal_sub,Complex.ofReal_sub]
  ring

private theorem span_of_bounded_representatives {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : V →ₗ[ℝ] W) (hf : Function.Injective f) (G : Set V)
    (hb : ∃ A : ℝ, ∀ v : V, ∃ t : V, v - t ∈ G ∧ ‖f t‖ ^ 2 ≤ A) :
    Submodule.span ℝ G = ⊤ := by
  obtain ⟨A,hA⟩ := hb
  let S := Submodule.span ℝ G
  let D := S.map f
  let : FiniteDimensional ℝ D := Module.Finite.equiv (Submodule.equivMapOfInjective f hf S)
  rw [eq_top_iff]
  intro v _
  have hc : f v ∈ closure (D : Set W) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let C := |A|+1
    have hC : 0 < C := by dsimp [C]; positivity
    let r := C/ε + 1
    have hr : 0 < r := by dsimp [r]; positivity
    have hscale : C < ε*r := by
      rw [show ε*r = C+ε by dsimp only [r]; field_simp]
      linarith
    obtain ⟨t,ht,hn⟩ := hA (r • v)
    have hnorm : ‖f t‖ ≤ C := by dsimp [C]; nlinarith [sq_nonneg (‖f t‖ - 1), le_abs_self A, abs_nonneg A]
    let w := r⁻¹ • (r • v - t)
    refine ⟨f w,⟨w, S.smul_mem _ (Submodule.subset_span ht),rfl⟩,?_⟩
    have he : f v - f w = r⁻¹ • f t := by
      dsimp only [w]
      rw [map_smul,map_sub,map_smul,smul_sub,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
      abel
    rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_eq_div,
      div_lt_iff₀ hr]
    exact hnorm.trans_lt hscale
  rw [D.isClosed_of_finiteDimensional.closure_eq] at hc
  obtain ⟨w,hw,he⟩ := hc
  exact hf he ▸ hw

/-- The harmonic gauge periods span the full harmonic space over the reals. -/
theorem period_span_top : Submodule.span ℝ (periodLattice g : Set (harmonicSpace g)) = ⊤ := by
  let := finite_harmonic g
  exact span_of_bounded_representatives (harmonicLp g) (harmonicLp_injective g) _
    (bounded_harmonic_representatives g)

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Picard
