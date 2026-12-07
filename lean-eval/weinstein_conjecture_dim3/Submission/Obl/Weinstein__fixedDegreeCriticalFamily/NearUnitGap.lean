import Submission.Obl.Weinstein__fixedDegreeCriticalFamily.AlignedConnection
import Submission.Obl.Weinstein__fixedDegreeCriticalFamily.HessianGap

/-! # A spectral gap on the homotopy between the reference and an aligned near-unit solution -/

noncomputable section

namespace Submission.Obl.Weinstein__fixedDegreeCriticalFamily.NearUnit

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.FramedWeitzenbock (spinPair spinPair_value)
open Set
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

local instance : ∀ x : M, ContinuousAdd (TangentSpace I x →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (E →L[ℝ] ℝ))

local instance : ∀ x : M, AddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (AddCommGroup (E →L[ℝ] E →L[ℝ] ℝ))

/-- Affine interpolation of the coefficients of the extended Hessian
between a fixed unit spinor at zero potential and a given configuration. -/
def interpolate (σ : M → Spinor) (u : Configuration I M) (θ : ℝ) : Configuration I M where
  potential := θ • u.potential
  curvature := θ • u.curvature
  spinor x := (1-θ) • σ x + θ • u.spinor x

@[simp] theorem interpolate_one (σ : M → Spinor) (u : Configuration I M) :
    interpolate σ u 1 = u := by
  cases u with
  | mk P F ψ =>
    unfold interpolate
    congr 1
    · ext x v
      change (1:ℝ)*P x v = P x v
      ring
    · ext x v w
      change (1:ℝ)*F x v w = F x v w
      ring
    · funext x
      simp

theorem interpolate_zero_independent (σ : M → Spinor) (u v : Configuration I M) :
    interpolate σ u 0 = interpolate σ v 0 := by
  unfold interpolate
  congr 1
  · ext x w
    change (0:ℝ)*u.potential x w = 0*v.potential x w
    ring
  · ext x w z
    change (0:ℝ)*u.curvature x w z = 0*v.curvature x w z
    ring
  · funext x
    simp

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} {σ : M → Spinor}
  {da : TwoForm I (M := M)} {R : (x : M) → TangentSpace I x}

omit [Nonempty M] in
/-- Along the whole affine interpolation, the projection onto the reference spinor
remains at least three quarters and the connection coefficient bound is preserved. -/
theorem interpolation_gap (g : Background a c) (hlift : ContactLift g σ) :
    ∀ B : ℝ, 1 ≤ B → ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧ 0 < C ∧
    ∀ (s : ℝ) (u : Configuration I M), 0 ≤ s → ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor →
      (∀ x, ‖g.frame.components u.potential x‖ ≤ B*ε*s) →
      (∀ x, 1-ε^2 ≤ realPair (σ x) (u.spinor x)) →
      ∀ θ ∈ Icc (0 : ℝ) 1, ∀ t ≥ (0 : ℝ), ∀ ev : ℝ,
        2*|ev|+C < t*s → inGap g (s^2) (interpolate σ u θ) t ev := by
  obtain ⟨C,K,hC,hK,estimate⟩ := HessianEnergy.positive_projection_gap g hlift.smooth hlift.unit
  intro B hB
  have kpos := zero_lt_one.trans_le hK
  have bpos := zero_lt_one.trans_le hB
  let ε := min (1/2 : ℝ) (1/(2*K*B))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hεb : ε ≤ 1/2 := min_le_left ..
  have small : K*B*ε ≤ 1/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*K*B)).mp (show ε ≤ 1/(2*K*B) from min_le_right ..)
    linarith only [h]
  refine ⟨ε,C,hε,hεb,hC,?_⟩
  intro s u hs hu hb hproj θ hθ t ht ev hev
  let w := interpolate σ u θ
  have hws : ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor := by
    have scale {f : M → Spinor} (b : ℝ) (hf : ContMDiff I 𝓘(ℝ,Spinor) ∞ f) :
        ContMDiff I 𝓘(ℝ,Spinor) ∞ (fun x => b • f x) :=
      (b • ContinuousLinearMap.id ℝ Spinor).contDiff.contMDiff.comp hf
    exact (scale _ hlift.smooth).add (scale _ hu)
  have hcoeff (x : M) : ‖g.frame.components w.potential x‖ ≤ B*ε*s := by
    change ‖θ • g.frame.components u.potential x‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg hθ.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans (hb x)
  have hreal (x : M) : 3/4 ≤ realPair (σ x) (w.spinor x) := by
    change 3/4 ≤ realPair _ ((1-θ) • σ x + θ • u.spinor x)
    simp only [← spinPair_value, map_add, map_smul, smul_eq_mul]
    rw [spinPair_value,hlift.unit,spinPair_value]
    have e2 : ε^2 ≤ 1/4 := by nlinarith only [mul_le_mul_of_nonneg_left hεb hε.le,hεb]
    have pr : (3:ℝ)/4 ≤ realPair (σ x) (u.spinor x) := by linarith only [hproj x,e2]
    nlinarith only [hθ.2,mul_le_mul_of_nonneg_left pr hθ.1]
  apply estimate (s^2) t ev (B*ε*s) (3/4) w ht hws hcoeff hreal
  have sqrtBound : s ≤ Real.sqrt (2*s^2) := (Real.sqrt_sq hs).symm.trans_le
    (Real.sqrt_le_sqrt (by linarith only [sq_nonneg s]))
  have err := mul_le_mul_of_nonneg_right small (mul_nonneg ht hs)
  have mass := mul_le_mul_of_nonneg_left sqrtBound ht
  linarith only [hev,err,mass]

variable [I.Boundaryless] [Fact (Module.finrank ℝ E = 3)]

/-- Every sufficiently large near-unit solution admits a smooth global gauge for
which the explicit path from the unit reference to that solution has a uniform
large-mass spectral gap. -/
theorem near_unit_homotopy_gap (g : Background a c) (h : OneForm I (M := M))
    (ha : IsContactForm3 I a da) (hR : IsReebVectorField I a da R)
    (hc : ∀ i : Fin c.size, ∃ τ > (0 : ℝ), ReebChart I R τ (c.chart i))
    {L : ℝ} (hL : 1 ≤ L) (hlift : ContactLift g σ) :
    ∃ δ S C : ℝ, 0 < δ ∧ δ ≤ 1/4 ∧ 1 ≤ S ∧ 0 < C ∧
    ∀ (s : ℝ) (u : Configuration I M), S ≤ s →
      Solves g h (s^2) u → Pointwise g L (s^2) u → (∀ x, 1-δ ≤ alpha g u x) →
      ∃ (q : M → ℂ) (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q), (∀ x, q x * star (q x) = 1) ∧
        ∀ θ ∈ Icc (0 : ℝ) 1, ∀ t ≥ (0 : ℝ), ∀ ev : ℝ, 2*|ev|+C < t*s →
          inGap g (s^2) (interpolate σ (gaugeChange hq u) θ) t ev := by
  obtain ⟨B,S,hB,hS,align⟩ := near_unit_configuration g h ha hR hc hL hlift
  obtain ⟨ε,C,hε,hε₁,hC,gap⟩ := interpolation_gap g hlift B hB
  have e2 : ε^2 ≤ 1/4 := by nlinarith only [hε₁,mul_le_mul_of_nonneg_left hε₁ hε.le]
  refine ⟨ε^2,max S (1/ε),C,sq_pos_of_pos hε,e2,hS.trans (le_max_left ..),hC,?_⟩
  intro s u hs hu hp near
  have big := (le_max_left ..).trans hs
  have es : 1 ≤ ε*s := by
    have b := (div_le_iff₀ hε).mp ((le_max_right ..).trans hs)
    linarith only [b]
  obtain ⟨q,hq,hq₁,hphase,_,hconn⟩ := align ε s u hε hε₁ big es hu hp near
  refine ⟨q,hq,hq₁,gap s _ (zero_le_one.trans (hS.trans big)) (solves_gaugeChange g hq hq₁ hu).1 hconn ?_⟩
  intro x
  have ep := congrArg Complex.re (hphase x)
  change realPair (σ x) ((gaugeChange hq u).spinor x) = alpha g (gaugeChange hq u) x at ep
  rw [ep,(lengths_gaugeChange g hq hq₁ u x).1]
  exact near x

end Submission.Obl.Weinstein__fixedDegreeCriticalFamily.NearUnit
