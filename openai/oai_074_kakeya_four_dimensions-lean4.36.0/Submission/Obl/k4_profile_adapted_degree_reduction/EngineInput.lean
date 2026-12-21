import Submission.Obl.k4_profile_adapted_degree_reduction.EngineMainCoeff
import Submission.Obl.k4_profile_adapted_degree_reduction.BoxDiscoveryTransfer

namespace Submission.Obl.k4_profile_adapted_degree_reduction
namespace ConicEngine

open Set MeasureTheory MvPolynomial

noncomputable section

/-- The concrete finite-volume discovery data consumed by the engine.
The actual atlas factory constructs every field from fine components. -/
structure BoxEngineInput (q : ℕ) (a : ℝ) (b Q₀ P : MvPolynomial (Fin 3) ℝ) (A η : ℝ) where
  hb : b.totalDegree ≤ 1
  hQ : Q₀.totalDegree ≤ 2
  hP : P.totalDegree ≤ q
  hA : 2 ≤ A
  ha : |a| ≤ A
  hη : 0 < η
  Pk : MvPolynomial (Fin 3) ℝ
  hPk : Pk.totalDegree ≤ q
  hPkCoeff : ∀ m, |Pk.coeff m| ≤ A
  hPkLarge : ∃ omega : Fin 3 → ℝ, omega 0 = 1 ∧ |omega 1| ≤ 1 ∧ |omega 2| ≤ 1 ∧
    1 ≤ |eval omega Pk|
  Carrier : Set (Fin 3 → ℝ)
  measurable : MeasurableSet Carrier
  positive : volume Carrier ≠ 0
  finite : IsFiniteMeasure ((volume : Measure (Fin 3 → ℝ)).restrict Carrier)
  ξ : (Fin 3 → ℝ) → ℝ
  heightCap : ℝ
  hheight : ∀ z ∈ Carrier, |ξ z| ≤ heightCap
  wit : (Fin 3 → ℝ) → Fin (2*q+2) → EuclideanSpace ℝ (Fin 3)
  hPotential : ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z P| ≤ A
  hDisc : ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z (disc a b (Q₀-P))| ≤ A
  hcap : ∀ E, MeasurableSet E →
    ((volume : Measure (Fin 3 → ℝ)).restrict Carrier) (Carrier ∩ E) ≤
      ENNReal.ofReal A*((volume : Measure (Fin 3 → ℝ)).restrict Carrier) Carrier*volume E
  hmargin : ∀ z ∈ Carrier, ∀ i, A⁻¹ ≤ z i ∧ z i+A⁻¹ ≤ 1
  hpoints : ∀ z ∈ Carrier,
    (∀ j, wit z j 0 = 1 ∧ ‖wit z j‖ ≤ A) ∧
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      A⁻¹ ≤ |Matrix.det (Matrix.of fun r t : Fin 3 => (![wit z i,wit z j,wit z k] r) t)|) ∧
    (∀ j, |eval z (clearedRow a b (Q₀-P) (fun k => wit z j k))| ≤ η) ∧
    (∀ j, |eval z (cubicJet (fun k => wit z j k) P)| ≤ η) ∧
    (∀ j, |eval (fun k => wit z j k) Pk| ≤ η) ∧
    |a*ξ z^2+eval z b*ξ z+eval z (Q₀-P)| ≤ η ∧
    A⁻¹ ≤ |2*a*ξ z+eval z b|

def engineConstant (q : ℕ) (hq : 3 ≤ q) : ℝ := Classical.choose (engine_main_coeff.{0,0} q hq)

theorem engineConstant_one_le (q : ℕ) (hq : 3 ≤ q) : 1 ≤ engineConstant q hq :=
  (Classical.choose_spec (engine_main_coeff.{0,0} q hq)).1

/-- A constructed discovery input restores two global tests on any
specified family of actual lines and their individual regular times. -/
theorem BoxEngineInput.restore {q : ℕ} (hq : 3 ≤ q)
    {a A η : ℝ} {b Q₀ P : MvPolynomial (Fin 3) ℝ}
    (input : BoxEngineInput q a b Q₀ P A η)
    {ι : Type} (z₀ d : ι → Fin 3 → ℝ) (x₀ x₁ κ tev : ι → ℝ)
    (W Kc : ℝ) (hW : 0 ≤ W)
    (hbox : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, (fun i => z₀ l i+t*d l i) ∈ Icc (0 : Fin 3 → ℝ) 1)
    (hdir : ∀ l, ∀ i, |d l i| ≤ A)
    (hres : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1,
      |lineResidual a b (Q₀-P) (z₀ l) (d l) (x₀ l) (x₁ l) t-κ l| ≤ η)
    (hκ : ∀ l, |κ l| ≤ W)
    (hslope : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, |lineSlope a b (z₀ l) (d l) (x₀ l) (x₁ l) t| ≤ A)
    (hev : ∀ l, tev l ∈ Icc (0 : ℝ) 1 ∧ A⁻¹ ≤ |lineSlope a b (z₀ l) (d l) (x₀ l) (x₁ l) (tev l)|)
    (hKc : 1 ≤ Kc) (hbc : ∀ m, |b.coeff m| ≤ Kc)
    (hQc : ∀ m, |Q₀.coeff m| ≤ Kc) (hPc : ∀ m, |P.coeff m| ≤ Kc)
    (hheight : input.heightCap ≤ Kc)
    (hxlc : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, |x₀ l+t*x₁ l| ≤ Kc)
    (hsmall : engineConstant q hq*A^(engineConstant q hq)*(η^(1/engineConstant q hq)+W) ≤ 1) :
    ∃ T₁ T₂ : MvPolynomial (Fin 4) ℝ, T₁.totalDegree ≤ 2 ∧ T₂.totalDegree ≤ 2 ∧
      (∀ e, |T₁.coeff e| ≤ engineConstant q hq*(A*Kc)^(engineConstant q hq)) ∧
      (∀ e, |T₂.coeff e| ≤ engineConstant q hq*(A*Kc)^(engineConstant q hq)) ∧
      ∀ l,
        let pt : ℝ → Fin 4 → ℝ := fun t => Fin.snoc (fun i => z₀ l i+t*d l i) (x₀ l+t*x₁ l)
        ∃ T ∈ ({T₁,T₂} : Set (MvPolynomial (Fin 4) ℝ)),
          (∀ t ∈ Icc (0 : ℝ) 1,
            |eval (pt t) T| ≤ engineConstant q hq*A^(engineConstant q hq)*(η^(1/engineConstant q hq)+W) ∧
            |eval (pt t) (pderiv (Fin.last 3) T)| ≤ engineConstant q hq*A^(engineConstant q hq) ∧
            |eval (pt t) (pderiv (Fin.last 3) (pderiv (Fin.last 3) T))| ≤ engineConstant q hq*A^(engineConstant q hq)) ∧
          (2*A)⁻¹ ≤ |eval (pt (tev l)) (pderiv (Fin.last 3) T)| := by
  let μ := (volume : Measure (Fin 3 → ℝ)).restrict input.Carrier
  haveI : IsFiniteMeasure μ := input.finite
  have hpos : μ input.Carrier ≠ 0 := by
    simpa only [μ,Measure.restrict_apply input.measurable,inter_self] using input.positive
  exact (Classical.choose_spec (engine_main_coeff.{0,0} q hq)).2 a b Q₀ P input.Pk μ input.Carrier
    id input.ξ input.wit A η W Kc z₀ d x₀ x₁ κ tev
    input.hb input.hQ input.hP input.hPk input.hA input.ha input.hη hW
    input.hPotential input.hDisc input.hPkCoeff input.hPkLarge hpos input.hcap input.hmargin input.hpoints
    hbox hdir hres hκ hslope hev hKc hbc hQc hPc
    (fun z hz => (input.hheight z hz).trans hheight) hxlc hsmall

end
end ConicEngine
end Submission.Obl.k4_profile_adapted_degree_reduction
