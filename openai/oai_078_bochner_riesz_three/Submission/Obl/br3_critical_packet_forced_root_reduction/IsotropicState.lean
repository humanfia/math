import Submission.Obl.br3_critical_packet_forced_root_reduction.ExtendedLaw
import Submission.Obl.br3_critical_packet_forced_root_reduction.Global.Basic
import Submission.Lib.BR3PacketAssembly.CreditCapacity
import Submission.Lib.BR3Transport

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information (fiberMass)

/-- Incoming isotropic credit with its actual absolute geometric labels.
The fine index is the two-coordinate velocity grid of the physical site.
The coarse label carries an anchor and both transported physical centres;
all constraints are on the current full sample law. -/
def IsotropicGeometricCredit (T : ScoreTest) (k η h C : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (P W : Type) (_ : Fintype P) (_ : Fintype W)
    (_ : Nonempty W)
    (x : ExtendedLaw T.system T.aperture Ω) (coarse : Ω → P) (fine : Ω → W)
    (index : W → Fin 2 → ℤ) (anchor : P → ℝ) (vcenter xcenter : P → E2),
    x.physicalTable = T.law ∧ Function.Injective index ∧
    (∀ ω, 0 < x.probability ω → ∀ j,
      index (fine ω) j =
        ⌊T.system.W (x.site ω) j / T.system.ε ^ ((T.system.HP - T.system.t) / 2)⌋) ∧
    (∀ ω, 0 < x.probability ω →
      |anchor (coarse ω) - T.system.c (x.site ω)| ≤ C * T.system.ε ^ T.system.t ∧
      ‖T.system.W (x.site ω) - vcenter (coarse ω)‖ ≤
        C * T.system.ε ^ ((T.system.HP - T.system.t) / 2 - h) ∧
      ‖T.system.Y (x.site ω) +
          (anchor (coarse ω) - T.system.c (x.site ω)) • T.system.W (x.site ω) -
            xcenter (coarse ω)‖ ≤
        C * T.system.ε ^ ((T.system.HP - T.system.t) / 2 + T.system.t - h)) ∧
    (∀ ω, 0 < x.probability ω →
      fiberMass x.probability (fun v => (fine v, coarse v)) (fine ω, coarse ω) ≤
        T.system.ε ^ (k - η) * fiberMass x.probability coarse (coarse ω))

/-- Credit zero needs no incoming geometry. Every later positive credit
must be carried by the specified geometric labels. -/
def HasIsotropicCredit (T : ScoreTest) (k η h C : ℝ) : Prop :=
  k ≤ 0 ∨ IsotropicGeometricCredit T k η h C

/-- A fixed-class family of actual canonical isotropic tests at all small
precisions. The class and geometric constant precede the precision.
The Planck depth floor is inherited from the unit-duration starting row. -/
def IsotropicAttainable (γ β h t η k : ℝ) : Prop :=
  ∃ B : ClassBounds, B.Valid ∧ ∃ C : ℝ, 1 ≤ C ∧
    ∀ ε₀ : ℝ, 0 < ε₀ → ∃ T : ScoreTest,
      T.Valid B γ ∧ T.system.ε < ε₀ ∧ T.system.t = t ∧ 1 ≤ T.system.HP ∧
      T.rootBound = PacketSystem.rootLevel T.system γ ∧ T.deficit γ β ≤ η ∧
      (∀ O a, 0 < T.law O a →
        (T.aperture a).b = (T.system.HP - t) / 2 ∧
        (T.aperture a).a = (T.system.HP - t) / 2) ∧
      HasIsotropicCredit T k η h C

/-- The two-dimensional capacity is a consequence of the actual physical
grid and pointwise incoming credit, with a quantitative finite-scale cost. -/
theorem IsotropicGeometricCredit.capacity_at_precision
    {T : ScoreTest} {B : ClassBounds} {γ k η h C : ℝ}
    (hT : T.Valid B γ) (hh : 0 ≤ h) (hC : 0 ≤ C)
    (hcredit : IsotropicGeometricCredit T k η h C) :
    k ≤ 2 * h + η + 2 * Real.log (2 * C + 5) / T.system.ℓ := by
  classical
  obtain ⟨Ω, _, P, W, _, _, _, x, coarse, fine, index, anchor, vc, xc,
    -, hinj, hbin, hgeom, hpoint⟩ := hcredit
  letI : MeasurableSpace Ω := ⊤
  letI : MeasurableSpace P := ⊤
  letI : MeasurableSpace W := ⊤
  have hh' := Submission.Lib.BR3PacketAssembly.pointwise_credit_le_grid_capacity
    x.probability x.nonneg x.total fine coarse index hinj
    (fun ω j => T.system.W (x.site ω) j) (fun p j => vc p j)
    hT.1.1 hT.1.2.1 hh hC hpoint hbin (fun ω hω j => by
      have hc : |(T.system.W (x.site ω) - vc (coarse ω)) j| ≤
          ‖T.system.W (x.site ω) - vc (coarse ω)‖ := by
        simpa only [Real.norm_eq_abs] using
          PiLp.norm_apply_le (T.system.W (x.site ω) - vc (coarse ω)) j
      exact hc.trans (hgeom ω hω).2.1)
  simpa only [Fintype.card_fin, Nat.cast_ofNat, PacketSystem.ℓ] using hh'

/-- Passing to arbitrarily small precisions removes the geometric
rounding cost. No bound on the number of physical sites is required. -/
theorem IsotropicAttainable.capacity {γ β h t η k : ℝ}
    (hh : 0 ≤ h) (hη : 0 ≤ η) (hA : IsotropicAttainable γ β h t η k) :
    k ≤ 2 * h + η := by
  classical
  by_cases hk : k ≤ 0
  · linarith
  by_contra hbad
  have hgap : 0 < k - (2 * h + η) := by linarith
  obtain ⟨B, hB, C, hC, hfam⟩ := hA
  obtain ⟨ε₀, hε₀, hsmall⟩ :=
    Submission.Lib.BR3Transport.exists_precision_threshold
      (C := 2 * Real.log (2 * C + 5)) hgap
  obtain ⟨T, hT, hε, -, -, -, -, -, hcredit⟩ := hfam (min ε₀ 1) (lt_min hε₀ (by norm_num))
  rcases hcredit with hk' | hcredit
  · exact hk hk'
  have hcap := hcredit.capacity_at_precision hT hh (by linarith)
  have hcost := hsmall T.system.ε hT.1.1 hε
  change 2 * Real.log (2 * C + 5) / T.system.ℓ < k - (2 * h + η) at hcost
  linarith

/-- Any fixed-class family of canonical isotropic saturation tests starts
the chain with credit zero and requires no extra stochastic labels. -/
theorem IsotropicAttainable.start {γ β h t η : ℝ}
    (B : ClassBounds) (hB : B.Valid)
    (hfam : ∀ ε₀ : ℝ, 0 < ε₀ → ∃ T : ScoreTest,
      T.Valid B γ ∧ T.system.ε < ε₀ ∧ T.system.t = t ∧ 1 ≤ T.system.HP ∧
      T.rootBound = PacketSystem.rootLevel T.system γ ∧ T.deficit γ β ≤ η ∧
      (∀ O a, 0 < T.law O a →
        (T.aperture a).b = (T.system.HP - t) / 2 ∧
        (T.aperture a).a = (T.system.HP - t) / 2)) :
    IsotropicAttainable γ β h t η 0 := by
  refine ⟨B, hB, 1, le_rfl, ?_⟩
  intro ε₀ hε₀
  obtain ⟨T, hT, hε, ht, hHP, hcan, hdef, hshape⟩ := hfam ε₀ hε₀
  exact ⟨T, hT, hε, ht, hHP, hcan, hdef, hshape, Or.inl le_rfl⟩

end Submission.Obl.br3_critical_packet_forced_root_reduction
