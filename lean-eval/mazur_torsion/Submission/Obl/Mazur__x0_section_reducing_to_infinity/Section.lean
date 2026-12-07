import Submission.Obl.Mazur__x0_section_reducing_to_infinity.Coordinate
namespace Submission.Obl.Mazur__x0_section_reducing_to_infinity
open Submission.Lib.ModularCuspChart
open AlgebraicGeometry CategoryTheory IsLocalRing Polynomial
noncomputable section
/-- Turn the specialized coordinate evaluations into a section over the
local base, and test its restriction to the closed point on functions. -/
theorem section_of_chart_eval {p : ℕ} (e : chartAlgebra p →ₐ[BaseRing] BaseRing)
    (hne : e (parameter p) ≠ 0)
    (hres : ∀ b : chartAlgebra p, residue BaseRing (e b) =
      residue BaseRing (PowerSeries.constantCoeff b.1)) :
    ∃ s : Section (chart p), s ≠ infinity p ∧ reduction s = reduction (infinity p) := by
  let c := PowerSeries.constantCoeff.comp (chartAlgebra p).val.toRingHom
  let f := CommRingCat.ofHom e.toRingHom
  have hw : Spec.map f ≫ (chart p).hom = 𝟙 base := by
    change Spec.map f ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id, Spec.map_inj]
    exact CommRingCat.hom_ext (RingHom.ext e.commutes)
  let s : Section (chart p) := Over.homMk (Spec.map f) hw
  refine ⟨s, ?_, ?_⟩
  · intro hs
    have he : Spec.map f = Spec.map (CommRingCat.ofHom c) := congrArg (·.left) hs
    have hc := congrArg (fun g : CommRingCat.of (chartAlgebra p) ⟶ CommRingCat.of BaseRing =>
      g (parameter p)) (Spec.map_inj.mp he)
    exact hne (hc.trans invJ_const)
  · change Spec.map _ ≫ Spec.map f = Spec.map _ ≫ Spec.map (CommRingCat.ofHom c)
    rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj]
    exact CommRingCat.hom_ext (RingHom.ext hres)
theorem cuspEquation_derivative_unit (p : ℕ) [Fact p.Prime] {a b : BaseRing}
    (ha : a ∈ maximalIdeal BaseRing) (hb : residue BaseRing b = 1) :
    IsUnit ((cuspEquation p a).derivative.eval b) := by
  apply (residue_ne_zero_iff_isUnit _).mp
  rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, ← Polynomial.derivative_map,
    map_cuspEquation, (residue_eq_zero_iff _).mpr ha, hb, cuspEquation_zero, phi_corner]
  simp [derivative_add, derivative_pow]
end
end Submission.Obl.Mazur__x0_section_reducing_to_infinity
