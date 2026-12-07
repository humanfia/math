import Submission.Lib.ReebFlow.Contact

namespace Submission.Obl.Weinstein__contactTangentFraming

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ReebFlow
open Bundle Set Filter Module
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [T2Space M]
  {a : OneForm I (M := M)} {da : TwoForm I (M := M)}

noncomputable section

/-- The contact volume form evaluated on the ordered triple of tangent vectors. -/
def contactVolume (hd : IsExteriorDerivative I a da) (x : M) :
    TangentSpace I x [⋀^Fin 3]→ₗ[ℝ] ℝ where
  toFun v := a x (v 0) * da x (v 1) (v 2) +
    a x (v 1) * da x (v 2) (v 0) + a x (v 2) * da x (v 0) (v 1)
  map_update_add' := by
    intro d v i u w
    cases Subsingleton.elim d (instDecidableEqFin 3)
    fin_cases i <;> simp [Function.update, map_add] <;> ring
  map_update_smul' := by
    intro d v i c u
    cases Subsingleton.elim d (instDecidableEqFin 3)
    fin_cases i <;> simp [Function.update] <;> ring
  map_eq_zero_of_eq' := by
    intro v i j hij hne
    fin_cases i <;> fin_cases j <;> try exact (hne rfl).elim
    all_goals
      dsimp at hij
      rw [hij]
      simp only [exteriorDerivative_apply_self hd, mul_zero, zero_add, add_zero]
      first
      | rw [exteriorDerivative_skew hd x (v 0) (v 1)]; ring
      | rw [exteriorDerivative_skew hd x (v 0) (v 2)]; ring
      | rw [exteriorDerivative_skew hd x (v 1) (v 2)]; ring

theorem contactVolume_ne_zero (h : IsContactForm3 I a da) (x : M) :
    contactVolume h.1 x ≠ 0 := by
  obtain ⟨ha, u, v, hu, hv, huv⟩ := h.2 x
  obtain ⟨w, hw⟩ : ∃ w, a x w ≠ 0 := by
    by_contra! hall
    exact ha (ContinuousLinearMap.ext hall)
  intro he
  have heval := DFunLike.congr_fun he ![w, u, v]
  simp [contactVolume, hu, hv, hw, huv] at heval

/-- The sign of the contact volume is detectable from its evaluations on continuous sections. -/
theorem continuous_contactVolume (h : IsExteriorDerivative I a da)
    (V : Fin 3 → (x : M) → TangentSpace I x)
    (hV : ∀ j, Continuous (fun x => (⟨x, V j x⟩ : TangentBundle I M))) :
    Continuous (fun x => contactVolume h x (V · x)) := by
  have h₁ (i : Fin 3) : Continuous (fun x => a x (V i x)) :=
    continuous_snd.comp ((Bundle.Trivial.homeomorphProd M ℝ).continuous.comp
      (a.contMDiff.continuous.clm_bundle_apply (E₂ := Bundle.Trivial M ℝ) (hV i)))
  have h₂ (i j : Fin 3) : Continuous (fun x => da x (V i x) (V j x)) :=
    continuous_snd.comp ((Bundle.Trivial.homeomorphProd M ℝ).continuous.comp
      (da.contMDiff.continuous.clm_bundle_apply₂ (E₃ := Bundle.Trivial M ℝ) (hV i) (hV j)))
  exact (((h₁ 0).mul (h₂ 1 2)).add ((h₁ 1).mul (h₂ 2 0))).add ((h₁ 2).mul (h₂ 0 1))

variable [Fact (Module.finrank ℝ E = 3)]

theorem contactVolume_ne_zero_iff (h : IsContactForm3 I a da) (x : M)
    (v : Fin 3 → TangentSpace I x) :
    contactVolume h.1 x v ≠ 0 ↔ LinearIndependent ℝ v := by
  let : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  have hdim : Module.finrank ℝ (TangentSpace I x) = 3 := Fact.out (p := Module.finrank ℝ E = 3)
  constructor
  · intro hv
    let b := Module.finBasisOfFinrankEq ℝ (TangentSpace I x) hdim
    have he := DFunLike.congr_fun ((contactVolume h.1 x).eq_smul_basis_det b) v
    exact ((b.is_basis_iff_det).2 (isUnit_iff_ne_zero.2 (fun hzero => hv (by
      simpa [hzero] using he)))).1
  · intro hli
    let b := basisOfLinearIndependentOfCardEqFinrank hli (by simpa using hdim.symm)
    simpa [b, coe_basisOfLinearIndependentOfCardEqFinrank] using
      ((contactVolume h.1 x).map_basis_ne_zero_iff b).2 (contactVolume_ne_zero h x)

end

end Submission.Obl.Weinstein__contactTangentFraming
