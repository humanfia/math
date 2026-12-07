import Submission.Obl.Weinstein__chargeBoundInFixedGrading.PhaseConnection

-- Adapted from o008, origin/split/s005, GaugeSpectrum.lean.

/-! # Unitary equivalence of the extended Hessians at gauge-equivalent configurations -/

namespace Submission.Obl.Weinstein__chargeBoundInFixedGrading

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.SpinorFrame (cliffL cliffL_apply)
open scoped Manifold ContDiff

noncomputable section

/-- Circle multiplication on the spinor part of a real Hessian variation. -/
def changeVariation (q : ℂ) : Variation →L[ℝ] Variation :=
  let P := ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Spinor × ℝ)
  let Q := ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Spinor × ℝ)
  let S := (q • ContinuousLinearMap.id ℂ Spinor).restrictScalars ℝ
  P.prod ((S.comp ((ContinuousLinearMap.fst ℝ Spinor ℝ).comp Q)).prod
    ((ContinuousLinearMap.snd ℝ Spinor ℝ).comp Q))

theorem changeVariation_apply (q : ℂ) (v : Variation) :
    changeVariation q v = (v.1, q • v.2.1, v.2.2) := rfl

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

def changeVariationEquiv (q : M → ℂ) (h1 : ∀ x, q x * star (q x) = 1) :
    (M → Variation) ≃ₗ[ℝ] (M → Variation) where
  toFun v x := changeVariation (q x) (v x)
  invFun v x := changeVariation (star (q x)) (v x)
  left_inv v := funext fun x => by
    simp only [changeVariation_apply, smul_smul, mul_comm (star (q x)), h1, one_smul]
  right_inv v := funext fun x => by simp only [changeVariation_apply, smul_smul, h1, one_smul]
  map_add' v w := funext fun x => (changeVariation (q x)).map_add (v x) (w x)
  map_smul' z v := funext fun x => (changeVariation (q x)).map_smul z (v x)

omit [IsManifold I ∞ M] in
theorem changeVariation_smooth {q : M → ℂ} {v : M → Variation}
    (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v) :
    ContMDiff I 𝓘(ℝ,Variation) ∞ (fun x => changeVariation (q x) (v x)) := by
  let P := ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Spinor × ℝ)
  let Q := ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Spinor × ℝ)
  let S := (ContinuousLinearMap.fst ℝ Spinor ℝ).comp Q
  have hmul := (ContinuousLinearMap.lsmul ℝ ℂ (E := Spinor)).isBoundedBilinearMap.contDiff.contMDiff.comp
    (hq.prodMk_space (S.contDiff.contMDiff.comp hv))
  exact (P.contDiff.contMDiff.comp hv).prodMk_space (hmul.prodMk_space
    (((ContinuousLinearMap.snd ℝ Spinor ℝ).comp Q).contDiff.contMDiff.comp hv))

variable [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (h1 : ∀ x, q x * star (q x) = 1)
  {r r' t t' : ℝ} {u u' : Configuration I M}

include h1 in
/-- The frozen Hessian intertwines circle multiplication when its actual
connection and scaled spinor differ by the given unitary gauge. -/
theorem hessian_phase_intertwines
    (hB : ∀ y j, t' * g.frame.components u'.potential y j =
      t * g.frame.components u.potential y j + g.frame.components (phaseConnection hq) y j)
    (hΦ : ∀ x, (t'*Real.sqrt (2*r')) • u'.spinor x = q x • ((t*Real.sqrt (2*r)) • u.spinor x))
    {v : M → Variation} (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v) (x : M) :
    hessian g r' u' t' (fun y => changeVariation (q y) (v y)) x =
      changeVariation (q x) (hessian g r u t v x) := by
  let B (y : M) (j : Fin 3) := t * g.frame.components u.potential y j
  let A := g.frame.components (phaseConnection hq)
  let s (y : M) := (v y).2.1
  have hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ s :=
    ((ContinuousLinearMap.fst ℝ Spinor ℝ).comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Spinor × ℝ))).contDiff.contMDiff.comp hv
  have hA (j : Fin 3) (y : M) : g.frame.deriv j q y = -(Complex.I * (A y j : ℂ)) * q y :=
    unit_phase_derivative hq h1 y (g.frame.vec j y)
  have hD : g.frame.dirac (fun y j => t' * g.frame.components u'.potential y j)
      (fun y => q y • s y) x = q x • g.frame.dirac B s x := by
    rw [show (fun y j => t' * g.frame.components u'.potential y j) = (fun y j => B y j + A y j)
      from funext fun y => funext fun j => hB y j]
    exact dirac_phase g.frame A B hq hs hA x
  have hcl (j : Fin 3) (z : Spinor) : cliff j (q x • z) = q x • cliff j z := by
    simpa only [cliffL_apply] using (cliffL j).map_smul (q x) z
  dsimp only [s,B] at hD
  simp only [hessian, changeVariation_apply, hΦ, hcl, smul_comm Complex.I (q x),
    realPair_unit_phase (h1 x), hD]
  simp only [smul_add, Finset.smul_sum, smul_comm (q x) (Complex.I * _),
    smul_comm (q x) ((v x).1 _)]

/-- A conjugating real-linear equivalence of the smooth eigenvectors preserves
gaps and the exact finite-rank window used by the frozen grading. -/
theorem spectrum_of_eigen_equiv (e : (M → Variation) ≃ₗ[ℝ] (M → Variation))
    (he : ∀ ev v, Eigen g r u t ev v ↔ Eigen g r' u' t' ev (e v)) (w : ℝ) :
    (inGap g r u t w ↔ inGap g r' u' t' w) ∧ windowRank g r u t w = windowRank g r' u' t' w := by
  constructor
  · constructor
    · intro h v hv
      obtain ⟨z,rfl⟩ := e.surjective v
      rw [h z ((he w z).mpr hv), map_zero]
    · intro h v hv
      apply e.injective
      rw [h (e v) ((he w v).mp hv), map_zero]
  · let V := {v | ∃ ev ∈ Set.Ico 0 w, Eigen g r u t ev v}
    let W := {v | ∃ ev ∈ Set.Ico 0 w, Eigen g r' u' t' ev v}
    have him : e.toLinearMap '' V = W := by
      ext v
      constructor
      · rintro ⟨z,⟨ev,hv,hz⟩,rfl⟩
        exact ⟨ev,hv,(he ev z).mp hz⟩
      · rintro ⟨ev,hw,hv⟩
        obtain ⟨z,rfl⟩ := e.surjective v
        exact ⟨z,⟨ev,hw,(he ev z).mpr hv⟩,rfl⟩
    change Module.finrank ℝ (Submodule.span ℝ V) = Module.finrank ℝ (Submodule.span ℝ W)
    rw [← him, ← Submodule.map_span]
    exact (Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq

include h1 in
/-- Gauge-equivalent Hessians have the same smooth eigenspaces, gaps and
window dimensions at arbitrary choices of the scale parameters. -/
theorem spectrum_gauge_equivalent
    (hB : ∀ y j, t' * g.frame.components u'.potential y j =
      t * g.frame.components u.potential y j + g.frame.components (phaseConnection hq) y j)
    (hΦ : ∀ x, (t'*Real.sqrt (2*r')) • u'.spinor x = q x • ((t*Real.sqrt (2*r)) • u.spinor x))
    (w : ℝ) :
    (inGap g r u t w ↔ inGap g r' u' t' w) ∧ windowRank g r u t w = windowRank g r' u' t' w := by
  let e := changeVariationEquiv q h1
  apply spectrum_of_eigen_equiv g e _ w
  intro ev v
  have hback (h : ContMDiff I 𝓘(ℝ,Variation) ∞ (e v)) : ContMDiff I 𝓘(ℝ,Variation) ∞ v := by
    have hstar : ContMDiff I 𝓘(ℝ,ℂ) ∞ (fun x => star (q x)) := Complex.conjCLE.contDiff.contMDiff.comp hq
    have hh := changeVariation_smooth hstar h
    change ContMDiff I 𝓘(ℝ,Variation) ∞ (e.symm (e v)) at hh
    simpa only [LinearEquiv.symm_apply_apply] using hh
  constructor
  · rintro ⟨hv,he⟩
    refine ⟨changeVariation_smooth hq hv, fun x => ?_⟩
    change hessian _ _ _ _ (fun y => changeVariation (q y) (v y)) x = _
    rw [hessian_phase_intertwines g hq h1 hB hΦ hv, he, map_smul]; rfl
  · rintro ⟨hv,he⟩
    have hs := hback hv
    refine ⟨hs, ?_⟩
    have heq : e (hessian g r u t v) = e (ev • v) := by
      funext x
      exact (hessian_phase_intertwines g hq h1 hB hΦ hs x).symm.trans ((he x).trans ((changeVariation (q x)).map_smul ev (v x)).symm)
    exact fun x => congrFun (e.injective heq) x

end
end Submission.Obl.Weinstein__chargeBoundInFixedGrading
