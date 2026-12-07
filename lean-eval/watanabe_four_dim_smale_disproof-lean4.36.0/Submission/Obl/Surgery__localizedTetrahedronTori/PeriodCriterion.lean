import Submission.Obl.Surgery__localizedTetrahedronTori.ChamberPeriod

/-! Equivalence between the four-switch criterion and a single nonzero cut-torus period. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori

open Submission.Lib TetrahedronIntegral TetrahedronTorus DiskGraphForms MeasureTheory
open Submission.Obl.Configuration__existsClutchingPropagator
open scoped ContDiff

noncomputable section

def zeroCoordinates : PairCoordinates where
  toFun _ := 0
  smooth := contDiff_const
  exchange_eq := rfl
  first_period _ _ _ _ := rfl
  second_period _ _ _ _ := rfl
  diagonal _ _ := rfl
  far _ _ := rfl

/-- The ordinary angular form is the pullback by the chord in every fiber. -/
def standardTorus := auxiliaryTorus 0 zeroCoordinates 0

theorem standard_interior {z : PairChart} (hz : z.2.1 ≠ z.2.2) :
    interior standardTorus.form z = pull chord DiskAngular.normalizedAngular z := by
  change interior (auxiliaryForm 0 zeroCoordinates 0) z = _
  rw [auxiliaryForm_interior _ _ _ hz, auxiliaryInterior]
  have he : pairDirection 0 = NormedSpace.normalize ∘ chord := by
    funext w
    simp [pairDirection, tilt_zero]
  rw [he, pull_normalized (smooth_chord.differentiable (by simp) z) (sub_ne_zero.mpr hz.symm)]
  change _ + pull (fun _ : PairChart ↦ (0 : Triple)) _ z = _
  rw [pull_constant, add_zero]

private theorem internal_value {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {v e : ℕ} (a b : Fin e → Fin (v+1)) {x : P → Fin (v+1) → E} {z : P}
    (D : Fin e → P [⋀^Fin 3]→L[ℝ] ℝ) (t : Fin e × Fin 3 → P)
    (h : ∀ i, D i = internalEdgeForm a b x z i)
    (hx : ∀ i, DifferentiableAt ℝ (fun y ↦ x y i) z)
    (hs : ∀ i, x z (a i) ≠ x z (b i)) (hd : v * 4 < e * 3) : edgeWedge D t = 0 := by
  rw [show D = _ from funext h, internalEdgeWedge_zero a b hx hs hd]
  rfl

theorem standard_density {z : Total} (h : z ∈ configurations) :
    density standardTorus.form z = 0 := by
  have hv (j : Fin 4) : DifferentiableAt ℝ (fun x ↦ vertex x j) z := by
    suffices hs : ContDiff ℝ ∞ (fun x ↦ vertex x j) from hs.differentiable (by simp) z
    unfold vertex
    fun_prop
  have he (e : Fin 6) : pull (edgeProjection e) (interior standardTorus.form) z =
      internalEdgeForm startVertex endVertex vertex z e := by
    have hd : (edgeProjection e z).2.1 ≠ (edgeProjection e z).2.2 := h.2.ne (endpoints_distinct e)
    rw [pull_eq_of_value _ (standard_interior hd), pull_compose _
      ((smooth_projection e).differentiable (by simp) _) (smooth_chord.differentiable (by simp) _)]
    rfl
  exact internal_value startVertex endVertex _ _ he hv (fun e ↦ h.2.ne (endpoints_distinct e)) (by decide)

theorem standard_period : period standardTorus = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun _ ↦ standard_density

def emptyRegions : Regions where
  piece _ := ∅
  measurable _ := MeasurableSet.empty
  disjoint _ _ _ := by simp

theorem labelled_empty (T : CutTorus) : labelledPeriod T emptyRegions = 0 := by
  have he : TetrahedronLocalization.chamber emptyRegions.piece 1 = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ h.2 0
  simp [labelledPeriod, he]

theorem full_period_criterion :
    (∃ (T : Bool → Bool → CutTorus) (U : Bool → Bool → Regions),
      switchSum (fun a b ↦ period (T a b)) =
        24 * switchSum (fun a b ↦ labelledPeriod (T a b) (U a b)) ∧
      switchSum (fun a b ↦ labelledPeriod (T a b) (U a b)) ≠ 0) ↔
    ∃ T : CutTorus, period T ≠ 0 := by
  constructor
  · rintro ⟨T,U,he,hn⟩
    by_contra! h
    simp [switchSum, h] at he
    exact hn (by simpa [switchSum] using he)
  · rintro ⟨T,hT⟩
    obtain ⟨A,hA⟩ := realize_labelled_period (period T / 24)
    let tori (a b : Bool) : CutTorus := if a then (if b then T else A) else (if b then standardTorus else A)
    let regions (a b : Bool) : Regions := if a || b then emptyRegions else chamberRegions
    refine ⟨tori,regions,?_,?_⟩
    · simp [switchSum, tori, regions, hA, standard_period, labelled_empty]
      ring
    · simpa [switchSum, tori, regions, hA, labelled_empty] using hT

end

end Submission.Obl.Surgery__localizedTetrahedronTori
