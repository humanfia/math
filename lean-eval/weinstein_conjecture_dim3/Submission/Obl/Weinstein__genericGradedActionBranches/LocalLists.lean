import Submission.Obl.Weinstein__genericGradedActionBranches.ActionGerms
import Submission.Obl.Weinstein__genericGradedActionBranches.Grading
import Submission.Obl.Weinstein__genericGradedActionBranches.TranslatedBranches
import Submission.Obl.Weinstein__chargeBoundInFixedGrading
import Submission.Obl.Weinstein__gradedMonopoleTubeCompactness
import Submission.Obl.Weinstein__irreducibleActionHalfArcs

/-! # Local lists from the finite tube cover and the action germs in each tube -/

namespace Submission.Obl.Weinstein__genericGradedActionBranches

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.MonopoleCurve
open Filter Set
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {h : OneForm I (M := M)} {d : ℤ}

private def Covers (h : OneForm I (M := M)) (d : ℤ) (A : Finset C(ℝ, ℝ)) (s : ℝ) : Prop :=
  ∀ w, IrreducibleAt g h s w → HasGrading g s w d → ∃ v ∈ A, v s = criticalValue g h s w

/-- Enumerate the distinct values at the center and keep a realizing function for each. -/
private theorem list_at {s : ℝ} (A : Finset C(ℝ, ℝ))
    (hreal : ∀ v ∈ A, Realized g h d s v)
    (hcover : ∀ᶠ t in 𝓝 s, Covers g h d A t)
    (hstable : ∀ᶠ t in 𝓝 s, ∀ v ∈ A, ∀ w ∈ A, v s = w s → v t = w t) :
    LocalList g h d s := by
  classical
  let values := A.image (fun v => v s)
  have hrep (b : ↥values) : ∃ v ∈ A, v s = b.val := Finset.mem_image.mp b.property
  choose rep hmem hval using hrep
  let e := (Fintype.equivFin ↥values).symm
  choose p hsol hdeg hvalue hder using
    fun i : Fin (Fintype.card ↥values) => hreal (rep (e i)) (hmem _)
  refine ⟨_, fun i => rep (e i), p, ?_, fun i => ?_, ?_⟩
  · intro i j hij
    apply e.injective
    exact Subtype.ext ((hval _).symm.trans (hij.trans (hval _)))
  · exact ⟨hsol i, fun j hj => grading_unique g (hsol i).1 hj (hdeg i), hvalue i, hder i⟩
  · filter_upwards [hcover, hstable] with t hc hs
    intro w hw hne hd
    obtain ⟨v, hv, heq⟩ := hc w ⟨hw, hne⟩ hd
    let b : ↥values := ⟨v s, Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩
    refine ⟨e.symm b, ?_⟩
    rw [e.apply_symm_apply]
    exact heq.symm.trans (hs v hv (rep b) (hmem b) (hval b).symm)

/-- After restricting to the interior of one side, the union of the charts
yields a list at every point sufficiently close to the center. -/
private theorem lists_on_side {r σ : ℝ} (A : Finset C(ℝ, ℝ)) (ha : ∀ v ∈ A, RootGerm r σ v)
    (hnear : ∀ᶠ s in side r σ, (∀ v ∈ A, Realized g h d s v) ∧ Covers g h d A s) :
    ∀ᶠ s in side r σ, LocalList g h d s := by
  filter_upwards [hnear, side_localizes (hnear.mono fun _ h => h.2), stable_coincidences A ha]
    with s hc hcover hstable
  exact list_at g A hc.1 hcover hstable

theorem graded_tail_of_parameter_regular
    (hreg : ∀ (r : ℝ) (u : Configuration I M), 1 < r → IrreducibleAt g h r u →
      ParameterRegular g r u) : GradedTail g h := by
  classical
  intro d
  obtain ⟨T, K, p, hp, hcharge⟩ := Weinstein.chargeBoundInFixedGrading E H I M a c g h 1 1 d le_rfl
  obtain ⟨B, cover⟩ := Weinstein.gradedMonopoleTubeCompactness E H I M a c g h d T K p hp
    (by simpa only [one_mul] using hcharge)
  apply locally_finite_exceptions (B := max B 1)
  intro r hr
  have hrB := (le_max_left B 1).trans_lt hr
  have hr1 := (le_max_right B 1).trans_lt hr
  have onSide (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : ∀ᶠ s in side r σ, LocalList g h d s := by
    let Fiber := {u : Configuration I M // IrreducibleAt g h r u}
    have chart (u : Fiber) := Weinstein.irreducibleActionHalfArcs E H I M a c g h d r σ u.val
      hr1 hσ u.property (hreg r u.val hr1 u.property)
    choose ρ hρ charts hgerm hlocal using chart
    obtain ⟨F, hF⟩ := cover r hrB ρ hρ
    let A := F.biUnion charts
    apply lists_on_side g A
    · intro v hv
      obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp hv
      exact hgerm u v hu
    · have hall := F.eventually_all.mpr (fun u _ => hlocal u)
      have hF' := hF.filter_mono (show side r σ ≤ 𝓝 r from nhdsWithin_le_nhds)
      filter_upwards [hall, hF'] with s hs hsub
      constructor
      · intro v hv
        obtain ⟨u, hu, hv'⟩ := Finset.mem_biUnion.mp hv
        exact (hs u hu).1 v hv'
      · intro w hw hd
        obtain ⟨u, hu, w', hw', hd', hclose, hvalue⟩ := hsub w hw hd
        obtain ⟨v, hv, heq⟩ := (hs u hu).2 w' hw' hd' hclose
        exact ⟨v, Finset.mem_biUnion.mpr ⟨u, hu, hv⟩, heq.trans hvalue⟩
  exact eventually_punctured_of_sides (onSide 1 (Or.inl rfl)) (onSide (-1) (Or.inr rfl))

end Submission.Obl.Weinstein__genericGradedActionBranches
