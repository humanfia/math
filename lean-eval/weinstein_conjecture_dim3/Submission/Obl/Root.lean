import ChallengeDeps
import Submission.Obl.Root.Components
import Submission.Obl.Weinstein__boundedEnergyMonopoleFields
import Submission.Obl.Weinstein__monopoleTransverseEstimates
import Submission.Obl.Weinstein__vortexDiskCompactness
import Submission.Obl.Weinstein__invariantConcentrationSet

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.Root

/-- In a compact invariant set locally contained in bounded orbit segments, an
accumulation point of the integer iterates is reached at two distinct times. -/
private theorem noninjective_of_local_segments {M : Type*} [TopologicalSpace M]
    [FirstCountableTopology M] (φ : Flow ℝ M) {Z : Set M}
    (hne : Z.Nonempty) (hc : IsCompact Z)
    (hinv : ∀ (t : ℝ) (x : M), x ∈ Z → φ t x ∈ Z)
    (hseg : ∀ y ∈ Z, ∃ U ∈ 𝓝 y, ∃ L : ℝ, ∀ p ∈ U, p ∈ Z →
      ∃ s ∈ Icc (-L) L, φ s y = p) :
    ∃ x : M, ¬ Function.Injective (fun t : ℝ ↦ φ t x) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy, k, hk, hlim⟩ :=
    hc.tendsto_subseq (x := fun n : ℕ ↦ φ (n : ℝ) x) (fun n ↦ hinv _ _ hx)
  obtain ⟨U, hU, L, hcover⟩ := hseg y hy
  have hmem : ∀ᶠ n in atTop, φ (k n : ℝ) x ∈ U := hlim hU
  have htime : Tendsto (fun n ↦ (k n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk.tendsto_atTop
  have hit (n : ℕ) (s : ℝ) (h : φ s y = φ (k n : ℝ) x) : φ ((k n : ℝ) - s) x = y := by
    rw [sub_eq_neg_add, φ.map_add, ← h, ← φ.map_add, neg_add_cancel, φ.map_zero_apply]
  obtain ⟨i, hi⟩ := hmem.exists
  obtain ⟨s, _, hs⟩ := hcover _ hi (hinv _ _ hx)
  obtain ⟨j, hj, hlarge⟩ := (hmem.and (htime.eventually_gt_atTop ((k i : ℝ) - s + L))).exists
  obtain ⟨t, ht, hteq⟩ := hcover _ hj (hinv _ _ hx)
  refine ⟨x, fun h ↦ ?_⟩
  have heq := h ((hit j t hteq).trans (hit i s hs).symm)
  linarith [ht.2]

end Submission.Obl.Root

namespace Submission

theorem weinstein_conjecture_dim_three (E' : Type*) [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E']
    (H' : Type*) [TopologicalSpace H']
    (I' : ModelWithCorners ℝ E' H')
    (M' : Type*) [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    [T2Space M'] [CompactSpace M'] [Nonempty M'] [Fact (Module.finrank ℝ E' = 3)]
    [I'.Boundaryless]
    (α : OneForm I' (M := M')) (dα : TwoForm I' (M := M'))
    (R : ∀ x : M', TangentSpace I' x)
    (_hcontact : IsContactForm3 I' α dα)
    (_hReeb : IsReebVectorField I' α dα R) :
    HasClosedReebOrbit I' R := by
  apply Obl.Root.hasClosedReebOrbit_of_connected _hcontact _hReeb
  intro M _ _ _ _ _ _ a da V ha hV
  have hsmooth := Lib.ReebFlow.contMDiff_reeb ha hV
  obtain ⟨φ, hφ⟩ := Lib.ReebFlow.exists_integratingFlow (hsmooth.of_le (by simp))
  obtain ⟨r, m, hr, hdeficit, hbox⟩ :=
    Weinstein.boundedEnergyMonopoleFields E' H' I' M a da V φ ha hV hφ
  have := Manifold.metrizableSpace I' M
  obtain ⟨Z, hne, hc, hinv, hseg⟩ :=
    Weinstein.invariantConcentrationSet M φ m hdeficit (fun x ↦ by
      obtain ⟨τ, f, hτ, hrep, hbounds⟩ := hbox x
      obtain ⟨htime, hslice⟩ := Weinstein.monopoleTransverseEstimates r τ f hr hτ hbounds
      exact ⟨τ, f, hτ, hrep, htime, Weinstein.vortexDiskCompactness r _ hr hslice⟩)
  obtain ⟨x, hx⟩ := Obl.Root.noninjective_of_local_segments φ hne hc hinv hseg
  exact (Lib.ReebFlow.hasClosedReebOrbit_iff_exists_noninjective ha hV).mpr
    ⟨fun t ↦ φ t x, hφ x, hx⟩

end Submission
