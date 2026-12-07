import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.CharacteristicComponent
import Submission.Obl.attachment_periodic_access_height.CharacteristicAnchors
import Submission.Obl.attachment_periodic_access_height.Reduction

-- v4.36 port: noncomputable section
noncomputable section


/-!
# The relative wake of the common-landing locus

`commonLandingLocus` is the closure of the Mandelbar parameters at which the rays `371/1023` and
`404/1023` land together. The open set `relativeWake` is the set of parameters closer to that
locus than to the rest of the Mandelbar set (the construction of x0288's 11:16Z post). It is open,
contains `H` (so `cW`), its closure misses `0`, and its frontier meets the Mandelbar set only at
attachment points `L ∩ closure (Mandelbar \ L)` (`relativeWake_properties`). So the core
statement follows from the data at attachment points (`core_of_relative_boundary`).
-/

open Complex Filter Topology Set Function Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

/-- The closure of the common-landing locus. -/
def commonLandingLocus : Set ℂ :=
  closure {a : ℂ | a ∈ Mandelbar ∧ CharacteristicCommonLanding a}

/-- Parameters closer to the common-landing locus than to the rest of the Mandelbar set. -/
def relativeWake : Set ℂ :=
  {c : ℂ | infDist c commonLandingLocus < infDist c (Mandelbar \ commonLandingLocus)}

lemma isClosed_commonLandingLocus : IsClosed commonLandingLocus := isClosed_closure

lemma component_subset_commonLanding {H : Set ℂ}
    (hH : H = connectedComponentIn AttractingFive cW) :
    H ⊆ {a : ℂ | a ∈ Mandelbar ∧ CharacteristicCommonLanding a} := by
  intro a ha
  have haA : a ∈ AttractingFive := by rw [hH] at ha; exact connectedComponentIn_subset _ _ ha
  have haM := attractingFive_subset_mandelbar haA
  have hside := interior_subset (component_subset_interior_characteristicSide hH ha)
  rcases hside with h | h
  · exact h
  · exact absurd haM h.1

lemma component_subset_commonLandingLocus {H : Set ℂ}
    (hH : H = connectedComponentIn AttractingFive cW) : H ⊆ commonLandingLocus :=
  (component_subset_commonLanding hH).trans subset_closure

lemma commonLandingLocus_subset_closure_side :
    commonLandingLocus ⊆ closure characteristicSide := by
  apply closure_mono
  intro a ha
  exact Or.inl ha

lemma zero_not_mem_commonLandingLocus : (0 : ℂ) ∉ commonLandingLocus := fun h =>
  zero_not_mem_closure_characteristicSide (commonLandingLocus_subset_closure_side h)

lemma zero_mem_rest : (0 : ℂ) ∈ Mandelbar \ commonLandingLocus :=
  ⟨zero_mem_mandelbar, zero_not_mem_commonLandingLocus⟩

theorem relativeWake_properties {H : Set ℂ} (hH : H = connectedComponentIn AttractingFive cW) :
    IsOpen relativeWake ∧ cW ∈ relativeWake ∧ (0 : ℂ) ∉ closure relativeWake ∧
      H ⊆ relativeWake ∧
      ∀ c ∈ frontier relativeWake ∩ Mandelbar, c ∈ commonLandingLocus ∧
        c ∈ closure (Mandelbar \ commonLandingLocus) := by
  set L := commonLandingLocus with hL
  set N := Mandelbar \ commonLandingLocus with hN
  have hNne : N.Nonempty := ⟨0, zero_mem_rest⟩
  have hHL := component_subset_commonLandingLocus hH
  have hcW : cW ∈ H := by
    rw [hH]
    exact mem_connectedComponentIn marked_mem_attractingFive
  have hLne : L.Nonempty := ⟨cW, hHL hcW⟩
  have hcont : Continuous fun c => infDist c L := continuous_infDist_pt L
  have hcont' : Continuous fun c => infDist c N := continuous_infDist_pt N
  have hopen : IsOpen relativeWake := isOpen_lt hcont hcont'
  have hHo : IsOpen H := by rw [hH]; exact isOpen_attractingFive.connectedComponentIn
  -- `H` is far from `N`
  have hHB : H ⊆ relativeWake := by
    intro c hc
    show infDist c L < infDist c N
    rw [(mem_closure_iff_infDist_zero hLne).mp (subset_closure (hHL hc))]
    rcases (infDist_nonneg : 0 ≤ infDist c N).lt_or_eq with h | h
    · exact h
    · exfalso
      have hcl : c ∈ closure N := (mem_closure_iff_infDist_zero hNne).mpr h.symm
      obtain ⟨a, haH, haN⟩ := mem_closure_iff.mp hcl H hHo hc
      exact haN.2 (hHL haH)
  refine ⟨hopen, hHB hcW, ?_, hHB, ?_⟩
  · -- `0` has a neighbourhood closer to `N`
    intro h0
    have hopen' : IsOpen {c : ℂ | infDist c N < infDist c L} := isOpen_lt hcont' hcont
    have h0' : (0 : ℂ) ∈ {c : ℂ | infDist c N < infDist c L} := by
      show infDist 0 N < infDist 0 L
      rw [(mem_closure_iff_infDist_zero hNne).mp (subset_closure zero_mem_rest)]
      rcases (infDist_nonneg : 0 ≤ infDist (0 : ℂ) L).lt_or_eq with h | h
      · exact h
      · exact absurd ((mem_closure_iff_infDist_zero hLne).mpr h.symm)
          (by rw [isClosed_commonLandingLocus.closure_eq]; exact zero_not_mem_commonLandingLocus)
    obtain ⟨c, hc1, hc2⟩ := mem_closure_iff.mp h0 _ hopen' h0'
    have hc1' : infDist c N < infDist c L := hc1
    have hc2' : infDist c L < infDist c N := hc2
    exact lt_asymm hc1' hc2'
  · rintro c ⟨hcf, hcM⟩
    have hcl : infDist c L ≤ infDist c N := by
      have hsub : closure relativeWake ⊆ {c : ℂ | infDist c L ≤ infDist c N} :=
        closure_minimal (fun x (hx : infDist x L < infDist x N) => show infDist x L ≤ infDist x N
          from le_of_lt hx) (isClosed_le hcont hcont')
      exact hsub hcf.1
    have hnot : ¬ infDist c L < infDist c N := by
      have := hcf.2
      rwa [hopen.interior_eq] at this
    have heq : infDist c L = infDist c N := le_antisymm hcl (not_lt.mp hnot)
    by_cases hcL : c ∈ L
    · refine ⟨hcL, ?_⟩
      rw [mem_closure_iff_infDist_zero hNne, ← heq]
      exact (mem_closure_iff_infDist_zero hLne).mp (subset_closure hcL)
    · exfalso
      have h1 : infDist c N = 0 := (mem_closure_iff_infDist_zero hNne).mp (subset_closure ⟨hcM, hcL⟩)
      rw [← heq] at h1
      have h2 := (mem_closure_iff_infDist_zero hLne).mpr h1
      rw [isClosed_commonLandingLocus.closure_eq] at h2
      exact hcL h2

/-- The data required at attachment points of the common-landing locus. -/
def RelativeBoundaryStatement : Prop :=
  ∀ H : Set ℂ, H = connectedComponentIn AttractingFive cW →
    ∀ c ∈ Mandelbar, c ∈ commonLandingLocus → c ∈ closure (Mandelbar \ commonLandingLocus) →
      ∃ (z : ℂ) (γ : ℝ → ℂ), Data c z ∧
        ¬ IsPreconnected ({w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M} \ {z}) ∧
        c ∈ frontier H ∧ Access c z γ ∧
        ∃ (Φ Ψ : ℂ → ℂ) (U : Set ℂ) (R : ℝ), Att c z Φ U ∧ Rep c z Ψ R ∧
          HeightBound c z γ Φ Ψ R

theorem core_of_relative_boundary (h : RelativeBoundaryStatement) : CoreStatement := by
  intro H hH
  obtain ⟨hopen, hmarked, hzero, hHB, hfr⟩ := relativeWake_properties hH
  refine ⟨relativeWake, hopen, hmarked, hzero, hHB, fun c hc _ => ?_⟩
  obtain ⟨hcL, hcN⟩ := hfr c hc
  exact h H hH c hc.2 hcL hcN

end Submission.Obl.attachment_periodic_access_height
