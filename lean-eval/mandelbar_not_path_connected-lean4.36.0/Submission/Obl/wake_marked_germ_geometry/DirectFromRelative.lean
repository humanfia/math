import Submission.Port.RealIrreducible
import Submission.Obl.wake_marked_germ_geometry.ProtectedExits
import Submission.Obl.wake_marked_germ_geometry.ExitTopology
import Submission.Obl.wake_marked_germ_geometry.EquatorGerm
import Submission.Obl.nonsymmetric_parabolic_five_witness
import Submission.Obl.periodic_escaping_access_fundamental_loop
import Submission.Obl.periodic_access_height_normalization
import Submission.Obl.root_repelling_loop_nonzero_height_band
import Submission.Obl.relative_characteristic_wake

-- v4.36 port: noncomputable section
noncomputable section


/-!
# o005 from protected attachment points of the common-landing locus

o104 (`relative_characteristic_wake`, accepted) gives, for the closure `RelLocus` of the
371/404 common-landing locus, an open wake `B ⊇ markedH` whose Mandelbar frontier consists of
attachment points `RelLocus ∩ closure (Mandelbar \ RelLocus)`.  Exit points of `closure B` are
frontier points (`exit_mem_frontier`), so `wake_of_relative_attachments` proves o005 as soon
as every attachment point is a `ProtectedParameter`.  `protected_of_periodic_access` gives
that protection from simple parabolic data, the root cut, `c ∈ frontier markedH` and a
periodic escaping access with the one-pair height bound (the conclusions of o064's local
children), through the accepted o089 (all pairs), o066 (loops) and o033 (nonzero heights);
height `0` is left to o013 inside `wake_of_protected_exits`.
-/

namespace Submission.Obl.wake_marked_germ_geometry

open Filter Topology LeanEval.ComplexAnalysis

/-- The Böttcher chart predicate of o104's statement. -/
def RelBottcher (c : ℂ) (b : OpenPartialHomeomorph ℂ ℂ) : Prop :=
  b.source = {w : ℂ | ¬ (∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (Tantibar c) n w‖ ≤ M)} ∧
    b.target = {w : ℂ | 1 < ‖w‖} ∧ AnalyticOnNhd ℂ (fun w : ℂ => b w) b.source ∧
    AnalyticOnNhd ℂ (fun w : ℂ => b.symm w) b.target ∧
    (∀ w : ℂ, w ∈ b.source → b (Nat.iterate (Tantibar c) 1 w) = (starRingEnd ℂ (b w)) ^ 2) ∧
    Filter.Tendsto (fun w : ℂ => b w / w) (Filter.cocompact ℂ) (nhds (1 : ℂ))

/-- The external ray of angle `k / 1023` in o104's statement. -/
noncomputable def RelRay (b : OpenPartialHomeomorph ℂ ℂ) (k : ℤ) (s : ℝ) : ℂ :=
  b.symm (Complex.exp (Complex.ofReal (Real.rpow 1024 s) +
    Complex.ofReal (2 * Real.pi * (k : ℝ) / 1023) * Complex.I))

/-- o104's closed set: the closure of the 371/404 common-landing locus in Mandelbar. -/
def RelLocus : Set ℂ :=
  closure {c : ℂ | c ∈ Mandelbar ∧ ∃ b : OpenPartialHomeomorph ℂ ℂ, RelBottcher c b ∧
    ∃ p : ℂ, Filter.Tendsto (RelRay b 371) Filter.atBot (nhds p) ∧
      Filter.Tendsto (RelRay b 404) Filter.atBot (nhds p)}

/-- A periodic escaping access to `z` (o089's hypothesis on `γ`). -/
def PeriodicAccess (c z : ℂ) (γ : ℝ → ℂ) : Prop :=
  Continuous γ ∧ Function.Injective γ ∧ Filter.Tendsto γ Filter.atBot (nhds z) ∧
    (∀ s : ℝ, Nat.iterate (Tantibar c) 10 (γ s) = γ (s + 1)) ∧
    (∀ s : ℝ, ¬ (∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (Tantibar c) n (γ s)‖ ≤ M)) ∧
    (∀ s t : ℝ, γ s ≠ Nat.iterate (Tantibar c) 5 (γ t))

/-- The access height bound in one normalized pair (o089's hypothesis). -/
def AccessHeightBound (c z : ℂ) (γ : ℝ → ℂ) : Prop :=
  ∃ (Φ Ψ : ℂ → ℂ) (U : Set ℂ) (R : ℝ), AttCoord c z Φ U ∧ RepCoord c z Ψ R ∧
    ∃ t : ℝ, Filter.Eventually (fun n : ℕ => (Φ (Nat.iterate (Tantibar c) (10 * n) c)).im = t)
      Filter.atTop ∧
    ∀ a : ℝ, ∃ (q : ℝ) (ξ : ℂ), q < a ∧ ξ.re < -R - 2 ∧ Ψ ξ = γ q ∧ |t| ≤ |ξ.im|

/-- Protection from a periodic access with the one-pair height bound: o089 gives the bound
in every normalized pair, o066 a loop through the access, o033 an escaping point at a nonzero
critical height. -/
theorem protected_of_periodic_access {c z : ℂ} {γ : ℝ → ℂ} (hD : ParabolicData c z)
    (hroot : CutsFilledJulia c z) (hcH : c ∈ frontier markedH) (hγ : PeriodicAccess c z γ)
    (hbound : AccessHeightBound c z γ) : ProtectedParameter c := by
  refine ⟨z, hD, hroot, hcH, ?_⟩
  intro Φ Ψ U R hAtt hRep
  obtain ⟨t, ht, hall⟩ := Submission.periodic_access_height_normalization c z γ hD hγ hbound
    Φ Ψ U R hAtt hRep
  by_cases ht0 : t = 0
  · left
    simpa [ht0] using ht
  · right
    obtain ⟨a, hloops⟩ := Submission.periodic_escaping_access_fundamental_loop c z γ Ψ R hD hγ hRep
    obtain ⟨q, ξ, hq, hξ, heq, htξ⟩ := hall a
    obtain ⟨σ, hσ, hσheight⟩ := hloops q hq ξ hξ heq
    obtain ⟨ζ, hζre, hζim, hζesc⟩ := Submission.root_repelling_loop_nonzero_height_band c z
      Ψ R σ hD hroot hRep hσ t ht0 (htξ.trans hσheight)
    exact ⟨ζ, hζre, by simpa [hζim] using ht, hζesc⟩

/-- **o005 from protected attachment points** of the common-landing locus (with o104). -/
theorem wake_of_relative_attachments
    (hatt : ∀ c : ℂ, c ∈ Mandelbar → c ∈ RelLocus ∩ closure (Mandelbar \ RelLocus) →
      ProtectedParameter c) :
    ∃ B : Set ℂ, ∃ c z : ℂ, IsOpen B ∧ Complex.mk (-5883 / 5000) (447 / 2500) ∈ B ∧ (0 : ℂ) ∉ closure B ∧ Complex.im (c ^ 3) ≠ 0 ∧ Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (0)) ∧ Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (z) = z ∧ (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (z) ≠ z) ∧ deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 ∧ deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 ∧ Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) Filter.atTop (nhds z) ∧ (∀ c₀ ∈ frontier B ∩ LeanEval.ComplexAnalysis.Mandelbar, ∀ (γ : C(unitInterval, ℂ)) (t₀ : unitInterval), (∀ t, γ t ∈ LeanEval.ComplexAnalysis.Mandelbar) → γ t₀ = c₀ → t₀ < 1 → (∀ t, t₀ < t → γ t ∉ closure B) → ∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧ deriv h z ≠ 0 ∧ h z = starRingEnd ℂ z ∧ Filter.Eventually (fun w : ℂ => h (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10) (w)) = Nat.iterate (LeanEval.ComplexAnalysis.Tantibar (starRingEnd ℂ c)) (10) (h w)) (nhds z) ∧ (∃ N : ℕ, ∀ n : ℕ, N ≤ n → h (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) = starRingEnd ℂ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)))) := by
  obtain ⟨c, z, hD⟩ := Submission.nonsymmetric_parabolic_five_witness
  obtain ⟨B, hBo, hcW, h0, hHB, hfr⟩ := Submission.relative_characteristic_wake RelLocus markedH
    rfl rfl
  refine wake_of_protected_exits equatorGermStatement_of_children B c z hBo hcW h0 hHB hD ?_
  intro γ t₀ hγ ht₀B ht₀ hout
  exact hatt (γ t₀) (hγ t₀) (hfr (γ t₀) ⟨exit_mem_frontier hBo γ t₀ ht₀B ht₀ hout, hγ t₀⟩)

/-- **o005 from local attachment data**: at every attachment point some `z` and `γ` give
simple parabolic data, the root cut, `c ∈ frontier markedH`, a periodic access and the
one-pair height bound (what o064's local children provide). -/
theorem wake_of_attachment_access
    (hloc : ∀ c : ℂ, c ∈ Mandelbar → c ∈ RelLocus ∩ closure (Mandelbar \ RelLocus) →
      ∃ (z : ℂ) (γ : ℝ → ℂ), ParabolicData c z ∧ CutsFilledJulia c z ∧ c ∈ frontier markedH ∧
        PeriodicAccess c z γ ∧ AccessHeightBound c z γ) :
    ∃ B : Set ℂ, ∃ c z : ℂ, IsOpen B ∧ Complex.mk (-5883 / 5000) (447 / 2500) ∈ B ∧ (0 : ℂ) ∉ closure B ∧ Complex.im (c ^ 3) ≠ 0 ∧ Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (0)) ∧ Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (z) = z ∧ (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (z) ≠ z) ∧ deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 ∧ deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 ∧ Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) Filter.atTop (nhds z) ∧ (∀ c₀ ∈ frontier B ∩ LeanEval.ComplexAnalysis.Mandelbar, ∀ (γ : C(unitInterval, ℂ)) (t₀ : unitInterval), (∀ t, γ t ∈ LeanEval.ComplexAnalysis.Mandelbar) → γ t₀ = c₀ → t₀ < 1 → (∀ t, t₀ < t → γ t ∉ closure B) → ∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧ deriv h z ≠ 0 ∧ h z = starRingEnd ℂ z ∧ Filter.Eventually (fun w : ℂ => h (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10) (w)) = Nat.iterate (LeanEval.ComplexAnalysis.Tantibar (starRingEnd ℂ c)) (10) (h w)) (nhds z) ∧ (∃ N : ℕ, ∀ n : ℕ, N ≤ n → h (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) = starRingEnd ℂ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)))) := by
  refine wake_of_relative_attachments ?_
  intro c hc hatt
  obtain ⟨z, γ, hD, hroot, hcH, hγ, hbound⟩ := hloc c hc hatt
  exact protected_of_periodic_access hD hroot hcH hγ hbound

end Submission.Obl.wake_marked_germ_geometry
