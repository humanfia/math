import Submission.Port.RealIrreducible
import Submission.Obl.wake_marked_germ_geometry.DirectFromRelative

-- v4.36 port: noncomputable section
noncomputable section


/-!
# o005 directly from the children o108-o111 of o064's split

x0327's split of o064 (accepted 2026-10-12T20:19Z) separates the global localization of the
attachment points of the 371/404 common-landing locus (o108: within `1/100` of `cW`) from the
local dynamics there (o109 neutral data and the root cut, o110 simplicity and `c ∈ frontier H`,
o111 a periodic access with the one-pair height bound).  `wake_of_localized_split` feeds them
into `wake_of_attachment_access` (o104's wake, o089, o066, o033, o013), so o005 can be
submitted as soon as o108-o111 are accepted, without the o064/o032/o015 glue.  The four frozen
statements enter as hypotheses until then.
-/

namespace Submission.Obl.wake_marked_germ_geometry

open Filter Topology LeanEval.ComplexAnalysis

/-- The frozen statement of o108 (`marked_attachment_localization`). -/
def LocalizationStatement : Prop :=
  ∀ (L : Set ℂ) (c : ℂ), (fun (F : ℂ → ℕ → ℂ → ℂ) (r : OpenPartialHomeomorph ℂ ℂ → ℤ → ℝ → ℂ) => (fun (D : ℂ → OpenPartialHomeomorph ℂ ℂ → Prop) => L = closure {c : ℂ | c ∈ LeanEval.ComplexAnalysis.Mandelbar ∧ ∃ b : OpenPartialHomeomorph ℂ ℂ, D c b ∧ ∃ p : ℂ, Filter.Tendsto (r b 371) Filter.atBot (nhds p) ∧ Filter.Tendsto (r b 404) Filter.atBot (nhds p)} → c ∈ LeanEval.ComplexAnalysis.Mandelbar → c ∈ L ∩ closure (LeanEval.ComplexAnalysis.Mandelbar \ L) → ‖c - Complex.mk (-5883 / 5000) (447 / 2500)‖ ≤ 1 / 100) (fun (c : ℂ) (b : OpenPartialHomeomorph ℂ ℂ) => b.source = {w : ℂ | ¬ (∃ M : ℝ, ∀ n : ℕ, ‖F c n w‖ ≤ M)} ∧ b.target = {w : ℂ | 1 < ‖w‖} ∧ AnalyticOnNhd ℂ (fun w : ℂ => b w) b.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => b.symm w) b.target ∧ (∀ w : ℂ, w ∈ b.source → b (F c 1 w) = (starRingEnd ℂ (b w)) ^ 2) ∧ Filter.Tendsto (fun w : ℂ => b w / w) (Filter.cocompact ℂ) (nhds (1 : ℂ)))) (fun (c : ℂ) (n : ℕ) => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n) (fun (b : OpenPartialHomeomorph ℂ ℂ) (k : ℤ) (s : ℝ) => b.symm (Complex.exp (Complex.ofReal (Real.rpow 1024 s) + Complex.ofReal (2 * Real.pi * (k : ℝ) / 1023) * Complex.I)))

/-- The frozen statement of o109 (`localized_attachment_neutral_data`). -/
def LocalizedNeutralStatement : Prop :=
  ∀ (L : Set ℂ) (c : ℂ), (fun (F : ℂ → ℕ → ℂ → ℂ) (r : OpenPartialHomeomorph ℂ ℂ → ℤ → ℝ → ℂ) => (fun (D : ℂ → OpenPartialHomeomorph ℂ ℂ → Prop) => L = closure {c : ℂ | c ∈ LeanEval.ComplexAnalysis.Mandelbar ∧ ∃ b : OpenPartialHomeomorph ℂ ℂ, D c b ∧ ∃ p : ℂ, Filter.Tendsto (r b 371) Filter.atBot (nhds p) ∧ Filter.Tendsto (r b 404) Filter.atBot (nhds p)} → c ∈ LeanEval.ComplexAnalysis.Mandelbar → c ∈ L ∩ closure (LeanEval.ComplexAnalysis.Mandelbar \ L) → ‖c - Complex.mk (-5883 / 5000) (447 / 2500)‖ ≤ 1 / 100 → ∃ z : ℂ, (Complex.im (c ^ 3) ≠ 0 ∧ Function.Injective (fun n : ℕ => F c n 0) ∧ F c 5 z = z ∧ (∀ n : ℕ, 0 < n → n < 5 → F c n z ≠ z) ∧ deriv (F c 10) z = 1 ∧ Filter.Tendsto (fun n : ℕ => F c (5 * n) c) Filter.atTop (nhds z)) ∧ ¬ IsPreconnected ({w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖F c n w‖ ≤ M} \ {z})) (fun (c : ℂ) (b : OpenPartialHomeomorph ℂ ℂ) => b.source = {w : ℂ | ¬ (∃ M : ℝ, ∀ n : ℕ, ‖F c n w‖ ≤ M)} ∧ b.target = {w : ℂ | 1 < ‖w‖} ∧ AnalyticOnNhd ℂ (fun w : ℂ => b w) b.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => b.symm w) b.target ∧ (∀ w : ℂ, w ∈ b.source → b (F c 1 w) = (starRingEnd ℂ (b w)) ^ 2) ∧ Filter.Tendsto (fun w : ℂ => b w / w) (Filter.cocompact ℂ) (nhds (1 : ℂ)))) (fun (c : ℂ) (n : ℕ) => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n) (fun (b : OpenPartialHomeomorph ℂ ℂ) (k : ℤ) (s : ℝ) => b.symm (Complex.exp (Complex.ofReal (Real.rpow 1024 s) + Complex.ofReal (2 * Real.pi * (k : ℝ) / 1023) * Complex.I)))

/-- The frozen statement of o110 (`localized_attachment_simple_root`). -/
def LocalizedSimpleStatement : Prop :=
  ∀ (L H : Set ℂ) (c z : ℂ), (fun (F : ℂ → ℕ → ℂ → ℂ) (r : OpenPartialHomeomorph ℂ ℂ → ℤ → ℝ → ℂ) => (fun (D : ℂ → OpenPartialHomeomorph ℂ ℂ → Prop) => L = closure {c : ℂ | c ∈ LeanEval.ComplexAnalysis.Mandelbar ∧ ∃ b : OpenPartialHomeomorph ℂ ℂ, D c b ∧ ∃ p : ℂ, Filter.Tendsto (r b 371) Filter.atBot (nhds p) ∧ Filter.Tendsto (r b 404) Filter.atBot (nhds p)} → (H = connectedComponentIn {a : ℂ | ∃ p : ℂ, F a 5 p = p ∧ (∀ n : ℕ, 0 < n → n < 5 → F a n p ≠ p) ∧ ‖deriv (F a 10) p‖ < 1} (Complex.mk (-5883 / 5000) (447 / 2500))) → c ∈ LeanEval.ComplexAnalysis.Mandelbar → c ∈ L ∩ closure (LeanEval.ComplexAnalysis.Mandelbar \ L) → ‖c - Complex.mk (-5883 / 5000) (447 / 2500)‖ ≤ 1 / 100 → (Complex.im (c ^ 3) ≠ 0 ∧ Function.Injective (fun n : ℕ => F c n 0) ∧ F c 5 z = z ∧ (∀ n : ℕ, 0 < n → n < 5 → F c n z ≠ z) ∧ deriv (F c 10) z = 1 ∧ Filter.Tendsto (fun n : ℕ => F c (5 * n) c) Filter.atTop (nhds z)) → ¬ IsPreconnected ({w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖F c n w‖ ≤ M} \ {z}) → deriv (deriv (F c 10)) z ≠ 0 ∧ c ∈ frontier H) (fun (c : ℂ) (b : OpenPartialHomeomorph ℂ ℂ) => b.source = {w : ℂ | ¬ (∃ M : ℝ, ∀ n : ℕ, ‖F c n w‖ ≤ M)} ∧ b.target = {w : ℂ | 1 < ‖w‖} ∧ AnalyticOnNhd ℂ (fun w : ℂ => b w) b.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => b.symm w) b.target ∧ (∀ w : ℂ, w ∈ b.source → b (F c 1 w) = (starRingEnd ℂ (b w)) ^ 2) ∧ Filter.Tendsto (fun w : ℂ => b w / w) (Filter.cocompact ℂ) (nhds (1 : ℂ)))) (fun (c : ℂ) (n : ℕ) => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n) (fun (b : OpenPartialHomeomorph ℂ ℂ) (k : ℤ) (s : ℝ) => b.symm (Complex.exp (Complex.ofReal (Real.rpow 1024 s) + Complex.ofReal (2 * Real.pi * (k : ℝ) / 1023) * Complex.I)))

/-- The frozen statement of o111 (`attachment_periodic_access_height`). -/
def AttachmentAccessStatement : Prop :=
  ∀ (L H : Set ℂ) (c z : ℂ), (fun (F : ℂ → ℕ → ℂ → ℂ) (r : OpenPartialHomeomorph ℂ ℂ → ℤ → ℝ → ℂ) => (fun (D : ℂ → OpenPartialHomeomorph ℂ ℂ → Prop) => L = closure {c : ℂ | c ∈ LeanEval.ComplexAnalysis.Mandelbar ∧ ∃ b : OpenPartialHomeomorph ℂ ℂ, D c b ∧ ∃ p : ℂ, Filter.Tendsto (r b 371) Filter.atBot (nhds p) ∧ Filter.Tendsto (r b 404) Filter.atBot (nhds p)} → (H = connectedComponentIn {a : ℂ | ∃ p : ℂ, F a 5 p = p ∧ (∀ n : ℕ, 0 < n → n < 5 → F a n p ≠ p) ∧ ‖deriv (F a 10) p‖ < 1} (Complex.mk (-5883 / 5000) (447 / 2500))) → c ∈ LeanEval.ComplexAnalysis.Mandelbar → c ∈ L ∩ closure (LeanEval.ComplexAnalysis.Mandelbar \ L) → (Complex.im (c ^ 3) ≠ 0 ∧ Function.Injective (fun n : ℕ => F c n 0) ∧ F c 5 z = z ∧ (∀ n : ℕ, 0 < n → n < 5 → F c n z ≠ z) ∧ deriv (F c 10) z = 1 ∧ deriv (deriv (F c 10)) z ≠ 0 ∧ Filter.Tendsto (fun n : ℕ => F c (5 * n) c) Filter.atTop (nhds z)) → ¬ IsPreconnected ({w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖F c n w‖ ≤ M} \ {z}) → c ∈ frontier H → ∃ γ : ℝ → ℂ, (Continuous γ ∧ Function.Injective γ ∧ Filter.Tendsto γ Filter.atBot (nhds z) ∧ (∀ s : ℝ, F c 10 (γ s) = γ (s + 1)) ∧ (∀ s : ℝ, ¬ (∃ M : ℝ, ∀ n : ℕ, ‖F c n (γ s)‖ ≤ M)) ∧ (∀ s t : ℝ, γ s ≠ F c 5 (γ t))) ∧ ∃ (Φ Ψ : ℂ → ℂ) (U : Set ℂ) (R : ℝ), (IsOpen U ∧ IsPreconnected U ∧ Set.MapsTo (F c 5) U U ∧ (∀ w ∈ U, Filter.Tendsto (fun n : ℕ => F c (10 * n) w) Filter.atTop (nhds z)) ∧ DifferentiableOn ℂ Φ U ∧ Set.InjOn Φ U ∧ (∀ w ∈ U, Φ (F c 5 w) = starRingEnd ℂ (Φ w) + 1 / 2) ∧ (∃ R₀ : ℝ, ∀ ξ : ℂ, R₀ < ξ.re → ∃ w ∈ U, Φ w = ξ) ∧ Filter.Eventually (fun n : ℕ => F c (10 * n) c ∈ U) Filter.atTop) ∧ (DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R} ∧ Set.InjOn Ψ {ξ : ℂ | ξ.re < -R} ∧ (∀ ξ : ℂ, ξ.re < -R - 1 → F c 5 (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2)) ∧ Filter.Tendsto Ψ (Filter.cocompact ℂ ⊓ Filter.principal {ξ : ℂ | ξ.re < -R}) (nhds z)) ∧ ∃ t : ℝ, Filter.Eventually (fun n : ℕ => (Φ (F c (10 * n) c)).im = t) Filter.atTop ∧ ∀ a : ℝ, ∃ (q : ℝ) (ξ : ℂ), q < a ∧ ξ.re < -R - 2 ∧ Ψ ξ = γ q ∧ |t| ≤ |ξ.im|) (fun (c : ℂ) (b : OpenPartialHomeomorph ℂ ℂ) => b.source = {w : ℂ | ¬ (∃ M : ℝ, ∀ n : ℕ, ‖F c n w‖ ≤ M)} ∧ b.target = {w : ℂ | 1 < ‖w‖} ∧ AnalyticOnNhd ℂ (fun w : ℂ => b w) b.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => b.symm w) b.target ∧ (∀ w : ℂ, w ∈ b.source → b (F c 1 w) = (starRingEnd ℂ (b w)) ^ 2) ∧ Filter.Tendsto (fun w : ℂ => b w / w) (Filter.cocompact ℂ) (nhds (1 : ℂ)))) (fun (c : ℂ) (n : ℕ) => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n) (fun (b : OpenPartialHomeomorph ℂ ℂ) (k : ℤ) (s : ℝ) => b.symm (Complex.exp (Complex.ofReal (Real.rpow 1024 s) + Complex.ofReal (2 * Real.pi * (k : ℝ) / 1023) * Complex.I)))

/-- **o005 from the split o108-o111 of o064.** -/
theorem wake_of_localized_split (h108 : LocalizationStatement)
    (h109 : LocalizedNeutralStatement) (h110 : LocalizedSimpleStatement)
    (h111 : AttachmentAccessStatement) :
    ∃ B : Set ℂ, ∃ c z : ℂ, IsOpen B ∧ Complex.mk (-5883 / 5000) (447 / 2500) ∈ B ∧ (0 : ℂ) ∉ closure B ∧ Complex.im (c ^ 3) ≠ 0 ∧ Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (0)) ∧ Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (z) = z ∧ (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (z) ≠ z) ∧ deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 ∧ deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 ∧ Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) Filter.atTop (nhds z) ∧ (∀ c₀ ∈ frontier B ∩ LeanEval.ComplexAnalysis.Mandelbar, ∀ (γ : C(unitInterval, ℂ)) (t₀ : unitInterval), (∀ t, γ t ∈ LeanEval.ComplexAnalysis.Mandelbar) → γ t₀ = c₀ → t₀ < 1 → (∀ t, t₀ < t → γ t ∉ closure B) → ∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧ deriv h z ≠ 0 ∧ h z = starRingEnd ℂ z ∧ Filter.Eventually (fun w : ℂ => h (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10) (w)) = Nat.iterate (LeanEval.ComplexAnalysis.Tantibar (starRingEnd ℂ c)) (10) (h w)) (nhds z) ∧ (∃ N : ℕ, ∀ n : ℕ, N ≤ n → h (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) = starRingEnd ℂ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)))) := by
  refine wake_of_attachment_access ?_
  intro c hc hatt
  have hlocal := h108 RelLocus c rfl hc hatt
  obtain ⟨z, ⟨h1, h2, h3, h4, h5, h7⟩, hroot⟩ := h109 RelLocus c rfl hc hatt hlocal
  obtain ⟨h6, hcH⟩ := h110 RelLocus markedH c z rfl rfl hc hatt hlocal
    ⟨h1, h2, h3, h4, h5, h7⟩ hroot
  have hD : ParabolicData c z := ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨γ, hγ, hbound⟩ := h111 RelLocus markedH c z rfl rfl hc hatt hD hroot hcH
  exact ⟨z, γ, hD, hroot, hcH, hγ, hbound⟩

end Submission.Obl.wake_marked_germ_geometry
