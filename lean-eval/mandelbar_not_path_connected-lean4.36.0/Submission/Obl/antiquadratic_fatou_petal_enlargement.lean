import Submission.Port.RealIrreducible
import Submission.Obl.antiquadratic_fatou_petal_enlargement.Termination
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# Enlargement of an antiquadratic Fatou petal

The inverse chart extends across one half-unit strip whenever the critical value
is absent. A holomorphic square root of the disc-cover formula supplies the
extension, with its sign fixed by agreement on the old half-plane. Boundedness
and Cauchy's derivative estimate rule out extensions to arbitrarily wide
half-planes. Thus a finite extension contains the critical value. The marked
orbit then determines its imaginary coordinate.
-/

theorem Submission.antiquadratic_fatou_petal_enlargement : ∀ (U : Set ℂ) (T : ℂ → ℂ) (v : ℂ), IsOpen U → Bornology.IsBounded U → ∀ a b : OpenPartialHomeomorph ℂ ℂ, (v ∈ U ∧ a.source = U ∧ a.target = Metric.ball (0 : ℂ) 1 ∧ AnalyticOnNhd ℂ (fun w : ℂ => a w) a.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => a.symm w) a.target ∧ b.source = U ∧ b.target = Metric.ball (0 : ℂ) 1 ∧ AnalyticOnNhd ℂ (fun w : ℂ => b w) b.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => b.symm w) b.target ∧ b v = 0 ∧ Set.MapsTo (T) U U ∧ (∀ w : ℂ, w ∈ U → b ((T) w) = (starRingEnd ℂ (a w)) ^ 2)) → ∀ (p : OpenPartialHomeomorph ℂ ℂ) (R : ℝ), (p.source ⊆ U ∧ p.target = {t : ℂ | R < Complex.re t} ∧ AnalyticOnNhd ℂ (fun w : ℂ => p w) p.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => p.symm w) p.target ∧ Set.MapsTo T p.source p.source ∧ (∀ w : ℂ, w ∈ p.source → p (T w) = starRingEnd ℂ (p w) + (1 / 2 : ℂ)) ∧ (∃ N : ℕ, ∀ n : ℕ, N ≤ n → Nat.iterate T n v ∈ p.source ∧ Complex.im (p (Nat.iterate T n v)) = 0)) → ∃ (q : OpenPartialHomeomorph ℂ ℂ) (S : ℝ), (q.source ⊆ U ∧ p.source ⊆ q.source ∧ Set.EqOn (fun w : ℂ => q w) (fun w : ℂ => p w) p.source ∧ v ∈ q.source ∧ q.target = {t : ℂ | S < Complex.re t} ∧ AnalyticOnNhd ℂ (fun w : ℂ => q w) q.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => q.symm w) q.target ∧ Set.MapsTo T q.source q.source ∧ (∀ w : ℂ, w ∈ q.source → q (T w) = starRingEnd ℂ (q w) + (1 / 2 : ℂ)) ∧ Complex.im (q v) = 0) := by
  intro U T v hUo hUb a b hc p R hp
  rcases hc with ⟨hvU, has, hat, haa, haia, hbs, hbt, hba, hbia, hbv, hTU, hcover⟩
  rcases hp with ⟨hPU, hpt, hpa, hpia, hTp, hpco, N, hN⟩
  have hcov : Submission.Obl.antiquadratic_fatou_petal_enlargement.DiscCover U T v a b :=
    ⟨hvU, has, hat, haa, haia, hbs, hbt, hba, hbia, hbv, hTU, hcover⟩
  have hpetal : Submission.Obl.antiquadratic_fatou_petal_enlargement.Petal U T R p :=
    ⟨hPU, hpt, hpa, hpia, hTp, hpco⟩
  obtain ⟨q, S, hq, hext, hvq⟩ :=
    Submission.Obl.antiquadratic_fatou_petal_enlargement.exists_extension_containing_value
      hUb hcov hpetal
  refine ⟨q, S, hq.sub, hext.sub, hext.eqOn, hvq, hq.target, hq.analytic,
    hq.analytic_symm, hq.maps, hq.coord, ?_⟩
  have hn := hN N le_rfl
  apply hq.im_zero_of_iterate N hvq
  calc
    (q (Nat.iterate T N v)).im = (p (Nat.iterate T N v)).im :=
      congrArg Complex.im (hext.eqOn hn.1)
    _ = 0 := hn.2
