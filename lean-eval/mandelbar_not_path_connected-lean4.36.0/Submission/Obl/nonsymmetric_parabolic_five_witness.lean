import Submission.Port.RealIrreducible
import Submission.Obl.nonsymmetric_parabolic_five_witness.Assembly
import Submission.Obl.nonsymmetric_parabolic_five_witness.OrbitCertificate
set_option linter.unusedVariables false

/-!
An explicit period-five parabolic parameter is certified by a rational affine-arithmetic
Brouwer argument. A finite disk certificate puts the critical orbit in a quantitatively
controlled simple parabolic petal, giving convergence and injectivity.
-/

theorem Submission.nonsymmetric_parabolic_five_witness : ∃ c z : ℂ, Complex.im (c ^ 3) ≠ 0 ∧ Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (0)) ∧ Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (z) = z ∧ (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (z) ≠ z) ∧ deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 ∧ deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 ∧ Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) Filter.atTop (nhds z) := by
  obtain ⟨v, hv, hs⟩ := Submission.Obl.nonsymmetric_parabolic_five_witness.parameter_exists
  have hd := Submission.Obl.nonsymmetric_parabolic_five_witness.parameter_disks hv
  have hp := Submission.Obl.nonsymmetric_parabolic_five_witness.parameter_equations hs
  have hg := Submission.Obl.nonsymmetric_parabolic_five_witness.parameter_geometry hv
  apply Submission.Obl.nonsymmetric_parabolic_five_witness.witness_of_entry
    (c := ⟨v 0, 447 / 2500⟩) (z := ⟨v 1, v 2⟩) hd.1 hd.2 hp.1 hp.2 hg.1 hg.2
  apply Submission.Obl.nonsymmetric_parabolic_five_witness.critical_entry
    (c := ⟨v 0, 447 / 2500⟩) (z := ⟨v 1, v 2⟩)
    (b := (Submission.Obl.nonsymmetric_parabolic_five_witness.jet
      ⟨v 0, 447 / 2500⟩ ⟨v 1, v 2⟩ 10).b) hd.1 hd.2
  exact (Submission.Obl.nonsymmetric_parabolic_five_witness.jet_certificate
    (c := ⟨v 0, 447 / 2500⟩) (z := ⟨v 1, v 2⟩) hd.1 hd.2).1
