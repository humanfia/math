import Mathlib
import ChallengeDeps
import Submission.Lib.ContactMonopole
import Submission.Lib.FloerMinmax
import Submission.Lib.FramedMonopole
import Submission.Obl.Weinstein__hessianSpectralWindows
import Submission.Obl.Weinstein__genericGradedActionBranches
import Submission.Obl.Weinstein__rationalFloerSpectralLevels
import Submission.Obl.Weinstein__contactFloerClassRepresentatives.CriticalValues
import Submission.Obl.Weinstein__contactFloerClassRepresentatives.RationalLevels
import Submission.Obl.Weinstein__contactFloerClassRepresentatives.WindowGrading

open Submission.Obl.Weinstein__contactFloerClassRepresentatives

set_option linter.unusedVariables false

theorem Submission.Weinstein.contactFloerClassRepresentatives : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ENat) : WithTop ENat) M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] (a : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (da : @LeanEval.Geometry.WeinsteinConjecture3DProblem.TwoForm E H M _ _ _ _ _ I _) (c : Submission.Lib.ContactMonopole.BoxCover I M) (g : Submission.Lib.FramedMonopole.Background a c), LeanEval.Geometry.WeinsteinConjecture3DProblem.IsContactForm3 I a da → ∃ h : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _, ∀ (N : ℕ) (b : ℝ), ∃ (d : ℤ) (S : Set ℝ) (T : ℝ) (n : ℝ → ℕ) (u : (r : ℝ) → Fin (n r) → Submission.Lib.FramedMonopole.Configuration I M) (f : (r : ℝ) → Submission.Lib.FloerMinmax.FilteredClass (Fin (n r))), (N : ℤ) < |d| ∧ (∀ x y : ℝ, (S ∩ Set.Icc x y).Finite) ∧ (∀ r : ℝ, T ≤ r → ∀ η : ℝ, 0 < η → Filter.Eventually (fun s : ℝ => (f r).ContinuesTo (f s) η ∧ (f s).ContinuesTo (f r) η) (nhds r)) ∧ (∀ r : ℝ, T ≤ r → r ∉ S → Nonempty (Submission.Lib.FloerMinmax.RegularSpectrum f (fun s i => Submission.Lib.FramedMonopole.energy g b (u s i)) r)) ∧ ∀ r : ℝ, T ≤ r → r ∉ S → ∀ i : Fin (n r), Submission.Lib.FramedMonopole.Solves g h r (u r i) ∧ Submission.Lib.FramedMonopole.HasGrading g r (u r i) d ∧ 2 * (f r).action i = Submission.Lib.FramedMonopole.charge g h (u r i) - r * Submission.Lib.FramedMonopole.energy g b (u r i) := by
  intro E _ _ _ H _ I M _ _ _ _ _ _ _ _ _ _ a da c g ha
  obtain ⟨ε, hε, levels⟩ := Submission.Weinstein.rationalFloerSpectralLevels E H I M a da c g ha
  obtain ⟨h, hsmall, hregular, branches⟩ :=
    Submission.Weinstein.genericGradedActionBranches E H I M a da c g ha ε hε
  refine ⟨h, fun N b => ?_⟩
  obtain ⟨d, T, m, hd, hrealize, hosc⟩ := levels h hsmall hregular N
  obtain ⟨A, hA, hAq⟩ := extend_rational_levels m T hosc
  obtain ⟨S, R, hS, hlocal⟩ := branches d
  let T' := max T R + 1
  have hT : T < T' := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  have hR : R < T' := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  have hf : IsCriticalValueFamily g h d S T' A := by
    refine ⟨hS, fun r hr => hA r (hT.trans_le hr), ?_⟩
    intro r hr hs
    obtain ⟨k, v, p, hdist, hp, U, hU, hlist⟩ := hlocal r (hR.trans_le hr) hs
    have hrT := hT.trans_le hr
    obtain ⟨i, hi⟩ := active_branch_from_rational_values hrT hA v hdist
      (Filter.inter_mem hU (lt_mem_nhds hrT)) (fun q hq => by
        obtain ⟨w, hsol, hirr, hdeg, hval⟩ := hrealize q hq.2
        obtain ⟨j, hj⟩ := hlist q hq.1 w hsol hirr (solution_grading_of_identification hsol hdeg)
        exact ⟨j, (hAq q hq.2).trans (hval.trans hj)⟩)
    obtain ⟨hsol, hdeg, hval, hderiv⟩ := hp i
    refine ⟨p i, hsol, solution_grading_of_identification hsol hdeg, ?_, hi.hasDerivAt_iff.mpr hderiv⟩
    linarith only [hi.self_of_nhds.trans hval]
  obtain ⟨n, u, f, hfin, hcont, hspec, hlabels⟩ := hf.representatives b
  exact ⟨d, S, T', n, u, f, hd, hfin, hcont, hspec, hlabels⟩
