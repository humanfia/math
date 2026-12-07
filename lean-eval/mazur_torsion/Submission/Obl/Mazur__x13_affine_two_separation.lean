import Submission.Obl.Mazur__x13_affine_two_separation.SeedPair
import Mathlib
import ChallengeDeps
import Submission.Lib.LevelThirteenDescent
import Submission.Lib.LevelThirteenChartPairs
import Submission.Obl.Mazur__x13_affine_reduced_ideal
import Submission.Obl.Mazur__x13_chart_pair_class_transport
import Submission.Obl.Mazur__x13_affine_two_separation.Balance
import Submission.Obl.Mazur__x13_affine_two_separation.Colength
import Submission.Obl.Mazur__x13_affine_two_separation.Extraction
import Submission.Obl.Mazur__x13_affine_two_separation.PairPowers
import Submission.Obl.Mazur__x13_affine_two_separation.SpecialFiber
open Submission.Lib.LevelThirteenDescent Submission.Lib.LevelThirteenChartPairs
namespace Submission.Obl.Mazur__x13_affine_two_separation
private theorem class_pow {I J : Ideal AffineRing} (h : SameIdealClass I J) (r : ℕ) :
    SameIdealClass (I ^ r) (J ^ r) := by
  obtain ⟨a,b,heq⟩ := h
  refine ⟨a^r, b^r, ?_⟩
  simpa only [mul_pow, Ideal.span_singleton_pow, SubmonoidClass.coe_pow] using
    congrArg (fun K : Ideal AffineRing ↦ K ^ r) heq
private theorem root_ne_bot {I J : Ideal AffineRing} (hI : I ≠ ⊥) {n : ℕ}
    (h : SameIdealClass I (J ^ (2 ^ n))) : J ≠ ⊥ := by
  have := Mazur__x13_chart_pair_class_transport.affine_isDomain
  rintro rfl
  obtain ⟨a, b, he⟩ := h
  have hz : Ideal.span {(a : AffineRing)} * I = 0 := by
    change _ = Ideal.span {(b : AffineRing)} * (0 : Ideal AffineRing) ^ (2 ^ n) at he
    rwa [zero_pow (by positivity : 2 ^ n ≠ (0 : ℕ)), mul_zero] at he
  rcases mul_eq_zero.mp hz with hs | hs
  · exact nonZeroDivisors.ne_zero a.prop (Ideal.span_singleton_eq_bot.mp hs)
  · exact hI hs
end Submission.Obl.Mazur__x13_affine_two_separation
namespace Submission.Obl.Mazur__x13_affine_two_separation
theorem separation_from_seed
    (seed : IsPrincipalIdealRing (Submission.Lib.LevelThirteenChartPairs.Chart (ZMod 2)) →
      ∀ s t : Polynomial ℚ, s.Monic → s.natDegree ≤ 2 → s ∣ curvePolynomial - t^2 →
      ∃ (u w : Submission.Lib.LevelThirteenChartPairs.Chart ℤ) (m : ℕ), ChartPair (pairIdeal s t) 1 u w m) : ∀ I : Ideal Submission.Lib.LevelThirteenDescent.AffineRing, I ≠ ⊥ → (∀ n : ℕ, ∃ J : Ideal Submission.Lib.LevelThirteenDescent.AffineRing, Submission.Lib.LevelThirteenDescent.SameIdealClass I (J ^ (2 ^ n))) → I.IsPrincipal := by
  intro I hI hroots
  suffices h : ∃ g ∈ I, g ≠ (0 : AffineRing) ∧ g.norm.natDegree ≤ colength I by
    obtain ⟨g, hg, hne, hd⟩ := h
    exact ⟨g, (span_eq_of_norm_degree_le hne hg hd).symm⟩
  apply extract_affine_section I (colength I + 19)
  intro n
  obtain ⟨J, hJ⟩ := hroots n
  obtain ⟨s, t, hs, hd, ht, hrep⟩ := Submission.Mazur.x13_affine_reduced_ideal J (root_ne_bot hI hJ)
  have hclass := Obl.Mazur__x13_affine_reduced_ideal.class_trans hJ (class_pow hrep (2^n))
  obtain ⟨u, w, m, hpair⟩ :=
    seed SpecialFiber.principal_negative s t hs hd ht
  obtain ⟨a, b, hab⟩ := Submission.Mazur.x13_chart_pair_class_transport I _ hI hclass n _ _ _
    (power_chart_pair hs hd ht hpair n)
  obtain ⟨a', b', hmatch, hbound⟩ := bounded_chart_pair hab
  refine ⟨a', b', _, hmatch, ?_, ?_⟩
  · simpa only [Nat.add_assoc] using (max_le_iff.mp hbound).1
  · simpa only [Nat.add_assoc] using (max_le_iff.mp hbound).2
end Submission.Obl.Mazur__x13_affine_two_separation
theorem Submission.Mazur.x13_affine_two_separation : ∀ I : Ideal AffineRing, I ≠ ⊥ →
    (∀ n : ℕ, ∃ J : Ideal AffineRing, SameIdealClass I (J^(2^n))) → I.IsPrincipal :=
  Obl.Mazur__x13_affine_two_separation.separation_from_seed
    Obl.Mazur__x13_affine_two_separation.Seed.reduced_seed
