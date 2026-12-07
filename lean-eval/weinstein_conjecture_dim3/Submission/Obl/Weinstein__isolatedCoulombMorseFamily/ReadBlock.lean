import Submission.Lib.CoulombTrialData
import Submission.Obl.Weinstein__genericGradedActionBranches.Grading

namespace Submission.Obl.Weinstein__isolatedCoulombMorseFamily

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.CoulombTrialData Submission.Lib.FiniteMorseApproximation
open Submission.Lib.FramedFloerTransport Submission.Lib.MonopoleCurve
open MeasureTheory Set
open scoped ContDiff Manifold

theorem common_tolerance {α : Type*} [Fintype α] (f : α → ℝ) (hf : ∀ x, 0 < f x) :
    ∃ δ > 0, ∀ x, δ ≤ f x := by
  classical
  have aux (s : Finset α) : ∃ δ > 0, ∀ x ∈ s, δ ≤ f x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | insert x s _ ih =>
      obtain ⟨δ,hδ,h⟩ := ih
      refine ⟨min (f x) δ, lt_min (hf x) hδ, ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hs
      · exact min_le_left ..
      · exact (min_le_right ..).trans (h y hs)
  obtain ⟨δ,hδ,h⟩ := aux Finset.univ
  exact ⟨δ,hδ,fun x => h x (Finset.mem_univ x)⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

theorem slab_mono {ρ : ℝ → ℝ} {K K' : ℝ} {n : ℕ} (le : K ≤ K') :
    slabGains g h ρ K n ⊆ slabGains g h ρ K' n := by
  rintro b ⟨B, Φ, hB, hΦ, spin, kinetic, defect, value⟩
  exact ⟨B, Φ, hB, hΦ, fun t ht x => (spin t ht x).trans le, kinetic.trans le, defect, value⟩

private theorem exact_spatial {r K : ℝ} {d : ℤ} {w : Configuration I M} (n : ℕ)
    (sol : Solves g h r w) (gr : HasGrading g r w d)
    (spin : ∀ x, realPair (w.spinor x) (w.spinor x) ≤ K) :
    criticalValue g h r w ∈ spatialValues g h r d K n := by
  refine ⟨w, d, sol.1, sol.2.1, spin, ?_, gr, by omega, by omega, rfl⟩
  simp only [sol.2.2.1, sol.2.2.2, norm_zero, zero_pow (by decide : 2 ≠ 0),
    add_sub_cancel_left, sub_self, Finset.sum_const_zero, add_zero, integral_zero]
  unfold accuracy
  positivity

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [BorelSpace M]

/-- Read both endpoint conclusions from the same spatial comparison at each low state. -/
theorem read_block {F : Finset ℚ} {ρ : ↥F → ↥F → ℝ → ℝ} {P : Family ↥F}
    {L V H₀ C S R δ τ K : ℝ} {k n : ℕ} {e i : ℤ}
    (obs : BlockObservations g h ρ P L V H₀ C S R δ k) (he : e = 1 ∨ e = -1)
    (small : δ ≤ τ/2)
    (unit : ∀ w : Configuration I M, Solves g 0 1 w → ∀ j : ℤ, HasGrading g 1 w j →
      |j| + (windowRank g 1 w 1 1 : ℤ) + 3 < e * grading e i)
    (margin : ∀ q : ↥F, ReducibleMargin g h (q.val : ℝ) e (e * grading e i + 2))
    (regular : ∀ (q : ↥F) (w : Configuration I M), Solves g h (q.val : ℝ) w →
      w.spinor ≠ 0 → inGap g (q.val : ℝ) w 1 0)
    (compareUnit : ∀ u z, StationaryTrial g 0 1 S R δ k u z →
      StationaryComparison g 0 1 (τ/2) u z)
    (compareSample : ∀ (q : ↥F) u z, StationaryTrial g h (q.val : ℝ) S R δ k u z →
      StationaryComparison g h (q.val : ℝ) (τ/2) u z)
    (cap : ∀ (q : ↥F) (w : Configuration I M), Solves g h (q.val : ℝ) w →
      ∀ x, realPair (w.spinor x) (w.spinor x) ≤ K)
    (gain : ∀ (p q : ↥F) (l v : ℝ), |l| ≤ H₀+C+2 → |v| ≤ H₀+C+2 →
      ForcedCrossing g h (ρ p q) δ (l+δ) (v-δ) →
      ∃ b ∈ slabGains g h (ρ p q) K n, v ≤ l+b+τ) :
    P.IndexTests L V H₀ e i ∧ P.Measured L H₀ C (grading e i) τ
      (fun q => spatialValues g h (q.val : ℝ) (grading e i) K n)
      (fun p q => slabGains g h (ρ p q) K n) := by
  classical
  have unit_test t (ht : t ∈ P.good) x (hx : P.LowCritical L V (t,0) x) :
      |relativeDegree P L (t,0) x| + 1 < e * grading e i := by
    obtain ⟨u, _, trial⟩ := obs.unit_trial t ht x hx
    obtain ⟨w, j, sol, gr, _, band, _, _⟩ := compareUnit u _ trial
    have hu := unit w sol j gr
    have tri := abs_add_le (relativeDegree P L (t,0) x - j) j
    rw [sub_add_cancel] at tri
    omega
  have fixed_bound (q : ↥F) w {j z : ℤ} (sol : Solves g h (q.val : ℝ) w)
      (gr : HasGrading g (q.val : ℝ) w j) (zero : w.spinor = 0)
      (band : |z-j| ≤ (windowRank g (q.val : ℝ) w 1 1 : ℤ) + 2) :
      e * grading e i < e * z := by
    obtain ⟨j', gr', hm⟩ := margin q w sol zero
    obtain rfl := Submission.Obl.Weinstein__genericGradedActionBranches.grading_unique g sol.1 gr gr'
    obtain ⟨hl,hh⟩ := abs_le.mp band
    rcases he with rfl | rfl <;> simp only [one_mul, neg_one_mul] at * <;> omega
  refine ⟨⟨obs.full_measure, ?_, ?_, ?_, obs.regular⟩, ⟨?_, ?_⟩⟩
  · intro t ht
    obtain ⟨x, hx, hfix, ha, only, parity⟩ := obs.reference t ht
    exact ⟨x, hx, hfix, ha, only, parity, by
      simpa [relativeDegree,hfix] using unit_test t ht x hx⟩
  · intro t ht x hx hfree
    simpa [relativeDegree,hfree] using unit_test t ht x hx
  · intro t ht q x hx hfix
    obtain ⟨u, iso, trial, _⟩ := obs.sample_trial t ht q x
      ⟨hx.1, hx.2.1, hx.2.2.trans (le_max_left ..)⟩
    obtain ⟨w, j, sol, gr, fixed, band, _, _⟩ := compareSample q u _ trial
    simpa [relativeDegree,hfix] using fixed_bound q w sol gr (fixed (iso.mp hfix)) band
  · intro t ht q x hx ha
    obtain ⟨hb, hfree, hc, hd⟩ := hx
    have hl := (le_abs_self _).trans ha
    obtain ⟨u, _, trial, action⟩ := obs.sample_trial t ht q x
      ⟨hb, hc, hl.trans (le_max_right ..)⟩
    obtain ⟨w, j, sol, gr, _, band, ident, value⟩ := compareSample q u _ trial
    have degree : relativeDegree P L (t,P.sample q) x = grading e i := by
      simpa [relativeDegree, hfree] using hd
    have irr : w.spinor ≠ 0 := by
      intro zero
      have b := fixed_bound q w sol gr zero band
      rw [degree] at b
      exact lt_irrefl _ b
    have hj := (ident irr (regular q w sol irr)).symm.trans degree
    refine ⟨criticalValue g h (q.val : ℝ) w,
      exact_spatial g h n sol (hj ▸ gr) (cap q w sol), ?_⟩
    have tri := abs_sub_le (P.base (P.sample q) x) (criticalValue g h (q.val : ℝ) u)
      (criticalValue g h (q.val : ℝ) w)
    linarith
  · intro t ht p q l v y hl hv hy
    exact gain p q l v hl hv (obs.crossing t ht p q l v y hl hv hy)

end Submission.Obl.Weinstein__isolatedCoulombMorseFamily
