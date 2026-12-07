import Mathlib
import ChallengeDeps
import Submission.Lib.ContactMonopole
import Submission.Lib.FloerChainAlgebra
import Submission.Lib.FloerMinmax
import Submission.Lib.FramedFloerTransport
import Submission.Lib.FramedMonopole
import Submission.Lib.FloerSampleSelection
import Submission.Obl.Weinstein__unitCouplingGradingWindowBound
import Submission.Obl.Weinstein__regularizedCubicalContinuation
import Submission.Obl.Weinstein__stationaryWindowActionConcentration
import Submission.Obl.Weinstein__perturbedRampUpperLimit

set_option linter.unusedVariables false

/-! # Finite-sample transport from a cubical comparison at vanishing defect -/

open Submission.Lib.FloerChainAlgebra.CupComplex
open Submission.Lib.FloerContinuationData Submission.Lib.FloerCubicalCover
open Submission.Lib.FloerMinmax Submission.Lib.FloerStationaryApproximation
open Submission.Lib.FramedFloerTransport Submission.Lib.FramedMonopole

namespace Submission.Obl.Weinstein__finiteSampleFloerTransport

/-- The rank-zero cup model indexes the even tower. -/
theorem even_of_rank_zero {k : ℤ} {z : (i : ℕ) → ExteriorAlgebra.exteriorPower ℚ i (Fin 0 → ℚ)}
    (hz : Submission.Lib.FloerChainAlgebra.CupComplex.Homogeneous k z) (hne : z ≠ 0) : Even k := by
  by_contra hodd
  apply hne
  funext i
  cases i with
  | zero =>
    by_contra hzero
    exact hodd (by simpa using hz 0 hzero)
  | succ i =>
    have : Subsingleton (ExteriorAlgebra.exteriorPower ℚ (i + 1) (Fin 0 → ℚ)) :=
      (Module.finrank_zero_iff (R := ℚ)).mp (by simp)
    exact Subsingleton.elim _ _

/-- Choose the cubical cycle after seeing the actual differential, then
follow its class through all the endpoint matrices. -/
theorem sample_of_cubical_comparison (F : Finset ℚ) (i : ℤ) (S : ℚ → Set ℝ)
    (G : ℚ → ℚ → Set ℝ) (A : F → Set ℝ) (U : F → F → Set ℝ)
    {τ : ℝ} (hτ : 0 < τ) (compact : ∀ q ∈ F, IsCompact (S q))
    (endpoint : ∀ q : F, A q ⊆ Metric.thickening (τ / 8) (S q))
    (cost : ∀ (p q : F) v, v ∈ U p q → ∃ w ∈ G p q, v ≤ w + τ / 8)
    (comparison : CubicalComparison (2 * i) A U (τ / 8)) :
    ∃ C : ℚ → FilteredClass ℝ,
      (∀ q ∈ F, ∀ z : (C q).supports, ∀ x ∈ z.val, (C q).action x ∈ Metric.thickening τ (S q)) ∧
      ∀ p ∈ F, ∀ q ∈ F, ∀ z : (C p).supports, ∃ w : (C q).supports,
        ∀ y ∈ w.val, ∃ x ∈ z.val, ∃ v ∈ G p q, (C q).action y ≤ (C p).action x + v + τ := by
  obtain ⟨n, D, labels, B, act, L, cellular, square, mapB, entry, transport⟩ := comparison
  obtain ⟨c, hc, cycle, survives⟩ := twisted_tower D cellular square 0 i
  obtain ⟨z, reflects, mapz, spec⟩ := transport c (by simpa only [zero_add] using hc) cycle
  have nonzero (q : F) : z q ∉ B q := by
    intro hb
    obtain ⟨w, hw⟩ := reflects q hb
    exact survives w hw
  obtain ⟨C, hC, hL⟩ := Submission.Lib.FloerSampleSelection.sample_of_chain_maps
    F labels B z nonzero act S compact G hτ (by
      intro q v hv j hj
      obtain ⟨a, ha, hja⟩ := Metric.mem_thickening_iff.mp (spec q v hv j hj)
      obtain ⟨b, hb, hab⟩ := Metric.mem_thickening_iff.mp (endpoint q ha)
      exact Metric.mem_thickening_iff.mpr ⟨b, hb, by linarith [dist_triangle (act q j) a b]⟩)
    L mapB mapz (by
      intro p q a b hab
      obtain ⟨u, hu, hentry⟩ := entry p q a b hab
      obtain ⟨w, hw, hcost⟩ := cost p q u hu
      exact ⟨w, hw, by linarith⟩)
  exact ⟨C, fun q hq z x hx => Metric.self_subset_thickening hτ _ (hC q hq z x hx), hL⟩

end Submission.Obl.Weinstein__finiteSampleFloerTransport

open Submission.Obl.Weinstein__finiteSampleFloerTransport

theorem Submission.Weinstein.finiteSampleFloerTransport : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ENat) : WithTop ENat) M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] (a : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (da : @LeanEval.Geometry.WeinsteinConjecture3DProblem.TwoForm E H M _ _ _ _ _ I _) (c : Submission.Lib.ContactMonopole.BoxCover I M) (g : Submission.Lib.FramedMonopole.Background a c), LeanEval.Geometry.WeinsteinConjecture3DProblem.IsContactForm3 I a da → ∃ ε : ℝ, 0 < ε ∧ ∀ h : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _, Submission.Lib.FramedMonopole.Frame.Small g.frame h ε → ∀ e : ℤ, (e = 1 ∨ e = -1) → (∀ A : ℤ, ∃ R : ℝ, 1 ≤ R ∧ ∀ r : ℝ, R < r → Submission.Lib.FramedFloerTransport.ReducibleMargin g h r e A) → ∃ (b : ℕ) (ω : ExteriorAlgebra.exteriorPower ℚ 3 (Fin b → ℚ)) (shift ceiling : ℤ), ∀ k : ℤ, k < ceiling → (∃ z : (i : ℕ) → ExteriorAlgebra.exteriorPower ℚ i (Fin b → ℚ), Submission.Lib.FloerChainAlgebra.CupComplex.Homogeneous k z ∧ Submission.Lib.FloerChainAlgebra.CupComplex.differential (Submission.Lib.FloerChainAlgebra.CupComplex.tripleCup ω) z = 0 ∧ ∀ w, Submission.Lib.FloerChainAlgebra.CupComplex.differential (Submission.Lib.FloerChainAlgebra.CupComplex.tripleCup ω) w ≠ z) → ∃ B : ℕ, ∀ F : Finset ℚ, (∀ q ∈ F, 1 < (q : ℝ) ∧ Submission.Lib.FramedFloerTransport.ReducibleMargin g h (q : ℝ) e (e * (shift - e * k) + (B : ℤ)) ∧ IsCompact (Submission.Lib.FramedFloerTransport.criticalValues g h (q : ℝ) (shift - e * k)) ∧ (∀ w : Submission.Lib.FramedMonopole.Configuration I M, Submission.Lib.FramedMonopole.Solves g h (q : ℝ) w → w.spinor ≠ 0 → Submission.Lib.FramedMonopole.inGap g (q : ℝ) w 1 0)) → ∀ τ : ℝ, 0 < τ → ∃ C : ℚ → Submission.Lib.FloerMinmax.FilteredClass ℝ, (∀ q ∈ F, ∀ z : (C q).supports, ∀ x ∈ z.val, (C q).action x ∈ Metric.thickening τ (Submission.Lib.FramedFloerTransport.criticalValues g h (q : ℝ) (shift - e * k))) ∧ ∀ p ∈ F, ∀ q ∈ F, ∀ z : (C p).supports, ∃ w : (C q).supports, ∀ y ∈ w.val, ∃ x ∈ z.val, ∃ v ∈ insert (0 : ℝ) (Submission.Lib.FramedFloerTransport.rampGains g h (p : ℝ) (q : ℝ)), (C q).action y ≤ (C p).action x + v + τ := by
  classical
  intro E _ _ _ H _ I M _ _ _ _ _ _ _ _ _ _ a da c g contact
  obtain ⟨A, bound⟩ := Submission.Weinstein.unitCouplingGradingWindowBound E H I M a da c g contact
  obtain ⟨ε, hε, calibrate⟩ := Submission.Weinstein.regularizedCubicalContinuation
    E H I M a da c g contact
  refine ⟨ε, hε, ?_⟩
  intro h small e sign escape
  obtain ⟨s, m, compare⟩ := calibrate h small e sign escape
  refine ⟨0, 0, s, e * s - (A : ℤ) - (m : ℤ), ?_⟩
  rintro k hk ⟨z, homogeneous, cycle, survives⟩
  have even := even_of_rank_zero homogeneous (fun hz => survives z (cycle.trans hz.symm))
  obtain ⟨i, rfl⟩ : ∃ i : ℤ, k = 2 * i := by
    obtain ⟨i, hi⟩ := even
    exact ⟨i, by omega⟩
  let d := s - e * (2 * i)
  have signed : e * d = e * s - 2 * i := by
    rcases sign with he | he <;> dsimp only [d] <;> rw [he] <;> ring
  obtain ⟨B, sample⟩ := compare i (by
    intro u hu j hj
    change |j| + (windowRank g 1 u 1 1 : ℤ) + (m : ℤ) < e * d
    rw [signed]
    have := bound u hu j hj
    omega)
  refine ⟨B, ?_⟩
  intro F tests τ hτ
  let η := τ / 8
  have pos : 0 < η := by dsimp [η]; positivity
  obtain ⟨K, ρ, hK, profiles, diagrams⟩ := sample F
    (fun q hq => ⟨(tests q hq).1, (tests q hq).2.1, (tests q hq).2.2.2⟩) η pos
  have endpoint (q : F) := by
    have margin : ReducibleMargin g h (q.val : ℝ) e (e * d) := by
      intro u hu hz
      obtain ⟨j, hj, hjB⟩ := (tests q q.property).2.1 u hu hz
      refine ⟨j, hj, ?_⟩
      change e * d + (B : ℤ) + (windowRank g (q.val : ℝ) u 1 1 : ℤ) < e * j at hjB
      omega
    exact Submission.Weinstein.stationaryWindowActionConcentration E H I M a da c g contact
      h (q.val : ℝ) d e (tests q q.property).1 sign margin (tests q q.property).2.2.2 K η hK pos
  have cylinder (p q : F) := Submission.Weinstein.perturbedRampUpperLimit E H I M a da c g
    contact h (p.val : ℝ) (q.val : ℝ) (ρ p q) (tests p p.property).1 (tests q q.property).1
    (profiles p q) K η hK pos
  choose δ hδ spectra using endpoint
  choose γ hγ gains using cylinder
  refine sample_of_cubical_comparison F i (fun q => criticalValues g h (q : ℝ) d)
    (fun p q => insert 0 (rampGains g h (p : ℝ) (q : ℝ))) _ _ hτ
    (fun q hq => (tests q hq).2.2.1) spectra ?_ (diagrams δ γ hδ hγ)
  intro p q v hv
  rcases Set.mem_insert_iff.mp hv with rfl | hv
  · exact ⟨0, Set.mem_insert _ _, by linarith⟩
  · obtain ⟨w, hw, hcost⟩ := gains p q v hv
    exact ⟨w, Set.mem_insert_of_mem _ hw, hcost⟩
