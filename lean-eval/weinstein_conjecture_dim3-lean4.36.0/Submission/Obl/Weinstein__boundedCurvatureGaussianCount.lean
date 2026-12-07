import Submission.Obl.Weinstein__boundedCurvatureGaussianCount.PhysicalBandTrace

theorem Submission.Weinstein.boundedCurvatureGaussianCount : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ENat) : WithTop ENat) M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] (a : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (c : Submission.Lib.ContactMonopole.BoxCover I M) (g : Submission.Lib.FramedMonopole.Background a c) (B : ℝ), 0 ≤ B → ∃ A : ℝ, 0 ≤ A ∧ ∀ (r : ℝ) (P : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (F : @LeanEval.Geometry.WeinsteinConjecture3DProblem.TwoForm E H M _ _ _ _ _ I _) (s : ℝ) (m : Submission.Lib.FramedHeatTrace.Modes g r ⟨P, F, 0⟩ s), s ∈ Set.Icc (0 : ℝ) 1 → 1 ≤ r → LeanEval.Geometry.WeinsteinConjecture3DProblem.IsExteriorDerivative I P F → (∀ (x : M) (j : Fin 3), |g.frame.magnetic F x j| ≤ B * r) → Summable (fun i => Real.exp (-((m.ev i / (r ^ (3 / 5 : ℝ))) ^ 2) / 4)) ∧ (∑' i, Real.exp (-((m.ev i / (r ^ (3 / 5 : ℝ))) ^ 2) / 4)) ≤ A * r ^ (9 / 5 : ℝ) := by
  intro E _ _ _ H _ I M _ _ _ _ _ _ _ _ _ _ a c g B hB
  obtain ⟨K,hK,hcount⟩ := Submission.Obl.Weinstein__boundedCurvatureGaussianCount.PhysicalBandTrace.unsigned g B hB
  refine ⟨K,zero_le_one.trans hK,?_⟩
  intro r P F s m hs hr hF hmag
  have hrp := zero_lt_one.trans_le hr
  have hw : (r^(3/5:ℝ))^2 = r^(6/5:ℝ) := by
    rw [← Real.rpow_natCast (r^(_ : ℝ)), ← Real.rpow_mul hrp.le]
    norm_num
  have he (x : ℝ) : -((x / r^(3/5:ℝ))^2)/4 = -x^2/(4*r^(6/5:ℝ)) := by
    rw [div_pow,hw]
    ring
  simpa only [he] using hcount r P F hr hF hmag s hs m
