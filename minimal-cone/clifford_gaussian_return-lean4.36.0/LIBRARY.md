# Library

Proved and integrated. Import a module to use its theorem; do not copy it.

## o001 `Submission.Clifford.gaussianProfile`

```lean
-- imports: Submission.Lib.CliffordProfile, Submission.Lib.CliffordReturn
∃ H : Submission.Lib.CliffordProfile.Profile, Submission.Lib.CliffordProfile.Admissible H ∧ Submission.Lib.CliffordReturn.Transverse H ∧ Submission.Lib.CliffordProfile.Solves 0 H ∧ Submission.Lib.CliffordReturn.Nondegenerate H
```

- import: `import Submission.Obl.Clifford__gaussianProfile`
- commit: `5ad9ba9a11db`

## o007 `Submission.Clifford.polynomialCompactness`

```lean
-- imports: Submission.Lib.CliffordPolynomial
∀ (M : ℕ → ℝ) (d : ℕ → ℕ) (P : ℕ → CliffordGaussianReturn.X → ℝ), StrictMono d → (∀ i, Submission.Lib.CliffordPolynomial.SignedPoly (d i) (P i) ∧ Submission.Lib.CliffordPolynomial.Bounds M (d i) (P i)) → ∃ (φ : ℕ → ℕ) (F : CliffordGaussianReturn.X → ℝ), StrictMono φ ∧ Submission.Lib.CliffordPolynomial.SmoothCutoff F ∧ Submission.Lib.CliffordPolynomial.JetLimit 3 (P ∘ φ) F
```

- import: `import Submission.Obl.Clifford__polynomialCompactness`
- commit: `4f9aa96ff539`

## o008 `Submission.Clifford.gaussianGeometryLimit`

```lean
-- imports: Submission.Lib.CliffordPolynomial, Submission.Lib.CliffordProfile, Submission.Lib.CliffordReturn
∀ (δ C : ℝ) (d : ℕ → ℕ) (P : ℕ → CliffordGaussianReturn.X → ℝ) (F : CliffordGaussianReturn.X → ℝ), 0 < δ → 0 < C → StrictMono d → (∀ i, Submission.Lib.CliffordPolynomial.SignedPoly (d i) (P i) ∧ Submission.Lib.CliffordPolynomial.Geometry δ C (d i) (P i)) → Submission.Lib.CliffordPolynomial.SmoothCutoff F → Submission.Lib.CliffordPolynomial.JetLimit 3 P F → Submission.Lib.CliffordProfile.Admissible (Submission.Lib.CliffordPolynomial.lift F) ∧ Submission.Lib.CliffordReturn.Transverse (Submission.Lib.CliffordPolynomial.lift F) ∧ Submission.Lib.CliffordProfile.Solves 0 (Submission.Lib.CliffordPolynomial.lift F)
```

- import: `import Submission.Obl.Clifford__gaussianGeometryLimit`
- commit: `2425935d8e28`

## o010 `Submission.Clifford.gaussianJacobiLimit`

```lean
-- imports: Submission.Lib.CliffordPolynomial, Submission.Lib.CliffordProfile, Submission.Lib.CliffordReturn
∀ (C : ℝ) (d : ℕ → ℕ) (P : ℕ → CliffordGaussianReturn.X → ℝ) (F : CliffordGaussianReturn.X → ℝ), 0 < C → StrictMono d → (∀ i, Submission.Lib.CliffordPolynomial.SignedPoly (d i) (P i) ∧ Submission.Lib.CliffordPolynomial.Tests C (d i) (P i)) → Submission.Lib.CliffordPolynomial.SmoothCutoff F → Submission.Lib.CliffordPolynomial.JetLimit 3 P F → ∀ V : Submission.Lib.CliffordProfile.Profile, Submission.Lib.CliffordReturn.Variation V → Submission.Lib.CliffordPolynomial.Approximable V → (∀ y ∈ Submission.Lib.CliffordPolynomial.disk, F y = 0 → Submission.Lib.CliffordPolynomial.jacobi (Submission.Lib.CliffordPolynomial.lift F) V (Submission.Lib.CliffordPolynomial.embed y) = 0) → ∀ p : CliffordGaussianReturn.X × ℝ, 0 ≤ p.2 → p ≠ 0 → Submission.Lib.CliffordPolynomial.lift F p = 0 → V p = 0
```

- import: `import Submission.Obl.Clifford__gaussianJacobiLimit`
- commit: `e23c14ca4d62`

## o068 `Submission.Clifford.seedInnerEnergy`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordEnergy, Submission.Lib.CliffordTriangle, Submission.Lib.CliffordWindow
∀ A : Submission.Lib.CliffordAngular.Angular.Function2, Submission.Lib.CliffordTriangle.Triangle.Data A → Submission.Lib.CliffordWindow.Window A → ∀ F : Submission.Lib.CliffordAngular.Angular.Function2, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) F → (∀ r z : ℝ, F (r,-z) = F (r,z)) → (∫ z in Set.Icc (0 : ℝ) 1, (z^2 + 5*z^6) * F (3/8,z)) = 0 → (∫ x in (Submission.Lib.CliffordWindow.strip ∩ {x : ℝ × ℝ | x.1 ≤ 3/8}), Submission.Lib.CliffordEnergy.pair A F F x) ≤ 0 → (∫ x in (Submission.Lib.CliffordWindow.strip ∩ {x : ℝ × ℝ | x.1 ≤ 3/8}), Submission.Lib.CliffordEnergy.pair A F F x) = 0 ∧ ∀ x ∈ (Submission.Lib.CliffordWindow.strip ∩ {x : ℝ × ℝ | x.1 ≤ 3/8}), F x = 0
```

- import: `import Submission.Obl.Clifford__seedInnerEnergy`
- commit: `4c8d32a16164`

## o069 `Submission.Clifford.seedMiddleEnergy`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordEnergy, Submission.Lib.CliffordTriangle, Submission.Lib.CliffordWindow
∀ A : Submission.Lib.CliffordAngular.Angular.Function2, Submission.Lib.CliffordTriangle.Triangle.Data A → Submission.Lib.CliffordWindow.Window A → ∀ F : Submission.Lib.CliffordAngular.Angular.Function2, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) F → (∀ r z : ℝ, F (r,-z) = F (r,z)) → (∫ z in Set.Icc (0 : ℝ) 1, (z^2 + 5*z^6) * F (3/8,z)) = 0 → (∫ z in Set.Icc (0 : ℝ) 1, (z^2 + 5*z^6) * F (10/13,z)) = 0 → (∫ x in (Submission.Lib.CliffordWindow.strip ∩ {x : ℝ × ℝ | 3/8 < x.1 ∧ x.1 ≤ 10/13}), Submission.Lib.CliffordEnergy.pair A F F x) ≤ 0 → (∫ x in (Submission.Lib.CliffordWindow.strip ∩ {x : ℝ × ℝ | 3/8 < x.1 ∧ x.1 ≤ 10/13}), Submission.Lib.CliffordEnergy.pair A F F x) = 0 ∧ ∀ x ∈ (Submission.Lib.CliffordWindow.strip ∩ {x : ℝ × ℝ | 3/8 < x.1 ∧ x.1 ≤ 10/13}), F x = 0
```

- import: `import Submission.Obl.Clifford__seedMiddleEnergy`
- commit: `c2b65bce3b8d`

## o070 `Submission.Clifford.seedOuterEnergy`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordEnergy, Submission.Lib.CliffordTriangle, Submission.Lib.CliffordWindow
∀ A : Submission.Lib.CliffordAngular.Angular.Function2, Submission.Lib.CliffordTriangle.Triangle.Data A → Submission.Lib.CliffordWindow.Window A → ∀ F : Submission.Lib.CliffordAngular.Angular.Function2, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) F → (∀ r z : ℝ, F (r,-z) = F (r,z)) → (∫ z in Set.Icc (0 : ℝ) 1, (z^2 + 5*z^6) * F (10/13,z)) = 0 → (∫ x in (Submission.Lib.CliffordWindow.strip ∩ {x : ℝ × ℝ | 10/13 < x.1}), Submission.Lib.CliffordEnergy.pair A F F x) ≤ 0 → (∫ x in (Submission.Lib.CliffordWindow.strip ∩ {x : ℝ × ℝ | 10/13 < x.1}), Submission.Lib.CliffordEnergy.pair A F F x) = 0 ∧ ∀ x ∈ (Submission.Lib.CliffordWindow.strip ∩ {x : ℝ × ℝ | 10/13 < x.1}), F x = 0
```

- import: `import Submission.Obl.Clifford__seedOuterEnergy`
- commit: `43d7de7511b0`

## o044 `Submission.Clifford.prescribedLocalStep`

```lean
-- imports: Submission.Lib.CliffordGraph, Submission.Lib.CliffordTransport
∀ (f g : Submission.Lib.CliffordGraph.Scalar) (t : ℝ), Submission.Lib.CliffordGraph.SmoothOdd f → Submission.Lib.CliffordGraph.Shape g → t ∈ Set.Ioc (0 : ℝ) 1 → Submission.Lib.CliffordGraph.Prescribed f t g → Submission.Lib.CliffordTransport.KernelTest f t g → ∃ k : Submission.Lib.CliffordGraph.Scalar, Submission.Lib.CliffordGraph.SmoothOdd k ∧ Submission.Lib.CliffordGraph.Linearized f t g k 1 ∧ ∀ ε : ℝ, 0 < ε → ∃ s ∈ Set.Ioo 0 (min ε t), ∃ h : Submission.Lib.CliffordGraph.Scalar, Submission.Lib.CliffordTransport.Band (g + (-s) • k) (s*ε) h ∧ Submission.Lib.CliffordGraph.Prescribed f (t-s) h
```

- import: `import Submission.Obl.Clifford__prescribedLocalStep`
- commit: `6e6ee75fd26a`

## o066 `Submission.Clifford.prescribedCollar`

```lean
-- imports: Submission.Lib.CliffordGauge, Submission.Lib.CliffordGraph, Submission.Lib.CliffordPrescribedPath, Submission.Lib.CliffordProfile, Submission.Lib.CliffordReturn
∀ (f : Submission.Lib.CliffordGraph.Scalar) (t : ℝ) (H : Submission.Lib.CliffordProfile.Profile), Submission.Lib.CliffordGraph.SmoothOdd f → Submission.Lib.CliffordProfile.Admissible H → Submission.Lib.CliffordReturn.Transverse H → Submission.Lib.CliffordPrescribedPath.Forced f t H → ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), Submission.Lib.CliffordPrescribedPath.RimLaws f t H δ → ∀ᶠ N in Filter.atTop, (∀ a : ℝ, 0 < a → Submission.Lib.CliffordGauge.JetBounds (Submission.Lib.CliffordPrescribedPath.samples f t H δ N) a) → Submission.Lib.CliffordGauge.JetBounds (Submission.Lib.CliffordPrescribedPath.samples f t H δ N) 0
```

- import: `import Submission.Obl.Clifford__prescribedCollar`
- commit: `839e9b1879fd`

## o067 `Submission.Clifford.prescribedRoundOperator`

```lean
-- imports: Submission.Lib.CliffordGauge, Submission.Lib.CliffordGraph, Submission.Lib.CliffordPrescribedPath, Submission.Lib.CliffordProfile, Submission.Lib.CliffordReturn, Submission.Lib.CliffordRound
∀ (f : Submission.Lib.CliffordGraph.Scalar) (t : ℝ) (H : Submission.Lib.CliffordProfile.Profile) (δ : ℝ) (J : Submission.Lib.CliffordProfile.Y → CliffordGaussianReturn.X), Submission.Lib.CliffordGraph.SmoothOdd f → Submission.Lib.CliffordProfile.Admissible H → Submission.Lib.CliffordReturn.Transverse H → Submission.Lib.CliffordPrescribedPath.Forced f t H → Submission.Lib.CliffordRound.TubeChart H δ J → ∀ᶠ N in Filter.atTop, ∀ (k : ℕ) (e : ℝ), Submission.Lib.CliffordPrescribedPath.Allowed N k e → ∀ s ∈ Set.Icc (0 : ℝ) e, ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ V : Submission.Lib.CliffordProfile.Profile, Submission.Lib.CliffordGauge.InBall H δ V → Submission.Lib.CliffordPrescribedPath.OnPath f t H (Submission.Lib.CliffordProfile.scale k) (θ*s) (1-θ) (H + e • V) → ∃ Q : Submission.Lib.CliffordRound.Operator k, Submission.Lib.CliffordRound.Regular Q ∧ (∀ v : Submission.Lib.CliffordRound.Fn k, Submission.Lib.CliffordRound.Edge v → (∀ p ∈ Submission.Lib.CliffordRound.shell k, Submission.Lib.CliffordRound.linear Q 0 0 v p = 0) → ∀ (W : Submission.Lib.CliffordProfile.Profile) (d : ℝ), 0 < d → Submission.Lib.CliffordGauge.InBall H δ W → (∀ p ∈ Submission.Lib.CliffordRound.shell k, W (Submission.Lib.CliffordRound.base J (Submission.Lib.CliffordRound.foot p)) = d * v p) → ¬ Submission.Lib.CliffordPrescribedPath.Detected f t H (Submission.Lib.CliffordProfile.scale k) (θ*s) (1-θ) (H + e • V) W) ∧ (∀ᶠ a in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ b : ℝ, |b| ≤ a → ∀ u : Submission.Lib.CliffordRound.Fn k, Submission.Lib.CliffordRound.UnitBall u → (∀ p ∈ Submission.Lib.CliffordRound.shell k, Submission.Lib.CliffordRound.applyOp Q (a*b) (a • u) p = 0) → ∀ V' : Submission.Lib.CliffordProfile.Profile, Submission.Lib.CliffordGauge.InBall H δ V' → (∀ p ∈ Submission.Lib.CliffordRound.shell k, V' (Submission.Lib.CliffordRound.base J (Submission.Lib.CliffordRound.foot p)) = V (Submission.Lib.CliffordRound.base J (Submission.Lib.CliffordRound.foot p)) + a * u p) → Submission.Lib.CliffordPrescribedPath.OnPath f t H (Submission.Lib.CliffordProfile.scale k) ((θ+a*b)*s) (1-(θ+a*b)) (H + e • V'))
```

- import: `import Submission.Obl.Clifford__prescribedRoundOperator`
- commit: `f5b6a618a17c`

## o045 `Submission.Clifford.prescribedClosed`

```lean
-- imports: Submission.Lib.CliffordGraph, Submission.Lib.CliffordTransport
∀ (a f : Submission.Lib.CliffordGraph.Scalar) (η δ : ℝ), 0 < η → 0 < δ → Submission.Lib.CliffordGraph.SmoothOdd a → Submission.Lib.CliffordGraph.SmoothOdd f → (∀ g, Submission.Lib.CliffordTransport.Band a η g → Submission.Lib.CliffordTransport.Guard g δ) → IsClosed {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ g : Submission.Lib.CliffordGraph.Scalar, Submission.Lib.CliffordTransport.Band a ((1-t)*η) g ∧ Submission.Lib.CliffordGraph.Prescribed f t g}
```

- import: `import Submission.Obl.Clifford__prescribedClosed`
- commit: `2cd33f3ee5aa`

## o057 `Submission.Clifford.uniformDisplacementCharts`

```lean
-- imports: Submission.Lib.CliffordDisplacement, Submission.Lib.CliffordGraph, Submission.Lib.CliffordProfile, Submission.Lib.CliffordTransport
∀ δ B : ℝ, 0 < δ → ∃ R M : ℝ, 0 < R ∧ ∀ g : Submission.Lib.CliffordGraph.Scalar, Submission.Lib.CliffordGraph.SmoothOdd g → Submission.Lib.CliffordTransport.Guard g δ → (∀ z ∈ Submission.Lib.CliffordGraph.domain g, ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j g z‖ ≤ B) → ∀ z ∈ Submission.Lib.CliffordGraph.domain g, ∃ (i : Fin 5) (U : Submission.Lib.CliffordProfile.Profile), Submission.Lib.CliffordDisplacement.Chart g z R M i U
```

- import: `import Submission.Obl.Clifford__uniformDisplacementCharts`
- commit: `8ddc348b2b56`

## o058 `Submission.Clifford.prescribedDisplacementFlow`

```lean
-- imports: Submission.Lib.CliffordDisplacement, Submission.Lib.CliffordGraph, Submission.Lib.CliffordProfile
∀ (f g : Submission.Lib.CliffordGraph.Scalar) (t R M : ℝ), Submission.Lib.CliffordGraph.SmoothOdd f → Submission.Lib.CliffordGraph.Shape g → t ∈ Set.Icc (0 : ℝ) 1 → Submission.Lib.CliffordGraph.Prescribed f t g → 0 < R → ∀ z ∈ Submission.Lib.CliffordGraph.domain g, ∀ (i : Fin 5) (U : Submission.Lib.CliffordProfile.Profile), Submission.Lib.CliffordDisplacement.Chart g z R M i U → ∃ c : ℝ, |c| ≤ 1 ∧ Submission.Lib.CliffordDisplacement.Flow f (Submission.Lib.CliffordGraph.chart g z) R c i U
```

- import: `import Submission.Obl.Clifford__prescribedDisplacementFlow`
- commit: `d9aafd8e4f24`

## o059 `Submission.Clifford.displacementSpatialBounds`

```lean
-- imports: Submission.Lib.CliffordDisplacement, Submission.Lib.CliffordGraph, Submission.Lib.CliffordJacobi, Submission.Lib.CliffordProfile
∀ (f : Submission.Lib.CliffordGraph.Scalar) (R M : ℝ), Submission.Lib.CliffordGraph.SmoothOdd f → 0 < R → ∀ j : ℕ, ∃ A : ℝ, ∀ (o : Submission.Lib.CliffordJacobi.Point) (i : Fin 5) (U : Submission.Lib.CliffordProfile.Profile), Submission.Lib.CliffordDisplacement.Control o R M i U → ∀ c : ℝ, |c| ≤ 1 → Submission.Lib.CliffordDisplacement.Flow f o R c i U → ∀ p ∈ Submission.Lib.CliffordDisplacement.cylinder o (R/2), ‖iteratedFDeriv ℝ j (fun x => U (x,p.2)) p.1‖ ≤ A
```

- import: `import Submission.Obl.Clifford__displacementSpatialBounds`
- commit: `e079028f606c`

## o060 `Submission.Clifford.displacementMixedBounds`

```lean
-- imports: Submission.Lib.CliffordDisplacement, Submission.Lib.CliffordGraph, Submission.Lib.CliffordJacobi, Submission.Lib.CliffordProfile
∀ (f : Submission.Lib.CliffordGraph.Scalar) (R M : ℝ), Submission.Lib.CliffordGraph.SmoothOdd f → 0 < R → (∀ j : ℕ, ∃ A : ℝ, ∀ (o : Submission.Lib.CliffordJacobi.Point) (i : Fin 5) (U : Submission.Lib.CliffordProfile.Profile), Submission.Lib.CliffordDisplacement.Control o R M i U → ∀ c : ℝ, |c| ≤ 1 → Submission.Lib.CliffordDisplacement.Flow f o R c i U → ∀ p ∈ Submission.Lib.CliffordDisplacement.cylinder o (R/2), ‖iteratedFDeriv ℝ j (fun x => U (x,p.2)) p.1‖ ≤ A) → ∀ j : ℕ, ∃ A : ℝ, ∀ (o : Submission.Lib.CliffordJacobi.Point) (i : Fin 5) (U : Submission.Lib.CliffordProfile.Profile), Submission.Lib.CliffordDisplacement.Control o R M i U → ∀ c : ℝ, |c| ≤ 1 → Submission.Lib.CliffordDisplacement.Flow f o R c i U → ∀ n : ℕ, n ≤ j → ‖iteratedFDeriv ℝ n U o‖ ≤ A
```

- import: `import Submission.Obl.Clifford__displacementMixedBounds`
- commit: `2a760f3961e5`

## o061 `Submission.Clifford.displacementPhysicalJets`

```lean
-- imports: Submission.Lib.CliffordDisplacement, Submission.Lib.CliffordGraph, Submission.Lib.CliffordProfile
∀ (k : ℕ) (B R M A : ℝ), 0 < R → ∃ C : ℝ, ∀ g : Submission.Lib.CliffordGraph.Scalar, Submission.Lib.CliffordGraph.SmoothOdd g → (∀ z ∈ Submission.Lib.CliffordGraph.domain g, ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j g z‖ ≤ B) → ∀ z ∈ Submission.Lib.CliffordGraph.domain g, ∀ (i : Fin 5) (U : Submission.Lib.CliffordProfile.Profile), Submission.Lib.CliffordDisplacement.Chart g z R M i U → (∀ n : ℕ, n ≤ 2*k → ‖iteratedFDeriv ℝ n U (Submission.Lib.CliffordGraph.chart g z)‖ ≤ A) → ‖iteratedFDeriv ℝ k g z‖ ≤ C
```

- import: `import Submission.Obl.Clifford__displacementPhysicalJets`
- commit: `84f293e6a5ea`

## o062 `Submission.Clifford.closedOfPhysicalEstimates`

```lean
-- imports: Submission.Lib.CliffordGraph, Submission.Lib.CliffordTransport
(∀ (f : Submission.Lib.CliffordGraph.Scalar) (δ B : ℝ), Submission.Lib.CliffordGraph.SmoothOdd f → 0 < δ → ∀ j : ℕ, ∃ A : ℝ, ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → ∀ g : Submission.Lib.CliffordGraph.Scalar, Submission.Lib.CliffordGraph.SmoothOdd g → Submission.Lib.CliffordTransport.Guard g δ → (∀ z ∈ Submission.Lib.CliffordGraph.domain g, ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j g z‖ ≤ B) → Submission.Lib.CliffordGraph.Prescribed f t g → ∀ z ∈ Submission.Lib.CliffordGraph.domain g, ‖iteratedFDeriv ℝ j g z‖ ≤ A) → ∀ (a f : Submission.Lib.CliffordGraph.Scalar) (η δ : ℝ), 0 < η → 0 < δ → Submission.Lib.CliffordGraph.SmoothOdd a → Submission.Lib.CliffordGraph.SmoothOdd f → (∀ g, Submission.Lib.CliffordTransport.Band a η g → Submission.Lib.CliffordTransport.Guard g δ) → IsClosed {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ g : Submission.Lib.CliffordGraph.Scalar, Submission.Lib.CliffordTransport.Band a ((1-t)*η) g ∧ Submission.Lib.CliffordGraph.Prescribed f t g}
```

- import: `import Submission.Obl.Clifford__closedOfPhysicalEstimates`
- commit: `2c88da38b52e`

## o167 `Submission.Clifford.gaussianFirstBarrier`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordFixed, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripSeed, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordThinTrial, Submission.Lib.CliffordTrialChart, Submission.Lib.CliffordTriangle
∀ a f : ℝ × ℝ → ℝ, Submission.Lib.CliffordTrialChart.Model Submission.Lib.CliffordFixed.U a → Submission.Lib.CliffordThinTrial.Sharp a → Submission.Lib.CliffordStripSeed.Seed a f → (∀ p, |f p| ≤ 1/10^37) → (∀ p, |f p| ≤ 2/10^30 * |p.2|) → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, |f (Submission.Lib.CliffordTriangle.Triangle.chart a p)| ≤ 4/10^45) → ∃ S : Set ((ℝ × ℝ) × ℝ × ℝ × ℝ), IsClosed S ∧ (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, (p,(0:ℝ),(0:ℝ),(0:ℝ)) ∈ interior S) ∧ (∀ V, Submission.Lib.CliffordStripDrive.Amplitude V → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, (p,V p,Submission.Lib.CliffordAngular.Angular.dr V p,Submission.Lib.CliffordAngular.Angular.dt V p) ∈ S) → ∀ p ∈ Submission.Lib.CliffordStripTrials.domain, |Submission.Lib.CliffordAngular.Angular.dr V p| ≤ 1/10^5 ∧ |p.1-1| * |Submission.Lib.CliffordAngular.Angular.dr V p| ≤ 1/10^6 ∧ |Submission.Lib.CliffordAngular.Angular.dt V p| ≤ 1/10^6) ∧ (∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ A, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Solves 1 f t A → Submission.Lib.CliffordStripDrive.mass (A-a) ≤ (44/10^43*(1-t))^2 → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, (p,(A-a) p,Submission.Lib.CliffordAngular.Angular.dr (A-a) p,Submission.Lib.CliffordAngular.Angular.dt (A-a) p) ∈ S) → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, |(A-a) p| ≤ 6/10^17 ∧ (p.1 ≤ 0.98 → |(A-a) p| ≤ 9/10^18) ∧ (p.1 ∈ Set.Icc 0.001 0.97 → |(A-a) p| ≤ 31/10^21) ∧ (p.1 ∈ Set.Icc 0.9 0.98 → |(A-a) p| ≤ 22/10^20)) → ∀ p ∈ Submission.Lib.CliffordStripTrials.domain, (p,(A-a) p,Submission.Lib.CliffordAngular.Angular.dr (A-a) p,Submission.Lib.CliffordAngular.Angular.dt (A-a) p) ∈ interior S)
```

- import: `import Submission.Obl.Clifford__gaussianFirstBarrier`
- commit: `5f76d8492cfb`

## o002 `Submission.Clifford.continueProfile`

```lean
-- imports: Submission.Lib.CliffordChart, Submission.Lib.CliffordProfile, Submission.Lib.CliffordReturn
∀ H : Submission.Lib.CliffordProfile.Profile, Submission.Lib.CliffordProfile.Admissible H → Submission.Lib.CliffordReturn.Transverse H → Submission.Lib.CliffordProfile.Solves 0 H → Submission.Lib.CliffordReturn.Nondegenerate H → ∃ (P : ℕ → Submission.Lib.CliffordProfile.Profile) (N : ℕ), 2 ≤ N ∧ (∀ k ≥ N, Submission.Lib.CliffordProfile.Admissible (P k) ∧ Submission.Lib.CliffordReturn.Transverse (P k) ∧ Submission.Lib.CliffordProfile.Solves (Submission.Lib.CliffordProfile.scale k) (P k)) ∧ Submission.Lib.CliffordChart.SliceConvergence P H
```

- import: `import Submission.Obl.Clifford__continueProfile`
- commit: `b18c802e75f5`

## o019 `Submission.Clifford.interiorJetBounds`

```lean
-- imports: Submission.Lib.CliffordGauge, Submission.Lib.CliffordProfile, Submission.Lib.CliffordReturn
∀ H : Submission.Lib.CliffordProfile.Profile, Submission.Lib.CliffordProfile.Admissible H → Submission.Lib.CliffordReturn.Transverse H → Submission.Lib.CliffordProfile.Solves 0 H → ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ᶠ N in Filter.atTop, ∀ a : ℝ, 0 < a → Submission.Lib.CliffordGauge.JetBounds (Submission.Lib.CliffordGauge.samples H δ N) a
```

- import: `import Submission.Obl.Clifford__interiorJetBounds`
- commit: `f6886e5ef812`

## o020 `Submission.Clifford.collarJetBounds`

```lean
-- imports: Submission.Lib.CliffordGauge, Submission.Lib.CliffordProfile, Submission.Lib.CliffordReturn
∀ H : Submission.Lib.CliffordProfile.Profile, Submission.Lib.CliffordProfile.Admissible H → Submission.Lib.CliffordReturn.Transverse H → Submission.Lib.CliffordProfile.Solves 0 H → ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ᶠ N in Filter.atTop, (∀ a : ℝ, 0 < a → Submission.Lib.CliffordGauge.JetBounds (Submission.Lib.CliffordGauge.samples H δ N) a) → Submission.Lib.CliffordGauge.JetBounds (Submission.Lib.CliffordGauge.samples H δ N) 0
```

- import: `import Submission.Obl.Clifford__collarJetBounds`
- commit: `7e52e4172767`

## o035 `Submission.Clifford.rimSolutionRows`

```lean
-- imports: Submission.Lib.CliffordGauge, Submission.Lib.CliffordProfile, Submission.Lib.CliffordRim, Submission.Lib.CliffordRimJets
∀ o : Submission.Lib.CliffordGauge.Point, o.2 = 0 → ∀ L : Submission.Lib.CliffordRim.Law, Submission.Lib.CliffordRim.Regular L o → ∀ M : ℝ, ∃ U ∈ nhds (o,(0:ℝ)), ∀ n : ℕ, 4 ≤ n → ∀ K : ℝ, ∃ C : ℝ, 1 ≤ C ∧ ∀ p : Submission.Lib.CliffordGauge.Point, ∀ e : ℝ, (p,e) ∈ U → 0 ≤ p.2 → 0 < e → ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ V : Submission.Lib.CliffordProfile.Profile, (∀ᶠ y in nhds p, ContDiffAt ℝ (↑(⊤ : ENat) : WithTop ENat) V y) → Submission.Lib.CliffordRimJets.Size 3 V p M → Submission.Lib.CliffordRimJets.Size (n-1) V p K → (∀ᶠ y in nhdsWithin p {z : Submission.Lib.CliffordGauge.Point | 0 ≤ z.2}, Submission.Lib.CliffordRim.Law.eval L (e^2) t (e • V) y = 0) → Submission.Lib.CliffordRimJets.Remainder L (e^2) t (e • V) V p n C
```

- import: `import Submission.Obl.Clifford__rimSolutionRows`
- commit: `337a5f909ee8`

## o036 `Submission.Clifford.rimDirectionRows`

```lean
-- imports: Submission.Lib.CliffordGauge, Submission.Lib.CliffordProfile, Submission.Lib.CliffordRim, Submission.Lib.CliffordRimJets
∀ o : Submission.Lib.CliffordGauge.Point, o.2 = 0 → ∀ L : Submission.Lib.CliffordRim.Law, Submission.Lib.CliffordRim.Regular L o → ∀ M : ℝ, ∃ U ∈ nhds (o,(0:ℝ)), ∀ n : ℕ, 4 ≤ n → ∀ K : ℝ, ∃ C : ℝ, 1 ≤ C ∧ ∀ p : Submission.Lib.CliffordGauge.Point, ∀ e : ℝ, (p,e) ∈ U → 0 ≤ p.2 → 0 < e → ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ V : Submission.Lib.CliffordProfile.Profile, (∀ᶠ y in nhds p, ContDiffAt ℝ (↑(⊤ : ENat) : WithTop ENat) V y) → Submission.Lib.CliffordRimJets.Size 3 V p M → Submission.Lib.CliffordRimJets.Size (n+2) V p K → ∀ W : Submission.Lib.CliffordProfile.Profile, (∀ᶠ y in nhds p, ContDiffAt ℝ (↑(⊤ : ENat) : WithTop ENat) W y) → (∀ᶠ y in nhdsWithin p {z : Submission.Lib.CliffordGauge.Point | 0 ≤ z.2}, Submission.Lib.CliffordRim.Law.linear L e t V W y = 0) → Submission.Lib.CliffordRimJets.Remainder L (e^2) t (e • V) W p n C
```

- import: `import Submission.Obl.Clifford__rimDirectionRows`
- commit: `0ea91ff466ed`

## o021 `Submission.Clifford.localGraphStep`

```lean
-- imports: Submission.Lib.CliffordGauge, Submission.Lib.CliffordProfile, Submission.Lib.CliffordReturn
∀ H : Submission.Lib.CliffordProfile.Profile, Submission.Lib.CliffordProfile.Admissible H → Submission.Lib.CliffordReturn.Transverse H → Submission.Lib.CliffordProfile.Solves 0 H → ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ᶠ k in Filter.atTop, ∀ e : ℝ, e = Real.sqrt (Submission.Lib.CliffordProfile.scale k) → ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ V : Submission.Lib.CliffordProfile.Profile, Submission.Lib.CliffordGauge.InBall H δ V → Submission.Lib.CliffordGauge.OnPath H (e^2) t (H + e • V) → Submission.Lib.CliffordGauge.StrictBall V → (∀ W : Submission.Lib.CliffordProfile.Profile, Submission.Lib.CliffordGauge.InBall H δ W → ¬ Submission.Lib.CliffordGauge.StrictBall W → Submission.Lib.CliffordGauge.Detected H (e^2) t (H + e • V) W) → ∀ᶠ r in nhds t, r ∈ Set.Icc (0 : ℝ) 1 → ∃ V' : Submission.Lib.CliffordProfile.Profile, Submission.Lib.CliffordGauge.InBall H δ V' ∧ Submission.Lib.CliffordGauge.OnPath H (e^2) r (H + e • V')
```

- import: `import Submission.Obl.Clifford__localGraphStep`
- commit: `050f889ea6d5`

## o029 `Submission.Clifford.roundTube`

```lean
-- imports: Submission.Lib.CliffordProfile, Submission.Lib.CliffordReturn, Submission.Lib.CliffordRound
∀ H : Submission.Lib.CliffordProfile.Profile, Submission.Lib.CliffordProfile.Admissible H → Submission.Lib.CliffordReturn.Transverse H → ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∃ J : Submission.Lib.CliffordProfile.Y → CliffordGaussianReturn.X, Submission.Lib.CliffordRound.TubeChart H δ J
```

- import: `import Submission.Obl.Clifford__roundTube`
- commit: `dd7c7e4ec46a`

## o030 `Submission.Clifford.roundDescent`

```lean
-- imports: Submission.Lib.CliffordGauge, Submission.Lib.CliffordProfile, Submission.Lib.CliffordReturn, Submission.Lib.CliffordRound
∀ (H : Submission.Lib.CliffordProfile.Profile) (δ : ℝ) (J : Submission.Lib.CliffordProfile.Y → CliffordGaussianReturn.X), Submission.Lib.CliffordProfile.Admissible H → Submission.Lib.CliffordReturn.Transverse H → Submission.Lib.CliffordRound.TubeChart H δ J → ∀ k : ℕ, 2 ≤ k → (∃ c > (0 : ℝ), ∀ u : Submission.Lib.CliffordRound.Fn k, Submission.Lib.CliffordRound.UnitBall u → ∃ W : Submission.Lib.CliffordProfile.Profile, Submission.Lib.CliffordGauge.InBall H δ W ∧ ∀ p ∈ Submission.Lib.CliffordRound.shell k, W (Submission.Lib.CliffordRound.base J (Submission.Lib.CliffordRound.foot p)) = c * u p) ∧ (∀ v : Submission.Lib.CliffordRound.Fn k, Submission.Lib.CliffordRound.Edge v → ∃ (W : Submission.Lib.CliffordProfile.Profile) (d : ℝ), 0 < d ∧ Submission.Lib.CliffordGauge.InBall H δ W ∧ ¬ Submission.Lib.CliffordGauge.StrictBall W ∧ ∀ p ∈ Submission.Lib.CliffordRound.shell k, W (Submission.Lib.CliffordRound.base J (Submission.Lib.CliffordRound.foot p)) = d * v p)
```

- import: `import Submission.Obl.Clifford__roundDescent`
- commit: `79439b66a0ae`

## o031 `Submission.Clifford.roundOperator`

```lean
-- imports: Submission.Lib.CliffordGauge, Submission.Lib.CliffordProfile, Submission.Lib.CliffordReturn, Submission.Lib.CliffordRound
∀ (H : Submission.Lib.CliffordProfile.Profile) (δ : ℝ) (J : Submission.Lib.CliffordProfile.Y → CliffordGaussianReturn.X), Submission.Lib.CliffordProfile.Admissible H → Submission.Lib.CliffordReturn.Transverse H → Submission.Lib.CliffordRound.TubeChart H δ J → ∀ᶠ k in Filter.atTop, ∀ e : ℝ, e = Real.sqrt (Submission.Lib.CliffordProfile.scale k) → ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ V : Submission.Lib.CliffordProfile.Profile, Submission.Lib.CliffordGauge.InBall H δ V → Submission.Lib.CliffordGauge.OnPath H (e^2) t (H + e • V) → ∃ Q : Submission.Lib.CliffordRound.Operator k, Submission.Lib.CliffordRound.Regular Q ∧ (∀ v : Submission.Lib.CliffordRound.Fn k, Submission.Lib.CliffordRound.Edge v → (∀ p ∈ Submission.Lib.CliffordRound.shell k, Submission.Lib.CliffordRound.linear Q 0 0 v p = 0) → ∀ (W : Submission.Lib.CliffordProfile.Profile) (d : ℝ), 0 < d → Submission.Lib.CliffordGauge.InBall H δ W → (∀ p ∈ Submission.Lib.CliffordRound.shell k, W (Submission.Lib.CliffordRound.base J (Submission.Lib.CliffordRound.foot p)) = d * v p) → ¬ Submission.Lib.CliffordGauge.Detected H (e^2) t (H + e • V) W) ∧ (∀ᶠ a in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ b : ℝ, |b| ≤ a → ∀ u : Submission.Lib.CliffordRound.Fn k, Submission.Lib.CliffordRound.UnitBall u → (∀ p ∈ Submission.Lib.CliffordRound.shell k, Submission.Lib.CliffordRound.applyOp Q (a*b) (a • u) p = 0) → ∀ V' : Submission.Lib.CliffordProfile.Profile, Submission.Lib.CliffordGauge.InBall H δ V' → (∀ p ∈ Submission.Lib.CliffordRound.shell k, V' (Submission.Lib.CliffordRound.base J (Submission.Lib.CliffordRound.foot p)) = V (Submission.Lib.CliffordRound.base J (Submission.Lib.CliffordRound.foot p)) + a * u p) → Submission.Lib.CliffordGauge.OnPath H (e^2) (t+a*b) (H + e • V'))
```

- import: `import Submission.Obl.Clifford__roundOperator`
- commit: `d515fed028dc`

## o032 `Submission.Clifford.roundProjection`

```lean
-- imports: Submission.Lib.CliffordRound
∀ k : ℕ, 2 ≤ k → ∀ Q : Submission.Lib.CliffordRound.Operator k, Submission.Lib.CliffordRound.Regular Q → ∀ᶠ a in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ n : ℕ, ∃ (D : Type) (_ : NormedAddCommGroup D) (_ : NormedSpace ℝ D) (_ : FiniteDimensional ℝ D) (F : ℝ × D → D), F (0,0) = 0 ∧ (∀ b : ℝ, |b| ≤ a → ∀ x : D, ‖x‖ ≤ 1 → ContDiffAt ℝ 1 F (b,x)) ∧ ∀ b : ℝ, |b| ≤ a → ∀ x : D, ‖x‖ ≤ 1 → F (b,x) = 0 → ∃ u : Submission.Lib.CliffordRound.Fn k, Submission.Lib.CliffordRound.Projected Q a b n u ∧ ((‖x‖ = 1 ∨ ∃ y : D, ‖y‖ = 1 ∧ fderiv ℝ F (b,x) (0,y) = 0) → ∃ v : Submission.Lib.CliffordRound.Fn k, Submission.Lib.CliffordRound.Test Q a b n u v)
```

- import: `import Submission.Obl.Clifford__roundProjection`
- commit: `6cc5211b1697`

## o033 `Submission.Clifford.roundEnergy`

```lean
-- imports: Submission.Lib.CliffordRound
∀ k : ℕ, 2 ≤ k → ∀ Q : Submission.Lib.CliffordRound.Operator k, Submission.Lib.CliffordRound.Regular Q → ∃ M : ℕ → ℝ, ∀ᶠ a in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ b : ℝ, |b| ≤ a → ∀ (n : ℕ) (u : Submission.Lib.CliffordRound.Fn k), Submission.Lib.CliffordRound.Projected Q a b n u → Submission.Lib.CliffordRound.Energy M u ∧ ∀ v : Submission.Lib.CliffordRound.Fn k, Submission.Lib.CliffordRound.Test Q a b n u v → Submission.Lib.CliffordRound.Energy M v
```

- import: `import Submission.Obl.Clifford__roundEnergy`
- commit: `401f0639da5b`

## o034 `Submission.Clifford.roundCompactness`

```lean
-- imports: Submission.Lib.CliffordRound
∀ k : ℕ, 2 ≤ k → ∀ Q : Submission.Lib.CliffordRound.Operator k, Submission.Lib.CliffordRound.Regular Q → (∀ᶠ a in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ b : ℝ, |b| ≤ a → ∀ M : ℕ → ℝ, (∀ᶠ n in Filter.atTop, ∃ u : Submission.Lib.CliffordRound.Fn k, Submission.Lib.CliffordRound.Projected Q a b n u ∧ Submission.Lib.CliffordRound.Energy M u) → ∃ u : Submission.Lib.CliffordRound.Fn k, Submission.Lib.CliffordRound.UnitBall u ∧ ∀ p ∈ Submission.Lib.CliffordRound.shell k, Submission.Lib.CliffordRound.applyOp Q (a*b) (a • u) p = 0) ∧ (∀ (M : ℕ → ℝ) (a b : ℕ → ℝ) (n : ℕ → ℕ) (u v : ℕ → Submission.Lib.CliffordRound.Fn k), Filter.Tendsto a Filter.atTop (nhdsWithin (0 : ℝ) (Set.Ioi 0)) → Filter.Tendsto n Filter.atTop Filter.atTop → (∀ i : ℕ, |b i| ≤ a i ∧ Submission.Lib.CliffordRound.Projected Q (a i) (b i) (n i) (u i) ∧ Submission.Lib.CliffordRound.Test Q (a i) (b i) (n i) (u i) (v i) ∧ Submission.Lib.CliffordRound.Energy M (u i) ∧ Submission.Lib.CliffordRound.Energy M (v i)) → ∃ v' : Submission.Lib.CliffordRound.Fn k, Submission.Lib.CliffordRound.Edge v' ∧ ∀ p ∈ Submission.Lib.CliffordRound.shell k, Submission.Lib.CliffordRound.linear Q 0 0 v' p = 0)
```

- import: `import Submission.Obl.Clifford__roundCompactness`
- commit: `472f14fe23c6`

## o003 `Submission.Clifford.radialParametrizations`

```lean
-- imports: Submission.Lib.CliffordChart, Submission.Lib.CliffordProfile, Submission.Lib.CliffordReturn
∀ (H : Submission.Lib.CliffordProfile.Profile) (P : ℕ → Submission.Lib.CliffordProfile.Profile) (N : ℕ), Submission.Lib.CliffordProfile.Admissible H → Submission.Lib.CliffordReturn.Transverse H → (∀ k ≥ N, Submission.Lib.CliffordProfile.Admissible (P k) ∧ Submission.Lib.CliffordReturn.Transverse (P k)) → Submission.Lib.CliffordChart.SliceConvergence P H → ∃ (J : Submission.Lib.CliffordProfile.Param) (A : ℕ → Submission.Lib.CliffordProfile.Param), Submission.Lib.CliffordProfile.Parametrizes H J ∧ (∀ k ≥ N, Submission.Lib.CliffordProfile.Parametrizes (P k) (A k)) ∧ Submission.Lib.CliffordChart.ParamConvergence A J
```

- import: `import Submission.Obl.Clifford__radialParametrizations`
- commit: `e9f4151381d9`

## o004 `Submission.Clifford.areaFormulas`

```lean
-- imports: Submission.Lib.CliffordProfile, Submission.Lib.CliffordReturn
∀ (H : Submission.Lib.CliffordProfile.Profile) (J : Submission.Lib.CliffordProfile.Param), Submission.Lib.CliffordProfile.Parametrizes H J → CliffordGaussianReturn.gaussianArea (Submission.Lib.CliffordProfile.slice H) = Submission.Lib.CliffordReturn.diskMean J ∧ ∀ k : ℕ, 2 ≤ k → CliffordGaussianReturn.sphereArea k (Submission.Lib.CliffordProfile.coneFn k H) = Submission.Lib.CliffordReturn.linkMean k J
```

- import: `import Submission.Obl.Clifford__areaFormulas`
- commit: `64b24f415f9e`

## o005 `Submission.Clifford.coneMoment`

```lean
-- imports: Submission.Lib.CliffordChart, Submission.Lib.CliffordProfile
∀ (k : ℕ) (H : Submission.Lib.CliffordProfile.Profile) (J : Submission.Lib.CliffordProfile.Param), 2 ≤ k → Submission.Lib.CliffordProfile.Parametrizes H J → CliffordGaussianReturn.cone k (Submission.Lib.CliffordProfile.coneFn k H) → Submission.Lib.CliffordChart.MomentBound k J
```

- import: `import Submission.Obl.Clifford__coneMoment`
- commit: `353e5ad89008`

## o011 `Submission.Clifford.coneTangentField`

```lean
∀ (k : ℕ) (B : CliffordGaussianReturn.W k → ℝ), CliffordGaussianReturn.cone k B → ∃ Y : EuclideanSpace ℝ (Fin 5 ⊕ Fin k) → EuclideanSpace ℝ (Fin 5 ⊕ Fin k), ∀ y : EuclideanSpace ℝ (Fin 5 ⊕ Fin k), y ≠ 0 → B y.ofLp = 0 → ContDiffAt ℝ 1 Y y ∧ inner ℝ y (Y y) = 0 ∧ (∀ n : EuclideanSpace ℝ (Fin 5 ⊕ Fin k), n = WithLp.toLp 2 (CliffordGaussianReturn.grad B y.ofLp) → ∀ P : EuclideanSpace ℝ (Fin 5 ⊕ Fin k) →L[ℝ] EuclideanSpace ℝ (Fin 5 ⊕ Fin k), (∀ w : EuclideanSpace ℝ (Fin 5 ⊕ Fin k), P w = w - (inner ℝ n w / inner ℝ n n) • n) → P (Y y) = Y y ∧ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 5 ⊕ Fin k)) (P.comp (fderiv ℝ Y y)).toLinearMap ≤ 5 - ((k : ℝ) + 4) * (CliffordGaussianReturn.dot (CliffordGaussianReturn.partX y.ofLp) (CliffordGaussianReturn.partX y.ofLp) / CliffordGaussianReturn.dot y.ofLp y.ofLp))
```

- import: `import Submission.Obl.Clifford__coneTangentField`
- commit: `14dd4fcf5d70`

## o012 `Submission.Clifford.coneTangentInverse`

```lean
∀ (k : ℕ) (B : CliffordGaussianReturn.W k → ℝ) (F : EuclideanSpace ℝ (Fin (k + 4)) → EuclideanSpace ℝ (Fin 5 ⊕ Fin k)), CliffordGaussianReturn.cone k B → (∀ u : EuclideanSpace ℝ (Fin (k + 4)), u ≠ 0 → ContDiffAt ℝ 2 F u ∧ Function.Injective (fderiv ℝ F u) ∧ F u ≠ 0 ∧ B (F u).ofLp = 0) → ∃ R : EuclideanSpace ℝ (Fin (k + 4)) → EuclideanSpace ℝ (Fin 5 ⊕ Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (k + 4)), ∀ u : EuclideanSpace ℝ (Fin (k + 4)), u ≠ 0 → ContDiffAt ℝ 1 R u ∧ Function.LeftInverse (R u) (fderiv ℝ F u) ∧ ((fderiv ℝ F u).adjoint.comp (fderiv ℝ F u)).comp (R u) = (fderiv ℝ F u).adjoint ∧ (∀ n : EuclideanSpace ℝ (Fin 5 ⊕ Fin k), n = WithLp.toLp 2 (CliffordGaussianReturn.grad B (F u).ofLp) → ∀ w : EuclideanSpace ℝ (Fin 5 ⊕ Fin k), ((fderiv ℝ F u).comp (R u)) w = w - (inner ℝ n w / inner ℝ n n) • n)
```

- import: `import Submission.Obl.Clifford__coneTangentInverse`
- commit: `592b4bca5b49`

## o013 `Submission.Clifford.immersionDensityDeriv`

```lean
∀ (k : ℕ) (F : EuclideanSpace ℝ (Fin (k + 4)) → EuclideanSpace ℝ (Fin 5 ⊕ Fin k)) (u : EuclideanSpace ℝ (Fin (k + 4))) (R : EuclideanSpace ℝ (Fin 5 ⊕ Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (k + 4))), ContDiffAt ℝ 2 F u → Function.Injective (fderiv ℝ F u) → ((fderiv ℝ F u).adjoint.comp (fderiv ℝ F u)).comp R = (fderiv ℝ F u).adjoint → ContDiffAt ℝ 1 (fun v : EuclideanSpace ℝ (Fin (k + 4)) => (fderiv ℝ F v).toLinearMap.normDet) u ∧ (∀ w : EuclideanSpace ℝ (Fin (k + 4)), fderiv ℝ (fun v : EuclideanSpace ℝ (Fin (k + 4)) => (fderiv ℝ F v).toLinearMap.normDet) u w = (fderiv ℝ F u).toLinearMap.normDet * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (k + 4))) (R.comp (fderiv ℝ (fderiv ℝ F) u w)).toLinearMap)
```

- import: `import Submission.Obl.Clifford__immersionDensityDeriv`
- commit: `23704507be16`

## o014 `Submission.Clifford.tangentDivergencePullback`

```lean
∀ (k : ℕ) (F : EuclideanSpace ℝ (Fin (k + 4)) → EuclideanSpace ℝ (Fin 5 ⊕ Fin k)) (R : EuclideanSpace ℝ (Fin (k + 4)) → EuclideanSpace ℝ (Fin 5 ⊕ Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (k + 4))) (D : EuclideanSpace ℝ (Fin (k + 4)) → ℝ) (Y : EuclideanSpace ℝ (Fin 5 ⊕ Fin k) → EuclideanSpace ℝ (Fin 5 ⊕ Fin k)), (∀ u : EuclideanSpace ℝ (Fin (k + 4)), ‖F u‖ = ‖u‖) → (∀ u : EuclideanSpace ℝ (Fin (k + 4)), u ≠ 0 → ContDiffAt ℝ 2 F u ∧ ContDiffAt ℝ 1 R u ∧ Function.LeftInverse (R u) (fderiv ℝ F u) ∧ ContDiffAt ℝ 1 D u ∧ (∀ w : EuclideanSpace ℝ (Fin (k + 4)), fderiv ℝ D u w = D u * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (k + 4))) ((R u).comp (fderiv ℝ (fderiv ℝ F) u w)).toLinearMap) ∧ ContDiffAt ℝ 1 Y (F u) ∧ inner ℝ (F u) (Y (F u)) = 0 ∧ ((fderiv ℝ F u).comp (R u)) (Y (F u)) = Y (F u)) → ∃ Z : EuclideanSpace ℝ (Fin (k + 4)) → EuclideanSpace ℝ (Fin (k + 4)), ∀ u : EuclideanSpace ℝ (Fin (k + 4)), u ≠ 0 → ContDiffAt ℝ 1 Z u ∧ inner ℝ u (Z u) = 0 ∧ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (k + 4))) (fderiv ℝ Z u).toLinearMap = D u * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 5 ⊕ Fin k)) (((fderiv ℝ F u).comp (R u)).comp (fderiv ℝ Y (F u))).toLinearMap
```

- import: `import Submission.Obl.Clifford__tangentDivergencePullback`
- commit: `309f6854d44d`

## o089 `Submission.Clifford.gaussianDriveSeed`

```lean
-- imports: Submission.Lib.CliffordStripSeed
∃ a f : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripSeed.Seed a f
```

- import: `import Submission.Obl.Clifford__gaussianDriveSeed`
- commit: `68061a60673a`

## o115 `Submission.Clifford.trialAmplitudeJets`

```lean
-- imports: Submission.Lib.CliffordEllipse, Submission.Lib.CliffordFixed, Submission.Lib.CliffordJetTable, Submission.Lib.CliffordJetTransport, Submission.Lib.CliffordStripTrial, Submission.Lib.CliffordTrialChart, Submission.Lib.CliffordTriangle
(Submission.Lib.CliffordJetTable.Fits (Submission.Lib.CliffordTrialChart.pull Submission.Lib.CliffordFixed.U) ∧ (∃ G : ℂ × ℂ → ℂ, ContDiff ℂ ((⊤ : ENat) : WithTop ENat) G ∧ (∀ s y : ℝ, G ((s:ℂ),(y:ℂ)) = ((Submission.Lib.CliffordFixed.G (s,y) : ℝ) : ℂ)) ∧ ∀ p ∈ Submission.Lib.CliffordEllipse.Ellipse.tube (7/20), ‖G p‖ ≤ 10)) → ∀ a : ℝ × ℝ → ℝ, Submission.Lib.CliffordTrialChart.Model Submission.Lib.CliffordFixed.U a → ∀ p ∈ interior Submission.Lib.CliffordJetTransport.band, |a (Submission.Lib.CliffordTrialChart.X p)| ≤ 100 ∧ ‖fderiv ℝ a (Submission.Lib.CliffordTrialChart.X p)‖ ≤ 1000 ∧ Submission.Lib.CliffordStripTrial.JBound 1 300000 500 (fderiv ℝ (fderiv ℝ a) ∘ Submission.Lib.CliffordTrialChart.X) p
```

- import: `import Submission.Obl.Clifford__trialAmplitudeJets`
- commit: `524d16f714e1`

## o116 `Submission.Clifford.trialTimeJets`

```lean
-- imports: Submission.Lib.CliffordEllipse, Submission.Lib.CliffordFixed, Submission.Lib.CliffordJetTable, Submission.Lib.CliffordJetTransport, Submission.Lib.CliffordStripTrial, Submission.Lib.CliffordTrialChart, Submission.Lib.CliffordTriangle
(Submission.Lib.CliffordJetTable.Fits (Submission.Lib.CliffordTrialChart.pull Submission.Lib.CliffordFixed.U) ∧ (∃ G : ℂ × ℂ → ℂ, ContDiff ℂ ((⊤ : ENat) : WithTop ENat) G ∧ (∀ s y : ℝ, G ((s:ℂ),(y:ℂ)) = ((Submission.Lib.CliffordFixed.G (s,y) : ℝ) : ℂ)) ∧ ∀ p ∈ Submission.Lib.CliffordEllipse.Ellipse.tube (7/20), ‖G p‖ ≤ 10)) → ∀ a : ℝ × ℝ → ℝ, Submission.Lib.CliffordTrialChart.Model Submission.Lib.CliffordFixed.U a → ∀ p ∈ interior Submission.Lib.CliffordJetTransport.band, Submission.Lib.CliffordStripTrial.JBound 6 1000 6000 (fderiv ℝ (fderiv ℝ (Submission.Lib.CliffordTriangle.Triangle.time a)) ∘ Submission.Lib.CliffordTrialChart.X) p
```

- import: `import Submission.Obl.Clifford__trialTimeJets`
- commit: `14dfbd8675a8`

## o090 `Submission.Clifford.gaussianDriveEnergy`

```lean
-- imports: Submission.Lib.CliffordStripDrive
∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference 1 a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves 1 f t A → Submission.Lib.CliffordStripDrive.TrivialKernel 1 f t A ∧ ∀ V : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized 1 f t A V 1 → Submission.Lib.CliffordStripDrive.mass V ≤ 1/(10:ℝ)^30
```

- import: `import Submission.Obl.Clifford__gaussianDriveEnergy`
- commit: `fabdfc27b057`

## o257 `Submission.Clifford.gaussianTipAmplitudeLower`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordStripContact, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport, Submission.Lib.CliffordTipModel
∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference 1 a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves 1 f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized 1 f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ 7/10^36*d^2 → Submission.Lib.CliffordStripDrive.Slow U → (∀ y ∈ Submission.Lib.CliffordStripTrials.domain, ‖U y‖ ≤ 3.53e-8) → (∀ y ∈ Submission.Lib.CliffordStripMass.inside 0.004 0.058, ‖U y‖ ≤ 4.3e-9) → (∀ y : ℝ × ℝ, 0.0142 ≤ |y.2| → |y.2|+0.00033 ≤ y.1 → y.1 ≤ 0.944 → ‖iteratedFDeriv ℝ 1 U y‖ ≤ 4.85e-7) → (∀ y : ℝ × ℝ, 0.1103 ≤ |y.2| → |y.2|+0.00042 ≤ y.1 → y.1 ≤ 0.944 → ‖iteratedFDeriv ℝ 2 U y‖ ≤ 0.00494) → ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 0 < x.1 → x.1 ≤ 1/32 → Submission.Lib.CliffordStripDrive.allowance 3 / 2 ≤ ‖iteratedFDeriv ℝ (3+1) (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → (∃ (v : Fin 3 → ℝ × ℝ) (e : ℝ), (∀ i, Submission.Lib.CliffordStripContact.Corner (v i)) ∧ |e| = 1 ∧ Submission.Lib.CliffordStripContact.test U v e x = Submission.Lib.CliffordStripDrive.allowance 3 / 2 ∧ IsMaxOn (Submission.Lib.CliffordStripContact.test U v e) Submission.Lib.CliffordStripTrials.domain x ∧ Submission.Lib.CliffordStripContact.operator 0 f t A (Submission.Lib.CliffordStripContact.test U v e) x ≤ 0 ∧ Submission.Lib.CliffordStripDrive.allowance 3 / 2 ≤ Submission.Lib.CliffordStripContact.test (Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordSupport.Quadratic.T U)) v e x) → Submission.Lib.CliffordStripMass.Peak U 3 x → (fun (H : ℝ → ℝ → ℝ → ℝ → ℝ) (T : ℝ → ℝ → ℝ) (level : ℕ → ℝ → (ℝ → ℝ) → Prop) => level 2 0.111 (fun r => (r*Real.sqrt r/0.000178*H 14 17 110 r)) ∧ level 3 0.099 (fun r => ((r*Real.sqrt r/0.000178*H 14 17 110 r)*H 21 42 180 r)*T 0.099 r)) (fun (l m h r : ℝ) => r*(r+0.013)*(0.111-r)^2/((l*(r+0.013)+m*r)*(0.111-r)^2+h*r^2*(r+0.013))) (fun (b r : ℝ) => ((b-r)/(b-r/2))^2) (fun (n : ℕ) (R : ℝ) (w : ℝ → ℝ) => ∀ i j : ℕ, i+j = n → ∀ p ∈ Submission.Lib.CliffordStripTrials.domain, 0 < p.1 → p.1 < R → w p.1 * |Submission.Lib.CliffordAngular.Angular.dt^[j] (Submission.Lib.CliffordAngular.Angular.dr^[i] (A - Submission.Lib.CliffordTipModel.model)) p| ≤ 1)
```

- import: `import Submission.Obl.Clifford__gaussianTipAmplitudeLower`
- commit: `2952d42f4ca0`

## o258 `Submission.Clifford.gaussianTipAmplitudeHigher`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordStripContact, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport, Submission.Lib.CliffordTipModel
∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference 1 a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves 1 f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized 1 f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ 7/10^36*d^2 → Submission.Lib.CliffordStripDrive.Slow U → (∀ y ∈ Submission.Lib.CliffordStripTrials.domain, ‖U y‖ ≤ 3.53e-8) → (∀ y ∈ Submission.Lib.CliffordStripMass.inside 0.004 0.058, ‖U y‖ ≤ 4.3e-9) → (∀ y : ℝ × ℝ, 0.0142 ≤ |y.2| → |y.2|+0.00033 ≤ y.1 → y.1 ≤ 0.944 → ‖iteratedFDeriv ℝ 1 U y‖ ≤ 4.85e-7) → (∀ y : ℝ × ℝ, 0.1103 ≤ |y.2| → |y.2|+0.00042 ≤ y.1 → y.1 ≤ 0.944 → ‖iteratedFDeriv ℝ 2 U y‖ ≤ 0.00494) → ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 0 < x.1 → x.1 ≤ 1/32 → Submission.Lib.CliffordStripDrive.allowance 3 / 2 ≤ ‖iteratedFDeriv ℝ (3+1) (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → (∃ (v : Fin 3 → ℝ × ℝ) (e : ℝ), (∀ i, Submission.Lib.CliffordStripContact.Corner (v i)) ∧ |e| = 1 ∧ Submission.Lib.CliffordStripContact.test U v e x = Submission.Lib.CliffordStripDrive.allowance 3 / 2 ∧ IsMaxOn (Submission.Lib.CliffordStripContact.test U v e) Submission.Lib.CliffordStripTrials.domain x ∧ Submission.Lib.CliffordStripContact.operator 0 f t A (Submission.Lib.CliffordStripContact.test U v e) x ≤ 0 ∧ Submission.Lib.CliffordStripDrive.allowance 3 / 2 ≤ Submission.Lib.CliffordStripContact.test (Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordSupport.Quadratic.T U)) v e x) → Submission.Lib.CliffordStripMass.Peak U 3 x → (fun (H : ℝ → ℝ → ℝ → ℝ → ℝ) (T : ℝ → ℝ → ℝ) (level : ℕ → ℝ → (ℝ → ℝ) → Prop) => level 2 0.111 (fun r => (r*Real.sqrt r/0.000178*H 14 17 110 r)) → level 3 0.099 (fun r => ((r*Real.sqrt r/0.000178*H 14 17 110 r)*H 21 42 180 r)*T 0.099 r) → level 3 0.081 (fun r => (((r*Real.sqrt r/0.000178*H 14 17 110 r)*H 21 42 180 r+((0.111-r)/0.111)^4/1.01e9)/2)*T 0.099 r) ∧ level 4 0.081 (fun r => (((r*Real.sqrt r/0.000178*H 14 17 110 r)*H 21 42 180 r+((0.111-r)/0.111)^4/1.01e9)/2)*H 30 75 300 r*(T 0.099 r*T 0.091 r)) ∧ level 5 0.081 (fun r => (((r*Real.sqrt r/0.000178*H 14 17 110 r)*H 21 42 180 r+((0.111-r)/0.111)^4/1.01e9)/2)*H 30 75 300 r*H 40 115 450 r*(T 0.099 r*T 0.091 r*T 0.081 r))) (fun (l m h r : ℝ) => r*(r+0.013)*(0.111-r)^2/((l*(r+0.013)+m*r)*(0.111-r)^2+h*r^2*(r+0.013))) (fun (b r : ℝ) => ((b-r)/(b-r/2))^2) (fun (n : ℕ) (R : ℝ) (w : ℝ → ℝ) => ∀ i j : ℕ, i+j = n → ∀ p ∈ Submission.Lib.CliffordStripTrials.domain, 0 < p.1 → p.1 < R → w p.1 * |Submission.Lib.CliffordAngular.Angular.dt^[j] (Submission.Lib.CliffordAngular.Angular.dr^[i] (A - Submission.Lib.CliffordTipModel.model)) p| ≤ 1)
```

- import: `import Submission.Obl.Clifford__gaussianTipAmplitudeHigher`
- commit: `16539d3748f2`

## o128 `Submission.Clifford.gaussianPeakMiddle`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordStripContact, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference 1 a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves 1 f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized 1 f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ 7/10^36*d^2 → Submission.Lib.CliffordStripDrive.Slow U → (∀ y ∈ Submission.Lib.CliffordStripTrials.domain, ‖U y‖ ≤ 3.53e-8) → (∀ y ∈ Submission.Lib.CliffordStripMass.inside 0.004 0.058, ‖U y‖ ≤ 4.3e-9) → (∀ y : ℝ × ℝ, 0.0142 ≤ |y.2| → |y.2|+0.00033 ≤ y.1 → y.1 ≤ 0.944 → ‖iteratedFDeriv ℝ 1 U y‖ ≤ 4.85e-7) → (∀ y : ℝ × ℝ, 0.1103 ≤ |y.2| → |y.2|+0.00042 ≤ y.1 → y.1 ≤ 0.944 → ‖iteratedFDeriv ℝ 2 U y‖ ≤ 0.00494) → ∀ j ∈ Set.Icc (1:ℕ) 3, ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 1/32 < x.1 → x.1 ≤ 7/8 → 4*|x.2| ≤ 3*x.1 → Submission.Lib.CliffordStripDrive.allowance j / 2 ≤ ‖iteratedFDeriv ℝ (j+1) (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → (∃ (v : Fin j → ℝ × ℝ) (e : ℝ), (∀ i, Submission.Lib.CliffordStripContact.Corner (v i)) ∧ |e| = 1 ∧ Submission.Lib.CliffordStripContact.test U v e x = Submission.Lib.CliffordStripDrive.allowance j / 2 ∧ IsMaxOn (Submission.Lib.CliffordStripContact.test U v e) Submission.Lib.CliffordStripTrials.domain x ∧ Submission.Lib.CliffordStripContact.operator 0 f t A (Submission.Lib.CliffordStripContact.test U v e) x ≤ 0 ∧ Submission.Lib.CliffordStripDrive.allowance j / 2 ≤ Submission.Lib.CliffordStripContact.test (Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordSupport.Quadratic.T U)) v e x) → ¬ Submission.Lib.CliffordStripMass.Peak U j x
```

- import: `import Submission.Obl.Clifford__gaussianPeakMiddle`
- commit: `ada68bcaf269`

## o129 `Submission.Clifford.gaussianPeakSide`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordSideJets, Submission.Lib.CliffordStripContact, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference 1 a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves 1 f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized 1 f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ 7/10^36*d^2 → Submission.Lib.CliffordStripDrive.Slow U → (∀ y ∈ Submission.Lib.CliffordStripTrials.domain, ‖U y‖ ≤ 3.53e-8) → (∀ y ∈ Submission.Lib.CliffordStripMass.inside 0.004 0.058, ‖U y‖ ≤ 4.3e-9) → (∀ y : ℝ × ℝ, 0.0142 ≤ |y.2| → |y.2|+0.00033 ≤ y.1 → y.1 ≤ 0.944 → ‖iteratedFDeriv ℝ 1 U y‖ ≤ 4.85e-7) → (∀ y : ℝ × ℝ, 0.1103 ≤ |y.2| → |y.2|+0.00042 ≤ y.1 → y.1 ≤ 0.944 → ‖iteratedFDeriv ℝ 2 U y‖ ≤ 0.00494) → ∀ j ∈ Set.Icc (1:ℕ) 3, ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 1/32 < x.1 → x.1 ≤ 7/8 → 3*x.1 < 4*|x.2| → j ≠ 1 → (j = 2 → x.1 < |x.2| + 0.0004) → |x.2| * (Submission.Lib.CliffordStripDrive.allowance j / 2) / 3 ≤ ‖iteratedFDeriv ℝ j (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → (∃ (v : Fin j → ℝ × ℝ) (e : ℝ), (∀ i, Submission.Lib.CliffordStripContact.Corner (v i)) ∧ |e| = 1 ∧ Submission.Lib.CliffordStripContact.test U v e x = Submission.Lib.CliffordStripDrive.allowance j / 2 ∧ IsMaxOn (Submission.Lib.CliffordStripContact.test U v e) Submission.Lib.CliffordStripTrials.domain x ∧ Submission.Lib.CliffordStripContact.operator 0 f t A (Submission.Lib.CliffordStripContact.test U v e) x ≤ 0 ∧ Submission.Lib.CliffordStripDrive.allowance j / 2 ≤ Submission.Lib.CliffordStripContact.test (Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordSupport.Quadratic.T U)) v e x) → (∀ s : ℝ, s = 1 ∨ s = -1 → s*x.2 = |x.2| → Submission.Lib.CliffordSideJets.Tangential s U j x ∨ Submission.Lib.CliffordSideJets.Normal s U j x) → ¬ Submission.Lib.CliffordStripMass.Peak U j x
```

- import: `import Submission.Obl.Clifford__gaussianPeakSide`
- commit: `c04d41d649d4`

## o130 `Submission.Clifford.gaussianPeakRimAxis`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordRayRecovery, Submission.Lib.CliffordStripContact, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference 1 a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves 1 f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized 1 f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ 7/10^36*d^2 → Submission.Lib.CliffordStripDrive.Slow U → (∀ y ∈ Submission.Lib.CliffordStripTrials.domain, ‖U y‖ ≤ 3.53e-8) → (∀ y ∈ Submission.Lib.CliffordStripMass.inside 0.004 0.058, ‖U y‖ ≤ 4.3e-9) → (∀ y : ℝ × ℝ, 0.0142 ≤ |y.2| → |y.2|+0.00033 ≤ y.1 → y.1 ≤ 0.944 → ‖iteratedFDeriv ℝ 1 U y‖ ≤ 4.85e-7) → (∀ y : ℝ × ℝ, 0.1103 ≤ |y.2| → |y.2|+0.00042 ≤ y.1 → y.1 ≤ 0.944 → ‖iteratedFDeriv ℝ 2 U y‖ ≤ 0.00494) → ∀ j ∈ Set.Icc (1:ℕ) 3, ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 7/8 < x.1 → 4*|x.2| ≤ x.1 → Submission.Lib.CliffordStripDrive.allowance j / 2 ≤ ‖iteratedFDeriv ℝ (j+1) (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → (∃ (v : Fin j → ℝ × ℝ) (e : ℝ), (∀ i, Submission.Lib.CliffordStripContact.Corner (v i)) ∧ |e| = 1 ∧ Submission.Lib.CliffordStripContact.test U v e x = Submission.Lib.CliffordStripDrive.allowance j / 2 ∧ IsMaxOn (Submission.Lib.CliffordStripContact.test U v e) Submission.Lib.CliffordStripTrials.domain x ∧ Submission.Lib.CliffordStripContact.operator 0 f t A (Submission.Lib.CliffordStripContact.test U v e) x ≤ 0 ∧ Submission.Lib.CliffordStripDrive.allowance j / 2 ≤ Submission.Lib.CliffordStripContact.test (Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordSupport.Quadratic.T U)) v e x) → (∃ a₁ ∈ Set.Icc x.1 1, ∃ a₂ ∈ Set.Icc x.1 1, ∃ a₃ ∈ Set.Icc x.1 1, ∀ B < Submission.Lib.CliffordStripDrive.allowance j / 2, ∀ W ∈ nhds (x.2/x.1,a₁,a₂,a₃), ∃ s ∈ W ∩ Submission.Lib.CliffordRayRecovery.interiorSamples, B < Submission.Lib.CliffordRayRecovery.pureCost j U x + Submission.Lib.CliffordRayRecovery.cost j (Submission.Lib.CliffordRayRecovery.forcing 0 f t A U d) s) → ¬ Submission.Lib.CliffordStripMass.Peak U j x
```

- import: `import Submission.Obl.Clifford__gaussianPeakRimAxis`
- commit: `6141e5e2aea8`

## o131 `Submission.Clifford.gaussianPeakRimBand`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordRayRecovery, Submission.Lib.CliffordStripContact, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference 1 a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves 1 f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized 1 f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ 7/10^36*d^2 → Submission.Lib.CliffordStripDrive.Slow U → (∀ y ∈ Submission.Lib.CliffordStripTrials.domain, ‖U y‖ ≤ 3.53e-8) → (∀ y ∈ Submission.Lib.CliffordStripMass.inside 0.004 0.058, ‖U y‖ ≤ 4.3e-9) → (∀ y : ℝ × ℝ, 0.0142 ≤ |y.2| → |y.2|+0.00033 ≤ y.1 → y.1 ≤ 0.944 → ‖iteratedFDeriv ℝ 1 U y‖ ≤ 4.85e-7) → (∀ y : ℝ × ℝ, 0.1103 ≤ |y.2| → |y.2|+0.00042 ≤ y.1 → y.1 ≤ 0.944 → ‖iteratedFDeriv ℝ 2 U y‖ ≤ 0.00494) → ∀ j ∈ Set.Icc (1:ℕ) 3, ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 7/8 < x.1 → x.1 < 4*|x.2| → 4*|x.2| ≤ 3*x.1 → |x.2| * (Submission.Lib.CliffordStripDrive.allowance j / 2) / 3 ≤ ‖iteratedFDeriv ℝ j (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → (∃ (v : Fin j → ℝ × ℝ) (e : ℝ), (∀ i, Submission.Lib.CliffordStripContact.Corner (v i)) ∧ |e| = 1 ∧ Submission.Lib.CliffordStripContact.test U v e x = Submission.Lib.CliffordStripDrive.allowance j / 2 ∧ IsMaxOn (Submission.Lib.CliffordStripContact.test U v e) Submission.Lib.CliffordStripTrials.domain x ∧ Submission.Lib.CliffordStripContact.operator 0 f t A (Submission.Lib.CliffordStripContact.test U v e) x ≤ 0 ∧ Submission.Lib.CliffordStripDrive.allowance j / 2 ≤ Submission.Lib.CliffordStripContact.test (Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordSupport.Quadratic.T U)) v e x) → (∃ a₁ ∈ Set.Icc x.1 1, ∃ a₂ ∈ Set.Icc x.1 1, ∃ a₃ ∈ Set.Icc x.1 1, ∀ B < Submission.Lib.CliffordStripDrive.allowance j / 2, ∀ W ∈ nhds (x.2/x.1,a₁,a₂,a₃), ∃ s ∈ W ∩ Submission.Lib.CliffordRayRecovery.interiorSamples, B < Submission.Lib.CliffordRayRecovery.pureCost j U x + Submission.Lib.CliffordRayRecovery.cost j (Submission.Lib.CliffordRayRecovery.forcing 0 f t A U d) s) → ¬ Submission.Lib.CliffordStripMass.Peak U j x
```

- import: `import Submission.Obl.Clifford__gaussianPeakRimBand`
- commit: `4b67eac4340c`

## o132 `Submission.Clifford.gaussianPeakRimCorner`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordRayRecovery, Submission.Lib.CliffordStripContact, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference 1 a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves 1 f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized 1 f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ 7/10^36*d^2 → Submission.Lib.CliffordStripDrive.Slow U → (∀ y ∈ Submission.Lib.CliffordStripTrials.domain, ‖U y‖ ≤ 3.53e-8) → (∀ y ∈ Submission.Lib.CliffordStripMass.inside 0.004 0.058, ‖U y‖ ≤ 4.3e-9) → (∀ y : ℝ × ℝ, 0.0142 ≤ |y.2| → |y.2|+0.00033 ≤ y.1 → y.1 ≤ 0.944 → ‖iteratedFDeriv ℝ 1 U y‖ ≤ 4.85e-7) → (∀ y : ℝ × ℝ, 0.1103 ≤ |y.2| → |y.2|+0.00042 ≤ y.1 → y.1 ≤ 0.944 → ‖iteratedFDeriv ℝ 2 U y‖ ≤ 0.00494) → ∀ j ∈ Set.Icc (1:ℕ) 3, ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 7/8 < x.1 → 3*x.1 < 4*|x.2| → |x.2| * (Submission.Lib.CliffordStripDrive.allowance j / 2) / 3 ≤ ‖iteratedFDeriv ℝ j (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → (∃ (v : Fin j → ℝ × ℝ) (e : ℝ), (∀ i, Submission.Lib.CliffordStripContact.Corner (v i)) ∧ |e| = 1 ∧ Submission.Lib.CliffordStripContact.test U v e x = Submission.Lib.CliffordStripDrive.allowance j / 2 ∧ IsMaxOn (Submission.Lib.CliffordStripContact.test U v e) Submission.Lib.CliffordStripTrials.domain x ∧ Submission.Lib.CliffordStripContact.operator 0 f t A (Submission.Lib.CliffordStripContact.test U v e) x ≤ 0 ∧ Submission.Lib.CliffordStripDrive.allowance j / 2 ≤ Submission.Lib.CliffordStripContact.test (Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordSupport.Quadratic.T U)) v e x) → (∃ a₁ ∈ Set.Icc x.1 1, ∃ a₂ ∈ Set.Icc x.1 1, ∃ a₃ ∈ Set.Icc x.1 1, ∀ B < Submission.Lib.CliffordStripDrive.allowance j / 2, ∀ W ∈ nhds (x.2/x.1,a₁,a₂,a₃), ∃ s ∈ W ∩ Submission.Lib.CliffordRayRecovery.interiorSamples, B < Submission.Lib.CliffordRayRecovery.pureCost j U x + Submission.Lib.CliffordRayRecovery.cost j (Submission.Lib.CliffordRayRecovery.forcing 0 f t A U d) s) → ¬ Submission.Lib.CliffordStripMass.Peak U j x
```

- import: `import Submission.Obl.Clifford__gaussianPeakRimCorner`
- commit: `ab9b610894cd`

## o092 `Submission.Clifford.gaussianDriveStep`

```lean
-- imports: Submission.Lib.CliffordStripDrive
∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference 1 a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves 1 f t A → Submission.Lib.CliffordStripDrive.TrivialKernel 1 f t A → ∃ V : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized 1 f t A V 1 ∧ ∃ s : ℝ, 0 < s ∧ s ≤ t ∧ ∃ B : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude B ∧ Submission.Lib.CliffordStripDrive.Solves 1 f (t-s) B ∧ Submission.Lib.CliffordStripDrive.Remainder A V B s
```

- import: `import Submission.Obl.Clifford__gaussianDriveStep`
- commit: `cc56bfb728de`

## o093 `Submission.Clifford.gaussianDriveClosed`

```lean
-- imports: Submission.Lib.CliffordStripDrive
∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference 1 a f → IsClosed (Submission.Lib.CliffordStripDrive.reachable 1 a f)
```

- import: `import Submission.Obl.Clifford__gaussianDriveClosed`
- commit: `116c5bddedc3`

## o064 `Submission.Clifford.gaussianCoreRegularity`

```lean
-- imports: Submission.Lib.CliffordStripTrials
∀ c M : ℝ, 0 < c → 0 < M → ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripTrials.Low c M 0 A → ∀ ρ : ℝ, ρ < 1 → ∃ B : ℝ × ℝ → ℝ, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) B ∧ ∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ ρ → B p = A p
```

- import: `import Submission.Obl.Clifford__gaussianCoreRegularity`
- commit: `06852ee02764`

## o065 `Submission.Clifford.gaussianRimRegularity`

```lean
-- imports: Submission.Lib.CliffordStripTrials
∀ c M : ℝ, 0 < c → 0 < M → ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripTrials.Low c M 0 A → ∃ ρ : ℝ, ρ < 1 ∧ ∃ B : ℝ × ℝ → ℝ, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) B ∧ ∀ p ∈ Submission.Lib.CliffordStripTrials.domain, ρ ≤ p.1 → B p = A p
```

- import: `import Submission.Obl.Clifford__gaussianRimRegularity`
- commit: `0aa08ed85e5c`

## o040 `Submission.Clifford.triangleNegativePlane`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordTriangle, Submission.Lib.CliffordWindow
∀ A : Submission.Lib.CliffordAngular.Angular.Function2, Submission.Lib.CliffordTriangle.Triangle.Data A → Submission.Lib.CliffordTriangle.Triangle.Equation 0 A → (∃ r z : ℝ, 0 < r ∧ r < 1 ∧ 0 < z ∧ z < 1 ∧ Submission.Lib.CliffordAngular.Angular.dr (Submission.Lib.CliffordTriangle.Triangle.shape A) (r,z) < 0) → ∃ trial : (Fin 2 → ℝ) →ₗ[ℝ] Submission.Lib.CliffordAngular.Angular.Function2, (∀ e, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (trial e) ∧ (∀ r z : ℝ, trial e (r,-z) = trial e (r,z))) ∧ ∀ e, e ≠ 0 → Submission.Lib.CliffordWindow.energy A (trial e) < 0
```

- import: `import Submission.Obl.Clifford__triangleNegativePlane`
- commit: `1f03212a3eb8`

## o041 `Submission.Clifford.triangleKernelEnergy`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordTriangle, Submission.Lib.CliffordWindow
∀ A : Submission.Lib.CliffordAngular.Angular.Function2, Submission.Lib.CliffordTriangle.Triangle.Data A → Submission.Lib.CliffordTriangle.Triangle.Equation 0 A → ∀ D : Submission.Lib.CliffordAngular.Angular.Function2, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) D → (∀ r z : ℝ, D (r,-z) = -D (r,z)) → (∀ z : ℝ, D (0,z) = 0) → (∀ r z : ℝ, 0 < r → r ≤ 1 → |z| ≤ 1 → deriv (Submission.Lib.CliffordTriangle.Triangle.fixedOp 0 A D r z) 0 = 0) → ∃ F : Submission.Lib.CliffordAngular.Angular.Function2, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) F ∧ (∀ r z : ℝ, F (r,-z) = F (r,z)) ∧ (∀ Y : Submission.Lib.CliffordAngular.Angular.Function2, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) Y → (∀ r z : ℝ, Y (r,-z) = Y (r,z)) → Submission.Lib.CliffordWindow.energy A (F + Y) = Submission.Lib.CliffordWindow.energy A Y) ∧ ((∀ x ∈ Submission.Lib.CliffordWindow.strip, F x = 0) → ∀ r z : ℝ, 0 < r → r ≤ 1 → |z| ≤ 1 → D (r,z) = 0)
```

- import: `import Submission.Obl.Clifford__triangleKernelEnergy`
- commit: `799119d63560`

## o042 `Submission.Clifford.triangleConstrainedEnergy`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordTriangle, Submission.Lib.CliffordWindow
∀ A : Submission.Lib.CliffordAngular.Angular.Function2, Submission.Lib.CliffordTriangle.Triangle.Data A → Submission.Lib.CliffordWindow.Window A → ∃ obs : Submission.Lib.CliffordAngular.Angular.Function2 →ₗ[ℝ] (Fin 2 → ℝ), ∀ F : Submission.Lib.CliffordAngular.Angular.Function2, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) F → (∀ r z : ℝ, F (r,-z) = F (r,z)) → obs F = 0 → Submission.Lib.CliffordWindow.energy A F ≤ 0 → Submission.Lib.CliffordWindow.energy A F = 0 ∧ ∀ x ∈ Submission.Lib.CliffordWindow.strip, F x = 0
```

- import: `import Submission.Obl.Clifford__triangleConstrainedEnergy`
- commit: `825c0b8eb571`

## o071 `Submission.Clifford.triangleSliceInner`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordEnergy, Submission.Lib.CliffordSlice, Submission.Lib.CliffordTriangle, Submission.Lib.CliffordWindow
∀ A : Submission.Lib.CliffordAngular.Angular.Function2, Submission.Lib.CliffordTriangle.Triangle.Data A → Submission.Lib.CliffordWindow.Window A → Submission.Lib.CliffordSlice.Certificate A 0 (79/200)
```

- import: `import Submission.Obl.Clifford__triangleSliceInner`
- commit: `69b93d88d93c`

## o072 `Submission.Clifford.triangleSliceMiddle`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordEnergy, Submission.Lib.CliffordSlice, Submission.Lib.CliffordTriangle, Submission.Lib.CliffordWindow
∀ A : Submission.Lib.CliffordAngular.Angular.Function2, Submission.Lib.CliffordTriangle.Triangle.Data A → Submission.Lib.CliffordWindow.Window A → Submission.Lib.CliffordSlice.Certificate A (79/200) (39/50)
```

- import: `import Submission.Obl.Clifford__triangleSliceMiddle`
- commit: `0a3852573e21`

## o073 `Submission.Clifford.triangleSliceOuter`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordEnergy, Submission.Lib.CliffordSlice, Submission.Lib.CliffordTriangle, Submission.Lib.CliffordWindow
∀ A : Submission.Lib.CliffordAngular.Angular.Function2, Submission.Lib.CliffordTriangle.Triangle.Data A → Submission.Lib.CliffordWindow.Window A → Submission.Lib.CliffordSlice.Certificate A (39/50) 1
```

- import: `import Submission.Obl.Clifford__triangleSliceOuter`
- commit: `37ac62cc3f0e`

## o023 `Submission.Clifford.angularPerturbation`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordPolynomial, Submission.Lib.CliffordProfile
∀ G : Submission.Lib.CliffordAngular.Angular.Function2, ((ContDiff ℝ ((⊤ : ENat) : WithTop ENat) G ∧ (∀ r t : ℝ, G (r,-t) = -G (r,t))) ∧ (0 < Submission.Lib.CliffordAngular.Angular.dt G (0,0) ∧ ∀ r t : ℝ, 0 < r → r ≤ 1 → |G (r,t)| ≤ r - t^2 → 0 < Submission.Lib.CliffordAngular.Angular.gram (Submission.Lib.CliffordAngular.Angular.dt G (r,t)) r t (G (r,t))) ∧ (∀ r t : ℝ, r ≤ 1 → |G (r,t)| ≤ r - t^2 → Submission.Lib.CliffordAngular.Angular.value 0 (Submission.Lib.CliffordAngular.Angular.jet G (r,t)) r t (G (r,t)) = 0)) → (∀ U : Submission.Lib.CliffordAngular.Angular.Function2, (ContDiff ℝ ((⊤ : ENat) : WithTop ENat) U ∧ (∀ r t : ℝ, U (r,-t) = -U (r,t))) → (∀ r t : ℝ, r ≤ 1 → |G (r,t)| ≤ r - t^2 → deriv (fun a : ℝ => Submission.Lib.CliffordAngular.Angular.value 0 (Submission.Lib.CliffordAngular.Angular.jet (G + a • U) (r,t)) r t ((G + a • U) (r,t))) 0 = 0) → ∀ r t : ℝ, r ≤ 1 → |G (r,t)| ≤ r - t^2 → U (r,t) = 0) → ∃ A : ℕ → Submission.Lib.CliffordAngular.Angular.Function2, (∀ k : ℕ, (ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (A k) ∧ (∀ r t : ℝ, (A k) (r,-t) = -(A k) (r,t)))) ∧ (∀ j : ℕ, j ≤ 1 → TendstoUniformlyOn (fun k => iteratedFDeriv ℝ j (A k)) (iteratedFDeriv ℝ j G) Filter.atTop {z : ℝ × ℝ | z.2^2 ≤ z.1 ∧ z.1 ≤ 2}) ∧ (∀ j : ℕ, j ≤ 3 → ∃ L : ℝ, ∀ k : ℕ, ∀ r t : ℝ, t^2 ≤ r → r ≤ 4 → ‖iteratedFDeriv ℝ j (A k) (r,t)‖ ≤ L) ∧ (∀ i j : ℕ, ∃ L : ℝ, ∀ k : ℕ, ∀ r t : ℝ, t^2 ≤ r → r ≤ 1 - Submission.Lib.CliffordPolynomial.error i → ‖iteratedFDeriv ℝ j (A k) (r,t)‖ ≤ L) ∧ (∀ᶠ k in Filter.atTop, (∀ r t : ℝ, r ≤ 1 → |(A k) (r,t)| ≤ r - t^2 → Submission.Lib.CliffordAngular.Angular.value (Submission.Lib.CliffordProfile.scale k) (Submission.Lib.CliffordAngular.Angular.jet (A k) (r,t)) r t ((A k) (r,t)) = 0))
```

- import: `import Submission.Obl.Clifford__angularPerturbation`
- commit: `87f3448debb8`

## o024 `Submission.Clifford.angularMargins`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordProfile
∀ (G : Submission.Lib.CliffordAngular.Angular.Function2) (A : ℕ → Submission.Lib.CliffordAngular.Angular.Function2), (ContDiff ℝ ((⊤ : ENat) : WithTop ENat) G ∧ (∀ r t : ℝ, G (r,-t) = -G (r,t))) → (0 < Submission.Lib.CliffordAngular.Angular.dt G (0,0) ∧ ∀ r t : ℝ, 0 < r → r ≤ 1 → |G (r,t)| ≤ r - t^2 → 0 < Submission.Lib.CliffordAngular.Angular.gram (Submission.Lib.CliffordAngular.Angular.dt G (r,t)) r t (G (r,t))) → (∀ r t : ℝ, r ≤ 1 → |G (r,t)| ≤ r - t^2 → Submission.Lib.CliffordAngular.Angular.value 0 (Submission.Lib.CliffordAngular.Angular.jet G (r,t)) r t (G (r,t)) = 0) → (∀ k : ℕ, (ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (A k) ∧ (∀ r t : ℝ, (A k) (r,-t) = -(A k) (r,t)))) → (∀ j : ℕ, j ≤ 1 → TendstoUniformlyOn (fun k => iteratedFDeriv ℝ j (A k)) (iteratedFDeriv ℝ j G) Filter.atTop {z : ℝ × ℝ | z.2^2 ≤ z.1 ∧ z.1 ≤ 2}) → (∀ j : ℕ, j ≤ 3 → ∃ L : ℝ, ∀ k : ℕ, ∀ r t : ℝ, t^2 ≤ r → r ≤ 4 → ‖iteratedFDeriv ℝ j (A k) (r,t)‖ ≤ L) → (∀ᶠ k in Filter.atTop, (∀ r t : ℝ, r ≤ 1 → |(A k) (r,t)| ≤ r - t^2 → Submission.Lib.CliffordAngular.Angular.value (Submission.Lib.CliffordProfile.scale k) (Submission.Lib.CliffordAngular.Angular.jet (A k) (r,t)) r t ((A k) (r,t)) = 0)) → ∃ δ M : ℝ, 0 < δ ∧ 1 ≤ M ∧ ((∃ r t : ℝ, δ ≤ 1 - r ∧ δ ≤ |t| ∧ |G (r,t)| < r - t^2) ∧ (∀ z ∈ Submission.Lib.CliffordAngular.Angular.region, Submission.Lib.CliffordAngular.Angular.check δ M 0 0 G z) ∧ (∀ᶠ k in Filter.atTop, (∃ r t : ℝ, δ ≤ 1 - r ∧ δ ≤ |t| ∧ |A k (r,t)| < r - t^2) ∧ ∀ z ∈ Submission.Lib.CliffordAngular.Angular.region, Submission.Lib.CliffordAngular.Angular.check δ M 0 (Submission.Lib.CliffordProfile.scale k) (A k) z))
```

- import: `import Submission.Obl.Clifford__angularMargins`
- commit: `e64aa9e0844a`

## o025 `Submission.Clifford.angularJetApproximation`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordPolynomial
(∀ F : Submission.Lib.CliffordAngular.Angular.Function2, (ContDiff ℝ ((⊤ : ENat) : WithTop ENat) F ∧ (∀ r t : ℝ, F (r,-t) = -F (r,t))) → ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∃ P : Submission.Lib.CliffordAngular.Angular.Function2, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) P ∧ (∃ d, Submission.Lib.CliffordPolynomial.SignedPoly d (Submission.Lib.CliffordAngular.Angular.surface P)) ∧ ∀ j : ℕ, j ≤ n → ∀ z ∈ (Set.Icc ((0, -2) : ℝ × ℝ) (4, 2)), ‖iteratedFDeriv ℝ j P z - iteratedFDeriv ℝ j F z‖ ≤ ε)
```

- import: `import Submission.Obl.Clifford__angularJetApproximation`
- commit: `ab2998962ecb`

## o026 `Submission.Clifford.angularTestArrays`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordCollocation, Submission.Lib.CliffordPolynomial, Submission.Lib.CliffordProfile
(∀ F : Submission.Lib.CliffordAngular.Angular.Function2, (ContDiff ℝ ((⊤ : ENat) : WithTop ENat) F ∧ (∀ r t : ℝ, F (r,-t) = -F (r,t))) → ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∃ P : Submission.Lib.CliffordAngular.Angular.Function2, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) P ∧ (∃ d, Submission.Lib.CliffordPolynomial.SignedPoly d (Submission.Lib.CliffordAngular.Angular.surface P)) ∧ ∀ j : ℕ, j ≤ n → ∀ z ∈ (Set.Icc ((0, -2) : ℝ × ℝ) (4, 2)), ‖iteratedFDeriv ℝ j P z - iteratedFDeriv ℝ j F z‖ ≤ ε) → ∀ (G : Submission.Lib.CliffordAngular.Angular.Function2) (A : ℕ → Submission.Lib.CliffordAngular.Angular.Function2) (δ M : ℝ), (ContDiff ℝ ((⊤ : ENat) : WithTop ENat) G ∧ (∀ r t : ℝ, G (r,-t) = -G (r,t))) → (∀ k : ℕ, (ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (A k) ∧ (∀ r t : ℝ, (A k) (r,-t) = -(A k) (r,t)))) → (∀ j : ℕ, j ≤ 1 → TendstoUniformlyOn (fun k => iteratedFDeriv ℝ j (A k)) (iteratedFDeriv ℝ j G) Filter.atTop {z : ℝ × ℝ | z.2^2 ≤ z.1 ∧ z.1 ≤ 2}) → (∀ j : ℕ, j ≤ 3 → ∃ L : ℝ, ∀ k : ℕ, ∀ r t : ℝ, t^2 ≤ r → r ≤ 4 → ‖iteratedFDeriv ℝ j (A k) (r,t)‖ ≤ L) → (∀ i j : ℕ, ∃ L : ℝ, ∀ k : ℕ, ∀ r t : ℝ, t^2 ≤ r → r ≤ 1 - Submission.Lib.CliffordPolynomial.error i → ‖iteratedFDeriv ℝ j (A k) (r,t)‖ ≤ L) → 0 < δ → 1 ≤ M → ((∃ r t : ℝ, δ ≤ 1 - r ∧ δ ≤ |t| ∧ |G (r,t)| < r - t^2) ∧ (∀ z ∈ Submission.Lib.CliffordAngular.Angular.region, Submission.Lib.CliffordAngular.Angular.check δ M 0 0 G z) ∧ (∀ᶠ k in Filter.atTop, (∃ r t : ℝ, δ ≤ 1 - r ∧ δ ≤ |t| ∧ |A k (r,t)| < r - t^2) ∧ ∀ z ∈ Submission.Lib.CliffordAngular.Angular.region, Submission.Lib.CliffordAngular.Angular.check δ M 0 (Submission.Lib.CliffordProfile.scale k) (A k) z)) → ∃ (N : ℕ) (b : Submission.Lib.CliffordCollocation.Estimates) (K : ℝ), 0 ≤ K ∧ ∀ᶠ n in Filter.atTop, ∀ S : Finset (ℝ × ℝ), (S : Set (ℝ × ℝ)) ⊆ Submission.Lib.CliffordAngular.Angular.region → ∃ P : ℕ → Submission.Lib.CliffordAngular.Angular.Function2, Submission.Lib.CliffordCollocation.Control b N n (fun k => Submission.Lib.CliffordAngular.Angular.surface (P k)) ∧ ∀ k, N ≤ k → k ≤ n → ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (P k) ∧ Submission.Lib.CliffordAngular.Angular.witness δ (P k) ∧ ∀ z ∈ S, Submission.Lib.CliffordAngular.Angular.check δ (M + 1) (K * Submission.Lib.CliffordPolynomial.error n) (Submission.Lib.CliffordProfile.scale k) (P k) z
```

- import: `import Submission.Obl.Clifford__angularTestArrays`
- commit: `e99028ad8e64`

## o074 `Submission.Clifford.stripSmallPrescription`

```lean
-- imports: Submission.Lib.CliffordStripDrive
∀ᶠ k : ℕ in Filter.atTop, ∃ a f : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Reference k a f
```

- import: `import Submission.Obl.Clifford__stripSmallPrescription`
- commit: `dc2feaf57327`

## o106 `Submission.Clifford.trialRealBound`

```lean
-- imports: Submission.Lib.CliffordFixed, Submission.Lib.CliffordLaurent
(∀ s z : ℝ, 0 ≤ s → s ≤ 1 → |z| ≤ 1 → |z * Submission.Lib.CliffordLaurent.Candidate.polynomial s (z^2) (Submission.Lib.CliffordAngular.Angular.jet Submission.Lib.CliffordFixed.F (s,z^2))| ≤ 2/10^46)
```

- import: `import Submission.Obl.Clifford__trialRealBound`
- commit: `f7a6486cea9a`

## o107 `Submission.Clifford.trialGrowth`

```lean
-- imports: Submission.Lib.CliffordEllipse, Submission.Lib.CliffordFixed, Submission.Lib.CliffordJetTable, Submission.Lib.CliffordTrialChart
Submission.Lib.CliffordJetTable.Fits (Submission.Lib.CliffordTrialChart.pull Submission.Lib.CliffordFixed.U) ∧ (∃ G : ℂ × ℂ → ℂ, ContDiff ℂ ((⊤ : ENat) : WithTop ENat) G ∧ (∀ s y : ℝ, G ((s:ℂ),(y:ℂ)) = ((Submission.Lib.CliffordFixed.G (s,y) : ℝ) : ℂ)) ∧ ∀ p ∈ Submission.Lib.CliffordEllipse.Ellipse.tube (7/20), ‖G p‖ ≤ 10)
```

- import: `import Submission.Obl.Clifford__trialGrowth`
- commit: `d9873382eb07`

## o108 `Submission.Clifford.trialComplexBound`

```lean
-- imports: Submission.Lib.CliffordEllipse, Submission.Lib.CliffordFixed, Submission.Lib.CliffordJetTransport, Submission.Lib.CliffordLaurent, Submission.Lib.CliffordTrialChart
(∃ G : ℂ × ℂ → ℂ, ContDiff ℂ ((⊤ : ENat) : WithTop ENat) G ∧ (∀ s y : ℝ, G ((s:ℂ),(y:ℂ)) = ((Submission.Lib.CliffordFixed.G (s,y) : ℝ) : ℂ)) ∧ ∀ p ∈ Submission.Lib.CliffordEllipse.Ellipse.tube (7/20), ‖G p‖ ≤ 10) → ∃ L : ℝ, 3/100 ≤ L ∧ ∃ P : ℂ × ℂ → ℂ, (∀ p ∈ Submission.Lib.CliffordEllipse.Ellipse.tube L, ContDiffAt ℂ ((⊤ : ENat) : WithTop ENat) P p) ∧ (∀ p ∈ Submission.Lib.CliffordEllipse.Ellipse.tube L, ‖P p‖ ≤ 2/10^46 * Real.exp ((1700/3)*L)) ∧ (∀ s z : ℝ, 0 ≤ s → s ≤ 1 → |z| ≤ 1 → ‖P ((s:ℂ),((s*z:ℝ):ℂ))‖ = |z * Submission.Lib.CliffordLaurent.Candidate.polynomial s (z^2) (Submission.Lib.CliffordAngular.Angular.jet Submission.Lib.CliffordFixed.F (s,z^2))|) ∧ (∀ a : ℝ × ℝ → ℝ, Submission.Lib.CliffordTrialChart.Model Submission.Lib.CliffordFixed.U a → ∀ p ∈ interior Submission.Lib.CliffordJetTransport.band, Submission.Lib.CliffordEllipse.Ellipse.restrict P p = Submission.Lib.CliffordTrialChart.numerator a p)
```

- import: `import Submission.Obl.Clifford__trialComplexBound`
- commit: `9b5b5ecdc654`

## o109 `Submission.Clifford.trialHeight`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordEllipse, Submission.Lib.CliffordFixed, Submission.Lib.CliffordJetTable, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordThinTrial, Submission.Lib.CliffordTrialChart, Submission.Lib.CliffordTriangle
(Submission.Lib.CliffordJetTable.Fits (Submission.Lib.CliffordTrialChart.pull Submission.Lib.CliffordFixed.U) ∧ (∃ G : ℂ × ℂ → ℂ, ContDiff ℂ ((⊤ : ENat) : WithTop ENat) G ∧ (∀ s y : ℝ, G ((s:ℂ),(y:ℂ)) = ((Submission.Lib.CliffordFixed.G (s,y) : ℝ) : ℂ)) ∧ ∀ p ∈ Submission.Lib.CliffordEllipse.Ellipse.tube (7/20), ‖G p‖ ≤ 10)) → ∀ a : ℝ × ℝ → ℝ, Submission.Lib.CliffordTrialChart.Model Submission.Lib.CliffordFixed.U a → (∀ p ∈ Submission.Lib.CliffordThinTrial.collar, 1 + |Submission.Lib.CliffordAngular.Angular.dr (Submission.Lib.CliffordTriangle.Triangle.time a) p| ≤ 2 * Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordTriangle.Triangle.time a) p) ∧ (∀ p ∈ Submission.Lib.CliffordThinTrial.collar, ∀ j : ℕ, 1 ≤ j → j ≤ 8 → ‖iteratedFDeriv ℝ (j+1) (Submission.Lib.CliffordTriangle.Triangle.time a) p‖ ≤ 1000^j) ∧ Submission.Lib.CliffordStripDrive.Bound a (10^9-100)
```

- import: `import Submission.Obl.Clifford__trialHeight`
- commit: `45fe658b5730`

## o146 `Submission.Clifford.trialRealJets`

```lean
-- imports: Submission.Lib.CliffordFixed, Submission.Lib.CliffordJetTransport
∀ p ∈ Submission.Lib.CliffordJetTransport.band, ∀ j : ℕ, j ≤ 9 → ‖iteratedFDeriv ℝ j Submission.Lib.CliffordFixed.G p‖ ≤ (![3.2,5.5,90,1600,70000,3000000,1200000000,500000000000,200000000000000,120000000000000000] : Fin 10 → ℝ) (Fin.ofNat 10 j)
```

- import: `import Submission.Obl.Clifford__trialRealJets`
- commit: `a9e79df5d501`

## o147 `Submission.Clifford.trialChartBudget`

```lean
-- imports: Submission.Lib.CliffordHeightOrder, Submission.Lib.CliffordJetTransport
∀ p ∈ interior Submission.Lib.CliffordJetTransport.band, Submission.Lib.CliffordHeightOrder.Order.ChartBudget (fun j : ℕ => (![3.2,5.5,90,1600,70000,3000000,1200000000,500000000000,200000000000000,120000000000000000] : Fin 10 → ℝ) (Fin.ofNat 10 j)) p
```

- import: `import Submission.Obl.Clifford__trialChartBudget`
- commit: `b080e89200ca`

## o110 `Submission.Clifford.trialWeight`

```lean
-- imports: Submission.Lib.CliffordEllipse, Submission.Lib.CliffordFixed, Submission.Lib.CliffordJetTable, Submission.Lib.CliffordJetTransport, Submission.Lib.CliffordStripSeed, Submission.Lib.CliffordStripTrial, Submission.Lib.CliffordThinTrial, Submission.Lib.CliffordTrialChart
(Submission.Lib.CliffordJetTable.Fits (Submission.Lib.CliffordTrialChart.pull Submission.Lib.CliffordFixed.U) ∧ (∃ G : ℂ × ℂ → ℂ, ContDiff ℂ ((⊤ : ENat) : WithTop ENat) G ∧ (∀ s y : ℝ, G ((s:ℂ),(y:ℂ)) = ((Submission.Lib.CliffordFixed.G (s,y) : ℝ) : ℂ)) ∧ ∀ p ∈ Submission.Lib.CliffordEllipse.Ellipse.tube (7/20), ‖G p‖ ≤ 10)) → ∀ a : ℝ × ℝ → ℝ, Submission.Lib.CliffordTrialChart.Model Submission.Lib.CliffordFixed.U a → (∀ p ∈ Submission.Lib.CliffordThinTrial.collar, ContDiffAt ℝ ((⊤ : ENat) : WithTop ENat) (fun q => Submission.Lib.CliffordStripSeed.raw a (0,q)) p) ∧ (∀ p ∈ interior Submission.Lib.CliffordJetTransport.band, 0 < 1 + (Submission.Lib.CliffordTrialChart.X p).1 * a (Submission.Lib.CliffordTrialChart.X p)^2 ∧ ContDiffAt ℝ ((⊤ : ENat) : WithTop ENat) (Submission.Lib.CliffordTrialChart.weight a) p ∧ Submission.Lib.CliffordStripTrial.JBound 8 20 27000 (Submission.Lib.CliffordTrialChart.weight a) p)
```

- import: `import Submission.Obl.Clifford__trialWeight`
- commit: `b6f3f76655ba`

## o075 `Submission.Clifford.stripDrivenEnergy`

```lean
-- imports: Submission.Lib.CliffordStripDrive
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → Submission.Lib.CliffordStripDrive.TrivialKernel k f t A ∧ ∀ V : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A V 1 → Submission.Lib.CliffordStripDrive.mass V ≤ 1/(10:ℝ)^30
```

- import: `import Submission.Obl.Clifford__stripDrivenEnergy`
- commit: `74f00379d865`

## o094 `Submission.Clifford.stripPeakTip`

```lean
-- imports: Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^30 → Submission.Lib.CliffordStripDrive.Slow U → ∀ j ∈ Set.Icc (1:ℕ) 3, ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, x.1 ≤ 1/32 → (j = 1 → 7/100000 < x.1) → Submission.Lib.CliffordStripDrive.allowance j / 2 ≤ ‖iteratedFDeriv ℝ (j+1) (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → ¬ Submission.Lib.CliffordStripMass.Peak U j x
```

- import: `import Submission.Obl.Clifford__stripPeakTip`
- commit: `6a74a80c248e`

## o122 `Submission.Clifford.stripTipAmplitudeLow`

```lean
-- imports: Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, |A p| ≤ 8) → ∀ i ∈ Set.Icc (1:ℕ) 3, ∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/4 → 10 * (Nat.factorial i : ℝ) * (64 / (1 + 32 * p.1))^i < ‖iteratedFDeriv ℝ i A p‖ → 10 * (Nat.factorial i : ℝ) * (64 / (1 + 32 * p.1))^i < ‖iteratedFDeriv ℝ i a p‖ + (1-t) * Submission.Lib.CliffordStripDrive.allowance i → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^30 → Submission.Lib.CliffordStripDrive.Slow U → ∀ j ∈ Set.Icc (1:ℕ) 3, ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, x.1 ≤ 1/32 → (j = 1 → 7/100000 < x.1) → Submission.Lib.CliffordStripDrive.allowance j / 2 ≤ ‖iteratedFDeriv ℝ (j+1) (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → ¬ Submission.Lib.CliffordStripMass.Peak U j x
```

- import: `import Submission.Obl.Clifford__stripTipAmplitudeLow`
- commit: `00a64ad2ab63`

## o184 `Submission.Clifford.stripTipLowVertex`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordProfile, Submission.Lib.CliffordStripContact, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, |A p| ≤ 8) → ∀ i ∈ Set.Icc (1:ℕ) 3, ∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/4 → 10 * (Nat.factorial i : ℝ) * (64 / (1 + 32 * p.1))^i < ‖iteratedFDeriv ℝ i A p‖ → 10 * (Nat.factorial i : ℝ) * (64 / (1 + 32 * p.1))^i < ‖iteratedFDeriv ℝ i a p‖ + (1-t) * Submission.Lib.CliffordStripDrive.allowance i → ∀ y ∈ Submission.Lib.CliffordStripTrials.domain, y.1 < 1/2 → y.1 ≤ 1/100 → (15600000 < (1 + 32 * y.1)^3 * (1 - (2 * y.1)^10) * ‖iteratedFDeriv ℝ 3 A y‖ ∧ IsMaxOn (fun u : ℝ × ℝ => (1 + 32 * u.1)^3 * (1 - (2 * u.1)^10) * ‖iteratedFDeriv ℝ 3 A u‖) Submission.Lib.CliffordStripTrials.domain y ∧ ∃ (v : Fin 3 → ℝ × ℝ) (e : ℝ), (∀ n, Submission.Lib.CliffordStripContact.Corner (v n)) ∧ |e| = 1 ∧ Submission.Lib.CliffordStripContact.test A v e y = ‖iteratedFDeriv ℝ 3 A y‖ ∧ Submission.Lib.CliffordStripContact.operator (Submission.Lib.CliffordProfile.scale k) f t A (fun u : ℝ × ℝ => (1 + 32 * u.1)^3 * (1 - (2 * u.1)^10) * Submission.Lib.CliffordStripContact.test A v e u) y ≤ 0 ∧ ‖iteratedFDeriv ℝ 3 A y‖ ≤ Submission.Lib.CliffordStripContact.test (Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordSupport.Quadratic.T A)) v e y) → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^30 → Submission.Lib.CliffordStripDrive.Slow U → ∀ j ∈ Set.Icc (1:ℕ) 3, ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, x.1 ≤ 1/32 → (j = 1 → 7/100000 < x.1) → Submission.Lib.CliffordStripDrive.allowance j / 2 ≤ ‖iteratedFDeriv ℝ (j+1) (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → ¬ Submission.Lib.CliffordStripMass.Peak U j x
```

- import: `import Submission.Obl.Clifford__stripTipLowVertex`
- commit: `a2c283819803`

## o185 `Submission.Clifford.stripTipLowInterior`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordProfile, Submission.Lib.CliffordStripContact, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, |A p| ≤ 8) → ∀ i ∈ Set.Icc (1:ℕ) 3, ∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/4 → 10 * (Nat.factorial i : ℝ) * (64 / (1 + 32 * p.1))^i < ‖iteratedFDeriv ℝ i A p‖ → 10 * (Nat.factorial i : ℝ) * (64 / (1 + 32 * p.1))^i < ‖iteratedFDeriv ℝ i a p‖ + (1-t) * Submission.Lib.CliffordStripDrive.allowance i → ∀ y ∈ Submission.Lib.CliffordStripTrials.domain, y.1 < 1/2 → 1/100 < y.1 → 4 * |y.2| ≤ 3 * y.1 → (15600000 < (1 + 32 * y.1)^3 * (1 - (2 * y.1)^10) * ‖iteratedFDeriv ℝ 3 A y‖ ∧ IsMaxOn (fun u : ℝ × ℝ => (1 + 32 * u.1)^3 * (1 - (2 * u.1)^10) * ‖iteratedFDeriv ℝ 3 A u‖) Submission.Lib.CliffordStripTrials.domain y ∧ ∃ (v : Fin 3 → ℝ × ℝ) (e : ℝ), (∀ n, Submission.Lib.CliffordStripContact.Corner (v n)) ∧ |e| = 1 ∧ Submission.Lib.CliffordStripContact.test A v e y = ‖iteratedFDeriv ℝ 3 A y‖ ∧ Submission.Lib.CliffordStripContact.operator (Submission.Lib.CliffordProfile.scale k) f t A (fun u : ℝ × ℝ => (1 + 32 * u.1)^3 * (1 - (2 * u.1)^10) * Submission.Lib.CliffordStripContact.test A v e u) y ≤ 0 ∧ ‖iteratedFDeriv ℝ 3 A y‖ ≤ Submission.Lib.CliffordStripContact.test (Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordSupport.Quadratic.T A)) v e y) → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^30 → Submission.Lib.CliffordStripDrive.Slow U → ∀ j ∈ Set.Icc (1:ℕ) 3, ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, x.1 ≤ 1/32 → (j = 1 → 7/100000 < x.1) → Submission.Lib.CliffordStripDrive.allowance j / 2 ≤ ‖iteratedFDeriv ℝ (j+1) (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → ¬ Submission.Lib.CliffordStripMass.Peak U j x
```

- import: `import Submission.Obl.Clifford__stripTipLowInterior`
- commit: `2080cd7055ab`

## o186 `Submission.Clifford.stripTipLowSide`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordProfile, Submission.Lib.CliffordStripContact, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, |A p| ≤ 8) → ∀ i ∈ Set.Icc (1:ℕ) 3, ∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/4 → 10 * (Nat.factorial i : ℝ) * (64 / (1 + 32 * p.1))^i < ‖iteratedFDeriv ℝ i A p‖ → 10 * (Nat.factorial i : ℝ) * (64 / (1 + 32 * p.1))^i < ‖iteratedFDeriv ℝ i a p‖ + (1-t) * Submission.Lib.CliffordStripDrive.allowance i → ∀ y ∈ Submission.Lib.CliffordStripTrials.domain, y.1 < 1/2 → 1/100 < y.1 → 3 * y.1 < 4 * |y.2| → (15600000 < (1 + 32 * y.1)^3 * (1 - (2 * y.1)^10) * ‖iteratedFDeriv ℝ 3 A y‖ ∧ IsMaxOn (fun u : ℝ × ℝ => (1 + 32 * u.1)^3 * (1 - (2 * u.1)^10) * ‖iteratedFDeriv ℝ 3 A u‖) Submission.Lib.CliffordStripTrials.domain y ∧ ∃ (v : Fin 3 → ℝ × ℝ) (e : ℝ), (∀ n, Submission.Lib.CliffordStripContact.Corner (v n)) ∧ |e| = 1 ∧ Submission.Lib.CliffordStripContact.test A v e y = ‖iteratedFDeriv ℝ 3 A y‖ ∧ Submission.Lib.CliffordStripContact.operator (Submission.Lib.CliffordProfile.scale k) f t A (fun u : ℝ × ℝ => (1 + 32 * u.1)^3 * (1 - (2 * u.1)^10) * Submission.Lib.CliffordStripContact.test A v e u) y ≤ 0 ∧ ‖iteratedFDeriv ℝ 3 A y‖ ≤ Submission.Lib.CliffordStripContact.test (Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordSupport.Quadratic.T A)) v e y) → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^30 → Submission.Lib.CliffordStripDrive.Slow U → ∀ j ∈ Set.Icc (1:ℕ) 3, ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, x.1 ≤ 1/32 → (j = 1 → 7/100000 < x.1) → Submission.Lib.CliffordStripDrive.allowance j / 2 ≤ ‖iteratedFDeriv ℝ (j+1) (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → ¬ Submission.Lib.CliffordStripMass.Peak U j x
```

- import: `import Submission.Obl.Clifford__stripTipLowSide`
- commit: `9ffdaf76aa66`

## o123 `Submission.Clifford.stripTipAmplitudeHigh`

```lean
-- imports: Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, |A p| ≤ 8) → (∀ i ∈ Set.Icc (1:ℕ) 3, ∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/4 → ‖iteratedFDeriv ℝ i A p‖ ≤ 10 * (Nat.factorial i : ℝ) * (64 / (1 + 32 * p.1))^i) → ∀ i ∈ Set.Icc (4:ℕ) 6, ∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/8 → 10 * (Nat.factorial i : ℝ) * (64 / (1 + 32 * p.1))^i < ‖iteratedFDeriv ℝ i A p‖ → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^30 → Submission.Lib.CliffordStripDrive.Slow U → ∀ j ∈ Set.Icc (1:ℕ) 3, ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, x.1 ≤ 1/32 → (j = 1 → 7/100000 < x.1) → Submission.Lib.CliffordStripDrive.allowance j / 2 ≤ ‖iteratedFDeriv ℝ (j+1) (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → ¬ Submission.Lib.CliffordStripMass.Peak U j x
```

- import: `import Submission.Obl.Clifford__stripTipAmplitudeHigh`
- commit: `3297e52fc479`

## o187 `Submission.Clifford.stripTipContactFour`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordProfile, Submission.Lib.CliffordStripContact, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport, Submission.Lib.CliffordTaylorContact
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, |A p| ≤ 8) → (∀ i ∈ Set.Icc (1:ℕ) 3, ∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/4 → ‖iteratedFDeriv ℝ i A p‖ ≤ 10 * (Nat.factorial i : ℝ) * (64 / (1 + 32 * p.1))^i) → ∀ i ∈ Set.Icc (4:ℕ) 6, ∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/8 → 10 * (Nat.factorial i : ℝ) * (64 / (1 + 32 * p.1))^i < ‖iteratedFDeriv ℝ i A p‖ → ∀ w : ℕ → ℝ → ℝ, w = (fun m r => ((64/63) * (1 - (4*r)^6))^(2*(m-3)) * (1+32*r)^m / (10 * (Nat.factorial m : ℝ) * 64^m)) → ∀ y ∈ Submission.Lib.CliffordStripTrials.domain, y.1 < 1/4 → 1 < w 4 y.1 * ‖iteratedFDeriv ℝ 4 A y‖ → (∀ u ∈ Submission.Lib.CliffordStripTrials.domain, u.1 ≤ 1/4 → w 4 u.1 * ‖iteratedFDeriv ℝ 4 A u‖ ≤ w 4 y.1 * ‖iteratedFDeriv ℝ 4 A y‖) → ∀ (v : Fin 4 → ℝ × ℝ) (e : ℝ), (∀ l, Submission.Lib.CliffordStripContact.Corner (v l)) → |e| = 1 → Submission.Lib.CliffordStripContact.test A v e y = ‖iteratedFDeriv ℝ 4 A y‖ → Submission.Lib.CliffordTaylorContact.Signs (Submission.Lib.CliffordProfile.scale k) A (fun u => w 4 u.1 * Submission.Lib.CliffordStripContact.test A v e u) y → Submission.Lib.CliffordTaylorContact.Flat 8 k f t A y → ‖iteratedFDeriv ℝ 4 A y‖ ≤ Submission.Lib.CliffordStripContact.test (Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordSupport.Quadratic.T A)) v e y → |y.2| * ‖iteratedFDeriv ℝ 4 A y‖ ≤ ‖iteratedFDeriv ℝ 4 (Submission.Lib.CliffordSupport.Quadratic.T A) y‖ + (4 : ℝ) * ‖iteratedFDeriv ℝ (4-1) A y‖ → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^30 → Submission.Lib.CliffordStripDrive.Slow U → ∀ j ∈ Set.Icc (1:ℕ) 3, ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, x.1 ≤ 1/32 → (j = 1 → 7/100000 < x.1) → Submission.Lib.CliffordStripDrive.allowance j / 2 ≤ ‖iteratedFDeriv ℝ (j+1) (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → ¬ Submission.Lib.CliffordStripMass.Peak U j x
```

- import: `import Submission.Obl.Clifford__stripTipContactFour`
- commit: `9b06d5865625`

## o188 `Submission.Clifford.stripTipContactFive`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordProfile, Submission.Lib.CliffordStripContact, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport, Submission.Lib.CliffordTaylorContact
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, |A p| ≤ 8) → (∀ i ∈ Set.Icc (1:ℕ) 3, ∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/4 → ‖iteratedFDeriv ℝ i A p‖ ≤ 10 * (Nat.factorial i : ℝ) * (64 / (1 + 32 * p.1))^i) → ∀ i ∈ Set.Icc (5:ℕ) 6, ∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/8 → 10 * (Nat.factorial i : ℝ) * (64 / (1 + 32 * p.1))^i < ‖iteratedFDeriv ℝ i A p‖ → ∀ w : ℕ → ℝ → ℝ, w = (fun m r => ((64/63) * (1 - (4*r)^6))^(2*(m-3)) * (1+32*r)^m / (10 * (Nat.factorial m : ℝ) * 64^m)) → (∀ u ∈ Submission.Lib.CliffordStripTrials.domain, u.1 ≤ 1/4 → w 4 u.1 * ‖iteratedFDeriv ℝ 4 A u‖ ≤ 1) → ∀ y ∈ Submission.Lib.CliffordStripTrials.domain, y.1 < 1/4 → 1 < w 5 y.1 * ‖iteratedFDeriv ℝ 5 A y‖ → (∀ u ∈ Submission.Lib.CliffordStripTrials.domain, u.1 ≤ 1/4 → w 5 u.1 * ‖iteratedFDeriv ℝ 5 A u‖ ≤ w 5 y.1 * ‖iteratedFDeriv ℝ 5 A y‖) → ∀ (v : Fin 5 → ℝ × ℝ) (e : ℝ), (∀ l, Submission.Lib.CliffordStripContact.Corner (v l)) → |e| = 1 → Submission.Lib.CliffordStripContact.test A v e y = ‖iteratedFDeriv ℝ 5 A y‖ → Submission.Lib.CliffordTaylorContact.Signs (Submission.Lib.CliffordProfile.scale k) A (fun u => w 5 u.1 * Submission.Lib.CliffordStripContact.test A v e u) y → Submission.Lib.CliffordTaylorContact.Flat 8 k f t A y → ‖iteratedFDeriv ℝ 5 A y‖ ≤ Submission.Lib.CliffordStripContact.test (Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordSupport.Quadratic.T A)) v e y → |y.2| * ‖iteratedFDeriv ℝ 5 A y‖ ≤ ‖iteratedFDeriv ℝ 5 (Submission.Lib.CliffordSupport.Quadratic.T A) y‖ + (5 : ℝ) * ‖iteratedFDeriv ℝ (5-1) A y‖ → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^30 → Submission.Lib.CliffordStripDrive.Slow U → ∀ j ∈ Set.Icc (1:ℕ) 3, ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, x.1 ≤ 1/32 → (j = 1 → 7/100000 < x.1) → Submission.Lib.CliffordStripDrive.allowance j / 2 ≤ ‖iteratedFDeriv ℝ (j+1) (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → ¬ Submission.Lib.CliffordStripMass.Peak U j x
```

- import: `import Submission.Obl.Clifford__stripTipContactFive`
- commit: `13864bb014e0`

## o189 `Submission.Clifford.stripTipContactSix`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordProfile, Submission.Lib.CliffordStripContact, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport, Submission.Lib.CliffordTaylorContact
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, |A p| ≤ 8) → (∀ i ∈ Set.Icc (1:ℕ) 3, ∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/4 → ‖iteratedFDeriv ℝ i A p‖ ≤ 10 * (Nat.factorial i : ℝ) * (64 / (1 + 32 * p.1))^i) → ∀ i ∈ Set.Icc (6:ℕ) 6, ∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/8 → 10 * (Nat.factorial i : ℝ) * (64 / (1 + 32 * p.1))^i < ‖iteratedFDeriv ℝ i A p‖ → ∀ w : ℕ → ℝ → ℝ, w = (fun m r => ((64/63) * (1 - (4*r)^6))^(2*(m-3)) * (1+32*r)^m / (10 * (Nat.factorial m : ℝ) * 64^m)) → (∀ u ∈ Submission.Lib.CliffordStripTrials.domain, u.1 ≤ 1/4 → w 4 u.1 * ‖iteratedFDeriv ℝ 4 A u‖ ≤ 1) → (∀ u ∈ Submission.Lib.CliffordStripTrials.domain, u.1 ≤ 1/4 → w 5 u.1 * ‖iteratedFDeriv ℝ 5 A u‖ ≤ 1) → ∀ y ∈ Submission.Lib.CliffordStripTrials.domain, y.1 < 1/4 → 1 < w 6 y.1 * ‖iteratedFDeriv ℝ 6 A y‖ → (∀ u ∈ Submission.Lib.CliffordStripTrials.domain, u.1 ≤ 1/4 → w 6 u.1 * ‖iteratedFDeriv ℝ 6 A u‖ ≤ w 6 y.1 * ‖iteratedFDeriv ℝ 6 A y‖) → ∀ (v : Fin 6 → ℝ × ℝ) (e : ℝ), (∀ l, Submission.Lib.CliffordStripContact.Corner (v l)) → |e| = 1 → Submission.Lib.CliffordStripContact.test A v e y = ‖iteratedFDeriv ℝ 6 A y‖ → Submission.Lib.CliffordTaylorContact.Signs (Submission.Lib.CliffordProfile.scale k) A (fun u => w 6 u.1 * Submission.Lib.CliffordStripContact.test A v e u) y → Submission.Lib.CliffordTaylorContact.Flat 8 k f t A y → ‖iteratedFDeriv ℝ 6 A y‖ ≤ Submission.Lib.CliffordStripContact.test (Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordSupport.Quadratic.T A)) v e y → |y.2| * ‖iteratedFDeriv ℝ 6 A y‖ ≤ ‖iteratedFDeriv ℝ 6 (Submission.Lib.CliffordSupport.Quadratic.T A) y‖ + (6 : ℝ) * ‖iteratedFDeriv ℝ (6-1) A y‖ → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^30 → Submission.Lib.CliffordStripDrive.Slow U → ∀ j ∈ Set.Icc (1:ℕ) 3, ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, x.1 ≤ 1/32 → (j = 1 → 7/100000 < x.1) → Submission.Lib.CliffordStripDrive.allowance j / 2 ≤ ‖iteratedFDeriv ℝ (j+1) (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → ¬ Submission.Lib.CliffordStripMass.Peak U j x
```

- import: `import Submission.Obl.Clifford__stripTipContactSix`
- commit: `36ecce71a325`

## o124 `Submission.Clifford.stripTipBlockFour`

```lean
-- imports: Submission.Lib.CliffordBlockJets, Submission.Lib.CliffordBlockLift, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, |A p| ≤ 8) → (∀ i ∈ Set.Icc (1:ℕ) 3, ∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/4 → ‖iteratedFDeriv ℝ i A p‖ ≤ 10 * (Nat.factorial i : ℝ) * (64 / (1 + 32 * p.1))^i) → (∀ i ∈ Set.Icc (4:ℕ) 6, ∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/8 → ‖iteratedFDeriv ℝ i A p‖ ≤ 10 * (Nat.factorial i : ℝ) * (64 / (1 + 32 * p.1))^i) → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ 2.7e-33 * d^2 → Submission.Lib.CliffordStripDrive.Slow U → Submission.Lib.CliffordBlockLift.Law k 1 f t A (Submission.Lib.CliffordBlockJets.lift 1 (Submission.Lib.CliffordSupport.Quadratic.T U)) d 1 → ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, x.1 ≤ 1/32 → 7/100000 < x.1 → Submission.Lib.CliffordStripDrive.allowance 1 / 2 ≤ ‖iteratedFDeriv ℝ 2 (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → ∀ m n : ℕ, m+n = 2 → Submission.Lib.CliffordBlockJets.factor m * Submission.Lib.CliffordBlockJets.factor n * (Submission.Lib.CliffordStripDrive.allowance 1 / 2) ≤ |Submission.Lib.CliffordBlockJets.crossJet 1 m n (Submission.Lib.CliffordSupport.Quadratic.T U) x| → ¬ Submission.Lib.CliffordStripMass.Peak U 1 x
```

- import: `import Submission.Obl.Clifford__stripTipBlockFour`
- commit: `1bfa6fca4f7a`

## o125 `Submission.Clifford.stripTipBlockSix`

```lean
-- imports: Submission.Lib.CliffordBlockJets, Submission.Lib.CliffordBlockLift, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, |A p| ≤ 8) → (∀ i ∈ Set.Icc (1:ℕ) 3, ∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/4 → ‖iteratedFDeriv ℝ i A p‖ ≤ 10 * (Nat.factorial i : ℝ) * (64 / (1 + 32 * p.1))^i) → (∀ i ∈ Set.Icc (4:ℕ) 6, ∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/8 → ‖iteratedFDeriv ℝ i A p‖ ≤ 10 * (Nat.factorial i : ℝ) * (64 / (1 + 32 * p.1))^i) → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ 2.7e-33 * d^2 → Submission.Lib.CliffordStripDrive.Slow U → Submission.Lib.CliffordBlockLift.Law k 1 f t A (Submission.Lib.CliffordBlockJets.lift 1 (Submission.Lib.CliffordSupport.Quadratic.T U)) d 1 → ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, x.1 ≤ 1/32 → Submission.Lib.CliffordStripDrive.allowance 2 / 2 ≤ ‖iteratedFDeriv ℝ 3 (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → ∀ m n : ℕ, m+n = 3 → Submission.Lib.CliffordBlockJets.factor m * Submission.Lib.CliffordBlockJets.factor n * (Submission.Lib.CliffordStripDrive.allowance 2 / 2) ≤ |Submission.Lib.CliffordBlockJets.crossJet 1 m n (Submission.Lib.CliffordSupport.Quadratic.T U) x| → ¬ Submission.Lib.CliffordStripMass.Peak U 2 x
```

- import: `import Submission.Obl.Clifford__stripTipBlockSix`
- commit: `0e6ade20b5de`

## o126 `Submission.Clifford.stripTipBlockEight`

```lean
-- imports: Submission.Lib.CliffordBlockJets, Submission.Lib.CliffordBlockLift, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, |A p| ≤ 8) → (∀ i ∈ Set.Icc (1:ℕ) 3, ∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/4 → ‖iteratedFDeriv ℝ i A p‖ ≤ 10 * (Nat.factorial i : ℝ) * (64 / (1 + 32 * p.1))^i) → (∀ i ∈ Set.Icc (4:ℕ) 6, ∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/8 → ‖iteratedFDeriv ℝ i A p‖ ≤ 10 * (Nat.factorial i : ℝ) * (64 / (1 + 32 * p.1))^i) → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ 2.7e-33 * d^2 → Submission.Lib.CliffordStripDrive.Slow U → Submission.Lib.CliffordBlockLift.Law k 1 f t A (Submission.Lib.CliffordBlockJets.lift 1 (Submission.Lib.CliffordSupport.Quadratic.T U)) d 1 → ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, x.1 ≤ 1/32 → Submission.Lib.CliffordStripDrive.allowance 3 / 2 ≤ ‖iteratedFDeriv ℝ 4 (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → ∀ m n : ℕ, m+n = 4 → Submission.Lib.CliffordBlockJets.factor m * Submission.Lib.CliffordBlockJets.factor n * (Submission.Lib.CliffordStripDrive.allowance 3 / 2) ≤ |Submission.Lib.CliffordBlockJets.crossJet 1 m n (Submission.Lib.CliffordSupport.Quadratic.T U) x| → ¬ Submission.Lib.CliffordStripMass.Peak U 3 x
```

- import: `import Submission.Obl.Clifford__stripTipBlockEight`
- commit: `949e6b7ced54`

## o190 `Submission.Clifford.tipWeightedLow`

```lean
-- imports: Submission.Lib.CliffordBlockJets, Submission.Lib.CliffordBlockLift, Submission.Lib.CliffordSideJets, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, |A p| ≤ 8) → (∀ i ∈ Set.Icc (1:ℕ) 3, ∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/4 → ‖iteratedFDeriv ℝ i A p‖ ≤ 10 * (Nat.factorial i : ℝ) * (64 / (1 + 32 * p.1))^i) → (∀ i ∈ Set.Icc (4:ℕ) 6, ∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/8 → ‖iteratedFDeriv ℝ i A p‖ ≤ 10 * (Nat.factorial i : ℝ) * (64 / (1 + 32 * p.1))^i) → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ 2.7e-33 * d^2 → Submission.Lib.CliffordStripDrive.Slow U → Submission.Lib.CliffordBlockLift.Law k 1 f t A (Submission.Lib.CliffordBlockJets.lift 1 (Submission.Lib.CliffordSupport.Quadratic.T U)) d 1 → ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, x.1 ≤ 1/32 → Submission.Lib.CliffordStripDrive.allowance 3 / 2 ≤ ‖iteratedFDeriv ℝ 4 (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → ∀ m n : ℕ, m+n = 4 → Submission.Lib.CliffordBlockJets.factor m * Submission.Lib.CliffordBlockJets.factor n * (Submission.Lib.CliffordStripDrive.allowance 3 / 2) ≤ |Submission.Lib.CliffordBlockJets.crossJet 1 m n (Submission.Lib.CliffordSupport.Quadratic.T U) x| → Submission.Lib.CliffordStripMass.Peak U 3 x → Submission.Lib.CliffordStripDrive.mass U ≤ 1e-35 → ∀ M : ℝ, 1 ≤ M → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/8 → (1 - 128 * p.1^2 + 512 * p.1^3)^3 * ‖iteratedFDeriv ℝ 0 (Submission.Lib.CliffordSupport.Quadratic.T U) p‖ ≤ M * 1.29e-14) → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/8 → (1 - 128 * p.1^2 + 512 * p.1^3)^5 * ‖iteratedFDeriv ℝ 1 (Submission.Lib.CliffordSupport.Quadratic.T U) p‖ ≤ M * 3.87e-11) → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/8 → (1 - 128 * p.1^2 + 512 * p.1^3)^7 * ‖iteratedFDeriv ℝ 2 (Submission.Lib.CliffordSupport.Quadratic.T U) p‖ ≤ M * 1.935e-7) → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/8 → (1 - 128 * p.1^2 + 512 * p.1^3)^9 * ‖iteratedFDeriv ℝ 3 (Submission.Lib.CliffordSupport.Quadratic.T U) p‖ ≤ M * 0.0014319) → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/8 → (1 - 128 * p.1^2 + 512 * p.1^3)^11 * ‖iteratedFDeriv ℝ 4 (Submission.Lib.CliffordSupport.Quadratic.T U) p‖ ≤ M * 13.45986) → ∀ y ∈ Submission.Lib.CliffordStripTrials.domain, y.1 < 1/8 → ∀ s : ℝ, s = 1 ∨ s = -1 → (1 - 128 * y.1^2 + 512 * y.1^3)^5 * |Submission.Lib.CliffordSideJets.mixed s 1 0 (Submission.Lib.CliffordSupport.Quadratic.T U) y| < M * 3.87e-11 ∧ (1 - 128 * y.1^2 + 512 * y.1^3)^7 * |Submission.Lib.CliffordSideJets.mixed s 2 0 (Submission.Lib.CliffordSupport.Quadratic.T U) y| < M * 1.935e-7 ∧ (1 - 128 * y.1^2 + 512 * y.1^3)^7 * |Submission.Lib.CliffordSideJets.mixed s 1 1 (Submission.Lib.CliffordSupport.Quadratic.T U) y| < M * 1.935e-7
```

- import: `import Submission.Obl.Clifford__tipWeightedLow`
- commit: `2b3c463e6888`

## o191 `Submission.Clifford.tipWeightedCubic`

```lean
-- imports: Submission.Lib.CliffordBlockJets, Submission.Lib.CliffordBlockLift, Submission.Lib.CliffordSideJets, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, |A p| ≤ 8) → (∀ i ∈ Set.Icc (1:ℕ) 3, ∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/4 → ‖iteratedFDeriv ℝ i A p‖ ≤ 10 * (Nat.factorial i : ℝ) * (64 / (1 + 32 * p.1))^i) → (∀ i ∈ Set.Icc (4:ℕ) 6, ∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/8 → ‖iteratedFDeriv ℝ i A p‖ ≤ 10 * (Nat.factorial i : ℝ) * (64 / (1 + 32 * p.1))^i) → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ 2.7e-33 * d^2 → Submission.Lib.CliffordStripDrive.Slow U → Submission.Lib.CliffordBlockLift.Law k 1 f t A (Submission.Lib.CliffordBlockJets.lift 1 (Submission.Lib.CliffordSupport.Quadratic.T U)) d 1 → ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, x.1 ≤ 1/32 → Submission.Lib.CliffordStripDrive.allowance 3 / 2 ≤ ‖iteratedFDeriv ℝ 4 (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → ∀ m n : ℕ, m+n = 4 → Submission.Lib.CliffordBlockJets.factor m * Submission.Lib.CliffordBlockJets.factor n * (Submission.Lib.CliffordStripDrive.allowance 3 / 2) ≤ |Submission.Lib.CliffordBlockJets.crossJet 1 m n (Submission.Lib.CliffordSupport.Quadratic.T U) x| → Submission.Lib.CliffordStripMass.Peak U 3 x → Submission.Lib.CliffordStripDrive.mass U ≤ 1e-35 → ∀ M : ℝ, 1 ≤ M → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/8 → (1 - 128 * p.1^2 + 512 * p.1^3)^3 * ‖iteratedFDeriv ℝ 0 (Submission.Lib.CliffordSupport.Quadratic.T U) p‖ ≤ M * 1.29e-14) → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/8 → (1 - 128 * p.1^2 + 512 * p.1^3)^5 * ‖iteratedFDeriv ℝ 1 (Submission.Lib.CliffordSupport.Quadratic.T U) p‖ ≤ M * 3.87e-11) → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/8 → (1 - 128 * p.1^2 + 512 * p.1^3)^7 * ‖iteratedFDeriv ℝ 2 (Submission.Lib.CliffordSupport.Quadratic.T U) p‖ ≤ M * 1.935e-7) → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/8 → (1 - 128 * p.1^2 + 512 * p.1^3)^9 * ‖iteratedFDeriv ℝ 3 (Submission.Lib.CliffordSupport.Quadratic.T U) p‖ ≤ M * 0.0014319) → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/8 → (1 - 128 * p.1^2 + 512 * p.1^3)^11 * ‖iteratedFDeriv ℝ 4 (Submission.Lib.CliffordSupport.Quadratic.T U) p‖ ≤ M * 13.45986) → ∀ y ∈ Submission.Lib.CliffordStripTrials.domain, y.1 < 1/8 → ∀ s : ℝ, s = 1 ∨ s = -1 → (1 - 128 * y.1^2 + 512 * y.1^3)^9 * |Submission.Lib.CliffordSideJets.mixed s 3 0 (Submission.Lib.CliffordSupport.Quadratic.T U) y| < M * 0.0014319 ∧ (1 - 128 * y.1^2 + 512 * y.1^3)^9 * |Submission.Lib.CliffordSideJets.mixed s 2 1 (Submission.Lib.CliffordSupport.Quadratic.T U) y| < M * 0.0014319
```

- import: `import Submission.Obl.Clifford__tipWeightedCubic`
- commit: `0ae8e57fa23b`

## o192 `Submission.Clifford.tipWeightedPure`

```lean
-- imports: Submission.Lib.CliffordBlockJets, Submission.Lib.CliffordBlockLift, Submission.Lib.CliffordSideJets, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, |A p| ≤ 8) → (∀ i ∈ Set.Icc (1:ℕ) 3, ∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/4 → ‖iteratedFDeriv ℝ i A p‖ ≤ 10 * (Nat.factorial i : ℝ) * (64 / (1 + 32 * p.1))^i) → (∀ i ∈ Set.Icc (4:ℕ) 6, ∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/8 → ‖iteratedFDeriv ℝ i A p‖ ≤ 10 * (Nat.factorial i : ℝ) * (64 / (1 + 32 * p.1))^i) → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ 2.7e-33 * d^2 → Submission.Lib.CliffordStripDrive.Slow U → Submission.Lib.CliffordBlockLift.Law k 1 f t A (Submission.Lib.CliffordBlockJets.lift 1 (Submission.Lib.CliffordSupport.Quadratic.T U)) d 1 → ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, x.1 ≤ 1/32 → Submission.Lib.CliffordStripDrive.allowance 3 / 2 ≤ ‖iteratedFDeriv ℝ 4 (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → ∀ m n : ℕ, m+n = 4 → Submission.Lib.CliffordBlockJets.factor m * Submission.Lib.CliffordBlockJets.factor n * (Submission.Lib.CliffordStripDrive.allowance 3 / 2) ≤ |Submission.Lib.CliffordBlockJets.crossJet 1 m n (Submission.Lib.CliffordSupport.Quadratic.T U) x| → Submission.Lib.CliffordStripMass.Peak U 3 x → Submission.Lib.CliffordStripDrive.mass U ≤ 1e-35 → ∀ M : ℝ, 1 ≤ M → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/8 → (1 - 128 * p.1^2 + 512 * p.1^3)^3 * ‖iteratedFDeriv ℝ 0 (Submission.Lib.CliffordSupport.Quadratic.T U) p‖ ≤ M * 1.29e-14) → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/8 → (1 - 128 * p.1^2 + 512 * p.1^3)^5 * ‖iteratedFDeriv ℝ 1 (Submission.Lib.CliffordSupport.Quadratic.T U) p‖ ≤ M * 3.87e-11) → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/8 → (1 - 128 * p.1^2 + 512 * p.1^3)^7 * ‖iteratedFDeriv ℝ 2 (Submission.Lib.CliffordSupport.Quadratic.T U) p‖ ≤ M * 1.935e-7) → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/8 → (1 - 128 * p.1^2 + 512 * p.1^3)^9 * ‖iteratedFDeriv ℝ 3 (Submission.Lib.CliffordSupport.Quadratic.T U) p‖ ≤ M * 0.0014319) → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/8 → (1 - 128 * p.1^2 + 512 * p.1^3)^11 * ‖iteratedFDeriv ℝ 4 (Submission.Lib.CliffordSupport.Quadratic.T U) p‖ ≤ M * 13.45986) → ∀ y ∈ Submission.Lib.CliffordStripTrials.domain, y.1 < 1/8 → ∀ s : ℝ, s = 1 ∨ s = -1 → (1 - 128 * y.1^2 + 512 * y.1^3)^11 * |Submission.Lib.CliffordSideJets.mixed s 4 0 (Submission.Lib.CliffordSupport.Quadratic.T U) y| < M * 13.45986
```

- import: `import Submission.Obl.Clifford__tipWeightedPure`
- commit: `558802909a2c`

## o193 `Submission.Clifford.tipWeightedCross`

```lean
-- imports: Submission.Lib.CliffordBlockJets, Submission.Lib.CliffordBlockLift, Submission.Lib.CliffordSideJets, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, |A p| ≤ 8) → (∀ i ∈ Set.Icc (1:ℕ) 3, ∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/4 → ‖iteratedFDeriv ℝ i A p‖ ≤ 10 * (Nat.factorial i : ℝ) * (64 / (1 + 32 * p.1))^i) → (∀ i ∈ Set.Icc (4:ℕ) 6, ∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/8 → ‖iteratedFDeriv ℝ i A p‖ ≤ 10 * (Nat.factorial i : ℝ) * (64 / (1 + 32 * p.1))^i) → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ 2.7e-33 * d^2 → Submission.Lib.CliffordStripDrive.Slow U → Submission.Lib.CliffordBlockLift.Law k 1 f t A (Submission.Lib.CliffordBlockJets.lift 1 (Submission.Lib.CliffordSupport.Quadratic.T U)) d 1 → ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, x.1 ≤ 1/32 → Submission.Lib.CliffordStripDrive.allowance 3 / 2 ≤ ‖iteratedFDeriv ℝ 4 (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → ∀ m n : ℕ, m+n = 4 → Submission.Lib.CliffordBlockJets.factor m * Submission.Lib.CliffordBlockJets.factor n * (Submission.Lib.CliffordStripDrive.allowance 3 / 2) ≤ |Submission.Lib.CliffordBlockJets.crossJet 1 m n (Submission.Lib.CliffordSupport.Quadratic.T U) x| → Submission.Lib.CliffordStripMass.Peak U 3 x → Submission.Lib.CliffordStripDrive.mass U ≤ 1e-35 → ∀ M : ℝ, 1 ≤ M → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/8 → (1 - 128 * p.1^2 + 512 * p.1^3)^3 * ‖iteratedFDeriv ℝ 0 (Submission.Lib.CliffordSupport.Quadratic.T U) p‖ ≤ M * 1.29e-14) → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/8 → (1 - 128 * p.1^2 + 512 * p.1^3)^5 * ‖iteratedFDeriv ℝ 1 (Submission.Lib.CliffordSupport.Quadratic.T U) p‖ ≤ M * 3.87e-11) → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/8 → (1 - 128 * p.1^2 + 512 * p.1^3)^7 * ‖iteratedFDeriv ℝ 2 (Submission.Lib.CliffordSupport.Quadratic.T U) p‖ ≤ M * 1.935e-7) → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/8 → (1 - 128 * p.1^2 + 512 * p.1^3)^9 * ‖iteratedFDeriv ℝ 3 (Submission.Lib.CliffordSupport.Quadratic.T U) p‖ ≤ M * 0.0014319) → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 1/8 → (1 - 128 * p.1^2 + 512 * p.1^3)^11 * ‖iteratedFDeriv ℝ 4 (Submission.Lib.CliffordSupport.Quadratic.T U) p‖ ≤ M * 13.45986) → ∀ y ∈ Submission.Lib.CliffordStripTrials.domain, y.1 < 1/8 → ∀ s : ℝ, s = 1 ∨ s = -1 → (1 - 128 * y.1^2 + 512 * y.1^3)^11 * |Submission.Lib.CliffordSideJets.mixed s 3 1 (Submission.Lib.CliffordSupport.Quadratic.T U) y| < M * 13.45986 ∧ (1 - 128 * y.1^2 + 512 * y.1^3)^11 * |Submission.Lib.CliffordSideJets.mixed s 2 2 (Submission.Lib.CliffordSupport.Quadratic.T U) y| < M * 13.45986
```

- import: `import Submission.Obl.Clifford__tipWeightedCross`
- commit: `1d73b067625e`

## o095 `Submission.Clifford.stripPeakMiddle`

```lean
-- imports: Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^30 → Submission.Lib.CliffordStripDrive.Slow U → ∀ j ∈ Set.Icc (1:ℕ) 3, ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 1/32 < x.1 → x.1 ≤ 7/8 → 4*|x.2| ≤ 3*x.1 → Submission.Lib.CliffordStripDrive.allowance j / 2 ≤ ‖iteratedFDeriv ℝ (j+1) (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → ¬ Submission.Lib.CliffordStripMass.Peak U j x
```

- import: `import Submission.Obl.Clifford__stripPeakMiddle`
- commit: `19119b208ac1`

## o148 `Submission.Clifford.stripMiddleAmplitude`

```lean
-- imports: Submission.Lib.CliffordSquareTrace, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^30 → Submission.Lib.CliffordStripDrive.Slow U → ∀ j ∈ Set.Icc (1:ℕ) 3, ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 1/32 < x.1 → x.1 ≤ 7/8 → 4*|x.2| ≤ 3*x.1 → Submission.Lib.CliffordStripDrive.allowance j / 2 ≤ ‖iteratedFDeriv ℝ (j+1) (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → Submission.Lib.CliffordStripMass.Peak U j x → (∀ p : ℝ × ℝ, 1/48 ≤ p.1 → p.1 ≤ 9/10 → 12*|p.2| ≤ 11*p.1 → |A p| ≤ 6 ∧ ‖iteratedFDeriv ℝ 1 A p‖ ≤ 2/p.1 ∧ ∀ m ∈ Set.Icc (1:ℕ) 5, ‖iteratedFDeriv ℝ (m+1) A p‖ ≤ (50:ℝ)^m/p.1^(m+1))
```

- import: `import Submission.Obl.Clifford__stripMiddleAmplitude`
- commit: `8e43b784cc73`

## o149 `Submission.Clifford.stripMiddleGradient`

```lean
-- imports: Submission.Lib.CliffordSquareTrace, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^30 → Submission.Lib.CliffordStripDrive.Slow U → ∀ j ∈ Set.Icc (1:ℕ) 3, ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 1/32 < x.1 → x.1 ≤ 7/8 → 4*|x.2| ≤ 3*x.1 → Submission.Lib.CliffordStripDrive.allowance j / 2 ≤ ‖iteratedFDeriv ℝ (j+1) (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → Submission.Lib.CliffordStripMass.Peak U j x → (∀ p : ℝ × ℝ, 1/48 ≤ p.1 → p.1 ≤ 9/10 → 12*|p.2| ≤ 11*p.1 → |A p| ≤ 6 ∧ ‖iteratedFDeriv ℝ 1 A p‖ ≤ 2/p.1 ∧ ∀ m ∈ Set.Icc (1:ℕ) 5, ‖iteratedFDeriv ℝ (m+1) A p‖ ≤ (50:ℝ)^m/p.1^(m+1)) → Submission.Lib.CliffordSquareTrace.Budget (Submission.Lib.CliffordSupport.Quadratic.T U) x 1 (1/10000 + 5*min (3/1000) ((x.1-|x.2|)/16)) (3/10^15)
```

- import: `import Submission.Obl.Clifford__stripMiddleGradient`
- commit: `2a79aa36d56b`

## o150 `Submission.Clifford.stripMiddleSecond`

```lean
-- imports: Submission.Lib.CliffordSquareTrace, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^30 → Submission.Lib.CliffordStripDrive.Slow U → ∀ j ∈ Set.Icc (1:ℕ) 3, ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 1/32 < x.1 → x.1 ≤ 7/8 → 4*|x.2| ≤ 3*x.1 → Submission.Lib.CliffordStripDrive.allowance j / 2 ≤ ‖iteratedFDeriv ℝ (j+1) (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → Submission.Lib.CliffordStripMass.Peak U j x → (∀ p : ℝ × ℝ, 1/48 ≤ p.1 → p.1 ≤ 9/10 → 12*|p.2| ≤ 11*p.1 → |A p| ≤ 6 ∧ ‖iteratedFDeriv ℝ 1 A p‖ ≤ 2/p.1 ∧ ∀ m ∈ Set.Icc (1:ℕ) 5, ‖iteratedFDeriv ℝ (m+1) A p‖ ≤ (50:ℝ)^m/p.1^(m+1)) → Submission.Lib.CliffordSquareTrace.Budget (Submission.Lib.CliffordSupport.Quadratic.T U) x 1 (1/10000 + 5*min (3/1000) ((x.1-|x.2|)/16)) (3/10^15) → Submission.Lib.CliffordSquareTrace.Budget (Submission.Lib.CliffordSupport.Quadratic.T U) x 2 (1/10000 + 4*min (3/1000) ((x.1-|x.2|)/16)) (3/10^11) ∧ Submission.Lib.CliffordSquareTrace.Budget (Submission.Lib.CliffordSupport.Quadratic.T U) x 3 (1/10000 + 3*min (3/1000) ((x.1-|x.2|)/16)) (3/10^7)
```

- import: `import Submission.Obl.Clifford__stripMiddleSecond`
- commit: `695512146a73`

## o151 `Submission.Clifford.stripMiddleFourth`

```lean
-- imports: Submission.Lib.CliffordSquareTrace, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^30 → Submission.Lib.CliffordStripDrive.Slow U → ∀ j ∈ Set.Icc (1:ℕ) 3, ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 1/32 < x.1 → x.1 ≤ 7/8 → 4*|x.2| ≤ 3*x.1 → Submission.Lib.CliffordStripDrive.allowance j / 2 ≤ ‖iteratedFDeriv ℝ (j+1) (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → Submission.Lib.CliffordStripMass.Peak U j x → (∀ p : ℝ × ℝ, 1/48 ≤ p.1 → p.1 ≤ 9/10 → 12*|p.2| ≤ 11*p.1 → |A p| ≤ 6 ∧ ‖iteratedFDeriv ℝ 1 A p‖ ≤ 2/p.1 ∧ ∀ m ∈ Set.Icc (1:ℕ) 5, ‖iteratedFDeriv ℝ (m+1) A p‖ ≤ (50:ℝ)^m/p.1^(m+1)) → Submission.Lib.CliffordSquareTrace.Budget (Submission.Lib.CliffordSupport.Quadratic.T U) x 1 (1/10000 + 5*min (3/1000) ((x.1-|x.2|)/16)) (3/10^15) → Submission.Lib.CliffordSquareTrace.Budget (Submission.Lib.CliffordSupport.Quadratic.T U) x 2 (1/10000 + 4*min (3/1000) ((x.1-|x.2|)/16)) (3/10^11) → Submission.Lib.CliffordSquareTrace.Budget (Submission.Lib.CliffordSupport.Quadratic.T U) x 3 (1/10000 + 3*min (3/1000) ((x.1-|x.2|)/16)) (3/10^7) → Submission.Lib.CliffordSquareTrace.Budget (Submission.Lib.CliffordSupport.Quadratic.T U) x 4 (1/10000 + 2*min (3/1000) ((x.1-|x.2|)/16)) (3/1000) ∧ (2 ≤ j → (j = 2 → |x.2| ≤ 39/100000) → Submission.Lib.CliffordSquareTrace.Budget (Submission.Lib.CliffordSupport.Quadratic.T U) x 5 (1/10000 + min (3/1000) ((x.1-|x.2|)/16)) 30)
```

- import: `import Submission.Obl.Clifford__stripMiddleFourth`
- commit: `5995581e1c0e`

## o152 `Submission.Clifford.stripMiddleSixth`

```lean
-- imports: Submission.Lib.CliffordSquareTrace, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^30 → Submission.Lib.CliffordStripDrive.Slow U → ∀ j ∈ Set.Icc (1:ℕ) 3, ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 1/32 < x.1 → x.1 ≤ 7/8 → 4*|x.2| ≤ 3*x.1 → Submission.Lib.CliffordStripDrive.allowance j / 2 ≤ ‖iteratedFDeriv ℝ (j+1) (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → Submission.Lib.CliffordStripMass.Peak U j x → j = 3 → |x.2| ≤ 39/100000 → (∀ p : ℝ × ℝ, 1/48 ≤ p.1 → p.1 ≤ 9/10 → 12*|p.2| ≤ 11*p.1 → |A p| ≤ 6 ∧ ‖iteratedFDeriv ℝ 1 A p‖ ≤ 2/p.1 ∧ ∀ m ∈ Set.Icc (1:ℕ) 5, ‖iteratedFDeriv ℝ (m+1) A p‖ ≤ (50:ℝ)^m/p.1^(m+1)) → Submission.Lib.CliffordSquareTrace.Budget (Submission.Lib.CliffordSupport.Quadratic.T U) x 1 (1/10000 + 5*min (3/1000) ((x.1-|x.2|)/16)) (3/10^15) → Submission.Lib.CliffordSquareTrace.Budget (Submission.Lib.CliffordSupport.Quadratic.T U) x 2 (1/10000 + 4*min (3/1000) ((x.1-|x.2|)/16)) (3/10^11) → Submission.Lib.CliffordSquareTrace.Budget (Submission.Lib.CliffordSupport.Quadratic.T U) x 3 (1/10000 + 3*min (3/1000) ((x.1-|x.2|)/16)) (3/10^7) → Submission.Lib.CliffordSquareTrace.Budget (Submission.Lib.CliffordSupport.Quadratic.T U) x 4 (1/10000 + 2*min (3/1000) ((x.1-|x.2|)/16)) (3/1000) → Submission.Lib.CliffordSquareTrace.Budget (Submission.Lib.CliffordSupport.Quadratic.T U) x 5 (1/10000 + min (3/1000) ((x.1-|x.2|)/16)) 30 → Submission.Lib.CliffordSquareTrace.Budget (Submission.Lib.CliffordSupport.Quadratic.T U) x 6 (1/10000) 300000
```

- import: `import Submission.Obl.Clifford__stripMiddleSixth`
- commit: `285fcd5b089f`

## o133 `Submission.Clifford.stripSideInterior`

```lean
-- imports: Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ 12/(10:ℝ)^36 * d^2 → Submission.Lib.CliffordStripDrive.Slow U → ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 1/32 < x.1 → x.1 ≤ 7/8 → 3*x.1 < 4*|x.2| → |x.2| * (Submission.Lib.CliffordStripDrive.allowance 3 / 2) / 3 ≤ ‖iteratedFDeriv ℝ 3 (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → 1/250 ≤ x.1 - |x.2| → ¬ Submission.Lib.CliffordStripMass.Peak U 3 x
```

- import: `import Submission.Obl.Clifford__stripSideInterior`
- commit: `e35558f093ac`

## o134 `Submission.Clifford.stripSideTangentThird`

```lean
-- imports: Submission.Lib.CliffordSideJets, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ 12/(10:ℝ)^36 * d^2 → Submission.Lib.CliffordStripDrive.Slow U → ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 1/32 < x.1 → x.1 ≤ 7/8 → 3*x.1 < 4*|x.2| → |x.2| * (Submission.Lib.CliffordStripDrive.allowance 3 / 2) / 3 ≤ ‖iteratedFDeriv ℝ 3 (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → x.1 - |x.2| < 1/250 → Submission.Lib.CliffordStripMass.Peak U 3 x → ∀ s : ℝ, (s = 1 ∨ s = -1) → s*x.2 = |x.2| → ¬ Submission.Lib.CliffordSideJets.Tangential s U 3 x
```

- import: `import Submission.Obl.Clifford__stripSideTangentThird`
- commit: `71c23f642bb9`

## o230 `Submission.Clifford.stripNormalHigherCheck`

```lean
-- imports: Submission.Lib.CliffordNormalScale, Submission.Lib.CliffordProfile, Submission.Lib.CliffordSideJets, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ 12/(10:ℝ)^36 * d^2 → Submission.Lib.CliffordStripDrive.Slow U → ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 1/32 < x.1 → x.1 ≤ 7/8 → 3*x.1 < 4*|x.2| → |x.2| * (Submission.Lib.CliffordStripDrive.allowance 3 / 2) / 3 ≤ ‖iteratedFDeriv ℝ 3 (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → x.1 - |x.2| < 1/250 → Submission.Lib.CliffordStripMass.Peak U 3 x → ∀ s : ℝ, (s = 1 ∨ s = -1) → s*x.2 = |x.2| → Submission.Lib.CliffordSideJets.Normal s U 3 x → (∀ τ ∈ Set.Ioc (0:ℝ) 1, Submission.Lib.CliffordNormalScale.Weak s A τ → Submission.Lib.CliffordNormalScale.Strict s A τ 4 ∧ Submission.Lib.CliffordNormalScale.Strict s A τ 5) ∧ (Submission.Lib.CliffordNormalScale.Weak s A 1 → Submission.Lib.CliffordNormalScale.Check s (Submission.Lib.CliffordProfile.scale k) f t A)
```

- import: `import Submission.Obl.Clifford__stripNormalHigherCheck`
- commit: `c8b6567a5555`

## o097 `Submission.Clifford.stripPeakRimAxis`

```lean
-- imports: Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^30 → Submission.Lib.CliffordStripDrive.Slow U → ∀ j ∈ Set.Icc (1:ℕ) 3, ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 7/8 < x.1 → 4*|x.2| ≤ x.1 → Submission.Lib.CliffordStripDrive.allowance j / 2 ≤ ‖iteratedFDeriv ℝ (j+1) (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → ¬ Submission.Lib.CliffordStripMass.Peak U j x
```

- import: `import Submission.Obl.Clifford__stripPeakRimAxis`
- commit: `f052496cb059`

## o136 `Submission.Clifford.stripRimAxisAngular`

```lean
-- imports: Submission.Lib.CliffordAxisHardy, Submission.Lib.CliffordRayRecovery, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^35 → Submission.Lib.CliffordAxisHardy.plain U ≤ 8.4e-31*d^2 → Submission.Lib.CliffordStripDrive.Slow U → ∀ j ∈ Set.Icc (1:ℕ) 3, ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 7/8 < x.1 → 4*|x.2| ≤ x.1 → (j = 1 → 0.95434 < x.1) → (j = 2 → 0.91642 < x.1) → Submission.Lib.CliffordStripDrive.allowance j / 2 ≤ ‖iteratedFDeriv ℝ (j+1) (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → Submission.Lib.CliffordStripMass.Peak U j x → (j = 1 → |Submission.Lib.CliffordAngular.Angular.dt U x| ≤ 9e-8) ∧ (j = 2 → |Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dt U) x| ≤ 0.00028) ∧ (j = 3 → |Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dt U)) x| ≤ 1)
```

- import: `import Submission.Obl.Clifford__stripRimAxisAngular`
- commit: `e079867882ab`

## o137 `Submission.Clifford.stripRimAxisForcing`

```lean
-- imports: Submission.Lib.CliffordAxisHardy, Submission.Lib.CliffordRayRecovery, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^35 → Submission.Lib.CliffordAxisHardy.plain U ≤ 8.4e-31*d^2 → Submission.Lib.CliffordStripDrive.Slow U → ∀ j ∈ Set.Icc (1:ℕ) 3, ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 7/8 < x.1 → 4*|x.2| ≤ x.1 → (j = 1 → 0.95434 < x.1) → (j = 2 → 0.91642 < x.1) → Submission.Lib.CliffordStripDrive.allowance j / 2 ≤ ‖iteratedFDeriv ℝ (j+1) (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → Submission.Lib.CliffordStripMass.Peak U j x → ∀ s ∈ Set.Icc x.1 1, (j = 1 → |(Submission.Lib.CliffordRayRecovery.R (Submission.Lib.CliffordProfile.scale k) (Submission.Lib.CliffordStripModel.Scalar.pull U)) (s, x.2/x.1)| ≤ 3e-7) ∧ (j = 2 → |Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordRayRecovery.R (Submission.Lib.CliffordProfile.scale k) (Submission.Lib.CliffordStripModel.Scalar.pull U)) (s, x.2/x.1)| ≤ 0.00034) ∧ (j = 3 → |Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordRayRecovery.R (Submission.Lib.CliffordProfile.scale k) (Submission.Lib.CliffordStripModel.Scalar.pull U))) (s, x.2/x.1)| ≤ 0.82)
```

- import: `import Submission.Obl.Clifford__stripRimAxisForcing`
- commit: `8bef953f62d8`

## o202 `Submission.Clifford.stripRimAxisMixedFirst`

```lean
-- imports: Submission.Lib.CliffordAxisHardy, Submission.Lib.CliffordRayRecovery, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^35 → Submission.Lib.CliffordAxisHardy.plain U ≤ 8.4e-31*d^2 → Submission.Lib.CliffordStripDrive.Slow U → ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 0.95434 < x.1 → 4*|x.2| ≤ x.1 → Submission.Lib.CliffordStripDrive.allowance 1 / 2 ≤ ‖iteratedFDeriv ℝ 2 (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → Submission.Lib.CliffordStripMass.Peak U 1 x → |Submission.Lib.CliffordAngular.Angular.dt U x| ≤ 9e-8 → |Submission.Lib.CliffordRayRecovery.E (x.2/x.1) U x| ≤ 3.8e-7
```

- import: `import Submission.Obl.Clifford__stripRimAxisMixedFirst`
- commit: `fe8eb0123fcd`

## o203 `Submission.Clifford.stripRimAxisMixedSecond`

```lean
-- imports: Submission.Lib.CliffordAxisHardy, Submission.Lib.CliffordRayRecovery, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^35 → Submission.Lib.CliffordAxisHardy.plain U ≤ 8.4e-31*d^2 → Submission.Lib.CliffordStripDrive.Slow U → ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 0.91642 < x.1 → 4*|x.2| ≤ x.1 → Submission.Lib.CliffordStripDrive.allowance 2 / 2 ≤ ‖iteratedFDeriv ℝ 3 (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → Submission.Lib.CliffordStripMass.Peak U 2 x → |Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dt U) x| ≤ 0.00028 → |Submission.Lib.CliffordRayRecovery.E (x.2/x.1) (Submission.Lib.CliffordRayRecovery.E (x.2/x.1) U) x| ≤ 0.00135 → |Submission.Lib.CliffordRayRecovery.E (x.2/x.1) (Submission.Lib.CliffordAngular.Angular.dt U) x| ≤ 0.00125
```

- import: `import Submission.Obl.Clifford__stripRimAxisMixedSecond`
- commit: `1706dda33846`

## o204 `Submission.Clifford.stripRimAxisMixedThird`

```lean
-- imports: Submission.Lib.CliffordAxisHardy, Submission.Lib.CliffordRayRecovery, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^35 → Submission.Lib.CliffordAxisHardy.plain U ≤ 8.4e-31*d^2 → Submission.Lib.CliffordStripDrive.Slow U → ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 7/8 < x.1 → 4*|x.2| ≤ x.1 → Submission.Lib.CliffordStripDrive.allowance 3 / 2 ≤ ‖iteratedFDeriv ℝ 4 (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → Submission.Lib.CliffordStripMass.Peak U 3 x → |Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dt U)) x| ≤ 1 → |Submission.Lib.CliffordRayRecovery.E (x.2/x.1) (Submission.Lib.CliffordRayRecovery.E (x.2/x.1) (Submission.Lib.CliffordRayRecovery.E (x.2/x.1) U)) x| ≤ 8.11 → |Submission.Lib.CliffordRayRecovery.E (x.2/x.1) (Submission.Lib.CliffordRayRecovery.E (x.2/x.1) (Submission.Lib.CliffordAngular.Angular.dt U)) x| ≤ 1.22 → |Submission.Lib.CliffordRayRecovery.E (x.2/x.1) (Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dt U)) x| ≤ 7.5
```

- import: `import Submission.Obl.Clifford__stripRimAxisMixedThird`
- commit: `7117837b0406`

## o138 `Submission.Clifford.stripRimAxisRadial`

```lean
-- imports: Submission.Lib.CliffordAxisHardy, Submission.Lib.CliffordRayRecovery, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^35 → Submission.Lib.CliffordAxisHardy.plain U ≤ 8.4e-31*d^2 → Submission.Lib.CliffordStripDrive.Slow U → ∀ j ∈ Set.Icc (1:ℕ) 3, ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 7/8 < x.1 → 4*|x.2| ≤ x.1 → (j = 1 → 0.95434 < x.1) → (j = 2 → 0.91642 < x.1) → Submission.Lib.CliffordStripDrive.allowance j / 2 ≤ ‖iteratedFDeriv ℝ (j+1) (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → Submission.Lib.CliffordStripMass.Peak U j x → ∀ s ∈ Set.Icc x.1 1, (j = 2 → |Submission.Lib.CliffordAngular.Angular.dr (Submission.Lib.CliffordRayRecovery.R (Submission.Lib.CliffordProfile.scale k) (Submission.Lib.CliffordStripModel.Scalar.pull U)) (s, x.2/x.1)| ≤ 0.0022) ∧ (j = 3 → |Submission.Lib.CliffordAngular.Angular.dr (Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordRayRecovery.R (Submission.Lib.CliffordProfile.scale k) (Submission.Lib.CliffordStripModel.Scalar.pull U))) (s, x.2/x.1)| ≤ 1.65)
```

- import: `import Submission.Obl.Clifford__stripRimAxisRadial`
- commit: `d47f9b6c249e`

## o139 `Submission.Clifford.stripRimAxisSecond`

```lean
-- imports: Submission.Lib.CliffordAxisHardy, Submission.Lib.CliffordRayRecovery, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^35 → Submission.Lib.CliffordAxisHardy.plain U ≤ 8.4e-31*d^2 → Submission.Lib.CliffordStripDrive.Slow U → ∀ j ∈ Set.Icc (1:ℕ) 3, ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 7/8 < x.1 → 4*|x.2| ≤ x.1 → (j = 1 → 0.95434 < x.1) → (j = 2 → 0.91642 < x.1) → Submission.Lib.CliffordStripDrive.allowance j / 2 ≤ ‖iteratedFDeriv ℝ (j+1) (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → Submission.Lib.CliffordStripMass.Peak U j x → ∀ s ∈ Set.Icc x.1 1, (j = 3 → |Submission.Lib.CliffordAngular.Angular.dr (Submission.Lib.CliffordAngular.Angular.dr (Submission.Lib.CliffordRayRecovery.R (Submission.Lib.CliffordProfile.scale k) (Submission.Lib.CliffordStripModel.Scalar.pull U))) (s, x.2/x.1)| ≤ 16)
```

- import: `import Submission.Obl.Clifford__stripRimAxisSecond`
- commit: `c47210041e88`

## o098 `Submission.Clifford.stripPeakRimBand`

```lean
-- imports: Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^30 → Submission.Lib.CliffordStripDrive.Slow U → ∀ j ∈ Set.Icc (1:ℕ) 3, ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 7/8 < x.1 → x.1 < 4*|x.2| → 4*|x.2| ≤ 3*x.1 → |x.2| * (Submission.Lib.CliffordStripDrive.allowance j / 2) / 3 ≤ ‖iteratedFDeriv ℝ j (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → ¬ Submission.Lib.CliffordStripMass.Peak U j x
```

- import: `import Submission.Obl.Clifford__stripPeakRimBand`
- commit: `db21ec664c1f`

## o209 `Submission.Clifford.stripBandThirdAngular`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordBandBernstein, Submission.Lib.CliffordRayRecovery, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → Submission.Lib.CliffordStripTrials.Margins (1/100) A → Submission.Lib.CliffordStripDrive.Bound A ((10:ℝ)^9) → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^30 → Submission.Lib.CliffordStripDrive.mass U ≤ 9.33e-36 → (∀ R ∈ Set.Icc (0.973:ℝ) 0.99998, (∫ z in (0:ℝ)..1, ((R*z)*U (R,R*z))^2) ≤ 1e-30) → Submission.Lib.CliffordStripDrive.Slow U → ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 7/8 < x.1 → x.1 < 4*|x.2| → 4*|x.2| ≤ 3*x.1 → |x.2| * (Submission.Lib.CliffordStripDrive.allowance 3 / 2) / 3 ≤ ‖iteratedFDeriv ℝ 3 (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → Submission.Lib.CliffordBandBernstein.Angular k f t A U d 2 x → (0.1 < |Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dt U)) x| ∨ 0.5 < |Submission.Lib.CliffordRayRecovery.E (x.2/x.1) (Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dt U)) x|) → ¬ Submission.Lib.CliffordStripMass.Peak U 3 x
```

- import: `import Submission.Obl.Clifford__stripBandThirdAngular`
- commit: `64eb4a51d21f`

## o210 `Submission.Clifford.stripBandThirdRadial`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordBandBernstein, Submission.Lib.CliffordRayRecovery, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → Submission.Lib.CliffordStripTrials.Margins (1/100) A → Submission.Lib.CliffordStripDrive.Bound A ((10:ℝ)^9) → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^30 → Submission.Lib.CliffordStripDrive.mass U ≤ 9.33e-36 → (∀ R ∈ Set.Icc (0.973:ℝ) 0.99998, (∫ z in (0:ℝ)..1, ((R*z)*U (R,R*z))^2) ≤ 1e-30) → Submission.Lib.CliffordStripDrive.Slow U → ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 7/8 < x.1 → x.1 < 4*|x.2| → 4*|x.2| ≤ 3*x.1 → |x.2| * (Submission.Lib.CliffordStripDrive.allowance 3 / 2) / 3 ≤ ‖iteratedFDeriv ℝ 3 (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → Submission.Lib.CliffordBandBernstein.Angular k f t A U d 2 x → (2 < |Submission.Lib.CliffordRayRecovery.E (x.2/x.1) (Submission.Lib.CliffordRayRecovery.E (x.2/x.1) (Submission.Lib.CliffordAngular.Angular.dt U)) x| ∨ 30 < |Submission.Lib.CliffordRayRecovery.E (x.2/x.1) (Submission.Lib.CliffordRayRecovery.E (x.2/x.1) (Submission.Lib.CliffordRayRecovery.E (x.2/x.1) U)) x|) → ¬ Submission.Lib.CliffordStripMass.Peak U 3 x
```

- import: `import Submission.Obl.Clifford__stripBandThirdRadial`
- commit: `3f68c9cec255`

## o099 `Submission.Clifford.stripPeakRimCorner`

```lean
-- imports: Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^30 → Submission.Lib.CliffordStripDrive.Slow U → ∀ j ∈ Set.Icc (1:ℕ) 3, ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 7/8 < x.1 → 3*x.1 < 4*|x.2| → |x.2| * (Submission.Lib.CliffordStripDrive.allowance j / 2) / 3 ≤ ‖iteratedFDeriv ℝ j (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → ¬ Submission.Lib.CliffordStripMass.Peak U j x
```

- import: `import Submission.Obl.Clifford__stripPeakRimCorner`
- commit: `b9046c9196ed`

## o140 `Submission.Clifford.cornerValueIncrement`

```lean
-- imports: Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^30 → Submission.Lib.CliffordStripDrive.Slow U → Submission.Lib.CliffordStripDrive.mass U ≤ 7e-36 → ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 0.97352 < x.1 → 3*x.1 < 4*|x.2| → |x.2| * (Submission.Lib.CliffordStripDrive.allowance 1 / 2) / 3 ≤ ‖iteratedFDeriv ℝ 1 (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → Submission.Lib.CliffordStripMass.Peak U 1 x → ∀ s : ℝ, (s = 1 ∨ s = -1) → s*x.2 = |x.2| → ∀ i : ℝ, (i = 1 ∨ i = -1) → ‖iteratedFDeriv ℝ 0 U (x - (0.000025:ℝ) • ((1,s) : ℝ × ℝ) + (0.000025:ℝ) • ((1,i) : ℝ × ℝ)) - iteratedFDeriv ℝ 0 U (x - (0.000025:ℝ) • ((1,s) : ℝ × ℝ))‖ ≤ 6e-12
```

- import: `import Submission.Obl.Clifford__cornerValueIncrement`
- commit: `67fc6c138544`

## o141 `Submission.Clifford.cornerSlopeIncrement`

```lean
-- imports: Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^30 → Submission.Lib.CliffordStripDrive.Slow U → Submission.Lib.CliffordStripDrive.mass U ≤ 7e-36 → ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 0.96137 < x.1 → 3*x.1 < 4*|x.2| → |x.2| * (Submission.Lib.CliffordStripDrive.allowance 2 / 2) / 3 ≤ ‖iteratedFDeriv ℝ 2 (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → Submission.Lib.CliffordStripMass.Peak U 2 x → ∀ s : ℝ, (s = 1 ∨ s = -1) → s*x.2 = |x.2| → ∀ i : ℝ, (i = 1 ∨ i = -1) → ‖iteratedFDeriv ℝ 1 U (x - (0.000025:ℝ) • ((1,s) : ℝ × ℝ) + (0.000025:ℝ) • ((1,i) : ℝ × ℝ)) - iteratedFDeriv ℝ 1 U (x - (0.000025:ℝ) • ((1,s) : ℝ × ℝ))‖ ≤ 6e-8
```

- import: `import Submission.Obl.Clifford__cornerSlopeIncrement`
- commit: `f3bd607bf91a`

## o142 `Submission.Clifford.cornerAngularThird`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^30 → Submission.Lib.CliffordStripDrive.Slow U → Submission.Lib.CliffordStripDrive.mass U ≤ 7e-36 → ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 7/8 < x.1 → 3*x.1 < 4*|x.2| → |x.2| * (Submission.Lib.CliffordStripDrive.allowance 3 / 2) / 3 ≤ ‖iteratedFDeriv ℝ 3 (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → Submission.Lib.CliffordStripMass.Peak U 3 x → |(Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dt U))) x| ≤ 0.1
```

- import: `import Submission.Obl.Clifford__cornerAngularThird`
- commit: `99c700482292`

## o211 `Submission.Clifford.cornerCascadeLow`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripMaximum, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport, Submission.Lib.CliffordTriangle, Submission.Lib.CliffordWindow
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^30 → Submission.Lib.CliffordStripDrive.Slow U → Submission.Lib.CliffordStripDrive.mass U ≤ 7e-36 → ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 7/8 < x.1 → 3*x.1 < 4*|x.2| → |x.2| * (Submission.Lib.CliffordStripDrive.allowance 3 / 2) / 3 ≤ ‖iteratedFDeriv ℝ 3 (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → Submission.Lib.CliffordStripMass.Peak U 3 x → 0.1 < |(Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dt U))) x| → ∀ E : ℝ × ℝ → ℝ, E = Submission.Lib.CliffordTriangle.Triangle.shape A - Submission.Lib.CliffordWindow.center → (∀ b : Bool, ∀ j : ℕ, j ≤ 2 → ∀ p ∈ Submission.Lib.CliffordStripMaximum.region (1/8), |(if j = 0 then (if b then 0.00025 else 0.0001) else if j = 1 then (if b then 0.022 else 0.035) else if j = 2 then (if b then 4.5 else 11) else if j = 3 then (if b then 1200 else 4100) else (if b then 700000 else 3000000) : ℝ)⁻¹ * (max (1 - ((1-p.1)/(7/8))^2 - ((1-p.2)/0.88)^6) 0) ^ (2*j) * (Submission.Lib.CliffordAngular.Angular.dt^[j] (if b then (fun y : ℝ × ℝ => (2*y.1*(1-y.1)+3/1000) * Submission.Lib.CliffordAngular.Angular.dr E y) else Submission.Lib.CliffordAngular.Angular.dt E)) p| ≤ 1)
```

- import: `import Submission.Obl.Clifford__cornerCascadeLow`
- commit: `df4a662ebf4a`

## o212 `Submission.Clifford.cornerCascadeHigh`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripMaximum, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport, Submission.Lib.CliffordTriangle, Submission.Lib.CliffordWindow
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^30 → Submission.Lib.CliffordStripDrive.Slow U → Submission.Lib.CliffordStripDrive.mass U ≤ 7e-36 → ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 7/8 < x.1 → 3*x.1 < 4*|x.2| → |x.2| * (Submission.Lib.CliffordStripDrive.allowance 3 / 2) / 3 ≤ ‖iteratedFDeriv ℝ 3 (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → Submission.Lib.CliffordStripMass.Peak U 3 x → 0.1 < |(Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dt U))) x| → ∀ E : ℝ × ℝ → ℝ, E = Submission.Lib.CliffordTriangle.Triangle.shape A - Submission.Lib.CliffordWindow.center → (∀ b : Bool, ∀ j : ℕ, j ≤ 2 → ∀ p ∈ Submission.Lib.CliffordStripMaximum.region (1/8), |(if j = 0 then (if b then 0.00025 else 0.0001) else if j = 1 then (if b then 0.022 else 0.035) else if j = 2 then (if b then 4.5 else 11) else if j = 3 then (if b then 1200 else 4100) else (if b then 700000 else 3000000) : ℝ)⁻¹ * (max (1 - ((1-p.1)/(7/8))^2 - ((1-p.2)/0.88)^6) 0) ^ (2*j) * (Submission.Lib.CliffordAngular.Angular.dt^[j] (if b then (fun y : ℝ × ℝ => (2*y.1*(1-y.1)+3/1000) * Submission.Lib.CliffordAngular.Angular.dr E y) else Submission.Lib.CliffordAngular.Angular.dt E)) p| ≤ 1) → (∀ b : Bool, ∀ j : ℕ, j ≤ 4 → ∀ p ∈ Submission.Lib.CliffordStripMaximum.region (1/8), |(if j = 0 then (if b then 0.00025 else 0.0001) else if j = 1 then (if b then 0.022 else 0.035) else if j = 2 then (if b then 4.5 else 11) else if j = 3 then (if b then 1200 else 4100) else (if b then 700000 else 3000000) : ℝ)⁻¹ * (max (1 - ((1-p.1)/(7/8))^2 - ((1-p.2)/0.88)^6) 0) ^ (2*j) * (Submission.Lib.CliffordAngular.Angular.dt^[j] (if b then (fun y : ℝ × ℝ => (2*y.1*(1-y.1)+3/1000) * Submission.Lib.CliffordAngular.Angular.dr E y) else Submission.Lib.CliffordAngular.Angular.dt E)) p| ≤ 1)
```

- import: `import Submission.Obl.Clifford__cornerCascadeHigh`
- commit: `892ecf62fcbe`

## o213 `Submission.Clifford.cornerLinearThird`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripMaximum, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport, Submission.Lib.CliffordTriangle, Submission.Lib.CliffordWindow
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^30 → Submission.Lib.CliffordStripDrive.Slow U → Submission.Lib.CliffordStripDrive.mass U ≤ 7e-36 → ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 7/8 < x.1 → 3*x.1 < 4*|x.2| → |x.2| * (Submission.Lib.CliffordStripDrive.allowance 3 / 2) / 3 ≤ ‖iteratedFDeriv ℝ 3 (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → Submission.Lib.CliffordStripMass.Peak U 3 x → ∀ E : ℝ × ℝ → ℝ, E = Submission.Lib.CliffordTriangle.Triangle.shape A - Submission.Lib.CliffordWindow.center → (∀ b : Bool, ∀ j : ℕ, j ≤ 4 → ∀ p ∈ Submission.Lib.CliffordStripMaximum.region (1/8), |(if j = 0 then (if b then 0.00025 else 0.0001) else if j = 1 then (if b then 0.022 else 0.035) else if j = 2 then (if b then 4.5 else 11) else if j = 3 then (if b then 1200 else 4100) else (if b then 700000 else 3000000) : ℝ)⁻¹ * (max (1 - ((1-p.1)/(7/8))^2 - ((1-p.2)/0.88)^6) 0) ^ (2*j) * (Submission.Lib.CliffordAngular.Angular.dt^[j] (if b then (fun y : ℝ × ℝ => (2*y.1*(1-y.1)+3/1000) * Submission.Lib.CliffordAngular.Angular.dr E y) else Submission.Lib.CliffordAngular.Angular.dt E)) p| ≤ 1) → |(Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dt U))) x| ≤ 0.1
```

- import: `import Submission.Obl.Clifford__cornerLinearThird`
- commit: `08155d9c5826`

## o143 `Submission.Clifford.cornerRayAngularSecond`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordRayRecovery, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^30 → Submission.Lib.CliffordStripDrive.Slow U → Submission.Lib.CliffordStripDrive.mass U ≤ 7e-36 → ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 7/8 < x.1 → 3*x.1 < 4*|x.2| → |x.2| * (Submission.Lib.CliffordStripDrive.allowance 3 / 2) / 3 ≤ ‖iteratedFDeriv ℝ 3 (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → Submission.Lib.CliffordStripMass.Peak U 3 x → |(Submission.Lib.CliffordRayRecovery.E (x.2 / x.1) (Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dt U))) x| ≤ 0.5
```

- import: `import Submission.Obl.Clifford__cornerRayAngularSecond`
- commit: `67b64fb94e3d`

## o217 `Submission.Clifford.cornerRayBackgroundJets`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordRayRecovery, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport, Submission.Lib.CliffordTriangle, Submission.Lib.CliffordWindow
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^30 → Submission.Lib.CliffordStripDrive.Slow U → Submission.Lib.CliffordStripDrive.mass U ≤ 7e-36 → ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 7/8 < x.1 → 3*x.1 < 4*|x.2| → |x.2| * (Submission.Lib.CliffordStripDrive.allowance 3 / 2) / 3 ≤ ‖iteratedFDeriv ℝ 3 (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → Submission.Lib.CliffordStripMass.Peak U 3 x → 0.5 < |(Submission.Lib.CliffordRayRecovery.E (x.2 / x.1) (Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dt U))) x| → ∀ (dr dt : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ) (b : ℝ × ℝ → ℝ), dr = Submission.Lib.CliffordAngular.Angular.dr → dt = Submission.Lib.CliffordAngular.Angular.dt → b = Submission.Lib.CliffordTriangle.Triangle.shape A → (∀ p : ℝ × ℝ, 0.5 < p.1 → p.1 ≤ 1 → 0.15 < p.2 → p.2 ≤ 1 → ∀ s g : ℝ, s = (1 - ((1 - p.1)/0.69)^2) * (1 - ((1 - p.2)/0.895)^5) → g = 1.03 - p.1 → g * s^2 * |dt (dr b) p - dt (dr Submission.Lib.CliffordWindow.center) p| ≤ 0.07 ∧ g * s^4 * |dt (dt (dr b)) p| ≤ 32 ∧ g * s^6 * |dt (dt (dt (dr b))) p| ≤ 22000 ∧ g * s^8 * |dt (dt (dt (dt (dr b)))) p| ≤ 28000000 ∧ s^4 * |dt (dt (dt b)) p| ≤ 115 ∧ s^6 * |dt (dt (dt (dt b))) p| ≤ 68000 ∧ s^8 * |dt (dt (dt (dt (dt b)))) p| ≤ 110000000)
```

- import: `import Submission.Obl.Clifford__cornerRayBackgroundJets`
- commit: `01574220856e`

## o218 `Submission.Clifford.cornerRayPrimitiveBounds`

```lean
-- imports: Submission.Lib.CliffordCornerCertificate, Submission.Lib.CliffordRayRecovery, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport, Submission.Lib.CliffordTriangle, Submission.Lib.CliffordWindow
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^30 → Submission.Lib.CliffordStripDrive.Slow U → Submission.Lib.CliffordStripDrive.mass U ≤ 7e-36 → ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 7/8 < x.1 → 3*x.1 < 4*|x.2| → |x.2| * (Submission.Lib.CliffordStripDrive.allowance 3 / 2) / 3 ≤ ‖iteratedFDeriv ℝ 3 (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → Submission.Lib.CliffordStripMass.Peak U 3 x → 0.5 < |(Submission.Lib.CliffordRayRecovery.E (x.2 / x.1) (Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dt U))) x| → ∀ (dr dt : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ) (b : ℝ × ℝ → ℝ), dr = Submission.Lib.CliffordAngular.Angular.dr → dt = Submission.Lib.CliffordAngular.Angular.dt → b = Submission.Lib.CliffordTriangle.Triangle.shape A → (∀ p : ℝ × ℝ, 0.5 < p.1 → p.1 ≤ 1 → 0.15 < p.2 → p.2 ≤ 1 → ∀ s g : ℝ, s = (1 - ((1 - p.1)/0.69)^2) * (1 - ((1 - p.2)/0.895)^5) → g = 1.03 - p.1 → g * s^2 * |dt (dr b) p - dt (dr Submission.Lib.CliffordWindow.center) p| ≤ 0.07 ∧ g * s^4 * |dt (dt (dr b)) p| ≤ 32 ∧ g * s^6 * |dt (dt (dt (dr b))) p| ≤ 22000 ∧ g * s^8 * |dt (dt (dt (dt (dr b)))) p| ≤ 28000000 ∧ s^4 * |dt (dt (dt b)) p| ≤ 115 ∧ s^6 * |dt (dt (dt (dt b))) p| ≤ 68000 ∧ s^8 * |dt (dt (dt (dt (dt b)))) p| ≤ 110000000) → (∀ p ∈ Submission.Lib.CliffordStripMaximum.region (1/2), 1/3 < |p.2| → |Submission.Lib.CliffordCornerCertificate.RayCommutation.signed U p| ≤ 5e-11 ∧ Submission.Lib.CliffordCornerCertificate.AngularBernstein.cut p ^ 2 * |dt (Submission.Lib.CliffordCornerCertificate.RayCommutation.signed U) p| ≤ 2e-8 ∧ Submission.Lib.CliffordCornerCertificate.AngularBernstein.cut p ^ 4 * |dt (dt (Submission.Lib.CliffordCornerCertificate.RayCommutation.signed U)) p| ≤ 1.5e-5)
```

- import: `import Submission.Obl.Clifford__cornerRayPrimitiveBounds`
- commit: `a9f4d9775548`

## o219 `Submission.Clifford.cornerRayFirstAngular`

```lean
-- imports: Submission.Lib.CliffordCornerCertificate, Submission.Lib.CliffordRayRecovery, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport, Submission.Lib.CliffordTriangle, Submission.Lib.CliffordWindow
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^30 → Submission.Lib.CliffordStripDrive.Slow U → Submission.Lib.CliffordStripDrive.mass U ≤ 7e-36 → ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 7/8 < x.1 → 3*x.1 < 4*|x.2| → |x.2| * (Submission.Lib.CliffordStripDrive.allowance 3 / 2) / 3 ≤ ‖iteratedFDeriv ℝ 3 (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → Submission.Lib.CliffordStripMass.Peak U 3 x → 0.5 < |(Submission.Lib.CliffordRayRecovery.E (x.2 / x.1) (Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dt U))) x| → ∀ (dr dt : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ) (b : ℝ × ℝ → ℝ), dr = Submission.Lib.CliffordAngular.Angular.dr → dt = Submission.Lib.CliffordAngular.Angular.dt → b = Submission.Lib.CliffordTriangle.Triangle.shape A → (∀ p : ℝ × ℝ, 0.5 < p.1 → p.1 ≤ 1 → 0.15 < p.2 → p.2 ≤ 1 → ∀ s g : ℝ, s = (1 - ((1 - p.1)/0.69)^2) * (1 - ((1 - p.2)/0.895)^5) → g = 1.03 - p.1 → g * s^2 * |dt (dr b) p - dt (dr Submission.Lib.CliffordWindow.center) p| ≤ 0.07 ∧ g * s^4 * |dt (dt (dr b)) p| ≤ 32 ∧ g * s^6 * |dt (dt (dt (dr b))) p| ≤ 22000 ∧ g * s^8 * |dt (dt (dt (dt (dr b)))) p| ≤ 28000000 ∧ s^4 * |dt (dt (dt b)) p| ≤ 115 ∧ s^6 * |dt (dt (dt (dt b))) p| ≤ 68000 ∧ s^8 * |dt (dt (dt (dt (dt b)))) p| ≤ 110000000) → (∀ p ∈ Submission.Lib.CliffordStripMaximum.region (1/2), 1/3 < |p.2| → |Submission.Lib.CliffordCornerCertificate.RayCommutation.signed U p| ≤ 5e-11 ∧ Submission.Lib.CliffordCornerCertificate.AngularBernstein.cut p ^ 2 * |dt (Submission.Lib.CliffordCornerCertificate.RayCommutation.signed U) p| ≤ 2e-8 ∧ Submission.Lib.CliffordCornerCertificate.AngularBernstein.cut p ^ 4 * |dt (dt (Submission.Lib.CliffordCornerCertificate.RayCommutation.signed U)) p| ≤ 1.5e-5) → (∀ p ∈ Submission.Lib.CliffordStripMaximum.region (1/2), 0.45 ≤ |p.2| → Submission.Lib.CliffordCornerCertificate.AngularBernstein.cut p ^ 2 * |dt (dr (Submission.Lib.CliffordCornerCertificate.RayCommutation.signed U)) p| ≤ 588 * 5e-7)
```

- import: `import Submission.Obl.Clifford__cornerRayFirstAngular`
- commit: `5b64934c36e6`

## o220 `Submission.Clifford.cornerRaySecondContact`

```lean
-- imports: Submission.Lib.CliffordCornerCertificate, Submission.Lib.CliffordRayRecovery, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport, Submission.Lib.CliffordTriangle, Submission.Lib.CliffordWindow
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^30 → Submission.Lib.CliffordStripDrive.Slow U → Submission.Lib.CliffordStripDrive.mass U ≤ 7e-36 → ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 7/8 < x.1 → 3*x.1 < 4*|x.2| → |x.2| * (Submission.Lib.CliffordStripDrive.allowance 3 / 2) / 3 ≤ ‖iteratedFDeriv ℝ 3 (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → Submission.Lib.CliffordStripMass.Peak U 3 x → 0.5 < |(Submission.Lib.CliffordRayRecovery.E (x.2 / x.1) (Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dt U))) x| → ∀ (dr dt : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ) (b : ℝ × ℝ → ℝ), dr = Submission.Lib.CliffordAngular.Angular.dr → dt = Submission.Lib.CliffordAngular.Angular.dt → b = Submission.Lib.CliffordTriangle.Triangle.shape A → (∀ p : ℝ × ℝ, 0.5 < p.1 → p.1 ≤ 1 → 0.15 < p.2 → p.2 ≤ 1 → ∀ s g : ℝ, s = (1 - ((1 - p.1)/0.69)^2) * (1 - ((1 - p.2)/0.895)^5) → g = 1.03 - p.1 → g * s^2 * |dt (dr b) p - dt (dr Submission.Lib.CliffordWindow.center) p| ≤ 0.07 ∧ g * s^4 * |dt (dt (dr b)) p| ≤ 32 ∧ g * s^6 * |dt (dt (dt (dr b))) p| ≤ 22000 ∧ g * s^8 * |dt (dt (dt (dt (dr b)))) p| ≤ 28000000 ∧ s^4 * |dt (dt (dt b)) p| ≤ 115 ∧ s^6 * |dt (dt (dt (dt b))) p| ≤ 68000 ∧ s^8 * |dt (dt (dt (dt (dt b)))) p| ≤ 110000000) → (∀ p ∈ Submission.Lib.CliffordStripMaximum.region (1/2), 1/3 < |p.2| → |Submission.Lib.CliffordCornerCertificate.RayCommutation.signed U p| ≤ 5e-11 ∧ Submission.Lib.CliffordCornerCertificate.AngularBernstein.cut p ^ 2 * |dt (Submission.Lib.CliffordCornerCertificate.RayCommutation.signed U) p| ≤ 2e-8 ∧ Submission.Lib.CliffordCornerCertificate.AngularBernstein.cut p ^ 4 * |dt (dt (Submission.Lib.CliffordCornerCertificate.RayCommutation.signed U)) p| ≤ 1.5e-5) → (∀ p ∈ Submission.Lib.CliffordStripMaximum.region (1/2), 0.45 ≤ |p.2| → Submission.Lib.CliffordCornerCertificate.AngularBernstein.cut p ^ 2 * |dt (dr (Submission.Lib.CliffordCornerCertificate.RayCommutation.signed U)) p| ≤ 588 * 5e-7) → (∀ ε : ℝ, |ε| = 1 → ∀ y ∈ Submission.Lib.CliffordStripMaximum.region (1/2), 0.54 < y.1 → 0.45 < |y.2| → 300 + 147000000 * ((y.2 - y.2^3/3) - (x.2/x.1 - (x.2/x.1)^3/3))^4 < Submission.Lib.CliffordCornerCertificate.AngularBernstein.cut y ^ 2 * (ε / (588 * 5e-7) * dt (Submission.Lib.CliffordCornerCertificate.AngularBernstein.next (dr (Submission.Lib.CliffordCornerCertificate.RayCommutation.signed U))) y) → ¬ IsMaxOn (fun q : ℝ × ℝ => Submission.Lib.CliffordCornerCertificate.AngularBernstein.cut q ^ 2 * (ε / (588 * 5e-7) * dt (Submission.Lib.CliffordCornerCertificate.AngularBernstein.next (dr (Submission.Lib.CliffordCornerCertificate.RayCommutation.signed U))) q) + 18 * (ε / (588 * 5e-7) * Submission.Lib.CliffordCornerCertificate.AngularBernstein.next (dr (Submission.Lib.CliffordCornerCertificate.RayCommutation.signed U)) q - 3 * q.2)^2 - 147000000 * ((q.2 - q.2^3/3) - (x.2/x.1 - (x.2/x.1)^3/3))^4) (Submission.Lib.CliffordStripMaximum.region (1/2)) y)
```

- import: `import Submission.Obl.Clifford__cornerRaySecondContact`
- commit: `c1f671522c8c`

## o144 `Submission.Clifford.cornerRaySecondAngular`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordRayRecovery, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^30 → Submission.Lib.CliffordStripDrive.Slow U → Submission.Lib.CliffordStripDrive.mass U ≤ 7e-36 → ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 7/8 < x.1 → 3*x.1 < 4*|x.2| → |x.2| * (Submission.Lib.CliffordStripDrive.allowance 3 / 2) / 3 ≤ ‖iteratedFDeriv ℝ 3 (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → Submission.Lib.CliffordStripMass.Peak U 3 x → |(Submission.Lib.CliffordRayRecovery.E (x.2 / x.1) (Submission.Lib.CliffordRayRecovery.E (x.2 / x.1) (Submission.Lib.CliffordAngular.Angular.dt U))) x| ≤ 2
```

- import: `import Submission.Obl.Clifford__cornerRaySecondAngular`
- commit: `8b6e931c5d1e`

## o214 `Submission.Clifford.cornerRayTransport`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordProfile, Submission.Lib.CliffordRayChord, Submission.Lib.CliffordRayRecovery, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^30 → Submission.Lib.CliffordStripDrive.Slow U → Submission.Lib.CliffordStripDrive.mass U ≤ 7e-36 → ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 7/8 < x.1 → 3*x.1 < 4*|x.2| → |x.2| * (Submission.Lib.CliffordStripDrive.allowance 3 / 2) / 3 ≤ ‖iteratedFDeriv ℝ 3 (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → Submission.Lib.CliffordStripMass.Peak U 3 x → 2 < |(Submission.Lib.CliffordRayRecovery.E (x.2 / x.1) (Submission.Lib.CliffordRayRecovery.E (x.2 / x.1) (Submission.Lib.CliffordAngular.Angular.dt U))) x| → ∀ r ∈ Set.Ioc (7/10:ℝ) 1, ∀ z y : ℝ, -1 ≤ y → y < z → z ≤ 1 → ∀ v g g₁ g₂ : ℝ, v = (1-r)/0.3 → g = 1 - v^3*(2-v) → g₁ = (6*v^2 - 4*v^3)/0.3 → g₂ = -12*v*(1-v)/0.09 → z - y ≤ 0.0125*g^2 → (Submission.Lib.CliffordTriangle.Cylinder.radial (Submission.Lib.CliffordProfile.scale k) r*(6*g₁^2 - 2*g*g₂) - 2*g*g₁*(Submission.Lib.CliffordRayChord.RadialRow.reduced (Submission.Lib.CliffordProfile.scale k) f t A (r,z)).b)*(z-y) + g^2*((Submission.Lib.CliffordRayChord.RadialRow.reduced (Submission.Lib.CliffordProfile.scale k) f t A (r,z)).w - (Submission.Lib.CliffordRayChord.RadialRow.reduced (Submission.Lib.CliffordProfile.scale k) f t A (r,y)).w) - 4*g*g₁*Submission.Lib.CliffordTriangle.Cylinder.radial (Submission.Lib.CliffordProfile.scale k) r*(Submission.Lib.CliffordRayChord.RadialRow.tilt A (r,z) - Submission.Lib.CliffordRayChord.RadialRow.tilt A (r,y)) + 1.5*g^4*(50*|(Submission.Lib.CliffordRayChord.RadialRow.reduced (Submission.Lib.CliffordProfile.scale k) f t A (r,z)).b - (Submission.Lib.CliffordRayChord.RadialRow.reduced (Submission.Lib.CliffordProfile.scale k) f t A (r,y)).b| + 0.005*|(Submission.Lib.CliffordRayChord.RadialRow.reduced (Submission.Lib.CliffordProfile.scale k) f t A (r,z)).c - (Submission.Lib.CliffordRayChord.RadialRow.reduced (Submission.Lib.CliffordProfile.scale k) f t A (r,y)).c| + 0.01*max (Submission.Lib.CliffordRayChord.RadialRow.reduced (Submission.Lib.CliffordProfile.scale k) f t A (r,z)).c 0) ≤ 16*(Submission.Lib.CliffordRayChord.RadialRow.residual (Submission.Lib.CliffordProfile.scale k) A (r,z) + Submission.Lib.CliffordRayChord.RadialRow.residual (Submission.Lib.CliffordProfile.scale k) A (r,y))
```

- import: `import Submission.Obl.Clifford__cornerRayTransport`
- commit: `91082f04c969`

## o215 `Submission.Clifford.cornerRayMixedRows`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordProfile, Submission.Lib.CliffordRayChord, Submission.Lib.CliffordRayRecovery, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^30 → Submission.Lib.CliffordStripDrive.Slow U → Submission.Lib.CliffordStripDrive.mass U ≤ 7e-36 → ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 7/8 < x.1 → 3*x.1 < 4*|x.2| → |x.2| * (Submission.Lib.CliffordStripDrive.allowance 3 / 2) / 3 ≤ ‖iteratedFDeriv ℝ 3 (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → Submission.Lib.CliffordStripMass.Peak U 3 x → 2 < |(Submission.Lib.CliffordRayRecovery.E (x.2 / x.1) (Submission.Lib.CliffordRayRecovery.E (x.2 / x.1) (Submission.Lib.CliffordAngular.Angular.dt U))) x| → ∀ r ∈ Set.Ioc (7/10:ℝ) 1, ∀ z y : ℝ, -1 ≤ y → y < z → z ≤ 1 → ∀ v g : ℝ, v = (1-r)/0.3 → g = 1 - v^3*(2-v) → z - y ≤ 0.0125*g^2 → 1.5*g^4*(0.005001*(|(Submission.Lib.CliffordRayChord.RadialRow.reduced (Submission.Lib.CliffordProfile.scale k) f t A (r,z)).mix| + |(Submission.Lib.CliffordRayChord.RadialRow.reduced (Submission.Lib.CliffordProfile.scale k) f t A (r,y)).mix| + |(Submission.Lib.CliffordRayChord.RadialRow.reduced (Submission.Lib.CliffordProfile.scale k) f t A (r,z)).ang| + |(Submission.Lib.CliffordRayChord.RadialRow.reduced (Submission.Lib.CliffordProfile.scale k) f t A (r,y)).ang|)) ≤ 2*(Submission.Lib.CliffordRayChord.RadialRow.residual (Submission.Lib.CliffordProfile.scale k) A (r,z) + Submission.Lib.CliffordRayChord.RadialRow.residual (Submission.Lib.CliffordProfile.scale k) A (r,y))
```

- import: `import Submission.Obl.Clifford__cornerRayMixedRows`
- commit: `9caf18de8e50`

## o216 `Submission.Clifford.cornerRayLowerRows`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordProfile, Submission.Lib.CliffordRayChord, Submission.Lib.CliffordRayRecovery, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^30 → Submission.Lib.CliffordStripDrive.Slow U → Submission.Lib.CliffordStripDrive.mass U ≤ 7e-36 → ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 7/8 < x.1 → 3*x.1 < 4*|x.2| → |x.2| * (Submission.Lib.CliffordStripDrive.allowance 3 / 2) / 3 ≤ ‖iteratedFDeriv ℝ 3 (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → Submission.Lib.CliffordStripMass.Peak U 3 x → 2 < |(Submission.Lib.CliffordRayRecovery.E (x.2 / x.1) (Submission.Lib.CliffordRayRecovery.E (x.2 / x.1) (Submission.Lib.CliffordAngular.Angular.dt U))) x| → ∀ r ∈ Set.Ioc (7/10:ℝ) 1, ∀ z y : ℝ, -1 ≤ y → y < z → z ≤ 1 → ∀ v g : ℝ, v = (1-r)/0.3 → g = 1 - v^3*(2-v) → z - y ≤ 0.0125*g^2 → 1.5*g^4*(|(Submission.Lib.CliffordRayChord.RadialRow.reduced (Submission.Lib.CliffordProfile.scale k) f t A (r,z)).src - (Submission.Lib.CliffordRayChord.RadialRow.reduced (Submission.Lib.CliffordProfile.scale k) f t A (r,y)).src| + (|(Submission.Lib.CliffordRayChord.RadialRow.reduced (Submission.Lib.CliffordProfile.scale k) f t A (r,z)).rad| * (0.005001*(z-y)) + |(Submission.Lib.CliffordRayChord.RadialRow.reduced (Submission.Lib.CliffordProfile.scale k) f t A (r,z)).rad - (Submission.Lib.CliffordRayChord.RadialRow.reduced (Submission.Lib.CliffordProfile.scale k) f t A (r,y)).rad| * 5e-7) + (|(Submission.Lib.CliffordRayChord.RadialRow.reduced (Submission.Lib.CliffordProfile.scale k) f t A (r,z)).lat| * (0.005001*(z-y)) + |(Submission.Lib.CliffordRayChord.RadialRow.reduced (Submission.Lib.CliffordProfile.scale k) f t A (r,z)).lat - (Submission.Lib.CliffordRayChord.RadialRow.reduced (Submission.Lib.CliffordProfile.scale k) f t A (r,y)).lat| * 1e-6) + (|(Submission.Lib.CliffordRayChord.RadialRow.reduced (Submission.Lib.CliffordProfile.scale k) f t A (r,z)).val| * (1e-6*(z-y)) + |(Submission.Lib.CliffordRayChord.RadialRow.reduced (Submission.Lib.CliffordProfile.scale k) f t A (r,z)).val - (Submission.Lib.CliffordRayChord.RadialRow.reduced (Submission.Lib.CliffordProfile.scale k) f t A (r,y)).val| * 5e-7)) < 4*(Submission.Lib.CliffordRayChord.RadialRow.residual (Submission.Lib.CliffordProfile.scale k) A (r,z) + Submission.Lib.CliffordRayChord.RadialRow.residual (Submission.Lib.CliffordProfile.scale k) A (r,y))
```

- import: `import Submission.Obl.Clifford__cornerRayLowerRows`
- commit: `24de617bb8f8`

## o145 `Submission.Clifford.cornerRayThird`

```lean
-- imports: Submission.Lib.CliffordRayRecovery, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^30 → Submission.Lib.CliffordStripDrive.Slow U → Submission.Lib.CliffordStripDrive.mass U ≤ 7e-36 → ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 7/8 < x.1 → 3*x.1 < 4*|x.2| → |x.2| * (Submission.Lib.CliffordStripDrive.allowance 3 / 2) / 3 ≤ ‖iteratedFDeriv ℝ 3 (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → Submission.Lib.CliffordStripMass.Peak U 3 x → |(Submission.Lib.CliffordRayRecovery.E (x.2 / x.1) (Submission.Lib.CliffordRayRecovery.E (x.2 / x.1) (Submission.Lib.CliffordRayRecovery.E (x.2 / x.1) U))) x| ≤ 30
```

- import: `import Submission.Obl.Clifford__cornerRayThird`
- commit: `9aefc21e170d`

## o221 `Submission.Clifford.cornerRayCurvatureJets`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordRayRecovery, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport, Submission.Lib.CliffordTriangle
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^30 → Submission.Lib.CliffordStripDrive.Slow U → Submission.Lib.CliffordStripDrive.mass U ≤ 7e-36 → ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 7/8 < x.1 → 3*x.1 < 4*|x.2| → |x.2| * (Submission.Lib.CliffordStripDrive.allowance 3 / 2) / 3 ≤ ‖iteratedFDeriv ℝ 3 (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → Submission.Lib.CliffordStripMass.Peak U 3 x → 30 < |(Submission.Lib.CliffordRayRecovery.E (x.2 / x.1) (Submission.Lib.CliffordRayRecovery.E (x.2 / x.1) (Submission.Lib.CliffordRayRecovery.E (x.2 / x.1) U))) x| → ∀ q ∈ Set.Icc (5/8:ℝ) 1 ×ˢ Set.Icc (-1:ℝ) 1, |(1-((1-q.1)/0.375)^4)*Real.sqrt (Submission.Lib.CliffordTriangle.Cylinder.radial (((k:ℝ)-1)⁻¹) q.1 + 0.115^2)^2*(Submission.Lib.CliffordAngular.Angular.dr^[2] (Submission.Lib.CliffordTriangle.Triangle.shape A)) q| ≤ 0.085 ∧ |(1-((1-q.1)/0.375)^4)*0.18*Real.sqrt (1-q.2^2)*Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dr^[1] (Submission.Lib.CliffordTriangle.Triangle.shape A)) q| ≤ 0.085 ∧ |(1-((1-q.1)/0.375)^4)^2*Real.sqrt (Submission.Lib.CliffordTriangle.Cylinder.radial (((k:ℝ)-1)⁻¹) q.1 + 0.115^2)^3*(Submission.Lib.CliffordAngular.Angular.dr^[3] (Submission.Lib.CliffordTriangle.Triangle.shape A)) q| ≤ 6.5 ∧ |(1-((1-q.1)/0.375)^4)^2*Real.sqrt (Submission.Lib.CliffordTriangle.Cylinder.radial (((k:ℝ)-1)⁻¹) q.1 + 0.115^2)*0.33*Real.sqrt (1-q.2^2)*Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dr^[2] (Submission.Lib.CliffordTriangle.Triangle.shape A)) q| ≤ 6.5 ∧ (17/24 ≤ q.1 → |Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dr^[1] (Submission.Lib.CliffordTriangle.Triangle.shape A)) q| ≤ 20)
```

- import: `import Submission.Obl.Clifford__cornerRayCurvatureJets`
- commit: `a8a22323dc59`

## o222 `Submission.Clifford.cornerRayHigherJets`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordRayRecovery, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport, Submission.Lib.CliffordTriangle
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^30 → Submission.Lib.CliffordStripDrive.Slow U → Submission.Lib.CliffordStripDrive.mass U ≤ 7e-36 → ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 7/8 < x.1 → 3*x.1 < 4*|x.2| → |x.2| * (Submission.Lib.CliffordStripDrive.allowance 3 / 2) / 3 ≤ ‖iteratedFDeriv ℝ 3 (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → Submission.Lib.CliffordStripMass.Peak U 3 x → 30 < |(Submission.Lib.CliffordRayRecovery.E (x.2 / x.1) (Submission.Lib.CliffordRayRecovery.E (x.2 / x.1) (Submission.Lib.CliffordRayRecovery.E (x.2 / x.1) U))) x| → (∀ q ∈ Set.Icc (5/8:ℝ) 1 ×ˢ Set.Icc (-1:ℝ) 1, |(1-((1-q.1)/0.375)^4)*Real.sqrt (Submission.Lib.CliffordTriangle.Cylinder.radial (((k:ℝ)-1)⁻¹) q.1 + 0.115^2)^2*(Submission.Lib.CliffordAngular.Angular.dr^[2] (Submission.Lib.CliffordTriangle.Triangle.shape A)) q| ≤ 0.085 ∧ |(1-((1-q.1)/0.375)^4)*0.18*Real.sqrt (1-q.2^2)*Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dr^[1] (Submission.Lib.CliffordTriangle.Triangle.shape A)) q| ≤ 0.085 ∧ |(1-((1-q.1)/0.375)^4)^2*Real.sqrt (Submission.Lib.CliffordTriangle.Cylinder.radial (((k:ℝ)-1)⁻¹) q.1 + 0.115^2)^3*(Submission.Lib.CliffordAngular.Angular.dr^[3] (Submission.Lib.CliffordTriangle.Triangle.shape A)) q| ≤ 6.5 ∧ |(1-((1-q.1)/0.375)^4)^2*Real.sqrt (Submission.Lib.CliffordTriangle.Cylinder.radial (((k:ℝ)-1)⁻¹) q.1 + 0.115^2)*0.33*Real.sqrt (1-q.2^2)*Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dr^[2] (Submission.Lib.CliffordTriangle.Triangle.shape A)) q| ≤ 6.5 ∧ (17/24 ≤ q.1 → |Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dr^[1] (Submission.Lib.CliffordTriangle.Triangle.shape A)) q| ≤ 20)) → ∀ q ∈ Set.Icc (5/8:ℝ) 1 ×ˢ Set.Icc (-1:ℝ) 1, |(1-((1-q.1)/0.375)^4)^3*Real.sqrt (Submission.Lib.CliffordTriangle.Cylinder.radial (((k:ℝ)-1)⁻¹) q.1 + 0.115^2)^4*(Submission.Lib.CliffordAngular.Angular.dr^[4] (Submission.Lib.CliffordTriangle.Triangle.shape A)) q| ≤ 750 ∧ |(1-((1-q.1)/0.375)^4)^3*Real.sqrt (Submission.Lib.CliffordTriangle.Cylinder.radial (((k:ℝ)-1)⁻¹) q.1 + 0.115^2)^2*0.4*Real.sqrt (1-q.2^2)*Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dr^[3] (Submission.Lib.CliffordTriangle.Triangle.shape A)) q| ≤ 750 ∧ |(1-((1-q.1)/0.375)^4)^4*Real.sqrt (Submission.Lib.CliffordTriangle.Cylinder.radial (((k:ℝ)-1)⁻¹) q.1 + 0.115^2)^5*(Submission.Lib.CliffordAngular.Angular.dr^[5] (Submission.Lib.CliffordTriangle.Triangle.shape A)) q| ≤ 130000 ∧ |(1-((1-q.1)/0.375)^4)^4*Real.sqrt (Submission.Lib.CliffordTriangle.Cylinder.radial (((k:ℝ)-1)⁻¹) q.1 + 0.115^2)^3*0.43*Real.sqrt (1-q.2^2)*Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dr^[4] (Submission.Lib.CliffordTriangle.Triangle.shape A)) q| ≤ 130000 ∧ (17/24 ≤ q.1 → |Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dr^[2] (Submission.Lib.CliffordTriangle.Triangle.shape A)) q| ≤ 10000)
```

- import: `import Submission.Obl.Clifford__cornerRayHigherJets`
- commit: `345dff14d76f`

## o223 `Submission.Clifford.cornerRayBalance`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordRayBernstein, Submission.Lib.CliffordRayRecovery, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripMass, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport, Submission.Lib.CliffordTriangle
∀ᶠ k : ℕ in Filter.atTop, ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A U d → Submission.Lib.CliffordStripDrive.mass U ≤ d^2/(10:ℝ)^30 → Submission.Lib.CliffordStripDrive.Slow U → Submission.Lib.CliffordStripDrive.mass U ≤ 7e-36 → ∀ x ∈ Submission.Lib.CliffordStripTrials.domain, 7/8 < x.1 → 3*x.1 < 4*|x.2| → |x.2| * (Submission.Lib.CliffordStripDrive.allowance 3 / 2) / 3 ≤ ‖iteratedFDeriv ℝ 3 (Submission.Lib.CliffordSupport.Quadratic.T U) x‖ → Submission.Lib.CliffordStripMass.Peak U 3 x → 30 < |(Submission.Lib.CliffordRayRecovery.E (x.2 / x.1) (Submission.Lib.CliffordRayRecovery.E (x.2 / x.1) (Submission.Lib.CliffordRayRecovery.E (x.2 / x.1) U))) x| → (∀ q ∈ Set.Icc (5/8:ℝ) 1 ×ˢ Set.Icc (-1:ℝ) 1, |(1-((1-q.1)/0.375)^4)*Real.sqrt (Submission.Lib.CliffordTriangle.Cylinder.radial (((k:ℝ)-1)⁻¹) q.1 + 0.115^2)^2*(Submission.Lib.CliffordAngular.Angular.dr^[2] (Submission.Lib.CliffordTriangle.Triangle.shape A)) q| ≤ 0.085 ∧ |(1-((1-q.1)/0.375)^4)*0.18*Real.sqrt (1-q.2^2)*Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dr^[1] (Submission.Lib.CliffordTriangle.Triangle.shape A)) q| ≤ 0.085 ∧ |(1-((1-q.1)/0.375)^4)^2*Real.sqrt (Submission.Lib.CliffordTriangle.Cylinder.radial (((k:ℝ)-1)⁻¹) q.1 + 0.115^2)^3*(Submission.Lib.CliffordAngular.Angular.dr^[3] (Submission.Lib.CliffordTriangle.Triangle.shape A)) q| ≤ 6.5 ∧ |(1-((1-q.1)/0.375)^4)^2*Real.sqrt (Submission.Lib.CliffordTriangle.Cylinder.radial (((k:ℝ)-1)⁻¹) q.1 + 0.115^2)*0.33*Real.sqrt (1-q.2^2)*Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dr^[2] (Submission.Lib.CliffordTriangle.Triangle.shape A)) q| ≤ 6.5 ∧ (17/24 ≤ q.1 → |Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dr^[1] (Submission.Lib.CliffordTriangle.Triangle.shape A)) q| ≤ 20)) → (∀ q ∈ Set.Icc (5/8:ℝ) 1 ×ˢ Set.Icc (-1:ℝ) 1, |(1-((1-q.1)/0.375)^4)^3*Real.sqrt (Submission.Lib.CliffordTriangle.Cylinder.radial (((k:ℝ)-1)⁻¹) q.1 + 0.115^2)^4*(Submission.Lib.CliffordAngular.Angular.dr^[4] (Submission.Lib.CliffordTriangle.Triangle.shape A)) q| ≤ 750 ∧ |(1-((1-q.1)/0.375)^4)^3*Real.sqrt (Submission.Lib.CliffordTriangle.Cylinder.radial (((k:ℝ)-1)⁻¹) q.1 + 0.115^2)^2*0.4*Real.sqrt (1-q.2^2)*Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dr^[3] (Submission.Lib.CliffordTriangle.Triangle.shape A)) q| ≤ 750 ∧ |(1-((1-q.1)/0.375)^4)^4*Real.sqrt (Submission.Lib.CliffordTriangle.Cylinder.radial (((k:ℝ)-1)⁻¹) q.1 + 0.115^2)^5*(Submission.Lib.CliffordAngular.Angular.dr^[5] (Submission.Lib.CliffordTriangle.Triangle.shape A)) q| ≤ 130000 ∧ |(1-((1-q.1)/0.375)^4)^4*Real.sqrt (Submission.Lib.CliffordTriangle.Cylinder.radial (((k:ℝ)-1)⁻¹) q.1 + 0.115^2)^3*0.43*Real.sqrt (1-q.2^2)*Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dr^[4] (Submission.Lib.CliffordTriangle.Triangle.shape A)) q| ≤ 130000 ∧ (17/24 ≤ q.1 → |Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dr^[2] (Submission.Lib.CliffordTriangle.Triangle.shape A)) q| ≤ 10000)) → ∀ l : ℝ, l = ((k:ℝ)-1)⁻¹ → ∀ p ∈ Submission.Lib.CliffordRayBernstein.Commute.cap, 17/24 < p.1 → 5/12 < |p.2| → 0 < Submission.Lib.CliffordRayBernstein.cut (Submission.Lib.CliffordRayBernstein.chart x) p → Submission.Lib.CliffordRayBernstein.Commute.Pass (Submission.Lib.CliffordRayBernstein.Commute.seriesAt (Submission.Lib.CliffordRayBernstein.Commute.coeff l f t A d) p) p (Submission.Lib.CliffordRayBernstein.cut (Submission.Lib.CliffordRayBernstein.chart x) p) (Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordRayBernstein.cut (Submission.Lib.CliffordRayBernstein.chart x)) p)
```

- import: `import Submission.Obl.Clifford__cornerRayBalance`
- commit: `ab3e2a51b188`

## o077 `Submission.Clifford.stripDrivenStep`

```lean
-- imports: Submission.Lib.CliffordStripDrive
∀ k : ℕ, 2 ≤ k → ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude A → Submission.Lib.CliffordStripDrive.Near a A (1-t) → Submission.Lib.CliffordStripDrive.Solves k f t A → Submission.Lib.CliffordStripDrive.TrivialKernel k f t A → ∃ V : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Linearized k f t A V 1 ∧ ∃ s : ℝ, 0 < s ∧ s ≤ t ∧ ∃ B : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude B ∧ Submission.Lib.CliffordStripDrive.Solves k f (t-s) B ∧ Submission.Lib.CliffordStripDrive.Remainder A V B s
```

- import: `import Submission.Obl.Clifford__stripDrivenStep`
- commit: `8083647c833b`

## o078 `Submission.Clifford.stripDriveClosed`

```lean
-- imports: Submission.Lib.CliffordStripDrive
∀ k : ℕ, 2 ≤ k → ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → IsClosed (Submission.Lib.CliffordStripDrive.reachable k a f)
```

- import: `import Submission.Obl.Clifford__stripDriveClosed`
- commit: `755118a109c3`

## o047 `Submission.Clifford.stripSelection`

```lean
-- imports: Submission.Lib.CliffordProfile, Submission.Lib.CliffordStripTrials
∀ (c M : ℝ), 0 < c → 0 < M → ∀ k : ℕ, 2 ≤ k → (∀ b : ℕ, ∃ n : ℕ, b ≤ n ∧ Submission.Lib.CliffordStripTrials.Stage c M (Submission.Lib.CliffordProfile.scale k) n) → ∃ A : (ℝ × ℝ → ℝ), Submission.Lib.CliffordStripTrials.Low c M (Submission.Lib.CliffordProfile.scale k) A
```

- import: `import Submission.Obl.Clifford__stripSelection`
- commit: `8e0bdacd13d9`

## o048 `Submission.Clifford.stripRegularity`

```lean
-- imports: Submission.Lib.CliffordProfile, Submission.Lib.CliffordStripTrials
∀ (c M : ℝ), 0 < c → 0 < M → ∀ k : ℕ, 2 ≤ k → ∀ A : (ℝ × ℝ → ℝ), Submission.Lib.CliffordStripTrials.Low c M (Submission.Lib.CliffordProfile.scale k) A → ∃ B : (ℝ × ℝ → ℝ), Set.EqOn B A Submission.Lib.CliffordStripTrials.domain ∧ ContDiff ℝ ((⊤ : ENat) : WithTop ENat) B ∧ Submission.Lib.CliffordStripTrials.Low c M (Submission.Lib.CliffordProfile.scale k) B
```

- import: `import Submission.Obl.Clifford__stripRegularity`
- commit: `ad472c1c8c3a`

## o049 `Submission.Clifford.stripUniformJets`

```lean
-- imports: Submission.Lib.CliffordProfile, Submission.Lib.CliffordStripTrials
∀ (c M : ℝ), 0 < c → 0 < M → ∀ j : ℕ, ∃ C : ℝ, ∀ᶠ k : ℕ in Filter.atTop, ∀ A : (ℝ × ℝ → ℝ), ContDiff ℝ ((⊤ : ENat) : WithTop ENat) A → Submission.Lib.CliffordStripTrials.Low c M (Submission.Lib.CliffordProfile.scale k) A → ∀ p ∈ Submission.Lib.CliffordStripTrials.domain, ‖iteratedFDeriv ℝ j A p‖ ≤ C
```

- import: `import Submission.Obl.Clifford__stripUniformJets`
- commit: `afac085587e8`

## o050 `Submission.Clifford.stripCoincidence`

```lean
-- imports: Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordTriangle, Submission.Lib.CliffordWindow
∀ A B : (ℝ × ℝ → ℝ), Submission.Lib.CliffordTriangle.Triangle.Data A → Submission.Lib.CliffordWindow.Window A → Submission.Lib.CliffordTriangle.Triangle.Equation 0 A → Submission.Lib.CliffordTriangle.Triangle.Data B → Submission.Lib.CliffordWindow.Window B → Submission.Lib.CliffordTriangle.Triangle.Equation 0 B → Set.EqOn A B Submission.Lib.CliffordStripTrials.domain
```

- import: `import Submission.Obl.Clifford__stripCoincidence`
- commit: `61ce56a2b83f`

## o051 `Submission.Clifford.stripCompactness`

```lean
-- imports: Submission.Lib.CliffordProfile, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordTriangle, Submission.Lib.CliffordWindow
(∀ A B : (ℝ × ℝ → ℝ), Submission.Lib.CliffordTriangle.Triangle.Data A → Submission.Lib.CliffordWindow.Window A → Submission.Lib.CliffordTriangle.Triangle.Equation 0 A → Submission.Lib.CliffordTriangle.Triangle.Data B → Submission.Lib.CliffordWindow.Window B → Submission.Lib.CliffordTriangle.Triangle.Equation 0 B → Set.EqOn A B Submission.Lib.CliffordStripTrials.domain) → ∀ (c M : ℝ), 0 < c → 0 < M → ∀ A : ℕ → (ℝ × ℝ → ℝ), (∀ᶠ k : ℕ in Filter.atTop, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (A k) ∧ Submission.Lib.CliffordStripTrials.Low c M (Submission.Lib.CliffordProfile.scale k) (A k)) → (∀ j : ℕ, ∃ C : ℝ, ∀ᶠ k : ℕ in Filter.atTop, ∀ p ∈ Submission.Lib.CliffordStripTrials.domain, ‖iteratedFDeriv ℝ j (A k) p‖ ≤ C) → ∃ (G : (ℝ × ℝ → ℝ)) (B : ℕ → (ℝ × ℝ → ℝ)), Submission.Lib.CliffordTriangle.Triangle.Data G ∧ Submission.Lib.CliffordTriangle.Triangle.Equation 0 G ∧ (∀ k : ℕ, Submission.Lib.CliffordTriangle.Triangle.Data (B k)) ∧ (∀ᶠ k : ℕ in Filter.atTop, Submission.Lib.CliffordTriangle.Triangle.Equation (Submission.Lib.CliffordProfile.scale k) (B k)) ∧ ∀ (j : ℕ) (K : Set (ℝ × ℝ)), IsCompact K → TendstoUniformlyOn (fun k => iteratedFDeriv ℝ j (B k)) (iteratedFDeriv ℝ j G) Filter.atTop K
```

- import: `import Submission.Obl.Clifford__stripCompactness`
- commit: `42a2d9cd2818`

## o083 `Submission.Clifford.logStripGap`

```lean
-- imports: Submission.Lib.CliffordLogStrip
∀ (A : (ℝ × ℝ → ℝ)), Submission.Lib.CliffordLogStrip.Reference A → Submission.Lib.CliffordLogStrip.Gap A
```

- import: `import Submission.Obl.Clifford__logStripGap`
- commit: `b0428156a385`

## o084 `Submission.Clifford.logStripInverse`

```lean
-- imports: Submission.Lib.CliffordLogStrip
∀ (A : (ℝ × ℝ → ℝ)), Submission.Lib.CliffordLogStrip.Reference A → Submission.Lib.CliffordLogStrip.Gap A → ∀ (U : (ℝ × ℝ → ℝ)), Submission.Lib.CliffordLogStrip.Mild U → (∃ c : ℝ, 0 < c ∧ Submission.Lib.CliffordLogStrip.Margins c U) → ∃ Y : (ℝ × ℝ → ℝ), Submission.Lib.CliffordLogStrip.Interior Y ∧ Submission.Lib.CliffordLogStrip.Step A U Y
```

- import: `import Submission.Obl.Clifford__logStripInverse`
- commit: `00798473fec9`

## o101 `Submission.Clifford.logStripChart`

```lean
-- imports: Submission.Lib.CliffordCylinder, Submission.Lib.CliffordLogStrip
∀ A : (ℝ × ℝ → ℝ), Submission.Lib.CliffordLogStrip.Reference A → ∀ U : (ℝ × ℝ → ℝ), Submission.Lib.CliffordLogStrip.Mild U → (∃ c : ℝ, 0 < c ∧ Submission.Lib.CliffordLogStrip.Margins c U) → ∃ P : Submission.Lib.CliffordCylinder.Problem, Submission.Lib.CliffordCylinder.Regular P ∧ Submission.Lib.CliffordCylinder.Chart A U P
```

- import: `import Submission.Obl.Clifford__logStripChart`
- commit: `2d4c403b476a`

## o102 `Submission.Clifford.logStripStage`

```lean
-- imports: Submission.Lib.CliffordCylinder
∀ P : Submission.Lib.CliffordCylinder.Problem, Submission.Lib.CliffordCylinder.Regular P → ∀ n : ℕ, ∃ (t : ℝ) (f : (ℝ × ℝ → ℝ)), Submission.Lib.CliffordCylinder.Stage P n t f
```

- import: `import Submission.Obl.Clifford__logStripStage`
- commit: `15364322f0ad`

## o103 `Submission.Clifford.logStripSlices`

```lean
-- imports: Submission.Lib.CliffordCylinder
∀ P : Submission.Lib.CliffordCylinder.Problem, Submission.Lib.CliffordCylinder.Regular P → ∀ (t : ℕ → ℝ) (f : (ℕ → ℝ × ℝ → ℝ)), Submission.Lib.CliffordCylinder.Stages P t f → Submission.Lib.CliffordCylinder.Estimates t f
```

- import: `import Submission.Obl.Clifford__logStripSlices`
- commit: `739b1f1539ad`

## o104 `Submission.Clifford.logStripLimit`

```lean
-- imports: Submission.Lib.CliffordCylinder
∀ P : Submission.Lib.CliffordCylinder.Problem, Submission.Lib.CliffordCylinder.Regular P → ∀ (t : ℕ → ℝ) (f : (ℕ → ℝ × ℝ → ℝ)), Submission.Lib.CliffordCylinder.Stages P t f → Submission.Lib.CliffordCylinder.Captured t f → Submission.Lib.CliffordCylinder.Jets f → ∃ (s : ℝ) (F : (ℝ × ℝ → ℝ)), Submission.Lib.CliffordCylinder.Sol P s F ∧ ∀ u z : ℝ, u < 0 → ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F (u, z)
```

- import: `import Submission.Obl.Clifford__logStripLimit`
- commit: `3aab5f1bc4c5`

## o105 `Submission.Clifford.logStripRecover`

```lean
-- imports: Submission.Lib.CliffordCylinder, Submission.Lib.CliffordLogStrip
∀ A : (ℝ × ℝ → ℝ), Submission.Lib.CliffordLogStrip.Reference A → Submission.Lib.CliffordLogStrip.Gap A → ∀ U : (ℝ × ℝ → ℝ), Submission.Lib.CliffordLogStrip.Mild U → (∃ c : ℝ, 0 < c ∧ Submission.Lib.CliffordLogStrip.Margins c U) → ∀ P : Submission.Lib.CliffordCylinder.Problem, Submission.Lib.CliffordCylinder.Regular P → Submission.Lib.CliffordCylinder.Chart A U P → ∀ (s : ℝ) (F : (ℝ × ℝ → ℝ)), Submission.Lib.CliffordCylinder.Sol P s F → (∀ u z : ℝ, u < 0 → ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F (u, z)) → ∃ Y : (ℝ × ℝ → ℝ), Submission.Lib.CliffordLogStrip.Interior Y ∧ Submission.Lib.CliffordLogStrip.Step A U Y
```

- import: `import Submission.Obl.Clifford__logStripRecover`
- commit: `eae0db0095c0`

## o085 `Submission.Clifford.logStripRim`

```lean
-- imports: Submission.Lib.CliffordLogStrip
∀ (A : (ℝ × ℝ → ℝ)), Submission.Lib.CliffordLogStrip.Reference A → ∀ (U : (ℝ × ℝ → ℝ)), Submission.Lib.CliffordLogStrip.Mild U → (∃ c : ℝ, 0 < c ∧ Submission.Lib.CliffordLogStrip.Margins c U) → ∀ (Y : (ℝ × ℝ → ℝ)), Submission.Lib.CliffordLogStrip.Interior Y → Submission.Lib.CliffordLogStrip.Step A U Y → ∃ Z : (ℝ × ℝ → ℝ), Submission.Lib.CliffordLogStrip.Mild Z ∧ Set.EqOn Z Y Submission.Lib.CliffordLogStrip.inside
```

- import: `import Submission.Obl.Clifford__logStripRim`
- commit: `178e2bf4e81c`

## o112 `Submission.Clifford.logRimRadial`

```lean
-- imports: Submission.Lib.CliffordLogCollar, Submission.Lib.CliffordLogStrip
∀ (δ : ℝ) (a : (ℝ × ℝ → ℝ)), Submission.Lib.CliffordLogCollar.Germs (Submission.Lib.CliffordLogCollar.closed δ) a → (∀ p ∈ Submission.Lib.CliffordLogCollar.closed δ, 1/4 ≤ a p) → ∀ (X L : (ℝ × ℝ → ℝ)), Submission.Lib.CliffordLogCollar.Germs (Submission.Lib.CliffordLogCollar.collar δ) X → Submission.Lib.CliffordLogCollar.Germs (Submission.Lib.CliffordLogCollar.collar δ) L → ∀ n : ℕ, Submission.Lib.CliffordLogCollar.Bounded δ n X → Submission.Lib.CliffordLogCollar.Bounded δ n L → Submission.Lib.CliffordLogCollar.Bounded δ n (Submission.Lib.CliffordLogCollar.radial a (fun p => Submission.Lib.CliffordAngular.Angular.dr X p + L p)) → Submission.Lib.CliffordLogCollar.Bounded δ n (fun p => Submission.Lib.CliffordAngular.Angular.dr X p + L p)
```

- import: `import Submission.Obl.Clifford__logRimRadial`
- commit: `1e826e05ffca`

## o113 `Submission.Clifford.logRimTransfer`

```lean
-- imports: Submission.Lib.CliffordLogCollar, Submission.Lib.CliffordLogStrip
∀ (δ : ℝ) (a B c d e f : (ℝ × ℝ → ℝ)), Submission.Lib.CliffordLogCollar.Germs (Submission.Lib.CliffordLogCollar.closed δ) a → Submission.Lib.CliffordLogCollar.Germs (Submission.Lib.CliffordLogCollar.closed δ) B → Submission.Lib.CliffordLogCollar.Germs (Submission.Lib.CliffordLogCollar.closed δ) c → Submission.Lib.CliffordLogCollar.Germs (Submission.Lib.CliffordLogCollar.closed δ) d → Submission.Lib.CliffordLogCollar.Germs (Submission.Lib.CliffordLogCollar.closed δ) e → Submission.Lib.CliffordLogCollar.Germs (Submission.Lib.CliffordLogCollar.closed δ) f → ∀ (Y : (ℝ × ℝ → ℝ)), Submission.Lib.CliffordLogCollar.Germs (Submission.Lib.CliffordLogCollar.collar δ) Y → Submission.Lib.CliffordLogCollar.Equation δ a B c d e f Y → ∀ n : ℕ, Submission.Lib.CliffordLogCollar.Bounded δ n Y → Submission.Lib.CliffordLogCollar.Bounded δ n (fun p => B p * Submission.Lib.CliffordAngular.Angular.dt Y p) ∧ Submission.Lib.CliffordLogCollar.Bounded δ n (Submission.Lib.CliffordLogCollar.radial a (Submission.Lib.CliffordLogCollar.slope B Y)) ∧ (Submission.Lib.CliffordLogCollar.Bounded δ n (Submission.Lib.CliffordLogCollar.slope B Y) → Submission.Lib.CliffordLogCollar.Bounded δ (n+1) Y)
```

- import: `import Submission.Obl.Clifford__logRimTransfer`
- commit: `d4a4e6ec807f`

## o114 `Submission.Clifford.logRimExtension`

```lean
-- imports: Submission.Lib.CliffordLogCollar, Submission.Lib.CliffordLogStrip
∀ (Y : (ℝ × ℝ → ℝ)), Submission.Lib.CliffordLogStrip.Interior Y → (∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, Submission.Lib.CliffordLogCollar.Bounded δ n Y) → ∃ Z : (ℝ × ℝ → ℝ), Submission.Lib.CliffordLogStrip.Mild Z ∧ Set.EqOn Z Y Submission.Lib.CliffordLogStrip.inside
```

- import: `import Submission.Obl.Clifford__logRimExtension`
- commit: `6f8a9851ab58`

## o118 `Submission.Clifford.logGaugeTip`

```lean
-- imports: Submission.Lib.CliffordLogBudget, Submission.Lib.CliffordLogGauge, Submission.Lib.CliffordLogStrip
∀ A W : ℝ × ℝ → ℝ, Submission.Lib.CliffordLogBudget.Prepared A → Submission.Lib.CliffordLogStrip.Gap A → Submission.Lib.CliffordLogStrip.Mild W → Submission.Lib.CliffordLogBudget.Driven A W → Submission.Lib.CliffordLogGauge.Jets Submission.Lib.CliffordLogGauge.left W
```

- import: `import Submission.Obl.Clifford__logGaugeTip`
- commit: `913c0754f00d`

## o179 `Submission.Clifford.logTipSection`

```lean
-- imports: Submission.Lib.CliffordLogBudget, Submission.Lib.CliffordLogStrip
∀ A W : ℝ × ℝ → ℝ, Submission.Lib.CliffordLogBudget.Prepared A → Submission.Lib.CliffordLogStrip.Gap A → Submission.Lib.CliffordLogStrip.Mild W → Submission.Lib.CliffordLogBudget.Driven A W → ∃ U : ℝ, 3/2000 ≤ Real.exp U ∧ Real.exp U ≤ 1/500 ∧ ∀ z : ℝ, |z| ≤ 1 → |W (U,z)| ≤ 1/10^4
```

- import: `import Submission.Obl.Clifford__logTipSection`
- commit: `5672001cfe1a`

## o180 `Submission.Clifford.logTipReference`

```lean
-- imports: Submission.Lib.CliffordLogBudget, Submission.Lib.CliffordLogScale
∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordLogBudget.Prepared A → Submission.Lib.CliffordLogScale.Tame A
```

- import: `import Submission.Obl.Clifford__logTipReference`
- commit: `831ef9e2da50`

## o181 `Submission.Clifford.logTipLow`

```lean
-- imports: Submission.Lib.CliffordLogBudget, Submission.Lib.CliffordLogGauge, Submission.Lib.CliffordLogScale, Submission.Lib.CliffordLogStrip
∀ A W : ℝ × ℝ → ℝ, Submission.Lib.CliffordLogBudget.Prepared A → Submission.Lib.CliffordLogScale.Tame A → Submission.Lib.CliffordLogStrip.Mild W → Submission.Lib.CliffordLogBudget.Driven A W → ∀ u t : ℝ, Real.exp u ≤ 11/10000 → 1 ≤ t → (∀ v z : ℝ, u-1 ≤ v → Real.exp v ≤ 3/2000 → |z| ≤ 1 → |W (v,z)| ≤ 7/10^4*t) → ∀ x : ℝ, 0 < x → x < 1 → Submission.Lib.CliffordLogScale.Low (Submission.Lib.CliffordLogGauge.field W) (u,x) (t/4)
```

- import: `import Submission.Obl.Clifford__logTipLow`
- commit: `8d6a198e370f`

## o182 `Submission.Clifford.logTipDerivatives`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordLogBudget, Submission.Lib.CliffordLogGauge, Submission.Lib.CliffordLogScale, Submission.Lib.CliffordLogStrip
∀ A W : ℝ × ℝ → ℝ, Submission.Lib.CliffordLogBudget.Prepared A → Submission.Lib.CliffordLogScale.Tame A → Submission.Lib.CliffordLogStrip.Mild W → Submission.Lib.CliffordLogBudget.Driven A W → (∀ p ∈ Submission.Lib.CliffordLogGauge.patch (Set.Iic (11/10000 : ℝ)), Submission.Lib.CliffordLogScale.Low (Submission.Lib.CliffordLogGauge.field W) p (1/4)) → ∀ i j : ℕ, i+j ≤ 4 → ∀ p ∈ Submission.Lib.CliffordLogGauge.patch (Set.Iic (21/20000 : ℝ)), Submission.Lib.CliffordLogScale.Low (Submission.Lib.CliffordAngular.Angular.dr^[i] (Submission.Lib.CliffordAngular.Angular.dt^[j] (Submission.Lib.CliffordLogGauge.field W))) p ((10^7 : ℝ)^(i+j))
```

- import: `import Submission.Obl.Clifford__logTipDerivatives`
- commit: `808e194371da`

## o183 `Submission.Clifford.logTipHolder`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordLogBudget, Submission.Lib.CliffordLogGauge, Submission.Lib.CliffordLogScale, Submission.Lib.CliffordLogStrip
∀ A W : ℝ × ℝ → ℝ, Submission.Lib.CliffordLogBudget.Prepared A → Submission.Lib.CliffordLogScale.Tame A → Submission.Lib.CliffordLogStrip.Mild W → Submission.Lib.CliffordLogBudget.Driven A W → (∀ p ∈ Submission.Lib.CliffordLogGauge.patch (Set.Iic (11/10000 : ℝ)), Submission.Lib.CliffordLogScale.Low (Submission.Lib.CliffordLogGauge.field W) p (1/4)) → (∀ i j : ℕ, i+j ≤ 4 → ∀ p ∈ Submission.Lib.CliffordLogGauge.patch (Set.Iic (21/20000 : ℝ)), Submission.Lib.CliffordLogScale.Low (Submission.Lib.CliffordAngular.Angular.dr^[i] (Submission.Lib.CliffordAngular.Angular.dt^[j] (Submission.Lib.CliffordLogGauge.field W))) p ((10^7 : ℝ)^(i+j))) → Submission.Lib.CliffordLogGauge.size Submission.Lib.CliffordLogGauge.left (Submission.Lib.CliffordAngular.Angular.dr (Submission.Lib.CliffordLogGauge.field W)) 1 ∧ Submission.Lib.CliffordLogGauge.size Submission.Lib.CliffordLogGauge.left (Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordLogGauge.field W)) 1 ∧ Submission.Lib.CliffordLogGauge.size Submission.Lib.CliffordLogGauge.left (fun p => Submission.Lib.CliffordLogGauge.k p.1 ^ 2 * Submission.Lib.CliffordAngular.Angular.dr (Submission.Lib.CliffordAngular.Angular.dr (Submission.Lib.CliffordLogGauge.field W)) p) 1 ∧ Submission.Lib.CliffordLogGauge.size Submission.Lib.CliffordLogGauge.left (fun p => Submission.Lib.CliffordLogGauge.k p.1 ^ 2 * p.2 * (1-p.2) * Submission.Lib.CliffordAngular.Angular.dr (Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordLogGauge.field W)) p) 1 ∧ Submission.Lib.CliffordLogGauge.size Submission.Lib.CliffordLogGauge.left (fun p => p.2 * (1-p.2) * Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordAngular.Angular.dt (Submission.Lib.CliffordLogGauge.field W)) p) 1
```

- import: `import Submission.Obl.Clifford__logTipHolder`
- commit: `cc89323f24a3`

## o168 `Submission.Clifford.middleReferenceBounds`

```lean
-- imports: Submission.Lib.CliffordLogBudget, Submission.Lib.CliffordMiddle
∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordLogBudget.Prepared A → Submission.Lib.CliffordMiddle.Positive (Set.Icc (1/2000) (9/10)) A (fun n => 1/(10:ℝ)^(6*n)) ∧ Submission.Lib.CliffordMiddle.Top (Set.Icc (1/2000) (9/10)) A (1/10^21)
```

- import: `import Submission.Obl.Clifford__middleReferenceBounds`
- commit: `9966c5394fde`

## o234 `Submission.Clifford.middleTrialData`

```lean
-- imports: Submission.Lib.CliffordFixed, Submission.Lib.CliffordLogGauge, Submission.Lib.CliffordLogStrip, Submission.Lib.CliffordTrialChart
∃ a : ℝ × ℝ → ℝ, Submission.Lib.CliffordTrialChart.Model Submission.Lib.CliffordFixed.U a ∧ (Submission.Lib.CliffordLogStrip.Reference (fun p => a (Real.exp p.1, Real.exp p.1 * p.2)) ∧ Submission.Lib.CliffordLogStrip.Margins (1/100) (fun p => a (Real.exp p.1, Real.exp p.1 * p.2)) ∧ Submission.Lib.CliffordLogGauge.parts (fun I => Submission.Lib.CliffordLogGauge.base I (fun p => a (Real.exp p.1, Real.exp p.1 * p.2))) ∧ Submission.Lib.CliffordLogGauge.parts (fun I => Submission.Lib.CliffordLogGauge.size I (fun p => Real.sqrt (Real.exp p.1) * Submission.Lib.CliffordLogGauge.field (fun p => a (Real.exp p.1, Real.exp p.1 * p.2)) p) (6/5)))
```

- import: `import Submission.Obl.Clifford__middleTrialData`
- commit: `72064c2c72e9`

## o169 `Submission.Clifford.middleInnerValues`

```lean
-- imports: Submission.Lib.CliffordLogBudget, Submission.Lib.CliffordLogStrip, Submission.Lib.CliffordMiddle
∀ A W : ℝ × ℝ → ℝ, Submission.Lib.CliffordLogBudget.Prepared A → Submission.Lib.CliffordLogStrip.Gap A → Submission.Lib.CliffordLogStrip.Mild W → Submission.Lib.CliffordLogBudget.Driven A W → (Submission.Lib.CliffordMiddle.Positive (Set.Icc (1/2000) (9/10)) A (fun n => 1/(10:ℝ)^(6*n)) ∧ Submission.Lib.CliffordMiddle.Top (Set.Icc (1/2000) (9/10)) A (1/10^21)) → Submission.Lib.CliffordMiddle.Values (Set.Icc (1/2000) (3/100)) W (1/4)
```

- import: `import Submission.Obl.Clifford__middleInnerValues`
- commit: `549246e7fdf9`

## o170 `Submission.Clifford.middleOuterValues`

```lean
-- imports: Submission.Lib.CliffordLogBudget, Submission.Lib.CliffordLogStrip, Submission.Lib.CliffordMiddle
∀ A W : ℝ × ℝ → ℝ, Submission.Lib.CliffordLogBudget.Prepared A → Submission.Lib.CliffordLogStrip.Gap A → Submission.Lib.CliffordLogStrip.Mild W → Submission.Lib.CliffordLogBudget.Driven A W → (Submission.Lib.CliffordMiddle.Positive (Set.Icc (1/2000) (9/10)) A (fun n => 1/(10:ℝ)^(6*n)) ∧ Submission.Lib.CliffordMiddle.Top (Set.Icc (1/2000) (9/10)) A (1/10^21)) → Submission.Lib.CliffordMiddle.Values (Set.Icc (3/100) (9/10)) W (1/4)
```

- import: `import Submission.Obl.Clifford__middleOuterValues`
- commit: `e33727c03b03`

## o271 `Submission.Clifford.middleFirstRadial`

```lean
-- imports: Submission.Lib.CliffordLogBudget, Submission.Lib.CliffordLogGauge, Submission.Lib.CliffordLogPolar, Submission.Lib.CliffordLogStrip, Submission.Lib.CliffordMiddle, Submission.Lib.CliffordMiddleOrder
∀ A W : ℝ × ℝ → ℝ, Submission.Lib.CliffordLogBudget.Prepared A → Submission.Lib.CliffordLogStrip.Gap A → Submission.Lib.CliffordLogStrip.Mild W → Submission.Lib.CliffordLogBudget.Driven A W → (Submission.Lib.CliffordMiddle.Positive (Set.Icc (1/2000) (9/10)) A (fun n => 1/(10:ℝ)^(6*n)) ∧ Submission.Lib.CliffordMiddle.Top (Set.Icc (1/2000) (9/10)) A (1/10^21)) → Submission.Lib.CliffordMiddle.Values (Set.Icc (1/2000) (9/10)) W (1/4) → ∀ p ∈ Submission.Lib.CliffordLogGauge.patch (Set.Icc (3/5000) (889/1000)), Submission.Lib.CliffordMiddleOrder.Targets (Submission.Lib.CliffordLogPolar.jet 1 0 (Submission.Lib.CliffordLogGauge.field W)) 0 ((10:ℝ)^5) p.1 p.2
```

- import: `import Submission.Obl.Clifford__middleFirstRadial`
- commit: `12634244c3e6`

## o272 `Submission.Clifford.middleFirstAngularInner`

```lean
-- imports: Submission.Lib.CliffordLogBudget, Submission.Lib.CliffordLogGauge, Submission.Lib.CliffordLogPolar, Submission.Lib.CliffordLogStrip, Submission.Lib.CliffordMiddle, Submission.Lib.CliffordMiddleOrder
∀ A W : ℝ × ℝ → ℝ, Submission.Lib.CliffordLogBudget.Prepared A → Submission.Lib.CliffordLogStrip.Gap A → Submission.Lib.CliffordLogStrip.Mild W → Submission.Lib.CliffordLogBudget.Driven A W → (Submission.Lib.CliffordMiddle.Positive (Set.Icc (1/2000) (9/10)) A (fun n => 1/(10:ℝ)^(6*n)) ∧ Submission.Lib.CliffordMiddle.Top (Set.Icc (1/2000) (9/10)) A (1/10^21)) → Submission.Lib.CliffordMiddle.Values (Set.Icc (1/2000) (9/10)) W (1/4) → ∀ p ∈ Submission.Lib.CliffordLogGauge.patch (Set.Icc (3/5000) (9/100)), Submission.Lib.CliffordMiddleOrder.Targets (Submission.Lib.CliffordLogPolar.jet 0 1 (Submission.Lib.CliffordLogGauge.field W)) 1 ((10:ℝ)^5) p.1 p.2
```

- import: `import Submission.Obl.Clifford__middleFirstAngularInner`
- commit: `0615f5768a0e`

## o173 `Submission.Clifford.middleAngularTransfer`

```lean
-- imports: Submission.Lib.CliffordLogBudget, Submission.Lib.CliffordLogGauge, Submission.Lib.CliffordLogStrip, Submission.Lib.CliffordMiddle
∀ A W : ℝ × ℝ → ℝ, Submission.Lib.CliffordLogBudget.Prepared A → Submission.Lib.CliffordLogStrip.Gap A → Submission.Lib.CliffordLogStrip.Mild W → Submission.Lib.CliffordLogBudget.Driven A W → (Submission.Lib.CliffordMiddle.Positive (Set.Icc (1/2000) (9/10)) A (fun n => 1/(10:ℝ)^(6*n)) ∧ Submission.Lib.CliffordMiddle.Top (Set.Icc (1/2000) (9/10)) A (1/10^21)) → Submission.Lib.CliffordMiddle.Values (Set.Icc (1/2000) (9/10)) W (1/4) → Submission.Lib.CliffordMiddle.Positive (Set.Icc (7/10000) (22/25)) W (fun n => 1/(10:ℝ)^(2*n+2)) → Submission.Lib.CliffordMiddle.Radial (Set.Icc (1/1250) (87/100)) W (1/10^7) → Submission.Lib.CliffordMiddle.Top Submission.Lib.CliffordLogGauge.middle W (1/10)
```

- import: `import Submission.Obl.Clifford__middleAngularTransfer`
- commit: `17a9bf5e670d`

## o197 `Submission.Clifford.logFaceSection`

```lean
-- imports: Submission.Lib.CliffordLogBudget, Submission.Lib.CliffordLogGauge, Submission.Lib.CliffordLogStrip
∀ A W : ℝ × ℝ → ℝ, Submission.Lib.CliffordLogBudget.Prepared A → Submission.Lib.CliffordLogStrip.Gap A → Submission.Lib.CliffordLogStrip.Mild W → Submission.Lib.CliffordLogBudget.Driven A W → ∀ p ∈ Submission.Lib.CliffordLogGauge.patch (Set.Icc (4/5 : ℝ) (47/50)), |Submission.Lib.CliffordLogGauge.field W p| ≤ 2/10^7
```

- import: `import Submission.Obl.Clifford__logFaceSection`
- commit: `4835754b5045`

## o198 `Submission.Clifford.logFaceBarrier`

```lean
-- imports: Submission.Lib.CliffordLogBudget, Submission.Lib.CliffordLogGauge, Submission.Lib.CliffordLogStrip
∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordLogBudget.Prepared A → Submission.Lib.CliffordLogStrip.Gap A → ∀ i : Submission.Lib.CliffordLogStrip.Row, (47/50 : ℝ) ≤ Real.exp i.val.1 → 0 < i.val.2 → Submission.Lib.CliffordLogStrip.L A (fun p : ℝ × ℝ => Real.exp (25 * p.1)) i ≤ Submission.Lib.CliffordLogGauge.rows A (fun p : ℝ × ℝ => Real.exp (25 * p.1)) i ∧ Submission.Lib.CliffordLogStrip.L A (fun p : ℝ × ℝ => 8 * Submission.Lib.CliffordLogGauge.k i.val.1 ^ 2 * (p.1 - i.val.1) + (p.1 - i.val.1) ^ 2) i ≤ 0
```

- import: `import Submission.Obl.Clifford__logFaceBarrier`
- commit: `d620462a847d`

## o274 `Submission.Clifford.logBandRadialValue`

```lean
-- imports: Submission.Lib.CliffordLogBudget, Submission.Lib.CliffordLogConvection, Submission.Lib.CliffordLogGauge, Submission.Lib.CliffordLogStrip, Submission.Lib.CliffordMiddle
∀ A W : ℝ × ℝ → ℝ, Submission.Lib.CliffordLogBudget.Prepared A → Submission.Lib.CliffordLogStrip.Gap A → Submission.Lib.CliffordLogStrip.Mild W → Submission.Lib.CliffordLogBudget.Driven A W → (Submission.Lib.CliffordMiddle.Positive (Set.Icc (4/5 : ℝ) (97/100)) A (fun n => if n = 1 then 2/10^9 else 1/(10:ℝ)^(6*n)) ∧ Submission.Lib.CliffordMiddle.Top (Set.Icc (4/5 : ℝ) (97/100)) A (1/10^21)) → (∀ p ∈ Submission.Lib.CliffordLogGauge.patch (Set.Icc (4/5 : ℝ) (47/50)), |Submission.Lib.CliffordLogGauge.field W p| ≤ 2/10^7) → (∀ p ∈ Submission.Lib.CliffordLogGauge.patch (Set.Ici (4/5 : ℝ)), |Submission.Lib.CliffordLogGauge.field W p| ≤ 1/10^6) → ∀ M : ℝ, 1 ≤ M → Submission.Lib.CliffordLogGauge.box Submission.Lib.CliffordLogGauge.right (Submission.Lib.CliffordLogGauge.field W) M M M → ∀ p ∈ Submission.Lib.CliffordLogGauge.patch (Set.Icc (17/20 : ℝ) (19/20)), |(Submission.Lib.CliffordLogConvection.radial (Submission.Lib.CliffordLogGauge.field W)) p| ≤ 45/100000*M
```

- import: `import Submission.Obl.Clifford__logBandRadialValue`
- commit: `230051260d46`

## o298 `Submission.Clifford.logBandOrderOne`

```lean
-- imports: Submission.Lib.CliffordBandInterior, Submission.Lib.CliffordLogBudget, Submission.Lib.CliffordLogGauge, Submission.Lib.CliffordLogPolar, Submission.Lib.CliffordLogStrip, Submission.Lib.CliffordMiddle
∀ A W : ℝ × ℝ → ℝ, Submission.Lib.CliffordLogBudget.Prepared A → Submission.Lib.CliffordLogStrip.Gap A → Submission.Lib.CliffordLogStrip.Mild W → Submission.Lib.CliffordLogBudget.Driven A W → (Submission.Lib.CliffordMiddle.Positive (Set.Icc (4/5 : ℝ) (97/100)) A (fun n => if n = 1 then 2/10^9 else 1/(10:ℝ)^(6*n)) ∧ Submission.Lib.CliffordMiddle.Top (Set.Icc (4/5 : ℝ) (97/100)) A (1/10^21)) → (∀ p ∈ Submission.Lib.CliffordLogGauge.patch (Set.Icc (4/5 : ℝ) (47/50)), |Submission.Lib.CliffordLogGauge.field W p| ≤ 2/10^7) → (∀ p ∈ Submission.Lib.CliffordLogGauge.patch (Set.Ici (4/5 : ℝ)), |Submission.Lib.CliffordLogGauge.field W p| ≤ 1/10^6) → ∀ M : ℝ, 1 ≤ M → Submission.Lib.CliffordLogGauge.box Submission.Lib.CliffordLogGauge.right (Submission.Lib.CliffordLogGauge.field W) M M M → ∀ i j : ℕ, i+j = 1 → ∀ p ∈ Submission.Lib.CliffordLogGauge.patch (Set.Icc (824/1000 : ℝ) (9615/10000)), Submission.Lib.CliffordLogGauge.k p.1 ^ 2 * |Submission.Lib.CliffordLogPolar.jet (i+2) j (Submission.Lib.CliffordLogGauge.field W) p| ≤ 0.4 * Submission.Lib.CliffordBandInterior.fee M i j ∧ |Submission.Lib.CliffordBandInterior.jac j (Submission.Lib.CliffordLogPolar.jet i j (Submission.Lib.CliffordLogGauge.field W)) p| ≤ 0.23 * Submission.Lib.CliffordBandInterior.fee M i j
```

- import: `import Submission.Obl.Clifford__logBandOrderOne`
- commit: `0a62352ef137`

## o300 `Submission.Clifford.logBandOrderThree`

```lean
-- imports: Submission.Lib.CliffordBandInterior, Submission.Lib.CliffordLogBudget, Submission.Lib.CliffordLogGauge, Submission.Lib.CliffordLogPolar, Submission.Lib.CliffordLogStrip, Submission.Lib.CliffordMiddle
∀ A W : ℝ × ℝ → ℝ, Submission.Lib.CliffordLogBudget.Prepared A → Submission.Lib.CliffordLogStrip.Gap A → Submission.Lib.CliffordLogStrip.Mild W → Submission.Lib.CliffordLogBudget.Driven A W → (Submission.Lib.CliffordMiddle.Positive (Set.Icc (4/5 : ℝ) (97/100)) A (fun n => if n = 1 then 2/10^9 else 1/(10:ℝ)^(6*n)) ∧ Submission.Lib.CliffordMiddle.Top (Set.Icc (4/5 : ℝ) (97/100)) A (1/10^21)) → (∀ p ∈ Submission.Lib.CliffordLogGauge.patch (Set.Icc (4/5 : ℝ) (47/50)), |Submission.Lib.CliffordLogGauge.field W p| ≤ 2/10^7) → (∀ p ∈ Submission.Lib.CliffordLogGauge.patch (Set.Ici (4/5 : ℝ)), |Submission.Lib.CliffordLogGauge.field W p| ≤ 1/10^6) → ∀ M : ℝ, 1 ≤ M → Submission.Lib.CliffordLogGauge.box Submission.Lib.CliffordLogGauge.right (Submission.Lib.CliffordLogGauge.field W) M M M → (∀ a b : ℕ, 0 < a+b → a+b < 3 → ∀ p ∈ Submission.Lib.CliffordLogGauge.patch (Set.Icc (826/1000 : ℝ) (9610/10000)), Submission.Lib.CliffordLogGauge.k p.1 ^ 2 * |Submission.Lib.CliffordLogPolar.jet (a+2) b (Submission.Lib.CliffordLogGauge.field W) p| ≤ 0.4 * Submission.Lib.CliffordBandInterior.fee M a b ∧ |Submission.Lib.CliffordBandInterior.jac b (Submission.Lib.CliffordLogPolar.jet a b (Submission.Lib.CliffordLogGauge.field W)) p| ≤ 0.23 * Submission.Lib.CliffordBandInterior.fee M a b) → ∀ i j : ℕ, i+j = 3 → ∀ p ∈ Submission.Lib.CliffordLogGauge.patch (Set.Icc (828/1000 : ℝ) (9605/10000)), Submission.Lib.CliffordLogGauge.k p.1 ^ 2 * |Submission.Lib.CliffordLogPolar.jet (i+2) j (Submission.Lib.CliffordLogGauge.field W) p| ≤ 0.4 * Submission.Lib.CliffordBandInterior.fee M i j ∧ |Submission.Lib.CliffordBandInterior.jac j (Submission.Lib.CliffordLogPolar.jet i j (Submission.Lib.CliffordLogGauge.field W)) p| ≤ 0.23 * Submission.Lib.CliffordBandInterior.fee M i j
```

- import: `import Submission.Obl.Clifford__logBandOrderThree`
- commit: `57580724e72c`

## o301 `Submission.Clifford.logBandOrderFour`

```lean
-- imports: Submission.Lib.CliffordBandInterior, Submission.Lib.CliffordLogBudget, Submission.Lib.CliffordLogGauge, Submission.Lib.CliffordLogPolar, Submission.Lib.CliffordLogStrip, Submission.Lib.CliffordMiddle
∀ A W : ℝ × ℝ → ℝ, Submission.Lib.CliffordLogBudget.Prepared A → Submission.Lib.CliffordLogStrip.Gap A → Submission.Lib.CliffordLogStrip.Mild W → Submission.Lib.CliffordLogBudget.Driven A W → (Submission.Lib.CliffordMiddle.Positive (Set.Icc (4/5 : ℝ) (97/100)) A (fun n => if n = 1 then 2/10^9 else 1/(10:ℝ)^(6*n)) ∧ Submission.Lib.CliffordMiddle.Top (Set.Icc (4/5 : ℝ) (97/100)) A (1/10^21)) → (∀ p ∈ Submission.Lib.CliffordLogGauge.patch (Set.Icc (4/5 : ℝ) (47/50)), |Submission.Lib.CliffordLogGauge.field W p| ≤ 2/10^7) → (∀ p ∈ Submission.Lib.CliffordLogGauge.patch (Set.Ici (4/5 : ℝ)), |Submission.Lib.CliffordLogGauge.field W p| ≤ 1/10^6) → ∀ M : ℝ, 1 ≤ M → Submission.Lib.CliffordLogGauge.box Submission.Lib.CliffordLogGauge.right (Submission.Lib.CliffordLogGauge.field W) M M M → (∀ a b : ℕ, 0 < a+b → a+b < 4 → ∀ p ∈ Submission.Lib.CliffordLogGauge.patch (Set.Icc (828/1000 : ℝ) (9605/10000)), Submission.Lib.CliffordLogGauge.k p.1 ^ 2 * |Submission.Lib.CliffordLogPolar.jet (a+2) b (Submission.Lib.CliffordLogGauge.field W) p| ≤ 0.4 * Submission.Lib.CliffordBandInterior.fee M a b ∧ |Submission.Lib.CliffordBandInterior.jac b (Submission.Lib.CliffordLogPolar.jet a b (Submission.Lib.CliffordLogGauge.field W)) p| ≤ 0.23 * Submission.Lib.CliffordBandInterior.fee M a b) → ∀ i j : ℕ, i+j = 4 → ∀ p ∈ Submission.Lib.CliffordLogGauge.patch (Set.Icc (83/100 : ℝ) (24/25)), Submission.Lib.CliffordLogGauge.k p.1 ^ 2 * |Submission.Lib.CliffordLogPolar.jet (i+2) j (Submission.Lib.CliffordLogGauge.field W) p| ≤ 0.4 * Submission.Lib.CliffordBandInterior.fee M i j ∧ |Submission.Lib.CliffordBandInterior.jac j (Submission.Lib.CliffordLogPolar.jet i j (Submission.Lib.CliffordLogGauge.field W)) p| ≤ 0.23 * Submission.Lib.CliffordBandInterior.fee M i j
```

- import: `import Submission.Obl.Clifford__logBandOrderFour`
- commit: `88ea5983af70`

## o276 `Submission.Clifford.logBandRadialTop`

```lean
-- imports: Submission.Lib.CliffordLogBudget, Submission.Lib.CliffordLogGauge, Submission.Lib.CliffordLogStrip, Submission.Lib.CliffordMiddle
∀ A W : ℝ × ℝ → ℝ, Submission.Lib.CliffordLogBudget.Prepared A → Submission.Lib.CliffordLogStrip.Gap A → Submission.Lib.CliffordLogStrip.Mild W → Submission.Lib.CliffordLogBudget.Driven A W → (Submission.Lib.CliffordMiddle.Positive (Set.Icc (4/5 : ℝ) (97/100)) A (fun n => if n = 1 then 2/10^9 else 1/(10:ℝ)^(6*n)) ∧ Submission.Lib.CliffordMiddle.Top (Set.Icc (4/5 : ℝ) (97/100)) A (1/10^21)) → (∀ p ∈ Submission.Lib.CliffordLogGauge.patch (Set.Icc (4/5 : ℝ) (47/50)), |Submission.Lib.CliffordLogGauge.field W p| ≤ 2/10^7) → (∀ p ∈ Submission.Lib.CliffordLogGauge.patch (Set.Ici (4/5 : ℝ)), |Submission.Lib.CliffordLogGauge.field W p| ≤ 1/10^6) → ∀ M : ℝ, 1 ≤ M → Submission.Lib.CliffordLogGauge.box Submission.Lib.CliffordLogGauge.right (Submission.Lib.CliffordLogGauge.field W) M M M → Submission.Lib.CliffordMiddle.Positive (Set.Icc (83/100 : ℝ) (24/25)) W (fun n => M/(10:ℝ)^(n+7)) → Submission.Lib.CliffordMiddle.Radial (Set.Icc (17/20 : ℝ) (19/20)) W (M/10^7)
```

- import: `import Submission.Obl.Clifford__logBandRadialTop`
- commit: `04f3ca98d87a`

## o277 `Submission.Clifford.logBandAngularTransfer`

```lean
-- imports: Submission.Lib.CliffordLogCoarse, Submission.Lib.CliffordLogConvection, Submission.Lib.CliffordLogGauge, Submission.Lib.CliffordLogStrip, Submission.Lib.CliffordMiddle
∀ W : ℝ × ℝ → ℝ, Submission.Lib.CliffordLogStrip.Mild W → ∀ M : ℝ, 1 ≤ M → Submission.Lib.CliffordLogGauge.box Submission.Lib.CliffordLogGauge.right (Submission.Lib.CliffordLogGauge.field W) M M M → Submission.Lib.CliffordMiddle.Positive (Set.Icc (83/100 : ℝ) (24/25)) W (fun n => M/(10:ℝ)^(n+7)) → Submission.Lib.CliffordMiddle.Radial (Set.Icc (17/20 : ℝ) (19/20)) W (M/10^7) → Submission.Lib.CliffordLogCoarse.Top (Set.Icc (17/20 : ℝ) (19/20)) (Submission.Lib.CliffordLogConvection.radial (Submission.Lib.CliffordLogGauge.field W)) (8*M/10^6)
```

- import: `import Submission.Obl.Clifford__logBandAngularTransfer`
- commit: `28fc3e7e814d`

## o255 `Submission.Clifford.logFaceAngularValue`

```lean
-- imports: Submission.Lib.CliffordLogAngular, Submission.Lib.CliffordLogBudget, Submission.Lib.CliffordLogConvection, Submission.Lib.CliffordLogGauge, Submission.Lib.CliffordLogStrip, Submission.Lib.CliffordMiddle
∀ A W : ℝ × ℝ → ℝ, Submission.Lib.CliffordLogBudget.Prepared A → Submission.Lib.CliffordLogStrip.Gap A → Submission.Lib.CliffordLogStrip.Mild W → Submission.Lib.CliffordLogBudget.Driven A W → (∀ i : Submission.Lib.CliffordLogStrip.Row, (47/50 : ℝ) ≤ Real.exp i.val.1 → 0 < i.val.2 → Submission.Lib.CliffordLogStrip.L A (fun p : ℝ × ℝ => Real.exp (25 * p.1)) i ≤ Submission.Lib.CliffordLogGauge.rows A (fun p : ℝ × ℝ => Real.exp (25 * p.1)) i ∧ Submission.Lib.CliffordLogStrip.L A (fun p : ℝ × ℝ => 8 * Submission.Lib.CliffordLogGauge.k i.val.1 ^ 2 * (p.1 - i.val.1) + (p.1 - i.val.1) ^ 2) i ≤ 0) → (∀ p ∈ Submission.Lib.CliffordLogGauge.patch (Set.Ici (4/5 : ℝ)), |Submission.Lib.CliffordLogGauge.field W p| ≤ 1/10^6) → ∀ M : ℝ, 1 ≤ M → Submission.Lib.CliffordLogGauge.box Submission.Lib.CliffordLogGauge.right (Submission.Lib.CliffordLogGauge.field W) M M M → Submission.Lib.CliffordLogGauge.size Submission.Lib.CliffordLogGauge.right (Submission.Lib.CliffordLogConvection.radial (Submission.Lib.CliffordLogGauge.field W)) (M/1000) → (∀ p ∈ Submission.Lib.CliffordLogGauge.patch (Set.Icc (4/5 : ℝ) (47/50)), |Submission.Lib.CliffordLogGauge.field W p| ≤ 2/10^7) → (Submission.Lib.CliffordMiddle.Positive (Set.Icc (4/5 : ℝ) (97/100)) A (fun n => if n = 1 then 2/10^9 else 1/(10:ℝ)^(6*n)) ∧ Submission.Lib.CliffordMiddle.Top (Set.Icc (4/5 : ℝ) (97/100)) A (1/10^21)) → (Submission.Lib.CliffordMiddle.Positive (Set.Ici (19/20 : ℝ)) A (fun n => if n = 1 then 2/10^9 else 1/(10:ℝ)^(6*n)) ∧ Submission.Lib.CliffordMiddle.Top (Set.Ici (19/20 : ℝ)) A (1/10^21)) → Submission.Lib.CliffordMiddle.Positive Submission.Lib.CliffordLogGauge.right W (fun n => M/(10:ℝ)^(n+7)) → ∀ b : ℝ, 0 ≤ b → b ≤ M/1000 → (∀ p ∈ Submission.Lib.CliffordLogGauge.patch Submission.Lib.CliffordLogGauge.right, |Submission.Lib.CliffordLogConvection.radial (Submission.Lib.CliffordLogGauge.field W) p| ≤ b) → ∀ p ∈ Submission.Lib.CliffordLogGauge.patch Submission.Lib.CliffordLogGauge.right, |Submission.Lib.CliffordLogAngular.angular (Submission.Lib.CliffordLogGauge.field W) p| ≤ 5/4*b + 8*M/10^4
```

- import: `import Submission.Obl.Clifford__logFaceAngularValue`
- commit: `1d97c6805b28`

## o256 `Submission.Clifford.logFaceAngularTop`

```lean
-- imports: Submission.Lib.CliffordLogAngular, Submission.Lib.CliffordLogBudget, Submission.Lib.CliffordLogConvection, Submission.Lib.CliffordLogGauge, Submission.Lib.CliffordLogPolar, Submission.Lib.CliffordLogStrip, Submission.Lib.CliffordMiddle
∀ A W : ℝ × ℝ → ℝ, Submission.Lib.CliffordLogBudget.Prepared A → Submission.Lib.CliffordLogStrip.Gap A → Submission.Lib.CliffordLogStrip.Mild W → Submission.Lib.CliffordLogBudget.Driven A W → (∀ i : Submission.Lib.CliffordLogStrip.Row, (47/50 : ℝ) ≤ Real.exp i.val.1 → 0 < i.val.2 → Submission.Lib.CliffordLogStrip.L A (fun p : ℝ × ℝ => Real.exp (25 * p.1)) i ≤ Submission.Lib.CliffordLogGauge.rows A (fun p : ℝ × ℝ => Real.exp (25 * p.1)) i ∧ Submission.Lib.CliffordLogStrip.L A (fun p : ℝ × ℝ => 8 * Submission.Lib.CliffordLogGauge.k i.val.1 ^ 2 * (p.1 - i.val.1) + (p.1 - i.val.1) ^ 2) i ≤ 0) → (∀ p ∈ Submission.Lib.CliffordLogGauge.patch (Set.Ici (4/5 : ℝ)), |Submission.Lib.CliffordLogGauge.field W p| ≤ 1/10^6) → ∀ M : ℝ, 1 ≤ M → Submission.Lib.CliffordLogGauge.box Submission.Lib.CliffordLogGauge.right (Submission.Lib.CliffordLogGauge.field W) M M M → Submission.Lib.CliffordLogGauge.size Submission.Lib.CliffordLogGauge.right (Submission.Lib.CliffordLogConvection.radial (Submission.Lib.CliffordLogGauge.field W)) (M/1000) → (Submission.Lib.CliffordMiddle.Positive (Set.Icc (4/5 : ℝ) (97/100)) A (fun n => if n = 1 then 2/10^9 else 1/(10:ℝ)^(6*n)) ∧ Submission.Lib.CliffordMiddle.Top (Set.Icc (4/5 : ℝ) (97/100)) A (1/10^21)) → (Submission.Lib.CliffordMiddle.Positive (Set.Ici (19/20 : ℝ)) A (fun n => if n = 1 then 2/10^9 else 1/(10:ℝ)^(6*n)) ∧ Submission.Lib.CliffordMiddle.Top (Set.Ici (19/20 : ℝ)) A (1/10^21)) → Submission.Lib.CliffordMiddle.Positive Submission.Lib.CliffordLogGauge.right W (fun n => M/(10:ℝ)^(n+7)) → ∃ b : ℝ, 0 ≤ b ∧ b ≤ M/1000 ∧ (∀ p ∈ Submission.Lib.CliffordLogGauge.patch Submission.Lib.CliffordLogGauge.right, |Submission.Lib.CliffordLogConvection.radial (Submission.Lib.CliffordLogGauge.field W) p| ≤ b) ∧ ∃ h : ℕ → ℕ → ℝ, (∑ i ∈ Finset.range 5, h i (4-i)) ≤ 21*M/10000 - 5/4*b ∧ ∀ i j : ℕ, i+j = 4 → 0 ≤ h i j ∧ ∀ p ∈ Submission.Lib.CliffordLogGauge.patch Submission.Lib.CliffordLogGauge.right, ∀ q ∈ Submission.Lib.CliffordLogGauge.patch Submission.Lib.CliffordLogGauge.right, |Submission.Lib.CliffordLogPolar.jet i j (Submission.Lib.CliffordLogAngular.angular (Submission.Lib.CliffordLogGauge.field W)) p - Submission.Lib.CliffordLogPolar.jet i j (Submission.Lib.CliffordLogAngular.angular (Submission.Lib.CliffordLogGauge.field W)) q| ≤ h i j * Submission.Lib.CliffordLogGauge.cost i j * Real.sqrt (10^9 * Submission.Lib.CliffordLogGauge.sep p q)
```

- import: `import Submission.Obl.Clifford__logFaceAngularTop`
- commit: `75681566ba7d`

## o121 `Submission.Clifford.logGaugeOutput`

```lean
-- imports: Submission.Lib.CliffordLogBudget, Submission.Lib.CliffordLogGauge, Submission.Lib.CliffordLogStrip
∀ A W : ℝ × ℝ → ℝ, Submission.Lib.CliffordLogBudget.Prepared A → Submission.Lib.CliffordLogStrip.Mild W → Submission.Lib.CliffordLogBudget.Driven A W → Submission.Lib.CliffordLogGauge.parts (fun I => Submission.Lib.CliffordLogGauge.Jets I W) → Submission.Lib.CliffordLogBudget.Result A W
```

- import: `import Submission.Obl.Clifford__logGaugeOutput`
- commit: `2ede1ed10d49`

## o087 `Submission.Clifford.logStripCompact`

```lean
-- imports: Submission.Lib.CliffordLogStrip
∀ (A : (ℝ × ℝ → ℝ)), Submission.Lib.CliffordLogStrip.Reference A → ∀ S : Set (ℝ × ℝ → ℝ), Submission.Lib.CliffordLogStrip.Trials A S → ∃ T : Set (ℝ × ℝ → ℝ), Submission.Lib.CliffordLogStrip.Completion A S T
```

- import: `import Submission.Obl.Clifford__logStripCompact`
- commit: `0ef91b85a74c`

## o088 `Submission.Clifford.logStripTip`

```lean
-- imports: Submission.Lib.CliffordLogStrip
∀ U : (ℝ × ℝ → ℝ), Submission.Lib.CliffordLogStrip.Classical U → ∃ V : (ℝ × ℝ → ℝ), Submission.Lib.CliffordLogStrip.Mild V ∧ Set.EqOn V U Submission.Lib.CliffordLogStrip.inside
```

- import: `import Submission.Obl.Clifford__logStripTip`
- commit: `583ee442fc8f`

## o158 `Submission.Clifford.guardedThirdJets`

```lean
-- imports: Submission.Lib.CliffordGraph, Submission.Lib.CliffordTransport
∀ (f : Submission.Lib.CliffordGraph.Scalar) (B : ℝ), Submission.Lib.CliffordGraph.SmoothOdd f → ∃ C : ℝ, ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ g : Submission.Lib.CliffordGraph.Scalar, Submission.Lib.CliffordGraph.SmoothOdd g → Submission.Lib.CliffordTransport.Guard g (1/10^26) → (∀ z ∈ Submission.Lib.CliffordGraph.domain g, ∀ j : ℕ, j ≤ 1 → ‖iteratedFDeriv ℝ j g z‖ ≤ B) → Submission.Lib.CliffordGraph.Prescribed f t g → ∀ z ∈ Submission.Lib.CliffordGraph.domain g, ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j g z‖ ≤ C
```

- import: `import Submission.Obl.Clifford__guardedThirdJets`
- commit: `c3fb3126a387`

## o159 `Submission.Clifford.fixedRadialCharts`

```lean
-- imports: Submission.Lib.CliffordFixed, Submission.Lib.CliffordTrialChart
Submission.Lib.CliffordTrialChart.Charts ∧ ∃ a : ℝ × ℝ → ℝ, Submission.Lib.CliffordTrialChart.Model Submission.Lib.CliffordFixed.U a
```

- import: `import Submission.Obl.Clifford__fixedRadialCharts`
- commit: `9f6da0b222dc`

## o160 `Submission.Clifford.gaussianSecantValues`

```lean
-- imports: Submission.Lib.CliffordFixed, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordThinTrial, Submission.Lib.CliffordTrialChart
∀ (a f : ℝ × ℝ → ℝ), (Submission.Lib.CliffordTrialChart.Model Submission.Lib.CliffordFixed.U a ∧ Submission.Lib.CliffordThinTrial.Sharp a) → Submission.Lib.CliffordStripDrive.Reference 1 a f → (∀ p, |f p| ≤ 1/10^37) → ∀ r ∈ Set.Ioc (0:ℝ) 1, ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude U → Submission.Lib.CliffordStripDrive.Solves 1 f (1-r*d) (a+(2*r) • U) → Submission.Lib.CliffordStripDrive.mass U ≤ (d*(3/10^34)/2)^2 → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, ‖U p‖ ≤ 3.53e-8) → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 17/18 → ‖U p‖ ≤ 4.5e-15) → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, ‖fderiv ℝ U p‖ ≤ 5e-7) → ∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 0.98 → ‖U p‖ ≤ 1e-18 ∧ (0.001 ≤ p.1 → p.1 ≤ 0.97 → ‖U p‖ ≤ 2e-21)
```

- import: `import Submission.Obl.Clifford__gaussianSecantValues`
- commit: `4ee8f2b8de6b`

## o162 `Submission.Clifford.gaussianSecantRim`

```lean
-- imports: Submission.Lib.CliffordFixed, Submission.Lib.CliffordStripDrive, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordThinTrial, Submission.Lib.CliffordTrialChart
∀ (a f : ℝ × ℝ → ℝ), (Submission.Lib.CliffordTrialChart.Model Submission.Lib.CliffordFixed.U a ∧ Submission.Lib.CliffordThinTrial.Sharp a) → Submission.Lib.CliffordStripDrive.Reference 1 a f → (∀ p, |f p| ≤ 1/10^37) → ∀ r ∈ Set.Ioc (0:ℝ) 1, ∀ d ∈ Set.Ioo (0:ℝ) 1, ∀ U : ℝ × ℝ → ℝ, Submission.Lib.CliffordStripDrive.Amplitude U → Submission.Lib.CliffordStripDrive.Solves 1 f (1-r*d) (a+(2*r) • U) → Submission.Lib.CliffordStripDrive.mass U ≤ (d*(3/10^34)/2)^2 → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, ‖U p‖ ≤ 3.53e-8) → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 17/18 → ‖U p‖ ≤ 4.5e-15) → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, ‖fderiv ℝ U p‖ ≤ 5e-7) → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 0.98 → ‖U p‖ ≤ 1e-18 ∧ (0.001 ≤ p.1 → p.1 ≤ 0.97 → ‖U p‖ ≤ 2e-21)) → (∀ p ∈ Submission.Lib.CliffordStripTrials.domain, p.1 ≤ 0.93 → ‖fderiv ℝ U p‖ < 1.4e-8) → ∀ p ∈ Submission.Lib.CliffordStripTrials.domain, 0.93 < p.1 → ‖fderiv ℝ U p‖ < 5e-7
```

- import: `import Submission.Obl.Clifford__gaussianSecantRim`
- commit: `0313adcf967a`

## o016 `Submission.Clifford.collocationCompactness`

```lean
-- imports: Submission.Lib.CliffordChart, Submission.Lib.CliffordCollocation, Submission.Lib.CliffordPolynomial
∀ (b : Submission.Lib.CliffordCollocation.Estimates) (N : ℕ) (P : ℕ → ℕ → CliffordGaussianReturn.X → ℝ), (∀ n ≥ N, Submission.Lib.CliffordCollocation.Control b N n (P n)) → ∃ (s : ℕ → ℕ) (F : CliffordGaussianReturn.X → ℝ) (A : ℕ → CliffordGaussianReturn.X → ℝ), Filter.Tendsto s Filter.atTop Filter.atTop ∧ Submission.Lib.CliffordPolynomial.SmoothCutoff F ∧ Submission.Lib.CliffordPolynomial.JetLimit 2 (fun i => P (s i) (s i)) F ∧ (∀ k ≥ N, Submission.Lib.CliffordPolynomial.SmoothCutoff (A k) ∧ Submission.Lib.CliffordPolynomial.JetLimit 2 (fun i => P (s i) k) (A k)) ∧ Submission.Lib.CliffordCollocation.SectionLimit A F ∧ Submission.Lib.CliffordChart.SliceConvergence (fun k => Submission.Lib.CliffordPolynomial.lift (A k)) (Submission.Lib.CliffordPolynomial.lift F)
```

- import: `import Submission.Obl.Clifford__collocationCompactness`
- commit: `37f361607545`

## o017 `Submission.Clifford.collocationLimit`

```lean
-- imports: Submission.Lib.CliffordCollocation, Submission.Lib.CliffordPolynomial, Submission.Lib.CliffordProfile, Submission.Lib.CliffordReturn
∀ (δ C l : ℝ) (s : ℕ → ℕ) (t : ℕ → ℝ) (P : ℕ → CliffordGaussianReturn.X → ℝ) (F : CliffordGaussianReturn.X → ℝ), 0 < δ → Filter.Tendsto s Filter.atTop Filter.atTop → Filter.Tendsto t Filter.atTop (nhds l) → (∀ᶠ i in Filter.atTop, Submission.Lib.CliffordCollocation.Sampled δ C (s i) (t i) (P i)) → Submission.Lib.CliffordPolynomial.SmoothCutoff F → Submission.Lib.CliffordPolynomial.JetLimit 2 P F → Submission.Lib.CliffordProfile.Admissible (Submission.Lib.CliffordPolynomial.lift F) ∧ Submission.Lib.CliffordReturn.Transverse (Submission.Lib.CliffordPolynomial.lift F) ∧ ∀ y ∈ Submission.Lib.CliffordPolynomial.disk, F y = 0 → Submission.Lib.CliffordProfile.equation l (Submission.Lib.CliffordPolynomial.lift F) (Submission.Lib.CliffordPolynomial.embed y) = 0
```

- import: `import Submission.Obl.Clifford__collocationLimit`
- commit: `9b3b1d924ef0`

## o018 `Submission.Clifford.closedSectionCharts`

```lean
-- imports: Submission.Lib.CliffordChart, Submission.Lib.CliffordCollocation, Submission.Lib.CliffordMean, Submission.Lib.CliffordPolynomial, Submission.Lib.CliffordProfile, Submission.Lib.CliffordReturn
∀ (F : CliffordGaussianReturn.X → ℝ) (A : ℕ → CliffordGaussianReturn.X → ℝ), Submission.Lib.CliffordProfile.Admissible (Submission.Lib.CliffordPolynomial.lift F) → Submission.Lib.CliffordReturn.Transverse (Submission.Lib.CliffordPolynomial.lift F) → (∀ᶠ k in Filter.atTop, Submission.Lib.CliffordProfile.Admissible (Submission.Lib.CliffordPolynomial.lift (A k)) ∧ Submission.Lib.CliffordReturn.Transverse (Submission.Lib.CliffordPolynomial.lift (A k))) → Submission.Lib.CliffordCollocation.SectionLimit A F → ∃ (J : Submission.Lib.CliffordProfile.Param) (B : ℕ → Submission.Lib.CliffordProfile.Param), Submission.Lib.CliffordProfile.Parametrizes (Submission.Lib.CliffordPolynomial.lift F) J ∧ (∀ᶠ k in Filter.atTop, Submission.Lib.CliffordProfile.Parametrizes (Submission.Lib.CliffordPolynomial.lift (A k)) (B k)) ∧ Submission.Lib.CliffordChart.ParamConvergence B J ∧ ∃ M : ℝ, ∀ᶠ k in Filter.atTop, ∀ q ∈ Submission.Lib.CliffordMean.sectionSet, ‖fderiv ℝ (B k) q‖ ≤ M
```

- import: `import Submission.Obl.Clifford__closedSectionCharts`
- commit: `1bb049ffb161`

## o052 `Submission.Clifford.triangleGaussianKernel`

```lean
-- imports: Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport, Submission.Lib.CliffordTriangle, Submission.Lib.CliffordWindow
∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordTriangle.Triangle.Data A → Submission.Lib.CliffordSupport.Quadratic.Triangle 0 A → Submission.Lib.CliffordWindow.Window A → (∀ V : ℝ × ℝ → ℝ, (ContDiff ℝ ((⊤ : ENat) : WithTop ENat) V ∧ ∀ r q : ℝ, V (r,-q) = V (r,q)) → (∀ z ∈ Submission.Lib.CliffordStripTrials.domain, deriv (fun s : ℝ => Submission.Lib.CliffordSupport.Quadratic.scalar 0 (A + s • V) z) 0 = 0) → ∀ z ∈ Submission.Lib.CliffordStripTrials.domain, V z = 0)
```

- import: `import Submission.Obl.Clifford__triangleGaussianKernel`
- commit: `9c72a75d82ac`

## o079 `Submission.Clifford.windowHessianComparison`

```lean
-- imports: Submission.Lib.CliffordAngular, Submission.Lib.CliffordEnergy, Submission.Lib.CliffordWindow, Submission.Lib.CliffordWindowForm
∀ r z : ℝ, 0 < r → r < 1 → |z| < 1 → ∀ b a c : ℝ, |b - Submission.Lib.CliffordWindow.center (r,z)| ≤ 1/100000 → |a - 2*r*(1-r)*Submission.Lib.CliffordAngular.Angular.dr Submission.Lib.CliffordWindow.center (r,z)| ≤ 1/10000 → |c - Submission.Lib.CliffordAngular.Angular.dt Submission.Lib.CliffordWindow.center (r,z)| ≤ 1/10000 → ∀ x n p : ℝ, Submission.Lib.CliffordWindowForm.lower r z x n p ≤ Submission.Lib.CliffordEnergy.hess (z,b,a,c) (0,x,n,p) (0,x,n,p) ∧ (Submission.Lib.CliffordWindowForm.lower r z x n p = Submission.Lib.CliffordEnergy.hess (z,b,a,c) (0,x,n,p) (0,x,n,p) → z*x = 0)
```

- import: `import Submission.Obl.Clifford__windowHessianComparison`
- commit: `ee0c7ca9749a`

## o053 `Submission.Clifford.triangleLinearEstimate`

```lean
-- imports: Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport, Submission.Lib.CliffordTriangle
∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordTriangle.Triangle.Data A → Submission.Lib.CliffordSupport.Quadratic.Triangle 0 A → (∀ V : ℝ × ℝ → ℝ, (ContDiff ℝ ((⊤ : ENat) : WithTop ENat) V ∧ ∀ r q : ℝ, V (r,-q) = V (r,q)) → (∀ z ∈ Submission.Lib.CliffordStripTrials.domain, deriv (fun s : ℝ => Submission.Lib.CliffordSupport.Quadratic.scalar 0 (A + s • V) z) 0 = 0) → ∀ z ∈ Submission.Lib.CliffordStripTrials.domain, V z = 0) → (∀ W : ℕ → ℝ × ℝ → ℝ, (∀ k : ℕ, (ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (W k) ∧ ∀ r q : ℝ, (W k) (r,-q) = (W k) (r,q))) → (∀ j : ℕ, ∃ C : ℝ, ∀ᶠ k in Filter.atTop, ∀ z ∈ Submission.Lib.CliffordStripTrials.domain, ‖iteratedFDeriv ℝ j (fun z => deriv (fun s : ℝ => Submission.Lib.CliffordSupport.Quadratic.scalar 0 (A + s • W k) z) 0) z‖ ≤ C) → (∀ j : ℕ, ∃ C : ℝ, ∀ᶠ k in Filter.atTop, ∀ z ∈ Submission.Lib.CliffordStripTrials.domain, ‖iteratedFDeriv ℝ j (W k) z‖ ≤ C))
```

- import: `import Submission.Obl.Clifford__triangleLinearEstimate`
- commit: `37c472a8d475`

## o054 `Submission.Clifford.triangleFirstBound`

```lean
-- imports: Submission.Lib.CliffordProfile, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport, Submission.Lib.CliffordTriangle
∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordTriangle.Triangle.Data A → Submission.Lib.CliffordSupport.Quadratic.Triangle 0 A → (∀ V : ℝ × ℝ → ℝ, (ContDiff ℝ ((⊤ : ENat) : WithTop ENat) V ∧ ∀ r q : ℝ, V (r,-q) = V (r,q)) → (∀ z ∈ Submission.Lib.CliffordStripTrials.domain, deriv (fun s : ℝ => Submission.Lib.CliffordSupport.Quadratic.scalar 0 (A + s • V) z) 0 = 0) → ∀ z ∈ Submission.Lib.CliffordStripTrials.domain, V z = 0) → ∃ B : ℕ → ℝ × ℝ → ℝ, (∀ k : ℕ, Submission.Lib.CliffordSupport.Quadratic.Good (B k)) ∧ (∀ᶠ k in Filter.atTop, Submission.Lib.CliffordSupport.Quadratic.Triangle (Submission.Lib.CliffordProfile.scale k) (B k)) ∧ (∀ j : ℕ, ∃ C : ℝ, ∀ᶠ k in Filter.atTop, ∀ z ∈ Submission.Lib.CliffordStripTrials.domain, ‖iteratedFDeriv ℝ j (B k - A) z‖ ≤ C * Real.sqrt (Submission.Lib.CliffordProfile.scale k))
```

- import: `import Submission.Obl.Clifford__triangleFirstBound`
- commit: `b853112d6648`

## o055 `Submission.Clifford.triangleScaleExpansion`

```lean
-- imports: Submission.Lib.CliffordProfile, Submission.Lib.CliffordStripTrials, Submission.Lib.CliffordSupport
∀ A : ℝ × ℝ → ℝ, Submission.Lib.CliffordSupport.Quadratic.Good A → Submission.Lib.CliffordSupport.Quadratic.Triangle 0 A → (∀ W : ℕ → ℝ × ℝ → ℝ, (∀ k : ℕ, (ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (W k) ∧ ∀ r q : ℝ, (W k) (r,-q) = (W k) (r,q))) → (∀ j : ℕ, ∃ C : ℝ, ∀ᶠ k in Filter.atTop, ∀ z ∈ Submission.Lib.CliffordStripTrials.domain, ‖iteratedFDeriv ℝ j (fun z => deriv (fun s : ℝ => Submission.Lib.CliffordSupport.Quadratic.scalar 0 (A + s • W k) z) 0) z‖ ≤ C) → (∀ j : ℕ, ∃ C : ℝ, ∀ᶠ k in Filter.atTop, ∀ z ∈ Submission.Lib.CliffordStripTrials.domain, ‖iteratedFDeriv ℝ j (W k) z‖ ≤ C)) → ∀ B : ℕ → ℝ × ℝ → ℝ, (∀ k : ℕ, Submission.Lib.CliffordSupport.Quadratic.Good (B k)) → (∀ᶠ k in Filter.atTop, Submission.Lib.CliffordSupport.Quadratic.Triangle (Submission.Lib.CliffordProfile.scale k) (B k)) → (∀ j : ℕ, ∃ C : ℝ, ∀ᶠ k in Filter.atTop, ∀ z ∈ Submission.Lib.CliffordStripTrials.domain, ‖iteratedFDeriv ℝ j (B k - A) z‖ ≤ C * Real.sqrt (Submission.Lib.CliffordProfile.scale k)) → ∃ a : ℕ → ℝ × ℝ → ℝ, a 0 = A ∧ (∀ i : ℕ, (ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (a i) ∧ ∀ r q : ℝ, (a i) (r,-q) = (a i) (r,q))) ∧ (∀ n j : ℕ, ∃ C : ℝ, ∀ᶠ k in Filter.atTop, ∀ z ∈ Submission.Lib.CliffordStripTrials.domain, ‖iteratedFDeriv ℝ j (B k - ∑ i ∈ Finset.range n, (Submission.Lib.CliffordProfile.scale k) ^ i • a i) z‖ ≤ C * (Submission.Lib.CliffordProfile.scale k) ^ n)
```

- import: `import Submission.Obl.Clifford__triangleScaleExpansion`
- commit: `67ea8baacb22`

## o056 `Submission.Clifford.triangleScaleInterpolation`

```lean
-- imports: Submission.Lib.CliffordProfile, Submission.Lib.CliffordStripTrials
∀ B a : ℕ → ℝ × ℝ → ℝ, (∀ k : ℕ, (ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (B k) ∧ ∀ r q : ℝ, (B k) (r,-q) = (B k) (r,q))) → (∀ i : ℕ, (ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (a i) ∧ ∀ r q : ℝ, (a i) (r,-q) = (a i) (r,q))) → (∀ n j : ℕ, ∃ C : ℝ, ∀ᶠ k in Filter.atTop, ∀ z ∈ Submission.Lib.CliffordStripTrials.domain, ‖iteratedFDeriv ℝ j (B k - ∑ i ∈ Finset.range n, (Submission.Lib.CliffordProfile.scale k) ^ i • a i) z‖ ≤ C * (Submission.Lib.CliffordProfile.scale k) ^ n) → ∃ b : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) b ∧ (∀ l r q : ℝ, b (l,r,-q) = b (l,r,q)) ∧ Set.EqOn (fun z => b (0,z)) (a 0) Submission.Lib.CliffordStripTrials.domain ∧ ∀ k : ℕ, 2 ≤ k → Set.EqOn (fun z => b (Submission.Lib.CliffordProfile.scale k,z)) (B k) Submission.Lib.CliffordStripTrials.domain
```

- import: `import Submission.Obl.Clifford__triangleScaleInterpolation`
- commit: `d7203fa7a6e0`

## o265 `Submission.Clifford.radialPositiveTail`

```lean
-- imports: Submission.Lib.CliffordColumns, Submission.Lib.CliffordCoupled, Submission.Lib.CliffordRenorm, Submission.Lib.CliffordTable, Submission.Lib.CliffordWiener
∀ (W : ℝ → Submission.Lib.CliffordWiener.Scale Submission.Lib.CliffordWiener.Tip.Index), (∀ (ε : ℝ) (i j k : Submission.Lib.CliffordWiener.Tip.Index), k ≤ i+j → (W ε).wt k ≤ (W ε).wt i * (W ε).wt j) → (∀ (ε : ℝ), 0 < ε → ∀ i : Submission.Lib.CliffordWiener.Tip.Index, (Submission.Lib.CliffordCoupled.weight ε).wt (Submission.Lib.CliffordCoupled.total i) ≤ (W ε).wt i) → (∀ i : Submission.Lib.CliffordWiener.Tip.Index, Filter.Tendsto (fun ε => (W ε).wt i) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((13/10:ℝ)^i.2.2))) → (∀ ε : ℝ, 0 < ε → ∀ m i j : ℕ, j ≤ 8 → (W ε).wt (m,i,j) = Real.exp (ε * Real.sqrt (↑(m+max i (2*j)+j) : ℝ) + 3/5 * (((1 / ε) ^ (3/2:ℝ) + (↑(max i (2*j)) : ℝ))^(2/3:ℝ) - ((1 / ε) ^ (3/2:ℝ))^(2/3:ℝ))) * (13/10:ℝ)^j) → ∀ j : ℕ, j ≤ 8 → ∃ N : ℕ, Filter.Eventually (fun ε : ℝ => ∀ C : ↥(Submission.Lib.CliffordWiener.Synthesis.alg (Submission.Lib.CliffordCoupled.modes (Submission.Lib.CliffordCoupled.weight ε))) → ℝ, (∀ (z : ↥(Submission.Lib.CliffordWiener.Synthesis.alg (Submission.Lib.CliffordCoupled.modes (Submission.Lib.CliffordCoupled.weight ε)))) (c : Submission.Lib.CliffordWiener.Tip.Index →₀ ℝ), Finsupp.linearCombination ℝ Submission.Lib.CliffordCoupled.term c = (z : (ℝ × ℝ × ℝ → ℝ)) → C z = (W ε).mass c) → ∀ u : Submission.Lib.CliffordColumns.Parts ↥(Submission.Lib.CliffordWiener.Synthesis.alg (Submission.Lib.CliffordCoupled.modes (Submission.Lib.CliffordCoupled.weight ε))), Submission.Lib.CliffordCoupled.Base Submission.Lib.CliffordTable.model ε u → ∀ S : Submission.Lib.CliffordCoupled.Support, (∀ i ∈ S.val, N ≤ i.2.1 ∧ i.2.2 = j) → ∀ x : ↥(Submission.Lib.CliffordWiener.Synthesis.alg (Submission.Lib.CliffordCoupled.modes (Submission.Lib.CliffordCoupled.weight ε))), (x : (ℝ × ℝ × ℝ → ℝ)) = Finsupp.linearCombination ℝ Submission.Lib.CliffordCoupled.term (Submission.Lib.CliffordWiener.Mix.coord (Submission.Lib.CliffordCoupled.flat.pick S).val) → ∃ a r : ℝ, 0 ≤ a ∧ a+r ≤ 1/2 ∧ ∃ v : Submission.Lib.CliffordColumns.Parts ↥(Submission.Lib.CliffordWiener.Synthesis.alg (Submission.Lib.CliffordCoupled.modes (Submission.Lib.CliffordCoupled.weight ε))), Submission.Lib.CliffordRenorm.Six (fun z b => C z ≤ a*b) v (⟨960,12000,1200,6400,3200,3200⟩ : Submission.Lib.CliffordColumns.Parts ℝ) ∧ (∃ F, @Submission.Lib.CliffordRenorm.Realizes ↥(Submission.Lib.CliffordWiener.Synthesis.alg (Submission.Lib.CliffordCoupled.modes (Submission.Lib.CliffordCoupled.weight ε))) _ _ (fun l s x : ℝ => (Pi.evalAlgHom ℝ (fun _ : ℝ × ℝ × ℝ => ℝ) (l/ε,s,x)).comp (Subalgebra.val (Submission.Lib.CliffordWiener.Synthesis.alg (Submission.Lib.CliffordCoupled.modes (Submission.Lib.CliffordCoupled.weight ε))))) ε v F) ∧ C ((C x)⁻¹ • x - @Submission.Lib.CliffordRenorm.Dual.linear ↥(Submission.Lib.CliffordWiener.Synthesis.alg (Submission.Lib.CliffordCoupled.modes (Submission.Lib.CliffordCoupled.weight ε))) _ _ (Submission.Lib.CliffordCoupled.parameters (Submission.Lib.CliffordCoupled.weight ε) ε : Submission.Lib.CliffordColumns.Params ↥(Submission.Lib.CliffordWiener.Synthesis.alg (Submission.Lib.CliffordCoupled.modes (Submission.Lib.CliffordCoupled.weight ε)))) u v) ≤ r) (nhdsWithin 0 (Set.Ioi 0))
```

- import: `import Submission.Obl.Clifford__radialPositiveTail`
- commit: `b237f8af093f`

## Contributed modules

General modules sessions added to lib with `lot lib add`. Import them rather than copying them; `lot search` finds what they declare.

### Submission.Lib.CliffordAnchor

- import: `import Submission.Lib.CliffordAnchor`
- what it holds, in its author's words: "Prescribing a signed graph and controlling a physical jet band"
- added by x0116

### Submission.Lib.CliffordAnchors

- import: `import Submission.Lib.CliffordAnchors`
- what it holds, in its author's words: "Radial interpolation for the coupled Chebyshev catalogue"
- added by x0323

### Submission.Lib.CliffordAngular

- import: `import Submission.Lib.CliffordAngular`
- what it holds, in its author's words: "Finite two-variable criteria for collocation by signed graphs"
- added by x0051

### Submission.Lib.CliffordAngularCenter

- import: `import Submission.Lib.CliffordAngularCenter`
- what it holds, in its author's words: "A necessary mixed-derivative identity at the center of the angular graph"
- added by x0048

### Submission.Lib.CliffordAngularDrift

- import: `import Submission.Lib.CliffordAngularDrift`
- what it holds, in its author's words: "The angular inverse with a variable drift"
- added by x0496

### Submission.Lib.CliffordAngularEquation

- import: `import Submission.Lib.CliffordAngularEquation`
- what it holds, in its author's words: "Commuted linearized equations up to the two collapsed sides"
- added by x0399

### Submission.Lib.CliffordAngularPair

- import: `import Submission.Lib.CliffordAngularPair`
- what it holds, in its author's words: "An angular derivative estimate up to a degenerate radial face"
- added by x0377

### Submission.Lib.CliffordAngularProfile

- import: `import Submission.Lib.CliffordAngularProfile`
- what it holds, in its author's words: "From scalar angular kernels to signed profile kernels"
- added by x0084

### Submission.Lib.CliffordAngularSchauder

- import: `import Submission.Lib.CliffordAngularSchauder`
- what it holds, in its author's words: "Angular and mixed Schauder estimates up to both collapsed orbits"
- added by x0331

### Submission.Lib.CliffordAxisBernstein

- import: `import Submission.Lib.CliffordAxisBernstein`
- what it holds, in its author's words: "A residual criterion for excluding a central peak in the outer collar"
- added by x0269

### Submission.Lib.CliffordAxisCut

- import: `import Submission.Lib.CliffordAxisCut`
- what it holds, in its author's words: "Full angular mass of a driven variation"
- added by x0393

### Submission.Lib.CliffordAxisHardy

- import: `import Submission.Lib.CliffordAxisHardy`
- what it holds, in its author's words: "Energy controls mass across the axis"
- added by x0269

### Submission.Lib.CliffordAxisHessian

- import: `import Submission.Lib.CliffordAxisHessian`
- what it holds, in its author's words: "The angular Hessian of a slow variation"
- added by x0374

### Submission.Lib.CliffordAxisLaplacian

- import: `import Submission.Lib.CliffordAxisLaplacian`
- what it holds, in its author's words: "Inverting the even angular Laplacian"
- added by x0374

### Submission.Lib.CliffordBall

- import: `import Submission.Lib.CliffordBall`
- what it holds, in its author's words: "Weighted polynomial methods on the return triangle"
- added by x0107

### Submission.Lib.CliffordBandBernstein

- import: `import Submission.Lib.CliffordBandBernstein`
- what it holds, in its author's words: "A local derivative estimate with mixed diffusion and inward drift"
- added by x0272

### Submission.Lib.CliffordBandCascade

- import: `import Submission.Lib.CliffordBandCascade`
- what it holds, in its author's words: "Recovering radial derivatives using two successive angular comparisons"
- added by x0592

### Submission.Lib.CliffordBandInterior

- import: `import Submission.Lib.CliffordBandInterior`
- what it holds, in its author's words: "Local radial comparisons and recovery of the six weighted entries"
- added by x1010

### Submission.Lib.CliffordBandMass

- import: `import Submission.Lib.CliffordBandMass`
- what it holds, in its author's words: "A mass lower bound at a gradient peak"
- added by x0272

### Submission.Lib.CliffordBandRecovery

- import: `import Submission.Lib.CliffordBandRecovery`
- what it holds, in its author's words: "Recovery of the separate third derivatives on outer rays"
- added by x0317

### Submission.Lib.CliffordBandTrace

- import: `import Submission.Lib.CliffordBandTrace`
- what it holds, in its author's words: "Recovering the angular third derivatives from two differentiated traces"
- added by x0507

### Submission.Lib.CliffordBandWindow

- import: `import Submission.Lib.CliffordBandWindow`
- what it holds, in its author's words: "Estimates for the six coefficients of a driven variation on a padded log band"
- added by x1010

### Submission.Lib.CliffordBernsteinFit

- import: `import Submission.Lib.CliffordBernsteinFit`
- what it holds, in its author's words: "Bernstein approximation and derivative bounds for the fixed trial"
- added by x0247

### Submission.Lib.CliffordBlockJets

- import: `import Submission.Lib.CliffordBlockJets`
- what it holds, in its author's words: "Derivatives in the two squared planar radii"
- added by x0282

### Submission.Lib.CliffordBlockLift

- import: `import Submission.Lib.CliffordBlockLift`
- what it holds, in its author's words: "The driven equation on two planes"
- added by x0282

### Submission.Lib.CliffordBlockMass

- import: `import Submission.Lib.CliffordBlockMass`
- what it holds, in its author's words: "The strip mass controls the lifted variation in mean square"
- added by x0267

### Submission.Lib.CliffordBlockSymbol

- import: `import Submission.Lib.CliffordBlockSymbol`
- what it holds, in its author's words: "The Jacobi equation in two squared radii"
- added by x0282

### Submission.Lib.CliffordBudget

- import: `import Submission.Lib.CliffordBudget`
- what it holds, in its author's words: "The scalar budget holds for the compatible center"
- added by x0288

### Submission.Lib.CliffordCapEnergy

- import: `import Submission.Lib.CliffordCapEnergy`
- what it holds, in its author's words: "Unweighted coercivity and localization for the Gaussian strip"
- added by x0398

### Submission.Lib.CliffordCapStart

- import: `import Submission.Lib.CliffordCapStart`
- what it holds, in its author's words: "First derivatives on a polar cap by simultaneous comparison"
- added by x0744

### Submission.Lib.CliffordCapTable

- import: `import Submission.Lib.CliffordCapTable`
- what it holds, in its author's words: "Checked Clifford polynomial tables"
- added by x0945

### Submission.Lib.CliffordCenterDrive

- import: `import Submission.Lib.CliffordCenterDrive`
- what it holds, in its author's words: "Necessary center tests for the driving force"
- added by x0116

### Submission.Lib.CliffordChart

- import: `import Submission.Lib.CliffordChart`
- what it holds, in its author's words: "Interior convergence and a moment bound"
- added by x0002

### Submission.Lib.CliffordChordDiffusion

- import: `import Submission.Lib.CliffordChordDiffusion`
- what it holds, in its author's words: "Residual diffusion for short angular chords on the outer strip"
- added by x0630

### Submission.Lib.CliffordChordMixed

- import: `import Submission.Lib.CliffordChordMixed`
- what it holds, in its author's words: "Mixed rows on the outer strip"
- added by x0673

### Submission.Lib.CliffordCircleJet

- import: `import Submission.Lib.CliffordCircleJet`
- what it holds, in its author's words: "Quantitative interior estimates by projection on an ellipse"
- added by x0461

### Submission.Lib.CliffordClusters

- import: `import Submission.Lib.CliffordClusters`
- what it holds, in its author's words: "Uniform fits on freely moving interior slices"
- added by x0156

### Submission.Lib.CliffordCollarForm

- import: `import Submission.Lib.CliffordCollarForm`
- what it holds, in its author's words: "A pointwise estimate for commuting the degenerate operator through jets"
- added by x0045

### Submission.Lib.CliffordCollocation

- import: `import Submission.Lib.CliffordCollocation`
- what it holds, in its author's words: "Simultaneous polynomial collocation on the compact section"
- added by x0020

### Submission.Lib.CliffordColumnDual

- import: `import Submission.Lib.CliffordColumnDual`
- what it holds, in its author's words: "Dual bounds and separation of the angular regimes"
- added by x0815

### Submission.Lib.CliffordColumns

- import: `import Submission.Lib.CliffordColumns`
- what it holds, in its author's words: "Approximate linear inversion on individual Clifford sources"
- added by x0244

### Submission.Lib.CliffordCombination

- import: `import Submission.Lib.CliffordCombination`
- what it holds, in its author's words: "Projected tests for the low-frequency part of the column estimate"
- added by x0324

### Submission.Lib.CliffordCommutation

- import: `import Submission.Lib.CliffordCommutation`
- what it holds, in its author's words: "Scalar differentiation of a two dimensional equation"
- added by x0295

### Submission.Lib.CliffordCommutedEnergy

- import: `import Submission.Lib.CliffordCommutedEnergy`
- what it holds, in its author's words: "Local energy steps for a commuted divergence equation"
- added by x0366

### Submission.Lib.CliffordCoreProbe

- import: `import Submission.Lib.CliffordCoreProbe`
- what it holds, in its author's words: "Interpolating a small strip mass away from the axis"
- added by x0280

### Submission.Lib.CliffordCornerCertificate

- import: `import Submission.Lib.CliffordCornerCertificate`
- what it holds, in its author's words: "Corner estimate from bounds for the background coefficients"
- added by x0400

### Submission.Lib.CliffordCornerMass

- import: `import Submission.Lib.CliffordCornerMass`
- what it holds, in its author's words: "Gradient and Hessian exclusion in a corner of the triangle"
- added by x0270

### Submission.Lib.CliffordCornerTrace

- import: `import Submission.Lib.CliffordCornerTrace`
- what it holds, in its author's words: "A logarithmic trace on a square, including a corner"
- added by x0398

### Submission.Lib.CliffordCornerWeights

- import: `import Submission.Lib.CliffordCornerWeights`
- what it holds, in its author's words: "A weighted coefficient criterion for the second angular derivative of a radial slope"
- added by x0621

### Submission.Lib.CliffordCoupled

- import: `import Submission.Lib.CliffordCoupled`
- what it holds, in its author's words: "Total degree weights for the three Chebyshev variables"
- added by x0323

### Submission.Lib.CliffordCusp

- import: `import Submission.Lib.CliffordCusp`
- what it holds, in its author's words: "Physical derivatives of a bounded family on a cusp"
- added by x0279

### Submission.Lib.CliffordCylinder

- import: `import Submission.Lib.CliffordCylinder`
- what it holds, in its author's words: "The linear strip problem in terms of odd functions"
- added by x0231

### Submission.Lib.CliffordCylinderJets

- import: `import Submission.Lib.CliffordCylinderJets`
- what it holds, in its author's words: "Radial regularity from projected cylinder equations"
- added by x0231

### Submission.Lib.CliffordDatum

- import: `import Submission.Lib.CliffordDatum`
- what it holds, in its author's words: "Exact table for the center at c = 3/16"
- added by x0324

### Submission.Lib.CliffordDiagonalChord

- import: `import Submission.Lib.CliffordDiagonalChord`
- what it holds, in its author's words: "Diagonal differences up to the outer vertices"
- added by x0310

### Submission.Lib.CliffordDiagonalDivision

- import: `import Submission.Lib.CliffordDiagonalDivision`
- what it holds, in its author's words: "Dividing the signed height on a segment parallel to a face"
- added by x0471

### Submission.Lib.CliffordDifferences

- import: `import Submission.Lib.CliffordDifferences`
- what it holds, in its author's words: "Finite tests on scalar values for the triangle equation"
- added by x0156

### Submission.Lib.CliffordDiscBernstein

- import: `import Submission.Lib.CliffordDiscBernstein`
- what it holds, in its author's words: "An interior derivative estimate on a disc with explicit constants"
- added by x0368

### Submission.Lib.CliffordDisplacement

- import: `import Submission.Lib.CliffordDisplacement`
- what it holds, in its author's words: "Displacement along a spatial coordinate of a lifted graph"
- added by x0134

### Submission.Lib.CliffordDisplacementSymbol

- import: `import Submission.Lib.CliffordDisplacementSymbol`
- what it holds, in its author's words: "Spatial symbol of the displacement equation"
- added by x0134

### Submission.Lib.CliffordDrivenTriangle

- import: `import Submission.Lib.CliffordDrivenTriangle`
- what it holds, in its author's words: "The driven linearized equation in (r,q) coordinates"
- added by x0202

### Submission.Lib.CliffordDunkl

- import: `import Submission.Lib.CliffordDunkl`
- what it holds, in its author's words: "Reflection derivatives at the vertex of the triangle"
- added by x0784

### Submission.Lib.CliffordEllipse

- import: `import Submission.Lib.CliffordEllipse`
- what it holds, in its author's words: "Bernstein-Walsh and Markov estimates on the triangle"
- added by x0136

### Submission.Lib.CliffordEllipseMean

- import: `import Submission.Lib.CliffordEllipseMean`
- what it holds, in its author's words: "Mean value inequalities in mean square, on discs and ellipses"
- added by x0679

### Submission.Lib.CliffordElliptic

- import: `import Submission.Lib.CliffordElliptic`
- what it holds, in its author's words: "Interior jet bounds for smooth quasilinear equations"
- added by x0047

### Submission.Lib.CliffordEnergy

- import: `import Submission.Lib.CliffordEnergy`
- what it holds, in its author's words: "Mixed second variation on the fixed triangle strip"
- added by x0082

### Submission.Lib.CliffordEven

- import: `import Submission.Lib.CliffordEven`
- what it holds, in its author's words: "The signed Gaussian profile from one angular graph"
- added by x0087

### Submission.Lib.CliffordFaceFourth

- import: `import Submission.Lib.CliffordFaceFourth`
- what it holds, in its author's words: "`Clifford.logFaceReference` from the order four and the closeness to the trial"
- added by x0936

### Submission.Lib.CliffordFaceTrial

- import: `import Submission.Lib.CliffordFaceTrial`
- what it holds, in its author's words: "The explicit trial at the face `r → 1` of the logarithmic gauge"
- added by x0866

### Submission.Lib.CliffordFixed

- import: `import Submission.Lib.CliffordFixed`
- what it holds, in its author's words: "A fixed polynomial on the Gaussian triangle"
- added by x0136

### Submission.Lib.CliffordFlatBound

- import: `import Submission.Lib.CliffordFlatBound`
- what it holds, in its author's words: "Polynomial tests on the model hyperplane"
- added by x0029

### Submission.Lib.CliffordFluxStep

- import: `import Submission.Lib.CliffordFluxStep`
- what it holds, in its author's words: "The commuted energy step with the lower order terms in flux form"
- added by x0366

### Submission.Lib.CliffordGalerkin

- import: `import Submission.Lib.CliffordGalerkin`
- what it holds, in its author's words: "Finite-dimensional tests for a local graph step"
- added by x0046

### Submission.Lib.CliffordGauge

- import: `import Submission.Lib.CliffordGauge`
- what it holds, in its author's words: "Signed graphs for continuation of a transverse profile"
- added by x0014

### Submission.Lib.CliffordGaussianGalerkin

- import: `import Submission.Lib.CliffordGaussianGalerkin`
- what it holds, in its author's words: "Finite first variations on the Gaussian strip"
- added by x0193

### Submission.Lib.CliffordGaussianGap

- import: `import Submission.Lib.CliffordGaussianGap`
- what it holds, in its author's words: "A quantitative negative plane for the fixed Gaussian strip"
- added by x0211

### Submission.Lib.CliffordGaussianHardy

- import: `import Submission.Lib.CliffordGaussianHardy`
- what it holds, in its author's words: "Gaussian gradient and Hessian estimates across the axis"
- added by x0403

### Submission.Lib.CliffordGaussianLower

- import: `import Submission.Lib.CliffordGaussianLower`
- what it holds, in its author's words: "Gaussian energy after two fixed angular observations"
- added by x0242

### Submission.Lib.CliffordGaussianOuter

- import: `import Submission.Lib.CliffordGaussianOuter`
- what it holds, in its author's words: "Gaussian gradient and Hessian estimates further out in the collar"
- added by x0397

### Submission.Lib.CliffordGaussianPlain

- import: `import Submission.Lib.CliffordGaussianPlain`
- what it holds, in its author's words: "The plain mass at scale zero"
- added by x0397

### Submission.Lib.CliffordGaussianVertex

- import: `import Submission.Lib.CliffordGaussianVertex`
- what it holds, in its author's words: "A coupled bound at the vertex of the Gaussian triangle"
- added by x0755

### Submission.Lib.CliffordGradientMass

- import: `import Submission.Lib.CliffordGradientMass`
- what it holds, in its author's words: "A density test for first-order peaks"
- added by x0269

### Submission.Lib.CliffordGraph

- import: `import Submission.Lib.CliffordGraph`
- what it holds, in its author's words: "Lifting signed block-difference graphs"
- added by x0052

### Submission.Lib.CliffordHardyStep

- import: `import Submission.Lib.CliffordHardyStep`
- what it holds, in its author's words: "A Hardy correction to the interior energy estimate on a square"
- added by x0365

### Submission.Lib.CliffordHeatJets

- import: `import Submission.Lib.CliffordHeatJets`
- what it holds, in its author's words: "Auxiliary time for the two-plane equation"
- added by x0688

### Submission.Lib.CliffordHeightOrder

- import: `import Submission.Lib.CliffordHeightOrder`
- what it holds, in its author's words: "Physical jets of the Gaussian trial height from majorants in the chart"
- added by x0316

### Submission.Lib.CliffordHessianBoxes

- import: `import Submission.Lib.CliffordHessianBoxes`
- what it holds, in its author's words: "Finite bounds for the Hessians of the fixed strip trial"
- added by x0275

### Submission.Lib.CliffordHessianMass

- import: `import Submission.Lib.CliffordHessianMass`
- what it holds, in its author's words: "Suppressing Hessian peaks by mass on short squares"
- added by x0284

### Submission.Lib.CliffordImplicit

- import: `import Submission.Lib.CliffordImplicit`
- what it holds, in its author's words: "Recovering an angular height from a perturbed signed section"
- added by x0064

### Submission.Lib.CliffordInterior

- import: `import Submission.Lib.CliffordInterior`
- what it holds, in its author's words: "Height-preserving coordinates on interior graphs"
- added by x0058

### Submission.Lib.CliffordInteriorCircle

- import: `import Submission.Lib.CliffordInteriorCircle`
- what it holds, in its author's words: "Interior tests for the third derivative of the amplitude"
- added by x0461

### Submission.Lib.CliffordInteriorJets

- import: `import Submission.Lib.CliffordInteriorJets`
- what it holds, in its author's words: "Interior a priori estimates for prescribed graphs"
- added by x0118

### Submission.Lib.CliffordInwardProbe

- import: `import Submission.Lib.CliffordInwardProbe`
- what it holds, in its author's words: "Inward differences for a Hessian at a flat face"
- added by x0317

### Submission.Lib.CliffordJacobi

- import: `import Submission.Lib.CliffordJacobi`
- what it holds, in its author's words: "Comparison for Gaussian Jacobi fields and the obstruction to graphical solutions"
- added by x0006

### Submission.Lib.CliffordJacobiBand

- import: `import Submission.Lib.CliffordJacobiBand`
- what it holds, in its author's words: "Localized estimates for scalar Jacobi equations on a logarithmic strip"
- added by x0953

### Submission.Lib.CliffordJacobiDini

- import: `import Submission.Lib.CliffordJacobiDini`
- what it holds, in its author's words: "Dini estimates for the Jacobi operator with a degenerating radial part"
- added by x0953

### Submission.Lib.CliffordJetContact

- import: `import Submission.Lib.CliffordJetContact`
- what it holds, in its author's words: "The equation at a saturated jet in the triangle"
- added by x0272

### Submission.Lib.CliffordJetDivision

- import: `import Submission.Lib.CliffordJetDivision`
- what it holds, in its author's words: "Quantitative division of symmetric derivatives by the second coordinate"
- added by x0389

### Submission.Lib.CliffordJetLinear

- import: `import Submission.Lib.CliffordJetLinear`
- what it holds, in its author's words: "Exact linearization of the high Taylor terms of the signed height"
- added by x0627

### Submission.Lib.CliffordJetTable

- import: `import Submission.Lib.CliffordJetTable`
- what it holds, in its author's words: "A first-jet comparison polynomial for the Gaussian strip"
- added by x0222

### Submission.Lib.CliffordJetTransport

- import: `import Submission.Lib.CliffordJetTransport`
- what it holds, in its author's words: "From a residual on a triangle to eight derivatives in physical coordinates"
- added by x0222

### Submission.Lib.CliffordJetWindow

- import: `import Submission.Lib.CliffordJetWindow`
- what it holds, in its author's words: "First-jet certificate for the Gaussian window"
- added by x0200

### Submission.Lib.CliffordJets

- import: `import Submission.Lib.CliffordJets`
- what it holds, in its author's words: "Convergence of jets at varying points"
- added by x0012

### Submission.Lib.CliffordLaurent

- import: `import Submission.Lib.CliffordLaurent`
- what it holds, in its author's words: "Cleared polynomial residual in the s,x strip variables"
- added by x0136

### Submission.Lib.CliffordLayerTest

- import: `import Submission.Lib.CliffordLayerTest`
- what it holds, in its author's words: "A scalar estimate for successive angular layers"
- added by x0599

### Submission.Lib.CliffordLift

- import: `import Submission.Lib.CliffordLift`
- what it holds, in its author's words: "Conditional return from weighted profiles"
- added by x0001

### Submission.Lib.CliffordLocalEnergy

- import: `import Submission.Lib.CliffordLocalEnergy`
- what it holds, in its author's words: "A local energy estimate for a divergence equation"
- added by x0312

### Submission.Lib.CliffordLogAngular

- import: `import Submission.Lib.CliffordLogAngular`
- what it holds, in its author's words: "Angular estimates for the differentiated equation"
- added by x0332

### Submission.Lib.CliffordLogApprox

- import: `import Submission.Lib.CliffordLogApprox`
- what it holds, in its author's words: "Transferring bounds from a comparison function on the strip"
- added by x0453

### Submission.Lib.CliffordLogBand

- import: `import Submission.Lib.CliffordLogBand`
- what it holds, in its author's words: "The Gaussian mass of a mild field on a band of radii"
- added by x0487

### Submission.Lib.CliffordLogBandCut

- import: `import Submission.Lib.CliffordLogBandCut`
- what it holds, in its author's words: "The band of the outer face from pointwise bounds"
- added by x0937

### Submission.Lib.CliffordLogBudget

- import: `import Submission.Lib.CliffordLogBudget`
- what it holds, in its author's words: "Bounds using the size of the reference latitude"
- added by x0257

### Submission.Lib.CliffordLogCharge

- import: `import Submission.Lib.CliffordLogCharge`
- what it holds, in its author's words: "Change of charge in the scaled logarithmic gauge"
- added by x0671

### Submission.Lib.CliffordLogCoarse

- import: `import Submission.Lib.CliffordLogCoarse`
- what it holds, in its author's words: "From estimates on the unit scale to the scaled gauge"
- added by x0492

### Submission.Lib.CliffordLogCollar

- import: `import Submission.Lib.CliffordLogCollar`
- what it holds, in its author's words: "Bounded jets on a collar at the outer rim of the log strip"
- added by x0262

### Submission.Lib.CliffordLogContraction

- import: `import Submission.Lib.CliffordLogContraction`
- what it holds, in its author's words: "Approximation with a prescribed polynomial residual"
- added by x0453

### Submission.Lib.CliffordLogConvection

- import: `import Submission.Lib.CliffordLogConvection`
- what it holds, in its author's words: "Uniform estimate for the degenerate radial convection equation"
- added by x0332

### Submission.Lib.CliffordLogCoupling

- import: `import Submission.Lib.CliffordLogCoupling`
- what it holds, in its author's words: "The coupling identity in the scaled gauge"
- added by x0681

### Submission.Lib.CliffordLogFace

- import: `import Submission.Lib.CliffordLogFace`
- what it holds, in its author's words: "The angular expression on the outer face: three reductions"
- added by x0749

### Submission.Lib.CliffordLogFaceReduce

- import: `import Submission.Lib.CliffordLogFaceReduce`
- what it holds, in its author's words: "The positive orders at the outer face, reduced to four entries per order"
- added by x0932

### Submission.Lib.CliffordLogFaceTransport

- import: `import Submission.Lib.CliffordLogFaceTransport`
- what it holds, in its author's words: "Transport to the outer face in the gauge norm, with a variable drift"
- added by x0742

### Submission.Lib.CliffordLogFaceTwo

- import: `import Submission.Lib.CliffordLogFaceTwo`
- what it holds, in its author's words: "The positive orders of a variation from two scalar fields"
- added by x0864

### Submission.Lib.CliffordLogGauge

- import: `import Submission.Lib.CliffordLogGauge`
- what it holds, in its author's words: "Finite order estimates on the Gaussian strip"
- added by x0257

### Submission.Lib.CliffordLogGaussian

- import: `import Submission.Lib.CliffordLogGaussian`
- what it holds, in its author's words: "The Gaussian starting bound for a driven perturbation"
- added by x0441

### Submission.Lib.CliffordLogLarge

- import: `import Submission.Lib.CliffordLogLarge`
- what it holds, in its author's words: "From bounds on the raw residual on an enlarged linear ball,"
- added by x0232

### Submission.Lib.CliffordLogMass

- import: `import Submission.Lib.CliffordLogMass`
- what it holds, in its author's words: "Angular integration of the squared Euler multiplier"
- added by x0440

### Submission.Lib.CliffordLogMixed

- import: `import Submission.Lib.CliffordLogMixed`
- what it holds, in its author's words: "Recover positive-order estimates for the weighted mixed derivative"
- added by x0332

### Submission.Lib.CliffordLogPolar

- import: `import Submission.Lib.CliffordLogPolar`
- what it holds, in its author's words: "Recover the smooth linear forcing from finite row estimates"
- added by x0232

### Submission.Lib.CliffordLogPolynomial

- import: `import Submission.Lib.CliffordLogPolynomial`
- what it holds, in its author's words: "Weighted polynomial in logarithmic radius and squared angle"
- added by x0257

### Submission.Lib.CliffordLogProbe

- import: `import Submission.Lib.CliffordLogProbe`
- what it holds, in its author's words: "A finite difference identity for the strip operator. The scalar residual"
- added by x0232

### Submission.Lib.CliffordLogRatios

- import: `import Submission.Lib.CliffordLogRatios`
- what it holds, in its author's words: "The normalized principal coefficients on the logarithmic strip"
- added by x0350

### Submission.Lib.CliffordLogRimCore

- import: `import Submission.Lib.CliffordLogRimCore`
- what it holds, in its author's words: "`Clifford.logFaceRadialRim` from ONE supremum on the rim and the order-four legs"
- added by x0933

### Submission.Lib.CliffordLogRimDescent

- import: `import Submission.Lib.CliffordLogRimDescent`
- what it holds, in its author's words: "`Clifford.logFaceRadialRim` by a descent: the band, the positive orders and two statements on the rim"
- added by x0933

### Submission.Lib.CliffordLogRimLegs

- import: `import Submission.Lib.CliffordLogRimLegs`
- what it holds, in its author's words: "`Clifford.logFaceRadialRim`: the order-four moduli on the rim along the two coordinate directions only"
- added by x0933

### Submission.Lib.CliffordLogRimLevels

- import: `import Submission.Lib.CliffordLogRimLevels`
- what it holds, in its author's words: "`Clifford.logFaceRadialRim` by a descent of any ratio: the rim leaves at the level θN, θ > 1"
- added by x0933

### Submission.Lib.CliffordLogScale

- import: `import Submission.Lib.CliffordLogScale`
- what it holds, in its author's words: "The gauge norm at a coarser scale"
- added by x0349

### Submission.Lib.CliffordLogSchauder

- import: `import Submission.Lib.CliffordLogSchauder`
- what it holds, in its author's words: "Interior estimates on a logarithmic strip"
- added by x0331

### Submission.Lib.CliffordLogStep

- import: `import Submission.Lib.CliffordLogStep`
- what it holds, in its author's words: "One order of derivatives for the degenerate equation on the logarithmic strip"
- added by x0452

### Submission.Lib.CliffordLogStrip

- import: `import Submission.Lib.CliffordLogStrip`
- what it holds, in its author's words: "A frozen linear problem in logarithmic squared radius"
- added by x0188

### Submission.Lib.CliffordLogSymbol

- import: `import Submission.Lib.CliffordLogSymbol`
- what it holds, in its author's words: "The Euler operator and its linearization in logarithmic radius"
- added by x0255

### Submission.Lib.CliffordLogTame

- import: `import Submission.Lib.CliffordLogTame`
- what it holds, in its author's words: "A local criterion for the coarse reference gauge"
- added by x0450

### Submission.Lib.CliffordLogTop

- import: `import Submission.Lib.CliffordLogTop`
- what it holds, in its author's words: "Summing the five moduli of order four on the outer patch"
- added by x0788

### Submission.Lib.CliffordLogValue

- import: `import Submission.Lib.CliffordLogValue`
- what it holds, in its author's words: "Controlling the value in the scaled logarithmic gauge"
- added by x0352

### Submission.Lib.CliffordLowContact

- import: `import Submission.Lib.CliffordLowContact`
- what it holds, in its author's words: "Conditional low cascade estimate"
- added by x0672

### Submission.Lib.CliffordMax

- import: `import Submission.Lib.CliffordMax`
- what it holds, in its author's words: "From interior control at exact zeros to global polynomial tests"
- added by x0029

### Submission.Lib.CliffordMean

- import: `import Submission.Lib.CliffordMean`
- what it holds, in its author's words: "Convergence of full link means from local convergence and the moment bound"
- added by x0001

### Submission.Lib.CliffordMiddle

- import: `import Submission.Lib.CliffordMiddle`
- what it holds, in its author's words: "Pointwise and directional estimates for the six fields in the logarithmic gauge"
- added by x0350

### Submission.Lib.CliffordMiddleHessian

- import: `import Submission.Lib.CliffordMiddleHessian`
- what it holds, in its author's words: "Physical Hessian bounds on radial intervals"
- added by x0522

### Submission.Lib.CliffordMiddleInterpolation

- import: `import Submission.Lib.CliffordMiddleInterpolation`
- what it holds, in its author's words: "Scaled interpolation across four derivative orders"
- added by x0363

### Submission.Lib.CliffordMiddleLadder

- import: `import Submission.Lib.CliffordMiddleLadder`
- what it holds, in its author's words: "`Positive` from a ladder of plain and weighted derivative bounds"
- added by x0689

### Submission.Lib.CliffordMiddleModulus

- import: `import Submission.Lib.CliffordMiddleModulus`
- what it holds, in its author's words: "An interior obstruction at an order-three peak"
- added by x0363

### Submission.Lib.CliffordMiddleOrder

- import: `import Submission.Lib.CliffordMiddleOrder`
- what it holds, in its author's words: "Middle-band derivative estimates, one order at a time"
- added by x0754

### Submission.Lib.CliffordMiddleWindow

- import: `import Submission.Lib.CliffordMiddleWindow`
- what it holds, in its author's words: "Physical first derivatives from the strip window"
- added by x0363

### Submission.Lib.CliffordMixedGap

- import: `import Submission.Lib.CliffordMixedGap`
- what it holds, in its author's words: "A mixed gap and a sharper mass bound for driven solutions"
- added by x0271

### Submission.Lib.CliffordMixedInterpolation

- import: `import Submission.Lib.CliffordMixedInterpolation`
- what it holds, in its author's words: "Mixed differences on dyadic squares"
- added by x0352

### Submission.Lib.CliffordModeResolvents

- import: `import Submission.Lib.CliffordModeResolvents`
- what it holds, in its author's words: "Scalar resolvents on Chebyshev modes for the column estimate"
- added by x0751

### Submission.Lib.CliffordNegative

- import: `import Submission.Lib.CliffordNegative`
- what it holds, in its author's words: "A common negative plane throughout the first-jet window"
- added by x0123

### Submission.Lib.CliffordNewton

- import: `import Submission.Lib.CliffordNewton`
- what it holds, in its author's words: "Newton iteration on the fixed triangle from sparse signed row estimates"
- added by x0103

### Submission.Lib.CliffordNormalScale

- import: `import Submission.Lib.CliffordNormalScale`
- what it holds, in its author's words: "Simultaneous weighted inequalities for a side of the triangle"
- added by x0418

### Submission.Lib.CliffordNormalTest

- import: `import Submission.Lib.CliffordNormalTest`
- what it holds, in its author's words: "Excluding a third transverse peak by estimates on the background"
- added by x0345

### Submission.Lib.CliffordNormalized

- import: `import Submission.Lib.CliffordNormalized`
- what it holds, in its author's words: "Interior estimates for an equation normalized by its angular coefficient"
- added by x0460

### Submission.Lib.CliffordPacked

- import: `import Submission.Lib.CliffordPacked`
- what it holds, in its author's words: "Fixed precision polynomial bounds using Kronecker substitution"
- added by x0143

### Submission.Lib.CliffordPackedWindow

- import: `import Submission.Lib.CliffordPackedWindow`
- what it holds, in its author's words: "Taylor models of the window center and its two derivatives"
- added by x0179

### Submission.Lib.CliffordParameter

- import: `import Submission.Lib.CliffordParameter`
- what it holds, in its author's words: "The Clifford column estimate from spatial inverses"
- added by x0279

### Submission.Lib.CliffordPeakTransfer

- import: `import Submission.Lib.CliffordPeakTransfer`
- what it holds, in its author's words: "Derivatives of the signed height at a weighted maximum"
- added by x0690

### Submission.Lib.CliffordPenalized

- import: `import Submission.Lib.CliffordPenalized`
- what it holds, in its author's words: "Penalized slice comparison and integration on radial intervals"
- added by x0219

### Submission.Lib.CliffordPhysical

- import: `import Submission.Lib.CliffordPhysical`
- what it holds, in its author's words: "Explicit coefficients and integral estimates in the physical triangle"
- added by x0365

### Submission.Lib.CliffordPolarDrive

- import: `import Submission.Lib.CliffordPolarDrive`
- what it holds, in its author's words: "Smooth polar load, including at the axis"
- added by x0665

### Submission.Lib.CliffordPoleControl

- import: `import Submission.Lib.CliffordPoleControl`
- what it holds, in its author's words: "Recovering the mixed derivative at the angular endpoints"
- added by x0667

### Submission.Lib.CliffordPolynomial

- import: `import Submission.Lib.CliffordPolynomial`
- what it holds, in its author's words: "Polynomial tests for the Gaussian profile"
- added by x0012

### Submission.Lib.CliffordPrescribedPath

- import: `import Submission.Lib.CliffordPrescribedPath`
- what it holds, in its author's words: "Continuation with a prescribed curvature term"
- added by x0132

### Submission.Lib.CliffordProfile

- import: `import Submission.Lib.CliffordProfile`
- what it holds, in its author's words: "Signed profiles for the Clifford return"
- added by x0001

### Submission.Lib.CliffordRadialBarrier

- import: `import Submission.Lib.CliffordRadialBarrier`
- what it holds, in its author's words: "Bound for the growing branch of a scalar singular equation"
- added by x0261

### Submission.Lib.CliffordRadialFlux

- import: `import Submission.Lib.CliffordRadialFlux`
- what it holds, in its author's words: "A three-variable angular test for fixed moment kernels"
- added by x0130

### Submission.Lib.CliffordRadialReflect

- import: `import Submission.Lib.CliffordRadialReflect`
- what it holds, in its author's words: "A radial gradient estimate with variable coefficients"
- added by x0452

### Submission.Lib.CliffordRadialSchauder

- import: `import Submission.Lib.CliffordRadialSchauder`
- what it holds, in its author's words: "Radial Schauder estimates on a closed angular interval"
- added by x0331

### Submission.Lib.CliffordRadialSymbol

- import: `import Submission.Lib.CliffordRadialSymbol`
- what it holds, in its author's words: "Normal and mixed coefficients for the normalized Euler operator"
- added by x0261

### Submission.Lib.CliffordRadialTest

- import: `import Submission.Lib.CliffordRadialTest`
- what it holds, in its author's words: "Integrating a slice bound for a fixed angular moment"
- added by x0130

### Submission.Lib.CliffordRanges

- import: `import Submission.Lib.CliffordRanges`
- what it holds, in its author's words: "Kernel-evaluable bounds on the three entries of the Clifford window"
- added by x0123

### Submission.Lib.CliffordRayAxis

- import: `import Submission.Lib.CliffordRayAxis`
- what it holds, in its author's words: "Parity and uniform smallness of the mixed derivative by the axis"
- added by x0373

### Submission.Lib.CliffordRayBernstein

- import: `import Submission.Lib.CliffordRayBernstein`
- what it holds, in its author's words: "Bernstein bounds for third radial derivatives in the triangle"
- added by x0402

### Submission.Lib.CliffordRayCap

- import: `import Submission.Lib.CliffordRayCap`
- what it holds, in its author's words: "Extrapolation through the thin unsampled radial strip"
- added by x0666

### Submission.Lib.CliffordRayChord

- import: `import Submission.Lib.CliffordRayChord`
- what it holds, in its author's words: "An estimate of the mixed ray derivative using the background coefficients alone"
- added by x0401

### Submission.Lib.CliffordRayDiffusion

- import: `import Submission.Lib.CliffordRayDiffusion`
- what it holds, in its author's words: "Diffusion on rays of the outer strip"
- added by x0631

### Submission.Lib.CliffordRayDivision

- import: `import Submission.Lib.CliffordRayDivision`
- what it holds, in its author's words: "Recovering derivatives of a divided field on angular segments"
- added by x0286

### Submission.Lib.CliffordRayIncoming

- import: `import Submission.Lib.CliffordRayIncoming`
- what it holds, in its author's words: "Incoming signed data from mass and a second derivative bound"
- added by x0286

### Submission.Lib.CliffordRayInterpolation

- import: `import Submission.Lib.CliffordRayInterpolation`
- what it holds, in its author's words: "Radial interpolation from the third derivatives of the strip profile"
- added by x0738

### Submission.Lib.CliffordRayLaunch

- import: `import Submission.Lib.CliffordRayLaunch`
- what it holds, in its author's words: "Startup estimate for the normalized variation in the polar cap"
- added by x0737

### Submission.Lib.CliffordRayMixed

- import: `import Submission.Lib.CliffordRayMixed`
- what it holds, in its author's words: "The jet components with one ray derivative from the angular forcing"
- added by x0445

### Submission.Lib.CliffordRayMoments

- import: `import Submission.Lib.CliffordRayMoments`
- what it holds, in its author's words: "Single moment tests for a mixed derivative on the outer strip"
- added by x0558

### Submission.Lib.CliffordRayOperator

- import: `import Submission.Lib.CliffordRayOperator`
- what it holds, in its author's words: "Angular terms in the signed ray equation"
- added by x0286

### Submission.Lib.CliffordRayPass

- import: `import Submission.Lib.CliffordRayPass`
- what it holds, in its author's words: "`Clifford.cornerRayBalance`: what the test of `CliffordRayRecords` on cells gives"
- added by x0931

### Submission.Lib.CliffordRayRecords

- import: `import Submission.Lib.CliffordRayRecords`
- what it holds, in its author's words: "The derivative records of the coefficients of the ray equation, in closed form"
- added by x0861

### Submission.Lib.CliffordRayRecovery

- import: `import Submission.Lib.CliffordRayRecovery`
- what it holds, in its author's words: "A quantitative peak test from the angular equation"
- added by x0270

### Submission.Lib.CliffordRaySector

- import: `import Submission.Lib.CliffordRaySector`
- what it holds, in its author's words: "Signed estimates on the central sector of the outer strip"
- added by x0372

### Submission.Lib.CliffordRayShape

- import: `import Submission.Lib.CliffordRayShape`
- what it holds, in its author's words: "The ray coefficients of the linearized driven equation in strip coordinates"
- added by x0668

### Submission.Lib.CliffordRayTaylor

- import: `import Submission.Lib.CliffordRayTaylor`
- what it holds, in its author's words: "Certified third derivatives of a first variation along a ray"
- added by x0435

### Submission.Lib.CliffordReflection

- import: `import Submission.Lib.CliffordReflection`
- what it holds, in its author's words: "One test transformation along every Gaussian secant"
- added by x0242

### Submission.Lib.CliffordRenorm

- import: `import Submission.Lib.CliffordRenorm`
- what it holds, in its author's words: "Clifford column estimates from bounds at individual orders"
- added by x0279

### Submission.Lib.CliffordReturn

- import: `import Submission.Lib.CliffordReturn`
- what it holds, in its author's words: "Transverse profiles and the area comparison"
- added by x0002

### Submission.Lib.CliffordRigidity

- import: `import Submission.Lib.CliffordRigidity`
- what it holds, in its author's words: "Scale separation for the reduced equation"
- added by x0039

### Submission.Lib.CliffordRim

- import: `import Submission.Lib.CliffordRim`
- what it holds, in its author's words: "Ambient equations in physical height near a rim zero"
- added by x0054

### Submission.Lib.CliffordRimEntry

- import: `import Submission.Lib.CliffordRimEntry`
- what it holds, in its author's words: "The mixed third derivative `E Q² U` near the rim from one angular bound"
- added by x0622

### Submission.Lib.CliffordRimFit

- import: `import Submission.Lib.CliffordRimFit`
- what it holds, in its author's words: "Uniformly controlled exact slices on shrinking outer collars"
- added by x0211

### Submission.Lib.CliffordRimJets

- import: `import Submission.Lib.CliffordRimJets`
- what it holds, in its author's words: "First commutators of a quasilinear equation in physical height"
- added by x0054

### Submission.Lib.CliffordRimMixed

- import: `import Submission.Lib.CliffordRimMixed`
- what it holds, in its author's words: "The mixed third derivative on the central outer strip from the commuted source"
- added by x0478

### Submission.Lib.CliffordRimResolvent

- import: `import Submission.Lib.CliffordRimResolvent`
- what it holds, in its author's words: "An explicit approximate inverse of the frozen rim operator"
- added by x0384

### Submission.Lib.CliffordRimSymbol

- import: `import Submission.Lib.CliffordRimSymbol`
- what it holds, in its author's words: "An unweighted integral criterion for third order contacts near the rim"
- added by x0375

### Submission.Lib.CliffordRimTrace

- import: `import Submission.Lib.CliffordRimTrace`
- what it holds, in its author's words: "A pointwise estimate with vanishing radial diffusion"
- added by x0375

### Submission.Lib.CliffordRotations

- import: `import Submission.Lib.CliffordRotations`
- what it holds, in its author's words: "Uniform energy bounds for polynomial projections on the sphere"
- added by x0046

### Submission.Lib.CliffordRound

- import: `import Submission.Lib.CliffordRound`
- what it holds, in its author's words: "Signed equations and polynomial tests on a round sphere"
- added by x0056

### Submission.Lib.CliffordRows

- import: `import Submission.Lib.CliffordRows`
- what it holds, in its author's words: "Unconditional finite collocation boxes with common first-order bounds"
- added by x0039

### Submission.Lib.CliffordSamples

- import: `import Submission.Lib.CliffordSamples`
- what it holds, in its author's words: "Finite feasibility criterion for a nonflat signed Gaussian profile"
- added by x0006

### Submission.Lib.CliffordScaleEnergy

- import: `import Submission.Lib.CliffordScaleEnergy`
- what it holds, in its author's words: "Energy inversion on the fixed strip at positive scale"
- added by x0201

### Submission.Lib.CliffordSecant

- import: `import Submission.Lib.CliffordSecant`
- what it holds, in its author's words: "Secant tests for coincidence in the fixed strip"
- added by x0123

### Submission.Lib.CliffordSecantComparison

- import: `import Submission.Lib.CliffordSecantComparison`
- what it holds, in its author's words: "Pointwise comparison of two solutions with different forcing"
- added by x0295

### Submission.Lib.CliffordSecantHardy

- import: `import Submission.Lib.CliffordSecantHardy`
- what it holds, in its author's words: "Pointwise Gaussian secant bounds from first derivatives"
- added by x0334

### Submission.Lib.CliffordSectorFrame

- import: `import Submission.Lib.CliffordSectorFrame`
- what it holds, in its author's words: "Derivative estimates on sectors of the physical triangle"
- added by x0444

### Submission.Lib.CliffordShapeTransport

- import: `import Submission.Lib.CliffordShapeTransport`
- what it holds, in its author's words: "Physical jets of an amplitude from the strip jets of its shape"
- added by x0249

### Submission.Lib.CliffordSharpAngle

- import: `import Submission.Lib.CliffordSharpAngle`
- what it holds, in its author's words: "Angular Hessian control in the outer sector"
- added by x0744

### Submission.Lib.CliffordSharpEnergy

- import: `import Submission.Lib.CliffordSharpEnergy`
- what it holds, in its author's words: "A sharper energy step for a commuted divergence equation"
- added by x0366

### Submission.Lib.CliffordSharpMass

- import: `import Submission.Lib.CliffordSharpMass`
- what it holds, in its author's words: "A sharper bound on the mass of a driven solution"
- added by x0268

### Submission.Lib.CliffordSideBernstein

- import: `import Submission.Lib.CliffordSideBernstein`
- what it holds, in its author's words: "Localization of a saturated diagonal derivative"
- added by x0284

### Submission.Lib.CliffordSideCache

- import: `import Submission.Lib.CliffordSideCache`
- what it holds, in its author's words: "Cached comparison tables and error estimates on the sides"
- added by x0521

### Submission.Lib.CliffordSideChain

- import: `import Submission.Lib.CliffordSideChain`
- what it holds, in its author's words: "Third order side estimates conditional on a background bound"
- added by x0394

### Submission.Lib.CliffordSideEquation

- import: `import Submission.Lib.CliffordSideEquation`
- what it holds, in its author's words: "Normal equation on the two sloping faces"
- added by x0268

### Submission.Lib.CliffordSideJets

- import: `import Submission.Lib.CliffordSideJets`
- what it holds, in its author's words: "Diagonal derivatives on the triangle"
- added by x0268

### Submission.Lib.CliffordSidePolynomial

- import: `import Submission.Lib.CliffordSidePolynomial`
- what it holds, in its author's words: "Lower order terms in the side equation"
- added by x0344

### Submission.Lib.CliffordSideProbe

- import: `import Submission.Lib.CliffordSideProbe`
- what it holds, in its author's words: "One-sided probes all the way down to radius 1/32"
- added by x0280

### Submission.Lib.CliffordSideTaylor

- import: `import Submission.Lib.CliffordSideTaylor`
- what it holds, in its author's words: "Transporting the symbolic source bounds to Taylor polynomials"
- added by x0394

### Submission.Lib.CliffordSignedBernstein

- import: `import Submission.Lib.CliffordSignedBernstein`
- what it holds, in its author's words: "Angular derivatives of the signed field from pointwise tests"
- added by x0676

### Submission.Lib.CliffordSignedProduct

- import: `import Submission.Lib.CliffordSignedProduct`
- what it holds, in its author's words: "Weighted tests for both signed heights on the closed triangle"
- added by x0437

### Submission.Lib.CliffordSignedSystem

- import: `import Submission.Lib.CliffordSignedSystem`
- what it holds, in its author's words: "The prescribed equation in the signed height and weighted gradient estimates"
- added by x0439

### Submission.Lib.CliffordSlice

- import: `import Submission.Lib.CliffordSlice`
- what it holds, in its author's words: "One angular slice of the Gaussian strip"
- added by x0128

### Submission.Lib.CliffordSliceDual

- import: `import Submission.Lib.CliffordSliceDual`
- what it holds, in its author's words: "Elimination of both derivatives in a strip Hessian inequality"
- added by x0143

### Submission.Lib.CliffordSliceFit

- import: `import Submission.Lib.CliffordSliceFit`
- what it holds, in its author's words: "Exact Gaussian slices with global estimates"
- added by x0156

### Submission.Lib.CliffordSliceFlux

- import: `import Submission.Lib.CliffordSliceFlux`
- what it holds, in its author's words: "Comparison by a flux on an angular slice"
- added by x0128

### Submission.Lib.CliffordSliceHessian

- import: `import Submission.Lib.CliffordSliceHessian`
- what it holds, in its author's words: "The strip Hessian on scaled variations"
- added by x0128

### Submission.Lib.CliffordSliceMax

- import: `import Submission.Lib.CliffordSliceMax`
- what it holds, in its author's words: "Uniform slice estimates with two Neumann ends"
- added by x0231

### Submission.Lib.CliffordSlicePositive

- import: `import Submission.Lib.CliffordSlicePositive`
- what it holds, in its author's words: "Three slice certificates give constrained positivity of the energy"
- added by x0111

### Submission.Lib.CliffordSliceRegion

- import: `import Submission.Lib.CliffordSliceRegion`
- what it holds, in its author's words: "Slice certificates on three radial intervals give constrained positivity"
- added by x0151

### Submission.Lib.CliffordSliceSchur

- import: `import Submission.Lib.CliffordSliceSchur`
- what it holds, in its author's words: "Simplified dual bound on the strip Hessian"
- added by x0143

### Submission.Lib.CliffordSobolev

- import: `import Submission.Lib.CliffordSobolev`
- what it holds, in its author's words: "A sup estimate by rotational energies on a sphere"
- added by x0046

### Submission.Lib.CliffordSquare

- import: `import Submission.Lib.CliffordSquare`
- what it holds, in its author's words: "A strict crossing of the Clifford level on any positive strip solution"
- added by x0107

### Submission.Lib.CliffordSquareTrace

- import: `import Submission.Lib.CliffordSquareTrace`
- what it holds, in its author's words: "A quantitative trace estimate on a square"
- added by x0312

### Submission.Lib.CliffordStationary

- import: `import Submission.Lib.CliffordStationary`
- what it holds, in its author's words: "Spectral criterion for the signed Gaussian profile"
- added by x0006

### Submission.Lib.CliffordStencil

- import: `import Submission.Lib.CliffordStencil`
- what it holds, in its author's words: "Finite interior tests for positive-scale collocation with linear tolerance"
- added by x0039

### Submission.Lib.CliffordStrip

- import: `import Submission.Lib.CliffordStrip`
- what it holds, in its author's words: "Fixed strip coordinates for the angular equations"
- added by x0064

### Submission.Lib.CliffordStripCommute

- import: `import Submission.Lib.CliffordStripCommute`
- what it holds, in its author's words: "The prescribed strip equation differentiated along a solution"
- added by x0249

### Submission.Lib.CliffordStripContact

- import: `import Submission.Lib.CliffordStripContact`
- what it holds, in its author's words: "Maximum principle and peak tests on the physical triangle"
- added by x0202

### Submission.Lib.CliffordStripDrive

- import: `import Submission.Lib.CliffordStripDrive`
- what it holds, in its author's words: "Prescribed curvature on the triangle at a positive scale"
- added by x0137

### Submission.Lib.CliffordStripMass

- import: `import Submission.Lib.CliffordStripMass`
- what it holds, in its author's words: "Quantitative sampling and interpolation for the strip mass"
- added by x0202

### Submission.Lib.CliffordStripMaximum

- import: `import Submission.Lib.CliffordStripMaximum`
- what it holds, in its author's words: "Maximum tests for the strip including the outer corners"
- added by x0227

### Submission.Lib.CliffordStripModel

- import: `import Submission.Lib.CliffordStripModel`
- what it holds, in its author's words: "Equivalence of the fixed triangle and strip equations"
- added by x0107

### Submission.Lib.CliffordStripPrincipal

- import: `import Submission.Lib.CliffordStripPrincipal`
- what it holds, in its author's words: "Principal part and edge drifts of the prescribed strip equation"
- added by x0227

### Submission.Lib.CliffordStripSeed

- import: `import Submission.Lib.CliffordStripSeed`
- what it holds, in its author's words: "Transport a reference with slack from the Gaussian equation to positive scales"
- added by x0137

### Submission.Lib.CliffordStripSigned

- import: `import Submission.Lib.CliffordStripSigned`
- what it holds, in its author's words: "Pointwise bounds for the signed displacement from the strip mass"
- added by x0267

### Submission.Lib.CliffordStripSpeed

- import: `import Submission.Lib.CliffordStripSpeed`
- what it holds, in its author's words: "Relating the conormal length and strip area"
- added by x0137

### Submission.Lib.CliffordStripTrial

- import: `import Submission.Lib.CliffordStripTrial`
- what it holds, in its author's words: "A quantitative local criterion for constructing the references"
- added by x0200

### Submission.Lib.CliffordStripTrials

- import: `import Submission.Lib.CliffordStripTrials`
- what it holds, in its author's words: "Finite trials on a single fixed strip"
- added by x0099

### Submission.Lib.CliffordStripVariation

- import: `import Submission.Lib.CliffordStripVariation`
- what it holds, in its author's words: "The driven linearized equation, pointwise on the strip"
- added by x0249

### Submission.Lib.CliffordSupport

- import: `import Submission.Lib.CliffordSupport`
- what it holds, in its author's words: "The triangle equation and a criterion using dual norm bounds"
- added by x0069

### Submission.Lib.CliffordTable

- import: `import Submission.Lib.CliffordTable`
- what it holds, in its author's words: "A smooth center with a small absolute Chebyshev coefficient sum"
- added by x0288

### Submission.Lib.CliffordTaper

- import: `import Submission.Lib.CliffordTaper`
- what it holds, in its author's words: "A spatially weighted criterion for the columns"
- added by x0384

### Submission.Lib.CliffordTaylorContact

- import: `import Submission.Lib.CliffordTaylorContact`
- what it holds, in its author's words: "Finite-dimensional contact tests for the prescribed triangle equation"
- added by x0295

### Submission.Lib.CliffordThinTrial

- import: `import Submission.Lib.CliffordThinTrial`
- what it holds, in its author's words: "A thin collar criterion for the Gaussian prescription"
- added by x0200

### Submission.Lib.CliffordThirdProbe

- import: `import Submission.Lib.CliffordThirdProbe`
- what it holds, in its author's words: "One-sided chord estimates for third derivatives on the triangle"
- added by x0310

### Submission.Lib.CliffordTip

- import: `import Submission.Lib.CliffordTip`
- what it holds, in its author's words: "Smooth comparison charts with any prescribed positive even germ at the tip"
- added by x0116

### Submission.Lib.CliffordTipBands

- import: `import Submission.Lib.CliffordTipBands`
- what it holds, in its author's words: "Polynomial bounds on even amplitudes from the strip window"
- added by x0663

### Submission.Lib.CliffordTipBessel

- import: `import Submission.Lib.CliffordTipBessel`
- what it holds, in its author's words: "Cubic tests for the prescribed graph equation on the triangle"
- added by x0735

### Submission.Lib.CliffordTipChart

- import: `import Submission.Lib.CliffordTipChart`
- what it holds, in its author's words: "A certificate for the low-order tip bounds"
- added by x0436

### Submission.Lib.CliffordTipChord

- import: `import Submission.Lib.CliffordTipChord`
- what it holds, in its author's words: "Recovering the amplitude from increments of the signed height"
- added by x0477

### Submission.Lib.CliffordTipCone

- import: `import Submission.Lib.CliffordTipCone`
- what it holds, in its author's words: "Integrating a cone under the signed displacement near the tip"
- added by x0360

### Submission.Lib.CliffordTipCoupling

- import: `import Submission.Lib.CliffordTipCoupling`
- what it holds, in its author's words: "Coupling adjacent derivatives at the two edges of the tip"
- added by x0626

### Submission.Lib.CliffordTipCubic

- import: `import Submission.Lib.CliffordTipCubic`
- what it holds, in its author's words: "Exclusion of a third-order peak at the collapsed vertex"
- added by x0357

### Submission.Lib.CliffordTipDirections

- import: `import Submission.Lib.CliffordTipDirections`
- what it holds, in its author's words: "Signed derivatives along a diagonal"
- added by x0625

### Submission.Lib.CliffordTipEstimates

- import: `import Submission.Lib.CliffordTipEstimates`
- what it holds, in its author's words: "Quantitative estimates through order four in squared radii"
- added by x0357

### Submission.Lib.CliffordTipFit

- import: `import Submission.Lib.CliffordTipFit`
- what it holds, in its author's words: "Exact slices with uniform higher derivative bounds at the two ends"
- added by x0211

### Submission.Lib.CliffordTipGradient

- import: `import Submission.Lib.CliffordTipGradient`
- what it holds, in its author's words: "First derivatives on the closed triangle near the tip"
- added by x0356

### Submission.Lib.CliffordTipHessian

- import: `import Submission.Lib.CliffordTipHessian`
- what it holds, in its author's words: "A Hessian bound by probing the first derivatives on two diagonal segments"
- added by x0356

### Submission.Lib.CliffordTipMass

- import: `import Submission.Lib.CliffordTipMass`
- what it holds, in its author's words: "Peaks of order one and two near the tip, away from the axis"
- added by x0267

### Submission.Lib.CliffordTipModel

- import: `import Submission.Lib.CliffordTipModel`
- what it holds, in its author's words: "A regular comparison amplitude for the Gaussian tip"
- added by x0393

### Submission.Lib.CliffordTipSlope

- import: `import Submission.Lib.CliffordTipSlope`
- what it holds, in its author's words: "Third derivatives on the triangle via signed fourth derivatives"
- added by x0476

### Submission.Lib.CliffordTipTaylor

- import: `import Submission.Lib.CliffordTipTaylor`
- what it holds, in its author's words: "A third order bound for a Jacobi field at the vertex"
- added by x0393

### Submission.Lib.CliffordTipTest

- import: `import Submission.Lib.CliffordTipTest`
- what it holds, in its author's words: "A cubic cutoff for the Bernstein comparison"
- added by x0360

### Submission.Lib.CliffordTransport

- import: `import Submission.Lib.CliffordTransport`
- what it holds, in its author's words: "Measuring the physical graphs by their third jets"
- added by x0087

### Submission.Lib.CliffordTrialChart

- import: `import Submission.Lib.CliffordTrialChart`
- what it holds, in its author's words: "Changing radial parameter for a Gaussian trial"
- added by x0222

### Submission.Lib.CliffordTrialSlope

- import: `import Submission.Lib.CliffordTrialSlope`
- what it holds, in its author's words: "A strict slope estimate on the thin collar for the Gaussian trial"
- added by x0247

### Submission.Lib.CliffordTriangle

- import: `import Submission.Lib.CliffordTriangle`
- what it holds, in its author's words: "The Gaussian angular problem from a single function on a fixed strip"
- added by x0051

### Submission.Lib.CliffordTwinGradient

- import: `import Submission.Lib.CliffordTwinGradient`
- what it holds, in its author's words: "A local radial gradient estimate with variable coefficients"
- added by x0460

### Submission.Lib.CliffordVertexBounds

- import: `import Submission.Lib.CliffordVertexBounds`
- what it holds, in its author's words: "Two uniform exclusions for variations"
- added by x0752

### Submission.Lib.CliffordVertexLaw

- import: `import Submission.Lib.CliffordVertexLaw`
- what it holds, in its author's words: "Necessary conditions for gradient peaks near either outer vertex"
- added by x0270

### Submission.Lib.CliffordVertexTilt

- import: `import Submission.Lib.CliffordVertexTilt`
- what it holds, in its author's words: "A contact criterion at the double degeneracy"
- added by x0458

### Submission.Lib.CliffordWeightedSlice

- import: `import Submission.Lib.CliffordWeightedSlice`
- what it holds, in its author's words: "Directional derivative control from a radially weighted Hessian"
- added by x0312

### Submission.Lib.CliffordWiener

- import: `import Submission.Lib.CliffordWiener`
- what it holds, in its author's words: "Finite Chebyshev algebras for the column criterion"
- added by x0323

### Submission.Lib.CliffordWindow

- import: `import Submission.Lib.CliffordWindow`
- what it holds, in its author's words: "A comparison function and second variation on the fixed Gaussian strip"
- added by x0082

### Submission.Lib.CliffordWindowBounds

- import: `import Submission.Lib.CliffordWindowBounds`
- what it holds, in its author's words: "Uniform margins from the comparison table"
- added by x0110

### Submission.Lib.CliffordWindowChart

- import: `import Submission.Lib.CliffordWindowChart`
- what it holds, in its author's words: "Extending smooth positive-slope triangle charts"
- added by x0110

### Submission.Lib.CliffordWindowDiffusion

- import: `import Submission.Lib.CliffordWindowDiffusion`
- what it holds, in its author's words: "Lower bounds for the radial diffusion coefficient on the middle bands"
- added by x0761

### Submission.Lib.CliffordWindowEnvelope

- import: `import Submission.Lib.CliffordWindowEnvelope`
- what it holds, in its author's words: "An angular envelope for the center of the comparison window"
- added by x0348

### Submission.Lib.CliffordWindowForm

- import: `import Submission.Lib.CliffordWindowForm`
- what it holds, in its author's words: "A fixed lower comparison form for the Gaussian strip"
- added by x0159

### Submission.Lib.CliffordWindowPair

- import: `import Submission.Lib.CliffordWindowPair`
- what it holds, in its author's words: "Both gradient estimates on a radially rescaled rectangle"
- added by x0591

### Submission.Lib.CliffordWindowPath

- import: `import Submission.Lib.CliffordWindowPath`
- what it holds, in its author's words: "Prescribing a multiple of the first variation on the fixed strip"
- added by x0126

### Submission.Lib.CliffordWindowSeed

- import: `import Submission.Lib.CliffordWindowSeed`
- what it holds, in its author's words: "Smooth triangle charts approximating the comparison in the window norm"
- added by x0110

### Submission.Lib.CliffordWindowTower

- import: `import Submission.Lib.CliffordWindowTower`
- what it holds, in its author's words: "Interval enclosures for angular and weighted radial derivatives of the window"
- added by x0664

### Submission.Lib.RadialIntegration

- import: `import Submission.Lib.RadialIntegration`
- what it holds, in its author's words: "Radial integration of a divergence inequality"
- added by x0018
