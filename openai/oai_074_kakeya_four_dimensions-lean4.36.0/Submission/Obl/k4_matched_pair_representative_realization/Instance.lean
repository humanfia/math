import Submission.Obl.k4_matched_pair_representative_realization.Interface

/-!
# One frequent index of the realization: input and output data

`PairedData` collects the data and the fields that `paired` provides at one index `k`
(for one slack `ε`), with `N = N k`, `ω = ω k`, ... .  `IndexFacts` collects the global
fields of `paired` at that index.  `RoughAt` is the body of `roughSys` at one index, after
the time scale `2 ^ T` and the slack `κ` have been chosen.
-/

namespace Submission.Obl.k4_matched_pair_representative_realization

open Submission.Obl.k4_quadratic_atlas_normalization

set_option linter.unusedVariables false

/-- Trajectory labels `(index, six affine parameters)`. -/
abbrev Traj := ℕ × (Fin 6 → ℝ)

/-- The block `[j / 2^T, (j + 1) / 2^T]`. -/
noncomputable def block (T : ℕ) (j : ℝ) : Set ℝ := Set.Icc (j / (2 : ℝ) ^ T) ((j + 1) / (2 : ℝ) ^ T)

/-- The global fields of `paired` at one index. -/
structure IndexFacts (N : ℝ) (W : ℕ) (ω : Fin W → ℝ) (ν : Fin W → MeasureTheory.Measure Traj)
    (E : Fin W → Set (Traj × ℝ)) (B : Fin W → ℝ) (Mb Me De : ℕ) : Prop where
  two_le : 2 ≤ N
  ω_nonneg : ∀ γ, 0 ≤ ω γ
  ω_sum : (∑ γ, ω γ) = 1
  ν_prob : ∀ γ, MeasureTheory.IsProbabilityMeasure (ν γ)
  B_bounds : ∀ γ, 0 < B γ ∧ B γ ≤ N ^ Mb ∧ (B γ)⁻¹ ≤ N ^ Mb
  E_meas : ∀ γ, MeasurableSet (E γ)
  E_fmt : ∀ γ i, fmt 7 (N ^ Me) De {r : Fin 7 → ℝ | ((i, fun z : Fin 6 => r z.castSucc), r 6) ∈ E γ}

/-- The data of `paired` at one index, for one slack `κ` and one time scale `2 ^ T`. -/
structure PairedData (N : ℝ) (W : ℕ) (ω : Fin W → ℝ) (ν : Fin W → MeasureTheory.Measure Traj)
    (E : Fin W → Set (Traj × ℝ)) (B : Fin W → ℝ) (L a : ℝ) (M D : ℕ) (κ : ℝ) (T : ℕ) where
  m : ℕ
  J : ℕ
  γ : Fin J → Fin W
  j : Fin J → Fin (2 ^ T)
  c : Fin J → EuclideanSpace ℝ (Fin 2)
  u : Fin J → EuclideanSpace ℝ (Fin 2)
  Q : Fin J → Matrix (Fin 2) (Fin 2) ℝ
  frame : Fin m → Fin J
  P : Fin m → MvPolynomial (Fin 4) ℝ
  S : Fin m → Set (Traj × ℝ)
  H : Fin m → Set (Traj × (ℝ × ℝ))
  β : Fin m → ℝ
  lst : Fin W → (EuclideanSpace ℝ (Fin 3) × ℤ) → Finset (Fin m)
  m_le : (m : ℝ) ≤ N ^ M
  J_le : (J : ℝ) ≤ N ^ M
  frame_ok : ∀ b, Matrix.det (Q b) ≠ 0 ∧ ‖c b‖ + ‖u b‖ ≤ N ^ M ∧
    (∑ i : Fin 2, ∑ i' : Fin 2, (|Q b i i'| + |(Q b)⁻¹ i i'|)) ≤ N ^ M ∧
    (∑ i : Fin 2, ∑ i' : Fin 2, |Q b i i'|) ≤ κ / (2 : ℝ) ^ T
  P_ok : ∀ s, (P s).totalDegree ≤ 2 ∧ (∀ d, |(P s).coeff d| ≤ N ^ M) ∧
    |MvPolynomial.eval (0 : Fin 4 → ℝ)
      (MvPolynomial.pderiv (3 : Fin 4) (MvPolynomial.pderiv (3 : Fin 4) (P s)))| ≤ (δ N L)⁻¹ ∧
    (disc (P s)).totalDegree ≤ 2 ∧ (∀ d, |(disc (P s)).coeff d| ≤ N ^ a)
  S_ok : ∀ s, MeasurableSet (S s) ∧
    (∀ i, fmt 7 (N ^ M) D {r : Fin 7 → ℝ | ((i, fun z : Fin 6 => r z.castSucc), r 6) ∈ S s}) ∧
    ∀ p ∈ S s, p ∈ E (γ (frame s)) ∧ (p.1.1 : ℝ) ≤ N ^ M ∧ (∀ d, |p.1.2 d| ≤ N ^ M) ∧
      p.2 ∈ block T (j (frame s) : ℕ) ∧
      ∀ t ∈ block T (j (frame s) : ℕ),
        ‖Matrix.toEuclideanLin (Q (frame s))⁻¹ (y p.1 t - c (frame s) - t • u (frame s))‖ ≤ κ ∧
        |B (γ (frame s)) * (x p.1 t) 3| ≤ N ^ M ∧
        ‖base T ((j (frame s) : ℕ) : ℝ) κ (c (frame s)) (u (frame s)) (Q (frame s)) p.1 t‖ ≤
          (1 : ℝ) / 8 ∧
        ∀ t' ∈ block T (j (frame s) : ℕ),
          ‖base T ((j (frame s) : ℕ) : ℝ) κ (c (frame s)) (u (frame s)) (Q (frame s)) p.1 t -
            base T ((j (frame s) : ℕ) : ℝ) κ (c (frame s)) (u (frame s)) (Q (frame s)) p.1 t'‖ ≤
            (2 : ℝ) ^ T * |t - t'|
  S_disj : ∀ s s', s ≠ s' → γ (frame s) = γ (frame s') → j (frame s) = j (frame s') →
    Disjoint (S s) (S s')
  lst_card : ∀ γ₀ o, ((lst γ₀ o).card : ℝ) ≤ κ
  lst_fmt : ∀ γ₀ s, MeasurableSet {p | s ∈ lst γ₀ (obs (B γ₀) (δ N L) p)} ∧
    ∀ i, fmt 7 (N ^ M) D
      {r : Fin 7 → ℝ | s ∈ lst γ₀ (obs (B γ₀) (δ N L) ((i, fun z : Fin 6 => r z.castSucc), r 6))}
  H_ok : ∀ s, MeasurableSet (H s) ∧ ∀ p ∈ H s, (p.1, p.2.1) ∈ S s ∧
    p.2.2 ∈ block T (j (frame s) : ℕ) ∧ (p.1, p.2.2) ∈ E (γ (frame s)) ∧
    ∃ s' ∈ lst (γ (frame s)) (obs (B (γ (frame s))) (δ N L) (p.1, p.2.2)), frame s' = frame s ∧
      localPair N a (δ N L) ((2 : ℝ) ^ T) (P s) (P s')
        (base T ((j (frame s) : ℕ) : ℝ) κ (c (frame s)) (u (frame s)) (Q (frame s)) p.1 p.2.1)
        (base T ((j (frame s) : ℕ) : ℝ) κ (c (frame s)) (u (frame s)) (Q (frame s)) p.1)
        (fun t => B (γ (frame s)) * (x p.1 t) 3) p.2.1 (block T (j (frame s) : ℕ))
  β_ok : ∀ s, 0 ≤ β s ∧ ∀ U : Set (EuclideanSpace ℝ (Fin 3)), MeasurableSet U →
    ENNReal.ofReal ((2 : ℝ) ^ T) ^ 2 *
      ((ν (γ (frame s))).prod (MeasureTheory.volume.prod MeasureTheory.volume))
        (H s ∩ {p | base T ((j (frame s) : ℕ) : ℝ) κ (c (frame s)) (u (frame s)) (Q (frame s))
          p.1 p.2.1 ∈ U}) ≤ ENNReal.ofReal (β s) * MeasureTheory.volume U
  β_budget : (∑ s, ω (γ (frame s)) * β s / (2 : ℝ) ^ T) ≤ N ^ a
  cover : ENNReal.ofReal κ⁻¹ ≤ ∑ s, ENNReal.ofReal (ω (γ (frame s)) * (2 : ℝ) ^ T) *
    ((ν (γ (frame s))).prod (MeasureTheory.volume.prod MeasureTheory.volume)) (H s)

/-- The body of `roughSys` at one index, once `κ` and `T` are chosen. -/
def RoughAt (N : ℝ) (W : ℕ) (ω : Fin W → ℝ) (ν : Fin W → MeasureTheory.Measure Traj)
    (E : Fin W → Set (Traj × ℝ)) (B : Fin W → ℝ) (L a : ℝ) (M D : ℕ) (κ : ℝ) (T : ℕ) : Prop :=
  ∃ C' : ℕ, ∃ (γ : Fin C' → Fin W) (j : Fin C' → Fin (2 ^ T))
    (c u : Fin C' → EuclideanSpace ℝ (Fin 2)) (Q : Fin C' → Matrix (Fin 2) (Fin 2) ℝ)
    (R : Fin C' → MvPolynomial (Fin 4) ℝ) (A : Fin C' → Set Traj) (F : Fin C' → Set (Traj × ℝ))
    (lst : Fin W → (EuclideanSpace ℝ (Fin 3) × ℤ) → Finset (Fin C')),
    (C' : ℝ) ≤ N ^ M ∧ (∀ b b', b ≠ b' → γ b = γ b' → j b = j b' → Disjoint (A b) (A b')) ∧
    (∀ γ₁ o, ((lst γ₁ o).card : ℝ) ≤ κ) ∧
    (∀ b, rough N M D κ T ((j b : ℕ) : ℝ) L a (B (γ b)) (E (γ b)) (c b) (u b) (Q b) (R b) (A b)
      (F b) (∀ p ∈ F b, b ∈ lst (γ b) (obs (B (γ b)) (δ N L) p))) ∧
    ENNReal.ofReal κ⁻¹ ≤ ∑ b, ENNReal.ofReal (ω (γ b)) * ((ν (γ b)).prod MeasureTheory.volume) (F b)

end Submission.Obl.k4_matched_pair_representative_realization
