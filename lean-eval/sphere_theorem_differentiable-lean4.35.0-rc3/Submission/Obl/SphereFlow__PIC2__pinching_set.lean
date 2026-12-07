import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__PIC2__bw_cone_geometry
import Submission.Obl.SphereFlow__PIC2__bw_cone_transversality
import Submission.Obl.SphereFlow__PIC2__shifted_cone_step
import Submission.Obl.SphereFlow__PIC2__shifted_cone_exhaustion
import Submission.Obl.SphereFlow__PIC2__bw_cone_pinching
import Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder

set_option linter.unusedVariables false

/-! The explicit six-child decomposition is documented in the submitted PROOF.md. -/

theorem Submission.SphereFlow.PIC2.pinching_set : (∀ n : ℕ, 4 ≤ n → ∀ (R : ℝ → Fin n → Fin n → Fin n → Fin n → ℝ) (T : ℝ), (((∀ i j k l, R 0 i j k l = -R 0 j i k l) ∧ (∀ i j k l, R 0 i j k l = R 0 k l i j) ∧ ∀ i j k l, R 0 i j k l + R 0 j k i l + R 0 k i j l = 0) ∧ ∀ e : Fin 4 → Fin n → ℝ, (∀ a b, ∑ i, e a i * e b i = if a = b then 1 else 0) → ∀ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 → 0 ≤ (∑ i, ∑ j, ∑ k, ∑ l, R 0 i j k l * e 0 i * e 2 j * e 0 k * e 2 l) + a ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R 0 i j k l * e 0 i * e 3 j * e 0 k * e 3 l) + b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R 0 i j k l * e 1 i * e 2 j * e 1 k * e 2 l) + a ^ 2 * b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R 0 i j k l * e 1 i * e 3 j * e 1 k * e 3 l) - 2 * a * b * (∑ i, ∑ j, ∑ k, ∑ l, R 0 i j k l * e 0 i * e 1 j * e 2 k * e 3 l)) → (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt R (fun i j k l => ∑ p, ∑ q, (R t i j p q * R t k l p q + 2 * R t i p k q * R t j p l q - 2 * R t i p l q * R t j p k q)) (Set.Icc 0 T) t) → ∀ t ∈ Set.Icc 0 T, ((∀ i j k l, R t i j k l = -R t j i k l) ∧ (∀ i j k l, R t i j k l = R t k l i j) ∧ ∀ i j k l, R t i j k l + R t j k i l + R t k i j l = 0) ∧ ∀ e : Fin 4 → Fin n → ℝ, (∀ a b, ∑ i, e a i * e b i = if a = b then 1 else 0) → ∀ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 → 0 ≤ (∑ i, ∑ j, ∑ k, ∑ l, R t i j k l * e 0 i * e 2 j * e 0 k * e 2 l) + a ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R t i j k l * e 0 i * e 3 j * e 0 k * e 3 l) + b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R t i j k l * e 1 i * e 2 j * e 1 k * e 2 l) + a ^ 2 * b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R t i j k l * e 1 i * e 3 j * e 1 k * e 3 l) - 2 * a * b * (∑ i, ∑ j, ∑ k, ∑ l, R t i j k l * e 0 i * e 1 j * e 2 k * e 3 l)) → ∀ n : ℕ, 4 ≤ n → ∀ K : Set (Fin n → Fin n → Fin n → Fin n → ℝ), IsCompact K → (∀ R ∈ K, ((∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = R k l i j) ∧ ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) ∧ ∀ e : Fin 4 → Fin n → ℝ, (∀ a b, ∑ i, e a i * e b i = if a = b then 1 else 0) → ∀ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 → 0 < (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 2 j * e 0 k * e 2 l) + a ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 3 j * e 0 k * e 3 l) + b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 2 j * e 1 k * e 2 l) + a ^ 2 * b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 3 j * e 1 k * e 3 l) - 2 * a * b * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 1 j * e 2 k * e 3 l)) → ∃ F : Set (Fin n → Fin n → Fin n → Fin n → ℝ), K ⊆ F ∧ IsClosed F ∧ Convex ℝ F ∧ (∀ A : Fin n → Fin n → ℝ, (∀ i j, ∑ k, A i k * A j k = if i = j then 1 else 0) → ∀ R ∈ F, (fun i j k l => ∑ a, ∑ b, ∑ c, ∑ d, A i a * A j b * A k c * A l d * R a b c d) ∈ F) ∧ (∀ (R : ℝ → Fin n → Fin n → Fin n → Fin n → ℝ) (T : ℝ), R 0 ∈ F → (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt R (fun i j k l => ∑ p, ∑ q, (R t i j p q * R t k l p q + 2 * R t i p k q * R t j p l q - 2 * R t i p l q * R t j p k q)) (Set.Icc 0 T) t) → ∀ t ∈ Set.Icc 0 T, R t ∈ F) ∧ (∀ ε : ℝ, 0 < ε → ε < 1 → Bornology.IsBounded {R | R ∈ F ∧ ¬∀ u v w z : Fin n → ℝ, ∑ i, u i * u i = 1 → ∑ i, v i * v i = 1 → ∑ i, u i * v i = 0 → ∑ i, w i * w i = 1 → ∑ i, z i * z i = 1 → ∑ i, w i * z i = 0 → ε * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * w i * z j * w k * z l) ≤ (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * u i * v j * u k * v l)}) := by
  intro hODE n hn K hKcompact hKstrict
  let alg : (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop := fun R => (∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = R k l i j) ∧ ∀ i j k l, R i j k l + R j k i l + R k i j l = 0
  let round : (Fin n → Fin n → Fin n → Fin n → ℝ) := fun i j k l => (if i = k then 1 else 0) * (if j = l then 1 else 0) - (if i = l then 1 else 0) * (if j = k then 1 else 0)
  let ric : (Fin n → Fin n → Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) := fun R i j => ∑ k, R i k j k
  let scal : (Fin n → Fin n → Fin n → Fin n → ℝ) → ℝ := fun R => ∑ i, ∑ j, R i j i j
  let Q : (Fin n → Fin n → Fin n → Fin n → ℝ) → (Fin n → Fin n → Fin n → Fin n → ℝ) := fun R i j k l => ∑ p, ∑ q, (R i j p q * R k l p q + 2 * R i p k q * R j p l q - 2 * R i p l q * R j p k q)
  let action : (Fin n → Fin n → ℝ) → (Fin n → Fin n → Fin n → Fin n → ℝ) → (Fin n → Fin n → Fin n → Fin n → ℝ) := fun A R i j k l => ∑ a, ∑ b, ∑ c, ∑ d, A i a * A j b * A k c * A l d * R a b c d
  let orthogonal : (Fin n → Fin n → ℝ) → Prop := fun A => ∀ i j, ∑ k, A i k * A j k = if i = j then 1 else 0
  let pic : (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop := fun R => alg R ∧ ∀ e : Fin 4 → Fin n → ℝ, (∀ a b, ∑ i, e a i * e b i = if a = b then 1 else 0) → ∀ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 → 0 ≤ (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 2 j * e 0 k * e 2 l) + a ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 3 j * e 0 k * e 3 l) + b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 2 j * e 1 k * e 2 l) + a ^ 2 * b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 3 j * e 1 k * e 3 l) - 2 * a * b * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 1 j * e 2 k * e 3 l)
  let strict : (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop := fun R => alg R ∧ ∀ e : Fin 4 → Fin n → ℝ, (∀ a b, ∑ i, e a i * e b i = if a = b then 1 else 0) → ∀ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 → 0 < (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 2 j * e 0 k * e 2 l) + a ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 3 j * e 0 k * e 3 l) + b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 2 j * e 1 k * e 2 l) + a ^ 2 * b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 3 j * e 1 k * e 3 l) - 2 * a * b * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 1 j * e 2 k * e 3 l)
  let pinched : ℝ → (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop := fun ε R => ∀ u v w z : Fin n → ℝ, ∑ i, u i * u i = 1 → ∑ i, v i * v i = 1 → ∑ i, u i * v i = 0 → ∑ i, w i * w i = 1 → ∑ i, z i * z i = 1 → ∑ i, w i * z i = 0 → ε * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * w i * z j * w k * z l) ≤ (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * u i * v j * u k * v l)
  let inv : Set (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop := fun F => ∀ (R : ℝ → (Fin n → Fin n → Fin n → Fin n → ℝ)) (T : ℝ), R 0 ∈ F → (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt R (Q (R t)) (Set.Icc 0 T) t) → ∀ t ∈ Set.Icc 0 T, R t ∈ F
  let oinv : Set (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop := fun F => ∀ A : (Fin n → Fin n → ℝ), orthogonal A → ∀ R ∈ F, action A R ∈ F
  let geometry : (ℝ → Set (Fin n → Fin n → Fin n → Fin n → ℝ)) → Prop := fun C => ∀ s : ℝ, 0 < s → IsClosed (C s) ∧ Convex ℝ (C s) ∧ oinv (C s) ∧ (∀ R ∈ C s, alg R) ∧ (∀ r : ℝ, 0 < r → ∀ R, r • R ∈ C s ↔ R ∈ C s) ∧ (∀ h : ℝ, 0 ≤ h → ∀ R ∈ C s, R + h • round ∈ C s)
  let stability : (ℝ → Set (Fin n → Fin n → Fin n → Fin n → ℝ)) → Prop := fun C => ∀ α β : ℝ, 0 < α → α ≤ β → ∀ N : ℝ, 0 < N → ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ s ∈ Set.Icc α β, ∀ R, R + round ∈ C s → scal R ≤ N → R + (2 : ℝ) • round ∈ C (s + η)
  let euler : (ℝ → Set (Fin n → Fin n → Fin n → Fin n → ℝ)) → Prop := fun C => ∀ α β : ℝ, 0 < α → α ≤ β → ∃ c τ : ℝ, 0 < c ∧ 0 < τ ∧ ∀ s ∈ Set.Icc α β, ∀ R ∈ C s, ‖R‖ = 1 → ∀ t ∈ Set.Ioc 0 τ, ∀ S, alg S → ‖S - (R + t • Q R)‖ ≤ c * t → S ∈ C s
  let steps : (ℝ → Set (Fin n → Fin n → Fin n → Fin n → ℝ)) → Prop := fun C => (∀ s : ℝ, 0 < s → inv (C s)) ∧ ∀ α β : ℝ, 0 < α → α ≤ β → ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ s ∈ Set.Icc α β, ∀ h : ℝ, 0 < h → ∀ F0 : Set (Fin n → Fin n → Fin n → Fin n → ℝ), IsClosed F0 → inv F0 → (∀ R ∈ F0, R + h • round ∈ C s) → inv (F0 ∩ {R | R + (2 * h) • round ∈ C (s + η)}) ∧ (∀ R ∈ F0, scal R ≤ h → R + (2 * h) • round ∈ C (s + η))
  let b : ℝ → ℝ := fun s => if s ≤ (1 : ℝ) / 2 then s else 1 / 2
  let a : ℝ → ℝ := fun s => if s ≤ (1 : ℝ) / 2 then (2 * s + ((n : ℝ) - 2) * s ^ 2) / (2 * (1 + ((n : ℝ) - 2) * s ^ 2)) else s
  let p : ℝ → ℝ := fun s => if s ≤ (1 : ℝ) / 2 then 1 - 1 / (1 + ((n : ℝ) - 2) * s ^ 2) else 1 - 4 / ((n : ℝ) - 2 + 8 * s)
  let deform : ℝ → (Fin n → Fin n → Fin n → Fin n → ℝ) → (Fin n → Fin n → Fin n → Fin n → ℝ) := fun s R i j k l => R i j k l + b s * (ric R i k * (if j = l then 1 else 0) - ric R i l * (if j = k then 1 else 0) - ric R j k * (if i = l then 1 else 0) + ric R j l * (if i = k then 1 else 0)) + (2 * (a s - b s) * scal R / (n : ℝ)) * round i j k l
  let cones : ℝ → Set (Fin n → Fin n → Fin n → Fin n → ℝ) := fun s => {R | ∃ S, pic S ∧ (∀ v : Fin n → ℝ, p s * scal S / (n : ℝ) * (∑ i, v i * v i) ≤ ∑ i, ∑ j, ric S i j * v i * v j) ∧ R = deform s S}

  have hgeo : (geometry cones ∧ stability cones) ∧
      ∀ K : Set (Fin n → Fin n → Fin n → Fin n → ℝ), IsCompact K →
        (∀ R ∈ K, strict R) → ∃ s : ℝ, 0 < s ∧ K ⊆ cones s :=
    Submission.SphereFlow.PIC2.bw_cone_geometry n hn
  have hEuler : euler cones :=
    Submission.SphereFlow.PIC2.bw_cone_transversality n hn (hODE n hn)
  have hSteps : steps cones :=
    Submission.SphereFlow.PIC2.shifted_cone_step n hn cones hgeo.1.1 hgeo.1.2 hEuler
  obtain ⟨F, hKF, hclosed, hconvex, horth, hflow, halg, hfar⟩ :=
    Submission.SphereFlow.PIC2.shifted_cone_exhaustion n hn cones hgeo.1.1 hSteps
      K hKcompact (hgeo.2 K hKcompact hKstrict)
  refine ⟨F, hKF, hclosed, hconvex, horth, hflow, ?_⟩
  intro ε hε0 hε1
  let δ : ℝ := (1 + ε) / 2
  have hεδ : ε < δ := by dsimp [δ]; linarith
  have hδ0 : 0 < δ := lt_trans hε0 hεδ
  have hδ1 : δ < 1 := by dsimp [δ]; linarith
  obtain ⟨B, _, hB⟩ := Submission.SphereFlow.PIC2.bw_cone_pinching n hn δ hδ0 hδ1
  obtain ⟨s, h, hBs, _, hh, hshift⟩ := hfar B
  have hbounded := Submission.SphereFlow.PIC2.shifted_pinching_remainder
    n hn ε δ h hε0 hεδ hδ1 (le_of_lt hh)
  apply hbounded.subset
  intro R hR
  exact ⟨halg R hR.1, hB s hBs (R + h • round) (hshift R hR.1), hR.2⟩
