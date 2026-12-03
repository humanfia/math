-- Adapted from this LOT tree, obligation o084 (br3_gevrey_unit_population_moment),
-- session x0326, branch x0326, commit 9fd7d1a, files
-- Submission/Obl/br3_gevrey_unit_population_moment/Packet/Frozen.lean (`RawPacketGrowth`) and
-- Submission/Obl/br3_gevrey_unit_population_moment/Packet/Adapter.lean (`rawPacketGrowth_iff`).
-- Only the namespace and the module paths were changed.
import Submission.Obl.br3_packet_preliminary_rate.Systems

/-!
The definition-free growth predicate of the frozen statement, and its identification
with the structured `PacketGrowth` of `Systems.lean`.
-/

namespace Submission.Obl.br3_packet_preliminary_rate

def RawPacketGrowth (γ β : ℝ) : Prop :=
let E := EuclideanSpace ℝ (Fin 2);
let rect := fun (U : E →ₗᵢ[ℝ] E) (z : E) (w₀ w₁ : ℝ) (v : E) => |(U (v - z)) 0| ≤ w₀ ∧ |(U (v - z)) 1| ≤ w₁;
let phase := fun (a₀ a₁ : ℝ) (A : ℕ → ℝ) (σ : ℝ) (ζ : E → E → E) (Φ : ℝ → E → E → ℝ) =>
  (σ = 1 ∨ σ = -1) ∧
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry (fun c => Function.uncurry (Φ c))) ∧
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry ζ) ∧
  (∀ v p u w, inner ℝ (fderiv ℝ (ζ v) p u) w = inner ℝ u (fderiv ℝ (ζ v) p w)) ∧
  (∀ v p u, a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ∧
    σ * inner ℝ (fderiv ℝ (ζ v) p u) u ≤ a₁ * ‖u‖ ^ 2) ∧
  (∀ (k : ℕ) (q : E × E), ‖iteratedFDeriv ℝ k (Function.uncurry (fun v => fderiv ℝ (ζ v))) q‖ ≤ A k) ∧
  (∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ x v, HasGradientAt (Φ c x) (ζ v (x - c • v)) v);
let win := fun (R : ℝ) (M : ℕ → ℝ) (ψ : E → ℂ) => ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧
  (∀ v, ψ v ≠ 0 → ‖v‖ ≤ R) ∧ ∀ k v, ‖iteratedFDeriv ℝ k ψ v‖ ≤ M k;
let score := fun (n k : ℕ) (q : Fin n → Fin k → ℝ) (mass : Fin n → ℝ) (ell : ℝ) (b a : Fin k → ℝ) =>
  (∑ i, Real.negMulLog (∑ j, q i j)) +
  (1 / 2 : ℝ) * (∑ i, ∑ j, q i j * Real.log ((∑ l, q l j) / q i j)) +
  (3 / 2 : ℝ) * (∑ i, ∑ j, q i j * Real.log (mass i)) +
  (ell / 2) * (∑ i, ∑ j, q i j * ((1 + γ) * b j + (1 - γ) * a j));
∀ (R a₀ a₁ : ℝ) (A M : ℕ → ℝ) (J : ℕ) (Hlo Hhi tlo : ℝ),
  (0 < a₀ ∧ 0 < tlo ∧ tlo ≤ Hlo ∧ Hlo ≤ Hhi ∧ 1 ≤ R ∧ 0 < J ∧
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ k, A k ≤ A₀ ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) →
  ∀ ν : ℝ, 0 < ν → ∃ e₀ : ℝ, 0 < e₀ ∧
  ∀ (e lam t σ : ℝ) (ζ : E → E → E) (Φ : ℝ → E → E → ℝ),
  let ell := Real.log (1 / e);
  let H := Real.log lam / ell;
  let r₀ := lam ^ (-(1 : ℝ) / 2);
  let rho := r₀ * e ^ (-(t / 2));
  let sig := r₀ * e ^ (t / 2);
  let nt : ℕ := ⌈t * Real.logb 2 (1 / e)⌉₊;
  let box := fun x : ℝ => min ⌊x * 2 ^ nt⌋ (2 ^ nt - 1 : ℤ);
  let ctr := fun k : ℤ => ((k : ℝ) + 1 / 2) / 2 ^ nt;
  ∀ (n : ℕ) (V X : Fin n → E) (eta : Fin n → E → ℂ) (co : Fin n → ℂ) (col : Fin n → ℕ)
    (m : ℕ) (c : Fin m → ℝ) (W Y : Fin m → E) (psi : Fin m → E → ℂ) (scol : Fin m → ℕ),
  let pos := fun O => Y O + (ctr (box (c O)) - c O) • W O;
  let input := fun v => ∑ i, co i * ((r₀⁻¹ : ℝ) : ℂ) * eta i (r₀⁻¹ • (v - V i)) *
    Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) (X i) v : ℝ) : ℂ)));
  let mass := fun O => ‖((rho⁻¹ : ℝ) : ℂ) * ∫ v, Complex.exp (Complex.I * ((lam * Φ (c O) (Y O) v : ℝ) : ℂ)) *
    psi O (rho⁻¹ • (v - W O)) * input v‖ ^ 2;
  (0 < e ∧ e < 1 ∧ 1 < lam ∧ Hlo ≤ H ∧ H ≤ Hhi ∧ tlo ≤ t ∧ t ≤ H ∧
    phase a₀ a₁ A σ ζ Φ ∧
    (∀ i, col i < J) ∧
    (∀ i j, i ≠ j → col i = col j → r₀ ≤ ‖V i - V j‖ ∨ r₀ ≤ ‖X i - X j‖) ∧
    (∀ i, ‖V i‖ ≤ R ∧ ‖X i‖ ≤ R ∧ win R M (eta i)) ∧
    (∀ O, scol O < J) ∧
    (∀ O O', O ≠ O' → scol O = scol O' → box (c O) = box (c O') →
      rho ≤ ‖W O - W O'‖ ∨ sig ≤ ‖pos O - pos O'‖) ∧
    (∀ O, c O ∈ Set.Icc (0 : ℝ) 1 ∧ ‖W O‖ ≤ R ∧ ‖Y O‖ ≤ R ∧ win R M (psi O))) →
  e < e₀ → ∀ K : ℝ,
  ((∀ (k : ℕ) (q : Fin n → Fin k → ℝ) (U : Fin k → (E →ₗᵢ[ℝ] E)) (z w : Fin k → E)
      (b a : Fin k → ℝ),
      (∀ i j, 0 ≤ q i j) → (∑ i, ∑ j, q i j) = 1 →
      (∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j ≤ H / 2) →
      (∀ i j, 0 < q i j → co i ≠ 0 ∧ rect (U j) (z j) (e ^ b j) (e ^ a j) (V i) ∧
        rect (U j) (w j) (e ^ b j) (e ^ a j) (X i)) →
      score n k q (fun i => ‖co i‖ ^ 2) ell b a ≤ K * ell) ∧
    (3 / 2 : ℝ) * Real.log (∑ i, ‖co i‖ ^ 2) ≤ K * ell) →
  ∀ (k : ℕ) (pi : Fin m → Fin k → ℝ) (dk : Fin k → ℤ) (U : Fin k → (E →ₗᵢ[ℝ] E))
    (z w : Fin k → E) (b a : Fin k → ℝ),
  ((∀ O j, 0 ≤ pi O j) ∧ (∑ O, ∑ j, pi O j) = 1 ∧
    ∀ O j, 0 < pi O j →
      (0 ≤ b j ∧ b j ≤ a j ∧ a j ≤ (H - t) / 2) ∧
      (box (c O) = dk j ∧ rect (U j) (z j) (e ^ b j) (e ^ a j) (W O) ∧
        rect (U j) (w j) (e ^ (b j + t)) (e ^ (a j + t)) (pos O)) ∧ 0 < mass O) →
  score m k pi mass ell b a ≤ (K + (β + ν) * t) * ell

/-- Flattening the system and aperture structures preserves the exact growth predicate. -/
theorem rawPacketGrowth_iff (γ β : ℝ) : RawPacketGrowth γ β ↔ PacketGrowth γ β := by
  constructor
  · intro h B hB ν hν
    obtain ⟨e₀, he₀, H⟩ := h B.R B.a₀ B.a₁ B.A B.M B.J B.Hlo B.Hhi B.tlo hB ν hν
    refine ⟨e₀, he₀, ?_⟩
    intro S hS he K hK k pi D hpi
    exact H S.ε S.lam S.t S.σ S.ζ S.Φ S.n S.V S.X S.η S.co S.col
      S.m S.c S.W S.Y S.ψ S.scol hS he K hK k pi
      (fun j => (D j).k) (fun j => (D j).U) (fun j => (D j).z) (fun j => (D j).w)
      (fun j => (D j).b) (fun j => (D j).a) hpi
  · intro h R a₀ a₁ A M J Hlo Hhi tlo hB ν hν
    let B : ClassBounds := ⟨a₀, a₁, A, R, M, J, Hlo, Hhi, tlo⟩
    obtain ⟨e₀, he₀, H⟩ := h B hB ν hν
    refine ⟨e₀, he₀, ?_⟩
    intro e lam t σ ζ Φ
    dsimp only
    intro n V X eta co col m c W Y psi scol
    intro hS he K hK k pi dk U z w b a hpi
    let S : PacketSystem := ⟨e, lam, t, σ, ζ, Φ, n, V, X, eta, co, col, m, c, W, Y, psi, scol⟩
    exact H S hS he K hK k pi (fun j => ⟨dk j, U j, z j, w j, b j, a j⟩) hpi

end Submission.Obl.br3_packet_preliminary_rate
