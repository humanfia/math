import Submission.Obl.br3_gevrey_unit_population_moment.Packet.Growth
import Submission.Lib.BR3PacketCredit.FaithfulTransport

/-!
The definition-free versions used in the frozen child statements. Only
Mathlib objects occur in their bodies. The local let bindings make the
long formulas legible while keeping them closed under the trusted context.
-/

namespace Submission.Obl.br3_gevrey_unit_population_moment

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

/-- Physical one-normal-bin coherence with independent site windows. -/
def StripCoherence : Prop :=
let E := EuclideanSpace ℝ (Fin 2);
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
∀ R W K a₀ a₁ A : ℝ, 1 ≤ R → 1 ≤ W → 1 ≤ K → 0 < a₀ → 1 ≤ A →
  ∀ (Js Jt : ℕ) (Ms Mt : ℕ → ℝ), ∃ C : ℝ, 0 < C ∧
  ∀ (lam σ : ℝ), 0 < lam → ∀ (ζ : E → E → E) (Φ : ℝ → E → E → ℝ),
  phase a₀ a₁ (fun k => A ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) σ ζ Φ →
  ∀ cr ct : ℝ, cr ∈ Set.Icc (0 : ℝ) 1 → ct ∈ Set.Icc (0 : ℝ) 1 →
  ∀ s rho T : ℝ, 0 < s → s ≤ rho → rho ≤ 1 → lam * s ^ 2 = 1 → 1 ≤ T →
  ∀ (U : E →ₗᵢ[ℝ] E) (vs vt x : E) (n : ℕ) (V X : Fin n → E)
    (eta : Fin n → E → ℂ) (co : Fin n → ℂ) (cols : Fin n → Fin Js),
  (∀ i j, i ≠ j → cols i = cols j → s ≤ ‖V i - V j‖ ∨ s ≤ ‖X i - X j‖) →
  (∀ i, |(U (V i - vs)) 1| ≤ W * s ∧ ‖X i + (ct - cr) • V i - x‖ ≤ T * s) →
  (∀ i, win R Ms (eta i)) →
  ∀ (m : ℕ) (V₀ X₀ : Fin m → E) (psi : Fin m → E → ℂ) (colt : Fin m → Fin Jt),
  (∀ i j, i ≠ j → colt i = colt j → rho ≤ ‖V₀ i - V₀ j‖ ∨ (lam * rho)⁻¹ ≤ ‖X₀ i - X₀ j‖) →
  (∀ i, ‖V₀ i - vt‖ ≤ K * rho ∧ |(U (X₀ i - x)) 0| ≤ K * s ∧ |(U (X₀ i - x)) 1| ≤ K * (lam * rho)⁻¹) →
  (∀ i, win R Mt (psi i)) →
  (∑ j, (rho⁻¹ * ‖∫ v, Complex.exp (Complex.I * ((lam * Φ ct (X₀ j) v : ℝ) : ℂ)) *
    psi j (rho⁻¹ • (v - V₀ j)) *
    (∑ i, co i * ((s⁻¹ : ℝ) : ℂ) * eta i (s⁻¹ • (v - V i)) *
      Complex.exp (-(Complex.I * ((lam * Φ cr (X i) v : ℝ) : ℂ))))‖) ^ 2) ≤
    C * T ^ 2 * (s / rho) * ∑ i, ‖co i‖ ^ 2

/-- A least valid rate admits finite physical-cut repayment chains. -/
def RawCriticalRepayment : Prop :=
  let G := RawPacketGrowth;
  ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ β : ℝ, 0 ≤ β → β ≤ 1 →
  G γ β → (∀ Δ : ℝ, 0 < Δ → ¬ G γ (β - Δ)) → γ / 2 < β →
  ∀ q : ℕ, ∃ h : ℝ, 0 < h ∧ ∃ k err : ℕ → ℝ, ∃ E : ℝ,
    k 0 = 0 ∧ (∀ i < q, k i + (4 * β - 2 * γ) * h - err i ≤ k (i + 1)) ∧
    k q ≤ 2 * h + E ∧ (∑ i ∈ Finset.range q, err i) + E ≤ h

end Submission.Obl.br3_gevrey_unit_population_moment
