-- Adapted from this LOT tree, obligation o060 (br3_finite_synthesis_moment_of_positive_transport),
-- session x0227, branch x0227, commit 813bd77, file Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/Analytic.lean.
-- Only the namespace and the module paths were changed (and, where noted, the class bounds).
import Submission.Obl.br3_packet_preliminary_rate.Systems

/-!
# The analytic inputs of the preliminary growth bound

At the root cut (`r = 0`) of the growth argument the root synthesis is its own
decomposition.  The proof of `PrelimGrowth` (paper, Proposition 9.6) then uses two
analytic estimates, stated here for the systems of a class:

* `BoxBessel B`: analysis Bessel for the sites of one dyadic time box composed with
  synthesis Bessel for any subfamily of root atoms (the sites of one box are separated in
  velocity and in position transported to the box center, per color);
* `AtomTail B`: the mixed-time decay of a normalized root atom against a site,
  `|⟨atom_T, test_O⟩| ≤ C_k (ρ₀/ρ_t) (1 + |Y_O - X_T - (c_O - 1/2) V_T| / ρ₀)^(-k)`
  (paper (9.15) with `r = 0`; `σ₀ = ρ₀`).

Elementary consequences (disjoint velocity supports) are proved here.
-/

namespace Submission.Obl.br3_packet_preliminary_rate

open scoped BigOperators

namespace PacketSystem

variable (S : PacketSystem)

/-- The normalized root atom `ρ₀⁻¹ η_T((v - V_T)/ρ₀) e^(-i lam Φ(1/2, X_T, v))`. -/
noncomputable def atom (T : Fin S.n) (v : E2) : ℂ :=
  ((S.ρ0⁻¹ : ℝ) : ℂ) * S.η T (S.ρ0⁻¹ • (v - S.V T)) *
    Complex.exp (-(Complex.I * ((S.lam * S.Φ (1 / 2) (S.X T) v : ℝ) : ℂ)))

/-- A finite superposition of root atoms. -/
noncomputable def superpos (𝒯 : Finset (Fin S.n)) (d : Fin S.n → ℂ) (v : E2) : ℂ :=
  ∑ T ∈ 𝒯, d T * S.atom T v

theorem input_eq_superpos : S.input = S.superpos Finset.univ S.co := by
  funext v
  simp only [input, synth, superpos, atom]
  apply Finset.sum_congr rfl
  intro i _
  ring

end PacketSystem

/-- **Box Bessel.** The sites of one time box against any subfamily of root atoms. -/
def BoxBessel (B : ClassBounds) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ S : PacketSystem, S.InClass B → ∀ (k : ℤ) (𝒪 : Finset (Fin S.m)),
    (∀ O ∈ 𝒪, S.box (S.c O) = k) → ∀ (𝒯 : Finset (Fin S.n)) (d : Fin S.n → ℂ),
    (∑ O ∈ 𝒪, ‖S.pairing O (S.superpos 𝒯 d)‖ ^ 2) ≤ C * ∑ T ∈ 𝒯, ‖d T‖ ^ 2

/-- **Atom tail.** Mixed-time decay of a root atom against a site, of every order. -/
def AtomTail (B : ClassBounds) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ S : PacketSystem, S.InClass B → ∀ (O : Fin S.m) (T : Fin S.n),
    ‖S.pairing O (S.atom T)‖ ≤
      C * (S.ρ0 / S.ρt) * (1 + ‖S.Y O - S.X T - (S.c O - 1 / 2) • S.V T‖ / S.ρ0) ^ (-(k : ℝ))

/-- The analytic inputs of `PrelimGrowth`, for every valid class. -/
def PrelimAnalytic : Prop := ∀ B : ClassBounds, B.Valid → BoxBessel B ∧ AtomTail B

namespace PacketSystem

variable {S : PacketSystem}

/-- Pairings are linear in the input. -/
theorem pairing_superpos (O : Fin S.m) (𝒯 : Finset (Fin S.n)) (d : Fin S.n → ℂ)
    (hint : ∀ T ∈ 𝒯, MeasureTheory.Integrable (fun v =>
      Complex.exp (Complex.I * ((S.lam * S.Φ (S.c O) (S.Y O) v : ℝ) : ℂ)) *
        S.ψ O (S.ρt⁻¹ • (v - S.W O)) * S.atom T v)) :
    S.pairing O (S.superpos 𝒯 d) = ∑ T ∈ 𝒯, d T * S.pairing O (S.atom T) := by
  unfold pairing superpos
  have hfun : (fun v => Complex.exp (Complex.I * ((S.lam * S.Φ (S.c O) (S.Y O) v : ℝ) : ℂ)) *
      S.ψ O (S.ρt⁻¹ • (v - S.W O)) * ∑ T ∈ 𝒯, d T * S.atom T v) =
      fun v => ∑ T ∈ 𝒯, d T * (Complex.exp (Complex.I * ((S.lam * S.Φ (S.c O) (S.Y O) v : ℝ) : ℂ)) *
        S.ψ O (S.ρt⁻¹ • (v - S.W O)) * S.atom T v) := by
    funext v
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T _
    ring
  rw [hfun, MeasureTheory.integral_finset_sum _ (fun T hT => (hint T hT).const_mul (d T)),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T _
  rw [MeasureTheory.integral_const_mul]
  ring

/-- Disjoint velocity supports: the pairing of a site with an atom vanishes when the
centers are farther apart than `R (ρ₀ + ρ_t)`. -/
theorem pairing_atom_eq_zero {R : ℝ} (O : Fin S.m) (T : Fin S.n) (hρ0 : 0 < S.ρ0)
    (hρt : 0 < S.ρt) (hψ : ∀ v, S.ψ O v ≠ 0 → ‖v‖ ≤ R) (hη : ∀ v, S.η T v ≠ 0 → ‖v‖ ≤ R)
    (hfar : R * (S.ρ0 + S.ρt) < ‖S.W O - S.V T‖) :
    S.pairing O (S.atom T) = 0 := by
  unfold pairing atom
  have hzero : ∀ v, Complex.exp (Complex.I * ((S.lam * S.Φ (S.c O) (S.Y O) v : ℝ) : ℂ)) *
      S.ψ O (S.ρt⁻¹ • (v - S.W O)) * (((S.ρ0⁻¹ : ℝ) : ℂ) * S.η T (S.ρ0⁻¹ • (v - S.V T)) *
        Complex.exp (-(Complex.I * ((S.lam * S.Φ (1 / 2) (S.X T) v : ℝ) : ℂ)))) = 0 := by
    intro v
    by_cases h1 : S.ψ O (S.ρt⁻¹ • (v - S.W O)) = 0
    · simp [h1]
    by_cases h2 : S.η T (S.ρ0⁻¹ • (v - S.V T)) = 0
    · simp [h2]
    exfalso
    have a1 := hψ _ h1
    have a2 := hη _ h2
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρt] at a1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ0] at a2
    have b1 : ‖v - S.W O‖ ≤ R * S.ρt := by
      rw [inv_mul_le_iff₀ hρt] at a1; linarith
    have b2 : ‖v - S.V T‖ ≤ R * S.ρ0 := by
      rw [inv_mul_le_iff₀ hρ0] at a2; linarith
    have : ‖S.W O - S.V T‖ ≤ R * (S.ρ0 + S.ρt) := by
      calc ‖S.W O - S.V T‖ = ‖(v - S.V T) - (v - S.W O)‖ := by congr 1; abel
        _ ≤ ‖v - S.V T‖ + ‖v - S.W O‖ := norm_sub_le _ _
        _ ≤ R * S.ρ0 + R * S.ρt := add_le_add b2 b1
        _ = R * (S.ρ0 + S.ρt) := by ring
    linarith
  simp_rw [hzero, MeasureTheory.integral_zero, mul_zero]

end PacketSystem

end Submission.Obl.br3_packet_preliminary_rate
