import Submission.Tower.Cohomology.InvariantKummerSimpleRootAdjustment

/-!
# Quadratic anti-invariant Kummer adjustment

This file records the algebraic adjustment needed to descend a cubic Kummer
extension through a quadratic cyclotomic base change.  If the quadratic
involution inverts the cubic roots of unity, taking the anti-invariant part of
a cochain preserves its torsion coboundary after applying the operation twice.
Running Hilbert 90 between those two operations gives a radicand and power
cochain that are both inverted by the involution.
-/

namespace Submission.Tower.Cohomology

set_option linter.unusedSectionVars false

section Abstract

variable {G A : Type*} [Group G] [CommGroup A]
  [MulDistribMulAction G A]

def antiInvariantPart (tau : A ≃* A) (b : G → A) : G → A :=
  fun g => b g / tau (b g)

theorem map_mulCoboundary
    (tau : A ≃* A)
    (hcomm : ∀ (g : G) (x : A), tau (g • x) = g • tau x)
    (b : G → A) (g h : G) :
    g • tau (b h) / tau (b (g * h)) * tau (b g) =
      tau (g • b h / b (g * h) * b g) := by
  rw [map_mul, map_div, hcomm]

theorem antiInvariantPart_mulCoboundary
    (tau : A ≃* A)
    (hcomm : ∀ (g : G) (x : A), tau (g • x) = g • tau x)
    {b : G → A} {c : G × G → A}
    (hb : ∀ g h, g • b h / b (g * h) * b g = c (g, h))
    (g h : G) :
    g • antiInvariantPart tau b h /
          antiInvariantPart tau b (g * h) *
        antiInvariantPart tau b g =
      c (g, h) / tau (c (g, h)) := by
  simp only [antiInvariantPart, smul_div']
  calc
    (g • b h / g • tau (b h)) /
          (b (g * h) / tau (b (g * h))) *
        (b g / tau (b g)) =
      (g • b h / b (g * h) * b g) /
        (g • tau (b h) / tau (b (g * h)) * tau (b g)) := by
          simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
          simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = (g • b h / b (g * h) * b g) /
        tau (g • b h / b (g * h) * b g) := by
      rw [← map_mulCoboundary tau hcomm b g h]
    _ = c (g, h) / tau (c (g, h)) := by rw [hb]

theorem antiInvariantPart_map
    (tau : A ≃* A)
    (htau : ∀ x : A, tau (tau x) = x)
    (b : G → A) (g : G) :
    tau (antiInvariantPart tau b g) =
      (antiInvariantPart tau b g)⁻¹ := by
  simp [antiInvariantPart, htau]

theorem twiceAntiInvariantPart_mulCoboundary
    (tau : A ≃* A)
    (hcomm : ∀ (g : G) (x : A), tau (g • x) = g • tau x)
    {b : G → A} {c : G × G → A}
    (hb : ∀ g h, g • b h / b (g * h) * b g = c (g, h))
    (htauc : ∀ g h, tau (c (g, h)) = (c (g, h))⁻¹)
    (hc : ∀ g h, c (g, h) ^ 3 = 1)
    (g h : G) :
    g • antiInvariantPart tau (antiInvariantPart tau b) h /
          antiInvariantPart tau (antiInvariantPart tau b) (g * h) *
        antiInvariantPart tau (antiInvariantPart tau b) g =
      c (g, h) := by
  rw [antiInvariantPart_mulCoboundary tau hcomm
      (c := fun gh => c gh / tau (c gh))
      (antiInvariantPart_mulCoboundary tau hcomm hb)]
  rw [map_div, htauc, map_inv, htauc]
  have hpow := hc g h
  simp only [div_eq_mul_inv, inv_inv]
  simp only [mul_inv_rev, inv_inv]
  calc
    c (g, h) * c (g, h) * (c (g, h) * c (g, h)) =
        c (g, h) ^ 4 := by simp [pow_succ', mul_assoc]
    _ = c (g, h) := by
      rw [show c (g, h) ^ 4 = c (g, h) ^ 3 * c (g, h) by
        rw [pow_succ', mul_comm]]
      rw [hpow, one_mul]

end Abstract

section Element

variable {G A : Type*} [Group G] [CommGroup A]
  [MulDistribMulAction G A]

def antiInvariantElement (tau : A ≃* A) (a : A) : A :=
  a / tau a

theorem antiInvariantElement_map
    (tau : A ≃* A)
    (htau : ∀ x : A, tau (tau x) = x)
    (a : A) :
    tau (antiInvariantElement tau a) =
      (antiInvariantElement tau a)⁻¹ := by
  simp [antiInvariantElement, htau]

theorem action_antiInvariantElement_div
    (tau : A ≃* A)
    (hcomm : ∀ (g : G) (x : A), tau (g • x) = g • tau x)
    (a : A) (u : G → A)
    (ha : ∀ g, g • a / a = u g ^ 3)
    (g : G) :
    g • antiInvariantElement tau a / antiInvariantElement tau a =
      antiInvariantPart tau u g ^ 3 := by
  simp only [antiInvariantElement, antiInvariantPart, smul_div']
  rw [show g • tau a = tau (g • a) by rw [hcomm]]
  calc
    (g • a / tau (g • a)) / (a / tau a) =
        (g • a / a) / (tau (g • a) / tau a) := by
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = (g • a / a) / tau (g • a / a) := by rw [map_div]
    _ = u g ^ 3 / tau (u g ^ 3) := by rw [ha g]
    _ = (u g / tau (u g)) ^ 3 := by simp only [map_pow, div_pow]

end Element


section Fields


variable (K E : Type) [Field K] [Field E] [Algebra K E]
  [FiniteDimensional K E] [IsGalois K E]

local instance : MulDistribMulAction Gal(E/K) Eˣ :=
  LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K E

/-- Hilbert 90 can be run after taking the quadratic anti-invariant part.
The resulting radicand is exactly inverted by the involution, while its
power coboundary still has the original torsion two-coboundary. -/
theorem exists_antiInvariant_powerGenerator
    (tau : Eˣ ≃* Eˣ)
    (htau : ∀ x : Eˣ, tau (tau x) = x)
    (hcomm : ∀ (g : Gal(E/K)) (x : Eˣ), tau (g • x) = g • tau x)
    {c : Gal(E/K) × Gal(E/K) → Eˣ}
    {b : Gal(E/K) → Eˣ}
    (hb : ∀ g h, g • b h / b (g * h) * b g = c (g, h))
    (htauc : ∀ g h, tau (c (g, h)) = (c (g, h))⁻¹)
    (hc : ∀ g h, c (g, h) ^ 3 = 1) :
    ∃ (a : Eˣ) (b0 : Gal(E/K) → Eˣ),
      tau a = a⁻¹ ∧
      (∀ g, tau (b0 g) = (b0 g)⁻¹) ∧
      (∀ g h, g • b0 h / b0 (g * h) * b0 g = c (g, h)) ∧
      ∀ g, g • a / a = b0 g ^ 3 := by
  let u : Gal(E/K) → Eˣ := antiInvariantPart tau b
  let cu : Gal(E/K) × Gal(E/K) → Eˣ :=
    fun gh => c gh / tau (c gh)
  have hu : ∀ g h, g • u h / u (g * h) * u g = cu (g, h) := by
    intro g h
    exact antiInvariantPart_mulCoboundary tau hcomm hb g h
  have hcu : ∀ g h, cu (g, h) ^ 3 = 1 := by
    intro g h
    dsimp only [cu]
    rw [div_pow, htauc, inv_pow, hc]
    simp
  let aRaw : Eˣ := powerPrimitiveHilbert90Generator K E 3 hu hcu
  let a : Eˣ := antiInvariantElement tau aRaw
  let b0 : Gal(E/K) → Eˣ := antiInvariantPart tau u
  refine ⟨a, b0, ?_, ?_, ?_, ?_⟩
  · exact antiInvariantElement_map tau htau aRaw
  · intro g
    exact antiInvariantPart_map tau htau u g
  · intro g h
    exact twiceAntiInvariantPart_mulCoboundary tau hcomm hb htauc hc g h
  · intro g
    exact action_antiInvariantElement_div tau hcomm aRaw u
      (powerPrimitiveHilbert90Generator_spec K E 3 hu hcu) g

end Fields

end Submission.Tower.Cohomology
