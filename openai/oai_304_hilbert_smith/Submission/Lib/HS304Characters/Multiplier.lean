import Submission.Lib.HS304Characters.Eigenspaces

/-!
Adapted from: here:o028

# The sheet character multiplier

A locally constant circle multiplier is an automorphism of the coefficient
space preserving the real pairing `Re(z * conj w)`. An equivariant multiplier
permutes the character eigenspaces. This is the coefficient-level isometry
used for equality of concentrated character classes in §6.4.
-/

namespace Submission.Lib.HS304Characters

open scoped ComplexConjugate

/-- Pointwise multiplication by a locally constant unit complex function. -/
noncomputable def circleMultiplyLinear {X : Type*} [TopologicalSpace X]
    (β : LocallyConstant X Circle) :
    LocallyConstant X ℂ ≃ₗ[ℂ] LocallyConstant X ℂ where
  toFun f := ⟨fun x => (β x : ℂ) * f x,
    (β.isLocallyConstant.comp (fun z : Circle => (z : ℂ))).mul f.isLocallyConstant⟩
  invFun f := ⟨fun x => ((β x)⁻¹ : Circle) * f x,
    (β.isLocallyConstant.comp (fun z : Circle => ((z⁻¹ : Circle) : ℂ))).mul
      f.isLocallyConstant⟩
  left_inv f := by
    ext x
    change (((β x)⁻¹ : Circle) : ℂ) * ((β x : ℂ) * f x) = f x
    rw [← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul]
  right_inv f := by
    ext x
    change (β x : ℂ) * ((((β x)⁻¹ : Circle) : ℂ) * f x) = f x
    rw [← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]
  map_add' f g := by ext x; exact mul_add _ _ _
  map_smul' c f := by ext x; exact mul_smul_comm _ _ _

/-- Multiplication by a circle value preserves the real coefficient form. -/
theorem circleMultiply_preserves_real_pairing (z : Circle) (u v : ℂ) :
    (((z : ℂ) * u) * conj ((z : ℂ) * v)).re = (u * conj v).re := by
  have h : ((z : ℂ) * u) * conj ((z : ℂ) * v) = u * conj v := by
    calc
      ((z : ℂ) * u) * conj ((z : ℂ) * v) =
          ((z : ℂ) * conj (z : ℂ)) * (u * conj v) := by
        rw [map_mul]
        ring
      _ = u * conj v := by simp [Complex.mul_conj']
  exact congrArg Complex.re h

/-- The coefficient automorphism is a pointwise real isometry of pairings. -/
theorem circleMultiplyLinear_preserves_real_pairing {X : Type*} [TopologicalSpace X]
    (β : LocallyConstant X Circle) (f g : LocallyConstant X ℂ) (x : X) :
    (circleMultiplyLinear β f x * conj (circleMultiplyLinear β g x)).re =
      (f x * conj (g x)).re :=
  circleMultiply_preserves_real_pairing (β x) (f x) (g x)

/-- An equivariant circle multiplier shifts the character eigenspaces. -/
theorem circleMultiplyLinear_mem_eigenspace {p : ℕ} [Fact p.Prime]
    {X : Type*} [TopologicalSpace X]
    [AddAction (PadicInt p) X] [ContinuousVAdd (PadicInt p) X]
    (β : LocallyConstant X Circle) (delta zeta : PrimaryCircle p)
    (hβ : ∀ x : X, β ((1 : PadicInt p) +ᵥ x) = (delta : Circle) * β x)
    {f : LocallyConstant X ℂ} (hf : f ∈ characterEigenspace (X := X) zeta) :
    circleMultiplyLinear β f ∈ characterEigenspace (X := X) (delta * zeta) := by
  rw [characterEigenspace, Module.End.mem_eigenspace_iff] at hf ⊢
  ext x
  have hfx := congrArg (fun g : LocallyConstant X ℂ => g x) hf
  change f ((1 : PadicInt p) +ᵥ x) = ((zeta : Circle) : ℂ) * f x at hfx
  change (β ((1 : PadicInt p) +ᵥ x) : ℂ) * f ((1 : PadicInt p) +ᵥ x) =
    (((delta * zeta : PrimaryCircle p) : Circle) : ℂ) * ((β x : ℂ) * f x)
  rw [hβ, hfx, Circle.coe_mul]
  change ((delta : Circle) : ℂ) * (β x : ℂ) *
      (((zeta : Circle) : ℂ) * f x) =
    (((delta : Circle) : ℂ) * ((zeta : Circle) : ℂ)) * ((β x : ℂ) * f x)
  ring

/-- Exponentiating the finite sheet labels gives a locally constant unit
complex multiplier. -/
noncomputable def sheetMultiplier {m : ℕ} [NeZero m]
    {X : Type*} [TopologicalSpace X] (β : LocallyConstant X (ZMod m)) :
    LocallyConstant X Circle :=
  LocallyConstant.map ZMod.toCircle β

/-- The additive sheet-label law is exactly the multiplicative equivariance
law needed for the coefficient isometry. -/
theorem sheetMultiplier_vadd {m : ℕ} [NeZero m]
    {K X : Type*} [AddGroup K] [TopologicalSpace X] [AddAction K X]
    (ρ : K →+ ZMod m) (β : LocallyConstant X (ZMod m))
    (hβ : ∀ (a : K) (x : X), β (a +ᵥ x) = β x + ρ a) (a : K) (x : X) :
    sheetMultiplier β (a +ᵥ x) = ZMod.toCircle (ρ a) * sheetMultiplier β x := by
  change ZMod.toCircle (β (a +ᵥ x)) = ZMod.toCircle (ρ a) * ZMod.toCircle (β x)
  rw [hβ, AddChar.map_add_eq_mul, mul_comm]

/-- In particular, finite p-adic sheet labels cyclically shift all character
eigenspaces by the standard primitive root. -/
theorem sheetMultiplier_mem_eigenspace {p : ℕ} [Fact p.Prime]
    {X : Type*} [TopologicalSpace X]
    [AddAction (PadicInt p) X] [ContinuousVAdd (PadicInt p) X]
    (k : ℕ) (β : LocallyConstant X (ZMod (p ^ k)))
    (hβ : ∀ (a : PadicInt p) (x : X), β (a +ᵥ x) = β x + PadicInt.toZModPow k a)
    (zeta : PrimaryCircle p) {f : LocallyConstant X ℂ}
    (hf : f ∈ characterEigenspace (X := X) zeta) :
    circleMultiplyLinear (sheetMultiplier β) f ∈
      characterEigenspace (X := X) (finiteRoot k 1 * zeta) := by
  apply circleMultiplyLinear_mem_eigenspace (sheetMultiplier β) (finiteRoot k 1) zeta _ hf
  intro x
  have h := sheetMultiplier_vadd (PadicInt.toZModPow k).toAddMonoidHom β hβ 1 x
  change sheetMultiplier β ((1 : PadicInt p) +ᵥ x) =
    ZMod.toCircle (PadicInt.toZModPow k 1) * sheetMultiplier β x at h
  simpa only [finiteRoot, map_one] using h

end Submission.Lib.HS304Characters
