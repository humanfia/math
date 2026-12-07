-- Adapted from this LOT tree, obligation o170, session x0628, commit 142fd95,
-- Submission/Lib/HS304NeutralCylinder/WeakLagrangian.lean.
-- The form bridge is imported from ACCEPTED HS304WittBridge.
-- Adapted from: here:o170 (session x0628, Submission/Obl/hs304_compact_witt_homotopy/WeakLagrangian.lean).
import Submission.Lib.HS304SheafWitt

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

/-!
# Weak lagrangians with a square-zero defect are lagrangians

Let `(X, β)` be a nonsingular symmetric form for an exact duality on a
`ℚ`-linear pretriangulated category, and let `ℓ : L ⟶ X` be such that
`L ⟶ X ⟶ D L` (second map `β ≫ D ℓ`) extends to SOME distinguished triangle
with connecting map `δ₀`. The lagrangian definition also asks the connecting
map to be self-dual. The dual triangle supplies a second completion `δ₀ᵗ`;
two completions differ by an automorphism `1 + n` with `n = δ₀ ≫ m`. When every
composite `m ≫ δ₀` vanishes, `n ^ 2 = 0`, so the average `(δ₀ + δ₀ᵗ) / 2` is
again a completion, and it is self-dual because the transpose is additive and
involutive (biduality coherence and the exactness bidual square). Hence `(X, β)`
is neutral.

This is the abstract step of the cylinder argument: there `ℓ` is the
restriction of the constant cylinder to its two ends, and the square-zero
condition holds because the cylinder projection splits that restriction.
-/

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite

namespace WeakLagrangian

open Submission.Lib.HS304SheafWitt

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

theorem bidual_naturality (D : Duality C) {X Y : C} (f : X ⟶ Y) :
    f ≫ (D.eta Y).hom = (D.eta X).hom ≫ D.map (D.map f) :=
  D.bidual.hom.naturality f

section Transpose

variable (D : Duality C) (A : D.Form) {L : C} (ℓ : L ⟶ A.obj)

/-- The connecting map of the dual of a lagrangian-shaped triangle, as a
function of its connecting map. -/
noncomputable def dualConnecting (δ : D.obj L ⟶ L⟦(1 : ℤ)⟧) :
    D.obj L ⟶ (D.obj (D.obj L))⟦(1 : ℤ)⟧ :=
  (D.dualTriangle (A.lagrangianTriangle L ℓ δ)).mor₃

theorem dualConnecting_add (δ δ' : D.obj L ⟶ L⟦(1 : ℤ)⟧) :
    dualConnecting D A ℓ (δ + δ') = dualConnecting D A ℓ δ + dualConnecting D A ℓ δ' := by
  letI := D.additive
  letI := D.commShift
  simp [dualConnecting, Duality.dualTriangle, Duality.Form.lagrangianTriangle, op_add,
    Functor.map_add, Preadditive.comp_add, Preadditive.add_comp]

/-- The transpose of a connecting map, read back through biduality. -/
noncomputable def transpose (δ : D.obj L ⟶ L⟦(1 : ℤ)⟧) : D.obj L ⟶ L⟦(1 : ℤ)⟧ :=
  dualConnecting D A ℓ δ ≫ (shiftFunctor C (1 : ℤ)).map (D.eta L).inv

theorem transpose_add (δ δ' : D.obj L ⟶ L⟦(1 : ℤ)⟧) :
    transpose D A ℓ (δ + δ') = transpose D A ℓ δ + transpose D A ℓ δ' := by
  simp [transpose, dualConnecting_add, Preadditive.add_comp]

/-- The transpose as an additive map. -/
noncomputable def transposeHom : (D.obj L ⟶ L⟦(1 : ℤ)⟧) →+ (D.obj L ⟶ L⟦(1 : ℤ)⟧) :=
  AddMonoidHom.mk' (transpose D A ℓ) (transpose_add D A ℓ)

theorem dualConnecting_eq (δ : D.obj L ⟶ L⟦(1 : ℤ)⟧) :
    dualConnecting D A ℓ δ = transpose D A ℓ δ ≫ (shiftFunctor C (1 : ℤ)).map (D.eta L).hom := by
  simp [transpose, ← Functor.map_comp]

/-- A lagrangian-shaped triangle with transposed connecting map is isomorphic
to the dual of the original one. -/
noncomputable def transposeIso (δ : D.obj L ⟶ L⟦(1 : ℤ)⟧) :
    A.lagrangianTriangle L ℓ (transpose D A ℓ δ) ≅
      D.dualTriangle (A.lagrangianTriangle L ℓ δ) :=
  Triangle.isoMk _ _ (D.eta L) A.pairing (Iso.refl _) (by
    change ℓ ≫ A.pairing.hom = (D.eta L).hom ≫ D.map (A.pairing.hom ≫ D.map ℓ)
    rw [D.map_comp, ← Category.assoc, ← bidual_naturality D ℓ, Category.assoc,
      ← A.symmetric]) (by
    change (A.pairing.hom ≫ D.map ℓ) ≫ 𝟙 _ = A.pairing.hom ≫ D.map ℓ
    rw [Category.comp_id]) (by
    change transpose D A ℓ δ ≫ (shiftFunctor C (1 : ℤ)).map (D.eta L).hom =
      𝟙 _ ≫ dualConnecting D A ℓ δ
    rw [Category.id_comp, dualConnecting_eq])

set_option backward.isDefEq.respectTransparency false in
/-- The transpose is an involution: biduality coherence and the exactness
bidual square. -/
theorem dualConnecting_transpose (hD : D.IsExact) (δ : D.obj L ⟶ L⟦(1 : ℤ)⟧) :
    dualConnecting D A ℓ (transpose D A ℓ δ) =
      δ ≫ (shiftFunctor C (1 : ℤ)).map (D.eta L).hom := by
  letI := D.commShift
  let f := (transposeIso D A ℓ δ).hom
  let g := D.functor.mapTriangle.map ((triangleOpEquivalence C).functor.map f.op)
  have h₃ := g.comm₃
  have hex := hD.2 (A.lagrangianTriangle L ℓ δ)
  have hg₁ : g.hom₁ = 𝟙 _ := by
    simp only [g, f, transposeIso, Functor.mapTriangle_map_hom₁, Triangle.isoMk_hom,
      Iso.refl_hom]
    exact D.functor.map_id _
  have hg₃ : g.hom₃ = D.map (D.eta L).hom := by
    simp only [g, f, transposeIso, Functor.mapTriangle_map_hom₃, Triangle.isoMk_hom]
    rfl
  rw [hg₁, CategoryTheory.Functor.map_id, Category.comp_id, hg₃] at h₃
  change (D.dualTriangle (D.dualTriangle (A.lagrangianTriangle L ℓ δ))).mor₃ =
    D.map (D.eta L).hom ≫ dualConnecting D A ℓ (transpose D A ℓ δ) at h₃
  change δ ≫ (shiftFunctor C (1 : ℤ)).map (D.eta L).hom =
    (D.eta (D.obj L)).hom ≫ (D.dualTriangle (D.dualTriangle
      (A.lagrangianTriangle L ℓ δ))).mor₃ at hex
  rw [hex, h₃, ← Category.assoc]
  have hc : (D.eta (D.obj L)).hom ≫ D.map (D.eta L).hom = 𝟙 _ := D.coherence L
  rw [hc, Category.id_comp]

end Transpose

/-- **Weak lagrangians.** If `ℓ` and the pairing extend to a distinguished
triangle whose connecting map `δ₀` kills every map `L⟦1⟧ ⟶ D L` composed before
it, then the form is neutral: the average of `δ₀` and its transpose is a
self-dual completion of the same triangle. -/
theorem isNeutral_of_weakLagrangian [Linear ℝ C] {D : Duality C} (hD : D.IsExact)
    (A : D.Form) {L : C} (ℓ : L ⟶ A.obj) (δ₀ : D.obj L ⟶ L⟦(1 : ℤ)⟧)
    (hT : A.lagrangianTriangle L ℓ δ₀ ∈ distTriang C)
    (hsq : ∀ m : L⟦(1 : ℤ)⟧ ⟶ D.obj L, m ≫ δ₀ = 0) : A.IsNeutral := by
  letI := D.commShift
  have hT' : A.lagrangianTriangle L ℓ (transpose D A ℓ δ₀) ∈ distTriang C :=
    isomorphic_distinguished _ (hD.1 _ hT) _ (transposeIso D A ℓ δ₀)
  obtain ⟨c, hc₂, hc₃⟩ : ∃ c : D.obj L ⟶ D.obj L,
      (A.pairing.hom ≫ D.map ℓ) ≫ c = A.pairing.hom ≫ D.map ℓ ∧
        δ₀ = c ≫ transpose D A ℓ δ₀ := by
    obtain ⟨c, hc₂, hc₃⟩ := complete_distinguished_triangle_morphism
      (A.lagrangianTriangle L ℓ δ₀) (A.lagrangianTriangle L ℓ (transpose D A ℓ δ₀)) hT hT'
      (𝟙 L) (𝟙 A.obj) (by simp)
    refine ⟨c, ?_, ?_⟩
    · simpa using hc₂
    · simpa using hc₃
  have hcIso : IsIso c := by
    let φ : A.lagrangianTriangle L ℓ δ₀ ⟶ A.lagrangianTriangle L ℓ (transpose D A ℓ δ₀) :=
      { hom₁ := 𝟙 L
        hom₂ := 𝟙 A.obj
        hom₃ := c
        comm₁ := by simp
        comm₂ := by
          change (A.pairing.hom ≫ D.map ℓ) ≫ c = 𝟙 _ ≫ (A.pairing.hom ≫ D.map ℓ)
          rw [Category.id_comp, hc₂]
        comm₃ := by
          change δ₀ ≫ (shiftFunctor C (1 : ℤ)).map (𝟙 L) = c ≫ transpose D A ℓ δ₀
          rw [CategoryTheory.Functor.map_id, Category.comp_id]
          exact hc₃ }
    exact isIso₃_of_isIso₁₂ φ hT hT' (by dsimp [φ]; infer_instance)
      (by dsimp [φ]; infer_instance)
  -- the transpose is the completion `inv c ≫ δ₀`
  have htr : transpose D A ℓ δ₀ = inv c ≫ δ₀ := ((IsIso.inv_comp_eq c).mpr hc₃).symm
  let n : D.obj L ⟶ D.obj L := inv c - 𝟙 _
  have hvn : (A.lagrangianTriangle L ℓ δ₀).mor₂ ≫ n = 0 := by
    change (A.pairing.hom ≫ D.map ℓ) ≫ (inv c - 𝟙 _) = 0
    have h : (A.pairing.hom ≫ D.map ℓ) ≫ inv c = A.pairing.hom ≫ D.map ℓ :=
      (IsIso.comp_inv_eq c).mpr hc₂.symm
    rw [Preadditive.comp_sub, h, Category.comp_id, sub_self]
  obtain ⟨m, hm⟩ := Triangle.yoneda_exact₃ _ hT n hvn
  change n = δ₀ ≫ m at hm
  have hnn : n ≫ n = 0 := by
    rw [hm, Category.assoc, ← Category.assoc m, hsq m, zero_comp, comp_zero]
  let θ : D.obj L ⟶ D.obj L := 𝟙 _ + (1 / 2 : ℝ) • n
  let θ' : D.obj L ⟶ D.obj L := 𝟙 _ - (1 / 2 : ℝ) • n
  have hθθ' : θ ≫ θ' = 𝟙 _ := by
    simp only [θ, θ', Preadditive.add_comp, Preadditive.comp_sub, Category.id_comp,
      Category.comp_id, Linear.smul_comp, Linear.comp_smul, hnn, smul_zero]
    abel_nf
  have hθ'θ : θ' ≫ θ = 𝟙 _ := by
    simp only [θ, θ', Preadditive.sub_comp, Preadditive.comp_add, Category.id_comp,
      Category.comp_id, Linear.smul_comp, Linear.comp_smul, hnn, smul_zero]
    abel_nf
  let δs : D.obj L ⟶ L⟦(1 : ℤ)⟧ := θ ≫ δ₀
  have hδs : δs = (1 / 2 : ℝ) • (δ₀ + transpose D A ℓ δ₀) := by
    simp only [δs, θ, n, htr, Preadditive.add_comp, Linear.smul_comp, Preadditive.sub_comp,
      Category.id_comp, smul_add, smul_sub]
    module
  refine ⟨⟨L, ℓ, δs, ?_, ?_⟩⟩
  · refine isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
      ⟨θ, θ', hθθ', hθ'θ⟩ (by simp) ?_ ?_)
    · change (A.pairing.hom ≫ D.map ℓ) ≫ θ = 𝟙 _ ≫ (A.pairing.hom ≫ D.map ℓ)
      have h0 : (A.pairing.hom ≫ D.map ℓ) ≫ n = 0 := hvn
      simp only [θ, Preadditive.comp_add, Category.comp_id, Linear.comp_smul, h0, smul_zero,
        add_zero, Category.id_comp]
    · change δs ≫ (shiftFunctor C (1 : ℤ)).map (𝟙 L) = θ ≫ δ₀
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
  · change δs ≫ (shiftFunctor C (1 : ℤ)).map (D.eta L).hom = dualConnecting D A ℓ δs
    let Δ : (D.obj L ⟶ L⟦(1 : ℤ)⟧) →+ (D.obj L ⟶ (D.obj (D.obj L))⟦(1 : ℤ)⟧) :=
      AddMonoidHom.mk' (dualConnecting D A ℓ) (dualConnecting_add D A ℓ)
    have hΔ : ∀ δ, Δ δ = dualConnecting D A ℓ δ := fun _ => rfl
    have h2 : (2 : ℕ) • δs = δ₀ + transpose D A ℓ δ₀ := by
      rw [hδs, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      norm_num
    have key : (2 : ℕ) • Δ δs = (2 : ℕ) • (δs ≫ (shiftFunctor C (1 : ℤ)).map (D.eta L).hom) := by
      rw [← map_nsmul, h2, map_add, hΔ, hΔ, dualConnecting_transpose D A ℓ hD,
        dualConnecting_eq, ← Preadditive.add_comp, ← Preadditive.nsmul_comp, h2, add_comm]
    rw [← hΔ]
    have h2r : (2 : ℝ) ≠ 0 := two_ne_zero
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at key
    exact (smul_right_injective _ (by exact_mod_cast h2r)) key |>.symm

end WeakLagrangian
end Submission.Obl.hs304_compact_cylinder_neutral
