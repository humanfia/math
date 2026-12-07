import Mathlib
import Submission.Lib.AbelSum
import Submission.Obl.Mazur__abelian_hom_connected_finite_factor.Reduced
/-! Adapted from o034/x0137, commit 4a24677, TupleSchemes.lean.
Finite powers of a curve over its base, used as parameter schemes for Abel sums. -/
namespace Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.GenericImage
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
universe u
variable {S : Scheme.{u}}
noncomputable abbrev powerObj (X : Over S) (n : ℕ) := piObj fun _ : Fin n ↦ X
private noncomputable def powerZeroIso (X : Over S) : powerObj X 0 ≅ 𝟙_ (Over S) where
  hom := toUnit _
  inv := Pi.lift fun i : Fin 0 ↦ i.elim0
  hom_inv_id := Pi.hom_ext _ _ fun i ↦ i.elim0
  inv_hom_id := isTerminalTensorUnit.hom_ext _ _
private noncomputable def powerSuccIso (X : Over S) (n : ℕ) :
    powerObj X (n+1) ≅ X ⊗ powerObj X n where
  hom := lift (Pi.π _ 0) (Pi.lift fun i : Fin n ↦ Pi.π _ i.succ)
  inv := Pi.lift (Fin.cases (fst X (powerObj X n)) (fun i ↦ snd _ _ ≫ Pi.π _ i))
  hom_inv_id := by
    apply Pi.hom_ext
    intro i
    cases i using Fin.cases <;> simp
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · apply Pi.hom_ext
      intro i
      simp
/-- A property invariant under isomorphisms of schemes over the base and
closed under fiber products holds on every finite power of a scheme having it. -/
theorem prop_power {P : Over S → Prop}
    (hiso : ∀ {X Y : Over S}, (X ≅ Y) → P X → P Y)
    (h₀ : P (𝟙_ (Over S))) (ht : ∀ {X Y : Over S}, P X → P Y → P (X ⊗ Y))
    (X : Over S) (hX : P X) (n : ℕ) : P (powerObj X n) := by
  induction n with
  | zero => exact hiso (powerZeroIso X).symm h₀
  | succ n ih => exact hiso (powerSuccIso X n).symm (ht hX ih)
/-- Stable morphism properties of the factors pass to all finite powers. -/
theorem property_power_hom (P : MorphismProperty Scheme.{u}) [P.IsMultiplicative]
    [P.IsStableUnderBaseChange] (X : Over S) (hX : P X.hom) (n : ℕ) :
    P (powerObj X n).hom := by
  apply prop_power (P := fun Z : Over S ↦ P Z.hom) _ _ _ X hX n
  · intro Z Y e hZ
    rw [← e.inv.w]
    exact P.comp_mem _ _ (P.of_isIso _) hZ
  · exact P.id_mem S
  · intro V W hV hW
    exact P.comp_mem _ _ (P.pullback_fst _ _ hW) hV
/-- Finite powers of a smooth geometrically integral variety are geometrically integral. -/
theorem geometricallyIntegral_power_of_smooth {k : Type u} [Field k] (X : Over (Spec (.of k)))
    [Smooth X.hom] [GeometricallyIntegral X.hom] (n : ℕ) :
    GeometricallyIntegral (powerObj X n).hom := by
  have geoIso {Y Z : Scheme.{u}} (g : Y ⟶ Z) [IsIso g] : GeometricallyIrreducible g := by
    constructor
    intro L _ f V l r h
    have : IsIso r := h.isIso_snd_of_isIso
    exact r.homeomorph.irreducibleSpace_iff.mpr inferInstance
  let P (W : Over (Spec (.of k))) := Smooth W.hom ∧ GeometricallyIrreducible W.hom
  have hP : P (powerObj X n) := by
    refine prop_power (P := P) ?_ ?_ ?_ X ⟨inferInstance, inferInstance⟩ n
    · rintro V W e ⟨hS, hI⟩
      change Smooth W.hom ∧ GeometricallyIrreducible W.hom
      rw [← e.inv.w]
      refine ⟨inferInstance, ?_⟩
      have := geoIso e.inv.left
      exact GeometricallyIrreducible.comp _ _
    · exact ⟨inferInstanceAs (Smooth (𝟙 _)), geoIso (𝟙 _)⟩
    · rintro V W ⟨hV, hv⟩ ⟨hW, hw⟩
      change Smooth (pullback.fst V.hom W.hom ≫ V.hom) ∧ GeometricallyIrreducible _
      exact ⟨inferInstance, GeometricallyIrreducible.comp (pullback.fst V.hom W.hom) V.hom⟩
  obtain ⟨hs, hI⟩ := hP
  have := Submission.Obl.Mazur__abelian_hom_connected_finite_factor.geometricallyReduced_of_smooth
    (powerObj X n).hom
  exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _
end Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.GenericImage
