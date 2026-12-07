import Submission.HigherDirectImageLeray
import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
import Mathlib.Algebra.Homology.SpectralObject.SpectralSequence

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.ComposableArrows CategoryTheory.Pretriangulated
open AlgebraicGeometry

namespace Submission.HigherDirectImage

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

universe u v w

variable {C : Type u} [Category.{v} C] [HasZeroObject C]
  [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
variable {A : Type w} [Category A] [Abelian A]
variable {ι : Type*} [Category ι]

/-- Applying a homological functor to a triangulated spectral object produces
the associated abelian spectral object. -/
noncomputable def abelianSpectralObject
    (X : CategoryTheory.Triangulated.SpectralObject C ι)
    (F : C ⥤ A) [F.IsHomological] [F.ShiftSequence ℤ] :
    CategoryTheory.Abelian.SpectralObject A ι where
  H n := X.ω₁ ⋙ F.shift n
  δ' n₀ n₁ h :=
    { app := fun D => F.homologySequenceδ (X.ω₂.obj D) n₀ n₁ h
      naturality := fun D D' φ => by
        exact F.homologySequenceδ_naturality
          (X.ω₂.obj D) (X.ω₂.obj D') (X.ω₂.map φ) n₀ n₁ h }
  exact₁' n₀ n₁ h D := by
    convert (F.homologySequence_exact₁
      (X.ω₂.obj D) (X.ω₂_obj_distinguished D) n₀ n₁ h
        ).exact_toComposableArrows using 1
    apply ComposableArrows.ext₂ rfl rfl rfl <;> simp
  exact₂' n D := by
    convert (F.homologySequence_exact₂
      (X.ω₂.obj D) (X.ω₂_obj_distinguished D) n
        ).exact_toComposableArrows using 1
    apply ComposableArrows.ext₂ rfl rfl rfl <;> simp
  exact₃' n₀ n₁ h D := by
    convert (F.homologySequence_exact₃
      (X.ω₂.obj D) (X.ω₂_obj_distinguished D) n₀ n₁ h
        ).exact_toComposableArrows using 1
    apply ComposableArrows.ext₂ rfl rfl rfl <;> simp

section Leray

variable {X Y Z : Scheme.{0}}

/-- The column filtration extended to the extended integers. The value at
`-∞` is zero, a finite integer `a` gives column threshold `max (-a) 0`, and
the value at `+∞` is the full threshold-zero column complex. -/
noncomputable def LerayResolutionData.eintColumnFiltrationFunctor
    {h : X ⟶ Y} {g : Y ⟶ Z}
    {F : TopCat.Sheaf AddCommGrpCat X}
    (D : LerayResolutionData h g F) :
    EInt ⥤ CochainComplex (TopCat.Sheaf AddCommGrpCat Z) ℤ where
  obj := WithBotTop.rec HomologicalComplex.zero
    (fun a => D.extendedColumnFiltrationFunctor.obj
      (Opposite.op (-a).toNat))
    (D.extendedColumnFiltrationFunctor.obj (Opposite.op 0))
  map {a b} f := by
    induction a using WithBotTop.rec with
    | bot =>
      induction b using WithBotTop.rec with
      | bot => exact 𝟙 _
      | coe b => exact 0
      | top => exact 0
    | coe a =>
      induction b using WithBotTop.rec with
      | bot => exact 0
      | coe b =>
          exact D.extendedColumnFiltrationFunctor.map
            (homOfLE (Int.toNat_le_toNat
              (neg_le_neg (by simpa using leOfHom f)))).op
      | top =>
          exact D.extendedColumnFiltrationFunctor.map
            (homOfLE (Nat.zero_le (-a).toNat)).op
    | top =>
      induction b using WithBotTop.rec with
      | bot => exact 0
      | coe b => exact 0
      | top => exact 𝟙 _
  map_id a := by
    induction a using WithBotTop.rec
    · rfl
    · simp
    · rfl
  map_comp {a b c} f g := by
    have f' := leOfHom f
    have g' := leOfHom g
    induction a using WithBotTop.rec with
    | bot =>
        exact HomologicalComplex.isZero_zero.eq_of_src _ _
    | coe a =>
        induction b using WithBotTop.rec with
        | bot => simp at f'
        | coe b =>
            induction c using WithBotTop.rec with
            | bot => simp at g'
            | coe c =>
                dsimp
                rw [← D.extendedColumnFiltrationFunctor.map_comp]
                congr 1
            | top =>
                dsimp
                rw [← D.extendedColumnFiltrationFunctor.map_comp]
                congr 1
        | top =>
            induction c using WithBotTop.rec with
            | bot => simp at g'
            | coe c => simp at g'
            | top => simp
    | top =>
        induction b using WithBotTop.rec with
        | bot => simp at f'
        | coe b => simp at f'
        | top =>
            induction c using WithBotTop.rec with
            | bot => simp at g'
            | coe c => simp at g'
            | top => simp

set_option synthInstance.maxHeartbeats 200000 in
/-- The triangulated Leray spectral object with its filtration indexed by
extended integers, as required by Mathlib's spectral-sequence page API. -/
noncomputable def LerayResolutionData.eintSpectralObject
    {h : X ⟶ Y} {g : Y ⟶ Z}
    {F : TopCat.Sheaf AddCommGrpCat X}
    (D : LerayResolutionData h g F) :
    CategoryTheory.Triangulated.SpectralObject
      (HomotopyCategory (TopCat.Sheaf AddCommGrpCat Z)
        (ComplexShape.up ℤ)) EInt :=
  (HomotopyCategory.spectralObjectMappingCone
    (TopCat.Sheaf AddCommGrpCat Z)).precomp
      D.eintColumnFiltrationFunctor

set_option synthInstance.maxHeartbeats 200000 in
/-- The abelian Leray spectral object obtained by applying cohomology to the
triangulated spectral object of the column filtration. -/
noncomputable def LerayResolutionData.abelianEintSpectralObject
    {h : X ⟶ Y} {g : Y ⟶ Z}
    {F : TopCat.Sheaf AddCommGrpCat X}
    (D : LerayResolutionData h g F) :
    CategoryTheory.Abelian.SpectralObject
      (TopCat.Sheaf AddCommGrpCat Z) EInt :=
  abelianSpectralObject D.eintSpectralObject
    (HomotopyCategory.homologyFunctor
      (TopCat.Sheaf AddCommGrpCat Z) (ComplexShape.up ℤ) 0)

/-- The `E₂` cohomological spectral sequence attached to the Leray column
filtration. -/
noncomputable abbrev LerayResolutionData.lerayE₂SpectralSequence
    {h : X ⟶ Y} {g : Y ⟶ Z}
    {F : TopCat.Sheaf AddCommGrpCat X}
    (D : LerayResolutionData h g F) :
    CategoryTheory.E₂CohomologicalSpectralSequence
      (TopCat.Sheaf AddCommGrpCat Z) :=
  D.abelianEintSpectralObject.E₂SpectralSequence

end Leray

end

end Submission.HigherDirectImage
