import Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five.OpenMaps
namespace Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open Submission.Lib.GroupHomExtension
open scoped CategoryTheory.Obj
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {S T : Scheme.{u}} (i : T ⟶ S) {X B : Over S}
abbrev genericSource (X : Over S) : Over S := Over.mk (pullback.fst X.hom i ≫ X.hom)
abbrev genericIncl (X : Over S) : genericSource i X ⟶ X := Over.homMk (pullback.fst X.hom i)
abbrev genericValue (q : (Over.pullback i).obj X ⟶ (Over.pullback i).obj B) :
    genericSource i X ⟶ B := Over.homMk (q.left ≫ pullback.fst B.hom i) (by
  change (q.left ≫ _) ≫ B.hom = pullback.fst X.hom i ≫ X.hom
  rw [Category.assoc, pullback.condition, pullback.condition]
  exact q.w_assoc i)
private abbrev genericMap {Z : Over S} (k : Z ⟶ X) : genericSource i Z ⟶ genericSource i X :=
  Over.homMk ((Over.pullback i).map k).left (by
    change _ ≫ pullback.fst X.hom i ≫ X.hom = _
    rw [← Category.assoc, (base_change_square i k).w, Category.assoc, k.w]; rfl)
theorem descend_difference [IsSchemeTheoreticallyDominant i] [QuasiCompact i] [IsOpenImmersion i]
    [Smooth X.hom] [GeometricallyIntegral X.hom] [GrpObj B] [IsSeparated B.hom]
    (q : (Over.pullback i).obj X ⟶ (Over.pullback i).obj B)
    (G : X.left.Opens) (r : overOpen X G ⟶ B)
    (t : genericSource i X ⟶ overOpen X G)
    (ht : t ≫ openIncl X G = genericIncl i X) (hr : t ≫ r = genericValue i q)
    (D : (X ⊗ X).left.Opens) (d : overOpen (X ⊗ X) D ⟶ B)
    (k : overOpen X G ⊗ overOpen X G ⟶ overOpen (X ⊗ X) D)
    (hk : k ≫ openIncl (X ⊗ X) D = (openIncl X G ⊗ₘ openIncl X G))
    (hd : k ≫ d = difference r)
    (hdiag : ∀ x : X.left, (diag X).left x ∈ D ∧ ∃ y ∈ G, X.hom y = X.hom x) :
    ∃ f : X ⟶ B, (Over.pullback i).map f = q := by
  let U := overOpen X G
  let j := openIncl X G
  let V := overOpen (X ⊗ X) D
  let l := openIncl (X ⊗ X) D
  let O := D ⊓ (snd X X).left ⁻¹ᵁ G
  let W := overOpen (X ⊗ X) O
  let w := openIncl (X ⊗ X) O
  let v : W ⟶ V := Over.homMk ((X ⊗ X).left.homOfLE (inf_le_left : O ≤ D)) (by
    change _ ≫ D.ι ≫ (X ⊗ X).hom = _; simp [W, overOpen])
  have hvl : v ≫ l = w := Over.OverMorphism.ext (Scheme.homOfLE_ι _ (inf_le_left : O ≤ D))
  let b₀ := IsOpenImmersion.lift G.ι (w ≫ snd X X).left (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z,rfl⟩
    exact z.2.2)
  have e₂ : b₀ ≫ G.ι = (w ≫ snd X X).left := IsOpenImmersion.lift_fac ..
  let b : W ⟶ U := Over.homMk b₀ (by
    change b₀ ≫ G.ι ≫ X.hom = _; rw [← Category.assoc, e₂, Over.w])
  have hb : b ≫ j = w ≫ snd X X := Over.OverMorphism.ext e₂
  let a := w ≫ fst X X
  have : Surjective a.left :=
    difference_cover_surjective G (fun x => (hdiag x).2) D (fun x => (hdiag x).1)
  have : Smooth a.left := by
    change Smooth (O.ι ≫ pullback.fst X.hom X.hom); infer_instance
  let c := (v ≫ d) * (b ≫ r)
  apply extend_of_cover i a q c
  let z := genericIncl i W
  let m := genericMap i a
  let p₁ := m ≫ t
  let p₂ := z ≫ b
  have hm : m ≫ genericIncl i X = z ≫ a := Over.OverMorphism.ext (base_change_square i a).w
  have h₁ : p₁ ≫ j = z ≫ a := by
    change (m ≫ t) ≫ openIncl X G = _; rw [Category.assoc, ht, hm]
  have hl : lift p₁ p₂ ≫ (j ⊗ₘ j) = z ≫ w := by
    apply CartesianMonoidalCategory.hom_ext
    · simpa [a] using h₁
    · simp [p₂, hb]
  have hl' : lift p₁ p₂ ≫ k = z ≫ v := by
    have : Mono l.left := inferInstanceAs (Mono D.ι)
    have := Over.mono_of_mono_left l
    apply (cancel_mono l).mp
    rw [Category.assoc, hk, Category.assoc, hvl]
    exact hl
  have hzc : z ≫ c = m ≫ genericValue i q := by
    change z ≫ ((v ≫ d) * (b ≫ r)) = _
    rw [comp_mul, ← Category.assoc z v, ← hl', Category.assoc, hd,
      difference, GrpObj.comp_div, lift_fst_assoc, lift_snd_assoc]
    change (p₁ ≫ r) / (p₂ ≫ r) * (p₂ ≫ r) = m ≫ genericValue i q
    rw [div_mul_cancel, ← hr, ← Category.assoc]
  apply Over.OverMorphism.ext
  apply (cancel_mono (pullback.fst B.hom i)).mp
  change (((Over.pullback i).map a).left ≫ q.left) ≫ _ = ((Over.pullback i).map c).left ≫ _
  rw [(base_change_square i c).w, Category.assoc]
  exact congrArg Over.Hom.left hzc.symm
end
end Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five
