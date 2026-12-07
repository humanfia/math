import Mathlib
import Submission.Obl.hs304_ball_dual_constant_envelope.SingleTriangles

set_option autoImplicit false

namespace Submission.Obl.hs304_regular_ball_middle_duality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

noncomputable section

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- A triangle gives an isomorphism on a cohomology group if the two adjacent
cohomology groups of its third object vanish. -/
theorem homology_mor₁_isIso
    (T : Triangle (DerivedCategory.Plus C)) (hT : T ∈ distTriang _)
    (r : ℤ)
    (hprev : IsZero ((DerivedCategory.Plus.homologyFunctor C (r - 1)).obj T.obj₃))
    (hcur : IsZero ((DerivedCategory.Plus.homologyFunctor C r).obj T.obj₃)) :
    IsIso ((DerivedCategory.Plus.homologyFunctor C r).map T.mor₁) := by
  let F := DerivedCategory.Plus.homologyFunctor C 0
  have : Epi ((DerivedCategory.Plus.homologyFunctor C r).map T.mor₁) :=
    (F.homologySequence_epi_shift_map_mor₁_iff T hT r).2 (hcur.eq_of_tgt _ _)
  have : Mono ((DerivedCategory.Plus.homologyFunctor C r).map T.mor₁) :=
    (F.homologySequence_mono_shift_map_mor₁_iff T hT (r - 1) r (by omega)).2
      (hprev.eq_of_src _ _)
  exact isIso_of_mono_of_epi _

/-- The analogous criterion for the second arrow of a triangle. -/
theorem homology_mor₂_isIso
    (T : Triangle (DerivedCategory.Plus C)) (hT : T ∈ distTriang _)
    (r : ℤ)
    (hcur : IsZero ((DerivedCategory.Plus.homologyFunctor C r).obj T.obj₁))
    (hnext : IsZero ((DerivedCategory.Plus.homologyFunctor C (r + 1)).obj T.obj₁)) :
    IsIso ((DerivedCategory.Plus.homologyFunctor C r).map T.mor₂) := by
  let F := DerivedCategory.Plus.homologyFunctor C 0
  have : Mono ((DerivedCategory.Plus.homologyFunctor C r).map T.mor₂) :=
    (F.homologySequence_mono_shift_map_mor₂_iff T hT r).2 (hcur.eq_of_src _ _)
  have : Epi ((DerivedCategory.Plus.homologyFunctor C r).map T.mor₂) :=
    (F.homologySequence_epi_shift_map_mor₂_iff T hT r (r + 1) rfl).2
      (hnext.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- Canonical upper truncation preserves every cohomology group below its cut. -/
theorem homology_truncLTι_isIso (X : DerivedCategory.Plus C) (b r : ℤ) (hr : r < b) :
    IsIso ((DerivedCategory.Plus.homologyFunctor C r).map
      ((DerivedCategory.Plus.TStructure.t.truncLTι b).app X)) := by
  apply homology_mor₁_isIso _ (DerivedCategory.Plus.TStructure.t.triangleLTGE_distinguished b X)
  · exact DerivedCategory.Plus.isZero_homology_of_isGE _ b (r - 1) (by omega)
  · exact DerivedCategory.Plus.isZero_homology_of_isGE _ b r hr

/-- Canonical lower truncation preserves every cohomology group above its cut. -/
theorem homology_truncGEπ_isIso (X : DerivedCategory.Plus C) (a r : ℤ) (hr : a ≤ r) :
    IsIso ((DerivedCategory.Plus.homologyFunctor C r).map
      ((DerivedCategory.Plus.TStructure.t.truncGEπ a).app X)) := by
  apply homology_mor₂_isIso _ (DerivedCategory.Plus.TStructure.t.triangleLTGE_distinguished a X)
  · exact DerivedCategory.Plus.isZero_homology_of_isLE _ (a - 1) r (by omega)
  · exact DerivedCategory.Plus.isZero_homology_of_isLE _ (a - 1) (r + 1) (by omega)

/-- A finite Postnikov tower is built from its individual cohomology objects.
The statement is in the actual bounded-below derived category. -/
theorem property_of_homology_interval
    (P : ObjectProperty (DerivedCategory.Plus C))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (a : ℤ) (n : ℕ) (X : DerivedCategory.Plus C)
    [X.IsGE a] [X.IsLE (a + n - 1)]
    (h : ∀ r : ℤ, P ((DerivedCategory.Plus.singleFunctor C r).obj
      ((DerivedCategory.Plus.homologyFunctor C r).obj X))) : P X := by
  induction n generalizing X with
  | zero =>
      have hz : IsZero X := by
        rw [IsZero.iff_id_eq_zero]
        exact DerivedCategory.Plus.TStructure.t.zero (𝟙 X) (a + (0 : ℕ) - 1) a (by omega)
      exact P.prop_of_iso hz.isoZero.symm (P.prop_zero)
  | succ n ih =>
      let b : ℤ := a + n
      let t := DerivedCategory.Plus.TStructure.t (C := C)
      let Y := (t.truncLT b).obj X
      let Z := (t.truncGE b).obj X
      have hX : X.IsLE b := by convert (inferInstance : X.IsLE (a + (n + 1 : ℕ) - 1)) using 1 <;> dsimp [b] <;> omega
      have hY : P Y := by
        apply ih
        intro r
        by_cases hr : r < b
        · have := homology_truncLTι_isIso X b r hr
          exact P.prop_of_iso
            ((DerivedCategory.Plus.singleFunctor C r).mapIso
              (asIso ((DerivedCategory.Plus.homologyFunctor C r).map
                ((t.truncLTι b).app X)))).symm (h r)
        · have hz := DerivedCategory.Plus.isZero_homology_of_isLE Y (b - 1) r (by omega)
          exact P.prop_of_iso
            (((DerivedCategory.Plus.singleFunctor C r).map_isZero hz).isoZero.symm)
            P.prop_zero
      have hZ : P Z := by
        obtain ⟨e⟩ := Submission.Obl.hs304_ball_dual_constant_envelope.plus_iso_single_of_homology Z b (by
          intro r hr
          rcases lt_or_gt_of_ne hr with hr | hr
          · exact DerivedCategory.Plus.isZero_homology_of_isGE Z b r hr
          · exact DerivedCategory.Plus.isZero_homology_of_isLE Z b r hr)
        have := homology_truncGEπ_isIso X b b le_rfl
        exact P.prop_of_iso
          (((DerivedCategory.Plus.singleFunctor C b).mapIso
            (asIso ((DerivedCategory.Plus.homologyFunctor C b).map
              ((t.truncGEπ b).app X)))) ≪≫ e.symm) (h b)
      exact P.ext_of_isTriangulatedClosed₂ _ (t.triangleLTGE_distinguished b X) hY hZ

/-- Membership in any strictly full triangulated subcategory can be checked
on the cohomology objects of a bounded derived object. -/
theorem property_of_bounded_homology
    (P : ObjectProperty (DerivedCategory.Plus C))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (X : DerivedCategory.Plus C) (a b : ℤ)
    (hbound : ∀ r : ℤ, r < a ∨ b < r →
      IsZero ((DerivedCategory.Plus.homologyFunctor C r).obj X))
    (h : ∀ r : ℤ, P ((DerivedCategory.Plus.singleFunctor C r).obj
      ((DerivedCategory.Plus.homologyFunctor C r).obj X))) : P X := by
  have : X.IsGE a := (DerivedCategory.Plus.isGE_ι_obj_iff X a).1
    ((DerivedCategory.isGE_iff _ a).2 (fun r hr => hbound r (Or.inl hr)))
  let n := (b - a + 1).toNat
  have : X.IsLE (a + n - 1) := (DerivedCategory.Plus.isLE_ι_obj_iff X _).1
    ((DerivedCategory.isLE_iff _ _).2 (fun r hr => hbound r (Or.inr (by
      dsimp [n] at hr
      omega))))
  exact property_of_homology_interval P a n X h

end
end Submission.Obl.hs304_regular_ball_middle_duality
