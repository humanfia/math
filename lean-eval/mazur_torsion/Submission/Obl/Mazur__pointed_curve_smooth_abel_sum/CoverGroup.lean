import Submission.Obl.Mazur__pointed_curve_smooth_abel_sum.FiniteCovers
import Submission.Obl.Mazur__pointed_curve_smooth_abel_sum.NormalSchemes
import Submission.Obl.Mazur__abelian_hom_connected_finite_factor.Group
import Submission.Lib.PrimeChartGenericFiber
namespace Submission.Obl.Mazur__pointed_curve_smooth_abel_sum
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open Submission.Lib.PointedAlbanese
open Submission.Obl.Mazur__abelian_hom_connected_finite_factor
universe u
set_option backward.isDefEq.respectTransparency false
theorem genericDegree_congr {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] {a b : X ⟶ Y}
    [IsDominant a] [IsDominant b] (h : a = b) : genericDegree a = genericDegree b := by
  subst b
  rfl
theorem genericDegree_iso {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsIso f] :
    genericDegree f = 1 := by
  have : IsIso (pullFunction f) := by unfold pullFunction; infer_instance
  let := (pullFunction f).hom.toAlgebra
  exact Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr (ConcreteCategory.bijective_of_isIso (pullFunction f))
/-- An endomorphism of a finite normal integral cover which lies above a
base automorphism is itself an automorphism. -/
theorem isIso_lift_of_iso {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (j : X ⟶ Y) [IsFinite j] [IsDominant j]
    (hN : ∀ (U : X.Opens) [Nonempty U], IsAffineOpen U → IsIntegrallyClosed Γ(X, U))
    (t : X ⟶ X) (a : Y ⟶ Y) [IsIso a] (h : t ≫ j = j ≫ a) : IsIso t := by
  have : IsFinite (t ≫ j) := by rw [h]; infer_instance
  have : IsDominant (t ≫ j) := by rw [h]; infer_instance
  have := IsFinite.of_comp t j
  have := dominant_of_comp_quasiFinite t j
  have he := genericDegree_congr h
  rw [genericDegree_comp, genericDegree_comp, genericDegree_iso a, Nat.one_mul] at he
  apply isIso_of_genericDegree_one t _ hN
  exact Nat.eq_of_mul_eq_mul_left (genericDegree_pos j) (by simpa using he)
variable {K : Type u} [Field K] {S : Scheme.{u}} {X H T : Over (Spec (.of K))}
theorem geometricallyIntegral_of_stein (q : X ⟶ H) (hq : SteinMap q.left)
    [GeometricallyIntegral X.hom] : GeometricallyIntegral H.hom := by
  have := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  have := hq.proper
  have := hq.surj
  have : IsReduced H.left := ⟨fun U => by
    have := hq.sections U
    exact isReduced_of_injective (q.left.app U).hom (ConcreteCategory.bijective_of_isIso _).injective⟩
  have := IsSchemeTheoreticallyDominant.of_isDominant q.left
  exact Submission.Lib.PrimeChartGenericFiber.geometricallyIntegral_of_dense q
theorem normal_sections_of_stein (q : X ⟶ H) (hq : SteinMap q.left)
    [Smooth X.hom] [IsIntegral X.left] (U : H.left.Opens) [Nonempty U] :
    IsIntegrallyClosed Γ(H.left, U) := by
  have := hq.surj
  have := hq.sections U
  have := preimage_nonempty q.left U
  exact (smooth_sections_normal X.hom (q.left ⁻¹ᵁ U)).of_equiv
    (asIso (q.left.app U)).commRingCatIsoToRingEquiv.symm
private theorem cover_ext {G : Over S} {N T : Over S} (j : N ⟶ G) [IsFinite j.left]
    [IsDominant j.left] [IsIntegral N.left] [IrreducibleSpace G.left] [IsIntegral T.left]
    {u v : T ⟶ N} (huv : u ≫ j = v ≫ j) (t : N ⟶ T) (hu : t ≫ u = 𝟙 N)
    (hv : t ≫ v = 𝟙 N) : u = v := by
  have h : t.left ≫ u.left ≫ j.left = j.left := by
    change (t ≫ u ≫ j).left = j.left
    rw [← Category.assoc, hu, Category.id_comp]
  have : IsDominant (t.left ≫ u.left ≫ j.left) := by rw [h]; infer_instance
  exact Over.OverMorphism.ext (finiteLift_ext u.left v.left j.left
    (congrArg Over.Hom.left huv) t.left (congrArg Over.Hom.left (hu.trans hv.symm)))
theorem surjective_tensor {B C D E : Over S} (a : B ⟶ C) (b : D ⟶ E)
    [Surjective a.left] [Surjective b.left] : Surjective (a ⊗ₘ b).left := by
  have : MorphismProperty.IsStableUnderComposition (@AlgebraicGeometry.Surjective.{u}) :=
    ⟨fun f g hf hg => ⟨hg.1.comp hf.1⟩⟩
  rw [Over.tensorHom_left]
  exact MorphismProperty.pullbackMap ‹Surjective a.left› ‹Surjective b.left› a.w.symm b.w.symm
/-- A pointed finite cover with a two-sided unit and a lift of addition is a
commutative group if its square is normal. -/
theorem group_of_finite_cover {N G : Over S} [GrpObj G] [IsCommMonObj G]
    [IsIntegral N.left] [IsIntegral G.left] [IsIntegral (N ⊗ N).left]
    [IsIntegral ((N ⊗ N) ⊗ N).left] [IsIntegral (G ⊗ G).left]
    (j : N ⟶ G) [IsFinite j.left] [Surjective j.left]
    (hN : ∀ (U : (N ⊗ N).left.Opens) [Nonempty U], IsAffineOpen U →
      IsIntegrallyClosed Γ((N ⊗ N).left, U))
    (e : 𝟙_ _ ⟶ N) (he : e ≫ j = η[G]) (m : N ⊗ N ⟶ N)
    (hm : m ≫ j = (j ⊗ₘ j) ≫ μ[G])
    (hr : lift (𝟙 N) (toUnit N ≫ e) ≫ m = 𝟙 N)
    (hl : lift (toUnit N ≫ e) (𝟙 N) ≫ m = 𝟙 N) :
    ∃ _ : GrpObj N, IsCommMonObj N ∧ IsMonHom j ∧ e = η[N] := by
  have er {T : Over S} (a : T ⟶ N) : lift a (toUnit T ≫ e) ≫ m = a := by
    simpa [comp_lift_assoc] using congrArg (a ≫ ·) hr
  have el {T : Over S} (a : T ⟶ N) : lift (toUnit T ≫ e) a ≫ m = a := by
    simpa [comp_lift_assoc] using congrArg (a ≫ ·) hl
  have hcomm : (β_ N N).hom ≫ m = m := by
    refine cover_ext j ?_ (lift (𝟙 N) (toUnit N ≫ e)) ?_ ?_
    · simp [hm, mul_eq_mul, comp_mul, mul_comm]
    · simpa using hl
    · exact hr
  have hassoc : m ▷ N ≫ m = (α_ N N N).hom ≫ N ◁ m ≫ m := by
    refine cover_ext j ?_ (lift (lift (𝟙 N) (toUnit N ≫ e)) (toUnit N ≫ e)) ?_ ?_
    · simp [hm, mul_eq_mul, comp_mul, _root_.mul_assoc]
    · simp [hr]
    · simp [er]
  let a := j ⊗ₘ j
  let s := lift m (snd N N)
  have hs : s ≫ a = a ≫ (shearIso G).hom := by
    ext1 <;> simp [s, a, shearIso, hm, mul_eq_mul, comp_mul]
  have : IsFinite a.left := by
    rw [show a = j ⊗ₘ j from rfl, Over.tensorHom_left]
    exact MorphismProperty.pullbackMap ‹IsFinite j.left› ‹IsFinite j.left› j.w.symm j.w.symm
  have : Surjective a.left := surjective_tensor j j
  have : IsIso (shearIso G).hom.left := inferInstanceAs (IsIso ((Over.forget _).mapIso (shearIso G)).hom)
  have := isIso_lift_of_iso a.left hN s.left (shearIso G).hom.left (congrArg Over.Hom.left hs)
  have : IsIso ((Over.forget S).map s) := inferInstanceAs (IsIso s.left)
  have : IsIso s := isIso_of_reflects_iso s (Over.forget S)
  let w := lift (toUnit N ≫ e) (𝟙 N) ≫ inv s
  let v := w ≫ fst N N
  have hw : w ≫ s = lift (toUnit N ≫ e) (𝟙 N) := by simp [w]
  have hw₂ : w ≫ snd N N = 𝟙 N := by
    simpa [s] using congrArg (· ≫ snd N N) hw
  have hv : lift v (𝟙 N) = w := by ext1 <;> simp [v, hw₂]
  have hleft : lift v (𝟙 N) ≫ m = toUnit N ≫ e := by
    rw [hv]
    simpa [s] using congrArg (· ≫ fst N N) hw
  let grp : GrpObj N := {
    one := e
    mul := m
    inv := v
    one_mul := by
      rw [← el (λ_ N).hom]
      congr 1
    mul_one := by
      rw [← er (ρ_ N).hom]
      congr 1
      ext1 <;> simp [rightUnitor_hom]
      congr 1
      exact Subsingleton.elim _ _
    mul_assoc := hassoc
    left_inv := hleft
    right_inv := by
      rw [← hcomm, lift_braiding_hom_assoc, hleft] }
  let := grp
  exact ⟨grp, ⟨hcomm⟩, ⟨he, hm⟩, rfl⟩
set_option maxHeartbeats 800000 in
/-- A lift of addition to the finite Stein factor of a sum makes the factor
an abelian variety. A right unit suffices, since multiplication by it on the
left is an automorphism over the base. -/
theorem abelianCover {J : AbelianScheme (Spec (.of K))} (q : X ⟶ H) (j : H ⟶ J.group.X)
    [Smooth X.hom] [GeometricallyIntegral X.hom] (hq : SteinMap q.left)
    [IsFinite j.left] [Surjective j.left] (e : 𝟙_ _ ⟶ H) (he : e ≫ j = η[J.group.X])
    (m : H ⊗ H ⟶ H) (hm : m ≫ j = (j ⊗ₘ j) ≫ μ[J.group.X])
    (hr : lift (𝟙 H) (toUnit H ≫ e) ≫ m = 𝟙 H) :
    ∃ (B : AbelianScheme (Spec (.of K))) (i : B.group.X ≅ H),
      IsMonHom (i.hom ≫ j) ∧ e ≫ i.inv = η[B.group.X] := by
  have := J.smooth
  have := J.proper
  have := J.commutative
  have : IsProper H.hom := by rw [← j.w]; infer_instance
  have := Submission.Lib.AbelianRigidity.geometricallyIntegral_abelianScheme J
  have := geometricallyIntegral_of_stein q hq
  have := GeometricallyIntegral.isIntegral_of_subsingleton H.hom
  have := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  have := GeometricallyIntegral.isIntegral_of_subsingleton J.group.X.hom
  have := LocallyOfFiniteType.isLocallyNoetherian H.hom
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have := LocallyOfFiniteType.isLocallyNoetherian J.group.X.hom
  have : IsIntegral (H ⊗ H).left := inferInstanceAs (IsIntegral (pullback H.hom H.hom))
  have : IsIntegral (X ⊗ X).left := inferInstanceAs (IsIntegral (pullback X.hom X.hom))
  have : IsIntegral (J.group.X ⊗ J.group.X).left :=
    inferInstanceAs (IsIntegral (pullback J.group.X.hom J.group.X.hom))
  have : IsProper (H ⊗ H).hom := by rw [Over.tensorObj_hom]; infer_instance
  have := LocallyOfFiniteType.isLocallyNoetherian (H ⊗ H).hom
  have : IsIntegral ((H ⊗ H) ⊗ H).left := inferInstanceAs (IsIntegral (pullback (H ⊗ H).hom H.hom))
  have : Smooth (X ⊗ X).hom := by rw [Over.tensorObj_hom]; infer_instance
  let l := lift (toUnit H ≫ e) (𝟙 H) ≫ m
  have hlj : l ≫ j = j := by
    rw [show l = _ from rfl, Category.assoc, hm, lift_map_assoc]
    change ((toUnit H ≫ e) ≫ j) * (𝟙 H ≫ j) = j
    rw [Category.assoc, he, MonObj.one_eq_one, comp_one, Category.id_comp, _root_.one_mul]
  have hlj' : l.left ≫ j.left = j.left ≫ 𝟙 _ := by rw [Category.comp_id]; exact congrArg Over.Hom.left hlj
  have := isIso_lift_of_iso j.left (fun U _ _ => normal_sections_of_stein q hq U)
    l.left (𝟙 _) hlj'
  have : IsIso ((Over.forget _).map l) := inferInstanceAs (IsIso l.left)
  have : IsIso l := isIso_of_reflects_iso _ (Over.forget _)
  have hel : e ≫ l = e := by
    calc
      e ≫ l = e ≫ lift (𝟙 H) (toUnit H ≫ e) ≫ m := by simp [l, comp_lift_assoc]
      _ = e := by rw [hr, Category.comp_id]
  have hel' : e ≫ inv l = e := (IsIso.comp_inv_eq l).mpr hel.symm
  have hinvj : inv l ≫ j = j := (IsIso.inv_comp_eq l).mpr hlj.symm
  let m' := (𝟙 H ⊗ₘ inv l) ≫ m
  have hm' : m' ≫ j = (j ⊗ₘ j) ≫ μ[J.group.X] := by
    rw [show m' = _ from rfl, Category.assoc, hm, tensorHom_comp_tensorHom_assoc, Category.id_comp, hinvj]
  have hr' : lift (𝟙 H) (toUnit H ≫ e) ≫ m' = 𝟙 H := by
    rw [show m' = _ from rfl, lift_map_assoc, Category.id_comp, Category.assoc, hel', hr]
  have hl' : lift (toUnit H ≫ e) (𝟙 H) ≫ m' = 𝟙 H := by
    rw [show m' = _ from rfl, lift_map_assoc, Category.comp_id, Category.id_comp]
    have h := IsIso.inv_hom_id l
    change inv l ≫ lift (toUnit H ≫ e) (𝟙 H) ≫ m = 𝟙 H at h
    simpa [comp_lift_assoc] using h
  obtain ⟨grp, hc, hj, hue⟩ := group_of_finite_cover j
    (fun U _ _ => normal_sections_of_stein (q ⊗ₘ q) (hq.tensor hq) U) e he m' hm' hr' hl'
  let _ : GrpObj (Over.mk H.hom) := grp
  let B : AbelianScheme (Spec (.of K)) := {
    group := ⟨H⟩
    smooth := smooth_of_grpObj H.hom
    proper := ‹IsProper H.hom›
    connected := ⟨fun _ _ _ _ _ _ h => by
      have := GeometricallyIntegral.geometrically_isIntegral (f := H.hom) _ _ _ h
      infer_instance⟩
    commutative := hc }
  refine ⟨B, Iso.refl _, ?_, ?_⟩
  · change IsMonHom (𝟙 H ≫ j)
    rwa [Category.id_comp]
  · change e ≫ 𝟙 H = η[H]
    rwa [Category.comp_id]
end Submission.Obl.Mazur__pointed_curve_smooth_abel_sum
