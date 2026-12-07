import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.HeckeProjection
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.PrimaryTorsion
import Submission.Lib.GroupSchemePower
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.EisensteinFibers
open CategoryTheory AlgebraicGeometry MonObj
open Submission.Lib.PointedAlbanese Submission.Lib.GeometricDivisors
open Submission.Lib.PrimeEisensteinQuotient Submission.Lib.AbelianImageQuotient
open HeckeProjection
open Submission.Lib.AbelianTorsionPoints Submission.Lib.AbelianRigidity
/-- A surjective map of rational abelian varieties surjects on geometric points. -/
theorem onPoints_surjective {A B : AbelianScheme baseQ} (h : A.group ⟶ B.group)
    [Surjective h.hom.hom.left] : Function.Surjective (onPoints h) := by
  have := A.smooth
  have : LocallyOfFiniteType (h.hom.hom.left ≫ B.group.X.hom) := h.hom.hom.w ▸ inferInstance
  have := locallyOfFiniteType_of_comp h.hom.hom.left B.group.X.hom
  exact lift_geometric_points_of_surjective h.hom.hom (geometricPoint ℚ)
/-- Every geometric point of a rational abelian variety admits an n-th division point. -/
theorem geometric_nsmul_surjective (A : AbelianScheme baseQ) (n : ℕ) (hn : n ≠ 0) :
    Function.Surjective (fun x : geometricGroup A ↦ n • x) := by
  have := A.proper
  have := A.commutative
  have := geometricallyIntegral_abelianScheme A
  have := GeometricallyIntegral.isIntegral_of_subsingleton A.group.X.hom
  let h := (𝟙 A.group.X : A.group.X ⟶ A.group.X) ^ n
  have : Surjective h.left :=
    Submission.Lib.GroupSchemePower.surjective_power_of_irreducible A.group.X n
      (Nat.cast_ne_zero.mpr hn)
  have : LocallyOfFiniteType (h.left ≫ A.group.X.hom) := by rw [h.w]; infer_instance
  have := locallyOfFiniteType_of_comp h.left A.group.X.hom
  intro x
  obtain ⟨y, hy⟩ := lift_geometric_points_of_surjective h (geometricPoint ℚ) (show Points A.group.X from x)
  refine ⟨y, ?_⟩
  change (show Points A.group.X from y) ≫ (𝟙 A.group.X : A.group.X ⟶ A.group.X) ^ n = _ at hy
  change y ^ n = (show Points A.group.X from x)
  simpa only [comp_pow, Category.comp_id] using hy
private theorem cancel_surjective {A B C : AbelianScheme baseQ} (h : A.group ⟶ B.group)
    [Surjective h.hom.hom.left] {f g : B.group ⟶ C.group} (he : h ≫ f = h ≫ g) : f = g := by
  have := B.smooth
  have := C.proper
  have := geometricallyIntegral_abelianScheme B
  apply Grp.hom_ext
  apply Submission.Lib.GeometricDivisorDescent.hom_ext_on_points
  intro x
  obtain ⟨y, hy⟩ := onPoints_surjective h (show geometricGroup B from x)
  change (show Points A.group.X from y) ≫ h.hom.hom = x at hy
  rw [← hy, Category.assoc, Category.assoc]
  exact congrArg (fun v : A.group ⟶ C.group ↦ (show Points A.group.X from y) ≫ v.hom.hom) he
/-- A finite factor cannot conceal an image of a Hecke ideal:
its finite geometric kernel receives a divisible subgroup. -/
theorem killsIdeal_of_finite_comp {p : ℕ} (M : Model p) {L : Ideal M.T} {D E : AbelianScheme baseQ}
    (a : M.J.group ⟶ D.group) (m : D.group ⟶ E.group) [IsFinite m.hom.hom.left]
    (hk : L ≤ projectionIdeal M (a ≫ m)) : L ≤ projectionIdeal M a := by
  have : Finite (onPoints m).ker := finite_fieldPoint_fiber m.hom.hom (geometricPoint ℚ) 1
  let n := Nat.card (onPoints m).ker
  intro t ht x
  obtain ⟨y, rfl⟩ := geometric_nsmul_surjective M.J n Nat.card_pos.ne' x
  let z : (onPoints m).ker := ⟨onPoints a (M.action t y), by
    exact (Category.assoc (show Points M.J.group.X from M.action t y) a.hom.hom m.hom.hom).trans
      (hk ht y)⟩
  rw [map_nsmul, map_nsmul]
  exact congrArg Subtype.val (show n • z = 0 from card_nsmul_eq_zero')
private theorem connected_comp_iso {X Y Z : Scheme} (f : X ⟶ Y) (g : Y ⟶ Z)
    [GeometricallyConnected f] [IsIso g] : GeometricallyConnected (f ≫ g) :=
  MorphismProperty.of_isPullback (P := @GeometricallyConnected)
    (IsPullback.of_horiz_isIso (show CommSq (𝟙 X) (f ≫ g) f (inv g) from ⟨by simp⟩))
    (inferInstanceAs (GeometricallyConnected f))
/-- The universal quotient by the images of a Hecke ideal has geometrically connected fibers. -/
theorem geometricallyConnected_ideal {p : ℕ} (M : Model p) {L : Ideal M.T} {E : AbelianScheme baseQ}
    {q : M.J.group ⟶ E.group} (hq : IsIdealQuotient M L E q) :
    GeometricallyConnected q.hom.hom.left := by
  have hsur := hq.1
  by_cases hz : q.hom.hom = 1
  · have := E.proper
    have := M.J.connected
    have := geometricallyIntegral_abelianScheme E
    have := GeometricallyIntegral.isIntegral_of_subsingleton E.group.X.hom
    have he : q.hom.hom.left = M.J.group.X.hom ≫ η[E.group.X].left := congrArg Over.Hom.left hz
    rw [he] at hsur ⊢
    have := Surjective.of_comp M.J.group.X.hom η[E.group.X].left
    have : IsIso η[E.group.X].left := isIso_of_isClosedImmersion_of_surjective _
    exact connected_comp_iso _ _
  · obtain ⟨D, a, m, _, ham, hc, hm, _⟩ :=
      Submission.Mazur.abelian_hom_connected_finite_factor _ _ q hz
    have hk : L ≤ projectionIdeal M a := killsIdeal_of_finite_comp M a m (ham ▸ hq.2.1)
    obtain ⟨v, hv, _⟩ := hq.2.2 D a hk
    have hmv : m ≫ v = 𝟙 _ := cancel_surjective a (by rw [← Category.assoc, ham, hv, Category.comp_id])
    have hvm : v ≫ m = 𝟙 _ := cancel_surjective q (by rw [← Category.assoc, hv, ham, Category.comp_id])
    let e : D.group ≅ E.group := ⟨m, v, hmv, hvm⟩
    have : IsIso m.hom.hom.left :=
      ((Grp.forget _ ⋙ Over.forget baseQ).mapIso e).isIso_hom
    rw [← ham]
    change GeometricallyConnected (a.hom.hom.left ≫ m.hom.hom.left)
    exact connected_comp_iso _ _
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.EisensteinFibers
