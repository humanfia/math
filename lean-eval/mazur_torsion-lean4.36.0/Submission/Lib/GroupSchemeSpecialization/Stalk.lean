-- Adapted from: here:o017
import Mathlib.AlgebraicGeometry.Stalk
import Submission.Lib.CuspSpecialization.Torsion
namespace Submission.Lib.GroupSchemeSpecialization
open AlgebraicGeometry CategoryTheory IsLocalRing
universe u
/-- A finite-order endomorphism of a scheme which fixes its fiber modulo five
acts trivially on the stalk at a residue-characteristic-five point, provided this
local ring is Noetherian and has torsion-free additive group. -/
theorem fromSpecStalk_comp_eq_of_finite_order {X : Scheme.{u}} (t : End X)
    {n : ℕ} (hn : 0 < n) (ht : t ^ n = 1)
    (hred : ∀ (S : CommRingCat.{u}), (5 : S) = 0 → ∀ a : Spec S ⟶ X, a ≫ t.asHom = a)
    (x : X) [IsNoetherianRing (X.presheaf.stalk x)] [IsAddTorsionFree (X.presheaf.stalk x)]
    [CharP (ResidueField (X.presheaf.stalk x)) 5] :
    X.fromSpecStalk x ≫ t.asHom = X.fromSpecStalk x := by
  let B := X.presheaf.stalk x
  let i := X.fromSpecStalk x
  let K := CommRingCat.of (ResidueField B)
  let r := Spec.map (CommRingCat.ofHom (residue B))
  have hx : t.asHom x = x := by
    have hk : (5 : K) = 0 := CharP.cast_eq_zero K 5
    have he := congrArg (fun g : Spec K ⟶ X => g (closedPoint K)) (hred K hk (r ≫ i))
    have hr : r (closedPoint K) = closedPoint B := PrimeSpectrum.comap_residue B _
    change t.asHom (i (r (closedPoint K))) = i (r (closedPoint K)) at he
    rwa [hr, show i (closedPoint B) = x from Scheme.fromSpecStalk_closedPoint] at he
  let F : B ⟶ B := X.presheaf.stalkSpecializes (specializes_of_eq hx) ≫ t.asHom.stalkMap x
  have hF : Spec.map F ≫ i = i ≫ t.asHom := by
    simp [F, i, Spec.map_comp, Category.assoc]
  have iter (k : ℕ) :
      Spec.map (CommRingCat.ofHom (F.hom ^ k)) ≫ i = i ≫ (t ^ k).asHom := by
    induction k with
    | zero => change Spec.map (𝟙 B) ≫ i = i ≫ 𝟙 X; simp
    | succ k ih =>
      rw [pow_succ', pow_succ, End.mul_asHom, RingHom.mul_def]
      change Spec.map (CommRingCat.ofHom (F.hom ^ k) ≫ F) ≫ i = i ≫ t.asHom ≫ (t ^ k).asHom
      rw [Spec.map_comp, Category.assoc, ih, ← Category.assoc, hF, Category.assoc]
  have hpow : F.hom ^ n = 1 := by
    have hh : Spec.map (CommRingCat.ofHom (F.hom ^ n)) = Spec.map (𝟙 B) := by
      apply (cancel_mono i).mp
      rw [Spec.map_id]
      exact (show Spec.map (CommRingCat.ofHom (F.hom ^ n)) ≫ i = i by
        simpa [ht] using iter n).trans (Category.id_comp i).symm
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hh)
  let I := Ideal.span ({(5 : B)} : Set B)
  let Q := CommRingCat.of (B ⧸ I)
  let q : B ⟶ Q := CommRingCat.ofHom (Ideal.Quotient.mk I)
  have hQ : (5 : Q) = 0 := by
    change (5 : B ⧸ I) = 0
    rw [← map_ofNat (Ideal.Quotient.mk I)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hq : F ≫ q = q := by
    apply Spec.map_injective
    apply (cancel_mono i).mp
    rw [Spec.map_comp, Category.assoc, hF, ← Category.assoc]
    exact hred Q hQ _
  have hdiv (b : B) : (5 : B) ∣ F.hom b - b := by
    apply Ideal.mem_span_singleton.mp
    apply (Ideal.Quotient.eq (I := I)).mp
    exact congrArg (fun f : B ⟶ Q => f b) hq
  let f : AddMonoid.End B := F.hom.toAddMonoidHom
  have ha : f ^ n = 1 := by
    ext b
    exact RingHom.congr_fun hpow b
  have he := Submission.Lib.CuspSpecialization.end_eq_one_of_trivial_mod_five
    f hdiv hn ha
  have hId : F = 𝟙 B := by
    ext b
    exact DFunLike.congr_fun he b
  simpa [hId] using hF.symm
/-- A finite-order endomorphism trivial on the special fiber fixes a section
through a point with Noetherian, additively torsion-free local ring. -/
theorem section_comp_eq_of_finite_order {X : Scheme.{u}} (t : End X)
    {n : ℕ} (hn : 0 < n) (ht : t ^ n = 1)
    (hred : ∀ (S : CommRingCat.{u}), (5 : S) = 0 → ∀ a : Spec S ⟶ X, a ≫ t.asHom = a)
    {R : CommRingCat.{u}} [IsLocalRing R] (e : Spec R ⟶ X)
    [IsNoetherianRing (X.presheaf.stalk (e (closedPoint R)))]
    [IsAddTorsionFree (X.presheaf.stalk (e (closedPoint R)))]
    [CharP (ResidueField (X.presheaf.stalk (e (closedPoint R)))) 5] :
    e ≫ t.asHom = e := by
  have h := fromSpecStalk_comp_eq_of_finite_order t hn ht hred (e (closedPoint R))
  have he := Scheme.Spec_stalkClosedPointTo_fromSpecStalk e
  calc
    e ≫ t.asHom = (Spec.map (Scheme.stalkClosedPointTo e) ≫ _) ≫ t.asHom :=
      congrArg (· ≫ t.asHom) he.symm
    _ = e := by rw [Category.assoc, h, he]
end Submission.Lib.GroupSchemeSpecialization
