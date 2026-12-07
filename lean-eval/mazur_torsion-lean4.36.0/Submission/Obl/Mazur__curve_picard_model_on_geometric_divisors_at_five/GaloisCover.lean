import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.SheetPermutations
import Submission.Lib.AbelianTorsionPoints
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace OrderedSheets
open AlgebraicGeometry CategoryTheory Limits
universe u
noncomputable section
variable {S : Scheme.{u}} (X : Over S) [IsFinite X.hom]
theorem finite_points {K : Type u} [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S) :
    Finite (Over.mk t ⟶ X) := by
  let V := pullback X.hom t
  let q := pullback.snd X.hom t
  have : Finite V := Set.finite_univ_iff.mp (by
    simpa [V,q] using q.finite_preimage (s := Set.univ) (Set.toFinite _))
  let p (f : Over.mk t ⟶ X) : {v : Spec (.of K) ⟶ V // v ≫ q = 𝟙 _} :=
    ⟨pullback.lift f.left (𝟙 _) (f.w.trans (Category.id_comp t).symm),pullback.lift_snd ..⟩
  have : Finite {v : Spec (.of K) ⟶ V // v ≫ q = 𝟙 _} :=
    Finite.of_equiv _ (pointEquivClosedPoint q).symm
  apply Finite.of_injective p
  intro f g h
  apply Over.OverMorphism.ext
  exact (pullback.lift_fst _ _ _).symm.trans
    ((congrArg (fun v => v ≫ pullback.fst X.hom t) (congrArg Subtype.val h)).trans (pullback.lift_fst ..))
theorem point_of_surjective [Surjective X.hom] {K : Type u} [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S) :
    Nonempty (Over.mk t ⟶ X) := by
  let j : X ⟶ Over.mk (𝟙 S) := Over.homMk X.hom
  have : Surjective j.left := ‹Surjective X.hom›
  have : LocallyOfFiniteType j.left := inferInstanceAs (LocallyOfFiniteType X.hom)
  obtain ⟨b,-⟩ := Submission.Lib.AbelianTorsionPoints.lift_geometric_points_of_surjective j t (Over.homMk t)
  exact ⟨b⟩
variable [Etale X.hom] [PreconnectedSpace S]
theorem surjective_space (n : ℕ) {K : Type u} [Field K] {t : Spec (.of K) ⟶ S}
    (a : Over.mk t ⟶ space X n) : Surjective (space X n).hom := by
  have := finite X n
  have := etale X n
  let f := (space X n).hom
  have cl : IsClopen (Set.range f) := ⟨f.isClosedMap.isClosed_range, f.isOpenMap.isOpen_range⟩
  exact ⟨Set.range_eq_univ.mp (cl.eq_univ ⟨_,a.left (IsLocalRing.closedPoint K),rfl⟩)⟩
theorem card_le {K L : Type u} [Field K] [IsAlgClosed K] [Field L] [IsAlgClosed L]
    (t : Spec (.of K) ⟶ S) (r : Spec (.of L) ⟶ S) [Fintype (Over.mk t ⟶ X)] [Fintype (Over.mk r ⟶ X)] :
    Fintype.card (Over.mk t ⟶ X) ≤ Fintype.card (Over.mk r ⟶ X) := by
  let n := Fintype.card (Over.mk t ⟶ X)
  let b := (Fintype.equivFin (Over.mk t ⟶ X)).symm.toEmbedding
  have := surjective_space X n (ofEmbedding X b)
  have := finite X n
  obtain ⟨h⟩ := point_of_surjective (space X n) r
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ (enumeration X h).injective
/-- The cover by ordered lifts is a torsor under the full permutation
group, even when the order of this group is not invertible on the base. -/
theorem exists_dominating_torsor [IsAffine S] [Nonempty S] [Surjective X.hom] :
    ∃ (n : ℕ) (B : Over S) (A : DeckAction B.hom (Equiv.Perm (Fin n))),
      IsAffine B.left ∧ A.FiniteTorsor ∧ Nonempty (B ⟶ X) := by
  classical
  obtain ⟨K,_,_,t,-⟩ := EtaleEquality.geometricPoint S (Classical.choice ‹Nonempty S›)
  let := @Fintype.ofFinite (Over.mk t ⟶ X) (finite_points X t)
  let n := Fintype.card (Over.mk t ⟶ X)
  let e := Fintype.equivFin (Over.mk t ⟶ X)
  have := surjective_space X n (ofEmbedding X e.symm.toEmbedding)
  have := finite X n
  have := etale X n
  have aff := isAffine_of_isAffineHom (space X n).hom
  have trans : (action X n).GeometricTransitive := by
    apply transitive
    intro L _ _ r f
    let := @Fintype.ofFinite (Over.mk r ⟶ X) (finite_points X r)
    by_contra hn
    have lt := Fintype.card_lt_of_injective_not_surjective _ (enumeration X f).injective hn
    rw [Fintype.card_fin] at lt
    exact (Nat.not_lt_of_ge (card_le X r t)) lt
  obtain ⟨p⟩ := point_of_surjective X t
  exact ⟨n,space X n,action X n,aff,(action X n).finiteTorsor_of_geometric trans (free X n),
    ⟨sheet X n (e p)⟩⟩
end
end OrderedSheets
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
