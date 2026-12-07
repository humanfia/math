import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.BalancedSeparation
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FamilyLocus
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.EtaleEquality
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.GeometricTriviality
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TopologicalSpace
open Submission.Lib.CurvePicard
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open FrameSections HilbertChart PicardDescent
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
private theorem nonzero_restriction {A K : Type u} [CommRing A] [Field K] [Algebra A K]
    {X Y : Scheme.{u}} {q : X ⟶ Spec (.of A)} {r : Y ⟶ Spec (.of K)} {i : Y ⟶ X}
    (H : IsPullback i r q (baseMap A K)) (P : PencilCover q) (e : Frames X)
    (ns : ∀ x, NonspecialAt P e 1 x) :
    ∃ s : sections e ⊤, pullSections i e ⊤ s ≠ 0 := by
  let N := overSections r (pullFrames i e) ⊤
  let := Module.compHom N (algebraMap A K)
  have : IsScalarTower A K N := IsScalarTower.of_compHom ..
  let b := globalsMap H e
  have h := baseChange_nonspecial H P e ns
  have rank : Module.finrank K N = 1 := ((FieldConditions.good_at_point H P e 1).mpr (ns _)).2
  have : Nontrivial N := Module.nontrivial_of_finrank_pos (R := K) (rank.symm ▸ Nat.zero_lt_one)
  obtain ⟨v,hv⟩ := exists_ne (0 : N)
  by_contra! hz
  exact hv (h.inductionOn v hz (fun a y hy ↦ by rw [hy,smul_zero]) (fun x y hx hy ↦ by rw [hx,hy,zero_add]))
variable {R : Type u} [CommRing R] {C : Over (Spec (.of R))} [IsProper C.hom]
    (P : PencilCover C.hom) (A : Type u) [CommRing A] [Algebra R A]
    (L : Picard.Group (C ⊗ affineTest R A).left)
private theorem neighborhood {K : Type u} [Field K] [Algebra R K] (a : affineTest R K ⟶ affineTest R A)
    (ns : ∀ x, NonspecialAt (pencilOn P A) (classFrames L) 1 x)
    (hf : BalancedSeparation.NonzeroGenerates (Picard.pull (C ◁ a).left L)) :
    ∃ U : (Spec (.of A)).Opens, a.left (IsLocalRing.closedPoint K) ∈ U ∧
      Picard.pull (C ◁ inclusion (affineTest R A) U).left L = 1 := by
  obtain ⟨φ,hφ⟩ := Spec.map_surjective a.left
  let := φ.hom.toAlgebra
  let q := proj C (affineTest R A)
  let r := proj C (affineTest R K)
  let f := (C ◁ a).left
  have H : IsPullback f r q (baseMap A K) := by
    rw [show baseMap A K = a.left from hφ]
    exact (whisker_square C a).flip
  let e := classFrames L
  obtain ⟨s,hs⟩ := nonzero_restriction H (pencilOn P A) e ns
  have units := hf (pullFrames f e) (congrArg (Picard.pull f) (classFrames_class L)) (pullSections f e ⊤ s) hs
  let O := unitOpen s
  let U : (Spec (.of A)).Opens := ⟨(q '' (O : Set _)ᶜ)ᶜ,(q.isClosedMap _ O.isOpen.isClosed_compl).isOpen_compl⟩
  refine ⟨U,?_,?_⟩
  · rintro ⟨x,hx,he⟩
    obtain ⟨z,hz,_⟩ := Scheme.exists_preimage_of_isPullback (whisker_square C a).flip x (IsLocalRing.closedPoint K) he
    apply hx
    refine ⟨trivial,?_⟩
    rw [← hz]
    exact (isUnit_map_iff (f.stalkMap z).hom _).mp (units ⟨z,trivial⟩)
  · let j := inclusion (affineTest R A) U
    let v := (C ◁ j).left
    rw [← classFrames_class L]
    apply FrameGluing.trivial_of_generator (pullSections v e ⊤ s)
    intro z
    have hym : q (v z) ∈ U := by
      have he := congrArg (fun h : (C ⊗ openObject (affineTest R A) U).left ⟶ Spec (.of A) ↦ h z) (whisker_square C j).w
      exact he ▸ (proj C (openObject (affineTest R A) U) z).prop
    have hz : v z ∈ O := by
      by_contra hn
      exact hym ⟨v z,hn,rfl⟩
    exact hz.choose_spec.map (v.stalkMap z).hom
variable (c : Over.mk (𝟙 _) ⟶ C)
/-- A normalized line bundle on an affine family is determined by its
geometric fibers when the trivial class has rank-one, unobstructed sections
and each nonzero section of that class generates everywhere. -/
theorem normalized_eq_one
    (scalar : Mazur__abelian_hom_connected_finite_factor.IsoOnSections (proj C (affineTest R A)))
    (good : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K], classGood (pencilOn P K) 1 1)
    (gen : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
      BalancedSeparation.NonzeroGenerates (1 : Picard.Group (C ⊗ affineTest R K).left))
    (mark : Picard.pull (RelativePicard.mark c (affineTest R A)).left L = 1)
    (fib : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] (a : affineTest R K ⟶ affineTest R A),
      Picard.pull (C ◁ a).left L = 1) : L = 1 := by
  classical
  let T := affineTest R A
  have lift (x : T.left) : ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (_ : Algebra R K)
      (a : affineTest R K ⟶ T), a.left (IsLocalRing.closedPoint K) = x := by
    obtain ⟨K,_,_,v,hv⟩ := EtaleEquality.geometricPoint T.left x
    let t := Spec.preimage (v ≫ T.hom)
    let := t.hom.toAlgebra
    exact ⟨K,inferInstance,inferInstance,inferInstance,Over.homMk v (Spec.map_preimage _).symm,hv _⟩
  have ns (x : T.left) : NonspecialAt (pencilOn P A) (classFrames L) 1 x := by
    obtain ⟨K,_,_,_,a,rfl⟩ := lift x
    apply (affineNonspecial_spec P a L 1).mpr
    change classGood _ (Picard.pull (C ◁ a).left L) 1
    rw [fib K a]
    exact good K
  have loc (x : T.left) : ∃ U : T.left.Opens, x ∈ U ∧ Picard.pull (C ◁ inclusion T U).left L = 1 := by
    obtain ⟨K,_,_,_,a,rfl⟩ := lift x
    exact neighborhood P A L a ns ((fib K a).symm ▸ gen K)
  choose U hx hU using loc
  let j (x : T.left) := inclusion T (U x)
  have (x : T.left) : IsOpenImmersion (j x).left := inferInstanceAs (IsOpenImmersion (U x).ι)
  apply PicardDescent.ext c j (fun x ↦ ⟨x,show x ∈ (U x).ι.opensRange from (Scheme.Opens.opensRange_ι (U x)).symm ▸ hx x⟩)
    scalar mark (map_one _)
  exact fun x ↦ (hU x).trans (map_one _).symm
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.GeometricTriviality
