import Mathlib
import Submission.Lib.AbelianSchemeTorsion
/-! Points and base change of the scheme-theoretic torsion subgroup.
Adapted from: here:o036
-/
namespace Submission.Lib.AbelianTorsionPoints
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open Submission.Lib.AbelianSchemeTorsion Submission.Lib.PointedAlbanese
universe u
variable {S : Scheme.{u}}
/-- The inclusion of the scheme-theoretic torsion subgroup. -/
noncomputable def torsionInclusion (A : AbelianScheme S) (n : ℕ) : (subgroup n A).X ⟶ A.group.X :=
  letI := A.commutative
  (equalizer.ι ((𝟙 A.group : A.group ⟶ A.group) ^ n) 1).hom.hom
theorem mono_torsionInclusion (A : AbelianScheme S) (n : ℕ) :
    Mono (torsionInclusion A n) := by
  let := A.commutative
  exact (Grp.forget _).map_mono (equalizer.ι ((𝟙 A.group : A.group ⟶ A.group) ^ n) 1)
theorem torsionInclusion_pow (A : AbelianScheme S) (n : ℕ) :
    torsionInclusion A n ^ n = 1 := by
  let := A.commutative
  let p := (𝟙 A.group : A.group ⟶ A.group) ^ n
  have h : (equalizer.ι p 1) ^ n = 1 := by
    simpa only [p, comp_pow, Category.comp_id, comp_one] using equalizer.condition p 1
  change (equalizer.ι p 1).hom.hom ^ n = 1
  simpa using congrArg (fun f : equalizer p 1 ⟶ A.group ↦ f.hom.hom) h
/-- Points of the equalizer are precisely points killed by multiplication by n,
also when the test scheme is nonreduced. -/
noncomputable def torsionPointsEquiv (A : AbelianScheme S) (n : ℕ) (T : Over S) :
    (T ⟶ (subgroup n A).X) ≃ {x : T ⟶ A.group.X // x ^ n = 1} := by
  let := A.commutative
  let p := (𝟙 A.group : A.group ⟶ A.group) ^ n
  let F := Grp.forget (Over S)
  have h (x : T ⟶ A.group.X) (hx : x ^ n = 1) : x ≫ F.map p = x ≫ F.map (1 : A.group ⟶ A.group) := by
    change x ≫ p.hom.hom = x ≫ (1 : A.group ⟶ A.group).hom.hom
    simp [p, comp_pow, hx]
  let L := isLimitOfHasEqualizerOfPreservesLimit F p 1
  refine ⟨fun a ↦ ⟨a ≫ torsionInclusion A n, ?_⟩,
    fun x ↦ L.lift (Fork.ofι x.val (h x.val x.property)), ?_, ?_⟩
  · rw [← comp_pow, torsionInclusion_pow, comp_one]
  · intro x
    have := mono_torsionInclusion A n
    apply (cancel_mono (torsionInclusion A n)).mp
    exact L.fac _ WalkingParallelPair.zero
  · intro x
    apply Subtype.ext
    exact L.fac _ WalkingParallelPair.zero
/-- The inclusion is the scheme-theoretic fiber of multiplication over the
identity section. -/
theorem isPullback_torsionInclusion (A : AbelianScheme S) (n : ℕ) :
    IsPullback (torsionInclusion A n) (toUnit (subgroup n A).X)
      ((𝟙 A.group.X : A.group.X ⟶ A.group.X) ^ n) η[A.group.X] := by
  have hm := mono_torsionInclusion A n
  apply IsPullback.mk'
  · rw [comp_pow, Category.comp_id, torsionInclusion_pow, Hom.one_def]
  · intro T a b hab _
    exact (cancel_mono _).mp hab
  · intro T a b hab
    have h : a ^ n = 1 := by simpa only [comp_pow, Category.comp_id, one_eq_one, comp_one] using hab
    refine ⟨(torsionPointsEquiv A n T).symm ⟨a, h⟩, ?_, toUnit_unique _ _⟩
    exact congrArg Subtype.val ((torsionPointsEquiv A n T).apply_symm_apply _)
theorem torsionMap_comp_inclusion (n : ℕ) {J A : AbelianScheme S} (f : J.group.X ⟶ A.group.X)
    (hf : IsMonHom f) :
    (Submission.Lib.AbelianSchemeTorsion.map n f hf).hom.hom ≫ torsionInclusion A n =
      torsionInclusion J n ≫ f := by
  let := J.commutative
  let := A.commutative
  let φ : J.group ⟶ A.group := Grp.homMk f
  let p := (𝟙 J.group : J.group ⟶ J.group) ^ n
  let q := (𝟙 A.group : A.group ⟶ A.group) ^ n
  exact congrArg (fun g : equalizer p 1 ⟶ A.group ↦ g.hom.hom)
    (equalizer.lift_ι (equalizer.ι p 1 ≫ φ) _)
/-- If points lift along the homomorphism and multiplication by n is
surjective on the kernel on those points, then n-torsion points lift. -/
theorem surjective_on_torsion_points (n : ℕ) {J A : AbelianScheme S} (f : J.group.X ⟶ A.group.X)
    (hf : IsMonHom f) (T : Over S)
    (hs : Function.Surjective (fun x : T ⟶ J.group.X ↦ x ≫ f))
    (hd : ∀ x : T ⟶ J.group.X, x ≫ f = 1 → ∃ y : T ⟶ J.group.X, y ≫ f = 1 ∧ y ^ n = x) :
    Function.Surjective (fun x : T ⟶ (subgroup n J).X ↦
      x ≫ (Submission.Lib.AbelianSchemeTorsion.map n f hf).hom.hom) := by
  let := J.commutative
  intro a
  let t := a ≫ torsionInclusion A n
  have ht : t ^ n = 1 := by rw [← comp_pow, torsionInclusion_pow, comp_one]
  obtain ⟨x, hx : x ≫ f = t⟩ := hs t
  obtain ⟨y, hy, hpow⟩ := hd (x ^ n) (by rw [pow_comp, hx, ht])
  let z : T ⟶ (subgroup n J).X := (torsionPointsEquiv J n T).symm
    ⟨x / y, by rw [div_pow, hpow, div_self']⟩
  have hz : z ≫ torsionInclusion J n = x / y :=
    congrArg Subtype.val ((torsionPointsEquiv J n T).apply_symm_apply _)
  refine ⟨z, ?_⟩
  have := mono_torsionInclusion A n
  apply (cancel_mono (torsionInclusion A n)).mp
  rw [Category.assoc, torsionMap_comp_inclusion, ← Category.assoc, hz, GrpObj.div_comp, hx, hy,
    div_one]
private theorem exists_geometric_point (Y : Scheme.{u}) (y : Y) :
    ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (b : Spec (.of K) ⟶ Y),
      ∀ z, b z = y := by
  let L := Y.residueField y
  let K := AlgebraicClosure L
  let u : Spec (.of K) ⟶ Spec L := Spec.map (CommRingCat.ofHom (algebraMap L K))
  exact ⟨K, inferInstance, inferInstance, u ≫ Y.fromSpecResidueField y,
    fun z ↦ Y.fromSpecResidueField_apply y (u z)⟩
/-- Surjectivity may be tested by lifting geometric points. -/
theorem surjective_of_lift_geometric_points {X Y : Over S} (f : X ⟶ Y)
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S),
      Function.Surjective (fun x : Over.mk t ⟶ X ↦ x ≫ f)) : Surjective f.left := by
  constructor
  intro y
  obtain ⟨K, _, _, a, ha⟩ := exists_geometric_point Y.left y
  let t := a ≫ Y.hom
  let a' : Over.mk t ⟶ Y := Over.homMk a rfl
  obtain ⟨x, hx⟩ := h K t a'
  refine ⟨x.left (IsLocalRing.closedPoint K), ?_⟩
  have e := congrArg (fun u : Over.mk t ⟶ Y ↦ u.left (IsLocalRing.closedPoint K)) hx
  exact e.trans (ha _)
/-- A locally finite type surjection lifts points over an algebraically closed field. -/
theorem lift_geometric_points_of_surjective {X Y : Over S} (f : X ⟶ Y)
    [Surjective f.left] [LocallyOfFiniteType f.left]
    {K : Type u} [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S) :
    Function.Surjective (fun x : Over.mk t ⟶ X ↦ x ≫ f) := by
  intro y
  let p := pullback.snd f.left y.left
  have hp : Surjective p := inferInstanceAs (Surjective (pullback.snd _ _))
  have : LocallyOfFiniteType p := inferInstanceAs (LocallyOfFiniteType (pullback.snd f.left y.left))
  have : JacobsonSpace (Spec (.of K)) := inferInstance
  have : JacobsonSpace (Over.mk t).left := ‹JacobsonSpace (Spec (.of K))›
  have : JacobsonSpace ↥(pullback f.left y.left) := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨z, hz⟩ := p.surjective (IsLocalRing.closedPoint K)
  have hnon : (Set.univ : Set ↥(pullback f.left y.left)).Nonempty := ⟨z, trivial⟩
  obtain ⟨z', _, hc⟩ := nonempty_inter_closedPoints hnon isClosed_univ.isLocallyClosed
  change IsClosed {z'} at hc
  let b := pointOfClosedPoint p z' hc ≫ pullback.fst f.left y.left
  have hb : b ≫ f.left = y.left := by
    change (pointOfClosedPoint p z' hc ≫ pullback.fst f.left y.left) ≫ f.left = y.left
    rw [Category.assoc, pullback.condition]
    change pointOfClosedPoint p z' hc ≫ p ≫ y.left = y.left
    rw [← Category.assoc, pointOfClosedPoint_comp p z' hc]
    exact Category.id_comp _
  refine ⟨Over.homMk b ?_, Over.OverMorphism.ext hb⟩
  rw [← f.w, ← Category.assoc, hb, y.w]
/-- Passage between points of a base change and points over the composite
structure morphism is compatible with postcomposition. -/
theorem surjective_pullback_points_iff {S' : Scheme.{u}} (q : S' ⟶ S)
    (T : Over S') {X Y : Over S} (f : X ⟶ Y) :
    Function.Surjective (fun x : T ⟶ (Over.pullback q).obj X ↦ x ≫ (Over.pullback q).map f) ↔
    Function.Surjective (fun x : (Over.map q).obj T ⟶ X ↦ x ≫ f) := by
  let adj := Over.mapPullbackAdj q
  constructor
  · intro h y
    obtain ⟨x, hx⟩ := h (adj.homEquiv _ _ y)
    refine ⟨(adj.homEquiv _ _).symm x, (adj.homEquiv _ _).injective ?_⟩
    simpa [adj.homEquiv_naturality_right] using hx
  · intro h y
    obtain ⟨x, hx⟩ := h ((adj.homEquiv _ _).symm y)
    refine ⟨(adj.homEquiv _ _) x, ?_⟩
    change (adj.homEquiv T X) x ≫ (Over.pullback q).map f = y
    change x ≫ f = _ at hx
    rw [← adj.homEquiv_naturality_right, hx, Equiv.apply_symm_apply]
/-- On a fiber where the homomorphism is surjective and locally of finite
type, divisibility of its geometric point kernels implies surjectivity on the
scheme-theoretic torsion. -/
theorem surjective_torsion_map_of_geometric_kernel {S' : Scheme.{u}} (q : S' ⟶ S)
    {J A : AbelianScheme S} (f : J.group.X ⟶ A.group.X) (hf : IsMonHom f) (n : ℕ)
    [Surjective ((Over.pullback q).map f).left] [LocallyOfFiniteType ((Over.pullback q).map f).left]
    (hd : ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S')
      (x : Over.mk (t ≫ q) ⟶ J.group.X), x ≫ f = 1 →
      ∃ y : Over.mk (t ≫ q) ⟶ J.group.X, y ≫ f = 1 ∧ y ^ n = x) :
    Surjective ((Over.pullback q).map
      (Submission.Lib.AbelianSchemeTorsion.map n f hf).hom.hom).left := by
  apply surjective_of_lift_geometric_points
  intro K _ _ t
  apply (surjective_pullback_points_iff q (Over.mk t) _).mpr
  refine surjective_on_torsion_points n f hf _ ?_ (hd K t)
  exact (surjective_pullback_points_iff q (Over.mk t) f).mp
    (lift_geometric_points_of_surjective ((Over.pullback q).map f) t)
end Submission.Lib.AbelianTorsionPoints
