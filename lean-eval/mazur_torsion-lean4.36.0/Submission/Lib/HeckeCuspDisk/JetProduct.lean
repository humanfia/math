import Mathlib
namespace Submission.Lib.HeckeCuspDisk
open AlgebraicGeometry CategoryTheory MonObj IsLocalRing
universe u
noncomputable section
variable {B R : Type u} [CommRing B] [CommRing R]
abbrev testScheme (ρ : B →+* R) : Over (Spec (.of B)) :=
  Over.mk (Spec.map (CommRingCat.ofHom ρ))
def testMap {T : Type u} [CommRing T] {ρ : B →+* R} {τ : B →+* T}
    (h : R →+* T) (w : h.comp ρ = τ) : testScheme τ ⟶ testScheme ρ :=
  Over.homMk (Spec.map (CommRingCat.ofHom h)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, Spec.map_inj]
    exact CommRingCat.hom_ext w)
abbrev dualTest (ρ : B →+* R) := testScheme ((TrivSqZeroExt.inlHom R R).comp ρ)
private abbrev squareTest (ρ : B →+* R) (M : Type u) [AddCommGroup M] [Module R M]
    [Module Rᵐᵒᵖ M] [IsCentralScalar R M] :=
  testScheme ((TrivSqZeroExt.inlHom R M).comp ρ)
section Directions
variable {M N P : Type u} [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
  [AddCommGroup N] [Module R N] [Module Rᵐᵒᵖ N] [IsCentralScalar R N]
  [AddCommGroup P] [Module R P] [Module Rᵐᵒᵖ P] [IsCentralScalar R P]
def directionMap (ρ : B →+* R) (l : M →ₗ[R] N) : squareTest ρ N ⟶ squareTest ρ M :=
  testMap (TrivSqZeroExt.map l).toRingHom (RingHom.ext fun r => TrivSqZeroExt.map_inl l (ρ r))
private theorem directionMap_comp (ρ : B →+* R) (l : M →ₗ[R] N) (m : N →ₗ[R] P) :
    directionMap ρ m ≫ directionMap ρ l = directionMap ρ (m ∘ₗ l) := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, Spec.map_inj]
  exact CommRingCat.hom_ext (congrArg AlgHom.toRingHom (TrivSqZeroExt.map_comp_map l m).symm)
private theorem directionMap_id (ρ : B →+* R) :
    directionMap ρ (LinearMap.id : M →ₗ[R] M) = 𝟙 _ := by
  apply Over.OverMorphism.ext
  change Spec.map _ = 𝟙 _
  rw [TrivSqZeroExt.map_id]
  exact Spec.map_id _
end Directions
theorem comp_prod_points {S : Scheme.{u}} {V W G : Over S} [MonObj G] [IsCommMonObj G]
    (h : V ⟶ W) {I : Type*} [Fintype I] (v : I → (W ⟶ G)) :
    h ≫ ∏ i, v i = ∏ i, h ≫ v i := by
  let pre : (W ⟶ G) →* (V ⟶ G) := ((yonedaMonObj G).map h.op).hom
  exact map_prod pre _ _
private theorem factor_of_generalization {A : Type u} [CommRing A] [IsLocalRing A]
    {X : Scheme.{u}} (f : Spec (.of A) ⟶ X) {y : X} (h : f (closedPoint A) ⤳ y) :
    ∃ r : X.presheaf.stalk y →+* A, Spec.map (CommRingCat.ofHom r) ≫ X.fromSpecStalk y = f := by
  refine ⟨(X.presheaf.stalkSpecializes h ≫ Scheme.stalkClosedPointTo f).hom, ?_⟩
  rw [CommRingCat.ofHom_hom, Spec.map_comp, Category.assoc,
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
private theorem hom_eq_of_stalk_points {A : Type u} [CommRing A] {X : Scheme.{u}} {y : X}
    {r s : X.presheaf.stalk y →+* A}
    (h : Spec.map (CommRingCat.ofHom r) ≫ X.fromSpecStalk y =
      Spec.map (CommRingCat.ofHom s) ≫ X.fromSpecStalk y) : r = s :=
  congrArg CommRingCat.Hom.hom (Spec.map_inj.mp ((cancel_mono _).mp h))
private theorem local_square (M : Type u) [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
    [IsCentralScalar R M] [IsLocalRing R] : IsLocalRing (TrivSqZeroExt R M) where
  isUnit_or_isUnit_of_add_one {a b} h := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.isUnit_iff_isUnit_fst]
    exact IsLocalRing.isUnit_or_isUnit_of_add_one (congrArg TrivSqZeroExt.fst h)
/-- The values of an identity germ on a product of infinitesimal points.
The points can be defined over any local coefficient ring, including a power
series ring. The chosen stalk may be at a specialization of their centers. -/
theorem snd_product [IsLocalRing R] (ρ : B →+* R)
    (G : Over (Spec (.of B))) [MonObj G] [IsCommMonObj G] (y : G.left)
    {I : Type u} [Fintype I]
    (P : I → (dualTest ρ ⟶ G))
    (h0 : ∀ i, directionMap ρ (0 : R →ₗ[R] R) ≫ P i = 1)
    (v : I → (G.left.presheaf.stalk y →+* DualNumber R))
    (hv : ∀ i, Spec.map (CommRingCat.ofHom (v i)) ≫ G.left.fromSpecStalk y = (P i).left)
    (t : G.left.presheaf.stalk y →+* DualNumber R)
    (ht : Spec.map (CommRingCat.ofHom t) ≫ G.left.fromSpecStalk y = (∏ i, P i).left)
    (b : G.left.presheaf.stalk y) : (t b).snd = ∑ i, (v i b).snd := by
  classical
  let E := I → R
  let inc (i : I) : R →ₗ[R] E := LinearMap.single R (fun _ : I => R) i
  let pr (i : I) : E →ₗ[R] R := LinearMap.proj i
  let total : E →ₗ[R] R := ∑ i, pr i
  let F : squareTest ρ E ⟶ G := ∏ i, directionMap ρ (inc i) ≫ P i
  have composite (l : E →ₗ[R] R) :
      directionMap ρ l ≫ F = ∏ i, directionMap ρ (l ∘ₗ inc i) ≫ P i := by
    dsimp only [F]
    rw [comp_prod_points]
    simp only [← Category.assoc, directionMap_comp]
  have htotal (i : I) : total ∘ₗ inc i = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change (∑ j, pr j) (inc i x) = x
    rw [LinearMap.sum_apply]
    change ∑ j, Pi.single i x j = x
    simp [Pi.single_apply]
  have htF : directionMap ρ total ≫ F = ∏ i, P i := by
    rw [composite]
    simp only [htotal, directionMap_id, Category.id_comp]
  have hprF (j : I) : directionMap ρ (pr j) ≫ F = P j := by
    rw [composite, Finset.prod_eq_single j]
    · have eq : pr j ∘ₗ inc j = LinearMap.id := LinearMap.proj_comp_single_same ..
      rw [eq, directionMap_id, Category.id_comp]
    · intro i _ hij
      have eq : pr j ∘ₗ inc i = 0 := LinearMap.proj_comp_single_ne R _ j i hij.symm
      rw [eq, h0]
    · simp
  let : IsLocalRing (DualNumber R) := local_square R
  let : IsLocalRing (TrivSqZeroExt R E) := local_square E
  have hlocal : IsLocalHom (TrivSqZeroExt.map total).toRingHom :=
    ⟨fun x hx => TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (by
      simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, TrivSqZeroExt.fst_map] using
        (TrivSqZeroExt.isUnit_iff_isUnit_fst.mp hx))⟩
  have hpt : (directionMap ρ total).left (closedPoint (DualNumber R)) =
      closedPoint (TrivSqZeroExt R E) :=
    IsLocalRing.comap_closedPoint (TrivSqZeroExt.map total).toRingHom
  have hspec : F.left (closedPoint (TrivSqZeroExt R E)) ⤳ y := by
    rw [← hpt]
    change (directionMap ρ total ≫ F).left (closedPoint (DualNumber R)) ⤳ y
    rw [htF, ← ht]
    exact (Scheme.range_fromSpecStalk (X := G.left) (x := y)).le
      ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := factor_of_generalization F.left hspec
  have eval (l : E →ₗ[R] R) (s : G.left.presheaf.stalk y →+* DualNumber R)
      (hs : (directionMap ρ l ≫ F).left =
        Spec.map (CommRingCat.ofHom s) ≫ G.left.fromSpecStalk y) :
      (s b).snd = l (r b).snd := by
    have he : (TrivSqZeroExt.map l).toRingHom.comp r = s := by
      apply hom_eq_of_stalk_points
      change Spec.map (CommRingCat.ofHom r ≫ CommRingCat.ofHom _) ≫ _ = _
      rw [Spec.map_comp, Category.assoc, hr]
      exact hs
    rw [← he]
    exact TrivSqZeroExt.snd_map l _
  rw [eval total t (by rw [htF, ht])]
  calc
    _ = ∑ i, pr i (r b).snd := LinearMap.sum_apply ..
    _ = _ := Finset.sum_congr rfl fun i _ => (eval (pr i) (v i) (by rw [hprF, hv])).symm
end
end Submission.Lib.HeckeCuspDisk
