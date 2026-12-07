import Mathlib
namespace Submission.Lib.HeckeChartTrace
open AlgebraicGeometry CategoryTheory MonObj
noncomputable section
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
/-- A Galois-invariant field-valued point descends to the fixed field. -/
theorem exists_point_of_galois_invariant [IsGalois K L] {Y : Scheme.{u}}
    (b : Spec (.of L) ⟶ Y)
    (hb : ∀ σ : L ≃ₐ[K] L, Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ b = b) :
    ∃ c : Spec (.of K) ⟶ Y, Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ c = b := by
  let e := Scheme.stalkClosedPointTo b
  let y := b (IsLocalRing.closedPoint L)
  have he : Spec.map e ≫ Y.fromSpecStalk y = b :=
    Scheme.Spec_stalkClosedPointTo_fromSpecStalk b
  have fixed (σ : L ≃ₐ[K] L) : e ≫ CommRingCat.ofHom σ.toRingHom = e := by
    apply Spec.map_inj.mp
    apply (cancel_mono (Y.fromSpecStalk y)).mp
    rw [Spec.map_comp, Category.assoc, he, hb]
  have hr (r : Y.presheaf.stalk y) : e r ∈ Set.range (algebraMap K L) :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ =>
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (fixed σ)) r
  choose g hg using hr
  let z : Y.presheaf.stalk y →+* K := {
    toFun := g
    map_one' := (algebraMap K L).injective (by rw [hg, map_one, map_one])
    map_zero' := (algebraMap K L).injective (by rw [hg, map_zero, map_zero])
    map_add' r s := (algebraMap K L).injective (by rw [hg, map_add, map_add, hg, hg])
    map_mul' r s := (algebraMap K L).injective (by rw [hg, map_mul, map_mul, hg, hg]) }
  have hz : CommRingCat.ofHom z ≫ CommRingCat.ofHom (algebraMap K L) = e :=
    CommRingCat.hom_ext (RingHom.ext hg)
  refine ⟨Spec.map (CommRingCat.ofHom z) ≫ Y.fromSpecStalk y, ?_⟩
  rw [← Category.assoc, ← Spec.map_comp, hz, he]
/-- The domain of the geometric points over a given rational base point. -/
abbrev geometricDomain {S : Scheme.{u}} (s : Spec (.of K) ⟶ S) (L : Type u) [Field L]
    [Algebra K L] : Over S :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ s)
/-- The map of domains inducing scalar extension of points. -/
abbrev extensionMap {S : Scheme.{u}} (s : Spec (.of K) ⟶ S) (L : Type u) [Field L]
    [Algebra K L] : geometricDomain s L ⟶ Over.mk s :=
  Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap K L))) rfl
/-- Action of a Galois automorphism on the domain over the base. -/
def conjugation {S : Scheme.{u}} (s : Spec (.of K) ⟶ S) (σ : L ≃ₐ[K] L) :
    geometricDomain s L ⟶ geometricDomain s L :=
  Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ ≫ s = Spec.map _ ≫ s
    rw [← Category.assoc, ← Spec.map_comp]
    exact congrArg (fun f => Spec.map f ≫ s) (CommRingCat.hom_ext (RingHom.ext σ.commutes)))
private theorem extension_epi : Epi (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
  have hf := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap K L))).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  have := hf.1
  have := hf.2
  exact Flat.epi_of_flat_of_surjective _
/-- A finite Galois-stable family on a commutative group scheme has a rational
sum. The equality after scalar extension characterizes that sum uniquely. -/
theorem existsUnique_trace [IsGalois K L] {S : Scheme.{u}} (s : Spec (.of K) ⟶ S)
    (M : Over S) [MonObj M] [IsCommMonObj M] {I : Type*} [Fintype I]
    (P : I → (geometricDomain s L ⟶ M))
    (hp : ∀ σ : L ≃ₐ[K] L, ∃ perm : Equiv.Perm I, ∀ i, conjugation s σ ≫ P i = P (perm i)) :
    ∃! Q : Over.mk s ⟶ M, extensionMap s L ≫ Q = ∏ i, P i := by
  let b := ∏ i, P i
  have fixed (σ : L ≃ₐ[K] L) : conjugation s σ ≫ b = b := by
    obtain ⟨perm, hperm⟩ := hp σ
    let pre : (geometricDomain s L ⟶ M) →* (geometricDomain s L ⟶ M) :=
      ((yonedaMonObj M).map (conjugation s σ).op).hom
    change pre (∏ i, P i) = _
    rw [map_prod]
    change (∏ i, conjugation s σ ≫ P i) = _
    simp_rw [hperm]
    exact Equiv.prod_comp perm P
  obtain ⟨c, hc⟩ := exists_point_of_galois_invariant b.left
    (fun σ => congrArg (·.left) (fixed σ))
  have : Epi (Spec.map (CommRingCat.ofHom (algebraMap K L))) := extension_epi
  have hw : c ≫ M.hom = s := by
    apply (cancel_epi (Spec.map (CommRingCat.ofHom (algebraMap K L)))).mp
    rw [← Category.assoc, hc, Over.w]
    rfl
  refine ⟨Over.homMk c hw, Over.OverMorphism.ext hc, fun Q hQ => Over.OverMorphism.ext ?_⟩
  exact (cancel_epi (Spec.map (CommRingCat.ofHom (algebraMap K L)))).mp
    ((congrArg (·.left) hQ).trans hc.symm)
end
end Submission.Lib.HeckeChartTrace
