import Submission.Obl.Mazur__prime_hecke_disk_trace_of_generic_extension.HeckeGenericOrbit
import Submission.Lib.HeckeChartTrace
import Submission.Lib.HeckeCuspDisk.JetProduct
namespace Submission.Obl.Mazur__prime_hecke_disk_trace_of_generic_extension
open AlgebraicGeometry CategoryTheory MonObj
open Submission.Lib.ModularCuspChart Submission.Lib.HeckeChartTrace
open scoped PowerSeries
noncomputable section
local instance : CharZero BaseRing⟦X⟧ := PowerSeries.constantCoeff.charZero
local instance : CharZero (FractionRing BaseRing⟦X⟧) := IsFractionRing.charZero _
local instance : CharZero ℂ⟦X⟧ := PowerSeries.constantCoeff.charZero
local instance : CharZero CuspLaurentField := IsFractionRing.charZero _
private abbrev baseCast (F : Type) [Field F] [CharZero F] : BaseRing →+* F :=
  (Rat.castHom F).comp (algebraMap BaseRing ℚ)
theorem baseCast_unique {F : Type} [Field F] [CharZero F] (f : BaseRing →+* F) : f = baseCast F := by
  ext r
  exact (Submission.Lib.PrimeChartCusps.map_baseRat f r).trans
    (Submission.Lib.PrimeChartCusps.map_baseRat (baseCast F) r).symm
/-- The point Spec F of the base at a characteristic-zero field. -/
abbrev fieldDomain (F : Type) [Field F] [CharZero F] : Over base :=
  Over.mk (Spec.map (CommRingCat.ofHom (baseCast F)))
/-- Scalar extension on field-valued points of the base. -/
def fieldDomainMap {K F : Type} [Field K] [Field F] [CharZero K] [CharZero F] (e : K →+* F) :
    fieldDomain F ⟶ fieldDomain K :=
  Over.homMk (Spec.map (CommRingCat.ofHom e)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (baseCast_unique _))
theorem fieldDomainMap_comp {K F L : Type} [Field K] [Field F] [Field L]
    [CharZero K] [CharZero F] [CharZero L] (f : K →+* F) (e : F →+* L) :
    fieldDomainMap (e.comp f) = fieldDomainMap e ≫ fieldDomainMap f :=
  Over.OverMorphism.ext (by change Spec.map _ = Spec.map _ ≫ Spec.map _
                            rw [CommRingCat.ofHom_comp,Spec.map_comp])
theorem fieldDomainMap_epi {K F : Type} [Field K] [Field F] [CharZero K] [CharZero F]
    (e : K →+* F) : Epi (fieldDomainMap e) := by
  let : Algebra K F := e.toAlgebra
  have hf := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap K F))).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  have := hf.1
  have := hf.2
  have : Epi (fieldDomainMap e).left := Flat.epi_of_flat_of_surjective (Spec.map (CommRingCat.ofHom (algebraMap K F)))
  exact Over.epi_of_epi_left _
/-- The distinguished function-field point of the full integral chart. -/
def genericChartPoint (p : ℕ) : fieldDomain (functionField p) ⟶ chart p :=
  Over.homMk (Spec.map (CommRingCat.ofHom (Submission.Lib.PrimeChartNormalization.chartToFunction p))) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (baseCast_unique _))
private theorem field_trace {K D : Type} [Field K] [Field D] [CharZero K] [CharZero D]
    [Algebra K D] [IsGalois K D] {I : Type*} [Fintype I] {M : Over base} [MonObj M] [IsCommMonObj M]
    (P : I → (fieldDomain D ⟶ M))
    (hp : ∀ σ : D ≃ₐ[K] D, ∃ perm : Equiv.Perm I, ∀ i, fieldDomainMap σ.toRingHom ≫ P i = P (perm i)) :
    ∃ Q : fieldDomain K ⟶ M, fieldDomainMap (algebraMap K D) ≫ Q = ∏ i, P i := by
  let s := (fieldDomain K).hom
  let U : geometricDomain s D ≅ fieldDomain D := Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ _ = (fieldDomainMap (algebraMap K D)).left ≫ (fieldDomain K).hom
    rw [Category.id_comp,Over.w])
  have hσ (σ : D ≃ₐ[K] D) : conjugation s σ ≫ U.hom = U.hom ≫ fieldDomainMap σ.toRingHom :=
    Over.OverMorphism.ext (by change _ ≫ 𝟙 _ = 𝟙 _ ≫ _; rw [Category.comp_id,Category.id_comp]; rfl)
  obtain ⟨Q,hQ,_⟩ := existsUnique_trace s M (fun i => U.hom ≫ P i) (fun σ => by
    obtain ⟨π,hπ⟩ := hp σ
    exact ⟨π, fun i => by rw [← Category.assoc,hσ,Category.assoc,hπ]⟩)
  refine ⟨Q,(cancel_epi U.hom).mp ?_⟩
  rw [Submission.Lib.HeckeCuspDisk.comp_prod_points,← hQ,← Category.assoc]
  congr 1
/-- The prime Hecke trace of a chart map is a rational point over its *actual*
function field. Its scalar extension is the sum over the triangular formal branches. -/
theorem existsUnique_prime_hecke_trace (p l : ℕ) [Fact p.Prime] [Fact l.Prime]
    (M : Over base) [MonObj M] [IsCommMonObj M] (a : chart p ⟶ M) :
    ∃! Q : fieldDomain (functionField p) ⟶ M,
      fieldDomainMap (genericHeckeBase p l) ≫ Q =
        ∏ i : PrimeHeckeIndex p l, fieldDomainMap (genericHeckeBranch p l i) ≫ genericChartPoint p ≫ a := by
  classical
  let K := functionField p
  let e := algebraMap CuspLaurentField (AlgebraicClosure CuspLaurentField)
  obtain ⟨D,dF,dA,gal,inc,g,hbase,hg,hperm⟩ := exists_galois_hecke_orbit p l
  let : CharZero D := RingHom.charZero_iff (algebraMap K D).injective |>.mp inferInstance
  let P := fun i => fieldDomainMap (g i) ≫ genericChartPoint p ≫ a
  obtain ⟨Q,hQ⟩ := field_trace (K := K) P (fun σ => by
    obtain ⟨π,hπ⟩ := hperm σ
    refine ⟨π,fun i => ?_⟩
    dsimp only [P]
    rw [← Category.assoc, ← fieldDomainMap_comp,hπ])
  have : Epi (fieldDomainMap e) := fieldDomainMap_epi _
  have : Epi (fieldDomainMap (genericHeckeBase p l)) := fieldDomainMap_epi _
  suffices h : fieldDomainMap (genericHeckeBase p l) ≫ Q =
      ∏ i : PrimeHeckeIndex p l, fieldDomainMap (genericHeckeBranch p l i) ≫ genericChartPoint p ≫ a from
    ⟨Q,h,fun y hy => (cancel_epi (fieldDomainMap (genericHeckeBase p l))).mp (hy.trans h.symm)⟩
  apply (cancel_epi (fieldDomainMap e)).mp
  rw [← Category.assoc,← fieldDomainMap_comp,← hbase,fieldDomainMap_comp,Category.assoc,hQ,
    Submission.Lib.HeckeCuspDisk.comp_prod_points,Submission.Lib.HeckeCuspDisk.comp_prod_points]
  apply Finset.prod_congr rfl
  intro i _
  dsimp only [P]
  rw [← Category.assoc,← fieldDomainMap_comp,hg,fieldDomainMap_comp,Category.assoc]
end
end Submission.Obl.Mazur__prime_hecke_disk_trace_of_generic_extension
