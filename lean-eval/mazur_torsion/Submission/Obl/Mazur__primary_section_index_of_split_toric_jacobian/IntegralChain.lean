import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.IsogenyChain
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.LayerComparison
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
open Submission.Obl.Mazur__isogeny_chain_of_geometric_kernel_flag.Isogeny (etale_isogeny)
open AlgebraicGeometry CategoryTheory MonObj InfinitesimalIndices IsogenyChain
open Submission.Lib.PointedAlbanese Submission.Lib.HeckeChartTrace
open scoped CategoryTheory.Obj BigOperators
universe u
noncomputable section
attribute [local instance] AbelianScheme.commutative primeLocalRing_dvr
section Composition
variable {S : Scheme.{u}} (A : ℕ → AbelianScheme S) (f : ∀ i, (A i).group ⟶ (A (i+1)).group)
/-- Composite of the first m morphisms in an isogeny chain. -/
def chainMap : (m : ℕ) → (A 0).group ⟶ (A m).group
  | 0 => 𝟙 _
  | m+1 => chainMap m ≫ f m
private theorem points_chainMap (T : Over S) (m : ℕ) :
    IsMonHom.monoidHom (chainMap A f m).hom.hom T =
    composite (fun i ↦ IsMonHom.monoidHom (f i).hom.hom T) m := by
  induction m with
  | zero => exact MonoidHom.ext fun x ↦ Category.comp_id x
  | succ m ih =>
    rw [composite, ← ih]
    exact MonoidHom.ext fun x ↦ (Category.assoc x _ _).symm
end Composition
private theorem jets_chainMap {R : Type u} [CommRing R] [IsLocalRing R]
    (J : ℕ → AbelianScheme (Spec (.of R))) (u : ∀ i, (J i).group ⟶ (J (i+1)).group) (m : ℕ) :
    mapJets R (chainMap J u m).hom.hom = composite (fun i ↦ mapJets R (u i).hom.hom) m := by
  induction m with
  | zero => exact MonoidHom.ext fun x ↦ Subtype.ext (Category.comp_id x.val)
  | succ m ih =>
    exact (mapJets_comp (M := R) (chainMap J u m).hom.hom (u m).hom.hom).trans
      (congrArg ((mapJets R (u m).hom.hom).comp ·) ih)
section Points
variable {K F : Type u} [Field K] [Field F] [Algebra K F]
  {A B : Over (Spec (.of K))} [GrpObj A] [GrpObj B] (f : A ⟶ B) [IsMonHom f]
  [AlgebraicGeometry.IsFinite f.left] [Flat f.left] [Surjective f.left]
/-- A finite flat isogeny has finite kernel on points over every field. -/
theorem finite_test_kernel : Finite (testGroupMap f F).ker := by
  obtain ⟨H⟩ := exists_fiberPresentation f 1
  have := H.finite
  exact Finite.of_equiv (H.ring →ₐ[K] F) (kernelPoint H F)
theorem finite_rational_kernel : Finite (rationalMap f).ker := by
  let F := AlgebraicClosure K
  have : Finite (testGroupMap f F).ker := finite_test_kernel f
  have : Finite (geometricMap f F).ker := Finite.of_equiv _ (geometricTestKernel f (L := F)).symm.toEquiv
  let j (x : (rationalMap f).ker) : (geometricMap f F).ker := ⟨extend F x.val, by
    change (extensionMap _ _ ≫ x.val) ≫ f = 1
    rw [Category.assoc, show x.val ≫ f = 1 from x.prop, comp_one]⟩
  exact Finite.of_injective j (fun _ _ e ↦ Subtype.ext (extend_injective F (congrArg Subtype.val e)))
end Points
/-- A marking of one integral model by the fixed rational abelian variety. -/
abbrev modelIso {R : Type u} [CommRing R] (K : Type u) [Field K] [Algebra R K]
    (J : AbelianScheme (Spec (.of R))) (A : AbelianScheme (Spec (.of K))) :=
  (generic K).mapGrp.obj J.group ≅ A.group
variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
  (A : ℕ → AbelianScheme (Spec (.of ℚ)))
  (u : ∀ i, (A i).group ⟶ (A (i+1)).group)
  [∀ i, AlgebraicGeometry.IsFinite (u i).hom.hom.left] [∀ i, Surjective (u i).hom.hom.left]
  (J : ℕ → AbelianScheme (Spec (.of (primeLocalRing ℓ))))
  (e : ∀ i, modelIso ℚ (J i) (A i))
  (v : ∀ i, IntegralIsogeny (A i) (A (i+1)) (u i) (J i) (J (i+1)) (e i) (e (i+1)))
local notation "Ω" => AlgebraicClosure ℚ
set_option backward.isDefEq.respectTransparency false in
/-- An isogeny chain with constant or cyclotomic kernel on each layer has global index
bounded by its global kernel when the bad-prime comparison absorbs the integral tangent index. -/
theorem index_of_marked_chain (m : ℕ) (hg : GoodAway (A 0) p)
    (hc : ∀ i < m, ∃ χ : (geometricMap (u i).hom.hom Ω).ker ≃* rootsOfUnity ℓ Ω,
      (∀ (g : Gal(Ω/ℚ)) z, onKernel (u i).hom.hom g z = z) ∨ IsCyclotomic (u i).hom.hom χ)
    (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (F : Type) [Field F] [CharZero F] [Algebra V F] [IsFractionRing V F]
    (hπ : Irreducible (p : V)) [hlocal : (testGroupMap (chainMap A u m).hom.hom F).range.FiniteIndex]
    (c : ℕ) (hpos : 0 < c)
    (hdet : (mapJets (primeLocalRing ℓ) (chainMap J (fun i ↦ (v i).map) m).hom.hom).range.index ∣ c)
    (hbad : c * (testGroupMap (chainMap A u m).hom.hom F).range.index ≤
      Nat.card (testGroupMap (chainMap A u m).hom.hom F).ker) :
    (rationalMap (chainMap A u m).hom.hom).range.FiniteIndex ∧
      (rationalMap (chainMap A u m).hom.hom).range.index ≤ Nat.card (rationalMap (chainMap A u m).hom.hom).ker := by
  classical
  let a i := rationalMap (u i).hom.hom
  let b i := testGroupMap (u i).hom.hom F
  let t i := mapJets (primeLocalRing ℓ) (v i).map.hom.hom
  let w (i : ℕ) : ℕ := if Etale (v i).map.hom.hom.left then 1 else ℓ
  have hqmap := points_chainMap A u (Over.mk (𝟙 _)) m
  have hb := points_chainMap A u (test ℚ F) m
  change rationalMap _ = composite a m at hqmap
  change testGroupMap _ F = composite b m at hb
  have eta (i : ℕ) := etale_isogeny (A i) (A (i+1)) (u i)
  have haFinite (i : ℕ) : Finite (a i).ker := finite_rational_kernel (u i).hom.hom
  have hbFinite (i : ℕ) : Finite (b i).ker := finite_test_kernel (u i).hom.hom
  have : (composite b m).range.FiniteIndex := hb ▸ hlocal
  have good (i : ℕ) : GoodAway (A i) p := by
    induction i with
    | zero => exact hg
    | succ i ih => exact ih.quotient (A i) (A (i+1)) (u i)
  have layer (i : ℕ) (hi : i < m) : (a i).range.FiniteIndex ∧
      (((a i).range.index : ℚ) / Nat.card (a i).ker ≤ w i * (((b i).range.index : ℚ) / Nat.card (b i).ker)) := by
    have := finite_index_of_composite b hbFinite m hi
    obtain ⟨χ,ht⟩ := hc i hi
    exact layer_ratio (A i) (A (i+1)) (u i) χ (v i).model (good i) ht V F hπ
  have hinj (i : ℕ) : Function.Injective (t i) := by
    have := (v i).finite
    have := (v i).surjective
    exact integral_tangent_injective (J i) (J (i+1)) (v i).map.hom.hom
  have hw (i : ℕ) : w i ∣ (t i).range.index := by
    dsimp only [w]
    split_ifs with he
    · exact one_dvd _
    · have := (v i).finite
      have := (v i).surjective
      exact prime_dvd_isogeny_tangent_index ℓ (J i) (J (i+1)) (v i).map.hom.hom he
  have ht := jets_chainMap J (fun i ↦ (v i).map) m
  rw [ht, index_product t hinj] at hdet
  have wt : (∏ i ∈ Finset.range m, w i) ∣ c := (Finset.prod_dvd_prod_of_dvd w (fun i ↦ (t i).range.index) (fun i _ ↦ hw i)).trans hdet
  rw [hqmap]
  refine ⟨finite_index_upto a m (fun i hi ↦ (layer i hi).1), ?_⟩
  apply index_le_kernel a b haFinite hbFinite w m (fun i hi ↦ (layer i hi).2)
  rw [← hb]
  exact (Nat.mul_le_mul_right _ (Nat.le_of_dvd hpos wt)).trans hbad
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
