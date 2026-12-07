import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ModelConjugacy
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
open Submission.Obl.Mazur__isogeny_chain_of_geometric_kernel_flag.Isogeny (etale_isogeny)
open AlgebraicGeometry CategoryTheory MonObj InfinitesimalIndices
open Submission.Lib.PointedAlbanese Submission.Lib.PrimaryHeckeDescent Submission.Lib.PrimeEisensteinQuotient
open scoped CategoryTheory.Obj
noncomputable section
attribute [local instance] AbelianScheme.commutative primeLocalRing_dvr
/-- An actual sequence of abelian isogenies realizing the constant/cyclotomic flag;
its two endpoints are identified with the specified isogeny's source and target. -/
structure PrimeLayerChain {A B : AbelianScheme baseQ} (h : A.group ⟶ B.group) (ℓ : ℕ) where
  varieties : ℕ → AbelianScheme baseQ
  map : ∀ i, (varieties i).group ⟶ (varieties (i+1)).group
  finite : ∀ i, AlgebraicGeometry.IsFinite (map i).hom.hom.left
  onto : ∀ i, Surjective (map i).hom.hom.left
  length : ℕ
  first : (varieties 0).group ≅ A.group
  last : (varieties length).group ≅ B.group
  comm : chainMap varieties map length ≫ last.hom = first.hom ≫ h
  layers : ∀ i < length, ∃ χ : (geometricMap (map i).hom.hom (AlgebraicClosure ℚ)).ker ≃*
      rootsOfUnity ℓ (AlgebraicClosure ℚ),
    (∀ (g : Gal(AlgebraicClosure ℚ/ℚ)) z, onKernel (map i).hom.hom g z = z) ∨ IsCyclotomic (map i).hom.hom χ
private theorem goodAway_iso {A B : AbelianScheme baseQ} {p : ℕ} (e : A.group ≅ B.group)
    (h : GoodAway A p) : GoodAway B p := by
  have : IsIso e.hom.hom.hom.left := inferInstanceAs (IsIso (((Grp.forget _ ⋙ Over.forget _).mapIso e).hom))
  exact h.quotient A B e.hom
variable {p ℓ : ℕ} [Fact p.Prime] [hℓ : Fact ℓ.Prime] {M : Model p}
  (D : FieldFactor M) (P : PrimaryIsogeny D ℓ) (H : PrimeLayerChain P.h ℓ)
  {L : Type*} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
include H in
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Once the actual isogeny flag and toric reduction formula are supplied, the numerical
rank bound for the primary isogeny follows, including finite rational cokernel. All intermediate
good models, all unramified lifting conditions and all comparisons of their markings are internal. -/
theorem primary_index_of_toric_chain (hg : GoodAway D.A p) (hne : ℓ ≠ p)
    (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (F : Type) [Field F] [CharZero F] [Algebra V F] [IsFractionRing V F] (hπ : Irreducible (p : V))
    (d : ℕ) [SmoothOfRelativeDimension d D.A.group.X.hom] (hL : Module.finrank ℤ L = d)
    (c : M.T →+* Module.End ℤ L) (hk : ∀ t, D.character t = 0 → c t = 0)
    (hi : Function.Injective (c P.t))
    (hbad : (testGroupMap P.h.hom.hom F).range.index * (c P.t).range.cardQuot =
      Nat.card (testGroupMap P.h.hom.hom F).ker) :
    (rationalMap P.h.hom.hom).range.FiniteIndex ∧
      (rationalMap P.h.hom.hom).range.index ≤ Nat.card (rationalMap P.h.hom.hom).ker := by
  classical
  let R := primeLocalRing ℓ
  have := H.finite
  have := H.onto
  have := P.finite
  have := P.onto
  have := etale_isogeny D.A D.A P.h
  have := finite_test_kernel (F := F) P.h.hom.hom
  have hpos : 0 < (testGroupMap P.h.hom.hom F).range.index * (c P.t).range.cardQuot :=
    hbad ▸ Nat.card_pos
  have hf := points_index_kernel (chainMap H.varieties H.map H.length) P.h H.first H.last H.comm (test ℚ F)
  have hq := points_index_kernel (chainMap H.varieties H.map H.length) P.h H.first H.last H.comm (Over.mk (𝟙 baseQ))
  let f := (chainMap H.varieties H.map H.length).hom.hom
  change (testGroupMap f F).range.index = _ ∧ Nat.card (testGroupMap f F).ker = _ at hf
  change (rationalMap f).range.index = _ ∧ Nat.card (rationalMap f).ker = _ at hq
  have : (testGroupMap f F).range.FiniteIndex := ⟨hf.1.trans_ne (Nat.pos_of_mul_pos_right hpos).ne'⟩
  have good (i : ℕ) : GoodAway (H.varieties i) p := by
    induction i with
    | zero => exact goodAway_iso H.first.symm hg
    | succ i ih => exact ih.quotient _ _ (H.map i)
  let models (i : ℕ) : Σ J : AbelianScheme (Spec (.of R)), modelIso ℚ J (H.varieties i) :=
    Classical.choice (by obtain ⟨J,⟨e⟩⟩ := good i ℓ hne; exact ⟨⟨J,e⟩⟩)
  let J (i : ℕ) := (models i).1
  let e (i : ℕ) : modelIso ℚ (J i) (H.varieties i) := (models i).2
  let v (i : ℕ) := (exists_integralIsogeny _ _ (H.map i) (J i) (J (i+1)) (e i) (e (i+1))).some
  let e₀ : GoodFieldAction.ModelMark D (J 0) := e 0 ≪≫ H.first
  let eₘ : GoodFieldAction.ModelMark D (J H.length) := e H.length ≪≫ H.last
  have hd := dimension_of_mark (J 0) D.A e₀ d
  let u := chainMap J (fun i ↦ (v i).map) H.length
  have hu : (generic ℚ).mapGrp.map u ≫ eₘ.hom = e₀.hom ≫ P.h := by
    change _ ≫ (e H.length).hom ≫ H.last.hom = ((e 0).hom ≫ H.first.hom) ≫ P.h
    rw [← Category.assoc, show (generic ℚ).mapGrp.map u ≫ (e H.length).hom = _
      from chainMap_generic H.varieties H.map J e v H.length, Category.assoc, H.comm, Category.assoc]
  have hdet := index_dvd_of_primary_realization D P (J 0) (J H.length) e₀ eₘ u hu d hL c hk hi
  have hb : (c P.t).range.cardQuot * (testGroupMap f F).range.index ≤ Nat.card (testGroupMap f F).ker := by
    rw [hf.1, hf.2, Nat.mul_comm]
    exact hbad.le
  obtain ⟨fin,le⟩ := index_of_marked_chain H.varieties H.map J e v H.length (good 0) H.layers
    V F hπ _ (Nat.pos_of_mul_pos_left hpos) hdet hb
  exact ⟨⟨hq.1.symm.trans_ne fin.index_ne_zero⟩, hq.1.symm.trans_le (le.trans_eq hq.2)⟩
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
