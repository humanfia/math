import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ConstantGoodReduction
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.IsogenyLocalization
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
open Submission.Obl.Mazur__isogeny_chain_of_geometric_kernel_flag.Isogeny (etale_isogeny)
open AlgebraicGeometry CategoryTheory MonObj
open Submission.Lib.PointedAlbanese
open scoped CategoryTheory.Obj
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
variable {X Y : Over (Spec (.of ℚ))} [GrpObj X] [GrpObj Y] (h : X ⟶ Y) [IsMonHom h]
/-- Geometric points with the two equivalent parameter schemes give the same isogeny index. -/
theorem geometric_range_index (F : Type) [Field F] [CharZero F] :
    (geometricMap h F).range.index = (testGroupMap h F).range.index := by
  let e := geometricTest (K := ℚ) (L := F) Y
  have ep (x : pointDomain ℚ F ⟶ X) : e (geometricMap h F x) = testGroupMap h F (geometricTest X x) :=
    Over.OverMorphism.ext ((Category.assoc (𝟙 _) x.left h.left).symm)
  have he : (geometricMap h F).range.map e.toMonoidHom = (testGroupMap h F).range := by
    ext y
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨geometricTest X x, (ep x).symm⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨u,rfl⟩ := (geometricTest (K := ℚ) (L := F) X).surjective x
      exact ⟨geometricMap h F u, ⟨u,rfl⟩, ep u⟩
  exact ((geometricMap h F).range.index_map_equiv e).symm.trans (congrArg Subgroup.index he)
private theorem fixes_two_roots {K L : Type} [Field K] [Field L] [Algebra K L]
    (g : Gal(L/K)) (u : rootsOfUnity 2 L) : g • u.val = u.val := by
  apply Units.ext
  have hu : u.val.val ^ 2 = 1 := congrArg Units.val u.prop
  change g u.val.val = u.val.val
  rcases sq_eq_one_iff.mp hu with e | e <;> simp [e]
variable {ℓ : ℕ} [hp : Fact ℓ.Prime] (χ : (geometricMap h Ω).ker ≃* rootsOfUnity ℓ Ω)
omit hp in
include χ in
private theorem character_power (z : (geometricMap h Ω).ker) : z^ℓ = 1 := by
  apply χ.injective
  rw [map_pow, map_one]
  exact Subtype.ext (χ z).prop
variable [AlgebraicGeometry.IsFinite h.left] [Etale h.left] [Surjective h.left]
  (N : FiniteFlatModel h (primeLocalRing ℓ))
/-- For a constant-or-cyclotomic geometric layer, the étale integral model always gives
a constant character, and a non-étale model always gives a cyclotomic character. -/
theorem FiniteFlatModel.layer_characters
    (hc : (∀ (g : Gal(Ω/ℚ)) z, onKernel h g z = z) ∨ IsCyclotomic h χ) :
    (Etale N.isogeny.hom.hom.left → ∀ (g : Gal(Ω/ℚ)) z, onKernel h g z = z) ∧
    (¬Etale N.isogeny.hom.hom.left → IsCyclotomic h χ) := by
  have := primeLocalRing_dvr ℓ
  have cases := hp.out.eq_two_or_odd
  rcases cases with rfl | ho
  · rcases hc with hf | hy
    · exact ⟨fun _ ↦ hf, fun _ g z ↦ by rw [hf, fixes_two_roots]⟩
    · refine ⟨fun _ g z ↦ χ.injective (Subtype.ext ?_), fun _ ↦ hy⟩
      exact (hy g z).trans (fixes_two_roots g (χ z))
  · have hodd : 2 < ℓ := by have := hp.out.two_le; omega
    rcases hc with hf | hy
    · exact ⟨fun _ ↦ hf, fun hn ↦ (hn (N.etale_of_odd_constant ℓ hp.out hodd
        (maximalIdeal_primeLocalRing ℓ) (character_power h χ) hf)).elim⟩
    · exact ⟨fun he ↦ (N.ramified_at_odd_prime h hodd χ hy he).elim, fun _ ↦ hy⟩
variable (A B : AbelianScheme (Spec (.of ℚ))) (u : A.group ⟶ B.group)
  [AlgebraicGeometry.IsFinite u.hom.hom.left] [Surjective u.hom.hom.left]
  {p : ℕ} [hprime : Fact p.Prime] {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
  (e : (geometricMap u.hom.hom Ω).ker ≃* rootsOfUnity ℓ Ω)
  (M : FiniteFlatModel u.hom.hom (primeLocalRing ℓ))
/-- The local/global ratio costs one on an étale integral layer, and at most ℓ on
a non-étale layer. Both cases also give finite rational index. -/
theorem layer_ratio (hg : GoodAway A p)
    (hc : (∀ (g : Gal(Ω/ℚ)) z, onKernel u.hom.hom g z = z) ∨ IsCyclotomic u.hom.hom e)
    (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (F : Type) [Field F] [CharZero F] [Algebra V F] [IsFractionRing V F] (hπ : Irreducible (p : V))
    [(testGroupMap u.hom.hom F).range.FiniteIndex] :
    let k : ℕ := open Classical in if Etale M.isogeny.hom.hom.left then 1 else ℓ
    (rationalMap u.hom.hom).range.FiniteIndex ∧
      ((rationalMap u.hom.hom).range.index : ℚ) / Nat.card (rationalMap u.hom.hom).ker ≤
      k * ((testGroupMap u.hom.hom F).range.index / (Nat.card (testGroupMap u.hom.hom F).ker : ℚ)) := by
  classical
  have := etale_isogeny A B u
  have : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  obtain ⟨hconst,hcycl⟩ := M.layer_characters u.hom.hom e hc
  dsimp only
  split_ifs with hM
  · have : IsCyclic (geometricMap u.hom.hom Ω).ker := isCyclic_of_surjective e.symm e.symm.surjective
    have idx := geometric_range_index u.hom.hom F
    have : (geometricMap u.hom.hom F).range.FiniteIndex :=
      ⟨idx.trans_ne Subgroup.FiniteIndex.index_ne_zero⟩
    obtain ⟨hf, hle⟩ := constant_ratio_at_bad_prime A B u hg (character_power _ e) (hconst hM)
      (fun _ ↦ ⟨M,hM⟩) V F hπ
    rw [idx, Nat.card_congr (geometricTestKernel u.hom.hom (L := F)).toEquiv] at hle
    exact ⟨hf, by simpa using hle⟩
  · have hy := hcycl hM
    exact ⟨(single_prime_isogeny_index A B u e hy hprime.out hg).2.1,
      ratio_le_local_ratio A B u e hy hprime.out hg F V hπ⟩
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
