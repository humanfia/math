import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.PicardExcision
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.ComponentClosure
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.PicardExcision
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Polynomial
open Submission.Lib.CurvePicard Picard
open Submission.Lib.PrimeChartCompactification.ProjectiveLine
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open LevelCrossings
noncomputable section
universe u
variable {X Y Z : Scheme.{u}}
/-- Maps from reduced schemes lift through closed immersions when the range
is contained in their underlying closed set. -/
theorem lift_closed (b : Y ⟶ X) [IsClosedImmersion b] (j : Z ⟶ X) [IsReduced Z]
    (h : Set.range j ⊆ Set.range b) : ∃ v : Z ⟶ Y, v ≫ b = j := by
  let f := pullback.snd b j
  have : Surjective f := ⟨fun z ↦ by
    obtain ⟨y,hy⟩ := h ⟨z,rfl⟩
    obtain ⟨w,_,hw⟩ := Scheme.Pullback.exists_preimage_pullback y z hy
    exact ⟨w,hw⟩⟩
  have : IsClosedImmersion f := inferInstanceAs (IsClosedImmersion (pullback.snd b j))
  have := isIso_of_isClosedImmersion_of_surjective f
  exact ⟨inv f ≫ pullback.fst b j,by rw [Category.assoc,pullback.condition,IsIso.inv_hom_id_assoc]⟩
/-- Any integral chart in a union of two closed branches lifts to one branch. -/
theorem lift_to_branch {B : Bool → Scheme.{u}} (b : ∀ s, B s ⟶ X) [∀ s, IsClosedImmersion (b s)]
    (cover : ∀ x : X, ∃ s, x ∈ Set.range (b s))
    (j : Z ⟶ X) [IsIntegral Z] : ∃ s, ∃ v : Z ⟶ B s, v ≫ b s = j := by
  have hj : IsPreirreducible (Set.range j) := by
    simpa only [Set.image_univ] using
      PreirreducibleSpace.isPreirreducible_univ.image j j.continuous.continuousOn
  have sub : Set.range j ⊆ Set.range (b false) ∪ Set.range (b true) := by
    intro x _
    obtain ⟨s,h⟩ := cover x
    cases s
    · exact Or.inl h
    · exact Or.inr h
  rcases (isPreirreducible_iff_isClosed_union_isClosed.mp hj) _ _
      (b false).isClosedMap.isClosed_range (b true).isClosedMap.isClosed_range sub with h | h
  · exact ⟨false,lift_closed _ _ h⟩
  · exact ⟨true,lift_closed _ _ h⟩
/-- Every unit on a polynomial chart over a reduced ring extends as a
scalar unit over the entire branch. -/
theorem polynomial_units_extend {A : Type u} [CommRing A] [_root_.IsReduced A] {X : Scheme.{u}}
    (u : X ⟶ Spec (.of A)) (f : Spec (.of A[X]) ⟶ X) [IsOpenImmersion f]
    (fac : f ≫ u = Spec.algebraMap A A[X]) (U : X.Opens) (hU : (U : Set _) = Set.range f) :
    Function.Surjective (unitRes (le_top : U ≤ ⊤)) := by
  have eq : U = f ''ᵁ ⊤ := SetLike.ext' (hU.trans Set.image_univ.symm)
  subst U
  let v := (Scheme.ΓSpecIso (.of A)).inv ≫ u.appTop
  let E := (f.appIso ⊤) ≪≫ Scheme.ΓSpecIso (.of A[X])
  let r := X.presheaf.map (homOfLE (le_top : f ''ᵁ ⊤ ≤ ⊤)).op
  have hr : r ≫ (f.appIso ⊤).hom = f.appTop := by
    rw [f.appIso_hom', Scheme.Hom.map_appLE]
    exact f.app_eq_appLE.symm
  have hscalar : v ≫ r ≫ E.hom = CommRingCat.ofHom (C : A →+* A[X]) := by
    dsimp only [v,E,Iso.trans_hom]
    rw [← Category.assoc r,hr,Category.assoc,← Category.assoc u.appTop,← Scheme.Hom.comp_appTop]
    rw [fac, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    rfl
  intro a
  let P : A[X] := E.hom a.val
  have hP : IsUnit P := a.isUnit.map E.hom.hom
  let s := P.coeff 0
  have hs : IsUnit s := (Polynomial.isUnit_iff_coeff_isUnit_isNilpotent.mp hP).1
  have hsa : C s = P := (eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos fun h ↦
    not_isUnit_of_natDegree_pos_of_isReduced P h hP)).symm
  refine ⟨Units.map v.hom.toMonoidHom hs.unit,Units.ext ((ConcreteCategory.bijective_of_isIso E.hom).injective ?_)⟩
  exact (show (v ≫ r ≫ E.hom) hs.unit.val = _ from
    (congrArg (fun m : CommRingCat.of A ⟶ CommRingCat.of A[X] ↦ m hs.unit.val) hscalar).trans (by change C hs.unit.val = _; rw [hs.unit_spec]; exact hsa))
/-- On either projective component the units on the finite chart extend over the cusp. -/
theorem line_units (k : Type u) [Field k]
    (U : (projectiveLine k).left.Opens) (hU : (U : Set _) = Set.range (lineInclusion k).left) :
    Function.Surjective (unitRes (le_top : U ≤ ⊤)) := by
  have : IsOpenImmersion (affineChart k) := openImmersion_affineChart k
  exact polynomial_units_extend (structureMap k) (affineChart k) (affineChart_structureMap k) U hU
section Modular
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Algebra (ZMod p) k]
/-- Against a balanced class on the complete level fiber, restriction to
the marked finite-j chart detects equality at all residue characteristics. -/
theorem modular_chart_injective (L : Picard.Group (fiber p k).left)
    (hbal : ∀ v : projectiveLine k ⟶ fiber p k, pull v.left L = 1)
    (hU : pull (chartOpen p k 0).ι L = 1) : L = 1 := by
  let U := chartOpen p k 0
  obtain ⟨_,_,_,_,_,b,_,_,closed,hpre,cover⟩ := projective_lines_at_level p k
  let T := {x : (fiber p k).left // x ∉ U}
  have pick (t : T) : ∃ (V : (fiber p k).left.Opens) (s : Bool) (v : V.toScheme ⟶ (projectiveLine k).left),
      t.val ∈ V ∧ (∀ y ∈ V, y ∉ U → y=t.val) ∧ v ≫ (b s).left = V.ι := by
    obtain ⟨Y,j,_,hj,hr,hI,_,unique⟩ := cusp_neighborhoods p k t.val t.prop
    have : IsIntegral j.opensRange.toScheme := IsIntegral.of_isIso j.isoOpensRange.hom
    obtain ⟨s,v,hv⟩ := lift_to_branch (fun s ↦ (b s).left) cover j.opensRange.ι
    exact ⟨j.opensRange,s,v,hr,unique,hv⟩
  choose V s v hV hu hv using pick
  let N : Neighborhoods U (fun t : T ↦ (b (s t)).left) :=
    { V := V, lift := v, fac := hv, cover := fun x hx ↦ ⟨⟨x,hx⟩,hV _⟩
      unique := fun t t' x hx h h' ↦ Subtype.ext ((hu t x h hx).symm.trans (hu t' x h' hx)) }
  exact eq_one N (fun t ↦ line_units k _ (Set.ext (fun x ↦ hpre (s t) x))) L hU (fun t ↦ hbal _)
end Modular
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.PicardExcision
