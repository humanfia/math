module

public import Mathlib
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology4
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.Faces
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.SimplexCoordinates
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.CubicalFaces
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.CubicalBoundary
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.Representatives

/-! # The first homology group above a constant skeleton

An n-simplex with constant boundary gives a based cube. For an (n+1)-simplex
whose codimension-two faces are constant, the signed sum of these cubes vanishes.
This gives a surjection on homology directly on the connected singular subcomplex.
-/

namespace Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere

open CategoryTheory Limits Opposite SSet
open scoped Simplicial
open Submission.Obl.Hurewicz__finiteFirstGroupThroughSix
open HigherHurewicz.SimplexGeometry SecondHurewicz.SimplyConnected
open Mathoverflow1973 FirstHurewicz

noncomputable section

variable {X : Type} [TopologicalSpace X] (x : X)

public abbrev sing := TopCat.toSSet.obj (TopCat.of X)
public abbrev vertex := (TopCat.toSSetObj₀Equiv (X := TopCat.of X)).symm x
public abbrev base (k : ℕ) := (sing (X := X)).map ((⦋k⦌).const ⦋0⦌ 0).op (vertex x)

variable (K : (sing (X := X)).Subcomplex)

private def asSimplex {m : ℕ} (s : K.toSSet _⦋m⦌) : SingularSimplex X m :=
  (simplexIndexEquiv X m).symm s.val

private lemma asSimplex_face {m : ℕ} (s : K.toSSet _⦋m+1⦌) (i : Fin (m+2)) :
    asSimplex K (K.toSSet.δ i s) = (asSimplex K s).comp (simplexFace m i) := by
  apply (simplexIndexEquiv X m).injective
  change simplexIndexEquiv X m ((simplexIndexEquiv X m).symm _) = simplexIndex X m _
  rw [Equiv.apply_symm_apply, ← simplexIndex_face]
  exact congrArg ((sing (X := X)).δ i) ((simplexIndexEquiv X (m+1)).apply_symm_apply s.val).symm

variable {k : ℕ} (hK : ∀ s : K.toSSet _⦋k⦌, s.val = base x k)
include hK

private def asBased (s : K.toSSet _⦋k+1⦌) : BasedSimplex (k+1) x :=
  ⟨asSimplex K s, by
    intro p hp
    obtain ⟨i, t, h⟩ := simplexBoundary_exists_face k ⟨p, hp⟩
    have ht : simplexFace k i t = p := congrArg Subtype.val h
    rw [← ht]
    change ((asSimplex K s).comp (simplexFace k i)) t = x
    rw [← asSimplex_face]
    change (simplexIndexEquiv X k).symm _ t = x
    rw [hK (K.toSSet.δ i s)]
    rfl⟩

private def asBasedBoundary (s : K.toSSet _⦋k+2⦌) : BasedSimplexBoundary (k+2) x :=
  BasedSimplexBoundary.ofFaces (asSimplex K s) fun i ↦ by
    rw [← asSimplex_face]
    exact (asBased x K hK (K.toSSet.δ i s)).property

omit hK in
private theorem class_boundary (n : ℕ) (hK : ∀ s : K.toSSet _⦋n+1⦌, s.val = base x (n+1))
    (s : K.toSSet _⦋n+3⦌) :
    ∑ i : Fin (n+4), (-1 : ℤ)^i.val •
      basedSimplexClass (asBased x K hK (K.toSSet.δ i s)) = 0 := by
  have hf (i : Fin (n+4)) :
      basedSimplexBoundaryFace (asBasedBoundary x K hK s) i =
        asBased x K hK (K.toSSet.δ i s) :=
    Subtype.ext (asSimplex_face K s i).symm
  simpa only [hf] using basedSimplexBoundary_signed_relation (asBasedBoundary x K hK s)

private theorem asBased_surjective
    (hfull : ∀ p : (sing (X := X)).PtSimplex (k+1) (vertex x),
      SSet.yonedaEquiv p.map ∈ K.obj _) : Function.Surjective (asBased x K hK) := by
  intro a
  let idx := simplexIndex X (k+1) a.val
  let p : (sing (X := X)).PtSimplex (k+1) (vertex x) := {
    map := SSet.yonedaEquiv.symm idx
    comm := by
      apply SSet.boundary.hom_ext
      intro i
      rw [SSet.boundary.ι_ι_assoc, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
        simplexIndex_face, basedSimplex_face]
      apply SSet.yonedaEquiv.injective
      simp only [Equiv.apply_symm_apply]
      rfl }
  have hi : SSet.yonedaEquiv p.map = idx := Equiv.apply_symm_apply ..
  refine ⟨⟨idx, hi ▸ hfull p⟩, Subtype.ext ?_⟩
  exact (simplexIndexEquiv X (k+1)).symm_apply_apply a.val

omit hK in
/-- An alternating face relation gives a homology functional. If all faces in the preceding
degree agree, subtracting one fixed simplex gives cycles realizing every value of the
functional up to translation. -/
private theorem surjective_of_signed_faces (S : SSet.{0}) (n : ℕ)
    [Subsingleton (S _⦋n⦌)] {A : Type} [AddCommGroup A]
    (value : S _⦋n+1⦌ → A) (onto : Function.Surjective value)
    (rel : ∀ t : S _⦋n+2⦌, ∑ i : Fin (n+3), (-1 : ℤ)^i.val • value (S.δ i t) = 0) :
    ∃ f : (S.homology (ModuleCat.of ℤ ℤ) (n+1) : ModuleCat ℤ) →ₗ[ℤ] A, Function.Surjective f := by
  let R := ModuleCat.of ℤ ℤ
  let C := S.chainComplex R
  let v (s : S _⦋n+1⦌) : R ⟶ ModuleCat.of ℤ A :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ A (value s))
  let F : C.X (n+1) ⟶ ModuleCat.of ℤ A := Sigma.desc v
  have hF (s : S _⦋n+1⦌) : S.ιChainComplex s ≫ F = v s := Sigma.ι_comp_desc _ s
  have hd : C.d (n+2) (n+1) ≫ F = 0 := by
    apply SSet.chainComplex_hom_ext
    intro t
    dsimp only [C]
    simp only [← Category.assoc, S.ιChainComplex_d R, Preadditive.sum_comp,
      Preadditive.zsmul_comp, hF, Limits.comp_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    let ev : (R ⟶ ModuleCat.of ℤ A) →+ A := ⟨⟨fun f ↦ f 1, rfl⟩, fun _ _ ↦ rfl⟩
    change ev (∑ i, (-1 : ℤ)^i.val • v (S.δ i t)) = 0
    rw [map_sum]
    simp_rw [map_zsmul]
    change ∑ i : Fin (n+3), (-1 : ℤ)^i.val • ((1 : ℤ) • value (S.δ i t)) = 0
    simpa only [one_smul] using rel t
  let f := PeriodTorusHigherHomology.homologyDesc C (n+1)
    (F.hom.comp (SingularMayerVietoris.ModuleHomology.Cycle C (n+1)).subtype)
    (fun b ↦ CategoryTheory.congr_fun hd b)
  refine ⟨f, fun a ↦ ?_⟩
  obtain ⟨s, hs⟩ := onto a
  obtain ⟨u, hu⟩ := onto 0
  let gen (t : S _⦋n+1⦌) := (S.ιChainComplex (R := R) t) 1
  have hgen (t : S _⦋n+1⦌) : F (gen t) = value t := by
    exact (CategoryTheory.congr_fun (hF t) 1).trans (one_smul ℤ _)
  have hz : (C.d (n+1) n) (gen s - gen u) = 0 := by
    rw [map_sub, sub_eq_zero]
    have eq : S.ιChainComplex s ≫ C.d (n+1) n = S.ιChainComplex u ≫ C.d (n+1) n := by
      dsimp only [C]
      simp only [S.ιChainComplex_d R]
      exact Finset.sum_congr rfl fun i _ ↦ congrArg (fun w ↦ (-1 : ℤ)^i.val • S.ιChainComplex w)
        (Subsingleton.elim _ _)
    exact CategoryTheory.congr_fun eq 1
  let c := SingularMayerVietoris.ModuleHomology.mkCycle C (n+1) (gen s - gen u) hz
  refine ⟨SingularMayerVietoris.ModuleHomology.cycleClass C (n+1) c, ?_⟩
  refine (PeriodTorusHigherHomology.homologyDesc_cycleClass C (n+1)
    (F.hom.comp (SingularMayerVietoris.ModuleHomology.Cycle C (n+1)).subtype)
    (fun b ↦ CategoryTheory.congr_fun hd b) c).trans ?_
  change F (gen s - gen u) = a
  rw [map_sub, hgen, hgen, hs, hu, sub_zero]

omit hK in
/-- In a singular subcomplex with constant (n+1)-simplices which contains every based
(n+2)-simplex, cubical homotopy in degree n+2 is a quotient of integral homology. -/
public theorem subcomplexHomology_surjects_pi (n : ℕ)
    (hconst : ∀ s : K.toSSet _⦋n+1⦌, s.val = base x (n+1))
    (hfull : ∀ p : (sing (X := X)).PtSimplex (n+2) (vertex x), SSet.yonedaEquiv p.map ∈ K.obj _) :
    ∃ f : (K.toSSet.homology (ModuleCat.of ℤ ℤ) (n+2) : ModuleCat ℤ) →ₗ[ℤ] Additive (HomotopyGroup.Pi (n+2) X x),
      Function.Surjective f := by
  let : Subsingleton (K.toSSet _⦋n+1⦌) := ⟨fun a b ↦ Subtype.ext ((hconst a).trans (hconst b).symm)⟩
  exact surjective_of_signed_faces K.toSSet (n+1) _
    ((basedSimplexClass_surjective (n+1) x).comp (asBased_surjective x K hconst hfull))
    (class_boundary x K n hconst)

end
end Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere
