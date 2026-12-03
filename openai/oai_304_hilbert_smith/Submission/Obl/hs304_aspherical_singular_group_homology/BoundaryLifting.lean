import Submission.Obl.hs304_aspherical_singular_group_homology.SingularSimplex
import Submission.Obl.hs304_aspherical_singular_group_homology.BoundaryExtension

/-! Boundary lifting for the singular edge-class map. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_aspherical_singular_group_homology

open CategoryTheory Convexity Opposite
open scoped Simplicial

/-- The continuous simplex supplied on one face of a simplicial boundary. -/
def boundarySimplex {X : TopCat.{0}} {m : ℕ}
    (a : (SSet.boundary (m + 1) : SSet.{0}) ⟶ TopCat.toSSet.obj X)
    (i : Fin (m + 2)) : C(StdSimplex ℝ (Fin (m + 1)), X) :=
  evaluateSingularSimplex (SSet.boundary.ι i ≫ a)

@[simp] theorem singularSimplexMap_boundarySimplex {X : TopCat.{0}} {m : ℕ}
    (a : (SSet.boundary (m + 1) : SSet.{0}) ⟶ TopCat.toSSet.obj X)
    (i : Fin (m + 2)) :
    singularSimplexMap (boundarySimplex a i) = SSet.boundary.ι i ≫ a := by
  exact singularSimplexMap_evaluate _

/-- The simplicial identities imply compatibility of the continuous faces. -/
theorem boundarySimplex_compatible {X : TopCat.{0}} {n : ℕ}
    (a : (SSet.boundary (n + 2) : SSet.{0}) ⟶ TopCat.toSSet.obj X) :
    SimplexFacesCompatible n (boundarySimplex a) := by
  intro i j hij
  have hι : SSet.stdSimplex.δ i ≫ SSet.boundary.ι j.succ =
      SSet.stdSimplex.δ j ≫ SSet.boundary.ι i.castSucc := by
    apply (cancel_mono (SSet.boundary (n + 2)).ι).1
    simp only [Category.assoc, SSet.boundary.ι_ι]
    exact SSet.stdSimplex.δ_comp_δ hij
  apply singularSimplexMap_injective
  rw [← singularSimplexMap_face, ← singularSimplexMap_face]
  simp only [singularSimplexMap_boundarySimplex]
  rw [← Category.assoc, ← Category.assoc, hι]

/-- Asphericity supplies all boundary lifts in dimensions at least three. -/
theorem singularNerve_boundary_lifting_high (X : TopCat.{0}) [PathConnectedSpace X]
    (x : X) (hπ : ∀ i : ℕ, Subsingleton (HomotopyGroup.Pi (i + 2) X x)) (n : ℕ) :
    HasLiftingProperty (SSet.boundary (n + 3)).ι (singularNerve X) := by
  constructor
  intro a b sq
  obtain ⟨σ, hσ⟩ := exists_higher_simplex_filler x hπ n
    (boundarySimplex a) (boundarySimplex_compatible a)
  let l := singularSimplexMap σ
  have hl : (SSet.boundary (n + 3)).ι ≫ l = a := by
    apply SSet.boundary.hom_ext
    intro i
    rw [← Category.assoc, SSet.boundary.ι_ι]
    change SSet.stdSimplex.δ i ≫ singularSimplexMap σ = SSet.boundary.ι i ≫ a
    rw [singularSimplexMap_face, hσ i, singularSimplexMap_boundarySimplex]
  have hr : l ≫ singularNerve X = b := by
    apply nerve_map_ext_of_boundary (by omega)
    rw [← Category.assoc, hl]
    exact sq.w
  exact CommSq.HasLift.mk' { l := l, fac_left := hl, fac_right := hr }

/-- Vertices lift without hypotheses on the topological space. -/
theorem singularNerve_boundary_lifting_zero (X : TopCat.{0}) :
    HasLiftingProperty (SSet.boundary 0).ι (singularNerve X) := by
  constructor
  intro a b sq
  let t := SSet.yonedaEquiv b
  let σ : C(StdSimplex ℝ (Fin 1), X) := ContinuousMap.const _ (t.obj 0).as
  let l := singularSimplexMap σ
  have hl : (SSet.boundary 0).ι ≫ l = a := SSet.boundary.hom_ext₀
  have hr : l ≫ singularNerve X = b := by
    apply SSet.yonedaEquiv.injective
    rw [yoneda_singularNerve]
    change simplexNerve σ = t
    apply ComposableArrows.ext₀
    rfl
  exact CommSq.HasLift.mk' { l := l, fac_left := hl, fac_right := hr }

/-- A fundamental groupoid arrow lifts by choosing a representative path. -/
theorem singularNerve_boundary_lifting_one (X : TopCat.{0}) :
    HasLiftingProperty (SSet.boundary 1).ι (singularNerve X) := by
  constructor
  intro a b sq
  let t := SSet.yonedaEquiv b
  let p : Path (t.obj 0).as (t.obj 1).as := Quotient.out t.hom
  have hp : Path.Homotopic.Quotient.mk p = t.hom := Quotient.out_eq _
  let l := singularSimplexMap (pathSimplexMap p)
  have hr : l ≫ singularNerve X = b := by
    apply SSet.yonedaEquiv.injective
    rw [yoneda_singularNerve, simplexNerve_pathSimplexMap, hp]
    exact ComposableArrows.mk₁_hom t
  have hl : (SSet.boundary 1).ι ≫ l = a := by
    apply SSet.boundary.hom_ext
    intro i
    apply singularNerve_zero_injective
    simpa only [Category.assoc, hr] using
      congrArg (fun k : (SSet.boundary 1 : SSet) ⟶ nerve (FundamentalGroupoid X) =>
        SSet.boundary.ι i ≫ k) sq.w.symm
  exact CommSq.HasLift.mk' { l := l, fac_left := hl, fac_right := hr }

/-- The compatibility relation on fundamental groupoid arrows fills triangles. -/
theorem singularNerve_boundary_lifting_two (X : TopCat.{0}) :
    HasLiftingProperty (SSet.boundary 2).ι (singularNerve X) := by
  constructor
  intro a b sq
  let t := SSet.yonedaEquiv b
  let τ := boundarySimplex a
  have hN (i : Fin 3) : simplexNerve (τ i) = (nerve (FundamentalGroupoid X)).δ i t := by
    have hm : singularSimplexMap (τ i) ≫ singularNerve X = SSet.stdSimplex.δ i ≫ b := by
      rw [singularSimplexMap_boundarySimplex, Category.assoc, sq.w,
        ← Category.assoc, SSet.boundary.ι_ι]
    have he := congrArg SSet.yonedaEquiv hm
    rw [yoneda_singularNerve, SSet.stdSimplex.yonedaEquiv_δ_comp] at he
    exact he
  let p : Path (t.obj 0).as (t.obj 1).as := pathOfSimplexNerveEq (τ 2) _ (hN 2)
  let q : Path (t.obj 1).as (t.obj 2).as := pathOfSimplexNerveEq (τ 0) _ (hN 0)
  let r : Path (t.obj 0).as (t.obj 2).as := pathOfSimplexNerveEq (τ 1) _ (hN 1)
  have hp : Path.Homotopic.Quotient.mk p = t.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)) :=
    pathOfSimplexNerveEq_class (τ 2) _ (hN 2)
  have hq : Path.Homotopic.Quotient.mk q = t.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide)) :=
    pathOfSimplexNerveEq_class (τ 0) _ (hN 0)
  have hr : Path.Homotopic.Quotient.mk r = t.map (homOfLE (show (0 : Fin 3) ≤ 2 by decide)) :=
    pathOfSimplexNerveEq_class (τ 1) _ (hN 1)
  have hpaths : (p.trans q).Homotopic r := by
    apply (Path.Homotopic.Quotient.eq (p := p.trans q) (q := r)).1
    change (Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk q) =
      Path.Homotopic.Quotient.mk r
    rw [hp, hq, hr]
    exact (t.map_comp (homOfLE (show (0 : Fin 3) ≤ 1 by decide))
      (homOfLE (show (1 : Fin 3) ≤ 2 by decide))).symm
  obtain ⟨σ, hσ0, hσ1, hσ2⟩ := exists_triangle_of_path_homotopy p q r hpaths
  have hσ (i : Fin 3) : σ.comp (simplexFaceMap 1 i) = τ i := by
    fin_cases i
    · exact hσ0.trans (pathSimplexMap_pathOfSimplexNerveEq (τ 0) _ (hN 0))
    · exact hσ1.trans (pathSimplexMap_pathOfSimplexNerveEq (τ 1) _ (hN 1))
    · exact hσ2.trans (pathSimplexMap_pathOfSimplexNerveEq (τ 2) _ (hN 2))
  let l := singularSimplexMap σ
  have hl : (SSet.boundary 2).ι ≫ l = a := by
    apply SSet.boundary.hom_ext
    intro i
    rw [← Category.assoc, SSet.boundary.ι_ι]
    change SSet.stdSimplex.δ i ≫ singularSimplexMap σ = SSet.boundary.ι i ≫ a
    rw [singularSimplexMap_face, hσ i, singularSimplexMap_boundarySimplex]
  have hlr : l ≫ singularNerve X = b := by
    apply nerve_map_ext_of_boundary (by decide)
    rw [← Category.assoc, hl]
    exact sq.w
  exact CommSq.HasLift.mk' { l := l, fac_left := hl, fac_right := hlr }

/-- Every boundary lifts when the higher homotopy groups of the path connected
space vanish. -/
theorem singularNerve_boundary_lifting (X : TopCat.{0}) [PathConnectedSpace X]
    (x : X) (hπ : ∀ i : ℕ, Subsingleton (HomotopyGroup.Pi (i + 2) X x)) (n : ℕ) :
    HasLiftingProperty (SSet.boundary n).ι (singularNerve X) := by
  obtain _ | _ | _ | n := n
  · exact singularNerve_boundary_lifting_zero X
  · exact singularNerve_boundary_lifting_one X
  · exact singularNerve_boundary_lifting_two X
  · exact singularNerve_boundary_lifting_high X x hπ n

end Submission.Obl.hs304_aspherical_singular_group_homology
