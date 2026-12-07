module

public import Submission.Obl.EilenbergMacLane__projectiveThreeSpaceToLoop.SimplexLifts
import all Submission.Obl.EilenbergMacLane__projectiveThreeSpaceToLoop.SimplexLifts
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1

namespace Submission.Obl.EilenbergMacLane__projectiveThreeSpaceToLoop
open Mathoverflow1973 FirstHurewicz CategoryTheory

noncomputable section

variable {E Y Z : Type} [TopologicalSpace E] [TopologicalSpace Y] [TopologicalSpace Z]

public abbrev integralMap (p : C(E,Y)) (n : ℕ) :=
  (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom p)) (ModuleCat.of ℤ ℤ) n).hom

public theorem integralMap_comp (i : C(E,Z)) (r : C(Z,Y)) (n : ℕ) :
    integralMap (r.comp i) n = (integralMap r n).comp (integralMap i n) :=
  PeriodTorusHigherHomology.singularHomologyMap_comp i r n

public theorem bijective_homotopyEquiv (e : ContinuousMap.HomotopyEquiv E Y) (n : ℕ) :
    Function.Bijective (integralMap e.toFun n) :=
  (PeriodTorusHigherHomology.homotopyEquivHomologyEquiv e n).bijective

variable {r : C(Z,Y)} {i : C(E,Z)} {n : ℕ}

private def liftChain (l : Level r i n) : Chains Z n ⟶ Chains E n :=
  ModuleCat.ofHom (chainLift Z n fun s ↦ simplexChain E n (l.lift s))

private theorem liftChain_simplex (l : Level r i n) (s : SingularSimplex Z n) :
    (liftChain l).hom (simplexChain Z n s) = simplexChain E n (l.lift s) :=
  chainLift_simplex ..

private theorem liftChain_fixed (l : Level r i n) :
    (singularChainMap i).f n ≫ liftChain l = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply chainMap_ext
  intro s
  change (liftChain l).hom (inducedChain i n (simplexChain E n s)) = simplexChain E n s
  rw [inducedChain_simplex,liftChain_simplex,l.fixed]

private theorem liftChain_projects (l : Level r i n) :
    liftChain l ≫ (singularChainMap (r.comp i)).f n = (singularChainMap r).f n := by
  apply ModuleCat.hom_ext
  apply chainMap_ext
  intro s
  change inducedChain _ n ((liftChain l).hom (simplexChain Z n s)) = inducedChain r n _
  rw [liftChain_simplex,inducedChain_simplex,inducedChain_simplex,l.projects]

private theorem liftChain_boundary {l : Level r i n} {l' : Level r i (n+1)}
    (h : RespectsFaces r i l l') :
    liftChain l' ≫ (singularComplex E).d (n+1) n =
      (singularComplex Z).d (n+1) n ≫ liftChain l := by
  apply ModuleCat.hom_ext
  apply chainMap_ext
  intro s
  change (singularComplex E).d (n+1) n ((liftChain l').hom (simplexChain Z (n+1) s)) =
    (liftChain l).hom ((singularComplex Z).d (n+1) n (simplexChain Z (n+1) s))
  rw [liftChain_simplex,boundary_simplex,boundary_simplex,map_sum]
  simp only [map_zsmul,liftChain_simplex,h s]

private theorem bijective_through_graph (e₀ : E) (hi : Function.Injective i) (j : ℕ)
    (hp : ∀ n, n ≤ j+1 → LiftsCubes (r.comp i) n) (hr : Function.Bijective (integralMap r j)) :
    Function.Bijective (integralMap (r.comp i) j) := by
  let l := levels r i e₀ hi hp
  have comm (a b : ℕ) (ha : a ≤ j+1) (hb : b ≤ j+1) :
      liftChain (l a ha) ≫ (singularComplex E).d a b =
        (singularComplex Z).d a b ≫ liftChain (l b hb) := by
    by_cases he : b+1 = a
    · subst a
      exact liftChain_boundary (levels_faces r i e₀ hi hp ha)
    · rw [(singularComplex E).shape _ _ he, (singularComplex Z).shape _ _ he,
        Limits.comp_zero,Limits.zero_comp]
  let c := ComplexShape.down ℕ
  have ha : c.prev j ≤ j+1 := by simp [c]
  have hb : c.next j ≤ j+1 := by cases j <;> simp [c]; omega
  let t : (singularComplex Z).sc j ⟶ (singularComplex E).sc j :=
    { τ₁ := liftChain (l _ ha)
      τ₂ := liftChain (l j (by omega))
      τ₃ := liftChain (l _ hb)
      comm₁₂ := comm _ _ ha (by omega)
      comm₂₃ := comm _ _ (by omega) hb }
  let F := HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℤ) c j
  have ht : F.map (singularChainMap i) ≫ t = 𝟙 _ :=
    ShortComplex.hom_ext _ _ (liftChain_fixed _) (liftChain_fixed _) (liftChain_fixed _)
  have ht' : t ≫ F.map (singularChainMap (r.comp i)) = F.map (singularChainMap r) :=
    ShortComplex.hom_ext _ _ (liftChain_projects _) (liftChain_projects _) (liftChain_projects _)
  let H := ShortComplex.homologyFunctor (ModuleCat.{0} ℤ)
  have Ht := congrArg H.map ht
  have Ht' := congrArg H.map ht'
  rw [H.map_comp,H.map_id] at Ht
  rw [H.map_comp] at Ht'
  constructor
  · intro x y hxy
    rw [integralMap_comp] at hxy
    have h := congrArg (ShortComplex.homologyMap t).hom (hr.1 hxy)
    exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom Ht) x).symm.trans
      (h.trans (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom Ht) y))
  · intro y
    obtain ⟨x,rfl⟩ := hr.2 y
    exact ⟨(ShortComplex.homologyMap t).hom x,
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom Ht') x⟩

/-- Lifting cubical boundary squares through dimension j+1 suffices for an
integral singular homology isomorphism in degree j. The indiscrete factor makes
the graph injective, so the chosen lifts can fix every simplex of the source. -/
public theorem bijective_of_liftsCubes (p : C(E,Y)) (e₀ : E) (j : ℕ)
    (hp : ∀ n, n ≤ j+1 → LiftsCubes p n) : Function.Bijective (integralMap p j) := by
  classical
  let D := WithTopology E ⊤
  let g : C(E,Y × D) := p.prodMk ⟨WithTopology.toTopology ⊤,continuous_of_indiscreteTopology⟩
  let a : D := WithTopology.toTopology ⊤ e₀
  let e : ContinuousMap.HomotopyEquiv (Y × D) Y := {
    toFun := ContinuousMap.fst
    invFun := (ContinuousMap.id Y).prodMk (ContinuousMap.const _ a)
    left_inv := ⟨{
      toFun := fun z ↦ (z.2.1,if z.1 = 0 then a else z.2.2)
      continuous_toFun := (continuous_fst.comp continuous_snd).prodMk continuous_of_indiscreteTopology
      map_zero_left := fun _ ↦ by simp [a]
      map_one_left := fun _ ↦ by simp }⟩
    right_inv := ContinuousMap.Homotopic.refl _ }
  have hg : Function.Injective g := fun _ _ h ↦ congrArg (fun z : Y × D ↦ z.2.ofTopology) h
  exact bijective_through_graph (r := e.toFun) e₀ hg j hp (bijective_homotopyEquiv e j)

end
end Submission.Obl.EilenbergMacLane__projectiveThreeSpaceToLoop
