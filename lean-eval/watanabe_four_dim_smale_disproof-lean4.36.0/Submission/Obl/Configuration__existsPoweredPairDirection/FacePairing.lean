import Submission.Obl.Configuration__existsPoweredPairDirection.Chains
import Submission.Obl.Configuration__existsPoweredPairDirection.Tuples
import Submission.Obl.Configuration__existsPoweredPairDirection.SimplexCube

open CategoryTheory Convexity Opposite
open Submission.Lib.SingularCocycles
open scoped Simplicial

namespace Submission.Obl.Configuration__existsPoweredPairDirection

noncomputable section

variable (T : Type) [TopologicalSpace T]

abbrev singSet := TopCat.toSSet.obj (TopCat.of T)
abbrev integralHomology (n : ℕ) := ((singSet T).chainComplex integerCoefficients).homology n
abbrev readSimplex (n : ℕ) : (singSet T) _⦋n⦌ ≃ C(Delta n,T) :=
  (TopCat.of T).toSSetObjEquiv (op ⦋n⦌)

theorem readSimplex_face {n : ℕ} (b : (singSet T) _⦋n+1⦌) (i : Fin (n+2)) :
    readSimplex T n ((singSet T).δ i b) = (readSimplex T _ b).comp (faceIn i) := by
  apply (readSimplex T n).symm.injective
  rw [Equiv.symm_apply_apply]
  conv_lhs => rw [← (readSimplex T (n+1)).symm_apply_apply b]
  exact TopCat.toSSetObjEquiv_symm_naturality (SimplexCategory.δ i) _

structure FacePairs {T : Type} [TopologicalSpace T] {n : ℕ} (f : C(Delta n,T)) (c : T) where
  count : ℕ
  a : Fin count → C(Delta (n+1),T)
  b : Fin count → C(Delta (n+1),T)
  top : ∃ e : Equiv.Perm (Option (Fin count)), ∀ (j : Option (Fin count)) (p : Delta n),
    j.elim c (fun k ↦ a k (faceIn 0 p)) = (e j).elim (f p) (fun k ↦ b k (faceIn 0 p))
  side : ∀ i : Fin (n+1), ∃ e : Equiv.Perm (Fin count), ∀ k (p : Delta (n+1)),
    p.weights i.succ = 0 → a k p = b (e k) p

/-- Vanishing homology supplies singular simplices whose faces cancel in pairs. -/
theorem exists_facePairs {n : ℕ} (f : C(Delta (n+1),T)) (c : T)
    (hc : ∀ p ∈ border (n+1), f p = c) (hz : Subsingleton ↥(integralHomology T (n+1))) :
    Nonempty (FacePairs f c) := by
  let E := readSimplex T (n+1)
  let x := E.symm f
  let y := E.symm (ContinuousMap.const _ c)
  have hx : E x = f := E.apply_symm_apply _
  have hy : E y = ContinuousMap.const _ c := E.apply_symm_apply _
  have hxy (i : Fin (n+2)) : (singSet T).δ i x = (singSet T).δ i y := by
    apply (readSimplex T n).injective
    rw [readSimplex_face,readSimplex_face]
    change (E x).comp _ = (E y).comp _
    rw [hx,hy]
    ext p
    exact hc _ (faceIn_border i p)
  obtain ⟨B,h₀,hs⟩ := normalized_filler (singSet T) x y hxy hz
  obtain ⟨m,a,b,⟨v,hv⟩,hside⟩ := paired_faces (fun i ↦ (singSet T).δ i) x y B h₀ hs
  refine ⟨⟨m,fun j ↦ readSimplex T _ (a j), fun j ↦ readSimplex T _ (b j),
    ⟨v,?_⟩,?_⟩⟩
  · intro j p
    have h := congrArg (fun u ↦ E u p) (hv j)
    cases j <;> cases h' : v _ <;>
      simp only [h',Option.elim_none,Option.elim_some,Function.comp_apply] at h ⊢ <;>
      simp only [E,readSimplex_face,ContinuousMap.comp_apply] at h <;> exact h
  · intro i
    obtain ⟨e,he⟩ := hside i
    refine ⟨e,fun j p hp ↦ ?_⟩
    obtain ⟨q,rfl⟩ := (faceIn_range i.succ p).mpr hp
    exact DFunLike.congr_fun ((readSimplex_face T _ i.succ).symm.trans
      ((congrArg (readSimplex T _) (he j)).trans (readSimplex_face T _ i.succ))) q

end
end Submission.Obl.Configuration__existsPoweredPairDirection
