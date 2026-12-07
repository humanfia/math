import Submission.Lib.PantsBlock
import Submission.Obl.Piccirillo__sliceOfTraceEmbedding.Coordinates

namespace Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants

open Set Function Filter LeanEval.KnotTheory Submission.Lib.KnotTrace
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding
open scoped Topology ContDiff Matrix

noncomputable section

private abbrev coordinates := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)

private def normal (A : Plane →L[ℝ] R3) : R3 :=
  coordinates.symm (crossProduct (coordinates (A (1,0))) (coordinates (A (0,1))))

private theorem normal_smooth : ContDiff ℝ ∞ normal := by
  apply coordinates.symm.contDiff.comp
  rw [show (fun A : Plane →L[ℝ] R3 => crossProduct (coordinates (A (1,0))) (coordinates (A (0,1)))) =
      fun A => ![(A (1,0)) 1 * (A (0,1)) 2 - (A (1,0)) 2 * (A (0,1)) 1,
        (A (1,0)) 2 * (A (0,1)) 0 - (A (1,0)) 0 * (A (0,1)) 2,
        (A (1,0)) 0 * (A (0,1)) 1 - (A (1,0)) 1 * (A (0,1)) 0] from rfl]
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp <;> fun_prop

private theorem normal_transverse {A : Plane →L[ℝ] R3} (hA : Injective A) :
    normal A ∉ LinearMap.range A.toLinearMap := by
  let B := coordinates.toContinuousLinearMap.comp A
  let x := B (1,0)
  let y := B (0,1)
  have expand (u v : ℝ) : u • x + v • y = B (u,v) := by
    dsimp only [x,y]
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  have hi : LinearIndependent ℝ ![x,y] := by
    apply LinearIndependent.pair_iff.mpr
    intro u v he
    rw [expand] at he
    exact Prod.mk.inj ((coordinates.injective.comp hA) (he.trans (map_zero B).symm))
  have hn := crossProduct_ne_zero_iff_linearIndependent.mpr hi
  rintro ⟨⟨u,v⟩, he⟩
  have e : u • x + v • y = crossProduct x y :=
    (expand u v).trans (congrArg coordinates he)
  have hd := congrArg (fun w => dotProduct w (crossProduct x y)) e
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, dot_self_cross, dot_cross_self] at hd
  exact hn (dotProduct_self_eq_zero.mp (by simpa using hd.symm))

/-- The normal extension has full rank all along the regular part of the zero section. -/
def normalExtension (F : Plane → R3) (z : Plane × ℝ) : R3 :=
  F z.1 + z.2 • normal (fderiv ℝ F z.1)

theorem normalExtension_smooth {F : Plane → R3} (h : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (normalExtension F) := by
  exact (h.comp contDiff_fst).add (contDiff_snd.smul
    (normal_smooth.comp ((h.fderiv_right (by simp)).comp contDiff_fst)))

theorem normalExtension_regular {F : Plane → R3} (hs : ContDiff ℝ ∞ F) {p : Plane}
    (hi : Injective (fderiv ℝ F p)) : RegularAt (normalExtension F) (p,0) := by
  refine ⟨(normalExtension_smooth hs).contDiffAt,?_⟩
  let A := fderiv ℝ F p
  let N := fun p => normal (fderiv ℝ F p)
  have hN : ContDiff ℝ ∞ N := normal_smooth.comp (hs.fderiv_right (by simp))
  have hfst := hasFDerivAt_fst (𝕜 := ℝ) (p := (p,(0 : ℝ)))
  have hsnd := hasFDerivAt_snd (𝕜 := ℝ) (p := (p,(0 : ℝ)))
  have hn := ((hN.differentiable (by simp) p).hasFDerivAt).comp (p,(0 : ℝ)) hfst
  have hf := ((hs.differentiable (by simp) p).hasFDerivAt).comp (p,(0 : ℝ)) hfst
  have h := hf.add (hsnd.smul hn)
  rw [show fderiv ℝ (normalExtension F) (p,0) = _ from h.fderiv]
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨u,t⟩ he
  have he' : A u + t • normal A = 0 := by simpa [A,N] using he
  have ht : t = 0 := by
    by_contra hne
    apply normal_transverse hi
    apply (Submodule.smul_mem_iff _ hne).mp
    exact ⟨-u, (map_neg A u).trans (neg_eq_of_add_eq_zero_right he')⟩
  subst t
  simp only [zero_smul, add_zero] at he'
  exact Prod.ext (hi (he'.trans (map_zero A).symm)) rfl

end
end Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants
