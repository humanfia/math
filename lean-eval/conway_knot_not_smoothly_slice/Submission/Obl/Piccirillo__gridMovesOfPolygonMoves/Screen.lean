import Submission.Lib.RectangularDiagrams

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure

noncomputable def depthAxis : R3 := mkR3 0 1 0

theorem depthAxis_ne : depthAxis ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg (fun v : R3 => v 1) h : (1:ℝ) = 0)

/-- The projection to the column and row coordinates of a grid. -/
noncomputable def screen : R3 →L[ℝ] ℝ × ℝ :=
  (-(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))).prod (EuclideanSpace.proj 0)

theorem screen_height_ext {h : R3 →L[ℝ] ℝ} (hn : h depthAxis ≠ 0) {p q : R3}
    (proj : screen p = screen q) (lev : h p = h q) : p=q := by
  have hx : p 0 = q 0 := congrArg Prod.snd proj
  have hz : p 2 = q 2 := neg_injective (congrArg Prod.fst proj)
  have diff : p-q = (p 1-q 1) • depthAxis := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [depthAxis,mkR3,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,hx,hz]
  have eq := congrArg h diff
  simp only [map_sub,lev,sub_self,map_smul,smul_eq_mul] at eq
  have hy := sub_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_right hn)
  exact PiLp.ext (fun i => by fin_cases i <;> assumption)

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
