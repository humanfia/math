import Submission.Lib.KnotMotion

open Set Function Metric LeanEval.KnotTheory
open scoped Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

/-- The parameter square for an embedded PL disk. -/
def parameterSquare : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

/-- The four straight sides of the parameter square. -/
theorem parameterSquare_frontier :
    frontier parameterSquare =
      segment ℝ (1,0) (1,1) ∪ segment ℝ (1,1) (0,1) ∪
      segment ℝ (0,1) (0,0) ∪ segment ℝ (0,0) (1,0) := by
  rw [parameterSquare,frontier_prod_eq,isClosed_Icc.closure_eq,frontier_Icc zero_le_one,
    prod_insert,insert_prod,prod_singleton,singleton_prod]
  rw [←segment_eq_Icc (zero_le_one : (0:ℝ) ≤ 1)]
  simp only [Prod.image_mk_segment_left,Prod.image_mk_segment_right]
  rw [segment_symm ℝ ((1,1):ℝ×ℝ) (0,1),segment_symm ℝ ((0,1):ℝ×ℝ) (0,0)]
  ext x
  simp only [mem_union]
  tauto

/-- The affine square with its corners cyclically at 1, i, -1, -i. -/
noncomputable def squareDiamond : (ℝ × ℝ) →ᵃ[ℝ] ℂ :=
  let x := LinearMap.fst ℝ ℝ ℝ
  let y := LinearMap.snd ℝ ℝ ℝ
  (Complex.equivRealProdCLM.symm.toLinearMap.comp ((x-y).prod (x+y))).toAffineMap +
    AffineMap.const ℝ (ℝ × ℝ) (-Complex.I)

theorem squareDiamond_re (p : ℝ × ℝ) : (squareDiamond p).re = p.1-p.2 := by
  change ((Complex.equivRealProdCLM.symm (p.1-p.2,p.1+p.2)) - Complex.I).re = _
  simp

theorem squareDiamond_im (p : ℝ × ℝ) : (squareDiamond p).im = p.1+p.2-1 := by
  change ((Complex.equivRealProdCLM.symm (p.1-p.2,p.1+p.2)) - Complex.I).im = _
  simp

theorem squareDiamond_injective : Injective squareDiamond := by
  intro p q eq
  have hr := congrArg Complex.re eq
  have hi := congrArg Complex.im eq
  simp only [squareDiamond_re,squareDiamond_im] at hr hi
  exact Prod.ext (by linarith) (by linarith)

theorem squareDiamond_bounded {p : ℝ × ℝ} (hp : p ∈ parameterSquare) : ‖squareDiamond p‖ ≤ 2 := by
  have bounds : p.1 ∈ Icc (0:ℝ) 1 ∧ p.2 ∈ Icc (0:ℝ) 1 := hp
  have hre : |(squareDiamond p).re| ≤ 1 := by
    rw [squareDiamond_re,abs_le]; constructor <;> linarith [bounds.1.1,bounds.1.2,bounds.2.1,bounds.2.2]
  have him : |(squareDiamond p).im| ≤ 1 := by
    rw [squareDiamond_im,abs_le]; constructor <;> linarith [bounds.1.1,bounds.1.2,bounds.2.1,bounds.2.2]
  linarith [Complex.norm_le_abs_re_add_abs_im (squareDiamond p)]

theorem squareDiamond_corners : squareDiamond (1,0) = 1 ∧ squareDiamond (1,1) = Complex.I ∧
    squareDiamond (0,1) = -1 ∧ squareDiamond (0,0) = -Complex.I := by
  refine ⟨?_,?_,?_,?_⟩ <;> apply Complex.ext <;> norm_num [squareDiamond_re,squareDiamond_im]

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
