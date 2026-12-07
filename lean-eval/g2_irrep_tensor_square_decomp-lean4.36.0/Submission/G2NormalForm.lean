import ChallengeDeps
import Mathlib.Algebra.Lie.Sl2
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Submission.G2HighestWeightSparseData

/-!
The elementary rank-two normal form used to compare the explicit certificate with an arbitrary
pinned Lie algebra of type `G₂`.  This is the finite calculation in Steps 2--14 of the accepted
natural proof.
-/

namespace Submission.G2NormalForm

open Function LieSubalgebra Module Set Submodule

noncomputable section

variable {G : Type*} [LieRing G] [LieAlgebra ℂ G]

/-- The pinned relations together with the two rank-two Serre relations in each sign. -/
structure Pinning (G : Type*) [LieRing G] [LieAlgebra ℂ G] where
  h : Fin 2 → G
  e : Fin 2 → G
  f : Fin 2 → G
  lie_h_h (i j : Fin 2) : ⁅h i, h j⁆ = 0
  lie_h_e (i j : Fin 2) : ⁅h i, e j⁆ = (CartanMatrix.G₂ i j) • e j
  lie_h_f (i j : Fin 2) : ⁅h i, f j⁆ = (-(CartanMatrix.G₂ i j)) • f j
  lie_e_f_self (i : Fin 2) : ⁅e i, f i⁆ = h i
  lie_e_f_ne (i j : Fin 2) : i ≠ j → ⁅e i, f j⁆ = 0
  serre_e_long : ⁅e 0, ⁅e 0, ⁅e 0, ⁅e 0, e 1⁆⁆⁆⁆ = 0
  serre_e_short : ⁅e 1, ⁅e 1, e 0⁆⁆ = 0
  serre_f_long : ⁅f 0, ⁅f 0, ⁅f 0, ⁅f 0, f 1⁆⁆⁆⁆ = 0
  serre_f_short : ⁅f 1, ⁅f 1, f 0⁆⁆ = 0

/-- Cartan generators followed by six positive and six negative root words. -/
def roots (p : Pinning G) : Fin 14 → G := ![
  p.h 0,
  p.h 1,
  p.e 0,
  p.e 1,
  ⁅p.e 0, p.e 1⁆,
  ⁅p.e 0, ⁅p.e 0, p.e 1⁆⁆,
  ⁅p.e 0, ⁅p.e 0, ⁅p.e 0, p.e 1⁆⁆⁆,
  ⁅p.e 1, ⁅p.e 0, ⁅p.e 0, ⁅p.e 0, p.e 1⁆⁆⁆⁆,
  p.f 0,
  p.f 1,
  ⁅p.f 0, p.f 1⁆,
  ⁅p.f 0, ⁅p.f 0, p.f 1⁆⁆,
  ⁅p.f 0, ⁅p.f 0, ⁅p.f 0, p.f 1⁆⁆⁆,
  ⁅p.f 1, ⁅p.f 0, ⁅p.f 0, ⁅p.f 0, p.f 1⁆⁆⁆⁆
]

def sparseCombination (p : Pinning G) : G2HighestWeight.SparseColumn 14 → G
  | [] => 0
  | entry :: column => (entry.2 : ℂ) • roots p entry.1 + sparseCombination p column

private lemma cartan_zero_zero : CartanMatrix.G₂ 0 0 = 2 := by decide
private lemma cartan_zero_one : CartanMatrix.G₂ 0 1 = -3 := by decide
private lemma cartan_one_zero : CartanMatrix.G₂ 1 0 = -1 := by decide
private lemma cartan_one_one : CartanMatrix.G₂ 1 1 = 2 := by decide

omit [LieAlgebra ℂ G] in
private lemma lie_skew_eq (x y : G) : ⁅y, x⁆ = -⁅x, y⁆ := by
  simpa only [neg_neg] using congrArg Neg.neg (lie_skew x y)

@[simp] lemma roots_zero (p : Pinning G) : roots p 0 = p.h 0 := rfl
@[simp] lemma roots_one (p : Pinning G) : roots p 1 = p.h 1 := rfl
@[simp] lemma roots_two (p : Pinning G) : roots p 2 = p.e 0 := rfl
@[simp] lemma roots_three (p : Pinning G) : roots p 3 = p.e 1 := rfl
@[simp] lemma roots_four (p : Pinning G) : roots p 4 = ⁅p.e 0, p.e 1⁆ := rfl
@[simp] lemma roots_five (p : Pinning G) : roots p 5 = ⁅p.e 0, roots p 4⁆ := rfl
@[simp] lemma roots_six (p : Pinning G) : roots p 6 = ⁅p.e 0, roots p 5⁆ := rfl
@[simp] lemma roots_seven (p : Pinning G) : roots p 7 = ⁅p.e 1, roots p 6⁆ := rfl
@[simp] lemma roots_eight (p : Pinning G) : roots p 8 = p.f 0 := rfl
@[simp] lemma roots_nine (p : Pinning G) : roots p 9 = p.f 1 := rfl
@[simp] lemma roots_ten (p : Pinning G) : roots p 10 = ⁅p.f 0, p.f 1⁆ := rfl
@[simp] lemma roots_eleven (p : Pinning G) : roots p 11 = ⁅p.f 0, roots p 10⁆ := rfl
@[simp] lemma roots_twelve (p : Pinning G) : roots p 12 = ⁅p.f 0, roots p 11⁆ := rfl
@[simp] lemma roots_thirteen (p : Pinning G) : roots p 13 = ⁅p.f 1, roots p 12⁆ := rfl

private lemma lie_e0_e7 (p : Pinning G) : ⁅p.e 0, roots p 7⁆ = 0 := by
  let a := roots p 4
  let b := roots p 5
  let c := roots p 6
  let d := roots p 7
  have hya : ⁅p.e 1, a⁆ = 0 := by
    calc
      ⁅p.e 1, a⁆ = -⁅p.e 1, ⁅p.e 1, p.e 0⁆⁆ := by
        simp only [a, roots_four, ← lie_skew (p.e 0) (p.e 1), lie_neg]
      _ = 0 := by rw [p.serre_e_short, neg_zero]
  have hyb : ⁅p.e 1, b⁆ = 0 := by
    change ⁅p.e 1, ⁅p.e 0, a⁆⁆ = 0
    rw [leibniz_lie (p.e 1) (p.e 0) a, hya, lie_zero, add_zero]
    have hyx : ⁅p.e 1, p.e 0⁆ = -a := by
      rw [lie_skew_eq]
      rfl
    rw [hyx, neg_lie, lie_self, neg_zero]
  have hd : d = -⁅a, b⁆ := by
    change ⁅p.e 1, ⁅p.e 0, b⁆⁆ = -⁅a, b⁆
    rw [leibniz_lie (p.e 1) (p.e 0) b, hyb, lie_zero, add_zero]
    have hyx : ⁅p.e 1, p.e 0⁆ = -a := by
      rw [lie_skew_eq]
      rfl
    rw [hyx, neg_lie]
  have hxc : ⁅p.e 0, c⁆ = 0 := by
    simpa only [c, roots_six, roots_five, roots_four] using p.serre_e_long
  have hxd_ac : ⁅p.e 0, d⁆ = ⁅a, c⁆ := by
    change ⁅p.e 0, ⁅p.e 1, c⁆⁆ = _
    rw [leibniz_lie (p.e 0) (p.e 1) c, hxc, lie_zero, add_zero]
    rfl
  have hac : ⁅a, c⁆ = -⁅p.e 0, d⁆ := by
    change ⁅a, ⁅p.e 0, b⁆⁆ = _
    rw [leibniz_lie a (p.e 0) b]
    have hax : ⁅a, p.e 0⁆ = -b := by
      rw [lie_skew_eq]
      rfl
    have hab : ⁅a, b⁆ = -d := by
      simpa only [neg_neg] using (congrArg Neg.neg hd).symm
    rw [hax, neg_lie, lie_self, neg_zero, zero_add, hab, lie_neg]
  have hneg : ⁅p.e 0, d⁆ = -⁅p.e 0, d⁆ := hxd_ac.trans hac
  have htwo : (2 : ℂ) • ⁅p.e 0, d⁆ = 0 := by
    rw [two_smul]
    nth_rw 1 [hneg]
    exact neg_add_cancel _
  change ⁅p.e 0, d⁆ = 0
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

private lemma lie_e1_e7 (p : Pinning G) : ⁅p.e 1, roots p 7⁆ = 0 := by
  let a := roots p 4
  let b := roots p 5
  have hya : ⁅p.e 1, a⁆ = 0 := by
    calc
      ⁅p.e 1, a⁆ = -⁅p.e 1, ⁅p.e 1, p.e 0⁆⁆ := by
        simp only [a, roots_four, ← lie_skew (p.e 0) (p.e 1), lie_neg]
      _ = 0 := by rw [p.serre_e_short, neg_zero]
  have hyb : ⁅p.e 1, b⁆ = 0 := by
    change ⁅p.e 1, ⁅p.e 0, a⁆⁆ = 0
    rw [leibniz_lie (p.e 1) (p.e 0) a, hya, lie_zero, add_zero]
    have hyx : ⁅p.e 1, p.e 0⁆ = -a := by
      rw [lie_skew_eq]
      rfl
    rw [hyx, neg_lie, lie_self, neg_zero]
  have hd : roots p 7 = -⁅a, b⁆ := by
    change ⁅p.e 1, ⁅p.e 0, b⁆⁆ = -⁅a, b⁆
    rw [leibniz_lie (p.e 1) (p.e 0) b, hyb, lie_zero, add_zero]
    have hyx : ⁅p.e 1, p.e 0⁆ = -a := by
      rw [lie_skew_eq]
      rfl
    rw [hyx, neg_lie]
  rw [hd, lie_neg, leibniz_lie (p.e 1) a b, hya, hyb]
  simp

private lemma lie_e_h (p : Pinning G) (i j : Fin 2) :
    ⁅p.e i, p.h j⁆ = (-(CartanMatrix.G₂ j i : ℂ)) • p.e i := by
  rw [lie_skew_eq, p.lie_h_e, ← Int.cast_smul_eq_zsmul ℂ, neg_smul]

private lemma lie_h0_f10 (p : Pinning G) : ⁅p.h 0, roots p 10⁆ = roots p 10 := by
  rw [roots_ten, leibniz_lie, p.lie_h_f, p.lie_h_f]
  simp only [cartan_zero_zero, cartan_zero_one, neg_neg]
  simp only [zsmul_lie, lie_zsmul]
  abel

private lemma lie_h0_f11 (p : Pinning G) : ⁅p.h 0, roots p 11⁆ = -roots p 11 := by
  rw [roots_eleven, leibniz_lie, p.lie_h_f, lie_h0_f10]
  simp only [cartan_zero_zero]
  simp only [zsmul_lie]
  abel

private lemma lie_h1_f12 (p : Pinning G) : ⁅p.h 1, roots p 12⁆ = roots p 12 := by
  have h10 : ⁅p.h 1, roots p 10⁆ = -roots p 10 := by
    rw [roots_ten, leibniz_lie, p.lie_h_f, p.lie_h_f]
    simp only [cartan_one_zero, cartan_one_one, neg_neg]
    simp only [zsmul_lie, lie_zsmul]
    abel
  have h11 : ⁅p.h 1, roots p 11⁆ = 0 := by
    rw [roots_eleven, leibniz_lie, p.lie_h_f, h10]
    simp only [cartan_one_zero, neg_neg]
    simp only [one_zsmul, lie_neg]
    abel
  rw [roots_twelve, leibniz_lie, p.lie_h_f, h11]
  simp only [cartan_one_zero, neg_neg, lie_zero, add_zero]
  simp only [one_zsmul]

private lemma lie_f1_f11 (p : Pinning G) : ⁅p.f 1, roots p 11⁆ = 0 := by
  have h10 : ⁅p.f 1, roots p 10⁆ = 0 := by
    change ⁅p.f 1, ⁅p.f 0, p.f 1⁆⁆ = 0
    rw [lie_skew_eq (p.f 1) (p.f 0), lie_neg, p.serre_f_short, neg_zero]
  rw [roots_eleven, leibniz_lie, h10, lie_zero, add_zero]
  have hskew : ⁅p.f 1, p.f 0⁆ = -roots p 10 := by
    rw [lie_skew_eq]
    rfl
  rw [hskew, neg_lie, lie_self, neg_zero]

private lemma lie_e0_f10 (p : Pinning G) : ⁅p.e 0, roots p 10⁆ = (3 : ℂ) • p.f 1 := by
  rw [roots_ten, leibniz_lie, p.lie_e_f_self,
    p.lie_e_f_ne 0 1 (by decide), lie_zero, add_zero, p.lie_h_f]
  simp only [cartan_zero_one, neg_neg]
  rw [← Int.cast_smul_eq_zsmul ℂ]
  norm_num

private lemma lie_e0_f11 (p : Pinning G) : ⁅p.e 0, roots p 11⁆ = (4 : ℂ) • roots p 10 := by
  rw [roots_eleven, leibniz_lie, p.lie_e_f_self, lie_e0_f10, lie_h0_f10]
  simp only [lie_smul]
  change roots p 10 + (3 : ℂ) • roots p 10 = (4 : ℂ) • roots p 10
  module

private lemma lie_e0_f12 (p : Pinning G) : ⁅p.e 0, roots p 12⁆ = (3 : ℂ) • roots p 11 := by
  rw [roots_twelve, leibniz_lie, p.lie_e_f_self, lie_e0_f11, lie_h0_f11]
  simp only [lie_smul]
  change -roots p 11 + (4 : ℂ) • roots p 11 = (3 : ℂ) • roots p 11
  module

private lemma lie_e0_f13 (p : Pinning G) : ⁅p.e 0, roots p 13⁆ = 0 := by
  rw [roots_thirteen, leibniz_lie,
    p.lie_e_f_ne 0 1 (by decide), lie_e0_f12, zero_lie, zero_add,
    lie_smul, lie_f1_f11]
  simp

private lemma lie_e1_f10 (p : Pinning G) : ⁅p.e 1, roots p 10⁆ = -p.f 0 := by
  rw [roots_ten, leibniz_lie, p.lie_e_f_ne 1 0 (by decide),
    p.lie_e_f_self, zero_lie, zero_add, lie_skew_eq, p.lie_h_f]
  simp [cartan_one_zero]

private lemma lie_e1_f11 (p : Pinning G) : ⁅p.e 1, roots p 11⁆ = 0 := by
  rw [roots_eleven, leibniz_lie, p.lie_e_f_ne 1 0 (by decide),
    lie_e1_f10, zero_lie, zero_add, lie_neg, lie_self, neg_zero]

private lemma lie_e1_f12 (p : Pinning G) : ⁅p.e 1, roots p 12⁆ = 0 := by
  rw [roots_twelve, leibniz_lie, p.lie_e_f_ne 1 0 (by decide),
    lie_e1_f11, zero_lie, lie_zero, add_zero]

private lemma lie_e1_f13 (p : Pinning G) : ⁅p.e 1, roots p 13⁆ = roots p 12 := by
  rw [roots_thirteen, leibniz_lie, p.lie_e_f_self, lie_e1_f12,
    lie_zero, add_zero, lie_h1_f12]

private lemma lie_e1_e4 (p : Pinning G) : ⁅p.e 1, roots p 4⁆ = 0 := by
  change ⁅p.e 1, ⁅p.e 0, p.e 1⁆⁆ = 0
  rw [lie_skew_eq (p.e 1) (p.e 0), lie_neg, p.serre_e_short, neg_zero]

private lemma lie_e1_e5 (p : Pinning G) : ⁅p.e 1, roots p 5⁆ = 0 := by
  rw [roots_five, leibniz_lie, lie_e1_e4, lie_zero, add_zero]
  have hskew : ⁅p.e 1, p.e 0⁆ = -roots p 4 := by
    rw [lie_skew_eq]
    rfl
  rw [hskew, neg_lie, lie_self, neg_zero]

private lemma lie_e0_e7_raw (p : Pinning G) :
    ⁅p.e 0, ⁅p.e 1, ⁅p.e 0, ⁅p.e 0, ⁅p.e 0, p.e 1⁆⁆⁆⁆⁆ = 0 := by
  simpa only [roots_seven, roots_six, roots_five, roots_four] using lie_e0_e7 p

private lemma lie_e1_e4_raw (p : Pinning G) : ⁅p.e 1, ⁅p.e 0, p.e 1⁆⁆ = 0 := by
  simpa only [roots_four] using lie_e1_e4 p

private lemma lie_e1_e5_raw (p : Pinning G) :
    ⁅p.e 1, ⁅p.e 0, ⁅p.e 0, p.e 1⁆⁆⁆ = 0 := by
  simpa only [roots_five, roots_four] using lie_e1_e5 p

private lemma lie_e1_e7_raw (p : Pinning G) :
    ⁅p.e 1, ⁅p.e 1, ⁅p.e 0, ⁅p.e 0, ⁅p.e 0, p.e 1⁆⁆⁆⁆⁆ = 0 := by
  simpa only [roots_seven, roots_six, roots_five, roots_four] using lie_e1_e7 p

private lemma lie_e0_f10_raw (p : Pinning G) :
    ⁅p.e 0, ⁅p.f 0, p.f 1⁆⁆ = (3 : ℂ) • p.f 1 := by
  simpa only [roots_ten] using lie_e0_f10 p

private lemma lie_e0_f11_raw (p : Pinning G) :
    ⁅p.e 0, ⁅p.f 0, ⁅p.f 0, p.f 1⁆⁆⁆ = (4 : ℂ) • ⁅p.f 0, p.f 1⁆ := by
  simpa only [roots_eleven, roots_ten] using lie_e0_f11 p

private lemma lie_e0_f12_raw (p : Pinning G) :
    ⁅p.e 0, ⁅p.f 0, ⁅p.f 0, ⁅p.f 0, p.f 1⁆⁆⁆⁆ =
      (3 : ℂ) • ⁅p.f 0, ⁅p.f 0, p.f 1⁆⁆ := by
  simpa only [roots_twelve, roots_eleven, roots_ten] using lie_e0_f12 p

private lemma lie_e0_f13_raw (p : Pinning G) :
    ⁅p.e 0, ⁅p.f 1, ⁅p.f 0, ⁅p.f 0, ⁅p.f 0, p.f 1⁆⁆⁆⁆⁆ = 0 := by
  simpa only [roots_thirteen, roots_twelve, roots_eleven, roots_ten] using lie_e0_f13 p

private lemma lie_e1_f10_raw (p : Pinning G) :
    ⁅p.e 1, ⁅p.f 0, p.f 1⁆⁆ = -p.f 0 := by
  simpa only [roots_ten] using lie_e1_f10 p

private lemma lie_e1_f11_raw (p : Pinning G) :
    ⁅p.e 1, ⁅p.f 0, ⁅p.f 0, p.f 1⁆⁆⁆ = 0 := by
  simpa only [roots_eleven, roots_ten] using lie_e1_f11 p

private lemma lie_e1_f12_raw (p : Pinning G) :
    ⁅p.e 1, ⁅p.f 0, ⁅p.f 0, ⁅p.f 0, p.f 1⁆⁆⁆⁆ = 0 := by
  simpa only [roots_twelve, roots_eleven, roots_ten] using lie_e1_f12 p

private lemma lie_e1_f13_raw (p : Pinning G) :
    ⁅p.e 1, ⁅p.f 1, ⁅p.f 0, ⁅p.f 0, ⁅p.f 0, p.f 1⁆⁆⁆⁆⁆ =
      ⁅p.f 0, ⁅p.f 0, ⁅p.f 0, p.f 1⁆⁆⁆ := by
  simpa only [roots_thirteen, roots_twelve, roots_eleven, roots_ten] using lie_e1_f13 p

theorem lie_e_roots (p : Pinning G) (i : Fin 2) (j : Fin 14) :
    ⁅p.e i, roots p j⁆ = sparseCombination p (G2HighestWeight.adEData i j) := by
  set_option linter.unusedSimpArgs false in
    fin_cases i <;> fin_cases j <;>
      simp [sparseCombination, G2HighestWeight.adEData,
        G2HighestWeight.adEDataTable, p.lie_h_e, p.lie_h_f, p.lie_e_f_self,
        p.lie_e_f_ne, cartan_zero_zero, cartan_zero_one, cartan_one_zero,
        cartan_one_one, p.serre_e_long, p.serre_e_short, lie_e_h,
        lie_e0_e7_raw, lie_e1_e4_raw, lie_e1_e5_raw, lie_e1_e7_raw,
        lie_e0_f10_raw, lie_e0_f11_raw, lie_e0_f12_raw, lie_e0_f13_raw,
        lie_e1_f10_raw, lie_e1_f11_raw, lie_e1_f12_raw, lie_e1_f13_raw]

/-- Exchange positive and negative generators and negate the Cartan generators. -/
def Pinning.flip (p : Pinning G) : Pinning G where
  h i := -p.h i
  e := p.f
  f := p.e
  lie_h_h i j := by simp [neg_lie, lie_neg, p.lie_h_h]
  lie_h_e i j := by
    rw [neg_lie, p.lie_h_f]
    simp
  lie_h_f i j := by
    rw [neg_lie, p.lie_h_e]
    simp
  lie_e_f_self i := by rw [lie_skew_eq, p.lie_e_f_self]
  lie_e_f_ne i j hij := by
    rw [lie_skew_eq, p.lie_e_f_ne j i (Ne.symm hij), neg_zero]
  serre_e_long := p.serre_f_long
  serre_e_short := p.serre_f_short
  serre_f_long := p.serre_e_long
  serre_f_short := p.serre_e_short

private def flipIndex : Fin 14 → Fin 14 := ![
  0, 1, 8, 9, 10, 11, 12, 13, 2, 3, 4, 5, 6, 7
]

private lemma lie_f_h (p : Pinning G) (i j : Fin 2) :
    ⁅p.f i, p.h j⁆ = (CartanMatrix.G₂ j i : ℂ) • p.f i := by
  rw [lie_skew_eq, p.lie_h_f, ← Int.cast_smul_eq_zsmul ℂ]
  simp

theorem lie_f_roots (p : Pinning G) (i : Fin 2) (j : Fin 14) :
    ⁅p.f i, roots p j⁆ = sparseCombination p (G2HighestWeight.adFData i j) := by
  have h := lie_e_roots p.flip i (flipIndex j)
  fin_cases i <;> fin_cases j <;>
    simp_all [Pinning.flip, flipIndex, roots, sparseCombination, lie_f_h,
      cartan_zero_one, cartan_one_zero,
      G2HighestWeight.adEData, G2HighestWeight.adEDataTable,
      G2HighestWeight.adFData, G2HighestWeight.adFDataTable]

/-
The following three local `sl₂` facts are adapted from
`TauCeti/Algebra/Lie/Sl2/WeightString.lean` at commit
`6efdf55ff8a3cf3a99c5726c7fae5144180b1986`.  They turn the finite-dimensional
adjoint weight strings into the two Serre relations required by `Pinning`.
-/

private theorem primitiveVector_symm
    {K L M : Type*} [CommRing K] [LieRing L]
    [AddCommGroup M] [Module K M] [LieRingModule L M]
    {h e f : L} {m : M} {a : K}
    (ht : IsSl2Triple h e f) (hm : m ≠ 0)
    (hhm : ⁅h, m⁆ = a • m) (hfm : ⁅f, m⁆ = 0) :
    ht.symm.HasPrimitiveVectorWith (M := M) m (-a) where
  ne_zero := hm
  lie_h := by rw [neg_lie, hhm, neg_smul]
  lie_e := hfm

private theorem primitiveVector_pow_f_eq_zero
    {K L M : Type*} [CommRing K] [IsDomain K] [CharZero K]
    [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [IsTorsionFree K M] [IsNoetherian K M]
    {h e f : L} {t : IsSl2Triple h e f} {m : M} {n : ℤ}
    (P : t.HasPrimitiveVectorWith (M := M) m ((n : ℤ) : K)) :
    ((LieModule.toEnd K L M f) ^ (n.toNat + 1)) m = 0 := by
  obtain ⟨k, hk⟩ := P.exists_nat
  have hnk : n = (k : ℤ) := by exact_mod_cast hk
  have htn : n.toNat = k := by omega
  rw [htn]
  exact P.pow_toEnd_f_eq_zero_of_eq_nat hk

private theorem ad_pow_lie_eq_zero
    {K L : Type*} [CommRing K] [IsDomain K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [Module.IsTorsionFree K L] [IsNoetherian K L]
    {h e f m : L} {a : ℤ}
    (ht : IsSl2Triple h e f)
    (hhm : ⁅h, m⁆ = ((a : ℤ) : K) • m) (hfm : ⁅f, m⁆ = 0) :
    ((LieAlgebra.ad K L e) ^ (-a).toNat) ⁅e, m⁆ = 0 := by
  by_cases hm : m = 0
  · subst m
    simp
  · have P : ht.symm.HasPrimitiveVectorWith (M := L) m (((-a : ℤ) : K)) := by
      simpa only [Int.cast_neg] using primitiveVector_symm ht hm hhm hfm
    have hzero := primitiveVector_pow_f_eq_zero P
    rw [pow_succ, Module.End.mul_apply, LieModule.toEnd_apply_apply] at hzero
    exact hzero

/-- The stated Cartan and Chevalley relations force the rank-two Serre relations. -/
def Pinning.ofRelations [Module.Finite ℂ G]
    (h e f : Fin 2 → G)
    (hLI : LinearIndependent ℂ h)
    (lie_h_h : ∀ i j, ⁅h i, h j⁆ = 0)
    (lie_h_e : ∀ i j, ⁅h i, e j⁆ = (CartanMatrix.G₂ i j) • e j)
    (lie_h_f : ∀ i j, ⁅h i, f j⁆ = (-(CartanMatrix.G₂ i j)) • f j)
    (lie_e_f_self : ∀ i, ⁅e i, f i⁆ = h i)
    (lie_e_f_ne : ∀ i j, i ≠ j → ⁅e i, f j⁆ = 0) : Pinning G := by
  have sl2 (i : Fin 2) : IsSl2Triple (h i) (e i) (f i) := by
    refine
      { h_ne_zero := hLI.ne_zero i
        lie_e_f := lie_e_f_self i
        lie_h_e_nsmul := ?_
        lie_h_f_nsmul := ?_ }
    · have hi := lie_h_e i i
      fin_cases i <;>
        simpa [cartan_zero_zero, cartan_one_one, ← Nat.cast_smul_eq_nsmul ℂ,
          ← Int.cast_smul_eq_zsmul ℂ] using hi
    · have hi := lie_h_f i i
      fin_cases i <;>
        simpa [cartan_zero_zero, cartan_one_one, ← Nat.cast_smul_eq_nsmul ℂ,
          ← Int.cast_smul_eq_zsmul ℂ] using hi
  have serreE (i j : Fin 2) :
      (LieAlgebra.ad ℂ G (e i) ^ (-CartanMatrix.G₂ i j).toNat) ⁅e i, e j⁆ = 0 := by
    by_cases hij : i = j
    · subst j
      have hdiag : (-CartanMatrix.G₂ i i).toNat = 0 := by fin_cases i <;> decide
      rw [hdiag, pow_zero, Module.End.one_apply, lie_self]
    · refine ad_pow_lie_eq_zero (K := ℂ) (sl2 i) ?_ ?_
      · change ⁅h i, e j⁆ = ((CartanMatrix.G₂ i j : ℤ) : ℂ) • e j
        simpa only [Int.cast_smul_eq_zsmul] using lie_h_e i j
      · rw [lie_skew_eq, lie_e_f_ne j i (Ne.symm hij), neg_zero]
  have serreF (i j : Fin 2) :
      (LieAlgebra.ad ℂ G (f i) ^ (-CartanMatrix.G₂ i j).toNat) ⁅f i, f j⁆ = 0 := by
    by_cases hij : i = j
    · subst j
      have hdiag : (-CartanMatrix.G₂ i i).toNat = 0 := by fin_cases i <;> decide
      rw [hdiag, pow_zero, Module.End.one_apply, lie_self]
    · refine ad_pow_lie_eq_zero (K := ℂ) (sl2 i).symm
        (a := CartanMatrix.G₂ i j) ?_ ?_
      · change ⁅-h i, f j⁆ = ((CartanMatrix.G₂ i j : ℤ) : ℂ) • f j
        rw [neg_lie, lie_h_f]
        simp only [neg_smul, neg_neg, Int.cast_smul_eq_zsmul]
      · exact lie_e_f_ne i j hij
  refine
    { h := h
      e := e
      f := f
      lie_h_h := lie_h_h
      lie_h_e := lie_h_e
      lie_h_f := lie_h_f
      lie_e_f_self := lie_e_f_self
      lie_e_f_ne := lie_e_f_ne
      serre_e_long := ?_
      serre_e_short := ?_
      serre_f_long := ?_
      serre_f_short := ?_ }
  · simpa [cartan_zero_one, LieAlgebra.ad_apply, pow_succ,
      Module.End.mul_apply] using serreE 0 1
  · simpa [cartan_one_zero, LieAlgebra.ad_apply, pow_succ,
      Module.End.mul_apply] using serreE 1 0
  · simpa [cartan_zero_one, LieAlgebra.ad_apply, pow_succ,
      Module.End.mul_apply] using serreF 0 1
  · simpa [cartan_one_zero, LieAlgebra.ad_apply, pow_succ,
      Module.End.mul_apply] using serreF 1 0

/-- The ordinary linear span of the fourteen root words. -/
def rootSpan (p : Pinning G) : Submodule ℂ G :=
  Submodule.span ℂ (Set.range (roots p))

lemma root_mem_rootSpan (p : Pinning G) (j : Fin 14) : roots p j ∈ rootSpan p :=
  Submodule.subset_span ⟨j, rfl⟩

lemma sparseCombination_mem_rootSpan (p : Pinning G)
    (column : G2HighestWeight.SparseColumn 14) : sparseCombination p column ∈ rootSpan p := by
  induction column with
  | nil => exact Submodule.zero_mem _
  | cons entry column ih =>
      exact Submodule.add_mem _
        (Submodule.smul_mem _ (entry.2 : ℂ) (root_mem_rootSpan p entry.1)) ih

private lemma e_mem_rootSpan (p : Pinning G) (i : Fin 2) : p.e i ∈ rootSpan p := by
  fin_cases i
  · change roots p 2 ∈ rootSpan p
    exact root_mem_rootSpan p 2
  · change roots p 3 ∈ rootSpan p
    exact root_mem_rootSpan p 3

private lemma f_mem_rootSpan (p : Pinning G) (i : Fin 2) : p.f i ∈ rootSpan p := by
  fin_cases i
  · change roots p 8 ∈ rootSpan p
    exact root_mem_rootSpan p 8
  · change roots p 9 ∈ rootSpan p
    exact root_mem_rootSpan p 9

lemma lie_e_mem_rootSpan (p : Pinning G) (i : Fin 2) {x : G} (hx : x ∈ rootSpan p) :
    ⁅p.e i, x⁆ ∈ rootSpan p := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      rw [lie_e_roots]
      exact sparseCombination_mem_rootSpan p _
  | zero => simp
  | add x y _ _ hx hy => rw [lie_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [lie_smul]; exact Submodule.smul_mem _ a hx

lemma lie_f_mem_rootSpan (p : Pinning G) (i : Fin 2) {x : G} (hx : x ∈ rootSpan p) :
    ⁅p.f i, x⁆ ∈ rootSpan p := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      rw [lie_f_roots]
      exact sparseCombination_mem_rootSpan p _
  | zero => simp
  | add x y _ _ hx hy => rw [lie_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [lie_smul]; exact Submodule.smul_mem _ a hx

/-- Elements already in the root span whose adjoint action preserves that span. -/
private def rootStabilizer (p : Pinning G) : LieSubalgebra ℂ G where
  carrier := {x | x ∈ rootSpan p ∧ ∀ y, y ∈ rootSpan p → ⁅x, y⁆ ∈ rootSpan p}
  zero_mem' := by simp
  add_mem' hx hy := by
    refine ⟨Submodule.add_mem _ hx.1 hy.1, ?_⟩
    intro z hz
    rw [add_lie]
    exact Submodule.add_mem _ (hx.2 z hz) (hy.2 z hz)
  smul_mem' a x hx := by
    refine ⟨Submodule.smul_mem _ a hx.1, ?_⟩
    intro z hz
    rw [smul_lie]
    exact Submodule.smul_mem _ a (hx.2 z hz)
  lie_mem' hx hy := by
    refine ⟨hx.2 _ hy.1, ?_⟩
    intro z hz
    rw [lie_lie]
    exact Submodule.sub_mem _ (hx.2 _ (hy.2 z hz)) (hy.2 _ (hx.2 z hz))

theorem rootSpan_eq_top (p : Pinning G)
    (hgenerate : LieSubalgebra.lieSpan ℂ G (Set.range p.e ∪ Set.range p.f) = ⊤) :
    rootSpan p = ⊤ := by
  have hle : LieSubalgebra.lieSpan ℂ G (Set.range p.e ∪ Set.range p.f) ≤
      rootStabilizer p := by
    rw [LieSubalgebra.lieSpan_le]
    rintro x (hx | hx)
    · obtain ⟨i, rfl⟩ := hx
      exact ⟨e_mem_rootSpan p i, fun _ hy ↦ lie_e_mem_rootSpan p i hy⟩
    · obtain ⟨i, rfl⟩ := hx
      exact ⟨f_mem_rootSpan p i, fun _ hy ↦ lie_f_mem_rootSpan p i hy⟩
  apply top_unique
  intro x _
  have hx : x ∈ LieSubalgebra.lieSpan ℂ G (Set.range p.e ∪ Set.range p.f) := by
    rw [hgenerate]
    exact LieSubalgebra.mem_top x
  exact (hle hx).1

/-- The fourteen root words as a basis, once generation and dimension are known. -/
noncomputable def rootBasis [Module.Finite ℂ G] (p : Pinning G)
    (hgenerate : LieSubalgebra.lieSpan ℂ G (Set.range p.e ∪ Set.range p.f) = ⊤)
    (hdim : Module.finrank ℂ G = 14) : Basis (Fin 14) ℂ G :=
  basisOfTopLeSpanOfCardEqFinrank (roots p)
    (rootSpan_eq_top p hgenerate).ge (by simp [hdim])

@[simp] theorem rootBasis_apply [Module.Finite ℂ G] (p : Pinning G)
    (hgenerate : LieSubalgebra.lieSpan ℂ G (Set.range p.e ∪ Set.range p.f) = ⊤)
    (hdim : Module.finrank ℂ G = 14) (j : Fin 14) :
    rootBasis p hgenerate hdim j = roots p j := by
  apply congr_fun
  exact coe_basisOfTopLeSpanOfCardEqFinrank _ _ _

end

end Submission.G2NormalForm
