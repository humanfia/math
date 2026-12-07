-- Adapted from: here:o008
import Submission.Lib.FramedDiracContinuation.FirstOrder

/-! # The Dirac operator multiplied by its normal Clifford symbol -/

noncomputable section

namespace Submission.Lib.FramedDiracContinuation

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.FramedWeitzenbock
open Submission.Lib.SpinorFrame (cliffL cliffL_apply)
open MeasureTheory
open scoped Manifold ContDiff InnerProductSpace
attribute [local instance] LieRing.ofAssociativeRing

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}

def symbol (p : Fin 3 → ℝ) : SpinEnd := ∑ i, p i • cliffL i

theorem symbol_anti (p : Fin 3 → ℝ) (i : Fin 3) (s : Spinor) :
    symbol p (cliffL i s) + cliffL i (symbol p s) = (-2 * p i) • s := by
  fin_cases i <;> apply Prod.ext <;> apply Complex.ext <;>
    norm_num [symbol, Fin.sum_univ_three, cliff, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, smul_eq_mul] <;> ring

theorem symbol_skew (p : Fin 3 → ℝ) (s t : Spinor) :
    spinPair (symbol p s) t = -spinPair s (symbol p t) := by
  norm_num [symbol, spinPair_value, realPair, Fin.sum_univ_three, cliff, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, smul_eq_mul]
  ring

theorem symbol_square (p : Fin 3 → ℝ) (s : Spinor) :
    symbol p (symbol p s) = -(∑ i, p i ^ 2) • s := by
  apply Prod.ext <;> apply Complex.ext <;>
    norm_num [symbol, Fin.sum_univ_three, cliff, Complex.add_re, Complex.add_im,
      pow_two, Complex.mul_re, Complex.mul_im, smul_eq_mul] <;> ring

theorem symbol_length (p : Fin 3 → ℝ) (s : Spinor) :
    spinPair (symbol p s) (symbol p s) = (∑ i, p i ^ 2) * spinPair s s := by
  rw [symbol_skew, symbol_square, map_smul, smul_eq_mul, neg_mul, neg_neg]

def cliffCoeff (p : Fin 3 → C^∞⟮I,M;ℝ⟯) : Coefficient I M :=
  ⟨fun x => symbol (fun i => p i x), ContMDiff.sum fun i _ =>
    (ContinuousLinearMap.toSpanSingleton ℝ (cliffL i)).contDiff.contMDiff.comp (p i).contMDiff⟩

theorem anticomm_row (p : Fin 3 → C^∞⟮I,M;ℝ⟯) (i : Fin 3) :
    mult (cliffCoeff p) * cOp i + cOp i * mult (cliffCoeff p) = (-2 : ℝ) • mult (scalarCoeff (p i)) := by
  apply LinearMap.ext
  intro u
  apply ContMDiffMap.ext
  intro x
  exact (symbol_anti (fun j => p j x) i (u x)).trans (mul_smul ..)

variable [IsManifold I ∞ M] [CompleteSpace E] (f : Frame I M) (B p : Fin 3 → C^∞⟮I,M;ℝ⟯)

/-- Multiplication by the negative normal Clifford symbol gives a first-order operator whose
skew-symmetric part differentiates in the normal vector direction. -/
def normal : Operator I M := -(mult (cliffCoeff p) * dirac f B)

def transport : Operator I M := (- (2 : ℝ)⁻¹) •
  (mult (cliffCoeff p) * dirac f B + dirac f B * mult (cliffCoeff p))

def tangential : Operator I M := normal f B p - transport f B p

omit [CompleteSpace E] in
private theorem anticomm_d_row (i : Fin 3) :
    mult (cliffCoeff p) * (cOp i * d f i) + (cOp i * d f i) * mult (cliffCoeff p) =
    (-2 : ℝ) • (mult (scalarCoeff (p i)) * d f i) +
      mult (compose (ContMDiffMap.const (cliffL i)) (dCoeff f i (cliffCoeff p))) := by
  rw [← mult_compose, ← smul_mul_assoc, ← anticomm_row]
  change _ = (_ + _) * d f i + cOp i * mult _
  rw [add_mul, mul_assoc (cOp i) (d f i), d_mult, mul_add]
  simp only [mul_assoc]
  abel

/-- All non-scalar principal terms cancel in the skew-symmetric part. -/
theorem transport_expansion : ∃ b : Coefficient I M,
    transport f B p = (∑ i, mult (scalarCoeff (p i)) * d f i) + mult b := by
  let e (i : Fin 3) := compose (ContMDiffMap.const (cliffL i)) (dCoeff f i (cliffCoeff p))
  let V := diracCoeff f B
  let C := cliffCoeff p
  let w := (∑ i, e i) + (compose C V + compose V C)
  refine ⟨(-(2 : ℝ)⁻¹) • w, ?_⟩
  have hsum : mult C * dirac f B + dirac f B * mult C =
      (-2 : ℝ) • (∑ i, mult (scalarCoeff (p i)) * d f i) + mult w := by
    let R (i : Fin 3) := cOp i * d f i
    change mult C * ((∑ i, R i) + mult V) + ((∑ i, R i) + mult V) * mult C = _
    rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
    have regroup (a b c d : Operator I M) : a+b+(c+d) = (a+c)+(b+d) := by abel
    rw [regroup, ← Finset.sum_add_distrib, mult_compose, mult_compose]
    change (∑ i, (mult (cliffCoeff p) * (cOp i * d f i) + (cOp i * d f i) * mult (cliffCoeff p))) + _ = _
    simp_rw [anticomm_d_row]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum]
    change _ + (∑ i, multiplier (e i)) + (multiplier (compose C V) + multiplier (compose V C)) =
      _ + multiplier ((∑ i, e i) + (compose C V + compose V C))
    rw [map_add, map_add, map_sum, add_assoc]
  change (- (2 : ℝ)⁻¹) • (mult C * dirac f B + dirac f B * mult C) = _ + multiplier _
  rw [hsum, smul_add, smul_smul, map_smul]
  norm_num
  exact (neg_smul (1/2 : ℝ) (mult w)).symm

variable [FiniteDimensional ℝ E] [I.Boundaryless]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem normal_first : normal f B p ∈ firstOrder f := by
  apply (firstOrder f).neg_mem
  apply order_left_mult
  exact (firstOrder f).add_mem ((firstOrder f).sum_mem fun i _ => order_mult_d f _ i) (order_mult f _)

/-- The commutator appearing in the weighted norm identity is first order. -/
theorem weighted_commutator_first : ⁅tangential f B p,transport f B p⁆ ∈ firstOrder f := by
  rw [tangential, sub_lie, lie_self, sub_zero]
  obtain ⟨b,hb⟩ := transport_expansion f B p
  rw [hb]
  exact order_comm_transport f (normal_first f B p) p b

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) [IsFiniteMeasure g.vol]

omit [IsManifold I ∞ M] [CompleteSpace E] [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
theorem symbol_skew_L2 (μ : Measure M) [IsFiniteMeasure μ] (u v : Section I M) :
    ⟪toL2 μ (mult (cliffCoeff p) u),toL2 μ v⟫_ℝ = -⟪toL2 μ u,toL2 μ (mult (cliffCoeff p) v)⟫_ℝ := by
  rw [inner_toL2, inner_toL2, ← integral_neg]
  exact integral_congr_ae (.of_forall fun x => symbol_skew (fun i => p i x) (u x) (v x))

omit [I.Boundaryless] [FiniteDimensional ℝ E] [T2Space M] in
theorem transport_skew (hdiv : DivergenceIdentity g) (u v : Section I M) :
    ⟪toL2 g.vol (transport g.frame B p u),toL2 g.vol v⟫_ℝ = -⟪toL2 g.vol u,toL2 g.vol (transport g.frame B p v)⟫_ℝ := by
  let C := mult (cliffCoeff p)
  let D := dirac g.frame B
  have hCD (z w : Section I M) : ⟪toL2 g.vol (C (D z)),toL2 g.vol w⟫_ℝ = -⟪toL2 g.vol z,toL2 g.vol (D (C w))⟫_ℝ :=
    (symbol_skew_L2 p g.vol _ _).trans (congrArg Neg.neg (dirac_symm g hdiv B _ _))
  have hDC (z w : Section I M) : ⟪toL2 g.vol (D (C z)),toL2 g.vol w⟫_ℝ = -⟪toL2 g.vol z,toL2 g.vol (C (D w))⟫_ℝ :=
    (dirac_symm g hdiv B _ _).trans (symbol_skew_L2 p g.vol _ _)
  change ⟪toL2 g.vol ((- (2 : ℝ)⁻¹) • (C (D u) + D (C u))),toL2 g.vol v⟫_ℝ =
    -⟪toL2 g.vol u,toL2 g.vol ((- (2 : ℝ)⁻¹) • (C (D v) + D (C v)))⟫_ℝ
  simp only [map_smul, map_add, real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right, hCD, hDC]
  ring

omit [I.Boundaryless] [FiniteDimensional ℝ E] [T2Space M] in
theorem tangential_symm (hdiv : DivergenceIdentity g) (u v : Section I M) :
    ⟪toL2 g.vol (tangential g.frame B p u),toL2 g.vol v⟫_ℝ = ⟪toL2 g.vol u,toL2 g.vol (tangential g.frame B p v)⟫_ℝ := by
  let C := mult (cliffCoeff p)
  let D := dirac g.frame B
  have hCD : ⟪toL2 g.vol (C (D u)),toL2 g.vol v⟫_ℝ = -⟪toL2 g.vol u,toL2 g.vol (D (C v))⟫_ℝ :=
    (symbol_skew_L2 p g.vol _ _).trans (congrArg Neg.neg (dirac_symm g hdiv B _ _))
  have hL := transport_skew B p g hdiv u v
  change ⟪toL2 g.vol (-(C (D u)) - transport g.frame B p u), _⟫_ℝ =
    ⟪_,toL2 g.vol (-(C (D v)) - transport g.frame B p v)⟫_ℝ
  rw [map_sub, map_neg, inner_sub_left, inner_neg_left, hCD, neg_neg, hL,
    map_sub, map_neg, inner_sub_right, inner_neg_right]
  change _ - -⟪toL2 g.vol u,toL2 g.vol ((- (2 : ℝ)⁻¹) • (C (D v) + D (C v)))⟫_ℝ = _
  change _ = -_ - ⟪toL2 g.vol u,toL2 g.vol ((- (2 : ℝ)⁻¹) • (C (D v) + D (C v)))⟫_ℝ
  rw [map_smul, map_add, real_inner_smul_right, inner_add_right]
  ring

end Submission.Lib.FramedDiracContinuation
