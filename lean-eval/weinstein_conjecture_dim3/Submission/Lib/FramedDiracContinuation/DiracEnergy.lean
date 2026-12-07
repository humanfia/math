-- Adapted from: here:o008
import Submission.Lib.FramedDiracContinuation.DiracGraph

/-! # First derivative estimates from the Clifford relations and Stokes' identity -/

noncomputable section

namespace Submission.Lib.FramedDiracContinuation

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.FramedWeitzenbock
open Submission.Lib.SpinorFrame (cliffL cliffL_apply)
open MeasureTheory
open scoped Manifold ContDiff InnerProductSpace
attribute [local instance] LieRing.ofAssociativeRing

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  (f : Frame I M)

private def axis (i j : Fin 3) : C^∞⟮I,M;ℝ⟯ := ContMDiffMap.const (if j = i then 1 else 0)

private theorem axis_derivative (i : Fin 3) :
    (∑ j, mult (scalarCoeff (axis i j)) * d f j) = d f i := by
  have h (j : Fin 3) : mult (scalarCoeff (axis (I := I) (M := M) i j)) * d f j =
      if j = i then d f j else 0 := by
    apply LinearMap.ext
    intro u
    apply ContMDiffMap.ext
    intro x
    split_ifs with h
    · change (if j = i then (1 : ℝ) else 0) • (d f j u) x = _
      simp [h]
    · change (if j = i then (1 : ℝ) else 0) • (d f j u) x = 0
      simp [h]
  simp_rw [h]
  simp

private theorem order_d (i : Fin 3) : d f i ∈ firstOrder f := by
  rw [← axis_derivative f i]
  exact (firstOrder f).sum_mem fun j _ => order_mult_d f _ _

private theorem deriv_cliff (i j : Fin 3) : d f i * cOp j = cOp j * d f i := by
  apply LinearMap.ext
  intro u
  exact ContMDiffMap.ext (frame_deriv_linear f ((cliffL j).restrictScalars ℝ) u.contMDiff i)

omit [IsManifold I ∞ M] in
private theorem cliff_diag (i : Fin 3) : (cOp (I := I) (M := M) i) * cOp i = -1 := by
  apply LinearMap.ext
  intro u
  apply ContMDiffMap.ext
  intro x
  change cliffL i (cliffL i (u x)) = -(u x)
  fin_cases i <;> apply Prod.ext <;> norm_num [cliff, smul_eq_mul] <;> ring_nf <;> simp [Complex.I_sq]

omit [IsManifold I ∞ M] in
private theorem cliff_off (i j : Fin 3) (h : i ≠ j) :
    (cOp (I := I) (M := M) i) * cOp j = -(cOp j * cOp i) := by
  apply LinearMap.ext
  intro u
  apply ContMDiffMap.ext
  intro x
  change cliffL i (cliffL j (u x)) = -(cliffL j (cliffL i (u x)))
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | apply Prod.ext <;> norm_num [cliff, smul_eq_mul]

private def principalDirac : Operator I M := ∑ i, cOp i * d f i

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- The Clifford anticommutators cancel all second derivatives except frame commutators. -/
private theorem principal_square_first :
    principalDirac f * principalDirac f + (∑ i, d f i * d f i) ∈ firstOrder f := by
  let C := cOp (I := I) (M := M)
  let V := d f
  have regroup (i j : Fin 3) : (C i * V i) * (C j * V j) = (C i * C j) * (V i * V j) := by
    change (cOp i * d f i) * (cOp j * d f j) = _
    rw [mul_assoc, ← mul_assoc (d f i), deriv_cliff, mul_assoc (cOp j), ← mul_assoc]
  have term (i j : Fin 3) : (C i * C j) * ⁅V i, V j⁆ ∈ firstOrder f := by
    rw [mul_assoc]
    exact order_left_mult f _ (order_left_mult f _ (order_comm_d f (order_d f i) j))
  have eqn : principalDirac f * principalDirac f + (∑ i, V i * V i) =
      ((C 0 * C 1) * ⁅V 0,V 1⁆ + (C 1 * C 2) * ⁅V 1,V 2⁆) + (C 2 * C 0) * ⁅V 2,V 0⁆ := by
    change (∑ i, C i * V i) * (∑ i, C i * V i) + _ = _
    simp only [Fin.sum_univ_three, add_mul, mul_add, regroup, Ring.lie_def, mul_sub]
    have diag (i : Fin 3) : C i * C i = -1 := cliff_diag i
    have off (i j : Fin 3) (h : i ≠ j) : C i * C j = -(C j * C i) := cliff_off i j h
    rw [diag 0, diag 1, diag 2, off 1 0 (by decide), off 2 1 (by decide), off 0 2 (by decide)]
    have hn (X Y : Operator I M) : (-X)*Y = -(X*Y) := neg_mul X Y
    have ho (X : Operator I M) : (1 : Operator I M)*X = X := one_mul X
    simp only [hn,ho]
    abel
  rw [eqn]
  exact (firstOrder f).add_mem ((firstOrder f).add_mem (term 0 1) (term 1 2)) (term 2 0)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem square_add_mult {A : Operator I M} (hA : A ∈ firstOrder f) (b : Coefficient I M) :
    (A + mult b) * (A + mult b) - A*A ∈ firstOrder f := by
  have eqn : (A + mult b) * (A + mult b) - A*A =
      (⁅A,mult b⁆ + mult b * A) + (mult b * A + mult b * mult b) := by
    simp only [add_mul, mul_add, Ring.lie_def]
    abel
  rw [eqn,mult_compose]
  exact (firstOrder f).add_mem ((firstOrder f).add_mem (order_comm_mult f hA b) (order_left_mult f b hA))
    ((firstOrder f).add_mem (order_left_mult f b hA) (order_mult f _))

variable [CompleteSpace E] (B : Fin 3 → C^∞⟮I,M;ℝ⟯)

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [I.Boundaryless] [CompleteSpace E] in
private theorem sum_squares_mem (S : Submodule ℝ (Operator I M))
    (D P : Operator I M) (L V : Fin 3 → Operator I M) (hD : D*D-P*P ∈ S)
    (hP : P*P + ∑ i, V i*V i ∈ S) (hL : ∀ i, L i*L i - V i*V i ∈ S) :
    D*D + ∑ i, L i*L i ∈ S := by
  have he : D*D + (∑ i, L i * L i) = (D*D-P*P) +
      (P*P + (∑ i, V i * V i)) + (∑ i, (L i * L i - V i * V i)) := by
    rw [Finset.sum_sub_distrib]
    abel
  rw [he]
  exact S.add_mem (S.add_mem hD hP) (S.sum_mem fun i _ => hL i)

private theorem elliptic_remainder :
    dirac f B * dirac f B +
      (∑ i, transport f B (axis i) * transport f B (axis i)) ∈ firstOrder f := by
  refine sum_squares_mem (firstOrder f) (dirac f B) (principalDirac f)
    (fun i => transport f B (axis i)) (d f) ?_ ?_ ?_
  · have hp : principalDirac f ∈ firstOrder f :=
      (firstOrder f).sum_mem fun i _ => order_mult_d f (ContMDiffMap.const (cliffL i)) i
    exact square_add_mult f hp (diracCoeff f B)
  · exact principal_square_first f
  · intro i
    obtain ⟨z,hz⟩ := transport_expansion f B (axis i)
    rw [axis_derivative] at hz
    let S := firstOrder f
    let W := d f i
    have repl (T : Operator I M) (he : T = W + mult z) : T*T-W*W ∈ S := by
      subst T
      exact square_add_mult f (order_d f i) z
    exact repl _ hz

section Hilbert

variable {F V : Type*} [AddCommGroup F] [Module ℝ F] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [I.Boundaryless] [CompleteSpace E] in
private theorem energy_identity (j : Section I M →ₗ[ℝ] V) (D : Operator I M) (L : Fin 3 → Operator I M)
    (hD : ∀ u v, ⟪j (D u),j v⟫_ℝ = ⟪j u,j (D v)⟫_ℝ)
    (hL : ∀ i u v, ⟪j (L i u),j v⟫_ℝ = -⟪j u,j (L i v)⟫_ℝ) (u : Section I M) :
    ∑ i, ‖j (L i u)‖^2 =
      ‖j (D u)‖^2 - ⟪j u,j ((D*D + ∑ i, L i * L i) u)⟫_ℝ := by
  simp only [Fin.sum_univ_three, LinearMap.add_apply, map_add, inner_add_right, mul_apply_eq_comp]
  have hs (T : Operator I M) : ⟪j (T u),j (T u)⟫_ℝ = ‖j (T u)‖^2 := real_inner_self_eq_norm_sq _
  linarith only [hs D, hs (L 0), hs (L 1), hs (L 2), hD u (D u),
    hL 0 u (L 0 u), hL 1 u (L 1 u), hL 2 u (L 2 u)]

private theorem absorb_gradient {s : Fin 3 → ℝ} {n a C : ℝ}
    (hn : 0 ≤ n) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (he : ∑ i, s i ^ 2 ≤ a^2 + C*n*(n+∑ i, s i)) :
    ∑ i, s i ≤ 3*(C+1)*(n+a) := by
  let b := ∑ i, s i
  have hb : b^2 ≤ 3*(∑ i, s i^2) := by
    dsimp only [b]
    simp only [Fin.sum_univ_three]
    nlinarith only [sq_nonneg (s 0-s 1),sq_nonneg (s 0-s 2),sq_nonneg (s 1-s 2)]
  change _ ≤ a^2 + C*n*(n+b) at he
  have h2 : b^2 ≤ 6*a^2 + (6*C+9*C ^ 2)*n^2 := by
    nlinarith only [hb, he, sq_nonneg (b-3*C*n)]
  apply le_of_sq_le_sq _ (by positivity)
  change b^2 ≤ _
  have hc : 6*C+9*C ^ 2 ≤ (3*(C+1))^2 := by nlinarith only [hC]
  have hA : 6*a^2 ≤ (3*(C+1))^2*a^2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg a)
    nlinarith only [hC,sq_nonneg C]
  nlinarith only [h2,hA,mul_le_mul_of_nonneg_right hc (sq_nonneg n),
    mul_nonneg (sq_nonneg (3*(C+1))) (mul_nonneg hn ha)]

private def Controlled (j : F →ₗ[ℝ] V) (W : Fin 3 → Module.End ℝ F) (A : Module.End ℝ F) : Prop :=
  ∀ (J : F → ℝ), (∀ u, ‖j u‖ ≤ J u) → ∀ t : ℝ, 0 ≤ t →
    (∀ u i, ‖j (W i u)‖ ≤ t*J u) → ∃ k ≥ (0:ℝ), ∀ u, ‖j (A u)‖ ≤ k*J u

private theorem control_derivatives (j : F →ₗ[ℝ] V) (D A R : Module.End ℝ F)
    (W L : Fin 3 → Module.End ℝ F) (hA : Controlled j W A)
    (hR : Controlled j W R)
    (henergy : ∀ u, ∑ i, ‖j (L i u)‖^2 = ‖j (D u)‖^2 - ⟪j u,j (R u)⟫_ℝ)
    (hV : ∀ i, ∃ k ≥ (0:ℝ), ∀ u, ‖j (W i u)‖ ≤ ‖j (L i u)‖ + k*‖j u‖) :
    ∃ k ≥ (0:ℝ), ∀ u, ‖j (A u)‖ ≤ k*(‖j u‖+‖j (D u)‖) := by
  let n (u : F) := ‖j u‖
  let s (u : F) (i : Fin 3) := n (L i u)
  let b (u : F) := ∑ i, s u i
  have hn (u : F) : 0 ≤ n u := norm_nonneg _
  have hb (u : F) : 0 ≤ b u := Finset.sum_nonneg fun i _ => hn _
  choose K hK hV using hV
  let T := 1 + ∑ i, K i
  have hT : 0 ≤ T := add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => hK i)
  have hd (u : F) (i : Fin 3) : n (W i u) ≤ T*(n u+b u) := by
    have hs : s u i ≤ b u := Finset.single_le_sum (s := Finset.univ) (fun k _ => hn (L k u)) (Finset.mem_univ i)
    have hk : K i ≤ ∑ k, K k := Finset.single_le_sum (s := Finset.univ) (fun k _ => hK k) (Finset.mem_univ i)
    have hsum := Finset.sum_nonneg (s := Finset.univ) (fun k _ => hK k)
    dsimp only [T]
    nlinarith only [hV i u, hs, mul_le_mul_of_nonneg_right hk (hn u), hn u, mul_nonneg hsum (hb u)]
  obtain ⟨C,hC,hR⟩ := hR (fun u => n u+b u) (fun u => le_add_of_nonneg_right (hb u)) T hT hd
  have hB (u : F) : b u ≤ 3*(C+1)*(n u+n (D u)) := by
    apply absorb_gradient (s := s u) (hn u) (hn (D u)) hC
    have he : ∑ i, s u i^2 = n (D u)^2 - ⟪j u,j (R u)⟫_ℝ := henergy u
    have hbound : n (R u) ≤ C*(n u+b u) := hR u
    have hinner := (neg_le_abs ⟪j u,j (R u)⟫_ℝ).trans (abs_real_inner_le_norm (j u) (j (R u)))
    change _ ≤ n u*n (R u) at hinner
    change _ ≤ n (D u)^2 + C*n u*(n u+b u)
    nlinarith only [he,hinner,mul_le_mul_of_nonneg_left hbound (hn u)]
  apply hA (fun u => n u + n (D u)) (fun u => le_add_of_nonneg_right (hn (D u)))
    (T*(1+3*(C+1))) (mul_nonneg hT (show 0 ≤ 1+3*(C+1) by positivity))
  intro u i
  calc
    n (W i u) ≤ T*(n u+b u) := hd u i
    _ ≤ T*((1+3*(C+1))*(n u+n (D u))) := by
      apply mul_le_mul_of_nonneg_left _ hT
      nlinarith only [hB u, hn (D u)]
    _ = _ := (mul_assoc ..).symm

private theorem control_skew_part (j : F →ₗ[ℝ] V) (W L Z : Module.End ℝ F) (h : L = W+Z)
    (hb : ∃ k ≥ (0:ℝ), ∀ u, ‖j (Z u)‖ ≤ k*‖j u‖) :
    ∃ k ≥ (0:ℝ), ∀ u, ‖j (W u)‖ ≤ ‖j (L u)‖ + k*‖j u‖ := by
  obtain ⟨k,hk,hZ⟩ := hb
  refine ⟨k,hk,fun u => ?_⟩
  have e : j (W u) = j (L u) - j (Z u) := by rw [h,LinearMap.add_apply,map_add,add_sub_cancel_right]
  rw [e]
  exact (norm_sub_le ..).trans (add_le_add_right (hZ u) _)

end Hilbert

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) [IsFiniteMeasure g.vol]

/-- Smooth first-order operators are bounded by the graph norm of the framed Dirac operator. -/
theorem firstOrder_graph (hdiv : DivergenceIdentity g) (B : Fin 3 → C^∞⟮I,M;ℝ⟯)
    {A : Operator I M} (hA : A ∈ firstOrder g.frame) :
    ∃ K ≥ (0:ℝ), ∀ u : Section I M,
      ‖toL2 g.vol (A u)‖ ≤ K*(‖toL2 g.vol u‖ + ‖toL2 g.vol (dirac g.frame B u)‖) := by
  have controlled {S : Operator I M} (h : S ∈ firstOrder g.frame) :
      Controlled (toL2 g.vol) (d g.frame) S :=
    fun J hu _ ht hd => order_bound g.vol g.frame h J hu ht hd
  let D : Operator I M := dirac g.frame B
  let L (i : Fin 3) := transport g.frame B (axis i)
  let R : Operator I M := D*D + ∑ i, L i * L i
  have hr : R ∈ firstOrder g.frame := by
    dsimp only [R,D,L]
    exact elliptic_remainder g.frame B
  apply control_derivatives (toL2 g.vol) D A R (d g.frame) L
  · exact controlled hA
  · exact controlled hr
  · exact energy_identity (toL2 g.vol) D L (dirac_symm g hdiv B) (fun i => transport_skew B (axis i) g hdiv)
  · intro i
    obtain ⟨z,hz⟩ := transport_expansion g.frame B (axis i)
    rw [axis_derivative] at hz
    exact control_skew_part (toL2 g.vol) _ _ (mult z) hz (norm_mult_bound g.vol z)

end Submission.Lib.FramedDiracContinuation
