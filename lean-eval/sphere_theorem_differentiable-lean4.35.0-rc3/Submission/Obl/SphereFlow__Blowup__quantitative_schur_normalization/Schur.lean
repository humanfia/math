import Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization.SecondDerivative
import Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization.LocalFrame
import Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi

/-!
# Quantitative Schur estimate

On a compact manifold, let every sectional curvature at each point be `ε`-close to a number
and let the second covariant derivative of curvature be bounded by `C`.

* Compact interpolation (x0319's `tensor_derivative_bound`) applied to the round defect
  `Rm ⊗ I - I ⊗ Rm` shows that `∇_u Rm` is close to `I` times any sectional derivative `∇_u K`.
* The second Bianchi identity, in three orthonormal directions, makes all sectional
  derivatives small.
* The differential of the scalar curvature is the double trace of `∇ Rm` in a local orthonormal
  frame (accepted o104's `double_trace_drm`), hence small.
-/

open Bundle Function Finset Set Filter
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.SystemGeometry
open Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi
open LeanEval.Geometry.SphereTheorem

/-- Two orthonormal vectors orthogonal to a given one, in dimension at least three. -/
lemma exists_orthonormal_pair_orthogonal {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (hn : 3 ≤ Module.finrank ℝ V) (u : V) :
    ∃ v w : V, inner ℝ v v = 1 ∧ inner ℝ w w = 1 ∧ inner ℝ v w = 0 ∧
      inner ℝ u v = 0 ∧ inner ℝ u w = 0 := by
  let K : Submodule ℝ V := (ℝ ∙ u)ᗮ
  have h1 : Module.finrank ℝ (ℝ ∙ u) ≤ 1 := by
    simpa using finrank_span_le_card (R := ℝ) ({u} : Set V)
  have h2 : Module.finrank ℝ (ℝ ∙ u) + Module.finrank ℝ K = Module.finrank ℝ V :=
    Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
  have hK : 2 ≤ Module.finrank ℝ K := by omega
  let b := stdOrthonormalBasis ℝ K
  let i0 : Fin (Module.finrank ℝ K) := ⟨0, by omega⟩
  let i1 : Fin (Module.finrank ℝ K) := ⟨1, by omega⟩
  have hb (i j : Fin (Module.finrank ℝ K)) :
      inner ℝ ((b i : K) : V) ((b j : K) : V) = if i = j then (1 : ℝ) else 0 := by
    rw [← Submodule.coe_inner]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  have h01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  refine ⟨(b i0 : V), (b i1 : V), by simpa using hb i0 i0, by simpa using hb i1 i1,
    by simpa [h01] using hb i0 i1, ?_, ?_⟩
  · exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b i0).2
  · exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b i1).2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [cov.ContMDiffCovariantDerivative ∞]

lemma curvatureTensor_vec (htor : cov.torsion = 0) (X Y Z W : Fields I M) :
    curvatureTensor cov htor ![X, Y, Z, W] = rm cov X Y Z W := rfl

/-- o104's covariant curvature derivative is the induced tensor derivative. -/
lemma drm_eq_tensor (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (A X Y Z W : Fields I M) (x : M) :
    drm cov A X Y Z W x =
      covariantTensorDerivative cov (curvatureTensor cov htor) (Fin.cons A ![X, Y, Z, W]) x := by
  rw [drm_eq cov hmet, covariantTensorDerivative_apply, Fin.sum_univ_four]
  have h0 : update ![X, Y, Z, W] 0 (fieldConnection cov A (![X, Y, Z, W] 0)) =
      ![nabla cov A X, Y, Z, W] := by
    funext i; fin_cases i <;> rfl
  have h1 : update ![X, Y, Z, W] 1 (fieldConnection cov A (![X, Y, Z, W] 1)) =
      ![X, nabla cov A Y, Z, W] := by
    funext i; fin_cases i <;> rfl
  have h2 : update ![X, Y, Z, W] 2 (fieldConnection cov A (![X, Y, Z, W] 2)) =
      ![X, Y, nabla cov A Z, W] := by
    funext i; fin_cases i <;> rfl
  have h3 : update ![X, Y, Z, W] 3 (fieldConnection cov A (![X, Y, Z, W] 3)) =
      ![X, Y, Z, nabla cov A W] := by
    funext i; fin_cases i <;> rfl
  rw [h0, h1, h2, h3, curvatureTensor_vec, curvatureTensor_vec, curvatureTensor_vec,
    curvatureTensor_vec, curvatureTensor_vec, dir_apply]
  ring

lemma unitRoundTensor_vec (a b c d : Fields I M) (x : M) :
    unitRoundTensor (I := I) ![a, b, c, d] x =
      inner ℝ (a x) (d x) * inner ℝ (b x) (c x) - inner ℝ (a x) (c x) * inner ℝ (b x) (d x) :=
  rfl

lemma unitRoundTensor_sectional (e f : Fields I M) (x : M)
    (he : inner ℝ (e x) (e x) = 1) (hf : inner ℝ (f x) (f x) = 1)
    (hef : inner ℝ (e x) (f x) = 0) :
    unitRoundTensor (I := I) ![e, f, f, e] x = 1 := by
  rw [unitRoundTensor_vec, he, hf, hef]
  norm_num

variable [CompactSpace M] {κ : Type} [Fintype κ] (F : SmoothSpanningFrame (I := I) (M := M) κ)

include F in
/-- Interpolation: the covariant derivative of curvature is, up to `η`, the round tensor times
any sectional derivative. -/
lemma derivative_round_comparison (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (C ε r η : ℝ) (hr : 0 < r) (hε : 0 ≤ ε) (hη : 4 * C / r + 2 * r * (32 * ε) ≤ η)
    (hddA : ∀ (X : Fin (4 + 1 + 1) → Fields I M) (x : M),
      (∀ i, inner ℝ (X i x) (X i x) = 1) →
      |covariantTensorDerivative cov (covariantTensorDerivative cov (curvatureTensor cov htor))
        X x| ≤ C)
    (hround : ∀ x : M, ∃ k : ℝ, ∀ a b : TangentSpace I x, inner ℝ a a = 1 →
      inner ℝ b b = 1 → inner ℝ a b = 0 →
      |Submission.Obl.constant_curvature_sphere.curvatureForm cov htor x a b b a - k| ≤ ε)
    (U : Fields I M) (XL : Fin 4 → Fields I M) (e f : Fields I M) (x : M)
    (hU : inner ℝ (U x) (U x) = 1) (hXL : ∀ i, inner ℝ (XL i x) (XL i x) = 1)
    (he : inner ℝ (e x) (e x) = 1) (hf : inner ℝ (f x) (f x) = 1)
    (hef : inner ℝ (e x) (f x) = 0) :
    |covariantTensorDerivative cov (curvatureTensor cov htor) (Fin.cons U XL) x -
      unitRoundTensor XL x *
        covariantTensorDerivative cov (curvatureTensor cov htor) (Fin.cons U ![e, f, f, e]) x| ≤
      η := by
  have hT : ∀ (X : Fin (4 + 4) → Fields I M) (y : M),
      (∀ i, inner ℝ (X i y) (X i y) = 1) → |roundDefect cov htor X y| ≤ 32 * ε := by
    intro X y hX
    obtain ⟨k, hk⟩ := hround y
    exact abs_roundDefect_le cov htor hmet y k ε hε hk X hX
  let Z : Fin (4 + 4) → Fields I M := Fin.append XL ![e, f, f, e]
  have hZL : (fun i => Z (Fin.castAdd 4 i)) = XL := funext fun i => Fin.append_left _ _ i
  have hZR : (fun j => Z (Fin.natAdd 4 j)) = ![e, f, f, e] :=
    funext fun j => Fin.append_right _ _ j
  have hR : ∀ j, inner ℝ ((![e, f, f, e] : Fin 4 → Fields I M) j x)
      ((![e, f, f, e] : Fin 4 → Fields I M) j x) = 1 := by
    intro j
    fin_cases j
    · exact he
    · exact hf
    · exact hf
    · exact he
  have hunit : ∀ i, inner ℝ ((Fin.cons U Z : Fin (4 + 4 + 1) → Fields I M) i x)
      ((Fin.cons U Z : Fin (4 + 4 + 1) → Fields I M) i x) = 1 := by
    intro i
    refine Fin.cases hU (fun j => ?_) i
    simp only [Fin.cons_succ]
    induction j using Fin.addCases with
    | left j => simpa only [Z, Fin.append_left] using hXL j
    | right j => simpa only [Z, Fin.append_right] using hR j
  have hb := tensor_derivative_bound F cov hmet (roundDefect cov htor) (32 * ε) (4 * C) r hr hT
    (second_roundDefect_bound cov F htor hmet C hddA) (Fin.cons U Z) x hunit
  rw [covariantTensorDerivative_roundDefect cov htor hmet, hZL, hZR,
    unitRoundTensor_sectional e f x he hf hef, mul_one] at hb
  exact hb.trans hη

include F in
/-- The second Bianchi identity makes every sectional derivative small. -/
lemma sectional_derivative_small (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hn : 3 ≤ Module.finrank ℝ E)
    (C ε r η : ℝ) (hr : 0 < r) (hε : 0 ≤ ε) (hη : 4 * C / r + 2 * r * (32 * ε) ≤ η)
    (hddA : ∀ (X : Fin (4 + 1 + 1) → Fields I M) (x : M),
      (∀ i, inner ℝ (X i x) (X i x) = 1) →
      |covariantTensorDerivative cov (covariantTensorDerivative cov (curvatureTensor cov htor))
        X x| ≤ C)
    (hround : ∀ x : M, ∃ k : ℝ, ∀ a b : TangentSpace I x, inner ℝ a a = 1 →
      inner ℝ b b = 1 → inner ℝ a b = 0 →
      |Submission.Obl.constant_curvature_sphere.curvatureForm cov htor x a b b a - k| ≤ ε)
    (U e f : Fields I M) (x : M)
    (hU : inner ℝ (U x) (U x) = 1)
    (he : inner ℝ (e x) (e x) = 1) (hf : inner ℝ (f x) (f x) = 1)
    (hef : inner ℝ (e x) (f x) = 0) :
    |covariantTensorDerivative cov (curvatureTensor cov htor) (Fin.cons U ![e, f, f, e]) x| ≤
      3 * η := by
  have hcomp := derivative_round_comparison cov F htor hmet C ε r η hr hε hη hddA hround
  obtain ⟨v, w, hv, hw, hvw, huv, huw⟩ := exists_orthonormal_pair_orthogonal
    (V := TangentSpace I x) hn (U x)
  obtain ⟨V, hV, hVx⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (I := I) v
  obtain ⟨W, hW, hWx⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (I := I) w
  let VV : Fields I M := ⟨V, hV⟩
  let WW : Fields I M := ⟨W, hW⟩
  have hVV : VV x = v := hVx
  have hWW : WW x = w := hWx
  have hv' : inner ℝ (VV x) (VV x) = 1 := by rw [hVV]; exact hv
  have hw' : inner ℝ (WW x) (WW x) = 1 := by rw [hWW]; exact hw
  have hvw' : inner ℝ (VV x) (WW x) = 0 := by rw [hVV, hWW]; exact hvw
  have hwv' : inner ℝ (WW x) (VV x) = 0 := by rw [real_inner_comm]; exact hvw'
  have huv' : inner ℝ (U x) (VV x) = 0 := by rw [hVV]; exact huv
  have huw' : inner ℝ (U x) (WW x) = 0 := by rw [hWW]; exact huw
  have hvu' : inner ℝ (VV x) (U x) = 0 := by rw [real_inner_comm]; exact huv'
  have hwu' : inner ℝ (WW x) (U x) = 0 := by rw [real_inner_comm]; exact huw'
  -- the second Bianchi identity in the directions `U`, `V`, `W`
  have hB := drm_bianchi cov htor U VV WW WW VV x
  rw [drm_eq_tensor cov htor hmet, drm_eq_tensor cov htor hmet,
    drm_eq_tensor cov htor hmet] at hB
  have hunit4 (a b c d : Fields I M) (ha : inner ℝ (a x) (a x) = 1)
      (hb : inner ℝ (b x) (b x) = 1) (hc : inner ℝ (c x) (c x) = 1)
      (hd : inner ℝ (d x) (d x) = 1) :
      ∀ i, inner ℝ ((![a, b, c, d] : Fin 4 → Fields I M) i x)
        ((![a, b, c, d] : Fin 4 → Fields I M) i x) = 1 := by
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  have h2 := hcomp VV ![WW, U, WW, VV] VV WW x hv' (hunit4 _ _ _ _ hw' hU hw' hv') hv' hw' hvw'
  have h3 := hcomp WW ![U, VV, WW, VV] VV WW x hw' (hunit4 _ _ _ _ hU hv' hw' hv') hv' hw' hvw'
  have h1 := hcomp U ![VV, WW, WW, VV] e f x hU (hunit4 _ _ _ _ hv' hw' hw' hv') he hf hef
  have hI2 : unitRoundTensor (I := I) ![WW, U, WW, VV] x = 0 := by
    rw [unitRoundTensor_vec, hwv', huv']
    ring
  have hI3 : unitRoundTensor (I := I) ![U, VV, WW, VV] x = 0 := by
    rw [unitRoundTensor_vec, huv', huw']
    ring
  rw [unitRoundTensor_sectional VV WW x hv' hw' hvw', one_mul] at h1
  rw [hI2, zero_mul, sub_zero] at h2
  rw [hI3, zero_mul, sub_zero] at h3
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

include F in
/-- The differential of the scalar curvature is small. -/
lemma scalar_derivative_small (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hn : 3 ≤ Module.finrank ℝ E)
    (C ε r η : ℝ) (hr : 0 < r) (hε : 0 ≤ ε) (hη : 4 * C / r + 2 * r * (32 * ε) ≤ η)
    (hddA : ∀ (X : Fin (4 + 1 + 1) → Fields I M) (x : M),
      (∀ i, inner ℝ (X i x) (X i x) = 1) →
      |covariantTensorDerivative cov (covariantTensorDerivative cov (curvatureTensor cov htor))
        X x| ≤ C)
    (hround : ∀ x : M, ∃ k : ℝ, ∀ a b : TangentSpace I x, inner ℝ a a = 1 →
      inner ℝ b b = 1 → inner ℝ a b = 0 →
      |Submission.Obl.constant_curvature_sphere.curvatureForm cov htor x a b b a - k| ≤ ε)
    (S : M → ℝ)
    (htrace : ∀ e : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x,
      (∀ i, ContMDiff I I.tangent ∞ (fun x : M => TotalSpace.mk' E x (e i x))) → ∀ x : M,
      (∀ i j, inner ℝ (e i x) (e j x) = if i = j then (1 : ℝ) else 0) →
      S x = ∑ i, ∑ j, inner ℝ (curv cov (e i) (e j) (e j) x) (e i x))
    (x : M) (v : TangentSpace I x) (hv : inner ℝ v v = 1) :
    |mvfderiv I S x v| ≤ (Module.finrank ℝ E : ℝ) ^ 2 * (3 * η) := by
  obtain ⟨e, he⟩ := exists_local_orthonormal_frame (I := I) (M := M) x
  obtain ⟨V, hV, hVx⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (I := I) v
  let VV : Fields I M := ⟨V, hV⟩
  have hVV : VV x = v := hVx
  have hdt := double_trace_drm cov htor hmet e x he VV
  have hs : ⇑(∑ i, ric cov e (e i) (e i)) =ᶠ[𝓝 x] S := by
    filter_upwards [he] with y hy
    rw [htrace (fun i => ⇑(e i)) (fun i => (e i).contMDiff) y hy]
    simp only [scalar_sum_apply, coe_ric cov htor]
    exact Finset.sum_comm
  have hd : dir VV (∑ i, ric cov e (e i) (e i)) x = mvfderiv I S x v := by
    rw [dir_apply, mvfderiv_germ hs, hVV]
  rw [hd] at hdt
  rw [← hdt]
  have hex : ∀ i, inner ℝ (e i x) (e i x) = 1 := fun i => by
    simpa using he.self_of_nhds i i
  have hterm : ∀ i k, |drm cov VV (e k) (e i) (e i) (e k) x| ≤ 3 * η := by
    intro i k
    by_cases hik : i = k
    · subst hik
      have h0 : drm cov VV (e i) (e i) (e i) (e i) x = 0 := by
        have := drm_first cov hmet VV (e i) (e i) (e i) (e i) x
        linarith
      rw [h0, abs_zero]
      have h3 : (0 : ℝ) ≤ |covariantTensorDerivative cov (curvatureTensor cov htor)
          (Fin.cons VV ![e i, e i, e i, e i]) x| := abs_nonneg _
      have hη0 : 0 ≤ η := by
        have hC : 0 ≤ 4 * C / r + 2 * r * (32 * ε) := by
          have h := hddA (fun _ => e i) x (fun _ => hex i)
          have hC0 : 0 ≤ C := (abs_nonneg _).trans h
          positivity
        linarith
      linarith
    · have hki : inner ℝ (e k x) (e i x) = 0 := by
        simpa [Ne.symm hik] using he.self_of_nhds k i
      rw [drm_eq_tensor cov htor hmet]
      exact sectional_derivative_small cov F htor hmet hn C ε r η hr hε hη hddA hround
        VV (e k) (e i) x (by rw [hVV]; exact hv) (hex k) (hex i) hki
  calc
    |∑ i, ∑ k, drm cov VV (e k) (e i) (e i) (e k) x| ≤
        ∑ i, ∑ k, |drm cov VV (e k) (e i) (e i) (e k) x| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E), 3 * η :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hterm i k
    _ = (Module.finrank ℝ E : ℝ) ^ 2 * (3 * η) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization
