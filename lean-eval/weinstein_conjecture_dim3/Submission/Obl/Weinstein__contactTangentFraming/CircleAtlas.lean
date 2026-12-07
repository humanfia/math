import Submission.Lib.TangentCircle
import Submission.Obl.Weinstein__contactTangentFraming.LocalAxes

namespace Submission.Obl.Weinstein__contactTangentFraming

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ReebFlow
open Set Bundle Function Filter Module
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] {a : OneForm I (M := M)} {da : TwoForm I (M := M)}

namespace PlaneAtlas

variable (A : PlaneAtlas a da ι)

/-- Local tangent coordinates in the transverse direction and oriented horizontal basis. -/
def toTangent (i : ι) (x : M) : (Fin 3 → ℝ) →ₗ[ℝ] TangentSpace I x :=
  (Pi.basisFun ℝ (Fin 3)).constr ℝ ![A.T x, A.P i x, A.Q i x]

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem toTangent_apply (i : ι) (x : M) (v : Fin 3 → ℝ) :
    A.toTangent i x v = v 0 • A.T x + v 1 • A.P i x + v 2 • A.Q i x := by
  simp [toTangent, Basis.constr_apply_fintype, Fin.sum_univ_three, add_assoc]

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem toTangent_smooth (i : ι) (k : Fin 3) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, A.toTangent i x ((Pi.basisFun ℝ (Fin 3)) k)⟩ : TangentBundle I M)) (A.U i) := by
  simp only [toTangent, Basis.constr_basis]
  fin_cases k
  exacts [A.T.contMDiff.contMDiffOn, A.smooth_P i, A.smooth_Q i]

variable [Fact (finrank ℝ E = 3)]

private theorem independent_axes (h : IsContactForm3 I a da) (i : ι) (x : M) (hx : x ∈ A.U i) :
    LinearIndependent ℝ ![A.T x, A.P i x, A.Q i x] := by
  apply (contactVolume_ne_zero_iff h x _).1
  simp [contactVolume, A.transversal, (A.horizontal i x hx).1, (A.horizontal i x hx).2,
    (A.positive i x hx).ne']

theorem toTangent_injective (h : IsContactForm3 I a da) (i : ι) (x : M) (hx : x ∈ A.U i) :
    Injective (A.toTangent i x) := by
  apply (Pi.basisFun ℝ (Fin 3)).injective_constr_of_linearIndependent
  exact A.independent_axes h i x hx

private def dot (x : M) (u v : TangentSpace I x) : ℝ := ⟪A.D x u, A.D x v⟫

omit [FiniteDimensional ℝ E] [T2Space M] [Fact (finrank ℝ E = 3)] in
private theorem dot_orth (i : ι) (x : M) (hx : x ∈ A.U i) :
    A.dot x (A.P i x) (A.P i x) = 1 ∧ A.dot x (A.Q i x) (A.Q i x) = 1 ∧
    A.dot x (A.P i x) (A.Q i x) = 0 ∧ A.dot x (A.Q i x) (A.P i x) = 0 := by
  obtain ⟨hp, hq, hpq⟩ := A.orthonormal i x hx
  exact ⟨by simp [dot, hp], by simp [dot, hq], hpq, (real_inner_comm _ _).trans hpq⟩

/-- Recover both horizontal coordinates by taking scalar products with the local axes. -/
private theorem horizontal_expansion (h : IsContactForm3 I a da) (i : ι) (x : M)
    (hx : x ∈ A.U i) (w : TangentSpace I x) (hw : a x w = 0) :
    w = A.dot x (A.P i x) w • A.P i x + A.dot x (A.Q i x) w • A.Q i x := by
  let : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  have hdim : finrank ℝ (TangentSpace I x) = 3 := Fact.out (p := finrank ℝ E = 3)
  let b := basisOfLinearIndependentOfCardEqFinrank (A.independent_axes h i x hx) (by simpa using hdim.symm)
  have hb : ⇑b = ![A.T x, A.P i x, A.Q i x] := coe_basisOfLinearIndependentOfCardEqFinrank ..
  let r := b.repr w
  have hh : r 0 • A.T x + r 1 • A.P i x + r 2 • A.Q i x = w := by
    simpa [r, Fin.sum_univ_three, hb, add_assoc] using b.sum_repr w
  have hr := congrArg (a x) hh
  simp only [map_add, map_smul, smul_eq_mul, A.transversal, mul_one, (A.horizontal i x hx).1,
    (A.horizontal i x hx).2, mul_zero, add_zero, hw] at hr
  have he : r 1 • A.P i x + r 2 • A.Q i x = w := by simpa [hr] using hh
  obtain ⟨hpp, hqq, hpq, hqp⟩ := A.dot_orth i x hx
  unfold dot at *
  rw [← he]
  simp only [map_add, map_smul, inner_add_right, real_inner_smul_right, hpp, hqq, hpq, hqp,
    mul_one, mul_zero, add_zero, zero_add]

/-- The circle-valued transition taking coordinates in chart i to coordinates in chart j. -/
def phase (i j : ι) (x : M) : ℂ :=
  ⟨A.dot x (A.P j x) (A.P i x), A.dot x (A.Q j x) (A.P i x)⟩

omit [FiniteDimensional ℝ E] [T2Space M] [Fact (finrank ℝ E = 3)] in
theorem smooth_phase (i j : ι) :
    ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (A.phase i j) (A.U i ∩ A.U j) := by
  have inner_smooth {s : Set M} {X Y : M → EuclideanSpace ℝ (Fin A.n)}
      (hX : ContMDiffOn I 𝓘(ℝ, _) ∞ X s) (hY : ContMDiffOn I 𝓘(ℝ, _) ∞ Y s) :
      ContMDiffOn I 𝓘(ℝ) ∞ (fun x => ⟪X x, Y x⟫) s :=
    ((innerSL ℝ).contMDiff.comp_contMDiffOn hX).clm_apply hY
  have hPi := (A.smooth_image (A.smooth_P i)).mono (show A.U i ∩ A.U j ⊆ A.U i from inter_subset_left)
  have hre := inner_smooth ((A.smooth_image (A.smooth_P j)).mono inter_subset_right) hPi
  have him := inner_smooth ((A.smooth_image (A.smooth_Q j)).mono inter_subset_right) hPi
  exact Complex.equivRealProdCLM.symm.toContinuousLinearMap.contMDiff.comp_contMDiffOn (hre.prodMk_space him)

private theorem phase_components (h : IsContactForm3 I a da) (i j : ι) (x : M)
    (hx : x ∈ A.U i ∩ A.U j) :
    let g := A.phase i j x
    g.re ^ 2 + g.im ^ 2 = 1 ∧
      A.P i x = g.re • A.P j x + g.im • A.Q j x ∧
      A.Q i x = (-g.im) • A.P j x + g.re • A.Q j x := by
  let r := A.dot x (A.P j x) (A.P i x)
  let s := A.dot x (A.Q j x) (A.P i x)
  let t := A.dot x (A.P j x) (A.Q i x)
  let u := A.dot x (A.Q j x) (A.Q i x)
  have hp : A.P i x = r • A.P j x + s • A.Q j x :=
    A.horizontal_expansion h j x hx.2 _ (A.horizontal i x hx.1).1
  have hq : A.Q i x = t • A.P j x + u • A.Q j x :=
    A.horizontal_expansion h j x hx.2 _ (A.horizontal i x hx.1).2
  have hdot (r s t u : ℝ) :
      A.dot x (r • A.P j x + s • A.Q j x) (t • A.P j x + u • A.Q j x) = r*t + s*u := by
    obtain ⟨hpp, hqq, hpq, hqp⟩ := A.dot_orth j x hx.2
    unfold dot at *
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hpp, hqq, hpq, hqp, mul_zero, mul_one, zero_add, add_zero]
    ring
  obtain ⟨hr, hu, horth, -⟩ := A.dot_orth i x hx.1
  rw [hp, hdot] at hr
  rw [hq, hdot] at hu
  rw [hp, hq, hdot] at horth
  have harea := A.positive i x hx.1
  rw [hp, hq] at harea
  have harea' : 0 < (r*u-s*t) * da x (A.P j x) (A.Q j x) := by
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      exteriorDerivative_apply_self h.1, exteriorDerivative_skew h.1 x (A.Q j x) (A.P j x),
      mul_zero, zero_add, add_zero] at harea
    linarith only [harea]
  have hdet : 0 < r*u - s*t := pos_of_mul_pos_left harea' (A.positive j x hx.2).le
  have hL : (r*u-s*t)^2 + (r*t+s*u)^2 = (r*r+s*s)*(t*t+u*u) := by ring
  rw [hr, hu, horth] at hL
  have hdet1 : r*u-s*t = 1 := by nlinarith only [hdet, hL]
  have ht : t = -s := by linear_combination r * horth - s * hdet1 - t * hr
  have hu' : u = r := by linear_combination s * horth + r * hdet1 - u * hr
  rw [ht, hu'] at hq
  exact ⟨by simpa [phase, r, s, sq] using hr, hp, hq⟩

theorem phase_norm (h : IsContactForm3 I a da) (i j : ι) (x : M) (hx : x ∈ A.U i ∩ A.U j) :
    ‖A.phase i j x‖ = 1 := by
  have hv := (A.phase_components h i j x hx).1
  rw [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq, hv, Real.sqrt_one]

theorem phase_change (h : IsContactForm3 I a da) (i j : ι) (x : M) (hx : x ∈ A.U i ∩ A.U j)
    (v : Fin 3 → ℝ) :
    A.toTangent j x ![v 0, (A.phase i j x * ⟨v 1, v 2⟩).re, (A.phase i j x * ⟨v 1, v 2⟩).im] =
    A.toTangent i x v := by
  obtain ⟨-, hp, hq⟩ := A.phase_components h i j x hx
  simp only [toTangent_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Complex.mul_re, Complex.mul_im]
  rw [hp, hq]
  module

omit [FiniteDimensional ℝ E] [T2Space M] [Fact (finrank ℝ E = 3)] in
theorem phase_self (i : ι) (x : M) (hx : x ∈ A.U i) : A.phase i i x = 1 := by
  have hd := A.dot_orth i x hx
  exact Complex.ext hd.1 hd.2.2.2

theorem phase_cocycle (h : IsContactForm3 I a da) (i j k : ι) (x : M)
    (hx : x ∈ A.U i ∩ A.U j ∩ A.U k) : A.phase j k x * A.phase i j x = A.phase i k x := by
  let w (z : ℂ) : Fin 3 → ℝ := ![0, z.re, z.im]
  have hc (i j : ι) (hy : x ∈ A.U i ∩ A.U j) (z : ℂ) :
      A.toTangent j x (w (A.phase i j x * z)) = A.toTangent i x (w z) :=
    A.phase_change h i j x hy (w z)
  have h₁ := hc i j hx.1 1
  have h₂ := hc j k ⟨hx.1.2, hx.2⟩ (A.phase i j x)
  have h₃ := hc i k ⟨hx.1.1, hx.2⟩ 1
  simp only [mul_one] at h₁ h₃
  have he := A.toTangent_injective h k x hx.2 (h₂.trans (h₁.trans h₃.symm))
  exact Complex.ext (congrFun he 1) (congrFun he 2)

end PlaneAtlas

open Submission.Lib.TangentCircle

/-- The tangent bundle of a compact contact three-manifold has circle transition functions,
acting by rotations about a fixed transverse axis. -/
theorem exists_tangent_circle_cocycle [CompactSpace M] [Fact (finrank ℝ E = 3)]
    (h : IsContactForm3 I a da) : ∃ c : CircleCocycle I M, c.PresentsTangent := by
  obtain ⟨n, ⟨A⟩⟩ := exists_planeAtlas h
  let c : CircleCocycle I M := ⟨n, A.U, A.isOpen, A.cover, A.phase, A.smooth_phase,
    A.phase_norm h, A.phase_self, A.phase_cocycle h⟩
  exact ⟨c, A.toTangent, A.toTangent_injective h, A.toTangent_smooth, fun i j x hx v => by
    simpa [axialRotation, Complex.mul_re, Complex.mul_im, add_comm] using A.phase_change h i j x hx v⟩

end
end Submission.Obl.Weinstein__contactTangentFraming
