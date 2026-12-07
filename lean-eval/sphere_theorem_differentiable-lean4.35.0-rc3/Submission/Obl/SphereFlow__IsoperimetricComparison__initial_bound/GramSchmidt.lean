import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.ExteriorDual
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.PartialChart

open Set Filter Bundle
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

open Submission.Obl.constant_curvature_sphere

lemma gramSchmidt_algebra {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (u v : W) {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (ha2 : a ^ 2 = inner ℝ u u)
    (hr2 : r ^ 2 = inner ℝ u u * inner ℝ v v - inner ℝ u v ^ 2) :
    let X := a⁻¹ • u
    let Y := (a / r) • v - (inner ℝ u v / (a * r)) • u
    (inner ℝ X X = 1 ∧ inner ℝ Y Y = 1 ∧ inner ℝ X Y = 0) ∧
      inner ℝ u X * inner ℝ v Y - inner ℝ u Y * inner ℝ v X = r := by
  dsimp only
  have hva : inner ℝ v u = inner ℝ u v := real_inner_comm u v
  have he : a ^ 2 * inner ℝ v v - inner ℝ u v ^ 2 = r ^ 2 := by
    rw [ha2]
    exact hr2.symm
  have he' := congrArg (fun z : ℝ => a ^ 2 * z) he
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hva]
  rw [← ha2]
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · field_simp
    · field_simp
      nlinarith [he']
    · field_simp
      ring
  · field_simp
    nlinarith [he']

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

noncomputable def gramSchmidtFirst (P : (x : M) → TangentSpace I x) (x : M) : TangentSpace I x :=
  (Real.sqrt (inner ℝ (P x) (P x)))⁻¹ • P x

noncomputable def gramSchmidtDensity (P Q : (x : M) → TangentSpace I x) (x : M) : ℝ :=
  Real.sqrt (inner ℝ (P x) (P x) * inner ℝ (Q x) (Q x) - inner ℝ (P x) (Q x) ^ 2)

noncomputable def gramSchmidtSecond (P Q : (x : M) → TangentSpace I x) (x : M) : TangentSpace I x :=
  (Real.sqrt (inner ℝ (P x) (P x)) / gramSchmidtDensity P Q x) • Q x -
    (inner ℝ (P x) (Q x) / (Real.sqrt (inner ℝ (P x) (P x)) * gramSchmidtDensity P Q x)) • P x

theorem contMDiffOn_gramSchmidt {U : Set M} (hU : IsOpen U)
    {P Q : (x : M) → TangentSpace I x}
    (hP : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (P x)) U)
    (hQ : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (Q x)) U)
    (hpos : ∀ x ∈ U, 0 < inner ℝ (P x) (P x))
    (hdet : ∀ x ∈ U, 0 < inner ℝ (P x) (P x) * inner ℝ (Q x) (Q x) - inner ℝ (P x) (Q x) ^ 2) :
    ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (gramSchmidtFirst P x)) U ∧
      ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (gramSchmidtSecond P Q x)) U := by
  have hPP := contMDiffOn_inner_fields hU hP hP
  have hQQ := contMDiffOn_inner_fields hU hQ hQ
  have hPQ := contMDiffOn_inner_fields hU hP hQ
  have ha : ContMDiffOn I 𝓘(ℝ) ∞ (fun x => Real.sqrt (inner ℝ (P x) (P x))) U := by
    intro x hx
    exact ((Real.contDiffAt_sqrt (hpos x hx).ne').contMDiffAt.comp_contMDiffWithinAt x (hPP x hx))
  have hr : ContMDiffOn I 𝓘(ℝ) ∞ (gramSchmidtDensity P Q) U := by
    intro x hx
    exact ((Real.contDiffAt_sqrt (hdet x hx).ne').contMDiffAt.comp_contMDiffWithinAt x
      ((hPP.mul hQQ |>.sub (hPQ.pow 2)) x hx))
  have hane (x : M) (hx : x ∈ U) : Real.sqrt (inner ℝ (P x) (P x)) ≠ 0 :=
    (Real.sqrt_pos.mpr (hpos x hx)).ne'
  have hrne (x : M) (hx : x ∈ U) : gramSchmidtDensity P Q x ≠ 0 :=
    (Real.sqrt_pos.mpr (hdet x hx)).ne'
  constructor
  · exact (ha.inv₀ hane).smul_section hP
  · exact ((ha.div₀ hr hrne).smul_section hQ).sub_section
      ((hPQ.div₀ (ha.mul hr) (fun x hx => mul_ne_zero (hane x hx) (hrne x hx))).smul_section hP)

noncomputable def gramSchmidtFrame {U : Set M} (hU : IsOpen U)
    {P Q : (x : M) → TangentSpace I x}
    (hP : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (P x)) U)
    (hQ : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (Q x)) U)
    (hpos : ∀ x ∈ U, 0 < inner ℝ (P x) (P x))
    (hdet : ∀ x ∈ U, 0 < inner ℝ (P x) (P x) * inner ℝ (Q x) (Q x) - inner ℝ (P x) (Q x) ^ 2) :
    SurfaceFrame (I := I) U where
  first := gramSchmidtFirst P
  second := gramSchmidtSecond P Q
  smooth_first := (contMDiffOn_gramSchmidt hU hP hQ hpos hdet).1
  smooth_second := (contMDiffOn_gramSchmidt hU hP hQ hpos hdet).2
  orthonormal x hx := (gramSchmidt_algebra (P x) (Q x)
    (Real.sqrt_pos.mpr (hpos x hx)) (Real.sqrt_pos.mpr (hdet x hx))
    (Real.sq_sqrt (hpos x hx).le) (Real.sq_sqrt (hdet x hx).le)).1

theorem gramSchmidtFrame_det {U : Set M} (hU : IsOpen U)
    {P Q : (x : M) → TangentSpace I x}
    (hP : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (P x)) U)
    (hQ : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (Q x)) U)
    (hpos : ∀ x ∈ U, 0 < inner ℝ (P x) (P x))
    (hdet : ∀ x ∈ U, 0 < inner ℝ (P x) (P x) * inner ℝ (Q x) (Q x) - inner ℝ (P x) (Q x) ^ 2)
    {x : M} (hx : x ∈ U) :
    frameDet (gramSchmidtFrame hU hP hQ hpos hdet) x (P x) (Q x) = gramSchmidtDensity P Q x :=
  (gramSchmidt_algebra (P x) (Q x)
    (Real.sqrt_pos.mpr (hpos x hx)) (Real.sqrt_pos.mpr (hdet x hx))
    (Real.sq_sqrt (hpos x hx).le) (Real.sq_sqrt (hdet x hx).le)).2

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
