import Submission.Lib.SurgeryVertex
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.Prism

/-! The product of two circle length forms and a sphere area form, including
a smooth expression for the area across changes of pivot in the frozen rows. -/

namespace Submission.Obl.Surgery__stationaryMeridianMoment.MeridianForm

open Submission.Lib.SurgeryVertex
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.Prism
open scoped ContDiff

noncomputable section

abbrev Target := Plane × Plane × Space
abbrev Four (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  X [⋀^Fin 4]→L[ℝ] ℝ

-- Coordinate determinant as in o050/x0157, RoundLink/LinkPrimitive.lean.
def det (n : ℕ) : Local n [⋀^Fin n]→L[ℝ] ℝ :=
  ⟨⟨Matrix.detRowAlternating.toMultilinearMap, by
    change Continuous (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ)
    fun_prop⟩, Matrix.detRowAlternating.map_eq_zero_of_eq'⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def wedge (a b c d : X →L[ℝ] ℝ) : Four X :=
  (det 4).compContinuousLinearMap (ContinuousLinearMap.pi ![a,b,c,d])

theorem wedge_apply (a b c d : X →L[ℝ] ℝ) (v : Fin 4 → X) :
    wedge a b c d v =
      (Matrix.of fun i j ↦ (![a,b,c,d] i) (v j)).det := by
  rw [← Matrix.det_transpose]
  rfl

private def assemble {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] : (Fin 4 → Y →L[ℝ] ℝ) →L[ℝ] (Y →L[ℝ] Local 4) :=
  LinearMap.toContinuousLinearMap {
    toFun := ContinuousLinearMap.pi
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

theorem smooth_wedge {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {a b c d : X → Y →L[ℝ] ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) :
    ContDiff ℝ ∞ (fun x ↦ wedge (a x) (b x) (c x) (d x)) := by
  have hp : ContDiff ℝ ∞ (fun x ↦ (![a x,b x,c x,d x] : Fin 4 → Y →L[ℝ] ℝ)) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> assumption
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact ((ContinuousAlternatingMap.analyticAt_compContinuousLinearMapCLM (ι := Fin 4) (G := ℝ) _).contDiffAt.comp x
    (assemble.contDiff.comp hp).contDiffAt).clm_apply (contDiffAt_const (c := det 4))

def fstC : Target →L[ℝ] Plane := ContinuousLinearMap.fst ℝ _ _
def sndC : Target →L[ℝ] Plane := (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
def sph : Target →L[ℝ] Space := (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)

def phase (L : Target →L[ℝ] Plane) (p : Target) := (circleRow (L p)).comp L
def proj (i : Fin 3) := (EuclideanSpace.proj i).comp sph

theorem smooth_phase (L : Target →L[ℝ] Plane) : ContDiff ℝ ∞ (phase L) := by
  unfold phase circleRow
  apply ContDiff.clm_comp _ contDiff_const
  exact (contDiff_const (c := (2*Real.pi)⁻¹)).smul ((((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.comp L.contDiff).smul
    contDiff_const).sub (((EuclideanSpace.proj 1).contDiff.comp L.contDiff).smul contDiff_const))

def minor (i j : Fin 3) (p : Target) : Four Target :=
  wedge (phase fstC p) (phase sndC p) (proj i) (proj j)

def form (p : Target) : Four Target :=
  (4*Real.pi)⁻¹ • ((sph p 0) • minor 1 2 p + (sph p 1) • minor 2 0 p + (sph p 2) • minor 0 1 p)

theorem smooth_form : ContDiff ℝ ∞ form := by
  have hm (i j : Fin 3) : ContDiff ℝ ∞ (minor i j) :=
    smooth_wedge (smooth_phase _) (smooth_phase _) contDiff_const contDiff_const
  have hp (i : Fin 3) : ContDiff ℝ ∞ (fun p ↦ sph p i) :=
    (EuclideanSpace.proj i).contDiff.comp sph.contDiff
  exact (contDiff_const (c := (4*Real.pi)⁻¹)).smul ((((hp 0).smul (hm 1 2)).add ((hp 1).smul (hm 2 0))).add
    ((hp 2).smul (hm 0 1)))

-- The two by two minor of the pivot rows is the intrinsic sphere area.
-- Adapted from o050/x0157, RoundLink/IntrinsicLink.lean.
theorem sphere_minor (p a b : Space) :
    sphereRows p 0 a * sphereRows p 1 b - sphereRows p 0 b * sphereRows p 1 a =
      (4*Real.pi)⁻¹ * (p 0 * (a 1*b 2 - b 1*a 2) +
        p 1 * (a 2*b 0 - b 2*a 0) + p 2 * (a 0*b 1 - b 0*a 1)) := by
  by_cases h : p 0 = 0
  · by_cases k : p 1 = 0 <;> simp [sphereRows,h,k] <;> field_simp <;> ring
  · simp [sphereRows,h]
    field_simp
    ring

private def expander (a b : Fin 4 → ℝ) (m : Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 4, (-1:ℝ)^i.val * a i *
    ∑ j : Fin 3, (-1:ℝ)^j.val * b (i.succAbove j) *
      m (i.succAbove (j.succAbove 0)) (i.succAbove (j.succAbove 1))

private theorem expand (a b c d : X →L[ℝ] ℝ) (v : Fin 4 → X) :
    wedge a b c d v = expander (fun i ↦ a (v i)) (fun i ↦ b (v i))
      (fun i j ↦ c (v i)*d (v j)-c (v j)*d (v i)) := by
  rw [wedge_apply, Matrix.det_succ_row_zero]
  simp only [Matrix.det_succ_row_zero (n := 2), Matrix.det_fin_two, Matrix.submatrix_apply]
  rfl

private theorem proj_apply (i : Fin 3) (v : Target) : proj i v = sph v i := rfl

theorem form_eq (p : Target) : form p =
    wedge (phase fstC p) (phase sndC p) ((sphereRows (sph p) 0).comp sph)
      ((sphereRows (sph p) 1).comp sph) := by
  ext v
  simp only [form, minor, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.add_apply, smul_eq_mul, expand, ContinuousLinearMap.comp_apply,
    sphere_minor, proj_apply, expander,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

variable {n : ℕ}

def read (a b : Local n → Plane) (v : Local n → Space) (x : Local n) : Target :=
  (a x, b x, v x)

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 800000 in
theorem pull_rows {a b : Local n → Plane} {v : Local n → Space} {x : Local n}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (hv : DifferentiableAt ℝ v x) :
    pull (read a b v) form x = wedge (pullCircle a x) (pullCircle b x)
      (pullSphere v x 0) (pullSphere v x 1) := by
  have hbc : HasFDerivAt (fun y ↦ (b y,v y))
      ((fderiv ℝ b x).prod (fderiv ℝ v x)) x := hb.hasFDerivAt.prodMk hv.hasFDerivAt
  have habc : HasFDerivAt (fun y ↦ (a y,b y,v y))
      ((fderiv ℝ a x).prod ((fderiv ℝ b x).prod (fderiv ℝ v x))) x :=
    ha.hasFDerivAt.prodMk hbc
  unfold pull
  rw [form_eq, show fderiv ℝ (read a b v) x = _ from habc.fderiv]
  let L := (fderiv ℝ a x).prod ((fderiv ℝ b x).prod (fderiv ℝ v x))
  let t := read a b v x
  let B := ContinuousLinearMap.pi ![phase fstC t, phase sndC t,
    (sphereRows (sph t) 0).comp sph, (sphereRows (sph t) 1).comp sph]
  let C := ContinuousLinearMap.pi ![pullCircle a x, pullCircle b x, pullSphere v x 0,
    pullSphere v x 1]
  have h : B.comp L = C := by
    apply ContinuousLinearMap.ext
    intro y
    funext i
    fin_cases i <;> rfl
  change (det 4).compContinuousLinearMap (B.comp L) = (det 4).compContinuousLinearMap C
  rw [h]

open Filter Module Submodule
open scoped Topology RealInnerProductSpace

theorem vanish_of_dim {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {k : ℕ} (h : finrank ℝ Y < k)
    (a : Y [⋀^Fin k]→L[ℝ] ℝ) : a = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  exact a.toAlternatingMap.map_linearDependent v (fun hv ↦
    (by simpa using hv.fintype_card_le_finrank : k ≤ finrank ℝ Y).not_gt h)

private theorem tangent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : X → E} {x : X} (hf : DifferentiableAt ℝ f x) (hu : ∀ᶠ y in 𝓝 x, ‖f y‖ = 1)
    (v : X) : fderiv ℝ f x v ∈ (ℝ ∙ f x)ᗮ := by
  have he : (fun y ↦ ‖f y‖^2) =ᶠ[𝓝 x] fun _ ↦ (1:ℝ) := hu.mono fun y h ↦ by simp [h]
  have hD := hf.hasFDerivAt.norm_sq.fderiv
  rw [he.fderiv_eq, (hasFDerivAt_const (1:ℝ) x).fderiv] at hD
  have hz := congrArg (fun A : X →L[ℝ] ℝ ↦ A v) hD
  rw [mem_orthogonal_singleton_iff_inner_right]
  change 0 = 2 • inner ℝ (f x) (fderiv ℝ f x v) at hz
  simp only [two_smul] at hz
  linarith


def UnitValues (p : Target) : Prop := ‖p.1‖ = 1 ∧ ‖p.2.1‖ = 1 ∧ ‖p.2.2‖ = 1

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 800000 in
/-- The differential of a triplet of unit directions takes values in a
product of two tangent lines and a tangent plane. -/
theorem unit_closed {f : X → Target} {x : X} (hf : ContDiffAt ℝ ∞ f x)
    (hu : ∀ᶠ y in 𝓝 x, UnitValues (f y)) : extDeriv (pull f form) x = 0 := by
  rw [extDeriv_pull hf smooth_form.contDiffAt]
  let a := fstC (f x)
  let b := sndC (f x)
  let c := sph (f x)
  let T := (ℝ ∙ a)ᗮ × (ℝ ∙ b)ᗮ × (ℝ ∙ c)ᗮ
  let inc : T →L[ℝ] Target := (ℝ ∙ a)ᗮ.subtypeL.prodMap
    ((ℝ ∙ b)ᗮ.subtypeL.prodMap (ℝ ∙ c)ᗮ.subtypeL)
  have hv {E : Type} [NormedAddCommGroup E] {w : E} (h : ‖w‖ = 1) : w ≠ 0 :=
    norm_ne_zero_iff.mp (h.trans_ne one_ne_zero)
  have hfa : Fact (finrank ℝ Plane = 1 + 1) := ⟨by simp [Plane]⟩
  have hfc : Fact (finrank ℝ Space = 2 + 1) := ⟨by simp [Space]⟩
  have hd : finrank ℝ T < 5 := by
    dsimp only [T]
    rw [finrank_prod, finrank_prod, finrank_orthogonal_span_singleton (n := 1) (v := a)
      (hv hu.self_of_nhds.1), finrank_orthogonal_span_singleton (n := 1) (v := b)
      (hv hu.self_of_nhds.2.1), finrank_orthogonal_span_singleton (n := 2) (v := c)
      (hv hu.self_of_nhds.2.2)]
    decide
  let D := fderiv ℝ f x
  have H {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L : Target →L[ℝ] E)
      (h : ∀ᶠ y in 𝓝 x, ‖L (f y)‖ = 1) (v : X) : L (D v) ∈ (ℝ ∙ L (f x))ᗮ := by
    have he := tangent (f := L ∘ f) (L.differentiableAt.comp x (hf.differentiableAt (by simp))) h v
    simpa [D, fderiv_comp x L.differentiableAt (hf.differentiableAt (by simp)), L.fderiv] using he
  let g (v : X) : T :=
    (⟨_,H fstC (hu.mono fun _ h ↦ h.1) v⟩,
     ⟨_,H sndC (hu.mono fun _ h ↦ h.2.1) v⟩,
     ⟨_,H sph (hu.mono fun _ h ↦ h.2.2) v⟩)
  apply ContinuousAlternatingMap.ext
  intro v
  exact congrArg (fun A : T [⋀^Fin 5]→L[ℝ] ℝ ↦ A (fun i ↦ g (v i)))
    (vanish_of_dim hd ((extDeriv form (f x)).compContinuousLinearMap inc))

end
end Submission.Obl.Surgery__stationaryMeridianMoment.MeridianForm
