-- Adapted from: here:o018
import Submission.Lib.FourierEllipticRegularity
import Submission.Lib.RealEllipticRegularity.SymbolBound

/-! # Real weak elliptic systems in coordinates -/

noncomputable section
namespace Submission.Lib.RealEllipticRegularity

open Set MeasureTheory Function Filter
open Submission.Lib.FourierEllipticRegularity
open scoped ContDiff Topology

variable {ι : Type*} [Fintype ι] {d : ℕ}

local notation "X" => CoordinateSpace d

def realVec (a : ι → ι → ℝ) (z : ι → ℝ) (i : ι) := ∑ l, a i l * z l

def complexMatrix (a : ι → ι → ℝ) : (ι → ℂ) →L[ℂ] (ι → ℂ) :=
  ContinuousLinearMap.pi fun i ↦ ∑ l, (a i l : ℂ) • ContinuousLinearMap.proj l

theorem complexMatrix_apply (a : ι → ι → ℝ) (z : ι → ℂ) (i : ι) :
    complexMatrix a z i = ∑ l, (a i l : ℂ) * z l := by
  simp [complexMatrix]

def complexMatrixL : (ι → ι → ℝ) →L[ℝ] ((ι → ℂ) →L[ℂ] (ι → ℂ)) :=
  LinearMap.toContinuousLinearMap {
    toFun := complexMatrix
    map_add' := by
      intro a b
      ext z i
      simp [complexMatrix_apply, add_mul, Finset.sum_add_distrib]
    map_smul' := by
      intro r a
      ext z i
      simp [complexMatrix_apply, Complex.real_smul, Finset.mul_sum, mul_assoc] }

def realPartL : (ι → ℂ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ Complex.reCLM.comp (ContinuousLinearMap.proj i)

def realInclusion : (ι → ℝ) →L[ℝ] (ι → ℂ) :=
  ContinuousLinearMap.pi fun i ↦ Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

def realTest (A : Fin d → X → ι → ι → ℝ) (B : X → ι → ι → ℝ)
    (v : X → ι → ℝ) (q : X → ℝ) (x : X) (i : ι) :=
  (∑ j, fderiv ℝ q x (EuclideanSpace.single j 1) * realVec (A j x) (v x) i) +
    q x * realVec (B x) (v x) i

def WeakRealSystem (A : Fin d → X → ι → ι → ℝ) (B : X → ι → ι → ℝ)
    (v : X → ι → ℝ) (U : Set X) : Prop :=
  ∀ (q : X → ℝ), ContDiff ℝ ∞ q → HasCompactSupport q → tsupport q ⊆ U →
    Integrable (realTest A B v q) ∧ (∫ x, realTest A B v q x) = 0

private theorem complexMatrix_realInclusion (a : ι → ι → ℝ) (z : ι → ℝ) (i : ι) :
    complexMatrix a (realInclusion z) i = (realVec a z i : ℂ) := by
  simp [complexMatrix_apply, realVec, realInclusion]

private theorem real_symbol_complex_bound (a : Fin d → ι → ι → ℝ)
    (he : ∀ (ξ : X) (z : ι → ℝ), ξ ≠ 0 → (∀ i, ∑ j, ξ j * realVec (a j) z i = 0) → z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ξ : X) (z : ι → ℂ),
      ‖ξ‖ * ‖z‖ ≤ C * ‖∑ j, (ξ j : ℂ) • complexMatrix (a j) z‖ := by
  apply norm_product_le_symbol
  · apply continuous_finsetSum
    intro j _
    exact ((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j)).comp continuous_fst).smul
      ((complexMatrix (a j)).continuous.comp continuous_snd)
  · intro r s ξ z
    simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, ContinuousLinearMap.map_smul_of_tower,
      Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [← Complex.ofReal_mul, Complex.coe_smul, smul_smul, mul_assoc, mul_comm, mul_left_comm]
  · intro ξ z hξ hz hzero
    apply hz
    have h0 (i : ι) : ∑ j, (ξ j : ℂ) * ∑ l, (a j i l : ℂ) * z l = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, complexMatrix_apply, Pi.zero_apply]
        using congrFun hzero i
    have hr : (fun l ↦ (z l).re) = 0 := he ξ _ hξ fun i ↦ by
      simpa [realVec, Complex.re_sum, Complex.mul_re] using congrArg Complex.re (h0 i)
    have hi : (fun l ↦ (z l).im) = 0 := he ξ _ hξ fun i ↦ by
      simpa [realVec, Complex.im_sum, Complex.mul_im] using congrArg Complex.im (h0 i)
    exact funext fun i ↦ Complex.ext (congrFun hr i) (congrFun hi i)

private theorem complexWeak_of_real {A : Fin d → X → ι → ι → ℝ} {B : X → ι → ι → ℝ}
    {v : X → ι → ℝ} {U : Set X} (h : WeakRealSystem A B v U) :
    WeakSystem (fun j x ↦ complexMatrix (A j x)) (fun x ↦ complexMatrix (B x))
      (fun x ↦ realInclusion (v x)) U := by
  intro q hq hc hs
  let f := realTest A B v (Complex.reCLM ∘ q)
  let g := realTest A B v (Complex.imCLM ∘ q)
  have hf := h (Complex.reCLM ∘ q) (Complex.reCLM.contDiff.comp hq)
    (hc.comp_left Complex.zero_re) ((tsupport_comp_subset Complex.zero_re q).trans hs)
  have hg := h (Complex.imCLM ∘ q) (Complex.imCLM.contDiff.comp hq)
    (hc.comp_left Complex.zero_im) ((tsupport_comp_subset Complex.zero_im q).trans hs)
  have hi : Integrable f := hf.1
  have hj : Integrable g := hg.1
  have hrx (L : ℂ →L[ℝ] ℝ) (x : X) (j : Fin d) :
      fderiv ℝ (L ∘ q) x (EuclideanSpace.single j 1) = L (axisDeriv j q x) := by
    rw [fderiv_comp _ L.differentiableAt (hq.differentiable (by simp) x), L.fderiv]
    rfl
  have heq (x : X) :
      (∑ j, axisDeriv j q x • complexMatrix (A j x) (realInclusion (v x))) +
          q x • complexMatrix (B x) (realInclusion (v x)) =
        realInclusion (f x) + Complex.I • realInclusion (g x) := by
    ext1 i
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, complexMatrix_realInclusion]
    change _ = ((f x i : ℝ) : ℂ) + Complex.I * ((g x i : ℝ) : ℂ)
    apply Complex.ext
    · simp [f, realTest, hrx, Complex.re_sum, Complex.mul_re]
    · simp [g, realTest, hrx, Complex.im_sum, Complex.mul_im]
  simp_rw [heq]
  rw [integral_add (realInclusion.integrable_comp hi) ((realInclusion.integrable_comp hj).fun_smul _),
    integral_smul, realInclusion.integral_comp_comm hi, realInclusion.integral_comp_comm hj]
  change realInclusion (∫ x, realTest A B v (Complex.reCLM ∘ q) x) +
    Complex.I • realInclusion (∫ x, realTest A B v (Complex.imCLM ∘ q) x) = 0
  simp only [hf.2, hg.2, map_zero, smul_zero, add_zero]

/-- A real elliptic matrix weak system has finite-order classical representatives
of every order near each point where its real symbol is injective. -/
theorem weakRealSystem_local_Ck {A : Fin d → X → ι → ι → ℝ} {B : X → ι → ι → ℝ}
    (hA : ∀ j, ContDiff ℝ ∞ (A j)) (hB : ContDiff ℝ ∞ B) {v : X → ι → ℝ} (hv : Integrable v)
    {U : Set X} (hs : WeakRealSystem A B v U) {p : X} (hp : U ∈ 𝓝 p)
    (he : ∀ (ξ : X) (z : ι → ℝ), ξ ≠ 0 → (∀ i, ∑ j, ξ j * realVec (A j p) z i = 0) → z = 0)
    (k : ℕ) : ∃ f : X → ι → ℝ, ContDiff ℝ k f ∧ ∃ W ∈ 𝓝 p, IsOpen W ∧
      v =ᵐ[volume.restrict W] f := by
  obtain ⟨C,hC,hest⟩ := real_symbol_complex_bound (fun j ↦ A j p) he
  let A' (j : Fin d) (x : X) := complexMatrix (A j x)
  let B' (x : X) := complexMatrix (B x)
  let w (x : X) := realInclusion (v x)
  have hw : Integrable w := (realInclusion (ι := ι)).integrable_comp (φ := v) hv
  have hA' (j : Fin d) : ContDiff ℝ ∞ (A' j) := (complexMatrixL (ι := ι)).contDiff.comp (hA j)
  have hB' : ContDiff ℝ ∞ B' := (complexMatrixL (ι := ι)).contDiff.comp hB
  have hwk : WeakSystem A' B' w U := complexWeak_of_real (A := A) (B := B) (v := v) hs
  obtain ⟨f, hf, W, hW, ho, ha⟩ := weakSystem_local_Ck (d := d) (F := ι → ℂ) (A := A') (B := B') (v := w) hA' hB' hw hwk hp hC hest k
  refine ⟨realPartL ∘ f, (realPartL (ι := ι)).contDiff.comp hf, W, hW, ho, ?_⟩
  filter_upwards [ha] with x hx
  exact funext fun i ↦ congrArg (fun z : ι → ℂ ↦ (z i).re) hx

end Submission.Lib.RealEllipticRegularity
