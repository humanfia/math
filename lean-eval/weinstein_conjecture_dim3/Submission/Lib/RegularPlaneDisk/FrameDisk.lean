import Submission.Lib.SpinorFrame
import Submission.Lib.RegularPlaneDisk.DiskRepair

/-! # Straightening the first column on a coordinate disk -/

noncomputable section
namespace Submission.Lib.RegularPlaneDisk
namespace FrameDisk

open Matrix Set Metric Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise
open Submission.Lib.FramedMonopole Submission.Lib.SpinorFrame

abbrev Vec3 := Fin 3 → ℝ
abbrev Vec2 := Fin 2 → ℝ

/-- Smoothly straighten a nowhere-zero column on a closed coordinate disk by
orthogonal matrices. The frame, including its boundary values, is smooth in a
neighborhood of each point of that disk. -/
theorem straighten_axis {R : ℝ} (hR : 0 < R) (a : ℂ → Vec3)
    (ha : ∀ z ∈ closedBall 0 R, ContDiffAt ℝ ∞ a z)
    (hn : ∀ z ∈ closedBall 0 R, a z ≠ 0) :
    ∃ (Q : ℂ → Triple) (l : ℂ → ℝ), ∀ z ∈ closedBall 0 R,
      ContDiffAt ℝ ∞ (Q : ℂ → Fin 3 → Fin 3 → ℝ) z ∧
      ContDiffAt ℝ ∞ l z ∧ 0 < l z ∧ Q z * (Q z)ᵀ = 1 ∧
      Q z *ᵥ a z = ![l z,0,0] := by
  let e (z : ℂ) := ∑ i, a z i ^ 2
  let l (z : ℂ) := Real.sqrt (e z)
  have he (z : ℂ) (hz : z ∈ closedBall 0 R) : 0 < e z := by
    obtain ⟨i,hi⟩ : ∃ i, a z i ≠ 0 := by
      by_contra! h
      exact hn z hz (funext h)
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
  have hl (z : ℂ) (hz : z ∈ closedBall 0 R) : 0 < l z := Real.sqrt_pos.mpr (he z hz)
  have hls (z : ℂ) (hz : z ∈ closedBall 0 R) : ContDiffAt ℝ ∞ l z := by
    have hae := contDiffAt_pi.mp (ha z hz)
    have hes : ContDiffAt ℝ ∞ e z := ContDiffAt.sum fun i _ => (hae i).pow 2
    exact hes.sqrt (he z hz).ne'
  let n (z : ℂ) (i : Fin 3) := a z i / l z
  have hns (z : ℂ) (hz : z ∈ closedBall 0 R) : ContDiffAt ℝ ∞ n z :=
    contDiffAt_pi.mpr fun i => (contDiffAt_pi.mp (ha z hz) i).div (hls z hz) (hl z hz).ne'
  have hnn (z : ℂ) (hz : z ∈ closedBall 0 R) : ∑ i, n z i ^ 2 = 1 := by
    simp only [n,div_pow,← Finset.sum_div]
    change e z / (Real.sqrt (e z))^2 = 1
    rw [Real.sq_sqrt (he z hz).le, div_self (he z hz).ne']
  obtain ⟨u,hu⟩ := smooth_unit_spinor_lift hR n hns hnn
  let Q (z : ℂ) := Matrix.of (axes (u z))
  refine ⟨Q,l,?_⟩
  intro z hz
  obtain ⟨hus,hu1,hum⟩ := hu z hz
  have hdot (i j : Fin 3) : ∑ k, Q z i k * Q z j k = if i = j then 1 else 0 := by
    simpa [Q, hu1] using axes_orthogonal (u z) i j
  refine ⟨contDiffAt_pi.mpr (fun i => contDiffAt_pi.mpr (fun j =>
    (smooth_axes i j).contDiffAt.comp z hus)), hls z hz, hl z hz, ?_, ?_⟩
  · ext i j
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hdot i j
  · have heq (i : Fin 3) : a z i = l z * Q z 0 i := by
      change a z i = l z * moment i (u z)
      rw [hum i]
      exact (mul_div_cancel₀ _ (hl z hz).ne').symm
    ext i
    change (∑ k, Q z i k * a z k) = _
    simp_rw [heq, ← mul_left_comm (l z), ← Finset.mul_sum, hdot]
    fin_cases i <;> simp

/-- Surjectivity of the transverse derivative follows from regularity of the
total velocity. At the zero, differentiating the varying target projection
introduces a term multiplied by the zero velocity. -/
theorem transverse_derivative {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℂ × U}
    {F : ℂ × U → V} {T : ℂ × U → V →L[ℝ] ℂ} {r : ℂ × U → ℝ} {f : ℂ → ℂ}
    (hF : DifferentiableAt ℝ F p) (hT : DifferentiableAt ℝ T p)
    (hr : DifferentiableAt ℝ r p) (hf : DifferentiableAt ℝ f p.1)
    (hF0 : F p = 0) (hf0 : f p.1 = 0)
    (hFs : Function.Surjective (fderiv ℝ F p)) (hTs : Function.Surjective (T p))
    (hrep : (fun q => T q (F q)) =ᶠ[𝓝 p] fun q => r q • f q.1) :
    Function.Surjective (fderiv ℝ f p.1) := by
  have h₁ := hT.hasFDerivAt.clm_apply hF.hasFDerivAt
  have h₂ := hr.hasFDerivAt.smul (hf.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ)))
  have heq := h₁.unique (h₂.congr_of_eventuallyEq hrep)
  intro w
  obtain ⟨q,hq⟩ := hTs.comp hFs w
  refine ⟨r p • q.1, ?_⟩
  have e := DFunLike.congr_fun heq q
  simp [hF0, hf0] at e
  rw [map_smul]
  exact e.symm.trans hq

/-- A single choice of the first source vector works throughout the disk. Only
the finitely many singular matrices can exclude a possible slope. -/
theorem choose_pivot {D : Set ℂ} {A : ℂ → Pair} (P : Finset ℂ)
    (hn : ∀ z ∈ P, A z ≠ 0)
    (hgood : ∀ z ∈ D, z ∉ P → Function.Injective (A z).mulVec) :
    ∃ t : ℝ, ∀ z ∈ D, (A z).col 0 + t • (A z).col 1 ≠ 0 := by
  let b (z : ℂ) := ‖(A z).col 0‖ / ‖(A z).col 1‖
  have hb (z : ℂ) : 0 ≤ b z := by dsimp [b]; positivity
  let t := (∑ z ∈ P, b z) + 1
  have ht : 0 < t := by dsimp [t]; positivity
  refine ⟨t,?_⟩
  intro z hz he
  by_cases hzp : z ∈ P
  · by_cases h1 : (A z).col 1 = 0
    · have h0 : (A z).col 0 = 0 := by simpa [h1] using he
      apply hn z hzp
      ext i j
      fin_cases j
      · exact congrFun h0 i
      · exact congrFun h1 i
    · have hlt : b z < t := lt_add_of_le_of_pos (Finset.single_le_sum (fun i _ => hb i) hzp) zero_lt_one
      have hgt := (div_lt_iff₀ (norm_pos_iff.mpr h1)).mp hlt
      have heq := congrArg norm (eq_neg_of_add_eq_zero_left he)
      rw [norm_neg, norm_smul, Real.norm_of_nonneg ht.le] at heq
      exact hgt.ne heq
  · have hzv : A z *ᵥ ![1,t] = A z *ᵥ 0 := by
      rw [mulVec_zero, ← he]
      ext i
      simp [mulVec,dotProduct,Fin.sum_univ_two,Matrix.col_apply,mul_comm]
    exact one_ne_zero (congrFun (hgood z hz hzp hzv) 0)

/-- Matrix evaluation, as a continuous linear function of the matrix. -/
def matOp {m n : ℕ} : Matrix (Fin m) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.mulVecBilin ℝ ℝ))

@[simp] theorem matOp_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    matOp A v = A *ᵥ v := rfl

/-- The last two coordinates in an axial frame. -/
def planePart : Vec3 →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).prod (ContinuousLinearMap.proj (2 : Fin 3)))

@[simp] theorem planePart_re (v : Vec3) : (planePart v).re = v 1 := rfl
@[simp] theorem planePart_im (v : Vec3) : (planePart v).im = v 2 := rfl

/-- Coordinates of a two-frame after removing the transverse complex factor.
Its first two rows form a basis whenever the pivot length `l` is nonzero. -/
def baseFrame (t l m : ℝ) : Pair := !![l-t*m, m; -t, 1; 0, 0]

theorem baseFrame_injective {t l m : ℝ} (hl : l ≠ 0) :
    Function.Injective (baseFrame t l m).mulVec := by
  intro v w h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [baseFrame, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have he : l * (v 0 - w 0) = 0 := by linear_combination h0 - m * h1
  have hv := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hl)
  ext i
  fin_cases i
  · exact hv
  · simpa [hv] using h1


theorem axial_base_injective {t l m : ℝ} (hl : l ≠ 0) (w : ℂ) :
    Function.Injective (axialMatrix w * baseFrame t l m).mulVec ↔ w ≠ 0 := by
  constructor
  · intro hi hw
    subst w
    let v : Vec2 := ![m, t*m-l]
    have h : (axialMatrix 0 * baseFrame t l m) *ᵥ v = (axialMatrix 0 * baseFrame t l m) *ᵥ 0 := by
      rw [mulVec_zero, ← Matrix.mulVec_mulVec]
      ext i
      fin_cases i <;> simp [axialMatrix, baseFrame, v, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
      ring
    have he := hi h
    have hm : m = 0 := congrFun he 0
    have ht : t*m-l = 0 := congrFun he 1
    exact hl (by simpa [hm] using ht)
  · intro h
    exact fun x y he => baseFrame_injective hl ((mulVec_injective_iff_isUnit.mpr
      (RotationFill.rotation_isUnit h)) (by simpa only [Matrix.mulVec_mulVec] using he))

theorem normal_form {A : Pair} {Q : Triple} {t l : ℝ}
    (h : Q *ᵥ (A.col 0 + t • A.col 1) = ![l,0,0]) :
    Q * A = axialMatrix (planePart (Q *ᵥ A.col 1)) * baseFrame t l ((Q *ᵥ A.col 1) 0) := by
  let H := Q*A
  change H = axialMatrix (planePart (H.col 1)) * baseFrame t l (H 0 1)
  rw [mulVec_add, mulVec_smul] at h
  have h0 : H 0 0 + t * H 0 1 = l := congrFun h 0
  have h1 : H 1 0 + t * H 1 1 = 0 := congrFun h 1
  have h2 : H 2 0 + t * H 2 1 = 0 := congrFun h 2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axialMatrix,baseFrame,Matrix.mul_apply,Fin.sum_univ_three,Matrix.col_apply] <;> linarith

theorem transverse_value (w : ℂ) (t l m : ℝ) (v : Vec2) :
    planePart ((axialMatrix w * baseFrame t l m) *ᵥ v) = (v 1 - t*v 0) • w := by
  rw [← Matrix.mulVec_mulVec]
  apply Complex.ext <;>
    simp [axialMatrix,baseFrame,dotProduct,Fin.sum_univ_two,
      Complex.real_smul,Complex.mul_re,Complex.mul_im] <;> ring_nf <;> simp

/-- A smooth two-column matrix on a disk, with an even number of ordinary rank
defects, admits a continuous injective replacement equal to it on the entire
outer annulus. Regularity is tested directly on the evaluation of the matrix
on a tangent vector, so it is invariant under smooth coordinates on the bundle. -/
theorem repair_matrix_disk {R S : ℝ} (hR : 0 < R) (hRS : R < S)
    (A : ℂ → Pair) (P : Finset ℂ)
    (hs : ∀ z ∈ closedBall 0 S, ContDiffAt ℝ ∞ A z)
    (hPR : ∀ p ∈ P, ‖p‖ < R) (hn : ∀ p ∈ P, A p ≠ 0)
    (hbad : ∀ z ∈ closedBall 0 S, z ∈ P ↔ ¬Function.Injective (A z).mulVec)
    (hreg : ∀ p ∈ P, ∃ k : Vec2, A p *ᵥ k = 0 ∧ Function.Surjective
      (fderiv ℝ (fun q : ℂ × Vec2 => A q.1 *ᵥ q.2) (p,k)))
    (he : Even P.card) :
    ∃ B : ℂ → Pair, ContinuousOn B (closedBall 0 S) ∧
      (∀ z ∈ closedBall 0 S, Function.Injective (B z).mulVec) ∧
      ∀ z ∈ closedBall 0 S, R ≤ ‖z‖ → B z = A z := by
  classical
  let D := closedBall (0 : ℂ) S
  have hPD : (P : Set ℂ) ⊆ D := fun p hp => mem_closedBall_zero_iff.mpr ((hPR p hp).trans hRS).le
  obtain ⟨t,ht⟩ := choose_pivot P hn fun z hz hp => not_not.mp (fun h => hp ((hbad z hz).2 h))
  let a (z : ℂ) := (A z).col 0 + t • (A z).col 1
  have hcol (j : Fin 2) (z : ℂ) (hz : z ∈ D) : ContDiffAt ℝ ∞ (fun x => (A x).col j) z :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mp (contDiffAt_pi.mp (hs z hz) i) j
  obtain ⟨Q,l,hQ⟩ := straighten_axis (hR.trans hRS) a
    (fun z hz => (hcol 0 z hz).add ((hcol 1 z hz).const_smul t)) ht
  let T (z : ℂ) := planePart.comp (matOp (Q z))
  let f (z : ℂ) := T z ((A z).col 1)
  let m (z : ℂ) := (Q z *ᵥ (A z).col 1) 0
  have hQs z (hz : z ∈ D) : ContDiffAt ℝ ∞ Q z := (hQ z hz).1
  have hTs (z : ℂ) (hz : z ∈ D) : ContDiffAt ℝ ∞ T z :=
    (ContinuousLinearMap.compL ℝ Vec3 Vec3 ℂ planePart).contDiff.contDiffAt.comp z
      (matOp.contDiff.contDiffAt.comp z (hQs z hz))
  have hfs (z : ℂ) (hz : z ∈ D) : ContDiffAt ℝ ∞ f z := (hTs z hz).clm_apply (hcol 1 z hz)
  have hms (z : ℂ) (hz : z ∈ D) : ContDiffAt ℝ ∞ m z :=
    contDiffAt_pi.mp ((matOp.contDiff.contDiffAt.comp z (hQs z hz)).clm_apply (hcol 1 z hz)) 0
  have hform (z : ℂ) (hz : z ∈ D) :
      Q z * A z = axialMatrix (f z) * baseFrame t (l z) (m z) := normal_form (hQ z hz).2.2.2.2
  have hO (z : ℂ) (hz : z ∈ D) := (hQ z hz).2.2.2.1
  have hOi (z : ℂ) (hz : z ∈ D) : (Q z)ᵀ * Q z = 1 := mul_eq_one_comm.mp (hO z hz)
  have hunit (z : ℂ) (hz : z ∈ D) : IsUnit (Q z) :=
    ((Q z).isUnit_iff_isUnit_det).mpr (Matrix.isUnit_det_of_right_inverse (hO z hz))
  have hzero (z : ℂ) (hz : z ∈ D) : f z = 0 ↔ z ∈ P := by
    have hiff := axial_base_injective (t := t) (m := m z) (hQ z hz).2.2.1.ne' (f z)
    rw [← hform z hz] at hiff
    have hcmp : Function.Injective (Q z * A z).mulVec ↔ Function.Injective (A z).mulVec := by
      change Function.Injective (fun v => (Q z * A z) *ᵥ v) ↔ _
      simp_rw [← Matrix.mulVec_mulVec]
      exact (mulVec_injective_iff_isUnit.mpr (hunit z hz)).of_comp_iff _
    rw [hcmp] at hiff
    simp [hbad z hz,hiff]
  have hsimple (p : ℂ) (hp : p ∈ P) :
      ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt f L p ∧ Function.Injective L := by
    obtain ⟨k,hk,hreg'⟩ := hreg p hp
    have hd := hPD hp
    have hfp := (hfs p hd).differentiableAt (by simp)
    refine ⟨_,hfp.hasFDerivAt,LinearMap.injective_iff_surjective.mpr ?_⟩
    apply transverse_derivative (p := (p,k)) (F := fun q => A q.1 *ᵥ q.2)
      (T := fun q => T q.1) (r := fun q => q.2 1 - t*q.2 0)
    · exact (matOp.differentiableAt.comp (p,k) (((hs p hd).differentiableAt (by simp)).comp _
        differentiableAt_fst)).clm_apply differentiableAt_snd
    · change DifferentiableAt ℝ (T ∘ Prod.fst) (p,k)
      exact ((hTs p hd).differentiableAt (by simp)).comp (p,k) differentiableAt_fst
    · fun_prop
    · exact hfp
    · exact hk
    · exact (hzero p hd).2 hp
    · exact hreg'
    · intro w
      refine ⟨(Q p)ᵀ *ᵥ ![0,w.re,w.im], ?_⟩
      change planePart (Q p *ᵥ ((Q p)ᵀ *ᵥ ![0,w.re,w.im])) = w
      rw [Matrix.mulVec_mulVec, hO p hd, one_mulVec]
      exact Complex.ext rfl rfl
    · have hu : ball (0 : ℂ) S ∈ 𝓝 p := isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr ((hPR p hp).trans hRS))
      filter_upwards [(continuous_fst (X := ℂ) (Y := Vec2)).continuousAt (x := (p,k)) |>.preimage_mem_nhds hu] with q hq
      change planePart (Q q.1 *ᵥ (A q.1 *ᵥ q.2)) = _
      rw [Matrix.mulVec_mulVec, hform q.1 (ball_subset_closedBall hq)]
      exact transverse_value _ _ _ _ _
  obtain ⟨C,hC,hCu,hCeq⟩ := DiskRepair.fill_regular hR P (fun z hz => (hfs z hz).continuousAt.continuousWithinAt)
    hPD hPR hzero hsimple he
  let N (z : ℂ) := baseFrame t (l z) (m z)
  have hNc : ContinuousOn N D := by
    intro z hz
    have hl := (hQ z hz).2.1.continuousAt
    have hm := (hms z hz).continuousAt
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    fin_cases i <;> fin_cases j <;> dsimp [N,baseFrame] <;> fun_prop
  have hQt : ContinuousOn (fun z => (Q z)ᵀ) D := continuous_id.matrix_transpose.comp_continuousOn
    (fun z hz => (hQs z hz).continuousAt.continuousWithinAt)
  refine ⟨fun z => ((Q z)ᵀ * C z) * N z, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict] at hQt hC hNc ⊢
    exact (hQt.matrix_mul hC).matrix_mul hNc
  · intro z hz v w hv
    simp only [← Matrix.mulVec_mulVec] at hv
    have hQtU := ((Q z)ᵀ.isUnit_iff_isUnit_det).mpr (Matrix.isUnit_det_of_right_inverse (hOi z hz))
    exact baseFrame_injective (hQ z hz).2.2.1.ne'
      ((mulVec_injective_iff_isUnit.mpr (hCu z hz)) ((mulVec_injective_iff_isUnit.mpr hQtU) hv))
  · intro z hz hzR
    change ((Q z)ᵀ * C z) * baseFrame t (l z) (m z) = _
    rw [hCeq z hz hzR, Matrix.mul_assoc, ← hform z hz, ← Matrix.mul_assoc, hOi z hz, Matrix.one_mul]

end FrameDisk
end Submission.Lib.RegularPlaneDisk
