-- Adapted from o011/x0019, b0b4384, SlitDisk.lean (shared by x0085).
import Submission.Obl.Piccirillo__distinguishedMeridiansOfPuncturedDisk.MeridianPaths

namespace Submission.Obl.Piccirillo__distinguishedMeridiansOfPuncturedDisk.Meridians

open Set Function Complex
open scoped Topology unitInterval

/-- The parameter disk with the labelled branch values deleted. -/
abbrev Base {ι : Type*} (c : ι → ℂ) := {p : ℂ // ‖p‖ ≤ 1 ∧ ∀ i, p ≠ c i}

/-- When s=1 the omitted rays point downward. When s=−1 they point upward. -/
def slit {ι : Type*} (c : ι → ℂ) (s : ℝ) : Set (Base c) :=
  {p | ∀ i, p.val.re = (c i).re → s * (c i).im < s * p.val.im}

theorem slit_open {ι : Type*} [Finite ι] (c : ι → ℂ) (s : ℝ) : IsOpen (slit c s) := by
  have h : slit c s = ⋂ i, {p : Base c | p.val.re ≠ (c i).re} ∪ {p | s * (c i).im < s * p.val.im} := by
    ext p; simp [slit, or_iff_not_imp_left]
  rw [h]
  apply isOpen_iInter_of_finite
  intro i
  exact (isOpen_ne_fun (by fun_prop) continuous_const).union (isOpen_lt continuous_const (by fun_prop))

theorem slit_cover {ι : Type*} (c : ι → ℂ) (hc : Injective fun i => (c i).re)
    (p : Base c) : p ∈ slit c (-1) ∨ p ∈ slit c 1 := by
  by_cases he : ∃ i, p.val.re = (c i).re
  · obtain ⟨i,hi⟩ := he
    have hn : p.val.im ≠ (c i).im := fun e => p.property.2 i (Complex.ext hi e)
    rcases lt_or_gt_of_ne hn with h | h
    · left; intro j hj; obtain rfl := hc (hj.symm.trans hi); simpa using h
    · right; intro j hj; obtain rfl := hc (hj.symm.trans hi); simpa using h
  · exact Or.inl (fun i e => (he ⟨i,e⟩).elim)

private def point {ι : Type*} {c : ι → ℂ} {s : ℝ} (p : ℂ) (hd : ‖p‖ ≤ 1)
    (hv : ∀ i, p.re = (c i).re → s * (c i).im < s * p.im) : slit c s :=
  ⟨⟨p,hd,fun i e => (lt_irrefl _ ((by simpa [e] using hv i (congrArg Complex.re e)) : s * (c i).im < _))⟩,hv⟩

noncomputable def cap (s x : ℝ) : ℂ := ⟨x, s * Real.sqrt (1 - x^2)⟩

theorem cap_cont (s : ℝ) : Continuous (cap s) :=
  Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk (by fun_prop))

theorem cap_norm {s x : ℝ} (hs : s^2 = 1) (hx : |x| ≤ 1) : ‖cap s x‖ = 1 := by
  have h : 0 ≤ 1 - x^2 := by nlinarith [(sq_le_sq₀ (abs_nonneg x) zero_le_one).mpr hx, sq_abs x]
  have e := Real.sq_sqrt h
  have hn := Complex.sq_norm (cap s x)
  rw [Complex.normSq_apply] at hn
  change _ = x*x + (s * √(1-x^2)) * (s * √(1-x^2)) at hn
  rw [show s * √(1-x^2) * (s * √(1-x^2)) = s^2 * √(1-x^2)^2 by ring,hs,e] at hn
  nlinarith [norm_nonneg (cap s x)]

theorem cap_beyond {s : ℝ} (hs : s^2 = 1) {w : ℂ} (hw : ‖w‖ < 1) :
    s * w.im < s * (cap s w.re).im := by
  have hn := Complex.sq_norm w
  rw [Complex.normSq_apply] at hn
  have hn' := (sq_lt_sq₀ (norm_nonneg w) zero_le_one).mpr hw
  have hr : 0 < 1 - w.re ^ 2 := by nlinarith [sq_nonneg w.im]
  have e := Real.sq_sqrt hr.le
  change s*w.im < s*(s*√(1-w.re^2))
  rw [← mul_assoc,← sq,hs,one_mul]
  have hi : (s * w.im)^2 < 1 - w.re^2 := by rw [mul_pow,hs,one_mul]; nlinarith
  nlinarith [Real.sqrt_nonneg (1-w.re^2),sq_nonneg (s*w.im + √(1-w.re^2))]

private noncomputable def capPoint {ι : Type*} {c : ι → ℂ} (hc : ∀ i, ‖c i‖ < 1) {s : ℝ}
    (hs : s^2 = 1) (x : ℝ) (hx : |x| ≤ 1) : slit c s :=
  point (cap s x) (cap_norm hs hx).le fun i e => by
    change x = (c i).re at e; rw [e]; exact cap_beyond hs (hc i)

theorem slit_simplyConnected {ι : Type*} {c : ι → ℂ} (hc : ∀ i, ‖c i‖ < 1)
    {s : ℝ} (hs : s^2 = 1) : IsSimplyConnected (slit c s) := by
  let E := slit c s
  let z (p : E) : ℂ := p.val.val
  have cz : Continuous z := continuous_subtype_val.comp continuous_subtype_val
  have norm_z (p : E) : ‖z p‖ ≤ 1 := p.val.property.1
  have real_z (p : E) : |(z p).re| ≤ 1 := (abs_re_le_norm _).trans (norm_z p)
  let top (p : E) := capPoint hc hs (z p).re (real_z p)
  have ctop : Continuous top :=
    (((cap_cont s).comp (continuous_re.comp cz)).subtype_mk _).subtype_mk _
  let v (t : I) (p : E) := (1-(t:ℝ)) • z p + (t:ℝ) • cap s (z p).re
  have vd (t : I) (p : E) : ‖v t p‖ ≤ 1 := by
    have h := (convex_closedBall (0:ℂ) 1 : Convex ℝ _)
      (mem_closedBall_zero_iff.mpr (norm_z p)) (mem_closedBall_zero_iff.mpr (cap_norm hs (real_z p)).le)
      (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t:ℝ))
    exact mem_closedBall_zero_iff.mp h
  have vv (t : I) (p : E) (i : ι) (he : (v t p).re = (c i).re) :
      s*(c i).im < s*(v t p).im := by
    have hre : (v t p).re = (z p).re := by simp [v, cap, Algebra.smul_def]; ring
    have hxr := hre.symm.trans he
    have h₁ := p.property i hxr
    have h₂ := (cap_beyond hs (hc i))
    rw [← hxr] at h₂
    change s*(c i).im < s*(z p).im at h₁
    simp only [v,Complex.add_im,Complex.smul_im,smul_eq_mul]
    rcases t.2.1.eq_or_lt with ht | ht
    · simp [← ht,h₁]
    · nlinarith [mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr h₁.le),
        mul_pos ht (sub_pos.mpr h₂)]
  let H : (ContinuousMap.id E).Homotopy (⟨top,ctop⟩ : C(E,E)) :=
    { toFun := fun p => point (v p.1 p.2) (vd p.1 p.2) (vv p.1 p.2)
      continuous_toFun := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        dsimp [v]
        have hcap := cap_cont s
        fun_prop
      map_zero_left := fun p => Subtype.ext (Subtype.ext (by simp [v,point,z]))
      map_one_left := fun p => Subtype.ext (Subtype.ext (by simp [v,point,top,capPoint,z])) }
  let last := capPoint hc hs 0 (by norm_num)
  let G : (⟨top,ctop⟩ : C(E,E)).Homotopy (ContinuousMap.const E last) :=
    { toFun := fun p => capPoint hc hs ((1-(p.1:ℝ))*(z p.2).re) (by
        rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr p.1.2.2)]
        calc _ ≤ 1 * |(z p.2).re| := mul_le_mul_of_nonneg_right (by linarith [p.1.2.1]) (abs_nonneg _)
             _ ≤ 1 := by simpa using real_z p.2)
      continuous_toFun := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        apply (cap_cont s).comp
        fun_prop
      map_zero_left := fun p => Subtype.ext (Subtype.ext (by simp [top,capPoint,point]))
      map_one_left := fun p => Subtype.ext (Subtype.ext (by simp [last,capPoint,point])) }
  let _ : ContractibleSpace E := (contractible_iff_id_nullhomotopic _).mpr ⟨last,⟨H.trans G⟩⟩
  exact (inferInstance : SimplyConnectedSpace E)

end Submission.Obl.Piccirillo__distinguishedMeridiansOfPuncturedDisk.Meridians
