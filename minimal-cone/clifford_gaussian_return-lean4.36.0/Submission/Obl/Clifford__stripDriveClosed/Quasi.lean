import Submission.Obl.Clifford__stripRegularity.Bootstrap

/-! # Quasilinear equations with a lower order right side

Interior smoothness for `a(du) : d²u = Φ(y,u,du)` starting from a solution with
two continuous derivatives. The estimates are those of
`Submission.Obl.Clifford__stripRegularity`; here the coefficient is only required
to have Hölder first derivatives, which is what a twice differentiable solution
provides after the first gain.
-/
open Filter Set Metric
open scoped ContDiff Topology
open Submission.Lib.CliffordElliptic
open Submission.Obl.Clifford__stripRegularity
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 400000
noncomputable section
namespace Submission.Obl.Clifford__stripDriveClosed

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {x : E} {u φ : E → ℝ} {A : E → Symb E} {K : ℝ}

theorem lip_of_c1 {f : E → F} (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport (fderiv ℝ f)) :
    ∃ C, ∀ y z, ‖f y - f z‖ ≤ C * ‖y-z‖ := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous (hf.continuous_fderiv one_ne_zero)
  exact ⟨C,mvt (hf.differentiable one_ne_zero) hC⟩

variable [FiniteDimensional ℝ E]

/-- Freeze a symbol outside a small ball, keeping its regularity class `R`. -/
theorem extend_symbol' (R : (E → Symb E) → E → Prop)
    (hR : ∀ a y, R a y → ContDiffAt ℝ 1 a y)
    (hc : ∀ (a : E → Symb E) (c : Symb E) y, a =ᶠ[𝓝 y] (fun _ => c) → R a y)
    (hm : ∀ (ψ : E → ℝ) (a : E → Symb E) (c : Symb E) y, ContDiff ℝ ∞ ψ → R a y →
      R (fun z => ψ z • a z + (1-ψ z) • c) y)
    (ha : ∀ᶠ y in 𝓝 x, R A y) (he : EllAt A x) :
    ∃ (a : E → Symb E) (K : ℝ), Coeff a K ∧ (∀ y, R a y) ∧
    HasCompactSupport (fderiv ℝ a) ∧ a =ᶠ[𝓝 x] A := by
  obtain ⟨K,hK,he⟩ := he
  obtain ⟨ψ,hψ,hk,hb,h1,h⟩ := cut (ha.and he)
  let a := fun y => ψ y • A y + (1-ψ y) • A x
  have eq (y) (hy : y ∉ tsupport ψ) : a =ᶠ[𝓝 y] fun _ => A x := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    change ψ z = 0 at hz
    simp [a,hz]
  have hr : ∀ y, R a y := by
    intro y
    by_cases hy : y ∈ tsupport ψ
    · exact hm ψ A (A x) y hψ (h y hy).1
    · exact hc a (A x) y (eq y hy)
  have hs : ContDiff ℝ 1 a := contDiff_iff_contDiffAt.mpr fun y => hR a y (hr y)
  have hd : HasCompactSupport (fderiv ℝ a) := by
    apply HasCompactSupport.of_support_subset_isCompact hk.isCompact
    exact fun y hy => by by_contra hh; exact hy (near_zero (eq y hh)).eq_of_nhds
  obtain ⟨B,hB⟩ := lip_of_c1 hs hd
  refine ⟨a,max K B,⟨hK.trans (le_max_left ..),fun y z => (hB y z).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)),?_⟩,
    hr,hd,?_⟩
  · intro y b hp v hv
    have hh : b v v ≤ K*a y b := by
      by_cases hy : y ∈ tsupport ψ
      · have h2 := (h y hy).2 b hp v hv
        have h3 := he.self_of_nhds b hp v hv
        simp only [a,add_apply,smul_apply,smul_eq_mul]
        linarith only [mul_le_mul_of_nonneg_left h2 (hb y).1,
          mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr (hb y).2)]
      · rw [(eq y hy).eq_of_nhds]; exact he.self_of_nhds b hp v hv
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left ..)
      (nonneg_of_mul_nonneg_right ((hp v).trans hh) (one_pos.trans_le hK)))
  · filter_upwards [h1] with y hy
    change ψ y = 1 at hy
    simp [a,hy]

theorem extend_c1 (ha : ContDiffAt ℝ 1 A x) (he : EllAt A x) :
    ∃ (a : E → Symb E) (K : ℝ), Coeff a K ∧ ContDiff ℝ 1 a ∧
    HasCompactSupport (fderiv ℝ a) ∧ a =ᶠ[𝓝 x] A := by
  obtain ⟨a,K,hK,hr,hk,eq⟩ := extend_symbol' (fun a y => ContDiffAt ℝ 1 a y)
    (fun _ _ h => h) (fun a c y h => contDiffAt_const.congr_of_eventuallyEq h)
    (fun ψ a c y hψ h =>
      ((hψ.contDiffAt.of_le (by simp)).smul h).add
        ((contDiffAt_const.sub (hψ.contDiffAt.of_le (by simp))).smul contDiffAt_const))
    (ha.eventually (by simp)) he
  exact ⟨a,K,hK,contDiff_iff_contDiffAt.mpr hr,hk,eq⟩

theorem extend_reg (ha : ∀ᶠ y in 𝓝 x, Reg 1 A y) (he : EllAt A x) :
    ∃ (a : E → Symb E) (K : ℝ), Coeff a K ∧ (∀ y, Reg 1 a y) ∧
    HasCompactSupport (fderiv ℝ a) ∧ a =ᶠ[𝓝 x] A := by
  refine extend_symbol' (fun a y => Reg 1 a y) (fun _ _ h => h.cd)
    (fun a c y h => (reg_of_cd contDiffAt_const).congr h) ?_ ha he
  intro ψ a c y hψ h
  have hp : Reg 1 ψ y := reg_of_cd (hψ.contDiffAt.of_le (by simp))
  exact (hp.prod h).comp (P := fun p : ℝ × Symb E => p.1 • p.2 + (1-p.1) • c) (by fun_prop)

/-- The first gain: Hölder second derivatives. -/
theorem gain_two (hu : ContDiffAt ℝ 2 u x) (ha : ContDiffAt ℝ 1 A x) (he : EllAt A x)
    (hf : ContDiffAt ℝ 1 (op A u) x) : Reg 2 u x := by
  obtain ⟨a,K,hK,hA,hk,eq⟩ := extend_c1 ha he
  have hf' : ContDiffAt ℝ 1 (op a u) x :=
    hf.congr_of_eventuallyEq (eq.mono fun y hy => by simp only [op,hy])
  obtain ⟨ψ,hψ,hψk,_,h1,h⟩ := cut ((hu.eventually (by decide)).and (hf'.eventually (by simp)))
  let w := ψ * u
  have hw : HasCompactSupport w := hψk.mul_right
  have hwe : u =ᶠ[𝓝 x] w := h1.mono fun y hy => by
    change ψ y = 1 at hy
    simp [w,hy]
  have hw0 (y) (hy : y ∉ tsupport ψ) : w =ᶠ[𝓝 y] 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp hy).mono fun z hz => by
      change ψ z = 0 at hz
      simp [w,hz]
  have hw2 : ContDiff ℝ 2 w := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ tsupport ψ
    · exact (hψ.contDiffAt.of_le (by simp)).mul (h y hy).1
    · exact contDiffAt_const.congr_of_eventuallyEq (hw0 y hy)
  have hf1 : ContDiff ℝ 1 (op a w) := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ tsupport ψ
    · have hh := h y hy
      exact (((hψ.contDiffAt.of_le (by simp)).mul hh.2).add
        (hA.contDiffAt.clm_apply (cross_cd hψ hh.1))).congr_of_eventuallyEq (product hψ hh.1 a)
    · exact contDiffAt_const.congr_of_eventuallyEq (op_zero a (hw0 y hy))
  obtain ⟨L,hL,_,hU⟩ := gain0 hw2 hw hK hf1 (op_supp a hw)
  have hr' : Reg 0 (dd w) x := by
    rw [Reg]
    exact ⟨(contDiff_zero.mpr (du_cont hw2)).contDiffAt,_,by positivity,univ,univ_mem,
      fun s hs y _ z _ => hU s hs y z⟩
  exact (reg_succ (hw2.contDiffAt.of_le (by decide))
    (reg_succ (hw2.fderiv_right (m := 1) le_rfl).contDiffAt hr')).congr hwe

/-- The second gain: a third derivative from Hölder data. -/
theorem gain_three (hu : ∀ᶠ y in 𝓝 x, Reg 2 u y) (ha : ∀ᶠ y in 𝓝 x, Reg 1 A y)
    (he : EllAt A x) (hr : ∀ᶠ y in 𝓝 x, Reg 1 (op A u) y) : ContDiffAt ℝ 3 u x := by
  obtain ⟨a,K,hK,hA,hk,eq⟩ := extend_reg ha he
  have hr' : ∀ᶠ y in 𝓝 x, Reg 1 (op a u) y := by
    filter_upwards [hr,eq.eventuallyEq_nhds] with y hy hq
    exact hy.congr (hq.mono fun z hz => by simp only [op,hz])
  obtain ⟨ψ,hψ,hψk,_,h1,h⟩ := cut (hu.and hr')
  let w := ψ * u
  have hw : HasCompactSupport w := hψk.mul_right
  have hwe : u =ᶠ[𝓝 x] w := h1.mono fun y hy => by
    change ψ y = 1 at hy
    simp [w,hy]
  have hw0 (y) (hy : y ∉ tsupport ψ) : w =ᶠ[𝓝 y] 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp hy).mono fun z hz => by
      change ψ z = 0 at hz
      simp [w,hz]
  have hw2 : ContDiff ℝ 2 w := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ tsupport ψ
    · exact (hψ.contDiffAt.of_le (by simp)).mul (h y hy).1.cd
    · exact contDiffAt_const.congr_of_eventuallyEq (hw0 y hy)
  refine (gain1 hw2 hw hK hA hk ?_ (op_supp a hw)).contDiffAt.congr_of_eventuallyEq hwe
  intro y
  by_cases hy : y ∈ tsupport ψ
  · have hh := h y hy
    have hp : Reg 1 ψ y := reg_of_cd (hψ.contDiffAt.of_le (by simp))
    have hq' := (hA y).app (cross_reg hψ hh.1)
    exact ((hp.prod (hh.2.prod hq')).comp (P := fun p : ℝ × ℝ × ℝ => p.1*p.2.1+p.2.2)
      (by fun_prop)).congr (product hψ hh.1.cd a)
  · exact (reg_of_cd contDiffAt_const).congr (op_zero a (hw0 y hy))

/-- Smoothness of twice differentiable solutions of `a(du) : d²u = Φ(y,u,du)`. -/
theorem smooth_of_equation {P : Dual E → Symb E} {Φ : E × ℝ × Dual E → ℝ}
    (hp : ContDiff ℝ ∞ P) (hu : ContDiffAt ℝ 2 u x)
    (hΦ : ContDiffAt ℝ ∞ Φ (x,u x,fderiv ℝ u x))
    (he : EllAt (P ∘ fderiv ℝ u) x)
    (hf : op (P ∘ fderiv ℝ u) u =ᶠ[𝓝 x] fun y => Φ (y,u y,fderiv ℝ u y)) :
    ContDiffAt ℝ ∞ u x := by
  let a := P ∘ fderiv ℝ u
  let j := fun y => (y,u y,fderiv ℝ u y)
  have hj : ContinuousAt j x :=
    continuousAt_id.prodMk (hu.continuousAt.prodMk
      (hu.fderiv_right (m := 1) le_rfl).continuousAt)
  have h2 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 u y := hu.eventually (by decide)
  have hΦ2 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 Φ (j y) :=
    hj.eventually ((hΦ.of_le (by simp)).eventually (by decide))
  have hell : ∀ᶠ y in 𝓝 x, EllAt a y := by
    obtain ⟨K,hK,h⟩ := he
    exact h.eventually_nhds.mono fun y hy => ⟨K,hK,hy⟩
  have hfe : ∀ᶠ y in 𝓝 x, op a u =ᶠ[𝓝 y] Φ ∘ j := hf.eventuallyEq_nhds
  have hj1 (y) (hy : ContDiffAt ℝ 2 u y) : ContDiffAt ℝ 1 j y :=
    contDiffAt_id.prodMk ((hy.of_le (by decide)).prodMk (hy.fderiv_right (m := 1) le_rfl))
  have r2 : ∀ᶠ y in 𝓝 x, Reg 2 u y := by
    filter_upwards [h2,hΦ2,hell,hfe] with y hy hΦy hey hfy
    refine gain_two hy ((hp.contDiffAt.of_le (by simp)).comp y
      (hy.fderiv_right (m := 1) le_rfl)) hey ?_
    exact (((hΦy.of_le (by decide)).comp y (hj1 y hy))).congr_of_eventuallyEq hfy
  have c3 : ContDiffAt ℝ 3 u x := by
    refine gain_three r2 ?_ he ?_
    · filter_upwards [r2] with y hy
      exact hy.df.comp (hp.contDiffAt.of_le (by simp))
    · filter_upwards [r2,hΦ2,hfe] with y hy hΦy hfy
      have hjr : Reg 1 j y :=
        (reg_of_cd contDiffAt_id).prod ((reg_of_cd hy.cd).prod hy.df)
      exact (hjr.comp (P := Φ) hΦy).congr hfy
  have step (n : ℕ) (h : ContDiffAt ℝ (n+3 : ℕ) u x) : ContDiffAt ℝ (n+4 : ℕ) u x := by
    have hd1 : ContDiffAt ℝ (n+2 : ℕ) (fderiv ℝ u) x :=
      h.fderiv_right (by rw [← Nat.cast_one (R := WithTop ℕ∞),← Nat.cast_add])
    have ha2 : ContDiffAt ℝ 2 a x :=
      (hp.contDiffAt.of_le (by simp)).comp x (hd1.of_le (by exact_mod_cast (by omega : 2 ≤ n+2)))
    have ha' : ContDiffAt ℝ (n+1+1 : ℕ) a x := (hp.contDiffAt.of_le (by simp)).comp x hd1
    have hjc : ContDiffAt ℝ (n+1+1 : ℕ) j x :=
      contDiffAt_id.prodMk
        ((h.of_le (by exact_mod_cast (by omega : n+1+1 ≤ n+3))).prodMk hd1)
    have hb : ContDiffAt ℝ (n+1+1 : ℕ) (op a u) x :=
      ((hΦ.of_le (by simp)).comp x hjc).congr_of_eventuallyEq hf
    have hh := iter (n+1) h ha2 he ha' hb
    have hd := (hh False (by simp) (by simp) (by simp)).1
    have hjr : Reg (n+1+1) j x :=
      (reg_of_cd contDiffAt_id).prod ((reg_of_cd hd.cd).prod hd.df)
    exact (hh True (fun _ => (hjr.comp (P := Φ) (hΦ.of_le (by simp))).congr hf) (fun _ => hd)
      (fun _ => hd.df.comp (hp.contDiffAt.of_le (by simp)))).2 trivial
  have h (n : ℕ) : ContDiffAt ℝ (n+3 : ℕ) u x := by
    induction n with
    | zero => exact c3
    | succ n ih => exact step n ih
  exact contDiffAt_infty.mpr fun n => (h n).of_le (by simp)

end Submission.Obl.Clifford__stripDriveClosed
