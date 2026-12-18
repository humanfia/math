import Submission.Obl.Clifford__stripRegularity.Gain

/-! Interior estimates by localization. -/
open Filter Set Metric
open scoped ContDiff Topology
open Submission.Lib.CliffordElliptic
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 400000
noncomputable section
namespace Submission.Obl.Clifford__stripRegularity

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {x : E} {u φ : E → ℝ} {A : E → Symb E} {K : ℝ}

def Strong (a : Symb E) (K : ℝ) :=
  ∀ B : Hess E, (∀ w, 0 ≤ B w w) → ∀ v : E, ‖v‖ = 1 → B v v ≤ K*a B

def EllAt (A : E → Symb E) (x : E) :=
  ∃ K, 1 ≤ K ∧ ∀ᶠ y in 𝓝 x, Strong (A y) K

theorem near_zero {f : E → F} {c : F} (h : f =ᶠ[𝓝 x] fun _ => c) :
    fderiv ℝ f =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  simp [hy]

theorem op_zero (A : E → Symb E) (h : u =ᶠ[𝓝 x] 0) :
    op A u =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [near_zero (near_zero (c := (0:ℝ)) h)] with y hy
  change dd u y = 0 at hy
  simp [op,hy]

theorem op_supp (A : E → Symb E) (h : HasCompactSupport u) :
    HasCompactSupport (op A u) := by
  apply HasCompactSupport.of_support_subset_isCompact h.isCompact
  intro y hy
  by_contra he
  exact hy (op_zero A (notMem_tsupport_iff_eventuallyEq.mp he)).eq_of_nhds

def cross (φ u : E → ℝ) (y : E) : Hess E :=
  (fderiv ℝ φ y).smulRight (fderiv ℝ u y) +
    (u y • dd φ y + (fderiv ℝ u y).smulRight (fderiv ℝ φ y))

theorem product (hφ : ContDiff ℝ ∞ φ) (hu : ContDiffAt ℝ 2 u x) (A : E → Symb E) :
    op A (φ*u) =ᶠ[𝓝 x] fun y => φ y * op A u y + A y (cross φ u y) := by
  filter_upwards [hu.eventually (by decide)] with y hy
  have he : fderiv ℝ (φ*u) =ᶠ[𝓝 y] φ • fderiv ℝ u + u • fderiv ℝ φ := by
    filter_upwards [hy.eventually (by decide)] with z hz
    exact fderiv_mul (hφ.differentiable (by simp) z) (hz.differentiableAt (by decide))
  have h1 := (hφ.differentiable (by simp) y).hasFDerivAt
  have h2 := (hy.differentiableAt (by decide)).hasFDerivAt
  have h3 := (hy.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h4 := (hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y
  have hh : dd (φ*u) y = φ y • dd u y + cross φ u y := by
    unfold dd cross
    rw [he.fderiv_eq,((h1.smul h3.hasFDerivAt).add (h2.smul h4.hasFDerivAt)).fderiv]
    exact add_assoc ..
  rw [op,hh,map_add,map_smul,smul_eq_mul]
  rfl

variable [FiniteDimensional ℝ E]

theorem cross_cd (hφ : ContDiff ℝ ∞ φ) (hu : ContDiffAt ℝ 2 u x) :
    ContDiffAt ℝ 1 (cross φ u) x := by
  have h1 := hu.fderiv_right (m := 1) le_rfl
  have h2 := hφ.fderiv_right (m := ∞) (by simp)
  have h3 : ContDiff ℝ ∞ (dd φ) := h2.fderiv_right (by simp)
  have h4 : ContDiffAt ℝ 1 u x := hu.of_le (by decide)
  have h5 : ContDiffAt ℝ 1 (fderiv ℝ φ) x := h2.contDiffAt.of_le (by simp)
  have h6 : ContDiffAt ℝ 1 (dd φ) x := h3.contDiffAt.of_le (by simp)
  apply clm_cd; intro v; apply clm_cd; intro w
  simp only [cross,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul]
  fun_prop

theorem cross_reg (hφ : ContDiff ℝ ∞ φ) (hu : Reg 2 u x) :
    Reg 1 (cross φ u) x := by
  have h2 := hφ.fderiv_right (m := ∞) (by simp)
  have h3 : ContDiff ℝ ∞ (dd φ) := h2.fderiv_right (by simp)
  have h : Reg 1 (fderiv ℝ φ) x := reg_of_cd (h2.contDiffAt.of_le (by simp))
  have h' : Reg 1 (dd φ) x := reg_of_cd (h3.contDiffAt.of_le (by simp))
  apply clm_reg; intro v; apply clm_reg; intro w
  simp only [cross,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul]
  exact ((reg_of_cd hu.cd).prod (h.prod (hu.df.prod h'))).comp
    (P := fun p : ℝ × Dual E × Dual E × Hess E => p.2.1 v * p.2.2.1 w +
      (p.1 * p.2.2.2 v w + p.2.2.1 v * p.2.1 w)) (by fun_prop)

theorem cut {P : E → Prop} (h : ∀ᶠ y in 𝓝 x, P y) :
    ∃ φ : E → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
    (∀ y, φ y ∈ Icc (0:ℝ) 1) ∧ φ =ᶠ[𝓝 x] 1 ∧ ∀ y ∈ tsupport φ, P y := by
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  obtain ⟨φ,hφ,hb,h1,h0⟩ := bump (isCompact_closedBall x (r/2))
    (K := closedBall x r) ((closedBall_subset_ball (by linarith)).trans
      (interior_maximal ball_subset_closedBall isOpen_ball))
  have hs : Function.support φ ⊆ closedBall x r :=
    fun y hy => interior_subset (by by_contra he; exact hy (h0 _ he))
  exact ⟨φ,hφ,HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall ..) hs,hb,
    (show ∀ᶠ y in 𝓝 x, y ∈ closedBall x (r/2) from closedBall_mem_nhds x (by positivity)).mono h1,
    fun _ hy => hr' (closure_minimal hs isClosed_closedBall hy)⟩

omit [FiniteDimensional ℝ E] in
theorem global_lip {f : E → F} (hf : ContDiff ℝ 2 f) (hk : HasCompactSupport (fderiv ℝ f)) :
    ∃ C, ∀ y z, ‖f y - f z‖ ≤ C * ‖y-z‖ := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous (hf.continuous_fderiv (by decide))
  exact ⟨C,mvt (hf.differentiable (by decide)) hC⟩

theorem extend_symbol (ha : ContDiffAt ℝ 2 A x) (he : EllAt A x) :
    ∃ (a : E → Symb E) (K : ℝ), Coeff a K ∧ ContDiff ℝ 2 a ∧
    HasCompactSupport (fderiv ℝ a) ∧ a =ᶠ[𝓝 x] A := by
  obtain ⟨K,hK,he⟩ := he
  obtain ⟨ψ,hψ,hk,hb,h1,h⟩ := cut ((ha.eventually (by decide)).and he)
  let a := fun y => ψ y • A y + (1-ψ y) • A x
  have eq (y) (hy : y ∉ tsupport ψ) : a =ᶠ[𝓝 y] fun _ => A x := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    change ψ z = 0 at hz
    simp [a,hz]
  have hs : ContDiff ℝ 2 a := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ tsupport ψ
    · have hψ' := (hψ.of_le (show (2:WithTop ℕ∞) ≤ ∞ by simp)).contDiffAt (x := y)
      exact (hψ'.smul (h y hy).1).add ((contDiffAt_const.sub hψ').smul contDiffAt_const)
    · exact contDiffAt_const.congr_of_eventuallyEq (eq y hy)
  have hd : HasCompactSupport (fderiv ℝ a) := by
    apply HasCompactSupport.of_support_subset_isCompact hk.isCompact
    exact fun y hy => by by_contra hh; exact hy (near_zero (eq y hh)).eq_of_nhds
  obtain ⟨B,hB⟩ := global_lip hs hd
  refine ⟨a,max K B,⟨hK.trans (le_max_left ..),fun y z => (hB y z).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)),?_⟩,
    hs,hd,?_⟩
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

theorem reg1_ev {f : E → F} (h : Reg 1 f x) : ∀ᶠ y in 𝓝 x, Reg 1 f y := by
  have hd := h.df
  rw [Reg] at hd
  obtain ⟨hd,C,hC,U,hU,hh⟩ := hd
  filter_upwards [h.cd.eventually (by simp),hd.eventually (by simp),eventually_eventually_nhds.mpr
    (show ∀ᶠ y in 𝓝 x, y ∈ U from hU)] with y hy hy' ht
  exact reg_succ hy (by rw [Reg]; exact ⟨hy',C,hC,U,ht,hh⟩)

theorem local_gain (hu : ContDiffAt ℝ 2 u x)
    (ha : ContDiffAt ℝ 2 A x) (he : EllAt A x)
    (hf : ContDiffAt ℝ 1 (op A u) x) (Q : Prop)
    (hr : Q → Reg 1 (op A u) x) (hd : Q → Reg 1 (fderiv ℝ u) x) :
    Reg 2 u x ∧ (Q → ContDiffAt ℝ 3 u x) := by
  obtain ⟨a,K,hK,hA,hk,eq⟩ := extend_symbol ha he
  have hev : ∀ᶠ y in 𝓝 x, Q → Reg 1 (op a u) y ∧ Reg 1 (fderiv ℝ u) y := by
    by_cases h : Q
    · have h' : Reg 1 (op a u) x :=
        (hr h).congr (eq.mono fun y hy => by simp only [op,hy])
      filter_upwards [reg1_ev h',reg1_ev (hd h)] with y h1 h2 _ using ⟨h1,h2⟩
    · simp [h]
  have hf' : ContDiffAt ℝ 1 (op a u) x :=
    hf.congr_of_eventuallyEq (eq.mono fun y hy => by simp only [op,hy])
  obtain ⟨ψ,hψ,hψk,_,h1,h⟩ := cut ((hu.eventually (by decide)).and
    ((hf'.eventually (by simp)).and hev))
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
      have hA1 := hA.of_le (show (1:WithTop ℕ∞) ≤ 2 by decide)
      exact (((hψ.contDiffAt.of_le (by simp)).mul hh.2.1).add
        (hA1.contDiffAt.clm_apply (cross_cd hψ hh.1))).congr_of_eventuallyEq (product hψ hh.1 a)
    · exact contDiffAt_const.congr_of_eventuallyEq (op_zero a (hw0 y hy))
  constructor
  · obtain ⟨L,hL,_,hU⟩ := gain0 hw2 hw hK hf1 (op_supp a hw)
    have hr' : Reg 0 (dd w) x := by
      rw [Reg]
      exact ⟨(contDiff_zero.mpr (du_cont hw2)).contDiffAt,_,by positivity,univ,univ_mem,
        fun s hs y _ z _ => hU s hs y z⟩
    exact (reg_succ (hw2.contDiffAt.of_le (by decide))
      (reg_succ (hw2.fderiv_right (m := 1) le_rfl).contDiffAt hr')).congr hwe
  · intro hq
    refine (gain1 hw2 hw hK (fun _ => reg_of_cd hA.contDiffAt) hk ?_
      (op_supp a hw)).contDiffAt.congr_of_eventuallyEq hwe
    intro y
    by_cases hy : y ∈ tsupport ψ
    · have hh := h y hy
      obtain ⟨hr',hd'⟩ := hh.2.2 hq
      have hp : Reg 1 ψ y := reg_of_cd (hψ.contDiffAt.of_le (by simp))
      have hq' := (reg_of_cd (n := 1) (hA.contDiffAt (x := y))).app
        (cross_reg hψ (reg_succ (hh.1.of_le (by decide)) hd'))
      exact ((hp.prod (hr'.prod hq')).comp (P := fun p : ℝ × ℝ × ℝ => p.1*p.2.1+p.2.2)
        (by fun_prop)).congr (product hψ hh.1 a)
    · exact (reg_of_cd contDiffAt_const).congr (op_zero a (hw0 y hy))

end Submission.Obl.Clifford__stripRegularity
