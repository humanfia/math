import Submission.Lib.CliffordEven.Reflect

/-! # Smooth factorization through a square, with parameters

The divided derivative is again even and smooth. Iterating this observation
gives smoothness up to the boundary in the squared variable. -/
open Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordEven.Seeley

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Space → F}

structure Symmetric (f : Space → F) : Prop where
  smooth : ContDiff ℝ ∞ f
  even : ∀ z : Space, f (-z.1,z.2) = f z

def mirror : Space →L[ℝ] Space :=
  (-(ContinuousLinearMap.fst ℝ ℝ Plane)).prod (ContinuousLinearMap.snd ℝ ℝ Plane)

def e : Space := (1,0)

theorem Symmetric.covariance (h : Symmetric f) (z v : Space) :
    fderiv ℝ f (-z.1,z.2) (-v.1,v.2) = fderiv ℝ f z v := by
  have he : f ∘ mirror = f := funext h.even
  have hd := ((h.smooth.differentiable (by simp) (mirror z)).hasFDerivAt.comp
    z mirror.hasFDerivAt).fderiv
  rw [he] at hd
  exact DFunLike.congr_fun hd.symm v

theorem Symmetric.odd (h : Symmetric f) (z : Space) :
    fderiv ℝ f (-z.1,z.2) e = -fderiv ℝ f z e := by
  have he : (-e.1,e.2) = -e := by simp [e]
  have hc := h.covariance z e
  rw [he,map_neg] at hc
  exact neg_eq_iff_eq_neg.mp hc

variable [CompleteSpace F]

theorem divide_axis (h : ContDiff ℝ ∞ f) (h₀ : ∀ y, f (0,y) = 0) :
    ∃ a : Space → F, ContDiff ℝ ∞ a ∧ ∀ z, (2*z.1) • a z = f z := by
  let A := fun p : Space × ℝ => fderiv ℝ f (p.2*p.1.1,p.1.2) e
  have ha : ContDiff ℝ ∞ A :=
    ((h.fderiv_right (by simp)).clm_apply (contDiff_const (c := e))).comp
      ((contDiff_snd.mul contDiff_fst.fst).prodMk contDiff_fst.snd)
  refine ⟨fun z => (1/2:ℝ) • ∫ t in (0:ℝ)..1, A (z,t),
    contDiff_const.smul ha.parametric_intervalIntegral,?_⟩
  intro z
  have hh (t : ℝ) : HasDerivAt (fun s => f (s*z.1,z.2)) (z.1 • A (z,t)) t := by
    have he := (h.differentiable (by simp) (t*z.1,z.2)).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id' t).mul_const z.1).prodMk (hasDerivAt_const t z.2))
    rw [show (1*z.1,(0:Plane)) = z.1 • e by simp [e],map_smul] at he
    exact he
  have hc : Continuous (fun t => z.1 • A (z,t)) :=
    continuous_const.smul (ha.continuous.comp (continuous_const.prodMk continuous_id))
  rw [smul_smul,show 2*z.1*(1/2)=z.1 by ring,← intervalIntegral.integral_smul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hh t) (hc.intervalIntegrable _ _)]
  simp [h₀]

theorem Symmetric.quotient (h : Symmetric f) :
    ∃ a : Space → F, Symmetric a ∧ ∀ z, (2*z.1) • a z = fderiv ℝ f z e := by
  have hs : ContDiff ℝ ∞ (fun z => fderiv ℝ f z e) :=
    (h.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  have h₀ (y : Plane) : fderiv ℝ f (0,y) e = 0 := by
    have ho := h.odd (0,y)
    simp only [neg_zero] at ho
    apply smul_right_injective F (by norm_num : (2:ℝ) ≠ 0)
    dsimp only
    rw [two_smul,smul_zero,← sub_neg_eq_add,← ho,sub_self]
  obtain ⟨a,ha,he⟩ := divide_axis hs h₀
  refine ⟨a,⟨ha,?_⟩,he⟩
  intro z
  by_cases hz : z.1 = 0
  · rw [hz,neg_zero,← hz]
  apply smul_right_injective F (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hz)
  have hn := he (-z.1,z.2)
  simp only [mul_neg,neg_smul,h.odd] at hn
  dsimp only
  rw [he]
  exact neg_injective hn

def root (z : Space) : Space := (√z.1,z.2)
def pull (f : Space → F) := f ∘ root

omit [CompleteSpace F] in
theorem Symmetric.cont (h : Symmetric f) : Continuous (pull f) :=
  h.smooth.continuous.comp (continuous_fst.sqrt.prodMk continuous_snd)

def upper := {z : Space | 0 < z.1}

theorem Symmetric.deriv (h : Symmetric f) :
    ∃ g : Space → Space →L[ℝ] F, Symmetric g ∧
      ∀ z ∈ upper, HasFDerivAt (pull f) (pull g z) z := by
  obtain ⟨a,ha,he⟩ := h.quotient
  let g := fun z : Space =>
    (ContinuousLinearMap.fst ℝ ℝ Plane).smulRight (a z) + (fderiv ℝ f z).comp parallel
  refine ⟨g,⟨(contDiff_const.smulRight ha.smooth).add
    ((h.smooth.fderiv_right (by simp)).clm_comp contDiff_const),?_⟩,?_⟩
  · intro z
    apply ContinuousLinearMap.ext
    intro v
    change v.1 • a (-z.1,z.2) + fderiv ℝ f (-z.1,z.2) (0,v.2) =
      v.1 • a z + fderiv ℝ f z (0,v.2)
    rw [ha.even]
    exact congrArg (_ + ·) (by simpa using h.covariance z (0,v.2))
  · intro z hz
    have hp : 0 < z.1 := hz
    have hd := (((ContinuousLinearMap.fst ℝ ℝ Plane).hasFDerivAt (x := z)).sqrt hp.ne').prodMk
      (ContinuousLinearMap.snd ℝ ℝ Plane).hasFDerivAt
    have hb := (h.smooth.differentiable (by simp) (root z)).hasFDerivAt.comp z hd
    apply HasFDerivAt.congr_fderiv hb
    apply ContinuousLinearMap.ext
    intro v
    let c := 1/(2*√z.1)*v.1
    have hv : ((c,v.2) : Space) = c • e + (0,v.2) := by simp [e]
    have hc : c * (2 * (root z).1) = v.1 := by
      have hn := (Real.sqrt_pos.mpr hp).ne'
      dsimp [c,root]
      field_simp
    change fderiv ℝ f (root z) (c,v.2) =
      v.1 • a (root z) + fderiv ℝ f (root z) (0,v.2)
    rw [hv,map_add,map_smul,← he,smul_smul,hc]

theorem Symmetric.closed_deriv (h : Symmetric f) :
    ∃ g : Space → Space →L[ℝ] F, Symmetric g ∧
      ∀ z, HasFDerivWithinAt (pull f) (pull g z) pos z := by
  obtain ⟨g,hg,hd⟩ := h.deriv
  refine ⟨g,hg,fun z => ?_⟩
  have ho : IsOpen upper := isOpen_lt continuous_const continuous_fst
  have hv : Convex ℝ upper :=
    convex_halfSpace_gt (ContinuousLinearMap.fst ℝ ℝ Plane).isLinear 0
  have hp : closure upper = pos := by
    rw [show upper = Ioi (0:ℝ) ×ˢ (univ : Set Plane) by ext; simp [upper],
      closure_prod_eq,closure_Ioi,closure_univ]
    ext
    simp [pos]
  have hd' : DifferentiableOn ℝ (pull f) upper :=
    fun y hy => (hd y hy).differentiableAt.differentiableWithinAt
  have ht : Tendsto (fderiv ℝ (pull f)) (𝓝[upper] z) (𝓝 (pull g z)) := by
    apply (hg.cont.continuousWithinAt (x := z) (s := upper)).tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy using (hd y hy).fderiv.symm
  rw [← hp]
  exact hasFDerivWithinAt_closure_of_tendsto_fderiv hd' hv ho
    (fun _ _ => h.cont.continuousWithinAt) ht

theorem pull_smooth (n : ℕ) :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      {g : Space → V}, Symmetric g → ContDiffOn ℝ n (pull g) pos := by
  induction n with
  | zero =>
    intro V _ _ _ g h
    exact contDiffOn_zero.mpr h.cont.continuousOn
  | succ n ih =>
    intro V _ _ _ g h
    obtain ⟨k,hk,hd⟩ := h.closed_deriv
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderivWithin positive_unique]
    exact ⟨fun z _ => (hd z).differentiableWithinAt,by simp,
      (ih hk).congr fun z hz => (hd z).fderivWithin (positive_unique z hz)⟩

/-- Whitney's factorization for an even function in the presence of two parameters. -/
theorem evenFactorization (u : ℝ × ℝ × ℝ → ℝ) (hu : ContDiff ℝ ∞ u)
    (he : ∀ a b y : ℝ, u (-a,b,y) = u (a,b,y)) :
    ∃ w : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ w ∧ ∀ a b y : ℝ, u (a,b,y) = w (a^2,b,y) := by
  have h : Symmetric u := ⟨hu,fun z => he z.1 z.2.1 z.2.2⟩
  obtain ⟨w,hw,heq⟩ := extend (contDiffOn_infty.mpr fun n => pull_smooth n h)
  refine ⟨w,hw,fun a b y => ?_⟩
  rw [heq (show (a^2,b,y) ∈ pos from sq_nonneg a)]
  simp only [pull,Function.comp_apply,root,Real.sqrt_sq_eq_abs]
  rcases le_total 0 a with ha|ha
  · rw [abs_of_nonneg ha]
  · rw [abs_of_nonpos ha,he]

end Submission.Lib.CliffordEven.Seeley
