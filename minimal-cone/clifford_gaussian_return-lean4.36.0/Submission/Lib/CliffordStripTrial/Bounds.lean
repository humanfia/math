import Mathlib

/-! # Geometric bounds on finite jets and triangular substitutions -/

open Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordStripTrial

variable {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {x : E} {n : ℕ} {A B L R : ℝ} {f : E → F} {g : E → G}

/-- A bound on the whole jet at one point. The geometric form allows
a separate length scale in each factor of a product. -/
def JBound (n : ℕ) (A L : ℝ) (f : E → F) (x : E) : Prop :=
  ∀ i : ℕ, i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ A * L^i

theorem JBound.congr {g : E → F} (h : JBound n A L f x) (he : f =ᶠ[𝓝 x] g) :
    JBound n A L g x := fun i hi => by
  rw [← (he.iteratedFDeriv ℝ i).self_of_nhds]
  exact h i hi

theorem local_bilinear (P : F →L[ℝ] G →L[ℝ] H) (hP : ‖P‖ ≤ 1)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y => P (f y) (g y)) x‖ ≤
      ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (j-i) g x‖ := by
  obtain ⟨U,hU,hu⟩ := hf.contDiffOn (m := j) (by simp) (by simp)
  obtain ⟨V,hV,hv⟩ := hg.contDiffOn (m := j) (by simp) (by simp)
  obtain ⟨W,hw,ho,hx⟩ := mem_nhds_iff.mp (inter_mem hU hV)
  have h := P.norm_iteratedFDerivWithin_le_of_bilinear
    (hu.mono (hw.trans inter_subset_left)) (hv.mono (hw.trans inter_subset_right))
    ho.uniqueDiffOn hx (n := j) le_rfl
  simp only [fun (i : ℕ) {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] (u : E → K) =>
    iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := u) i ho hx] at h
  exact h.trans (mul_le_of_le_one_left (by positivity) hP)

theorem JBound.bilinear (P : F →L[ℝ] G →L[ℝ] H) (hP : ‖P‖ ≤ 1)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (ha : JBound n A L f x) (hb : JBound n B R g x) :
    JBound n (A*B) (L+R) (fun y => P (f y) (g y)) x := by
  intro j hj
  refine (local_bilinear P hP hf hg j).trans ?_
  rw [add_pow,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have ij := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (ha i (ij.trans hj)) (Nat.cast_nonneg _))
    (hb (j-i) ((Nat.sub_le _ _).trans hj)) (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (ha i (ij.trans hj))))).trans_eq ?_
  ring

theorem JBound.mul {f g : E → ℝ} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (ha : JBound n A L f x) (hb : JBound n B R g x) :
    JBound n (A*B) (L+R) (fun y => f y * g y) x := by
  apply JBound.bilinear (ContinuousLinearMap.mul ℝ ℝ) _ hf hg ha hb
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun s => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun t => ?_
  change ‖s*t‖ ≤ _
  rw [one_mul,norm_mul]

/-- Control a change of variables by iterating the pulled back
first derivative. Only derivatives of the inverse Jacobian in the
original coordinates enter. -/
theorem pull_bound {X : E → E} {Y : E → E →L[ℝ] E}
    (hX : ContDiffAt ℝ ∞ X x) (hY : ContDiffAt ℝ ∞ Y x)
    (hXY : ∀ᶠ y in 𝓝 x, (fderiv ℝ X y).comp (Y y) = ContinuousLinearMap.id ℝ E)
    (hXs : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ X y)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hl : 0 ≤ L) (hr : 0 ≤ R)
    (hf : ContDiff ℝ ∞ f) (h : JBound n A L (f ∘ X) x)
    (hy : JBound n B R Y x) :
    ‖iteratedFDeriv ℝ n f (X x)‖ ≤ A * (B*(L+n*R))^n := by
  induction n generalizing F A L with
  | zero => simpa [norm_iteratedFDeriv_zero] using h 0 le_rfl
  | succ n ih =>
    have hf' : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
    have hfx : ContDiffAt ℝ ∞ (f ∘ X) x := hf.contDiffAt.comp _ hX
    have hd : JBound n (A*L) L (fderiv ℝ (f ∘ X)) x := by
      intro j hj
      rw [norm_iteratedFDeriv_fderiv]
      exact (h _ (Nat.succ_le_succ hj)).trans_eq (by rw [pow_succ',mul_assoc])
    have he : (fun p => (fderiv ℝ (f ∘ X) p).comp (Y p)) =ᶠ[𝓝 x] fderiv ℝ f ∘ X := by
      filter_upwards [hXY,hXs] with y e d
      rw [fderiv_comp y (hf.differentiable (by simp) _) d, ContinuousLinearMap.comp_assoc,e]
      rfl
    have hy' : JBound n B R Y x := fun j hj => hy j (Nat.le_succ_of_le hj)
    have hu : JBound n (A*L*B) (L+R) (fderiv ℝ f ∘ X) x :=
      (JBound.bilinear (ContinuousLinearMap.compL ℝ E E F) (ContinuousLinearMap.norm_compL_le ..)
        (hfx.fderiv_right (by simp)) hY hd hy').congr he
    rw [← norm_iteratedFDeriv_fderiv]
    refine (ih (by positivity) (by positivity) hf' hu hy').trans ?_
    rw [Nat.cast_succ,show L+R+n*R = L+(n+1:ℝ)*R by ring,pow_succ]
    have hle : L ≤ L + ((n:ℝ)+1)*R := le_add_of_nonneg_right (by positivity)
    calc
      _ ≤ A*(L+((n:ℝ)+1)*R)*B*(B*(L+((n:ℝ)+1)*R))^n := by gcongr
      _ = _ := by ring


/-- Invert a field of operators locally. The radius loss is determined
by a single binomial inequality, independent of the Banach space. -/
theorem inverse_bound {X Y : E → F →L[ℝ] F}
    (hX : ContDiffAt ℝ ∞ X x) (hY : ContDiffAt ℝ ∞ Y x)
    (hXY : ∀ᶠ y in 𝓝 x, (X y).comp (Y y) = ContinuousLinearMap.id ℝ F)
    (hYX : (Y x).comp (X x) = ContinuousLinearMap.id ℝ F)
    (hb : 0 ≤ B) (hl : 0 ≤ L) (_hr : 0 ≤ R)
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i X x‖ ≤ L^i)
    (hy : ‖Y x‖ ≤ B)
    (ht : ∀ i : ℕ, 1 ≤ i → i ≤ n → B*((L+R)^i-R^i) ≤ R^i) :
    JBound n B R Y x := by
  let Z : E → F →L[ℝ] F := (fun _ => X x) - X
  let V (y : E) := (Z y).comp (Y y)
  let P := ContinuousLinearMap.compL ℝ F F F (Y x)
  have hP : ‖P‖ ≤ B := by
    refine ((ContinuousLinearMap.compL ℝ F F F).le_opNorm (Y x)).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_compL_le ..)).trans hy
  have hz : ContDiffAt ℝ ∞ Z x := contDiffAt_const.sub hX
  have hv : ContDiffAt ℝ ∞ V x := hz.clm_comp hY
  have he : Y =ᶠ[𝓝 x] ((fun _ => Y x) + (P ∘ V)) := by
    filter_upwards [hXY] with y e
    change Y y = Y x + (Y x).comp ((X x - X y).comp (Y y))
    rw [ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_sub,
      ← ContinuousLinearMap.comp_assoc,hYX,e,ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_id,add_sub_cancel]
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    by_cases hn : j = 0
    · subst j; simpa [norm_iteratedFDeriv_zero] using hy
    have hp : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hn
    have he' := (he.iteratedFDeriv ℝ j).self_of_nhds
    rw [iteratedFDeriv_add_apply contDiffAt_const
      ((P.contDiff.contDiffAt.comp _ hv).of_le (by simp)),
      iteratedFDeriv_const_of_ne hn,Pi.zero_apply,zero_add,
      P.iteratedFDeriv_comp_left hv (by simp)] at he'
    rw [he']
    refine (P.norm_compContinuousMultilinearMap_le _).trans ((mul_le_mul_of_nonneg_right hP
      (norm_nonneg _)).trans ?_)
    have hV : ‖iteratedFDeriv ℝ j V x‖ ≤ B*((L+R)^j - R^j) := by
      refine (local_bilinear (ContinuousLinearMap.compL ℝ F F F)
        (ContinuousLinearMap.norm_compL_le ..) hz hY j).trans ?_
      rw [add_pow, Finset.sum_range_succ', Finset.sum_range_succ',
        norm_iteratedFDeriv_zero,show Z x = 0 from sub_self _,norm_zero,mul_zero,zero_mul,add_zero,
        pow_zero,one_mul,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one,
        add_sub_cancel_right,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have il := Finset.mem_range.mp hi
      have hZ : ‖iteratedFDeriv ℝ (i+1) Z x‖ ≤ L^(i+1) := by
        dsimp only [Z]
        rw [iteratedFDeriv_sub_apply contDiffAt_const (hX.of_le (by simp)),
          iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i),Pi.zero_apply,zero_sub,norm_neg]
        exact h _ (by omega) (by omega)
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hZ (Nat.cast_nonneg _))
        (ih (j-(i+1)) (by omega) (by omega)) (norm_nonneg _) (by positivity)).trans_eq ?_
      ring
    exact mul_le_mul_of_nonneg_left (hV.trans (ht j hp hj)) hb

end Submission.Lib.CliffordStripTrial
