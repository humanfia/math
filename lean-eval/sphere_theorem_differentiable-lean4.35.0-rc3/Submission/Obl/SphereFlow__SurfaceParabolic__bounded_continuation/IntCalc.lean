import Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation.Defs

/-!
# Calculus helpers for the interior estimates

Generic facts about iterated derivatives on open sets:

* smoothness of iterated derivatives, symmetry of second derivatives;
* `int_iteratedFDeriv_fderiv_apply`: iterated derivatives commute with a directional derivative;
* `int_iteratedFDeriv_slice`: the spatial iterated derivative of a slice `y ↦ G (t, y)` is the
  restriction of the full iterated derivative of `G` to spatial directions;
* joint smoothness and time derivatives of spatial iterated derivatives of space-time functions;
* Leibniz bounds at a point of an open set.
-/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation

section Generic

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

theorem int_contDiffAt_of_open {f : X → Y} {U : Set X} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {x : X} (hx : x ∈ U) (n : ℕ) : ContDiffAt ℝ n f x :=
  (hf.contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast le_top)

theorem int_differentiableAt_of_open {f : X → Y} {U : Set X} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {x : X} (hx : x ∈ U) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

/-- Iterated derivatives of a smooth function on an open set are smooth there. -/
theorem int_contDiffOn_iteratedFDeriv {f : X → Y} {U : Set X} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (m : ℕ) : ContDiffOn ℝ ∞ (iteratedFDeriv ℝ m f) U := by
  intro x hx
  have h := (hf.contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right (m := ∞) (i := m) (by simp)
  exact h.contDiffWithinAt

theorem int_contDiffOn_fderiv {f : X → Y} {U : Set X} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (fderiv ℝ f) U :=
  hf.fderiv_of_isOpen hU (by simp)

theorem int_contDiffOn_fderiv_apply {f : X → Y} {U : Set X} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (v : X) : ContDiffOn ℝ ∞ (fun y => fderiv ℝ f y v) U :=
  (int_contDiffOn_fderiv hU hf).clm_apply contDiffOn_const

/-- Directional derivative of a CLM-valued function applied to a constant vector. -/
theorem int_fderiv_apply_const {L : X → (X →L[ℝ] Y)} {x : X} (hL : DifferentiableAt ℝ L x)
    (v u : X) : fderiv ℝ (fun y => L y v) x u = fderiv ℝ L x u v := by
  rw [fderiv_clm_apply hL (differentiableAt_const v)]
  simp

/-- Iterated derivatives commute with a directional derivative. -/
theorem int_iteratedFDeriv_fderiv_apply {f : X → Y} {U : Set X} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (v : X) (m : ℕ) : ∀ x ∈ U,
    iteratedFDeriv ℝ m (fun y => fderiv ℝ f y v) x = fderiv ℝ (iteratedFDeriv ℝ m f) x v := by
  induction m with
  | zero =>
    intro x hx
    ext u
    rw [iteratedFDeriv_zero_apply, iteratedFDeriv_zero_eq_comp, LinearIsometryEquiv.comp_fderiv]
    simp
  | succ m ih =>
    intro x hx
    have hev : iteratedFDeriv ℝ m (fun y => fderiv ℝ f y v) =ᶠ[𝓝 x]
        fun y => fderiv ℝ (iteratedFDeriv ℝ m f) y v :=
      Filter.eventually_of_mem (hU.mem_nhds hx) ih
    have hg := int_contDiffOn_iteratedFDeriv hU hf m
    have hdg : DifferentiableAt ℝ (fderiv ℝ (iteratedFDeriv ℝ m f)) x :=
      int_differentiableAt_of_open hU (int_contDiffOn_fderiv hU hg) hx
    have hsymm := (hg.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt (by simp)
    ext u
    have hd1 : DifferentiableAt ℝ (iteratedFDeriv ℝ (m + 1) f) x :=
      int_differentiableAt_of_open hU (int_contDiffOn_iteratedFDeriv hU hf (m + 1)) hx
    have hd2 : DifferentiableAt ℝ (fun y => fderiv ℝ (iteratedFDeriv ℝ m f) y (u 0)) x :=
      hdg.clm_apply (differentiableAt_const _)
    rw [iteratedFDeriv_succ_apply_left, hev.fderiv_eq, int_fderiv_apply_const hdg,
      ← fderiv_continuousMultilinear_apply_const_apply hd1 u v]
    have hfun : (fun y => iteratedFDeriv ℝ (m + 1) f y u) =
        fun y => fderiv ℝ (iteratedFDeriv ℝ m f) y (u 0) (Fin.tail u) := rfl
    rw [hfun, fderiv_continuousMultilinear_apply_const_apply hd2 (Fin.tail u) v,
      int_fderiv_apply_const hdg, hsymm (u 0) v]

/-- The spatial iterated derivative of a slice is the restriction of the full iterated
derivative to spatial directions. -/
theorem int_iteratedFDeriv_slice {G : ℝ × X → Y} {U : Set (ℝ × X)} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (m : ℕ) : ∀ q ∈ U,
    iteratedFDeriv ℝ m (fun y => G (q.1, y)) q.2 =
      (iteratedFDeriv ℝ m G q).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ ℝ X) := by
  induction m with
  | zero =>
    intro q hq
    ext u
    simp [iteratedFDeriv_zero_apply]
  | succ m ih =>
    intro q hq
    have hopen : IsOpen {y : X | (q.1, y) ∈ U} :=
      hU.preimage (continuous_const.prodMk continuous_id)
    have hev : iteratedFDeriv ℝ m (fun y => G (q.1, y)) =ᶠ[𝓝 q.2]
        fun y => (iteratedFDeriv ℝ m G (q.1, y)).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inr ℝ ℝ X) := by
      filter_upwards [hopen.mem_nhds (by simpa using hq)] with y hy
      exact ih (q.1, y) hy
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ m G) q :=
      int_differentiableAt_of_open hU (int_contDiffOn_iteratedFDeriv hU hG m) hq
    have h1 : HasFDerivAt (fun y => iteratedFDeriv ℝ m G (q.1, y))
        ((fderiv ℝ (iteratedFDeriv ℝ m G) q).comp (ContinuousLinearMap.inr ℝ ℝ X)) q.2 := by
      have hd' : DifferentiableAt ℝ (iteratedFDeriv ℝ m G) (q.1, q.2) := hd
      exact hd'.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)
    have hchain := (ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin m => ContinuousLinearMap.inr ℝ ℝ X)).hasFDerivAt.comp q.2 h1
    ext u
    rw [iteratedFDeriv_succ_apply_left, hev.fderiv_eq]
    have hc' : fderiv ℝ (fun y => (iteratedFDeriv ℝ m G (q.1, y)).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inr ℝ ℝ X)) q.2 =
        (ContinuousMultilinearMap.compContinuousLinearMapL
          (fun _ : Fin m => ContinuousLinearMap.inr ℝ ℝ X)).comp
          ((fderiv ℝ (iteratedFDeriv ℝ m G) q).comp (ContinuousLinearMap.inr ℝ ℝ X)) :=
      hchain.fderiv
    rw [hc']
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousMultilinearMap.compContinuousLinearMapL_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousLinearMap.inr_apply]
    rw [iteratedFDeriv_succ_apply_left]
    rfl

theorem int_iteratedFDeriv_congr {f g : X → Y} {U : Set X} (hU : IsOpen U) (h : EqOn f g U)
    {x : X} (hx : x ∈ U) (n : ℕ) : iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n g x := by
  have hev : f =ᶠ[𝓝 x] g := Filter.eventually_of_mem (hU.mem_nhds hx) h
  exact (hev.iteratedFDeriv ℝ n).eq_of_nhds

/-- Joint smoothness of spatial iterated derivatives. -/
theorem int_contDiffOn_slice_iteratedFDeriv {w : ℝ → X → Y} {U : Set (ℝ × X)} (hU : IsOpen U)
    (hw : ContDiffOn ℝ ∞ (fun q : ℝ × X => w q.1 q.2) U) (m : ℕ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × X => iteratedFDeriv ℝ m (w q.1) q.2) U := by
  have h := (ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin m => ContinuousLinearMap.inr ℝ ℝ X)).contDiff.comp_contDiffOn
      (int_contDiffOn_iteratedFDeriv hU hw m)
  refine h.congr ?_
  intro q hq
  exact int_iteratedFDeriv_slice hU hw m q hq

/-- Time derivative of spatial iterated derivatives. -/
theorem int_hasDerivAt_slice_iteratedFDeriv {w : ℝ → X → Y} {U : Set (ℝ × X)} (hU : IsOpen U)
    (hw : ContDiffOn ℝ ∞ (fun q : ℝ × X => w q.1 q.2) U) {V : ℝ → X → Y}
    (hV : ∀ q ∈ U, HasDerivAt (fun s => w s q.2) (V q.1 q.2) q.1) (m : ℕ) {t : ℝ} {z : X}
    (hq : (t, z) ∈ U) :
    HasDerivAt (fun s => iteratedFDeriv ℝ m (w s) z) (iteratedFDeriv ℝ m (V t) z) t := by
  set W : ℝ × X → Y := fun q => w q.1 q.2 with hWdef
  set Wt : ℝ × X → Y := fun q => fderiv ℝ W q (1, 0) with hWtdef
  have hWt : ContDiffOn ℝ ∞ Wt U := int_contDiffOn_fderiv_apply hU hw (1, 0)
  have hWtV : ∀ q ∈ U, Wt q = V q.1 q.2 := by
    intro q hq
    have hd' : DifferentiableAt ℝ W (q.1, q.2) := int_differentiableAt_of_open hU hw hq
    have h1 := hd'.hasFDerivAt.comp_hasDerivAt q.1
      ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2))
    exact h1.unique (hV q hq)
  set Ψ : ContinuousMultilinearMap ℝ (fun _ : Fin m => ℝ × X) Y →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin m => X) Y :=
    ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin m => ContinuousLinearMap.inr ℝ ℝ X) with hΨ
  have hopen : IsOpen {s : ℝ | (s, z) ∈ U} := hU.preimage (continuous_id.prodMk continuous_const)
  have hev : (fun s => iteratedFDeriv ℝ m (w s) z) =ᶠ[𝓝 t]
      fun s => Ψ (iteratedFDeriv ℝ m W (s, z)) := by
    filter_upwards [hopen.mem_nhds hq] with s hs
    exact int_iteratedFDeriv_slice hU hw m (s, z) hs
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ m W) (t, z) :=
    int_differentiableAt_of_open hU (int_contDiffOn_iteratedFDeriv hU hw m) hq
  have hder : HasDerivAt (fun s => Ψ (iteratedFDeriv ℝ m W (s, z)))
      (Ψ (fderiv ℝ (iteratedFDeriv ℝ m W) (t, z) (1, 0))) t := by
    have h1 : HasDerivAt (fun s => iteratedFDeriv ℝ m W (s, z))
        (fderiv ℝ (iteratedFDeriv ℝ m W) (t, z) (1, 0)) t :=
      hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z))
    exact Ψ.hasFDerivAt.comp_hasDerivAt t h1
  have hval : Ψ (fderiv ℝ (iteratedFDeriv ℝ m W) (t, z) (1, 0)) = iteratedFDeriv ℝ m (V t) z := by
    rw [← int_iteratedFDeriv_fderiv_apply hU hw (1, 0) m (t, z) hq]
    have h2 := int_iteratedFDeriv_slice hU hWt m (t, z) hq
    have h3 : iteratedFDeriv ℝ m (fun y => Wt (t, y)) z = iteratedFDeriv ℝ m (V t) z := by
      have hopen' : IsOpen {y : X | (t, y) ∈ U} :=
        hU.preimage (continuous_const.prodMk continuous_id)
      exact int_iteratedFDeriv_congr hopen' (fun y hy => hWtV (t, y) hy) hq m
    rw [← h3, h2]
    rfl
  rw [← hval]
  exact hder.congr_of_eventuallyEq hev

/-- Leibniz bound at a point of an open set. -/
theorem int_norm_iteratedFDeriv_smul_le {f : X → ℝ} {g : X → Y} {U : Set X} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) {x : X} (hx : x ∈ U) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => f y • g y) x‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
        ‖iteratedFDeriv ℝ (n - i) g x‖ := by
  have h := norm_iteratedFDerivWithin_smul_le hf hg hU.uniqueDiffOn hx (n := n)
    (by exact_mod_cast le_top)
  simp only [iteratedFDerivWithin_of_isOpen _ hU hx] at h
  exact h

theorem int_leibniz_bound {f : X → ℝ} {g : X → Y} {U : Set X} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) {x : X} (hx : x ∈ U) (n : ℕ) (M : ℝ)
    (hM : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ ≤ M) :
    ‖iteratedFDeriv ℝ n (fun y => f y • g y) x‖ ≤ 2 ^ n * M := by
  refine (int_norm_iteratedFDeriv_smul_le hU hf hg hx n).trans ?_
  calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
        ‖iteratedFDeriv ℝ (n - i) g x‖
      ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * M := by
        apply Finset.sum_le_sum
        intro i hi
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hM i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
          (by positivity)
    _ = 2 ^ n * M := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose n

theorem int_leibniz_rem {f : X → ℝ} {g : X → Y} {U : Set X} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) {x : X} (hx : x ∈ U) (n : ℕ) (M : ℝ)
    (hM0 : 0 ≤ M)
    (hM : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ ≤ M) :
    ‖iteratedFDeriv ℝ n (fun y => f y • g y) x - f x • iteratedFDeriv ℝ n g x‖ ≤ 2 ^ n * M := by
  have hf' : ContDiffOn ℝ ∞ (fun y => f y - f x) U := hf.sub contDiffOn_const
  have hsplit : (fun y => f y • g y) = (fun y => (f y - f x) • g y) + fun y => f x • g y := by
    funext y; simp [sub_smul]
  have h1 : ContDiffAt ℝ n (fun y => (f y - f x) • g y) x :=
    int_contDiffAt_of_open hU (hf'.smul hg) hx n
  have h2 : ContDiffAt ℝ n (fun y => f x • g y) x :=
    int_contDiffAt_of_open hU (contDiffOn_const.smul hg) hx n
  rw [hsplit, iteratedFDeriv_add_apply h1 h2,
    iteratedFDeriv_const_smul_apply' (int_contDiffAt_of_open hU hg hx n), add_sub_cancel_right]
  apply int_leibniz_bound hU hf' hg hx n M
  intro i hi
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0
    simp [norm_iteratedFDeriv_zero, hM0]
  · have hDi : iteratedFDeriv ℝ i (fun y => f y - f x) x = iteratedFDeriv ℝ i f x := by
      have h := iteratedFDeriv_sub_apply (f := f) (g := fun _ => f x)
        (int_contDiffAt_of_open hU hf hx i) (contDiffAt_const (c := f x)) (x := x)
      rw [iteratedFDeriv_const_of_ne (by omega)] at h
      simp only [Pi.zero_apply, sub_zero] at h
      exact h
    rw [hDi]
    exact hM i hpos hi

theorem int_norm_iteratedFDeriv_fderiv_apply {f : X → Y} {U : Set X} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {x : X} (hx : x ∈ U) (v : X) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => fderiv ℝ f y v) x‖ ≤ ‖v‖ * ‖iteratedFDeriv ℝ (n + 1) f x‖ := by
  rw [← norm_iteratedFDeriv_fderiv]
  exact norm_iteratedFDeriv_clm_apply_const
    (int_contDiffAt_of_open hU (int_contDiffOn_fderiv hU hf) hx n) le_rfl

theorem int_norm_iteratedFDeriv_const_smul {g : X → Y} {U : Set X} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) {x : X} (hx : x ∈ U) (c : ℝ) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => c • g y) x‖ = |c| * ‖iteratedFDeriv ℝ n g x‖ := by
  rw [iteratedFDeriv_const_smul_apply' (int_contDiffAt_of_open hU hg hx n), norm_smul,
    Real.norm_eq_abs]

end Generic

end Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation
