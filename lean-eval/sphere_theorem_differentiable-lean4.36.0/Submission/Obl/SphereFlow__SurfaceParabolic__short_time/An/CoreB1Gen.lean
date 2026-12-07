import Mathlib
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.Basic

/-!
# Generic analysis on `R2` for the energy inequality (worker CoreB1)

Cutoff lemmas, integration by parts, directional and word derivatives, symmetry of mixed partial
derivatives along words, and comparisons between operator norms of iterated derivatives and the
sums `hs2`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__SurfaceParabolic__short_time
namespace B1

/-! ### Cutoff lemmas -/

theorem eventually_zero_of_not_mem {K : Set R2} (hK : IsClosed K) {h : R2 → ℝ}
    (h0 : ∀ z, z ∉ K → h z = 0) {z : R2} (hz : z ∉ K) : h =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
  filter_upwards [hK.isOpen_compl.mem_nhds hz] with y hy
  exact h0 y hy

theorem continuous_of_on {T K : Set R2} (hT : IsOpen T) (hK : IsClosed K) (hKT : K ⊆ T)
    {h : R2 → ℝ} (hh : ContinuousOn h T) (h0 : ∀ z, z ∉ K → h z = 0) : Continuous h := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ T
  · exact hh.continuousAt (hT.mem_nhds hz)
  · have hzK : z ∉ K := fun h => hz (hKT h)
    exact continuousAt_const.congr (eventually_zero_of_not_mem hK h0 hzK).symm

theorem hasCompactSupport_of {K : Set R2} (hK : IsCompact K) {h : R2 → ℝ}
    (h0 : ∀ z, z ∉ K → h z = 0) : HasCompactSupport h :=
  HasCompactSupport.intro hK (fun z hz => h0 z hz)

theorem integrable_of_on {T K : Set R2} (hT : IsOpen T) (hK : IsCompact K) (hKT : K ⊆ T)
    {h : R2 → ℝ} (hh : ContinuousOn h T) (h0 : ∀ z, z ∉ K → h z = 0) : Integrable h :=
  (continuous_of_on hT hK.isClosed hKT hh h0).integrable_of_hasCompactSupport
    (hasCompactSupport_of hK h0)

theorem contDiff_of_on {T K : Set R2} (hT : IsOpen T) (hK : IsClosed K) (hKT : K ⊆ T)
    {h : R2 → ℝ} {n : WithTop ℕ∞} (hh : ContDiffOn ℝ n h T) (h0 : ∀ z, z ∉ K → h z = 0) :
    ContDiff ℝ n h := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ T
  · exact hh.contDiffAt (hT.mem_nhds hz)
  · have hzK : z ∉ K := fun h => hz (hKT h)
    exact contDiffAt_const.congr_of_eventuallyEq (eventually_zero_of_not_mem hK h0 hzK)

theorem fderiv_zero_of_not_mem {K : Set R2} (hK : IsClosed K) {h : R2 → ℝ}
    (h0 : ∀ z, z ∉ K → h z = 0) {z : R2} (hz : z ∉ K) : fderiv ℝ h z = 0 := by
  rw [(eventually_zero_of_not_mem hK h0 hz).fderiv_eq]
  simp

theorem tsupport_sub_of {K : Set R2} (hK : IsClosed K) {h : R2 → ℝ}
    (h0 : ∀ z, z ∉ K → h z = 0) : tsupport h ⊆ K :=
  closure_minimal (fun z hz => by_contra fun h => hz (h0 z h)) hK

/-- Integration by parts on `R2` for a `C¹` function `F` vanishing outside a compact subset of an
open set `T` on which `g` is `C¹`. -/
theorem ibp {T K : Set R2} (hT : IsOpen T) (hK : IsCompact K) (hKT : K ⊆ T)
    {F g : R2 → ℝ} (hF : ContDiffOn ℝ 1 F T) (hF0 : ∀ z, z ∉ K → F z = 0)
    (hg : ContDiffOn ℝ 1 g T) (v : R2) :
    ∫ z, F z * fderiv ℝ g z v = - ∫ z, fderiv ℝ F z v * g z := by
  have hFc : ContDiff ℝ 1 F := contDiff_of_on hT hK.isClosed hKT hF hF0
  have hsupp : tsupport F ⊆ K := tsupport_sub_of hK.isClosed hF0
  have hdF0 : ∀ z, z ∉ K → fderiv ℝ F z = 0 := fun z hz =>
    fderiv_zero_of_not_mem hK.isClosed hF0 hz
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · apply integrable_of_on hT hK hKT
    · exact ((hF.continuousOn_fderiv_of_isOpen hT le_rfl).clm_apply continuousOn_const).mul
        hg.continuousOn
    · intro z hz; simp [hdF0 z hz]
  · apply integrable_of_on hT hK hKT
    · exact hF.continuousOn.mul
        ((hg.continuousOn_fderiv_of_isOpen hT le_rfl).clm_apply continuousOn_const)
    · intro z hz; simp [hF0 z hz]
  · apply integrable_of_on hT hK hKT (hF.continuousOn.mul hg.continuousOn)
    intro z hz; simp [hF0 z hz]
  · intro z _; exact hFc.differentiable one_ne_zero z
  · intro z hz
    exact (hg.differentiableOn one_ne_zero z (hKT (hsupp hz))).differentiableAt
      (hT.mem_nhds (hKT (hsupp hz)))

/-! ### Directional and word derivatives -/

/-- The directional derivative. -/
noncomputable def pd (v : R2) (g : R2 → ℝ) : R2 → ℝ := fun z => fderiv ℝ g z v

/-- The derivative along a word of basis directions. -/
noncomputable def dw {j : ℕ} (wd : Fin j → Fin 2) (g : R2 → ℝ) : R2 → ℝ :=
  fun z => iteratedFDeriv ℝ j g z (fun m => eb (wd m))

theorem norm_eb (j : Fin 2) : ‖eb j‖ = 1 := by
  simp [eb]

theorem pd_contDiffAt {g : R2 → ℝ} {z : R2} (hg : ContDiffAt ℝ ∞ g z) (v : R2) :
    ContDiffAt ℝ ∞ (pd v g) z := by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ g) z := hg.fderiv_right (by simp)
  exact h1.clm_apply contDiffAt_const

theorem pd_contDiffOn {T : Set R2} (hT : IsOpen T) {g : R2 → ℝ} (hg : ContDiffOn ℝ ∞ g T)
    (v : R2) : ContDiffOn ℝ ∞ (pd v g) T := fun z hz =>
  (pd_contDiffAt (hg.contDiffAt (hT.mem_nhds hz)) v).contDiffWithinAt

theorem dw_contDiffAt {g : R2 → ℝ} {z : R2} (hg : ContDiffAt ℝ ∞ g z) {j : ℕ}
    (wd : Fin j → Fin 2) : ContDiffAt ℝ ∞ (dw wd g) z := by
  have h1 : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ j g) z := hg.iteratedFDeriv_right (by simp)
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => R2) ℝ
    (fun m => eb (wd m))).contDiff.contDiffAt.comp z h1

theorem dw_contDiffOn {T : Set R2} (hT : IsOpen T) {g : R2 → ℝ} (hg : ContDiffOn ℝ ∞ g T)
    {j : ℕ} (wd : Fin j → Fin 2) : ContDiffOn ℝ ∞ (dw wd g) T := fun z hz =>
  (dw_contDiffAt (hg.contDiffAt (hT.mem_nhds hz)) wd).contDiffWithinAt

theorem dw_zero (wd : Fin 0 → Fin 2) (g : R2 → ℝ) : dw wd g = g := by
  funext z; simp [dw]

/-- Peeling off the first letter of a word. -/
theorem dw_cons {g : R2 → ℝ} {z : R2} (hg : ContDiffAt ℝ ∞ g z) {j : ℕ} (a : Fin 2)
    (wd : Fin j → Fin 2) : dw (Fin.cons a wd) g z = pd (eb a) (dw wd g) z := by
  have h1 : DifferentiableAt ℝ (iteratedFDeriv ℝ j g) z :=
    (hg.iteratedFDeriv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  show iteratedFDeriv ℝ (j + 1) g z (fun m => eb ((Fin.cons a wd : Fin (j + 1) → Fin 2) m)) =
    fderiv ℝ (fun y => iteratedFDeriv ℝ j g y (fun m => eb (wd m))) z (eb a)
  rw [iteratedFDeriv_succ_apply_left, fderiv_continuousMultilinear_apply_const_apply h1]
  congr 1

theorem pd_pd_comm {g : R2 → ℝ} {z : R2} (hg : ContDiffAt ℝ ∞ g z) (a b : R2) :
    pd a (pd b g) z = pd b (pd a g) z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) z := (hg.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hsym := hg.isSymmSndFDerivAt (by simp)
  show fderiv ℝ (fun y => fderiv ℝ g y b) z a = fderiv ℝ (fun y => fderiv ℝ g y a) z b
  rw [fderiv_clm_apply hd (differentiableAt_const _), fderiv_clm_apply hd (differentiableAt_const _)]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact hsym a b

/-- Word derivatives commute with directional derivatives. -/
theorem dw_pd_comm {T : Set R2} (hT : IsOpen T) {g : R2 → ℝ} (hg : ContDiffOn ℝ ∞ g T)
    (v : R2) : ∀ {j : ℕ} (wd : Fin j → Fin 2), ∀ z ∈ T, dw wd (pd v g) z = pd v (dw wd g) z := by
  intro j
  induction j with
  | zero =>
    intro wd z _
    rw [dw_zero, dw_zero]
  | succ j ih =>
    intro wd z hz
    have hgz : ContDiffAt ℝ ∞ g z := hg.contDiffAt (hT.mem_nhds hz)
    rw [← Fin.cons_self_tail wd]
    rw [dw_cons (pd_contDiffAt hgz v)]
    have e1 : dw (Fin.tail wd) (pd v g) =ᶠ[𝓝 z] pd v (dw (Fin.tail wd) g) := by
      filter_upwards [hT.mem_nhds hz] with y hy using ih _ y hy
    have e2 : dw (Fin.cons (wd 0) (Fin.tail wd)) g =ᶠ[𝓝 z] pd (eb (wd 0)) (dw (Fin.tail wd) g) := by
      filter_upwards [hT.mem_nhds hz] with y hy using dw_cons (hg.contDiffAt (hT.mem_nhds hy)) _ _
    have : pd (eb (wd 0)) (dw (Fin.tail wd) (pd v g)) z
        = pd (eb (wd 0)) (pd v (dw (Fin.tail wd) g)) z := by
      simp only [pd]; rw [e1.fderiv_eq]
    rw [this, pd_pd_comm (dw_contDiffAt hgz _)]
    simp only [pd]; rw [e2.fderiv_eq]

/-- The second-order word derivative identity used for the top-order term. -/
theorem dw_pd_pd {T : Set R2} (hT : IsOpen T) {g : R2 → ℝ} (hg : ContDiffOn ℝ ∞ g T)
    (a b : R2) {j : ℕ} (wd : Fin j → Fin 2) {z : R2} (hz : z ∈ T) :
    dw wd (pd a (pd b g)) z = pd a (pd b (dw wd g)) z := by
  rw [dw_pd_comm hT (pd_contDiffOn hT hg b) a wd z hz]
  have e : dw wd (pd b g) =ᶠ[𝓝 z] pd b (dw wd g) := by
    filter_upwards [hT.mem_nhds hz] with y hy using dw_pd_comm hT hg b wd y hy
  simp only [pd]; rw [e.fderiv_eq]

/-! ### `hs2` identities -/

theorem hs2_zero (g : R2 → ℝ) (z : R2) : hs2 0 g z = g z ^ 2 := by
  unfold hs2; simp

theorem hs2_eq_dw (j : ℕ) (g : R2 → ℝ) (z : R2) :
    hs2 j g z = ∑ wd : Fin j → Fin 2, dw wd g z ^ 2 := rfl

theorem hs2_succ {g : R2 → ℝ} {z : R2} (hg : ContDiffAt ℝ ∞ g z) (j : ℕ) :
    hs2 (j + 1) g z = ∑ wd : Fin j → Fin 2, ∑ a : Fin 2, pd (eb a) (dw wd g) z ^ 2 := by
  rw [hs2_eq_dw]
  rw [← (Fin.consEquiv (fun _ : Fin (j + 1) => Fin 2)).sum_comp]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun wd _ => Finset.sum_congr rfl fun a _ => ?_
  show dw (Fin.cons a wd : Fin (j + 1) → Fin 2) g z ^ 2 = pd (eb a) (dw wd g) z ^ 2
  rw [dw_cons hg]

theorem hs2_nonneg (j : ℕ) (g : R2 → ℝ) (z : R2) : 0 ≤ hs2 j g z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem dw_sq_le_hs2 {j : ℕ} (wd : Fin j → Fin 2) (g : R2 → ℝ) (z : R2) :
    dw wd g z ^ 2 ≤ hs2 j g z := by
  rw [hs2_eq_dw]
  exact Finset.single_le_sum (f := fun w : Fin j → Fin 2 => dw w g z ^ 2)
    (fun w _ => sq_nonneg (dw w g z)) (Finset.mem_univ wd)

/-! ### Operator norms versus `hs2` -/

theorem abs_dw_le {j : ℕ} (wd : Fin j → Fin 2) (g : R2 → ℝ) (z : R2) :
    |dw wd g z| ≤ ‖iteratedFDeriv ℝ j g z‖ := by
  have := (iteratedFDeriv ℝ j g z).le_opNorm (fun m => eb (wd m))
  simp only [norm_eb, Finset.prod_const_one, mul_one] at this
  simpa [dw, Real.norm_eq_abs] using this

theorem card_words (j : ℕ) : (Fintype.card (Fin j → Fin 2) : ℝ) = 2 ^ j := by
  simp

theorem hs2_le_norm (j : ℕ) (g : R2 → ℝ) (z : R2) :
    hs2 j g z ≤ 2 ^ j * ‖iteratedFDeriv ℝ j g z‖ ^ 2 := by
  rw [hs2_eq_dw]
  calc ∑ wd : Fin j → Fin 2, dw wd g z ^ 2
      ≤ ∑ _wd : Fin j → Fin 2, ‖iteratedFDeriv ℝ j g z‖ ^ 2 := by
        refine Finset.sum_le_sum fun wd _ => ?_
        calc dw wd g z ^ 2 = |dw wd g z| ^ 2 := (sq_abs _).symm
          _ ≤ ‖iteratedFDeriv ℝ j g z‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_dw_le wd g z) 2
    _ = 2 ^ j * ‖iteratedFDeriv ℝ j g z‖ ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_words]

theorem multilinear_norm_le {j : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin j => R2) ℝ) :
    ‖T‖ ≤ ∑ wd : Fin j → Fin 2, |T (fun m => eb (wd m))| := by
  refine T.opNorm_le_bound (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun v => ?_
  have hvm : ∀ m, v m = ∑ a : Fin 2, (v m) a • eb a := by
    intro m
    ext b
    fin_cases b <;> simp [eb, Fin.sum_univ_two]
  have hv : v = fun m => ∑ a : Fin 2, (v m) a • eb a := funext hvm
  have key : T v = ∑ wd : Fin j → Fin 2, (∏ m, (v m) (wd m)) * T (fun m => eb (wd m)) := by
    conv_lhs => rw [hv]
    rw [T.map_sum]
    simp only [T.map_smul_univ, smul_eq_mul, RingHom.id_apply]
  rw [key, Real.norm_eq_abs, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun wd _ => ?_)
  rw [abs_mul, Finset.abs_prod, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  apply Finset.prod_le_prod₀
  · intro i _; exact abs_nonneg _
  · intro m _
    rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (v m) (wd m)

theorem norm_sq_le_hs2 (j : ℕ) (g : R2 → ℝ) (z : R2) :
    ‖iteratedFDeriv ℝ j g z‖ ^ 2 ≤ 2 ^ j * hs2 j g z := by
  have h1 := multilinear_norm_le (iteratedFDeriv ℝ j g z)
  have h2 : (∑ wd : Fin j → Fin 2, |iteratedFDeriv ℝ j g z (fun m => eb (wd m))|) ^ 2 ≤
      (Fintype.card (Fin j → Fin 2) : ℝ) * ∑ wd : Fin j → Fin 2,
        |iteratedFDeriv ℝ j g z (fun m => eb (wd m))| ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin j → Fin 2)))
      (f := fun wd => |iteratedFDeriv ℝ j g z (fun m => eb (wd m))|)
    simpa [Finset.card_univ] using this
  rw [card_words] at h2
  calc ‖iteratedFDeriv ℝ j g z‖ ^ 2
      ≤ (∑ wd : Fin j → Fin 2, |iteratedFDeriv ℝ j g z (fun m => eb (wd m))|) ^ 2 := by
        gcongr
    _ ≤ _ := h2
    _ = 2 ^ j * hs2 j g z := by simp [hs2_eq_dw, dw, sq_abs]

end B1
end Submission.Obl.SphereFlow__SurfaceParabolic__short_time
