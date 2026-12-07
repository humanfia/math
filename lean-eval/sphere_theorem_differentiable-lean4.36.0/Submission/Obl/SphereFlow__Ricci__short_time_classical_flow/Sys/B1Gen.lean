import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.Basic

/-!
# Generic analysis on `Rn d` for the energy inequality (layer B1)

`d`-dimensional port of o071's `An/CoreB1Gen.lean` (same names, namespace `Sys.B1`).

* Cutoff lemmas: `continuous_of_on`, `contDiff_of_on`, `integrable_of_on`, `fderiv_zero_of_not_mem`,
  `tsupport_sub_of`, and the integration by parts formula `ibp` (for `F` of class `C¹` vanishing
  outside a compact `K ⊆ T`, `T` open, and `g` of class `C¹` on `T`):
  `∫ F ∂_v g = - ∫ ∂_v F g`.
* Directional derivatives `pd v g z = fderiv ℝ g z v` and word derivatives
  `dw wd g z = iteratedFDeriv ℝ j g z (eb ∘ wd)` (`wd : Fin j → Fin d`), with `dw_cons`
  (peeling off the first letter), `pd_pd_comm`, `dw_pd_comm`, `dw_pd_pd`
  (`dw wd (∂_a ∂_b g) = ∂_a ∂_b (dw wd g)` on an open set where `g` is smooth).
* `hs2` identities (`hs2_succ`, `dw_sq_le_hs2`) and the comparison of operator norms with `hs2`:
  `hs2_le_norm : hs2 j g z ≤ d ^ j * ‖D^j g z‖ ^ 2`, `norm_sq_le_hs2 : ‖D^j g z‖ ^ 2 ≤ d ^ j * hs2 j g z`,
  `multilinear_norm_le : ‖T‖ ≤ ∑ wd, |T (eb ∘ wd)|`, `card_words : #(Fin j → Fin d) = d ^ j`.
* `eq_sum_eb : v = ∑ c, v c • eb c`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
namespace B1

variable {d : ℕ}

/-! ### Cutoff lemmas -/

theorem eventually_zero_of_not_mem {K : Set (Rn d)} (hK : IsClosed K) {h : Rn d → ℝ}
    (h0 : ∀ z, z ∉ K → h z = 0) {z : Rn d} (hz : z ∉ K) : h =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
  filter_upwards [hK.isOpen_compl.mem_nhds hz] with y hy
  exact h0 y hy

theorem continuous_of_on {T K : Set (Rn d)} (hT : IsOpen T) (hK : IsClosed K) (hKT : K ⊆ T)
    {h : Rn d → ℝ} (hh : ContinuousOn h T) (h0 : ∀ z, z ∉ K → h z = 0) : Continuous h := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ T
  · exact hh.continuousAt (hT.mem_nhds hz)
  · have hzK : z ∉ K := fun h => hz (hKT h)
    exact continuousAt_const.congr (eventually_zero_of_not_mem hK h0 hzK).symm

theorem hasCompactSupport_of {K : Set (Rn d)} (hK : IsCompact K) {h : Rn d → ℝ}
    (h0 : ∀ z, z ∉ K → h z = 0) : HasCompactSupport h :=
  HasCompactSupport.intro hK (fun z hz => h0 z hz)

theorem integrable_of_on {T K : Set (Rn d)} (hT : IsOpen T) (hK : IsCompact K) (hKT : K ⊆ T)
    {h : Rn d → ℝ} (hh : ContinuousOn h T) (h0 : ∀ z, z ∉ K → h z = 0) : Integrable h :=
  (continuous_of_on hT hK.isClosed hKT hh h0).integrable_of_hasCompactSupport
    (hasCompactSupport_of hK h0)

theorem contDiff_of_on {T K : Set (Rn d)} (hT : IsOpen T) (hK : IsClosed K) (hKT : K ⊆ T)
    {h : Rn d → ℝ} {n : WithTop ℕ∞} (hh : ContDiffOn ℝ n h T) (h0 : ∀ z, z ∉ K → h z = 0) :
    ContDiff ℝ n h := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ T
  · exact hh.contDiffAt (hT.mem_nhds hz)
  · have hzK : z ∉ K := fun h => hz (hKT h)
    exact contDiffAt_const.congr_of_eventuallyEq (eventually_zero_of_not_mem hK h0 hzK)

theorem fderiv_zero_of_not_mem {K : Set (Rn d)} (hK : IsClosed K) {h : Rn d → ℝ}
    (h0 : ∀ z, z ∉ K → h z = 0) {z : Rn d} (hz : z ∉ K) : fderiv ℝ h z = 0 := by
  rw [(eventually_zero_of_not_mem hK h0 hz).fderiv_eq]
  simp

theorem tsupport_sub_of {K : Set (Rn d)} (hK : IsClosed K) {h : Rn d → ℝ}
    (h0 : ∀ z, z ∉ K → h z = 0) : tsupport h ⊆ K :=
  closure_minimal (fun z hz => by_contra fun h => hz (h0 z h)) hK

/-- Integration by parts on `Rn d` for a `C¹` function `F` vanishing outside a compact subset of an
open set `T` on which `g` is `C¹`. -/
theorem ibp {T K : Set (Rn d)} (hT : IsOpen T) (hK : IsCompact K) (hKT : K ⊆ T)
    {F g : Rn d → ℝ} (hF : ContDiffOn ℝ 1 F T) (hF0 : ∀ z, z ∉ K → F z = 0)
    (hg : ContDiffOn ℝ 1 g T) (v : Rn d) :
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
noncomputable def pd (v : Rn d) (g : Rn d → ℝ) : Rn d → ℝ := fun z => fderiv ℝ g z v

/-- The derivative along a word of basis directions. -/
noncomputable def dw {j : ℕ} (wd : Fin j → Fin d) (g : Rn d → ℝ) : Rn d → ℝ :=
  fun z => iteratedFDeriv ℝ j g z (fun m => eb (wd m))

theorem norm_eb (j : Fin d) : ‖eb j‖ = 1 := by
  simp [eb]

theorem eb_apply (c e : Fin d) : (eb c : Rn d) e = if e = c then 1 else 0 := by
  simp [eb]

/-- Every vector is the combination of the standard basis vectors with its coordinates. -/
theorem eq_sum_eb (v : Rn d) : v = ∑ c, v c • eb c := by
  ext e
  simp [eb, Pi.single_apply]

theorem pd_contDiffAt {g : Rn d → ℝ} {z : Rn d} (hg : ContDiffAt ℝ ∞ g z) (v : Rn d) :
    ContDiffAt ℝ ∞ (pd v g) z := by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ g) z := hg.fderiv_right (by simp)
  exact h1.clm_apply contDiffAt_const

theorem pd_contDiffOn {T : Set (Rn d)} (hT : IsOpen T) {g : Rn d → ℝ} (hg : ContDiffOn ℝ ∞ g T)
    (v : Rn d) : ContDiffOn ℝ ∞ (pd v g) T := fun _ hz =>
  (pd_contDiffAt (hg.contDiffAt (hT.mem_nhds hz)) v).contDiffWithinAt

theorem dw_contDiffAt {g : Rn d → ℝ} {z : Rn d} (hg : ContDiffAt ℝ ∞ g z) {j : ℕ}
    (wd : Fin j → Fin d) : ContDiffAt ℝ ∞ (dw wd g) z := by
  have h1 : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ j g) z := hg.iteratedFDeriv_right (by simp)
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Rn d) ℝ
    (fun m => eb (wd m))).contDiff.contDiffAt.comp z h1

theorem dw_contDiffOn {T : Set (Rn d)} (hT : IsOpen T) {g : Rn d → ℝ} (hg : ContDiffOn ℝ ∞ g T)
    {j : ℕ} (wd : Fin j → Fin d) : ContDiffOn ℝ ∞ (dw wd g) T := fun _ hz =>
  (dw_contDiffAt (hg.contDiffAt (hT.mem_nhds hz)) wd).contDiffWithinAt

theorem dw_zero (wd : Fin 0 → Fin d) (g : Rn d → ℝ) : dw wd g = g := by
  funext z; simp [dw]

/-- Peeling off the first letter of a word. -/
theorem dw_cons {g : Rn d → ℝ} {z : Rn d} (hg : ContDiffAt ℝ ∞ g z) {j : ℕ} (a : Fin d)
    (wd : Fin j → Fin d) : dw (Fin.cons a wd) g z = pd (eb a) (dw wd g) z := by
  have h1 : DifferentiableAt ℝ (iteratedFDeriv ℝ j g) z :=
    (hg.iteratedFDeriv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  show iteratedFDeriv ℝ (j + 1) g z (fun m => eb ((Fin.cons a wd : Fin (j + 1) → Fin d) m)) =
    fderiv ℝ (fun y => iteratedFDeriv ℝ j g y (fun m => eb (wd m))) z (eb a)
  rw [iteratedFDeriv_succ_apply_left, fderiv_continuousMultilinear_apply_const_apply h1]
  congr 1

theorem pd_pd_comm {g : Rn d → ℝ} {z : Rn d} (hg : ContDiffAt ℝ ∞ g z) (a b : Rn d) :
    pd a (pd b g) z = pd b (pd a g) z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hg.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hsym := hg.isSymmSndFDerivAt (by simp)
  show fderiv ℝ (fun y => fderiv ℝ g y b) z a = fderiv ℝ (fun y => fderiv ℝ g y a) z b
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact hsym a b

/-- Word derivatives commute with directional derivatives. -/
theorem dw_pd_comm {T : Set (Rn d)} (hT : IsOpen T) {g : Rn d → ℝ} (hg : ContDiffOn ℝ ∞ g T)
    (v : Rn d) : ∀ {j : ℕ} (wd : Fin j → Fin d), ∀ z ∈ T,
      dw wd (pd v g) z = pd v (dw wd g) z := by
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
    have e2 : dw (Fin.cons (wd 0) (Fin.tail wd)) g =ᶠ[𝓝 z]
        pd (eb (wd 0)) (dw (Fin.tail wd) g) := by
      filter_upwards [hT.mem_nhds hz] with y hy using
        dw_cons (hg.contDiffAt (hT.mem_nhds hy)) _ _
    have : pd (eb (wd 0)) (dw (Fin.tail wd) (pd v g)) z
        = pd (eb (wd 0)) (pd v (dw (Fin.tail wd) g)) z := by
      simp only [pd]; rw [e1.fderiv_eq]
    rw [this, pd_pd_comm (dw_contDiffAt hgz _)]
    simp only [pd]; rw [e2.fderiv_eq]

/-- The second-order word derivative identity used for the top-order term. -/
theorem dw_pd_pd {T : Set (Rn d)} (hT : IsOpen T) {g : Rn d → ℝ} (hg : ContDiffOn ℝ ∞ g T)
    (a b : Rn d) {j : ℕ} (wd : Fin j → Fin d) {z : Rn d} (hz : z ∈ T) :
    dw wd (pd a (pd b g)) z = pd a (pd b (dw wd g)) z := by
  rw [dw_pd_comm hT (pd_contDiffOn hT hg b) a wd z hz]
  have e : dw wd (pd b g) =ᶠ[𝓝 z] pd b (dw wd g) := by
    filter_upwards [hT.mem_nhds hz] with y hy using dw_pd_comm hT hg b wd y hy
  simp only [pd]; rw [e.fderiv_eq]

/-! ### `hs2` identities -/

theorem hs2_zero (g : Rn d → ℝ) (z : Rn d) : hs2 0 g z = g z ^ 2 := by
  unfold hs2; simp

theorem hs2_eq_dw (j : ℕ) (g : Rn d → ℝ) (z : Rn d) :
    hs2 j g z = ∑ wd : Fin j → Fin d, dw wd g z ^ 2 := rfl

theorem hs2_succ {g : Rn d → ℝ} {z : Rn d} (hg : ContDiffAt ℝ ∞ g z) (j : ℕ) :
    hs2 (j + 1) g z = ∑ wd : Fin j → Fin d, ∑ a : Fin d, pd (eb a) (dw wd g) z ^ 2 := by
  rw [hs2_eq_dw]
  rw [← (Fin.consEquiv (fun _ : Fin (j + 1) => Fin d)).sum_comp]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun wd _ => Finset.sum_congr rfl fun a _ => ?_
  show dw (Fin.cons a wd : Fin (j + 1) → Fin d) g z ^ 2 = pd (eb a) (dw wd g) z ^ 2
  rw [dw_cons hg]

theorem hs2_nonneg (j : ℕ) (g : Rn d → ℝ) (z : Rn d) : 0 ≤ hs2 j g z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem dw_sq_le_hs2 {j : ℕ} (wd : Fin j → Fin d) (g : Rn d → ℝ) (z : Rn d) :
    dw wd g z ^ 2 ≤ hs2 j g z := by
  rw [hs2_eq_dw]
  exact Finset.single_le_sum (f := fun w : Fin j → Fin d => dw w g z ^ 2)
    (fun w _ => sq_nonneg (dw w g z)) (Finset.mem_univ wd)

/-! ### Operator norms versus `hs2` -/

theorem abs_dw_le {j : ℕ} (wd : Fin j → Fin d) (g : Rn d → ℝ) (z : Rn d) :
    |dw wd g z| ≤ ‖iteratedFDeriv ℝ j g z‖ := by
  have := (iteratedFDeriv ℝ j g z).le_opNorm (fun m => eb (wd m))
  simp only [norm_eb, Finset.prod_const_one, mul_one] at this
  simpa [dw, Real.norm_eq_abs] using this

theorem card_words (j : ℕ) : (Fintype.card (Fin j → Fin d) : ℝ) = (d : ℝ) ^ j := by
  simp

theorem hs2_le_norm (j : ℕ) (g : Rn d → ℝ) (z : Rn d) :
    hs2 j g z ≤ (d : ℝ) ^ j * ‖iteratedFDeriv ℝ j g z‖ ^ 2 := by
  rw [hs2_eq_dw]
  calc ∑ wd : Fin j → Fin d, dw wd g z ^ 2
      ≤ ∑ _wd : Fin j → Fin d, ‖iteratedFDeriv ℝ j g z‖ ^ 2 := by
        refine Finset.sum_le_sum fun wd _ => ?_
        calc dw wd g z ^ 2 = |dw wd g z| ^ 2 := (sq_abs _).symm
          _ ≤ ‖iteratedFDeriv ℝ j g z‖ ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_dw_le wd g z) 2
    _ = (d : ℝ) ^ j * ‖iteratedFDeriv ℝ j g z‖ ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_words]

theorem multilinear_norm_le {j : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin j => Rn d) ℝ) :
    ‖T‖ ≤ ∑ wd : Fin j → Fin d, |T (fun m => eb (wd m))| := by
  refine T.opNorm_le_bound (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun v => ?_
  have hv : v = fun m => ∑ a : Fin d, (v m) a • eb a := funext fun m => eq_sum_eb (v m)
  have key : T v = ∑ wd : Fin j → Fin d, (∏ m, (v m) (wd m)) * T (fun m => eb (wd m)) := by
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

theorem norm_sq_le_hs2 (j : ℕ) (g : Rn d → ℝ) (z : Rn d) :
    ‖iteratedFDeriv ℝ j g z‖ ^ 2 ≤ (d : ℝ) ^ j * hs2 j g z := by
  have h1 := multilinear_norm_le (iteratedFDeriv ℝ j g z)
  have h2 : (∑ wd : Fin j → Fin d, |iteratedFDeriv ℝ j g z (fun m => eb (wd m))|) ^ 2 ≤
      (Fintype.card (Fin j → Fin d) : ℝ) * ∑ wd : Fin j → Fin d,
        |iteratedFDeriv ℝ j g z (fun m => eb (wd m))| ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin j → Fin d)))
      (f := fun wd => |iteratedFDeriv ℝ j g z (fun m => eb (wd m))|)
    simpa [Finset.card_univ] using this
  rw [card_words] at h2
  calc ‖iteratedFDeriv ℝ j g z‖ ^ 2
      ≤ (∑ wd : Fin j → Fin d, |iteratedFDeriv ℝ j g z (fun m => eb (wd m))|) ^ 2 := by
        gcongr
    _ ≤ _ := h2
    _ = (d : ℝ) ^ j * hs2 j g z := by simp [hs2_eq_dw, dw, sq_abs]

end B1
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
