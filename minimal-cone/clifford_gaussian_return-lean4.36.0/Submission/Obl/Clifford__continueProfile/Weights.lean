import Submission.Lib.CliffordGauge
import Submission.Obl.Clifford__continueProfile.Series

-- From x0007 on o002, 024df54, Submission/Obl/Clifford__continueProfile/Weights.lean.
/-! # Jet bounds for weighted profiles and time reflections -/
open CliffordGaussianReturn Filter Set
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__continueProfile
open Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn Submission.Lib.CliffordGauge

variable {V : Profile} {p : Pt} {t : ℝ}

def diag (a b : ℝ) : Pt →L[ℝ] Pt :=
  (a • ContinuousLinearMap.fst ℝ X ℝ).prod (b • ContinuousLinearMap.snd ℝ X ℝ)

theorem diag_apply (a b : ℝ) (p : Pt) : diag a b p = (a • p.1,b*p.2) := rfl

theorem diag_away {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hp : p ≠ 0) :
    diag a b p ≠ 0 := by
  intro he
  have hx : a • p.1 = 0 := congrArg Prod.fst he
  have hs : b * p.2 = 0 := congrArg Prod.snd he
  exact hp (Prod.ext ((smul_eq_zero.mp hx).resolve_left ha)
    ((mul_eq_zero.mp hs).resolve_left hb))

theorem diag_bound {a b C : ℝ} (ha : |a| ≤ C) (hb : |b| ≤ C) : ‖diag a b‖ ≤ C := by
  have h₀ := (abs_nonneg a).trans ha
  apply ContinuousLinearMap.opNorm_le_bound _ h₀
  intro x
  rw [diag_apply, Prod.norm_def, norm_smul, norm_mul, Real.norm_eq_abs,Real.norm_eq_abs,
    Prod.norm_def]
  exact max_le (mul_le_mul ha (le_max_left _ _) (norm_nonneg _) h₀)
    (mul_le_mul hb (le_max_right _ _) (norm_nonneg _) h₀)

theorem jet_comp (hc : ContDiffOn ℝ ∞ V {0}ᶜ) {L : Pt →L[ℝ] Pt} (hp : L p ≠ 0) (j : ℕ) :
    iteratedFDeriv ℝ j (V ∘ L) p =
      (iteratedFDeriv ℝ j V (L p)).compContinuousLinearMap (fun _ => L) := by
  have os : IsOpen ({0}ᶜ : Set Pt) := isOpen_compl_singleton
  have e := L.iteratedFDerivWithin_comp_right hc os.uniqueDiffOn
    (os.preimage L.continuous).uniqueDiffOn (x := p) hp (i := j) (by simp)
  rwa [iteratedFDerivWithin_of_isOpen _ (os.preimage L.continuous) (show p ∈ L ⁻¹' {0}ᶜ from hp),
    iteratedFDerivWithin_of_isOpen _ os hp] at e

/-- The ordinary derivative at the seam is determined from the positive side. -/
theorem jet_equal {U W : Profile} (hu : ContDiffAt ℝ ∞ U p) (hw : ContDiffAt ℝ ∞ W p)
    (he : ∀ x : Pt, 0 ≤ x.2 → U x = W x) (hp : 0 ≤ p.2) (j : ℕ) :
    iteratedFDeriv ℝ j U p = iteratedFDeriv ℝ j W p := by
  let q (s : ℝ) := (p.1,p.2+s)
  have tq : Tendsto q (𝓝[>] 0) (𝓝 p) := by
    have c : Continuous q := by unfold q; fun_prop
    simpa [q] using (c.continuousAt (x := 0)).continuousWithinAt (s := Ioi (0:ℝ)) |>.tendsto
  apply tendsto_nhds_unique_of_eventuallyEq
    ((hu.continuousAt_iteratedFDeriv (k := j) (by simp)).tendsto.comp tq)
    ((hw.continuousAt_iteratedFDeriv (k := j) (by simp)).tendsto.comp tq)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hh : U =ᶠ[𝓝 (q s)] W := by
    have h : (0:ℝ) < (q s).2 := add_pos_of_nonneg_of_pos hp hs
    filter_upwards [continuous_snd.continuousAt (lt_mem_nhds h)] with x hx
    exact he _ (le_of_lt hx)
  exact (hh.iteratedFDeriv ℝ j).eq_of_nhds

def radius (p : Pt) := Real.sqrt (dot p.1 p.1 + |p.2|)

theorem radius_pos (hp : p ≠ 0) : 0 < radius p := by
  apply Real.sqrt_pos.mpr
  apply (add_nonneg (dot_nonneg _) (abs_nonneg _)).lt_of_ne
  intro he
  have h := (add_eq_zero_iff_of_nonneg (dot_nonneg _) (abs_nonneg _)).mp he.symm
  exact hp (Prod.ext ((dot_eq_zero _).mp h.1) (abs_eq_zero.mp h.2))

theorem diag_section (hp : p ≠ 0) (hs : 0 ≤ p.2) :
    diag (radius p)⁻¹ ((radius p)⁻¹^2) p ∈ unitSection := by
  have hr := radius_pos hp
  have e : radius p ^ 2 = dot p.1 p.1 + p.2 := by
    rw [radius,abs_of_nonneg hs,Real.sq_sqrt (add_nonneg (dot_nonneg _) hs)]
  rw [diag_apply]
  refine ⟨mul_nonneg (sq_nonneg _) hs,?_⟩
  change dot ((radius p)⁻¹ • p.1) ((radius p)⁻¹ • p.1) + (radius p)⁻¹^2*p.2 = 1
  rw [dot_left,dot_right,← mul_assoc,← sq,← mul_add,← e,inv_pow,inv_mul_cancel₀
    (pow_ne_zero _ hr.ne')]

theorem jet_bound_scale (hv : Variation V) {j : ℕ} {C : ℝ} (hb :
    ∀ q ∈ unitSection, ‖iteratedFDeriv ℝ j V q‖ ≤ C) (hp : p ≠ 0) (hs : 0 ≤ p.2) :
    ‖iteratedFDeriv ℝ j V p‖ ≤ radius p * (C * ((radius p)⁻¹ + (radius p)⁻¹^2)^j) := by
  let a := (radius p)⁻¹
  let L := diag a (a^2)
  have hr := radius_pos hp
  have ha : 0 < a := inv_pos.mpr hr
  have hq : L p ≠ 0 := diag_away ha.ne' (pow_ne_zero _ ha.ne') hp
  have hd : ContDiffAt ℝ ∞ V p := hv.1.contDiffAt (isOpen_compl_singleton.mem_nhds hp)
  have hc := (hv.1.contDiffAt (isOpen_compl_singleton.mem_nhds hq)).comp p L.contDiff.contDiffAt
  have he : ∀ x : Pt, 0 ≤ x.2 → V x = (radius p • (V ∘ L)) x := by
    intro x hx
    change _ = radius p * V (a • x.1,a^2 * x.2)
    rw [hv.2.1 _ _ hx a ha,← mul_assoc,show radius p * a = 1 from mul_inv_cancel₀ hr.ne',one_mul]
  have hb' := hb _ (diag_section hp hs)
  have op : ‖L‖ ≤ a + a^2 :=
    diag_bound (by rw [abs_of_pos ha]; exact le_add_of_nonneg_right (sq_nonneg a))
      (by rw [abs_of_nonneg (sq_nonneg _)]; exact le_add_of_nonneg_left ha.le)
  rw [jet_equal (W := radius p • (V ∘ L)) hd (contDiffAt_const.smul hc) he hs j,
    iteratedFDeriv_const_smul_apply (hc.of_le (by simp))]
  refine (norm_smul_of_nonneg hr.le (iteratedFDeriv ℝ j (V ∘ L) p)).trans_le ?_
  rw [jet_comp hv.1 hq]
  apply mul_le_mul_of_nonneg_left _ hr.le
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simpa [L,a] using mul_le_mul hb' (pow_le_pow_left₀ (norm_nonneg _) op j)
    (pow_nonneg (norm_nonneg L) _) ((norm_nonneg _).trans hb')


theorem radius_mono (p : Pt) (ht : 1 ≤ |t|) : radius p ≤ radius (diag 1 t p) := by
  rw [diag_apply]
  simp only [radius,one_smul,abs_mul]
  apply Real.sqrt_le_sqrt
  gcongr
  exact le_mul_of_one_le_left (abs_nonneg _) ht

theorem radius_upper (p : Pt) (ht : 1 ≤ |t|) :
    radius (diag 1 t p) ≤ |t| * radius p := by
  have hp : 0 ≤ dot p.1 p.1 + |p.2| := add_nonneg (dot_nonneg _) (abs_nonneg _)
  rw [diag_apply]
  simp only [radius,one_smul,abs_mul]
  rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,Real.sq_sqrt hp,
    Real.sq_sqrt (add_nonneg (dot_nonneg _) (by positivity)),mul_add]
  have h2 := one_le_pow₀ ht (n := 2)
  exact add_le_add (le_mul_of_one_le_left (dot_nonneg _) h2)
    (mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _))

theorem reflected_bounds {S : Set Profile} (hs : ∀ V ∈ S, Variation V)
    (hb : Submission.Lib.CliffordGauge.JetBounds S 0) {K : Set Pt} (hk : IsCompact K) (h0 : 0 ∉ K)
    (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ V ∈ S, ∀ p ∈ K, ∀ t : ℝ, 1 ≤ |t| → 0 ≤ t * p.2 →
      ‖iteratedFDeriv ℝ j (V ∘ diag 1 t) p‖ ≤ C * |t|^(j+1) := by
  obtain ⟨C,hC⟩ := hb j
  let c := max C 0
  have hn : 0 ≤ c := le_max_right _ _
  have hV (V : Profile) (hv : V ∈ S) (p : Pt) (hp : p ∈ unitSection) :
      ‖iteratedFDeriv ℝ j V p‖ ≤ c := (hC V hv p hp hp.1).trans (le_max_left _ _)
  let G (p : Pt) := (radius p)⁻¹ + (radius p)⁻¹^2
  have hc : Continuous radius := by delta radius dot; fun_prop
  have hg : ContinuousOn G K := by
    have hi := hc.continuousOn.inv₀ (s := K) fun x hx =>
      (radius_pos (fun e => h0 (e ▸ hx))).ne'
    exact hi.add (hi.pow 2)
  obtain ⟨M,hM⟩ := hk.bddAbove_image (f := fun p => radius p * (c * (G p)^j))
    (hc.continuousOn.mul (continuousOn_const.mul (hg.pow j)))
  refine ⟨max M 0,le_max_right _ _,?_⟩
  intro V hv p hp t ht hp'
  have hv' := hs V hv
  have ha : p ≠ 0 := fun e => h0 (e ▸ hp)
  have ht0 : t ≠ 0 := abs_pos.mp (zero_lt_one.trans_le ht)
  have hq := diag_away one_ne_zero ht0 ha
  let q := diag 1 t p
  have hq' : 0 < radius q := radius_pos hq
  have hs' := radius_pos ha
  have gq : 0 ≤ G q := add_nonneg (inv_pos.mpr hq').le (sq_nonneg _)
  have hg' : G q ≤ G p := by
    have hi := one_div_le_one_div_of_le hs' (radius_mono p ht)
    simp only [one_div] at hi
    exact add_le_add hi (pow_le_pow_left₀ (inv_pos.mpr hq').le hi 2)
  have ht' : ‖diag 1 t‖ ≤ |t| := diag_bound (by rwa [abs_one]) le_rfl
  rw [jet_comp hv'.1 hq]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc
    _ ≤ (radius q * (c * G q^j)) * |t|^j :=
      mul_le_mul (jet_bound_scale hv' (hV V hv) hq hp')
        (pow_le_pow_left₀ (norm_nonneg _) ht' j) (by positivity) (by positivity)
    _ ≤ (|t| * radius p * (c * G p^j)) * |t|^j := by
      gcongr
      exact radius_upper p ht
    _ = radius p * (c * G p^j) * |t|^(j+1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((hM (mem_image_of_mem _ hp)).trans (le_max_left _ _))
      (by positivity)

end Submission.Obl.Clifford__continueProfile
