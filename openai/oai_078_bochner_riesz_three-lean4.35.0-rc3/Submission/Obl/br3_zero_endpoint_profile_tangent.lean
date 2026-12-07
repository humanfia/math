import Mathlib
import ChallengeDeps
import Submission.Lib.BR3CharacteristicTools.RectangleSigns
import Submission.Obl.br3_zero_endpoint_profile_tangent.RegularPoint
import Submission.Obl.br3_zero_endpoint_profile_tangent.TangentProfiles
import Submission.Obl.br3_zero_endpoint_profile_tangent.Chain
set_option linter.unusedVariables false

/-!
A common regular point with nonpositive aperture-width derivative supplies a short
interval on which the terminal width is close to every node width. The time
profile has one uniform tangent on this interval. A sufficiently fine uniform
mesh then supplies the strict finite coherence inequalities.
-/

theorem Submission.br3_zero_endpoint_profile_tangent : ∀K:ℝ,1≤ K→∀b a S:ℝ→ℝ,(b 1=0∧a 1=0∧S 0=0∧(∀u:ℝ,0< u→u≤ 1→0≤ b u∧b u≤ a u∧a u+u≤ 1)∧(∀u v:ℝ,0< u→u≤ v→v≤ 1→b v≤ b u∧a u+u≤ a v+v)∧(∀u v:ℝ,0≤ u→u≤ v→v≤ 1→0≤ S v-S u∧S v-S u≤ v-u))→∀ζ:ℝ,0< ζ→∃(r t d s:ℝ) (J:ℕ) (q:Fin (J+1)→ℝ),(0< r∧r< t∧t≤ 1∧0≤ b t∧a t+t≤ 1∧0≤ d∧d≤ a t-b t∧0< J∧StrictMono q∧q 0=r∧q (Fin.last J)=t∧(∀j:Fin J,0< d→d< min (a (q j.castSucc)-b (q j.castSucc)) (a (q j.succ)-b (q j.succ))-K*(|b (q j.castSucc)-b (q j.succ)|+|a (q j.castSucc)-a (q j.succ)|+q j.succ-q j.castSucc)))∧0≤ s∧s≤ 1∧a t-b t-d≤ ζ*(t-r)∧(∀u:ℝ,0≤ u→u≤ 1→|(S (r+u*(t-r))-S r)/(t-r)-s*u|≤ ζ) := by
  intro K hK b a S h ζ hζ
  rcases h with ⟨hb1, ha1, hS0, hshape, hmono, hS⟩
  have hbmono : AntitoneOn b (Set.Icc (1 / 2 : ℝ) 1) := by
    intro u hu v hv huv
    exact (hmono u v (by linarith [hu.1]) huv hv.2).1
  have hamono : MonotoneOn (fun u => a u + u) (Set.Icc (1 / 2 : ℝ) 1) := by
    intro u hu v hv huv
    exact (hmono u v (by linarith [hu.1]) huv hv.2).2
  have hSmono : MonotoneOn S (Set.Icc (1 / 2 : ℝ) 1) := by
    intro u hu v hv huv
    have hh := (hS u v (by linarith [hu.1]) huv hv.2).1
    linarith
  have hend : (a 1 - b 1) - (a (1 / 2) - b (1 / 2)) ≤ 0 := by
    have hh := (hshape (1 / 2) (by norm_num) (by norm_num)).2.1
    rw [ha1, hb1]
    linarith
  obtain ⟨x, hx, hbx, hax, hSx, he'⟩ :=
    Submission.Obl.br3_zero_endpoint_profile_tangent.exists_common_shape_derivative
      (by norm_num : (1 / 2 : ℝ) < 1) b a S hbmono hamono hSmono hend
  have hx0 : 0 < x := by linarith [hx.1]
  have hs : 0 ≤ deriv S x ∧ deriv S x ≤ 1 := by
    have hh := Submission.Lib.BR3CharacteristicTools.fderiv_bounds_of_increment_bounds
      (S := Set.Icc (0 : ℝ) 1) (v := (1 : ℝ)) (d := (1 : ℝ))
      (Icc_mem_nhds hx0 hx.2) hSx (fun h hh hmem => ?_)
    · simpa only [fderiv_apply_one_eq_deriv] using hh
    · simp only [smul_eq_mul, mul_one] at hmem ⊢
      have hp := hS x (x + h) hx0.le (by linarith) hmem.2
      exact ⟨hp.1, by linarith [hp.2]⟩
  have hK0 : 0 < K := by linarith
  have hε : 0 < ζ / (16 * K) := by positivity
  obtain ⟨δS, hδS, HS⟩ :=
    Submission.Obl.br3_zero_endpoint_profile_tangent.derivative_interval_profile
      hSx.hasDerivAt hζ
  obtain ⟨δb, hδb, Hb⟩ :=
    Submission.Obl.br3_zero_endpoint_profile_tangent.derivative_subinterval_profile
      hbx.hasDerivAt hε
  obtain ⟨δa, hδa, Ha⟩ :=
    Submission.Obl.br3_zero_endpoint_profile_tangent.derivative_subinterval_profile
      hax.hasDerivAt hε
  obtain ⟨δe, hδe, He⟩ :=
    Submission.Obl.br3_zero_endpoint_profile_tangent.derivative_nonpos_interval_bound
      (hax.hasDerivAt.sub hbx.hasDerivAt) he' (by positivity : 0 < ζ / 8)
  have hδ : 0 < min δS (min δb (min δa (min δe (min x (1 - x))))) := by
    exact lt_min hδS (lt_min hδb (lt_min hδa (lt_min hδe (lt_min hx0 (by linarith [hx.2])))))
  obtain ⟨h, hh, hhd⟩ := exists_between hδ
  have hchecks : h < δS ∧ h < δb ∧ h < δa ∧ h < δe ∧ h < x ∧ h < 1 - x := by
    simpa only [lt_min_iff] using hhd
  let r := x - h
  let t := x + h
  have hr0 : 0 < r := by dsimp only [r]; linarith [hchecks.2.2.2.2.1]
  have hrt : r < t := by dsimp only [r, t]; linarith
  have ht1 : t ≤ 1 := by dsimp only [t]; linarith [hchecks.2.2.2.2.2]
  have hrx : r ≤ x := by dsimp only [r]; linarith
  have hxt : x ≤ t := by dsimp only [t]; linarith
  have hrabs : |r - x| = h := by
    have heq : r - x = -h := by dsimp only [r]; ring
    rw [heq, abs_neg, abs_of_pos hh]
  have htabs : |t - x| = h := by
    have heq : t - x = h := by dsimp only [t]; ring
    rw [heq, abs_of_pos hh]
  have hL : 0 < t - r := sub_pos.mpr hrt
  have he : 0 ≤ a t - b t := by
    have hh := (hshape t (hr0.trans hrt) ht1).2.1
    linarith
  have hwidth : ∀ y : ℝ, r ≤ y → y ≤ t →
      (a t - b t) - (a y - b y) ≤ (ζ / 8) * (t - r) :=
    He r t hrx hxt hrt (by rw [hrabs]; exact hchecks.2.2.2.1)
      (by rw [htabs]; exact hchecks.2.2.2.1)
  have hbinc : ∀ y z : ℝ, r ≤ y → y ≤ z → z ≤ t →
      |b z - b y| ≤ |deriv b x| * (z - y) + (ζ / (16 * K)) * (t - r) := by
    intro y z hry hyz hzt
    apply Submission.Obl.br3_zero_endpoint_profile_tangent.normalized_increment_abs_bound
      hL (sub_nonneg.mpr hyz)
    exact Hb r t hrx hxt hrt (by rw [hrabs]; exact hchecks.2.1)
      (by rw [htabs]; exact hchecks.2.1) y z hry (hyz.trans hzt) (hry.trans hyz) hzt
  have hainc : ∀ y z : ℝ, r ≤ y → y ≤ z → z ≤ t →
      |a z - a y| ≤ |deriv a x| * (z - y) + (ζ / (16 * K)) * (t - r) := by
    intro y z hry hyz hzt
    apply Submission.Obl.br3_zero_endpoint_profile_tangent.normalized_increment_abs_bound
      hL (sub_nonneg.mpr hyz)
    exact Ha r t hrx hxt hrt (by rw [hrabs]; exact hchecks.2.2.1)
      (by rw [htabs]; exact hchecks.2.2.1) y z hry (hyz.trans hzt) (hry.trans hyz) hzt
  obtain ⟨d, J, q, hd0, hde, hJ, hq, hq0, hqJ, hcoh, hres⟩ :=
    Submission.Obl.br3_zero_endpoint_profile_tangent.exists_coherent_chain
      hK hζ hrt he hwidth hbinc hainc
  refine ⟨r, t, d, deriv S x, J, q, ?_, hs.1, hs.2, hres, ?_⟩
  · exact ⟨hr0, hrt, ht1, (hshape t (hr0.trans hrt) ht1).1,
      (hshape t (hr0.trans hrt) ht1).2.2, hd0, hde, hJ, hq, hq0, hqJ, hcoh⟩
  · exact HS r t hrx hxt hrt (by rw [hrabs]; exact hchecks.1)
      (by rw [htabs]; exact hchecks.1)
