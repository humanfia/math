import Submission.Obl.Piccirillo__extendSmallEmbeddingOnEdgeTube.Model

noncomputable section
namespace Submission.Obl.Piccirillo__extendSmallEmbeddingOnEdgeTube
open Set Metric Filter Topology Function Change

/-- The inverse radial coordinate is one on the unit cube and vanishes at the
boundary of the double cube. Multiplying a bounded displacement by this
coordinate makes it continuous at that boundary. -/
private def height (y : E) := min 1 (max 0 (2 - ‖y‖))
private def den (t : ℝ) (z : E) := max (2*t) (t + ‖z‖)
private def pack (x : E) := (2 / den 1 x) • x
private def unpack (y : E) := (height y)⁻¹ • y
private def moved (f : E → E) (y : E) := y + height y • (f (unpack y) - unpack y)

private def insideMap (f : E → E) (y : E) :=
  (max 2 ‖y‖ / den (height y) (moved f y)) • moved f y

private lemma cont_height : Continuous height := by unfold height; fun_prop
private lemma height_nonneg (y : E) : 0 ≤ height y := le_min zero_le_one (le_max_left ..)
private lemma den_pos {t : ℝ} (h : 0 < t) (z : E) : 0 < den t z :=
  lt_of_lt_of_le (by positivity) (le_max_left ..)
private lemma height_norm {y : E} (h : ‖y‖ ≤ 1) : height y = 1 :=
  min_eq_left ((by linarith : 1 ≤ 2-‖y‖).trans (le_max_right ..))
private lemma den_one (x : E) : den 1 x = max 2 (1 + ‖x‖) := by simp [den]
private lemma pack_core {x : E} (h : ‖x‖ ≤ 1) : pack x = x := by
  simp [pack,den_one,max_eq_left (show 1 + ‖x‖ ≤ 2 by linarith)]
private lemma height_pos_iff (y : E) : 0 < height y ↔ ‖y‖ < 2 := by
  simp [height,lt_min_iff,lt_max_iff]
private lemma pack_inside (x : E) : ‖pack x‖ < 2 := by
  have h := den_pos (by norm_num : (0:ℝ)<1) x
  rw [pack,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),div_mul_eq_mul_div,
    div_lt_iff₀ h,den_one]
  linarith [le_max_right 2 (1+‖x‖)]
private lemma height_pack (x : E) : height (pack x) = 2 / den 1 x := by
  by_cases h : ‖x‖ ≤ 1
  · rw [pack_core h,height_norm h,den_one,max_eq_left (by linarith)]; norm_num
  · have p : 0 < 1 + ‖x‖ := by positivity
    have P : 0 < 2/(1+‖x‖) := by positivity
    have eq : 2 - (2/(1+‖x‖))*‖x‖ = 2/(1+‖x‖) := by field_simp; ring
    simp only [height,pack,den_one,max_eq_right (by linarith : 2 ≤ 1+‖x‖),norm_smul,
      Real.norm_eq_abs,abs_of_pos P,eq,max_eq_right P.le,min_eq_right ((div_le_one p).mpr (by linarith : 2 ≤ 1+‖x‖))]

private lemma unpack_pack (x : E) : unpack (pack x) = x := by
  have h := den_pos (by norm_num : (0:ℝ)<1) x
  rw [unpack,height_pack,pack,smul_smul,inv_mul_cancel₀ (by positivity),one_smul]

private lemma pack_unpack {y : E} (h : ‖y‖ < 2) : pack (unpack y) = y := by
  by_cases k : ‖y‖ ≤ 1
  · simpa only [unpack,height_norm k,inv_one,one_smul] using pack_core k
  · have p : 0 < 2-‖y‖ := by linarith
    have e : height y = 2-‖y‖ := by simp [height,max_eq_right p.le,min_eq_right (by linarith : 2-‖y‖ ≤ 1)]
    have b : 2 ≤ 1 + (2-‖y‖)⁻¹ * ‖y‖ := by
      rw [← div_eq_inv_mul]
      linarith [(le_div_iff₀ p).mpr (show 1*(2-‖y‖) ≤ ‖y‖ by linarith)]
    rw [pack,den_one,unpack,e,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos p,max_eq_right b,smul_smul]
    have eq : 2 / (1+(2-‖y‖)⁻¹ * ‖y‖) * (2-‖y‖)⁻¹ = 1 := by field_simp; ring
    rw [eq,one_smul]

private lemma map_outside {y : E} (h : 2 ≤ ‖y‖) (f : E → E) : insideMap f y = y := by
  have ht : height y = 0 := by simp [height,max_eq_left (by linarith : 2-‖y‖ ≤ 0)]
  simp [insideMap,moved,ht,den,max_eq_right h,show ‖y‖ ≠ 0 by linarith]
private lemma map_inside {y : E} (h : ‖y‖ < 2) (f : E → E) :
    insideMap f y = pack (f (unpack y)) := by
  let t := height y
  have ht : 0 < t := (height_pos_iff y).2 h
  have eq : moved f y = t • f (unpack y) := by
    simp [moved,smul_sub,unpack,smul_smul,ht.ne',t]
  rw [insideMap,eq,max_eq_left h.le,pack,smul_smul]
  have hden : den t (t • f (unpack y)) = t * den 1 (f (unpack y)) := by
    simp [den,norm_smul,Real.norm_eq_abs,abs_of_pos ht,mul_max_of_nonneg _ _ ht.le,mul_add,mul_comm]
  change (2 / den t _ * t) • _ = _
  rw [hden,mul_comm t,div_mul_eq_div_div,div_mul_cancel₀ _ ht.ne']

private lemma map_id (x : E) : insideMap id x = x := by
  by_cases h : ‖x‖ < 2
  · exact (map_inside h _).trans (pack_unpack h)
  · exact map_outside (le_of_not_gt h) _

private lemma den_ne (f : E → E) (x : E) : den (height x) (moved f x) ≠ 0 := by
  rcases (height_nonneg x).eq_or_lt with ht|ht
  · have h : 2 ≤ ‖x‖ := le_of_not_gt (fun hh => (height_pos_iff _).2 hh |>.ne' <| ht.symm)
    simp [den,moved,← ht,show ‖x‖ ≠ 0 by linarith]
  · exact (den_pos ht _).ne'

private lemma map_cont (f : E → E) (hc : Continuous f) (hb : ∀ x, dist (f x) x ≤ 1) :
    Continuous (insideMap f) := by
  have hm : Continuous (moved f) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases ht : height x = 0
    · have B : IsBoundedUnder (· ≤ ·) (𝓝 x) (fun y => ‖f (unpack y)-unpack y‖) :=
        ⟨1,eventually_map.mpr (.of_forall fun y => hb _)⟩
      have lim : Tendsto height (𝓝 x) (𝓝 0) := ht ▸ cont_height.continuousAt
      unfold moved
      simpa [ContinuousAt,ht] using (tendsto_id (x := 𝓝 x)).add (lim.zero_smul_isBoundedUnder_le B)
    · have hu : ContinuousAt unpack x := (cont_height.continuousAt.inv₀ ht).smul continuousAt_id
      exact continuousAt_id.add (cont_height.continuousAt.smul ((hc.continuousAt.comp hu).sub hu))
  exact ((continuous_const.max continuous_norm).div
    ((continuous_const.mul cont_height).max (cont_height.add hm.norm)) (den_ne f)).smul hm

def packed (a : Change E) : Change E := ⟨fun n => insideMap (a.f n), fun n => insideMap (a.g n)⟩

theorem packed_at {a : Change E} (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, good a ε n x) (x : E) :
    (packed a).At x x := by
  have lim {f : Field E} (b : ∀ ε > 0, ∀ᶠ n in atTop, ∀ y, dist (f n y) y < ε) :
      Tendsto (liftField fun n => insideMap (f n)) (near x) (near x) := by
    have hb : Tendsto (fun p : ℕ × E => f p.1 (unpack p.2) - unpack p.2) (near x) (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε he
      filter_upwards [tendsto_fst.eventually (b ε he)] with p hp
      simpa [dist_eq_norm] using hp (unpack p.2)
    have ht := cont_height.continuousAt.tendsto.comp (tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 x))
    have hm : Tendsto (fun p : ℕ × E => moved (f p.1) p.2) (near x) (𝓝 x) := by
      simpa [moved] using tendsto_snd.add (ht.smul hb)
    have c2 : Tendsto (fun _ : ℕ × E => (2:ℝ)) (near x) (𝓝 2) := tendsto_const_nhds
    have hd := (c2.mul ht).max (ht.add hm.norm)
    have hn : den (height x) x ≠ 0 := by simpa [moved] using den_ne id x
    have el := ((c2.max (tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 x)).norm).div hd hn).smul hm
    have idval : (max 2 ‖x‖ / den (height x) x) • x = x := by simpa [insideMap,moved] using map_id x
    change Tendsto _ _ (𝓝 ((max 2 ‖x‖ / den (height x) x) • x)) at el
    rw [idval] at el
    exact tendsto_fst.prodMk el
  have inv {f g : E → E} (H : ∀ x, g (f x) = x) (x : E) : insideMap g (insideMap f x) = x := by
    by_cases hx : ‖x‖ < 2
    · rw [map_inside hx,map_inside (pack_inside _),unpack_pack,H,pack_unpack hx]
    · simp [map_outside (le_of_not_gt hx)]
  have hn : ∀ᶠ p in near x, ∀ y, good a 1 p.1 y := tendsto_fst.eventually (h 1 one_pos)
  refine ⟨lim (fun ε he => (h ε he).mono fun n H y => (H y).2.2.2.2.1),
    lim (fun ε he => (h ε he).mono fun n H y => (H y).2.2.2.2.2),?_,?_,?_,?_⟩
  · exact hn.mono fun p H => (map_cont _ (continuous_iff_continuousAt.mpr fun y => (H y).1)
      (fun y => (H y).2.2.2.2.1.le)).continuousAt
  · exact hn.mono fun p H => (map_cont _ (continuous_iff_continuousAt.mpr fun y => (H y).2.1)
      (fun y => (H y).2.2.2.2.2.le)).continuousAt
  · exact hn.mono fun p H => inv (fun y => (H y).2.2.1) _
  · exact hn.mono fun p H => inv (fun y => (H y).2.2.2.1) _

theorem packed_core {a : Change E} {x : E} (hr : ‖x‖ < 1) (ha : a.At x x) :
    Same (packed a) a x := by
  have H : ∀ᶠ p in near x, ‖p.2‖ < 1 := tendsto_snd.eventually (continuous_norm.continuousAt.eventually_lt continuousAt_const hr)
  have key {f : E → E} {y : E} (hy : ‖y‖ < 1) (hf : ‖f y‖ < 1) : insideMap f y = f y := by
    rw [map_inside (hy.trans (by norm_num)),unpack,height_norm hy.le,inv_one,one_smul,pack_core hf.le]
  exact ⟨H.mp ((ha.toLim.eventually H).mono fun _ hf hy => key hy hf),H.mp ((ha.invLim.eventually H).mono fun _ hf hy => key hy hf)⟩

theorem packed_fixed {a : Change E} {S R}
    (hf : ∀ n x, far S R x → a.f n x = x ∧ a.g n x = x) (n) (x : E)
    (h : 2 ≤ ‖x‖ ∨ far S R x) : (packed a).f n x = x ∧ (packed a).g n x = x := by
  by_cases hx : ‖x‖ < 2
  · obtain ⟨j,hj,hfar⟩ := h.resolve_left (not_le.mpr hx)
    have hp := (height_pos_iff x).2 hx
    have hbig : 1 ≤ (height x)⁻¹ := (one_le_inv₀ hp).mpr (min_le_left ..)
    have hh : far S R (unpack x) := ⟨j,hj,by
      simp only [unpack,Pi.smul_apply,smul_eq_mul,abs_mul,abs_inv,abs_of_pos hp]
      exact hfar.trans_le (le_mul_of_one_le_left (abs_nonneg _) hbig)⟩
    simp [packed,map_inside hx,(hf n _ hh).1,(hf n _ hh).2,pack_unpack hx]
  · exact ⟨map_outside (le_of_not_gt hx) _,map_outside (le_of_not_gt hx) _⟩

end Submission.Obl.Piccirillo__extendSmallEmbeddingOnEdgeTube
