import Submission.Lib.CliffordStrip.Chart
import Submission.Lib.CliffordAngularCenter

/-! # Density of the strict strip and stability under small signed changes -/
open Set Filter Submission.Lib.CliffordAngular.Angular
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordStrip

def strict (G : Function2) : Set Plane := {z | z.1 < 1 ∧ |G z| < h z}
def box : Set Plane := Icc ((0,-1) : Plane) (1,1)
theorem box_compact : IsCompact box := isCompact_Icc

variable {G F : ℝ × ℝ → ℝ} {z : Plane}

theorem strip_subset_box (G : Function2) : strip G ⊆ box := by
  intro z hz
  obtain ⟨ha,hb,hc⟩ := range_bounds hz
  exact ⟨⟨ha, by dsimp; nlinarith⟩, hb, by dsimp; nlinarith⟩

theorem strict_subset (G : Function2) : strict G ⊆ strip G :=
  fun _ hz => ⟨hz.1.le,hz.2.le⟩

theorem Signed.axis (hg : Signed G) (r : ℝ) : G (r,0) = 0 := by
  have ha := hg.odd r 0
  rw [neg_zero] at ha
  linarith

theorem positive_height {q b : ℝ} (hq : |q| ≤ h z)
    (ha : 0 < gram b z.1 z.2 q) : 0 < h z := by
  by_contra! hn
  have hc := le_antisymm hn ((abs_nonneg _).trans hq)
  have hd := abs_nonpos_iff.mp (hq.trans hn)
  rw [gram,hd,show z.1 - z.2^2 = 0 from hc] at ha
  norm_num at ha

theorem Regular.dense (hg : Regular G) : closure (strict G) = strip G := by
  apply le_antisymm (closure_minimal (strict_subset G) (strip_compact hg.smooth.continuous).isClosed)
  have ha : {z : Plane | z.1 ≤ 1 ∧ |G z| < h z} ⊆ closure (strict G) := by
    rintro ⟨r,t⟩ ⟨hr,hg'⟩
    have hc : Continuous (fun x => G (x,t)) :=
      hg.smooth.continuous.comp (continuous_id.prodMk continuous_const)
    have hn : ∀ᶠ s in 𝓝[<] r, |G (s,t)| < s - t^2 :=
      nhdsWithin_le_nhds ((isOpen_lt hc.abs (continuous_id.sub continuous_const)).mem_nhds
        (show r ∈ {s | |G (s,t)| < s - t^2} from hg'))
    refine mem_closure_of_tendsto (b := 𝓝[<] r) (f := fun s => (s,t))
      ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds)
      ?_
    filter_upwards [hn,self_mem_nhdsWithin] with s hs hsr
    exact ⟨lt_of_lt_of_le hsr hr,hs⟩
  rintro ⟨r,t⟩ hz
  have hr : r ≤ 1 := hz.1
  rcases (range_bounds hz).1.eq_or_lt with h0|h0
  · have ht : t = 0 := by
      have he : t^2 ≤ r := (range_bounds hz).2.2
      change 0 = r at h0
      nlinarith
    change 0 = r at h0
    subst r t
    refine mem_closure_of_tendsto (f := fun s : ℝ => (s, (0:ℝ))) (b := 𝓝[>] (0:ℝ))
      ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)] with s hs hs'
    exact ⟨hs', by simpa [h,hg.toSigned.axis] using (show 0 < s from hs)⟩
  rcases hz.2.eq_or_lt with he|he
  · have hp := hg.edge _ hz h0
    have hh := positive_height hz.2 hp
    have hn : G (r,t) ≠ 0 := abs_pos.mp (he.symm ▸ hh)
    have hc : Continuous (fun s => G (r,s)) :=
      hg.smooth.continuous.comp (continuous_const.prodMk continuous_id)
    have hd := Submission.Lib.CliffordAngularCenter.axis_dt hg.smooth r t
    have hf : HasDerivAt (fun s => r-s^2) (-(2*t)) t := by
      simpa using! (hasDerivAt_pow 2 t).const_sub r
    by_contra hb
    have hk : ∀ᶠ s in 𝓝 t, r-s^2 ≤ |G (r,s)| := by
      have ht : Tendsto (fun s => (r,s)) (𝓝 t) (𝓝 (r,t)) :=
        tendsto_const_nhds.prodMk_nhds tendsto_id
      filter_upwards [ht.eventually (isClosed_closure.isOpen_compl.eventually_mem hb)] with s hs
      exact le_of_not_gt (fun h' => hs (ha ⟨hr,h'⟩))
    change |G (r,t)| = r-t^2 at he
    dsimp only [gram] at hp
    rcases hn.lt_or_gt with hn|hn
    · rw [abs_of_neg hn] at he
      have hm : IsLocalMax (fun s => (r-s^2) + G (r,s)) t := by
        filter_upwards [hk,hc.continuousAt.eventually (gt_mem_nhds hn)] with s hs hsg
        rw [abs_of_neg hsg] at hs
        linarith
      have hd' := hm.hasDerivAt_eq_zero (hf.fun_add hd)
      rw [show dt G (r,t) = 2*t by linarith, show G (r,t) = -(r-t^2) by linarith] at hp
      linarith
    · rw [abs_of_pos hn] at he
      have hm : IsLocalMax (fun s => (r-s^2) - G (r,s)) t := by
        filter_upwards [hk,hc.continuousAt.eventually (lt_mem_nhds hn)] with s hs hsg
        rw [abs_of_pos hsg] at hs
        linarith
      have hd' := hm.hasDerivAt_eq_zero (hf.fun_sub hd)
      rw [show dt G (r,t) = -(2*t) by linarith, he] at hp
      linarith
  exact ha ⟨hr,he⟩

def guard (z : Plane) (q b c : ℝ) :=
  h z < |q| ∨ 0 < gram b z.1 z.2 q ∨ 2*|z.2| < b ∧ 0 < c

theorem Regular.guard_zero (hg : Regular G) (z : Plane) (hz : z ∈ box) (s : ℝ) :
    guard z (G z) (dt G z) (dt G (z.1,s*z.2)) := by
  rcases lt_or_ge (h z) |G z| with ha|ha
  · exact Or.inl ha
  have he : z ∈ strip G := ⟨hz.2.1,ha⟩
  rcases (range_bounds he).1.eq_or_lt with h0|h0
  · have ht : z.2 = 0 := by nlinarith [(range_bounds he).2.2]
    rw [show z = (0,0) from Prod.ext h0.symm ht]
    exact Or.inr (Or.inr (by simpa using And.intro hg.tip hg.tip))
  exact Or.inr (Or.inl (hg.edge z he h0))

theorem Signed.positive_of_guard (hf : Signed F) (hz : z ∈ strip F) (hr : 0 < z.1)
    (ha : ∀ s ∈ Icc (0:ℝ) 1, guard z (F z) (dt F z) (dt F (z.1,s*z.2))) :
    0 < gram (dt F z) z.1 z.2 (F z) := by
  by_contra! hn
  have hd (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :=
    ((ha s hs).resolve_left (not_lt.mpr hz.2)).resolve_left (not_lt.mpr hn)
  have hh : 0 < h z := by
    by_contra! he
    have ht : z.2 ≠ 0 := fun ht => by simp [h,ht,hr.not_ge] at he
    have hc : Continuous (fun s : ℝ => F (z.1,s*z.2)) := hf.smooth.continuous.comp
      (continuous_const.prodMk (continuous_id.mul continuous_const))
    have heq : F (z.1,0*z.2) = F (z.1,1*z.2) := by
      simp [hf.axis, abs_nonpos_iff.mp (hz.2.trans he)]
    obtain ⟨s,hs,hs'⟩ := exists_hasDerivAt_eq_zero
      (f' := fun s => dt F (z.1,s*z.2) * (1*z.2)) zero_lt_one hc.continuousOn heq
      (fun x _ => (Submission.Lib.CliffordAngularCenter.axis_dt hf.smooth z.1 (x*z.2)).comp (h₂ := fun t => F (z.1,t)) x ((hasDerivAt_id' x).mul_const z.2))
    exact (mul_ne_zero (hd s (Ioo_subset_Icc_self hs)).2.ne' (mul_ne_zero one_ne_zero ht)) hs'
  have hb := (hd 0 (left_mem_Icc.mpr zero_le_one)).1
  have hc : 0 < h z * dt F z + 2*z.2*F z := by
    have h₁ := neg_le_abs (2*z.2*F z)
    rw [abs_mul, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)] at h₁
    linarith [mul_lt_mul_of_pos_left hb hh, mul_le_mul_of_nonneg_left hz.2
      (show 0 ≤ 2 * |z.2| by positivity)]
  have hq : 0 ≤ h z ^ 2 - F z ^ 2 := by
    rw [sub_nonneg, ← sq_abs (F z)]
    exact pow_le_pow_left₀ (abs_nonneg _) hz.2 _
  have he : h z * gram (dt F z) z.1 z.2 (F z) =
      (h z * dt F z + 2*z.2*F z)^2 + 4*z.1*(h z ^ 2 - F z ^ 2) := gram_split _ _ _ _
  exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hh.le hn)) (he.symm ▸ by positivity)


abbrev Errors := ℝ × ℝ × ℝ
def test (G : Function2) (w : Errors) (p : Plane × ℝ) :=
  guard p.1 (G p.1 + w.1) (dt G p.1 + w.2.1) (dt G (p.1.1,p.2*p.1.2) + w.2.2)

theorem Regular.guard_radius (hg : Regular G) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : Errors, ‖w‖ < δ → ∀ z ∈ box, ∀ s ∈ Icc (0:ℝ) 1,
      test G w (z,s) := by
  have hc : IsOpen {p : Errors × (Plane × ℝ) | test G p.1 p.2} := by
    have hd := (dt_smooth hg.smooth).continuous
    have he := hg.smooth.continuous
    delta test guard gram h
    simp only [ofPred_or, ofPred_and]
    apply IsOpen.union
    · apply isOpen_lt <;> fun_prop
    apply IsOpen.union
    · apply isOpen_lt <;> fun_prop
    apply IsOpen.inter <;> apply isOpen_lt <;> fun_prop
  have he : ∀ᶠ w in 𝓝 (0:Errors), ∀ p ∈ box ×ˢ Icc (0:ℝ) 1, test G w p := by
    apply (box_compact.prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro p hp
    apply hc.eventually_mem (x := (0,p))
    simpa [test] using hg.guard_zero _ hp.1 p.2
  obtain ⟨δ,hδ,hf⟩ := Metric.eventually_nhds_iff.mp he
  exact ⟨δ,hδ,fun w hw z hz s hs => hf (by rwa [dist_zero_right]) _ ⟨hz,hs⟩⟩

/-- Both the central slope and regularity on all the moved physical points
follow from closeness of the values and the t derivatives. -/
theorem Regular.stable (hg : Regular G) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ F : Function2, Signed F →
      (∀ z ∈ box, |F z - G z| < δ ∧ |dt F z - dt G z| < δ) → Regular F := by
  obtain ⟨δ,hδ,hf⟩ := hg.guard_radius
  refine ⟨δ,hδ,fun F hs hclose => ?_⟩
  have he (z : Plane) (hz : z ∈ box) (s : ℝ) (h₁ : s ∈ Icc (0:ℝ) 1) :
      guard z (F z) (dt F z) (dt F (z.1,s*z.2)) := by
    have hz' : (z.1,s*z.2) ∈ box := by
      obtain ⟨⟨ha,hb⟩,hc,hd⟩ := hz
      obtain ⟨ht,hu⟩ := h₁
      dsimp at ha hb hc hd
      exact ⟨⟨ha, by dsimp; nlinarith⟩,hc,by dsimp; nlinarith⟩
    have hn : ‖(F z - G z,dt F z - dt G z,dt F (z.1,s*z.2) - dt G (z.1,s*z.2))‖ < δ :=
      max_lt (hclose _ hz).1 (max_lt (hclose _ hz).2 (hclose _ hz').2)
    simpa only [test, add_sub_cancel] using hf _ hn z hz s h₁
  refine ⟨hs,?_, fun z hz hr => hs.positive_of_guard hz hr (he z (strip_subset_box F hz))⟩
  have hc := he (0,0) (by norm_num [box,Prod.le_def]) 0 (left_mem_Icc.mpr zero_le_one)
  simpa [guard,hs.axis,h,gram] using hc

end Submission.Lib.CliffordStrip
