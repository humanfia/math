import Submission.P2M.Context_c33bb62a29f4493bb301a9c3888e4c07
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Piecewise
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic
                                         
                                 
                                             
                     

open Topology Filter Set
set_option autoImplicit false

private theorem paste_interval_lift
    {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y]
    (p : E → Y) (γ : ℝ → Y) (hγ : Continuous γ)
    (u : ℝ → E) {t b : ℝ} (ht : 0 ≤ t) (_htb : t ≤ b)
    (hu : ContinuousOn u (Icc 0 t))
    (hpu : ∀ s ∈ Icc 0 t, p (u s) = γ s)
    (e : OpenPartialHomeomorph E Y) (he : p = e)
    (hue : u t ∈ e.source) (hge : ∀ s ∈ Icc t b, γ s ∈ e.target) :
    ∃ v : ℝ → E, ContinuousOn v (Icc 0 b) ∧
      v 0 = u 0 ∧ (∀ s ∈ Icc 0 b, p (v s) = γ s) ∧
      EqOn v u (Icc 0 t) := by
  classical
  let v : ℝ → E := fun s => if s ≤ t then u s else e.symm (γ s)
  have hmatch : u t = e.symm (γ t) := by
    rw [← hpu t ⟨ht, le_rfl⟩, he, e.left_inv hue]
  have hv : ContinuousOn v (Icc 0 b) := by
    apply ContinuousOn.if
    · intro s hs
      have hst : s = t := by
        have hh : s ∈ frontier (Iic t) := hs.2
        simpa only [frontier_Iic, mem_singleton_iff] using hh
      subst s
      exact hmatch
    · apply hu.mono
      intro s hs
      refine ⟨hs.1.1, ?_⟩
      have hh : s ∈ closure (Iic t) := hs.2
      simpa only [isClosed_Iic.closure_eq, mem_Iic] using hh
    · apply e.continuousOn_symm.comp hγ.continuousOn
      intro s hs
      apply hge s
      refine ⟨?_, hs.1.2⟩
      have hh : s ∈ closure (Ioi t) := by
        have hsets : {a : ℝ | ¬a ≤ t} = Ioi t := by ext a; simp
        rw [← hsets]
        exact hs.2
      simpa only [closure_Ioi, mem_Ici] using hh
  refine ⟨v, hv, by simp [v, ht], ?_, ?_⟩
  · intro s hs
    by_cases hst : s ≤ t
    · simpa [v, hst] using hpu s ⟨hs.1, hst⟩
    · simp only [v, if_neg hst, he]
      exact e.right_inv (hge s ⟨(lt_of_not_ge hst).le, hs.2⟩)
  · intro s hs
    simp [v, hs.2]

private theorem extend_interval_lift
    {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y]
    (p : E → Y) (hp : IsLocalHomeomorph p)
    (γ : ℝ → Y) (hγ : Continuous γ)
    {t : ℝ} (ht : 0 ≤ t) (u : ℝ → E)
    (hu : ContinuousOn u (Icc 0 t))
    (hpu : ∀ s ∈ Icc 0 t, p (u s) = γ s) :
    ∃ b > t, ∃ v : ℝ → E, ContinuousOn v (Icc 0 b) ∧
      v 0 = u 0 ∧ (∀ s ∈ Icc 0 b, p (v s) = γ s) ∧
      EqOn v u (Icc 0 t) := by
  obtain ⟨e, hue, he⟩ := hp (u t)
  have hgt : γ t ∈ e.target := by
    rw [← hpu t ⟨ht, le_rfl⟩, he]
    exact e.map_source hue
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (hγ.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hgt))
  have hge : ∀ s ∈ Icc t (t + ε / 2), γ s ∈ e.target := by
    intro s hs
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
    linarith [hs.2]
  obtain ⟨v, hv⟩ := paste_interval_lift p γ hγ u ht (by linarith) hu hpu e he hue hge
  exact ⟨t + ε / 2, by linarith, v, hv⟩

theorem _root_.P2M_Sol_fa58a66e52bd41b0ba71fb4d87d674a9.solution
    {E Y : Type*} [TopologicalSpace E] [T2Space E] [TopologicalSpace Y] [T2Space Y]
    (p : E → Y) (hp : IsLocalHomeomorph p)
    (γ : ℝ → Y) (hγ : Continuous γ)
    (x₀ : E) (hx₀ : p x₀ = γ 0)
    (b : ℝ) (hb : 0 < b) (hmissing : γ b ∉ range p) :
    ∃ T ∈ Ioc (0 : ℝ) b, ∃ u : ℝ → E,
      ContinuousOn u (Ico 0 T) ∧ u 0 = x₀ ∧
      (∀ t ∈ Ico 0 T, p (u t) = γ t) ∧
      ∀ x : E, ¬ Tendsto u (𝓝[Iio T] T) (𝓝 x) := by
  classical
  let S : Set ℝ := {r | 0 ≤ r ∧ ∃ u : ℝ → E,
    ContinuousOn u (Icc 0 r) ∧ u 0 = x₀ ∧ ∀ t ∈ Icc 0 r, p (u t) = γ t}
  have hzero : (0 : ℝ) ∈ S := by
    refine ⟨le_rfl, (fun _ => x₀), continuous_const.continuousOn, rfl, ?_⟩
    intro t ht
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    simpa [ht0] using hx₀
  have hbound : ∀ r ∈ S, r < b := by
    rintro r ⟨hr, u, hu, hu0, heq⟩
    by_contra h
    apply hmissing
    exact ⟨u b, heq b ⟨hb.le, le_of_not_gt h⟩⟩
  have hbdd : BddAbove S := ⟨b, fun r hr => (hbound r hr).le⟩
  have hext : ∀ r ∈ S, ∃ r' ∈ S, r < r' := by
    rintro r ⟨hr, u, hu, hu0, heq⟩
    obtain ⟨r', hrr', v, hv, hv0, hpv, hvu⟩ := extend_interval_lift p hp γ hγ hr u hu heq
    exact ⟨r', ⟨hr.trans hrr'.le, v, hv, hv0.trans hu0, hpv⟩, hrr'⟩
  let T := sSup S
  have hrT : ∀ r ∈ S, r < T := by
    intro r hr
    obtain ⟨r', hr', hrr'⟩ := hext r hr
    exact hrr'.trans_le (le_csSup hbdd hr')
  have hTpos : 0 < T := hrT 0 hzero
  have hTb : T ≤ b := csSup_le ⟨0, hzero⟩ (fun r hr => (hbound r hr).le)
  have hchoose : ∀ t : Iio T, ∃ r : S, t.1 < r.1 := by
    intro t
    obtain ⟨r, hr, htr⟩ := exists_lt_of_lt_csSup (s := S) ⟨0, hzero⟩ t.2
    exact ⟨⟨r, hr⟩, htr⟩
  choose r hr using hchoose
  have hdata : ∀ a : S, ∃ u : ℝ → E, ContinuousOn u (Icc 0 a.1) ∧
      u 0 = x₀ ∧ ∀ t ∈ Icc 0 a.1, p (u t) = γ t := fun a => a.2.2
  choose F hF hF0 hpF using hdata
  have hunique (a c : S) : EqOn (F a) (F c) (Icc 0 (min a.1 c.1)) := by
    apply (T2Space.isSeparatedMap p).eqOn_of_comp_eqOn hp.isLocallyInjective
      isPreconnected_Icc
    · exact (hF a).mono (fun s hs => ⟨hs.1, hs.2.trans (min_le_left _ _)⟩)
    · exact (hF c).mono (fun s hs => ⟨hs.1, hs.2.trans (min_le_right _ _)⟩)
    · intro s hs
      exact (hpF a s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩).trans
        (hpF c s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩).symm
    · exact ⟨le_rfl, le_min a.2.1 c.2.1⟩
    · exact (hF0 a).trans (hF0 c).symm
  let u : ℝ → E := fun t => if ht : t < T then F (r ⟨t, ht⟩) t else x₀
  have hueq (a : S) : EqOn u (F a) (Icc 0 a.1) := by
    intro t ht
    have htT : t < T := ht.2.trans_lt (hrT a.1 a.2)
    simp only [u, dif_pos htT]
    exact hunique (r ⟨t, htT⟩) a ⟨ht.1, le_min (hr ⟨t, htT⟩).le ht.2⟩
  have hu0 : u 0 = x₀ := by
    exact (hueq ⟨0, hzero⟩ ⟨le_rfl, le_rfl⟩).trans (hF0 ⟨0, hzero⟩)
  have hpu : ∀ t ∈ Ico 0 T, p (u t) = γ t := by
    intro t ht
    rw [hueq (r ⟨t, ht.2⟩) ⟨ht.1, (hr ⟨t, ht.2⟩).le⟩]
    exact hpF _ t ⟨ht.1, (hr ⟨t, ht.2⟩).le⟩
  have hu : ContinuousOn u (Ico 0 T) := by
    intro t ht
    let a := r ⟨t, ht.2⟩
    have hta : t < a.1 := hr ⟨t, ht.2⟩
    have hmem : Icc 0 a.1 ∈ 𝓝[Ico 0 T] t := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hta)] with s hs hsa
      exact ⟨hs.1, hsa.le⟩
    have hlocal : u =ᶠ[𝓝[Ico 0 T] t] F a :=
      mem_of_superset hmem (fun s hs => hueq a hs)
    exact ((hF a t ⟨ht.1, hta.le⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
      hlocal (hueq a ⟨ht.1, hta.le⟩)
  refine ⟨T, ⟨hTpos, hTb⟩, u, hu, hu0, hpu, ?_⟩
  intro x hx
  obtain ⟨e, hxe, he⟩ := hp x
  have hsource : ∀ᶠ t in 𝓝[Iio T] T, u t ∈ e.source :=
    hx (e.open_source.mem_nhds hxe)
  have hpx : p x = γ T := by
    have hpulim : Tendsto (fun t => p (u t)) (𝓝[Iio T] T) (𝓝 (p x)) :=
      hp.continuous.continuousAt.tendsto.comp hx
    have hγlim : Tendsto γ (𝓝[Iio T] T) (𝓝 (γ T)) :=
      hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hevent : (fun t => p (u t)) =ᶠ[𝓝[Iio T] T] γ := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hTpos))] with t ht ht0
      exact hpu t ⟨ht0.le, ht⟩
    exact tendsto_nhds_unique hpulim (hγlim.congr' hevent.symm)
  have hγT : γ T ∈ e.target := by
    rw [← hpx, he]
    exact e.map_source hxe
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (hγ.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hγT))
  have hnear : ∀ᶠ t in 𝓝[Iio T] T, 0 < t ∧ T - ε / 2 < t ∧ t < T := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hTpos)),
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (show T - ε / 2 < T by linarith))]
      with t ht ht0 htε
    exact ⟨ht0, htε, ht⟩
  obtain ⟨t, htu, ht0, htε, htT⟩ := (hsource.and hnear).exists
  let a := r ⟨t, htT⟩
  have hta : t < a.1 := hr ⟨t, htT⟩
  have hFa : F a t ∈ e.source := by
    rw [← hueq a ⟨ht0.le, hta.le⟩]
    exact htu
  have hge : ∀ s ∈ Icc t (T + ε / 2), γ s ∈ e.target := by
    intro s hs
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  obtain ⟨v, hv, hv0, hpv, _⟩ := paste_interval_lift p γ hγ (F a) ht0.le
    (show t ≤ T + ε / 2 by linarith)
    ((hF a).mono (fun s hs => ⟨hs.1, hs.2.trans hta.le⟩))
    (fun s hs => hpF a s ⟨hs.1, hs.2.trans hta.le⟩) e he hFa hge
  have hnew : T + ε / 2 ∈ S :=
    ⟨by linarith, v, hv, hv0.trans (hF0 a), hpv⟩
  have hlt := hrT _ hnew
  linarith

