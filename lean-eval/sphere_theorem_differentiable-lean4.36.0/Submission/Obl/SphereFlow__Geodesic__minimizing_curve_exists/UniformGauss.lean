import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.GaussLemma

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
namespace CoordinateSpray

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Gauss' argument applies at every velocity with an open family of geodesics around it. -/
theorem gauss_of_open_velocities
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) (Γ : E → E →L[ℝ] E →L[ℝ] E)
    {U : Set E} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hsymm : ∀ z ∈ U, ∀ a b, g z a b = g z b a)
    (hΓsymm : ∀ z ∈ U, ∀ a b, Γ z a b = Γ z b a)
    (hcompat : ∀ z ∈ U, ∀ a b c,
      fderiv ℝ g z a b c = g z (Γ z a b) c + g z b (Γ z a c))
    (f : E × E → E × E) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (q : E) (hq : q ∈ U) {V : Set E} (hVopen : IsOpen V)
    (hVsub : ∀ v ∈ V,
      (∀ t ∈ Icc (0 : ℝ) 1,
        (StaticFlow.flow f hf hc t (q, v)).1 ∈ U ∧
        HasDerivAt (fun s => StaticFlow.flow f hf hc s (q, v))
          (spray Γ (StaticFlow.flow f hf hc t (q, v))) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        f =ᶠ[𝓝 (StaticFlow.flow f hf hc t (q, v))] spray Γ))
    {v : E} (hv : v ∈ V) :
    ∀ w : E, g (exponential f hf hc q v) (StaticFlow.flow f hf hc 1 (q, v)).2
      (fderiv ℝ (exponential f hf hc q) v w) = g q v w := by
  have hgd (z : E) (hz : z ∈ U) : DifferentiableAt ℝ g z :=
    (hg.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have henergy (z : E) (hz : z ∈ V) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      g (StaticFlow.flow f hf hc s (q, z)).1 (StaticFlow.flow f hf hc s (q, z)).2
        (StaticFlow.flow f hf hc s (q, z)).2 = g q z z := by
    have h := CoordinateEnergy.energy_eq_initial (P := fun r => StaticFlow.flow f hf hc r (q, z))
      hgd hcompat zero_le_one (fun r hr => ((hVsub z hz).1 r hr).2)
      (fun r hr => ((hVsub z hz).1 r hr).1) hs
    simpa only [StaticFlow.initial] using h
  intro w
  let P : ℝ → E × E := fun r => StaticFlow.flow f hf hc r (q, v)
  let J : ℝ → E × E := fun r => StaticFlow.jacobian f hf hc (q, v) r (0, w)
  have hpos (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : (P s).1 ∈ U :=
    ((hVsub v hv).1 s hs).1
  have hvariation (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      fderiv ℝ g (P s).1 (J s).1 (P s).2 (P s).2 +
        g (P s).1 (J s).2 (P s).2 + g (P s).1 (P s).2 (J s).2 = 2 * g q v w := by
    have he : (fun z => g (StaticFlow.flow f hf hc s (q, z)).1
        (StaticFlow.flow f hf hc s (q, z)).2 (StaticFlow.flow f hf hc s (q, z)).2)
        =ᶠ[𝓝 v] fun z => g q z z := by
      filter_upwards [hVopen.mem_nhds hv] with z hz
      exact henergy z hz s hs
    have hl := velocity_label_hasFDerivAt f hf hc q v hs
    have h := CoordinateEnergy.differentiate_energy (g q) (fderiv ℝ g (P s).1)
      ((ContinuousLinearMap.fst ℝ E E).comp
        ((StaticFlow.jacobian f hf hc (q, v) s).comp (ContinuousLinearMap.inr ℝ E E)))
      ((ContinuousLinearMap.snd ℝ E E).comp
        ((StaticFlow.jacobian f hf hc (q, v) s).comp (ContinuousLinearMap.inr ℝ E E)))
      (hgd (P s).1 (hpos s hs)).hasFDerivAt hl.fst hl.snd he w
    change fderiv ℝ g (P s).1 (J s).1 (P s).2 (P s).2 +
      g (P s).1 (J s).2 (P s).2 + g (P s).1 (P s).2 (J s).2 = g q w v + g q v w at h
    rw [hsymm q hq w v] at h
    linarith
  have hgauss := CoordinateEnergy.gauss_of_energy_variation (P := P) (J := J)
    (c := g q v w) zero_le_one (fun s hs => hgd (P s).1 (hpos s hs))
    (fun s hs => hsymm (P s).1 (hpos s hs))
    (fun s hs => hΓsymm (P s).1 (hpos s hs))
    (fun s hs => hcompat (P s).1 (hpos s hs))
    (fun s hs => ((hVsub v hv).1 s hs).2)
    (fun s hs => position_variation_hasDerivWithinAt f hf hc q v w hs ((hVsub v hv).2 s hs))
    hvariation (by simp [J, StaticFlow.jacobian_initial])
    (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  have hl := (velocity_label_hasFDerivAt f hf hc q v
    (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)).fst
  have hfd : fderiv ℝ (exponential f hf hc q) v w = (J 1).1 :=
    congrArg (fun L : E →L[ℝ] E => L w) hl.fderiv
  rw [hfd]
  simpa only [one_mul, P, exponential] using hgauss

/-- Geodesic trajectories and Gauss' identity hold uniformly in both initial position and
initial velocity near any zero-velocity point where the cutoff agrees with the spray. -/
theorem eventually_normal_data
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) (Γ : E → E →L[ℝ] E →L[ℝ] E)
    {U : Set E} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hsymm : ∀ z ∈ U, ∀ a b, g z a b = g z b a)
    (hΓsymm : ∀ z ∈ U, ∀ a b, Γ z a b = Γ z b a)
    (hcompat : ∀ z ∈ U, ∀ a b c,
      fderiv ℝ g z a b c = g z (Γ z a b) c + g z b (Γ z a c))
    (f : E × E → E × E) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (q : E) (hq : q ∈ U) (heq : f =ᶠ[𝓝 (q, 0)] spray Γ) :
    ∀ᶠ p in 𝓝 (q, (0 : E)), p.1 ∈ U ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        (StaticFlow.flow f hf hc t p).1 ∈ U ∧
        HasDerivAt (fun s => StaticFlow.flow f hf hc s p)
          (spray Γ (StaticFlow.flow f hf hc t p)) t) ∧
      (∀ w : E, g (exponential f hf hc p.1 p.2) (StaticFlow.flow f hf hc 1 p).2
        (fderiv ℝ (exponential f hf hc p.1) p.2 w) = g p.1 p.2 w) := by
  have hzero : f (q, 0) = 0 := heq.eq_of_nhds.trans (spray_zero Γ q)
  have hnear : {p : E × E | p.1 ∈ U ∧ f p = spray Γ p} ∈ 𝓝 (q, 0) :=
    Filter.inter_mem ((continuous_fst.tendsto (q, (0 : E))).eventually (hU.mem_nhds hq)) heq
  obtain ⟨W, hWsub, hWopen, hWmem⟩ := mem_nhds_iff.mp hnear
  have hstay := StaticFlow.eventually_stays_near_fixed f hf hc (q, 0) hzero
    (hWopen.mem_nhds hWmem) 0 1
  obtain ⟨V, hVsub, hVopen, hVmem⟩ := mem_nhds_iff.mp hstay
  have hgood (p : E × E) (hp : p ∈ V) :
      (∀ t ∈ Icc (0 : ℝ) 1,
        (StaticFlow.flow f hf hc t p).1 ∈ U ∧
        HasDerivAt (fun s => StaticFlow.flow f hf hc s p)
          (spray Γ (StaticFlow.flow f hf hc t p)) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        f =ᶠ[𝓝 (StaticFlow.flow f hf hc t p)] spray Γ) := by
    constructor
    · intro t ht
      refine ⟨(hWsub (hVsub hp t ht)).1, ?_⟩
      rw [← (hWsub (hVsub hp t ht)).2]
      exact StaticFlow.hasDerivAt f hf hc t p
    · intro t ht
      exact Filter.mem_of_superset (hWopen.mem_nhds (hVsub hp t ht))
        (fun z hz => (hWsub hz).2)
  filter_upwards [hVopen.mem_nhds hVmem] with p hp
  have hbase : p.1 ∈ U := by
    simpa only [StaticFlow.initial] using (hgood p hp).1 0 ⟨le_rfl, zero_le_one⟩ |>.1
  refine ⟨hbase, (hgood p hp).1, ?_⟩
  exact gauss_of_open_velocities g Γ hU hg hsymm hΓsymm hcompat f hf hc p.1 hbase
    (hVopen.preimage (continuous_const.prodMk continuous_id))
    (fun v hv => hgood (p.1, v) hv) hp

end CoordinateSpray
end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
