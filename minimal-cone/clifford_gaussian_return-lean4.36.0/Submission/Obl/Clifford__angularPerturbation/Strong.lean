-- Adapted from: here:o002
-- x0007, commit 3290758, Submission/Obl/Clifford__continueProfile/Strong.lean
import Submission.Obl.Clifford__continueProfile.Compact

/-! # Bounded normalized displacements on the entire section

A strengthening of the s005 argument retaining the solution parameters.
The assembly below uses the split by x0014 with the compactness
construction by x0007. The last three analytic inputs are left explicit.
-/

open Filter Set
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__angularPerturbation.Strong
open Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn Submission.Lib.CliffordGauge
open Submission.Lib.CliffordChart
open Submission.Obl.Clifford__continueProfile

theorem select_graphs {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {A : B → Profile} {H : Profile} {K W : Set B}
    (h : Admissible H) (ht : Transverse H) (hs : Solves 0 H) (hn : Nondegenerate H)
    (ha : Smooth A) (hk : IsCompact K) (hw : IsCompact W)
    (h0 : ∃ b ∈ K, A b = 0)
    (hv : ∀ b ∈ K, Variation (A b))
    (hm : ∀ b ∈ W, Variation (A b) ∧ Moves H (A b))
    (hl : ∀ᶠ k in atTop, LocalStep H (Real.sqrt (scale k)) A K W) :
    ∃ V : ℕ → Profile, (∀ k, Variation (V k)) ∧ Submission.Lib.CliffordGauge.JetBounds (range V) 0 ∧
      let P := fun k => H + Real.sqrt (scale k) • V k
      (∀ᶠ k in atTop, Admissible (P k) ∧ Transverse (P k) ∧ Solves (scale k) (P k)) ∧
        SliceConvergence P H := by
  let e (k : ℕ) := Real.sqrt (scale k)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa [e] using Submission.Lib.CliffordMean.scale_limit.sqrt
  have result : ∀ᶠ k in atTop, ∃ a ∈ K, Admissible (H + e k • A a) ∧
      Transverse (H + e k • A a) ∧ Solves (scale k) (H + e k • A a) := by
    filter_upwards [he.eventually (stable_nearby h ht ha hk hv),
      he.eventually (detects_nearby h hs hn ha hk hw hm),
      he.eventually (excludes_nearby h hs hn ha hw hm), hl, eventually_ge_atTop 2]
      with k st det ex step h₂
    have hep : 0 < e k := Real.sqrt_pos.mpr (scale_pos h₂)
    obtain ⟨a,h₁,hsol⟩ := connected_step (e := e k) h hs ha hk h0
      (fun a h₁ => (st a h₁).1) (fun t ht' b hb hy =>
        step t ht' b hb hy (fun hb' => hep.ne' (ex t ht' b hb' hy)) (det t ht' b hb))
    rw [show (e k)^2 = scale k from Real.sq_sqrt (scale_pos h₂).le] at hsol
    exact ⟨a,h₁,(st a h₁).1,(st a h₁).2,hsol⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp result
  have total (k : ℕ) : ∃ b ∈ K, N ≤ k → Admissible (H + e k • A b) ∧
      Transverse (H + e k • A b) ∧ Solves (scale k) (H + e k • A b) := by
    by_cases hk' : N ≤ k
    · obtain ⟨a,ha',hr⟩ := hN k hk'
      exact ⟨a,ha',fun _ => hr⟩
    obtain ⟨b,hb,_⟩ := h0
    exact ⟨b,hb,fun le => (hk' le).elim⟩
  choose a mem ok using total
  refine ⟨fun k => A (a k),fun k => hv _ (mem k),?_,eventually_atTop.mpr ⟨N,ok⟩,
    slice_converges h ha hk he (.of_forall mem)⟩
  intro j
  have c : ContinuousOn (fun z : B × Point => iteratedFDeriv ℝ j (A z.1) z.2) (K ×ˢ unitSection) :=
    fun z hz => (smooth_jets ha j z.1 z.2 (section_ne hz.2)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (hk.prod compact_section).exists_bound_of_continuousOn c
  refine ⟨C,?_⟩
  rintro _ ⟨k,rfl⟩ x hx _
  exact hC (a k,x) ⟨mem k,hx⟩

theorem strongContinuation (H : Profile) (h : Admissible H) (ht : Transverse H)
    (hs : Solves 0 H) (hn : Nondegenerate H)
    (interior : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ N in atTop, ∀ a : ℝ, 0 < a →
      Submission.Lib.CliffordGauge.JetBounds (samples H δ N) a)
    (collar : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ N in atTop,
      (∀ a : ℝ, 0 < a → Submission.Lib.CliffordGauge.JetBounds (samples H δ N) a) → Submission.Lib.CliffordGauge.JetBounds (samples H δ N) 0)
    (step : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ k in atTop, ∀ e : ℝ, e = Real.sqrt (scale k) →
      ∀ t ∈ Icc (0:ℝ) 1, ∀ V : Profile, InBall H δ V → OnPath H (e^2) t (H + e • V) →
        StrictBall V → (∀ W : Profile, InBall H δ W → ¬ StrictBall W →
          Detected H (e^2) t (H + e • V) W) → ∀ᶠ r in 𝓝 t, r ∈ Icc (0:ℝ) 1 →
            ∃ U : Profile, InBall H δ U ∧ OnPath H (e^2) r (H + e • U)) :
    ∃ V : ℕ → Profile, (∀ k, Variation (V k)) ∧ Submission.Lib.CliffordGauge.JetBounds (range V) 0 ∧
      let P := fun k => H + Real.sqrt (scale k) • V k
      (∀ᶠ k in atTop, Admissible (P k) ∧ Transverse (P k) ∧ Solves (scale k) (P k)) ∧
        SliceConvergence P H := by
  obtain ⟨δ, hint, hend, hstep⟩ := (interior.and (collar.and step)).exists
  obtain ⟨N, hi, hc⟩ := (hint.and hend).exists
  obtain ⟨B, i, j, m, A, K, ha, hk, h0, hb, cover⟩ :=
    compactGraphs H δ (samples H δ N) (fun _ hv => hv.1) (hc hi)
  let W := K ∩ {a | ¬ StrictBall (A a)}
  have hw : IsCompact W := compact_edge ha hk
  refine select_graphs h ht hs hn ha hk hw h0 (fun a h₁ => (hb a h₁).1)
    (fun b h₂ => ⟨(hb b h₂.1).1,edge_moves (hb b h₂.1) h₂.2⟩) ?_
  filter_upwards [hstep, eventually_ge_atTop N] with k hl hN
  let e := Real.sqrt (scale k)
  intro t h₁ a h₂ hy hne hdet
  have strict : StrictBall (A a) := of_not_not (fun he => hne ⟨h₂,he⟩)
  -- Any undetected edge direction has a representative in W.
  have test : ∀ V : Profile, InBall H δ V → ¬ StrictBall V →
      Detected H (e^2) t (H + e • A a) V := by
    intro V hv hn'
    by_contra bad
    have mem : V ∈ samples H δ N :=
      ⟨hv,k,hN,t,h₁,Or.inr ⟨hn',A a,hb a h₂,hy,bad⟩⟩
    obtain ⟨b,hb',heq⟩ := cover V mem
    have eq : EqOn V (A b) domain := heq.mono inter_subset_left
    have vb := (hb b hb').1
    have bw : b ∈ W := ⟨hb',fun hm => hn' (strict_congr vb hv.1 eq.symm hm)⟩
    exact bad (detected_congr
      (variation_add_smul (variation_admissible h) (hb a h₂).1 e) vb hv.1 eq.symm (hdet b bw))
  -- Each nearby solution is also covered, including its jets at s = 0.
  filter_upwards [hl e rfl t h₁ (A a) (hb a h₂) hy strict test] with r hr hrt
  obtain ⟨V,hv,hv'⟩ := hr hrt
  obtain ⟨b,hb',heq⟩ := cover V ⟨hv,k,hN,r,hrt,Or.inl hv'⟩
  have vh := variation_admissible h
  exact ⟨b,hb',path_congr (variation_add_smul vh hv.1 e)
    (variation_add_smul vh (hb b hb').1 e) (add_eq (heq.mono inter_subset_left) H e) hv'⟩

end Submission.Obl.Clifford__angularPerturbation.Strong
