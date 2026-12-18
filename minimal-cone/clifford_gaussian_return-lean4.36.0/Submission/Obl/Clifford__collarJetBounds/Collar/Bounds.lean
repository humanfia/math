import Submission.Obl.Clifford__collarJetBounds.Collar
import Submission.Lib.CliffordCollarForm
import Submission.Lib.CliffordRimJets
import Submission.Lib.CliffordMean.Gaussian

/-! # Uniformity over rim zeros and scales

A bound on the full section gives a bound on a relative neighborhood.
The neighborhoods for the equations and the initial estimates can be
chosen before the derivative order. Compactness then fixes one tail.
-/

open Submission.Lib Filter Set
open Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Submission.Lib.CliffordReturn Submission.Lib.CliffordJets
open Submission.Lib.CliffordCollarForm
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__collarJetBounds.Collar
variable {n : ℕ} {V : Profile} {p : Point}

theorem enlarge {C D : ℝ} (he : Estimate n C V p) (hc : 1 ≤ C) (hd : C ≤ D) :
    Estimate n D V p := by
  obtain ⟨A,b,hA,h0,htr,hb,h⟩ := he
  have hpos := zero_lt_one.trans_le hc
  have hbp : 0 ≤ b := nonneg_of_mul_nonneg_left (zero_le_one.trans hb) hpos
  have hn := nonneg_of_mul_nonneg_right
    (le_trans (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) h) hpos
  exact ⟨A,b,hA,h0,htr.trans hd,hb.trans (mul_le_mul_of_nonneg_left hd hbp),
    h.trans (mul_le_mul_of_nonneg_right hd hn)⟩

theorem local_size {S : Set Profile} (hs : ∀ V ∈ S, Variation V)
    (hp : p ∈ rim) (hb : Bounded S n) :
    ∃ K : ℝ, ∀ᶠ q in 𝓝[half] p, ∀ V ∈ S, CliffordRimJets.Size n V q K := by
  have hp' : 0 < radius p := by rw [section_radius hp.1]; exact one_pos
  obtain ⟨C,d,_,_,h⟩ := (raw hs n hp').bound
  obtain ⟨M,hm⟩ := hb
  exact ⟨C*M,h.mono fun _ hq V hv => hq V hv M (fun z hz _ => hm V hv z hz)⟩

theorem initial_size (H : Profile) (δ : ℝ) (hp : p ∈ rim) :
    ∃ M : ℝ, ∀ᶠ q in 𝓝 p, q ∈ half → ∀ V : Profile, InBall H δ V →
      CliffordRimJets.Size 3 V q M := by
  have hb : Bounded {V | InBall H δ V} 3 := by
    refine ⟨1,fun V hv x hx => ⟨le_rfl,fun j hj => ?_⟩⟩
    simpa using pow_le_pow_left₀ (norm_nonneg _) (hv.2.2.2 j hj x hx) 2
  obtain ⟨M,h⟩ := local_size (S := {V | InBall H δ V}) (fun _ hv => hv.1) hp hb
  exact ⟨M,eventually_nhdsWithin_iff.mp h⟩

theorem scale_tail {A : Set ℝ} (ha : A ∈ 𝓝 0) :
    ∀ᶠ N : ℕ in atTop, ∀ k ≥ N, 0 < Real.sqrt (scale k) ∧ Real.sqrt (scale k) ∈ A := by
  have h : Tendsto (fun k => Real.sqrt (scale k)) atTop (𝓝 0) := by
    simpa using CliffordMean.scale_limit.sqrt
  obtain ⟨a,ha'⟩ := eventually_atTop.1 (h.eventually ha)
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop a] with N hN hNa k hk
  exact ⟨Real.sqrt_pos.mpr (scale_pos (hN.trans hk)),ha' k (hNa.trans hk)⟩

theorem uniform_rim {H : Profile} (hh : Admissible H) (P : ℕ → Point → Prop)
    (hl : ∀ o ∈ rim, H o = 0 → ∃ O ∈ 𝓝 o, ∀ᶠ N in atTop, ∀ p ∈ O, p ∈ rim → P N p) :
    ∀ᶠ N in atTop, ∀ p ∈ rim, H p = 0 → P N p := by
  let good (s : Set Point) := ∀ᶠ N in atTop, ∀ p ∈ s, H p = 0 → P N p
  apply compact_rim.induction_on (p := good)
  · exact Eventually.of_forall fun _ _ hp => False.elim hp
  · exact fun _ _ h g => g.mono fun _ hg p hp => hg p (h hp)
  · intro s t h g
    filter_upwards [h,g] with N hN gN p hp
    exact hp.elim (fun h => hN p h) (fun h => gN p h)
  intro p hp
  by_cases hz : H p = 0
  · obtain ⟨O,hO,h⟩ := hl p hp hz
    refine ⟨O ∩ rim,inter_mem (mem_nhdsWithin_of_mem_nhds hO) self_mem_nhdsWithin,?_⟩
    exact h.mono fun _ hg q hq _ => hg q hq.1 hq.2
  · have hn := (CliffordJacobi.regular_near hh.smooth
      (section_ne hp.1)).self_of_nhds.continuousAt.eventually_ne hz
    refine ⟨{q | H q ≠ 0},mem_nhdsWithin_of_mem_nhds hn,?_⟩
    exact Eventually.of_forall fun _ _ h he => (h he).elim

open Submission.Lib.CliffordRim

/-- Uniform information obtained using just the first three orders of the ball. -/
structure AtScale (H : Profile) (δ M : ℝ) (L : Law) (p : Point) (e : ℝ) : Prop where
  ne : p ≠ 0
  hp : p ∈ half
  he : 0 < e
  small : ∀ V : Profile, InBall H δ V → CliffordRimJets.Size 3 V p M
  sol : ∀ t ∈ Icc (0:ℝ) 1, ∀ V : Profile, InBall H δ V → OnPath H (e^2) t (H + e • V) →
    ∀ᶠ y in 𝓝[half] p, L.eval (e^2) t (e • V) y = 0
  direction : ∀ t ∈ Icc (0:ℝ) 1, ∀ V : Profile, InBall H δ V → OnPath H (e^2) t (H + e • V) →
    ∀ W : Profile, InBall H δ W → ¬ Detected H (e^2) t (H + e • V) W →
    ∀ᶠ y in 𝓝[half] p, L.linear e t V W y = 0

theorem scale_germs {H : Profile} {δ : ℝ} {L : Law} (hp : p ∈ rim)
    (h : Equations L H δ p) :
    ∃ M : ℝ, ∀ᶠ z in 𝓝 (p,(0:ℝ)), z.1 ∈ half → 0 < z.2 → AtScale H δ M L z.1 z.2 := by
  obtain ⟨M,hM⟩ := initial_size H δ hp
  refine ⟨M,?_⟩
  filter_upwards [continuousAt_fst.eventually hM,
    continuousAt_fst.eventually (eventually_ne_nhds (section_ne hp.1)),
    h.eventually_nhds] with z hz hne hh hq he
  have ht : Tendsto (fun y : Point => (y,z.2)) (𝓝 z.1) (𝓝 z) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  refine ⟨hne,hq,he,hz hq,?_,?_⟩
  · intro t h₁ V hv hu
    rw [eventually_nhdsWithin_iff]
    filter_upwards [ht.eventually hh] with y hy hy'
    exact (hy hy' he t h₁ V hv hu).1
  · intro t h₁ V hv hu W hw hd
    rw [eventually_nhdsWithin_iff]
    filter_upwards [ht.eventually hh] with y hy hy'
    exact (hy hy' he t h₁ V hv hu).2 W hw hd

end Submission.Obl.Clifford__collarJetBounds.Collar
