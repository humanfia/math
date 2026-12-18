import Mathlib
import ChallengeDeps
import Submission.Lib.CliffordGauge
import Submission.Lib.CliffordGraph
import Submission.Lib.CliffordPrescribedPath
import Submission.Lib.CliffordProfile
import Submission.Lib.CliffordReturn
import Submission.Obl.Clifford__collarJetBounds
import Submission.Obl.Clifford__prescribedCollar.Directions
import Submission.Obl.Clifford__prescribedCollar.Solutions

/-!
# Bounds up to the face for the prescribed path

At a rim zero choose a single compact coefficient range for all orders.
The two row estimates on this range give the hypotheses of the weighted
estimate of o020. Compactness of the rim then chooses the tail. The
maximum principle and absorption argument of o020 apply twice, first
to the solution profiles and then to all samples.
-/

open Filter Set
open scoped ContDiff Topology
open Submission.Lib Submission.Lib.CliffordProfile Submission.Lib.CliffordPrescribedPath
open Submission.Lib.CliffordGauge (Point InBall JetBounds)
open Submission.Lib.CliffordGraph (Scalar)
open Submission.Lib.CliffordRimJets (Size)
open Submission.Lib.CliffordCollarForm (Estimate)
open Submission.Obl.Clifford__collarJetBounds
open Submission.Obl.Clifford__collarJetBounds.Collar (rim half Bounded)

set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__prescribedCollar

variable {f : Scalar} {t δ : ℝ} {H : Profile} {o : Point}

/-- A neighborhood in point and amplitude gives a single tail for
all allowed amplitudes and all points of a smaller neighborhood. -/
theorem allowed_near {Q : Point × ℝ → Prop} (h : ∀ᶠ z in 𝓝 (o,(0:ℝ)), Q z) :
    ∃ O ∈ 𝓝 o, ∀ᶠ N in atTop, ∀ p ∈ O, ∀ᶠ q in 𝓝[half] p,
      ∀ (k : ℕ) (e : ℝ), Allowed N k e → Q (q,e) := by
  rw [nhds_prod_eq] at h
  obtain ⟨U,hU,A,hA,hu⟩ := mem_prod_iff.mp h
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hA
  have hs : Tendsto (fun N : ℕ => Real.sqrt (scale N)) atTop (𝓝 0) := by
    simpa using CliffordMean.scale_limit.sqrt
  refine ⟨interior U, interior_mem_nhds.mpr hU,?_⟩
  filter_upwards [hs.eventually (gt_mem_nhds hr)] with N hN p hp
  have hq : ∀ᶠ q in 𝓝[half] p, q ∈ U :=
    mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hp)
  filter_upwards [hq] with q hq' k e he
  apply hu (a := (q,e))
  refine ⟨hq',hsub ?_⟩
  rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos he.2.2.1]
  exact he.2.2.2.1.trans_lt hN

/-- The order restriction on V depends on which equation is used. -/
def Tests (f : Scalar) (t : ℝ) (H : Profile) (δ : ℝ) (N : ℕ) (p : Point) : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ K : ℝ, ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ q in 𝓝[half] p,
    ∀ (k : ℕ) (e : ℝ), Allowed N k e → ∀ u ∈ Icc 0 e, ∀ b ∈ Icc (0:ℝ) 1,
      ∀ V : Profile, InBall H δ V → OnPath f t H (scale k) u b (H + e • V) →
      (Size (n-1) V q K → Estimate n C V q) ∧
      (Size (n+2) V q K → ∀ W : Profile, InBall H δ W →
        ¬ Detected f t H (scale k) u b (H + e • V) W → Estimate n C W q)

theorem tests (hh : Admissible H) (hr : RimLaws f t H δ) :
    ∀ᶠ N in atTop, ∀ p ∈ rim, H p = 0 → Tests f t H δ N p := by
  apply Collar.uniform_rim hh
  intro o ho hz
  obtain ⟨P,G,hP,hG,hpath⟩ := hr o ho.1 ho.2 hz
  obtain ⟨M,hM⟩ := Collar.initial_size H δ ho
  obtain ⟨Z,B,hB,hfit⟩ := fit_near hP hG M
  have hp := hM.and ((eventually_ne_nhds (Collar.section_ne ho.1)).and hP.zero.eventually_nhds)
  have hall := hfit.and (hpath.eventually_nhds.and (continuousAt_fst.eventually hp))
  obtain ⟨O,hO,htail⟩ := allowed_near hall
  refine ⟨O,hO,?_⟩
  filter_upwards [htail] with N hN p hp' _ n hn K
  obtain ⟨A,_,hA⟩ := solutionRows Z n hn K
  obtain ⟨D,_,hD⟩ := directionRows Z n K
  have hc (r : ℝ) : 1 ≤ RimWeight.constant n B r :=
    hB.trans (le_add_of_nonneg_right (by positivity))
  refine ⟨max (RimWeight.constant n B A) (RimWeight.constant n B D),
    (hc A).trans (le_max_left _ _),?_⟩
  filter_upwards [hN p hp',self_mem_nhdsWithin] with q hq hside k e he u hu b hb V hv hsol
  obtain ⟨hf,heq,hsmall,hne,hzero⟩ := hq k e he
  have hl := scale_pos he.2.1
  have hscale : scale k ∈ Icc 0 (e^2) := ⟨hl.le,he.2.2.2.2⟩
  have hpos := he.2.2.1
  have hV := CliffordJacobi.regular_near hv.1.1 hne
  obtain ⟨h₁,hcurr,hprev,hun⟩ :=
    hf hpos _ hscale u hu b hb V hV.self_of_nhds (hsmall hside V hv)
  have hbound := hun.bounds (hV.self_of_nhds.const_smul e) hl.le hside
  have ht : Tendsto (fun y : Point => (y,e)) (𝓝 q) (𝓝 (q,e)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hg := ((ht.eventually heq).filter_mono (nhdsWithin_le_nhds (s := half))).and
    self_mem_nhdsWithin
  constructor
  · intro hK
    have hrem := hA q e (scale k) u b V hside hpos hscale hu hV hK h₁ hcurr hprev
      (hg.mono fun _ hy => (hy.1 hy.2 hpos _ hscale u hu b hb V hv hsol).1)
      (by
        filter_upwards [hzero.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
          with y hy hy' using hy hy' b hb)
    exact Collar.enlarge (RimWeight.estimate hbound hV hrem) (hc A) (le_max_left _ _)
  · intro hK W hw hdet
    have hW := CliffordJacobi.regular_near hw.1.1 hne
    have hrem := hD q e (scale k) u b V hside hpos hl hu hV hK h₁ hcurr W hW
      (hg.mono fun _ hy => (hy.1 hy.2 hpos _ hscale u hu b hb V hv hsol).2 W hw hdet)
    exact Collar.enlarge (RimWeight.estimate hbound hW hrem) (hc D) (le_max_right _ _)

/-- Solution profiles to be bounded before applying the linearized estimate. -/
def paths (f : Scalar) (t : ℝ) (H : Profile) (δ : ℝ) (N : ℕ) : Set Profile :=
  {V | InBall H δ V ∧ ∃ (k : ℕ) (e : ℝ), Allowed N k e ∧
    ∃ u ∈ Icc 0 e, ∃ b ∈ Icc (0:ℝ) 1, OnPath f t H (scale k) u b (H + e • V)}

end Submission.Obl.Clifford__prescribedCollar

open Submission.Obl.Clifford__prescribedCollar

theorem Submission.Clifford.prescribedCollar : ∀ (f : Submission.Lib.CliffordGraph.Scalar) (t : ℝ) (H : Submission.Lib.CliffordProfile.Profile), Submission.Lib.CliffordGraph.SmoothOdd f → Submission.Lib.CliffordProfile.Admissible H → Submission.Lib.CliffordReturn.Transverse H → Submission.Lib.CliffordPrescribedPath.Forced f t H → ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), Submission.Lib.CliffordPrescribedPath.RimLaws f t H δ → ∀ᶠ N in Filter.atTop, (∀ a : ℝ, 0 < a → Submission.Lib.CliffordGauge.JetBounds (Submission.Lib.CliffordPrescribedPath.samples f t H δ N) a) → Submission.Lib.CliffordGauge.JetBounds (Submission.Lib.CliffordPrescribedPath.samples f t H δ N) 0 := by
  intro f t H _ hh _ _
  filter_upwards [Collar.extend hh] with δ hext hr
  filter_upwards [tests hh hr] with N htest hi
  let S := paths f t H δ N
  have hs : ∀ V ∈ S, InBall H δ V := fun _ hv => hv.1
  have hvar : ∀ V ∈ S, CliffordReturn.Variation V := fun V hv => (hs V hv).1
  have hsub : S ⊆ samples f t H δ N := by
    rintro V ⟨hv,k,e,he,u,hu,b,hb,h⟩
    exact ⟨hv,k,e,he,u,hu,b,hb,Or.inl h⟩
  have hpos : ∀ a : ℝ, 0 < a → JetBounds S a :=
    fun a ha => Collar.jetBounds_mono hsub (hi a ha)
  have hsol : JetBounds S 0 := by
    apply hext S hs hpos
    intro n hn hb p hp hz
    obtain ⟨K,hK⟩ := Collar.local_size hvar hp hb
    obtain ⟨C,hC,h⟩ := htest p hp hz n hn K
    apply Collar.small_of_estimate hvar hpos hp hC
    filter_upwards [hK,h] with q hq ht V hv
    have hkv := hq V hv
    obtain ⟨hv,k,e,he,u,hu,b,hb,hv'⟩ := hv
    exact (ht k e he u hu b hb V hv hv').1 hkv
  have hball : ∀ V ∈ samples f t H δ N, InBall H δ V := fun _ hv => hv.1
  apply hext _ hball hi
  intro n hn _ p hp hz
  obtain ⟨M,hM⟩ := Collar.size_inside hsol (n+2)
  have hhigh : Bounded S (n+2) := ⟨M,fun V hv x hx => hM V hv x hx hx.1⟩
  obtain ⟨K,hK⟩ := Collar.local_size hvar hp hhigh
  obtain ⟨C,hC,h⟩ := htest p hp hz n hn K
  apply Collar.small_of_estimate (fun V hv => (hball V hv).1) hi hp hC
  filter_upwards [hK,h] with q hq ht W hw
  obtain ⟨hw,k,e,he,u,hu,b,hb,hw'⟩ := hw
  have hrow (V : Profile) (hv : InBall H δ V)
      (hv' : OnPath f t H (scale k) u b (H + e • V)) :=
    And.intro (ht k e he u hu b hb V hv hv') (hq V ⟨hv,k,e,he,u,hu,b,hb,hv'⟩)
  rcases hw' with hW | ⟨_,V,hv,hv',hd⟩
  · obtain ⟨h₁,h₂⟩ := hrow W hw hW
    exact h₁.1 ⟨h₂.1,fun j hj => h₂.2 j (by omega)⟩
  · obtain ⟨h₁,h₂⟩ := hrow V hv hv'
    exact h₁.2 h₂ W hw hd
