import Submission.Obl.Clifford__prescribedLocalStep.Uniform
import Submission.Obl.Clifford__continueProfile.Compact

/-! # Exclusion from the jet bounds for prescribed samples -/
open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordGraph (Scalar SmoothOdd)
open Submission.Lib.CliffordJacobi (Point Q space point_ne)
open Submission.Lib.CliffordGauge (InBall StrictBall JetBounds)
open Submission.Obl.Clifford__continueProfile
open Filter Set
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__prescribedLocalStep

variable {H V : Profile} {f : Scalar} {t : ℝ}
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {A : B → Profile} {x : B} {q : B → Point}

open Submission.Lib.CliffordPrescribedPath (residual OnPath Detected DetectsAtZero Clear Allowed samples)

namespace Tests

variable {U W Z : Profile} {l u b : ℝ}

theorem same_value (hv : Variation V) (hw : Variation W) (h : EqOn V W domain)
    {p : Point} (hp : p ∈ domain) :
    residual f t H l u b V p = residual f t H l u b W p := by
  have hD := eq_fderiv h hp (hv.1.contDiffAt (isOpen_compl_singleton.mem_nhds hp.2))
    (hw.1.contDiffAt (isOpen_compl_singleton.mem_nhds hp.2))
  have hG : gx V p = gx W p := by unfold gx; rw [hD]
  rw [Submission.Lib.CliffordPrescribedPath.residual,
    Submission.Lib.CliffordPrescribedPath.residual,residual_def,residual_def,eq_equation hv hw h hp]
  simp only [Submission.Lib.CliffordPrescribedPath.force,Q,hG]

theorem same_path (hv : Variation V) (hw : Variation W) (h : EqOn V W domain)
    (he : OnPath f t H l u b V) : OnPath f t H l u b W := by
  intro p hs hp hz
  have hm : p ∈ domain := ⟨hs,hp⟩
  exact (same_value hv hw h hm).symm.trans (he p hs hp ((h hm).trans hz))

theorem same_test (hu : Variation U) (hv : Variation V) (hw : Variation W)
    (hz : Variation Z) (h₁ : EqOn U V domain) (h₂ : EqOn W Z domain)
    (hd : Detected f t H l u b U W) : Detected f t H l u b V Z := by
  obtain ⟨γ,hγ,he,hn⟩ := hd
  have hx (s : ℝ) : EqOn (U+s • W) (V+s • Z) domain := by
    intro p hp
    simp only [Pi.add_apply,Pi.smul_apply,h₁ hp,h₂ hp]
  have hc : (fun s : ℝ => residual f t H (l+s^2) u b (U+s • W) (γ s)) =ᶠ[𝓝 0]
      (fun s : ℝ => residual f t H (l+s^2) u b (V+s • Z) (γ s)) := by
    filter_upwards [he] with s hs
    exact same_value (variation_add_smul hu hw s) (variation_add_smul hv hz s) (hx s)
      ⟨hs.1,hs.2.1⟩
  refine ⟨γ,hγ,?_,hc.deriv_eq.symm.trans_ne hn⟩
  filter_upwards [he] with s hs
  have hm : γ s ∈ domain := ⟨hs.1,hs.2.1⟩
  exact ⟨hs.1,hs.2.1,(hx s hm).symm.trans hs.2.2⟩

theorem shift_range {d e θ : ℝ} (hd : d ∈ Ioc (0:ℝ) 1) (he : 0 < e)
    (hθ : θ ∈ Icc (0:ℝ) 1) : θ*(e*d) ∈ Icc 0 e ∧ 1-θ ∈ Icc (0:ℝ) 1 := by
  have hp := mul_pos he hd.1
  refine ⟨⟨mul_nonneg hθ.1 hp.le,?_⟩,sub_nonneg.mpr hθ.2,sub_le_self _ hθ.1⟩
  exact (mul_le_of_le_one_left hp.le hθ.2).trans (mul_le_of_le_one_right he.le hd.2)

theorem rescale {e : ℝ} {N k : ℕ} (h : Allowed N k e) :
    ∃ r ∈ Icc (0:ℝ) 1, r*e^2 = scale k := by
  have hp := pow_pos h.2.2.1 2
  exact ⟨scale k/e^2,⟨(div_pos (scale_pos h.2.1) hp).le,
    (div_le_one hp).mpr h.2.2.2.2⟩,div_mul_cancel₀ _ hp.ne'⟩


theorem fix_ratio {P : ℝ × ℝ → Prop} (h : ∀ᶠ y in 𝓝 ((0:ℝ),(0:ℝ)), P y) :
    ∃ d ∈ Ioc (0:ℝ) 1, ∀ᶠ e in 𝓝[>] (0:ℝ), P (e,d) := by
  have hs := (continuous_swap.continuousAt (x := ((0:ℝ),(0:ℝ)))).tendsto.eventually h
  rw [nhds_prod_eq] at hs
  have hn := hs.curry.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
  have hd : ∀ᶠ d in 𝓝[>] (0:ℝ), d ∈ Ioc (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
      with d hd he
    exact ⟨hd,le_of_lt he⟩
  obtain ⟨d,h₁,h₂⟩ := (hd.and hn).exists
  exact ⟨d,h₁,h₂.filter_mono nhdsWithin_le_nhds⟩

end Tests

open Tests

/-- Uniform exclusion of boundary solutions and of undetected boundary
directions. Only the solution and a hypothetical obstruction need to
belong to the family with jet bounds. -/
theorem exclusion (hf : SmoothOdd f) (hh : Admissible H) (he : Forced f t H)
    (hd : DetectsAtZero f t H) (δ : ℝ) (N : ℕ)
    (hb : JetBounds (samples f t H δ N) 0) :
    ∃ d ∈ Ioc (0:ℝ) 1, ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ k : ℕ, Allowed N k e →
      ∀ θ ∈ Icc (0:ℝ) 1, ∀ V : Profile, InBall H δ V →
        OnPath f t H (scale k) (θ*(e*d)) (1-θ) (H+e • V) →
        Clear f t H δ (scale k) e (θ*(e*d)) (1-θ) V := by
  obtain ⟨B,nB,sB,cB,A,K,hA,hK,_,hball,hcover⟩ :=
    compactGraphs H δ (samples f t H δ N) (fun _ h => h.1) hb
  have ha : Smooth A := hA
  let E := K ∩ {w | ¬ StrictBall (A w)}
  have hE : IsCompact E := compact_edge ha hK
  have hm : ∀ w ∈ E, Variation (A w) ∧ Moves H (A w) := fun w hw =>
    ⟨(hball w hw.1).1,edge_moves (hball w hw.1) hw.2⟩
  have hS (V) (hV : V ∈ samples f t H δ N) : ∃ a ∈ K, EqOn (A a) V domain := by
    obtain ⟨a,ha',h⟩ := hcover _ hV
    exact ⟨a,ha',fun _ hp => (h hp.1).symm⟩
  obtain ⟨d,hδ,hsmall⟩ := fix_ratio ((uniform_exclusion hf hh he hd ha hE hm).and
    (uniform_detection hf hh he hd ha hK hE hm))
  refine ⟨d,hδ,?_⟩
  filter_upwards [hsmall] with e h k hk θ hθ V hV hsol
  obtain ⟨hu,hr⟩ := shift_range hδ hk.2.2.1 hθ
  obtain ⟨r,hR,hk'⟩ := rescale hk
  obtain ⟨a,ha',haV⟩ := hS V ⟨hV,k,e,hk,_,hu,_,hr,Or.inl hsol⟩
  have va := variation_add_smul (variation_admissible hh) (hball a ha').1 e
  have vv := variation_add_smul (variation_admissible hh) hV.1 e
  have hc := add_eq haV H e
  constructor
  · by_contra hn
    have hab : a ∈ E := ⟨ha',fun h => hn (strict_congr (hball a ha').1 hV.1 haV h)⟩
    have ex := h.1 ((r,θ),a) ⟨⟨hR,hθ⟩,hab⟩
    apply hk.2.2.1.ne'
    apply ex
    rw [hk']
    exact same_path vv va hc.symm hsol
  · intro W hW hn
    by_contra hbad
    obtain ⟨w,hw,hwW⟩ := hS W ⟨hW,k,e,hk,_,hu,_,hr,Or.inr ⟨hn,V,hV,hsol,hbad⟩⟩
    have hew : w ∈ E := ⟨hw,fun h => hn (strict_congr (hball w hw).1 hW.1 hwW h)⟩
    have hw' := h.2 ((r,θ),a,w) ⟨⟨hR,hθ⟩,ha',hew⟩
    apply hbad
    apply same_test va vv (hball w hw).1 hW.1 hc hwW
    rwa [← hk']

end Submission.Obl.Clifford__prescribedLocalStep
