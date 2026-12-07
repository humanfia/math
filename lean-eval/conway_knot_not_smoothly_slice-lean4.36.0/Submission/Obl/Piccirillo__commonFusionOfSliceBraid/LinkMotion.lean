-- Adapted from o030/x0078, LinkMotion.lean at 21b395e.
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.RelativeMotion
import Submission.Lib.BandedUnlink
import Submission.Lib.RibbonBoundary

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid

open LeanEval.KnotTheory Function Set Filter
open Submission.Lib.RibbonBoundary Submission.Lib.PolygonRounding
open Submission.Lib.BandedUnlink (LinkMotion)
open scoped Topology unitInterval

variable {ι : Type*} [Finite ι]

/-- One ambient motion for each component that fixes all other original and final
components can be composed into a single motion of the labeled family. -/
private theorem assemble_components {u v : ι → ℝ → R3}
    (lift : ∀ i, ∃ H : TopAmbientIsotopy, (∀ t, H.H 1 (u i t) = v i t) ∧
      ∀ j, j ≠ i → ∀ t, H.H 1 (u j t) = u j t ∧ H.H 1 (v j t) = v j t) :
    ∃ H : TopAmbientIsotopy, ∀ i t, H.H 1 (u i t) = v i t := by
  classical
  let := Fintype.ofFinite ι
  have step (s : Finset ι) : ∃ H : TopAmbientIsotopy, ∀ i t, H.H 1 (u i t) = if i ∈ s then v i t else u i t := by
    induction s using Finset.induction_on with
    | empty => exact ⟨identityIsotopy, fun _ _ => by simp; rfl⟩
    | @insert i s hi ih =>
      obtain ⟨F,hF⟩ := ih
      obtain ⟨G,hG,fix⟩ := lift i
      refine ⟨composeIsotopies F G,fun j t => ?_⟩
      change G.H 1 (F.H 1 _) = _
      rw [hF]
      by_cases eq : j = i
      · subst j
        simpa [hi] using hG t
      · by_cases hj : j ∈ s
        · simpa [hj,eq] using (fix j eq t).2
        · simpa [hj,eq] using (fix j eq t).1
  obtain ⟨H,hH⟩ := step Finset.univ
  exact ⟨H,fun i t => by simpa using hH i t⟩

omit [Finite ι] in
private theorem eventually_inside {A : Type*} [TopologicalSpace A] (J : A → Knot) (a : A)
    (h : Continuous (fun p : A × ℝ => (J p.1).curve p.2)) {V : Set R3} (hV : IsOpen V)
    (ha : range (J a).curve ⊆ V) : ∀ᶠ b in 𝓝 a, range (J b).curve ⊆ V := by
  obtain ⟨O,W,hO,_,hAO,hW,hOW⟩ := generalized_tube_lemma (isCompact_singleton (x := a))
    (isCompact_Icc (a := (0:ℝ)) (b := 2*Real.pi)) (hV.preimage h) (by
      rintro ⟨_,x⟩ ⟨rfl,_⟩
      exact ha (mem_range_self x))
  filter_upwards [hO.mem_nhds (hAO rfl)] with b hb _ hx
  rw [← Periodic.image_Icc (show Periodic (J b).curve (2*Real.pi) from (J b).periodic)
    (by positivity) 0,zero_add] at hx
  obtain ⟨s,hs,rfl⟩ := hx
  exact @hOW (b,s) ⟨hb,hW hs⟩

/-- The endpoints of a connected C¹-continuous family of disjoint labeled knots
are carried to each other with their given parametrizations by one ambient isotopy. -/
theorem ambient_motion_of_link_family {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    (J : A → ι → Knot) (sep : ∀ a, Pairwise fun i j => Disjoint (range (J a i).curve) (range (J a j).curve))
    (hc : ∀ i, Continuous (fun p : A × ℝ => (J p.1 i).curve p.2))
    (hd : ∀ i, Continuous (fun p : A × ℝ => deriv (J p.1 i).curve p.2)) (a b : A) :
    ∃ H : TopAmbientIsotopy, ∀ i t, H.H 1 ((J a i).curve t) = (J b i).curve t := by
  classical
  let P (a b : A) := ∃ H : TopAmbientIsotopy, ∀ i t, H.H 1 ((J a i).curve t) = (J b i).curve t
  have near (a : A) : ∀ᶠ b in 𝓝 a, P a b := by
    let K (i : ι) := range (J a i).curve
    have closed (i : ι) : IsClosed (K i) := by
      change IsClosed (range _)
      rw [← Periodic.image_Icc (show Periodic (J a i).curve (2*Real.pi) from (J a i).periodic)
        (by positivity) 0]
      exact (isCompact_Icc.image (J a i).smooth.continuous).isClosed
    suffices ∀ i : ι, ∀ᶠ b in 𝓝 a, ∃ H : TopAmbientIsotopy,
        (∀ t, H.H 1 ((J a i).curve t) = (J b i).curve t) ∧ ∀ j, j ≠ i → ∀ t,
        H.H 1 ((J a j).curve t) = (J a j).curve t ∧ H.H 1 ((J b j).curve t) = (J b j).curve t from
      (eventually_all.mpr this).mono fun _ => assemble_components
    intro i
    let other := ⋃ j : {j : ι // j ≠ i}, K j.val
    have hCl : IsClosed other := isClosed_iUnion_of_finite (fun j => closed j.val)
    have hDis : Disjoint (K i) other := disjoint_iUnion_right.mpr fun j => sep a j.property.symm
    obtain ⟨U,V,hU,hV,hKU,hKV,hUV⟩ := normal_separation (closed i) hCl hDis
    have orig (j : {j : ι // j ≠ i}) : K j.val ⊆ V := (subset_iUnion (fun j : {j : ι // j ≠ i} => K j.val) j).trans hKV
    have later (j : {j : ι // j ≠ i}) := eventually_inside (fun z => J z j.val) a (hc j.val) hV (orig j)
    have rel := relative_motion_near_family (fun z => J z i) Uᶜ hU.isClosed_compl (hc i) (hd i) a
      (disjoint_compl_right_iff_subset.mpr hKU)
    filter_upwards [eventually_all.mpr later,rel] with b hB hR
    obtain ⟨H,hFix,hH⟩ := hR
    refine ⟨H,hH,fun j hj t => ?_⟩
    have fix {z : R3} (hz : z ∈ V) : H.H 1 z = z :=
      hFix 1 (fun hu => disjoint_left.mp hUV hu hz)
    exact ⟨fix (orig ⟨j,hj⟩ (mem_range_self t)),fix (hB ⟨j,hj⟩ (mem_range_self t))⟩
  have sym {v w : A} : P v w → P w v := by
    rintro ⟨H,hH⟩
    exact ⟨inverseIsotopy H,fun i t => by change H.Hinv 1 _ = _; rw [← hH,H.inv_left]⟩
  apply PreconnectedSpace.induction₂' P (fun v => (near v).mono (fun _ hv => ⟨hv,sym hv⟩)) _ a b
  refine ⟨fun _ _ _ ⟨H,hH⟩ ⟨G,hG⟩ => ⟨composeIsotopies H G,fun i t => ?_⟩⟩
  exact (congrArg (G.H 1) (hH i t)).trans (hG i t)

private noncomputable abbrev period : ℝ := 2*Real.pi
private theorem period_positive : 0 < period := by unfold period; positivity

private theorem scaled_deriv {f : ℝ → R3} (hf : Differentiable ℝ f) (t : ℝ) :
    deriv (fun s => f (s / period)) t = (1/period) • deriv f (t/period) :=
  ((hf _).hasDerivAt.scomp t ((hasDerivAt_id t).div_const period)).deriv

private noncomputable def normalizedKnot (f : ℝ → R3) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hp : Periodic f 1) (hi : InjOn f (Ico 0 1)) (hd : ∀ t, deriv f t ≠ 0) : Knot where
  curve t := f (t/period)
  smooth := hf.comp (contDiff_id.div_const period)
  periodic t := by rw [add_div,div_self period_positive.ne',hp]
  injOn := fun _ hx _ hy h => (div_left_inj₀ period_positive.ne').mp (hi
    ⟨div_nonneg hx.1 period_positive.le,(div_lt_one period_positive).mpr hx.2⟩
    ⟨div_nonneg hy.1 period_positive.le,(div_lt_one period_positive).mpr hy.2⟩ h)
  immersion t := by rw [scaled_deriv (hf.differentiable (by decide)) t]; exact smul_ne_zero (one_div_ne_zero period_positive.ne') (hd _)

/-- Extend the smooth movie of a finite link to an ambient motion, preserving
every label and the exact period-one boundary parameter. -/
theorem ambient_of_linkMotion {u v : ι → ℝ → R3} (h : LinkMotion u v) :
    ∃ H : TopAmbientIsotopy, ∀ i t, H.H 1 (u i t) = v i t := by
  obtain ⟨F,h0,h1,smooth,regular⟩ := h
  have hs (s : ℝ) (i : ι) : ContDiff ℝ (⊤ : ℕ∞) (F s i) := (smooth i).comp (contDiff_const.prodMk contDiff_id)
  let J (s : unitInterval) (i : ι) := normalizedKnot (F s i) (hs s i)
    ((regular s s.2).1 i).1 ((regular s s.2).1 i).2.1 ((regular s s.2).1 i).2.2
  have val (s : unitInterval) (i : ι) : (J s i).curve = fun t => F s i (t/period) := rfl
  have sep (s : unitInterval) : Pairwise fun i j => Disjoint (range (J s i).curve) (range (J s j).curve) := by
    intro i j hne
    have sub (k : ι) : range (J s k).curve ⊆ range (F s k) := fun _ ⟨t,e⟩ => ⟨t/period,e⟩
    exact ((regular s s.2).2 hne).mono (sub i) (sub j)
  have arg : Continuous (fun p : unitInterval × ℝ => (p.1.val,p.2/period)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_snd.div_const _)
  have dc (i : ι) (s t : ℝ) : deriv (F s i) t =
      fderiv ℝ (fun p : ℝ × ℝ => F p.1 i p.2) (s,t) (0,1) :=
    (((smooth i).differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))).deriv
  have deriv_cont (i : ι) : Continuous (fun p : unitInterval × ℝ => deriv (J p.1 i).curve p.2) := by
    simp_rw [val, scaled_deriv ((hs _ _).differentiable (by decide)),dc]
    exact ((((smooth i).continuous_fderiv (by decide)).comp arg).clm_apply
      (continuous_const (y := ((0,1) : ℝ × ℝ)))).const_smul (1/period)
  obtain ⟨H,hH⟩ := ambient_motion_of_link_family J sep (fun i => (smooth i).continuous.comp arg) deriv_cont 0 1
  refine ⟨H,fun i t => ?_⟩
  have e := hH i (t*period)
  change H.H 1 (F 0 i (t*period/period)) = F 1 i (t*period/period) at e
  simpa only [mul_div_cancel_right₀ _ period_positive.ne',h0,h1] using e

theorem linkIsotopic_of_linkMotion {u v : ι → ℝ → R3} (h : LinkMotion u v) : LinkIsotopic u v := by
  obtain ⟨H,hH⟩ := ambient_of_linkMotion h
  have carry (i : ι) : Submission.Lib.OrientedBraidClosure.Carries (H.H 1) (u i) (v i) :=
    ⟨OrderIso.refl ℝ,fun _ => rfl,hH i⟩
  exact ⟨H,fun i => ⟨i,carry i⟩,fun i => ⟨i,carry i⟩⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid
