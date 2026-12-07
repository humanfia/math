-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, SelectorSlope.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.CriticalBranch
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.SliceHessian
import Submission.Lib.FiniteMorseApproximation.Family

/-! At almost every parameter, every nondegenerate critical point with the
selected value realizes its derivative. Critical values may coincide. -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.SelectorSlope

open Set Filter MeasureTheory
open scoped Topology ContDiff
open Submission.Lib.FiniteMorseApproximation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [SecondCountableTopology V]

/-- On an ordinary transverse slice, all exceptional pairs of parameter
and critical point are isolated. Their projections therefore have measure zero. -/
theorem slice_ae (Q H : V → ℝ) (hQ : ContDiff ℝ ∞ Q) (hH : ContDiff ℝ ∞ H)
    (L : ℝ) (f : ℝ → ℝ) (hf : Monotone f) :
    ∀ᵐ t : ℝ, ∀ x : V,
      let a := Real.exp (L*(t-1))
      let F := fun v => Q v+a*H v
      fderiv ℝ F x = 0 → (fderiv ℝ (fderiv ℝ F) x).IsInvertible → f t = F x →
      HasDerivAt f (L*(a*H x)) t := by
  let a (t : ℝ) := Real.exp (L*(t-1))
  let F (t : ℝ) (v : V) := Q v+a t*H v
  let bad : Set (ℝ × V) := {p | DifferentiableAt ℝ f p.1 ∧ fderiv ℝ (F p.1) p.2 = 0 ∧
    (fderiv ℝ (fderiv ℝ (F p.1)) p.2).IsInvertible ∧ f p.1 = F p.1 p.2 ∧
    deriv f p.1 ≠ L*(a p.1*H p.2)}
  have disc : IsDiscrete bad := by
    apply IsDiscrete.of_nhdsWithin
    rintro ⟨t,x⟩ ⟨hd,hcrit,hi,he,hdiff⟩
    obtain ⟨g,hx,_,hg,hs⟩ := FinitePenaltyWindow.implicit_critical hQ hH hcrit hi
    let v (r : ℝ) := F r (g (a r))
    have hder : HasDerivAt v (L*(a t*H x)) t := FinitePenaltyWindow.log_critical_slope L t x hs
    have hne := (hd.hasDerivAt.sub hder).eventually_ne (c := (0:ℝ)) (sub_ne_zero.mpr hdiff)
    have hn : ∀ᶠ r in 𝓝 t, r ≠ t → f r ≠ v r := by
      filter_upwards [eventually_nhdsWithin_iff.mp hne] with r hr hrt
      exact sub_ne_zero.mp (hr hrt)
    have ht : Tendsto (fun p : ℝ × V => (a p.1,p.2)) (𝓝 (t,x)) (𝓝 (a t,x)) :=
      (show Continuous (fun p : ℝ × V => (a p.1,p.2)) by dsimp [a]; fun_prop).continuousAt
    rw [le_pure_iff]
    change ∀ᶠ p in 𝓝[bad] (t,x), p = (t,x)
    rw [eventually_nhdsWithin_iff]
    filter_upwards [ht hg,continuous_fst.continuousAt.preimage_mem_nhds hn] with p hp hp' hbad
    obtain ⟨_,hc,_,he',_⟩ := hbad
    have hy : g (a p.1) = p.2 := hp.mp hc
    have hv : f p.1 = v p.1 := he'.trans (congrArg (F p.1) hy.symm)
    have heq : p.1 = t := Classical.byContradiction fun h => hp' h hv
    exact Prod.ext heq (hy.symm.trans ((congrArg (fun r => g (a r)) heq).trans hx))
  have hc : bad.Countable := (IsLindelof.of_coe (s := bad)).countable_of_isDiscrete disc
  have hn := measure_eq_zero_iff_ae_notMem.mp ((hc.image Prod.fst).measure_zero volume)
  filter_upwards [hf.ae_differentiableAt,hn] with t ht hall x
  dsimp only
  intro hx hi he
  apply ht.hasDerivAt.congr_deriv
  by_contra h
  exact hall ⟨(t,x),⟨ht,hx,hi,he,h⟩,rfl⟩

variable {Q : Type*} (P : Family Q) {L C : ℝ} (iso : P.Isolated L C)

include iso in
theorem action_smooth (p : Parameter) : ContDiff ℝ ∞ (P.action L p) :=
  (iso.base_smooth p.2).add (contDiff_const.mul iso.height_smooth)

include iso in
theorem action_invariant (p : Parameter) (c : ℂ) (hc : ‖c‖ = 1) (x : P.Space) :
    P.action L p (rotate c x) = P.action L p x := by
  unfold Family.action Family.penalty
  rw [iso.base_invariant _ _ hc,iso.height_invariant _ hc]

def rotation {b c : ℕ} (z : ℂ) : State b c →L[ℝ] State b c :=
  (ContinuousLinearMap.fst ℝ _ _).prod (z • ContinuousLinearMap.snd ℝ _ _)

include iso in
theorem rotate_critical {p : Parameter} {x : P.Space} (hx : critical (P.action L p) x)
    {z : ℂ} (hz : ‖z‖ = 1) : critical (P.action L p) (rotate z x) := by
  let R := rotation (b := P.realDim) (c := P.complexDim) z⁻¹
  have hn : z ≠ 0 := fun e => by simp [e] at hz
  have hcomp : P.action L p ∘ R = P.action L p :=
    funext fun u => action_invariant P iso p z⁻¹ (by simp [hz]) u
  have hinv : R (rotate z x) = x := by
    change (x.1,z⁻¹ • z • x.2) = x
    rw [inv_smul_smul₀ hn]
  have hd : HasFDerivAt (P.action L p) (0 : P.Space →L[ℝ] ℝ) (R (rotate z x)) := by
    rw [hinv,← hx]
    exact ((action_smooth P iso p).differentiable (by simp) x).hasFDerivAt
  have hh := hd.comp (rotate z x) R.hasFDerivAt
  rw [hcomp] at hh
  exact hh.fderiv.trans (ContinuousLinearMap.zero_comp _)

private def coordIm {b c : ℕ} (j : Fin c) : State b c →L[ℝ] ℝ :=
  Complex.imCLM.comp ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ _ _))

include iso in
/-- Normalize a nonzero spinor coordinate onto the positive real axis. At
all regular parameters outside one null set the selected derivative agrees
with the confining term at each active free critical point. -/
theorem orbit_ae {V H : ℝ} {e i : ℤ} (test : P.IndexTests L V H e i)
    (q : Q) (f : ℝ → ℝ) (hf : Monotone f) :
    ∀ᵐ r : ℝ, ∀ hr : r ∈ Icc (0:ℝ) 1,
      let t : unitInterval := ⟨r,hr⟩
      t ∈ P.good → ∀ x : P.Space, P.LowCritical L V (t,P.sample q) x → x.2 ≠ 0 →
        f r = P.action L (t,P.sample q) x → HasDerivAt f (L*P.penalty L t x) r := by
  let l (j : Fin P.complexDim) := coordIm (b := P.realDim) j
  let Q₀ (j : Fin P.complexDim) (v : (l j).ker) := P.base (P.sample q) v.val
  let H₀ (j : Fin P.complexDim) (v : (l j).ker) := P.height v.val
  have hQ (j) : ContDiff ℝ ∞ (Q₀ j) := (iso.base_smooth _).comp (l j).ker.subtypeL.contDiff
  have hH (j) : ContDiff ℝ ∞ (H₀ j) := iso.height_smooth.comp (l j).ker.subtypeL.contDiff
  filter_upwards [ae_all_iff.mpr (fun j => slice_ae (Q₀ j) (H₀ j) (hQ j) (hH j) L f hf)]
    with r hh hr
  intro t hgood x hlow hfree hval
  let p : Parameter := (t,P.sample q)
  obtain ⟨j,hj⟩ : ∃ j, x.2 j ≠ 0 :=
    Classical.byContradiction fun h => hfree (funext fun j => not_not.mp (not_exists.mp h j))
  let z : ℂ := (‖x.2 j‖:ℂ)/(x.2 j)
  have hnorm : ‖z‖ = 1 := by
    rw [show z = _ from rfl,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hj)]
  let y := rotate z x
  have heq : y.2 j = (‖x.2 j‖:ℂ) := div_mul_cancel₀ _ hj
  have hev : P.action L p y = P.action L p x := action_invariant P iso p z hnorm x
  have hc : critical (P.action L p) y := rotate_critical P iso hlow.2.1 hnorm
  have hy : P.LowCritical L V p y := ⟨iso.invariant _ hnorm x hlow.1,hc,hev.trans_le hlow.2.2⟩
  have hreg := test.regular t hgood (P.sample q) (Or.inr ⟨q,rfl⟩) y hy
  have hs : l j y = 0 := by change (y.2 j).im = 0; rw [heq]; rfl
  let v : (l j).ker := ⟨y,hs⟩
  have htrans : l j (phase y) ≠ 0 := by
    change (Complex.I*y.2 j).im ≠ 0
    rw [heq,Complex.mul_im]
    simpa using (norm_ne_zero_iff.mpr hj)
  have hi := SliceHessian.hessian_slice (P.action L p) (action_smooth P iso p) (phase y) (l j) htrans v hreg
  have hd : fderiv ℝ (fun w : (l j).ker => P.action L p w.val) v = 0 := by
    have hc' : HasFDerivAt (P.action L p) (0 : P.Space →L[ℝ] ℝ) v.val :=
      hc ▸ ((action_smooth P iso p).differentiable (by simp) v.val).hasFDerivAt
    exact (hc'.comp v (l j).ker.subtypeL.hasFDerivAt).fderiv.trans (ContinuousLinearMap.zero_comp _)
  have h := hh j v hd hi (hval.trans hev.symm)
  change HasDerivAt f (L*(Real.exp (L*(r-1))*P.height x)) r
  convert h using 2
  change _ = Real.exp (L*(r-1))*P.height (rotate z x)
  rw [iso.height_invariant _ hnorm]

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.SelectorSlope
