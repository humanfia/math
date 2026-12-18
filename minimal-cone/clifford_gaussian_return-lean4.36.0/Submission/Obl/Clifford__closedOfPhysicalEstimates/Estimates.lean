import Submission.Obl.Clifford__closedOfPhysicalEstimates.Germ

/-! # Geometric compactness from interior estimates on actual graph jets -/
open Set Filter Metric
open scoped ContDiff Topology NNReal
open Submission.Lib.CliffordGraph Submission.Lib.CliffordTransport
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__closedOfPhysicalEstimates.Patch
open Cap (arc radius)
open Peak (triangle)

variable {G : ℕ → Scalar} {C : ℕ → Endpoints} {L : ℝ≥0} {M : ℕ → ℝ}
    {g : Scalar} {c : Endpoints} {P : Series} {s δ : ℝ}

theorem Data.upper (hh : Data g s c) {r : ℝ} (hr : r ∈ unit) :
    arc r (c r) ∈ domain g := by
  apply hh.inner
  have he : radius (arc r (c r)) = r := sub_add_cancel _ _
  exact ⟨he.symm ▸ hr,by rw [he]; exact (abs_of_nonneg (hh.nonneg r hr)).le⟩

theorem Data.speed (hh : Data g s c) (hd : Guard g δ) {r : ℝ} (hr : r ∈ unit) :
    δ ≤ Patch.speed g s r (c r) := by
  have hs : s*s = 1 := by rw [← sq,← sq_abs,hh.sign,one_pow]
  have he := sub_eq_zero.mp (hh.edge r hr)
  have ha : g (arc r (c r)) = s*(arc r (c r)).1 := by
    change _ = s*(r-(c r)^2)
    rw [← he,← mul_assoc,hs,one_mul]
  have hb := (hd _ (hh.upper hr)).2 s hh.sign
  rw [ha,sub_self,abs_zero,zero_add] at hb
  have hc : Patch.speed g s r (c r) = s * Submission.Lib.CliffordTransport.slope g (arc r (c r)) s := by
    unfold Patch.speed Submission.Lib.CliffordTransport.slope
    dsimp only [arc]
    linear_combination -2 * c r * hs
  rwa [← abs_of_pos (hh.outward r hr),hc,abs_mul,hh.sign,one_mul]

theorem Uniform.edge (hu : Uniform G C P) (hf : ∀ n, Frame (G n) (C n) L)
    (hc : Converging C c) (hh : ∀ n, Data (G n) s (C n))
    (hd : ∀ n, Guard (G n) δ) {r : ℝ} (hr : r ∈ unit) :
    s * val P (arc r (c r)) = r - (c r)^2 ∧
      δ ≤ s * grad P (arc r (c r)) (-2*c r,1) + 2*c r := by
  have hm (n : ℕ) := (hh n).upper hr
  have ht := hc.point hr
  have ht' : Tendsto (fun n => arc r (C n r)) atTop (𝓝 (arc r (c r))) :=
    (tendsto_const_nhds.sub (ht.pow 2)).prodMk_nhds ht
  constructor
  · exact tendsto_nhds_unique_of_eventuallyEq
      (tendsto_const_nhds.mul (hu.read hf hm ht'))
      (tendsto_const_nhds.sub (ht.pow 2))
      (Eventually.of_forall fun n => sub_eq_zero.mp ((hh n).edge r hr))
  · have h : Continuous (fun p : (Base →L[ℝ] ℝ) × ℝ => s * p.1 (-2*p.2,1) + 2*p.2) :=
      (continuous_const.mul (continuous_fst.clm_apply
        ((continuous_const.mul continuous_snd).prodMk continuous_const))).add
        (continuous_const.mul continuous_snd)
    exact ge_of_tendsto ((h.tendsto (grad P (arc r (c r)),c r)).comp
      ((hu.diff hf hm ht').prodMk_nhds ht))
      (Eventually.of_forall fun n => (hh n).speed (hd n) hr)

theorem Uniform.lip (hu : Uniform G C P) (hf : ∀ n, Frame (G n) (C n) L)
    (hb : AllBounds G M) : ∃ N : ℝ≥0, LipschitzOnWith N (val P) triangle := by
  obtain ⟨N,hN⟩ := retract_lip L
  refine ⟨(Real.toNNReal (M 1)+1)*N,LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_⟩
  rw [val,Function.comp_apply,Function.comp_apply,reading.isometry.dist_eq]
  exact le_of_tendsto (((hu 0).tendsto_at hz).dist ((hu 0).tendsto_at hw)) <|
    Eventually.of_forall fun n => lipschitzOnWith_iff_dist_le_mul.mp
      (lip_samples (hf n) (hN (hf n)) 0 (hb n 1)) _ hz _ hw

theorem Uniform.regular (hu : Uniform G C P) (hf : ∀ n, Frame (G n) (C n) L)
    (hc : Converging C c) (hh : ∀ n, Data (G n) s (C n))
    (hd : ∀ n, Guard (G n) δ) (hδ : 0 < δ) (hb : AllBounds G M) : RegularCap c := by
  have hs := hu.coherent hf hb hc (hc.subset hf)
  have hn (r : ℝ) (hr : r ∈ unit) := (hc.range hf r hr).1
  have he (r : ℝ) (hr : r ∈ unit) : arc r (c r) ∈ region c := by
    have h₁ : radius (arc r (c r)) = r := sub_add_cancel _ _
    exact ⟨h₁.symm ▸ hr,by rw [h₁]; exact (abs_of_nonneg (hn r hr)).le⟩
  refine ⟨smooth_edge (s := s) (hc.lip hf) hn hs.derivative hs.grad_smooth
    (fun r hr => (hu.edge hf hc hh hd hr).1)
    (fun r hr => hδ.trans_le (hu.edge hf hc hh hd hr).2),?_,?_⟩
  · have h₀ : (0:ℝ) ∈ unit := ⟨le_rfl,zero_le_one⟩
    have hh' : 0 ≤ 0 - (c 0)^2 := (hc.subset hf (he 0 h₀)).1
    nlinarith
  obtain ⟨N,hN⟩ := hu.lip hf hb
  refine ⟨((N:ℝ) + 1)⁻¹,by positivity,fun r hr => ?_⟩
  have hy := hc.range hf r hr
  have hw : (r,(0:ℝ)) ∈ region c := by
    simpa only [region,mem_ofPred_eq,radius,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,abs_zero]
      using And.intro hr hy.1
  have ha := hu.odd hf hc hh hw
  have hz : val P (r,0) = 0 := by
    rw [show turn (r,0) = (r,0) by simp [turn]] at ha
    linarith
  have hq : dist (arc r (c r)) (r,(0:ℝ)) ≤ c r := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    simp only [arc,sub_zero,sub_right_comm r _ r,sub_self,zero_sub,abs_neg,abs_pow,
      abs_of_nonneg hy.1]
    exact max_le (by nlinarith [hy.1,hy.2]) le_rfl
  have hb' := lipschitzOnWith_iff_dist_le_mul.mp hN _
    (hc.subset hf (he r hr)) _ (hc.subset hf hw)
  rw [Real.dist_eq,hz,sub_zero] at hb'
  have ht := hb'.trans (mul_le_mul_of_nonneg_left hq N.coe_nonneg)
  rw [← one_mul |val P (arc r (c r))|,← (hh 0).sign,← abs_mul,(hu.edge hf hc hh hd hr).1] at ht
  rw [inv_mul_le_iff₀ (by positivity)]
  nlinarith [le_abs_self (r - (c r)^2),hy.1,hy.2]

theorem Uniform.extension (hu : Uniform G C P) (hf : ∀ n, Frame (G n) (C n) L)
    (hc : Converging C c) (hh : ∀ n, Data (G n) s (C n))
    (hd : ∀ n, Guard (G n) δ) (hδ : 0 < δ) (hb : AllBounds G M) :
    ∃ g : Scalar, SmoothOdd g ∧ Tracks G g := by
  have hr := hu.regular hf hc hh hd hδ hb
  obtain ⟨b,hb',he⟩ := hr.extendOdd (hu.coherent hf hb hc (hc.subset hf))
    (fun _ => hu.odd hf hc hh)
  exact ⟨b,hb',hu.tracks hf hc hb'.1 he⟩

/-- Only an a priori estimate on physical derivatives is needed. No choice of
extensions or common neighborhood of regularity enters the hypothesis. -/
def Estimates : Prop :=
  ∀ (f : Scalar) (δ B : ℝ), SmoothOdd f → 0 < δ → ∀ j : ℕ, ∃ A : ℝ,
    ∀ (t : ℝ), t ∈ unit → ∀ (g : Scalar), SmoothOdd g → Guard g δ →
      Bounded 3 g B → Prescribed f t g →
        ∀ z ∈ domain g, ‖iteratedFDeriv ℝ j g z‖ ≤ A

theorem Estimates.upgrade (ha : Estimates) : Upgrade := by
  intro f G u t s δ B C L P hf hδ _ hh hp ht
  obtain ⟨c,hc⟩ := cap_limit hp ht
  have he (n : ℕ) := (hh n).2.2
  have hF (n : ℕ) := (he n).2.2.1
  have hD (n : ℕ) := (he n).2.2.2
  choose M hM using ha f δ B hf hδ
  have hb : AllBounds G M := fun n j =>
    hM j _ (hh n).1 _ (hD n).odd (he n).1 (he n).2.1 (hh n).2.1
  obtain ⟨k,Q,hk,hq⟩ := extraction hF hb
  obtain ⟨b,hb',he'⟩ := hq.extension (fun n => hF (k n)) (hc.reindex hk)
    (fun n => hD (k n)) (fun n => (he (k n)).1) hδ (M := M) (fun n => hb (k n))
  exact ⟨k,b,hk,hb',he'⟩

theorem Estimates.closed (he : Estimates) (a f : Scalar) (η δ : ℝ)
    (hη : 0 < η) (hδ : 0 < δ) (ha : SmoothOdd a) (hf : SmoothOdd f)
    (hd : ∀ g, Band a η g → Guard g δ) :
    IsClosed {t : ℝ | t ∈ Icc (0:ℝ) 1 ∧ ∃ g, Band a ((1-t)*η) g ∧ Prescribed f t g} :=
  Patch.closed he.upgrade a f η δ hη hδ ha hf hd

end Submission.Obl.Clifford__closedOfPhysicalEstimates.Patch
