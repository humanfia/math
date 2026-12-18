import Mathlib
import Submission.Lib.CliffordJets

/-! # All-order convergence of global inverses near the identity -/
open Filter Set Submission.Lib.CliffordJets
open scoped Topology ContDiff NNReal
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordImplicit

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} {l : Filter ι}

structure Vanishes (u : ℕ → E → E) : Prop where
  smooth : ∀ k, ContDiff ℝ ∞ (u k)
  small : ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x, ‖iteratedFDeriv ℝ j (u k) x‖ < ε

def shift (u : ℕ → E → E) (k : ℕ) := id + u k
def back (u : ℕ → E → E) (k : ℕ) := Function.invFun (shift u k)

structure Pair (f g : E → E) : Prop where
  invertible : ∀ x, (fderiv ℝ f x).IsInvertible
  left : Function.LeftInverse g f
  right : Function.RightInverse g f
  smooth : ContDiff ℝ ∞ g
  deriv : fderiv ℝ g = ContinuousLinearMap.inverse ∘ (fderiv ℝ f ∘ g)

theorem raise_order {g : ι → E → F} {G : E → F} {x : E} {p : ι → E} {n : ℕ}
    (hg : ∀ᶠ i in l, ContDiffAt ℝ ∞ (g i) (p i)) (hG : ContDiffAt ℝ ∞ G x)
    (hv : Tendsto (fun i => g i (p i)) l (𝓝 (G x)))
    (hd : JetTendsto n l (fun i => fderiv ℝ (g i)) (fderiv ℝ G) p x) :
    JetTendsto (n+1) l g G p x := by
  refine ⟨hg,hG,fun j hj => ?_⟩
  cases j with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
    exact ((continuousMultilinearCurryFin0 ℝ E F).symm.continuous.tendsto _).comp hv
  | succ j =>
    simp only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply]
    exact ((continuousMultilinearCurryRightEquiv' ℝ j E F).symm.continuous.tendsto _).comp
      (hd.jet _ (Nat.le_of_succ_le_succ hj))

theorem jets_congr {f g : ι → E → F} {G : E → F} {x : E} {p : ι → E} {n : ℕ}
    (h : JetTendsto n l f G p x) (he : f =ᶠ[l] g) : JetTendsto n l g G p x := by
  refine ⟨?_,h.limit,fun j hj => (h.jet j hj).congr' ?_⟩
  · filter_upwards [h.smooth,he] with i hi he using he ▸ hi
  · filter_upwards [he] with i hi using by rw [hi]

theorem uniform_of_jets {g : ℕ → E → F} {G : E → F} {S : Set E} (hs : IsCompact S)
    (j : ℕ) (h : ∀ x ∈ S, JetTendsto j (atTop ×ˢ 𝓝 x)
      (fun p : ℕ × E => g p.1) G Prod.snd x) :
    TendstoUniformlyOn (fun k => iteratedFDeriv ℝ j (g k)) (iteratedFDeriv ℝ j G) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have ha : ∀ᶠ p : ℕ × E in atTop ×ˢ 𝓝ˢ S,
      dist (iteratedFDeriv ℝ j G p.2) (iteratedFDeriv ℝ j (g p.1) p.2) < ε := by
    rw [hs.prod_nhdsSet_eq_biSup, eventually_iSup]
    intro x
    rw [eventually_iSup]
    intro hx
    have hx' := h x hx
    have h₁ := (hx'.limit.continuousAt_iteratedFDeriv (k := j) (by simp)).tendsto
    have h₂ := (h₁.comp (tendsto_snd (f := (atTop : Filter ℕ)))).dist (hx'.jet j le_rfl)
    rw [dist_self] at h₂
    exact h₂.eventually (gt_mem_nhds hε)
  exact ha.curry.mono fun k hk => hk.self_of_nhdsSet

variable {u : ℕ → E → E} {k : ι → ℕ} {p : ι → E} {x : E}

theorem Vanishes.nth (hu : Vanishes u) (hk : Tendsto k l atTop) (p : ι → E) (j : ℕ) :
    Tendsto (fun i => iteratedFDeriv ℝ j (u (k i)) (p i)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hk.eventually (hu.small j ε hε)] with i hi
  rw [dist_zero_right]
  exact hi _

theorem Vanishes.forward (hu : Vanishes u) (hk : Tendsto k l atTop) (hp : Tendsto p l (𝓝 x))
    (n : ℕ) : JetTendsto n l (shift u ∘ k) id p x := by
  have hs : ∀ i, ContDiff ℝ ∞ (shift u (k i)) := fun i => contDiff_id.add (hu.smooth _)
  refine ⟨Eventually.of_forall (fun i => (hs i).contDiffAt),contDiffAt_id,fun j _ => ?_⟩
  have ht := ((contDiff_id (𝕜 := ℝ) (E := E) (n := ∞)).continuous_iteratedFDeriv
    (m := j) (by simp)).continuousAt.tendsto.comp hp
  have he := ht.add (hu.nth hk p j)
  rw [add_zero] at he
  apply he.congr
  intro i
  exact (iteratedFDeriv_add_apply (contDiffAt_id (𝕜 := ℝ) (n := (j : WithTop ℕ∞)))
    ((hu.smooth _).of_le (by simp)).contDiffAt).symm

variable [CompleteSpace E] [Nontrivial E]

theorem Vanishes.paired (hu : Vanishes u) : ∀ᶠ k in atTop, Pair (shift u k) (back u k) := by
  have hi : (ContinuousLinearMap.id ℝ E).IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ E,rfl⟩
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp hi.eventually_nhds
  filter_upwards [hu.small 1 ε hε,hu.small 1 (1/2) (by norm_num)] with k hk hk'
  have hd := (hu.smooth k).differentiable (by simp)
  have hs : ContDiff ℝ ∞ (shift u k) := contDiff_id.add (hu.smooth _)
  have hj (x : E) : (fderiv ℝ (shift u k) x).IsInvertible := by
    apply he
    rw [shift,fderiv_add differentiableAt_id (hd x),fderiv_id,dist_self_add_left]
    simpa only [norm_iteratedFDeriv_one] using hk x
  have ha : ApproximatesLinearOn (shift u k)
      (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) univ (1/2) := by
    rw [ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith,
      ContinuousLinearEquiv.coe_refl]
    change LipschitzOnWith _ (id + u k - id) _
    rw [add_sub_cancel_left]
    apply (convex_univ (𝕜 := ℝ)).lipschitzOnWith_of_nnNorm_fderiv_le
      (𝕜 := ℝ) (fun x _ => hd x)
    intro x _
    rw [← NNReal.coe_le_coe]
    simpa only [NNReal.coe_div,NNReal.coe_ofNat,NNReal.coe_one,coe_nnNorm,
      norm_iteratedFDeriv_one] using (hk' x).le
  let e := ha.toHomeomorph _ (Or.inr (by
    rw [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl,
      ContinuousLinearMap.nnNorm_id, inv_one]
    norm_num))
  have hb : back u k = e.symm := funext fun y =>
    e.injective ((Function.invFun_eq (e.surjective y)).trans (e.apply_symm_apply y).symm)
  rw [hb]
  refine ⟨hj,e.symm_apply_apply,e.apply_symm_apply,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro y
    obtain ⟨L,hL⟩ := hj (e.symm y)
    exact e.toOpenPartialHomeomorph.contDiffAt_symm (mem_univ _)
      (f₀' := L) (hL.symm ▸ (hs.differentiable (by simp) (e.symm y)).hasFDerivAt)
      hs.contDiffAt
  · funext y
    obtain ⟨x,rfl⟩ := e.surjective y
    have h := hs.contDiffAt.hasStrictFDerivAt_fderiv (x := x) (by simp)
    obtain ⟨L,hL⟩ := hj x
    rw [← hL] at h
    have h' := h.to_local_left_inverse (g := e.symm) (Eventually.of_forall e.symm_apply_apply)
    rw [Function.comp_apply,Function.comp_apply,e.symm_apply_apply,← hL,
      ContinuousLinearMap.inverse_equiv]
    exact h'.hasFDerivAt.fderiv

theorem Vanishes.back_value (hu : Vanishes u) (hk : Tendsto k l atTop)
    (hp : Tendsto p l (𝓝 x)) :
    Tendsto (fun i => back u (k i) (p i)) l (𝓝 x) := by
  have he : Tendsto (fun i => u (k i) (back u (k i) (p i))) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hk.eventually (hu.small 0 ε hε)] with i hi
    simpa only [dist_zero_right,norm_iteratedFDeriv_zero] using hi (back u (k i) (p i))
  have ht := hp.sub he
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [hk.eventually hu.paired] with i hi
  exact sub_eq_of_eq_add (hi.right (p i)).symm

/-- Differentiate the inverse as an inverse of bounded linear maps.
This gives convergence by induction, with the previous order controlling
the inner composition. -/
theorem Vanishes.inverse_jets (hu : Vanishes u) (hk : Tendsto k l atTop)
    (hp : Tendsto p l (𝓝 x)) (n : ℕ) :
    JetTendsto n l (back u ∘ k) id p x := by
  have ha := hk.eventually hu.paired
  have hs : ∀ᶠ i in l, ContDiffAt ℝ ∞ ((back u ∘ k) i) (p i) :=
    ha.mono fun i hi => hi.smooth.contDiffAt
  have hv := hu.back_value hk hp
  induction n with
  | zero =>
    refine ⟨hs,contDiffAt_id,fun j hj => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hj
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
    exact ((continuousMultilinearCurryFin0 ℝ E E).symm.continuous.tendsto _).comp hv
  | succ n ih =>
    apply raise_order hs contDiffAt_id hv
    have hd := ((hu.forward hk hv (n+1)).differentiate).comp ih
    let inv : (E →L[ℝ] E) → (E →L[ℝ] E) := ContinuousLinearMap.inverse
    have hi : JetTendsto n l (fun _ => inv) inv
        (fun i => fderiv ℝ (shift u (k i)) (back u (k i) (p i))) (fderiv ℝ id x) := by
      apply JetTendsto.fixed hd.value
      · rw [Function.comp_apply,fderiv_id]
        exact contDiffAt_map_inverse (ContinuousLinearEquiv.refl ℝ E)
      · exact ha.mono fun i hi => (hi.invertible _).contDiffAt_map_inverse
    have he : inv ∘ (fderiv ℝ (id : E → E) ∘ id) = fderiv ℝ id := by
      ext y
      simp only [inv, Function.comp_apply, id_eq, fderiv_id,ContinuousLinearMap.inverse_id]
    have ht := hi.comp (p := p) (x := x) (f := fun i => fderiv ℝ (shift u (k i)) ∘ back u (k i))
      (g := fderiv ℝ (id : E → E) ∘ id) hd
    rw [he] at ht
    apply jets_congr ht
    exact ha.mono fun i hi => hi.deriv.symm

end Submission.Lib.CliffordImplicit
