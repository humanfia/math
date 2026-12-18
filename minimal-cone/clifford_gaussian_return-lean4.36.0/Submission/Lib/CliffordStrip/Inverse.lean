import Submission.Lib.CliffordStrip.Chart

/-! # A uniform radius for the strip chart on compactly supported displacements -/
open Set Filter Submission.Lib.CliffordAngular.Angular
open scoped ContDiff Topology NNReal
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordStrip

def move (G U : Function2) (z : Plane) := base G z (U z)
def lifted (G U : Function2) (z : Plane) := height G z (U z)
def graph (G U : Function2) := lifted G U ∘ Function.invFun (move G U)

structure Good (G U : Function2) : Prop where
  safe : ∀ z, Safe G z (U z)
  deriv : ∀ z, (fderiv ℝ (move G U) z).IsInvertible
  close : ∀ z, ‖fderiv ℝ (move G U) z - ContinuousLinearMap.id ℝ Plane‖₊ ≤ 1/2

variable {G U : ℝ × ℝ → ℝ} {K : Set Plane}

theorem smooth_move (hg : ContDiff ℝ ∞ G) (hu : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (move G U) := by
  have hd := (smooth_base hg).comp (contDiff_id.prodMk hu)
  simp only [Function.comp_def,id_eq] at hd
  exact hd

theorem smooth_lifted (hg : ContDiff ℝ ∞ G) (hu : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (lifted G U) := by
  have hd := (smooth_height hg).comp (contDiff_id.prodMk hu)
  simp only [Function.comp_def,id_eq] at hd
  exact hd

theorem Good.equiv (hc : Good G U) (hg : ContDiff ℝ ∞ G) (hu : ContDiff ℝ ∞ U) :
    ∃ e : Plane ≃ₜ Plane, ⇑e = move G U := by
  have hd := (smooth_move hg hu).differentiable (by simp)
  have ha : ApproximatesLinearOn (move G U)
      (ContinuousLinearEquiv.refl ℝ Plane : Plane →L[ℝ] Plane) univ (1/2) := by
    rw [ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith,
      ContinuousLinearEquiv.coe_refl]
    change LipschitzOnWith _ (move G U - id) _
    apply (convex_univ (𝕜 := ℝ)).lipschitzOnWith_of_nnNorm_fderiv_le
      (𝕜 := ℝ) (fun z _ => (hd z).sub differentiableAt_id)
    intro z _
    rw [fderiv_sub (hd z) differentiableAt_id, fderiv_id]
    exact hc.close z
  exact ⟨ha.toHomeomorph _ (Or.inr (by
    rw [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl,
      ContinuousLinearMap.nnNorm_id, inv_one]
    norm_num)), rfl⟩

theorem Good.bijective (hc : Good G U) (hg : ContDiff ℝ ∞ G) (hu : ContDiff ℝ ∞ U) :
    Function.Bijective (move G U) := by
  obtain ⟨e, he⟩ := hc.equiv hg hu
  rw [← he]
  exact e.bijective

theorem Good.inverse (hc : Good G U) (hg : ContDiff ℝ ∞ G) (hu : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (Function.invFun (move G U)) := by
  obtain ⟨e, he⟩ := hc.equiv hg hu
  have hs := smooth_move hg hu
  have hi := hc.deriv
  rw [← he] at hi hs ⊢
  have hsymm : Function.invFun e = e.symm := funext fun y =>
    e.injective ((Function.invFun_eq (e.surjective y)).trans (e.apply_symm_apply y).symm)
  rw [hsymm,contDiff_iff_contDiffAt]
  intro y
  obtain ⟨L,hL⟩ := hi (e.symm y)
  exact e.toOpenPartialHomeomorph.contDiffAt_symm (mem_univ _)
    (f₀' := L) (hL.symm ▸ (hs.differentiable (by simp) (e.symm y)).hasFDerivAt)
    hs.contDiffAt

theorem Good.pulled (hc : Good G U) (hg : ContDiff ℝ ∞ G) (hu : ContDiff ℝ ∞ U)
    (z : Plane) : graph G U (move G U z) = lifted G U z := by
  rw [graph,Function.comp_apply, Function.leftInverse_invFun (hc.bijective hg hu).1 z]

theorem Good.domain (hc : Good G U) (hg : ContDiff ℝ ∞ G) (hu : ContDiff ℝ ∞ U)
    (z : Plane) : move G U z ∈ strip (graph G U) ↔ z ∈ strip G :=
  (hc.safe z).mem_iff (hc.pulled hg hu z)

theorem Good.signed (hc : Good G U) (hg : Signed G) (hu : Signed U) :
    Signed (graph G U) := by
  refine ⟨(smooth_lifted hg.smooth hu.smooth).comp (hc.inverse hg.smooth hu.smooth), ?_⟩
  suffices ∀ y, graph G U (mirror y) = -graph G U y from fun r t => this (r,t)
  intro y
  obtain ⟨z,rfl⟩ := (hc.bijective hg.smooth hu.smooth).2 y
  have hb := hg.symmetry z (U z)
  have he : U (mirror z) = -U z := hu.odd _ _
  rw [← he] at hb
  rw [show mirror (move G U z) = move G U (mirror z) from hb.1.symm,
    hc.pulled hg.smooth hu.smooth, hc.pulled hg.smooth hu.smooth]
  exact hb.2

theorem safe_near (hg : ContDiff ℝ ∞ G) (z : Plane) :
    ∀ᶠ p : Plane × ℝ in 𝓝 (z,0), Safe G p.1 p.2 := by
  have hd := dr_smooth hg
  have ht := dt_smooth hg
  have h₁ : Continuous (fun p : Plane × ℝ => cap G p.1 p.2) := by
    delta cap axialDir
    fun_prop
  have h₂ : Continuous (fun p : Plane × ℝ => factor G p.1 p.2) := by
    delta factor angular axialDir h
    dsimp only
    fun_prop
  have h₃ : Continuous (fun p : Plane × ℝ => factor G p.1 p.2 + (h p.1 - G p.1)*p.2) :=
    h₂.add (by delta h; fun_prop)
  have h₄ : Continuous (fun p : Plane × ℝ => factor G p.1 p.2 - (h p.1 + G p.1)*p.2) :=
    h₂.sub (by delta h; fun_prop)
  have hs := safe_zero G z
  have ha := (isOpen_lt (continuous_const (y := (0:ℝ))) h₁).mem_nhds (x := (z,0)) hs.1
  have hb := (isOpen_lt (continuous_const (y := (0:ℝ))) h₃).mem_nhds (x := (z,0)) hs.2.1
  have hc := (isOpen_lt (continuous_const (y := (0:ℝ))) h₄).mem_nhds (x := (z,0)) hs.2.2
  filter_upwards [ha,hb,hc] with p a b c
  exact ⟨a,b,c⟩

abbrev First := ℝ × (Plane →L[ℝ] ℝ)
def jac (G : Function2) (w : First) (z : Plane) :=
  (fderiv ℝ (fun p : Plane × ℝ => base G p.1 p.2) (z,w.1)).comp
    ((ContinuousLinearMap.id ℝ Plane).prod w.2)

theorem jac_eq (hg : ContDiff ℝ ∞ G) (hu : ContDiff ℝ ∞ U) (z : Plane) :
    jac G (U z, fderiv ℝ U z) z = fderiv ℝ (move G U) z := by
  have hd := ((smooth_base hg).differentiable (by simp) (z,U z)).hasFDerivAt
  have ha := (hasFDerivAt_id z).prodMk (hu.differentiable (by simp) z).hasFDerivAt
  have hb := hd.comp (f := fun x => (id x, U x)) z ha
  simp only [Function.comp_def,id_eq] at hb
  exact hb.fderiv.symm

theorem jac_zero (hg : ContDiff ℝ ∞ G) (z : Plane) :
    jac G 0 z = ContinuousLinearMap.id ℝ Plane := by
  have he := jac_eq hg (contDiff_const (c := (0:ℝ))) z
  rw [show move G (fun _ => 0) = id from funext (base_zero G), fderiv_id, fderiv_fun_const] at he
  exact he

theorem jac_continuous (hg : ContDiff ℝ ∞ G) :
    Continuous (fun p : First × Plane => jac G p.1 p.2) := by
  have ha : Continuous (fun p : First × Plane =>
      (ContinuousLinearMap.id ℝ Plane).prod p.1.2) := by
    have he (L : Plane →L[ℝ] ℝ) : (ContinuousLinearMap.id ℝ Plane).prod L =
        ContinuousLinearMap.inl ℝ Plane ℝ + (ContinuousLinearMap.inr ℝ Plane ℝ).comp L := by
      ext <;> simp
    simp only [he]
    exact continuous_const.add (continuous_const.clm_comp (continuous_snd.comp continuous_fst))
  exact (((smooth_base hg).continuous_fderiv (by simp)).comp
    (continuous_snd.prodMk (continuous_fst.comp continuous_fst))).clm_comp ha

theorem good_radius (hg : ContDiff ℝ ∞ G) (hk : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U : Function2, ContDiff ℝ ∞ U → (∀ z ∉ K, U z = 0) →
      (∀ z ∈ K, ‖(U z, fderiv ℝ U z)‖ < δ) → Good G U := by
  let P (w : First) (z : Plane) := Safe G z w.1 ∧ (jac G w z).IsInvertible ∧
    ‖jac G w z - ContinuousLinearMap.id ℝ Plane‖₊ ≤ 1/2
  have hp : ∀ᶠ w in 𝓝 (0:First), ∀ z ∈ K, P w z := by
    apply hk.eventually_forall_of_forall_eventually
    intro z _
    have hj := (jac_continuous hg).continuousAt (x := ((0:First),z))
    have hi : (jac G 0 z).IsInvertible := by
      rw [jac_zero hg]
      exact ⟨ContinuousLinearEquiv.refl ℝ Plane,rfl⟩
    have ht : Tendsto (fun p : First × Plane => (p.2,p.1.1)) (𝓝 (0,z)) (𝓝 (z,0)) :=
      (continuous_snd.prodMk (continuous_fst.comp continuous_fst)).continuousAt
    have hn : ‖jac G 0 z - ContinuousLinearMap.id ℝ Plane‖₊ < 1/2 := by
      rw [jac_zero hg,sub_self]; norm_num
    filter_upwards [ht.eventually (safe_near hg z), hj.eventually hi.eventually_nhds,
      (hj.sub continuousAt_const).nnNorm.eventually (gt_mem_nhds hn)] with p ha hb hc
    exact ⟨ha,hb,le_of_lt hc⟩
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp hp
  refine ⟨δ,hδ,fun U hu off small => ?_⟩
  have he (z : Plane) : P (U z, fderiv ℝ U z) z := by
    by_cases hz : z ∈ K
    · exact hd (by rw [dist_zero_right]; exact small z hz) z hz
    have hzero : U =ᶠ[𝓝 z] fun _ => 0 :=
      (hk.isClosed.isOpen_compl.eventually_mem hz).mono fun y hy => off y hy
    rw [hzero.eq_of_nhds, hzero.fderiv_eq, fderiv_fun_const]
    change P 0 z
    dsimp only [P]
    rw [jac_zero hg, sub_self]
    exact ⟨safe_zero _ _, ⟨ContinuousLinearEquiv.refl ℝ Plane,rfl⟩, by simp⟩
  refine ⟨fun z => (he z).1, fun z => ?_, fun z => ?_⟩
  · rw [← jac_eq hg hu]; exact (he z).2.1
  · rw [← jac_eq hg hu]; exact (he z).2.2

end Submission.Lib.CliffordStrip
