import Submission.Lib.KirbyIsotopy

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Function Filter LeanEval.KnotTheory
open Submission.Lib.KirbyIsotopy
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A ray meets a star-shaped surface at this distance from the origin. -/
structure RayRadius (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (l u : ℝ) where
  value : E → ℝ
  cont : ContinuousOn value ({0}ᶜ : Set E)
  bounds : ∀ x ≠ 0, value x ∈ Ioo l u
  uniform_ray : ∀ (a : ℝ), 0 < a → ∀ x, value (a • x) = value x

private def radialStretch (l u : ℝ) (c d : E → ℝ) (x : E) : E :=
  (stretch l u (c x) (d x) ‖x‖ / ‖x‖) • x

private theorem radialStretch_fixed {l u : ℝ} (c d : E → ℝ) (x : E)
    (h : stretch l u (c x) (d x) ‖x‖ = ‖x‖) :
    radialStretch l u c d x = x := by
  by_cases hx : x = 0
  · simp [radialStretch,hx]
  · simp [radialStretch,h, norm_ne_zero_iff.mpr hx]

private theorem radialStretch_continuous {P : Type*} [TopologicalSpace P] {l u : ℝ}
    (hl : 0 < l) (c d : P → E → ℝ)
    (hc : ContinuousOn (uncurry c) (univ ×ˢ ({0}ᶜ : Set E)))
    (hd : ContinuousOn (uncurry d) (univ ×ˢ ({0}ᶜ : Set E)))
    (hcb : ∀ p x, x ≠ 0 → c p x ∈ Ioo l u) :
    Continuous (fun p : P × E => radialStretch l u (c p.1) (d p.1) p.2) := by
  let S : Set (P × E) := univ ×ˢ {0}ᶜ
  have ho : IsOpen S := isOpen_univ.prod isClosed_singleton.isOpen_compl
  have h : ContinuousOn (fun p : P × E => radialStretch l u (c p.1) (d p.1) p.2) S := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have cc : Continuous (fun p : S => c p.val.1 p.val.2) := hc.domRestrict
    have cd : Continuous (fun p : S => d p.val.1 p.val.2) := hd.domRestrict
    have cx : Continuous (fun p : S => p.val.2) := continuous_snd.comp continuous_subtype_val
    have cs := continuous_stretch (continuous_const (y := l)) (continuous_const (y := u))
      cc cd cx.norm (fun p _ => hcb _ _ p.2.2)
    exact (cs.div cx.norm (fun p => norm_ne_zero_iff.mpr p.2.2)).smul cx
  apply continuous_iff_continuousAt.mpr
  rintro ⟨p,x⟩
  rcases eq_or_ne x 0 with rfl | hx
  · apply continuousAt_snd.congr_of_eventuallyEq
    have ev : ∀ᶠ q : P × E in 𝓝 (p,0), ‖q.2‖ < l :=
      (continuous_snd.norm.continuousAt).eventually_lt_const (by simpa)
    filter_upwards [ev] with q hq
    by_cases hzero : q.2 = 0
    · simp [radialStretch,hzero]
    · exact radialStretch_fixed _ _ _ (stretch_below (hcb _ _ hzero).1 hq.le)
  · exact h.continuousAt (ho.mem_nhds ⟨mem_univ _, hx⟩)

private theorem radialStretch_cancel {l u : ℝ} (hl : 0 < l) (c d : RayRadius E l u) (x : E) :
    radialStretch l u d.value c.value (radialStretch l u c.value d.value x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [radialStretch]
  have hn := norm_pos_iff.mpr hx
  let R := stretch l u (c.value x) (d.value x) ‖x‖
  have hinv : stretch l u (d.value x) (c.value x) R = ‖x‖ :=
    stretch_inverse (c.bounds x hx) (d.bounds x hx) _
  have hR : 0 < R := by
    by_contra! hnR
    rw [stretch_below (d.bounds _ hx).1 (hnR.trans hl.le)] at hinv
    linarith
  let a := R/‖x‖
  have ha : 0 < a := div_pos hR hn
  have hr : ‖a • x‖ = R := by rw [norm_smul,Real.norm_of_nonneg ha.le,div_mul_cancel₀ _ hn.ne']
  change (stretch l u (d.value (a • x)) (c.value (a • x)) ‖a • x‖ / ‖a • x‖) • (a • x) = x
  rw [d.uniform_ray a ha x,c.uniform_ray a ha x,hr,hinv,smul_smul]
  simp [a, hR.ne', hn.ne']

private def rayTime (t : ℝ) := max 0 (min t 1)

private def interpolateRadius {l u : ℝ} (c d : RayRadius E l u) (t : ℝ) : RayRadius E l u where
  value x := (1-rayTime t) * c.value x + rayTime t * d.value x
  cont := (continuousOn_const.mul c.cont).add (continuousOn_const.mul d.cont)
  bounds x hx := by
    have hr : 0 ≤ rayTime t := le_max_left ..
    have hs : rayTime t ≤ 1 := max_le zero_le_one (min_le_right ..)
    exact (convex_Ioo l u) (c.bounds _ hx) (d.bounds _ hx) (sub_nonneg.mpr hs) hr (sub_add_cancel 1 (rayTime t))
  uniform_ray a ha x := by rw [c.uniform_ray _ ha,d.uniform_ray _ ha]

private def conjugateIsotopy (e : R3 ≃ₜ E) (f g : ℝ → E → E)
    (cf : Continuous (uncurry f)) (cg : Continuous (uncurry g))
    (hleft : ∀ t, LeftInverse (g t) (f t)) (hright : ∀ t, RightInverse (g t) (f t))
    (start : ∀ x, f 0 x = x) : TopAmbientIsotopy where
  H t x := e.symm (f t (e x))
  Hinv t x := e.symm (g t (e x))
  continuous := e.symm.continuous.comp (cf.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
  continuous_inv := e.symm.continuous.comp (cg.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
  inv_left t x := by rw [e.apply_symm_apply,hleft t _,e.symm_apply_apply]
  inv_right t x := by rw [e.apply_symm_apply,hright t _,e.symm_apply_apply]
  start := by funext x; rw [start,e.symm_apply_apply]; rfl

/-- Send one star-shaped surface radially onto another inside a prescribed shell.
Outside the shell and on every ray with identical radii the isotopy is stationary. -/
theorem radial_isotopy (e : R3 ≃ₜ E) {l u : ℝ} (hl : 0 < l) (c d : RayRadius E l u) :
    ∃ Φ : TopAmbientIsotopy,
      (∀ x : E, ‖x‖ = c.value x → x ≠ 0 →
        Φ.H 1 (e.symm x) = e.symm ((d.value x / ‖x‖) • x)) ∧
      ∀ t (x : E), ‖x‖ ≤ l ∨ u ≤ ‖x‖ ∨ c.value x = d.value x →
        Φ.H t (e.symm x) = e.symm x := by
  let I := interpolateRadius c d
  let f (t : ℝ) := radialStretch l u c.value (I t).value
  let g (t : ℝ) := radialStretch l u (I t).value c.value
  let S : Set (ℝ × E) := univ ×ˢ {0}ᶜ
  have cc : ContinuousOn (fun p : ℝ × E => c.value p.2) S :=
    c.cont.comp continuous_snd.continuousOn (fun _ h => h.2)
  have cd : ContinuousOn (fun p : ℝ × E => d.value p.2) S :=
    d.cont.comp continuous_snd.continuousOn (fun _ h => h.2)
  have ct : Continuous (fun p : ℝ × E => rayTime p.1) :=
    continuous_const.max (continuous_fst.min continuous_const)
  have cm : ContinuousOn (fun p : ℝ × E => (I p.1).value p.2) S := by
    change ContinuousOn (fun p : ℝ × E => (1-rayTime p.1)*c.value p.2 + rayTime p.1*d.value p.2) S
    exact (((continuousOn_const (c := (1 : ℝ))).sub ct.continuousOn).mul cc).add (ct.continuousOn.mul cd)
  have cf : Continuous (uncurry f) :=
    radialStretch_continuous (u := u) hl (fun _ : ℝ => c.value) (fun t => (I t).value) cc cm (fun _ => c.bounds)
  have cg : Continuous (uncurry g) :=
    radialStretch_continuous (u := u) hl (fun t => (I t).value) (fun _ : ℝ => c.value) cm cc (fun t => (I t).bounds)
  have h0 (x : E) : f 0 x = x := by
    have eq : (I 0).value x = c.value x := by simp [I,interpolateRadius,rayTime]
    exact radialStretch_fixed c.value (I 0).value x (by rw [eq,stretch_same])
  let Φ := conjugateIsotopy e f g cf cg
    (fun t x => radialStretch_cancel hl c (I t) x)
    (fun t x => radialStretch_cancel hl (I t) c x) h0
  have formula (t : ℝ) (x : E) : Φ.H t (e.symm x) = e.symm (f t x) := by
    change e.symm (f t (e (e.symm x))) = _
    rw [e.apply_symm_apply]
  refine ⟨Φ,?_,?_⟩
  · intro x he hx
    rw [formula]
    apply congrArg e.symm
    change (stretch l u (c.value x) ((I 1).value x) ‖x‖ / ‖x‖) • x = _
    rw [he,stretch_center (c.bounds x hx).1 (c.bounds x hx).2]
    simp [I,interpolateRadius,rayTime]
  · intro t x fix
    rw [formula]
    apply congrArg e.symm
    by_cases hx : x = 0
    · simp [f,radialStretch,hx]
    apply radialStretch_fixed
    rcases fix with h | h | h
    · exact stretch_below (c.bounds _ hx).1 h
    · exact stretch_above (c.bounds _ hx).2 h
    · have eq : (I t).value x = c.value x := by
        change (1-rayTime t) * c.value x + rayTime t * d.value x = c.value x
        rw [← h]; ring
      rw [eq,stretch_same]

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
