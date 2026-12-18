import Submission.Lib.CliffordDisplacement
import Submission.Obl.Clifford__stripUniformJets.Local
import Submission.Obl.Clifford__displacementPhysicalJets.Square

/-! # Implicit displacement in signed squared-length coordinates

Record the two squared block lengths, y, and time. The defining
function extends to signed lengths near a unit representative. Use
the displacement direction before adding increments to these four
coordinates, so transversality gives a smooth implicit displacement.
-/
open Filter Set
open CliffordGaussianReturn hiding chart
open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordGraph Submission.Lib.CliffordDisplacement
open Submission.Obl.Clifford__stripUniformJets (Simple Root JB)
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__displacementPhysicalJets

open Submission.Lib.CliffordStationary (mass)

def blocks (p : Point) : Inc := ![A p.1, B p.1, p.1 4, p.2]

def level (w : Base × ℝ) : Inc :=
  ![(w.1.1 - w.2) / 2, (w.1.1 + w.2) / 2, w.1.2, 1 - (w.1.1 + w.1.2^2)]

def radiusSq (v : Inc) : ℝ := v 0 + v 1 + v 2 ^ 2 + v 3

def signedProfile (g : Scalar) (v : Inc) : ℝ :=
  let r := Real.sqrt (radiusSq v)
  (v 0 - v 1) / r + r * g ((v 0 + v 1) / r^2, v 2 / r)

def linePt (o : Point) (i : Fin 5) (r : ℝ) := o + r • (axis i, (0:ℝ))

def lifted (o : Point) (i : Fin 5) (p : Inc × ℝ) : Inc :=
  blocks (linePt o i p.2) + p.1

def defining (g : Scalar) (o : Point) (i : Fin 5) : Inc × ℝ → ℝ :=
  signedProfile g ∘ lifted o i

variable {g : Scalar} {z : Base} {o : Point} {i : Fin 5}

theorem blocks_chart (hz : z ∈ domain g) : blocks (chart g z) = level (z,g z) := by
  obtain ⟨h1,h2⟩ := chart_q hz
  unfold q at h1
  unfold L at h2
  ext j
  fin_cases j
  · change A (chart g z).1 = (z.1 - g z) / 2
    linarith
  · change B (chart g z).1 = (z.1 + g z) / 2
    linarith
  · rfl
  · rfl

theorem blocks_sm : ContDiff ℝ ∞ blocks := by
  apply contDiff_pi.mpr
  intro j
  fin_cases j <;> simp [blocks, A, B] <;> fun_prop

theorem level_sm : ContDiff ℝ ∞ level := by
  apply contDiff_pi.mpr
  intro j
  fin_cases j <;> simp [level] <;> fun_prop

theorem radiusSq_blocks (p : Point) : radiusSq (blocks p) = mass p := by
  rw [mass, dot_q]
  rfl

theorem signedProfile_blocks (g : Scalar) {p : Point} (hp : 0 ≤ p.2) :
    signedProfile g (blocks p) = profile g p := by
  simp only [signedProfile, radiusSq_blocks, profile, vary, coord, rad_eq hp]
  rfl

theorem signedProfile_level (g : Scalar) (w : Base × ℝ) :
    signedProfile g (level w) = g w.1 - w.2 := by
  have hr : radiusSq (level w) = 1 := by simp [radiusSq, level]; ring
  simp only [signedProfile, hr, Real.sqrt_one, one_pow, div_one, one_mul]
  change (w.1.1 - w.2) / 2 - (w.1.1 + w.2) / 2 +
    g ((w.1.1 - w.2) / 2 + (w.1.1 + w.2) / 2, w.1.2) = _
  rw [show (w.1.1 - w.2) / 2 + (w.1.1 + w.2) / 2 = w.1.1 by ring, Prod.mk.eta]
  ring

theorem signedProfile_sm (hg : ContDiff ℝ ∞ g) {v : Inc} (hv : 0 < radiusSq v) :
    ContDiffAt ℝ ∞ (signedProfile g) v := by
  have hr : ContDiffAt ℝ ∞ (fun v => Real.sqrt (radiusSq v)) v :=
    ContDiffAt.sqrt (by unfold radiusSq; fun_prop) hv.ne'
  have hn := (Real.sqrt_pos.mpr hv).ne'
  exact ((ContDiffAt.div (by fun_prop) hr hn).add (hr.mul
    (hg.contDiffAt.comp v (ContDiffAt.prodMk
      (ContDiffAt.div (by fun_prop) (hr.pow 2) (pow_ne_zero _ hn))
      (ContDiffAt.div (by fun_prop) hr hn)))))

theorem lifted_sm (o : Point) (i : Fin 5) : ContDiff ℝ ∞ (lifted o i) := by
  unfold lifted linePt
  exact (blocks_sm.comp (contDiff_const.add (contDiff_snd.smul contDiff_const))).add contDiff_fst

theorem lifted_zero (o : Point) (i : Fin 5) : lifted o i 0 = blocks o := by
  simp [lifted, linePt]

theorem defining_sm (hg : ContDiff ℝ ∞ g) (hz : z ∈ domain g) (i : Fin 5) :
    ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ (defining g (chart g z) i) p := by
  have hc : Continuous (radiusSq ∘ lifted (chart g z) i) :=
    (show Continuous radiusSq by unfold radiusSq; fun_prop).comp (lifted_sm _ _).continuous
  have hp : 0 < (radiusSq ∘ lifted (chart g z) i) 0 := by
    rw [Function.comp_apply, lifted_zero, radiusSq_blocks, chart_mass hz]
    exact one_pos
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hp)] with p h
  exact (signedProfile_sm hg h).comp _ (lifted_sm _ _).contDiffAt

theorem defining_line (g : Scalar) (hs : 0 ≤ o.2) (i : Fin 5) (r : ℝ) :
    defining g o i (0,r) = profile g (linePt o i r) := by
  simp only [defining, Function.comp_apply, lifted, add_zero]
  apply signedProfile_blocks
  simpa [linePt] using hs

theorem defining_deriv (hg : ContDiff ℝ ∞ g) (hz : z ∈ domain g) (i : Fin 5) :
    fderiv ℝ (defining g (chart g z) i) 0 (0,1) =
      gx (profile g) (chart g z) i := by
  have h := (((defining_sm hg hz i).self_of_nhds.differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0:ℝ) (0:Inc)).prodMk (hasDerivAt_id' (0:ℝ))))
  have hl : HasDerivAt (linePt (chart g z) i) (axis i,0) 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const
      ((axis i,0) : Point)).const_add (chart g z))
  have hp : ContDiffAt ℝ ∞ (profile g) (linePt (chart g z) i 0) := by
    simpa [linePt] using profile_smooth (chart_ne hz) hg
  have h' := (hp.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ hl
  rw [show linePt (chart g z) i 0 = chart g z by simp [linePt]] at h'
  rw [show defining g (chart g z) i ∘ Prod.mk 0 = profile g ∘ linePt (chart g z) i
    from funext (defining_line g (chart_nonneg hz) i)] at h
  exact h.unique h'


variable {R M : ℝ} {U : Profile}

theorem defining_simple (hg : ContDiff ℝ ∞ g) (hz : z ∈ domain g) (hr : 0 < R)
    (h : Chart g z R M i U) : Simple (defining g (chart g z) i) 0 := by
  refine ⟨defining_sm hg hz i, ?_, ?_⟩
  · rw [defining, Function.comp_apply, lifted_zero, signedProfile_blocks g (chart_nonneg hz)]
    exact chart_zero hz
  · rw [defining_deriv hg hz]
    have he := h.transverse (chart g z) (by simp [cylinder, hr.le])
    simpa [shift, h.control.center] using he

/-- Neither spare coordinate can be the transverse one. -/
theorem spare_axes (h : Simple (defining g (chart g z) i) 0) : i ≠ 1 ∧ i ≠ 3 := by
  by_contra! he
  let F := defining g (chart g z) i
  have heven : ∀ r : ℝ, F (0,-r) = F (0,r) := by
    intro r
    apply congrArg (signedProfile g)
    have hi : i = 1 ∨ i = 3 := or_iff_not_imp_left.mpr he
    rcases hi with rfl|rfl <;> ext j <;> fin_cases j <;>
      simp [lifted, blocks, linePt, A, B, axis] <;> simp [chart]
  have hd : DifferentiableAt ℝ F (0,0) := h.sm.self_of_nhds.differentiableAt (by simp)
  have h1 : HasDerivAt (fun r => F (0,r)) (fderiv ℝ F 0 (0,1)) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const (0:ℝ) (0:Inc)).prodMk (hasDerivAt_id' (0:ℝ)))
  have h2 := h1.scomp (0:ℝ) (show HasDerivAt (fun r => -r) (-1) (0:ℝ) by
    exact (hasDerivAt_id' (0:ℝ)).neg)
  have hh : fderiv ℝ F 0 (0,1) = -fderiv ℝ F 0 (0,1) := by
    simpa [Function.comp_def, heven] using (h1.unique
      (h2.congr_of_eventuallyEq (Eventually.of_forall fun r => (heven r).symm)))
  apply h.ne
  exact eq_zero_of_neg_eq hh.symm

def spare (v : Inc) : Point := (![0, v 0, 0, v 1, v 2^2], v 3^2)

theorem spare_zero : spare 0 = 0 := by
  apply Prod.ext
  · ext j; fin_cases j <;> simp [spare]
  · simp [spare]

theorem spare_sm : ContDiff ℝ ∞ spare := by
  apply ContDiff.prodMk
  · apply contDiff_pi.mpr
    intro j
    fin_cases j <;> simp <;> fun_prop
  · fun_prop

theorem spare_blocks (h : i ≠ 1 ∧ i ≠ 3) (g : Scalar) (z : Base) (v : Inc) (r : ℝ) :
    blocks (linePt (chart g z + spare v) i r) = lifted (chart g z) i (squares v,r) := by
  have h1 : axis i 1 = 0 := by simp [axis, Ne.symm h.1]
  have h3 : axis i 3 = 0 := by simp [axis, Ne.symm h.2]
  ext j
  fin_cases j <;> simp [blocks, linePt, A, B, lifted, squares, h1, h3] <;>
    simp [chart, spare]
  ring

theorem spare_cylinder (hr : 0 < R) (o : Point) :
    ∀ᶠ v in 𝓝 0, o + spare v ∈ cylinder o R := by
  have he : ∀ᶠ v in 𝓝 0, ‖spare v‖ < R :=
    spare_sm.continuous.norm.continuousAt.eventually
      (gt_mem_nhds (by simpa [spare_zero] using hr : ‖spare 0‖ < R))
  filter_upwards [he] with v hv
  refine ⟨by simpa using (norm_fst_le (spare v)).trans hv.le,
    le_add_of_nonneg_right (sq_nonneg _), add_le_add_right ?_ _⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (spare v).2 from sq_nonneg _)]
    using (norm_snd_le (spare v)).trans hv.le


/-- The germ in signed variables with the local uniqueness property. -/
structure Branch (g : Scalar) (o : Point) (i : Fin 5) (w : Inc → ℝ) : Prop where
  simple : Simple (defining g o i) 0
  root : Root (defining g o i) 0 w
  eq : ∀ᶠ p in 𝓝 0, defining g o i p = 0 → w p.1 = p.2

theorem branch_exists (hg : ContDiff ℝ ∞ g) (hz : z ∈ domain g) (hr : 0 < R)
    (h : Chart g z R M i U) : ∃ w, Branch g (chart g z) i w := by
  have hs := defining_simple hg hz hr h
  obtain ⟨w,hw,he⟩ := hs.local_root
  exact ⟨w,hs,hw,he.mono fun _ hy hz' => (hy hz').self⟩

/-- Squaring the time increment keeps this comparison on the cylinder
even if its center has time zero. -/
theorem Branch.agree {w : Inc → ℝ} (hw : Branch g (chart g z) i w)
    (hr : 0 < R) (h : Chart g z R M i U) :
    w ∘ squares =ᶠ[𝓝 0] fun v => U (chart g z + spare v) := by
  let o := chart g z
  let P := fun v => o + spare v
  have hp : Continuous P := continuous_const.add spare_sm.continuous
  have ht : Tendsto (fun v => (squares v, U (P v))) (𝓝 0) (𝓝 0) := by
    have hc := squares_smooth.continuous.prodMk (h.control.smooth.continuous.comp hp)
    simpa only [Function.comp_def, P, spare_zero, add_zero, o, h.control.center, squares_zero]
      using! hc.tendsto (0 : Inc)
  filter_upwards [ht.eventually hw.eq, spare_cylinder hr o] with v hv hc
  apply hv
  change signedProfile g (lifted o i (squares v,U (P v))) = 0
  rw [← spare_blocks (spare_axes hw.simple) g z v (U (P v))]
  have he : linePt (P v) i (U (P v)) = shift i U (P v) := by
    apply Prod.ext <;> simp [linePt, shift]
  change signedProfile g (blocks (linePt (P v) i (U (P v)))) = 0
  rw [he, signedProfile_blocks g (show 0 ≤ (shift i U (P v)).2 from
    h.control.time.trans hc.2.1)]
  exact h.zero (P v) hc

/-! ## The equation back on the two-dimensional base -/

/-- Signed increments from o to the unit section with free value r. -/
def delta (o : Point) (x : Base × ℝ) := level x - blocks o

def relation (o : Point) (w : Inc → ℝ) := w ∘ delta o

theorem delta_sm (o : Point) : ContDiff ℝ ∞ (delta o) := level_sm.sub contDiff_const

theorem delta_center (hz : z ∈ domain g) : delta (chart g z) (z,g z) = 0 :=
  sub_eq_zero.mpr (blocks_chart hz).symm

theorem defining_delta (g : Scalar) (o : Point) (i : Fin 5) (x : Base × ℝ) :
    defining g o i (delta o x, 0) = g x.1 - x.2 := by
  simp [defining, lifted, delta, linePt, signedProfile_level]

variable {w : Inc → ℝ}

theorem Branch.relation_eq (hw : Branch g (chart g z) i w)
    (hg : ContDiff ℝ ∞ g) (hz : z ∈ domain g) :
    ∀ᶠ y in 𝓝 z, relation (chart g z) w (y,g y) = 0 := by
  have ht : Tendsto (fun y => (delta (chart g z) (y,g y), (0:ℝ))) (𝓝 z) (𝓝 0) := by
    have hc := ((delta_sm (chart g z)).continuous.comp
      (continuous_id.prodMk hg.continuous)).prodMk (continuous_const (y := (0:ℝ)))
    simpa only [Function.comp_def, id_eq, delta_center hz] using! hc.tendsto z
  filter_upwards [ht.eventually hw.eq] with y hy
  exact hy (by rw [defining_delta, sub_self])

theorem Branch.relation_sm (hw : Branch g (chart g z) i w) (hz : z ∈ domain g) :
    ∀ᶠ x in 𝓝 (z,g z), ContDiffAt ℝ ∞ (relation (chart g z) w) x := by
  have ht := (delta_sm (chart g z)).continuous.tendsto (z,g z)
  rw [delta_center hz] at ht
  filter_upwards [ht.eventually (hw.simple.near hw.root)] with x hx
  exact hx.sm.comp x (delta_sm _).contDiffAt

/-- The defining equation is affine with slope −1 in the free value
when the displacement is held fixed at zero. -/
theorem Branch.vertical (hw : Branch g (chart g z) i w)
    (hg : ContDiff ℝ ∞ g) (hz : z ∈ domain g) :
    fderiv ℝ (defining g (chart g z) i) 0
      (fderiv ℝ (delta (chart g z)) (z,g z) (0,1), 0) = -1 := by
  let F := defining g (chart g z) i
  let d := delta (chart g z)
  let p := (z,g z)
  have he : (d p, (0:ℝ)) = 0 := Prod.ext (delta_center hz) rfl
  have hf : DifferentiableAt ℝ F (d p,0) := by
    rw [he]
    exact hw.simple.sm.self_of_nhds.differentiableAt (by simp)
  have hd : DifferentiableAt ℝ d p := (delta_sm _).differentiable (by simp) _
  have h1 := hf.hasFDerivAt.comp p
    (hd.hasFDerivAt.prodMk (hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) p))
  have h2 := (((hg.differentiable (by simp) z).hasFDerivAt.comp p
    (hasFDerivAt_fst (𝕜 := ℝ))).fun_sub hasFDerivAt_snd)
  have h3 : F ∘ (fun x => (d x,(0:ℝ))) = (fun x : Base × ℝ => (g ∘ Prod.fst) x - x.2) :=
    funext (defining_delta g (chart g z) i)
  rw [h3] at h1
  have ht := DFunLike.congr_fun (h1.unique h2) ((0,1) : Base × ℝ)
  change fderiv ℝ F (d p,0) (fderiv ℝ d p (0,1), 0) = fderiv ℝ g z 0 - 1 at ht
  rw [he, map_zero, zero_sub] at ht
  exact ht

/-- The derivative used to recover the graph is the reciprocal of the
original transverse derivative. Only an upper bound on that derivative
is needed. -/
theorem Branch.relation_deriv (hw : Branch g (chart g z) i w)
    (hg : ContDiff ℝ ∞ g) (hz : z ∈ domain g) :
    fderiv ℝ (relation (chart g z) w) (z,g z) (0,1) =
      (gx (profile g) (chart g z) i)⁻¹ := by
  let F := defining g (chart g z) i
  have h0 : w 0 = 0 := hw.root.self
  have hs : ContDiffAt ℝ ∞ w 0 := hw.root.sm
  have hd : fderiv ℝ w 0 = JB.solve (fderiv ℝ F 0) := by
    have hh : (0, w 0) = (0 : Inc × ℝ) := Prod.ext rfl h0
    rw [← hh]
    exact JB.first hs (hh.symm ▸ hw.simple.sm.self_of_nhds)
      (by rw [hh]; exact hw.simple.ne) hw.root.zero
  have hdw : DifferentiableAt ℝ w (delta (chart g z) (z,g z)) := by
    rw [delta_center hz]
    exact hs.differentiableAt (by simp)
  rw [relation, fderiv_comp _ hdw ((delta_sm _).differentiable (by simp) _),
    ContinuousLinearMap.comp_apply, delta_center hz, hd]
  change -(fderiv ℝ (defining g (chart g z) i) 0 (0,1))⁻¹ *
    fderiv ℝ (defining g (chart g z) i) 0
      (fderiv ℝ (delta (chart g z)) (z,g z) (0,1), 0) = _
  rw [hw.vertical hg hz, defining_deriv hg hz, mul_neg_one, neg_neg]

end Submission.Obl.Clifford__displacementPhysicalJets
