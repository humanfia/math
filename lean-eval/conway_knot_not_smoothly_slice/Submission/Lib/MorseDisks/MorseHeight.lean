-- Adapted from: here:o011
import Submission.Lib.TraceGluing
import Submission.Lib.TransverseDisks

namespace Submission.Lib.MorseDisks

open Submission.Lib.KnotTrace LeanEval.KnotTheory MeasureTheory Filter Function Set
open scoped Topology

/-- The two partial derivatives in the coordinates of the slicing disk. -/
noncomputable def partials (h : Plane → ℝ) (p : Plane) : Plane :=
  (fderiv ℝ h p (1,0), fderiv ℝ h p (0,1))

noncomputable def covector (a : Plane) : Plane →L[ℝ] ℝ :=
  a.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + a.2 • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem covector_apply (a p : Plane) : covector a p = a.1*p.1 + a.2*p.2 := by
  simp [covector, smul_eq_mul]

private theorem covector_partials (h : Plane → ℝ) (p : Plane) :
    covector (partials h p) = fderiv ℝ h p := by
  ext <;> simp [covector, partials]

theorem partials_zero {h : Plane → ℝ} {p : Plane} :
    partials h p = 0 ↔ fderiv ℝ h p = 0 := by
  constructor
  · intro hz
    rw [← covector_partials, hz]
    simp [covector]
  · intro hz
    simp [partials, hz]

noncomputable def tilt (h : Plane → ℝ) (a p : Plane) : ℝ := h p * Real.exp (-covector a p)

private theorem tilt_smooth {h : Plane → ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) h) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : Plane × Plane => tilt h z.1 z.2) := by
  simp only [tilt, covector_apply]
  fun_prop

/-- On the positive-height locus, critical points after a multiplicative
linear tilt are a level set of the logarithmic gradient of h. -/
private noncomputable def logGradient (h : Plane → ℝ) (p : Plane) : Plane :=
  (h p)⁻¹ • partials h p

private theorem partials_smoothAt {h : Plane → ℝ} {p : Plane}
    (hs : ContDiffAt ℝ (⊤ : ℕ∞) h p) :
    ContDiffAt ℝ (⊤ : ℕ∞) (partials h) p := by
  have hd := hs.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  exact (hd.clm_apply (g := fun _ => (1,0)) contDiffAt_const).prodMk
    (hd.clm_apply (g := fun _ => (0,1)) contDiffAt_const)

private theorem logGradient_smoothAt {h : Plane → ℝ} {p : Plane}
    (hs : ContDiffAt ℝ (⊤ : ℕ∞) h p) (hp : h p ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (logGradient h) p := (hs.inv hp).smul (partials_smoothAt hs)

private theorem tilt_deriv {h : Plane → ℝ} (hs : Differentiable ℝ h) (a p : Plane) :
    fderiv ℝ (tilt h a) p = h p • (Real.exp (-covector a p) • -(covector a)) +
      Real.exp (-covector a p) • fderiv ℝ h p :=
  ((hs p).hasFDerivAt.mul ((covector a).hasFDerivAt.neg.exp)).fderiv

private theorem partials_tilt {h : Plane → ℝ} (hs : Differentiable ℝ h) (a p : Plane)
    (hp : h p ≠ 0) : partials (tilt h a) p = tilt h a p • (logGradient h p - a) := by
  ext <;> simp [partials, tilt_deriv hs, logGradient, tilt, covector_apply, smul_eq_mul] <;>
    field_simp <;> ring

/-- Select a regular value in any prescribed neighbourhood. The same-dimension
Sard estimate applies to the critical set without requiring it to be compact. -/
theorem regular_value_near {F : Plane → Plane} {s U : Set Plane} (hU : U ∈ 𝓝 (0 : Plane))
    (hF : ∀ x ∈ s, DifferentiableAt ℝ F x) :
    ∃ a ∈ U, ∀ p ∈ s, F p = a → (fderiv ℝ F p).det ≠ 0 := by
  let C := {p ∈ s | (fderiv ℝ F p).det = 0}
  have null : volume (F '' C) = 0 := addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (fun x hx => (hF x hx.1).hasFDerivAt.hasFDerivWithinAt) (fun x hx => hx.2)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hU
  have hmiss : ¬Metric.ball 0 r ⊆ F '' C := by
    intro hs
    exact (Metric.measure_ball_pos volume 0 hr).not_ge ((measure_mono hs).trans null.le)
  obtain ⟨a,ha,hnot⟩ := not_subset.mp hmiss
  exact ⟨a, hball ha, fun p hp he hz => hnot ⟨p, ⟨hp,hz⟩, he⟩⟩

/-- A height has nondegenerate critical points on the given domain. -/
def MorseOn (h : Plane → ℝ) (s : Set Plane) : Prop :=
  ∀ p ∈ s, fderiv ℝ h p = 0 → (fderiv ℝ (partials h) p).det ≠ 0

private theorem tilt_morse {h : Plane → ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) h) (a : Plane)
    (reg : ∀ p, h p ≠ 0 → logGradient h p = a → (fderiv ℝ (logGradient h) p).det ≠ 0) :
    MorseOn (tilt h a) {p | h p ≠ 0} := by
  intro p hp hcrit
  change h p ≠ 0 at hp
  have ht : tilt h a p ≠ 0 := mul_ne_zero hp (Real.exp_pos _).ne'
  have hz := partials_zero.mpr hcrit
  rw [partials_tilt (hs.differentiable (by decide)) a p hp, smul_eq_zero, or_iff_right ht] at hz
  have hga := sub_eq_zero.mp hz
  have eg : partials (tilt h a) =ᶠ[𝓝 p] fun x => tilt h a x • (logGradient h x - a) := by
    filter_upwards [hs.continuous.continuousAt.eventually_ne hp] with x hx
    exact partials_tilt (hs.differentiable (by decide)) a x hx
  have ht' := (tilt_smooth hs).comp ((contDiff_const (c := a)).prodMk contDiff_id)
  have hG := ((logGradient_smoothAt hs.contDiffAt hp).differentiableAt (by decide)).hasFDerivAt
  have d := ((ht'.differentiable (by decide) p).hasFDerivAt.smul (hG.sub_const a)).fderiv
  rw [eg.fderiv_eq, show fderiv ℝ (fun x => tilt h a x • (logGradient h x - a)) p = _ from d]
  simp only [hz, ContinuousLinearMap.smulRight_zero, add_zero]
  change LinearMap.det (tilt h a p • (fderiv ℝ (logGradient h) p).toLinearMap) ≠ 0
  rw [LinearMap.det_smul]
  exact mul_ne_zero (pow_ne_zero _ ht) (reg p hp hga)

theorem MorseOn.hessian_injective {h : Plane → ℝ} {s : Set Plane} (hm : MorseOn h s)
    (hs : ContDiff ℝ (⊤ : ℕ∞) h) {p : Plane} (hp : p ∈ s) (hc : fderiv ℝ h p = 0) :
    Injective (fderiv ℝ (fderiv ℝ h) p) := by
  let A := (ContinuousLinearMap.apply ℝ ℝ ((1,0) : Plane)).prod
    (ContinuousLinearMap.apply ℝ ℝ ((0,1) : Plane))
  have hr : Injective (fderiv ℝ (partials h) p) :=
    (LinearMap.ker_eq_bot (f := (fderiv ℝ (partials h) p).toLinearMap)).mp
      (not_not.mp (mt LinearMap.det_eq_zero_iff_ker_ne_bot.mpr (hm p hp hc)))
  have hh := (hs.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by decide)
  have der : fderiv ℝ (partials h) p = A ∘L fderiv ℝ (fderiv ℝ h) p :=
    (A.hasFDerivAt.comp p (hh p).hasFDerivAt).fderiv
  rw [der] at hr
  exact fun _ _ he => hr (congrArg A he)

theorem MorseOn.finite_critical {h : Plane → ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) h)
    {K : Set Plane} (hK : IsCompact K) (hm : MorseOn h K) :
    {p ∈ K | fderiv ℝ h p = 0}.Finite := by
  let C := {p ∈ K | fderiv ℝ h p = 0}
  have hC : IsCompact C := hK.inter_right (isClosed_eq (hs.continuous_fderiv (by decide))
    continuous_const)
  apply hC.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro p hp
  have hd := hm p hp.1 hp.2
  have hi : Injective (fderiv ℝ (partials h) p) := by
    apply (LinearMap.ker_eq_bot (f := (fderiv ℝ (partials h) p).toLinearMap)).mp
    exact not_not.mp (mt LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hd)
  obtain ⟨L, _, hL⟩ := Lib.TraceGluing.local_left_inverse (partials_smoothAt hs.contDiffAt) hi
  obtain ⟨U, hU, ho, hpU⟩ := mem_nhds_iff.mp hL
  refine ⟨U, ho, eq_singleton_iff_unique_mem.mpr ⟨⟨hpU,hp⟩, ?_⟩⟩
  rintro q ⟨hqU,hq⟩
  have e : partials h q = partials h p := (partials_zero.mpr hq.2).trans (partials_zero.mpr hp.2).symm
  exact (hU hqU).symm.trans ((congrArg L e).trans (hU hpU))

/-- Perturb only the height, preserving the spatial projection, the floor
curve, transversality, and the embedding of the whole disk. -/
theorem exists_morse_height {J : Knot} (D : TransverseSliceDisk J) :
    ∃ D' : TransverseSliceDisk J,
      (∀ p, (D'.disk p).1 = (D.disk p).1) ∧ MorseOn (fun p => (D'.disk p).2) disk2 ∧
      {p ∈ disk2 | fderiv ℝ (fun q => (D'.disk q).2) p = 0}.Finite := by
  let h (p : Plane) := (D.disk p).2
  have hs : ContDiff ℝ (⊤ : ℕ∞) h := D.smooth.snd
  let f (z : Plane × Plane) := ((D.disk z.2).1, tilt h z.1 z.2)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := (D.smooth.fst.comp contDiff_snd).prodMk (tilt_smooth hs)
  have h0 : (fun p => f (0,p)) = D.disk := by
    funext p
    simp [f, tilt, h, covector_apply]
  let U := {a : Plane | InjOn (fun x => f (a,x)) disk2 ∧
    ∀ p ∈ disk2, Injective (fderiv ℝ (fun x => f (a,x)) p)}
  have hu : U ∈ 𝓝 0 := Lib.TransverseDisks.eventually_embedded_slices
    Lib.SliceHandle.disk2_compact f (hf.of_le (by decide))
    (by rw [h0]; exact D.injOn) (by rw [h0]; exact D.immersion)
  obtain ⟨a, ha, hreg⟩ := regular_value_near (F := logGradient h) (s := {p | h p ≠ 0}) hu
    (fun p hp => (logGradient_smoothAt hs.contDiffAt hp).differentiableAt (by decide))
  have ht0 (p : Plane) : tilt h a p = 0 ↔ h p = 0 := by simp [tilt]
  have htbd (p : Plane) (hp : p ∈ circle1) : fderiv ℝ (tilt h a) p p < 0 := by
    have hp' : p ∈ disk2 := le_of_eq hp
    have hzero : h p = 0 := (D.height_zero p hp').mpr hp
    rw [tilt_deriv (hs.differentiable (by decide)), hzero, zero_smul, zero_add]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (D.transverse p hp)
  let D' : TransverseSliceDisk J := {
    disk := fun x => f (a,x)
    smooth := hf.comp (contDiff_const.prodMk contDiff_id)
    injOn := ha.1
    immersion := ha.2
    height_nonneg := fun p hp => mul_nonneg (D.height_nonneg p hp) (Real.exp_pos _).le
    height_zero := fun p hp => (ht0 p).trans (D.height_zero p hp)
    boundary := D.boundary
    transverse := htbd
  }
  have hm : MorseOn (tilt h a) disk2 := by
    intro p hp he
    by_cases hz : h p = 0
    · have hc := htbd p ((D.height_zero p hp).mp hz)
      rw [he] at hc
      exact False.elim (lt_irrefl _ hc)
    · exact tilt_morse hs a hreg p hz he
  exact ⟨D', fun _ => rfl, hm, hm.finite_critical D'.smooth.snd Lib.SliceHandle.disk2_compact⟩

end Submission.Lib.MorseDisks
