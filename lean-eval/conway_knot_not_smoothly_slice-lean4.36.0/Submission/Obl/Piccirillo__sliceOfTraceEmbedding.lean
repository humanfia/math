import Mathlib
import ChallengeDeps
import Submission.Lib.KnotTrace
import Submission.Obl.Piccirillo__sliceOfTraceEmbedding.Core

/-! An embedded trace contains the core disk of its two-handle. At radius 3/2
the core lies at height -1/2 in the zero-handle. Straighten a compact region
below this level, then excise it to put the core in the upper half-space. -/

namespace Submission.Obl.Piccirillo__sliceOfTraceEmbedding

open LeanEval.KnotTheory Submission.Lib.KnotTrace Set Function Metric Filter
open scoped Topology ContDiff

private theorem embedded_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Set TraceSpace} {f : TraceSpace → FourSpace} {g : FourSpace → TraceSpace}
    (hf : ContDiffOn ℝ ∞ f T) (hg : ContDiffOn ℝ ∞ g (f '' T)) (hl : LeftInvOn g f T)
    {U : Set E} (hU : IsOpen U) {j : E → TraceSpace} (hj : IsChartOn U j) (hm : MapsTo j U T) :
    InjOn (f ∘ j) U ∧ ∀ x ∈ U, RegularAt (f ∘ j) x := by
  obtain ⟨js, je, ji⟩ := hj
  have jin : InjOn j U := fun x hx y hy eq =>
    congrArg Subtype.val (@je.injective ⟨x,hx⟩ ⟨y,hy⟩ eq)
  refine ⟨hl.injOn.comp jin hm, ?_⟩
  intro x hx
  have hloc := hU.mem_nhds hx
  have hfj := (hf.comp js hm).contDiffAt hloc
  have hgm := (hg.differentiableOn (by simp) _ (mem_image_of_mem f (hm hx))).hasFDerivWithinAt
  have hchain := hgm.comp_hasFDerivAt (f := f ∘ j) x (hfj.differentiableAt (by simp)).hasFDerivAt
    (by filter_upwards [hloc] with y hy; exact mem_image_of_mem f (hm hy))
  have hinv : g ∘ f ∘ j =ᶠ[𝓝 x] j := by
    filter_upwards [hloc] with y hy; exact hl (hm hy)
  have heq := hinv.fderiv_eq (𝕜 := ℝ)
  rw [hchain.fderiv] at heq
  exact ⟨hfj, Injective.of_comp (f := fderivWithin ℝ g (f '' T) (f (j x))) (by
    change Injective ((fderivWithin ℝ g (f '' T) (f (j x))).comp (fderiv ℝ (f ∘ j) x))
    rw [heq]
    exact ji x hx)⟩

private noncomputable def shift (q : FourSpace) : FourSpace := (q.1, q.2-3/2)

private theorem shift_left : LeftInverse (fun q : FourSpace => (q.1, q.2+3/2)) shift := by
  intro q
  simp [shift]

private theorem shift_regular (q : FourSpace) : RegularAt shift q := by
  apply regularAt_of_leftInverse (g := fun z : FourSpace => (z.1,z.2+3/2))
  · unfold shift
    fun_prop
  · fun_prop
  · exact Eventually.of_forall shift_left

private noncomputable def param (p : Plane) : Plane × Plane := ((3/2 : ℝ) • p,0)

private theorem param_left : LeftInverse (fun z : Plane × Plane => (2/3 : ℝ) • z.1) param := by
  intro p
  norm_num [param,smul_smul]

private theorem param_smooth : ContDiff ℝ ∞ param := by unfold param; fun_prop

private theorem param_regular (p : Plane) : RegularAt param p := by
  apply regularAt_of_leftInverse (g := fun z : Plane × Plane => (2/3 : ℝ) • z.1) param_smooth.contDiffAt
  · fun_prop
  · exact Eventually.of_forall param_left

private theorem radius_sq (p : Plane) : radius p ^ 2 = p.1^2 + p.2^2 := Real.sq_sqrt (by positivity)

private theorem param_radius (p : Plane) : radius (param p).1 = (3/2)*radius p := by
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).mp
  change radius (param p).1 ^ 2 = ((3/2)*radius p)^2
  rw [radius_sq, mul_pow, radius_sq]
  simp only [param, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem disk_subset_param : disk2 ⊆ param ⁻¹' twoHandle := by
  intro p hp
  have hle : radius p ≤ 1 := Real.sqrt_le_one.mpr hp
  refine ⟨?_,by norm_num [param,radius]⟩
  rw [param_radius]
  linarith

theorem slice_from_trace {J : Knot} {T : Set TraceSpace} (ht : IsZeroTrace J T)
    (he : EmbedsInFour T) : J.SmoothlySlice := by
  obtain ⟨tube,b,h,zf,hb,hh,hT,-,-,compat⟩ := ht
  obtain ⟨f,g,hf,hg,hl⟩ := he
  have bm : MapsTo b zeroHandle T := fun x hx => hT ▸ Or.inl (mem_image_of_mem _ hx)
  have hm : MapsTo h twoHandle T := fun x hx => hT ▸ Or.inr (mem_image_of_mem _ hx)
  have ob : IsOpen zeroHandle := isOpen_lt continuous_snd continuous_const
  have hrad : Continuous radius := by unfold radius; fun_prop
  have oh : IsOpen twoHandle := (isOpen_lt (hrad.comp continuous_fst) continuous_const).inter
    (isOpen_lt (hrad.comp continuous_snd) continuous_const)
  obtain ⟨bi,br⟩ := embedded_chart hf hg hl ob hb bm
  obtain ⟨hi,hr⟩ := embedded_chart hf hg hl oh hh hm
  have sh : MapsTo shift lowerChart zeroHandle := by
    intro q hq
    change q.2 - 3/2 < 0
    exact sub_neg.mpr hq
  have circ {p : Plane} (hp : p ∈ circle1) : radius p = 1 := by
    simp [radius,show p.1^2+p.2^2=1 from hp]
  have cd : circle1 ⊆ disk2 := fun p hp => (show p.1^2+p.2^2=1 from hp).le
  apply slice_from_core J (b := (f ∘ b) ∘ shift) (C := (f ∘ h) ∘ param)
    (k := fun p => tube (p,0)) (V := param ⁻¹' twoHandle)
    (bi.comp shift_left.injective.injOn sh) (fun q hq => (br _ (sh hq)).comp (shift_regular q))
    (oh.preimage param_smooth.continuous) disk_subset_param
    (hi.comp param_left.injective.injOn (mapsTo_preimage _ _))
    (fun p hp => (hr _ hp).comp (param_regular p))
  · intro p hp
    have hparam := disk_subset_param (cd hp)
    have heq : radius (param p).1 = 3/2 := by rw [param_radius,circ hp,mul_one]
    have hdir : (radius (param p).1)⁻¹ • (param p).1 = p := by
      rw [heq]
      norm_num [param,smul_smul]
    apply congrArg f
    symm
    apply (compat (shift (tube (p,0),1)) (by norm_num [shift,zeroHandle]) _ hparam).mpr
    exact ⟨⟨hparam,heq ▸ (by norm_num : (1:ℝ) < 3/2)⟩, by
      unfold attach shift
      rw [hdir,heq]
      norm_num [param]⟩
  · exact zf.2.2.2.1
  · intro p hp q hq eq
    have hshift : shift q ∈ zeroHandle := sh (lt_of_le_of_lt hq (by norm_num : (1:ℝ) < 3/2))
    have hparam := disk_subset_param hp
    have hbh := hl.injOn (bm hshift) (hm hparam) eq
    have hat := ((compat _ hshift _ hparam).mp hbh).2
    have hz := congrArg Prod.snd hat
    change q.2-3/2 = 1 - radius (param p).1 at hz
    rw [param_radius] at hz
    have hle : radius p ≤ 1 := Real.sqrt_le_one.mpr hp
    have hrad₁ : radius p = 1 := by linarith
    change p.1^2+p.2^2=1
    rw [← radius_sq,hrad₁,one_pow]

end Submission.Obl.Piccirillo__sliceOfTraceEmbedding

theorem Submission.Piccirillo.sliceOfTraceEmbedding : ∀ (J : LeanEval.KnotTheory.Knot) (T : Set Submission.Lib.KnotTrace.TraceSpace), Submission.Lib.KnotTrace.IsZeroTrace J T → Submission.Lib.KnotTrace.EmbedsInFour T → LeanEval.KnotTheory.Knot.SmoothlySlice J :=
  fun _ _ => Submission.Obl.Piccirillo__sliceOfTraceEmbedding.slice_from_trace
