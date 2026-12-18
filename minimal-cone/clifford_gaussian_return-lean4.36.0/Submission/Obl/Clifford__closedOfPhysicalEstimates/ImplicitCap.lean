import Submission.Obl.Clifford__closedOfPhysicalEstimates.Strip

/-! # Regularity of an implicit cap at a one-sided boundary -/
open Set Filter Asymptotics
open scoped ContDiff Topology NNReal
open Submission.Lib.CliffordGraph
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__closedOfPhysicalEstimates.Patch
open Cap (arc radius)

variable {c : ℝ → ℝ} {L : ℝ≥0}
def edgeMap (c : ℝ → ℝ) : ℝ → Base := fun r => (r,c r)
abbrev unit : Set ℝ := Icc 0 1

theorem implicit_d {F : Base → ℝ} {d : Base →L[ℝ] ℝ} {r : ℝ}
    (hl : LipschitzOnWith L c unit) (hr : r ∈ unit)
    (hh : HasFDerivWithinAt F d (edgeMap c '' unit) (edgeMap c r))
    (hz : ∀ t ∈ unit, F (edgeMap c t) = 0) (hd : d (0,1) ≠ 0) :
    HasDerivWithinAt c (-(d (1,0))/d (0,1)) unit r := by
  have hp : LipschitzOnWith (max 1 L) (edgeMap c) unit :=
    LipschitzWith.id.lipschitzOnWith.prodMk hl
  have ht : Tendsto (edgeMap c) (𝓝[unit] r) (𝓝[edgeMap c '' unit] (edgeMap c r)) :=
    (hp.continuousOn _ hr).tendsto_nhdsWithin (mapsTo_image _ _)
  have hb : (fun y => edgeMap c y - edgeMap c r) =O[𝓝[unit] r] fun y => y-r := by
    refine isBigO_iff.mpr ⟨↑(max 1 L),?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy using hp.norm_sub_le hy hr
  have hm := ((hasFDerivWithinAt_iff_isLittleO.mp hh).comp_tendsto ht).trans_isBigO hb
  rw [hasDerivWithinAt_iff_isLittleO]
  refine (hm.const_mul_left (-1/d (0,1))).congr' ?_ (EventuallyEq.rfl)
  filter_upwards [self_mem_nhdsWithin] with y hy
  have he : edgeMap c y - edgeMap c r =
      (y-r) • ((1,0):Base) + (c y-c r) • ((0,1):Base) := by simp [edgeMap]
  simp only [Function.comp_apply,hz y hy,hz r hr,he,map_add,map_smul,smul_eq_mul]
  field_simp
  ring

theorem implicit_smooth {F : Base → ℝ} {D : ℝ → Base →L[ℝ] ℝ}
    (hl : LipschitzOnWith L c unit)
    (hh : ∀ r ∈ unit, HasFDerivWithinAt F (D r) (edgeMap c '' unit) (edgeMap c r))
    (hz : ∀ t ∈ unit, F (edgeMap c t) = 0) (hd : ∀ r ∈ unit, D r (0,1) ≠ 0)
    (hs : ∀ n : ℕ, ContDiffOn ℝ n c unit → ContDiffOn ℝ n D unit) :
    ContDiffOn ℝ ∞ c unit := by
  have hc (r : ℝ) (hr : r ∈ unit) := implicit_d hl hr (hh r hr) hz (hd r hr)
  have hu : UniqueDiffOn ℝ unit := uniqueDiffOn_Icc zero_lt_one
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr hl.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_derivWithin hu]
    have hh' := hs n ih
    exact ⟨fun r hr => (hc r hr).differentiableWithinAt,by simp,
      (((hh'.clm_apply (contDiffOn_const (c := (1,0)))).neg).div
        (hh'.clm_apply (contDiffOn_const (c := (0,1)))) hd).congr
          (fun r hr => (hc r hr).derivWithin (hu r hr))⟩

def toBase (p : Base) := arc p.1 p.2

theorem toBase_smooth : ContDiff ℝ ∞ toBase :=
  (contDiff_fst.sub (contDiff_snd.pow 2)).prodMk contDiff_snd

theorem toBase_vertical (p : Base) : fderiv ℝ toBase p (0,1) = (-2*p.2,1) := by
  let H := fun t : ℝ => (p.1,t)
  have hh : HasDerivAt H (0,1) p.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have hd := (toBase_smooth.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt _ hh
  apply hd.unique
  have ht := hasDerivAt_id' p.2
  simpa using! ((ht.fun_pow 2).const_sub p.1).prodMk ht

theorem smooth_edge {g : Scalar} {D : Base → Base →L[ℝ] ℝ} {s : ℝ}
    (hl : LipschitzOnWith L c unit) (hc : ∀ r ∈ unit, 0 ≤ c r)
    (hh : ∀ z ∈ region c, HasFDerivWithinAt g (D z) (region c) z)
    (hs : ContDiffOn ℝ ∞ D (region c))
    (hz : ∀ r ∈ unit, s*g (arc r (c r)) = r - (c r)^2)
    (hd : ∀ r ∈ unit, 0 < s * D (arc r (c r)) (-2*c r,1) + 2*c r) :
    ContDiffOn ℝ ∞ c unit := by
  let F := fun z => s * g z - z.1
  let H := fun z => s • D z - ContinuousLinearMap.fst ℝ ℝ ℝ
  have hm : MapsTo toBase (edgeMap c '' unit) (region c) := by
    rintro _ ⟨r,hr,rfl⟩
    have he : radius (toBase (edgeMap c r)) = r := sub_add_cancel _ _
    exact ⟨he.symm ▸ hr,by rw [he]; exact (abs_of_nonneg (hc r hr)).le⟩
  have hf (z : Base) (hr : z ∈ region c) : HasFDerivWithinAt F (H z) (region c) z :=
    ((hh z hr).const_smul s).sub (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.hasFDerivWithinAt
  let E := fun r => (H (toBase (edgeMap c r))).comp (fderiv ℝ toBase (edgeMap c r))
  apply implicit_smooth (F := F ∘ toBase) (D := E) hl
  · intro r hr
    exact (hf _ (hm (mem_image_of_mem _ hr))).comp _
      (toBase_smooth.differentiable (by simp) _).hasFDerivAt.hasFDerivWithinAt hm
  · intro r hr
    exact sub_eq_zero.mpr (hz r hr)
  · intro r hr
    rw [show E r (0,1) = H (toBase (edgeMap c r)) (fderiv ℝ toBase (edgeMap c r) (0,1)) from rfl,
      toBase_vertical]
    change s * D (arc r (c r)) (-2*c r,1) - -2*c r ≠ 0
    linarith only [hd r hr]
  · intro n ih
    have he : ContDiffOn ℝ n (edgeMap c) unit := contDiffOn_id.prodMk ih
    have hm' : MapsTo (toBase ∘ edgeMap c) unit (region c) := hm.comp (mapsTo_image _ _)
    have hp : ContDiffOn ℝ n H (region c) :=
      ((contDiffOn_const (c := s)).smul (hs.of_le (by simp : (n : WithTop ℕ∞) ≤ ∞))).sub contDiffOn_const
    exact (hp.comp ((toBase_smooth.of_le (by simp : (n : WithTop ℕ∞) ≤ ∞)).comp_contDiffOn he) hm').clm_comp
      ((toBase_smooth.fderiv_right (m := n) (by simp)).comp_contDiffOn he)

end Submission.Obl.Clifford__closedOfPhysicalEstimates.Patch
