import Submission.Obl.Clifford__gaussianProfile.High
import Submission.Obl.Clifford__displacementSpatialBounds.Displacement

/-! # Displacement jets from a single scale of slope control -/
open Set Filter Metric CliffordGaussianReturn
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordElliptic Submission.Lib.CliffordGraph
open Submission.Lib.CliffordDisplacement (cylinder shift)
open Submission.Obl.Clifford__displacementSpatialBounds.Flow
open Submission.Obl.Clifford__displacementMixedBounds.Parabolic (dx dx_cut)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Regularity

structure SmallChart (R B ε : ℝ) (o : Point) (U : Profile) : Prop where
  value : ∀ p ∈ cylinder o R, ‖U p‖ ≤ B
  first : ∀ p ∈ cylinder o R, ‖fderiv ℝ U p‖ ≤ B
  osc : ∀ p ∈ cylinder o R, ∀ w ∈ cylinder o R,
    ‖fderiv ℝ U p - fderiv ℝ U w‖ ≤ ε

namespace Sheet

abbrev Params := Point × X × ℝ
abbrev Arg := Input X Params

variable {R M B ε : ℝ} {f : Scalar}

def formatArg (a : Arg) : Data :=
  ((a.1.1.1,a.1.1.2.1,a.1.1.2.2,a.1.2),a.2)

def group (p : Fixed) : Params × ℝ := ((p.1,p.2.1,p.2.2.1),p.2.2.2)

def paramsSet : Set Fixed :=
  closedBall 0 5 ×ˢ closedBall 0 1 ×ˢ Icc (-1) 1 ×ˢ Icc 0 1

def region (B : ℝ) : Set Arg :=
  ((group '' paramsSet) ×ˢ closedBall 0 1 ×ˢ closedBall 0 B) ∩
    {p | 1/2 ≤ rad (shifted (formatArg p))}

theorem fmt : ContDiff ℝ ∞ formatArg := by unfold formatArg; fun_prop

theorem compact (B : ℝ) : IsCompact (region B) := by
  have hg : Continuous group := by unfold group; fun_prop
  have hr : Continuous rad := by
    have hm := continuous_iff_continuousAt.mpr
      fun x => (Submission.Lib.CliffordStationary.mass_smooth x).continuousAt
    exact ((hm.pow 2).add ((expNegInvGlue.contDiff (n := ⊤)).continuous.comp continuous_snd.neg)).sqrt.sqrt
  have hp : IsCompact paramsSet := (isCompact_closedBall ..).prod
    ((isCompact_closedBall ..).prod (isCompact_Icc.prod isCompact_Icc))
  exact ((hp.image hg).prod
    ((isCompact_closedBall ..).prod (isCompact_closedBall ..))).inter_right
    (isClosed_le continuous_const (hr.comp (shifted_sm.comp fmt).continuous))

theorem smooth (hf : SmoothOdd f) (a : Arg) (h : a ∈ region B) :
    ∀ᶠ y in 𝓝 a, ContDiffAt ℝ ∞
      (Submission.Obl.Clifford__displacementSpatialBounds.Flow.matrix ∘ formatArg) y ∧
      ContDiffAt ℝ ∞ (force f ∘ formatArg) y := by
  have hs : shifted (formatArg a) ≠ 0 := by
    intro he
    have hl : 1/2 ≤ rad (shifted (formatArg a)) := h.2
    rw [he,rad_eq le_rfl] at hl
    norm_num [Submission.Lib.CliffordStationary.mass,dot] at hl
  filter_upwards [(shifted_sm.comp fmt).continuous.continuousAt.eventually
    (isOpen_compl_singleton.mem_nhds hs)] with y hy
  exact ⟨((metric_smooth.comp vector_sm).comp fmt).contDiffAt,
    (force_sm hf hy).comp _ fmt.contDiffAt⟩

def model (hf : SmoothOdd f) (B : ℝ) : Model X Params where
  K := region B
  a := Submission.Obl.Clifford__displacementSpatialBounds.Flow.matrix ∘ formatArg
  g := force f ∘ formatArg
  compact := compact B
  sm := fun a ha => (smooth hf a ha).self_of_nhds
  pos := fun _ _ => metric_ell _

def params (d : Row f R M) : Params := (d.o,axis d.i,d.c)

theorem cut_D (d : Row f R M) (p : Point) :
    fderiv ℝ (cut (recenter d) p.2) p.1 =
    (fderiv ℝ d.U (p + d.o)).comp (ContinuousLinearMap.inl ℝ X ℝ) := by
  rw [show fderiv ℝ (cut (recenter d) p.2) p.1 = dx recenter d p from
    (dx_cut d p (recenter_sm d).contDiffAt).symm, dx]
  unfold recenter
  rw [fderiv_comp_add_right]

theorem spatial_bound (L : Point →L[ℝ] ℝ) :
    ‖L.comp (ContinuousLinearMap.inl ℝ X ℝ)‖ ≤ ‖L‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  simpa [Prod.norm_def] using L.le_opNorm (x,(0:ℝ))

theorem solution (d : Row f R M) (hf : SmoothOdd f) (hR : 0 < R) (hr : R ≤ 1)
    (h : SmallChart R B ε d.o d.U) : Solves (model hf B) R (params d) (recenter d) := by
  refine ⟨recenter_sm d,?_,?_⟩
  · rintro ⟨x,s⟩ ⟨hx,hs⟩
    have hp := mem_cylinder d.o hx hs
    let j : Section f R M 1 := (d,⟨s,hs.1,hs.2.trans hr⟩)
    refine ⟨⟨⟨fixed j,⟨mem_closedBall_zero_iff.mpr ((d.center_bound hR).trans (by norm_num)),
      mem_closedBall_zero_iff.mpr (by change ‖axis d.i‖ ≤ (1:ℝ); simp [axis,Pi.norm_single]),
      abs_le.mp d.small,j.2.property⟩,rfl⟩,closedBall_subset_closedBall hr hx,?_⟩,
      (d.ok.annulus _ hp).1⟩
    rw [mem_closedBall_zero_iff]
    change ‖oneJet (cut (recenter d) s) x‖ ≤ B
    rw [oneJet,Prod.norm_def,max_le_iff]
    refine ⟨h.value _ hp,?_⟩
    rw [cut_D d (x,s)]
    exact (spatial_bound _).trans (h.first _ hp)
  · rintro ⟨x,s⟩ ⟨hx,hs⟩
    exact solve (b := R) (d,⟨s,hs⟩) hx le_rfl

theorem estimates (hf : SmoothOdd f) (hB : 0 ≤ B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ R : ℝ, 0 < R → R ≤ 1 → ∀ j : ℕ, ∃ A : ℝ,
      ∀ (M : ℝ) (d : Row f R M), SmallChart R B ε d.o d.U →
        ∀ n ≤ j, ‖iteratedFDeriv ℝ n d.U d.o‖ ≤ A := by
  obtain ⟨ε,hε,he⟩ := flat_estimate (model hf B) (smooth hf) hB
  refine ⟨ε,hε,fun R hR hr j => ?_⟩
  choose C hc using he R hR
  refine ⟨(Finset.range (j+1)).sup' Finset.nonempty_range_add_one C,
    fun M d h n hn => ?_⟩
  have hu (x) (hx : x ∈ box X R) : ‖fderiv ℝ (recenter d) x‖ ≤ B := by
    unfold recenter
    rw [fderiv_comp_add_right]
    exact h.first _ (mem_cylinder _ hx.1 hx.2)
  have ha : Flat R ε (recenter d) := by
    intro p hp w hw _
    rw [cut_D d p,cut_D d w,← ContinuousLinearMap.sub_comp]
    exact (spatial_bound _).trans
      (h.osc _ (mem_cylinder _ hp.1 hp.2) _ (mem_cylinder _ hw.1 hw.2))
  have hh := hc n (params d) _ (solution d hf hR hr h) hu ha
  unfold recenter at hh
  rw [iteratedFDeriv_comp_add_right,zero_add] at hh
  exact hh.trans (Finset.le_sup' C (Finset.mem_range.mpr (by omega)))

end Sheet

end Submission.Obl.Clifford__gaussianProfile.Regularity
