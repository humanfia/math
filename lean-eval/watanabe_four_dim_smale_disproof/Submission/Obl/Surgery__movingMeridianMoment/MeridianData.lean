import Submission.Obl.Surgery__movingMeridianMoment.StaticReadout

namespace Submission.Obl.Surgery__movingMeridianMoment.MeridianData

open Set Filter Topology
open scoped ContDiff unitInterval
open PhysicalPage CoherentDeletions TypeIISurface AngularForms
open TypeIICollar TypeIIThirdMeridian TypeIIVolume TypeIICompression TypeIIMeridians
open RelativePage
open Submission.Lib.SurgeryVertex (Leaf)
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.IntervalPrimitive (band)

set_option maxHeartbeats 1000000

noncomputable section

def good : Set V := {v | v.fst ≠ 0 ∧ v ≠ peg ∧ v ≠ mark}

theorem good_open : IsOpen good :=
  (isOpen_ne_fun (WithLp.continuous_fst 2 ℂ ℝ) continuous_const).inter
    (isClosed_singleton.isOpen_compl.inter isClosed_singleton.isOpen_compl)

theorem region_good (M : Motion) : W M ⊆ good := by
  intro x hx
  obtain ⟨-,ha,hp,hm⟩ := (mem_region M x).mp hx
  exact ⟨norm_pos_iff.mp (M.positive.trans_le ha),
    sub_ne_zero.mp (norm_pos_iff.mp (M.positive.trans_le hp)),
    sub_ne_zero.mp (norm_pos_iff.mp ((half_pos M.positive).trans_le hm))⟩

theorem open_exterior (M : Motion) : IsOpen (W M)ᶜ := (filled M).vertex.compact_region.isClosed.isOpen_compl

theorem exterior_nonempty (M : Motion) : (W M)ᶜ.Nonempty :=
  ⟨0, fun hx ↦ (region_good M hx).1 rfl⟩

structure Cutoff (M : Motion) where
  weight : V → ℝ
  smooth : ContDiff ℝ ∞ weight
  inside : ∀ x ∈ W M, weight =ᶠ[𝓝 x] fun _ ↦ 1
  outside : ∀ x ∉ good, weight =ᶠ[𝓝 x] fun _ ↦ 0

theorem exists_cutoff (M : Motion) : Nonempty (Cutoff M) := by
  obtain ⟨A,hA,hWA,hAG,hK⟩ := exists_open_between_and_isCompact_closure
    (filled M).vertex.compact_region good_open (region_good M)
  obtain ⟨B,hB,hAB,hBG,-⟩ := exists_open_between_and_isCompact_closure hK good_open hAG
  obtain ⟨f,hf,-,hs,ho⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hB isClosed_closure hAB
  refine ⟨⟨f,hf,?_ ,?_⟩⟩
  · intro x hx
    filter_upwards [hA.mem_nhds (hWA hx)] with y hy
    exact (ho y).mp (subset_closure hy)
  · intro x hx
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (mt (@hBG x) hx)] with y hy
    apply Function.notMem_support.mp
    rw [hs]
    exact fun h ↦ hy (subset_closure h)

def onEdge (M : Motion) (z : D) : Prop :=
  z.1 = 0 ∨ z.1 = 1 ∨ z.2.1 = 0 ∨ z.2.1 = 1 ∨ z.2.2 ∉ W M

structure Leg (M : Motion) (F : M.Flags) (k : ℕ) where
  leaf : Leaf
  stat : ℝ × V → E (k+1)
  cal : D → E (k+1)
  stat_regular : ∀ h ∈ Icc 0 1, ∀ z ∈ square good,
    ContDiffAt ℝ ∞ stat (h,pos M F leaf z) ∧ stat (h,pos M F leaf z) ≠ 0
  cal_regular : ∀ z ∈ square good, ContDiffAt ℝ ∞ cal z
  unit_germ : ∀ z ∈ square (W M), ∀ᶠ y in 𝓝 z, ‖cal y‖ = 1
  agreement : ∀ z ∈ ambient V, onEdge M z → cal z = stat (1,pos M F leaf z)

variable {M : Motion} {F : M.Flags} {k : ℕ}

theorem Leg.cal_ne (L : Leg M F k) {z : D} (hz : z ∈ square good) : L.cal z ≠ 0 := by
  by_cases h : z.2.2 ∈ W M
  · apply norm_ne_zero_iff.mp
    rw [(L.unit_germ z ⟨hz.1,hz.2.1,h⟩).self_of_nhds]
    exact one_ne_zero
  · rw [L.agreement z ⟨hz.1,hz.2.1,trivial⟩ (.inr (.inr (.inr (.inr h))))]
    exact (L.stat_regular 1 (by simp) z hz).2

variable (M : Motion) (F : M.Flags)

def calPhase : D → E 2 := circleVec ∘ movingPhase (filled M) ∘ chart
def calPeg : D → E 3 := sphereVec ∘ compress ∘ movingPeg (filled M) ∘ chart
def calMark : D → E 3 := sphereVec ∘ compress ∘ movingMark (filled M) ∘ chart

private theorem edge_values (c : Leaf) {z : D} (hz : z ∈ ambient V) (he : onEdge M z) :
    moving (filled M).vertex (chart z).1 z.2.2 = stationary (filled M).vertex (pos M F c z) ∧
    vector (filled M) (chart z).1 z.2.2 = pos M F c z - mark := by
  rcases z with ⟨t,s,x⟩
  obtain ⟨ht,hs,-⟩ := hz
  change t = 0 ∨ t = 1 ∨ s = 0 ∨ s = 1 ∨ x ∉ W M at he
  change moving _ (s,t) x = _ ∧ vector _ (s,t) x = _
  rcases he with rfl | rfl | rfl | rfl | h
  · rw [start,moving_start,vector_start]
    exact ⟨rfl,rfl⟩
  · rw [finish,moving_end _ (s := ⟨_,hs⟩),vector_end _ (s := ⟨_,hs⟩)]
    exact ⟨rfl,rfl⟩
  · have hh : (0:ℝ) ≤ 1/8 ∨ (7:ℝ)/8 ≤ 0 := .inl (by norm_num)
    rw [seam M F c _ _ hh,moving_seam _ _ _ hh,vector_seam _ hh]
    exact ⟨rfl,rfl⟩
  · have hh : (1:ℝ) ≤ 1/8 ∨ (7:ℝ)/8 ≤ 1 := .inr (by norm_num)
    rw [seam M F c _ _ hh,moving_seam _ _ _ hh,vector_seam _ hh]
    exact ⟨rfl,rfl⟩
  · have hh : (filled M).vertex.clearance x ≤ 0 := le_of_not_ge h
    rw [outside M F c _ hs h,moving_outside _ ⟨s,hs⟩ ⟨t,ht⟩ hh,
      vector_outside _ ⟨s,hs⟩ ⟨t,ht⟩ hh]
    exact ⟨rfl,rfl⟩

private theorem smooth_pair {z : D} (hz : z ∈ square good) :
    ContDiffAt ℝ ∞ (fun y : TypeIIVertexChart.PageChart ↦ moving (filled M).vertex y.1 y.2) (chart z) := by
  have h₁ := StaticReadout.flat_axis (filled M).vertex (t := 1) (by simp) hz.2.2.1
  have h₂ := StaticReadout.flat_peg (filled M).vertex (t := 1) (by simp) hz.2.2.2.1
  rw [StaticReadout.flat_one] at h₁ h₂
  exact smooth_moving_of_regular _ ⟨_,hz.2.1⟩ ⟨_,hz.1⟩ hz.2.2.2.2 ⟨h₁,h₂⟩

theorem sphereVec_unit_norm {p : AngularForms.Z} (hp : onSphere p) : ‖sphereVec p‖ = 1 := by
  rw [sphereVec_norm]
  have h := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 p)
  change ‖WithLp.toLp 2 p‖^2 = ‖p.1‖^2+‖p.2‖^2 at h
  rw [Real.norm_eq_abs,sq_abs,show ‖p.1‖^2+p.2^2 = 1 from hp] at h
  nlinarith [norm_nonneg (WithLp.toLp 2 p)]

private theorem unit_fields {z : D} (hz : z ∈ square (W M)) :
    ∀ᶠ y in 𝓝 z, ‖calPhase M y‖ = 1 ∧ ‖calPeg M y‖ = 1 ∧ ‖calMark M y‖ = 1 := by
  have he := chart.continuous.continuousAt.eventually
    (TypeIIOrdinaryArea.unit_germ (filled M) (q := chart z) ⟨⟨hz.2.1,hz.1⟩,hz.2.2⟩)
  filter_upwards [he] with y h
  exact ⟨(circleVec_norm _).trans h.1,sphereVec_unit_norm (compress_unit h.2.1),
    sphereVec_unit_norm (compress_unit h.2.2)⟩

def phaseLeg : Leg M F 1 where
  leaf := .tunnel
  stat := StaticReadout.phase (filled M).vertex
  cal := calPhase M
  stat_regular h hh z hz := StaticReadout.phase_regular _ hh
    (valid M F z hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2).1
  cal_regular z hz := circleVec.contDiff.contDiffAt.comp z ((smooth_pair M hz).fst.comp z chart.contDiff.contDiffAt)
  unit_germ _ hz := (unit_fields M hz).mono fun _ h ↦ h.1
  agreement z hz he := (congrArg (fun p : TypeIICap.Target ↦ circleVec p.1) (edge_values M F .tunnel hz he).1).trans (StaticReadout.phase_one _ _).symm

def pegLeg : Leg M F 2 where
  leaf := .peg
  stat := StaticReadout.pegMap (filled M).vertex
  cal := calPeg M
  stat_regular h hh z hz := StaticReadout.peg_regular _ hh
    (valid M F z hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2).2.1
  cal_regular z hz := (sphereVec.contDiff.comp smooth_compress).contDiffAt.comp z
    ((smooth_pair M hz).snd.comp z chart.contDiff.contDiffAt)
  unit_germ _ hz := (unit_fields M hz).mono fun _ h ↦ h.2.1
  agreement z hz he := (congrArg (fun p : TypeIICap.Target ↦ sphereVec (compress p.2)) (edge_values M F .peg hz he).1).trans (StaticReadout.peg_one _ _).symm

def markLeg : Leg M F 2 where
  leaf := .mark
  stat := StaticReadout.markMap
  cal := calMark M
  stat_regular h hh z hz := StaticReadout.mark_regular hh
    (valid M F z hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2).2.2
  cal_regular z hz := (sphereVec.contDiff.comp smooth_compress).contDiffAt.comp z
    ((smooth_direction_of_regular (filled M) (chart z) hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2).comp z chart.contDiff.contDiffAt)
  unit_germ _ hz := (unit_fields M hz).mono fun _ h ↦ h.2.2
  agreement z hz he := (congrArg (fun v : V ↦ sphereVec (compress (unitVector (WithLp.ofLp v)))) (edge_values M F .mark hz he).2).trans (StaticReadout.mark_one _).symm

end
end Submission.Obl.Surgery__movingMeridianMoment.MeridianData
