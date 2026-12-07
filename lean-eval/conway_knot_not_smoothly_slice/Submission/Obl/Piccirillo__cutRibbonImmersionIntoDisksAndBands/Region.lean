import Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands.Graphs
import Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands.Intervals

namespace Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands

open Function Filter Set Topology Metric
open Submission.Lib.RibbonSurface
open scoped ContDiff

noncomputable section

def fiber (K : Set Plane) (c : ℝ) : Set ℝ := (Prod.mk c) ⁻¹' K

theorem compact_fiber {K : Set Plane} (h : IsCompact K) (c : ℝ) : IsCompact (fiber K c) :=
  (show IsClosedEmbedding (Prod.mk c : ℝ → Plane) from ⟨isEmbedding_prodMkRight c,by
    have eq : range (Prod.mk c : ℝ → Plane) = (Prod.fst ⁻¹' {c}) := by ext ⟨x,y⟩; simp [eq_comm]
    exact eq ▸ (isClosed_singleton.preimage continuous_fst)⟩).isCompact_preimage h

theorem GraphAt.section_germ {K R : Set Plane} {c s : ℝ} (G : GraphAt K R (c,s)) :
    ∀ᶠ y in 𝓝 s, (y ∈ fiber K c ↔ side G.up s y) ∧ (y ∈ fiber R c ↔ y = s) := by
  have t : Tendsto (Prod.mk c) (𝓝 s) (𝓝 (c,s)) := (continuous_const.prodMk continuous_id).continuousAt
  filter_upwards [t.eventually G.germ] with y hy
  change ((c,y) ∈ K ↔ _) ∧ ((c,y) ∈ R ↔ _)
  simpa only [show G.graph c = s from G.value] using hy

theorem halfline_section {S : Set ℝ} {s : ℝ} {b : Bool}
    (germ : ∀ᶠ y in 𝓝 s, y ∈ S ↔ side b s y) : s ∈ frontier S ∧ ThickAt S s := by
  obtain ⟨r,hr,hin⟩ := nhds_basis_closedBall.mem_iff.mp germ
  rw [Real.closedBall_eq_Icc] at hin
  have at0 : s ∈ Icc (s-r) (s+r) := ⟨by linarith,by linarith⟩
  have mem : s ∈ S := (hin at0).mpr (by cases b <;> simp [side])
  refine ⟨⟨subset_closure mem,fun h => ?_⟩,?_⟩
  · have hc := inter_mem (mem_interior_iff_mem_nhds.mp h) (Ioo_mem_nhds (by linarith : s-r < s) (by linarith : s < s+r))
    obtain ⟨a,ha,sub⟩ := nhds_basis_closedBall.mem_iff.mp hc
    rw [Real.closedBall_eq_Icc] at sub
    cases b with
    | false =>
      have x := sub (right_mem_Icc.mpr (show s-a ≤ s+a by linarith))
      have le := (hin (Ioo_subset_Icc_self x.2)).mp x.1
      change s+a ≤ s at le; linarith
    | true =>
      have x := sub (left_mem_Icc.mpr (show s-a ≤ s+a by linarith))
      have le := (hin (Ioo_subset_Icc_self x.2)).mp x.1
      change s ≤ s-a at le; linarith
  · cases b with
    | false => exact ⟨s-r,s,by linarith,⟨at0.1,le_rfl⟩,fun y hy => (hin ⟨hy.1,hy.2.trans at0.2⟩).mpr hy.2⟩
    | true => exact ⟨s,s+r,by linarith,⟨le_rfl,at0.2⟩,fun y hy => (hin ⟨at0.1.trans hy.1,hy.2⟩).mpr hy.1⟩

/-- A local defining graph with a strict minimum, including convexity used
for a closed cap. Negating the graph treats a maximum. -/
def Bowl (f : ℝ → ℝ) (s : ℝ) (J : Set ℝ) : Prop :=
  ConvexOn ℝ J f ∧ ∀ y ∈ J, y ≠ s → f s < f y

theorem Bowl.mono {f : ℝ → ℝ} {s : ℝ} {A B : Set ℝ} (h : Bowl f s B)
    (ab : A ⊆ B) (ca : Convex ℝ A) : Bowl f s A := ⟨h.1.subset ab ca,fun y hy => h.2 y (ab hy)⟩

private theorem bowl_pos {f : ℝ → ℝ} (sf : ContDiff ℝ ∞ f) {s : ℝ}
    (d1 : deriv f s = 0) (d2 : 0 < deriv (deriv f) s) :
    ∃ a > 0, Bowl f s (closedBall s a) := by
  have cont := (contDiff_infty_iff_deriv.mp sf).2.continuous_deriv (by decide)
  have ev : ∀ᶠ y in 𝓝 s, 0 < deriv (deriv f) y := (isOpen_lt continuous_const cont).mem_nhds d2
  have localmin := isLocalMin_of_deriv_deriv_pos d2 d1 sf.continuous.continuousAt
  obtain ⟨a,ha,h⟩ := nhds_basis_closedBall.mem_iff.mp (ev.and localmin)
  have cv := strictConvexOn_of_deriv2_pos' (convex_closedBall s a) sf.continuous.continuousOn
    (fun y hy => (h hy).1)
  refine ⟨a,ha,cv.convexOn,fun y hy ne => lt_of_le_of_ne (h hy).2 ?_⟩
  intro eq
  have miny : IsMinOn f (closedBall s a) y := fun z hz => eq ▸ (h hz).2
  exact ne (cv.eq_of_isMinOn miny (fun z hz => (h hz).2) hy (mem_closedBall_self ha.le))

theorem bowl_of_fold {f : ℝ → ℝ} (sf : ContDiff ℝ ∞ f) {s : ℝ}
    (d1 : deriv f s = 0) (d2 : deriv (deriv f) s ≠ 0) :
    ∃ a > 0, Bowl f s (closedBall s a) ∨ Bowl (-f) s (closedBall s a) := by
  rcases lt_or_gt_of_ne d2 with h | h
  · obtain ⟨a,ha,hb⟩ := bowl_pos sf.neg (s := s) (by simpa using d1) (by simpa using h)
    exact ⟨a,ha,Or.inr hb⟩
  · obtain ⟨a,ha,hb⟩ := bowl_pos sf d1 h
    exact ⟨a,ha,Or.inl hb⟩

structure SweepRegion (K R : Set Plane) where
  compact : IsCompact K
  boundary : frontier K = R
  turns : Set Plane
  finite : turns.Finite
  injective : InjOn Prod.fst turns
  onR : turns ⊆ R
  regular : ∀ p ∈ R, p ∉ turns → Nonempty (GraphAt K R p)
  fold : ∀ p ∈ turns, ∃ G : GraphAt (Prod.swap ⁻¹' K) (Prod.swap ⁻¹' R) p.swap,
    deriv G.graph p.2 = 0 ∧ deriv (deriv G.graph) p.2 ≠ 0

theorem region_of_clocks {K R : Set Plane} (ck : IsCompact K) (br : frontier K = R)
    (df : ∀ p ∈ R, DefiningAt K R p) {ι : Type*} [Finite ι] (r : ι → ℝ → Plane)
    (sr : ∀ i, ContDiff ℝ ∞ (r i)) (rr : ∀ i t, Injective (fderiv ℝ (r i) t))
    (cr : ⋃ i, r i '' Icc (0:ℝ) 1 = R) (onR : ∀ i t, r i t ∈ R) (nd : MorseClocks r)
    (sep : InjOn Prod.fst (turnSites r)) : ∃ S : SweepRegion K R, S.turns = turnSites r := by
  refine ⟨⟨ck,br,turnSites r,finite_turnSites sr nd,sep,?_,?_,?_⟩,rfl⟩
  · intro p hp
    obtain ⟨i,t,ht,rfl⟩ := mem_iUnion.mp hp
    exact onR i t
  · intro p hp np
    obtain ⟨i,t,ht,rfl⟩ := mem_iUnion.mp (cr ▸ hp)
    have ne : deriv (clockX r i) t ≠ 0 := fun h => np (mem_iUnion_of_mem i ⟨t,⟨ht,h⟩,rfl⟩)
    exact ⟨(graph_of_clock (df _ hp) (sr i) (onR i) ne).choose⟩
  · intro p hp
    obtain ⟨i,t,ht,rfl⟩ := mem_iUnion.mp hp
    exact graph_of_turn (df _ (onR _ _)) (sr i) (onR i) (rr i t) ht.2 (nd i t ht)

theorem SweepRegion.off_rim {K R : Set Plane} (P : SweepRegion K R) {p : Plane} (hp : p ∉ R) :
    ∀ᶠ w in 𝓝 p, (w ∈ K ↔ p ∈ K) ∧ w ∉ R := by
  have cR : IsClosed R := P.boundary ▸ isClosed_frontier
  have nR : Rᶜ ∈ 𝓝 p := cR.isOpen_compl.mem_nhds hp
  by_cases h : p ∈ K
  · have hi : p ∈ interior K := by
      by_contra hi
      exact hp (P.boundary ▸ ⟨subset_closure h,hi⟩)
    filter_upwards [nR,mem_interior_iff_mem_nhds.mp hi] with _ a b using ⟨iff_of_true b h,a⟩
  · filter_upwards [nR,P.compact.isClosed.isOpen_compl.mem_nhds h] with _ a b using ⟨iff_of_false b h,a⟩

theorem SweepRegion.finite_fiber {K R : Set Plane} (P : SweepRegion K R) (c : ℝ) :
    (fiber R c).Finite := by
  have cR : IsCompact R := P.boundary ▸ (P.compact.of_isClosed_subset isClosed_frontier P.compact.isClosed.frontier_subset)
  apply (compact_fiber cR c).finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro y hy
  have isol : ∀ᶠ v in 𝓝 y, v ∈ fiber R c → v = y := by
    by_cases h : (c,y) ∈ P.turns
    · obtain ⟨G,d1,d2⟩ := P.fold _ h
      obtain ⟨a,ha,minmax⟩ := bowl_of_fold G.smooth d1 d2
      have tr : Tendsto (fun v : ℝ => (v,c)) (𝓝 y) (𝓝 (y,c)) := (continuous_id.prodMk continuous_const).continuousAt
      filter_upwards [tr.eventually G.germ,closedBall_mem_nhds y ha] with v hv hb hr
      have eq : G.graph y = G.graph v := G.value.trans (hv.2.mp hr)
      by_contra ne
      rcases minmax with m | m
      · exact (m.2 _ hb ne).ne eq
      · exact (m.2 _ hb ne).ne (congrArg Neg.neg eq)
    · obtain ⟨G⟩ := P.regular _ hy h
      exact G.section_germ.mono fun _ h => h.2.mp
  obtain ⟨U,hu,ou,yu⟩ := _root_.mem_nhds_iff.mp isol
  exact ⟨U,ou,eq_singleton_iff_unique_mem.mpr ⟨⟨yu,hy⟩,fun z hz => hu hz.1 hz.2⟩⟩

theorem SweepRegion.fiber_frontier {K R : Set Plane} (P : SweepRegion K R) (c : ℝ) :
    frontier (fiber K c) ⊆ fiber R c := by
  rw [← P.boundary]
  exact (continuous_const.prodMk continuous_id).frontier_preimage_subset K

theorem SweepRegion.thick_regular {K R : Set Plane} (P : SweepRegion K R) {c y : ℝ}
    (hy : y ∈ fiber K c) (ht : (c,y) ∉ P.turns) : ThickAt (fiber K c) y := by
  by_cases h : (c,y) ∈ R
  · obtain ⟨G⟩ := P.regular _ h ht
    exact (halfline_section (G.section_germ.mono fun _ v => v.1)).2
  · have hi := (P.off_rim h).mono fun _ v => v.1.mpr hy
    exact thickAt_of_nhds ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hi)

end
end Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands
