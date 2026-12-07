-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/LiftedCycle.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/LiftedCycle.lean.
-- Adapted from LOT o011, branch x0254, d94b553, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/LiftedCycle.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.LiftedEdge

/-! The double-curve tube in a locally projected covering manifold. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian.SpatialPrism

open Set Function Topology Filter

noncomputable section

variable {I E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y] [T2Space Y]
  {q : Y → E}

omit [T2Space Y] in
theorem ArcChart.continuous_liftCell {C : SpatialPrism E} {L : LiftedArc q C} (A : ArcChart L)
    {ε : ℝ} (inChart : MapsTo (C.cell ε) (brick ε) A.chart.target) :
    ContinuousOn (A.liftCell ε) (brick ε) :=
  A.chart.symm.continuousOn.comp (C.continuous_at_width ε).continuousOn inChart

omit [T2Space Y] in
theorem ArcChart.lift_axis {C : SpatialPrism E} {L : LiftedArc q C} (A : ArcChart L) {ε : ℝ}
    (pos : 0 ≤ ε) (t : unitInterval) : A.liftCell ε ((0,0),t.val) = L.path t := by
  unfold liftCell cell
  rw [C.frame.prism_core ε t.val (mul_nonneg pos t.property.1)]
  exact A.at_core t

theorem lift_shared_face {C D : SpatialPrism E} {L : LiftedArc q C} {M : LiftedArc q D}
    (A : ArcChart L) (B : ArcChart M) (localInj : IsLocallyInjective q)
    (physical : C.Follows D) (joined : L.path 1 = M.path 0) {ε : ℝ} (width : 0 ≤ ε)
    (cChart : MapsTo (C.cell ε) (brick ε) A.chart.target)
    (dChart : MapsTo (D.cell ε) (brick ε) B.chart.target) :
    EqOn (fun w : ℝ × ℝ => A.liftCell ε (w,1)) (fun w => B.liftCell ε (w,0)) (square ε) := by
  have endIn (w : ℝ × ℝ) (hw : w ∈ square ε) : (w,(1:ℝ)) ∈ brick ε := ⟨hw,zero_le_one,le_rfl⟩
  have startIn (w : ℝ × ℝ) (hw : w ∈ square ε) : (w,(0:ℝ)) ∈ brick ε := ⟨hw,le_rfl,zero_le_one⟩
  apply (T2Space.isSeparatedMap q).eqOn_of_comp_eqOn localInj
    ((convex_Icc (-ε) ε).prod (convex_Icc (-ε) ε)).isPreconnected
    ((A.continuous_liftCell cChart).comp (continuous_id.prodMk continuous_const).continuousOn endIn)
    ((B.continuous_liftCell dChart).comp (continuous_id.prodMk continuous_const).continuousOn startIn)
  · intro w hw
    exact (A.project_cell (cChart (endIn w hw))).trans
      ((edge_join physical w hw).trans (B.project_cell (dChart (startIn w hw))).symm)
  · exact show (0,0) ∈ square ε from ⟨⟨neg_nonpos.mpr width,width⟩,neg_nonpos.mpr width,width⟩
  · exact (A.lift_axis width 1).trans (joined.trans (B.lift_axis width 0).symm)

variable {C : I → SpatialPrism E} {L : (i : I) → LiftedArc q (C i)}

structure LiftedGluing (next : I → I) (A : (i : I) → ArcChart (L i)) (ε : ℝ) : Prop where
  inChart : ∀ i, MapsTo ((C i).cell ε) (brick ε) (A i).chart.target
  faces : ∀ i, EqOn (fun w : ℝ × ℝ => (A i).liftCell ε (w,1))
    (fun w => (A (next i)).liftCell ε (w,0)) (square ε)
  overlaps : ∀ (i j : I) (x y : PrismCoordinates), inBox ε x → inBox ε y →
    (A i).liftCell ε x = (A j).liftCell ε y →
    (i = j ∧ x = y) ∨ (next i = j ∧ x.2 = 1 ∧ y.2 = 0 ∧ x.1 = y.1) ∨
    (next j = i ∧ y.2 = 1 ∧ x.2 = 0 ∧ y.1 = x.1)

/-- The configuration needs to be simple only in the covering manifold.
Distinct core edges may cross after further projection to physical space. -/
theorem lifted_cycle_embedded [Finite I] (next : Equiv.Perm I) (A : (i : I) → ArcChart (L i))
    (localInj : IsLocallyInjective q) (joins : ∀ i, (C i).Follows (C (next i)))
    (coherent : ∀ i, (L i).path 1 = (L (next i)).path 0)
    (simple : ∀ i j, i ≠ j → next i ≠ j → next j ≠ i → Disjoint (range (L i).path) (range (L j).path)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), LiftedGluing next A ε := by
  have thin (c : ℝ) : ∀ᶠ ε in 𝓝 (0:ℝ), c*ε < 1 :=
    (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const (by simp)
  have bounds : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ i, (|(C i).frame.l|+|(C i).frame.m|)*ε < 1 ∧
      (|(C i).frame.l/(C i).frame.a|+|(C i).frame.m/(C i).frame.b|)*ε < 1 :=
    eventually_all.mpr (fun i => (thin _).and (thin _))
  have remote (i j : I) : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ a b : UnitCell,
      i ≠ j → next i ≠ j → next j ≠ i →
      (A i).liftCell ε (expand ε a) ≠ (A j).liftCell ε (expand ε b) := by
    suffices h : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ u : UnitCell × UnitCell,
        i ≠ j → next i ≠ j → next j ≠ i →
        (A i).liftCell ε (expand ε u.1) ≠ (A j).liftCell ε (expand ε u.2) from
      h.mono fun _ h a b => h (a,b)
    apply uniform_at_fiber
    rintro ⟨a,b⟩
    by_cases hj : i = j
    · exact .of_forall fun _ h => (h hj).elim
    by_cases hnext : next i = j
    · exact .of_forall fun _ _ h => (h hnext).elim
    by_cases hprev : next j = i
    · exact .of_forall fun _ _ _ h => (h hprev).elim
    have left := ((A i).continuous_zero a).comp (f := fun z : ℝ × (UnitCell × UnitCell) => (z.1,z.2.1))
      (x := (0,a,b)) (continuous_fst.prodMk (continuous_fst.comp continuous_snd) :
      Continuous (fun z : ℝ × (UnitCell × UnitCell) => (z.1,z.2.1))).continuousAt
    have right := ((A j).continuous_zero b).comp (f := fun z : ℝ × (UnitCell × UnitCell) => (z.1,z.2.2))
      (x := (0,a,b)) (continuous_fst.prodMk (continuous_snd.comp continuous_snd) :
      Continuous (fun z : ℝ × (UnitCell × UnitCell) => (z.1,z.2.2))).continuousAt
    have diff : (A i).liftCell 0 (expand 0 a) ≠ (A j).liftCell 0 (expand 0 b) := by
      rw [ArcChart.zero_lift,ArcChart.zero_lift]
      exact fun eq => disjoint_left.mp (simple i j hj hnext hprev) (mem_range_self a.2) (eq ▸ mem_range_self b.2)
    have nearby : ∀ᶠ z : ℝ × (UnitCell × UnitCell) in 𝓝 (0,a,b),
        (A i).liftCell z.1 (expand z.1 z.2.1) ≠ (A j).liftCell z.1 (expand z.1 z.2.2) :=
      (left.prodMk right) (isClosed_diagonal.isOpen_compl.mem_nhds diff)
    exact nearby.mono (fun _ h _ _ _ => h)
  have remoteAll := eventually_all.mpr (fun i => eventually_all.mpr (remote i))
  have charts := eventually_all.mpr (fun i => (A i).small_cells)
  filter_upwards [bounds.filter_mono nhdsWithin_le_nhds,remoteAll.filter_mono nhdsWithin_le_nhds,
    charts.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with ε bound missing inside positive
  change 0 < ε at positive
  have fits (i : I) : MapsTo ((C i).cell ε) (brick ε) (A i).chart.target := by
    intro x hx
    obtain ⟨a,rfl⟩ := expand_surjective positive (mem_brick.mp hx)
    exact inside i a
  refine ⟨fits,fun i => lift_shared_face (A i) (A _) localInj (joins i) (coherent i) positive.le (fits i) (fits _),?_⟩
  intro i j x y hx hy eq
  have physical := ((A i).project_cell (fits i (mem_brick.mpr hx))).symm.trans
    ((congrArg q eq).trans ((A j).project_cell (fits j (mem_brick.mpr hy))))
  by_cases same : i = j
  · subst j
    exact Or.inl ⟨rfl,(C i).cell_injective positive.le (bound i).1 hx.1.1 hy.1.1 physical⟩
  by_cases nextTo : next i = j
  · subst j
    exact Or.inr (Or.inl ⟨rfl,adjacent_cells _ _ (joins i) positive.le (bound i).2 (bound _).1 hx hy physical⟩)
  by_cases prior : next j = i
  · subst i
    exact Or.inr (Or.inr ⟨rfl,adjacent_cells _ _ (joins j) positive.le (bound j).2 (bound _).1 hy hx physical.symm⟩)
  obtain ⟨a,rfl⟩ := expand_surjective positive hx
  obtain ⟨b,rfl⟩ := expand_surjective positive hy
  exact (missing i j a b same nextTo prior eq).elim

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian.SpatialPrism
