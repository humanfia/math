-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/PrismCycle.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/PrismCycle.lean.
-- Adapted from LOT o011, branch x0254, d94b553, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/PrismCycle.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.SpatialPrism

/-! Embedded tubes following a finite cycle of compatible transverse frames. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Function Set Filter Topology

noncomputable section

/-- Two compact continuously moving families which miss one another at the
central parameter continue to miss one another in a neighborhood of it. -/
theorem disjoint_near_parameter {T A B Y : Type*} [TopologicalSpace T] [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace Y] [T2Space Y] [CompactSpace A] [CompactSpace B]
    {t₀ : T} (f : T × A → Y) (g : T × B → Y) (cf : Continuous f) (cg : Continuous g)
    (separate : ∀ a b, f (t₀,a) ≠ g (t₀,b)) :
    ∀ᶠ t in 𝓝 t₀, ∀ a b, f (t,a) ≠ g (t,b) := by
  let R : Set (T × (A × B)) := {p | f (p.1,p.2.1) = g (p.1,p.2.2)}
  have cR : IsClosed R := isClosed_eq
    (cf.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
    (cg.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  have cP := isClosedMap_fst_of_compactSpace R cR
  have miss : t₀ ∉ Prod.fst '' R := by
    rintro ⟨⟨t,a,b⟩,eq,rfl⟩
    exact separate a b eq
  filter_upwards [cP.isOpen_compl.mem_nhds miss] with t ht a b eq
  exact ht ⟨(t,a,b),eq,rfl⟩

namespace SpatialPrism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev UnitCell := (Icc (-1:ℝ) 1 × Icc (-1:ℝ) 1) × Icc (0:ℝ) 1

def expand (ε : ℝ) (p : UnitCell) : PrismCoordinates := ((ε*p.1.1.val,ε*p.1.2.val),p.2.val)

theorem inBox_expand {ε : ℝ} (nonneg : 0 ≤ ε) (p : UnitCell) : inBox ε (expand ε p) := by
  have width (v : Icc (-1:ℝ) 1) : |ε*v.val| ≤ ε := by
    rw [abs_mul,abs_of_nonneg nonneg]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr v.property) nonneg).trans_eq (mul_one ε)
  exact ⟨p.2.property,width _,width _⟩

theorem expand_surjective {ε : ℝ} (pos : 0 < ε) {p : PrismCoordinates} (hp : inBox ε p) :
    ∃ u : UnitCell, expand ε u = p := by
  have scaled (x : ℝ) (h : |x| ≤ ε) : x/ε ∈ Icc (-1:ℝ) 1 := by
    exact ⟨(le_div_iff₀ pos).mpr (by simpa using (abs_le.mp h).1),
      (div_le_iff₀ pos).mpr (by simpa using (abs_le.mp h).2)⟩
  refine ⟨((⟨_,scaled _ hp.2.1⟩,⟨_,scaled _ hp.2.2⟩),⟨_,hp.1⟩),?_⟩
  ext <;> simp [expand] <;> field_simp [pos.ne']

def core (C : SpatialPrism E) (t : ℝ) : E := C.place ((0,0),t)

theorem zero_cell (C : SpatialPrism E) (p : UnitCell) : C.cell 0 (expand 0 p) = C.core p.2.val := by
  change C.place (C.frame.prism 0 ((0 * p.1.1.val,0 * p.1.2.val),p.2.val)) = C.place ((0,0),p.2.val)
  rw [zero_mul,zero_mul,C.frame.prism_core 0 p.2.val (by simp)]

theorem continuous_expanded (C : SpatialPrism E) :
    Continuous (fun z : ℝ × UnitCell => C.cell z.1 (expand z.1 z.2)) := by
  have h : Continuous (fun z : ℝ × UnitCell => (z.1,expand z.1 z.2)) := by
    unfold expand
    fun_prop
  exact Continuous.comp (g := fun z : ℝ × PrismCoordinates => C.cell z.1 z.2)
    (f := fun z : ℝ × UnitCell => (z.1,expand z.1 z.2)) C.continuous_cell h

/-- For all sufficiently small widths, the full cycle of closed cells
intersects only along its prescribed common end faces. -/
theorem cycle_cells_embedded {I : Type*} [Finite I] (next : Equiv.Perm I) (C : I → SpatialPrism E)
    (joins : ∀ i, (C i).Follows (C (next i)))
    (simple : ∀ i j, i ≠ j → next i ≠ j → next j ≠ i →
      Disjoint ((C i).core '' Icc 0 1) ((C j).core '' Icc 0 1)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (i j : I) (p q : PrismCoordinates), inBox ε p → inBox ε q →
      (C i).cell ε p = (C j).cell ε q →
      (i = j ∧ p = q) ∨ (next i = j ∧ p.2 = 1 ∧ q.2 = 0 ∧ p.1 = q.1) ∨
      (next j = i ∧ q.2 = 1 ∧ p.2 = 0 ∧ q.1 = p.1) := by
  have thin (c : ℝ) : ∀ᶠ ε in 𝓝 (0:ℝ), c*ε < 1 :=
    (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const (by simp)
  have bounds : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ i, (|(C i).frame.l|+|(C i).frame.m|)*ε < 1 ∧
      (|(C i).frame.l/(C i).frame.a|+|(C i).frame.m/(C i).frame.b|)*ε < 1 :=
    eventually_all.mpr (fun i => (thin _).and (thin _))
  have remote (i j : I) : ∀ᶠ ε in 𝓝 (0:ℝ), i ≠ j → next i ≠ j → next j ≠ i →
      ∀ a b : UnitCell, (C i).cell ε (expand ε a) ≠ (C j).cell ε (expand ε b) := by
    by_cases same : i = j
    · exact .of_forall fun _ h => (h same).elim
    by_cases near : next i = j
    · exact .of_forall fun _ _ h => (h near).elim
    by_cases prior : next j = i
    · exact .of_forall fun _ _ _ h => (h prior).elim
    apply (disjoint_near_parameter _ _ (continuous_expanded (C i)) (continuous_expanded (C j)) ?_).mono
    · exact fun _ h _ _ _ => h
    · intro a b eq
      rw [zero_cell,zero_cell] at eq
      exact disjoint_left.mp (simple i j same near prior) (mem_image_of_mem _ a.2.property)
        (eq.symm ▸ mem_image_of_mem _ b.2.property)
  have allRemote := eventually_all.mpr (fun i => eventually_all.mpr (remote i))
  filter_upwards [bounds.filter_mono nhdsWithin_le_nhds, allRemote.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with ε bound separated pos i j p q hp hq eq
  change 0 < ε at pos
  by_cases same : i = j
  · subst j
    exact Or.inl ⟨rfl,(C i).cell_injective pos.le (bound i).1 hp.1.1 hq.1.1 eq⟩
  by_cases near : next i = j
  · subst j
    exact Or.inr (Or.inl ⟨rfl,adjacent_cells _ _ (joins i) pos.le (bound i).2 (bound _).1 hp hq eq⟩)
  by_cases prior : next j = i
  · subst i
    exact Or.inr (Or.inr ⟨rfl,adjacent_cells _ _ (joins j) pos.le (bound j).2 (bound _).1 hq hp eq.symm⟩)
  obtain ⟨a,rfl⟩ := expand_surjective pos hp
  obtain ⟨b,rfl⟩ := expand_surjective pos hq
  exact (separated i j same near prior a b eq).elim

end SpatialPrism
end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
