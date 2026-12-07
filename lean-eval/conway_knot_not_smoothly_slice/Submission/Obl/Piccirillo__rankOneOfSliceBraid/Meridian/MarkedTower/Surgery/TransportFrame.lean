-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/TransportFrame.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/TransportFrame.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/TransportFrame.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.FoldCoordinates
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.SheetDirections
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.PrismCycle

/-! Constructing an entire two-sheet tube from signed axes at the vertices. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Matrix Module Function Set Filter Topology
open scoped Matrix

noncomputable section

/-- The three axes of one edge in physical space, in their geometric order. -/
structure DoubleEdgeAxes (a b d : Triple) where
  chart : PrismCoordinates ≃L[ℝ] Triple
  formula : ∀ p, chart p = p.1.1 • a + p.1.2 • b + p.2 • d

theorem axes_of_independent (a b d : Triple) (h : LinearIndependent ℝ ![a,b,d]) :
    Nonempty (DoubleEdgeAxes a b d) := by
  let basis := basisOfLinearIndependentOfCardEqFinrank h (by simp [Triple])
  have hb : ⇑basis = ![a,b,d] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  refine ⟨⟨(foldFrame basis).symm,fun p => ?_⟩⟩
  rw [foldFrame_inverse,hb]
  rfl

namespace DoubleEdgeAxes

variable {a b d : Triple} (F : DoubleEdgeAxes a b d)

theorem resolve (x : Triple) : x =
    (F.chart.symm x).1.1 • a + (F.chart.symm x).1.2 • b + (F.chart.symm x).2 • d := by
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using F.formula (F.chart.symm x)

theorem dot_resolve (x q : Triple) : x ⬝ᵥ q =
    (F.chart.symm x).1.1 * (a ⬝ᵥ q) + (F.chart.symm x).1.2 * (b ⬝ᵥ q) +
    (F.chart.symm x).2 * (d ⬝ᵥ q) := by
  exact (congrArg (· ⬝ᵥ q) (F.resolve x)).trans (by simp [add_dotProduct,smul_dotProduct])

include F

/-- The same positive choices at the far endpoint differ by a positive
rescaling in each sheet and a displacement along the double edge. -/
theorem endpoint_coefficients {n m a' b' : Triple} (first : SheetDirections n m a b)
    (last : SheetDirections n m a' b') (dn : d ⬝ᵥ n = 0) (dm : d ⬝ᵥ m = 0) :
    ∃ S : EdgeFrame, a' = S.a • a + S.l • d ∧ b' = S.b • b + S.m • d := by
  have measures (x : Triple) :
      x ⬝ᵥ n = (F.chart.symm x).1.2 * (b ⬝ᵥ n) ∧
      x ⬝ᵥ m = (F.chart.symm x).1.1 * (a ⬝ᵥ m) := by
    constructor
    · simpa only [first.inA,dn,mul_zero,zero_add,add_zero] using F.dot_resolve x n
    · simpa only [first.inB,dm,mul_zero,add_zero] using F.dot_resolve x m
  have av : (F.chart.symm a').1.2 = 0 :=
    (mul_eq_zero.mp ((measures a').1.symm.trans last.inA)).resolve_right first.crossesA.ne'
  have bu : (F.chart.symm b').1.1 = 0 :=
    (mul_eq_zero.mp ((measures b').2.symm.trans last.inB)).resolve_right first.crossesB.ne'
  have ha := (mul_pos_iff_of_pos_right first.crossesB).mp ((measures a').2 ▸ last.crossesB)
  have hb := (mul_pos_iff_of_pos_right first.crossesA).mp ((measures b').1 ▸ last.crossesA)
  refine ⟨⟨_,_,(F.chart.symm a').2,(F.chart.symm b').2,ha,hb⟩,?_,?_⟩
  · simpa only [av,zero_smul,add_zero] using F.resolve a'
  · simpa only [bu,zero_smul,zero_add] using F.resolve b'

end DoubleEdgeAxes

/-- A segment cell with both endpoint faces prescribed and with its
coordinate planes equal to the physical planes of the two sheets. -/
structure MarkedEdgeCell (p q a b a' b' : Triple) where
  cell : SpatialPrism Triple
  base : cell.base = p
  axes : ∀ z, cell.axes z = z.1.1 • a + z.1.2 • b + z.2 • (q-p)
  initial : ∀ u, cell.start u = p + u.1 • a + u.2 • b
  terminal : ∀ u, cell.finish u = q + u.1 • a' + u.2 • b'

theorem marked_edge_cell {p q n m a b a' b' : Triple}
    (first : SheetDirections n m a b) (last : SheetDirections n m a' b')
    {r : ℝ} (pos : 0 < r) (dir : q-p = r • (n ⨯₃ m)) :
    Nonempty (MarkedEdgeCell p q a b a' b') := by
  let d := q-p
  have dn : d ⬝ᵥ n = 0 := by
    change (q-p) ⬝ᵥ n = 0
    rw [dir,smul_dotProduct,dotProduct_comm]
    simp
  have dm : d ⬝ᵥ m = 0 := by
    change (q-p) ⬝ᵥ m = 0
    rw [dir,smul_dotProduct,dotProduct_comm]
    simp
  obtain ⟨F⟩ := axes_of_independent a b d (first.independent pos dir)
  obtain ⟨S,ha,hb⟩ := F.endpoint_coefficients first last dn dm
  let C : SpatialPrism Triple := ⟨p,F.chart,S⟩
  refine ⟨⟨C,rfl,F.formula,?_,?_⟩⟩
  · intro u
    change p + F.chart (u,0) = _
    rw [F.formula]
    simp [add_assoc]
  · rintro ⟨u,v⟩
    change p + F.chart (S.lastFace (u,v)) = _
    rw [F.formula,ha,hb]
    change p + ((S.a*u) • a + (S.b*v) • b + (1+S.l*u+S.m*v) • (q-p)) =
      q + u • (S.a • a + S.l • (q-p)) + v • (S.b • b + S.m • (q-p))
    module

namespace MarkedEdgeCell

variable {p q a b a' b' : Triple} (M : MarkedEdgeCell p q a b a' b')

theorem core_eq (t : ℝ) : M.cell.core t = AffineMap.lineMap p q t := by
  rw [SpatialPrism.core,SpatialPrism.place_apply,M.base,M.axes,AffineMap.lineMap_apply_module]
  simp only [zero_smul,zero_add]
  module

/-- The start-plane cut functional reads the cell's height, including
on the extension behind the vertex. -/
theorem read_height (x : Triple) : (x-p) ⬝ᵥ (a ⨯₃ b) = M.cell.height x * ((q-p) ⬝ᵥ (a ⨯₃ b)) := by
  let z := M.cell.axes.symm (x-p)
  have hz : M.cell.place z = x := by
    simp [SpatialPrism.place_apply,z,M.base]
  have eval : M.cell.height x = z.2 := hz ▸ M.cell.height_place z
  rw [eval]
  have e := congrArg (· ⬝ᵥ (a ⨯₃ b)) (M.axes z)
  simpa only [z,ContinuousLinearEquiv.apply_symm_apply,add_dotProduct,smul_dotProduct,
    dot_self_cross,dot_cross_self,smul_eq_mul,mul_zero,zero_add] using e

end MarkedEdgeCell

/-- The signed frames give compatible consecutive physical prisms even
when nonneighbor segments lie on distinct sheets of a local cover. -/
theorem consecutive_sheet_cells {I : Type*} (next : I → I) (p a b n m : I → Triple)
    (first : ∀ i, SheetDirections (n i) (m i) (a i) (b i))
    (last : ∀ i, SheetDirections (n i) (m i) (a (next i)) (b (next i)))
    (oriented : ∀ i, ∃ r : ℝ, 0 < r ∧ p (next i)-p i = r • (n i ⨯₃ m i)) :
    ∃ M : (i : I) → MarkedEdgeCell (p i) (p (next i)) (a i) (b i) (a (next i)) (b (next i)),
      ∀ i, (M i).cell.Follows (M (next i)).cell := by
  classical
  choose r pos orient using oriented
  let M := fun i => Classical.choice (marked_edge_cell (first i) (last i) (pos i) (orient i))
  have joins (i : I) : (M i).cell.Follows (M (next i)).cell := by
    refine ⟨fun u => ((M i).terminal u).trans ((M (next i)).initial u).symm,?_⟩
    rw [(M i).base]
    have left := (last i).cut_positive (pos i) (orient i)
    have right := (first (next i)).cut_positive (pos _) (orient _)
    have read := (M (next i)).read_height (p i)
    rw [← neg_sub (p (next i)) (p i),neg_dotProduct] at read
    by_contra! nonneg
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos nonneg (neg_pos.mp right).le))
      (read ▸ left)
  exact ⟨M,joins⟩

/-- A marked cycle of transverse physical sheets carries one uniform PL tube.
Every labelled end section is shared by its two neighbors, and the different
cells in the tube overlap exactly on these sections. -/
theorem cycle_of_sheet_directions {I : Type*} [Finite I] (next : Equiv.Perm I)
    (p a b n m : I → Triple)
    (first : ∀ i, SheetDirections (n i) (m i) (a i) (b i))
    (last : ∀ i, SheetDirections (n i) (m i) (a (next i)) (b (next i)))
    (oriented : ∀ i, ∃ r : ℝ, 0 < r ∧ p (next i)-p i = r • (n i ⨯₃ m i))
    (simple : ∀ i j, i ≠ j → next i ≠ j → next j ≠ i →
      Disjoint (segment ℝ (p i) (p (next i))) (segment ℝ (p j) (p (next j)))) :
    ∃ M : (i : I) → MarkedEdgeCell (p i) (p (next i)) (a i) (b i) (a (next i)) (b (next i)),
      (∀ i, (M i).cell.Follows (M (next i)).cell) ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (i j : I) (x y : PrismCoordinates),
        SpatialPrism.inBox ε x → SpatialPrism.inBox ε y →
        (M i).cell.cell ε x = (M j).cell.cell ε y →
        (i = j ∧ x = y) ∨ (next i = j ∧ x.2 = 1 ∧ y.2 = 0 ∧ x.1 = y.1) ∨
        (next j = i ∧ y.2 = 1 ∧ x.2 = 0 ∧ y.1 = x.1) := by
  obtain ⟨M,joins⟩ := consecutive_sheet_cells next p a b n m first last oriented
  refine ⟨M,joins,SpatialPrism.cycle_cells_embedded next _ joins ?_⟩
  intro i j hij hi hj
  have track (k : I) : (M k).cell.core '' Icc 0 1 = segment ℝ (p k) (p (next k)) := by
    rw [show (M k).cell.core = AffineMap.lineMap (p k) (p (next k)) from funext (M k).core_eq]
    exact (segment_eq_image_lineMap ℝ _ _).symm
  rw [track,track]
  exact simple i j hij hi hj

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
