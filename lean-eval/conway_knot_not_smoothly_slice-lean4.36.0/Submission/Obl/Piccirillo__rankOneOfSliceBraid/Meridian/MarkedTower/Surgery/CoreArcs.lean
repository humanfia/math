-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/CoreArcs.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/CoreArcs.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/CoreArcs.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.LiftedTubeChart
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.TubeInterior

/-! A genuine open interval through every point of the lifted double locus. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian.SpatialPrism

open Set Function Topology

noncomputable section

variable {Y : Type*} [TopologicalSpace Y]

/-- Two consecutive closed segments, with only their end identifications,
contain an open embedded arc running across their common vertex. -/
theorem arc_across_vertex (f g : C(unitInterval,Y)) (fi : Injective f) (gi : Injective g)
    (seam : f 1 = g 0) (meet : ∀ a b, f a = g b → (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1)) :
    ∃ F : C(ℝ,Y), InjOn F (Ioo (-1:ℝ) 1) ∧ range F ⊆ range f ∪ range g ∧
      (∀ t : unitInterval, F (t.val-1) = f t) ∧ F 0 = g 0 := by
  let c := projIcc (0:ℝ) 1 zero_le_one
  have cc : Continuous c := continuous_projIcc
  let left (t : ℝ) := f (c (t+1))
  let right (t : ℝ) := g (c t)
  have lc : Continuous left := f.continuous.comp (cc.comp (continuous_id.add continuous_const))
  have rc : Continuous right := g.continuous.comp cc
  have at0 : left 0 = right 0 := by simpa [left,right,c] using seam
  let F : C(ℝ,Y) := ⟨fun u => if u ≤ 0 then left u else right u,
    lc.if_le rc continuous_id continuous_const (fun u hu => hu ▸ at0)⟩
  have fl {t : ℝ} (ht : t ≤ 0) : F t = f (c (t+1)) := ite_eq_left ht
  have fr {t : ℝ} (ht : 0 ≤ t) : F t = g (c t) := by
    rcases eq_or_lt_of_le ht with h|h
    · subst t
      exact (fl le_rfl).trans at0
    · exact ite_eq_right (not_le_of_gt h)
  have fix {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : (c t).val = t := congrArg Subtype.val (projIcc_of_mem _ ht)
  have mixed {x y : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) (hy : y ∈ Ioo (-1:ℝ) 1)
      (xx : x ≤ 0) (yy : 0 ≤ y) (eq : F x = F y) : x = y := by
    rw [fl xx,fr yy] at eq
    have fx := fix (show x+1 ∈ Icc (0:ℝ) 1 from ⟨by linarith [hx.1],by linarith⟩)
    have fy := fix (show y ∈ Icc (0:ℝ) 1 from ⟨yy,hy.2.le⟩)
    rcases meet _ _ eq with ⟨ex,ey⟩ | ⟨ex,_⟩
    · have e := congrArg Subtype.val ex
      have h := congrArg Subtype.val ey
      change _ = (1:ℝ) at e
      change _ = (0:ℝ) at h
      linarith
    · have e := congrArg Subtype.val ex
      change _ = (0:ℝ) at e
      linarith [hx.1]
  refine ⟨F,?_,?_,?_,?_⟩
  · intro x hx y hy eq
    rcases le_total x 0 with xx|xx <;> rcases le_total y 0 with yy|yy
    · rw [fl xx,fl yy] at eq
      have e := congrArg Subtype.val (fi eq)
      rw [fix ⟨by linarith [hx.1],by linarith⟩,fix ⟨by linarith [hy.1],by linarith⟩] at e
      linarith
    · exact mixed hx hy xx yy eq
    · exact (mixed hy hx yy xx eq.symm).symm
    · rw [fr xx,fr yy] at eq
      have e := congrArg Subtype.val (gi eq)
      rwa [fix ⟨xx,hx.2.le⟩,fix ⟨yy,hy.2.le⟩] at e
  · rintro _ ⟨t,rfl⟩
    rcases le_total t 0 with h|h
    · rw [fl h]
      exact Or.inl (mem_range_self _)
    · rw [fr h]
      exact Or.inr (mem_range_self _)
  · intro t
    rw [fl (sub_nonpos.mpr t.property.2),sub_add_cancel,show c t.val = t from Subtype.ext (fix t.property)]
  · rw [fr le_rfl,show c 0 = 0 from Subtype.ext (fix (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩))]

variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {q : Y → E} {C : I → SpatialPrism E} {L : (i : I) → LiftedArc q (C i)}

theorem LiftedArc.path_injective {c : SpatialPrism E} (l : LiftedArc q c) : Injective l.path := by
  intro a b eq
  apply Subtype.ext
  exact c.core_injective ((l.projects _).symm.trans ((congrArg q eq).trans (l.projects _)))

theorem lifted_core_has_arcs {next : Equiv.Perm I} {A : (i : I) → ArcChart (L i)} {ε : ℝ}
    (G : LiftedGluing next A ε) (width : 0 ≤ ε) (coherent : ∀ i, (L i).path 1 = (L (next i)).path 0)
    (neighbors : ∀ i, i ≠ next i) : HasCoreArcs (liftedCore L) := by
  have zero : |(0:ℝ)| ≤ ε := by simpa using width
  have meet (i : I) (a b : unitInterval) (eq : (L i).path a = (L (next i)).path b) :
      (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by
    have coord := ((A i).lift_axis width a).trans (eq.trans ((A (next i)).lift_axis width b).symm)
    rcases G.overlaps i (next i) ((0,0),a.val) ((0,0),b.val)
        ⟨a.property,zero,zero⟩ ⟨b.property,zero,zero⟩ coord with ⟨no,_⟩|⟨_,at1,at0,_⟩|⟨_,at1,at0,_⟩
    · exact (neighbors i no).elim
    · exact Or.inl ⟨Subtype.ext at1,Subtype.ext at0⟩
    · exact Or.inr ⟨Subtype.ext at0,Subtype.ext at1⟩
  choose F inj cover first at0 using fun i => arc_across_vertex (L i).path (L (next i)).path
    (L i).path_injective (L (next i)).path_injective (coherent i) (meet i)
  intro v hv
  obtain ⟨i,t,rfl⟩ := mem_iUnion.mp hv
  have window (j : I) {s : ℝ} (hs : s ∈ Ioo (-1:ℝ) 1) (atS : F j s = (L i).path t) :
      ∃ (U : Set ℝ) (_ : IsOpen U) (f : U → Y), Continuous f ∧ Injective f ∧
        (L i).path t ∈ range f ∧ range f ⊆ liftedCore L := by
    refine ⟨Ioo (-1) 1,isOpen_Ioo,(Ioo (-1:ℝ) 1).domRestrict (F j),(F j).continuous.comp continuous_subtype_val,
      injOn_iff_injective.mp (inj j),⟨⟨s,hs⟩,atS⟩,?_⟩
    rintro _ ⟨x,rfl⟩
    change F j x.val ∈ ⋃ k, range (L k).path
    exact (cover j (mem_range_self x.val)).elim (fun h => mem_iUnion.mpr ⟨j,h⟩)
      (fun h => mem_iUnion.mpr ⟨next j,h⟩)
  rcases eq_or_lt_of_le t.property.1 with ht | ht
  · have eq : t = 0 := Subtype.ext ht.symm
    subst t
    exact window (next.symm i) (s := 0) (by constructor <;> norm_num) (by
      have e := at0 (next.symm i)
      rw [next.apply_symm_apply] at e
      exact e)
  · exact window i ⟨by linarith,by linarith [t.property.2]⟩ (first i t)

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian.SpatialPrism
