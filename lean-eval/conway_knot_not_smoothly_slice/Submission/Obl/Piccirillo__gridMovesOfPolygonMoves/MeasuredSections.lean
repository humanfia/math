import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.HorizontalMovie

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open LeanEval.KnotTheory Set AffineMap

/-- Each point of a fine section chart lies on its named original edge at
the interpolated physical height. Distinct labels on a plane have distinct
screen positions, including the limiting plane containing a whole edge. -/
structure MeasuredSections {V : Type*} (G : CutGeometry V) (h : ℕ → ℝ) (N : ℕ+) (C : SectionChart V) : Prop where
  edge_point : ∀ p, ∃ s∈Icc (0:ℝ) 1, C.point p=screen (G.edge p.1 s) ∧
    G.normal (G.edge p.1 s)=interpolatePlanes h N (C.cycle.slice p)
  separate : ∀ p q, C.cycle.slice p=C.cycle.slice q → C.point p=C.point q → p=q

namespace HeightRuler

variable {V : Type*} {M : CycleMovie V} (r : HeightRuler M) (N : ℕ+) (p : (r.mesh N).Node)

theorem mesh_clock_mem : (p.2.val:ℝ)/N.val∈Ico (0:ℝ) 1 :=
  ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_lt_one (by exact_mod_cast N.2)).mpr (by exact_mod_cast p.2.isLt.trans_eq (r.mesh_width N p.1))⟩

theorem physical_at_flat (h : ℕ → ℝ) :
    r.cycle.physical h p.1 ((p.2.val:ℝ)/N.val) = interpolatePlanes h N ((r.flatCycle N).slice (r.flatten N p)) := by
  rw [r.flatten_slice,r.mesh_slice]
  change (1-_)*h (r.cycle.ord p.1)+_*h (r.cycle.ord (r.cycle.perm p.1))=_
  rw [←r.ordinal_as_ord,←r.ordinal_as_ord]
  exact r.interpolate_meshIndex h N p.1 (p.2.isLt.trans_eq (r.mesh_width N p.1)).le

end HeightRuler

namespace HorizontalMovie

variable {V T : Type*} {D : SlicedCycle V} {a : V} [PseudoMetricSpace T] (F : HorizontalMovie D a T)
  (S : Set T) (reg : ∀ t∈S, StrictMono (F.frame t).height) (u : S) (t : T) (N : ℕ+)

theorem at_flat (p : (((F.on S reg).ruler u).mesh N).Node) :
    ((F.sections S reg).chart u N t).point (((F.on S reg).ruler u).flatten N p)=
      (F.frame t).projected p.1 ((p.2.val:ℝ)/N.val) := by
  rw [(F.sections S reg).flatten_point]
  exact (F.frame t).projected_line _ _

theorem measured : MeasuredSections (F.frame t).geometry (F.frame t).height N ((F.sections S reg).chart u N t) := by
  let r := (F.on S reg).ruler u
  let H := F.frame t
  constructor
  · intro p
    obtain ⟨v,hv⟩ := (r.flatNodes N).surjective p
    change r.flatten N v=p at hv
    subst p
    let s := (v.2.val:ℝ)/N.val
    exact ⟨H.parameter v.1 s,H.parameter_bound _ (Ico_subset_Icc_self (r.mesh_clock_mem N v)),
      F.at_flat S reg u t N v,(H.parameter_height v.1 s).trans (r.physical_at_flat N v H.height)⟩
  · intro p q plane point
    obtain ⟨v,hv⟩ := (r.flatNodes N).surjective p
    obtain ⟨w,hw⟩ := (r.flatNodes N).surjective q
    change r.flatten N v=p at hv
    change r.flatten N w=q at hw
    subst p
    subst q
    let i := (r.flatCycle N).slice (r.flatten N v)
    let j := (r.flatCycle N).slice (r.flatten N w)
    change i=j at plane
    have z (f : ℕ → ℝ) : r.cycle.physical f v.1 ((v.2.val:ℝ)/N.val)=r.cycle.physical f w.1 ((w.2.val:ℝ)/N.val) :=
      (r.physical_at_flat N v f).trans ((congrArg (interpolatePlanes f N) plane).trans (r.physical_at_flat N w f).symm)
    apply (r.flatCycle N).node_eq_of_edge_slice _ plane
    exact H.same_edge (r.mesh_clock_mem N v) (r.mesh_clock_mem N w) (z Nat.cast) (z H.height)
      ((F.at_flat S reg u t N v).symm.trans (point.trans (F.at_flat S reg u t N w)))

end HorizontalMovie
end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
