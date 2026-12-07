import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.MeasuredSections
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.PlaneBasis

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open LeanEval.KnotTheory Set AffineMap Submission.Lib.RectangularDiagrams

namespace SectionChart

noncomputable def transformed {V : Type*} (C : SectionChart V) (A : PlaneBasis) : SectionChart V :=
  ⟨C.cycle,fun p => A.linear (C.point p)⟩

end SectionChart

namespace HorizontalFrame

variable {V : Type*} {D : SlicedCycle V} {a : V} (F : HorizontalFrame D a) (A : PlaneBasis)

noncomputable def basis : HorizontalFrame D a where
  pos v := A.spatial F.normal (F.pos v)
  embedded := by
    intro p q eq
    apply F.embedded
    apply A.spatial_injective F.transverse
    simpa only [lineMap_apply_module,map_add,map_smul] using eq
  normal := F.normal
  transverse := F.transverse
  height := F.height
  monotone := F.monotone
  at_vertex v := (F.at_vertex v).trans (A.spatial_height F.transverse _).symm
  short := F.short
  sloped e ne := by simp only [A.spatial_height F.transverse]; exact F.sloped e ne
  single := F.single

theorem basis_projected (p : D.Node) (s : ℝ) :
    (F.basis A).projected p s=A.linear (F.projected p s) := by
  change screen (lineMap (A.spatial F.normal (F.pos p.1)) (A.spatial F.normal (F.pos (D.next p.1))) (F.parameter p s))=_
  rw [show lineMap (A.spatial F.normal (F.pos p.1)) (A.spatial F.normal (F.pos (D.next p.1))) (F.parameter p s)=
    A.spatial F.normal (F.geometry.edge p.1 (F.parameter p s)) by simp only [CutGeometry.edge,HorizontalFrame.geometry,lineMap_apply_module,map_add,map_smul]]
  exact A.spatial_screen F.normal _

end HorizontalFrame

namespace HorizontalMovie

variable {V T : Type*} {D : SlicedCycle V} {a : V} [PseudoMetricSpace T] (F : HorizontalMovie D a T) (A : PlaneBasis)

noncomputable def basis : HorizontalMovie D a T where
  frame t := (F.frame t).basis A
  continuous_pos v := PlaneBasis.spatial_continuous (B := fun _ => A) continuous_const continuous_const
    continuous_const continuous_const F.continuous_normal (fun t => (F.frame t).transverse) (F.continuous_pos v)
  continuous_normal := F.continuous_normal
  continuous_height := F.continuous_height

variable (S : Set T) (reg : ∀ t∈S, StrictMono (F.frame t).height) (u : S)

theorem basis_chart (N : ℕ+) (t : T) :
    (((F.basis A).sections S reg).chart u N t)=(((F.sections S reg).chart u N t).transformed A) := by
  let r := (F.on S reg).ruler u
  apply congrArg (SectionChart.mk (r.flatCycle N))
  funext q
  obtain ⟨p,eq⟩ := (r.flatNodes N).surjective q
  change r.flatten N p=q at eq
  subst q
  exact ((F.basis A).at_flat S reg u t N p).trans (((F.frame t).basis_projected A _ _).trans
    (congrArg A.linear (F.at_flat S reg u t N p).symm))

theorem basis_frame : ((F.basis A).on S reg).frame u=((F.on S reg).frame u).basis A := rfl

/-- Follow the tilted family to the boundary, using an ordinary grid-move
comparison to enact the change of basis at its regular end. -/
theorem reaches [CompactSpace T] [Nonempty T] [PreconnectedSpace S] [Fintype V] [Nonempty V]
    {t : T} (ht : t∈closure S) : ∃ ε>(0:ℝ), ∀ N : ℕ+, 1/(N.val:ℝ)<ε → ∀ b, ∃ G,
    (((F.sections S reg).chart u N t).transformed A).reads b G ∧
    Relation.EqvGen Move (((F.on S reg).ruler u).grid N 0 b) G := by
  obtain ⟨δ,δpos,turn⟩ := ((F.on S reg).frame u).compatible_basis A
  obtain ⟨η,ηpos,approach⟩ := ((F.basis A).sections S reg).moves_to_limit u ((F.basis A).tracks_regular S reg u) ht
  refine ⟨min δ η,lt_min δpos ηpos,fun N fine b => ?_⟩
  obtain ⟨G,read,move⟩ := approach N (lt_of_lt_of_le fine (min_le_right ..)) b
  rw [F.basis_chart] at read
  exact ⟨G,read,.trans _ _ _ (turn N (lt_of_lt_of_le fine (min_le_left ..)) b) move⟩

end HorizontalMovie
end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
