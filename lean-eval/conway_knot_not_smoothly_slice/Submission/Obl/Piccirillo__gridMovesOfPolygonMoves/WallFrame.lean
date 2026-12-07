import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.ChartCollapse
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.GenericScreen

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open LeanEval.KnotTheory Set AffineMap Submission.Lib.RectangularDiagrams

namespace SlicedCycle

variable {V : Type*} (D : SlicedCycle V)

theorem slice_between (p : D.Node) :
    (D.level p.1 ≤ D.slice p ∧ D.slice p ≤ D.level (D.next p.1)) ∨
    (D.level (D.next p.1) ≤ D.slice p ∧ D.slice p ≤ D.level p.1) := by
  have bound := p.2.isLt
  by_cases up : D.level p.1<D.level (D.next p.1) <;>
    simp only [SlicedCycle.width,up,ite_true,ite_false,SlicedCycle.slice] at bound ⊢ <;> omega

theorem node_eq_of_edge_slice {p q : D.Node} (edge : p.1=q.1) (plane : D.slice p=D.slice q) : p=q := by
  rcases p with ⟨a,i⟩
  rcases q with ⟨b,j⟩
  change a=b at edge
  subst b
  apply congrArg (Sigma.mk a)
  apply Fin.ext
  by_cases up : D.level a<D.level (D.next a) <;> simp [slice,up] at plane <;> omega

theorem columns_nonempty [Nonempty V] : Nonempty D.Columns := by
  obtain ⟨v⟩ := ‹Nonempty V›
  let p := D.start v
  by_cases odd : D.slice p % 2=1
  · exact ⟨p,odd⟩
  · exact ⟨D.perm p,by have := D.slice_step p; omega⟩

end SlicedCycle

/-- The limit of ordered slicing planes. An interval of indices is allowed
to represent one physical plane. Each original polygon edge is transverse. -/
structure WallFrame {V : Type*} (D : SlicedCycle V) where
  pos : V → R3
  embedded : Function.Injective (fun z : V × Ico (0:ℝ) 1 => lineMap (pos z.1) (pos (D.next z.1)) z.2.val)
  normal : R3 →L[ℝ] ℝ
  transverse : normal depthAxis≠0
  height : ℤ → ℝ
  monotone : Monotone height
  at_vertex : ∀ v, height ((D.level v):ℤ)=normal (pos v)
  sloped : ∀ v, normal (pos (D.next v))≠normal (pos v)

namespace WallFrame

variable {V : Type*} {D : SlicedCycle V} (A : WallFrame D)

noncomputable def fraction (p : D.Node) :=
  (A.height (D.slice p)-A.normal (A.pos p.1)) /
    (A.normal (A.pos (D.next p.1))-A.normal (A.pos p.1))

noncomputable def sectionPoint (p : D.Node) : R3 :=
  lineMap (A.pos p.1) (A.pos (D.next p.1)) (A.fraction p)

theorem fraction_mem (p : D.Node) : A.fraction p ∈ Icc 0 1 := by
  have bounds {a b : V} (lo : (D.level a:ℤ)≤D.slice p) (hi : D.slice p≤(D.level b:ℤ)) :
      A.normal (A.pos a)≤A.height (D.slice p) ∧ A.height (D.slice p)≤A.normal (A.pos b) := by
    rw [← A.at_vertex,← A.at_vertex]
    exact ⟨A.monotone lo,A.monotone hi⟩
  have ne := A.sloped p.1
  rcases D.slice_between p with ⟨lo,hi⟩|⟨lo,hi⟩
  · obtain ⟨a,b⟩ := bounds lo hi
    have pos := sub_pos.mpr (lt_of_le_of_ne (a.trans b) ne.symm)
    exact ⟨div_nonneg (sub_nonneg.mpr a) pos.le,(div_le_one pos).mpr (by linarith)⟩
  · obtain ⟨a,b⟩ := bounds lo hi
    have neg := sub_neg.mpr (lt_of_le_of_ne (a.trans b) ne)
    exact ⟨div_nonneg_of_nonpos (sub_nonpos.mpr b) neg.le,(div_le_one_of_neg neg).mpr (by linarith)⟩

theorem section_height (p : D.Node) : A.normal (A.sectionPoint p)=A.height (D.slice p) := by
  simp only [sectionPoint,lineMap_apply_module,map_add,map_smul,smul_eq_mul,fraction]
  field_simp [sub_ne_zero.mpr (A.sloped p.1)]
  ring

/-- Transversality identifies the spatial sample with any point on the
same supporting line at its assigned plane height. -/
theorem point_of_height (p : D.Node) (s : ℝ)
    (hit : A.normal (lineMap (A.pos p.1) (A.pos (D.next p.1)) s)=A.height (D.slice p)) :
    A.sectionPoint p=lineMap (A.pos p.1) (A.pos (D.next p.1)) s := by
  apply congrArg (lineMap (A.pos p.1) (A.pos (D.next p.1))) (a₁ := A.fraction p)
  simp only [lineMap_apply_module,map_add,map_smul,smul_eq_mul] at hit
  rw [fraction,div_eq_iff (sub_ne_zero.mpr (A.sloped p.1)),← hit]
  ring

theorem section_start (v : V) : A.sectionPoint (D.start v)=A.pos v := by
  have eq : A.fraction (D.start v)=0 := by
    rw [fraction,D.start_slice,A.at_vertex]
    change (A.normal (A.pos v)-A.normal (A.pos v))/_=0
    simp
  rw [sectionPoint,eq,lineMap_apply_zero]
  rfl

theorem section_origin (p : D.Node) (hit : A.height (D.slice p)=A.normal (A.pos p.1)) :
    A.sectionPoint p=A.pos p.1 := by
  have eq : A.fraction p=0 := by simp [fraction,hit]
  rw [sectionPoint,eq,lineMap_apply_zero]

theorem section_end (p : D.Node) (hit : A.height (D.slice p)=A.normal (A.pos (D.next p.1))) :
    A.sectionPoint p=A.pos (D.next p.1) := by
  have eq : A.fraction p=1 := by simp [fraction,hit,sub_ne_zero.mpr (A.sloped p.1)]
  rw [sectionPoint,eq,lineMap_apply_one]

theorem pos_injective : Function.Injective A.pos := by
  intro v w eq
  let z : Ico (0:ℝ) 1 := ⟨0,by norm_num⟩
  have hit := A.embedded (a₁ := (v,z)) (a₂ := (w,z)) (by simpa [z] using eq)
  exact congrArg Prod.fst hit

theorem edge_at_vertex (p : D.Node) (v : V) (hit : A.sectionPoint p=A.pos v) :
    p.1=v ∨ D.next p.1=v := by
  have bounds := A.fraction_mem p
  by_cases last : A.fraction p=1
  · exact .inr (A.pos_injective (by simpa [sectionPoint,last] using hit))
  · let z : Ico (0:ℝ) 1 := ⟨0,by norm_num⟩
    let s : Ico (0:ℝ) 1 := ⟨A.fraction p,bounds.1,lt_of_le_of_ne bounds.2 last⟩
    have eq := A.embedded (a₁ := (p.1,s)) (a₂ := (v,z)) (by simpa [s,z,sectionPoint] using hit)
    exact .inl (congrArg Prod.fst eq)

noncomputable def chart : SectionChart V := ⟨D,fun p => screen (A.sectionPoint p)⟩

/-- Apply a common transverse change of coordinates to a critical configuration. -/
noncomputable def turn (s : ℝ) : WallFrame D where
  pos v := spatialTurn A.normal s (A.pos v)
  embedded := by
    intro u v eq
    apply A.embedded
    apply spatialTurn_injective A.transverse s
    simpa only [lineMap_apply_module,map_add,map_smul] using eq
  normal := A.normal
  transverse := A.transverse
  height := A.height
  monotone := A.monotone
  at_vertex v := (A.at_vertex v).trans (spatialTurn_height A.transverse _ _).symm
  sloped v := by simpa only [spatialTurn_height A.transverse] using A.sloped v

theorem turn_point (s : ℝ) (p : D.Node) :
    (A.turn s).chart.point p=screenTurn s (A.chart.point p) := by
  have f : (A.turn s).fraction p=A.fraction p := by simp [fraction,turn,spatialTurn_height A.transverse]
  change screen (lineMap (spatialTurn A.normal s (A.pos p.1)) (spatialTurn A.normal s (A.pos (D.next p.1)))
    ((A.turn s).fraction p))=screenTurn s (screen (A.sectionPoint p))
  rw [f,← spatialTurn_screen A.normal,sectionPoint]
  simp only [lineMap_apply_module,map_add,map_smul]

theorem turn_generic {s : ℝ} {P : Set (ℝ × ℝ)} (contains : range A.chart.point ⊆ P)
    (good : ∀ b, InjOn (fun p => axis b (screenTurn s p)) P) : (A.turn s).chart.Generic := by
  intro b p q _ eq
  rw [A.turn_point s p,A.turn_point s q] at eq ⊢
  exact congrArg (screenTurn s) (good b (contains (mem_range_self p)) (contains (mem_range_self q)) eq)

end WallFrame

namespace CapStretch

variable {V : Type*} [DecidableEq V] {D E : SlicedCycle V} {v : V} (h : CapStretch D E v)
  (A : WallFrame D) (B : WallFrame E)

private theorem retained (pos : A.pos=B.pos) (normal : A.normal=B.normal) (height : A.height=B.height)
    (p : D.Node) : B.sectionPoint (h.keep p)=A.sectionPoint p := by
  simp only [WallFrame.sectionPoint,WallFrame.fraction,h.keep_slice]
  change lineMap (B.pos p.1) (B.pos (E.next p.1))
    ((B.height (D.slice p)-B.normal (B.pos p.1))/(B.normal (B.pos (E.next p.1))-B.normal (B.pos p.1)))=_
  rw [h.next,← pos,← height,← normal]

/-- When the new and former cap levels agree physically, the target-side
section points form the actual two-point cap fiber. Embeddedness excludes
all nonincident edges, even if other vertices share its physical height. -/
noncomputable def collapsed (pos : A.pos=B.pos) (normal : A.normal=B.normal) (height : A.height=B.height) :
    CollapsedCap A.chart B.chart (incoming D v) := by
  have endpoint : B.sectionPoint h.first=B.pos v := by
    have eq : E.next h.first.1=v := (Equiv.congr_fun h.next _).trans (D.next.apply_symm_apply v)
    rw [B.section_end h.first,eq]
    rw [h.first_slice,← height,A.at_vertex,pos,normal,eq]
  have retained (p : D.Node) : B.sectionPoint (h.keep p)=A.sectionPoint p := h.retained A B pos normal height p
  refine ⟨h.splice,fun i => congrArg screen (retained i),h.splice_site,?_,?_⟩
  · change screen (B.sectionPoint h.first)=screen (A.sectionPoint (D.perm (incoming D v)))
    rw [incoming_end,A.section_start,endpoint,pos]
  · intro i same site
    change E.slice i=E.slice h.first at same
    change screen (B.sectionPoint i)=screen (B.sectionPoint h.first) at site
    have eq := screen_height_ext B.transverse site ((B.section_height i).trans
      ((congrArg B.height same).trans (B.section_height h.first).symm))
    rcases B.edge_at_vertex i v (eq.trans endpoint) with start|endAt
    · apply Or.inr
      apply E.node_eq_of_edge_slice
      · change i.1=(h.keep (D.perm (incoming D v))).1
        rw [incoming_end]
        exact start
      · change E.slice i=E.slice (h.keep (D.perm (incoming D v)))
        rw [h.keep_slice,incoming_end,D.start_slice,← h.first_slice,same]
    · apply Or.inl
      apply E.node_eq_of_edge_slice _ same
      exact D.next.eq_symm_apply.mpr ((Equiv.congr_fun h.next i.1).symm.trans endAt)

end CapStretch

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
