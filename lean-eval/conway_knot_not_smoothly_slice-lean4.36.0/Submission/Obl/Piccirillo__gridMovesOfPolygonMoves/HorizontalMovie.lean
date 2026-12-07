import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.HorizontalSamples
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.BoundarySections

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open LeanEval.KnotTheory Set AffineMap

structure HorizontalMovie {V : Type*} (D : SlicedCycle V) (a : V) (T : Type*) [TopologicalSpace T] where
  frame : T → HorizontalFrame D a
  continuous_pos : ∀ v, Continuous (fun t => (frame t).pos v)
  continuous_normal : Continuous (fun t => (frame t).normal)
  continuous_height : ∀ j, Continuous (fun t => (frame t).height j)

namespace HorizontalMovie

variable {V T : Type*} {D : SlicedCycle V} {a : V} [PseudoMetricSpace T] (F : HorizontalMovie D a T)
  (S : Set T) (reg : ∀ t∈S, StrictMono (F.frame t).height)

def on : OrderedMovie V S where
  cycle := D
  point t := (F.frame t).pos
  continuous_point v := (F.continuous_pos v).comp continuous_subtype_val
  embedded t := (F.frame t).embedded
  normal t := (F.frame t).normal
  transverse t := (F.frame t).transverse
  height t := (F.frame t).height
  continuous_height j := (F.continuous_height j).comp continuous_subtype_val
  increasing t := reg t t.property
  at_vertex t := (F.frame t).at_vertex

theorem continuous_sample (p : D.Node) : Continuous (fun t => (F.frame t).sample p) := by
  by_cases x : p.1=a
  · let t := fun z : T => (F.frame z).sample p
    have form (u : T) : t u=(F.frame u).pos a := by
      dsimp only [t]
      rw [D.node_of_width_one (F.frame u).short x,(F.frame u).sample_start]
    exact (F.continuous_pos a).congr (fun u => (form u).symm)
  · let f (t : T) := ((F.frame t).height (D.ord p)-(F.frame t).height (D.level p.1))/
        ((F.frame t).height (D.level (D.next p.1))-(F.frame t).height (D.level p.1))
    have cont : Continuous f := ((F.continuous_height _).sub (F.continuous_height _)).div
      ((F.continuous_height _).sub (F.continuous_height _)) (fun t => (F.frame t).denominator p.1 x)
    have form (t : T) : (F.frame t).sample p = lineMap ((F.frame t).pos p.1) ((F.frame t).pos (D.next p.1)) (f t) := by
      simp [HorizontalFrame.sample,HorizontalFrame.parameter,HorizontalFrame.geometry,CutGeometry.edge,SlicedCycle.physical,x,f]
    simp_rw [form,lineMap_apply_module]
    exact ((continuous_const.sub cont).smul (F.continuous_pos _)).add (cont.smul (F.continuous_pos _))

theorem regular_sample (t : S) (p : D.Node) : (F.frame t).sample p=((F.on S reg).ruler t).sample 0 p := by
  let r := (F.on S reg).ruler t
  by_cases x : p.1=a
  · have eq : p=D.start a := D.node_of_width_one (F.frame t).short x
    rw [eq,(F.frame t).sample_start]
    exact (r.sample_start 0 a).symm
  · have idx : r.ordinal p=D.ord p := r.ordinal_as_ord p
    change _=lineMap ((F.frame t).pos p.1) ((F.frame t).pos (D.next p.1))
      (((F.frame t).height (r.ordinal p)-(F.frame t).height (D.level p.1))/
      ((F.frame t).height (D.level (D.next p.1))-(F.frame t).height (D.level p.1)))
    rw [idx]
    simp [HorizontalFrame.sample,HorizontalFrame.geometry,CutGeometry.edge,HorizontalFrame.parameter,SlicedCycle.physical,x]

noncomputable def sections : BoundarySections (F.on S reg) where
  point t p := screen ((F.frame t).sample p)
  continuous_point p := screen.continuous.comp (F.continuous_sample p)
  agrees t p := congrArg screen (F.regular_sample S reg t p)

theorem tracks_point (u : S) (e : D.Node) (t : T) (s : unitInterval) :
    ((F.sections S reg).tracks u).atHeight e t s=(F.frame t).projected e (D.dir e s) := by
  let r := (F.on S reg).ruler u
  let p : r.cycle.Node := e
  change (1-s.val) • screen ((F.frame t).sample (r.lowNode p))+s.val • screen ((F.frame t).sample (r.highNode p))=_
  rw [← (F.frame t).projected_line e]
  change _=lineMap (screen ((F.frame t).sample e)) (screen ((F.frame t).sample (D.perm e))) (r.cycle.dir p s)
  rw [←r.directed_as_dir]
  by_cases h : r.rises p
  · simp only [HeightRuler.lowNode,HeightRuler.highNode,HeightRuler.directedTime,h,ite_true,lineMap_apply_module]
    rfl
  · simp only [HeightRuler.lowNode,HeightRuler.highNode,HeightRuler.directedTime,h,ite_false,lineMap_apply_module,sub_sub_cancel,add_comm]
    rfl

theorem tracks_regular (u : S) : ((F.sections S reg).tracks u).Regular := by
  let r := (F.on S reg).ruler u
  intro e f ne band
  have lo : r.ordinal (r.lowNode e)=r.ordinal (r.lowNode f) := (Nat.cast_inj (R := ℤ)).mp band
  have hi : r.ordinal (r.highNode e)=r.ordinal (r.highNode f) :=
    (r.high_ordinal e).trans ((congrArg (·+1) lo).trans (r.high_ordinal f).symm)
  refine ⟨?_,?_,?_⟩
  · by_cases eq : r.lowNode e=r.lowNode f
    · exact .inl (fun t => congrArg (fun p => screen ((F.frame t).sample p)) eq)
    · exact .inr (fun t h => eq ((F.frame t).section_injective
        ((r.ordinal_as_ord _).symm.trans (lo.trans (r.ordinal_as_ord _))) h))
  · by_cases eq : r.highNode e=r.highNode f
    · exact .inl (fun t => congrArg (fun p => screen ((F.frame t).sample p)) eq)
    · exact .inr (fun t h => eq ((F.frame t).section_injective
        ((r.ordinal_as_ord _).symm.trans (hi.trans (r.ordinal_as_ord _))) h))
  · intro t s h0 h1 hit
    have eq := ((F.tracks_point S reg u e t s).symm.trans hit).trans (F.tracks_point S reg u f t s)
    exact ne ((F.frame t).open_segments ((r.low_ord e).symm.trans (lo.trans (r.low_ord f))) ⟨h0,h1⟩ eq)

end HorizontalMovie

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
