import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SectionClock

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open Set AffineMap LeanEval.KnotTheory

namespace SlicedCycle

variable {V : Type*} (D : SlicedCycle V)

theorem node_of_width_one {a : V} (one : D.width a=1) {p : D.Node} (eq : p.1=a) : p=D.start a := by
  rcases p with ⟨v,⟨i,hi⟩⟩
  change v=a at eq
  subst v
  apply congrArg (Sigma.mk a)
  apply Fin.ext
  change i=0
  omega

theorem next_of_width_one {a : V} (one : D.width a=1) : D.perm (D.start a)=D.start (D.next a) := by
  change D.advance _=_
  rw [D.advance_end (by change ¬0+1<D.width a; rw [one]; omega)]
  rfl

end SlicedCycle

/-- Ordered cutting planes may coincide along a single edge of coarse
width one. Its normalized clock is the edge parameter itself. -/
structure HorizontalFrame {V : Type*} (D : SlicedCycle V) (a : V) where
  pos : V → R3
  embedded : Function.Injective (fun x : V × Ico (0:ℝ) 1 => lineMap (pos x.1) (pos (D.next x.1)) x.2.val)
  normal : R3 →L[ℝ] ℝ
  transverse : normal depthAxis≠0
  height : ℕ → ℝ
  monotone : Monotone height
  at_vertex : ∀ v, height (D.level v)=normal (pos v)
  short : D.width a=1
  sloped : ∀ e, e≠a → normal (pos (D.next e))≠normal (pos e)
  single : ∀ e, e≠a → e≠D.next a → ∀ j, height j=height (D.level e) → j=D.level e

namespace HorizontalFrame

variable {V : Type*} {D : SlicedCycle V} {a : V} (F : HorizontalFrame D a)

def geometry : CutGeometry V := ⟨D.next,F.pos,F.embedded,F.normal,F.transverse⟩

theorem denominator (e : V) (ne : e≠a) : F.height (D.level (D.next e))-F.height (D.level e)≠0 := by
  rw [F.at_vertex,F.at_vertex]
  exact sub_ne_zero.mpr (F.sloped e ne)

open Classical in
noncomputable def parameter (p : D.Node) (s : ℝ) : ℝ := if p.1=a then s else
  (D.physical F.height p s-F.height (D.level p.1))/(F.height (D.level (D.next p.1))-F.height (D.level p.1))

include F in
theorem flat_ends {p : D.Node} (eq : p.1=a) :
    D.ord p=D.level p.1 ∧ D.ord (D.perm p)=D.level (D.next p.1) := by
  rw [D.node_of_width_one F.short eq,D.next_of_width_one F.short,D.ord_start,D.ord_start]
  exact ⟨rfl,rfl⟩

theorem parameter_bound (p : D.Node) {s : ℝ} (hs : s∈Icc 0 1) : F.parameter p s∈Icc 0 1 := by
  classical
  by_cases e : p.1=a
  · simpa [parameter,e] using hs
  rw [parameter,ite_eq_right e]
  have dz := F.denominator p.1 e
  rcases mem_uIcc.mp (D.physical_bounds F.height F.monotone p hs) with ⟨lo,hi⟩|⟨lo,hi⟩
  · have pos := lt_of_le_of_ne (sub_nonneg.mpr (lo.trans hi)) dz.symm
    exact ⟨div_nonneg (sub_nonneg.mpr lo) pos.le,(div_le_one pos).mpr (sub_le_sub_right hi _)⟩
  · have neg := lt_of_le_of_ne (sub_nonpos.mpr (lo.trans hi)) dz
    exact ⟨div_nonneg_of_nonpos (sub_nonpos.mpr hi) neg.le,(div_le_one_of_neg neg).mpr (sub_le_sub_right lo _)⟩

theorem parameter_height (p : D.Node) (s : ℝ) :
    F.normal (F.geometry.edge p.1 (F.parameter p s))=D.physical F.height p s := by
  classical
  change F.normal (lineMap (F.pos p.1) (F.pos (D.next p.1)) (F.parameter p s))=_
  simp only [lineMap_apply_module,map_add,map_smul,smul_eq_mul,← F.at_vertex]
  by_cases e : p.1=a
  · obtain ⟨u,v⟩ := F.flat_ends e
    simp only [parameter,ite_eq_left e,SlicedCycle.physical,u,v]
  · rw [parameter,ite_eq_right e]
    field_simp [F.denominator p.1 e]
    ring

noncomputable def cut (p : D.Node) {s : ℝ} (hs : s∈Ico 0 1) :
    F.geometry.Cut D.level a (D.formal p s) (D.physical F.height p s) where
  origin := p.1
  clock := F.parameter p s
  bound := F.parameter_bound p (Ico_subset_Icc_self hs)
  owns := D.formal_owns p hs
  at_height := F.parameter_height p s
  on_flat e := by
    obtain ⟨u,v⟩ := F.flat_ends e
    simp only [SlicedCycle.formal,u,v,parameter,ite_eq_left e]
    rfl

theorem only_level (p : D.Node) {s : ℝ} (hs : s∈Icc 0 1) (v : V) (va : v≠a) (vb : v≠D.next a)
    (eq : F.geometry.altitude v=D.physical F.height p s) : D.formal p s=D.level v :=
  D.unique_formal F.height F.monotone p hs (F.single v va vb) (eq.symm.trans (F.at_vertex v).symm)

noncomputable def sample (p : D.Node) : R3 := F.geometry.edge p.1 (F.parameter p 0)

theorem sample_start (v : V) : F.sample (D.start v)=F.pos v := by
  classical
  have zero : F.parameter (D.start v) 0=0 := by
    simp only [parameter,SlicedCycle.physical,zero_mul,add_zero,sub_zero,one_mul,D.ord_start]
    change (if v=a then 0 else (F.height (D.level v)-F.height (D.level v))/_)=0
    simp
  rw [sample,zero]
  exact lineMap_apply_zero _ _

theorem sample_next (p : D.Node) : F.sample (D.perm p)=F.geometry.edge p.1 (F.parameter p 1) := by
  by_cases inside : p.2.val+1<D.width p.1
  · have fst : (D.perm p).1=p.1 := by change (D.advance p).1=_; rw [D.advance_inside inside]
    have ne : p.1≠a := by
      intro eq
      have w : D.width p.1=1 := eq ▸ F.short
      omega
    simp only [sample,parameter,SlicedCycle.physical,fst,ite_eq_right (fun e => ne (fst.symm.trans e)),ite_eq_right ne,
      zero_mul,sub_zero,one_mul,sub_self,zero_add,add_zero]
  · have last : D.perm p=D.start (D.next p.1) := D.advance_end inside
    rw [last,F.sample_start]
    have one : F.parameter p 1=1 := by
      by_cases eq : p.1=a
      · simp [parameter,eq]
      · simp only [parameter,ite_eq_right eq,SlicedCycle.physical,last,D.ord_start,one_mul,sub_self,zero_mul,zero_add]
        exact div_self (F.denominator p.1 eq)
    rw [one]
    exact (lineMap_apply_one _ _).symm

theorem sample_line (p : D.Node) (s : ℝ) : lineMap (F.sample p) (F.sample (D.perm p)) s =
    F.geometry.edge p.1 (F.parameter p s) := by
  have clock : (1-s)*F.parameter p 0+s*F.parameter p 1=F.parameter p s := by
    by_cases eq : p.1=a
    · simp [parameter,eq]
    · simp [parameter,eq,SlicedCycle.physical]; ring
  rw [F.sample_next,sample,←clock]
  simp only [CutGeometry.edge,lineMap_apply_module]
  module

end HorizontalFrame

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
