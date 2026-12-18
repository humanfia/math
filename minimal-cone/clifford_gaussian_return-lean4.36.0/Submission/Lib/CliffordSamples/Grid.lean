import Submission.Lib.CliffordSamples.Kernel

/-! # Restrict the quantified arrays to actual finite vectors -/
open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordJacobi Set
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordSamples

abbrev Key := Point × Word
abbrev Grid := Finset Key

/-- The coordinates through order three at one point. -/
def third (p : Point) : Grid :=
  {(p,[])} ∪
  (Finset.univ.image fun i => (p,[i])) ∪
  (Finset.univ.image fun i : Option Idx × Option Idx => (p,[i.1,i.2])) ∪
  (Finset.univ.image fun i : Option Idx × Option Idx × Option Idx =>
    (p,[i.1,i.2.1,i.2.2]))

theorem in_third (p : Point) {w : Word} (hw : w.length ≤ 3) : (p,w) ∈ third p := by
  rcases w with _ | ⟨i, _ | ⟨j, _ | ⟨k, _ | ⟨l,w⟩⟩⟩⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_singleton_self _)))
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _,rfl⟩)))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩))
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,j,k),Finset.mem_univ _,rfl⟩)
  · simp at hw; omega

def keys : Test → Grid
  | .inl (.scale p a _ _) => {(rescale a p,[]),(p,[])}
  | .inl (.block x y s _ _) => {((x,s),[]),((y,s),[])}
  | .inl (.odd p _) => {((swap p.1,p.2),[]),(p,[])}
  | .inl (.taylor p q w _ _) => {(p,w),(q,w)} ∪
      (Finset.univ.image fun i : Option Idx => (p,i::w))
  | .inr q => third q.1

def windowGrid (d : Challenge) (W : Window) : Grid :=
  insert (d.point.1,[]) (W.tests.biUnion keys)

/-- Each entry of a finite vector comes with its prescribed interval. -/
abbrev Vector (B : Budget) (G : Grid) :=
  (i : G) → Icc (-(B i.val.1 i.val.2 : ℝ)) (B i.val.1 i.val.2 : ℝ)

variable {G : Grid} {B : Budget} {A : Data}

def extend (a : Vector B G) : Data :=
  fun p w => if h : (p,w) ∈ G then (a ⟨(p,w),h⟩).1 else 0

theorem extend_box (a : Vector B G) : extend a ∈ box B := by
  intro p w
  rw [extend]
  split_ifs with h
  · exact abs_le.mpr (a ⟨_,h⟩).property
  · rw [abs_zero]
    exact (B p w).coe_nonneg

def restrict (G : Grid) (h : A ∈ box B) : Vector B G :=
  fun i => ⟨A i.val.1 i.val.2,abs_le.mp (h _ _)⟩

theorem recover {p : Point} {w : Word} (h : A ∈ box B) (hk : (p,w) ∈ G) :
    extend (restrict G h) p w = A p w := by
  rw [extend,dite_eq_left hk]
  rfl

theorem same_error {K : Budget} (h : A ∈ box B) {i : Sample}
    (hg : keys (.inl i) ⊆ G) : error K (extend (restrict G h)) i = error K A i := by
  cases i with
  | scale p a _ _ =>
    rw [error,error,recover h (hg (by simp [keys])),recover h (hg (by simp [keys]))]
  | block x y s _ _ =>
    rw [error,error,recover h (hg (by simp [keys])),recover h (hg (by simp [keys]))]
  | odd p _ =>
    rw [error,error,recover h (hg (by simp [keys])),recover h (hg (by simp [keys]))]
  | taylor p q w _ _ =>
    have he (i : Option Idx) : extend (restrict G h) p (i::w) = A p (i::w) :=
      recover h (hg (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))
    rw [error,error,recover h (hg (by simp [keys])),recover h (hg (by simp [keys]))]
    simp only [slope_apply, he]

def agrees (a b : Table) : Prop := ∀ w : Word, w.length ≤ 3 → a w = b w

theorem third_agrees {p : Point} (h : A ∈ box B) (hg : third p ⊆ G) :
    agrees (extend (restrict G h) p) (A p) :=
  fun _ hw => recover h (hg (in_third _ hw))

theorem match_gradient {a b : Table} (h : agrees a b) : gradient a = gradient b :=
  funext fun i => h [some i] (by simp)

theorem match_tri {a b c d e f : Table} (ha : agrees a d)
    (hb : agrees b e) (hc : agrees c f) : tri a b c = tri d e f := by
  have eq (i j : Idx) := hc [some i,some j] (by simp)
  simp only [tri,match_gradient ha,match_gradient hb,hc [none] (by simp),eq]

theorem match_linear {a b c d : Table}
    (ha : ∀ w : Word, w.length ≤ 2 → a w = c w)
    (hb : ∀ w : Word, w.length ≤ 2 → b w = d w) :
    linearPart a b = linearPart c d := by
  have hg : gradient a = gradient c := funext fun i => ha [some i] (by simp)
  have hh : gradient b = gradient d := funext fun i => hb [some i] (by simp)
  have eq₁ (i j : Idx) := ha [some i,some j] (by simp)
  have eq₂ (i j : Idx) := hb [some i,some j] (by simp)
  simp only [linearPart,tri,hg,hh,ha [none] (by simp),hb [none] (by simp),eq₁,eq₂]

theorem match_jacobi {a b c d : Table} (ha : agrees a c)
    (hb : agrees b d) : jacobi a b = jacobi c d := by
  have h₁ (w : Word) (hw : w.length ≤ 2) := ha w (by omega)
  have h₂ (w : Word) (hw : w.length ≤ 2) := hb w (by omega)
  have h₃ : normalPart a = normalPart c := by
    apply Finset.sum_congr rfl
    intro i _
    rw [match_gradient ha,match_linear h₁ (show ∀ w : Word, w.length ≤ 2 →
      (fun z => a (z ++ [some i])) w = (fun z => c (z ++ [some i])) w from
        fun w hw => ha _ (by simp; omega))]
  rw [jacobi,jacobi,match_gradient ha,match_linear h₁ h₂,hb [] (by simp),h₃]

theorem same_base (h : A ∈ box B) {i : Test} (hg : keys i ⊆ G) :
    base B (extend (restrict G h)) i = base B A i := by
  cases i with
  | inl t => exact same_error h hg
  | inr q =>
    have ha := third_agrees (p := q.1) h hg
    simp only [base,margin,ha [] (by simp),match_gradient ha,polynomial,match_tri ha ha ha]

theorem same_score_left {d : Challenge} {W : Window} (h : A ∈ box B)
    (hg : windowGrid d W ⊆ G) {i : Test} (hi : i ∈ W.tests) (Y : Data) :
    score d (extend (restrict G h)) Y i = score d A Y i := by
  have hp := recover h (hg (Finset.mem_insert_self _ _))
  rw [score,score,hp]
  cases i with
  | inl t => rfl
  | inr q =>
    have hk : keys (.inr q) ⊆ G := fun _ hm =>
      hg (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨_,hi,hm⟩))
    have ha := third_agrees (p := q.1) h hk
    rw [discrepancy,discrepancy, match_jacobi ha (show agrees (Y q.1) (Y q.1)
      from fun _ _ => rfl), ha [] (by simp)]

theorem same_score_right {d : Challenge} {W : Window} {Y : Data} (h : Y ∈ box d.bounds)
    {i : Test} (hi : i ∈ W.tests) :
    score d A (extend (restrict (windowGrid d W) h)) i = score d A Y i := by
  have hk : keys i ⊆ windowGrid d W := fun _ hm =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨_,hi,hm⟩)
  rw [score,score]
  cases i with
  | inl t => rw [discrepancy, discrepancy, same_error h hk]
  | inr q =>
    have hy := third_agrees (p := q.1) h hk
    rw [discrepancy,discrepancy,match_jacobi (show agrees (A q.1) (A q.1)
      from fun _ _ => rfl) hy]

def finiteExclusion (d : Challenge) (W : Window) (A : Data) : Prop :=
  ∀ v : Vector d.bounds (windowGrid d W), d.size ≤ |extend v d.point.1 []| →
    ∃ i ∈ W.tests, W.gap ≤ score d A (extend v) i

theorem finite_exclusion_iff {d : Challenge} {W : Window} :
    finiteExclusion d W A ↔ excludes d W A := by
  constructor
  · intro he Y hy
    let v := restrict (windowGrid d W) hy.1
    have hp : extend v d.point.1 [] = Y d.point.1 [] := recover hy.1 (Finset.mem_insert_self _ _)
    obtain ⟨i,hi,hg⟩ := he v (by rw [hp]; exact hy.2)
    refine ⟨i,hi,?_⟩
    rw [← same_score_right hy.1 hi]
    exact hg
  · exact fun he v hv => he (extend v) ⟨extend_box v,hv⟩

abbrev Request := Test ⊕ Challenge

def grid (x : X) (W : Challenge → Window) (S : Finset Request) : Grid :=
  insert ((x,1),[]) (S.biUnion (Sum.elim keys (fun d => windowGrid d (W d))))

def check (B : Budget) (W : Challenge → Window) (ε : ℝ) (A : Data) : Request → Prop
  | .inl t => base B A t ≤ ε
  | .inr d => finiteExclusion d (W d) A

/-- One finite problem. The unknown is a vector on a finite grid.
Each kernel comparison quantifies over a second finite vector. -/
def problem (x : X) (B : Budget) (W : Challenge → Window) (S : Finset Request) (ε : ℝ) : Prop :=
  ∃ a : Vector B (grid x W S), |extend a (x,1) []| ≤ ε ∧
    ∀ i ∈ S, check B W ε (extend a) i

theorem restrict_problem {x : X} {W : Challenge → Window} {S : Finset Request} {ε : ℝ}
    (h : A ∈ box B) (hx : |A (x,1) []| ≤ ε)
    (he : ∀ i ∈ S, check B W ε A i) : problem x B W S ε := by
  let G := grid x W S
  refine ⟨restrict G h, ?_, fun i hi => ?_⟩
  · rwa [recover h (show ((x,1),[]) ∈ G from Finset.mem_insert_self _ _)]
  have hs : (Sum.elim keys (fun d => windowGrid d (W d))) i ⊆ G := fun _ hm =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨_,hi,hm⟩)
  cases i with
  | inl i =>
    rw [check,same_base h hs]
    exact he _ hi
  | inr d =>
    intro v hv
    obtain ⟨i,hi',hg⟩ := he _ hi v hv
    exact ⟨i,hi',by rwa [same_score_left (d := d) (W := W d) h hs hi']⟩

end Submission.Lib.CliffordSamples
