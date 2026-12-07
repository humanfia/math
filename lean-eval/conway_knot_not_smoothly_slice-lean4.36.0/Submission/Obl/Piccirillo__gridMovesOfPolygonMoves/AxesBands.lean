import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.AxesSections
import Submission.Lib.GridBridgeMovies.Bands

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.GridAxes

open Set Submission.Lib.RectangularDiagrams Submission.Lib.GridMoveCalculus
open Submission.Lib.GridBridgeMovies

noncomputable section

def oddSize (k : ℕ) : ℕ+ := ⟨2*k+1,by omega⟩

variable (G : Grid) (k : ℕ)

abbrev bandInc := (incidence G).transpose
abbrev Axis := BandAxis G.Slot G.Slot k

theorem band_owner (m : Strand G) : (bandInc G).markRow m.2 m.1 = strandColumn G m := by
  obtain ⟨r,b⟩ := m
  cases b <;> rfl

def evenNode (j : Fin (k+1)) (m : Strand G) : (mesh G (oddSize k)).Rows :=
  ⟨sectionNode G (oddSize k) (2*j.val) m,by
    rw [section_level G _ (show 2*j.val ≤ 2*k+1 by have := j.isLt; omega)]
    omega⟩

def oddNode (j : Fin (k+1)) (m : Strand G) : (mesh G (oddSize k)).Columns :=
  ⟨sectionNode G (oddSize k) (2*j.val+1) m,by
    rw [section_level G _ (show 2*j.val+1 ≤ 2*k+1 by have := j.isLt; omega)]
    omega⟩

def evenLabel : Axis G k → (mesh G (oddSize k)).Rows
  | .inl r => evenNode G k 0 (r,true)
  | .inr (j,m) => evenNode G k j.succ m

def oddLabel : Axis G k → (mesh G (oddSize k)).Columns
  | .inl c => oddNode G k (Fin.last k) (G.xRow c,true)
  | .inr (j,m) => oddNode G k j.castSucc m

theorem even_colAt (j : Fin (k+1)) (m : Strand G) : evenLabel G k (Bands.colAt j m) = evenNode G k j m := by
  induction j using Fin.cases with
  | zero =>
    rw [Bands.colAt_zero]
    apply Subtype.ext
    change sectionNode G _ 0 _ = sectionNode G _ 0 _
    rw [section_zero,section_zero]
  | succ i => rw [Bands.colAt_succ]; rfl

theorem odd_rowAt (j : Fin (k+1)) (m : Strand G) :
    oddLabel G k (Bands.rowAt (bandInc G) j m) = oddNode G k j m := by
  induction j using Fin.lastCases with
  | last =>
    rw [Bands.rowAt_last]
    apply Subtype.ext
    change sectionNode G (oddSize k) (oddSize k).val _ = sectionNode G (oddSize k) (oddSize k).val _
    rw [section_last,section_last,band_owner]
    simp [strandColumn]
  | cast i => rw [Bands.rowAt_castSucc]; rfl

def evenBand : Axis G k → ℕ
  | .inl _ => 0
  | .inr (j,_) => j.val+1

def oddBand : Axis G k → ℕ
  | .inl _ => k
  | .inr (j,_) => j.val

theorem evenSlice (a : Axis G k) :
    (mesh G (oddSize k)).slice (evenLabel G k a).val = (2*(evenBand G k a):ℕ) := by
  rcases a with r|⟨j,m⟩
  · exact section_level G _ (show 0≤2*k+1 by omega) _
  · exact section_level G _ (show 2*(j.val+1)≤2*k+1 by have := j.isLt; omega) _

theorem oddSlice (a : Axis G k) :
    (mesh G (oddSize k)).slice (oddLabel G k a).val = (2*(oddBand G k a)+1:ℕ) := by
  rcases a with c|⟨j,m⟩
  · exact section_level G _ (le_refl (2*k+1)) _
  · exact section_level G _ (show 2*j.val+1≤2*k+1 by have := j.isLt; omega) _

private theorem even_injective : Function.Injective (evenLabel G k) := by
  intro a b eq
  have lev := congrArg (fun p : (mesh G (oddSize k)).Rows => (mesh G (oddSize k)).slice p.val) eq
  change (mesh G _).slice _ = (mesh G _).slice _ at lev
  rw [evenSlice,evenSlice] at lev
  have bands : evenBand G k a = evenBand G k b := by omega
  have src := congrArg (fun p : (mesh G (oddSize k)).Rows => p.val.1.1) eq
  rcases a with r|⟨i,m⟩ <;> rcases b with q|⟨j,l⟩
  · change (sectionNode G (oddSize k) 0 _).1.1 = (sectionNode G (oddSize k) 0 _).1.1 at src
    rw [section_zero,section_zero] at src
    exact congrArg Sum.inl (Sum.inl.inj src)
  · simp [evenBand] at bands
  · simp [evenBand] at bands
  · change i.val+1=j.val+1 at bands
    obtain rfl : i=j := Fin.ext (by omega)
    have hi : 2*(i.val+1)<(oddSize k).val := by change _ < 2*k+1; have := i.isLt; omega
    change (sectionNode G (oddSize k) (2*(i.val+1)) m).1.1 = (sectionNode G _ (2*(i.val+1)) l).1.1 at src
    rw [section_source G _ (by omega) hi,section_source G _ (by omega) hi] at src
    rw [strandSource_injective G src]

private theorem odd_injective : Function.Injective (oddLabel G k) := by
  intro a b eq
  have lev := congrArg (fun p : (mesh G (oddSize k)).Columns => (mesh G (oddSize k)).slice p.val) eq
  change (mesh G _).slice _ = (mesh G _).slice _ at lev
  rw [oddSlice,oddSlice] at lev
  have bands : oddBand G k a = oddBand G k b := by omega
  have src := congrArg (fun p : (mesh G (oddSize k)).Columns => p.val.1.1) eq
  rcases a with c|⟨i,m⟩ <;> rcases b with d|⟨j,l⟩
  · change (sectionNode G (oddSize k) (oddSize k).val _).1.1 =
      (sectionNode G (oddSize k) (oddSize k).val _).1.1 at src
    rw [section_last,section_last] at src
    exact congrArg Sum.inl (by simpa [strandColumn,base,SlicedCycle.start] using src)
  · change k=j.val at bands
    omega
  · change i.val=k at bands
    omega
  · change i.val=j.val at bands
    obtain rfl : i=j := Fin.ext bands
    have hi : 2*i.val+1<(oddSize k).val := by change _ < 2*k+1; have := i.isLt; omega
    change (sectionNode G (oddSize k) (2*i.val+1) m).1.1 = (sectionNode G _ (2*i.val+1) l).1.1 at src
    rw [section_source G _ (by omega) hi,section_source G _ (by omega) hi] at src
    rw [strandSource_injective G src]

private theorem even_surjective : Function.Surjective (evenLabel G k) := by
  intro p
  obtain ⟨i,bound,m,eq⟩ := cover_sections G _ p.val
  have lev := section_level G _ bound m
  rw [eq] at lev
  have parity := p.property
  change i ≤ 2*k+1 at bound
  let j : Fin (k+1) := ⟨i/2,by omega⟩
  have time : 2*j.val=i := by dsimp [j]; omega
  refine ⟨Bands.colAt j m,?_⟩
  rw [even_colAt]
  exact Subtype.ext ((congrArg (fun v => sectionNode G (oddSize k) v m) time).trans eq)

private theorem odd_surjective : Function.Surjective (oddLabel G k) := by
  intro p
  obtain ⟨i,bound,m,eq⟩ := cover_sections G _ p.val
  have lev := section_level G _ bound m
  rw [eq] at lev
  have parity := p.property
  change i ≤ 2*k+1 at bound
  let j : Fin (k+1) := ⟨i/2,by omega⟩
  have time : 2*j.val+1=i := by dsimp [j]; omega
  refine ⟨Bands.rowAt (bandInc G) j m,?_⟩
  rw [odd_rowAt]
  exact Subtype.ext ((congrArg (fun v => sectionNode G (oddSize k) v m) time).trans eq)

def evenEquiv : Axis G k ≃ (mesh G (oddSize k)).Rows :=
  Equiv.ofBijective (evenLabel G k) ⟨even_injective G k,even_surjective G k⟩

def oddEquiv : Axis G k ≃ (mesh G (oddSize k)).Columns :=
  Equiv.ofBijective (oddLabel G k) ⟨odd_injective G k,odd_surjective G k⟩

private theorem adjacent_pair (j : Fin (k+1)) (m : Strand G) :
    (mesh G (oddSize k)).incidence.transpose.markRow m.2 (evenNode G k j m) = oddNode G k j m := by
  apply Subtype.ext
  have hj : 2*j.val < (oddSize k).val := by change _ < 2*k+1; have := j.isLt; omega
  rcases m with ⟨r,b⟩
  cases b
  · exact section_forward G _ hj r
  · apply (mesh G (oddSize k)).perm.symm_apply_eq.mpr
    exact (section_backward G _ hj r).symm

private theorem intermediate_pair (j : Fin k) (m : Strand G) :
    (mesh G (oddSize k)).incidence.transpose.markRow (!m.2) (evenNode G k j.succ m) =
      oddNode G k j.castSucc m := by
  apply Subtype.ext
  have hj : 2*j.val+1 < (oddSize k).val := by change _ < 2*k+1; have := j.isLt; omega
  have time : 2*j.succ.val = 2*j.val+1+1 := by simp [Nat.mul_add]
  rcases m with ⟨r,b⟩
  cases b
  · apply (mesh G (oddSize k)).perm.symm_apply_eq.mpr
    change sectionNode G (oddSize k) (2*j.succ.val) (r,false) = _
    rw [time]
    exact (section_forward G _ hj r).symm
  · change (mesh G (oddSize k)).perm (sectionNode G _ (2*j.succ.val) (r,true)) = _
    rw [time]
    exact section_backward G _ hj r

/-- The folded stationary bands and the real spatial slices have the same
oriented incidences. Even sections are the columns of the transposed grid. -/
theorem band_incidence (b : Bool) (a : Axis G k) :
    (mesh G (oddSize k)).incidence.transpose.markRow b (evenLabel G k a) =
      oddLabel G k (((Bands.diagram (bandInc G) k).markRow b) a) := by
  rw [Bands.diagram_mark]
  rcases a with r|⟨j,m⟩
  · let m : Strand G := (r,b)
    change (mesh G (oddSize k)).incidence.transpose.markRow m.2 (evenLabel G k (.inl m.1)) =
      oddLabel G k (Bands.mark (bandInc G) m.2 (.inl m.1))
    rw [← Bands.colAt_zero (k := k) m,Bands.mark_colAt,even_colAt,odd_rowAt]
    exact adjacent_pair G k _ _
  · by_cases atMark : b=m.2
    · subst b
      rw [← Bands.colAt_succ j m,Bands.mark_colAt,even_colAt,odd_rowAt]
      exact adjacent_pair G k _ _
    · have opposite (a b : Bool) (ne : a≠b) : a=(!b) := by cases a <;> cases b <;> simp_all
      rw [opposite _ _ atMark,Bands.mark_intermediate]
      exact intermediate_pair G k j m

end

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.GridAxes
