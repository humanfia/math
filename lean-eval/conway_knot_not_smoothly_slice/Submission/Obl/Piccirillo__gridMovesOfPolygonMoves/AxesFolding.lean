import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.AxesBands
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.StationaryRanks

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.GridAxes

open Set Function Submission.Lib.RectangularDiagrams Submission.Lib.GridMoveCalculus
open Submission.Lib.GridBridgeMovies Submission.Lib.GridBridgeMovies.Bands

noncomputable section

private theorem key_iff_slice (d i j : ℕ) (hd : d<2) (w : ℕ → ℝ) (hi : 0 < w i) (x y : ℝ) :
    key i x < key j y ↔ sliceScore ((2*i+d:ℕ):ℤ) (w i*x) < sliceScore ((2*j+d:ℕ):ℤ) (w j*y) := by
  rcases lt_trichotomy i j with up|rfl|down
  · have h := sliceScore_lt_of_level_lt (x := w i*x) (y := w j*y)
      (show ((2*i+d:ℕ):ℤ) < ((2*j+d:ℕ):ℤ) by omega)
    exact ⟨fun _ => h,fun _ => key_separated up _ _⟩
  · have parity : ((2*i+d:ℕ):ℤ)%4<2 ↔ Even i := by rw [Nat.even_iff]; omega
    rw [sliceScore_lt_iff]
    by_cases h : Even i
    · rw [key_lt_even h,ite_eq_left (parity.mpr h),mul_lt_mul_iff_right₀ hi]
    · rw [key_lt_odd h,ite_eq_right (mt parity.mp h),mul_lt_mul_iff_right₀ hi]
  · have h := sliceScore_lt_of_level_lt (x := w j*y) (y := w i*x)
      (show ((2*j+d:ℕ):ℤ) < ((2*i+d:ℕ):ℤ) by omega)
    exact ⟨fun h' => (h'.asymm (key_separated down _ _)).elim,fun h' => (h.asymm h').elim⟩

variable (G : Grid) (k : ℕ)

private def rowOf : Axis G k → G.Slot
  | .inl r => r
  | .inr (_,m) => m.1

private def colOf : Axis G k → G.Slot
  | .inl c => c
  | .inr (_,m) => strandColumn G m

private def rowFactor (k i : ℕ) : ℝ := 1-((2*i:ℕ):ℝ)/(oddSize k).val
private def colFactor (k i : ℕ) : ℝ := ((2*i+1:ℕ):ℝ)/(oddSize k).val

private theorem even_score (t : unitInterval) (a : Axis G k) :
    ((ruler G).sampling (oddSize k)).row.score false t (evenLabel G k a) =
      sliceScore (2*evenBand G k a:ℕ) (rowFactor k (evenBand G k a)*(rowOf G k a).val) := by
  have score (j : Fin (k+1)) (m : Strand G) :
      ((ruler G).sampling (oddSize k)).row.score false t (evenNode G k j m) =
        sliceScore (2*j.val:ℕ) (rowFactor k j.val*m.1.val) := by
    have bound : 2*j.val ≤ (oddSize k).val := by change _ ≤ 2*k+1; have := j.isLt; omega
    change sliceScore ((mesh G _).slice (sectionNode G _ (2*j.val) m))
      (((ruler G).meshPoint _ t (sectionNode G _ (2*j.val) m)).2) = _
    rw [section_level G _ bound,section_point G _ t bound]
    rfl
  rcases a with r|⟨j,m⟩
  · exact score 0 (r,true)
  · exact score j.succ m

private theorem odd_score (t : unitInterval) (a : Axis G k) :
    ((ruler G).sampling (oddSize k)).col.score true t (oddLabel G k a) =
      sliceScore (2*oddBand G k a+1:ℕ) (colFactor k (oddBand G k a)*(colOf G k a).val) := by
  have score (j : Fin (k+1)) (m : Strand G) :
      ((ruler G).sampling (oddSize k)).col.score true t (oddNode G k j m) =
        sliceScore (2*j.val+1:ℕ) (colFactor k j.val*(strandColumn G m).val) := by
    have bound : 2*j.val+1 ≤ (oddSize k).val := by change _ ≤ 2*k+1; have := j.isLt; omega
    change sliceScore ((mesh G _).slice (sectionNode G _ (2*j.val+1) m))
      (((ruler G).meshPoint _ t (sectionNode G _ (2*j.val+1) m)).1) = _
    rw [section_level G _ bound,section_point G _ t bound]
    rfl
  rcases a with c|⟨j,m⟩
  · simpa only [oddLabel,oddBand,colOf,Fin.val_last,strandColumn,ite_true,Equiv.symm_apply_apply] using
      score (Fin.last k) (G.xRow c,true)
  · exact score j.castSucc m

private def slotValue (i : G.Slot) : ℝ := i.val

private theorem band_row_lt (t : unitInterval) {a b : Axis G k} (h :
    Fold.stationaryX (slotValue G) k a < Fold.stationaryX (slotValue G) k b) :
    ((ruler G).sampling (oddSize k)).row.score false t (evenLabel G k a) <
      ((ruler G).sampling (oddSize k)).row.score false t (evenLabel G k b) := by
  have keyval (e : Axis G k) : Fold.stationaryX (slotValue G) k e =
      key (evenBand G k e) (rowOf G k e).val := by rcases e with r|⟨j,m⟩ <;> rfl
  have bound : 2*evenBand G k a < (oddSize k).val := by
    rcases a with r|⟨j,m⟩
    · exact (oddSize k).2
    · change 2*(j.val+1)<2*k+1; have := j.isLt; omega
  have pos : 0 < rowFactor k (evenBand G k a) := sub_pos.mpr
    ((div_lt_one (by exact_mod_cast (oddSize k).2)).mpr (by exact_mod_cast bound))
  rw [keyval,keyval] at h
  rw [even_score,even_score]
  simpa only [Nat.add_zero] using (key_iff_slice 0 _ _ (by decide) (rowFactor k) pos _ _).mp h

private theorem band_col_lt (t : unitInterval) {a b : Axis G k} (h :
    Fold.stationaryY (bandInc G) (slotValue G) k a < Fold.stationaryY (bandInc G) (slotValue G) k b) :
    ((ruler G).sampling (oddSize k)).col.score true t (oddLabel G k a) <
      ((ruler G).sampling (oddSize k)).col.score true t (oddLabel G k b) := by
  have keyval (e : Axis G k) : Fold.stationaryY (bandInc G) (slotValue G) k e =
      key (oddBand G k e) (colOf G k e).val := by
    rcases e with c|⟨j,m⟩
    · rfl
    · exact congrArg (fun v : G.Slot => key j.val v.val) (band_owner G m)
  rw [keyval,keyval] at h
  rw [odd_score,odd_score]
  apply (key_iff_slice 1 _ _ (by decide) (colFactor k) _ _ _).mp h
  exact div_pos (by exact_mod_cast (Nat.succ_pos _)) (by exact_mod_cast (oddSize k).2)

private theorem band_grid {n : ℕ+} (c : (mesh G (oddSize k)).Columns ≃ Fin n.val)
    (r : (mesh G (oddSize k)).Rows ≃ Fin n.val) :
    (diagram (bandInc G) k).grid ((evenEquiv G k).trans r) ((oddEquiv G k).trans c) =
      ((mesh G (oddSize k)).incidence.grid c r).transpose := by
  rw [Incidence.grid_transpose]
  apply eq_of_marks
  · rfl
  intro b
  rw [Incidence.marks_grid,Incidence.marks_grid]
  ext p
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨evenLabel G k a,Prod.ext rfl (congrArg (fun q => (c q).val) (band_incidence G k b a))⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨v,rfl⟩ := (evenEquiv G k).surjective a
    exact ⟨v,Prod.ext rfl (congrArg (fun q => (c q).val) (band_incidence G k b v).symm)⟩

/-- Every odd uniform mesh on the two-line presentation returns a grid
equivalent to the original, independently of tie breaking or fineness. -/
theorem odd_mesh_moves (t : unitInterval) : Relation.EqvGen Move G ((ruler G).grid (oddSize k) t true) := by
  obtain ⟨n,c,r,hc,hr,shape⟩ := (ruler G).grid_ranks (oddSize k) t true
  have mono : StrictMono (slotValue G) := by
    intro i j lt
    change (i.val:ℝ) < j.val
    exact_mod_cast lt
  have refines : Refines (slotValue G) (Equiv.refl G.Slot) := fun _ _ lt => mono.lt_iff_lt.mp lt
  have hc' : Refines (Fold.stationaryX (slotValue G) k) ((evenEquiv G k).trans r) :=
    fun a b h => hr _ _ (band_row_lt G k t h)
  have hr' : Refines (Fold.stationaryY (bandInc G) (slotValue G) k) ((oddEquiv G k).trans c) :=
    fun a b h => hc _ _ (band_col_lt G k t h)
  have path := stationary_fold_of_ranks (N := G.size) (P := n) (bandInc G) _ _
    mono.injective mono.injective refines refines k _ _ hc' hr'
  rw [band_grid] at path
  rw [shape]
  exact transpose_moves path

end

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.GridAxes
