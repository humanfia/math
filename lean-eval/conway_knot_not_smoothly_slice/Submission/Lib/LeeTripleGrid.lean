-- Adapted from: here:o044
import Submission.Lib.LeeTriple
import Submission.Lib.LeeTripleGrid.Outer

/-! Circle charts for the full three-letter Lee cube, obtained by closing the
five boundary matchings in the exterior of a three-column strip. -/

namespace Submission.Lib.LeeTripleGrid
namespace Strip

open Submission.Lib.RibbonPresentation Submission.Lib.LeeTriple Submission.Lib.LeeMovieRank
open scoped Classical
variable (b : Strip)

def genIndex (s : Bool) (r : Fin 3) : Fin b.n :=
  ⟨b.left + Grid.generator s r + 1, by
    have := b.fits
    have : Grid.generator s r ≤ 1 := by unfold Grid.generator; cases s ^^ decide (r = 1) <;> decide
    omega⟩

def front (s : Bool) : Front := ⟨b.n,b.w,b.genIndex s 0,b.genIndex s 1⟩

theorem front_diagram (s : Bool) : (b.front s).diagram = b.diagram s := by cases s <;> rfl

theorem front_swap (s : Bool) : (b.front s).swap = b.front (!s) := by cases s <;> rfl

theorem covers_front (F : Front) (h : F.Valid) : ∃ (b : Strip) (s : Bool), b.front s = F := by
  obtain ⟨n,w,⟨i,hi⟩,⟨j,hj⟩⟩ := F
  obtain ⟨_,hpos,kpos,hadj⟩ := h
  change 0 < i at hpos
  change 0 < j at kpos
  change i+1 = j ∨ j+1 = i at hadj
  rcases hadj with h | h
  · let b : Strip := ⟨n,i-1,by omega,w⟩
    refine ⟨b,false,?_⟩
    unfold front genIndex
    congr 1 <;> apply Fin.ext
    · change i-1+0+1 = i; omega
    · change i-1+1+1 = j; omega
  · let b : Strip := ⟨n,j-1,by omega,w⟩
    refine ⟨b,true,?_⟩
    unfold front genIndex
    congr 1 <;> apply Fin.ext
    · change j-1+1+1 = i; omega
    · change j-1+0+1 = j; omega

def maskOf (f : Fin 3 → Bool) : Grid.Mask := ⟨(f 0).toNat + 2*(f 1).toNat + 4*(f 2).toNat, by
  have hb (k : Fin 3) : (f k).toNat ≤ 1 := by cases f k <;> decide
  have := hb 0; have := hb 1; have := hb 2; omega⟩

theorem mask_bit : ∀ v : Grid.Mask, maskOf (Grid.bit v) = v := by decide
theorem bit_mask : ∀ (f : Fin 3 → Bool) (r : Fin 3), Grid.bit (maskOf f) r = f r := by decide

def resChart (s : Bool) : Grid.Mask × b.ExtRes ≃ Resolution (b.diagram s) where
  toFun u := b.bits s u.1 u.2
  invFun u := (maskOf (fun r => u (b.localRow r)),fun j => u (b.tailRow j))
  left_inv := by rintro ⟨v,t⟩; simp [b.bits_local,b.bits_tail,mask_bit]
  right_inv u := by
    funext j
    change b.bits s (maskOf (fun r => u (b.localRow r))) (fun r => u (b.tailRow r)) j = u j
    apply b.rows _ _ j
    · intro r
      rw [b.bits_local,bit_mask]
    · exact fun r => b.bits_tail ..

abbrev State (s : Bool) := (u : Grid.Mask × b.ExtRes) × (b.CircleView s u.1 u.2 → Bool)

/-- Reindex full enhancements by local mask, exterior bits and labels on
the matched exterior circles and the optional free circle. -/
noncomputable def enhancementChart (s : Bool) : b.State s ≃ Enhancement (b.diagram s) :=
  (b.resChart s).sigmaCongr (fun u => (b.circleChart s u.1 u.2).symm.arrowCongr (Equiv.refl Bool))

theorem chart_bits (s : Bool) (a : b.State s) :
    (b.enhancementChart s a).1 = b.bits s a.1.1 a.1.2 := rfl

theorem chart_label (s : Bool) (a : b.State s) (p : b.Pt) :
    (b.enhancementChart s a).2 (circleOf _ p) = a.2 (b.nodeView s a.1.1 a.1.2 p) := rfl

end Strip
end Submission.Lib.LeeTripleGrid
