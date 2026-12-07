import Mathlib
import ChallengeDeps
import Submission.Lib.KirbyReparam
import Submission.Lib.KirbyStage
import Submission.Lib.PantsBlock
import Submission.Obl.Piccirillo__collarMoveAcrossCappedPants.Sweep

namespace Submission.Obl.Piccirillo__collarMoveAcrossCappedPants

open Set LeanEval.KnotTheory
open Submission.Lib.KnotTrace Submission.Lib.KirbyStage
open Submission.Lib.PantsBlock (Chart)
open Submission.Obl.Piccirillo__existsCollaredSliceDisk

private theorem realize_far {P : Chart} {S : Set TraceSpace} (s : Stage (P.tube 1) S)
    {p : Q} (hp : p ∈ domain) (hr : 3/2 ≤ radius (p.1.1-green)) :
    realize s p = s.base (P.coord p.1,-p.2) := by
  have b := baseCoord_far hp hr
  have h : 1-radius (hand (bend p)).1 = -p.2 := congrArg Prod.snd b
  rw [realize_base s (show p ∈ basePart from ⟨hp,by linarith [hp.2.1.1]⟩)]
  change s.base (floorMap P (baseCoord (bend p))) = _
  rw [b]; rfl

private theorem ends_far {u : Plane} (hu : u ∈ circle1) {w : ℝ} (hw : w ∈ Icc (-(1/16)) (1/16))
    (y d : ℝ) : 3/2 ≤ radius ((cuff 0 u w y d).1.1-green) ∧
      3/2 ≤ radius ((cuff 1 u w y d).1.1-green) := by
  have pos : 0 < 1+w := by linarith [hw.1]
  have pos' : 0 < 4+w := by linarith [hw.1]
  have bg : radius (blue-green) = 4 := by norm_num [blue,green,radius]
  have g : radius green = 2 := by norm_num [green,radius]
  have old : (cuff 0 u w y d).1.1 = blue + (1+w) • u := by simp [cuff,center,blue]
  have new_ : (cuff 1 u w y d).1.1 = (4+w) • u := by
    simp [cuff,center,show ((0:ℝ), (0:ℝ)) = (0:Plane) from rfl,show 1+w+3=4+w by ring]
  rw [old,new_]
  have a := rad_tri blue (blue + (1+w) • u) green
  rw [bg,rad_sub_comm blue _,add_sub_cancel_left,radius_smul,mem_circle.mp hu,abs_of_pos pos,mul_one] at a
  have b := rad_add ((4+w) • u - green) green
  rw [sub_add_cancel,radius_smul,mem_circle.mp hu,abs_of_pos pos',mul_one,g] at b
  constructor <;> linarith [hw.1,hw.2]

theorem move (P : Chart) : CollarMove (P.tube 1) (P.tube 0) (Submission.Lib.KirbyReparam.reflectedTube (P.tube 2)) := by
  intro S s
  obtain ⟨g,K,kc,kw,fix,gs,gi,depth_eq,action⟩ := planar_motion
  obtain ⟨e,he⟩ := transport_motion s g gs gi kc kw fix depth_eq
  refine ⟨e,?_⟩
  intro p hp
  let u := direction p.1
  let w := p.2.1/16
  let y := p.2.2/16
  let d := radius p.1-1
  have hu : u ∈ circle1 := direction_mem (zero_lt_one.trans hp.2)
  have hd : d ∈ Ioo 0 1 := by
    dsimp [d]; constructor <;> linarith [hp.2,hp.1.1]
  have hxy := radius_sq p.2
  have hpos := radius_nonneg p.2
  have hw : w ∈ Icc (-(1/16)) (1/16) := by
    dsimp [w]; constructor <;> nlinarith [hp.1.2,sq_nonneg p.2.2,sq_nonneg (p.2.1+1),sq_nonneg (p.2.1-1)]
  have hy : y ∈ Icc (-(1/16)) (1/16) := by
    dsimp [y]; constructor <;> nlinarith [hp.1.2,sq_nonneg p.2.1,sq_nonneg (p.2.2+1),sq_nonneg (p.2.2-1)]
  have dom (t : ℝ) (ht : t ∈ Icc 0 1) : cuff t u w y d ∈ domain :=
    domain_iff.mpr ⟨cuff_wide ht hu hw hy (Ioo_subset_Icc_self hd),hd.1⟩
  obtain ⟨r0,r1⟩ := ends_far hu hw y d
  have d0 := dom 0 (left_mem_Icc.mpr zero_le_one)
  have d1 := dom 1 (right_mem_Icc.mpr zero_le_one)
  have zero : realize s (cuff 0 u w y d) = s.base (attach (P.tube 0) p) := by
    rw [realize_far s d0 r0]
    change s.base (P.coord (center 0 + (1+w+3*0) • u,y),-d) =
      s.base (P.coord (blue + (1+w) • u,y),1-radius p.1)
    simp [center,blue,d]
  have one : realize s (cuff 1 u w y d) =
      s.base (attach (Submission.Lib.KirbyReparam.reflectedTube (P.tube 2)) p) := by
    rw [realize_far s d1 r1]
    change s.base (P.coord (center 1 + (1+w+3*1) • u,y),-d) =
      s.base (P.coord ((4-(-p.2.1)/16) • u,y),1-radius p.1)
    rw [show center 1 = 0 by norm_num [center,Prod.ext_iff],zero_add,
      show 1+w+3*1 = 4-(-p.2.1)/16 by dsimp [w]; ring]
    simp [d]
  rw [← one,he _ d1,action u hu w hw y hy d (Ioo_subset_Icc_self hd),zero]

end Submission.Obl.Piccirillo__collarMoveAcrossCappedPants

theorem Submission.Piccirillo.collarMoveAcrossCappedPants : ∀ P : Submission.Lib.PantsBlock.Chart, Submission.Lib.KirbyStage.CollarMove (P.tube 1) (P.tube 0) (Submission.Lib.KirbyReparam.reflectedTube (P.tube 2)) :=
  Submission.Obl.Piccirillo__collarMoveAcrossCappedPants.move
