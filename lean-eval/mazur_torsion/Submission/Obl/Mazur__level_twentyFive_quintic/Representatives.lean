import Submission.Obl.Mazur__level_twentyFive_quintic.Coordinates
import Submission.Obl.Mazur__level_twentyFive_quintic.SquareClasses
namespace Submission.Obl.Mazur__level_twentyFive_quintic.Cyclo
open Coordinates WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
noncomputable section
local instance representativesDecidableEq : DecidableEq K := Classical.decEq K
private def rootV : Fin 3 → V := ![⟨0,1,1,0⟩,⟨-1,-1,-1,0⟩,⟨-1,-1,0,-1⟩]
private theorem val_a : valK (rootV 0)=(a:K) := by norm_num [rootV,valK,a]
private theorem val_b : valK (rootV 1)=(b:K) := by norm_num [rootV,valK,b]; ring
private theorem val_c : valK (rootV 2)=(c:K) := by norm_num [rootV,valK,c]; ring
private theorem rootNons (i : Fin 3) : curve.toAffine.Nonsingular (valK (rootV i)) 0 := by
  apply curve.toAffine.equation_iff_nonsingular.mp
  rw [equation_iff]
  fin_cases i <;> simp [val_a,val_b,val_c,Fin.isValue]
private def rootPoint (i : Fin 3) : curve.toAffine.Point := .some _ _ (rootNons i)
private theorem rootAt (i : Fin 3) : pointAt (rootPoint i) (valK (rootV i)) (valK 0) := by
  rw [valK_nat 0,Nat.cast_zero]
  exact ⟨_,rfl⟩
private theorem rootTorsion (i : Fin 3) : IsOfFinAddOrder (rootPoint i) := by
  apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
  exact ⟨2,by decide,by rw [two_nsmul]; exact add_self_of_Y_eq (by simp [negY,curve])⟩
private def classV : Fin 8 → V := ![
  ⟨1,0,0,0⟩,⟨1,-1,0,0⟩,⟨0,0,-1,-1⟩,⟨-1,-1,-2,-1⟩,
  ⟨-1,0,0,0⟩,⟨-1,1,0,0⟩,⟨0,0,1,1⟩,⟨1,1,2,1⟩]
private theorem val_class (i : Fin 8) : valK (classV i)=(classRep i:K) := by
  fin_cases i <;> norm_num [classV,classRep,phi,lam,valK,Fin.isValue] <;>
    first | ring1 | linear_combination t_relation_K | linear_combination -t_relation_K
private def HasRep (I J : Fin 8) : Prop :=
  ∃ z v : K, ∃ hq : curve.toAffine.Nonsingular z v, v≠0 ∧
    (∃ j : ℤ, ∃ T : curve.toAffine.Point, IsOfFinAddOrder T ∧ .some z v hq=j•generator+T) ∧
    (∃ r : K, z-a=(classRep I:K)*r^2) ∧ (∃ r : K, z-b=(classRep J:K)*r^2) ∧
    (∃ r : K, z-c=(classRep (Eight.xorCode I J):K)*r^2)
private theorem certifyRep {I J : Fin 8} {n : ℕ} {X Y inv wa wb wc : V}
    {T : curve.toAffine.Point} (ht : IsOfFinAddOrder T)
    (hP : pointAt (n•generator+T) (valK X) (valK Y))
    (h : Y*inv=1 ∧ X-rootV 0=classV I*(wa*wa) ∧ X-rootV 1=classV J*(wb*wb) ∧
      X-rootV 2=classV (Eight.xorCode I J)*(wc*wc)) : HasRep I J := by
  obtain ⟨hq,hP⟩ := hP
  obtain ⟨hin,ha,hb,hc⟩ := h
  have hn := congrArg valK hin
  have h₁ := congrArg valK ha
  have h₂ := congrArg valK hb
  have h₃ := congrArg valK hc
  simp only [valK_mul,valK_sub,valK_nat 1,Nat.cast_one,val_a,val_b,val_c,val_class,← sq] at hn h₁ h₂ h₃
  exact ⟨_,_,hq,left_ne_zero_of_mul (hn.trans_ne one_ne_zero),
    ⟨(n:ℤ),T,ht,by simpa only [natCast_zsmul] using hP.symm⟩,⟨_,h₁⟩,⟨_,h₂⟩,⟨_,h₃⟩⟩
private theorem row1O : HasRep 7 5 := by
  exact certifyRep (n := 1) (inv := (ratCoeffs 0 1 (-2) 1 5))
    (wa := ⟨-1,-1,-1,-1⟩) (wb := ⟨0,-1,-1,-1⟩) (wc := ⟨0,1,-1,0⟩)
    (T := 0) (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1,by decide,by simp⟩) (by simpa only [add_zero] using generatorAt) (by decide +kernel)
private theorem row1A : HasRep 5 4 := by
  have h := verifyChord (s := ⟨0,1,0,-1⟩) (inv := (ratCoeffs 2 (-1) 1 (-2) 5))
    (X := ⟨-1,0,2,1⟩) (Y := ⟨3,4,3,0⟩) generatorAt (rootAt 0) (by decide +kernel)
  exact certifyRep (n := 1) (inv := (ratCoeffs 4 1 1 4 5))
    (wa := ⟨1,1,0,0⟩) (wb := ⟨1,0,-1,0⟩) (wc := ⟨0,-1,-1,0⟩)
    (rootTorsion 0) h (by decide +kernel)
private theorem row1B : HasRep 2 5 := by
  have h := verifyChord (s := ⟨-1,-1,-1,-2⟩) (inv := (ratCoeffs 4 (-2) 2 1 5))
    (X := ⟨-2,0,-1,0⟩) (Y := ⟨-3,-2,-2,-3⟩) generatorAt (rootAt 1) (by decide +kernel)
  exact certifyRep (n := 1) (inv := (ratCoeffs 1 3 1 0 5))
    (wa := ⟨1,-1,0,0⟩) (wb := ⟨1,0,0,0⟩) (wc := ⟨1,1,0,1⟩)
    (rootTorsion 1) h (by decide +kernel)
private theorem row1C : HasRep 0 4 := by
  have h := verifyChord (s := ⟨0,0,-1,-1⟩) (inv := (ratCoeffs 0 (-2) (-1) (-2) 5))
    (X := ⟨-1,-1,-1,-1⟩) (Y := ⟨0,1,1,1⟩) generatorAt (rootAt 2) (by decide +kernel)
  exact certifyRep (n := 1) (inv := ⟨-1,-1,0,-1⟩)
    (wa := ⟨0,-1,-1,-1⟩) (wb := ⟨-1,-1,-1,-1⟩) (wc := ⟨0,1,0,0⟩)
    (rootTorsion 2) h (by decide +kernel)
private theorem row2O : HasRep 0 0 := by
  exact certifyRep (n := 2) (inv := (ratCoeffs (-8) 0 (-16) 0 11))
    (wa := (ratCoeffs (-1) (-2) (-2) (-2) 2)) (wb := (ratCoeffs 1 2 0 0 2)) (wc := (ratCoeffs (-1) 0 0 (-2) 2))
    (T := 0) (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1,by decide,by simp⟩) (by simpa only [add_zero] using multiple2) (by decide +kernel)
private theorem row2A : HasRep 2 1 := by
  have h := verifyChord (s := (ratCoeffs (-1) 16 2 20 22)) (inv := (ratCoeffs (-140) (-48) 16 (-192) 121))
    (X := (ratCoeffs (-292) (-311) (-219) (-276) 121)) (Y := (ratCoeffs (-3338) (-1988) (-3290) (-934) 1331)) multiple2 (rootAt 0) (by decide +kernel)
  exact certifyRep (n := 2) (inv := (ratCoeffs (-20) 26 13 (-19) 110))
    (wa := (ratCoeffs 14 (-4) (-6) 6 11)) (wb := (ratCoeffs (-1) 5 (-9) (-2) 11)) (wc := (ratCoeffs (-6) (-3) (-10) (-12) 11))
    (rootTorsion 0) h (by decide +kernel)
private theorem row2B : HasRep 5 0 := by
  have h := verifyChord (s := (ratCoeffs 19 (-8) 2 4 22)) (inv := (ratCoeffs (-92) 48 (-144) 64 121))
    (X := (ratCoeffs 79 (-57) 171 (-76) 121)) (Y := (ratCoeffs (-1684) 1068 (-1994) 2150 1331)) multiple2 (rootAt 1) (by decide +kernel)
  exact certifyRep (n := 2) (inv := (ratCoeffs (-11) 26 51 9 110))
    (wa := (ratCoeffs 9 13 5 10 11)) (wb := (ratCoeffs 18 4 10 (-2) 11)) (wc := (ratCoeffs (-2) (-9) (-6) (-12) 11))
    (rootTorsion 1) h (by decide +kernel)
private theorem row2C : HasRep 7 1 := by
  have h := verifyChord (s := (ratCoeffs (-13) (-32) (-42) (-16) 22)) (inv := (ratCoeffs (-156) (-208) (-64) (-16) 121))
    (X := (ratCoeffs (-349) (-425) (-168) 79 121)) (Y := (ratCoeffs 4134 (-1264) (-7984) (-6836) 1331)) multiple2 (rootAt 2) (by decide +kernel)
  exact certifyRep (n := 2) (inv := (ratCoeffs 111 (-52) 96 10 110))
    (wa := (ratCoeffs 14 15 8 2 11)) (wb := (ratCoeffs (-4) (-9) (-18) (-10) 11)) (wc := (ratCoeffs 20 12 2 6 11))
    (rootTorsion 2) h (by decide +kernel)
/-- The eight surviving pairs of squareclasses are represented by translates of G or 2G
by rational two-torsion. -/
theorem squareclass_representative (I J : Fin 8) (h : Eight.allowed I J) :
    ∃ z v : K, ∃ hq : curve.toAffine.Nonsingular z v, v≠0 ∧
      (∃ j : ℤ, ∃ T : curve.toAffine.Point, IsOfFinAddOrder T ∧ .some z v hq=j•generator+T) ∧
      (∃ r : K, z-a=(classRep I:K)*r^2) ∧ (∃ r : K, z-b=(classRep J:K)*r^2) ∧
      (∃ r : K, z-c=(classRep (Eight.xorCode I J):K)*r^2) := by
  rcases h with ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl|rfl⟩
  · exact row2O
  · exact row1C
  · exact row2A
  · exact row1B
  · exact row2B
  · exact row1A
  · exact row2C
  · exact row1O
end
end Submission.Obl.Mazur__level_twentyFive_quintic.Cyclo
