import Submission.Degree41TaylorDataPart06

set_option warningAsError false

namespace Degree41TaylorKernel

def oddPrefixCheckpoint63 : Degree41Finite.Trunc :=
  #[1,1,0,1,1,1,1,1,2,2,2,2,3,3,3,4,5,5,5,6,7,8,8,9,11,12,12,14,16,17,18,20,23,25,26,29,33,35,37,41,46,49,52,57,63,68,72,78,87,93,98,107,117,125,133,144,157,168,178,192,209,223,236,255,276,294,312,335,361,385,408,437,471,501,530,568,609,647,686,732,784,833,881,939,1004,1065,1126,1199,1279,1355,1433,1523,1621,1717,1814,1925,2048,2166,2286,2425,2574,2720,2871,3040,3223,3405,3590,3797,4022,4244,4472,4727,5000,5272,5553,5863,6194,6528,6871,7247,7652,8057,8474,8933,9420,9912,10422,10974,11563,12161,12776,13444,14154,14875,15619,16425,17278,18145,19045,20011,21034]

theorem oddPrefixTruncAux_eq_checkpoint63 :
    oddPrefixTruncAux 63 = oddPrefixCheckpoint63 := by
  calc
    oddPrefixTruncAux 63 =
        extendOddPrefixTrunc 54 9 (oddPrefixTruncAux 54) := by
      simpa using oddPrefixTruncAux_add 54 9
    _ = extendOddPrefixTrunc 54 9 oddPrefixCheckpoint54 := by
      rw [oddPrefixTruncAux_eq_checkpoint54]
    _ = oddPrefixCheckpoint63 := by decide +kernel

end Degree41TaylorKernel
