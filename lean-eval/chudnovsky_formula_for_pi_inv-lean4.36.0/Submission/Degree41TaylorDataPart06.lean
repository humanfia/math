import Submission.Degree41TaylorDataPart05

set_option warningAsError false

namespace Degree41TaylorKernel

def oddPrefixCheckpoint54 : Degree41Finite.Trunc :=
  #[1,1,0,1,1,1,1,1,2,2,2,2,3,3,3,4,5,5,5,6,7,8,8,9,11,12,12,14,16,17,18,20,23,25,26,29,33,35,37,41,46,49,52,57,63,68,72,78,87,93,98,107,117,125,133,144,157,168,178,192,209,223,236,255,276,294,312,335,361,385,408,437,471,501,530,568,609,647,686,732,784,833,881,939,1004,1065,1126,1199,1279,1355,1433,1523,1621,1717,1814,1925,2048,2166,2286,2425,2574,2720,2871,3040,3223,3405,3590,3797,4022,4243,4471,4726,4998,5270,5550,5860,6190,6523,6865,7240,7644,8047,8463,8920,9405,9894,10402,10952,11538,12132,12744,13408,14114,14829,15568,16369,17215,18075,18967,19926,20939]

theorem oddPrefixTruncAux_eq_checkpoint54 :
    oddPrefixTruncAux 54 = oddPrefixCheckpoint54 := by
  calc
    oddPrefixTruncAux 54 =
        extendOddPrefixTrunc 45 9 (oddPrefixTruncAux 45) := by
      simpa using oddPrefixTruncAux_add 45 9
    _ = extendOddPrefixTrunc 45 9 oddPrefixCheckpoint45 := by
      rw [oddPrefixTruncAux_eq_checkpoint45]
    _ = oddPrefixCheckpoint54 := by decide +kernel

end Degree41TaylorKernel
