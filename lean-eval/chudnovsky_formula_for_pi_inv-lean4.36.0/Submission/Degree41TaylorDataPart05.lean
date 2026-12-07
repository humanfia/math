import Submission.Degree41TaylorDataPart04

set_option warningAsError false

namespace Degree41TaylorKernel

def oddPrefixCheckpoint45 : Degree41Finite.Trunc :=
  #[1,1,0,1,1,1,1,1,2,2,2,2,3,3,3,4,5,5,5,6,7,8,8,9,11,12,12,14,16,17,18,20,23,25,26,29,33,35,37,41,46,49,52,57,63,68,72,78,87,93,98,107,117,125,133,144,157,168,178,192,209,223,236,255,276,294,312,335,361,385,408,437,471,501,530,568,609,647,686,732,784,833,881,939,1004,1065,1126,1199,1279,1355,1433,1522,1620,1716,1812,1923,2045,2163,2282,2420,2568,2713,2863,3030,3212,3392,3575,3779,4002,4221,4446,4697,4966,5234,5510,5814,6139,6467,6802,7170,7566,7962,8368,8815,9289,9768,10262,10798,11369,11948,12542,13186,13872,14566,15281,16055,16874,17705,18565,19487,20464]

theorem oddPrefixTruncAux_eq_checkpoint45 :
    oddPrefixTruncAux 45 = oddPrefixCheckpoint45 := by
  calc
    oddPrefixTruncAux 45 =
        extendOddPrefixTrunc 36 9 (oddPrefixTruncAux 36) := by
      simpa using oddPrefixTruncAux_add 36 9
    _ = extendOddPrefixTrunc 36 9 oddPrefixCheckpoint36 := by
      rw [oddPrefixTruncAux_eq_checkpoint36]
    _ = oddPrefixCheckpoint45 := by decide +kernel

end Degree41TaylorKernel
