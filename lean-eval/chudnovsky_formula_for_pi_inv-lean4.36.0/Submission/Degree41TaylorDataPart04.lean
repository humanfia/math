import Submission.Degree41TaylorDataPart03

set_option warningAsError false

namespace Degree41TaylorKernel

def oddPrefixCheckpoint36 : Degree41Finite.Trunc :=
  #[1,1,0,1,1,1,1,1,2,2,2,2,3,3,3,4,5,5,5,6,7,8,8,9,11,12,12,14,16,17,18,20,23,25,26,29,33,35,37,41,46,49,52,57,63,68,72,78,87,93,98,107,117,125,133,144,157,168,178,192,209,223,236,255,276,294,312,335,361,385,408,437,471,500,529,567,607,645,683,729,780,828,875,932,996,1055,1115,1186,1264,1337,1413,1500,1595,1687,1780,1887,2005,2117,2231,2364,2505,2643,2785,2945,3117,3287,3459,3653,3862,4067,4277,4513,4764,5012,5268,5551,5852,6153,6461,6800,7164,7523,7893,8301,8732,9163,9609,10093,10607,11123,11653,12229,12840,13452,14083,14768,15489,16214,16964,17771,18621]

theorem oddPrefixTruncAux_eq_checkpoint36 :
    oddPrefixTruncAux 36 = oddPrefixCheckpoint36 := by
  calc
    oddPrefixTruncAux 36 =
        extendOddPrefixTrunc 27 9 (oddPrefixTruncAux 27) := by
      simpa using oddPrefixTruncAux_add 27 9
    _ = extendOddPrefixTrunc 27 9 oddPrefixCheckpoint27 := by
      rw [oddPrefixTruncAux_eq_checkpoint27]
    _ = oddPrefixCheckpoint36 := by decide +kernel

end Degree41TaylorKernel
