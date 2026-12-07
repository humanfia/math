import Submission.Degree41TaylorDataPart02

set_option warningAsError false

namespace Degree41TaylorKernel

def oddPrefixCheckpoint27 : Degree41Finite.Trunc :=
  #[1,1,0,1,1,1,1,1,2,2,2,2,3,3,3,4,5,5,5,6,7,8,8,9,11,12,12,14,16,17,18,20,23,25,26,29,33,35,37,41,46,49,52,57,63,68,72,78,87,93,98,107,117,125,133,143,156,167,176,190,206,220,232,250,270,287,304,325,350,372,393,419,451,478,504,538,575,609,643,683,729,772,812,862,918,970,1020,1081,1148,1211,1273,1346,1426,1503,1578,1665,1763,1854,1944,2050,2164,2273,2383,2506,2642,2773,2902,3048,3209,3362,3516,3689,3876,4057,4239,4441,4658,4872,5084,5319,5574,5821,6068,6343,6635,6922,7212,7526,7864,8197,8529,8892,9280,9661,10044,10461,10903,11339,11779,12253,12755]

theorem oddPrefixTruncAux_eq_checkpoint27 :
    oddPrefixTruncAux 27 = oddPrefixCheckpoint27 := by
  calc
    oddPrefixTruncAux 27 =
        extendOddPrefixTrunc 18 9 (oddPrefixTruncAux 18) := by
      simpa using oddPrefixTruncAux_add 18 9
    _ = extendOddPrefixTrunc 18 9 oddPrefixCheckpoint18 := by
      rw [oddPrefixTruncAux_eq_checkpoint18]
    _ = oddPrefixCheckpoint27 := by decide +kernel

end Degree41TaylorKernel
