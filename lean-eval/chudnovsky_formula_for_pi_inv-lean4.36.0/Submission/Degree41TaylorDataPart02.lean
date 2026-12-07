import Submission.Degree41TaylorDataPart01

set_option warningAsError false

namespace Degree41TaylorKernel

def oddPrefixCheckpoint18 : Degree41Finite.Trunc :=
  #[1,1,0,1,1,1,1,1,2,2,2,2,3,3,3,4,5,5,5,6,7,8,8,9,11,12,12,14,16,17,18,20,23,25,26,29,33,34,36,40,44,47,49,54,59,63,66,71,79,83,87,94,102,107,113,121,131,138,144,154,166,174,181,194,207,217,226,240,255,267,277,293,311,324,336,355,374,389,404,424,446,464,479,502,527,545,563,588,615,635,656,682,711,733,755,783,816,838,861,893,925,949,974,1006,1040,1067,1091,1125,1161,1187,1212,1248,1283,1311,1336,1372,1407,1435,1459,1495,1532,1558,1581,1618,1652,1677,1701,1734,1769,1793,1814,1846,1880,1899,1920,1950,1981,1998,2017,2043,2072]

theorem oddPrefixTruncAux_eq_checkpoint18 :
    oddPrefixTruncAux 18 = oddPrefixCheckpoint18 := by
  calc
    oddPrefixTruncAux 18 =
        extendOddPrefixTrunc 9 9 (oddPrefixTruncAux 9) := by
      simpa using oddPrefixTruncAux_add 9 9
    _ = extendOddPrefixTrunc 9 9 oddPrefixCheckpoint09 := by
      rw [oddPrefixTruncAux_eq_checkpoint09]
    _ = oddPrefixCheckpoint18 := by decide +kernel

end Degree41TaylorKernel
