import Submission.Degree41TaylorDataBase

set_option warningAsError false

namespace Degree41TaylorKernel

def oddPrefixCheckpoint09 : Degree41Finite.Trunc :=
  #[1,1,0,1,1,1,1,1,2,2,2,2,3,3,3,4,5,5,5,5,6,7,6,7,8,9,8,9,10,10,10,10,12,12,11,11,13,12,12,12,13,13,12,12,12,13,11,11,12,12,10,10,10,10,9,8,9,8,7,6,7,6,5,5,5,5,4,3,3,3,2,2,2,2,1,1,1,1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

theorem oddPrefixTruncAux_eq_checkpoint09 :
    oddPrefixTruncAux 9 = oddPrefixCheckpoint09 := by
  decide +kernel

end Degree41TaylorKernel
