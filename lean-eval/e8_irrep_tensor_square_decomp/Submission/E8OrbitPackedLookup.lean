import Submission.E8OrbitPackedLookup.Part11
import Submission.E8OrbitPackedLookup.Part12
import Submission.E8OrbitPackedLookup.Part13

namespace Submission.E8OrbitPackedLookup

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

@[reducible] def lookup (index fallback : Nat) : Nat :=
  if index < 56881 then
    match (index / 4096) % 16 with
    | 0 => Part00.lookup index fallback
    | 1 => Part01.lookup index fallback
    | 2 => Part02.lookup index fallback
    | 3 => Part03.lookup index fallback
    | 4 => Part04.lookup index fallback
    | 5 => Part05.lookup index fallback
    | 6 => Part06.lookup index fallback
    | 7 => Part07.lookup index fallback
    | 8 => Part08.lookup index fallback
    | 9 => Part09.lookup index fallback
    | 10 => Part10.lookup index fallback
    | 11 => Part11.lookup index fallback
    | 12 => Part12.lookup index fallback
    | 13 => Part13.lookup index fallback
    | _ => fallback
  else
    fallback

end Submission.E8OrbitPackedLookup
