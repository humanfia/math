import Submission.E8OrbitSemanticsReachable
import Submission.E8OrbitCertificateEntries

namespace Submission.E8OrbitSemantics

open Submission.E8OrbitData

theorem validIndex_of_lt (i : Nat) (hi : i < orbitNodes.size) :
    validIndex orbitMap orbitNodes i = true :=
  E8OrbitCertificate.valid_index i hi

end Submission.E8OrbitSemantics
