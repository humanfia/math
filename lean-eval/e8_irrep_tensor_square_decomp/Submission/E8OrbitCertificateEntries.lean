import Submission.E8OrbitCertificateEntriesRow00
import Submission.E8OrbitCertificateEntriesRow01
import Submission.E8OrbitCertificateEntriesRow02
import Submission.E8OrbitCertificateEntriesRow03
import Submission.E8OrbitCertificateEntriesRow04A
import Submission.E8OrbitCertificateEntriesRow04B
import Submission.E8OrbitCertificateEntriesRow05
import Submission.E8OrbitCertificateEntriesRow06
import Submission.E8OrbitCertificateEntriesRow07
import Submission.E8OrbitCertificateEntriesRow08
import Submission.E8OrbitCertificateEntriesRow09
import Submission.E8OrbitCertificateEntriesRow10
import Submission.E8OrbitCertificateEntriesRow11
import Submission.E8OrbitCertificateEntriesRow12
import Submission.E8OrbitCertificateEntriesRow13
import Submission.E8OrbitCertificateEntriesRow14
import Submission.E8OrbitCertificateEntriesRow15

namespace Submission.E8OrbitCertificate

open Submission.E8OrbitData
open Submission.E8OrbitCertificateEntriesBase

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem valid_index (i : Nat) (hi : i < orbitNodes.size) :
    validIndex orbitMap orbitNodes i = true := by
  rw [valid_index_eq_valid_packed]
  have hiPacked : i < orbitPacked.size := by
    simpa only [orbit_nodes_size] using hi
  by_cases h00 : i < 3556
  · exact valid_of_range
      E8OrbitCertificateEntriesRow00.entries_range (by omega) h00
  · by_cases h01 : i < 7112
    · exact valid_of_range
        E8OrbitCertificateEntriesRow01.entries_range (by omega) h01
    · by_cases h02 : i < 10668
      · exact valid_of_range
          E8OrbitCertificateEntriesRow02.entries_range (by omega) h02
      · by_cases h03 : i < 14224
        · exact valid_of_range
            E8OrbitCertificateEntriesRow03.entries_range (by omega) h03
        · by_cases h04 : i < 17780
          · by_cases h04a : i < 16002
            · exact valid_of_range
                E8OrbitCertificateEntriesRow04A.entries_range
                  (by omega) h04a
            · exact valid_of_range
                E8OrbitCertificateEntriesRow04B.entries_range
                  (by omega) h04
          · by_cases h05 : i < 21336
            · exact valid_of_range
                E8OrbitCertificateEntriesRow05.entries_range (by omega) h05
            · by_cases h06 : i < 24892
              · exact valid_of_range
                  E8OrbitCertificateEntriesRow06.entries_range (by omega) h06
              · by_cases h07 : i < 28448
                · exact valid_of_range
                    E8OrbitCertificateEntriesRow07.entries_range (by omega) h07
                · by_cases h08 : i < 32004
                  · exact valid_of_range
                      E8OrbitCertificateEntriesRow08.entries_range
                        (by omega) h08
                  · by_cases h09 : i < 35560
                    · exact valid_of_range
                        E8OrbitCertificateEntriesRow09.entries_range
                          (by omega) h09
                    · by_cases h10 : i < 39116
                      · exact valid_of_range
                          E8OrbitCertificateEntriesRow10.entries_range
                            (by omega) h10
                      · by_cases h11 : i < 42672
                        · exact valid_of_range
                            E8OrbitCertificateEntriesRow11.entries_range
                              (by omega) h11
                        · by_cases h12 : i < 46228
                          · exact valid_of_range
                              E8OrbitCertificateEntriesRow12.entries_range
                                (by omega) h12
                          · by_cases h13 : i < 49784
                            · exact valid_of_range
                                E8OrbitCertificateEntriesRow13.entries_range
                                  (by omega) h13
                            · by_cases h14 : i < 53340
                              · exact valid_of_range
                                  E8OrbitCertificateEntriesRow14.entries_range
                                    (by omega) h14
                              · exact valid_of_range
                                  E8OrbitCertificateEntriesRow15.entries_range
                                    (by omega) (by simpa using hiPacked)

theorem orbit_entries_valid : orbitEntriesValid = true := by
  change (Array.range orbitNodes.size).all
    (validIndex orbitMap orbitNodes) = true
  apply Array.all_eq_true.mpr
  intro i hi
  simpa using valid_index i (by simpa using hi)

end Submission.E8OrbitCertificate
