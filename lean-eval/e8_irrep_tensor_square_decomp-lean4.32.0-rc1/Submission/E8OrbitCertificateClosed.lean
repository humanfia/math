import Submission.E8OrbitCertificateClosedRow00
import Submission.E8OrbitCertificateClosedRow01
import Submission.E8OrbitCertificateClosedRow02
import Submission.E8OrbitCertificateClosedRow03
import Submission.E8OrbitCertificateClosedRow04
import Submission.E8OrbitCertificateClosedRow05
import Submission.E8OrbitCertificateClosedRow06
import Submission.E8OrbitCertificateClosedRow07
import Submission.E8OrbitCertificateClosedRow08
import Submission.E8OrbitCertificateClosedRow09
import Submission.E8OrbitCertificateClosedRow10
import Submission.E8OrbitCertificateClosedRow11
import Submission.E8OrbitCertificateClosedRow12
import Submission.E8OrbitCertificateClosedRow13
import Submission.E8OrbitCertificateClosedRow14
import Submission.E8OrbitCertificateClosedRow15
import Submission.E8OrbitCertificateClosedRow16
import Submission.E8OrbitCertificateClosedRow17
import Submission.E8OrbitCertificateClosedRow18
import Submission.E8OrbitCertificateClosedRow19
import Submission.E8OrbitCertificateClosedRow20
import Submission.E8OrbitCertificateClosedRow21
import Submission.E8OrbitCertificateClosedRow22
import Submission.E8OrbitCertificateClosedRow23
import Submission.E8OrbitCertificateClosedRow24
import Submission.E8OrbitCertificateClosedRow25
import Submission.E8OrbitCertificateClosedRow26
import Submission.E8OrbitCertificateClosedRow27
import Submission.E8OrbitCertificateClosedRow28
import Submission.E8OrbitCertificateClosedRow29
import Submission.E8OrbitCertificateClosedRow30
import Submission.E8OrbitCertificateClosedRow31

namespace Submission.E8OrbitCertificate

open Submission.E8OrbitData
open Submission.E8OrbitCertificateEntriesBase
open Submission.E8OrbitCertificateClosedBase

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem orbit_closed : orbitClosed = true := by
  change orbitNodes.all (closedNode orbitMap orbitNodes) = true
  apply Array.all_eq_true.mpr
  intro i hi
  have hiPacked : i < orbitPacked.size := by
    simpa only [orbit_nodes_size] using hi
  by_cases h00 : i < 1778
  · exact closed_of_range
      E8OrbitCertificateClosedRow00.closed_range hi
        (by omega) h00
  ·
    by_cases h01 : i < 3556
    · exact closed_of_range
        E8OrbitCertificateClosedRow01.closed_range hi
          (by omega) h01
    ·
      by_cases h02 : i < 5334
      · exact closed_of_range
          E8OrbitCertificateClosedRow02.closed_range hi
            (by omega) h02
      ·
        by_cases h03 : i < 7112
        · exact closed_of_range
            E8OrbitCertificateClosedRow03.closed_range hi
              (by omega) h03
        ·
          by_cases h04 : i < 8890
          · exact closed_of_range
              E8OrbitCertificateClosedRow04.closed_range hi
                (by omega) h04
          ·
            by_cases h05 : i < 10668
            · exact closed_of_range
                E8OrbitCertificateClosedRow05.closed_range hi
                  (by omega) h05
            ·
              by_cases h06 : i < 12446
              · exact closed_of_range
                  E8OrbitCertificateClosedRow06.closed_range hi
                    (by omega) h06
              ·
                by_cases h07 : i < 14224
                · exact closed_of_range
                    E8OrbitCertificateClosedRow07.closed_range hi
                      (by omega) h07
                ·
                  by_cases h08 : i < 16002
                  · exact closed_of_range
                      E8OrbitCertificateClosedRow08.closed_range hi
                        (by omega) h08
                  ·
                    by_cases h09 : i < 17780
                    · exact closed_of_range
                        E8OrbitCertificateClosedRow09.closed_range hi
                          (by omega) h09
                    ·
                      by_cases h10 : i < 19558
                      · exact closed_of_range
                          E8OrbitCertificateClosedRow10.closed_range hi
                            (by omega) h10
                      ·
                        by_cases h11 : i < 21336
                        · exact closed_of_range
                            E8OrbitCertificateClosedRow11.closed_range hi
                              (by omega) h11
                        ·
                          by_cases h12 : i < 23114
                          · exact closed_of_range
                              E8OrbitCertificateClosedRow12.closed_range hi
                                (by omega) h12
                          ·
                            by_cases h13 : i < 24892
                            · exact closed_of_range
                                E8OrbitCertificateClosedRow13.closed_range hi
                                  (by omega) h13
                            ·
                              by_cases h14 : i < 26670
                              · exact closed_of_range
                                  E8OrbitCertificateClosedRow14.closed_range hi
                                    (by omega) h14
                              ·
                                by_cases h15 : i < 28448
                                · exact closed_of_range
                                    E8OrbitCertificateClosedRow15.closed_range hi
                                      (by omega) h15
                                ·
                                  by_cases h16 : i < 30226
                                  · exact closed_of_range
                                      E8OrbitCertificateClosedRow16.closed_range hi
                                        (by omega) h16
                                  ·
                                    by_cases h17 : i < 32004
                                    · exact closed_of_range
                                        E8OrbitCertificateClosedRow17.closed_range hi
                                          (by omega) h17
                                    ·
                                      by_cases h18 : i < 33782
                                      · exact closed_of_range
                                          E8OrbitCertificateClosedRow18.closed_range hi
                                            (by omega) h18
                                      ·
                                        by_cases h19 : i < 35560
                                        · exact closed_of_range
                                            E8OrbitCertificateClosedRow19.closed_range hi
                                              (by omega) h19
                                        ·
                                          by_cases h20 : i < 37338
                                          · exact closed_of_range
                                              E8OrbitCertificateClosedRow20.closed_range hi
                                                (by omega) h20
                                          ·
                                            by_cases h21 : i < 39116
                                            · exact closed_of_range
                                                E8OrbitCertificateClosedRow21.closed_range hi
                                                  (by omega) h21
                                            ·
                                              by_cases h22 : i < 40894
                                              · exact closed_of_range
                                                  E8OrbitCertificateClosedRow22.closed_range hi
                                                    (by omega) h22
                                              ·
                                                by_cases h23 : i < 42672
                                                · exact closed_of_range
                                                    E8OrbitCertificateClosedRow23.closed_range hi
                                                      (by omega) h23
                                                ·
                                                  by_cases h24 : i < 44450
                                                  · exact closed_of_range
                                                      E8OrbitCertificateClosedRow24.closed_range hi
                                                        (by omega) h24
                                                  ·
                                                    by_cases h25 : i < 46228
                                                    · exact closed_of_range
                                                        E8OrbitCertificateClosedRow25.closed_range hi
                                                          (by omega) h25
                                                    ·
                                                      by_cases h26 : i < 48006
                                                      · exact closed_of_range
                                                          E8OrbitCertificateClosedRow26.closed_range hi
                                                            (by omega) h26
                                                      ·
                                                        by_cases h27 : i < 49784
                                                        · exact closed_of_range
                                                            E8OrbitCertificateClosedRow27.closed_range hi
                                                              (by omega) h27
                                                        ·
                                                          by_cases h28 : i < 51562
                                                          · exact closed_of_range
                                                              E8OrbitCertificateClosedRow28.closed_range hi
                                                                (by omega) h28
                                                          ·
                                                            by_cases h29 : i < 53340
                                                            · exact closed_of_range
                                                                E8OrbitCertificateClosedRow29.closed_range hi
                                                                  (by omega) h29
                                                            ·
                                                              by_cases h30 : i < 55118
                                                              · exact closed_of_range
                                                                  E8OrbitCertificateClosedRow30.closed_range hi
                                                                    (by omega) h30
                                                              ·
                                                                exact closed_of_range
                                                                  E8OrbitCertificateClosedRow31.closed_range hi
                                                                    (by omega) (by simpa only [orbit_packed_size] using hiPacked)

end Submission.E8OrbitCertificate
