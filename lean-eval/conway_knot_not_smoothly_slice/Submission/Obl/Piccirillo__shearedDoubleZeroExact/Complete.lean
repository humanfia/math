import Submission.Obl.Piccirillo__shearedDoubleZeroExact.Checks1
import Submission.Obl.Piccirillo__shearedDoubleZeroExact.Checks2
import Submission.Obl.Piccirillo__shearedDoubleZeroExact.Checks3
import Submission.Obl.Piccirillo__shearedDoubleZeroExact.Checks4
import Submission.Obl.Piccirillo__shearedDoubleZeroExact.Checks5
import Submission.Obl.Piccirillo__shearedDoubleZeroExact.Checks6

/-! The initial bigons and resolution splits join the independently verified subtrees. -/

namespace Submission.Obl.Piccirillo__shearedDoubleZeroExact
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem start_good : startFace.Good := by
  refine (Move.bigon 50 40 true false (ports 22 0x73dc66f5b46ada26659061d7e5d56b5d17d6198f661a16a9b36f1c5)).sound _ (by decide +kernel) ?_
  refine (Move.bigon 55 52 true false (ports 8 0x7a9e1761ce75de07a5f3)).sound _ (by decide +kernel) ?_
  refine (Move.bigon 56 53 false false (ports 8 0x7cdea785d9789eb7d1fc)).sound _ (by decide +kernel) ?_
  refine (Move.bigon 57 54 true false (ports 8 0x7f9f57b1e27adf47f607)).sound _ (by decide +kernel) ?_
  refine (Move.bigon 1 0 false true (ports 18 0x1a2b88a19842077f9f57b5f67fe088461a88e2c01c0f)).sound _ (by decide +kernel) ?_
  apply Face.branch _ (crossing 17)
  · refine (Move.bigon 3 18 true true (ports 36 0xa4320ec441345617c681c47a20c8c2549e2a09f2588d2107b1c86918057138450f0330a8210600f0140e05c20)).sound _ (by decide +kernel) ?_
    apply Face.branch _ (crossing 25)
    · apply Face.branch _ (crossing 39)
      · apply Face.branch _ (crossing 46)
        · apply Face.branch _ (crossing 5)
          · apply Face.branch _ (crossing 14)
            · apply Face.branch _ (crossing 36)
              · apply Face.branch _ (crossing 29)
                · apply Face.branch _ (crossing 21)
                  · apply Face.branch _ (crossing 33)
                    · apply Face.branch _ (crossing 11)
                      · apply Face.branch _ (crossing 8)
                        · apply Face.branch _ (crossing 43)
                          · apply Face.branch _ (crossing 20)
                            · apply Face.branch _ (crossing 19)
                              · apply Face.branch _ (crossing 4)
                                · apply Face.branch _ (crossing 59)
                                  · apply Face.branch _ (crossing 12)
                                    · exact region0
                                    · exact region1
                                  · exact region2
                                · refine (Move.curl 7 true true (ports 8 0x130430e83109c300e442)).sound _ (by decide +kernel) ?_
                                  apply Face.branch _ (crossing 9)
                                  · exact region3
                                  · apply Face.branch _ (crossing 13)
                                    · exact region4
                                    · exact region5
                              · exact region6
                            · refine (Move.bigon 23 24 false true (ports 8 0x328c12dcc0324d2370d3)).sound _ (by decide +kernel) ?_
                              refine (Move.bigon 27 26 false true (ports 8 0x3b8e5370d4374e63bcf7)).sound _ (by decide +kernel) ?_
                              refine (Move.bigon 31 32 false true (ports 12 0x44909400f73b4f63fd084451a4911b)).sound _ (by decide +kernel) ?_
                              apply Face.branch _ (crossing 37)
                              · exact region7
                              · apply Face.branch _ (crossing 19)
                                · exact region8
                                · apply Face.branch _ (crossing 4)
                                  · exact region9
                                  · refine (Move.curl 7 true true (ports 8 0x130430e83109c300e442)).sound _ (by decide +kernel) ?_
                                    apply Face.branch _ (crossing 9)
                                    · exact region10
                                    · apply Face.branch _ (crossing 13)
                                      · exact region11
                                      · apply Face.branch _ (crossing 12)
                                        · exact region12
                                        · exact region13
                          · exact region14
                        · exact region15
                      · exact region16
                    · exact region17
                  · exact region18
                · exact region19
              · exact region20
            · exact region21
          · exact region22
        · exact region23
      · exact region24
    · exact region25
  · refine (Move.bigon 18 21 true false (ports 8 0x280a92c8bb30cba2c4a8)).sound _ (by decide +kernel) ?_
    refine (Move.bigon 19 22 true true (ports 8 0x2e4c2330c32e8b129cb0)).sound _ (by decide +kernel) ?_
    refine (Move.bigon 20 23 true false (ports 8 0x2c0b9308cb34cca304b8)).sound _ (by decide +kernel) ?_
    refine (Move.curl 24 true true (ports 8 0x34cca304b7300c9348dc)).sound _ (by decide +kernel) ?_
    refine (Move.bigon 26 25 true true (ports 4 0x394db390ee)).sound _ (by decide +kernel) ?_
    refine (Move.bigon 32 33 false false (ports 16 0x4ad224651041cfe3d4ec390ed3d8ff4211146923)).sound _ (by decide +kernel) ?_
    refine (Move.bigon 36 35 true true (ports 8 0x4fd364b5234b1354f948)).sound _ (by decide +kernel) ?_
    refine (Move.curl 49 true true (ports 30 0x6c9a968197639855f1735a9615614f5193e51d50565625ad745f58663d98685aa6cdbc711bb)).sound _ (by decide +kernel) ?_
    apply Face.branch _ (crossing 11)
    · apply Face.branch _ (crossing 29)
      · apply Face.branch _ (crossing 5)
        · apply Face.branch _ (crossing 14)
          · apply Face.branch _ (crossing 39)
            · apply Face.branch _ (crossing 46)
              · apply Face.branch _ (crossing 43)
                · apply Face.branch _ (crossing 3)
                  · apply Face.branch _ (crossing 8)
                    · apply Face.branch _ (crossing 34)
                      · exact region26
                      · refine (Move.bigon 37 31 false true (ports 32 0x5213f4d92d48d2c4d53d4d12b48919441073f8f53b0e43b4f63fd084451a4911c4952e4dd4052551)).sound _ (by decide +kernel) ?_
                        refine (Move.bigon 38 30 true false (ports 16 0x54d4a505384bd2647513471254b937501495495c)).sound _ (by decide +kernel) ?_
                        apply Face.branch _ (crossing 16)
                        · exact region27
                        · apply Face.branch _ (crossing 12)
                          · exact region28
                          · refine (Move.curl 15 true false (ports 8 0x1f8751b0641b4761fc87)).sound _ (by decide +kernel) ?_
                            apply Face.branch _ (crossing 10)
                            · exact region29
                            · exact region30
                    · exact region31
                  · exact region32
                · exact region33
              · exact region34
            · exact region35
          · exact region36
        · exact region37
      · exact region38
    · exact region39

end Submission.Obl.Piccirillo__shearedDoubleZeroExact
