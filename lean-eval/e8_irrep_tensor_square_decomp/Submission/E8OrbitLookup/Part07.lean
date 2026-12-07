import Submission.E8OrbitLookup.Part04

namespace Submission.E8OrbitLookup.Part07

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

@[reducible] def lookup_1_5_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34414
  | _ => fallback

@[reducible] def lookup_1_5_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 21779
  | _ => fallback

@[reducible] def lookup_1_5_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 35892
  | _ => fallback

@[reducible] def lookup_1_5_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37342
  | _ => fallback

@[reducible] def lookup_1_5_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23273
  | _ => fallback

@[reducible] def lookup_1_6_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38755
  | _ => fallback

@[reducible] def lookup_1_6_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24788
  | _ => fallback

@[reducible] def lookup_1_6_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 26320
  | _ => fallback

@[reducible] def lookup_1_6_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40124
  | _ => fallback

@[reducible] def lookup_1_6_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27862
  | _ => fallback

@[reducible] def lookup_2_3_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 35862
  | _ => fallback

@[reducible] def lookup_2_3_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23180
  | _ => fallback

@[reducible] def lookup_2_3_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37313
  | _ => fallback

@[reducible] def lookup_2_3_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38729
  | _ => fallback

@[reducible] def lookup_2_3_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24691
  | _ => fallback

@[reducible] def lookup_2_4_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37297
  | _ => fallback

@[reducible] def lookup_2_4_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24686
  | _ => fallback

@[reducible] def lookup_2_4_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38713
  | _ => fallback

@[reducible] def lookup_2_4_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 38691
  | _ => fallback

@[reducible] def lookup_2_4_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 26210
  | _ => fallback

@[reducible] def lookup_2_4_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51248
  | 6 => 19407
  | _ => fallback

@[reducible] def lookup_2_4_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41650
  | 5 => 8318
  | _ => fallback

@[reducible] def lookup_2_4_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27745
  | _ => fallback

@[reducible] def lookup_2_4_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38708
  | _ => fallback

@[reducible] def lookup_2_4_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51943
  | 4 => 22941
  | _ => fallback

@[reducible] def lookup_2_4_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 40064
  | 3 => 9220
  | _ => fallback

@[reducible] def lookup_2_4_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40080
  | _ => fallback

@[reducible] def lookup_2_4_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 20852
  | _ => fallback

@[reducible] def lookup_2_4_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40086
  | _ => fallback

@[reducible] def lookup_2_4_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 40059
  | _ => fallback

@[reducible] def lookup_2_4_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52577
  | 5 => 24423
  | _ => fallback

@[reducible] def lookup_2_4_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41392
  | 4 => 10200
  | _ => fallback

@[reducible] def lookup_2_4_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42914
  | 5 => 9279
  | _ => fallback

@[reducible] def lookup_2_4_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25921
  | _ => fallback

@[reducible] def lookup_2_4_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26215
  | _ => fallback

@[reducible] def lookup_2_4_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 41386
  | 3 => 10242
  | _ => fallback

@[reducible] def lookup_2_4_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41406
  | _ => fallback

@[reducible] def lookup_2_4_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 22323
  | _ => fallback

@[reducible] def lookup_2_4_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 27750
  | _ => fallback

@[reducible] def lookup_2_4_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42667
  | 4 => 11280
  | _ => fallback

@[reducible] def lookup_2_4_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 29289
  | _ => fallback

@[reducible] def lookup_2_5_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40100
  | _ => fallback

@[reducible] def lookup_2_5_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26221
  | _ => fallback

@[reducible] def lookup_2_5_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41411
  | _ => fallback

@[reducible] def lookup_2_5_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 41381
  | _ => fallback

@[reducible] def lookup_2_5_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53154
  | 5 => 25945
  | _ => fallback

@[reducible] def lookup_2_5_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42672
  | 4 => 11230
  | _ => fallback

@[reducible] def lookup_2_5_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44128
  | 5 => 10306
  | _ => fallback

@[reducible] def lookup_2_5_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27460
  | _ => fallback

@[reducible] def lookup_2_5_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 27756
  | _ => fallback

@[reducible] def lookup_2_5_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 42661
  | 3 => 11326
  | _ => fallback

@[reducible] def lookup_2_5_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 27761
  | _ => fallback

@[reducible] def lookup_2_5_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45281
  | 6 => 11393
  | _ => fallback

@[reducible] def lookup_2_5_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28991
  | _ => fallback

@[reducible] def lookup_2_5_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53673
  | 5 => 27484
  | _ => fallback

@[reducible] def lookup_2_5_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46374
  | 4 => 12061
  | _ => fallback

@[reducible] def lookup_2_5_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 29304
  | _ => fallback

@[reducible] def lookup_2_5_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41423
  | _ => fallback

@[reducible] def lookup_2_5_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 29002
  | _ => fallback

@[reducible] def lookup_2_5_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 12543
  | _ => fallback

@[reducible] def lookup_2_5_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 29300
  | _ => fallback

@[reducible] def lookup_2_5_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43890
  | 5 => 12473
  | _ => fallback

@[reducible] def lookup_2_5_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42689
  | _ => fallback

@[reducible] def lookup_2_5_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30533
  | _ => fallback

@[reducible] def lookup_2_5_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 13674
  | _ => fallback

@[reducible] def lookup_2_5_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43899
  | 4 => 12370
  | _ => fallback

@[reducible] def lookup_2_5_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 30836
  | _ => fallback

@[reducible] def lookup_2_6_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42685
  | _ => fallback

@[reducible] def lookup_2_6_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23820
  | _ => fallback

@[reducible] def lookup_2_6_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 29295
  | _ => fallback

@[reducible] def lookup_2_6_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43895
  | 4 => 12426
  | _ => fallback

@[reducible] def lookup_2_6_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30827
  | _ => fallback

@[reducible] def lookup_2_6_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 30832
  | _ => fallback

@[reducible] def lookup_2_6_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45061
  | 5 => 13625
  | _ => fallback

@[reducible] def lookup_2_6_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43911
  | _ => fallback

@[reducible] def lookup_2_6_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32063
  | _ => fallback

@[reducible] def lookup_2_6_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 14880
  | _ => fallback

@[reducible] def lookup_2_6_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45065
  | 4 => 13567
  | _ => fallback

@[reducible] def lookup_2_6_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 32357
  | _ => fallback

@[reducible] def lookup_2_6_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 32353
  | _ => fallback

@[reducible] def lookup_2_6_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46171
  | 5 => 14819
  | _ => fallback

@[reducible] def lookup_2_6_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33861
  | _ => fallback

@[reducible] def lookup_2_6_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 25333
  | _ => fallback

@[reducible] def lookup_2_6_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 16118
  | _ => fallback

@[reducible] def lookup_3_2_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40125
  | _ => fallback

@[reducible] def lookup_3_2_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26321
  | _ => fallback

@[reducible] def lookup_3_2_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 27864
  | _ => fallback

@[reducible] def lookup_3_2_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41446
  | _ => fallback

@[reducible] def lookup_3_2_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 29409
  | _ => fallback

@[reducible] def lookup_3_3_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41424
  | _ => fallback

@[reducible] def lookup_3_3_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 27762
  | _ => fallback

@[reducible] def lookup_3_3_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42690
  | _ => fallback

@[reducible] def lookup_3_3_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 42656
  | _ => fallback

@[reducible] def lookup_3_3_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53674
  | 5 => 27483
  | _ => fallback

@[reducible] def lookup_3_3_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43900
  | 4 => 12309
  | _ => fallback

@[reducible] def lookup_3_3_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45282
  | 5 => 11394
  | _ => fallback

@[reducible] def lookup_3_3_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 29001
  | _ => fallback

@[reducible] def lookup_3_3_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29301
  | _ => fallback

@[reducible] def lookup_3_3_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 43884
  | 3 => 12474
  | _ => fallback

@[reducible] def lookup_3_3_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 29306
  | _ => fallback

@[reducible] def lookup_3_3_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46376
  | 6 => 12545
  | _ => fallback

@[reducible] def lookup_3_3_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30530
  | _ => fallback

@[reducible] def lookup_3_3_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54139
  | 5 => 29024
  | _ => fallback

@[reducible] def lookup_3_3_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47406
  | 4 => 13109
  | _ => fallback

@[reducible] def lookup_3_3_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 30842
  | _ => fallback

@[reducible] def lookup_3_3_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42701
  | _ => fallback

@[reducible] def lookup_3_3_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30544
  | _ => fallback

@[reducible] def lookup_3_3_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 13750
  | _ => fallback

@[reducible] def lookup_3_3_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 30838
  | _ => fallback

@[reducible] def lookup_3_3_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45056
  | 5 => 13676
  | _ => fallback

@[reducible] def lookup_3_3_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43915
  | _ => fallback

@[reducible] def lookup_3_3_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32060
  | _ => fallback

@[reducible] def lookup_3_3_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 14934
  | _ => fallback

@[reducible] def lookup_3_3_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45069
  | 4 => 13499
  | _ => fallback

@[reducible] def lookup_3_3_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 32363
  | _ => fallback

@[reducible] def lookup_3_4_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 29412
  | _ => fallback

@[reducible] def lookup_3_4_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42723
  | _ => fallback

@[reducible] def lookup_3_4_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30950
  | _ => fallback

@[reducible] def lookup_3_4_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 30845
  | _ => fallback

@[reducible] def lookup_3_4_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47409
  | 6 => 13753
  | _ => fallback

@[reducible] def lookup_3_4_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32050
  | _ => fallback

@[reducible] def lookup_3_4_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54553
  | 5 => 30566
  | _ => fallback

@[reducible] def lookup_3_4_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48378
  | 4 => 14311
  | _ => fallback

@[reducible] def lookup_3_4_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 32371
  | _ => fallback

@[reducible] def lookup_3_4_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43927
  | _ => fallback

@[reducible] def lookup_3_4_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 32074
  | _ => fallback

@[reducible] def lookup_3_4_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 15016
  | _ => fallback

@[reducible] def lookup_3_4_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 43946
  | _ => fallback

@[reducible] def lookup_3_4_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 32478
  | _ => fallback

@[reducible] def lookup_3_4_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54921
  | 6 => 32092
  | _ => fallback

@[reducible] def lookup_3_4_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49287
  | 5 => 15557
  | _ => fallback

@[reducible] def lookup_3_4_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33882
  | _ => fallback

@[reducible] def lookup_3_4_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48380
  | 6 => 15018
  | _ => fallback

@[reducible] def lookup_3_4_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55244
  | 4 => 28484
  | 5 => 5668
  | _ => fallback

@[reducible] def lookup_3_4_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 45113
  | 3 => 16844
  | _ => fallback

@[reducible] def lookup_3_4_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 30952
  | _ => fallback

@[reducible] def lookup_3_4_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49286
  | 4 => 15586
  | _ => fallback

@[reducible] def lookup_3_4_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 33603
  | 3 => 6419
  | _ => fallback

@[reducible] def lookup_3_4_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 32477
  | _ => fallback

@[reducible] def lookup_3_4_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 16327
  | _ => fallback

@[reducible] def lookup_3_4_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 45096
  | _ => fallback

@[reducible] def lookup_3_4_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 33588
  | _ => fallback

@[reducible] def lookup_3_4_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 16328
  | _ => fallback

@[reducible] def lookup_3_4_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 32373
  | _ => fallback

@[reducible] def lookup_3_4_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50133
  | 5 => 16876
  | _ => fallback

@[reducible] def lookup_3_4_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 35077
  | 4 => 7234
  | _ => fallback

@[reducible] def lookup_3_4_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33564
  | _ => fallback

@[reducible] def lookup_3_4_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 46204
  | 3 => 18205
  | _ => fallback

@[reducible] def lookup_3_4_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 33881
  | _ => fallback

@[reducible] def lookup_3_4_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 33989
  | _ => fallback

@[reducible] def lookup_3_4_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 17688
  | _ => fallback

@[reducible] def lookup_3_4_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 35371
  | _ => fallback

@[reducible] def lookup_3_5_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 32366
  | _ => fallback

@[reducible] def lookup_3_5_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46167
  | 5 => 14937
  | _ => fallback

@[reducible] def lookup_3_5_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45085
  | _ => fallback

@[reducible] def lookup_3_5_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33576
  | _ => fallback

@[reducible] def lookup_3_5_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 16244
  | _ => fallback

@[reducible] def lookup_3_5_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46179
  | 4 => 14747
  | _ => fallback

@[reducible] def lookup_3_5_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 33875
  | _ => fallback

@[reducible] def lookup_3_5_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 46194
  | _ => fallback

@[reducible] def lookup_3_5_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 35067
  | _ => fallback

@[reducible] def lookup_3_5_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 17603
  | _ => fallback

@[reducible] def lookup_3_5_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 33877
  | _ => fallback

@[reducible] def lookup_3_5_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50915
  | 5 => 18244
  | _ => fallback

@[reducible] def lookup_3_5_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36534
  | 4 => 8115
  | _ => fallback

@[reducible] def lookup_3_5_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35056
  | _ => fallback

@[reducible] def lookup_3_5_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 47241
  | 3 => 19612
  | _ => fallback

@[reducible] def lookup_3_5_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 35364
  | _ => fallback

@[reducible] def lookup_3_5_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47227
  | 6 => 16041
  | _ => fallback

@[reducible] def lookup_3_5_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35365
  | _ => fallback

@[reducible] def lookup_3_5_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36524
  | _ => fallback

@[reducible] def lookup_3_5_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48212
  | 4 => 21054
  | _ => fallback

@[reducible] def lookup_3_5_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47215
  | 5 => 16246
  | _ => fallback

@[reducible] def lookup_3_5_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37956
  | 4 => 9052
  | _ => fallback

@[reducible] def lookup_3_5_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 17384
  | _ => fallback

@[reducible] def lookup_3_5_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 17602
  | _ => fallback

@[reducible] def lookup_3_5_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36828
  | _ => fallback

@[reducible] def lookup_3_5_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 19004
  | _ => fallback

@[reducible] def lookup_3_6_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 35480
  | _ => fallback

@[reducible] def lookup_3_6_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 19092
  | _ => fallback

@[reducible] def lookup_3_6_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36835
  | _ => fallback

@[reducible] def lookup_3_6_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38256
  | _ => fallback

@[reducible] def lookup_3_6_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20447
  | _ => fallback

@[reducible] def lookup_4_2_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43912
  | _ => fallback

@[reducible] def lookup_4_2_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 25334
  | _ => fallback

@[reducible] def lookup_4_2_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 30833
  | _ => fallback

@[reducible] def lookup_4_2_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45066
  | 4 => 13626
  | _ => fallback

@[reducible] def lookup_4_2_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 32354
  | _ => fallback

@[reducible] def lookup_4_2_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 32359
  | _ => fallback

@[reducible] def lookup_4_2_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46172
  | 5 => 14882
  | _ => fallback

@[reducible] def lookup_4_2_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45081
  | _ => fallback

@[reducible] def lookup_4_2_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33578
  | _ => fallback

@[reducible] def lookup_4_2_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 16184
  | _ => fallback

@[reducible] def lookup_4_2_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46175
  | 4 => 14820
  | _ => fallback

@[reducible] def lookup_4_2_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 33867
  | _ => fallback

@[reducible] def lookup_4_2_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 33863
  | _ => fallback

@[reducible] def lookup_4_2_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47219
  | 5 => 16120
  | _ => fallback

@[reducible] def lookup_4_2_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 35350
  | _ => fallback

@[reducible] def lookup_4_2_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26862
  | _ => fallback

@[reducible] def lookup_4_2_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 17468
  | _ => fallback

@[reducible] def lookup_4_3_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 33870
  | _ => fallback

@[reducible] def lookup_4_3_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47216
  | 5 => 16187
  | _ => fallback

@[reducible] def lookup_4_3_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46190
  | _ => fallback

@[reducible] def lookup_4_3_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35068
  | _ => fallback

@[reducible] def lookup_4_3_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 17541
  | _ => fallback

@[reducible] def lookup_4_3_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47223
  | 4 => 16042
  | _ => fallback

@[reducible] def lookup_4_3_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 35358
  | _ => fallback

@[reducible] def lookup_4_3_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 47237
  | _ => fallback

@[reducible] def lookup_4_3_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36535
  | _ => fallback

@[reducible] def lookup_4_3_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 18941
  | _ => fallback

@[reducible] def lookup_4_3_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 35360
  | _ => fallback

@[reducible] def lookup_4_3_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51634
  | 5 => 19656
  | _ => fallback

@[reducible] def lookup_4_3_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37967
  | 4 => 9054
  | _ => fallback

@[reducible] def lookup_4_3_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36525
  | _ => fallback

@[reducible] def lookup_4_3_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 48220
  | 3 => 21057
  | _ => fallback

@[reducible] def lookup_4_3_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 36821
  | _ => fallback

@[reducible] def lookup_4_3_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48208
  | 6 => 17386
  | _ => fallback

@[reducible] def lookup_4_3_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36822
  | _ => fallback

@[reducible] def lookup_4_3_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37958
  | _ => fallback

@[reducible] def lookup_4_3_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49131
  | 4 => 22524
  | _ => fallback

@[reducible] def lookup_4_3_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48200
  | 5 => 17543
  | _ => fallback

@[reducible] def lookup_4_3_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39351
  | 4 => 10054
  | _ => fallback

@[reducible] def lookup_4_3_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 18773
  | _ => fallback

@[reducible] def lookup_4_3_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 18940
  | _ => fallback

@[reducible] def lookup_4_3_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38249
  | _ => fallback

@[reducible] def lookup_4_3_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20382
  | _ => fallback

@[reducible] def lookup_4_4_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 35353
  | _ => fallback

@[reducible] def lookup_4_4_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48204
  | 5 => 17471
  | _ => fallback

@[reducible] def lookup_4_4_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36815
  | _ => fallback

@[reducible] def lookup_4_4_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28399
  | _ => fallback

@[reducible] def lookup_4_4_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 18865
  | _ => fallback

@[reducible] def lookup_4_4_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49127
  | 6 => 18776
  | _ => fallback

@[reducible] def lookup_4_4_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38243
  | _ => fallback

@[reducible] def lookup_4_4_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39353
  | _ => fallback

@[reducible] def lookup_4_4_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49987
  | 4 => 24019
  | _ => fallback

@[reducible] def lookup_4_4_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49123
  | 5 => 18867
  | _ => fallback

@[reducible] def lookup_4_4_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40701
  | 4 => 11117
  | _ => fallback

@[reducible] def lookup_4_4_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 20206
  | _ => fallback

@[reducible] def lookup_4_4_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 20302
  | _ => fallback

@[reducible] def lookup_4_4_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 29940
  | _ => fallback

@[reducible] def lookup_4_4_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 20303
  | _ => fallback

@[reducible] def lookup_4_4_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49983
  | 6 => 20208
  | _ => fallback

@[reducible] def lookup_4_4_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42005
  | 5 => 12243
  | _ => fallback

@[reducible] def lookup_4_4_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 21668
  | _ => fallback

@[reducible] def lookup_4_4_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36817
  | _ => fallback

@[reducible] def lookup_4_4_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50779
  | 4 => 25531
  | _ => fallback

@[reducible] def lookup_4_4_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 31469
  | 3 => 13425
  | _ => fallback

@[reducible] def lookup_4_4_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38242
  | _ => fallback

@[reducible] def lookup_4_4_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 21667
  | _ => fallback

@[reducible] def lookup_4_4_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 21769
  | _ => fallback

@[reducible] def lookup_4_4_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 39629
  | _ => fallback

@[reducible] def lookup_4_4_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 23157
  | _ => fallback

@[reducible] def lookup_4_5_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 39636
  | _ => fallback

@[reducible] def lookup_4_5_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 21851
  | _ => fallback

@[reducible] def lookup_4_5_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 23263
  | _ => fallback

@[reducible] def lookup_4_5_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40971
  | _ => fallback

@[reducible] def lookup_4_5_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24667
  | _ => fallback

@[reducible] def lookup_5_2_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36944
  | _ => fallback

@[reducible] def lookup_5_2_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20537
  | _ => fallback

@[reducible] def lookup_5_2_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38263
  | _ => fallback

@[reducible] def lookup_5_2_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 39643
  | _ => fallback

@[reducible] def lookup_5_2_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 21918
  | _ => fallback

@[reducible] def lookup_5_3_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40978
  | _ => fallback

@[reducible] def lookup_5_3_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23348
  | _ => fallback

@[reducible] def lookup_5_3_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 24778
  | _ => fallback

@[reducible] def lookup_5_3_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42268
  | _ => fallback

@[reducible] def lookup_5_3_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 26195
  | _ => fallback

@[reducible] def lookup_1_5_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_5_4_4_4 c0 fallback
  | 5 => lookup_1_5_4_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_5_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_5_5_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_1_5_5_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_6_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_1_6_3_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_6_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_6_3_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_6_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_6_4_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_6_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_1_6_4_4_3 c0 fallback
  | 4 => lookup_1_6_4_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_3_5_4_4 c0 fallback
  | 5 => lookup_2_3_5_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_3_5_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_3_6_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_3_6_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_4_3_5_5 c0 fallback
  | 6 => lookup_2_4_3_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_4_3_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_4_4_3_5 c0 fallback
  | 6 => lookup_2_4_4_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_4_4_4_4 c0 fallback
  | 5 => lookup_2_4_4_4_5 c0 fallback
  | 6 => lookup_2_4_4_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_4_4_5_3 c0 fallback
  | 4 => lookup_2_4_4_5_4 c0 fallback
  | 5 => lookup_2_4_4_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_4_4_6_3 c0 fallback
  | 4 => lookup_2_4_4_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_4_5_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_4_5_3_3 c0 fallback
  | 4 => lookup_2_4_5_3_4 c0 fallback
  | 5 => lookup_2_4_5_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_4_5_4_3 c0 fallback
  | 4 => lookup_2_4_5_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_4_5_5_2 c0 fallback
  | 3 => lookup_2_4_5_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_4_6_2_3 c0 fallback
  | 4 => lookup_2_4_6_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_4_6_3_2 c0 fallback
  | 3 => lookup_2_4_6_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_4_6_4_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_2_5_2_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_5_2_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_2_5_3_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_5_3_4_4 c0 fallback
  | 5 => lookup_2_5_3_4_5 c0 fallback
  | 6 => lookup_2_5_3_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_5_3_5_4 c0 fallback
  | 5 => lookup_2_5_3_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_5_3_6_3 c0 fallback
  | 4 => lookup_2_5_3_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_5_4_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_5_4_3_4 c0 fallback
  | 5 => lookup_2_5_4_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_5_4_4_3 c0 fallback
  | 4 => lookup_2_5_4_4_4 c0 fallback
  | 5 => lookup_2_5_4_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_5_4_5_2 c0 fallback
  | 3 => lookup_2_5_4_5_3 c0 fallback
  | 4 => lookup_2_5_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_5_5_2_3 c0 fallback
  | 4 => lookup_2_5_5_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_5_5_3_2 c0 fallback
  | 3 => lookup_2_5_5_3_3 c0 fallback
  | 4 => lookup_2_5_5_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_5_5_4_2 c0 fallback
  | 3 => lookup_2_5_5_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_6_2_4_5 c0 fallback
  | 6 => lookup_2_6_2_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_6_2_5_4 c0 fallback
  | 5 => lookup_2_6_2_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_6_2_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_6_3_3_4 c0 fallback
  | 5 => lookup_2_6_3_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_6_3_4_3 c0 fallback
  | 4 => lookup_2_6_3_4_4 c0 fallback
  | 5 => lookup_2_6_3_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_6_3_5_3 c0 fallback
  | 4 => lookup_2_6_3_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_6_4_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_6_4_3_3 c0 fallback
  | 4 => lookup_2_6_4_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_6_4_4_2 c0 fallback
  | 3 => lookup_2_6_4_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_2_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_2_5_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_2_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_2_5_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_2_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_2_6_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_2_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_2_6_4_3 c0 fallback
  | 4 => lookup_3_2_6_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_3_3_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_3_3_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_3_4_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_3_4_4_4 c0 fallback
  | 5 => lookup_3_3_4_4_5 c0 fallback
  | 6 => lookup_3_3_4_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_3_4_5_4 c0 fallback
  | 5 => lookup_3_3_4_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_3_4_6_3 c0 fallback
  | 4 => lookup_3_3_4_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_3_5_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_3_5_3_4 c0 fallback
  | 5 => lookup_3_3_5_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_3_5_4_3 c0 fallback
  | 4 => lookup_3_3_5_4_4 c0 fallback
  | 5 => lookup_3_3_5_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_3_5_5_2 c0 fallback
  | 3 => lookup_3_3_5_5_3 c0 fallback
  | 4 => lookup_3_3_5_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_3_6_2_3 c0 fallback
  | 4 => lookup_3_3_6_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_3_6_3_2 c0 fallback
  | 3 => lookup_3_3_6_3_3 c0 fallback
  | 4 => lookup_3_3_6_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_3_6_4_2 c0 fallback
  | 3 => lookup_3_3_6_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_4_2_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_4_2_6_5 c0 fallback
  | 6 => lookup_3_4_2_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_4_3_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_4_3_4_5 c0 fallback
  | 6 => lookup_3_4_3_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_4_3_5_4 c0 fallback
  | 5 => lookup_3_4_3_5_5 c0 fallback
  | 6 => lookup_3_4_3_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_4_3_6_3 c0 fallback
  | 4 => lookup_3_4_3_6_4 c0 fallback
  | 5 => lookup_3_4_3_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_4_4_2_5 c0 fallback
  | 6 => lookup_3_4_4_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_4_4_3_4 c0 fallback
  | 5 => lookup_3_4_4_3_5 c0 fallback
  | 6 => lookup_3_4_4_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_4_4_4_3 c0 fallback
  | 4 => lookup_3_4_4_4_4 c0 fallback
  | 5 => lookup_3_4_4_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_4_4_5_2 c0 fallback
  | 3 => lookup_3_4_4_5_3 c0 fallback
  | 4 => lookup_3_4_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_4_4_6_2 c0 fallback
  | 3 => lookup_3_4_4_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_4_5_2_3 c0 fallback
  | 4 => lookup_3_4_5_2_4 c0 fallback
  | 5 => lookup_3_4_5_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_4_5_3_2 c0 fallback
  | 3 => lookup_3_4_5_3_3 c0 fallback
  | 4 => lookup_3_4_5_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_4_5_4_2 c0 fallback
  | 3 => lookup_3_4_5_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_4_5_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_4_6_2_2 c0 fallback
  | 3 => lookup_3_4_6_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_4_6_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_5_2_4_5 c0 fallback
  | 6 => lookup_3_5_2_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_5_2_5_4 c0 fallback
  | 5 => lookup_3_5_2_5_5 c0 fallback
  | 6 => lookup_3_5_2_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_5_2_6_4 c0 fallback
  | 5 => lookup_3_5_2_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_5_3_3_4 c0 fallback
  | 5 => lookup_3_5_3_3_5 c0 fallback
  | 6 => lookup_3_5_3_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_5_3_4_3 c0 fallback
  | 4 => lookup_3_5_3_4_4 c0 fallback
  | 5 => lookup_3_5_3_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_5_3_5_3 c0 fallback
  | 4 => lookup_3_5_3_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_5_3_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_5_4_2_4 c0 fallback
  | 5 => lookup_3_5_4_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_5_4_3_3 c0 fallback
  | 4 => lookup_3_5_4_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_5_4_4_2 c0 fallback
  | 3 => lookup_3_5_4_4_3 c0 fallback
  | 4 => lookup_3_5_4_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_5_4_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_5_5_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_5_5_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_6_2_4_4 c0 fallback
  | 5 => lookup_3_6_2_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_6_2_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_6_3_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_6_3_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_2_4_4_5 c0 fallback
  | 6 => lookup_4_2_4_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_2_4_5_4 c0 fallback
  | 5 => lookup_4_2_4_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_2_4_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_2_5_3_4 c0 fallback
  | 5 => lookup_4_2_5_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_2_5_4_3 c0 fallback
  | 4 => lookup_4_2_5_4_4 c0 fallback
  | 5 => lookup_4_2_5_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_2_5_5_3 c0 fallback
  | 4 => lookup_4_2_5_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_2_6_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_2_6_3_3 c0 fallback
  | 4 => lookup_4_2_6_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_2_6_4_2 c0 fallback
  | 3 => lookup_4_2_6_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_3_3_4_5 c0 fallback
  | 6 => lookup_4_3_3_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_3_3_5_4 c0 fallback
  | 5 => lookup_4_3_3_5_5 c0 fallback
  | 6 => lookup_4_3_3_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_3_3_6_4 c0 fallback
  | 5 => lookup_4_3_3_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_3_4_3_4 c0 fallback
  | 5 => lookup_4_3_4_3_5 c0 fallback
  | 6 => lookup_4_3_4_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_3_4_4_3 c0 fallback
  | 4 => lookup_4_3_4_4_4 c0 fallback
  | 5 => lookup_4_3_4_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_3_4_5_3 c0 fallback
  | 4 => lookup_4_3_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_3_4_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_3_5_2_4 c0 fallback
  | 5 => lookup_4_3_5_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_3_5_3_3 c0 fallback
  | 4 => lookup_4_3_5_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_3_5_4_2 c0 fallback
  | 3 => lookup_4_3_5_4_3 c0 fallback
  | 4 => lookup_4_3_5_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_3_5_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_3_6_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_3_6_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_4_2_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_4_2_5_5 c0 fallback
  | 6 => lookup_4_4_2_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_4_2_6_4 c0 fallback
  | 5 => lookup_4_4_2_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_4_3_3_5 c0 fallback
  | 6 => lookup_4_4_3_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_4_3_4_4 c0 fallback
  | 5 => lookup_4_4_3_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_4_3_5_3 c0 fallback
  | 4 => lookup_4_4_3_5_4 c0 fallback
  | 5 => lookup_4_4_3_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_4_3_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_4_4_2_4 c0 fallback
  | 5 => lookup_4_4_4_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_4_4_3_3 c0 fallback
  | 4 => lookup_4_4_4_3_4 c0 fallback
  | 5 => lookup_4_4_4_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_4_4_4_2 c0 fallback
  | 3 => lookup_4_4_4_4_3 c0 fallback
  | 4 => lookup_4_4_4_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_4_4_5_2 c0 fallback
  | 3 => lookup_4_4_4_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_4_5_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_4_5_3_2 c0 fallback
  | 3 => lookup_4_4_5_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_5_2_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_5_2_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_5_3_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_5_3_4_3 c0 fallback
  | 4 => lookup_4_5_3_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_2_4_4_4 c0 fallback
  | 5 => lookup_5_2_4_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_2_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_2_5_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_2_5_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_3_3_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_3_3_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_3_4_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_3_4_4_3 c0 fallback
  | 4 => lookup_5_3_4_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_1_5_4_4 c0 c1 fallback
  | 5 => lookup_1_5_4_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_5_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_1_5_5_3 c0 c1 fallback
  | 4 => lookup_1_5_5_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_6_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_1_6_3_4 c0 c1 fallback
  | 5 => lookup_1_6_3_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_6_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_1_6_4_3 c0 c1 fallback
  | 4 => lookup_1_6_4_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_3_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_2_3_5_4 c0 c1 fallback
  | 5 => lookup_2_3_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_3_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_2_3_6_3 c0 c1 fallback
  | 4 => lookup_2_3_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_4_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_2_4_3_5 c0 c1 fallback
  | 6 => lookup_2_4_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_4_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_2_4_4_3 c0 c1 fallback
  | 4 => lookup_2_4_4_4 c0 c1 fallback
  | 5 => lookup_2_4_4_5 c0 c1 fallback
  | 6 => lookup_2_4_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_4_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_2_4_5_2 c0 c1 fallback
  | 3 => lookup_2_4_5_3 c0 c1 fallback
  | 4 => lookup_2_4_5_4 c0 c1 fallback
  | 5 => lookup_2_4_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_4_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_2_4_6_2 c0 c1 fallback
  | 3 => lookup_2_4_6_3 c0 c1 fallback
  | 4 => lookup_2_4_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_5_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_2_5_2_5 c0 c1 fallback
  | 6 => lookup_2_5_2_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_5_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_2_5_3_3 c0 c1 fallback
  | 4 => lookup_2_5_3_4 c0 c1 fallback
  | 5 => lookup_2_5_3_5 c0 c1 fallback
  | 6 => lookup_2_5_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_5_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_2_5_4_2 c0 c1 fallback
  | 3 => lookup_2_5_4_3 c0 c1 fallback
  | 4 => lookup_2_5_4_4 c0 c1 fallback
  | 5 => lookup_2_5_4_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_5_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_2_5_5_2 c0 c1 fallback
  | 3 => lookup_2_5_5_3 c0 c1 fallback
  | 4 => lookup_2_5_5_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_6_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_2_6_2_4 c0 c1 fallback
  | 5 => lookup_2_6_2_5 c0 c1 fallback
  | 6 => lookup_2_6_2_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_6_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_2_6_3_3 c0 c1 fallback
  | 4 => lookup_2_6_3_4 c0 c1 fallback
  | 5 => lookup_2_6_3_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_6_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_2_6_4_2 c0 c1 fallback
  | 3 => lookup_2_6_4_3 c0 c1 fallback
  | 4 => lookup_2_6_4_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_2_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_3_2_5_4 c0 c1 fallback
  | 5 => lookup_3_2_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_2_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_3_2_6_3 c0 c1 fallback
  | 4 => lookup_3_2_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_3_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_3_3_3_5 c0 c1 fallback
  | 6 => lookup_3_3_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_3_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_3_3_4_3 c0 c1 fallback
  | 4 => lookup_3_3_4_4 c0 c1 fallback
  | 5 => lookup_3_3_4_5 c0 c1 fallback
  | 6 => lookup_3_3_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_3_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_3_3_5_2 c0 c1 fallback
  | 3 => lookup_3_3_5_3 c0 c1 fallback
  | 4 => lookup_3_3_5_4 c0 c1 fallback
  | 5 => lookup_3_3_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_3_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_3_3_6_2 c0 c1 fallback
  | 3 => lookup_3_3_6_3 c0 c1 fallback
  | 4 => lookup_3_3_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_4_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_3_4_2_5 c0 c1 fallback
  | 6 => lookup_3_4_2_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_4_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_3_4_3_3 c0 c1 fallback
  | 4 => lookup_3_4_3_4 c0 c1 fallback
  | 5 => lookup_3_4_3_5 c0 c1 fallback
  | 6 => lookup_3_4_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_4_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_3_4_4_2 c0 c1 fallback
  | 3 => lookup_3_4_4_3 c0 c1 fallback
  | 4 => lookup_3_4_4_4 c0 c1 fallback
  | 5 => lookup_3_4_4_5 c0 c1 fallback
  | 6 => lookup_3_4_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_4_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_3_4_5_2 c0 c1 fallback
  | 3 => lookup_3_4_5_3 c0 c1 fallback
  | 4 => lookup_3_4_5_4 c0 c1 fallback
  | 5 => lookup_3_4_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_4_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_3_4_6_2 c0 c1 fallback
  | 3 => lookup_3_4_6_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_5_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_3_5_2_4 c0 c1 fallback
  | 5 => lookup_3_5_2_5 c0 c1 fallback
  | 6 => lookup_3_5_2_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_5_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_3_5_3_3 c0 c1 fallback
  | 4 => lookup_3_5_3_4 c0 c1 fallback
  | 5 => lookup_3_5_3_5 c0 c1 fallback
  | 6 => lookup_3_5_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_5_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_3_5_4_2 c0 c1 fallback
  | 3 => lookup_3_5_4_3 c0 c1 fallback
  | 4 => lookup_3_5_4_4 c0 c1 fallback
  | 5 => lookup_3_5_4_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_5_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_3_5_5_2 c0 c1 fallback
  | 3 => lookup_3_5_5_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_6_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_3_6_2_4 c0 c1 fallback
  | 5 => lookup_3_6_2_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_6_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_3_6_3_3 c0 c1 fallback
  | 4 => lookup_3_6_3_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_2_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_4_2_4_4 c0 c1 fallback
  | 5 => lookup_4_2_4_5 c0 c1 fallback
  | 6 => lookup_4_2_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_2_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_4_2_5_3 c0 c1 fallback
  | 4 => lookup_4_2_5_4 c0 c1 fallback
  | 5 => lookup_4_2_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_2_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_4_2_6_2 c0 c1 fallback
  | 3 => lookup_4_2_6_3 c0 c1 fallback
  | 4 => lookup_4_2_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_3_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_4_3_3_4 c0 c1 fallback
  | 5 => lookup_4_3_3_5 c0 c1 fallback
  | 6 => lookup_4_3_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_3_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_4_3_4_3 c0 c1 fallback
  | 4 => lookup_4_3_4_4 c0 c1 fallback
  | 5 => lookup_4_3_4_5 c0 c1 fallback
  | 6 => lookup_4_3_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_3_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_4_3_5_2 c0 c1 fallback
  | 3 => lookup_4_3_5_3 c0 c1 fallback
  | 4 => lookup_4_3_5_4 c0 c1 fallback
  | 5 => lookup_4_3_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_3_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_4_3_6_2 c0 c1 fallback
  | 3 => lookup_4_3_6_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_4_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_4_4_2_4 c0 c1 fallback
  | 5 => lookup_4_4_2_5 c0 c1 fallback
  | 6 => lookup_4_4_2_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_4_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_4_4_3_3 c0 c1 fallback
  | 4 => lookup_4_4_3_4 c0 c1 fallback
  | 5 => lookup_4_4_3_5 c0 c1 fallback
  | 6 => lookup_4_4_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_4_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_4_4_4_2 c0 c1 fallback
  | 3 => lookup_4_4_4_3 c0 c1 fallback
  | 4 => lookup_4_4_4_4 c0 c1 fallback
  | 5 => lookup_4_4_4_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_4_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_4_4_5_2 c0 c1 fallback
  | 3 => lookup_4_4_5_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_5_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_4_5_2_4 c0 c1 fallback
  | 5 => lookup_4_5_2_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_5_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_4_5_3_3 c0 c1 fallback
  | 4 => lookup_4_5_3_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_2_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_5_2_4_4 c0 c1 fallback
  | 5 => lookup_5_2_4_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_2_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_5_2_5_3 c0 c1 fallback
  | 4 => lookup_5_2_5_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_3_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_5_3_3_4 c0 c1 fallback
  | 5 => lookup_5_3_3_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_3_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_5_3_4_3 c0 c1 fallback
  | 4 => lookup_5_3_4_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_5 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 4 => lookup_1_5_4 c0 c1 c2 fallback
  | 5 => lookup_1_5_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_1_6 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_1_6_3 c0 c1 c2 fallback
  | 4 => lookup_1_6_4 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_2_3 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 5 => lookup_2_3_5 c0 c1 c2 fallback
  | 6 => lookup_2_3_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_2_4 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_2_4_3 c0 c1 c2 fallback
  | 4 => lookup_2_4_4 c0 c1 c2 fallback
  | 5 => lookup_2_4_5 c0 c1 c2 fallback
  | 6 => lookup_2_4_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_2_5 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_2_5_2 c0 c1 c2 fallback
  | 3 => lookup_2_5_3 c0 c1 c2 fallback
  | 4 => lookup_2_5_4 c0 c1 c2 fallback
  | 5 => lookup_2_5_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_2_6 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_2_6_2 c0 c1 c2 fallback
  | 3 => lookup_2_6_3 c0 c1 c2 fallback
  | 4 => lookup_2_6_4 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_3_2 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 5 => lookup_3_2_5 c0 c1 c2 fallback
  | 6 => lookup_3_2_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_3_3 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_3_3_3 c0 c1 c2 fallback
  | 4 => lookup_3_3_4 c0 c1 c2 fallback
  | 5 => lookup_3_3_5 c0 c1 c2 fallback
  | 6 => lookup_3_3_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_3_4 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_3_4_2 c0 c1 c2 fallback
  | 3 => lookup_3_4_3 c0 c1 c2 fallback
  | 4 => lookup_3_4_4 c0 c1 c2 fallback
  | 5 => lookup_3_4_5 c0 c1 c2 fallback
  | 6 => lookup_3_4_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_3_5 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_3_5_2 c0 c1 c2 fallback
  | 3 => lookup_3_5_3 c0 c1 c2 fallback
  | 4 => lookup_3_5_4 c0 c1 c2 fallback
  | 5 => lookup_3_5_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_3_6 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_3_6_2 c0 c1 c2 fallback
  | 3 => lookup_3_6_3 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_4_2 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 4 => lookup_4_2_4 c0 c1 c2 fallback
  | 5 => lookup_4_2_5 c0 c1 c2 fallback
  | 6 => lookup_4_2_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_4_3 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_4_3_3 c0 c1 c2 fallback
  | 4 => lookup_4_3_4 c0 c1 c2 fallback
  | 5 => lookup_4_3_5 c0 c1 c2 fallback
  | 6 => lookup_4_3_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_4_4 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_4_4_2 c0 c1 c2 fallback
  | 3 => lookup_4_4_3 c0 c1 c2 fallback
  | 4 => lookup_4_4_4 c0 c1 c2 fallback
  | 5 => lookup_4_4_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_4_5 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_4_5_2 c0 c1 c2 fallback
  | 3 => lookup_4_5_3 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_5_2 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 4 => lookup_5_2_4 c0 c1 c2 fallback
  | 5 => lookup_5_2_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_5_3 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_5_3_3 c0 c1 c2 fallback
  | 4 => lookup_5_3_4 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_1 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 5 => lookup_1_5 c0 c1 c2 c3 fallback
  | 6 => lookup_1_6 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup_2 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 3 => lookup_2_3 c0 c1 c2 c3 fallback
  | 4 => lookup_2_4 c0 c1 c2 c3 fallback
  | 5 => lookup_2_5 c0 c1 c2 c3 fallback
  | 6 => lookup_2_6 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup_3 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 2 => lookup_3_2 c0 c1 c2 c3 fallback
  | 3 => lookup_3_3 c0 c1 c2 c3 fallback
  | 4 => lookup_3_4 c0 c1 c2 c3 fallback
  | 5 => lookup_3_5 c0 c1 c2 c3 fallback
  | 6 => lookup_3_6 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup_4 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 2 => lookup_4_2 c0 c1 c2 c3 fallback
  | 3 => lookup_4_3 c0 c1 c2 c3 fallback
  | 4 => lookup_4_4 c0 c1 c2 c3 fallback
  | 5 => lookup_4_5 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup_5 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 2 => lookup_5_2 c0 c1 c2 c3 fallback
  | 3 => lookup_5_3 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup (c0 c1 c2 c3 c4 c5 : Int) (fallback : Nat) : Nat :=
  match (c5 + 4).toNat with
  | 1 => lookup_1 c0 c1 c2 c3 c4 fallback
  | 2 => lookup_2 c0 c1 c2 c3 c4 fallback
  | 3 => lookup_3 c0 c1 c2 c3 c4 fallback
  | 4 => lookup_4 c0 c1 c2 c3 c4 fallback
  | 5 => lookup_5 c0 c1 c2 c3 c4 fallback
  | _ => fallback

end Submission.E8OrbitLookup.Part07
