import Submission.E8OrbitLookup.Part07

namespace Submission.E8OrbitLookup.Part10

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

@[reducible] def lookup_3_5_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40923
  | _ => fallback

@[reducible] def lookup_3_5_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23571
  | _ => fallback

@[reducible] def lookup_3_5_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 25076
  | _ => fallback

@[reducible] def lookup_3_5_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42178
  | _ => fallback

@[reducible] def lookup_3_5_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 26604
  | _ => fallback

@[reducible] def lookup_3_6_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 26590
  | _ => fallback

@[reducible] def lookup_3_6_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43417
  | _ => fallback

@[reducible] def lookup_3_6_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28127
  | _ => fallback

@[reducible] def lookup_3_6_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44603
  | _ => fallback

@[reducible] def lookup_3_6_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29668
  | _ => fallback

@[reducible] def lookup_3_6_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 28062
  | _ => fallback

@[reducible] def lookup_3_6_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45729
  | 4 => 11672
  | _ => fallback

@[reducible] def lookup_3_6_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 29603
  | _ => fallback

@[reducible] def lookup_3_6_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31137
  | _ => fallback

@[reducible] def lookup_3_7_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32659
  | _ => fallback

@[reducible] def lookup_4_3_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42221
  | _ => fallback

@[reducible] def lookup_4_3_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 25090
  | _ => fallback

@[reducible] def lookup_4_3_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 26611
  | _ => fallback

@[reducible] def lookup_4_3_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43424
  | _ => fallback

@[reducible] def lookup_4_3_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28148
  | _ => fallback

@[reducible] def lookup_4_4_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43466
  | _ => fallback

@[reducible] def lookup_4_4_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26625
  | _ => fallback

@[reducible] def lookup_4_4_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44660
  | _ => fallback

@[reducible] def lookup_4_4_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 44693
  | _ => fallback

@[reducible] def lookup_4_4_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51542
  | 5 => 27122
  | _ => fallback

@[reducible] def lookup_4_4_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45792
  | 4 => 15095
  | _ => fallback

@[reducible] def lookup_4_4_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43280
  | 5 => 13472
  | _ => fallback

@[reducible] def lookup_4_4_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28663
  | _ => fallback

@[reducible] def lookup_4_4_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28169
  | _ => fallback

@[reducible] def lookup_4_4_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 45824
  | 3 => 14718
  | _ => fallback

@[reducible] def lookup_4_4_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 28170
  | _ => fallback

@[reducible] def lookup_4_4_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44476
  | 6 => 14696
  | _ => fallback

@[reducible] def lookup_4_4_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30206
  | _ => fallback

@[reducible] def lookup_4_4_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52208
  | 5 => 28649
  | _ => fallback

@[reducible] def lookup_4_4_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45583
  | 4 => 10931
  | _ => fallback

@[reducible] def lookup_4_4_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 29718
  | _ => fallback

@[reducible] def lookup_4_4_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44659
  | _ => fallback

@[reducible] def lookup_4_4_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30192
  | _ => fallback

@[reducible] def lookup_4_4_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 15988
  | _ => fallback

@[reducible] def lookup_4_4_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 29717
  | _ => fallback

@[reducible] def lookup_4_4_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46893
  | 5 => 16011
  | _ => fallback

@[reducible] def lookup_4_4_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45791
  | _ => fallback

@[reducible] def lookup_4_4_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31722
  | _ => fallback

@[reducible] def lookup_4_4_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 17329
  | _ => fallback

@[reducible] def lookup_4_4_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46862
  | 4 => 16409
  | _ => fallback

@[reducible] def lookup_4_4_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 31256
  | _ => fallback

@[reducible] def lookup_4_5_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 28155
  | _ => fallback

@[reducible] def lookup_4_5_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44617
  | _ => fallback

@[reducible] def lookup_4_5_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 29696
  | _ => fallback

@[reducible] def lookup_4_5_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 29704
  | _ => fallback

@[reducible] def lookup_4_5_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45612
  | 6 => 15984
  | _ => fallback

@[reducible] def lookup_4_5_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31735
  | _ => fallback

@[reducible] def lookup_4_5_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52814
  | 5 => 30180
  | _ => fallback

@[reducible] def lookup_4_5_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46662
  | 4 => 12054
  | _ => fallback

@[reducible] def lookup_4_5_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 31244
  | _ => fallback

@[reducible] def lookup_4_5_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45750
  | _ => fallback

@[reducible] def lookup_4_5_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31710
  | _ => fallback

@[reducible] def lookup_4_5_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 17325
  | _ => fallback

@[reducible] def lookup_4_5_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 45751
  | _ => fallback

@[reducible] def lookup_4_5_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 31237
  | _ => fallback

@[reducible] def lookup_4_5_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53363
  | 6 => 31687
  | _ => fallback

@[reducible] def lookup_4_5_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47677
  | 5 => 13236
  | _ => fallback

@[reducible] def lookup_4_5_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 32764
  | _ => fallback

@[reducible] def lookup_4_5_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46685
  | 6 => 17314
  | _ => fallback

@[reducible] def lookup_4_5_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53844
  | 4 => 22522
  | 5 => 3349
  | _ => fallback

@[reducible] def lookup_4_5_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 46823
  | 3 => 14474
  | _ => fallback

@[reducible] def lookup_4_5_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 29703
  | _ => fallback

@[reducible] def lookup_4_5_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47659
  | 4 => 13209
  | _ => fallback

@[reducible] def lookup_4_5_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 33202
  | 3 => 3886
  | _ => fallback

@[reducible] def lookup_4_5_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31236
  | _ => fallback

@[reducible] def lookup_4_5_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 18699
  | _ => fallback

@[reducible] def lookup_4_5_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 46822
  | _ => fallback

@[reducible] def lookup_4_5_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 33226
  | _ => fallback

@[reducible] def lookup_4_5_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 18711
  | _ => fallback

@[reducible] def lookup_4_5_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 31243
  | _ => fallback

@[reducible] def lookup_4_5_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48598
  | 5 => 14441
  | _ => fallback

@[reducible] def lookup_4_5_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34698
  | 4 => 4478
  | _ => fallback

@[reducible] def lookup_4_5_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33251
  | _ => fallback

@[reducible] def lookup_4_5_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 47831
  | 3 => 15731
  | _ => fallback

@[reducible] def lookup_4_5_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 32770
  | _ => fallback

@[reducible] def lookup_4_5_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 32763
  | _ => fallback

@[reducible] def lookup_4_5_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20126
  | _ => fallback

@[reducible] def lookup_4_5_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34271
  | _ => fallback

@[reducible] def lookup_4_6_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 31257
  | _ => fallback

@[reducible] def lookup_4_6_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47899
  | 5 => 17354
  | _ => fallback

@[reducible] def lookup_4_6_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46863
  | _ => fallback

@[reducible] def lookup_4_6_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33239
  | _ => fallback

@[reducible] def lookup_4_6_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 18715
  | _ => fallback

@[reducible] def lookup_4_6_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47869
  | 4 => 17771
  | _ => fallback

@[reducible] def lookup_4_6_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 32782
  | _ => fallback

@[reducible] def lookup_4_6_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 47832
  | _ => fallback

@[reducible] def lookup_4_6_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34723
  | _ => fallback

@[reducible] def lookup_4_6_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20138
  | _ => fallback

@[reducible] def lookup_4_6_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 32771
  | _ => fallback

@[reducible] def lookup_4_6_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49449
  | 5 => 15730
  | _ => fallback

@[reducible] def lookup_4_6_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36170
  | 4 => 5128
  | _ => fallback

@[reducible] def lookup_4_6_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34735
  | _ => fallback

@[reducible] def lookup_4_6_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 48779
  | 3 => 17069
  | _ => fallback

@[reducible] def lookup_4_6_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 34277
  | _ => fallback

@[reducible] def lookup_4_6_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48816
  | 6 => 19175
  | _ => fallback

@[reducible] def lookup_4_6_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34289
  | _ => fallback

@[reducible] def lookup_4_6_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36196
  | _ => fallback

@[reducible] def lookup_4_6_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49663
  | 4 => 18453
  | _ => fallback

@[reducible] def lookup_4_6_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48843
  | 5 => 18740
  | _ => fallback

@[reducible] def lookup_4_6_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37609
  | 4 => 5837
  | _ => fallback

@[reducible] def lookup_4_6_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 20619
  | _ => fallback

@[reducible] def lookup_4_6_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 20141
  | _ => fallback

@[reducible] def lookup_4_6_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35762
  | _ => fallback

@[reducible] def lookup_4_6_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 21594
  | _ => fallback

@[reducible] def lookup_4_7_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34272
  | _ => fallback

@[reducible] def lookup_4_7_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 21583
  | _ => fallback

@[reducible] def lookup_4_7_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 35756
  | _ => fallback

@[reducible] def lookup_4_7_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37213
  | _ => fallback

@[reducible] def lookup_4_7_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23066
  | _ => fallback

@[reducible] def lookup_5_2_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 28134
  | _ => fallback

@[reducible] def lookup_5_2_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44610
  | _ => fallback

@[reducible] def lookup_5_2_5_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 29675
  | _ => fallback

@[reducible] def lookup_5_2_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45736
  | _ => fallback

@[reducible] def lookup_5_2_6_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31208
  | _ => fallback

@[reducible] def lookup_5_2_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 29610
  | _ => fallback

@[reducible] def lookup_5_2_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46801
  | 4 => 12832
  | _ => fallback

@[reducible] def lookup_5_2_6_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31144
  | _ => fallback

@[reducible] def lookup_5_2_7_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32666
  | _ => fallback

@[reducible] def lookup_5_3_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 29682
  | _ => fallback

@[reducible] def lookup_5_3_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45743
  | _ => fallback

@[reducible] def lookup_5_3_3_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31215
  | _ => fallback

@[reducible] def lookup_5_3_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 31223
  | _ => fallback

@[reducible] def lookup_5_3_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46686
  | 6 => 17321
  | _ => fallback

@[reducible] def lookup_5_3_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33253
  | _ => fallback

@[reducible] def lookup_5_3_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53365
  | 5 => 31702
  | _ => fallback

@[reducible] def lookup_5_3_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47678
  | 4 => 13234
  | _ => fallback

@[reducible] def lookup_5_3_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 32751
  | _ => fallback

@[reducible] def lookup_5_3_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46815
  | _ => fallback

@[reducible] def lookup_5_3_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33218
  | _ => fallback

@[reducible] def lookup_5_3_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 18707
  | _ => fallback

@[reducible] def lookup_5_3_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 46816
  | _ => fallback

@[reducible] def lookup_5_3_5_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 32744
  | _ => fallback

@[reducible] def lookup_5_3_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53859
  | 6 => 33194
  | _ => fallback

@[reducible] def lookup_5_3_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48632
  | 5 => 14473
  | _ => fallback

@[reducible] def lookup_5_3_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34253
  | _ => fallback

@[reducible] def lookup_5_3_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47698
  | 6 => 18695
  | _ => fallback

@[reducible] def lookup_5_3_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54290
  | 4 => 24016
  | 5 => 3878
  | _ => fallback

@[reducible] def lookup_5_3_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 47825
  | 3 => 15762
  | _ => fallback

@[reducible] def lookup_5_3_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 31222
  | _ => fallback

@[reducible] def lookup_5_3_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48617
  | 4 => 14429
  | _ => fallback

@[reducible] def lookup_5_3_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 34690
  | 3 => 4470
  | _ => fallback

@[reducible] def lookup_5_3_5_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 32743
  | _ => fallback

@[reducible] def lookup_5_3_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 20122
  | _ => fallback

@[reducible] def lookup_5_3_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 47824
  | _ => fallback

@[reducible] def lookup_5_3_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34715
  | _ => fallback

@[reducible] def lookup_5_3_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20134
  | _ => fallback

@[reducible] def lookup_5_3_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 32750
  | _ => fallback

@[reducible] def lookup_5_3_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49495
  | 5 => 15713
  | _ => fallback

@[reducible] def lookup_5_3_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36162
  | 4 => 5120
  | _ => fallback

@[reducible] def lookup_5_3_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34748
  | _ => fallback

@[reducible] def lookup_5_3_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 48773
  | 3 => 17051
  | _ => fallback

@[reducible] def lookup_5_3_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 34259
  | _ => fallback

@[reducible] def lookup_5_3_7_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34252
  | _ => fallback

@[reducible] def lookup_5_3_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 21579
  | _ => fallback

@[reducible] def lookup_5_3_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 35738
  | _ => fallback

@[reducible] def lookup_5_4_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46808
  | _ => fallback

@[reducible] def lookup_5_4_2_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32736
  | _ => fallback

@[reducible] def lookup_5_4_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 31151
  | _ => fallback

@[reducible] def lookup_5_4_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47810
  | 4 => 14046
  | _ => fallback

@[reducible] def lookup_5_4_2_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 32673
  | _ => fallback

@[reducible] def lookup_5_4_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 47818
  | _ => fallback

@[reducible] def lookup_5_4_3_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34246
  | _ => fallback

@[reducible] def lookup_5_4_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54301
  | 6 => 34678
  | _ => fallback

@[reducible] def lookup_5_4_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49522
  | 5 => 15761
  | _ => fallback

@[reducible] def lookup_5_4_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 35732
  | _ => fallback

@[reducible] def lookup_5_4_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48648
  | 6 => 20114
  | _ => fallback

@[reducible] def lookup_5_4_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54684
  | 4 => 25527
  | 5 => 4458
  | _ => fallback

@[reducible] def lookup_5_4_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 48767
  | 3 => 17099
  | _ => fallback

@[reducible] def lookup_5_4_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 32680
  | _ => fallback

@[reducible] def lookup_5_4_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49510
  | 4 => 15657
  | _ => fallback

@[reducible] def lookup_5_4_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 36150
  | 3 => 5108
  | _ => fallback

@[reducible] def lookup_5_4_3_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34184
  | _ => fallback

@[reducible] def lookup_5_4_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 21571
  | _ => fallback

@[reducible] def lookup_5_4_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 32681
  | _ => fallback

@[reducible] def lookup_5_4_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48760
  | 6 => 15317
  | _ => fallback

@[reducible] def lookup_5_4_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 49533
  | 7 => 21560
  | _ => fallback

@[reducible] def lookup_5_4_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55033
  | 5 => 27052
  | 6 => 5075
  | _ => fallback

@[reducible] def lookup_5_4_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49645
  | 4 => 18481
  | _ => fallback

@[reducible] def lookup_5_4_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54691
  | 6 => 36135
  | _ => fallback

@[reducible] def lookup_5_4_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45145
  | 5 => 8618
  | _ => fallback

@[reducible] def lookup_5_4_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28582
  | 4 => 3728
  | _ => fallback

@[reducible] def lookup_5_4_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 16632
  | _ => fallback

@[reducible] def lookup_5_4_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47817
  | _ => fallback

@[reducible] def lookup_5_4_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55028
  | 4 => 27039
  | 5 => 5093
  | _ => fallback

@[reducible] def lookup_5_4_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 50355
  | 3 => 9593
  | _ => fallback

@[reducible] def lookup_5_4_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 34192
  | 2 => 5781
  | _ => fallback

@[reducible] def lookup_5_4_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48759
  | 4 => 15316
  | _ => fallback

@[reducible] def lookup_5_4_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 37573
  | 3 => 5801
  | _ => fallback

@[reducible] def lookup_5_4_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 23043
  | _ => fallback

@[reducible] def lookup_5_4_5_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 34185
  | _ => fallback

@[reducible] def lookup_5_4_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 34191
  | _ => fallback

@[reducible] def lookup_5_4_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50340
  | 6 => 16985
  | _ => fallback

@[reducible] def lookup_5_4_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37589
  | 5 => 5817
  | _ => fallback

@[reducible] def lookup_5_4_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 48766
  | _ => fallback

@[reducible] def lookup_5_4_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55332
  | 5 => 28568
  | 6 => 5759
  | _ => fallback

@[reducible] def lookup_5_4_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51103
  | 4 => 10632
  | _ => fallback

@[reducible] def lookup_5_4_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 35673
  | 3 => 6552
  | _ => fallback

@[reducible] def lookup_5_4_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50347
  | 5 => 17097
  | _ => fallback

@[reducible] def lookup_5_4_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30101
  | 4 => 4291
  | _ => fallback

@[reducible] def lookup_5_4_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 18365
  | _ => fallback

@[reducible] def lookup_5_4_5_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34245
  | _ => fallback

@[reducible] def lookup_5_4_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 49651
  | 3 => 18480
  | _ => fallback

@[reducible] def lookup_5_4_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 35679
  | 2 => 6528
  | _ => fallback

@[reducible] def lookup_5_4_6_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 35672
  | _ => fallback

@[reducible] def lookup_5_4_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 23055
  | _ => fallback

@[reducible] def lookup_5_4_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49644
  | 6 => 16631
  | _ => fallback

@[reducible] def lookup_5_4_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38976
  | 5 => 6574
  | _ => fallback

@[reducible] def lookup_5_4_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24548
  | _ => fallback

@[reducible] def lookup_5_4_6_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 35731
  | _ => fallback

@[reducible] def lookup_5_4_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50466
  | 4 => 19906
  | _ => fallback

@[reducible] def lookup_5_4_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 37132
  | 3 => 7360
  | _ => fallback

@[reducible] def lookup_5_4_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37189
  | _ => fallback

@[reducible] def lookup_5_4_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 17994
  | _ => fallback

@[reducible] def lookup_5_5_1_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34177
  | _ => fallback

@[reducible] def lookup_5_5_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 48774
  | _ => fallback

@[reducible] def lookup_5_5_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36188
  | _ => fallback

@[reducible] def lookup_5_5_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 21591
  | _ => fallback

@[reducible] def lookup_5_5_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 34260
  | _ => fallback

@[reducible] def lookup_5_5_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50329
  | 5 => 17050
  | _ => fallback

@[reducible] def lookup_5_5_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37601
  | 4 => 5829
  | _ => fallback

@[reducible] def lookup_5_5_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36223
  | _ => fallback

@[reducible] def lookup_5_5_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 49657
  | 3 => 18435
  | _ => fallback

@[reducible] def lookup_5_5_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 35744
  | _ => fallback

@[reducible] def lookup_5_5_3_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 35666
  | _ => fallback

@[reducible] def lookup_5_5_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 35680
  | _ => fallback

@[reducible] def lookup_5_5_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51096
  | 6 => 18364
  | _ => fallback

@[reducible] def lookup_5_5_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38992
  | 5 => 6590
  | _ => fallback

@[reducible] def lookup_5_5_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 49652
  | _ => fallback

@[reducible] def lookup_5_5_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55593
  | 5 => 30090
  | 6 => 6500
  | _ => fallback

@[reducible] def lookup_5_5_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51798
  | 4 => 11732
  | _ => fallback

@[reducible] def lookup_5_5_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 37126
  | 3 => 7386
  | _ => fallback

@[reducible] def lookup_5_5_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51083
  | 5 => 18423
  | _ => fallback

@[reducible] def lookup_5_5_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31611
  | 4 => 4913
  | _ => fallback

@[reducible] def lookup_5_5_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 19790
  | _ => fallback

@[reducible] def lookup_5_5_3_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35665
  | _ => fallback

@[reducible] def lookup_5_5_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 50472
  | 3 => 19852
  | _ => fallback

@[reducible] def lookup_5_5_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 37138
  | 2 => 7329
  | _ => fallback

@[reducible] def lookup_5_5_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 37663
  | _ => fallback

@[reducible] def lookup_5_5_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50478
  | 5 => 19864
  | _ => fallback

@[reducible] def lookup_5_5_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51784
  | 6 => 19778
  | _ => fallback

@[reducible] def lookup_5_5_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33118
  | 5 => 5584
  | _ => fallback

@[reducible] def lookup_5_5_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 21251
  | _ => fallback

@[reducible] def lookup_5_5_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37628
  | _ => fallback

@[reducible] def lookup_5_5_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52426
  | 4 => 12894
  | _ => fallback

@[reducible] def lookup_5_5_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 39069
  | 3 => 6330
  | _ => fallback

@[reducible] def lookup_5_5_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39004
  | 4 => 6602
  | _ => fallback

@[reducible] def lookup_5_5_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 21239
  | _ => fallback

@[reducible] def lookup_5_5_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37201
  | _ => fallback

@[reducible] def lookup_5_5_5_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 37125
  | _ => fallback

@[reducible] def lookup_5_5_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51229
  | 5 => 21315
  | _ => fallback

@[reducible] def lookup_5_5_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38561
  | 4 => 8224
  | _ => fallback

@[reducible] def lookup_5_5_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40348
  | 5 => 7426
  | _ => fallback

@[reducible] def lookup_5_5_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 22727
  | _ => fallback

@[reducible] def lookup_5_5_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23075
  | _ => fallback

@[reducible] def lookup_5_5_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 38549
  | 3 => 8285
  | _ => fallback

@[reducible] def lookup_5_6_1_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 35739
  | _ => fallback

@[reducible] def lookup_5_6_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23063
  | _ => fallback

@[reducible] def lookup_5_6_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37195
  | _ => fallback

@[reducible] def lookup_5_6_2_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 37133
  | _ => fallback

@[reducible] def lookup_5_6_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 24560
  | _ => fallback

@[reducible] def lookup_5_6_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50467
  | 6 => 17995
  | _ => fallback

@[reducible] def lookup_5_6_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40332
  | 5 => 7410
  | _ => fallback

@[reducible] def lookup_5_6_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 26069
  | _ => fallback

@[reducible] def lookup_5_6_2_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37190
  | _ => fallback

@[reducible] def lookup_5_6_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51223
  | 4 => 21364
  | _ => fallback

@[reducible] def lookup_5_6_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 38555
  | 3 => 8258
  | _ => fallback

@[reducible] def lookup_5_6_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38611
  | _ => fallback

@[reducible] def lookup_5_6_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 19399
  | _ => fallback

@[reducible] def lookup_5_6_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38617
  | _ => fallback

@[reducible] def lookup_5_6_3_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 38550
  | _ => fallback

@[reducible] def lookup_5_6_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51920
  | 5 => 22805
  | _ => fallback

@[reducible] def lookup_5_6_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39937
  | 4 => 9176
  | _ => fallback

@[reducible] def lookup_5_6_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41643
  | 5 => 8311
  | _ => fallback

@[reducible] def lookup_5_6_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24239
  | _ => fallback

@[reducible] def lookup_5_6_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24567
  | _ => fallback

@[reducible] def lookup_5_6_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 39931
  | 3 => 9213
  | _ => fallback

@[reducible] def lookup_5_6_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39990
  | _ => fallback

@[reducible] def lookup_5_6_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20845
  | _ => fallback

@[reducible] def lookup_5_6_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 26080
  | _ => fallback

@[reducible] def lookup_5_6_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41266
  | 4 => 10193
  | _ => fallback

@[reducible] def lookup_5_6_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27601
  | _ => fallback

@[reducible] def lookup_6_1_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34170
  | _ => fallback

@[reducible] def lookup_6_2_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 32783
  | _ => fallback

@[reducible] def lookup_6_2_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48844
  | 5 => 18742
  | _ => fallback

@[reducible] def lookup_6_2_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47870
  | _ => fallback

@[reducible] def lookup_6_2_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34737
  | _ => fallback

@[reducible] def lookup_6_2_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 20143
  | _ => fallback

@[reducible] def lookup_6_2_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48817
  | 4 => 19176
  | _ => fallback

@[reducible] def lookup_6_2_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 34290
  | _ => fallback

@[reducible] def lookup_6_2_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 48780
  | _ => fallback

@[reducible] def lookup_6_2_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36198
  | _ => fallback

@[reducible] def lookup_6_2_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 21596
  | _ => fallback

@[reducible] def lookup_6_2_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 34278
  | _ => fallback

@[reducible] def lookup_6_2_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50287
  | 5 => 17067
  | _ => fallback

@[reducible] def lookup_6_2_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37611
  | 4 => 5839
  | _ => fallback

@[reducible] def lookup_6_2_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36211
  | _ => fallback

@[reducible] def lookup_6_2_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 49664
  | 3 => 18452
  | _ => fallback

@[reducible] def lookup_6_2_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 35763
  | _ => fallback

@[reducible] def lookup_6_2_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49698
  | 6 => 20622
  | _ => fallback

@[reducible] def lookup_6_2_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35774
  | _ => fallback

@[reducible] def lookup_6_2_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37639
  | _ => fallback

@[reducible] def lookup_6_2_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50484
  | 4 => 19880
  | _ => fallback

@[reducible] def lookup_6_2_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49723
  | 5 => 20171
  | _ => fallback

@[reducible] def lookup_6_2_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39015
  | 4 => 6613
  | _ => fallback

@[reducible] def lookup_6_2_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 22094
  | _ => fallback

@[reducible] def lookup_6_2_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 21600
  | _ => fallback

@[reducible] def lookup_6_2_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37219
  | _ => fallback

@[reducible] def lookup_6_2_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23081
  | _ => fallback

@[reducible] def lookup_6_3_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35658
  | _ => fallback

@[reducible] def lookup_6_3_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 49658
  | _ => fallback

@[reducible] def lookup_6_3_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37630
  | _ => fallback

@[reducible] def lookup_6_3_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23077
  | _ => fallback

@[reducible] def lookup_6_3_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 35745
  | _ => fallback

@[reducible] def lookup_6_3_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51060
  | 5 => 18433
  | _ => fallback

@[reducible] def lookup_6_3_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39006
  | 4 => 6604
  | _ => fallback

@[reducible] def lookup_6_3_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37653
  | _ => fallback

@[reducible] def lookup_6_3_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 50479
  | 3 => 19863
  | _ => fallback

@[reducible] def lookup_6_3_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 37202
  | _ => fallback

@[reducible] def lookup_6_3_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 37119
  | _ => fallback

@[reducible] def lookup_6_3_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 37139
  | _ => fallback

@[reducible] def lookup_6_3_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51769
  | 6 => 19788
  | _ => fallback

@[reducible] def lookup_6_3_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40350
  | 5 => 7428
  | _ => fallback

@[reducible] def lookup_6_3_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 50473
  | _ => fallback

@[reducible] def lookup_6_3_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55812
  | 5 => 31591
  | 6 => 7296
  | _ => fallback

@[reducible] def lookup_6_3_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52415
  | 4 => 12896
  | _ => fallback

@[reducible] def lookup_6_3_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 38543
  | 3 => 8287
  | _ => fallback

@[reducible] def lookup_6_3_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51756
  | 5 => 19849
  | _ => fallback

@[reducible] def lookup_6_3_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33099
  | 4 => 5572
  | _ => fallback

@[reducible] def lookup_6_3_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 21250
  | _ => fallback

@[reducible] def lookup_6_3_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37118
  | _ => fallback

@[reducible] def lookup_6_3_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 51230
  | 3 => 21312
  | _ => fallback

@[reducible] def lookup_6_3_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 38562
  | 2 => 8187
  | _ => fallback

@[reducible] def lookup_6_3_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 39060
  | _ => fallback

@[reducible] def lookup_6_3_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51235
  | 5 => 21326
  | _ => fallback

@[reducible] def lookup_6_3_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52401
  | 6 => 21236
  | _ => fallback

@[reducible] def lookup_6_3_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34589
  | 5 => 6299
  | _ => fallback

@[reducible] def lookup_6_3_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 22738
  | _ => fallback

@[reducible] def lookup_6_3_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39036
  | _ => fallback

@[reducible] def lookup_6_3_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52988
  | 4 => 14112
  | _ => fallback

@[reducible] def lookup_6_3_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 40419
  | 3 => 7109
  | _ => fallback

@[reducible] def lookup_6_3_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40364
  | 4 => 7442
  | _ => fallback

@[reducible] def lookup_6_3_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 22724
  | _ => fallback

@[reducible] def lookup_6_3_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38623
  | _ => fallback

@[reducible] def lookup_6_3_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 38542
  | _ => fallback

@[reducible] def lookup_6_3_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51926
  | 5 => 22803
  | _ => fallback

@[reducible] def lookup_6_3_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39943
  | 4 => 9136
  | _ => fallback

@[reducible] def lookup_6_3_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41663
  | 5 => 8331
  | _ => fallback

@[reducible] def lookup_6_3_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24237
  | _ => fallback

@[reducible] def lookup_6_3_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24583
  | _ => fallback

@[reducible] def lookup_6_3_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 39925
  | 3 => 9245
  | _ => fallback

@[reducible] def lookup_6_4_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50518
  | 6 => 22096
  | _ => fallback

@[reducible] def lookup_6_4_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37230
  | _ => fallback

@[reducible] def lookup_6_4_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39047
  | _ => fallback

@[reducible] def lookup_6_4_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51241
  | 4 => 21341
  | _ => fallback

@[reducible] def lookup_6_4_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50541
  | 5 => 21631
  | _ => fallback

@[reducible] def lookup_6_4_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40375
  | 4 => 7453
  | _ => fallback

@[reducible] def lookup_6_4_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 23595
  | _ => fallback

@[reducible] def lookup_6_4_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 23086
  | _ => fallback

@[reducible] def lookup_6_4_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 40407
  | _ => fallback

@[reducible] def lookup_6_4_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51932
  | 5 => 22815
  | _ => fallback

@[reducible] def lookup_6_4_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52977
  | 6 => 22713
  | _ => fallback

@[reducible] def lookup_6_4_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36056
  | 5 => 7100
  | _ => fallback

@[reducible] def lookup_6_4_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24249
  | _ => fallback

@[reducible] def lookup_6_4_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40396
  | _ => fallback

@[reducible] def lookup_6_4_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53509
  | 4 => 15383
  | _ => fallback

@[reducible] def lookup_6_4_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 41723
  | 3 => 7973
  | _ => fallback

@[reducible] def lookup_6_4_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41679
  | 4 => 8347
  | _ => fallback

@[reducible] def lookup_6_4_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 24225
  | _ => fallback

@[reducible] def lookup_6_4_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 51294
  | 7 => 23119
  | _ => fallback

@[reducible] def lookup_6_4_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41690
  | 6 => 8358
  | _ => fallback

@[reducible] def lookup_6_4_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 25114
  | _ => fallback

@[reducible] def lookup_6_4_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 41712
  | _ => fallback

@[reducible] def lookup_6_4_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53985
  | 5 => 16700
  | _ => fallback

@[reducible] def lookup_6_4_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42957
  | 4 => 8906
  | _ => fallback

@[reducible] def lookup_6_4_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51272
  | 6 => 23597
  | _ => fallback

@[reducible] def lookup_6_4_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37491
  | 5 => 7960
  | _ => fallback

@[reducible] def lookup_6_4_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 51985
  | 3 => 18065
  | 4 => 2006
  | _ => fallback

@[reducible] def lookup_6_4_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 9322
  | _ => fallback

@[reducible] def lookup_6_4_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51937
  | 4 => 22828
  | _ => fallback

@[reducible] def lookup_6_4_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 42979
  | 3 => 8892
  | _ => fallback

@[reducible] def lookup_6_4_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 24627
  | _ => fallback

@[reducible] def lookup_6_4_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 25113
  | _ => fallback

@[reducible] def lookup_6_4_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 24593
  | _ => fallback

@[reducible] def lookup_6_4_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42946
  | 6 => 9311
  | _ => fallback

@[reducible] def lookup_6_4_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 25754
  | _ => fallback

@[reducible] def lookup_6_4_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52567
  | 5 => 24325
  | _ => fallback

@[reducible] def lookup_6_4_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44160
  | 4 => 9886
  | _ => fallback

@[reducible] def lookup_6_4_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 26117
  | _ => fallback

@[reducible] def lookup_6_4_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38650
  | _ => fallback

@[reducible] def lookup_6_4_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25777
  | _ => fallback

@[reducible] def lookup_6_4_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 10338
  | _ => fallback

@[reducible] def lookup_6_4_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26648
  | _ => fallback

@[reducible] def lookup_6_5_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38640
  | _ => fallback

@[reducible] def lookup_6_5_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24588
  | _ => fallback

@[reducible] def lookup_6_5_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40002
  | _ => fallback

@[reducible] def lookup_6_5_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 39926
  | _ => fallback

@[reducible] def lookup_6_5_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52562
  | 5 => 24314
  | _ => fallback

@[reducible] def lookup_6_5_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41278
  | 4 => 10149
  | _ => fallback

@[reducible] def lookup_6_5_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42929
  | 5 => 9294
  | _ => fallback

@[reducible] def lookup_6_5_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25766
  | _ => fallback

@[reducible] def lookup_6_5_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26107
  | _ => fallback

@[reducible] def lookup_6_5_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 41260
  | 3 => 10269
  | _ => fallback

@[reducible] def lookup_6_5_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 26112
  | _ => fallback

@[reducible] def lookup_6_5_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44143
  | 6 => 10321
  | _ => fallback

@[reducible] def lookup_6_5_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 27297
  | _ => fallback

@[reducible] def lookup_6_5_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53140
  | 5 => 25841
  | _ => fallback

@[reducible] def lookup_6_5_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45297
  | 4 => 10942
  | _ => fallback

@[reducible] def lookup_6_5_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 27648
  | _ => fallback

@[reducible] def lookup_6_5_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40017
  | _ => fallback

@[reducible] def lookup_6_5_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27307
  | _ => fallback

@[reducible] def lookup_6_5_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 11409
  | _ => fallback

@[reducible] def lookup_6_5_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 27643
  | _ => fallback

@[reducible] def lookup_6_5_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42549
  | 5 => 11354
  | _ => fallback

@[reducible] def lookup_6_5_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41333
  | _ => fallback

@[reducible] def lookup_6_5_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28843
  | _ => fallback

@[reducible] def lookup_6_5_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 12503
  | _ => fallback

@[reducible] def lookup_6_5_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42566
  | 4 => 11223
  | _ => fallback

@[reducible] def lookup_6_5_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 29183
  | _ => fallback

@[reducible] def lookup_6_6_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28191
  | _ => fallback

@[reducible] def lookup_7_1_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 35757
  | _ => fallback

@[reducible] def lookup_7_1_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23068
  | _ => fallback

@[reducible] def lookup_7_1_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37214
  | _ => fallback

@[reducible] def lookup_7_1_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38634
  | _ => fallback

@[reducible] def lookup_7_1_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24573
  | _ => fallback

@[reducible] def lookup_7_2_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37196
  | _ => fallback

@[reducible] def lookup_7_2_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24569
  | _ => fallback

@[reducible] def lookup_7_2_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38618
  | _ => fallback

@[reducible] def lookup_7_2_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 38556
  | _ => fallback

@[reducible] def lookup_7_2_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 26082
  | _ => fallback

@[reducible] def lookup_7_2_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51224
  | 6 => 19400
  | _ => fallback

@[reducible] def lookup_7_2_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41645
  | 5 => 8313
  | _ => fallback

@[reducible] def lookup_7_2_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27603
  | _ => fallback

@[reducible] def lookup_7_2_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38612
  | _ => fallback

@[reducible] def lookup_7_2_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51921
  | 4 => 22850
  | _ => fallback

@[reducible] def lookup_7_2_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 39938
  | 3 => 9215
  | _ => fallback

@[reducible] def lookup_7_2_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39991
  | _ => fallback

@[reducible] def lookup_7_2_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 20846
  | _ => fallback

@[reducible] def lookup_7_2_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39996
  | _ => fallback

@[reducible] def lookup_7_2_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 39932
  | _ => fallback

@[reducible] def lookup_7_2_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52556
  | 5 => 24316
  | _ => fallback

@[reducible] def lookup_7_2_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41272
  | 4 => 10195
  | _ => fallback

@[reducible] def lookup_7_2_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42908
  | 5 => 9273
  | _ => fallback

@[reducible] def lookup_7_2_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25768
  | _ => fallback

@[reducible] def lookup_7_2_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26091
  | _ => fallback

@[reducible] def lookup_7_2_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 41267
  | 3 => 10236
  | _ => fallback

@[reducible] def lookup_7_2_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41322
  | _ => fallback

@[reducible] def lookup_7_2_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 22316
  | _ => fallback

@[reducible] def lookup_7_2_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 27616
  | _ => fallback

@[reducible] def lookup_7_2_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42555
  | 4 => 11274
  | _ => fallback

@[reducible] def lookup_7_2_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 29140
  | _ => fallback

@[reducible] def lookup_7_3_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40012
  | _ => fallback

@[reducible] def lookup_7_3_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26096
  | _ => fallback

@[reducible] def lookup_7_3_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41328
  | _ => fallback

@[reducible] def lookup_7_3_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 41261
  | _ => fallback

@[reducible] def lookup_7_3_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53135
  | 5 => 25843
  | _ => fallback

@[reducible] def lookup_7_3_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42561
  | 4 => 11225
  | _ => fallback

@[reducible] def lookup_7_3_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44121
  | 5 => 10299
  | _ => fallback

@[reducible] def lookup_7_3_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27309
  | _ => fallback

@[reducible] def lookup_7_3_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 27626
  | _ => fallback

@[reducible] def lookup_7_3_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 42550
  | 3 => 11319
  | _ => fallback

@[reducible] def lookup_7_3_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 27631
  | _ => fallback

@[reducible] def lookup_7_3_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45274
  | 6 => 11386
  | _ => fallback

@[reducible] def lookup_7_3_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28845
  | _ => fallback

@[reducible] def lookup_7_3_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53656
  | 5 => 27382
  | _ => fallback

@[reducible] def lookup_7_3_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46368
  | 4 => 12062
  | _ => fallback

@[reducible] def lookup_7_3_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 29171
  | _ => fallback

@[reducible] def lookup_7_3_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41342
  | _ => fallback

@[reducible] def lookup_7_3_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28856
  | _ => fallback

@[reducible] def lookup_7_3_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 12537
  | _ => fallback

@[reducible] def lookup_7_3_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 29166
  | _ => fallback

@[reducible] def lookup_7_3_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43784
  | 5 => 12466
  | _ => fallback

@[reducible] def lookup_7_3_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42612
  | _ => fallback

@[reducible] def lookup_7_3_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30392
  | _ => fallback

@[reducible] def lookup_7_3_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 13668
  | _ => fallback

@[reducible] def lookup_7_3_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43795
  | 4 => 12364
  | _ => fallback

@[reducible] def lookup_7_3_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 30701
  | _ => fallback

@[reducible] def lookup_7_4_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42607
  | _ => fallback

@[reducible] def lookup_7_4_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23814
  | _ => fallback

@[reducible] def lookup_7_4_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 29155
  | _ => fallback

@[reducible] def lookup_7_4_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43790
  | 4 => 12419
  | _ => fallback

@[reducible] def lookup_7_4_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30674
  | _ => fallback

@[reducible] def lookup_7_4_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 30690
  | _ => fallback

@[reducible] def lookup_7_4_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44964
  | 5 => 13618
  | _ => fallback

@[reducible] def lookup_7_4_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43838
  | _ => fallback

@[reducible] def lookup_7_4_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31926
  | _ => fallback

@[reducible] def lookup_7_4_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 14874
  | _ => fallback

@[reducible] def lookup_7_4_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44969
  | 4 => 13560
  | _ => fallback

@[reducible] def lookup_7_4_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 32213
  | _ => fallback

@[reducible] def lookup_7_4_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 32196
  | _ => fallback

@[reducible] def lookup_7_4_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46082
  | 5 => 14812
  | _ => fallback

@[reducible] def lookup_7_4_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33703
  | _ => fallback

@[reducible] def lookup_7_4_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 25328
  | _ => fallback

@[reducible] def lookup_7_4_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 16112
  | _ => fallback

@[reducible] def lookup_8_2_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29738
  | _ => fallback

@[reducible] def lookup_3_5_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_5_4_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_5_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_5_5_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_5_5_4_3 c0 fallback
  | 4 => lookup_3_5_5_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_6_3_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_6_3_5_4 c0 fallback
  | 5 => lookup_3_6_3_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_6_4_3_4 c0 fallback
  | 5 => lookup_3_6_4_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_6_4_4_3 c0 fallback
  | 4 => lookup_3_6_4_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_6_4_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_6_5_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_7_3_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_3_5_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_3_5_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_3_6_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_3_6_4_3 c0 fallback
  | 4 => lookup_4_3_6_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_4_3_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_4_3_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_4_4_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_4_4_4_4 c0 fallback
  | 5 => lookup_4_4_4_4_5 c0 fallback
  | 6 => lookup_4_4_4_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_4_4_5_4 c0 fallback
  | 5 => lookup_4_4_4_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_4_4_6_3 c0 fallback
  | 4 => lookup_4_4_4_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_4_5_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_4_5_3_4 c0 fallback
  | 5 => lookup_4_4_5_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_4_5_4_3 c0 fallback
  | 4 => lookup_4_4_5_4_4 c0 fallback
  | 5 => lookup_4_4_5_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_4_5_5_2 c0 fallback
  | 3 => lookup_4_4_5_5_3 c0 fallback
  | 4 => lookup_4_4_5_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_4_6_2_3 c0 fallback
  | 4 => lookup_4_4_6_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_4_6_3_2 c0 fallback
  | 3 => lookup_4_4_6_3_3 c0 fallback
  | 4 => lookup_4_4_6_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_4_6_4_2 c0 fallback
  | 3 => lookup_4_4_6_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_5_2_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_5_2_6_5 c0 fallback
  | 6 => lookup_4_5_2_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_5_3_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_5_3_4_5 c0 fallback
  | 6 => lookup_4_5_3_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_5_3_5_4 c0 fallback
  | 5 => lookup_4_5_3_5_5 c0 fallback
  | 6 => lookup_4_5_3_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_5_3_6_3 c0 fallback
  | 4 => lookup_4_5_3_6_4 c0 fallback
  | 5 => lookup_4_5_3_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_5_4_2_5 c0 fallback
  | 6 => lookup_4_5_4_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_5_4_3_4 c0 fallback
  | 5 => lookup_4_5_4_3_5 c0 fallback
  | 6 => lookup_4_5_4_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_5_4_4_3 c0 fallback
  | 4 => lookup_4_5_4_4_4 c0 fallback
  | 5 => lookup_4_5_4_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_5_4_5_2 c0 fallback
  | 3 => lookup_4_5_4_5_3 c0 fallback
  | 4 => lookup_4_5_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_5_4_6_2 c0 fallback
  | 3 => lookup_4_5_4_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_5_5_2_3 c0 fallback
  | 4 => lookup_4_5_5_2_4 c0 fallback
  | 5 => lookup_4_5_5_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_5_5_3_2 c0 fallback
  | 3 => lookup_4_5_5_3_3 c0 fallback
  | 4 => lookup_4_5_5_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_5_5_4_2 c0 fallback
  | 3 => lookup_4_5_5_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_5_5_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_5_6_2_2 c0 fallback
  | 3 => lookup_4_5_6_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_5_6_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_6_2_4_5 c0 fallback
  | 6 => lookup_4_6_2_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_6_2_5_4 c0 fallback
  | 5 => lookup_4_6_2_5_5 c0 fallback
  | 6 => lookup_4_6_2_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_6_2_6_4 c0 fallback
  | 5 => lookup_4_6_2_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_6_3_3_4 c0 fallback
  | 5 => lookup_4_6_3_3_5 c0 fallback
  | 6 => lookup_4_6_3_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_6_3_4_3 c0 fallback
  | 4 => lookup_4_6_3_4_4 c0 fallback
  | 5 => lookup_4_6_3_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_6_3_5_3 c0 fallback
  | 4 => lookup_4_6_3_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_6_3_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_6_4_2_4 c0 fallback
  | 5 => lookup_4_6_4_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_6_4_3_3 c0 fallback
  | 4 => lookup_4_6_4_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_6_4_4_2 c0 fallback
  | 3 => lookup_4_6_4_4_3 c0 fallback
  | 4 => lookup_4_6_4_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_6_4_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_6_5_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_6_5_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_7_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_7_2_4_4 c0 fallback
  | 5 => lookup_4_7_2_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_7_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_7_2_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_7_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_7_3_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_7_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_7_3_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_2_5_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_2_5_5_4 c0 fallback
  | 5 => lookup_5_2_5_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_2_6_3_4 c0 fallback
  | 5 => lookup_5_2_6_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_2_6_4_3 c0 fallback
  | 4 => lookup_5_2_6_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_2_6_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_2_7_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_3_3_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_3_3_6_5 c0 fallback
  | 6 => lookup_5_3_3_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_3_4_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_3_4_4_5 c0 fallback
  | 6 => lookup_5_3_4_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_3_4_5_4 c0 fallback
  | 5 => lookup_5_3_4_5_5 c0 fallback
  | 6 => lookup_5_3_4_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_3_4_6_3 c0 fallback
  | 4 => lookup_5_3_4_6_4 c0 fallback
  | 5 => lookup_5_3_4_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_3_5_2_5 c0 fallback
  | 6 => lookup_5_3_5_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_3_5_3_4 c0 fallback
  | 5 => lookup_5_3_5_3_5 c0 fallback
  | 6 => lookup_5_3_5_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_3_5_4_3 c0 fallback
  | 4 => lookup_5_3_5_4_4 c0 fallback
  | 5 => lookup_5_3_5_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_3_5_5_2 c0 fallback
  | 3 => lookup_5_3_5_5_3 c0 fallback
  | 4 => lookup_5_3_5_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_5_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_3_5_6_2 c0 fallback
  | 3 => lookup_5_3_5_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_3_6_2_3 c0 fallback
  | 4 => lookup_5_3_6_2_4 c0 fallback
  | 5 => lookup_5_3_6_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_3_6_3_2 c0 fallback
  | 3 => lookup_5_3_6_3_3 c0 fallback
  | 4 => lookup_5_3_6_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_3_6_4_2 c0 fallback
  | 3 => lookup_5_3_6_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_3_6_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_3_7_2_2 c0 fallback
  | 3 => lookup_5_3_7_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_3_7_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_4_2_5_6 c0 fallback
  | 7 => lookup_5_4_2_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_4_2_6_5 c0 fallback
  | 6 => lookup_5_4_2_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_4_2_7_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_4_3_3_6 c0 fallback
  | 7 => lookup_5_4_3_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_4_3_4_5 c0 fallback
  | 6 => lookup_5_4_3_4_6 c0 fallback
  | 7 => lookup_5_4_3_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_4_3_5_4 c0 fallback
  | 5 => lookup_5_4_3_5_5 c0 fallback
  | 6 => lookup_5_4_3_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_4_3_6_3 c0 fallback
  | 4 => lookup_5_4_3_6_4 c0 fallback
  | 5 => lookup_5_4_3_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_3_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_4_3_7_3 c0 fallback
  | 4 => lookup_5_4_3_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_4_4_2_5 c0 fallback
  | 6 => lookup_5_4_4_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_4_4_3_4 c0 fallback
  | 5 => lookup_5_4_4_3_5 c0 fallback
  | 6 => lookup_5_4_4_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_4_4_4_3 c0 fallback
  | 4 => lookup_5_4_4_4_4 c0 fallback
  | 5 => lookup_5_4_4_4_5 c0 fallback
  | 6 => lookup_5_4_4_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_4_4_5_2 c0 fallback
  | 3 => lookup_5_4_4_5_3 c0 fallback
  | 4 => lookup_5_4_4_5_4 c0 fallback
  | 5 => lookup_5_4_4_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_4_4_6_2 c0 fallback
  | 3 => lookup_5_4_4_6_3 c0 fallback
  | 4 => lookup_5_4_4_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_4_5_1_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_4_5_2_3 c0 fallback
  | 4 => lookup_5_4_5_2_4 c0 fallback
  | 5 => lookup_5_4_5_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_4_5_3_2 c0 fallback
  | 3 => lookup_5_4_5_3_3 c0 fallback
  | 4 => lookup_5_4_5_3_4 c0 fallback
  | 5 => lookup_5_4_5_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_4_5_4_2 c0 fallback
  | 3 => lookup_5_4_5_4_3 c0 fallback
  | 4 => lookup_5_4_5_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_4_5_5_1 c0 fallback
  | 2 => lookup_5_4_5_5_2 c0 fallback
  | 3 => lookup_5_4_5_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_4_6_1_3 c0 fallback
  | 4 => lookup_5_4_6_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_4_6_2_2 c0 fallback
  | 3 => lookup_5_4_6_2_3 c0 fallback
  | 4 => lookup_5_4_6_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_4_6_3_1 c0 fallback
  | 2 => lookup_5_4_6_3_2 c0 fallback
  | 3 => lookup_5_4_6_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_4_6_4_1 c0 fallback
  | 2 => lookup_5_4_6_4_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_5_1_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_5_2_4_5 c0 fallback
  | 6 => lookup_5_5_2_4_6 c0 fallback
  | 7 => lookup_5_5_2_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_5_2_5_4 c0 fallback
  | 5 => lookup_5_5_2_5_5 c0 fallback
  | 6 => lookup_5_5_2_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_5_2_6_4 c0 fallback
  | 5 => lookup_5_5_2_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_5_2_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_5_3_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_5_3_3_4 c0 fallback
  | 5 => lookup_5_5_3_3_5 c0 fallback
  | 6 => lookup_5_5_3_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_5_3_4_3 c0 fallback
  | 4 => lookup_5_5_3_4_4 c0 fallback
  | 5 => lookup_5_5_3_4_5 c0 fallback
  | 6 => lookup_5_5_3_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_5_3_5_3 c0 fallback
  | 4 => lookup_5_5_3_5_4 c0 fallback
  | 5 => lookup_5_5_3_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_5_3_6_2 c0 fallback
  | 3 => lookup_5_5_3_6_3 c0 fallback
  | 4 => lookup_5_5_3_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_5_4_2_4 c0 fallback
  | 5 => lookup_5_5_4_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_5_4_3_3 c0 fallback
  | 4 => lookup_5_5_4_3_4 c0 fallback
  | 5 => lookup_5_5_4_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_5_4_4_2 c0 fallback
  | 3 => lookup_5_5_4_4_3 c0 fallback
  | 4 => lookup_5_5_4_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_5_4_5_2 c0 fallback
  | 3 => lookup_5_5_4_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_5_5_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_5_5_2_2 c0 fallback
  | 3 => lookup_5_5_5_2_3 c0 fallback
  | 4 => lookup_5_5_5_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_5_5_3_2 c0 fallback
  | 3 => lookup_5_5_5_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_5_5_4_1 c0 fallback
  | 2 => lookup_5_5_5_4_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_6_1_5_5 c0 fallback
  | 6 => lookup_5_6_1_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_6_1_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_6_2_3_5 c0 fallback
  | 6 => lookup_5_6_2_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_6_2_4_4 c0 fallback
  | 5 => lookup_5_6_2_4_5 c0 fallback
  | 6 => lookup_5_6_2_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_6_2_5_3 c0 fallback
  | 4 => lookup_5_6_2_5_4 c0 fallback
  | 5 => lookup_5_6_2_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_6_2_6_3 c0 fallback
  | 4 => lookup_5_6_2_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_6_3_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_6_3_3_3 c0 fallback
  | 4 => lookup_5_6_3_3_4 c0 fallback
  | 5 => lookup_5_6_3_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_6_3_4_3 c0 fallback
  | 4 => lookup_5_6_3_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_6_3_5_2 c0 fallback
  | 3 => lookup_5_6_3_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_6_4_2_3 c0 fallback
  | 4 => lookup_5_6_4_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_6_4_3_2 c0 fallback
  | 3 => lookup_5_6_4_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_6_4_4_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_1_6_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_2_4_4_5 c0 fallback
  | 6 => lookup_6_2_4_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_2_4_5_4 c0 fallback
  | 5 => lookup_6_2_4_5_5 c0 fallback
  | 6 => lookup_6_2_4_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_2_4_6_4 c0 fallback
  | 5 => lookup_6_2_4_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_2_5_3_4 c0 fallback
  | 5 => lookup_6_2_5_3_5 c0 fallback
  | 6 => lookup_6_2_5_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_2_5_4_3 c0 fallback
  | 4 => lookup_6_2_5_4_4 c0 fallback
  | 5 => lookup_6_2_5_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_2_5_5_3 c0 fallback
  | 4 => lookup_6_2_5_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_5_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_2_5_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_2_6_2_4 c0 fallback
  | 5 => lookup_6_2_6_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_2_6_3_3 c0 fallback
  | 4 => lookup_6_2_6_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_2_6_4_2 c0 fallback
  | 3 => lookup_6_2_6_4_3 c0 fallback
  | 4 => lookup_6_2_6_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_2_6_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_2_7_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_2_7_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_6_3_2_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_3_3_4_5 c0 fallback
  | 6 => lookup_6_3_3_4_6 c0 fallback
  | 7 => lookup_6_3_3_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_3_3_5_4 c0 fallback
  | 5 => lookup_6_3_3_5_5 c0 fallback
  | 6 => lookup_6_3_3_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_3_3_6_4 c0 fallback
  | 5 => lookup_6_3_3_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_3_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_3_3_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_6_3_4_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_3_4_3_4 c0 fallback
  | 5 => lookup_6_3_4_3_5 c0 fallback
  | 6 => lookup_6_3_4_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_3_4_4_3 c0 fallback
  | 4 => lookup_6_3_4_4_4 c0 fallback
  | 5 => lookup_6_3_4_4_5 c0 fallback
  | 6 => lookup_6_3_4_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_3_4_5_3 c0 fallback
  | 4 => lookup_6_3_4_5_4 c0 fallback
  | 5 => lookup_6_3_4_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_3_4_6_2 c0 fallback
  | 3 => lookup_6_3_4_6_3 c0 fallback
  | 4 => lookup_6_3_4_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_3_5_2_4 c0 fallback
  | 5 => lookup_6_3_5_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_3_5_3_3 c0 fallback
  | 4 => lookup_6_3_5_3_4 c0 fallback
  | 5 => lookup_6_3_5_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_3_5_4_2 c0 fallback
  | 3 => lookup_6_3_5_4_3 c0 fallback
  | 4 => lookup_6_3_5_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_3_5_5_2 c0 fallback
  | 3 => lookup_6_3_5_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_3_6_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_3_6_2_2 c0 fallback
  | 3 => lookup_6_3_6_2_3 c0 fallback
  | 4 => lookup_6_3_6_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_3_6_3_2 c0 fallback
  | 3 => lookup_6_3_6_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_6_3_6_4_1 c0 fallback
  | 2 => lookup_6_3_6_4_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_6_4_2_4_6 c0 fallback
  | 7 => lookup_6_4_2_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_4_2_5_5 c0 fallback
  | 6 => lookup_6_4_2_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_4_2_6_4 c0 fallback
  | 5 => lookup_6_4_2_6_5 c0 fallback
  | 6 => lookup_6_4_2_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_4_2_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_4_3_3_5 c0 fallback
  | 6 => lookup_6_4_3_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_4_3_4_4 c0 fallback
  | 5 => lookup_6_4_3_4_5 c0 fallback
  | 6 => lookup_6_4_3_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_4_3_5_3 c0 fallback
  | 4 => lookup_6_4_3_5_4 c0 fallback
  | 5 => lookup_6_4_3_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_4_3_6_3 c0 fallback
  | 4 => lookup_6_4_3_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_4_4_2_4 c0 fallback
  | 5 => lookup_6_4_4_2_5 c0 fallback
  | 6 => lookup_6_4_4_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_4_4_3_3 c0 fallback
  | 4 => lookup_6_4_4_3_4 c0 fallback
  | 5 => lookup_6_4_4_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_4_4_4_2 c0 fallback
  | 3 => lookup_6_4_4_4_3 c0 fallback
  | 4 => lookup_6_4_4_4_4 c0 fallback
  | 5 => lookup_6_4_4_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_4_4_5_2 c0 fallback
  | 3 => lookup_6_4_4_5_3 c0 fallback
  | 4 => lookup_6_4_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_4_4_6_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_4_5_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_4_5_2_3 c0 fallback
  | 4 => lookup_6_4_5_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_4_5_3_2 c0 fallback
  | 3 => lookup_6_4_5_3_3 c0 fallback
  | 4 => lookup_6_4_5_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_6_4_5_4_1 c0 fallback
  | 2 => lookup_6_4_5_4_2 c0 fallback
  | 3 => lookup_6_4_5_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_4_6_2_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_6_5_1_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_5_1_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_6_5_2_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_5_2_4_4 c0 fallback
  | 5 => lookup_6_5_2_4_5 c0 fallback
  | 6 => lookup_6_5_2_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_5_2_5_4 c0 fallback
  | 5 => lookup_6_5_2_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_5_2_6_3 c0 fallback
  | 4 => lookup_6_5_2_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_5_3_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_5_3_3_4 c0 fallback
  | 5 => lookup_6_5_3_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_5_3_4_3 c0 fallback
  | 4 => lookup_6_5_3_4_4 c0 fallback
  | 5 => lookup_6_5_3_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_5_3_5_2 c0 fallback
  | 3 => lookup_6_5_3_5_3 c0 fallback
  | 4 => lookup_6_5_3_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_5_4_2_3 c0 fallback
  | 4 => lookup_6_5_4_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_5_4_3_2 c0 fallback
  | 3 => lookup_6_5_4_3_3 c0 fallback
  | 4 => lookup_6_5_4_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_5_4_4_2 c0 fallback
  | 3 => lookup_6_5_4_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_6_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_6_2_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_1_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_1_5_4_4 c0 fallback
  | 5 => lookup_7_1_5_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_1_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_1_5_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_1_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_1_6_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_1_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_1_6_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_7_2_3_5_5 c0 fallback
  | 6 => lookup_7_2_3_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_7_2_3_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_7_2_4_3_5 c0 fallback
  | 6 => lookup_7_2_4_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_2_4_4_4 c0 fallback
  | 5 => lookup_7_2_4_4_5 c0 fallback
  | 6 => lookup_7_2_4_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_2_4_5_3 c0 fallback
  | 4 => lookup_7_2_4_5_4 c0 fallback
  | 5 => lookup_7_2_4_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_2_4_6_3 c0 fallback
  | 4 => lookup_7_2_4_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_7_2_5_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_2_5_3_3 c0 fallback
  | 4 => lookup_7_2_5_3_4 c0 fallback
  | 5 => lookup_7_2_5_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_2_5_4_3 c0 fallback
  | 4 => lookup_7_2_5_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_2_5_5_2 c0 fallback
  | 3 => lookup_7_2_5_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_2_6_2_3 c0 fallback
  | 4 => lookup_7_2_6_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_2_6_3_2 c0 fallback
  | 3 => lookup_7_2_6_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_2_6_4_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_7_3_2_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_7_3_2_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_7_3_3_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_3_3_4_4 c0 fallback
  | 5 => lookup_7_3_3_4_5 c0 fallback
  | 6 => lookup_7_3_3_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_3_3_5_4 c0 fallback
  | 5 => lookup_7_3_3_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_3_3_6_3 c0 fallback
  | 4 => lookup_7_3_3_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_7_3_4_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_3_4_3_4 c0 fallback
  | 5 => lookup_7_3_4_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_3_4_4_3 c0 fallback
  | 4 => lookup_7_3_4_4_4 c0 fallback
  | 5 => lookup_7_3_4_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_3_4_5_2 c0 fallback
  | 3 => lookup_7_3_4_5_3 c0 fallback
  | 4 => lookup_7_3_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_3_5_2_3 c0 fallback
  | 4 => lookup_7_3_5_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_3_5_3_2 c0 fallback
  | 3 => lookup_7_3_5_3_3 c0 fallback
  | 4 => lookup_7_3_5_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_3_5_4_2 c0 fallback
  | 3 => lookup_7_3_5_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_4_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_7_4_2_4_5 c0 fallback
  | 6 => lookup_7_4_2_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_4_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_4_2_5_4 c0 fallback
  | 5 => lookup_7_4_2_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_4_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_4_2_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_4_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_4_3_3_4 c0 fallback
  | 5 => lookup_7_4_3_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_4_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_4_3_4_3 c0 fallback
  | 4 => lookup_7_4_3_4_4 c0 fallback
  | 5 => lookup_7_4_3_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_4_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_4_3_5_3 c0 fallback
  | 4 => lookup_7_4_3_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_4_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_4_4_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_4_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_4_4_3_3 c0 fallback
  | 4 => lookup_7_4_4_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_4_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_4_4_4_2 c0 fallback
  | 3 => lookup_7_4_4_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_8_2_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_8_2_4_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_3_5_4_4 c0 c1 fallback
  | 5 => lookup_3_5_4_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_5_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_3_5_5_3 c0 c1 fallback
  | 4 => lookup_3_5_5_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_6_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_3_6_3_4 c0 c1 fallback
  | 5 => lookup_3_6_3_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_6_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_3_6_4_3 c0 c1 fallback
  | 4 => lookup_3_6_4_4 c0 c1 fallback
  | 5 => lookup_3_6_4_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_6_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_3_6_5_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_7_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_3_7_3_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_3_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_4_3_5_4 c0 c1 fallback
  | 5 => lookup_4_3_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_3_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_4_3_6_3 c0 c1 fallback
  | 4 => lookup_4_3_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_4_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_4_4_3_5 c0 c1 fallback
  | 6 => lookup_4_4_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_4_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_4_4_4_3 c0 c1 fallback
  | 4 => lookup_4_4_4_4 c0 c1 fallback
  | 5 => lookup_4_4_4_5 c0 c1 fallback
  | 6 => lookup_4_4_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_4_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_4_4_5_2 c0 c1 fallback
  | 3 => lookup_4_4_5_3 c0 c1 fallback
  | 4 => lookup_4_4_5_4 c0 c1 fallback
  | 5 => lookup_4_4_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_4_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_4_4_6_2 c0 c1 fallback
  | 3 => lookup_4_4_6_3 c0 c1 fallback
  | 4 => lookup_4_4_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_5_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_4_5_2_5 c0 c1 fallback
  | 6 => lookup_4_5_2_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_5_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_4_5_3_3 c0 c1 fallback
  | 4 => lookup_4_5_3_4 c0 c1 fallback
  | 5 => lookup_4_5_3_5 c0 c1 fallback
  | 6 => lookup_4_5_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_5_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_4_5_4_2 c0 c1 fallback
  | 3 => lookup_4_5_4_3 c0 c1 fallback
  | 4 => lookup_4_5_4_4 c0 c1 fallback
  | 5 => lookup_4_5_4_5 c0 c1 fallback
  | 6 => lookup_4_5_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_5_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_4_5_5_2 c0 c1 fallback
  | 3 => lookup_4_5_5_3 c0 c1 fallback
  | 4 => lookup_4_5_5_4 c0 c1 fallback
  | 5 => lookup_4_5_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_5_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_4_5_6_2 c0 c1 fallback
  | 3 => lookup_4_5_6_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_6_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_4_6_2_4 c0 c1 fallback
  | 5 => lookup_4_6_2_5 c0 c1 fallback
  | 6 => lookup_4_6_2_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_6_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_4_6_3_3 c0 c1 fallback
  | 4 => lookup_4_6_3_4 c0 c1 fallback
  | 5 => lookup_4_6_3_5 c0 c1 fallback
  | 6 => lookup_4_6_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_6_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_4_6_4_2 c0 c1 fallback
  | 3 => lookup_4_6_4_3 c0 c1 fallback
  | 4 => lookup_4_6_4_4 c0 c1 fallback
  | 5 => lookup_4_6_4_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_6_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_4_6_5_2 c0 c1 fallback
  | 3 => lookup_4_6_5_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_7_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_4_7_2_4 c0 c1 fallback
  | 5 => lookup_4_7_2_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_7_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_4_7_3_3 c0 c1 fallback
  | 4 => lookup_4_7_3_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_2_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_5_2_5_4 c0 c1 fallback
  | 5 => lookup_5_2_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_2_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_5_2_6_3 c0 c1 fallback
  | 4 => lookup_5_2_6_4 c0 c1 fallback
  | 5 => lookup_5_2_6_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_2_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_5_2_7_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_3_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_5_3_3_5 c0 c1 fallback
  | 6 => lookup_5_3_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_3_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_5_3_4_3 c0 c1 fallback
  | 4 => lookup_5_3_4_4 c0 c1 fallback
  | 5 => lookup_5_3_4_5 c0 c1 fallback
  | 6 => lookup_5_3_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_3_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_5_3_5_2 c0 c1 fallback
  | 3 => lookup_5_3_5_3 c0 c1 fallback
  | 4 => lookup_5_3_5_4 c0 c1 fallback
  | 5 => lookup_5_3_5_5 c0 c1 fallback
  | 6 => lookup_5_3_5_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_3_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_5_3_6_2 c0 c1 fallback
  | 3 => lookup_5_3_6_3 c0 c1 fallback
  | 4 => lookup_5_3_6_4 c0 c1 fallback
  | 5 => lookup_5_3_6_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_3_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_5_3_7_2 c0 c1 fallback
  | 3 => lookup_5_3_7_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_4_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_5_4_2_5 c0 c1 fallback
  | 6 => lookup_5_4_2_6 c0 c1 fallback
  | 7 => lookup_5_4_2_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_4_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_5_4_3_3 c0 c1 fallback
  | 4 => lookup_5_4_3_4 c0 c1 fallback
  | 5 => lookup_5_4_3_5 c0 c1 fallback
  | 6 => lookup_5_4_3_6 c0 c1 fallback
  | 7 => lookup_5_4_3_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_4_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_5_4_4_2 c0 c1 fallback
  | 3 => lookup_5_4_4_3 c0 c1 fallback
  | 4 => lookup_5_4_4_4 c0 c1 fallback
  | 5 => lookup_5_4_4_5 c0 c1 fallback
  | 6 => lookup_5_4_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_4_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_5_4_5_1 c0 c1 fallback
  | 2 => lookup_5_4_5_2 c0 c1 fallback
  | 3 => lookup_5_4_5_3 c0 c1 fallback
  | 4 => lookup_5_4_5_4 c0 c1 fallback
  | 5 => lookup_5_4_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_4_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_5_4_6_1 c0 c1 fallback
  | 2 => lookup_5_4_6_2 c0 c1 fallback
  | 3 => lookup_5_4_6_3 c0 c1 fallback
  | 4 => lookup_5_4_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_5_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 6 => lookup_5_5_1_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_5_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_5_5_2_4 c0 c1 fallback
  | 5 => lookup_5_5_2_5 c0 c1 fallback
  | 6 => lookup_5_5_2_6 c0 c1 fallback
  | 7 => lookup_5_5_2_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_5_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_5_5_3_2 c0 c1 fallback
  | 3 => lookup_5_5_3_3 c0 c1 fallback
  | 4 => lookup_5_5_3_4 c0 c1 fallback
  | 5 => lookup_5_5_3_5 c0 c1 fallback
  | 6 => lookup_5_5_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_5_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_5_5_4_2 c0 c1 fallback
  | 3 => lookup_5_5_4_3 c0 c1 fallback
  | 4 => lookup_5_5_4_4 c0 c1 fallback
  | 5 => lookup_5_5_4_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_5_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_5_5_5_1 c0 c1 fallback
  | 2 => lookup_5_5_5_2 c0 c1 fallback
  | 3 => lookup_5_5_5_3 c0 c1 fallback
  | 4 => lookup_5_5_5_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_6_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_5_6_1_5 c0 c1 fallback
  | 6 => lookup_5_6_1_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_6_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_5_6_2_3 c0 c1 fallback
  | 4 => lookup_5_6_2_4 c0 c1 fallback
  | 5 => lookup_5_6_2_5 c0 c1 fallback
  | 6 => lookup_5_6_2_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_6_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_5_6_3_2 c0 c1 fallback
  | 3 => lookup_5_6_3_3 c0 c1 fallback
  | 4 => lookup_5_6_3_4 c0 c1 fallback
  | 5 => lookup_5_6_3_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_6_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_5_6_4_2 c0 c1 fallback
  | 3 => lookup_5_6_4_3 c0 c1 fallback
  | 4 => lookup_5_6_4_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_1_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_6_1_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_2_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_6_2_4_4 c0 c1 fallback
  | 5 => lookup_6_2_4_5 c0 c1 fallback
  | 6 => lookup_6_2_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_2_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_6_2_5_3 c0 c1 fallback
  | 4 => lookup_6_2_5_4 c0 c1 fallback
  | 5 => lookup_6_2_5_5 c0 c1 fallback
  | 6 => lookup_6_2_5_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_2_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_6_2_6_2 c0 c1 fallback
  | 3 => lookup_6_2_6_3 c0 c1 fallback
  | 4 => lookup_6_2_6_4 c0 c1 fallback
  | 5 => lookup_6_2_6_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_2_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_6_2_7_2 c0 c1 fallback
  | 3 => lookup_6_2_7_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_3_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 6 => lookup_6_3_2_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_3_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_6_3_3_4 c0 c1 fallback
  | 5 => lookup_6_3_3_5 c0 c1 fallback
  | 6 => lookup_6_3_3_6 c0 c1 fallback
  | 7 => lookup_6_3_3_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_3_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_6_3_4_2 c0 c1 fallback
  | 3 => lookup_6_3_4_3 c0 c1 fallback
  | 4 => lookup_6_3_4_4 c0 c1 fallback
  | 5 => lookup_6_3_4_5 c0 c1 fallback
  | 6 => lookup_6_3_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_3_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_6_3_5_2 c0 c1 fallback
  | 3 => lookup_6_3_5_3 c0 c1 fallback
  | 4 => lookup_6_3_5_4 c0 c1 fallback
  | 5 => lookup_6_3_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_3_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_6_3_6_1 c0 c1 fallback
  | 2 => lookup_6_3_6_2 c0 c1 fallback
  | 3 => lookup_6_3_6_3 c0 c1 fallback
  | 4 => lookup_6_3_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_4_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_6_4_2_4 c0 c1 fallback
  | 5 => lookup_6_4_2_5 c0 c1 fallback
  | 6 => lookup_6_4_2_6 c0 c1 fallback
  | 7 => lookup_6_4_2_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_4_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_6_4_3_3 c0 c1 fallback
  | 4 => lookup_6_4_3_4 c0 c1 fallback
  | 5 => lookup_6_4_3_5 c0 c1 fallback
  | 6 => lookup_6_4_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_4_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_6_4_4_2 c0 c1 fallback
  | 3 => lookup_6_4_4_3 c0 c1 fallback
  | 4 => lookup_6_4_4_4 c0 c1 fallback
  | 5 => lookup_6_4_4_5 c0 c1 fallback
  | 6 => lookup_6_4_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_4_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_6_4_5_1 c0 c1 fallback
  | 2 => lookup_6_4_5_2 c0 c1 fallback
  | 3 => lookup_6_4_5_3 c0 c1 fallback
  | 4 => lookup_6_4_5_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_4_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_6_4_6_2 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_5_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_6_5_1_5 c0 c1 fallback
  | 6 => lookup_6_5_1_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_5_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_6_5_2_3 c0 c1 fallback
  | 4 => lookup_6_5_2_4 c0 c1 fallback
  | 5 => lookup_6_5_2_5 c0 c1 fallback
  | 6 => lookup_6_5_2_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_5_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_6_5_3_2 c0 c1 fallback
  | 3 => lookup_6_5_3_3 c0 c1 fallback
  | 4 => lookup_6_5_3_4 c0 c1 fallback
  | 5 => lookup_6_5_3_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_5_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_6_5_4_2 c0 c1 fallback
  | 3 => lookup_6_5_4_3 c0 c1 fallback
  | 4 => lookup_6_5_4_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_6_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_6_6_2_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_1_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_7_1_5_4 c0 c1 fallback
  | 5 => lookup_7_1_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_1_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_7_1_6_3 c0 c1 fallback
  | 4 => lookup_7_1_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_2_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_7_2_3_5 c0 c1 fallback
  | 6 => lookup_7_2_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_2_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_7_2_4_3 c0 c1 fallback
  | 4 => lookup_7_2_4_4 c0 c1 fallback
  | 5 => lookup_7_2_4_5 c0 c1 fallback
  | 6 => lookup_7_2_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_2_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_7_2_5_2 c0 c1 fallback
  | 3 => lookup_7_2_5_3 c0 c1 fallback
  | 4 => lookup_7_2_5_4 c0 c1 fallback
  | 5 => lookup_7_2_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_2_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_7_2_6_2 c0 c1 fallback
  | 3 => lookup_7_2_6_3 c0 c1 fallback
  | 4 => lookup_7_2_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_3_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_7_3_2_5 c0 c1 fallback
  | 6 => lookup_7_3_2_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_3_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_7_3_3_3 c0 c1 fallback
  | 4 => lookup_7_3_3_4 c0 c1 fallback
  | 5 => lookup_7_3_3_5 c0 c1 fallback
  | 6 => lookup_7_3_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_3_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_7_3_4_2 c0 c1 fallback
  | 3 => lookup_7_3_4_3 c0 c1 fallback
  | 4 => lookup_7_3_4_4 c0 c1 fallback
  | 5 => lookup_7_3_4_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_3_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_7_3_5_2 c0 c1 fallback
  | 3 => lookup_7_3_5_3 c0 c1 fallback
  | 4 => lookup_7_3_5_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_4_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_7_4_2_4 c0 c1 fallback
  | 5 => lookup_7_4_2_5 c0 c1 fallback
  | 6 => lookup_7_4_2_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_4_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_7_4_3_3 c0 c1 fallback
  | 4 => lookup_7_4_3_4 c0 c1 fallback
  | 5 => lookup_7_4_3_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_4_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_7_4_4_2 c0 c1 fallback
  | 3 => lookup_7_4_4_3 c0 c1 fallback
  | 4 => lookup_7_4_4_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_8_2_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_8_2_4_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_5 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 4 => lookup_3_5_4 c0 c1 c2 fallback
  | 5 => lookup_3_5_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_3_6 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_3_6_3 c0 c1 c2 fallback
  | 4 => lookup_3_6_4 c0 c1 c2 fallback
  | 5 => lookup_3_6_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_3_7 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_3_7_3 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_4_3 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 5 => lookup_4_3_5 c0 c1 c2 fallback
  | 6 => lookup_4_3_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_4_4 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_4_4_3 c0 c1 c2 fallback
  | 4 => lookup_4_4_4 c0 c1 c2 fallback
  | 5 => lookup_4_4_5 c0 c1 c2 fallback
  | 6 => lookup_4_4_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_4_5 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_4_5_2 c0 c1 c2 fallback
  | 3 => lookup_4_5_3 c0 c1 c2 fallback
  | 4 => lookup_4_5_4 c0 c1 c2 fallback
  | 5 => lookup_4_5_5 c0 c1 c2 fallback
  | 6 => lookup_4_5_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_4_6 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_4_6_2 c0 c1 c2 fallback
  | 3 => lookup_4_6_3 c0 c1 c2 fallback
  | 4 => lookup_4_6_4 c0 c1 c2 fallback
  | 5 => lookup_4_6_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_4_7 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_4_7_2 c0 c1 c2 fallback
  | 3 => lookup_4_7_3 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_5_2 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 5 => lookup_5_2_5 c0 c1 c2 fallback
  | 6 => lookup_5_2_6 c0 c1 c2 fallback
  | 7 => lookup_5_2_7 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_5_3 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_5_3_3 c0 c1 c2 fallback
  | 4 => lookup_5_3_4 c0 c1 c2 fallback
  | 5 => lookup_5_3_5 c0 c1 c2 fallback
  | 6 => lookup_5_3_6 c0 c1 c2 fallback
  | 7 => lookup_5_3_7 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_5_4 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_5_4_2 c0 c1 c2 fallback
  | 3 => lookup_5_4_3 c0 c1 c2 fallback
  | 4 => lookup_5_4_4 c0 c1 c2 fallback
  | 5 => lookup_5_4_5 c0 c1 c2 fallback
  | 6 => lookup_5_4_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_5_5 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 1 => lookup_5_5_1 c0 c1 c2 fallback
  | 2 => lookup_5_5_2 c0 c1 c2 fallback
  | 3 => lookup_5_5_3 c0 c1 c2 fallback
  | 4 => lookup_5_5_4 c0 c1 c2 fallback
  | 5 => lookup_5_5_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_5_6 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 1 => lookup_5_6_1 c0 c1 c2 fallback
  | 2 => lookup_5_6_2 c0 c1 c2 fallback
  | 3 => lookup_5_6_3 c0 c1 c2 fallback
  | 4 => lookup_5_6_4 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_6_1 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 6 => lookup_6_1_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_6_2 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 4 => lookup_6_2_4 c0 c1 c2 fallback
  | 5 => lookup_6_2_5 c0 c1 c2 fallback
  | 6 => lookup_6_2_6 c0 c1 c2 fallback
  | 7 => lookup_6_2_7 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_6_3 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_6_3_2 c0 c1 c2 fallback
  | 3 => lookup_6_3_3 c0 c1 c2 fallback
  | 4 => lookup_6_3_4 c0 c1 c2 fallback
  | 5 => lookup_6_3_5 c0 c1 c2 fallback
  | 6 => lookup_6_3_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_6_4 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_6_4_2 c0 c1 c2 fallback
  | 3 => lookup_6_4_3 c0 c1 c2 fallback
  | 4 => lookup_6_4_4 c0 c1 c2 fallback
  | 5 => lookup_6_4_5 c0 c1 c2 fallback
  | 6 => lookup_6_4_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_6_5 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 1 => lookup_6_5_1 c0 c1 c2 fallback
  | 2 => lookup_6_5_2 c0 c1 c2 fallback
  | 3 => lookup_6_5_3 c0 c1 c2 fallback
  | 4 => lookup_6_5_4 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_6_6 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_6_6_2 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_7_1 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 5 => lookup_7_1_5 c0 c1 c2 fallback
  | 6 => lookup_7_1_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_7_2 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_7_2_3 c0 c1 c2 fallback
  | 4 => lookup_7_2_4 c0 c1 c2 fallback
  | 5 => lookup_7_2_5 c0 c1 c2 fallback
  | 6 => lookup_7_2_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_7_3 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_7_3_2 c0 c1 c2 fallback
  | 3 => lookup_7_3_3 c0 c1 c2 fallback
  | 4 => lookup_7_3_4 c0 c1 c2 fallback
  | 5 => lookup_7_3_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_7_4 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_7_4_2 c0 c1 c2 fallback
  | 3 => lookup_7_4_3 c0 c1 c2 fallback
  | 4 => lookup_7_4_4 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_8_2 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 4 => lookup_8_2_4 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_3 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 5 => lookup_3_5 c0 c1 c2 c3 fallback
  | 6 => lookup_3_6 c0 c1 c2 c3 fallback
  | 7 => lookup_3_7 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup_4 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 3 => lookup_4_3 c0 c1 c2 c3 fallback
  | 4 => lookup_4_4 c0 c1 c2 c3 fallback
  | 5 => lookup_4_5 c0 c1 c2 c3 fallback
  | 6 => lookup_4_6 c0 c1 c2 c3 fallback
  | 7 => lookup_4_7 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup_5 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 2 => lookup_5_2 c0 c1 c2 c3 fallback
  | 3 => lookup_5_3 c0 c1 c2 c3 fallback
  | 4 => lookup_5_4 c0 c1 c2 c3 fallback
  | 5 => lookup_5_5 c0 c1 c2 c3 fallback
  | 6 => lookup_5_6 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup_6 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 1 => lookup_6_1 c0 c1 c2 c3 fallback
  | 2 => lookup_6_2 c0 c1 c2 c3 fallback
  | 3 => lookup_6_3 c0 c1 c2 c3 fallback
  | 4 => lookup_6_4 c0 c1 c2 c3 fallback
  | 5 => lookup_6_5 c0 c1 c2 c3 fallback
  | 6 => lookup_6_6 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup_7 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 1 => lookup_7_1 c0 c1 c2 c3 fallback
  | 2 => lookup_7_2 c0 c1 c2 c3 fallback
  | 3 => lookup_7_3 c0 c1 c2 c3 fallback
  | 4 => lookup_7_4 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup_8 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 2 => lookup_8_2 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup (c0 c1 c2 c3 c4 c5 : Int) (fallback : Nat) : Nat :=
  match (c5 + 4).toNat with
  | 3 => lookup_3 c0 c1 c2 c3 c4 fallback
  | 4 => lookup_4 c0 c1 c2 c3 c4 fallback
  | 5 => lookup_5 c0 c1 c2 c3 c4 fallback
  | 6 => lookup_6 c0 c1 c2 c3 c4 fallback
  | 7 => lookup_7 c0 c1 c2 c3 c4 fallback
  | 8 => lookup_8 c0 c1 c2 c3 c4 fallback
  | _ => fallback

end Submission.E8OrbitLookup.Part10
