import Submission.E8OrbitLookup.Part23

namespace Submission.E8OrbitLookup.Part26

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

@[reducible] def lookup_2_4_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42725
  | _ => fallback

@[reducible] def lookup_2_4_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29414
  | _ => fallback

@[reducible] def lookup_2_4_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 30954
  | _ => fallback

@[reducible] def lookup_2_4_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43948
  | _ => fallback

@[reducible] def lookup_2_4_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 32480
  | _ => fallback

@[reducible] def lookup_2_5_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43929
  | _ => fallback

@[reducible] def lookup_2_5_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30847
  | _ => fallback

@[reducible] def lookup_2_5_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45087
  | _ => fallback

@[reducible] def lookup_2_5_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 45051
  | _ => fallback

@[reducible] def lookup_2_5_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54555
  | 5 => 30562
  | _ => fallback

@[reducible] def lookup_2_5_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46181
  | 4 => 14742
  | _ => fallback

@[reducible] def lookup_2_5_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47411
  | 5 => 13755
  | _ => fallback

@[reducible] def lookup_2_5_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 32070
  | _ => fallback

@[reducible] def lookup_2_5_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32368
  | _ => fallback

@[reducible] def lookup_2_5_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 46163
  | 3 => 14939
  | _ => fallback

@[reducible] def lookup_2_5_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 32375
  | _ => fallback

@[reducible] def lookup_2_5_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48382
  | 6 => 15020
  | _ => fallback

@[reducible] def lookup_2_5_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33571
  | _ => fallback

@[reducible] def lookup_2_5_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54923
  | 5 => 32089
  | _ => fallback

@[reducible] def lookup_2_5_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49289
  | 4 => 15624
  | _ => fallback

@[reducible] def lookup_2_5_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 33884
  | _ => fallback

@[reducible] def lookup_2_5_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45098
  | _ => fallback

@[reducible] def lookup_2_5_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33585
  | _ => fallback

@[reducible] def lookup_2_5_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 16330
  | _ => fallback

@[reducible] def lookup_2_5_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 33879
  | _ => fallback

@[reducible] def lookup_2_5_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47212
  | 5 => 16248
  | _ => fallback

@[reducible] def lookup_2_5_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46196
  | _ => fallback

@[reducible] def lookup_2_5_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35063
  | _ => fallback

@[reducible] def lookup_2_5_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 17605
  | _ => fallback

@[reducible] def lookup_2_5_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47229
  | 4 => 16037
  | _ => fallback

@[reducible] def lookup_2_5_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 35367
  | _ => fallback

@[reducible] def lookup_2_6_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 32482
  | _ => fallback

@[reducible] def lookup_2_6_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45115
  | _ => fallback

@[reducible] def lookup_2_6_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33992
  | _ => fallback

@[reducible] def lookup_2_6_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 33886
  | _ => fallback

@[reducible] def lookup_2_6_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49291
  | 6 => 16332
  | _ => fallback

@[reducible] def lookup_2_6_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35051
  | _ => fallback

@[reducible] def lookup_2_6_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55246
  | 5 => 33602
  | _ => fallback

@[reducible] def lookup_2_6_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50136
  | 4 => 16921
  | _ => fallback

@[reducible] def lookup_2_6_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 35374
  | _ => fallback

@[reducible] def lookup_2_6_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46206
  | _ => fallback

@[reducible] def lookup_2_6_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 35076
  | _ => fallback

@[reducible] def lookup_2_6_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 17691
  | _ => fallback

@[reducible] def lookup_2_6_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 46219
  | _ => fallback

@[reducible] def lookup_2_6_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 35483
  | _ => fallback

@[reducible] def lookup_2_6_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55526
  | 6 => 35089
  | _ => fallback

@[reducible] def lookup_2_6_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50918
  | 5 => 18254
  | _ => fallback

@[reducible] def lookup_2_6_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36838
  | _ => fallback

@[reducible] def lookup_2_6_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50137
  | 6 => 17692
  | _ => fallback

@[reducible] def lookup_2_6_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55768
  | 4 => 31555
  | 5 => 7241
  | _ => fallback

@[reducible] def lookup_2_6_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 47262
  | 3 => 19622
  | _ => fallback

@[reducible] def lookup_2_6_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 33993
  | _ => fallback

@[reducible] def lookup_2_6_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50917
  | 4 => 18288
  | _ => fallback

@[reducible] def lookup_2_6_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 36554
  | 3 => 8120
  | _ => fallback

@[reducible] def lookup_2_6_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 35482
  | _ => fallback

@[reducible] def lookup_2_6_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 19094
  | _ => fallback

@[reducible] def lookup_2_6_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 47250
  | _ => fallback

@[reducible] def lookup_2_6_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36543
  | _ => fallback

@[reducible] def lookup_2_6_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 19095
  | _ => fallback

@[reducible] def lookup_2_6_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 35375
  | _ => fallback

@[reducible] def lookup_2_6_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51636
  | 5 => 19660
  | _ => fallback

@[reducible] def lookup_2_6_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37973
  | 4 => 9057
  | _ => fallback

@[reducible] def lookup_2_6_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36520
  | _ => fallback

@[reducible] def lookup_2_6_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 48230
  | 3 => 21061
  | _ => fallback

@[reducible] def lookup_2_6_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 36837
  | _ => fallback

@[reducible] def lookup_2_6_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36946
  | _ => fallback

@[reducible] def lookup_2_6_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20539
  | _ => fallback

@[reducible] def lookup_2_6_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38265
  | _ => fallback

@[reducible] def lookup_2_7_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 35369
  | _ => fallback

@[reducible] def lookup_2_7_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48198
  | 5 => 17607
  | _ => fallback

@[reducible] def lookup_2_7_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47243
  | _ => fallback

@[reducible] def lookup_2_7_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36532
  | _ => fallback

@[reducible] def lookup_2_7_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 19007
  | _ => fallback

@[reducible] def lookup_2_7_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48214
  | 4 => 17382
  | _ => fallback

@[reducible] def lookup_2_7_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 36831
  | _ => fallback

@[reducible] def lookup_2_7_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 48224
  | _ => fallback

@[reducible] def lookup_2_7_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37965
  | _ => fallback

@[reducible] def lookup_2_7_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20450
  | _ => fallback

@[reducible] def lookup_2_7_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 36832
  | _ => fallback

@[reducible] def lookup_2_7_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52295
  | 5 => 21107
  | _ => fallback

@[reducible] def lookup_2_7_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39358
  | 4 => 10058
  | _ => fallback

@[reducible] def lookup_2_7_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37954
  | _ => fallback

@[reducible] def lookup_2_7_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 49144
  | 3 => 22529
  | _ => fallback

@[reducible] def lookup_2_7_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 38258
  | _ => fallback

@[reducible] def lookup_2_7_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49135
  | 6 => 18770
  | _ => fallback

@[reducible] def lookup_2_7_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38259
  | _ => fallback

@[reducible] def lookup_2_7_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39348
  | _ => fallback

@[reducible] def lookup_2_7_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49993
  | 4 => 24021
  | _ => fallback

@[reducible] def lookup_2_7_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49120
  | 5 => 19008
  | _ => fallback

@[reducible] def lookup_2_7_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40695
  | 4 => 11119
  | _ => fallback

@[reducible] def lookup_2_7_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 20199
  | _ => fallback

@[reducible] def lookup_2_7_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 20449
  | _ => fallback

@[reducible] def lookup_2_7_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 39645
  | _ => fallback

@[reducible] def lookup_2_7_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 21920
  | _ => fallback

@[reducible] def lookup_2_8_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38373
  | _ => fallback

@[reducible] def lookup_2_8_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 22012
  | _ => fallback

@[reducible] def lookup_2_8_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39652
  | _ => fallback

@[reducible] def lookup_2_8_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40987
  | _ => fallback

@[reducible] def lookup_2_8_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23419
  | _ => fallback

@[reducible] def lookup_3_3_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45032
  | _ => fallback

@[reducible] def lookup_3_3_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32236
  | _ => fallback

@[reducible] def lookup_3_3_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46135
  | _ => fallback

@[reducible] def lookup_3_3_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 46073
  | _ => fallback

@[reducible] def lookup_3_3_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54909
  | 5 => 32006
  | _ => fallback

@[reducible] def lookup_3_3_5_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47149
  | 4 => 16031
  | _ => fallback

@[reducible] def lookup_3_3_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48375
  | 5 => 15013
  | _ => fallback

@[reducible] def lookup_3_3_5_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33456
  | _ => fallback

@[reducible] def lookup_3_3_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33738
  | _ => fallback

@[reducible] def lookup_3_3_5_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 47131
  | 3 => 16241
  | _ => fallback

@[reducible] def lookup_3_3_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 33745
  | _ => fallback

@[reducible] def lookup_3_3_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49284
  | 6 => 16325
  | _ => fallback

@[reducible] def lookup_3_3_6_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34942
  | _ => fallback

@[reducible] def lookup_3_3_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55234
  | 5 => 33523
  | _ => fallback

@[reducible] def lookup_3_3_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50129
  | 4 => 16955
  | _ => fallback

@[reducible] def lookup_3_3_6_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 35231
  | _ => fallback

@[reducible] def lookup_3_3_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46146
  | _ => fallback

@[reducible] def lookup_3_3_6_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34956
  | _ => fallback

@[reducible] def lookup_3_3_6_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 17684
  | _ => fallback

@[reducible] def lookup_3_3_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 35226
  | _ => fallback

@[reducible] def lookup_3_3_7_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48124
  | 5 => 17600
  | _ => fallback

@[reducible] def lookup_3_3_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47188
  | _ => fallback

@[reducible] def lookup_3_3_7_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36420
  | _ => fallback

@[reducible] def lookup_3_3_7_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 19000
  | _ => fallback

@[reducible] def lookup_3_3_7_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48141
  | 4 => 17376
  | _ => fallback

@[reducible] def lookup_3_3_7_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 36687
  | _ => fallback

@[reducible] def lookup_3_4_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47173
  | _ => fallback

@[reducible] def lookup_3_4_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 47099
  | _ => fallback

@[reducible] def lookup_3_4_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55223
  | 5 => 33504
  | _ => fallback

@[reducible] def lookup_3_4_3_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48113
  | 4 => 17370
  | _ => fallback

@[reducible] def lookup_3_4_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49277
  | 5 => 16318
  | _ => fallback

@[reducible] def lookup_3_4_3_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34907
  | _ => fallback

@[reducible] def lookup_3_4_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35219
  | _ => fallback

@[reducible] def lookup_3_4_3_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 48095
  | 3 => 17593
  | _ => fallback

@[reducible] def lookup_3_4_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 48079
  | _ => fallback

@[reducible] def lookup_3_4_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55499
  | 6 => 34989
  | _ => fallback

@[reducible] def lookup_3_4_4_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49004
  | 5 => 18753
  | _ => fallback

@[reducible] def lookup_3_4_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 55467
  | 7 => 32796
  | _ => fallback

@[reducible] def lookup_3_4_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46306
  | 6 => 15765
  | _ => fallback

@[reducible] def lookup_3_4_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55734
  | 4 => 28416
  | 5 => 4606
  | _ => fallback

@[reducible] def lookup_3_4_4_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 20167
  | _ => fallback

@[reducible] def lookup_3_4_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 48047
  | _ => fallback

@[reducible] def lookup_3_4_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56093
  | 5 => 26916
  | _ => fallback

@[reducible] def lookup_3_4_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47344
  | 4 => 8720
  | _ => fallback

@[reducible] def lookup_3_4_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 36447
  | 3 => 5242
  | _ => fallback

@[reducible] def lookup_3_4_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50117
  | 5 => 17672
  | _ => fallback

@[reducible] def lookup_3_4_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 55716
  | 3 => 28441
  | 4 => 4631
  | _ => fallback

@[reducible] def lookup_3_4_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 49015
  | 2 => 17102
  | _ => fallback

@[reducible] def lookup_3_4_4_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 48986
  | 3 => 18988
  | _ => fallback

@[reducible] def lookup_3_4_4_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 34303
  | _ => fallback

@[reducible] def lookup_3_4_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 50124
  | 7 => 17679
  | _ => fallback

@[reducible] def lookup_3_4_5_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36372
  | _ => fallback

@[reducible] def lookup_3_4_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 48964
  | _ => fallback

@[reducible] def lookup_3_4_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56249
  | 6 => 28455
  | _ => fallback

@[reducible] def lookup_3_4_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48318
  | 5 => 9688
  | _ => fallback

@[reducible] def lookup_3_4_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37784
  | 4 => 5944
  | _ => fallback

@[reducible] def lookup_3_4_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47338
  | 6 => 17072
  | _ => fallback

@[reducible] def lookup_3_4_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56383
  | 4 => 26032
  | 5 => 3626
  | _ => fallback

@[reducible] def lookup_3_4_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 50904
  | 3 => 10700
  | _ => fallback

@[reducible] def lookup_3_4_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55507
  | 5 => 35003
  | _ => fallback

@[reducible] def lookup_3_4_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48313
  | 4 => 9702
  | _ => fallback

@[reducible] def lookup_3_4_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 29993
  | 3 => 4169
  | _ => fallback

@[reducible] def lookup_3_4_5_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 19081
  | _ => fallback

@[reducible] def lookup_3_4_5_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36386
  | _ => fallback

@[reducible] def lookup_3_4_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 49839
  | 2 => 18456
  | _ => fallback

@[reducible] def lookup_3_4_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 36682
  | _ => fallback

@[reducible] def lookup_3_4_6_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49029
  | 6 => 18995
  | _ => fallback

@[reducible] def lookup_3_4_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 50899
  | 7 => 19076
  | _ => fallback

@[reducible] def lookup_3_4_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55929
  | 5 => 29981
  | 6 => 5292
  | _ => fallback

@[reducible] def lookup_3_4_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49885
  | 4 => 18484
  | _ => fallback

@[reducible] def lookup_3_4_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55746
  | 6 => 36463
  | _ => fallback

@[reducible] def lookup_3_4_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49227
  | 5 => 10733
  | _ => fallback

@[reducible] def lookup_3_4_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31508
  | 4 => 4772
  | _ => fallback

@[reducible] def lookup_3_4_6_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 20436
  | _ => fallback

@[reducible] def lookup_3_4_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48163
  | _ => fallback

@[reducible] def lookup_3_4_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55946
  | 4 => 29955
  | 5 => 5266
  | _ => fallback

@[reducible] def lookup_3_4_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 51617
  | 3 => 11806
  | _ => fallback

@[reducible] def lookup_3_4_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 38108
  | 2 => 6012
  | _ => fallback

@[reducible] def lookup_3_4_6_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49046
  | 4 => 18759
  | _ => fallback

@[reducible] def lookup_3_4_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 37887
  | 3 => 5962
  | _ => fallback

@[reducible] def lookup_3_4_6_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 20519
  | _ => fallback

@[reducible] def lookup_3_4_7_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49858
  | 6 => 20431
  | _ => fallback

@[reducible] def lookup_3_4_7_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35787
  | _ => fallback

@[reducible] def lookup_3_4_7_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37817
  | _ => fallback

@[reducible] def lookup_3_4_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50649
  | 4 => 19883
  | _ => fallback

@[reducible] def lookup_3_4_7_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49875
  | 5 => 20184
  | _ => fallback

@[reducible] def lookup_3_4_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39191
  | 4 => 6728
  | _ => fallback

@[reducible] def lookup_3_4_7_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 21900
  | _ => fallback

@[reducible] def lookup_3_4_7_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 21627
  | _ => fallback

@[reducible] def lookup_3_5_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 35233
  | _ => fallback

@[reducible] def lookup_3_5_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50131
  | 6 => 17686
  | _ => fallback

@[reducible] def lookup_3_5_2_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36408
  | _ => fallback

@[reducible] def lookup_3_5_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55517
  | 5 => 35020
  | _ => fallback

@[reducible] def lookup_3_5_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50911
  | 4 => 18333
  | _ => fallback

@[reducible] def lookup_3_5_2_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 36694
  | _ => fallback

@[reducible] def lookup_3_5_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47198
  | _ => fallback

@[reducible] def lookup_3_5_2_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36433
  | _ => fallback

@[reducible] def lookup_3_5_2_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 19088
  | _ => fallback

@[reducible] def lookup_3_5_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 50906
  | 7 => 19083
  | _ => fallback

@[reducible] def lookup_3_5_3_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37805
  | _ => fallback

@[reducible] def lookup_3_5_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 49833
  | _ => fallback

@[reducible] def lookup_3_5_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56381
  | 6 => 29995
  | _ => fallback

@[reducible] def lookup_3_5_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49232
  | 5 => 10721
  | _ => fallback

@[reducible] def lookup_3_5_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39179
  | 4 => 6716
  | _ => fallback

@[reducible] def lookup_3_5_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48307
  | 6 => 18438
  | _ => fallback

@[reducible] def lookup_3_5_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56492
  | 4 => 27566
  | 5 => 4192
  | _ => fallback

@[reducible] def lookup_3_5_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 51624
  | 3 => 11794
  | _ => fallback

@[reducible] def lookup_3_5_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55753
  | 5 => 36476
  | _ => fallback

@[reducible] def lookup_3_5_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49222
  | 4 => 10746
  | _ => fallback

@[reducible] def lookup_3_5_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 31522
  | 3 => 4786
  | _ => fallback

@[reducible] def lookup_3_5_3_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 20526
  | _ => fallback

@[reducible] def lookup_3_5_3_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37830
  | _ => fallback

@[reducible] def lookup_3_5_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 50644
  | 2 => 19867
  | _ => fallback

@[reducible] def lookup_3_5_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 55760
  | 7 => 36489
  | _ => fallback

@[reducible] def lookup_3_5_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51631
  | 6 => 19755
  | _ => fallback

@[reducible] def lookup_3_5_4_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38122
  | _ => fallback

@[reducible] def lookup_3_5_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 49210
  | 7 => 19793
  | _ => fallback

@[reducible] def lookup_3_5_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56583
  | 5 => 29098
  | 6 => 4813
  | _ => fallback

@[reducible] def lookup_3_5_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52284
  | 4 => 12945
  | _ => fallback

@[reducible] def lookup_3_5_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56488
  | 6 => 31523
  | _ => fallback

@[reducible] def lookup_3_5_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51129
  | 5 => 7195
  | _ => fallback

@[reducible] def lookup_3_5_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 55968
  | 3 => 30621
  | 4 => 1551
  | _ => fallback

@[reducible] def lookup_3_5_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 21214
  | _ => fallback

@[reducible] def lookup_3_5_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50912
  | 6 => 19089
  | _ => fallback

@[reducible] def lookup_3_5_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56581
  | 4 => 29105
  | 5 => 4811
  | _ => fallback

@[reducible] def lookup_3_5_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 50062
  | 3 => 8071
  | 4 => 641
  | _ => fallback

@[reducible] def lookup_3_5_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 37925
  | 2 => 5494
  | _ => fallback

@[reducible] def lookup_3_5_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51630
  | 4 => 19754
  | _ => fallback

@[reducible] def lookup_3_5_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 33036
  | 3 => 5459
  | _ => fallback

@[reducible] def lookup_3_5_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 21254
  | _ => fallback

@[reducible] def lookup_3_5_4_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 20532
  | _ => fallback

@[reducible] def lookup_3_5_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 48184
  | _ => fallback

@[reducible] def lookup_3_5_5_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 37873
  | _ => fallback

@[reducible] def lookup_3_5_5_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 20533
  | _ => fallback

@[reducible] def lookup_3_5_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 55962
  | 7 => 37914
  | _ => fallback

@[reducible] def lookup_3_5_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50072
  | 6 => 11851
  | _ => fallback

@[reducible] def lookup_3_5_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33037
  | 5 => 5461
  | _ => fallback

@[reducible] def lookup_3_5_5_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 21999
  | _ => fallback

@[reducible] def lookup_3_5_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 51625
  | 7 => 20527
  | _ => fallback

@[reducible] def lookup_3_5_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56653
  | 5 => 30635
  | 6 => 5492
  | _ => fallback

@[reducible] def lookup_3_5_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50849
  | 4 => 9007
  | 5 => 792
  | _ => fallback

@[reducible] def lookup_3_5_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 39275
  | 3 => 6202
  | _ => fallback

@[reducible] def lookup_3_5_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 36695
  | _ => fallback

@[reducible] def lookup_3_5_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50080
  | 5 => 11828
  | _ => fallback

@[reducible] def lookup_3_5_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 56139
  | 3 => 32146
  | 4 => 1850
  | _ => fallback

@[reducible] def lookup_3_5_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 49108
  | 2 => 13016
  | 3 => 960
  | _ => fallback

@[reducible] def lookup_3_5_5_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37850
  | _ => fallback

@[reducible] def lookup_3_5_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 52283
  | 3 => 12963
  | _ => fallback

@[reducible] def lookup_3_5_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 39312
  | 2 => 6235
  | _ => fallback

@[reducible] def lookup_3_5_5_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 38121
  | _ => fallback

@[reducible] def lookup_3_5_5_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 21998
  | _ => fallback

@[reducible] def lookup_3_5_6_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 39236
  | _ => fallback

@[reducible] def lookup_3_5_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51388
  | 5 => 21329
  | _ => fallback

@[reducible] def lookup_3_5_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52290
  | 6 => 21213
  | _ => fallback

@[reducible] def lookup_3_5_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34533
  | 5 => 6200
  | _ => fallback

@[reducible] def lookup_3_5_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 22741
  | _ => fallback

@[reducible] def lookup_3_5_6_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39213
  | _ => fallback

@[reducible] def lookup_3_5_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52883
  | 4 => 14166
  | _ => fallback

@[reducible] def lookup_3_5_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 40592
  | 3 => 7001
  | _ => fallback

@[reducible] def lookup_3_5_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40539
  | 4 => 7563
  | _ => fallback

@[reducible] def lookup_3_5_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 22697
  | _ => fallback

@[reducible] def lookup_3_5_7_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 22005
  | _ => fallback

@[reducible] def lookup_3_5_7_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 39509
  | _ => fallback

@[reducible] def lookup_3_5_7_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 23499
  | _ => fallback

@[reducible] def lookup_3_6_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 36689
  | _ => fallback

@[reducible] def lookup_3_6_1_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49056
  | 5 => 19002
  | _ => fallback

@[reducible] def lookup_3_6_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48177
  | _ => fallback

@[reducible] def lookup_3_6_1_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37862
  | _ => fallback

@[reducible] def lookup_3_6_1_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 20443
  | _ => fallback

@[reducible] def lookup_3_6_1_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49072
  | 4 => 18765
  | _ => fallback

@[reducible] def lookup_3_6_1_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 38115
  | _ => fallback

@[reducible] def lookup_3_6_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 38110
  | _ => fallback

@[reducible] def lookup_3_6_2_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49898
  | 6 => 20438
  | _ => fallback

@[reducible] def lookup_3_6_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 51619
  | 7 => 20521
  | _ => fallback

@[reducible] def lookup_3_6_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56111
  | 5 => 31510
  | 6 => 6014
  | _ => fallback

@[reducible] def lookup_3_6_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50691
  | 4 => 19909
  | _ => fallback

@[reducible] def lookup_3_6_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55957
  | 6 => 37903
  | _ => fallback

@[reducible] def lookup_3_6_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50077
  | 5 => 11840
  | _ => fallback

@[reducible] def lookup_3_6_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33023
  | 4 => 5444
  | _ => fallback

@[reducible] def lookup_3_6_2_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 21907
  | _ => fallback

@[reducible] def lookup_3_6_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49092
  | _ => fallback

@[reducible] def lookup_3_6_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56127
  | 4 => 31483
  | 5 => 5987
  | _ => fallback

@[reducible] def lookup_3_6_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 52277
  | 3 => 12975
  | _ => fallback

@[reducible] def lookup_3_6_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 39496
  | 2 => 6798
  | _ => fallback

@[reducible] def lookup_3_6_2_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49914
  | 4 => 20190
  | _ => fallback

@[reducible] def lookup_3_6_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 39289
  | 3 => 6746
  | _ => fallback

@[reducible] def lookup_3_6_2_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 21992
  | _ => fallback

@[reducible] def lookup_3_6_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 49102
  | _ => fallback

@[reducible] def lookup_3_6_3_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 39267
  | _ => fallback

@[reducible] def lookup_3_6_3_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 21914
  | _ => fallback

@[reducible] def lookup_3_6_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 56135
  | 7 => 39304
  | _ => fallback

@[reducible] def lookup_3_6_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50859
  | 6 => 13008
  | _ => fallback

@[reducible] def lookup_3_6_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34520
  | 5 => 6180
  | _ => fallback

@[reducible] def lookup_3_6_3_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 23406
  | _ => fallback

@[reducible] def lookup_3_6_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 52278
  | 7 => 21993
  | _ => fallback

@[reducible] def lookup_3_6_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56712
  | 5 => 32160
  | 6 => 6237
  | _ => fallback

@[reducible] def lookup_3_6_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51573
  | 4 => 10006
  | 5 => 974
  | _ => fallback

@[reducible] def lookup_3_6_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 40621
  | 3 => 6980
  | _ => fallback

@[reducible] def lookup_3_6_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 38116
  | _ => fallback

@[reducible] def lookup_3_6_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50862
  | 5 => 12997
  | _ => fallback

@[reducible] def lookup_3_6_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 56285
  | 3 => 33655
  | 4 => 2194
  | _ => fallback

@[reducible] def lookup_3_6_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 49963
  | 2 => 14227
  | 3 => 1173
  | _ => fallback

@[reducible] def lookup_3_6_3_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 39256
  | _ => fallback

@[reducible] def lookup_3_6_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 52876
  | 3 => 14184
  | _ => fallback

@[reducible] def lookup_3_6_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 40656
  | 2 => 7044
  | _ => fallback

@[reducible] def lookup_3_6_3_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 39502
  | _ => fallback

@[reducible] def lookup_3_6_3_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 23492
  | _ => fallback

@[reducible] def lookup_3_6_4_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 49936
  | 7 => 20195
  | _ => fallback

@[reducible] def lookup_3_6_4_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39503
  | _ => fallback

@[reducible] def lookup_3_6_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 49954
  | _ => fallback

@[reducible] def lookup_3_6_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56278
  | 6 => 32996
  | 7 => 6771
  | _ => fallback

@[reducible] def lookup_3_6_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52877
  | 5 => 14195
  | _ => fallback

@[reducible] def lookup_3_6_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40838
  | 4 => 7648
  | _ => fallback

@[reducible] def lookup_3_6_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 39497
  | _ => fallback

@[reducible] def lookup_3_6_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51580
  | 6 => 14217
  | _ => fallback

@[reducible] def lookup_3_6_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56406
  | 4 => 35141
  | 5 => 2582
  | _ => fallback

@[reducible] def lookup_3_6_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 50737
  | 3 => 15469
  | 4 => 1420
  | _ => fallback

@[reducible] def lookup_3_6_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56263
  | 5 => 33024
  | 6 => 6799
  | _ => fallback

@[reducible] def lookup_3_6_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52236
  | 4 => 11065
  | 5 => 1189
  | _ => fallback

@[reducible] def lookup_3_6_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 34490
  | 3 => 3018
  | _ => fallback

@[reducible] def lookup_3_6_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 21654
  | _ => fallback

@[reducible] def lookup_3_6_4_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49921
  | 5 => 20444
  | _ => fallback

@[reducible] def lookup_3_6_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34519
  | 4 => 6178
  | _ => fallback

@[reducible] def lookup_3_6_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 50753
  | 2 => 15490
  | 3 => 1414
  | _ => fallback

@[reducible] def lookup_3_6_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 7618
  | _ => fallback

@[reducible] def lookup_3_6_4_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 21913
  | _ => fallback

@[reducible] def lookup_3_6_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 40837
  | 2 => 7647
  | _ => fallback

@[reducible] def lookup_3_6_5_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 50717
  | 7 => 21650
  | _ => fallback

@[reducible] def lookup_3_6_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40642
  | 6 => 7593
  | _ => fallback

@[reducible] def lookup_3_6_5_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23493
  | _ => fallback

@[reducible] def lookup_3_6_5_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 40611
  | _ => fallback

@[reducible] def lookup_3_6_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53421
  | 5 => 15458
  | _ => fallback

@[reducible] def lookup_3_6_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41949
  | 4 => 7917
  | _ => fallback

@[reducible] def lookup_3_6_5_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50702
  | 6 => 21908
  | _ => fallback

@[reducible] def lookup_3_6_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35993
  | 5 => 6978
  | _ => fallback

@[reducible] def lookup_3_6_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 51455
  | 3 => 16777
  | 4 => 1696
  | _ => fallback

@[reducible] def lookup_3_6_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 8505
  | _ => fallback

@[reducible] def lookup_3_6_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51430
  | 4 => 21366
  | _ => fallback

@[reducible] def lookup_3_6_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 41921
  | 3 => 7839
  | _ => fallback

@[reducible] def lookup_3_6_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 23137
  | _ => fallback

@[reducible] def lookup_3_6_5_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 23405
  | _ => fallback

@[reducible] def lookup_3_6_6_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40844
  | _ => fallback

@[reducible] def lookup_3_6_6_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 25012
  | _ => fallback

@[reducible] def lookup_3_6_6_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 23412
  | _ => fallback

@[reducible] def lookup_3_6_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42135
  | 4 => 8562
  | _ => fallback

@[reducible] def lookup_3_6_6_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24924
  | _ => fallback

@[reducible] def lookup_3_7_1_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50667
  | 6 => 21902
  | _ => fallback

@[reducible] def lookup_3_7_1_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37242
  | _ => fallback

@[reducible] def lookup_3_7_1_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39225
  | _ => fallback

@[reducible] def lookup_3_7_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51393
  | 4 => 21344
  | _ => fallback

@[reducible] def lookup_3_7_1_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50683
  | 5 => 21645
  | _ => fallback

@[reducible] def lookup_3_7_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40551
  | 4 => 7575
  | _ => fallback

@[reducible] def lookup_3_7_1_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 23399
  | _ => fallback

@[reducible] def lookup_3_7_1_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 23116
  | _ => fallback

@[reducible] def lookup_3_7_2_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 40584
  | _ => fallback

@[reducible] def lookup_3_7_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52073
  | 5 => 22818
  | _ => fallback

@[reducible] def lookup_3_7_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52890
  | 6 => 22698
  | _ => fallback

@[reducible] def lookup_3_7_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36008
  | 5 => 7005
  | _ => fallback

@[reducible] def lookup_3_7_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24252
  | _ => fallback

@[reducible] def lookup_3_7_2_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40573
  | _ => fallback

@[reducible] def lookup_3_7_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53428
  | 4 => 15441
  | _ => fallback

@[reducible] def lookup_3_7_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 41896
  | 3 => 7872
  | _ => fallback

@[reducible] def lookup_3_7_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41853
  | 4 => 8476
  | _ => fallback

@[reducible] def lookup_3_7_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 24207
  | _ => fallback

@[reducible] def lookup_3_7_3_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 51423
  | 7 => 23133
  | _ => fallback

@[reducible] def lookup_3_7_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41864
  | 6 => 8487
  | _ => fallback

@[reducible] def lookup_3_7_3_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24918
  | _ => fallback

@[reducible] def lookup_3_7_3_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 41886
  | _ => fallback

@[reducible] def lookup_3_7_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53911
  | 5 => 16760
  | _ => fallback

@[reducible] def lookup_3_7_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43126
  | 4 => 8802
  | _ => fallback

@[reducible] def lookup_3_7_3_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51408
  | 6 => 23400
  | _ => fallback

@[reducible] def lookup_3_7_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37437
  | 5 => 7843
  | _ => fallback

@[reducible] def lookup_3_7_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 52105
  | 3 => 18126
  | 4 => 2017
  | _ => fallback

@[reducible] def lookup_3_7_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 9456
  | _ => fallback

@[reducible] def lookup_3_7_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52076
  | 4 => 22830
  | _ => fallback

@[reducible] def lookup_3_7_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 43147
  | 3 => 8766
  | _ => fallback

@[reducible] def lookup_3_7_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 24640
  | _ => fallback

@[reducible] def lookup_3_7_3_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 24917
  | _ => fallback

@[reducible] def lookup_3_7_4_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 24624
  | _ => fallback

@[reducible] def lookup_3_7_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43115
  | 6 => 9445
  | _ => fallback

@[reducible] def lookup_3_7_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 25733
  | _ => fallback

@[reducible] def lookup_3_7_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52696
  | 5 => 24327
  | _ => fallback

@[reducible] def lookup_3_7_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44324
  | 4 => 9751
  | _ => fallback

@[reducible] def lookup_3_7_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 26148
  | _ => fallback

@[reducible] def lookup_3_7_4_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38660
  | _ => fallback

@[reducible] def lookup_3_7_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25779
  | _ => fallback

@[reducible] def lookup_3_7_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 10477
  | _ => fallback

@[reducible] def lookup_3_7_5_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26453
  | _ => fallback

@[reducible] def lookup_3_8_1_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 23506
  | _ => fallback

@[reducible] def lookup_3_8_1_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40851
  | _ => fallback

@[reducible] def lookup_3_8_1_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25019
  | _ => fallback

@[reducible] def lookup_3_8_2_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42142
  | _ => fallback

@[reducible] def lookup_3_8_2_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26548
  | _ => fallback

@[reducible] def lookup_3_8_2_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 24931
  | _ => fallback

@[reducible] def lookup_3_8_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43382
  | 4 => 9534
  | _ => fallback

@[reducible] def lookup_3_8_2_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 26460
  | _ => fallback

@[reducible] def lookup_3_8_3_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 27998
  | _ => fallback

@[reducible] def lookup_4_2_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 33994
  | _ => fallback

@[reducible] def lookup_4_2_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46220
  | _ => fallback

@[reducible] def lookup_4_2_4_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 35484
  | _ => fallback

@[reducible] def lookup_4_2_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 35376
  | _ => fallback

@[reducible] def lookup_4_2_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50138
  | 6 => 17693
  | _ => fallback

@[reducible] def lookup_4_2_5_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36514
  | _ => fallback

@[reducible] def lookup_4_2_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55527
  | 5 => 35090
  | _ => fallback

@[reducible] def lookup_4_2_5_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50919
  | 4 => 18296
  | _ => fallback

@[reducible] def lookup_4_2_5_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 36839
  | _ => fallback

@[reducible] def lookup_4_2_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47251
  | _ => fallback

@[reducible] def lookup_4_2_5_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36544
  | _ => fallback

@[reducible] def lookup_4_2_5_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 19096
  | _ => fallback

@[reducible] def lookup_4_2_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 47263
  | _ => fallback

@[reducible] def lookup_4_2_6_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36948
  | _ => fallback

@[reducible] def lookup_4_2_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55769
  | 6 => 36557
  | _ => fallback

@[reducible] def lookup_4_2_6_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51638
  | 5 => 19668
  | _ => fallback

@[reducible] def lookup_4_2_6_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38267
  | _ => fallback

@[reducible] def lookup_4_2_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50920
  | 6 => 19097
  | _ => fallback

@[reducible] def lookup_4_2_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55976
  | 4 => 33070
  | 5 => 8125
  | _ => fallback

@[reducible] def lookup_4_2_6_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 48241
  | 3 => 21069
  | _ => fallback

@[reducible] def lookup_4_2_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 35485
  | _ => fallback

@[reducible] def lookup_4_2_6_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51637
  | 4 => 19705
  | _ => fallback

@[reducible] def lookup_4_2_6_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 37985
  | 3 => 9060
  | _ => fallback

@[reducible] def lookup_4_2_6_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36947
  | _ => fallback

@[reducible] def lookup_4_2_6_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 20540
  | _ => fallback

@[reducible] def lookup_4_2_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 48231
  | _ => fallback

@[reducible] def lookup_4_2_7_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37976
  | _ => fallback

@[reducible] def lookup_4_2_7_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20541
  | _ => fallback

@[reducible] def lookup_4_2_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 36840
  | _ => fallback

@[reducible] def lookup_4_2_7_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52296
  | 5 => 21110
  | _ => fallback

@[reducible] def lookup_4_2_7_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39368
  | 4 => 10060
  | _ => fallback

@[reducible] def lookup_4_2_7_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37948
  | _ => fallback

@[reducible] def lookup_4_2_7_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 49150
  | 3 => 22532
  | _ => fallback

@[reducible] def lookup_4_2_7_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 38266
  | _ => fallback

@[reducible] def lookup_4_2_8_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38374
  | _ => fallback

@[reducible] def lookup_4_2_8_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 22013
  | _ => fallback

@[reducible] def lookup_4_2_8_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39653
  | _ => fallback

@[reducible] def lookup_4_3_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 36696
  | _ => fallback

@[reducible] def lookup_4_3_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50913
  | 6 => 19090
  | _ => fallback

@[reducible] def lookup_4_3_3_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37844
  | _ => fallback

@[reducible] def lookup_4_3_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55761
  | 5 => 36490
  | _ => fallback

@[reducible] def lookup_4_3_3_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51632
  | 4 => 19715
  | _ => fallback

@[reducible] def lookup_4_3_3_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 38123
  | _ => fallback

@[reducible] def lookup_4_3_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48185
  | _ => fallback

@[reducible] def lookup_4_3_3_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37874
  | _ => fallback

@[reducible] def lookup_4_3_3_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 20534
  | _ => fallback

@[reducible] def lookup_4_3_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 51626
  | 7 => 20528
  | _ => fallback

@[reducible] def lookup_4_3_4_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39207
  | _ => fallback

@[reducible] def lookup_4_3_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 50638
  | _ => fallback

@[reducible] def lookup_4_3_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56480
  | 6 => 31524
  | _ => fallback

@[reducible] def lookup_4_3_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50081
  | 5 => 11822
  | _ => fallback

@[reducible] def lookup_4_3_4_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40533
  | 4 => 7557
  | _ => fallback

@[reducible] def lookup_4_3_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49216
  | 6 => 19836
  | _ => fallback

@[reducible] def lookup_4_3_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56575
  | 4 => 29104
  | 5 => 4814
  | _ => fallback

@[reducible] def lookup_4_3_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 52285
  | 3 => 12957
  | _ => fallback

@[reducible] def lookup_4_3_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55963
  | 5 => 37915
  | _ => fallback

@[reducible] def lookup_4_3_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50067
  | 4 => 11852
  | _ => fallback

@[reducible] def lookup_4_3_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 33038
  | 3 => 5462
  | _ => fallback

@[reducible] def lookup_4_3_4_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 22000
  | _ => fallback

@[reducible] def lookup_4_3_4_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39237
  | _ => fallback

@[reducible] def lookup_4_3_4_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 51383
  | 2 => 21299
  | _ => fallback

@[reducible] def lookup_4_3_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 55969
  | 7 => 37928
  | _ => fallback

@[reducible] def lookup_4_3_5_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52292
  | 6 => 21171
  | _ => fallback

@[reducible] def lookup_4_3_5_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 39511
  | _ => fallback

@[reducible] def lookup_4_3_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 50056
  | 7 => 21209
  | _ => fallback

@[reducible] def lookup_4_3_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56650
  | 5 => 30632
  | 6 => 5495
  | _ => fallback

@[reducible] def lookup_4_3_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52885
  | 4 => 14160
  | _ => fallback

@[reducible] def lookup_4_3_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56569
  | 6 => 33039
  | _ => fallback

@[reducible] def lookup_4_3_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51829
  | 5 => 8076
  | _ => fallback

@[reducible] def lookup_4_3_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 56145
  | 3 => 32141
  | 4 => 1858
  | _ => fallback

@[reducible] def lookup_4_3_5_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 22654
  | _ => fallback

@[reducible] def lookup_4_3_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51633
  | 6 => 20535
  | _ => fallback

@[reducible] def lookup_4_3_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56645
  | 4 => 30640
  | 5 => 5493
  | _ => fallback

@[reducible] def lookup_4_3_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 50844
  | 3 => 9010
  | 4 => 800
  | _ => fallback

@[reducible] def lookup_4_3_5_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 39324
  | 2 => 6240
  | _ => fallback

@[reducible] def lookup_4_3_5_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52291
  | 4 => 21170
  | _ => fallback

@[reducible] def lookup_4_3_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 34534
  | 3 => 6201
  | _ => fallback

@[reducible] def lookup_4_3_5_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 22694
  | _ => fallback

@[reducible] def lookup_4_3_5_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 22006
  | _ => fallback

@[reducible] def lookup_4_3_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 49109
  | _ => fallback

@[reducible] def lookup_4_3_6_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 39278
  | _ => fallback

@[reducible] def lookup_4_3_6_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 22007
  | _ => fallback

@[reducible] def lookup_4_3_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 56140
  | 7 => 39315
  | _ => fallback

@[reducible] def lookup_4_3_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50854
  | 6 => 13019
  | _ => fallback

@[reducible] def lookup_4_3_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34535
  | 5 => 6203
  | _ => fallback

@[reducible] def lookup_4_3_6_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 23501
  | _ => fallback

@[reducible] def lookup_4_3_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 52286
  | 7 => 22001
  | _ => fallback

@[reducible] def lookup_4_3_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56706
  | 5 => 32158
  | 6 => 6238
  | _ => fallback

@[reducible] def lookup_4_3_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51568
  | 4 => 10008
  | 5 => 977
  | _ => fallback

@[reducible] def lookup_4_3_6_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 40631
  | 3 => 7008
  | _ => fallback

@[reducible] def lookup_4_3_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 38124
  | _ => fallback

@[reducible] def lookup_4_3_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50866
  | 5 => 12991
  | _ => fallback

@[reducible] def lookup_4_3_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 56289
  | 3 => 33651
  | 4 => 2197
  | _ => fallback

@[reducible] def lookup_4_3_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 49969
  | 2 => 14237
  | 3 => 1176
  | _ => fallback

@[reducible] def lookup_4_3_6_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 39250
  | _ => fallback

@[reducible] def lookup_4_3_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 52884
  | 3 => 14178
  | _ => fallback

@[reducible] def lookup_4_3_6_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 40666
  | 2 => 7045
  | _ => fallback

@[reducible] def lookup_4_3_6_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 39510
  | _ => fallback

@[reducible] def lookup_4_3_6_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 23500
  | _ => fallback

@[reducible] def lookup_4_3_7_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 40595
  | _ => fallback

@[reducible] def lookup_4_3_7_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52068
  | 5 => 22789
  | _ => fallback

@[reducible] def lookup_4_3_7_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52891
  | 6 => 22653
  | _ => fallback

@[reducible] def lookup_4_3_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36009
  | 5 => 7006
  | _ => fallback

@[reducible] def lookup_4_3_7_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24204
  | _ => fallback

@[reducible] def lookup_4_3_7_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40567
  | _ => fallback

@[reducible] def lookup_4_3_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53429
  | 4 => 15435
  | _ => fallback

@[reducible] def lookup_4_3_7_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 41906
  | 3 => 7873
  | _ => fallback

@[reducible] def lookup_4_3_7_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41847
  | 4 => 8470
  | _ => fallback

@[reducible] def lookup_4_3_7_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 24160
  | _ => fallback

@[reducible] def lookup_4_3_8_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 23507
  | _ => fallback

@[reducible] def lookup_4_3_8_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40852
  | _ => fallback

@[reducible] def lookup_4_3_8_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25020
  | _ => fallback

@[reducible] def lookup_4_4_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 48242
  | _ => fallback

@[reducible] def lookup_4_4_2_4_8 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38376
  | _ => fallback

@[reducible] def lookup_4_4_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55977
  | 6 => 37987
  | _ => fallback

@[reducible] def lookup_4_4_2_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52298
  | 5 => 21120
  | _ => fallback

@[reducible] def lookup_4_4_2_5_8 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39655
  | _ => fallback

@[reducible] def lookup_4_4_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51639
  | 6 => 20542
  | _ => fallback

@[reducible] def lookup_4_4_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56152
  | 4 => 34567
  | 5 => 9066
  | _ => fallback

@[reducible] def lookup_4_4_2_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 49160
  | 3 => 22542
  | _ => fallback

@[reducible] def lookup_4_4_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36949
  | _ => fallback

@[reducible] def lookup_4_4_2_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52297
  | 4 => 21159
  | _ => fallback

@[reducible] def lookup_4_4_2_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 39378
  | 3 => 10064
  | _ => fallback

@[reducible] def lookup_4_4_2_8_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38375
  | _ => fallback

@[reducible] def lookup_4_4_2_8_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 22014
  | _ => fallback

@[reducible] def lookup_4_4_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 56146
  | 7 => 39326
  | _ => fallback

@[reducible] def lookup_4_4_3_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52893
  | 6 => 22598
  | _ => fallback

@[reducible] def lookup_4_4_3_3_8 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40854
  | _ => fallback

@[reducible] def lookup_4_4_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 50838
  | 7 => 22636
  | _ => fallback

@[reducible] def lookup_4_4_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56710
  | 5 => 32152
  | 6 => 6241
  | _ => fallback

@[reducible] def lookup_4_4_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53431
  | 4 => 15429
  | _ => fallback

@[reducible] def lookup_4_4_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56639
  | 6 => 34536
  | _ => fallback

@[reducible] def lookup_4_4_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52470
  | 5 => 9016
  | _ => fallback

@[reducible] def lookup_4_4_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 56295
  | 3 => 33645
  | 4 => 2207
  | _ => fallback

@[reducible] def lookup_4_4_3_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 24103
  | _ => fallback

@[reducible] def lookup_4_4_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52293
  | 6 => 22008
  | _ => fallback

@[reducible] def lookup_4_4_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56701
  | 4 => 32164
  | 5 => 6239
  | _ => fallback

@[reducible] def lookup_4_4_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 51563
  | 3 => 10012
  | 4 => 987
  | _ => fallback

@[reducible] def lookup_4_4_3_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 40676
  | 2 => 7050
  | _ => fallback

@[reducible] def lookup_4_4_3_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52892
  | 4 => 22640
  | _ => fallback

@[reducible] def lookup_4_4_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 36010
  | 3 => 7007
  | _ => fallback

@[reducible] def lookup_4_4_3_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 24143
  | _ => fallback

@[reducible] def lookup_4_4_3_8_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 23508
  | _ => fallback

@[reducible] def lookup_4_4_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 52299
  | 8 => 22016
  | _ => fallback

@[reducible] def lookup_4_4_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56302
  | 6 => 36043
  | 7 => 10072
  | _ => fallback

@[reducible] def lookup_4_4_4_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50016
  | 5 => 24041
  | _ => fallback

@[reducible] def lookup_4_4_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 56695
  | 7 => 36012
  | _ => fallback

@[reducible] def lookup_4_4_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53053
  | 6 => 10020
  | _ => fallback

@[reducible] def lookup_4_4_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56422
  | 4 => 35126
  | 5 => 2602
  | _ => fallback

@[reducible] def lookup_4_4_4_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25558
  | _ => fallback

@[reducible] def lookup_4_4_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 51557
  | 7 => 24079
  | _ => fallback

@[reducible] def lookup_4_4_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56779
  | 5 => 19413
  | 6 => 2640
  | _ => fallback

@[reducible] def lookup_4_4_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53580
  | 4 => 1528
  | 5 => 369
  | _ => fallback

@[reducible] def lookup_4_4_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 37487
  | 3 => 3048
  | _ => fallback

@[reducible] def lookup_4_4_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56153
  | 6 => 39379
  | _ => fallback

@[reducible] def lookup_4_4_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53052
  | 5 => 10019
  | _ => fallback

@[reducible] def lookup_4_4_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 56743
  | 3 => 20859
  | 4 => 484
  | _ => fallback

@[reducible] def lookup_4_4_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 52900
  | 2 => 11084
  | 3 => 468
  | _ => fallback

@[reducible] def lookup_4_4_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 11138
  | _ => fallback

@[reducible] def lookup_4_4_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56301
  | 4 => 36042
  | 5 => 10071
  | _ => fallback

@[reducible] def lookup_4_4_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 52223
  | 3 => 11075
  | 4 => 1208
  | _ => fallback

@[reducible] def lookup_4_4_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 37457
  | 2 => 3088
  | _ => fallback

@[reducible] def lookup_4_4_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 0 => 23518
  | _ => fallback

@[reducible] def lookup_4_4_4_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 40723
  | 3 => 11129
  | _ => fallback

@[reducible] def lookup_4_4_4_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 25598
  | _ => fallback

@[reducible] def lookup_4_4_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 8 => 38377
  | _ => fallback

@[reducible] def lookup_4_4_5_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 52898
  | 7 => 22641
  | _ => fallback

@[reducible] def lookup_4_4_5_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40724
  | 6 => 11130
  | _ => fallback

@[reducible] def lookup_4_4_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 52894
  | 8 => 23510
  | _ => fallback

@[reducible] def lookup_4_4_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56748
  | 6 => 33670
  | 7 => 7049
  | _ => fallback

@[reducible] def lookup_4_4_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52228
  | 5 => 11076
  | 6 => 1209
  | _ => fallback

@[reducible] def lookup_4_4_5_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41981
  | 4 => 7927
  | _ => fallback

@[reducible] def lookup_4_4_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 56296
  | 7 => 40677
  | _ => fallback

@[reducible] def lookup_4_4_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53579
  | 6 => 11083
  | _ => fallback

@[reducible] def lookup_4_4_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56782
  | 4 => 22329
  | 5 => 612
  | _ => fallback

@[reducible] def lookup_4_4_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 53445
  | 3 => 12202
  | 4 => 595
  | _ => fallback

@[reducible] def lookup_4_4_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 12259
  | _ => fallback

@[reducible] def lookup_4_4_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 49161
  | _ => fallback

@[reducible] def lookup_4_4_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56755
  | 5 => 33661
  | 6 => 7051
  | _ => fallback

@[reducible] def lookup_4_4_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54051
  | 4 => 1832
  | 5 => 474
  | _ => fallback

@[reducible] def lookup_4_4_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 35155
  | 3 => 759
  | _ => fallback

@[reducible] def lookup_4_4_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 24147
  | 2 => 1467
  | _ => fallback

@[reducible] def lookup_4_4_5_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52899
  | 5 => 22597
  | _ => fallback

@[reducible] def lookup_4_4_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 56421
  | 3 => 35132
  | 4 => 2601
  | _ => fallback

@[reducible] def lookup_4_4_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 53440
  | 2 => 12209
  | 3 => 590
  | _ => fallback

@[reducible] def lookup_4_4_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 0 => 39763
  | 1 => 7925
  | _ => fallback

@[reducible] def lookup_4_4_5_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 50015
  | 3 => 24040
  | _ => fallback

@[reducible] def lookup_4_4_5_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 41980
  | 2 => 7926
  | _ => fallback

@[reducible] def lookup_4_4_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 0 => 25031
  | _ => fallback

@[reducible] def lookup_4_4_6_0_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 39761
  | _ => fallback

@[reducible] def lookup_4_4_6_0_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 23516
  | _ => fallback

@[reducible] def lookup_4_4_6_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 53438
  | 7 => 24146
  | _ => fallback

@[reducible] def lookup_4_4_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37455
  | 6 => 7879
  | _ => fallback

@[reducible] def lookup_4_4_6_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 25666
  | _ => fallback

@[reducible] def lookup_4_4_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56426
  | 6 => 37486
  | 7 => 11137
  | _ => fallback

@[reducible] def lookup_4_4_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52828
  | 5 => 12201
  | 6 => 1466
  | _ => fallback

@[reducible] def lookup_4_4_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38863
  | 4 => 3590
  | _ => fallback

@[reducible] def lookup_4_4_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 25038
  | _ => fallback

@[reducible] def lookup_4_4_6_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53439
  | 6 => 24102
  | _ => fallback

@[reducible] def lookup_4_4_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56525
  | 4 => 36590
  | 5 => 3047
  | _ => fallback

@[reducible] def lookup_4_4_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 53930
  | 3 => 13386
  | 4 => 734
  | _ => fallback

@[reducible] def lookup_4_4_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 41102
  | 2 => 8814
  | _ => fallback

@[reducible] def lookup_4_4_6_4_0 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39762
  | _ => fallback

@[reducible] def lookup_4_4_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53922
  | 4 => 16749
  | _ => fallback

@[reducible] def lookup_4_4_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 38892
  | 3 => 3546
  | _ => fallback

@[reducible] def lookup_4_4_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 25669
  | 2 => 1763
  | _ => fallback

@[reducible] def lookup_4_4_6_5_0 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40998
  | _ => fallback

@[reducible] def lookup_4_4_6_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 25622
  | _ => fallback

@[reducible] def lookup_4_4_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 12267
  | _ => fallback

@[reducible] def lookup_4_4_7_0_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 25029
  | _ => fallback

@[reducible] def lookup_4_4_7_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42025
  | 6 => 12258
  | _ => fallback

@[reducible] def lookup_4_4_7_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 27132
  | _ => fallback

@[reducible] def lookup_4_4_7_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50807
  | 5 => 25557
  | _ => fallback

@[reducible] def lookup_4_4_7_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43235
  | 4 => 8863
  | _ => fallback

@[reducible] def lookup_4_4_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 26567
  | _ => fallback

@[reducible] def lookup_4_4_7_3_0 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42153
  | _ => fallback

@[reducible] def lookup_4_4_7_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27088
  | _ => fallback

@[reducible] def lookup_4_4_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 13443
  | _ => fallback

@[reducible] def lookup_4_5_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 49151
  | _ => fallback

@[reducible] def lookup_4_5_1_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39370
  | _ => fallback

@[reducible] def lookup_4_5_1_5_8 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 22015
  | _ => fallback

@[reducible] def lookup_4_5_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 38268
  | _ => fallback

@[reducible] def lookup_4_5_1_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52897
  | 5 => 22586
  | _ => fallback

@[reducible] def lookup_4_5_1_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40716
  | 4 => 11124
  | _ => fallback

@[reducible] def lookup_4_5_1_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 39343
  | _ => fallback

@[reducible] def lookup_4_5_1_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 50007
  | 3 => 24029
  | _ => fallback

@[reducible] def lookup_4_5_1_8_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 39654
  | _ => fallback

@[reducible] def lookup_4_5_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 49970
  | _ => fallback

@[reducible] def lookup_4_5_2_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 40633
  | _ => fallback

@[reducible] def lookup_4_5_2_3_8 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 23509
  | _ => fallback

@[reducible] def lookup_4_5_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 56290
  | 7 => 40668
  | _ => fallback

@[reducible] def lookup_4_5_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51577
  | 6 => 14239
  | _ => fallback

@[reducible] def lookup_4_5_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36011
  | 5 => 7009
  | _ => fallback

@[reducible] def lookup_4_5_2_4_8 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25022
  | _ => fallback

@[reducible] def lookup_4_5_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 52886
  | 7 => 23502
  | _ => fallback

@[reducible] def lookup_4_5_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56753
  | 5 => 33667
  | 6 => 7048
  | _ => fallback

@[reducible] def lookup_4_5_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52233
  | 4 => 11070
  | 5 => 1197
  | _ => fallback

@[reducible] def lookup_4_5_2_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 41942
  | 3 => 7880
  | _ => fallback

@[reducible] def lookup_4_5_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 39512
  | _ => fallback

@[reducible] def lookup_4_5_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51588
  | 5 => 14212
  | _ => fallback

@[reducible] def lookup_4_5_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 56416
  | 3 => 35138
  | 4 => 2590
  | _ => fallback

@[reducible] def lookup_4_5_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 50767
  | 2 => 15511
  | 3 => 1428
  | _ => fallback

@[reducible] def lookup_4_5_2_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40606
  | _ => fallback

@[reducible] def lookup_4_5_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 53430
  | 3 => 15453
  | _ => fallback

@[reducible] def lookup_4_5_2_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 41973
  | 2 => 7920
  | _ => fallback

@[reducible] def lookup_4_5_2_8_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 40853
  | _ => fallback

@[reducible] def lookup_4_5_2_8_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 25021
  | _ => fallback

@[reducible] def lookup_4_5_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 8 => 39656
  | _ => fallback

@[reducible] def lookup_4_5_3_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 53444
  | 7 => 24090
  | _ => fallback

@[reducible] def lookup_4_5_3_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42019
  | 6 => 12253
  | _ => fallback

@[reducible] def lookup_4_5_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 53432
  | 8 => 25023
  | _ => fallback

@[reducible] def lookup_4_5_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56787
  | 6 => 35152
  | 7 => 7924
  | _ => fallback

@[reducible] def lookup_4_5_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52833
  | 5 => 12196
  | 6 => 1454
  | _ => fallback

@[reducible] def lookup_4_5_3_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43201
  | 4 => 8816
  | _ => fallback

@[reducible] def lookup_4_5_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 56417
  | 7 => 41974
  | _ => fallback

@[reducible] def lookup_4_5_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54052
  | 6 => 12210
  | _ => fallback

@[reducible] def lookup_4_5_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56811
  | 4 => 23826
  | 5 => 763
  | _ => fallback

@[reducible] def lookup_4_5_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 53935
  | 3 => 13381
  | 4 => 744
  | _ => fallback

@[reducible] def lookup_4_5_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 13438
  | _ => fallback

@[reducible] def lookup_4_5_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 50008
  | _ => fallback

@[reducible] def lookup_4_5_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56790
  | 5 => 35148
  | 6 => 7923
  | _ => fallback

@[reducible] def lookup_4_5_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54473
  | 4 => 2177
  | 5 => 601
  | _ => fallback

@[reducible] def lookup_4_5_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 36614
  | 3 => 937
  | _ => fallback

@[reducible] def lookup_4_5_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 25609
  | 2 => 1750
  | _ => fallback

@[reducible] def lookup_4_5_3_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53443
  | 5 => 24089
  | _ => fallback

@[reducible] def lookup_4_5_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 56521
  | 3 => 36596
  | 4 => 3034
  | _ => fallback

@[reducible] def lookup_4_5_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 53923
  | 2 => 13395
  | 3 => 740
  | _ => fallback

@[reducible] def lookup_4_5_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 0 => 40999
  | 1 => 8862
  | _ => fallback

@[reducible] def lookup_4_5_3_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 50800
  | 3 => 25544
  | _ => fallback

@[reducible] def lookup_4_5_3_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 43228
  | 2 => 8856
  | _ => fallback

@[reducible] def lookup_4_5_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 0 => 26560
  | _ => fallback

@[reducible] def lookup_4_5_4_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 40691
  | _ => fallback

@[reducible] def lookup_4_5_4_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50801
  | 6 => 25545
  | _ => fallback

@[reducible] def lookup_4_5_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 8 => 40855
  | _ => fallback

@[reducible] def lookup_4_5_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 52252
  | 7 => 15486
  | _ => fallback

@[reducible] def lookup_4_5_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56522
  | 5 => 36601
  | 6 => 3035
  | _ => fallback

@[reducible] def lookup_4_5_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51501
  | 4 => 16831
  | 5 => 1721
  | _ => fallback

@[reducible] def lookup_4_5_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 50768
  | _ => fallback

@[reducible] def lookup_4_5_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56814
  | 6 => 36611
  | 7 => 8861
  | _ => fallback

@[reducible] def lookup_4_5_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54845
  | 5 => 2566
  | 6 => 749
  | _ => fallback

@[reducible] def lookup_4_5_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38027
  | 4 => 1146
  | _ => fallback

@[reducible] def lookup_4_5_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 27075
  | 3 => 2055
  | _ => fallback

@[reducible] def lookup_4_5_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52240
  | 6 => 15512
  | _ => fallback

@[reducible] def lookup_4_5_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56832
  | 4 => 25338
  | 5 => 940
  | _ => fallback

@[reducible] def lookup_4_5_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 52854
  | 3 => 3002
  | 4 => 38
  | _ => fallback

@[reducible] def lookup_4_5_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 41993
  | 2 => 3533
  | _ => fallback

@[reducible] def lookup_4_5_4_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40717
  | _ => fallback

@[reducible] def lookup_4_5_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52836
  | 4 => 12195
  | 5 => 1453
  | _ => fallback

@[reducible] def lookup_4_5_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 38037
  | 3 => 1143
  | _ => fallback

@[reducible] def lookup_4_5_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 16805
  | 2 => 923
  | _ => fallback

@[reducible] def lookup_4_5_4_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42018
  | 4 => 12252
  | _ => fallback

@[reducible] def lookup_4_5_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 51500
  | 2 => 16830
  | 3 => 1720
  | _ => fallback

@[reducible] def lookup_4_5_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 0 => 42154
  | 1 => 9859
  | _ => fallback

@[reducible] def lookup_4_5_5_0_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 40997
  | _ => fallback

@[reducible] def lookup_4_5_5_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 41917
  | _ => fallback

@[reducible] def lookup_4_5_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53921
  | 6 => 16773
  | _ => fallback

@[reducible] def lookup_4_5_5_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43229
  | 5 => 8857
  | _ => fallback

@[reducible] def lookup_4_5_5_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 53934
  | 7 => 25608
  | _ => fallback

@[reducible] def lookup_4_5_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56606
  | 5 => 38023
  | 6 => 3532
  | _ => fallback

@[reducible] def lookup_4_5_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54360
  | 4 => 14636
  | 5 => 915
  | _ => fallback

@[reducible] def lookup_4_5_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 42296
  | 3 => 9854
  | _ => fallback

@[reducible] def lookup_4_5_5_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 41943
  | _ => fallback

@[reducible] def lookup_4_5_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53381
  | 5 => 13380
  | 6 => 1749
  | _ => fallback

@[reducible] def lookup_4_5_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39411
  | 4 => 1385
  | _ => fallback

@[reducible] def lookup_4_5_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 18140
  | 3 => 1119
  | _ => fallback

@[reducible] def lookup_4_5_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37456
  | 5 => 7881
  | _ => fallback

@[reducible] def lookup_4_5_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 54372
  | 3 => 14619
  | 4 => 919
  | _ => fallback

@[reducible] def lookup_4_5_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 43175
  | 2 => 4085
  | _ => fallback

@[reducible] def lookup_4_5_5_5_0 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23517
  | _ => fallback

@[reducible] def lookup_4_5_5_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 43200
  | 3 => 8815
  | _ => fallback

@[reducible] def lookup_4_5_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 27143
  | 2 => 2086
  | _ => fallback

@[reducible] def lookup_4_5_6_0_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 42152
  | _ => fallback

@[reducible] def lookup_4_5_6_0_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 26558
  | _ => fallback

@[reducible] def lookup_4_5_6_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51528
  | 6 => 27074
  | _ => fallback

@[reducible] def lookup_4_5_6_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44431
  | 5 => 9853
  | _ => fallback

@[reducible] def lookup_4_5_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28105
  | _ => fallback

@[reducible] def lookup_4_5_6_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43268
  | 6 => 13437
  | _ => fallback

@[reducible] def lookup_4_5_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52173
  | 4 => 18196
  | 5 => 2054
  | _ => fallback

@[reducible] def lookup_4_5_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 43401
  | 3 => 10913
  | _ => fallback

@[reducible] def lookup_4_5_6_3_0 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 25030
  | _ => fallback

@[reducible] def lookup_4_5_6_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44407
  | 4 => 9810
  | _ => fallback

@[reducible] def lookup_4_5_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 28610
  | 3 => 2431
  | _ => fallback

@[reducible] def lookup_4_5_6_4_0 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 26559
  | _ => fallback

@[reducible] def lookup_4_5_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 14678
  | _ => fallback

@[reducible] def lookup_4_6_0_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39760
  | _ => fallback

@[reducible] def lookup_4_6_0_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23515
  | _ => fallback

@[reducible] def lookup_4_6_0_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40996
  | _ => fallback

@[reducible] def lookup_4_6_1_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 41908
  | _ => fallback

@[reducible] def lookup_4_6_1_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52693
  | 5 => 24301
  | _ => fallback

@[reducible] def lookup_4_6_1_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53437
  | 6 => 24161
  | _ => fallback

@[reducible] def lookup_4_6_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37454
  | 5 => 7878
  | _ => fallback

@[reducible] def lookup_4_6_1_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25731
  | _ => fallback

@[reducible] def lookup_4_6_1_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41881
  | _ => fallback

@[reducible] def lookup_4_6_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53920
  | 4 => 16755
  | _ => fallback

@[reducible] def lookup_4_6_1_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 43168
  | 3 => 8807
  | _ => fallback

@[reducible] def lookup_4_6_1_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43110
  | 4 => 9440
  | _ => fallback

@[reducible] def lookup_4_6_1_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 25686
  | _ => fallback

@[reducible] def lookup_4_6_2_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 41101
  | _ => fallback

@[reducible] def lookup_4_6_2_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 25037
  | _ => fallback

@[reducible] def lookup_4_6_2_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 53929
  | 7 => 25670
  | _ => fallback

@[reducible] def lookup_4_6_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38862
  | 6 => 8813
  | _ => fallback

@[reducible] def lookup_4_6_2_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 27205
  | _ => fallback

@[reducible] def lookup_4_6_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56529
  | 6 => 38893
  | 7 => 12268
  | _ => fallback

@[reducible] def lookup_4_6_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53378
  | 5 => 13387
  | 6 => 1764
  | _ => fallback

@[reducible] def lookup_4_6_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40226
  | 4 => 4147
  | _ => fallback

@[reducible] def lookup_4_6_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 26574
  | _ => fallback

@[reducible] def lookup_4_6_2_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53928
  | 6 => 25623
  | _ => fallback

@[reducible] def lookup_4_6_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56609
  | 4 => 38018
  | 5 => 3547
  | _ => fallback

@[reducible] def lookup_4_6_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 54367
  | 3 => 14626
  | 4 => 910
  | _ => fallback

@[reducible] def lookup_4_6_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 42397
  | 2 => 9809
  | _ => fallback

@[reducible] def lookup_4_6_2_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41100
  | _ => fallback

@[reducible] def lookup_4_6_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54358
  | 4 => 18117
  | _ => fallback

@[reducible] def lookup_4_6_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 40255
  | 3 => 4102
  | _ => fallback

@[reducible] def lookup_4_6_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 27207
  | 2 => 2103
  | _ => fallback

@[reducible] def lookup_4_6_2_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42294
  | _ => fallback

@[reducible] def lookup_4_6_2_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 27160
  | _ => fallback

@[reducible] def lookup_4_6_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 13453
  | _ => fallback

@[reducible] def lookup_4_6_3_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 42295
  | _ => fallback

@[reducible] def lookup_4_6_3_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 43143
  | _ => fallback

@[reducible] def lookup_4_6_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54359
  | 6 => 18122
  | _ => fallback

@[reducible] def lookup_4_6_3_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44378
  | 5 => 9802
  | _ => fallback

@[reducible] def lookup_4_6_3_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 54366
  | 7 => 27144
  | _ => fallback

@[reducible] def lookup_4_6_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56673
  | 5 => 39407
  | 6 => 4086
  | _ => fallback

@[reducible] def lookup_4_6_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54747
  | 4 => 15916
  | 5 => 1115
  | _ => fallback

@[reducible] def lookup_4_6_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 43540
  | 3 => 10857
  | _ => fallback

@[reducible] def lookup_4_6_3_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 43169
  | _ => fallback

@[reducible] def lookup_4_6_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53871
  | 5 => 14620
  | 6 => 2087
  | _ => fallback

@[reducible] def lookup_4_6_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40749
  | 4 => 1665
  | _ => fallback

@[reducible] def lookup_4_6_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 19531
  | 3 => 1355
  | _ => fallback

@[reducible] def lookup_4_6_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38861
  | 5 => 8812
  | _ => fallback

@[reducible] def lookup_4_6_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 54754
  | 3 => 15908
  | 4 => 1110
  | _ => fallback

@[reducible] def lookup_4_6_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 44352
  | 2 => 4692
  | _ => fallback

@[reducible] def lookup_4_6_3_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 25036
  | _ => fallback

@[reducible] def lookup_4_6_3_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 44377
  | 3 => 9801
  | _ => fallback

@[reducible] def lookup_4_6_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 28683
  | 2 => 2468
  | _ => fallback

@[reducible] def lookup_4_6_4_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 44320
  | 7 => 10473
  | _ => fallback

@[reducible] def lookup_4_6_4_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 27226
  | _ => fallback

@[reducible] def lookup_4_6_4_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 42396
  | _ => fallback

@[reducible] def lookup_4_6_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54746
  | 6 => 19527
  | _ => fallback

@[reducible] def lookup_4_6_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41571
  | 5 => 4711
  | _ => fallback

@[reducible] def lookup_4_6_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28751
  | 4 => 2487
  | _ => fallback

@[reducible] def lookup_4_6_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40225
  | 6 => 9808
  | _ => fallback

@[reducible] def lookup_4_6_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55091
  | 4 => 17245
  | 5 => 1349
  | _ => fallback

@[reducible] def lookup_4_6_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 45469
  | 3 => 5358
  | _ => fallback

@[reducible] def lookup_4_6_4_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53260
  | 5 => 25829
  | _ => fallback

@[reducible] def lookup_4_6_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41543
  | 4 => 4757
  | _ => fallback

@[reducible] def lookup_4_6_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 20974
  | 3 => 1626
  | _ => fallback

@[reducible] def lookup_4_6_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 11566
  | _ => fallback

@[reducible] def lookup_4_6_4_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27272
  | _ => fallback

@[reducible] def lookup_4_6_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 43639
  | 2 => 10864
  | _ => fallback

@[reducible] def lookup_4_6_5_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 43539
  | _ => fallback

@[reducible] def lookup_4_6_5_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 28702
  | _ => fallback

@[reducible] def lookup_4_6_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 14697
  | _ => fallback

@[reducible] def lookup_4_6_5_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 26573
  | _ => fallback

@[reducible] def lookup_4_6_5_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45525
  | 5 => 10856
  | _ => fallback

@[reducible] def lookup_4_6_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30226
  | 4 => 2899
  | _ => fallback

@[reducible] def lookup_4_6_5_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28748
  | _ => fallback

@[reducible] def lookup_4_6_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 44730
  | 3 => 11977
  | _ => fallback

@[reducible] def lookup_4_6_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 28119
  | _ => fallback

@[reducible] def lookup_4_7_0_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 25028
  | _ => fallback

@[reducible] def lookup_4_7_0_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42151
  | _ => fallback

@[reducible] def lookup_4_7_0_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 26557
  | _ => fallback

@[reducible] def lookup_4_7_1_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 26566
  | _ => fallback

@[reducible] def lookup_4_7_1_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43274
  | 6 => 13444
  | _ => fallback

@[reducible] def lookup_4_7_1_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28672
  | _ => fallback

@[reducible] def lookup_4_7_1_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51534
  | 5 => 27089
  | _ => fallback

@[reducible] def lookup_4_7_1_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44437
  | 4 => 9860
  | _ => fallback

@[reducible] def lookup_4_7_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 28112
  | _ => fallback

@[reducible] def lookup_4_7_1_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43399
  | _ => fallback

@[reducible] def lookup_4_7_1_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28627
  | _ => fallback

@[reducible] def lookup_4_7_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 14685
  | _ => fallback

@[reducible] def lookup_4_7_2_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 43400
  | _ => fallback

@[reducible] def lookup_4_7_2_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 28104
  | _ => fallback

@[reducible] def lookup_4_7_2_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52197
  | 6 => 28611
  | _ => fallback

@[reducible] def lookup_4_7_2_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45574
  | 5 => 10914
  | _ => fallback

@[reducible] def lookup_4_7_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 29653
  | _ => fallback

@[reducible] def lookup_4_7_2_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44467
  | 6 => 14679
  | _ => fallback

@[reducible] def lookup_4_7_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52785
  | 4 => 19604
  | 5 => 2432
  | _ => fallback

@[reducible] def lookup_4_7_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 44595
  | 3 => 12038
  | _ => fallback

@[reducible] def lookup_4_7_2_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 26565
  | _ => fallback

@[reducible] def lookup_4_7_2_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45552
  | 4 => 10865
  | _ => fallback

@[reducible] def lookup_4_7_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 30148
  | 3 => 2857
  | _ => fallback

@[reducible] def lookup_4_7_2_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28103
  | _ => fallback

@[reducible] def lookup_4_7_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 15967
  | _ => fallback

@[reducible] def lookup_4_7_3_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 44594
  | _ => fallback

@[reducible] def lookup_4_7_3_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 30167
  | _ => fallback

@[reducible] def lookup_4_7_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 15975
  | _ => fallback

@[reducible] def lookup_4_7_3_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 28111
  | _ => fallback

@[reducible] def lookup_4_7_3_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46612
  | 5 => 11978
  | _ => fallback

@[reducible] def lookup_4_7_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31674
  | 4 => 3336
  | _ => fallback

@[reducible] def lookup_4_7_3_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30213
  | _ => fallback

@[reducible] def lookup_4_7_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 45728
  | 3 => 13157
  | _ => fallback

@[reducible] def lookup_4_7_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 29660
  | _ => fallback

@[reducible] def lookup_4_7_4_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 29652
  | _ => fallback

@[reducible] def lookup_4_7_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 17305
  | _ => fallback

@[reducible] def lookup_4_7_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31193
  | _ => fallback

@[reducible] def lookup_5_1_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 36833
  | _ => fallback

@[reducible] def lookup_5_1_5_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49121
  | 5 => 19009
  | _ => fallback

@[reducible] def lookup_5_1_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48225
  | _ => fallback

@[reducible] def lookup_5_1_5_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37966
  | _ => fallback

@[reducible] def lookup_5_1_5_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 20451
  | _ => fallback

@[reducible] def lookup_5_1_5_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49136
  | 4 => 18771
  | _ => fallback

@[reducible] def lookup_5_1_5_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 38260
  | _ => fallback

@[reducible] def lookup_5_1_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 49145
  | _ => fallback

@[reducible] def lookup_5_1_6_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39361
  | _ => fallback

@[reducible] def lookup_5_1_6_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 21922
  | _ => fallback

@[reducible] def lookup_5_1_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 38261
  | _ => fallback

@[reducible] def lookup_5_1_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52896
  | 5 => 22582
  | _ => fallback

@[reducible] def lookup_5_1_6_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40708
  | 4 => 11122
  | _ => fallback

@[reducible] def lookup_5_1_6_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 39349
  | _ => fallback

@[reducible] def lookup_5_1_6_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 50001
  | 3 => 24025
  | _ => fallback

@[reducible] def lookup_5_1_6_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 39646
  | _ => fallback

@[reducible] def lookup_5_1_7_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49994
  | 6 => 20202
  | _ => fallback

@[reducible] def lookup_5_1_7_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 39647
  | _ => fallback

@[reducible] def lookup_5_1_7_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40698
  | _ => fallback

@[reducible] def lookup_5_1_7_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50787
  | 4 => 25534
  | _ => fallback

@[reducible] def lookup_5_1_7_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49980
  | 5 => 20452
  | _ => fallback

@[reducible] def lookup_5_1_7_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42001
  | 4 => 12246
  | _ => fallback

@[reducible] def lookup_5_1_7_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 21662
  | _ => fallback

@[reducible] def lookup_5_1_7_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 21921
  | _ => fallback

@[reducible] def lookup_5_1_8_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40988
  | _ => fallback

@[reducible] def lookup_5_1_8_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23420
  | _ => fallback

@[reducible] def lookup_5_2_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 38117
  | _ => fallback

@[reducible] def lookup_5_2_3_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49922
  | 5 => 20445
  | _ => fallback

@[reducible] def lookup_5_2_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49103
  | _ => fallback

@[reducible] def lookup_5_2_3_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 39268
  | _ => fallback

@[reducible] def lookup_5_2_3_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 21915
  | _ => fallback

@[reducible] def lookup_5_2_3_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49937
  | 4 => 20196
  | _ => fallback

@[reducible] def lookup_5_2_3_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 39504
  | _ => fallback

@[reducible] def lookup_5_2_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 39498
  | _ => fallback

@[reducible] def lookup_5_2_4_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50703
  | 6 => 21909
  | _ => fallback

@[reducible] def lookup_5_2_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 52279
  | 7 => 21994
  | _ => fallback

@[reducible] def lookup_5_2_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56264
  | 5 => 33025
  | 6 => 6800
  | _ => fallback

@[reducible] def lookup_5_2_4_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51431
  | 4 => 21367
  | _ => fallback

@[reducible] def lookup_5_2_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56136
  | 6 => 39305
  | _ => fallback

@[reducible] def lookup_5_2_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50863
  | 5 => 13009
  | _ => fallback

@[reducible] def lookup_5_2_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34521
  | 4 => 6181
  | _ => fallback

@[reducible] def lookup_5_2_4_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 23407
  | _ => fallback

@[reducible] def lookup_5_2_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49955
  | _ => fallback

@[reducible] def lookup_5_2_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56279
  | 4 => 32997
  | 5 => 6772
  | _ => fallback

@[reducible] def lookup_5_2_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 52878
  | 3 => 14196
  | _ => fallback

@[reducible] def lookup_5_2_4_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 40839
  | 2 => 7649
  | _ => fallback

@[reducible] def lookup_5_2_4_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50718
  | 4 => 21651
  | _ => fallback

@[reducible] def lookup_5_2_4_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 40643
  | 3 => 7594
  | _ => fallback

@[reducible] def lookup_5_2_4_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 23494
  | _ => fallback

@[reducible] def lookup_5_2_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 49964
  | _ => fallback

@[reducible] def lookup_5_2_5_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 40624
  | _ => fallback

@[reducible] def lookup_5_2_5_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 23414
  | _ => fallback

@[reducible] def lookup_5_2_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 56286
  | 7 => 40659
  | _ => fallback

@[reducible] def lookup_5_2_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51581
  | 6 => 14230
  | _ => fallback

@[reducible] def lookup_5_2_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35995
  | 5 => 6981
  | _ => fallback

@[reducible] def lookup_5_2_5_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24926
  | _ => fallback

@[reducible] def lookup_5_2_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 52879
  | 7 => 23495
  | _ => fallback

@[reducible] def lookup_5_2_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56756
  | 5 => 33668
  | 6 => 7047
  | _ => fallback

@[reducible] def lookup_5_2_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52237
  | 4 => 11068
  | 5 => 1193
  | _ => fallback

@[reducible] def lookup_5_2_5_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 41934
  | 3 => 7846
  | _ => fallback

@[reducible] def lookup_5_2_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 39505
  | _ => fallback

@[reducible] def lookup_5_2_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51584
  | 5 => 14218
  | _ => fallback

@[reducible] def lookup_5_2_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 56412
  | 3 => 35142
  | 4 => 2586
  | _ => fallback

@[reducible] def lookup_5_2_5_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 50761
  | 2 => 15503
  | 3 => 1424
  | _ => fallback

@[reducible] def lookup_5_2_5_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40612
  | _ => fallback

@[reducible] def lookup_5_2_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 53422
  | 3 => 15459
  | _ => fallback

@[reducible] def lookup_5_2_5_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 41965
  | 2 => 7919
  | _ => fallback

@[reducible] def lookup_5_2_5_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 40845
  | _ => fallback

@[reducible] def lookup_5_2_5_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 25013
  | _ => fallback

@[reducible] def lookup_5_2_6_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 50738
  | 7 => 21657
  | _ => fallback

@[reducible] def lookup_5_2_6_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40846
  | _ => fallback

@[reducible] def lookup_5_2_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 50754
  | _ => fallback

@[reducible] def lookup_5_2_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56407
  | 6 => 34493
  | 7 => 7621
  | _ => fallback

@[reducible] def lookup_5_2_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53423
  | 5 => 15472
  | _ => fallback

@[reducible] def lookup_5_2_6_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42137
  | 4 => 8564
  | _ => fallback

@[reducible] def lookup_5_2_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 40840
  | _ => fallback

@[reducible] def lookup_5_2_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52244
  | 6 => 15493
  | _ => fallback

@[reducible] def lookup_5_2_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56511
  | 4 => 36605
  | 5 => 3024
  | _ => fallback

@[reducible] def lookup_5_2_6_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 51473
  | 3 => 16792
  | 4 => 1710
  | _ => fallback

@[reducible] def lookup_5_2_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56393
  | 5 => 34522
  | 6 => 7650
  | _ => fallback

@[reducible] def lookup_5_2_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52840
  | 4 => 12189
  | 5 => 1443
  | _ => fallback

@[reducible] def lookup_5_2_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 35965
  | 3 => 3513
  | _ => fallback

@[reducible] def lookup_5_2_6_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 23145
  | _ => fallback

@[reducible] def lookup_5_2_6_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50724
  | 5 => 21916
  | _ => fallback

@[reducible] def lookup_5_2_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 35994
  | 4 => 6979
  | _ => fallback

@[reducible] def lookup_5_2_6_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 51487
  | 2 => 16813
  | 3 => 1703
  | _ => fallback

@[reducible] def lookup_5_2_6_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 8534
  | _ => fallback

@[reducible] def lookup_5_2_6_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 23413
  | _ => fallback

@[reducible] def lookup_5_2_6_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 42136
  | 2 => 8563
  | _ => fallback

@[reducible] def lookup_5_2_7_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 51456
  | 7 => 23140
  | _ => fallback

@[reducible] def lookup_5_2_7_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41952
  | 6 => 8508
  | _ => fallback

@[reducible] def lookup_5_2_7_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 25014
  | _ => fallback

@[reducible] def lookup_5_2_7_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 41924
  | _ => fallback

@[reducible] def lookup_5_2_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53912
  | 5 => 16780
  | _ => fallback

@[reducible] def lookup_5_2_7_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43208
  | 4 => 8853
  | _ => fallback

@[reducible] def lookup_5_2_7_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51442
  | 6 => 23408
  | _ => fallback

@[reducible] def lookup_5_2_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37438
  | 5 => 7844
  | _ => fallback

@[reducible] def lookup_5_2_7_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 52134
  | 3 => 18148
  | 4 => 2026
  | _ => fallback

@[reducible] def lookup_5_2_7_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 9478
  | _ => fallback

@[reducible] def lookup_5_2_7_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52112
  | 4 => 22852
  | _ => fallback

@[reducible] def lookup_5_2_7_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 43183
  | 3 => 8767
  | _ => fallback

@[reducible] def lookup_5_2_7_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 24648
  | _ => fallback

@[reducible] def lookup_5_2_7_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 24925
  | _ => fallback

@[reducible] def lookup_5_2_8_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42143
  | _ => fallback

@[reducible] def lookup_5_2_8_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26549
  | _ => fallback

@[reducible] def lookup_5_2_8_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 24932
  | _ => fallback

@[reducible] def lookup_5_2_8_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43383
  | 4 => 9535
  | _ => fallback

@[reducible] def lookup_5_2_8_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 26461
  | _ => fallback

@[reducible] def lookup_5_3_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 50002
  | _ => fallback

@[reducible] def lookup_5_3_2_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40710
  | _ => fallback

@[reducible] def lookup_5_3_2_5_8 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23422
  | _ => fallback

@[reducible] def lookup_5_3_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 39648
  | _ => fallback

@[reducible] def lookup_5_3_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53442
  | 5 => 24084
  | _ => fallback

@[reducible] def lookup_5_3_2_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42012
  | 4 => 12249
  | _ => fallback

@[reducible] def lookup_5_3_2_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40692
  | _ => fallback

@[reducible] def lookup_5_3_2_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 50795
  | 3 => 25539
  | _ => fallback

@[reducible] def lookup_5_3_2_8_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 40989
  | _ => fallback

@[reducible] def lookup_5_3_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 50762
  | _ => fallback

@[reducible] def lookup_5_3_3_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 41936
  | _ => fallback

@[reducible] def lookup_5_3_3_3_8 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 24934
  | _ => fallback

@[reducible] def lookup_5_3_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 56413
  | 7 => 41967
  | _ => fallback

@[reducible] def lookup_5_3_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52241
  | 6 => 15505
  | _ => fallback

@[reducible] def lookup_5_3_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37440
  | 5 => 7847
  | _ => fallback

@[reducible] def lookup_5_3_3_4_8 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 26463
  | _ => fallback

@[reducible] def lookup_5_3_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 53424
  | 7 => 25015
  | _ => fallback

@[reducible] def lookup_5_3_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56791
  | 5 => 35153
  | 6 => 7922
  | _ => fallback

@[reducible] def lookup_5_3_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52837
  | 4 => 12192
  | 5 => 1448
  | _ => fallback

@[reducible] def lookup_5_3_3_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 43194
  | 3 => 8774
  | _ => fallback

@[reducible] def lookup_5_3_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 40847
  | _ => fallback

@[reducible] def lookup_5_3_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52248
  | 5 => 15487
  | _ => fallback

@[reducible] def lookup_5_3_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 56517
  | 3 => 36602
  | 4 => 3029
  | _ => fallback

@[reducible] def lookup_5_3_3_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 51495
  | 2 => 16824
  | 3 => 1715
  | _ => fallback

@[reducible] def lookup_5_3_3_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41918
  | _ => fallback

@[reducible] def lookup_5_3_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 53913
  | 3 => 16774
  | _ => fallback

@[reducible] def lookup_5_3_3_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 43222
  | 2 => 8855
  | _ => fallback

@[reducible] def lookup_5_3_3_8_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 42144
  | _ => fallback

@[reducible] def lookup_5_3_3_8_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 26550
  | _ => fallback

@[reducible] def lookup_5_3_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 8 => 40991
  | _ => fallback

@[reducible] def lookup_5_3_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 53933
  | 7 => 25603
  | _ => fallback

@[reducible] def lookup_5_3_4_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43263
  | 6 => 13434
  | _ => fallback

@[reducible] def lookup_5_3_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 53915
  | 8 => 26552
  | _ => fallback

@[reducible] def lookup_5_3_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56815
  | 6 => 36615
  | 7 => 8860
  | _ => fallback

@[reducible] def lookup_5_3_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53382
  | 5 => 13377
  | 6 => 1744
  | _ => fallback

@[reducible] def lookup_5_3_4_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44402
  | 4 => 9765
  | _ => fallback

@[reducible] def lookup_5_3_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 56518
  | 7 => 43224
  | _ => fallback

@[reducible] def lookup_5_3_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54474
  | 6 => 13396
  | _ => fallback

@[reducible] def lookup_5_3_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56833
  | 4 => 25339
  | 5 => 941
  | _ => fallback

@[reducible] def lookup_5_3_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 54371
  | 3 => 14616
  | 4 => 920
  | _ => fallback

@[reducible] def lookup_5_3_4_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 14675
  | _ => fallback

@[reducible] def lookup_5_3_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 50796
  | _ => fallback

@[reducible] def lookup_5_3_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56817
  | 5 => 36612
  | 6 => 8859
  | _ => fallback

@[reducible] def lookup_5_3_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54846
  | 4 => 2567
  | 5 => 750
  | _ => fallback

@[reducible] def lookup_5_3_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 38041
  | 3 => 1147
  | _ => fallback

@[reducible] def lookup_5_3_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 27138
  | 2 => 2081
  | _ => fallback

@[reducible] def lookup_5_3_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53932
  | 5 => 25602
  | _ => fallback

@[reducible] def lookup_5_3_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 56603
  | 3 => 38024
  | 4 => 3526
  | _ => fallback

@[reducible] def lookup_5_3_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 54353
  | 2 => 14637
  | 3 => 916
  | _ => fallback

@[reducible] def lookup_5_3_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 0 => 42289
  | 1 => 9858
  | _ => fallback

@[reducible] def lookup_5_3_4_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 51524
  | 3 => 27068
  | _ => fallback

@[reducible] def lookup_5_3_4_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 44425
  | 2 => 9851
  | _ => fallback

@[reducible] def lookup_5_3_4_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 0 => 28098
  | _ => fallback

@[reducible] def lookup_5_3_5_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 41996
  | _ => fallback

@[reducible] def lookup_5_3_5_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51525
  | 6 => 27069
  | _ => fallback

@[reducible] def lookup_5_3_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 8 => 42146
  | _ => fallback

@[reducible] def lookup_5_3_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 52852
  | 7 => 16808
  | _ => fallback

@[reducible] def lookup_5_3_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56604
  | 5 => 38030
  | 6 => 3527
  | _ => fallback

@[reducible] def lookup_5_3_5_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52170
  | 4 => 18191
  | 5 => 2049
  | _ => fallback

@[reducible] def lookup_5_3_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 51496
  | _ => fallback

@[reducible] def lookup_5_3_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56836
  | 6 => 38039
  | 7 => 9857
  | _ => fallback

@[reducible] def lookup_5_3_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55175
  | 5 => 3005
  | 6 => 926
  | _ => fallback

@[reducible] def lookup_5_3_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39418
  | 4 => 1391
  | _ => fallback

@[reducible] def lookup_5_3_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 28605
  | 3 => 2426
  | _ => fallback

@[reducible] def lookup_5_3_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52844
  | 6 => 16826
  | _ => fallback

@[reducible] def lookup_5_3_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56848
  | 4 => 26867
  | 5 => 1150
  | _ => fallback

@[reducible] def lookup_5_3_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 53399
  | 3 => 3497
  | 4 => 55
  | _ => fallback

@[reducible] def lookup_5_3_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 43246
  | 2 => 4080
  | _ => fallback

@[reducible] def lookup_5_3_5_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42014
  | _ => fallback

@[reducible] def lookup_5_3_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53385
  | 4 => 13376
  | 5 => 1743
  | _ => fallback

@[reducible] def lookup_5_3_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 39426
  | 3 => 1388
  | _ => fallback

@[reducible] def lookup_5_3_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 18174
  | 2 => 1131
  | _ => fallback

@[reducible] def lookup_5_3_5_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43262
  | 4 => 13433
  | _ => fallback

@[reducible] def lookup_5_3_5_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 52169
  | 2 => 18190
  | 3 => 2048
  | _ => fallback

@[reducible] def lookup_5_3_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 0 => 43394
  | 1 => 10917
  | _ => fallback

@[reducible] def lookup_5_3_6_0_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 42287
  | _ => fallback

@[reducible] def lookup_5_3_6_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 43178
  | _ => fallback

@[reducible] def lookup_5_3_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54351
  | 6 => 18143
  | _ => fallback

@[reducible] def lookup_5_3_6_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44426
  | 5 => 9852
  | _ => fallback

@[reducible] def lookup_5_3_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 54370
  | 7 => 27137
  | _ => fallback

@[reducible] def lookup_5_3_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56671
  | 5 => 39414
  | 6 => 4079
  | _ => fallback

@[reducible] def lookup_5_3_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54740
  | 4 => 15926
  | 5 => 1122
  | _ => fallback

@[reducible] def lookup_5_3_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 43533
  | 3 => 10912
  | _ => fallback

@[reducible] def lookup_5_3_6_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 43196
  | _ => fallback

@[reducible] def lookup_5_3_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53875
  | 5 => 14615
  | 6 => 2080
  | _ => fallback

@[reducible] def lookup_5_3_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40757
  | 4 => 1669
  | _ => fallback

@[reducible] def lookup_5_3_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 19553
  | 3 => 1363
  | _ => fallback

@[reducible] def lookup_5_3_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38848
  | 5 => 8775
  | _ => fallback

@[reducible] def lookup_5_3_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 54757
  | 3 => 15904
  | 4 => 1126
  | _ => fallback

@[reducible] def lookup_5_3_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 44385
  | 2 => 4685
  | _ => fallback

@[reducible] def lookup_5_3_6_5_0 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24942
  | _ => fallback

@[reducible] def lookup_5_3_6_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 44401
  | 3 => 9764
  | _ => fallback

@[reducible] def lookup_5_3_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 28676
  | 2 => 2461
  | _ => fallback

@[reducible] def lookup_5_3_7_0_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 43392
  | _ => fallback

@[reducible] def lookup_5_3_7_0_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 28096
  | _ => fallback

@[reducible] def lookup_5_3_7_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52194
  | 6 => 28604
  | _ => fallback

@[reducible] def lookup_5_3_7_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45569
  | 5 => 10911
  | _ => fallback

@[reducible] def lookup_5_3_7_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 29646
  | _ => fallback

@[reducible] def lookup_5_3_7_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44462
  | 6 => 14674
  | _ => fallback

@[reducible] def lookup_5_3_7_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52782
  | 4 => 19599
  | 5 => 2425
  | _ => fallback

@[reducible] def lookup_5_3_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 44588
  | 3 => 12036
  | _ => fallback

@[reducible] def lookup_5_3_7_3_0 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 26471
  | _ => fallback

@[reducible] def lookup_5_3_7_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45547
  | 4 => 10816
  | _ => fallback

@[reducible] def lookup_5_3_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 30141
  | 3 => 2850
  | _ => fallback

@[reducible] def lookup_5_3_7_4_0 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28009
  | _ => fallback

@[reducible] def lookup_5_3_7_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 15963
  | _ => fallback

@[reducible] def lookup_5_4_1_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50788
  | 6 => 21664
  | _ => fallback

@[reducible] def lookup_5_4_1_5_8 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40990
  | _ => fallback

@[reducible] def lookup_5_4_1_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42003
  | _ => fallback

@[reducible] def lookup_5_4_1_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51517
  | 4 => 27062
  | _ => fallback

@[reducible] def lookup_5_4_1_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50776
  | 5 => 21923
  | _ => fallback

@[reducible] def lookup_5_4_1_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43253
  | 4 => 13429
  | _ => fallback

@[reducible] def lookup_5_4_1_7_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 23152
  | _ => fallback

@[reducible] def lookup_5_4_1_8_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 23421
  | _ => fallback

@[reducible] def lookup_5_4_2_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 51474
  | 7 => 23147
  | _ => fallback

@[reducible] def lookup_5_4_2_3_8 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42145
  | _ => fallback

@[reducible] def lookup_5_4_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 51488
  | _ => fallback

@[reducible] def lookup_5_4_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56512
  | 6 => 35967
  | 7 => 8536
  | _ => fallback

@[reducible] def lookup_5_4_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53914
  | 5 => 16794
  | _ => fallback

@[reducible] def lookup_5_4_2_4_8 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43385
  | 4 => 9537
  | _ => fallback

@[reducible] def lookup_5_4_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 42138
  | _ => fallback

@[reducible] def lookup_5_4_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52848
  | 6 => 16815
  | _ => fallback

@[reducible] def lookup_5_4_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56597
  | 4 => 38033
  | 5 => 3520
  | _ => fallback

@[reducible] def lookup_5_4_2_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 52150
  | 3 => 18162
  | 4 => 2042
  | _ => fallback

@[reducible] def lookup_5_4_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56500
  | 5 => 35996
  | 6 => 8565
  | _ => fallback

@[reducible] def lookup_5_4_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53389
  | 4 => 13372
  | 5 => 1737
  | _ => fallback

@[reducible] def lookup_5_4_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 37409
  | 3 => 4063
  | _ => fallback

@[reducible] def lookup_5_4_2_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 24655
  | _ => fallback

@[reducible] def lookup_5_4_2_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51462
  | 5 => 23415
  | _ => fallback

@[reducible] def lookup_5_4_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37439
  | 4 => 7845
  | _ => fallback

@[reducible] def lookup_5_4_2_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 52162
  | 2 => 18181
  | 3 => 2034
  | _ => fallback

@[reducible] def lookup_5_4_2_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 9506
  | _ => fallback

@[reducible] def lookup_5_4_2_8_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24933
  | _ => fallback

@[reducible] def lookup_5_4_2_8_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 43384
  | 2 => 9536
  | _ => fallback

@[reducible] def lookup_5_4_3_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 43248
  | _ => fallback

@[reducible] def lookup_5_4_3_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52189
  | 6 => 28597
  | _ => fallback

@[reducible] def lookup_5_4_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 8 => 43386
  | _ => fallback

@[reducible] def lookup_5_4_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 53397
  | 7 => 18176
  | _ => fallback

@[reducible] def lookup_5_4_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56667
  | 5 => 39420
  | 6 => 4072
  | _ => fallback

@[reducible] def lookup_5_4_3_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52767
  | 4 => 19573
  | 5 => 2418
  | _ => fallback

@[reducible] def lookup_5_4_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 52163
  | _ => fallback

@[reducible] def lookup_5_4_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56851
  | 6 => 39427
  | 7 => 10918
  | _ => fallback

@[reducible] def lookup_5_4_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55462
  | 5 => 3499
  | 6 => 1133
  | _ => fallback

@[reducible] def lookup_5_4_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40762
  | 4 => 1675
  | _ => fallback

@[reducible] def lookup_5_4_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 30134
  | 3 => 2843
  | _ => fallback

@[reducible] def lookup_5_4_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53393
  | 6 => 18183
  | _ => fallback

@[reducible] def lookup_5_4_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56860
  | 4 => 28404
  | 5 => 1395
  | _ => fallback

@[reducible] def lookup_5_4_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 53888
  | 3 => 4046
  | 4 => 78
  | _ => fallback

@[reducible] def lookup_5_4_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 44447
  | 2 => 4678
  | _ => fallback

@[reducible] def lookup_5_4_3_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43255
  | _ => fallback

@[reducible] def lookup_5_4_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53879
  | 4 => 14609
  | 5 => 2072
  | _ => fallback

@[reducible] def lookup_5_4_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 40769
  | 3 => 1672
  | _ => fallback

@[reducible] def lookup_5_4_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 19584
  | 2 => 1374
  | _ => fallback

@[reducible] def lookup_5_4_3_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44453
  | 4 => 14668
  | _ => fallback

@[reducible] def lookup_5_4_3_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 52776
  | 2 => 19590
  | 3 => 2408
  | _ => fallback

@[reducible] def lookup_5_4_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 0 => 44581
  | 1 => 12042
  | _ => fallback

@[reducible] def lookup_5_4_4_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 51508
  | 8 => 23423
  | _ => fallback

@[reducible] def lookup_5_4_4_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 44454
  | 7 => 14669
  | _ => fallback

@[reducible] def lookup_5_4_4_1_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 24662
  | _ => fallback

@[reducible] def lookup_5_4_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 56588
  | 7 => 37441
  | 8 => 9538
  | _ => fallback

@[reducible] def lookup_5_4_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53883
  | 6 => 14610
  | 7 => 2073
  | _ => fallback

@[reducible] def lookup_5_4_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38816
  | 5 => 4668
  | _ => fallback

@[reducible] def lookup_5_4_4_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 26183
  | _ => fallback

@[reducible] def lookup_5_4_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 53886
  | 7 => 19586
  | _ => fallback

@[reducible] def lookup_5_4_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56867
  | 5 => 29945
  | 6 => 1678
  | _ => fallback

@[reducible] def lookup_5_4_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54322
  | 4 => 4649
  | 5 => 110
  | _ => fallback

@[reducible] def lookup_5_4_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 45588
  | 3 => 5331
  | _ => fallback

@[reducible] def lookup_5_4_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56598
  | 6 => 37411
  | 7 => 9508
  | _ => fallback

@[reducible] def lookup_5_4_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55712
  | 5 => 4048
  | 6 => 1376
  | _ => fallback

@[reducible] def lookup_5_4_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 56657
  | 3 => 31472
  | 4 => 14
  | 5 => 22
  | _ => fallback

@[reducible] def lookup_5_4_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 52179
  | 2 => 15899
  | 3 => 150
  | _ => fallback

@[reducible] def lookup_5_4_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 15958
  | _ => fallback

@[reducible] def lookup_5_4_4_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51518
  | 6 => 23154
  | _ => fallback

@[reducible] def lookup_5_4_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56666
  | 4 => 39422
  | 5 => 4071
  | _ => fallback

@[reducible] def lookup_5_4_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 54325
  | 3 => 4648
  | 4 => 108
  | _ => fallback

@[reducible] def lookup_5_4_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 38849
  | 2 => 2001
  | 3 => 32
  | _ => fallback

@[reducible] def lookup_5_4_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 0 => 24943
  | 1 => 2454
  | _ => fallback

@[reducible] def lookup_5_4_4_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52188
  | 4 => 28596
  | _ => fallback

@[reducible] def lookup_5_4_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 38815
  | 3 => 4667
  | _ => fallback

@[reducible] def lookup_5_4_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 21031
  | 2 => 1654
  | _ => fallback

@[reducible] def lookup_5_4_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 0 => 10574
  | _ => fallback

@[reducible] def lookup_5_4_4_7_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 24661
  | _ => fallback

@[reducible] def lookup_5_4_4_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 10540
  | _ => fallback

@[reducible] def lookup_5_4_5_0_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 24941
  | _ => fallback

@[reducible] def lookup_5_4_5_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 52141
  | 8 => 24935
  | _ => fallback

@[reducible] def lookup_5_4_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 38847
  | 7 => 8773
  | _ => fallback

@[reducible] def lookup_5_4_5_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52777
  | 5 => 19591
  | 6 => 2409
  | _ => fallback

@[reducible] def lookup_5_4_5_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 10541
  | _ => fallback

@[reducible] def lookup_5_4_5_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 44449
  | _ => fallback

@[reducible] def lookup_5_4_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54320
  | 6 => 15898
  | 7 => 2453
  | _ => fallback

@[reducible] def lookup_5_4_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42066
  | 5 => 1997
  | _ => fallback

@[reducible] def lookup_5_4_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 21032
  | 4 => 1655
  | _ => fallback

@[reducible] def lookup_5_4_5_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 52151
  | 7 => 24657
  | _ => fallback

@[reducible] def lookup_5_4_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56722
  | 5 => 40764
  | 6 => 4677
  | _ => fallback

@[reducible] def lookup_5_4_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54709
  | 4 => 5309
  | 5 => 148
  | _ => fallback

@[reducible] def lookup_5_4_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 40212
  | 3 => 2363
  | 4 => 47
  | _ => fallback

@[reducible] def lookup_5_4_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 26479
  | 2 => 2833
  | _ => fallback

@[reducible] def lookup_5_4_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54352
  | 5 => 18164
  | _ => fallback

@[reducible] def lookup_5_4_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42061
  | 4 => 1999
  | _ => fallback

@[reducible] def lookup_5_4_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 52757
  | 2 => 17234
  | 3 => 196
  | _ => fallback

@[reducible] def lookup_5_4_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 9763
  | _ => fallback

@[reducible] def lookup_5_4_5_5_0 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42288
  | _ => fallback

@[reducible] def lookup_5_4_5_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 52766
  | 3 => 19572
  | 4 => 2417
  | _ => fallback

@[reducible] def lookup_5_4_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 45587
  | 2 => 5341
  | _ => fallback

@[reducible] def lookup_5_4_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 0 => 26472
  | 1 => 2882
  | _ => fallback

@[reducible] def lookup_5_4_5_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 26182
  | _ => fallback

@[reducible] def lookup_5_4_6_0_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 26470
  | _ => fallback

@[reducible] def lookup_5_4_6_0_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44579
  | 6 => 10572
  | _ => fallback

@[reducible] def lookup_5_4_6_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 45594
  | 7 => 15957
  | _ => fallback

@[reducible] def lookup_5_4_6_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53334
  | 5 => 21038
  | 6 => 2832
  | _ => fallback

@[reducible] def lookup_5_4_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45714
  | 4 => 13225
  | _ => fallback

@[reducible] def lookup_5_4_6_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52799
  | 6 => 30133
  | _ => fallback

@[reducible] def lookup_5_4_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40178
  | 5 => 5330
  | _ => fallback

@[reducible] def lookup_5_4_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 22503
  | 4 => 1976
  | _ => fallback

@[reducible] def lookup_5_4_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 11671
  | _ => fallback

@[reducible] def lookup_5_4_6_3_0 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43393
  | _ => fallback

@[reducible] def lookup_5_4_6_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53325
  | 4 => 21021
  | 5 => 2842
  | _ => fallback

@[reducible] def lookup_5_4_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 46666
  | 3 => 6054
  | _ => fallback

@[reducible] def lookup_5_4_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 28017
  | 2 => 3307
  | _ => fallback

@[reducible] def lookup_5_4_6_4_0 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44580
  | 4 => 10573
  | _ => fallback

@[reducible] def lookup_5_4_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 31657
  | 3 => 3319
  | _ => fallback

@[reducible] def lookup_5_4_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 17294
  | _ => fallback

@[reducible] def lookup_5_4_7_1_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 26189
  | _ => fallback

@[reducible] def lookup_5_4_7_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 11637
  | _ => fallback

@[reducible] def lookup_5_4_7_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27721
  | _ => fallback

@[reducible] def lookup_5_5_0_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42286
  | _ => fallback

@[reducible] def lookup_5_5_0_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24940
  | _ => fallback

@[reducible] def lookup_5_5_1_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 52135
  | 7 => 24650
  | _ => fallback

@[reducible] def lookup_5_5_1_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43210
  | 6 => 9480
  | _ => fallback

@[reducible] def lookup_5_5_1_4_8 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26551
  | _ => fallback

@[reducible] def lookup_5_5_1_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 43185
  | _ => fallback

@[reducible] def lookup_5_5_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54350
  | 5 => 18150
  | _ => fallback

@[reducible] def lookup_5_5_1_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44414
  | 4 => 9849
  | _ => fallback

@[reducible] def lookup_5_5_1_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52123
  | 6 => 24927
  | _ => fallback

@[reducible] def lookup_5_5_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38846
  | 5 => 8772
  | _ => fallback

@[reducible] def lookup_5_5_1_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 52752
  | 3 => 19560
  | 4 => 2399
  | _ => fallback

@[reducible] def lookup_5_5_1_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 10513
  | _ => fallback

@[reducible] def lookup_5_5_1_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52733
  | 4 => 24359
  | _ => fallback

@[reducible] def lookup_5_5_1_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 44392
  | 3 => 9756
  | _ => fallback

@[reducible] def lookup_5_5_1_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 26176
  | _ => fallback

@[reducible] def lookup_5_5_1_8_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 26462
  | _ => fallback

@[reducible] def lookup_5_5_2_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 43532
  | _ => fallback

@[reducible] def lookup_5_5_2_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 44387
  | _ => fallback

@[reducible] def lookup_5_5_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54739
  | 6 => 19555
  | _ => fallback

@[reducible] def lookup_5_5_2_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45559
  | 5 => 10908
  | _ => fallback

@[reducible] def lookup_5_5_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 54758
  | 7 => 28677
  | _ => fallback

@[reducible] def lookup_5_5_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56725
  | 5 => 40759
  | 6 => 4686
  | _ => fallback

@[reducible] def lookup_5_5_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55084
  | 4 => 17264
  | 5 => 1365
  | _ => fallback

@[reducible] def lookup_5_5_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 44723
  | 3 => 12033
  | _ => fallback

@[reducible] def lookup_5_5_2_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 44394
  | _ => fallback

@[reducible] def lookup_5_5_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54316
  | 5 => 15905
  | 6 => 2462
  | _ => fallback

@[reducible] def lookup_5_5_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42057
  | 4 => 1994
  | _ => fallback

@[reducible] def lookup_5_5_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 21003
  | 3 => 1645
  | _ => fallback

@[reducible] def lookup_5_5_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40210
  | 5 => 9761
  | _ => fallback

@[reducible] def lookup_5_5_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 55101
  | 3 => 17240
  | 4 => 1369
  | _ => fallback

@[reducible] def lookup_5_5_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 45532
  | 2 => 5350
  | _ => fallback

@[reducible] def lookup_5_5_2_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26477
  | _ => fallback

@[reducible] def lookup_5_5_2_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 45538
  | 3 => 10807
  | _ => fallback

@[reducible] def lookup_5_5_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 30218
  | 2 => 2891
  | _ => fallback

@[reducible] def lookup_5_5_3_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 26478
  | _ => fallback

@[reducible] def lookup_5_5_3_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 52743
  | 8 => 26464
  | _ => fallback

@[reducible] def lookup_5_5_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 40211
  | 7 => 9762
  | _ => fallback

@[reducible] def lookup_5_5_3_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53314
  | 5 => 21010
  | 6 => 2822
  | _ => fallback

@[reducible] def lookup_5_5_3_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 11609
  | _ => fallback

@[reducible] def lookup_5_5_3_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 45534
  | _ => fallback

@[reducible] def lookup_5_5_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54707
  | 6 => 17235
  | 7 => 2883
  | _ => fallback

@[reducible] def lookup_5_5_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43304
  | 5 => 2361
  | _ => fallback

@[reducible] def lookup_5_5_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 22476
  | 4 => 1967
  | _ => fallback

@[reducible] def lookup_5_5_3_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 52753
  | 7 => 26178
  | _ => fallback

@[reducible] def lookup_5_5_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56765
  | 5 => 42059
  | 6 => 5342
  | _ => fallback

@[reducible] def lookup_5_5_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55053
  | 4 => 6031
  | 5 => 199
  | _ => fallback

@[reducible] def lookup_5_5_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 41529
  | 3 => 2776
  | 4 => 66
  | _ => fallback

@[reducible] def lookup_5_5_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 28024
  | 2 => 3296
  | _ => fallback

@[reducible] def lookup_5_5_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54738
  | 5 => 19562
  | _ => fallback

@[reducible] def lookup_5_5_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43303
  | 4 => 2359
  | _ => fallback

@[reducible] def lookup_5_5_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 53304
  | 2 => 18616
  | 3 => 258
  | _ => fallback

@[reducible] def lookup_5_5_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 10815
  | _ => fallback

@[reducible] def lookup_5_5_3_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43531
  | _ => fallback

@[reducible] def lookup_5_5_3_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 53313
  | 3 => 21009
  | 4 => 2821
  | _ => fallback

@[reducible] def lookup_5_5_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 46618
  | 2 => 6067
  | _ => fallback

@[reducible] def lookup_5_5_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 0 => 28010
  | 1 => 3365
  | _ => fallback

@[reducible] def lookup_5_5_3_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 27714
  | _ => fallback

@[reducible] def lookup_5_5_4_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 53297
  | 7 => 25884
  | _ => fallback

@[reducible] def lookup_5_5_4_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45539
  | 6 => 10808
  | _ => fallback

@[reducible] def lookup_5_5_4_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 27715
  | _ => fallback

@[reducible] def lookup_5_5_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 41528
  | 7 => 10814
  | _ => fallback

@[reducible] def lookup_5_5_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55401
  | 5 => 18623
  | 6 => 1650
  | _ => fallback

@[reducible] def lookup_5_5_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46619
  | 4 => 6077
  | _ => fallback

@[reducible] def lookup_5_5_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55083
  | 6 => 21005
  | _ => fallback

@[reducible] def lookup_5_5_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44498
  | 5 => 2774
  | _ => fallback

@[reducible] def lookup_5_5_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 53801
  | 3 => 20037
  | 4 => 335
  | _ => fallback

@[reducible] def lookup_5_5_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 11924
  | _ => fallback

@[reducible] def lookup_5_5_4_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44416
  | 6 => 10515
  | _ => fallback

@[reducible] def lookup_5_5_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55384
  | 4 => 18648
  | 5 => 1647
  | _ => fallback

@[reducible] def lookup_5_5_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 42800
  | 3 => 3239
  | 4 => 92
  | _ => fallback

@[reducible] def lookup_5_5_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 27421
  | 2 => 1971
  | _ => fallback

@[reducible] def lookup_5_5_4_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45558
  | 4 => 10907
  | _ => fallback

@[reducible] def lookup_5_5_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 22475
  | 3 => 1966
  | _ => fallback

@[reducible] def lookup_5_5_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 11931
  | _ => fallback

@[reducible] def lookup_5_5_4_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 11608
  | _ => fallback

@[reducible] def lookup_5_5_5_0_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 28008
  | _ => fallback

@[reducible] def lookup_5_5_5_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 28023
  | _ => fallback

@[reducible] def lookup_5_5_5_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46625
  | 6 => 11923
  | _ => fallback

@[reducible] def lookup_5_5_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31746
  | 5 => 3375
  | _ => fallback

@[reducible] def lookup_5_5_5_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 44722
  | _ => fallback

@[reducible] def lookup_5_5_5_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53816
  | 5 => 22482
  | 6 => 3295
  | _ => fallback

@[reducible] def lookup_5_5_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47640
  | 4 => 6858
  | _ => fallback

@[reducible] def lookup_5_5_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 29558
  | 3 => 3903
  | _ => fallback

@[reducible] def lookup_5_5_5_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46642
  | 5 => 12032
  | _ => fallback

@[reducible] def lookup_5_5_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 23973
  | 4 => 2330
  | _ => fallback

@[reducible] def lookup_5_5_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 13099
  | _ => fallback

@[reducible] def lookup_5_5_5_4_0 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28097
  | _ => fallback

@[reducible] def lookup_5_5_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 45852
  | 3 => 13215
  | _ => fallback

@[reducible] def lookup_5_5_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 29572
  | 2 => 3824
  | _ => fallback

@[reducible] def lookup_5_5_6_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29257
  | _ => fallback

@[reducible] def lookup_5_5_6_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 12767
  | _ => fallback

@[reducible] def lookup_5_6_0_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43391
  | _ => fallback

@[reducible] def lookup_5_6_0_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28095
  | _ => fallback

@[reducible] def lookup_5_6_0_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 26469
  | _ => fallback

@[reducible] def lookup_5_6_0_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44578
  | 4 => 10571
  | _ => fallback

@[reducible] def lookup_5_6_0_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28007
  | _ => fallback

@[reducible] def lookup_5_6_1_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 44587
  | _ => fallback

@[reducible] def lookup_5_6_1_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 29645
  | _ => fallback

@[reducible] def lookup_5_6_1_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52803
  | 6 => 30142
  | _ => fallback

@[reducible] def lookup_5_6_1_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46652
  | 5 => 12037
  | _ => fallback

@[reducible] def lookup_5_6_1_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31186
  | _ => fallback

@[reducible] def lookup_5_6_1_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45602
  | 6 => 15964
  | _ => fallback

@[reducible] def lookup_5_6_1_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53338
  | 4 => 21046
  | 5 => 2851
  | _ => fallback

@[reducible] def lookup_5_6_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 45721
  | 3 => 13219
  | _ => fallback

@[reducible] def lookup_5_6_1_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 28015
  | _ => fallback

@[reducible] def lookup_5_6_1_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46633
  | 4 => 11932
  | _ => fallback

@[reducible] def lookup_5_6_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 31666
  | 3 => 3328
  | _ => fallback

@[reducible] def lookup_5_6_1_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 29556
  | _ => fallback

@[reducible] def lookup_5_6_1_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 17300
  | _ => fallback

@[reducible] def lookup_5_6_2_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 28016
  | _ => fallback

@[reducible] def lookup_5_6_2_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45713
  | 6 => 11670
  | _ => fallback

@[reducible] def lookup_5_6_2_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 46673
  | 7 => 17295
  | _ => fallback

@[reducible] def lookup_5_6_2_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53834
  | 5 => 22510
  | 6 => 3308
  | _ => fallback

@[reducible] def lookup_5_6_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46786
  | 4 => 14458
  | _ => fallback

@[reducible] def lookup_5_6_2_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53353
  | 6 => 31658
  | _ => fallback

@[reducible] def lookup_5_6_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41495
  | 5 => 6055
  | _ => fallback

@[reducible] def lookup_5_6_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24000
  | 4 => 2339
  | _ => fallback

@[reducible] def lookup_5_6_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 12831
  | _ => fallback

@[reducible] def lookup_5_6_2_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44586
  | _ => fallback

@[reducible] def lookup_5_6_2_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53826
  | 4 => 22493
  | 5 => 3320
  | _ => fallback

@[reducible] def lookup_5_6_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 47682
  | 3 => 6844
  | _ => fallback

@[reducible] def lookup_5_6_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 29565
  | 2 => 3838
  | _ => fallback

@[reducible] def lookup_5_6_2_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45712
  | 4 => 11669
  | _ => fallback

@[reducible] def lookup_5_6_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 33168
  | 3 => 3852
  | _ => fallback

@[reducible] def lookup_5_6_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 18676
  | _ => fallback

@[reducible] def lookup_5_6_3_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 29557
  | _ => fallback

@[reducible] def lookup_5_6_3_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 29564
  | _ => fallback

@[reducible] def lookup_5_6_3_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47647
  | 6 => 13100
  | _ => fallback

@[reducible] def lookup_5_6_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33178
  | 5 => 3862
  | _ => fallback

@[reducible] def lookup_5_6_3_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 45720
  | _ => fallback

@[reducible] def lookup_5_6_3_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54266
  | 5 => 23980
  | 6 => 3825
  | _ => fallback

@[reducible] def lookup_5_6_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48601
  | 4 => 7696
  | _ => fallback

@[reducible] def lookup_5_6_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 31099
  | 3 => 4423
  | _ => fallback

@[reducible] def lookup_5_6_3_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47662
  | 5 => 13216
  | _ => fallback

@[reducible] def lookup_5_6_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25489
  | 4 => 2741
  | _ => fallback

@[reducible] def lookup_5_6_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 14330
  | _ => fallback

@[reducible] def lookup_5_6_3_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29644
  | _ => fallback

@[reducible] def lookup_5_6_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 46793
  | 3 => 14454
  | _ => fallback

@[reducible] def lookup_5_6_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 31106
  | 2 => 4407
  | _ => fallback

@[reducible] def lookup_5_6_4_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 31098
  | _ => fallback

@[reducible] def lookup_5_6_4_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 18683
  | _ => fallback

@[reducible] def lookup_5_6_4_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46785
  | 6 => 12830
  | _ => fallback

@[reducible] def lookup_5_6_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34659
  | 5 => 4439
  | _ => fallback

@[reducible] def lookup_5_6_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 20099
  | _ => fallback

@[reducible] def lookup_5_6_4_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 31185
  | _ => fallback

@[reducible] def lookup_5_6_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47795
  | 4 => 15744
  | _ => fallback

@[reducible] def lookup_5_6_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 32629
  | 3 => 5050
  | _ => fallback

@[reducible] def lookup_5_6_4_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 32714
  | _ => fallback

@[reducible] def lookup_5_6_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 14045
  | _ => fallback

@[reducible] def lookup_5_7_1_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 27728
  | _ => fallback

@[reducible] def lookup_5_7_1_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 12797
  | _ => fallback

@[reducible] def lookup_5_7_1_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 29264
  | _ => fallback

@[reducible] def lookup_5_7_2_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30795
  | _ => fallback

@[reducible] def lookup_5_7_2_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 13981
  | _ => fallback

@[reducible] def lookup_6_0_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39759
  | _ => fallback

@[reducible] def lookup_6_0_6_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23514
  | _ => fallback

@[reducible] def lookup_6_0_6_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40995
  | _ => fallback

@[reducible] def lookup_6_0_7_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42285
  | _ => fallback

@[reducible] def lookup_6_0_7_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24939
  | _ => fallback

@[reducible] def lookup_6_1_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51409
  | 6 => 23401
  | _ => fallback

@[reducible] def lookup_6_1_4_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38661
  | _ => fallback

@[reducible] def lookup_6_1_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40585
  | _ => fallback

@[reducible] def lookup_6_1_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52077
  | 4 => 22831
  | _ => fallback

@[reducible] def lookup_6_1_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51424
  | 5 => 23134
  | _ => fallback

@[reducible] def lookup_6_1_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41865
  | 4 => 8488
  | _ => fallback

@[reducible] def lookup_6_1_4_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 24919
  | _ => fallback

@[reducible] def lookup_6_1_4_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24625
  | _ => fallback

@[reducible] def lookup_6_1_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 41899
  | _ => fallback

@[reducible] def lookup_6_1_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52697
  | 5 => 24328
  | _ => fallback

@[reducible] def lookup_6_1_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53436
  | 6 => 24208
  | _ => fallback

@[reducible] def lookup_6_1_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37453
  | 5 => 7877
  | _ => fallback

@[reducible] def lookup_6_1_5_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25780
  | _ => fallback

@[reducible] def lookup_6_1_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41887
  | _ => fallback

@[reducible] def lookup_6_1_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53919
  | 4 => 16761
  | _ => fallback

@[reducible] def lookup_6_1_5_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 43160
  | 3 => 8806
  | _ => fallback

@[reducible] def lookup_6_1_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43116
  | 4 => 9446
  | _ => fallback

@[reducible] def lookup_6_1_5_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 25734
  | _ => fallback

@[reducible] def lookup_6_1_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 52106
  | 7 => 24643
  | _ => fallback

@[reducible] def lookup_6_1_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43129
  | 6 => 9459
  | _ => fallback

@[reducible] def lookup_6_1_6_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26455
  | _ => fallback

@[reducible] def lookup_6_1_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 43150
  | _ => fallback

@[reducible] def lookup_6_1_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54349
  | 5 => 18129
  | _ => fallback

@[reducible] def lookup_6_1_6_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44339
  | 4 => 9796
  | _ => fallback

@[reducible] def lookup_6_1_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52092
  | 6 => 24920
  | _ => fallback

@[reducible] def lookup_6_1_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38845
  | 5 => 8771
  | _ => fallback

@[reducible] def lookup_6_1_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 52726
  | 3 => 19539
  | 4 => 2388
  | _ => fallback

@[reducible] def lookup_6_1_6_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 10492
  | _ => fallback

@[reducible] def lookup_6_1_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52700
  | 4 => 24339
  | _ => fallback

@[reducible] def lookup_6_1_6_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 44360
  | 3 => 9755
  | _ => fallback

@[reducible] def lookup_6_1_6_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 26169
  | _ => fallback

@[reducible] def lookup_6_1_6_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 26454
  | _ => fallback

@[reducible] def lookup_6_1_7_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 26151
  | _ => fallback

@[reducible] def lookup_6_1_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44327
  | 6 => 10480
  | _ => fallback

@[reducible] def lookup_6_1_7_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 27275
  | _ => fallback

@[reducible] def lookup_6_1_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53264
  | 5 => 25854
  | _ => fallback

@[reducible] def lookup_6_1_7_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45477
  | 4 => 10802
  | _ => fallback

@[reducible] def lookup_6_1_7_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 27687
  | _ => fallback

@[reducible] def lookup_6_1_7_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40035
  | _ => fallback

@[reducible] def lookup_6_1_7_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27320
  | _ => fallback

@[reducible] def lookup_6_1_7_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 11574
  | _ => fallback

@[reducible] def lookup_6_1_8_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 27999
  | _ => fallback

@[reducible] def lookup_6_2_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41099
  | _ => fallback

@[reducible] def lookup_6_2_2_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 25035
  | _ => fallback

@[reducible] def lookup_6_2_2_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42293
  | _ => fallback

@[reducible] def lookup_6_2_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 43162
  | _ => fallback

@[reducible] def lookup_6_2_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53261
  | 5 => 25830
  | _ => fallback

@[reducible] def lookup_6_2_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53927
  | 6 => 25687
  | _ => fallback

@[reducible] def lookup_6_2_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38860
  | 5 => 8811
  | _ => fallback

@[reducible] def lookup_6_2_3_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27273
  | _ => fallback

@[reducible] def lookup_6_2_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43144
  | _ => fallback

@[reducible] def lookup_6_2_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54357
  | 4 => 18123
  | _ => fallback

@[reducible] def lookup_6_2_3_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 44371
  | 3 => 9800
  | _ => fallback

@[reducible] def lookup_6_2_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44321
  | 4 => 10474
  | _ => fallback

@[reducible] def lookup_6_2_3_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 27227
  | _ => fallback

@[reducible] def lookup_6_2_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 42395
  | _ => fallback

@[reducible] def lookup_6_2_4_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 26572
  | _ => fallback

@[reducible] def lookup_6_2_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 54365
  | 7 => 27208
  | _ => fallback

@[reducible] def lookup_6_2_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40224
  | 6 => 9807
  | _ => fallback

@[reducible] def lookup_6_2_4_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28749
  | _ => fallback

@[reducible] def lookup_6_2_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56613
  | 6 => 40256
  | 7 => 13454
  | _ => fallback

@[reducible] def lookup_6_2_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53872
  | 5 => 14627
  | 6 => 2104
  | _ => fallback

@[reducible] def lookup_6_2_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41542
  | 4 => 4758
  | _ => fallback

@[reducible] def lookup_6_2_4_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 28118
  | _ => fallback

@[reducible] def lookup_6_2_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54364
  | 6 => 27161
  | _ => fallback

@[reducible] def lookup_6_2_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56676
  | 4 => 39408
  | 5 => 4103
  | _ => fallback

@[reducible] def lookup_6_2_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 54753
  | 3 => 15917
  | 4 => 1116
  | _ => fallback

@[reducible] def lookup_6_2_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 43638
  | 2 => 10863
  | _ => fallback

@[reducible] def lookup_6_2_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42394
  | _ => fallback

@[reducible] def lookup_6_2_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54744
  | 4 => 19528
  | _ => fallback

@[reducible] def lookup_6_2_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 41572
  | 3 => 4712
  | _ => fallback

@[reducible] def lookup_6_2_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 28752
  | 2 => 2488
  | _ => fallback

@[reducible] def lookup_6_2_4_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43537
  | _ => fallback

@[reducible] def lookup_6_2_4_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 28703
  | _ => fallback

@[reducible] def lookup_6_2_4_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 14698
  | _ => fallback

@[reducible] def lookup_6_2_5_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 43538
  | _ => fallback

@[reducible] def lookup_6_2_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 44355
  | _ => fallback

@[reducible] def lookup_6_2_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54745
  | 6 => 19534
  | _ => fallback

@[reducible] def lookup_6_2_5_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45520
  | 5 => 10855
  | _ => fallback

@[reducible] def lookup_6_2_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 54752
  | 7 => 28684
  | _ => fallback

@[reducible] def lookup_6_2_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56727
  | 5 => 40752
  | 6 => 4693
  | _ => fallback

@[reducible] def lookup_6_2_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55090
  | 4 => 17255
  | 5 => 1358
  | _ => fallback

@[reducible] def lookup_6_2_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 44729
  | 3 => 11976
  | _ => fallback

@[reducible] def lookup_6_2_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 44373
  | _ => fallback

@[reducible] def lookup_6_2_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54312
  | 5 => 15909
  | 6 => 2469
  | _ => fallback

@[reducible] def lookup_6_2_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42050
  | 4 => 1989
  | _ => fallback

@[reducible] def lookup_6_2_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 20982
  | 3 => 1638
  | _ => fallback

@[reducible] def lookup_6_2_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40223
  | 5 => 9806
  | _ => fallback

@[reducible] def lookup_6_2_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 55097
  | 3 => 17246
  | 4 => 1352
  | _ => fallback

@[reducible] def lookup_6_2_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 45503
  | 2 => 5359
  | _ => fallback

@[reducible] def lookup_6_2_5_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26571
  | _ => fallback

@[reducible] def lookup_6_2_5_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 45519
  | 3 => 10854
  | _ => fallback

@[reducible] def lookup_6_2_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 30227
  | 2 => 2900
  | _ => fallback

@[reducible] def lookup_6_2_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 45472
  | 7 => 11569
  | _ => fallback

@[reducible] def lookup_6_2_6_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 28773
  | _ => fallback

@[reducible] def lookup_6_2_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 43637
  | _ => fallback

@[reducible] def lookup_6_2_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55089
  | 6 => 20977
  | _ => fallback

@[reducible] def lookup_6_2_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42841
  | 5 => 5380
  | _ => fallback

@[reducible] def lookup_6_2_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30296
  | 4 => 2921
  | _ => fallback

@[reducible] def lookup_6_2_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41541
  | 6 => 10862
  | _ => fallback

@[reducible] def lookup_6_2_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55390
  | 4 => 18629
  | 5 => 1630
  | _ => fallback

@[reducible] def lookup_6_2_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 46561
  | 3 => 6087
  | _ => fallback

@[reducible] def lookup_6_2_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53770
  | 5 => 27369
  | _ => fallback

@[reducible] def lookup_6_2_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42813
  | 4 => 5425
  | _ => fallback

@[reducible] def lookup_6_2_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 22449
  | 3 => 1947
  | _ => fallback

@[reducible] def lookup_6_2_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 12726
  | _ => fallback

@[reducible] def lookup_6_2_6_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28818
  | _ => fallback

@[reducible] def lookup_6_2_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 44825
  | 2 => 11984
  | _ => fallback

@[reducible] def lookup_6_2_7_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 44728
  | _ => fallback

@[reducible] def lookup_6_2_7_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 30248
  | _ => fallback

@[reducible] def lookup_6_2_7_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 15989
  | _ => fallback

@[reducible] def lookup_6_2_7_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 28117
  | _ => fallback

@[reducible] def lookup_6_2_7_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46607
  | 5 => 11975
  | _ => fallback

@[reducible] def lookup_6_2_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31756
  | 4 => 3385
  | _ => fallback

@[reducible] def lookup_6_2_7_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30293
  | _ => fallback

@[reducible] def lookup_6_2_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 45858
  | 3 => 13155
  | _ => fallback

@[reducible] def lookup_6_2_7_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 29666
  | _ => fallback

@[reducible] def lookup_6_3_1_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43530
  | _ => fallback

@[reducible] def lookup_6_3_1_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26476
  | _ => fallback

@[reducible] def lookup_6_3_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 52727
  | 7 => 26171
  | _ => fallback

@[reducible] def lookup_6_3_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44341
  | 6 => 10494
  | _ => fallback

@[reducible] def lookup_6_3_2_4_8 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28001
  | _ => fallback

@[reducible] def lookup_6_3_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 44362
  | _ => fallback

@[reducible] def lookup_6_3_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54737
  | 5 => 19541
  | _ => fallback

@[reducible] def lookup_6_3_2_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45491
  | 4 => 10850
  | _ => fallback

@[reducible] def lookup_6_3_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52715
  | 6 => 26456
  | _ => fallback

@[reducible] def lookup_6_3_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40209
  | 5 => 9760
  | _ => fallback

@[reducible] def lookup_6_3_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 53291
  | 3 => 20989
  | 4 => 2809
  | _ => fallback

@[reducible] def lookup_6_3_2_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 11588
  | _ => fallback

@[reducible] def lookup_6_3_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53268
  | 4 => 25866
  | _ => fallback

@[reducible] def lookup_6_3_2_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 45510
  | 3 => 10806
  | _ => fallback

@[reducible] def lookup_6_3_2_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 27708
  | _ => fallback

@[reducible] def lookup_6_3_2_8_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 28000
  | _ => fallback

@[reducible] def lookup_6_3_3_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 44721
  | _ => fallback

@[reducible] def lookup_6_3_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 45505
  | _ => fallback

@[reducible] def lookup_6_3_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55082
  | 6 => 20984
  | _ => fallback

@[reducible] def lookup_6_3_3_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46581
  | 5 => 11970
  | _ => fallback

@[reducible] def lookup_6_3_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 55098
  | 7 => 30219
  | _ => fallback

@[reducible] def lookup_6_3_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56768
  | 5 => 42052
  | 6 => 5351
  | _ => fallback

@[reducible] def lookup_6_3_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55383
  | 4 => 18639
  | 5 => 1640
  | _ => fallback

@[reducible] def lookup_6_3_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 45851
  | 3 => 13149
  | _ => fallback

@[reducible] def lookup_6_3_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 45512
  | _ => fallback

@[reducible] def lookup_6_3_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54703
  | 5 => 17241
  | 6 => 2892
  | _ => fallback

@[reducible] def lookup_6_3_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43298
  | 4 => 2355
  | _ => fallback

@[reducible] def lookup_6_3_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 22456
  | 3 => 1960
  | _ => fallback

@[reducible] def lookup_6_3_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41526
  | 5 => 10812
  | _ => fallback

@[reducible] def lookup_6_3_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 55398
  | 3 => 18624
  | 4 => 1633
  | _ => fallback

@[reducible] def lookup_6_3_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 46592
  | 2 => 6078
  | _ => fallback

@[reducible] def lookup_6_3_3_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28021
  | _ => fallback

@[reducible] def lookup_6_3_3_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 46598
  | 3 => 11921
  | _ => fallback

@[reducible] def lookup_6_3_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 31747
  | 2 => 3376
  | _ => fallback

@[reducible] def lookup_6_3_4_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 28022
  | _ => fallback

@[reducible] def lookup_6_3_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 53282
  | 8 => 28002
  | _ => fallback

@[reducible] def lookup_6_3_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 41527
  | 7 => 10813
  | _ => fallback

@[reducible] def lookup_6_3_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53798
  | 5 => 22463
  | 6 => 3282
  | _ => fallback

@[reducible] def lookup_6_3_4_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 12747
  | _ => fallback

@[reducible] def lookup_6_3_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 46594
  | _ => fallback

@[reducible] def lookup_6_3_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55051
  | 6 => 18617
  | 7 => 3366
  | _ => fallback

@[reducible] def lookup_6_3_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44494
  | 5 => 2771
  | _ => fallback

@[reducible] def lookup_6_3_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 23955
  | 4 => 2324
  | _ => fallback

@[reducible] def lookup_6_3_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 53292
  | 7 => 27710
  | _ => fallback

@[reducible] def lookup_6_3_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56799
  | 5 => 43300
  | 6 => 6068
  | _ => fallback

@[reducible] def lookup_6_3_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55354
  | 4 => 6817
  | 5 => 262
  | _ => fallback

@[reducible] def lookup_6_3_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 42799
  | 3 => 3236
  | 4 => 95
  | _ => fallback

@[reducible] def lookup_6_3_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 29571
  | 2 => 3810
  | _ => fallback

@[reducible] def lookup_6_3_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55081
  | 5 => 20991
  | _ => fallback

@[reducible] def lookup_6_3_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44493
  | 4 => 2769
  | _ => fallback

@[reducible] def lookup_6_3_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 53788
  | 2 => 20038
  | 3 => 338
  | _ => fallback

@[reducible] def lookup_6_3_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 11930
  | _ => fallback

@[reducible] def lookup_6_3_4_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44720
  | _ => fallback

@[reducible] def lookup_6_3_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 53797
  | 3 => 22462
  | 4 => 3281
  | _ => fallback

@[reducible] def lookup_6_3_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 47616
  | 2 => 6859
  | _ => fallback

@[reducible] def lookup_6_3_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 0 => 29551
  | 1 => 3904
  | _ => fallback

@[reducible] def lookup_6_3_4_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 29250
  | _ => fallback

@[reducible] def lookup_6_3_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 53778
  | 7 => 27406
  | _ => fallback

@[reducible] def lookup_6_3_5_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46599
  | 6 => 11922
  | _ => fallback

@[reducible] def lookup_6_3_5_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29251
  | _ => fallback

@[reducible] def lookup_6_3_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 42798
  | 7 => 11929
  | _ => fallback

@[reducible] def lookup_6_3_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55660
  | 5 => 20046
  | 6 => 1955
  | _ => fallback

@[reducible] def lookup_6_3_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47617
  | 4 => 6871
  | _ => fallback

@[reducible] def lookup_6_3_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55382
  | 6 => 22458
  | _ => fallback

@[reducible] def lookup_6_3_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45628
  | 5 => 3234
  | _ => fallback

@[reducible] def lookup_6_3_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 54232
  | 3 => 21494
  | 4 => 433
  | _ => fallback

@[reducible] def lookup_6_3_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 13098
  | _ => fallback

@[reducible] def lookup_6_3_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45493
  | 6 => 11590
  | _ => fallback

@[reducible] def lookup_6_3_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55645
  | 4 => 20064
  | 5 => 1962
  | _ => fallback

@[reducible] def lookup_6_3_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 44017
  | 3 => 3753
  | 4 => 129
  | _ => fallback

@[reducible] def lookup_6_3_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 28951
  | 2 => 2318
  | _ => fallback

@[reducible] def lookup_6_3_5_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46580
  | 4 => 11969
  | _ => fallback

@[reducible] def lookup_6_3_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 23954
  | 3 => 2323
  | _ => fallback

@[reducible] def lookup_6_3_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 13106
  | _ => fallback

@[reducible] def lookup_6_3_5_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 12746
  | _ => fallback

@[reducible] def lookup_6_3_6_0_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 29549
  | _ => fallback

@[reducible] def lookup_6_3_6_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 29570
  | _ => fallback

@[reducible] def lookup_6_3_6_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47623
  | 6 => 13097
  | _ => fallback

@[reducible] def lookup_6_3_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33264
  | 5 => 3916
  | _ => fallback

@[reducible] def lookup_6_3_6_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 45850
  | _ => fallback

@[reducible] def lookup_6_3_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54250
  | 5 => 23961
  | 6 => 3809
  | _ => fallback

@[reducible] def lookup_6_3_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48579
  | 4 => 7713
  | _ => fallback

@[reducible] def lookup_6_3_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 31092
  | 3 => 4497
  | _ => fallback

@[reducible] def lookup_6_3_6_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47606
  | 5 => 13148
  | _ => fallback

@[reducible] def lookup_6_3_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25470
  | 4 => 2734
  | _ => fallback

@[reducible] def lookup_6_3_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 14328
  | _ => fallback

@[reducible] def lookup_6_3_6_4_0 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29550
  | _ => fallback

@[reducible] def lookup_6_3_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 46919
  | 3 => 14384
  | _ => fallback

@[reducible] def lookup_6_3_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 31112
  | 2 => 4389
  | _ => fallback

@[reducible] def lookup_6_3_7_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30788
  | _ => fallback

@[reducible] def lookup_6_3_7_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 13959
  | _ => fallback

@[reducible] def lookup_6_4_1_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 27689
  | _ => fallback

@[reducible] def lookup_6_4_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45479
  | 6 => 11576
  | _ => fallback

@[reducible] def lookup_6_4_1_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28821
  | _ => fallback

@[reducible] def lookup_6_4_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53774
  | 5 => 27394
  | _ => fallback

@[reducible] def lookup_6_4_1_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46568
  | 4 => 11917
  | _ => fallback

@[reducible] def lookup_6_4_1_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 29230
  | _ => fallback

@[reducible] def lookup_6_4_1_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41364
  | _ => fallback

@[reducible] def lookup_6_4_1_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28868
  | _ => fallback

@[reducible] def lookup_6_4_1_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 12733
  | _ => fallback

@[reducible] def lookup_6_4_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 46563
  | 7 => 12728
  | _ => fallback

@[reducible] def lookup_6_4_2_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 30319
  | _ => fallback

@[reducible] def lookup_6_4_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 44826
  | _ => fallback

@[reducible] def lookup_6_4_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55391
  | 6 => 22451
  | _ => fallback

@[reducible] def lookup_6_4_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44058
  | 5 => 6110
  | _ => fallback

@[reducible] def lookup_6_4_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31829
  | 4 => 3408
  | _ => fallback

@[reducible] def lookup_6_4_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42814
  | 6 => 11985
  | _ => fallback

@[reducible] def lookup_6_4_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55653
  | 4 => 20053
  | 5 => 1952
  | _ => fallback

@[reducible] def lookup_6_4_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 47588
  | 3 => 6882
  | _ => fallback

@[reducible] def lookup_6_4_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54226
  | 5 => 28918
  | _ => fallback

@[reducible] def lookup_6_4_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44032
  | 4 => 6157
  | _ => fallback

@[reducible] def lookup_6_4_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 23948
  | 3 => 2310
  | _ => fallback

@[reducible] def lookup_6_4_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 13939
  | _ => fallback

@[reducible] def lookup_6_4_2_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30366
  | _ => fallback

@[reducible] def lookup_6_4_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 45951
  | 2 => 13165
  | _ => fallback

@[reducible] def lookup_6_4_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 54230
  | 7 => 28942
  | _ => fallback

@[reducible] def lookup_6_4_3_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47595
  | 6 => 13092
  | _ => fallback

@[reducible] def lookup_6_4_3_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30768
  | _ => fallback

@[reducible] def lookup_6_4_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 44018
  | 7 => 13107
  | _ => fallback

@[reducible] def lookup_6_4_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55878
  | 5 => 21504
  | 6 => 2316
  | _ => fallback

@[reducible] def lookup_6_4_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48552
  | 4 => 7727
  | _ => fallback

@[reducible] def lookup_6_4_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55646
  | 6 => 23950
  | _ => fallback

@[reducible] def lookup_6_4_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46702
  | 5 => 3754
  | _ => fallback

@[reducible] def lookup_6_4_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 54632
  | 3 => 22976
  | 4 => 551
  | _ => fallback

@[reducible] def lookup_6_4_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 14322
  | _ => fallback

@[reducible] def lookup_6_4_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46570
  | 6 => 12735
  | _ => fallback

@[reducible] def lookup_6_4_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55871
  | 4 => 21512
  | 5 => 2314
  | _ => fallback

@[reducible] def lookup_6_4_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 45179
  | 3 => 4326
  | 4 => 174
  | _ => fallback

@[reducible] def lookup_6_4_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 30485
  | 2 => 2727
  | _ => fallback

@[reducible] def lookup_6_4_3_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47594
  | 4 => 13091
  | _ => fallback

@[reducible] def lookup_6_4_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 25463
  | 3 => 2720
  | _ => fallback

@[reducible] def lookup_6_4_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 14338
  | _ => fallback

@[reducible] def lookup_6_4_3_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 13945
  | _ => fallback

@[reducible] def lookup_6_4_4_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 42646
  | _ => fallback

@[reducible] def lookup_6_4_4_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 30415
  | _ => fallback

@[reducible] def lookup_6_4_4_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 13946
  | _ => fallback

@[reducible] def lookup_6_4_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 54630
  | 7 => 30464
  | _ => fallback

@[reducible] def lookup_6_4_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45193
  | 6 => 6953
  | _ => fallback

@[reducible] def lookup_6_4_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 25464
  | 5 => 2722
  | _ => fallback

@[reducible] def lookup_6_4_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 15209
  | _ => fallback

@[reducible] def lookup_6_4_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 47590
  | 7 => 13941
  | _ => fallback

@[reducible] def lookup_6_4_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56064
  | 5 => 22988
  | 6 => 2725
  | _ => fallback

@[reducible] def lookup_6_4_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46279
  | 4 => 4957
  | 5 => 227
  | _ => fallback

@[reducible] def lookup_6_4_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 31948
  | 3 => 3183
  | _ => fallback

@[reducible] def lookup_6_4_4_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 29232
  | _ => fallback

@[reducible] def lookup_6_4_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45217
  | 5 => 6907
  | _ => fallback

@[reducible] def lookup_6_4_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 54988
  | 3 => 24482
  | 4 => 688
  | _ => fallback

@[reducible] def lookup_6_4_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 43874
  | 2 => 7811
  | 3 => 295
  | _ => fallback

@[reducible] def lookup_6_4_4_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30369
  | _ => fallback

@[reducible] def lookup_6_4_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 48551
  | 3 => 7739
  | _ => fallback

@[reducible] def lookup_6_4_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 31998
  | 2 => 3186
  | _ => fallback

@[reducible] def lookup_6_4_4_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 30767
  | _ => fallback

@[reducible] def lookup_6_4_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 15208
  | _ => fallback

@[reducible] def lookup_6_4_5_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 31900
  | _ => fallback

@[reducible] def lookup_6_4_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47015
  | 5 => 14402
  | _ => fallback

@[reducible] def lookup_6_4_5_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48558
  | 6 => 14321
  | _ => fallback

@[reducible] def lookup_6_4_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26995
  | 5 => 3181
  | _ => fallback

@[reducible] def lookup_6_4_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 15622
  | _ => fallback

@[reducible] def lookup_6_4_5_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 31854
  | _ => fallback

@[reducible] def lookup_6_4_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49452
  | 4 => 8647
  | _ => fallback

@[reducible] def lookup_6_4_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 33420
  | 3 => 3695
  | _ => fallback

@[reducible] def lookup_6_4_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33348
  | 4 => 3952
  | _ => fallback

@[reducible] def lookup_6_4_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 15604
  | _ => fallback

@[reducible] def lookup_6_4_6_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 15215
  | _ => fallback

@[reducible] def lookup_6_4_6_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32294
  | _ => fallback

@[reducible] def lookup_6_4_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 16524
  | _ => fallback

@[reducible] def lookup_6_5_0_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29548
  | _ => fallback

@[reducible] def lookup_6_5_1_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 45859
  | _ => fallback

@[reducible] def lookup_6_5_1_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 31779
  | _ => fallback

@[reducible] def lookup_6_5_1_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 17330
  | _ => fallback

@[reducible] def lookup_6_5_1_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 29667
  | _ => fallback

@[reducible] def lookup_6_5_1_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47631
  | 5 => 13156
  | _ => fallback

@[reducible] def lookup_6_5_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33275
  | 4 => 3927
  | _ => fallback

@[reducible] def lookup_6_5_1_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31826
  | _ => fallback

@[reducible] def lookup_6_5_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 46927
  | 3 => 14392
  | _ => fallback

@[reducible] def lookup_6_5_1_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 31207
  | _ => fallback

@[reducible] def lookup_6_5_2_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 31091
  | _ => fallback

@[reducible] def lookup_6_5_2_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 31113
  | _ => fallback

@[reducible] def lookup_6_5_2_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48586
  | 6 => 14329
  | _ => fallback

@[reducible] def lookup_6_5_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34759
  | 5 => 4511
  | _ => fallback

@[reducible] def lookup_6_5_2_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 46920
  | _ => fallback

@[reducible] def lookup_6_5_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54650
  | 5 => 25477
  | 6 => 4390
  | _ => fallback

@[reducible] def lookup_6_5_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49479
  | 4 => 8631
  | _ => fallback

@[reducible] def lookup_6_5_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 32622
  | 3 => 5149
  | _ => fallback

@[reducible] def lookup_6_5_2_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48569
  | 5 => 14385
  | _ => fallback

@[reducible] def lookup_6_5_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27002
  | 4 => 3195
  | _ => fallback

@[reducible] def lookup_6_5_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 15612
  | _ => fallback

@[reducible] def lookup_6_5_2_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31090
  | _ => fallback

@[reducible] def lookup_6_5_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 47925
  | 3 => 15673
  | _ => fallback

@[reducible] def lookup_6_5_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 32643
  | 2 => 5029
  | _ => fallback

@[reducible] def lookup_6_5_3_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 33346
  | _ => fallback

@[reducible] def lookup_6_5_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47932
  | 5 => 15681
  | _ => fallback

@[reducible] def lookup_6_5_3_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49459
  | 6 => 15605
  | _ => fallback

@[reducible] def lookup_6_5_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28535
  | 5 => 3698
  | _ => fallback

@[reducible] def lookup_6_5_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 16943
  | _ => fallback

@[reducible] def lookup_6_5_3_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 33300
  | _ => fallback

@[reducible] def lookup_6_5_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50291
  | 4 => 9608
  | _ => fallback

@[reducible] def lookup_6_5_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 34843
  | 3 => 4266
  | _ => fallback

@[reducible] def lookup_6_5_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34771
  | 4 => 4523
  | _ => fallback

@[reducible] def lookup_6_5_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 16935
  | _ => fallback

@[reducible] def lookup_6_5_4_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 32735
  | _ => fallback

@[reducible] def lookup_6_5_4_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 32621
  | _ => fallback

@[reducible] def lookup_6_5_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48870
  | 5 => 17009
  | _ => fallback

@[reducible] def lookup_6_5_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34155
  | 4 => 5728
  | _ => fallback

@[reducible] def lookup_6_5_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36234
  | 5 => 5165
  | _ => fallback

@[reducible] def lookup_6_5_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 18312
  | _ => fallback

@[reducible] def lookup_6_5_4_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 18716
  | _ => fallback

@[reducible] def lookup_6_5_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 34134
  | 3 => 5863
  | _ => fallback

@[reducible] def lookup_6_6_1_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32315
  | _ => fallback

@[reducible] def lookup_6_6_1_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 15229
  | _ => fallback

@[reducible] def lookup_6_6_2_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 16531
  | _ => fallback

@[reducible] def lookup_6_6_2_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33804
  | _ => fallback

@[reducible] def lookup_6_6_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 17888
  | _ => fallback

@[reducible] def lookup_7_0_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 25027
  | _ => fallback

@[reducible] def lookup_7_0_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42150
  | _ => fallback

@[reducible] def lookup_7_0_5_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 26556
  | _ => fallback

@[reducible] def lookup_7_0_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43390
  | _ => fallback

@[reducible] def lookup_7_0_6_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28094
  | _ => fallback

@[reducible] def lookup_7_0_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 26468
  | _ => fallback

@[reducible] def lookup_7_0_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44577
  | 4 => 10570
  | _ => fallback

@[reducible] def lookup_7_0_6_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28006
  | _ => fallback

@[reducible] def lookup_7_0_7_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29547
  | _ => fallback

@[reducible] def lookup_7_1_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 26564
  | _ => fallback

@[reducible] def lookup_7_1_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43398
  | _ => fallback

@[reducible] def lookup_7_1_3_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28102
  | _ => fallback

@[reducible] def lookup_7_1_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 28110
  | _ => fallback

@[reducible] def lookup_7_1_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44473
  | 6 => 14686
  | _ => fallback

@[reducible] def lookup_7_1_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30214
  | _ => fallback

@[reducible] def lookup_7_1_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52203
  | 5 => 28628
  | _ => fallback

@[reducible] def lookup_7_1_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45580
  | 4 => 10919
  | _ => fallback

@[reducible] def lookup_7_1_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 29659
  | _ => fallback

@[reducible] def lookup_7_1_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44592
  | _ => fallback

@[reducible] def lookup_7_1_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30168
  | _ => fallback

@[reducible] def lookup_7_1_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 15976
  | _ => fallback

@[reducible] def lookup_7_1_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 44593
  | _ => fallback

@[reducible] def lookup_7_1_5_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 29651
  | _ => fallback

@[reducible] def lookup_7_1_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52806
  | 6 => 30149
  | _ => fallback

@[reducible] def lookup_7_1_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46656
  | 5 => 12039
  | _ => fallback

@[reducible] def lookup_7_1_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31192
  | _ => fallback

@[reducible] def lookup_7_1_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45606
  | 6 => 15968
  | _ => fallback

@[reducible] def lookup_7_1_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53341
  | 4 => 21050
  | 5 => 2858
  | _ => fallback

@[reducible] def lookup_7_1_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 45727
  | 3 => 13221
  | _ => fallback

@[reducible] def lookup_7_1_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 28109
  | _ => fallback

@[reducible] def lookup_7_1_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46637
  | 4 => 11986
  | _ => fallback

@[reducible] def lookup_7_1_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 31675
  | 3 => 3337
  | _ => fallback

@[reducible] def lookup_7_1_5_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 29650
  | _ => fallback

@[reducible] def lookup_7_1_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 17306
  | _ => fallback

@[reducible] def lookup_7_1_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 45726
  | _ => fallback

@[reducible] def lookup_7_1_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 31696
  | _ => fallback

@[reducible] def lookup_7_1_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 17315
  | _ => fallback

@[reducible] def lookup_7_1_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 29658
  | _ => fallback

@[reducible] def lookup_7_1_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47635
  | 5 => 13158
  | _ => fallback

@[reducible] def lookup_7_1_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33188
  | 4 => 3872
  | _ => fallback

@[reducible] def lookup_7_1_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31741
  | _ => fallback

@[reducible] def lookup_7_1_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 46799
  | 3 => 14394
  | _ => fallback

@[reducible] def lookup_7_1_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 31199
  | _ => fallback

@[reducible] def lookup_7_1_7_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 31191
  | _ => fallback

@[reducible] def lookup_7_1_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 18689
  | _ => fallback

@[reducible] def lookup_7_1_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 32720
  | _ => fallback

@[reducible] def lookup_7_2_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44585
  | _ => fallback

@[reducible] def lookup_7_2_2_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29643
  | _ => fallback

@[reducible] def lookup_7_2_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 28014
  | _ => fallback

@[reducible] def lookup_7_2_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45711
  | 4 => 11668
  | _ => fallback

@[reducible] def lookup_7_2_2_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 29555
  | _ => fallback

@[reducible] def lookup_7_2_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 45719
  | _ => fallback

@[reducible] def lookup_7_2_3_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 31184
  | _ => fallback

@[reducible] def lookup_7_2_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53357
  | 6 => 31667
  | _ => fallback

@[reducible] def lookup_7_2_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47672
  | 5 => 13220
  | _ => fallback

@[reducible] def lookup_7_2_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 32713
  | _ => fallback

@[reducible] def lookup_7_2_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46680
  | 6 => 17301
  | _ => fallback

@[reducible] def lookup_7_2_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53838
  | 4 => 22517
  | 5 => 3329
  | _ => fallback

@[reducible] def lookup_7_2_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 46792
  | 3 => 14459
  | _ => fallback

@[reducible] def lookup_7_2_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 29562
  | _ => fallback

@[reducible] def lookup_7_2_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47654
  | 4 => 13108
  | _ => fallback

@[reducible] def lookup_7_2_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 33179
  | 3 => 3863
  | _ => fallback

@[reducible] def lookup_7_2_3_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31096
  | _ => fallback

@[reducible] def lookup_7_2_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 18684
  | _ => fallback

@[reducible] def lookup_7_2_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 29563
  | _ => fallback

@[reducible] def lookup_7_2_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46784
  | 6 => 12829
  | _ => fallback

@[reducible] def lookup_7_2_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 47689
  | 7 => 18677
  | _ => fallback

@[reducible] def lookup_7_2_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54282
  | 5 => 24007
  | 6 => 3839
  | _ => fallback

@[reducible] def lookup_7_2_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47794
  | 4 => 15750
  | _ => fallback

@[reducible] def lookup_7_2_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53851
  | 6 => 33169
  | _ => fallback

@[reducible] def lookup_7_2_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42766
  | 5 => 6845
  | _ => fallback

@[reducible] def lookup_7_2_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25516
  | 4 => 2750
  | _ => fallback

@[reducible] def lookup_7_2_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 14044
  | _ => fallback

@[reducible] def lookup_7_2_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45718
  | _ => fallback

@[reducible] def lookup_7_2_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54275
  | 4 => 23991
  | 5 => 3853
  | _ => fallback

@[reducible] def lookup_7_2_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 48637
  | 3 => 7697
  | _ => fallback

@[reducible] def lookup_7_2_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 31105
  | 2 => 4424
  | _ => fallback

@[reducible] def lookup_7_2_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46783
  | 4 => 12828
  | _ => fallback

@[reducible] def lookup_7_2_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 34660
  | 3 => 4440
  | _ => fallback

@[reducible] def lookup_7_2_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 20100
  | _ => fallback

@[reducible] def lookup_7_2_5_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 31097
  | _ => fallback

@[reducible] def lookup_7_2_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 31104
  | _ => fallback

@[reducible] def lookup_7_2_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48608
  | 6 => 14331
  | _ => fallback

@[reducible] def lookup_7_2_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34672
  | 5 => 4452
  | _ => fallback

@[reducible] def lookup_7_2_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 46791
  | _ => fallback

@[reducible] def lookup_7_2_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54665
  | 5 => 25496
  | 6 => 4408
  | _ => fallback

@[reducible] def lookup_7_2_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49499
  | 4 => 8612
  | _ => fallback

@[reducible] def lookup_7_2_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 32628
  | 3 => 5069
  | _ => fallback

@[reducible] def lookup_7_2_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48621
  | 5 => 14455
  | _ => fallback

@[reducible] def lookup_7_2_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27022
  | 4 => 3202
  | _ => fallback

@[reducible] def lookup_7_2_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 15614
  | _ => fallback

@[reducible] def lookup_7_2_5_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31183
  | _ => fallback

@[reducible] def lookup_7_2_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 47801
  | 3 => 15745
  | _ => fallback

@[reducible] def lookup_7_2_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 32635
  | 2 => 5051
  | _ => fallback

@[reducible] def lookup_7_2_6_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 32627
  | _ => fallback

@[reducible] def lookup_7_2_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 20108
  | _ => fallback

@[reducible] def lookup_7_2_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47793
  | 6 => 14043
  | _ => fallback

@[reducible] def lookup_7_2_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36129
  | 5 => 5087
  | _ => fallback

@[reducible] def lookup_7_2_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 21554
  | _ => fallback

@[reducible] def lookup_7_2_6_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 32712
  | _ => fallback

@[reducible] def lookup_7_2_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48743
  | 4 => 17083
  | _ => fallback

@[reducible] def lookup_7_2_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 34140
  | 3 => 5753
  | _ => fallback

@[reducible] def lookup_7_2_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34223
  | _ => fallback

@[reducible] def lookup_7_2_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 15314
  | _ => fallback

@[reducible] def lookup_7_3_1_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31089
  | _ => fallback

@[reducible] def lookup_7_3_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 46800
  | _ => fallback

@[reducible] def lookup_7_3_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 33211
  | _ => fallback

@[reducible] def lookup_7_3_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 18700
  | _ => fallback

@[reducible] def lookup_7_3_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 31200
  | _ => fallback

@[reducible] def lookup_7_3_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48593
  | 5 => 14393
  | _ => fallback

@[reducible] def lookup_7_3_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34683
  | 4 => 4463
  | _ => fallback

@[reducible] def lookup_7_3_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33258
  | _ => fallback

@[reducible] def lookup_7_3_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 47809
  | 3 => 15682
  | _ => fallback

@[reducible] def lookup_7_3_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 32728
  | _ => fallback

@[reducible] def lookup_7_3_3_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 32620
  | _ => fallback

@[reducible] def lookup_7_3_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 32636
  | _ => fallback

@[reducible] def lookup_7_3_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49486
  | 6 => 15613
  | _ => fallback

@[reducible] def lookup_7_3_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36143
  | 5 => 5101
  | _ => fallback

@[reducible] def lookup_7_3_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 47802
  | _ => fallback

@[reducible] def lookup_7_3_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55007
  | 5 => 27009
  | 6 => 5030
  | _ => fallback

@[reducible] def lookup_7_3_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50318
  | 4 => 9586
  | _ => fallback

@[reducible] def lookup_7_3_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 34133
  | 3 => 5774
  | _ => fallback

@[reducible] def lookup_7_3_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49470
  | 5 => 15674
  | _ => fallback

@[reducible] def lookup_7_3_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28542
  | 4 => 3712
  | _ => fallback

@[reducible] def lookup_7_3_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 16944
  | _ => fallback

@[reducible] def lookup_7_3_3_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32619
  | _ => fallback

@[reducible] def lookup_7_3_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 48751
  | 3 => 17010
  | _ => fallback

@[reducible] def lookup_7_3_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 34148
  | 2 => 5729
  | _ => fallback

@[reducible] def lookup_7_3_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 34754
  | _ => fallback

@[reducible] def lookup_7_3_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48758
  | 5 => 17019
  | _ => fallback

@[reducible] def lookup_7_3_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50298
  | 6 => 16936
  | _ => fallback

@[reducible] def lookup_7_3_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30076
  | 5 => 4270
  | _ => fallback

@[reducible] def lookup_7_3_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 18322
  | _ => fallback

@[reducible] def lookup_7_3_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34708
  | _ => fallback

@[reducible] def lookup_7_3_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51066
  | 4 => 10625
  | _ => fallback

@[reducible] def lookup_7_3_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 36227
  | 3 => 4895
  | _ => fallback

@[reducible] def lookup_7_3_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36155
  | 4 => 5113
  | _ => fallback

@[reducible] def lookup_7_3_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 18313
  | _ => fallback

@[reducible] def lookup_7_3_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34238
  | _ => fallback

@[reducible] def lookup_7_3_5_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 34132
  | _ => fallback

@[reducible] def lookup_7_3_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49637
  | 5 => 18391
  | _ => fallback

@[reducible] def lookup_7_3_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 35637
  | 4 => 6494
  | _ => fallback

@[reducible] def lookup_7_3_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37582
  | 5 => 5810
  | _ => fallback

@[reducible] def lookup_7_3_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 19733
  | _ => fallback

@[reducible] def lookup_7_3_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20127
  | _ => fallback

@[reducible] def lookup_7_3_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 35622
  | 3 => 6545
  | _ => fallback

@[reducible] def lookup_7_4_1_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 32721
  | _ => fallback

@[reducible] def lookup_7_4_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20115
  | _ => fallback

@[reducible] def lookup_7_4_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34231
  | _ => fallback

@[reducible] def lookup_7_4_2_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 34141
  | _ => fallback

@[reducible] def lookup_7_4_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 21564
  | _ => fallback

@[reducible] def lookup_7_4_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48744
  | 6 => 15315
  | _ => fallback

@[reducible] def lookup_7_4_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37566
  | 5 => 5794
  | _ => fallback

@[reducible] def lookup_7_4_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 23036
  | _ => fallback

@[reducible] def lookup_7_4_2_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34224
  | _ => fallback

@[reducible] def lookup_7_4_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49630
  | 4 => 18467
  | _ => fallback

@[reducible] def lookup_7_4_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 35630
  | 3 => 6521
  | _ => fallback

@[reducible] def lookup_7_4_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 35711
  | _ => fallback

@[reducible] def lookup_7_4_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 16630
  | _ => fallback

@[reducible] def lookup_7_4_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 35718
  | _ => fallback

@[reducible] def lookup_7_4_3_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 35623
  | _ => fallback

@[reducible] def lookup_7_4_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50453
  | 5 => 19818
  | _ => fallback

@[reducible] def lookup_7_4_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37091
  | 4 => 7322
  | _ => fallback

@[reducible] def lookup_7_4_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38969
  | 5 => 6567
  | _ => fallback

@[reducible] def lookup_7_4_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 21191
  | _ => fallback

@[reducible] def lookup_7_4_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 21572
  | _ => fallback

@[reducible] def lookup_7_4_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 37084
  | 3 => 7353
  | _ => fallback

@[reducible] def lookup_7_4_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37170
  | _ => fallback

@[reducible] def lookup_7_4_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 17993
  | _ => fallback

@[reducible] def lookup_7_4_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 23048
  | _ => fallback

@[reducible] def lookup_7_4_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38509
  | 4 => 8217
  | _ => fallback

@[reducible] def lookup_7_4_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24541
  | _ => fallback

@[reducible] def lookup_8_1_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 29271
  | _ => fallback

@[reducible] def lookup_8_1_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 14011
  | _ => fallback

@[reducible] def lookup_8_1_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30802
  | _ => fallback

@[reducible] def lookup_8_1_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32322
  | _ => fallback

@[reducible] def lookup_8_1_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 15252
  | _ => fallback

@[reducible] def lookup_8_2_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33825
  | _ => fallback

@[reducible] def lookup_8_2_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 16546
  | _ => fallback

@[reducible] def lookup_8_2_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 17895
  | _ => fallback

@[reducible] def lookup_8_2_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35292
  | _ => fallback

@[reducible] def lookup_8_2_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 19295
  | _ => fallback

@[reducible] def lookup_2_4_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_4_5_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_4_5_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_4_6_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_4_6_4_3 c0 fallback
  | 4 => lookup_2_4_6_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_2_5_3_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_5_3_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_2_5_4_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_5_4_4_4 c0 fallback
  | 5 => lookup_2_5_4_4_5 c0 fallback
  | 6 => lookup_2_5_4_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_5_4_5_4 c0 fallback
  | 5 => lookup_2_5_4_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_5_4_6_3 c0 fallback
  | 4 => lookup_2_5_4_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_5_5_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_5_5_3_4 c0 fallback
  | 5 => lookup_2_5_5_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_5_5_4_3 c0 fallback
  | 4 => lookup_2_5_5_4_4 c0 fallback
  | 5 => lookup_2_5_5_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_5_5_5_2 c0 fallback
  | 3 => lookup_2_5_5_5_3 c0 fallback
  | 4 => lookup_2_5_5_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_5_6_2_3 c0 fallback
  | 4 => lookup_2_5_6_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_5_6_3_2 c0 fallback
  | 3 => lookup_2_5_6_3_3 c0 fallback
  | 4 => lookup_2_5_6_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_5_6_4_2 c0 fallback
  | 3 => lookup_2_5_6_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_2_6_2_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_6_2_6_5 c0 fallback
  | 6 => lookup_2_6_2_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_2_6_3_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_6_3_4_5 c0 fallback
  | 6 => lookup_2_6_3_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_6_3_5_4 c0 fallback
  | 5 => lookup_2_6_3_5_5 c0 fallback
  | 6 => lookup_2_6_3_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_6_3_6_3 c0 fallback
  | 4 => lookup_2_6_3_6_4 c0 fallback
  | 5 => lookup_2_6_3_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_6_4_2_5 c0 fallback
  | 6 => lookup_2_6_4_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_6_4_3_4 c0 fallback
  | 5 => lookup_2_6_4_3_5 c0 fallback
  | 6 => lookup_2_6_4_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_6_4_4_3 c0 fallback
  | 4 => lookup_2_6_4_4_4 c0 fallback
  | 5 => lookup_2_6_4_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_6_4_5_2 c0 fallback
  | 3 => lookup_2_6_4_5_3 c0 fallback
  | 4 => lookup_2_6_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_6_4_6_2 c0 fallback
  | 3 => lookup_2_6_4_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_6_5_2_3 c0 fallback
  | 4 => lookup_2_6_5_2_4 c0 fallback
  | 5 => lookup_2_6_5_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_6_5_3_2 c0 fallback
  | 3 => lookup_2_6_5_3_3 c0 fallback
  | 4 => lookup_2_6_5_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_6_5_4_2 c0 fallback
  | 3 => lookup_2_6_5_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_6_5_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_6_6_2_2 c0 fallback
  | 3 => lookup_2_6_6_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_6_6_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_7_2_4_5 c0 fallback
  | 6 => lookup_2_7_2_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_7_2_5_4 c0 fallback
  | 5 => lookup_2_7_2_5_5 c0 fallback
  | 6 => lookup_2_7_2_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_7_2_6_4 c0 fallback
  | 5 => lookup_2_7_2_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_7_3_3_4 c0 fallback
  | 5 => lookup_2_7_3_3_5 c0 fallback
  | 6 => lookup_2_7_3_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_7_3_4_3 c0 fallback
  | 4 => lookup_2_7_3_4_4 c0 fallback
  | 5 => lookup_2_7_3_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_7_3_5_3 c0 fallback
  | 4 => lookup_2_7_3_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_7_3_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_7_4_2_4 c0 fallback
  | 5 => lookup_2_7_4_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_7_4_3_3 c0 fallback
  | 4 => lookup_2_7_4_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_7_4_4_2 c0 fallback
  | 3 => lookup_2_7_4_4_3 c0 fallback
  | 4 => lookup_2_7_4_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_7_4_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_7_5_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_7_5_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_8_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_8_2_4_4 c0 fallback
  | 5 => lookup_2_8_2_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_8_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_8_2_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_8_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_8_3_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_8_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_8_3_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_3_4_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_3_4_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_3_5_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_3_5_4_4 c0 fallback
  | 5 => lookup_3_3_5_4_5 c0 fallback
  | 6 => lookup_3_3_5_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_3_5_5_4 c0 fallback
  | 5 => lookup_3_3_5_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_5_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_3_5_6_3 c0 fallback
  | 4 => lookup_3_3_5_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_3_6_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_3_6_3_4 c0 fallback
  | 5 => lookup_3_3_6_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_3_6_4_3 c0 fallback
  | 4 => lookup_3_3_6_4_4 c0 fallback
  | 5 => lookup_3_3_6_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_3_6_5_2 c0 fallback
  | 3 => lookup_3_3_6_5_3 c0 fallback
  | 4 => lookup_3_3_6_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_3_7_2_3 c0 fallback
  | 4 => lookup_3_3_7_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_3_7_3_2 c0 fallback
  | 3 => lookup_3_3_7_3_3 c0 fallback
  | 4 => lookup_3_3_7_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_7_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_3_7_4_2 c0 fallback
  | 3 => lookup_3_3_7_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_3_4_3_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_4_3_5_5 c0 fallback
  | 6 => lookup_3_4_3_5_6 c0 fallback
  | 7 => lookup_3_4_3_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_4_3_6_5 c0 fallback
  | 6 => lookup_3_4_3_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_3_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_4_3_7_4 c0 fallback
  | 5 => lookup_3_4_3_7_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_4_4_3_5 c0 fallback
  | 6 => lookup_3_4_4_3_6 c0 fallback
  | 7 => lookup_3_4_4_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_4_4_4_4 c0 fallback
  | 5 => lookup_3_4_4_4_5 c0 fallback
  | 6 => lookup_3_4_4_4_6 c0 fallback
  | 7 => lookup_3_4_4_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_4_4_5_3 c0 fallback
  | 4 => lookup_3_4_4_5_4 c0 fallback
  | 5 => lookup_3_4_4_5_5 c0 fallback
  | 6 => lookup_3_4_4_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_4_4_6_3 c0 fallback
  | 4 => lookup_3_4_4_6_4 c0 fallback
  | 5 => lookup_3_4_4_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_4_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_4_4_7_3 c0 fallback
  | 4 => lookup_3_4_4_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_4_5_2_5 c0 fallback
  | 6 => lookup_3_4_5_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_4_5_3_3 c0 fallback
  | 4 => lookup_3_4_5_3_4 c0 fallback
  | 5 => lookup_3_4_5_3_5 c0 fallback
  | 6 => lookup_3_4_5_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_4_5_4_3 c0 fallback
  | 4 => lookup_3_4_5_4_4 c0 fallback
  | 5 => lookup_3_4_5_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_4_5_5_2 c0 fallback
  | 3 => lookup_3_4_5_5_3 c0 fallback
  | 4 => lookup_3_4_5_5_4 c0 fallback
  | 5 => lookup_3_4_5_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_5_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_4_5_6_2 c0 fallback
  | 3 => lookup_3_4_5_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_4_6_1_4 c0 fallback
  | 5 => lookup_3_4_6_1_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_4_6_2_3 c0 fallback
  | 4 => lookup_3_4_6_2_4 c0 fallback
  | 5 => lookup_3_4_6_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_4_6_3_2 c0 fallback
  | 3 => lookup_3_4_6_3_3 c0 fallback
  | 4 => lookup_3_4_6_3_4 c0 fallback
  | 5 => lookup_3_4_6_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_4_6_4_1 c0 fallback
  | 2 => lookup_3_4_6_4_2 c0 fallback
  | 3 => lookup_3_4_6_4_3 c0 fallback
  | 4 => lookup_3_4_6_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_4_6_5_1 c0 fallback
  | 2 => lookup_3_4_6_5_2 c0 fallback
  | 3 => lookup_3_4_6_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_7_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_4_7_1_3 c0 fallback
  | 4 => lookup_3_4_7_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_4_7_2_2 c0 fallback
  | 3 => lookup_3_4_7_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_4_7_3_1 c0 fallback
  | 2 => lookup_3_4_7_3_2 c0 fallback
  | 3 => lookup_3_4_7_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_7_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_4_7_4_1 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_3_5_2_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_5_2_5_6 c0 fallback
  | 7 => lookup_3_5_2_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_5_2_6_5 c0 fallback
  | 6 => lookup_3_5_2_6_6 c0 fallback
  | 7 => lookup_3_5_2_6_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_5_2_7_4 c0 fallback
  | 5 => lookup_3_5_2_7_5 c0 fallback
  | 6 => lookup_3_5_2_7_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_5_3_3_6 c0 fallback
  | 7 => lookup_3_5_3_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_5_3_4_4 c0 fallback
  | 5 => lookup_3_5_3_4_5 c0 fallback
  | 6 => lookup_3_5_3_4_6 c0 fallback
  | 7 => lookup_3_5_3_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_5_3_5_4 c0 fallback
  | 5 => lookup_3_5_3_5_5 c0 fallback
  | 6 => lookup_3_5_3_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_5_3_6_3 c0 fallback
  | 4 => lookup_3_5_3_6_4 c0 fallback
  | 5 => lookup_3_5_3_6_5 c0 fallback
  | 6 => lookup_3_5_3_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_3_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_5_3_7_3 c0 fallback
  | 4 => lookup_3_5_3_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_5_4_2_5 c0 fallback
  | 6 => lookup_3_5_4_2_6 c0 fallback
  | 7 => lookup_3_5_4_2_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_5_4_3_4 c0 fallback
  | 5 => lookup_3_5_4_3_5 c0 fallback
  | 6 => lookup_3_5_4_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_5_4_4_3 c0 fallback
  | 4 => lookup_3_5_4_4_4 c0 fallback
  | 5 => lookup_3_5_4_4_5 c0 fallback
  | 6 => lookup_3_5_4_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_5_4_5_2 c0 fallback
  | 3 => lookup_3_5_4_5_3 c0 fallback
  | 4 => lookup_3_5_4_5_4 c0 fallback
  | 5 => lookup_3_5_4_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_5_4_6_2 c0 fallback
  | 3 => lookup_3_5_4_6_3 c0 fallback
  | 4 => lookup_3_5_4_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_4_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_5_4_7_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_5_5_1_4 c0 fallback
  | 5 => lookup_3_5_5_1_5 c0 fallback
  | 6 => lookup_3_5_5_1_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_5_5_2_3 c0 fallback
  | 4 => lookup_3_5_5_2_4 c0 fallback
  | 5 => lookup_3_5_5_2_5 c0 fallback
  | 6 => lookup_3_5_5_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_5_5_3_2 c0 fallback
  | 3 => lookup_3_5_5_3_3 c0 fallback
  | 4 => lookup_3_5_5_3_4 c0 fallback
  | 5 => lookup_3_5_5_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_5_5_4_1 c0 fallback
  | 2 => lookup_3_5_5_4_2 c0 fallback
  | 3 => lookup_3_5_5_4_3 c0 fallback
  | 4 => lookup_3_5_5_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_5_5_5_1 c0 fallback
  | 2 => lookup_3_5_5_5_2 c0 fallback
  | 3 => lookup_3_5_5_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_5_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_5_5_6_1 c0 fallback
  | 2 => lookup_3_5_5_6_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_5_6_1_3 c0 fallback
  | 4 => lookup_3_5_6_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_5_6_2_2 c0 fallback
  | 3 => lookup_3_5_6_2_3 c0 fallback
  | 4 => lookup_3_5_6_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_5_6_3_1 c0 fallback
  | 2 => lookup_3_5_6_3_2 c0 fallback
  | 3 => lookup_3_5_6_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_5_6_4_1 c0 fallback
  | 2 => lookup_3_5_6_4_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_7_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_5_7_1_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_5_7_2_1 c0 fallback
  | 2 => lookup_3_5_7_2_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_6_1_5_6 c0 fallback
  | 7 => lookup_3_6_1_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_6_1_6_5 c0 fallback
  | 6 => lookup_3_6_1_6_6 c0 fallback
  | 7 => lookup_3_6_1_6_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_1_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_6_1_7_5 c0 fallback
  | 6 => lookup_3_6_1_7_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_6_2_3_6 c0 fallback
  | 7 => lookup_3_6_2_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_6_2_4_5 c0 fallback
  | 6 => lookup_3_6_2_4_6 c0 fallback
  | 7 => lookup_3_6_2_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_6_2_5_4 c0 fallback
  | 5 => lookup_3_6_2_5_5 c0 fallback
  | 6 => lookup_3_6_2_5_6 c0 fallback
  | 7 => lookup_3_6_2_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_6_2_6_3 c0 fallback
  | 4 => lookup_3_6_2_6_4 c0 fallback
  | 5 => lookup_3_6_2_6_5 c0 fallback
  | 6 => lookup_3_6_2_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_6_2_7_3 c0 fallback
  | 4 => lookup_3_6_2_7_4 c0 fallback
  | 5 => lookup_3_6_2_7_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_6_3_2_5 c0 fallback
  | 6 => lookup_3_6_3_2_6 c0 fallback
  | 7 => lookup_3_6_3_2_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_6_3_3_4 c0 fallback
  | 5 => lookup_3_6_3_3_5 c0 fallback
  | 6 => lookup_3_6_3_3_6 c0 fallback
  | 7 => lookup_3_6_3_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_6_3_4_3 c0 fallback
  | 4 => lookup_3_6_3_4_4 c0 fallback
  | 5 => lookup_3_6_3_4_5 c0 fallback
  | 6 => lookup_3_6_3_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_6_3_5_2 c0 fallback
  | 3 => lookup_3_6_3_5_3 c0 fallback
  | 4 => lookup_3_6_3_5_4 c0 fallback
  | 5 => lookup_3_6_3_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_6_3_6_2 c0 fallback
  | 3 => lookup_3_6_3_6_3 c0 fallback
  | 4 => lookup_3_6_3_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_3_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_6_3_7_2 c0 fallback
  | 3 => lookup_3_6_3_7_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_4_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_6_4_1_5 c0 fallback
  | 6 => lookup_3_6_4_1_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_6_4_2_3 c0 fallback
  | 4 => lookup_3_6_4_2_4 c0 fallback
  | 5 => lookup_3_6_4_2_5 c0 fallback
  | 6 => lookup_3_6_4_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_6_4_3_2 c0 fallback
  | 3 => lookup_3_6_4_3_3 c0 fallback
  | 4 => lookup_3_6_4_3_4 c0 fallback
  | 5 => lookup_3_6_4_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_6_4_4_2 c0 fallback
  | 3 => lookup_3_6_4_4_3 c0 fallback
  | 4 => lookup_3_6_4_4_4 c0 fallback
  | 5 => lookup_3_6_4_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_6_4_5_1 c0 fallback
  | 2 => lookup_3_6_4_5_2 c0 fallback
  | 3 => lookup_3_6_4_5_3 c0 fallback
  | 4 => lookup_3_6_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_6_4_6_1 c0 fallback
  | 2 => lookup_3_6_4_6_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_6_5_1_3 c0 fallback
  | 4 => lookup_3_6_5_1_4 c0 fallback
  | 5 => lookup_3_6_5_1_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_6_5_2_2 c0 fallback
  | 3 => lookup_3_6_5_2_3 c0 fallback
  | 4 => lookup_3_6_5_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_6_5_3_1 c0 fallback
  | 2 => lookup_3_6_5_3_2 c0 fallback
  | 3 => lookup_3_6_5_3_3 c0 fallback
  | 4 => lookup_3_6_5_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_6_5_4_1 c0 fallback
  | 2 => lookup_3_6_5_4_2 c0 fallback
  | 3 => lookup_3_6_5_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_6_5_5_1 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_6_6_1_2 c0 fallback
  | 3 => lookup_3_6_6_1_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_6_6_2_1 c0 fallback
  | 2 => lookup_3_6_6_2_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_6_6_3_1 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_1_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_7_1_4_6 c0 fallback
  | 7 => lookup_3_7_1_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_7_1_5_5 c0 fallback
  | 6 => lookup_3_7_1_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_7_1_6_4 c0 fallback
  | 5 => lookup_3_7_1_6_5 c0 fallback
  | 6 => lookup_3_7_1_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_1_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_7_1_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_7_2_3_5 c0 fallback
  | 6 => lookup_3_7_2_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_7_2_4_4 c0 fallback
  | 5 => lookup_3_7_2_4_5 c0 fallback
  | 6 => lookup_3_7_2_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_7_2_5_3 c0 fallback
  | 4 => lookup_3_7_2_5_4 c0 fallback
  | 5 => lookup_3_7_2_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_7_2_6_3 c0 fallback
  | 4 => lookup_3_7_2_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_7_3_2_4 c0 fallback
  | 5 => lookup_3_7_3_2_5 c0 fallback
  | 6 => lookup_3_7_3_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_7_3_3_3 c0 fallback
  | 4 => lookup_3_7_3_3_4 c0 fallback
  | 5 => lookup_3_7_3_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_7_3_4_2 c0 fallback
  | 3 => lookup_3_7_3_4_3 c0 fallback
  | 4 => lookup_3_7_3_4_4 c0 fallback
  | 5 => lookup_3_7_3_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_7_3_5_2 c0 fallback
  | 3 => lookup_3_7_3_5_3 c0 fallback
  | 4 => lookup_3_7_3_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_7_3_6_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_4_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_7_4_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_7_4_2_3 c0 fallback
  | 4 => lookup_3_7_4_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_7_4_3_2 c0 fallback
  | 3 => lookup_3_7_4_3_3 c0 fallback
  | 4 => lookup_3_7_4_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_7_4_4_1 c0 fallback
  | 2 => lookup_3_7_4_4_2 c0 fallback
  | 3 => lookup_3_7_4_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_7_5_2_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_8_1_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_8_1_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_8_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_8_1_5_4 c0 fallback
  | 5 => lookup_3_8_1_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_8_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_8_2_3_4 c0 fallback
  | 5 => lookup_3_8_2_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_8_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_8_2_4_3 c0 fallback
  | 4 => lookup_3_8_2_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_8_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_8_2_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_8_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_8_3_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_2_4_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_2_4_6_5 c0 fallback
  | 6 => lookup_4_2_4_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_2_5_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_2_5_4_5 c0 fallback
  | 6 => lookup_4_2_5_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_2_5_5_4 c0 fallback
  | 5 => lookup_4_2_5_5_5 c0 fallback
  | 6 => lookup_4_2_5_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_5_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_2_5_6_3 c0 fallback
  | 4 => lookup_4_2_5_6_4 c0 fallback
  | 5 => lookup_4_2_5_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_2_6_2_5 c0 fallback
  | 6 => lookup_4_2_6_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_2_6_3_4 c0 fallback
  | 5 => lookup_4_2_6_3_5 c0 fallback
  | 6 => lookup_4_2_6_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_2_6_4_3 c0 fallback
  | 4 => lookup_4_2_6_4_4 c0 fallback
  | 5 => lookup_4_2_6_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_2_6_5_2 c0 fallback
  | 3 => lookup_4_2_6_5_3 c0 fallback
  | 4 => lookup_4_2_6_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_6_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_2_6_6_2 c0 fallback
  | 3 => lookup_4_2_6_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_2_7_2_3 c0 fallback
  | 4 => lookup_4_2_7_2_4 c0 fallback
  | 5 => lookup_4_2_7_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_2_7_3_2 c0 fallback
  | 3 => lookup_4_2_7_3_3 c0 fallback
  | 4 => lookup_4_2_7_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_7_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_2_7_4_2 c0 fallback
  | 3 => lookup_4_2_7_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_7_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_2_7_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_8_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_2_8_2_2 c0 fallback
  | 3 => lookup_4_2_8_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_8_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_2_8_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_4_3_3_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_3_3_5_6 c0 fallback
  | 7 => lookup_4_3_3_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_3_3_6_5 c0 fallback
  | 6 => lookup_4_3_3_6_6 c0 fallback
  | 7 => lookup_4_3_3_6_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_3_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_3_3_7_4 c0 fallback
  | 5 => lookup_4_3_3_7_5 c0 fallback
  | 6 => lookup_4_3_3_7_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_3_4_3_6 c0 fallback
  | 7 => lookup_4_3_4_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_3_4_4_4 c0 fallback
  | 5 => lookup_4_3_4_4_5 c0 fallback
  | 6 => lookup_4_3_4_4_6 c0 fallback
  | 7 => lookup_4_3_4_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_3_4_5_4 c0 fallback
  | 5 => lookup_4_3_4_5_5 c0 fallback
  | 6 => lookup_4_3_4_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_3_4_6_3 c0 fallback
  | 4 => lookup_4_3_4_6_4 c0 fallback
  | 5 => lookup_4_3_4_6_5 c0 fallback
  | 6 => lookup_4_3_4_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_4_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_3_4_7_3 c0 fallback
  | 4 => lookup_4_3_4_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_3_5_2_5 c0 fallback
  | 6 => lookup_4_3_5_2_6 c0 fallback
  | 7 => lookup_4_3_5_2_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_3_5_3_4 c0 fallback
  | 5 => lookup_4_3_5_3_5 c0 fallback
  | 6 => lookup_4_3_5_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_3_5_4_3 c0 fallback
  | 4 => lookup_4_3_5_4_4 c0 fallback
  | 5 => lookup_4_3_5_4_5 c0 fallback
  | 6 => lookup_4_3_5_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_3_5_5_2 c0 fallback
  | 3 => lookup_4_3_5_5_3 c0 fallback
  | 4 => lookup_4_3_5_5_4 c0 fallback
  | 5 => lookup_4_3_5_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_5_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_3_5_6_2 c0 fallback
  | 3 => lookup_4_3_5_6_3 c0 fallback
  | 4 => lookup_4_3_5_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_5_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_3_5_7_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_3_6_1_4 c0 fallback
  | 5 => lookup_4_3_6_1_5 c0 fallback
  | 6 => lookup_4_3_6_1_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_3_6_2_3 c0 fallback
  | 4 => lookup_4_3_6_2_4 c0 fallback
  | 5 => lookup_4_3_6_2_5 c0 fallback
  | 6 => lookup_4_3_6_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_3_6_3_2 c0 fallback
  | 3 => lookup_4_3_6_3_3 c0 fallback
  | 4 => lookup_4_3_6_3_4 c0 fallback
  | 5 => lookup_4_3_6_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_3_6_4_1 c0 fallback
  | 2 => lookup_4_3_6_4_2 c0 fallback
  | 3 => lookup_4_3_6_4_3 c0 fallback
  | 4 => lookup_4_3_6_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_3_6_5_1 c0 fallback
  | 2 => lookup_4_3_6_5_2 c0 fallback
  | 3 => lookup_4_3_6_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_6_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_3_6_6_1 c0 fallback
  | 2 => lookup_4_3_6_6_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_7_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_3_7_1_3 c0 fallback
  | 4 => lookup_4_3_7_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_3_7_2_2 c0 fallback
  | 3 => lookup_4_3_7_2_3 c0 fallback
  | 4 => lookup_4_3_7_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_3_7_3_1 c0 fallback
  | 2 => lookup_4_3_7_3_2 c0 fallback
  | 3 => lookup_4_3_7_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_7_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_3_7_4_1 c0 fallback
  | 2 => lookup_4_3_7_4_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_8_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_3_8_1_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_8_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_3_8_2_1 c0 fallback
  | 2 => lookup_4_3_8_2_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_4_4_2_4_7 c0 fallback
  | 8 => lookup_4_4_2_4_8 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_4_2_5_6 c0 fallback
  | 7 => lookup_4_4_2_5_7 c0 fallback
  | 8 => lookup_4_4_2_5_8 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_4_2_6_5 c0 fallback
  | 6 => lookup_4_4_2_6_6 c0 fallback
  | 7 => lookup_4_4_2_6_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_4_2_7_4 c0 fallback
  | 5 => lookup_4_4_2_7_5 c0 fallback
  | 6 => lookup_4_4_2_7_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_2_8 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_4_2_8_4 c0 fallback
  | 5 => lookup_4_4_2_8_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_4_3_3_6 c0 fallback
  | 7 => lookup_4_4_3_3_7 c0 fallback
  | 8 => lookup_4_4_3_3_8 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_4_3_4_5 c0 fallback
  | 6 => lookup_4_4_3_4_6 c0 fallback
  | 7 => lookup_4_4_3_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_4_3_5_4 c0 fallback
  | 5 => lookup_4_4_3_5_5 c0 fallback
  | 6 => lookup_4_4_3_5_6 c0 fallback
  | 7 => lookup_4_4_3_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_4_3_6_3 c0 fallback
  | 4 => lookup_4_4_3_6_4 c0 fallback
  | 5 => lookup_4_4_3_6_5 c0 fallback
  | 6 => lookup_4_4_3_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_3_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_4_3_7_3 c0 fallback
  | 4 => lookup_4_4_3_7_4 c0 fallback
  | 5 => lookup_4_4_3_7_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_3_8 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_4_3_8_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_4_4_2_5 c0 fallback
  | 6 => lookup_4_4_4_2_6 c0 fallback
  | 7 => lookup_4_4_4_2_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_4_4_3_4 c0 fallback
  | 5 => lookup_4_4_4_3_5 c0 fallback
  | 6 => lookup_4_4_4_3_6 c0 fallback
  | 7 => lookup_4_4_4_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_4_4_4_3 c0 fallback
  | 4 => lookup_4_4_4_4_4 c0 fallback
  | 5 => lookup_4_4_4_4_5 c0 fallback
  | 6 => lookup_4_4_4_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_4_4_5_2 c0 fallback
  | 3 => lookup_4_4_4_5_3 c0 fallback
  | 4 => lookup_4_4_4_5_4 c0 fallback
  | 5 => lookup_4_4_4_5_5 c0 fallback
  | 6 => lookup_4_4_4_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_4_4_6_2 c0 fallback
  | 3 => lookup_4_4_4_6_3 c0 fallback
  | 4 => lookup_4_4_4_6_4 c0 fallback
  | 5 => lookup_4_4_4_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_4_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_4_4_7_2 c0 fallback
  | 3 => lookup_4_4_4_7_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_4_5_1_4 c0 fallback
  | 5 => lookup_4_4_5_1_5 c0 fallback
  | 6 => lookup_4_4_5_1_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_4_5_2_3 c0 fallback
  | 4 => lookup_4_4_5_2_4 c0 fallback
  | 5 => lookup_4_4_5_2_5 c0 fallback
  | 6 => lookup_4_4_5_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_4_5_3_2 c0 fallback
  | 3 => lookup_4_4_5_3_3 c0 fallback
  | 4 => lookup_4_4_5_3_4 c0 fallback
  | 5 => lookup_4_4_5_3_5 c0 fallback
  | 6 => lookup_4_4_5_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_4_5_4_1 c0 fallback
  | 2 => lookup_4_4_5_4_2 c0 fallback
  | 3 => lookup_4_4_5_4_3 c0 fallback
  | 4 => lookup_4_4_5_4_4 c0 fallback
  | 5 => lookup_4_4_5_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_4_5_5_1 c0 fallback
  | 2 => lookup_4_4_5_5_2 c0 fallback
  | 3 => lookup_4_4_5_5_3 c0 fallback
  | 4 => lookup_4_4_5_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_5_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_4_5_6_1 c0 fallback
  | 2 => lookup_4_4_5_6_2 c0 fallback
  | 3 => lookup_4_4_5_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_6_0 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_4_6_0_4 c0 fallback
  | 5 => lookup_4_4_6_0_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_4_6_1_3 c0 fallback
  | 4 => lookup_4_4_6_1_4 c0 fallback
  | 5 => lookup_4_4_6_1_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_4_6_2_2 c0 fallback
  | 3 => lookup_4_4_6_2_3 c0 fallback
  | 4 => lookup_4_4_6_2_4 c0 fallback
  | 5 => lookup_4_4_6_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_4_6_3_1 c0 fallback
  | 2 => lookup_4_4_6_3_2 c0 fallback
  | 3 => lookup_4_4_6_3_3 c0 fallback
  | 4 => lookup_4_4_6_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 0 => lookup_4_4_6_4_0 c0 fallback
  | 1 => lookup_4_4_6_4_1 c0 fallback
  | 2 => lookup_4_4_6_4_2 c0 fallback
  | 3 => lookup_4_4_6_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 0 => lookup_4_4_6_5_0 c0 fallback
  | 1 => lookup_4_4_6_5_1 c0 fallback
  | 2 => lookup_4_4_6_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_7_0 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_4_7_0_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_7_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_4_7_1_2 c0 fallback
  | 3 => lookup_4_4_7_1_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_4_7_2_1 c0 fallback
  | 2 => lookup_4_4_7_2_2 c0 fallback
  | 3 => lookup_4_4_7_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 0 => lookup_4_4_7_3_0 c0 fallback
  | 1 => lookup_4_4_7_3_1 c0 fallback
  | 2 => lookup_4_4_7_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_5_1_5_6 c0 fallback
  | 7 => lookup_4_5_1_5_7 c0 fallback
  | 8 => lookup_4_5_1_5_8 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_5_1_6_5 c0 fallback
  | 6 => lookup_4_5_1_6_6 c0 fallback
  | 7 => lookup_4_5_1_6_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_1_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_5_1_7_5 c0 fallback
  | 6 => lookup_4_5_1_7_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_1_8 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_5_1_8_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_5_2_3_6 c0 fallback
  | 7 => lookup_4_5_2_3_7 c0 fallback
  | 8 => lookup_4_5_2_3_8 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_5_2_4_5 c0 fallback
  | 6 => lookup_4_5_2_4_6 c0 fallback
  | 7 => lookup_4_5_2_4_7 c0 fallback
  | 8 => lookup_4_5_2_4_8 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_5_2_5_4 c0 fallback
  | 5 => lookup_4_5_2_5_5 c0 fallback
  | 6 => lookup_4_5_2_5_6 c0 fallback
  | 7 => lookup_4_5_2_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_5_2_6_3 c0 fallback
  | 4 => lookup_4_5_2_6_4 c0 fallback
  | 5 => lookup_4_5_2_6_5 c0 fallback
  | 6 => lookup_4_5_2_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_5_2_7_3 c0 fallback
  | 4 => lookup_4_5_2_7_4 c0 fallback
  | 5 => lookup_4_5_2_7_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_2_8 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_5_2_8_3 c0 fallback
  | 4 => lookup_4_5_2_8_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_5_3_2_5 c0 fallback
  | 6 => lookup_4_5_3_2_6 c0 fallback
  | 7 => lookup_4_5_3_2_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_5_3_3_4 c0 fallback
  | 5 => lookup_4_5_3_3_5 c0 fallback
  | 6 => lookup_4_5_3_3_6 c0 fallback
  | 7 => lookup_4_5_3_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_5_3_4_3 c0 fallback
  | 4 => lookup_4_5_3_4_4 c0 fallback
  | 5 => lookup_4_5_3_4_5 c0 fallback
  | 6 => lookup_4_5_3_4_6 c0 fallback
  | 7 => lookup_4_5_3_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_5_3_5_2 c0 fallback
  | 3 => lookup_4_5_3_5_3 c0 fallback
  | 4 => lookup_4_5_3_5_4 c0 fallback
  | 5 => lookup_4_5_3_5_5 c0 fallback
  | 6 => lookup_4_5_3_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_5_3_6_2 c0 fallback
  | 3 => lookup_4_5_3_6_3 c0 fallback
  | 4 => lookup_4_5_3_6_4 c0 fallback
  | 5 => lookup_4_5_3_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_3_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_5_3_7_2 c0 fallback
  | 3 => lookup_4_5_3_7_3 c0 fallback
  | 4 => lookup_4_5_3_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_4_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_5_4_1_5 c0 fallback
  | 6 => lookup_4_5_4_1_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_5_4_2_3 c0 fallback
  | 4 => lookup_4_5_4_2_4 c0 fallback
  | 5 => lookup_4_5_4_2_5 c0 fallback
  | 6 => lookup_4_5_4_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_5_4_3_2 c0 fallback
  | 3 => lookup_4_5_4_3_3 c0 fallback
  | 4 => lookup_4_5_4_3_4 c0 fallback
  | 5 => lookup_4_5_4_3_5 c0 fallback
  | 6 => lookup_4_5_4_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_5_4_4_2 c0 fallback
  | 3 => lookup_4_5_4_4_3 c0 fallback
  | 4 => lookup_4_5_4_4_4 c0 fallback
  | 5 => lookup_4_5_4_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_5_4_5_1 c0 fallback
  | 2 => lookup_4_5_4_5_2 c0 fallback
  | 3 => lookup_4_5_4_5_3 c0 fallback
  | 4 => lookup_4_5_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_5_4_6_1 c0 fallback
  | 2 => lookup_4_5_4_6_2 c0 fallback
  | 3 => lookup_4_5_4_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_5_0 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_5_5_0_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_5_5_1_3 c0 fallback
  | 4 => lookup_4_5_5_1_4 c0 fallback
  | 5 => lookup_4_5_5_1_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_5_5_2_2 c0 fallback
  | 3 => lookup_4_5_5_2_3 c0 fallback
  | 4 => lookup_4_5_5_2_4 c0 fallback
  | 5 => lookup_4_5_5_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_5_5_3_1 c0 fallback
  | 2 => lookup_4_5_5_3_2 c0 fallback
  | 3 => lookup_4_5_5_3_3 c0 fallback
  | 4 => lookup_4_5_5_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_5_5_4_1 c0 fallback
  | 2 => lookup_4_5_5_4_2 c0 fallback
  | 3 => lookup_4_5_5_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 0 => lookup_4_5_5_5_0 c0 fallback
  | 1 => lookup_4_5_5_5_1 c0 fallback
  | 2 => lookup_4_5_5_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_6_0 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_5_6_0_3 c0 fallback
  | 4 => lookup_4_5_6_0_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_5_6_1_2 c0 fallback
  | 3 => lookup_4_5_6_1_3 c0 fallback
  | 4 => lookup_4_5_6_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_5_6_2_1 c0 fallback
  | 2 => lookup_4_5_6_2_2 c0 fallback
  | 3 => lookup_4_5_6_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 0 => lookup_4_5_6_3_0 c0 fallback
  | 1 => lookup_4_5_6_3_1 c0 fallback
  | 2 => lookup_4_5_6_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 0 => lookup_4_5_6_4_0 c0 fallback
  | 1 => lookup_4_5_6_4_1 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_0_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_6_0_6_6 c0 fallback
  | 7 => lookup_4_6_0_6_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_0_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_6_0_7_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_1_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_6_1_4_6 c0 fallback
  | 7 => lookup_4_6_1_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_6_1_5_5 c0 fallback
  | 6 => lookup_4_6_1_5_6 c0 fallback
  | 7 => lookup_4_6_1_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_6_1_6_4 c0 fallback
  | 5 => lookup_4_6_1_6_5 c0 fallback
  | 6 => lookup_4_6_1_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_1_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_6_1_7_4 c0 fallback
  | 5 => lookup_4_6_1_7_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_2_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_6_2_2_6 c0 fallback
  | 7 => lookup_4_6_2_2_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_6_2_3_5 c0 fallback
  | 6 => lookup_4_6_2_3_6 c0 fallback
  | 7 => lookup_4_6_2_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_6_2_4_4 c0 fallback
  | 5 => lookup_4_6_2_4_5 c0 fallback
  | 6 => lookup_4_6_2_4_6 c0 fallback
  | 7 => lookup_4_6_2_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_6_2_5_3 c0 fallback
  | 4 => lookup_4_6_2_5_4 c0 fallback
  | 5 => lookup_4_6_2_5_5 c0 fallback
  | 6 => lookup_4_6_2_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_6_2_6_2 c0 fallback
  | 3 => lookup_4_6_2_6_3 c0 fallback
  | 4 => lookup_4_6_2_6_4 c0 fallback
  | 5 => lookup_4_6_2_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_6_2_7_2 c0 fallback
  | 3 => lookup_4_6_2_7_3 c0 fallback
  | 4 => lookup_4_6_2_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_3_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_6_3_1_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_6_3_2_4 c0 fallback
  | 5 => lookup_4_6_3_2_5 c0 fallback
  | 6 => lookup_4_6_3_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_6_3_3_3 c0 fallback
  | 4 => lookup_4_6_3_3_4 c0 fallback
  | 5 => lookup_4_6_3_3_5 c0 fallback
  | 6 => lookup_4_6_3_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_6_3_4_2 c0 fallback
  | 3 => lookup_4_6_3_4_3 c0 fallback
  | 4 => lookup_4_6_3_4_4 c0 fallback
  | 5 => lookup_4_6_3_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_6_3_5_2 c0 fallback
  | 3 => lookup_4_6_3_5_3 c0 fallback
  | 4 => lookup_4_6_3_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_6_3_6_1 c0 fallback
  | 2 => lookup_4_6_3_6_2 c0 fallback
  | 3 => lookup_4_6_3_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_4_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_6_4_1_4 c0 fallback
  | 5 => lookup_4_6_4_1_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_6_4_2_2 c0 fallback
  | 3 => lookup_4_6_4_2_3 c0 fallback
  | 4 => lookup_4_6_4_2_4 c0 fallback
  | 5 => lookup_4_6_4_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_6_4_3_2 c0 fallback
  | 3 => lookup_4_6_4_3_3 c0 fallback
  | 4 => lookup_4_6_4_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_6_4_4_1 c0 fallback
  | 2 => lookup_4_6_4_4_2 c0 fallback
  | 3 => lookup_4_6_4_4_3 c0 fallback
  | 4 => lookup_4_6_4_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_6_4_5_1 c0 fallback
  | 2 => lookup_4_6_4_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_6_5_1_2 c0 fallback
  | 3 => lookup_4_6_5_1_3 c0 fallback
  | 4 => lookup_4_6_5_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_6_5_2_1 c0 fallback
  | 2 => lookup_4_6_5_2_2 c0 fallback
  | 3 => lookup_4_6_5_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_6_5_3_1 c0 fallback
  | 2 => lookup_4_6_5_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_6_5_4_1 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_7_0_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_7_0_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_7_0_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_7_0_6_5 c0 fallback
  | 6 => lookup_4_7_0_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_7_1_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_7_1_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_7_1_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_7_1_4_5 c0 fallback
  | 6 => lookup_4_7_1_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_7_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_7_1_5_4 c0 fallback
  | 5 => lookup_4_7_1_5_5 c0 fallback
  | 6 => lookup_4_7_1_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_7_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_7_1_6_3 c0 fallback
  | 4 => lookup_4_7_1_6_4 c0 fallback
  | 5 => lookup_4_7_1_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_7_2_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_7_2_2_5 c0 fallback
  | 6 => lookup_4_7_2_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_7_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_7_2_3_4 c0 fallback
  | 5 => lookup_4_7_2_3_5 c0 fallback
  | 6 => lookup_4_7_2_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_7_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_7_2_4_3 c0 fallback
  | 4 => lookup_4_7_2_4_4 c0 fallback
  | 5 => lookup_4_7_2_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_7_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_7_2_5_2 c0 fallback
  | 3 => lookup_4_7_2_5_3 c0 fallback
  | 4 => lookup_4_7_2_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_7_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_7_2_6_2 c0 fallback
  | 3 => lookup_4_7_2_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_7_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_7_3_2_3 c0 fallback
  | 4 => lookup_4_7_3_2_4 c0 fallback
  | 5 => lookup_4_7_3_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_7_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_7_3_3_2 c0 fallback
  | 3 => lookup_4_7_3_3_3 c0 fallback
  | 4 => lookup_4_7_3_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_7_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_7_3_4_2 c0 fallback
  | 3 => lookup_4_7_3_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_7_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_7_3_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_7_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_7_4_2_2 c0 fallback
  | 3 => lookup_4_7_4_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_7_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_7_4_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_1_5_4_5 c0 fallback
  | 6 => lookup_5_1_5_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_1_5_5_4 c0 fallback
  | 5 => lookup_5_1_5_5_5 c0 fallback
  | 6 => lookup_5_1_5_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_5_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_1_5_6_4 c0 fallback
  | 5 => lookup_5_1_5_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_1_6_3_4 c0 fallback
  | 5 => lookup_5_1_6_3_5 c0 fallback
  | 6 => lookup_5_1_6_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_1_6_4_3 c0 fallback
  | 4 => lookup_5_1_6_4_4 c0 fallback
  | 5 => lookup_5_1_6_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_1_6_5_3 c0 fallback
  | 4 => lookup_5_1_6_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_6_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_1_6_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_1_7_2_4 c0 fallback
  | 5 => lookup_5_1_7_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_1_7_3_3 c0 fallback
  | 4 => lookup_5_1_7_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_7_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_1_7_4_2 c0 fallback
  | 3 => lookup_5_1_7_4_3 c0 fallback
  | 4 => lookup_5_1_7_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_7_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_1_7_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_8_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_1_8_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_8_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_1_8_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_2_3_5_6 c0 fallback
  | 7 => lookup_5_2_3_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_2_3_6_5 c0 fallback
  | 6 => lookup_5_2_3_6_6 c0 fallback
  | 7 => lookup_5_2_3_6_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_3_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_2_3_7_5 c0 fallback
  | 6 => lookup_5_2_3_7_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_2_4_3_6 c0 fallback
  | 7 => lookup_5_2_4_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_2_4_4_5 c0 fallback
  | 6 => lookup_5_2_4_4_6 c0 fallback
  | 7 => lookup_5_2_4_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_2_4_5_4 c0 fallback
  | 5 => lookup_5_2_4_5_5 c0 fallback
  | 6 => lookup_5_2_4_5_6 c0 fallback
  | 7 => lookup_5_2_4_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_2_4_6_3 c0 fallback
  | 4 => lookup_5_2_4_6_4 c0 fallback
  | 5 => lookup_5_2_4_6_5 c0 fallback
  | 6 => lookup_5_2_4_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_4_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_2_4_7_3 c0 fallback
  | 4 => lookup_5_2_4_7_4 c0 fallback
  | 5 => lookup_5_2_4_7_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_2_5_2_5 c0 fallback
  | 6 => lookup_5_2_5_2_6 c0 fallback
  | 7 => lookup_5_2_5_2_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_2_5_3_4 c0 fallback
  | 5 => lookup_5_2_5_3_5 c0 fallback
  | 6 => lookup_5_2_5_3_6 c0 fallback
  | 7 => lookup_5_2_5_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_2_5_4_3 c0 fallback
  | 4 => lookup_5_2_5_4_4 c0 fallback
  | 5 => lookup_5_2_5_4_5 c0 fallback
  | 6 => lookup_5_2_5_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_2_5_5_2 c0 fallback
  | 3 => lookup_5_2_5_5_3 c0 fallback
  | 4 => lookup_5_2_5_5_4 c0 fallback
  | 5 => lookup_5_2_5_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_5_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_2_5_6_2 c0 fallback
  | 3 => lookup_5_2_5_6_3 c0 fallback
  | 4 => lookup_5_2_5_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_5_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_2_5_7_2 c0 fallback
  | 3 => lookup_5_2_5_7_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_2_6_1_5 c0 fallback
  | 6 => lookup_5_2_6_1_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_2_6_2_3 c0 fallback
  | 4 => lookup_5_2_6_2_4 c0 fallback
  | 5 => lookup_5_2_6_2_5 c0 fallback
  | 6 => lookup_5_2_6_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_2_6_3_2 c0 fallback
  | 3 => lookup_5_2_6_3_3 c0 fallback
  | 4 => lookup_5_2_6_3_4 c0 fallback
  | 5 => lookup_5_2_6_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_2_6_4_2 c0 fallback
  | 3 => lookup_5_2_6_4_3 c0 fallback
  | 4 => lookup_5_2_6_4_4 c0 fallback
  | 5 => lookup_5_2_6_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_2_6_5_1 c0 fallback
  | 2 => lookup_5_2_6_5_2 c0 fallback
  | 3 => lookup_5_2_6_5_3 c0 fallback
  | 4 => lookup_5_2_6_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_6_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_2_6_6_1 c0 fallback
  | 2 => lookup_5_2_6_6_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_7_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_2_7_1_3 c0 fallback
  | 4 => lookup_5_2_7_1_4 c0 fallback
  | 5 => lookup_5_2_7_1_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_2_7_2_2 c0 fallback
  | 3 => lookup_5_2_7_2_3 c0 fallback
  | 4 => lookup_5_2_7_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_2_7_3_1 c0 fallback
  | 2 => lookup_5_2_7_3_2 c0 fallback
  | 3 => lookup_5_2_7_3_3 c0 fallback
  | 4 => lookup_5_2_7_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_7_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_2_7_4_1 c0 fallback
  | 2 => lookup_5_2_7_4_2 c0 fallback
  | 3 => lookup_5_2_7_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_7_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_2_7_5_1 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_8_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_2_8_1_2 c0 fallback
  | 3 => lookup_5_2_8_1_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_8_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_2_8_2_1 c0 fallback
  | 2 => lookup_5_2_8_2_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_8_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_2_8_3_1 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_3_2_5_6 c0 fallback
  | 7 => lookup_5_3_2_5_7 c0 fallback
  | 8 => lookup_5_3_2_5_8 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_3_2_6_5 c0 fallback
  | 6 => lookup_5_3_2_6_6 c0 fallback
  | 7 => lookup_5_3_2_6_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_3_2_7_5 c0 fallback
  | 6 => lookup_5_3_2_7_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_2_8 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_3_2_8_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_3_3_3_6 c0 fallback
  | 7 => lookup_5_3_3_3_7 c0 fallback
  | 8 => lookup_5_3_3_3_8 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_3_3_4_5 c0 fallback
  | 6 => lookup_5_3_3_4_6 c0 fallback
  | 7 => lookup_5_3_3_4_7 c0 fallback
  | 8 => lookup_5_3_3_4_8 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_3_3_5_4 c0 fallback
  | 5 => lookup_5_3_3_5_5 c0 fallback
  | 6 => lookup_5_3_3_5_6 c0 fallback
  | 7 => lookup_5_3_3_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_3_3_6_3 c0 fallback
  | 4 => lookup_5_3_3_6_4 c0 fallback
  | 5 => lookup_5_3_3_6_5 c0 fallback
  | 6 => lookup_5_3_3_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_3_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_3_3_7_3 c0 fallback
  | 4 => lookup_5_3_3_7_4 c0 fallback
  | 5 => lookup_5_3_3_7_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_3_8 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_3_3_8_3 c0 fallback
  | 4 => lookup_5_3_3_8_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_3_4_2_5 c0 fallback
  | 6 => lookup_5_3_4_2_6 c0 fallback
  | 7 => lookup_5_3_4_2_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_3_4_3_4 c0 fallback
  | 5 => lookup_5_3_4_3_5 c0 fallback
  | 6 => lookup_5_3_4_3_6 c0 fallback
  | 7 => lookup_5_3_4_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_3_4_4_3 c0 fallback
  | 4 => lookup_5_3_4_4_4 c0 fallback
  | 5 => lookup_5_3_4_4_5 c0 fallback
  | 6 => lookup_5_3_4_4_6 c0 fallback
  | 7 => lookup_5_3_4_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_3_4_5_2 c0 fallback
  | 3 => lookup_5_3_4_5_3 c0 fallback
  | 4 => lookup_5_3_4_5_4 c0 fallback
  | 5 => lookup_5_3_4_5_5 c0 fallback
  | 6 => lookup_5_3_4_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_3_4_6_2 c0 fallback
  | 3 => lookup_5_3_4_6_3 c0 fallback
  | 4 => lookup_5_3_4_6_4 c0 fallback
  | 5 => lookup_5_3_4_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_4_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_3_4_7_2 c0 fallback
  | 3 => lookup_5_3_4_7_3 c0 fallback
  | 4 => lookup_5_3_4_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_3_5_1_5 c0 fallback
  | 6 => lookup_5_3_5_1_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_3_5_2_3 c0 fallback
  | 4 => lookup_5_3_5_2_4 c0 fallback
  | 5 => lookup_5_3_5_2_5 c0 fallback
  | 6 => lookup_5_3_5_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_3_5_3_2 c0 fallback
  | 3 => lookup_5_3_5_3_3 c0 fallback
  | 4 => lookup_5_3_5_3_4 c0 fallback
  | 5 => lookup_5_3_5_3_5 c0 fallback
  | 6 => lookup_5_3_5_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_3_5_4_2 c0 fallback
  | 3 => lookup_5_3_5_4_3 c0 fallback
  | 4 => lookup_5_3_5_4_4 c0 fallback
  | 5 => lookup_5_3_5_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_3_5_5_1 c0 fallback
  | 2 => lookup_5_3_5_5_2 c0 fallback
  | 3 => lookup_5_3_5_5_3 c0 fallback
  | 4 => lookup_5_3_5_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_5_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_3_5_6_1 c0 fallback
  | 2 => lookup_5_3_5_6_2 c0 fallback
  | 3 => lookup_5_3_5_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_6_0 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_3_6_0_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_3_6_1_3 c0 fallback
  | 4 => lookup_5_3_6_1_4 c0 fallback
  | 5 => lookup_5_3_6_1_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_3_6_2_2 c0 fallback
  | 3 => lookup_5_3_6_2_3 c0 fallback
  | 4 => lookup_5_3_6_2_4 c0 fallback
  | 5 => lookup_5_3_6_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_3_6_3_1 c0 fallback
  | 2 => lookup_5_3_6_3_2 c0 fallback
  | 3 => lookup_5_3_6_3_3 c0 fallback
  | 4 => lookup_5_3_6_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_3_6_4_1 c0 fallback
  | 2 => lookup_5_3_6_4_2 c0 fallback
  | 3 => lookup_5_3_6_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 0 => lookup_5_3_6_5_0 c0 fallback
  | 1 => lookup_5_3_6_5_1 c0 fallback
  | 2 => lookup_5_3_6_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_7_0 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_3_7_0_3 c0 fallback
  | 4 => lookup_5_3_7_0_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_7_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_3_7_1_2 c0 fallback
  | 3 => lookup_5_3_7_1_3 c0 fallback
  | 4 => lookup_5_3_7_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_3_7_2_1 c0 fallback
  | 2 => lookup_5_3_7_2_2 c0 fallback
  | 3 => lookup_5_3_7_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 0 => lookup_5_3_7_3_0 c0 fallback
  | 1 => lookup_5_3_7_3_1 c0 fallback
  | 2 => lookup_5_3_7_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_7_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 0 => lookup_5_3_7_4_0 c0 fallback
  | 1 => lookup_5_3_7_4_1 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_5_4_1_5_7 c0 fallback
  | 8 => lookup_5_4_1_5_8 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_4_1_6_6 c0 fallback
  | 7 => lookup_5_4_1_6_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_1_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_4_1_7_5 c0 fallback
  | 6 => lookup_5_4_1_7_6 c0 fallback
  | 7 => lookup_5_4_1_7_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_1_8 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_4_1_8_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_5_4_2_3_7 c0 fallback
  | 8 => lookup_5_4_2_3_8 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_4_2_4_5 c0 fallback
  | 6 => lookup_5_4_2_4_6 c0 fallback
  | 7 => lookup_5_4_2_4_7 c0 fallback
  | 8 => lookup_5_4_2_4_8 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_4_2_5_4 c0 fallback
  | 5 => lookup_5_4_2_5_5 c0 fallback
  | 6 => lookup_5_4_2_5_6 c0 fallback
  | 7 => lookup_5_4_2_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_4_2_6_4 c0 fallback
  | 5 => lookup_5_4_2_6_5 c0 fallback
  | 6 => lookup_5_4_2_6_6 c0 fallback
  | 7 => lookup_5_4_2_6_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_4_2_7_3 c0 fallback
  | 4 => lookup_5_4_2_7_4 c0 fallback
  | 5 => lookup_5_4_2_7_5 c0 fallback
  | 6 => lookup_5_4_2_7_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_2_8 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_4_2_8_3 c0 fallback
  | 4 => lookup_5_4_2_8_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_4_3_2_6 c0 fallback
  | 7 => lookup_5_4_3_2_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_4_3_3_4 c0 fallback
  | 5 => lookup_5_4_3_3_5 c0 fallback
  | 6 => lookup_5_4_3_3_6 c0 fallback
  | 7 => lookup_5_4_3_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_4_3_4_3 c0 fallback
  | 4 => lookup_5_4_3_4_4 c0 fallback
  | 5 => lookup_5_4_3_4_5 c0 fallback
  | 6 => lookup_5_4_3_4_6 c0 fallback
  | 7 => lookup_5_4_3_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_4_3_5_3 c0 fallback
  | 4 => lookup_5_4_3_5_4 c0 fallback
  | 5 => lookup_5_4_3_5_5 c0 fallback
  | 6 => lookup_5_4_3_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_4_3_6_2 c0 fallback
  | 3 => lookup_5_4_3_6_3 c0 fallback
  | 4 => lookup_5_4_3_6_4 c0 fallback
  | 5 => lookup_5_4_3_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_3_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_4_3_7_2 c0 fallback
  | 3 => lookup_5_4_3_7_3 c0 fallback
  | 4 => lookup_5_4_3_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_4_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_4_4_1_5 c0 fallback
  | 6 => lookup_5_4_4_1_6 c0 fallback
  | 7 => lookup_5_4_4_1_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_4_4_2_4 c0 fallback
  | 5 => lookup_5_4_4_2_5 c0 fallback
  | 6 => lookup_5_4_4_2_6 c0 fallback
  | 7 => lookup_5_4_4_2_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_4_4_3_3 c0 fallback
  | 4 => lookup_5_4_4_3_4 c0 fallback
  | 5 => lookup_5_4_4_3_5 c0 fallback
  | 6 => lookup_5_4_4_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_4_4_4_2 c0 fallback
  | 3 => lookup_5_4_4_4_3 c0 fallback
  | 4 => lookup_5_4_4_4_4 c0 fallback
  | 5 => lookup_5_4_4_4_5 c0 fallback
  | 6 => lookup_5_4_4_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_4_4_5_1 c0 fallback
  | 2 => lookup_5_4_4_5_2 c0 fallback
  | 3 => lookup_5_4_4_5_3 c0 fallback
  | 4 => lookup_5_4_4_5_4 c0 fallback
  | 5 => lookup_5_4_4_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_4_4_6_1 c0 fallback
  | 2 => lookup_5_4_4_6_2 c0 fallback
  | 3 => lookup_5_4_4_6_3 c0 fallback
  | 4 => lookup_5_4_4_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_4_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_4_4_7_1 c0 fallback
  | 2 => lookup_5_4_4_7_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_5_0 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_4_5_0_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_4_5_1_3 c0 fallback
  | 4 => lookup_5_4_5_1_4 c0 fallback
  | 5 => lookup_5_4_5_1_5 c0 fallback
  | 6 => lookup_5_4_5_1_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_4_5_2_2 c0 fallback
  | 3 => lookup_5_4_5_2_3 c0 fallback
  | 4 => lookup_5_4_5_2_4 c0 fallback
  | 5 => lookup_5_4_5_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_4_5_3_1 c0 fallback
  | 2 => lookup_5_4_5_3_2 c0 fallback
  | 3 => lookup_5_4_5_3_3 c0 fallback
  | 4 => lookup_5_4_5_3_4 c0 fallback
  | 5 => lookup_5_4_5_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_4_5_4_1 c0 fallback
  | 2 => lookup_5_4_5_4_2 c0 fallback
  | 3 => lookup_5_4_5_4_3 c0 fallback
  | 4 => lookup_5_4_5_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 0 => lookup_5_4_5_5_0 c0 fallback
  | 1 => lookup_5_4_5_5_1 c0 fallback
  | 2 => lookup_5_4_5_5_2 c0 fallback
  | 3 => lookup_5_4_5_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_5_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_4_5_6_1 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_6_0 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_4_6_0_3 c0 fallback
  | 4 => lookup_5_4_6_0_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_4_6_1_2 c0 fallback
  | 3 => lookup_5_4_6_1_3 c0 fallback
  | 4 => lookup_5_4_6_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_4_6_2_1 c0 fallback
  | 2 => lookup_5_4_6_2_2 c0 fallback
  | 3 => lookup_5_4_6_2_3 c0 fallback
  | 4 => lookup_5_4_6_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 0 => lookup_5_4_6_3_0 c0 fallback
  | 1 => lookup_5_4_6_3_1 c0 fallback
  | 2 => lookup_5_4_6_3_2 c0 fallback
  | 3 => lookup_5_4_6_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 0 => lookup_5_4_6_4_0 c0 fallback
  | 1 => lookup_5_4_6_4_1 c0 fallback
  | 2 => lookup_5_4_6_4_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_7_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_4_7_1_1 c0 fallback
  | 2 => lookup_5_4_7_1_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_4_7_2_1 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_0_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_5_5_0_6_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_0_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_5_0_7_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_1_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_5_1_4_6 c0 fallback
  | 7 => lookup_5_5_1_4_7 c0 fallback
  | 8 => lookup_5_5_1_4_8 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_5_1_5_5 c0 fallback
  | 6 => lookup_5_5_1_5_6 c0 fallback
  | 7 => lookup_5_5_1_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_5_1_6_4 c0 fallback
  | 5 => lookup_5_5_1_6_5 c0 fallback
  | 6 => lookup_5_5_1_6_6 c0 fallback
  | 7 => lookup_5_5_1_6_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_1_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_5_1_7_4 c0 fallback
  | 5 => lookup_5_5_1_7_5 c0 fallback
  | 6 => lookup_5_5_1_7_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_1_8 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_5_1_8_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_2_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_5_5_2_2_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_5_2_3_5 c0 fallback
  | 6 => lookup_5_5_2_3_6 c0 fallback
  | 7 => lookup_5_5_2_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_5_2_4_4 c0 fallback
  | 5 => lookup_5_5_2_4_5 c0 fallback
  | 6 => lookup_5_5_2_4_6 c0 fallback
  | 7 => lookup_5_5_2_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_5_2_5_3 c0 fallback
  | 4 => lookup_5_5_2_5_4 c0 fallback
  | 5 => lookup_5_5_2_5_5 c0 fallback
  | 6 => lookup_5_5_2_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_5_2_6_3 c0 fallback
  | 4 => lookup_5_5_2_6_4 c0 fallback
  | 5 => lookup_5_5_2_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_5_2_7_2 c0 fallback
  | 3 => lookup_5_5_2_7_3 c0 fallback
  | 4 => lookup_5_5_2_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_3_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_5_3_1_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_5_3_2_4 c0 fallback
  | 5 => lookup_5_5_3_2_5 c0 fallback
  | 6 => lookup_5_5_3_2_6 c0 fallback
  | 7 => lookup_5_5_3_2_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_5_3_3_3 c0 fallback
  | 4 => lookup_5_5_3_3_4 c0 fallback
  | 5 => lookup_5_5_3_3_5 c0 fallback
  | 6 => lookup_5_5_3_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_5_3_4_2 c0 fallback
  | 3 => lookup_5_5_3_4_3 c0 fallback
  | 4 => lookup_5_5_3_4_4 c0 fallback
  | 5 => lookup_5_5_3_4_5 c0 fallback
  | 6 => lookup_5_5_3_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_5_3_5_2 c0 fallback
  | 3 => lookup_5_5_3_5_3 c0 fallback
  | 4 => lookup_5_5_3_5_4 c0 fallback
  | 5 => lookup_5_5_3_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_5_3_6_1 c0 fallback
  | 2 => lookup_5_5_3_6_2 c0 fallback
  | 3 => lookup_5_5_3_6_3 c0 fallback
  | 4 => lookup_5_5_3_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_3_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_5_3_7_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_4_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_5_4_1_4 c0 fallback
  | 5 => lookup_5_5_4_1_5 c0 fallback
  | 6 => lookup_5_5_4_1_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_5_4_2_3 c0 fallback
  | 4 => lookup_5_5_4_2_4 c0 fallback
  | 5 => lookup_5_5_4_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_5_4_3_2 c0 fallback
  | 3 => lookup_5_5_4_3_3 c0 fallback
  | 4 => lookup_5_5_4_3_4 c0 fallback
  | 5 => lookup_5_5_4_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_5_4_4_1 c0 fallback
  | 2 => lookup_5_5_4_4_2 c0 fallback
  | 3 => lookup_5_5_4_4_3 c0 fallback
  | 4 => lookup_5_5_4_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_5_4_5_1 c0 fallback
  | 2 => lookup_5_5_4_5_2 c0 fallback
  | 3 => lookup_5_5_4_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_5_4_6_1 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_5_0 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_5_5_0_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_5_5_1_2 c0 fallback
  | 3 => lookup_5_5_5_1_3 c0 fallback
  | 4 => lookup_5_5_5_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_5_5_2_1 c0 fallback
  | 2 => lookup_5_5_5_2_2 c0 fallback
  | 3 => lookup_5_5_5_2_3 c0 fallback
  | 4 => lookup_5_5_5_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_5_5_3_1 c0 fallback
  | 2 => lookup_5_5_5_3_2 c0 fallback
  | 3 => lookup_5_5_5_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 0 => lookup_5_5_5_4_0 c0 fallback
  | 1 => lookup_5_5_5_4_1 c0 fallback
  | 2 => lookup_5_5_5_4_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_5_6_1_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_5_6_2_1 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_0_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_6_0_5_6 c0 fallback
  | 7 => lookup_5_6_0_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_0_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_6_0_6_5 c0 fallback
  | 6 => lookup_5_6_0_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_0_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_6_0_7_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_1_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_6_1_3_6 c0 fallback
  | 7 => lookup_5_6_1_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_1_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_6_1_4_5 c0 fallback
  | 6 => lookup_5_6_1_4_6 c0 fallback
  | 7 => lookup_5_6_1_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_6_1_5_4 c0 fallback
  | 5 => lookup_5_6_1_5_5 c0 fallback
  | 6 => lookup_5_6_1_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_6_1_6_3 c0 fallback
  | 4 => lookup_5_6_1_6_4 c0 fallback
  | 5 => lookup_5_6_1_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_1_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_6_1_7_3 c0 fallback
  | 4 => lookup_5_6_1_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_2_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_6_2_2_5 c0 fallback
  | 6 => lookup_5_6_2_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_6_2_3_4 c0 fallback
  | 5 => lookup_5_6_2_3_5 c0 fallback
  | 6 => lookup_5_6_2_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_6_2_4_3 c0 fallback
  | 4 => lookup_5_6_2_4_4 c0 fallback
  | 5 => lookup_5_6_2_4_5 c0 fallback
  | 6 => lookup_5_6_2_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_6_2_5_2 c0 fallback
  | 3 => lookup_5_6_2_5_3 c0 fallback
  | 4 => lookup_5_6_2_5_4 c0 fallback
  | 5 => lookup_5_6_2_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_6_2_6_2 c0 fallback
  | 3 => lookup_5_6_2_6_3 c0 fallback
  | 4 => lookup_5_6_2_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_3_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_6_3_1_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_6_3_2_3 c0 fallback
  | 4 => lookup_5_6_3_2_4 c0 fallback
  | 5 => lookup_5_6_3_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_6_3_3_2 c0 fallback
  | 3 => lookup_5_6_3_3_3 c0 fallback
  | 4 => lookup_5_6_3_3_4 c0 fallback
  | 5 => lookup_5_6_3_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_6_3_4_2 c0 fallback
  | 3 => lookup_5_6_3_4_3 c0 fallback
  | 4 => lookup_5_6_3_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_6_3_5_1 c0 fallback
  | 2 => lookup_5_6_3_5_2 c0 fallback
  | 3 => lookup_5_6_3_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_4_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_6_4_1_3 c0 fallback
  | 4 => lookup_5_6_4_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_6_4_2_2 c0 fallback
  | 3 => lookup_5_6_4_2_3 c0 fallback
  | 4 => lookup_5_6_4_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_6_4_3_1 c0 fallback
  | 2 => lookup_5_6_4_3_2 c0 fallback
  | 3 => lookup_5_6_4_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_6_4_4_1 c0 fallback
  | 2 => lookup_5_6_4_4_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_7_1_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_7_1_4_4 c0 fallback
  | 5 => lookup_5_7_1_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_7_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_7_1_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_7_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_7_2_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_7_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_7_2_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_0_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_0_6_4_4 c0 fallback
  | 5 => lookup_6_0_6_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_0_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_0_6_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_0_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_0_7_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_0_7_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_0_7_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_6_1_4_4_6 c0 fallback
  | 7 => lookup_6_1_4_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_1_4_5_5 c0 fallback
  | 6 => lookup_6_1_4_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_1_4_6_4 c0 fallback
  | 5 => lookup_6_1_4_6_5 c0 fallback
  | 6 => lookup_6_1_4_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_4_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_1_4_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_1_5_3_5 c0 fallback
  | 6 => lookup_6_1_5_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_1_5_4_4 c0 fallback
  | 5 => lookup_6_1_5_4_5 c0 fallback
  | 6 => lookup_6_1_5_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_1_5_5_3 c0 fallback
  | 4 => lookup_6_1_5_5_4 c0 fallback
  | 5 => lookup_6_1_5_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_5_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_1_5_6_3 c0 fallback
  | 4 => lookup_6_1_5_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_1_6_2_4 c0 fallback
  | 5 => lookup_6_1_6_2_5 c0 fallback
  | 6 => lookup_6_1_6_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_1_6_3_3 c0 fallback
  | 4 => lookup_6_1_6_3_4 c0 fallback
  | 5 => lookup_6_1_6_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_1_6_4_2 c0 fallback
  | 3 => lookup_6_1_6_4_3 c0 fallback
  | 4 => lookup_6_1_6_4_4 c0 fallback
  | 5 => lookup_6_1_6_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_1_6_5_2 c0 fallback
  | 3 => lookup_6_1_6_5_3 c0 fallback
  | 4 => lookup_6_1_6_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_6_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_1_6_6_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_7_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_1_7_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_1_7_2_3 c0 fallback
  | 4 => lookup_6_1_7_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_1_7_3_2 c0 fallback
  | 3 => lookup_6_1_7_3_3 c0 fallback
  | 4 => lookup_6_1_7_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_7_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_6_1_7_4_1 c0 fallback
  | 2 => lookup_6_1_7_4_2 c0 fallback
  | 3 => lookup_6_1_7_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_8_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_1_8_2_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_6_2_2_6_6 c0 fallback
  | 7 => lookup_6_2_2_6_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_6_2_2_7_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_6_2_3_4_6 c0 fallback
  | 7 => lookup_6_2_3_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_2_3_5_5 c0 fallback
  | 6 => lookup_6_2_3_5_6 c0 fallback
  | 7 => lookup_6_2_3_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_2_3_6_4 c0 fallback
  | 5 => lookup_6_2_3_6_5 c0 fallback
  | 6 => lookup_6_2_3_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_3_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_2_3_7_4 c0 fallback
  | 5 => lookup_6_2_3_7_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_6_2_4_2_6 c0 fallback
  | 7 => lookup_6_2_4_2_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_2_4_3_5 c0 fallback
  | 6 => lookup_6_2_4_3_6 c0 fallback
  | 7 => lookup_6_2_4_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_2_4_4_4 c0 fallback
  | 5 => lookup_6_2_4_4_5 c0 fallback
  | 6 => lookup_6_2_4_4_6 c0 fallback
  | 7 => lookup_6_2_4_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_2_4_5_3 c0 fallback
  | 4 => lookup_6_2_4_5_4 c0 fallback
  | 5 => lookup_6_2_4_5_5 c0 fallback
  | 6 => lookup_6_2_4_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_2_4_6_2 c0 fallback
  | 3 => lookup_6_2_4_6_3 c0 fallback
  | 4 => lookup_6_2_4_6_4 c0 fallback
  | 5 => lookup_6_2_4_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_4_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_2_4_7_2 c0 fallback
  | 3 => lookup_6_2_4_7_3 c0 fallback
  | 4 => lookup_6_2_4_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_6_2_5_1_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_2_5_2_4 c0 fallback
  | 5 => lookup_6_2_5_2_5 c0 fallback
  | 6 => lookup_6_2_5_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_2_5_3_3 c0 fallback
  | 4 => lookup_6_2_5_3_4 c0 fallback
  | 5 => lookup_6_2_5_3_5 c0 fallback
  | 6 => lookup_6_2_5_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_2_5_4_2 c0 fallback
  | 3 => lookup_6_2_5_4_3 c0 fallback
  | 4 => lookup_6_2_5_4_4 c0 fallback
  | 5 => lookup_6_2_5_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_2_5_5_2 c0 fallback
  | 3 => lookup_6_2_5_5_3 c0 fallback
  | 4 => lookup_6_2_5_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_5_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_6_2_5_6_1 c0 fallback
  | 2 => lookup_6_2_5_6_2 c0 fallback
  | 3 => lookup_6_2_5_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_2_6_1_4 c0 fallback
  | 5 => lookup_6_2_6_1_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_2_6_2_2 c0 fallback
  | 3 => lookup_6_2_6_2_3 c0 fallback
  | 4 => lookup_6_2_6_2_4 c0 fallback
  | 5 => lookup_6_2_6_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_2_6_3_2 c0 fallback
  | 3 => lookup_6_2_6_3_3 c0 fallback
  | 4 => lookup_6_2_6_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_6_2_6_4_1 c0 fallback
  | 2 => lookup_6_2_6_4_2 c0 fallback
  | 3 => lookup_6_2_6_4_3 c0 fallback
  | 4 => lookup_6_2_6_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_6_2_6_5_1 c0 fallback
  | 2 => lookup_6_2_6_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_7_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_2_7_1_2 c0 fallback
  | 3 => lookup_6_2_7_1_3 c0 fallback
  | 4 => lookup_6_2_7_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_6_2_7_2_1 c0 fallback
  | 2 => lookup_6_2_7_2_2 c0 fallback
  | 3 => lookup_6_2_7_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_6_2_7_3_1 c0 fallback
  | 2 => lookup_6_2_7_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_7_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_6_2_7_4_1 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_6_3_1_6_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_1_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_6_3_1_7_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_6_3_2_4_6 c0 fallback
  | 7 => lookup_6_3_2_4_7 c0 fallback
  | 8 => lookup_6_3_2_4_8 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_3_2_5_5 c0 fallback
  | 6 => lookup_6_3_2_5_6 c0 fallback
  | 7 => lookup_6_3_2_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_3_2_6_4 c0 fallback
  | 5 => lookup_6_3_2_6_5 c0 fallback
  | 6 => lookup_6_3_2_6_6 c0 fallback
  | 7 => lookup_6_3_2_6_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_3_2_7_4 c0 fallback
  | 5 => lookup_6_3_2_7_5 c0 fallback
  | 6 => lookup_6_3_2_7_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_2_8 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_3_2_8_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_6_3_3_2_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_3_3_3_5 c0 fallback
  | 6 => lookup_6_3_3_3_6 c0 fallback
  | 7 => lookup_6_3_3_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_3_3_4_4 c0 fallback
  | 5 => lookup_6_3_3_4_5 c0 fallback
  | 6 => lookup_6_3_3_4_6 c0 fallback
  | 7 => lookup_6_3_3_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_3_3_5_3 c0 fallback
  | 4 => lookup_6_3_3_5_4 c0 fallback
  | 5 => lookup_6_3_3_5_5 c0 fallback
  | 6 => lookup_6_3_3_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_3_3_6_3 c0 fallback
  | 4 => lookup_6_3_3_6_4 c0 fallback
  | 5 => lookup_6_3_3_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_3_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_3_3_7_2 c0 fallback
  | 3 => lookup_6_3_3_7_3 c0 fallback
  | 4 => lookup_6_3_3_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_4_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_6_3_4_1_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_3_4_2_4 c0 fallback
  | 5 => lookup_6_3_4_2_5 c0 fallback
  | 6 => lookup_6_3_4_2_6 c0 fallback
  | 7 => lookup_6_3_4_2_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_3_4_3_3 c0 fallback
  | 4 => lookup_6_3_4_3_4 c0 fallback
  | 5 => lookup_6_3_4_3_5 c0 fallback
  | 6 => lookup_6_3_4_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_3_4_4_2 c0 fallback
  | 3 => lookup_6_3_4_4_3 c0 fallback
  | 4 => lookup_6_3_4_4_4 c0 fallback
  | 5 => lookup_6_3_4_4_5 c0 fallback
  | 6 => lookup_6_3_4_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_3_4_5_2 c0 fallback
  | 3 => lookup_6_3_4_5_3 c0 fallback
  | 4 => lookup_6_3_4_5_4 c0 fallback
  | 5 => lookup_6_3_4_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_6_3_4_6_1 c0 fallback
  | 2 => lookup_6_3_4_6_2 c0 fallback
  | 3 => lookup_6_3_4_6_3 c0 fallback
  | 4 => lookup_6_3_4_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_4_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_3_4_7_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_3_5_1_4 c0 fallback
  | 5 => lookup_6_3_5_1_5 c0 fallback
  | 6 => lookup_6_3_5_1_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_3_5_2_3 c0 fallback
  | 4 => lookup_6_3_5_2_4 c0 fallback
  | 5 => lookup_6_3_5_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_3_5_3_2 c0 fallback
  | 3 => lookup_6_3_5_3_3 c0 fallback
  | 4 => lookup_6_3_5_3_4 c0 fallback
  | 5 => lookup_6_3_5_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_6_3_5_4_1 c0 fallback
  | 2 => lookup_6_3_5_4_2 c0 fallback
  | 3 => lookup_6_3_5_4_3 c0 fallback
  | 4 => lookup_6_3_5_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_6_3_5_5_1 c0 fallback
  | 2 => lookup_6_3_5_5_2 c0 fallback
  | 3 => lookup_6_3_5_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_5_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_6_3_5_6_1 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_6_0 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_3_6_0_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_3_6_1_2 c0 fallback
  | 3 => lookup_6_3_6_1_3 c0 fallback
  | 4 => lookup_6_3_6_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_6_3_6_2_1 c0 fallback
  | 2 => lookup_6_3_6_2_2 c0 fallback
  | 3 => lookup_6_3_6_2_3 c0 fallback
  | 4 => lookup_6_3_6_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_6_3_6_3_1 c0 fallback
  | 2 => lookup_6_3_6_3_2 c0 fallback
  | 3 => lookup_6_3_6_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 0 => lookup_6_3_6_4_0 c0 fallback
  | 1 => lookup_6_3_6_4_1 c0 fallback
  | 2 => lookup_6_3_6_4_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_7_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_3_7_1_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_6_3_7_2_1 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_1_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_6_4_1_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_6_4_1_5_6 c0 fallback
  | 7 => lookup_6_4_1_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_4_1_6_5 c0 fallback
  | 6 => lookup_6_4_1_6_6 c0 fallback
  | 7 => lookup_6_4_1_6_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_1_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_4_1_7_4 c0 fallback
  | 5 => lookup_6_4_1_7_5 c0 fallback
  | 6 => lookup_6_4_1_7_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_6_4_2_3_6 c0 fallback
  | 7 => lookup_6_4_2_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_4_2_4_4 c0 fallback
  | 5 => lookup_6_4_2_4_5 c0 fallback
  | 6 => lookup_6_4_2_4_6 c0 fallback
  | 7 => lookup_6_4_2_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_4_2_5_4 c0 fallback
  | 5 => lookup_6_4_2_5_5 c0 fallback
  | 6 => lookup_6_4_2_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_4_2_6_3 c0 fallback
  | 4 => lookup_6_4_2_6_4 c0 fallback
  | 5 => lookup_6_4_2_6_5 c0 fallback
  | 6 => lookup_6_4_2_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_4_2_7_3 c0 fallback
  | 4 => lookup_6_4_2_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_4_3_2_5 c0 fallback
  | 6 => lookup_6_4_3_2_6 c0 fallback
  | 7 => lookup_6_4_3_2_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_4_3_3_4 c0 fallback
  | 5 => lookup_6_4_3_3_5 c0 fallback
  | 6 => lookup_6_4_3_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_4_3_4_3 c0 fallback
  | 4 => lookup_6_4_3_4_4 c0 fallback
  | 5 => lookup_6_4_3_4_5 c0 fallback
  | 6 => lookup_6_4_3_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_4_3_5_2 c0 fallback
  | 3 => lookup_6_4_3_5_3 c0 fallback
  | 4 => lookup_6_4_3_5_4 c0 fallback
  | 5 => lookup_6_4_3_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_4_3_6_2 c0 fallback
  | 3 => lookup_6_4_3_6_3 c0 fallback
  | 4 => lookup_6_4_3_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_3_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_4_3_7_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_4_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_4_4_1_4 c0 fallback
  | 5 => lookup_6_4_4_1_5 c0 fallback
  | 6 => lookup_6_4_4_1_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_4_4_2_3 c0 fallback
  | 4 => lookup_6_4_4_2_4 c0 fallback
  | 5 => lookup_6_4_4_2_5 c0 fallback
  | 6 => lookup_6_4_4_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_4_4_3_2 c0 fallback
  | 3 => lookup_6_4_4_3_3 c0 fallback
  | 4 => lookup_6_4_4_3_4 c0 fallback
  | 5 => lookup_6_4_4_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_6_4_4_4_1 c0 fallback
  | 2 => lookup_6_4_4_4_2 c0 fallback
  | 3 => lookup_6_4_4_4_3 c0 fallback
  | 4 => lookup_6_4_4_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_6_4_4_5_1 c0 fallback
  | 2 => lookup_6_4_4_5_2 c0 fallback
  | 3 => lookup_6_4_4_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_6_4_4_6_1 c0 fallback
  | 2 => lookup_6_4_4_6_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_4_5_1_3 c0 fallback
  | 4 => lookup_6_4_5_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_4_5_2_2 c0 fallback
  | 3 => lookup_6_4_5_2_3 c0 fallback
  | 4 => lookup_6_4_5_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_6_4_5_3_1 c0 fallback
  | 2 => lookup_6_4_5_3_2 c0 fallback
  | 3 => lookup_6_4_5_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_6_4_5_4_1 c0 fallback
  | 2 => lookup_6_4_5_4_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_4_6_1_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_6_4_6_2_1 c0 fallback
  | 2 => lookup_6_4_6_2_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_0_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_6_5_0_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_1_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_5_1_4_5 c0 fallback
  | 6 => lookup_6_5_1_4_6 c0 fallback
  | 7 => lookup_6_5_1_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_5_1_5_4 c0 fallback
  | 5 => lookup_6_5_1_5_5 c0 fallback
  | 6 => lookup_6_5_1_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_5_1_6_4 c0 fallback
  | 5 => lookup_6_5_1_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_1_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_5_1_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_2_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_6_5_2_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_5_2_3_4 c0 fallback
  | 5 => lookup_6_5_2_3_5 c0 fallback
  | 6 => lookup_6_5_2_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_5_2_4_3 c0 fallback
  | 4 => lookup_6_5_2_4_4 c0 fallback
  | 5 => lookup_6_5_2_4_5 c0 fallback
  | 6 => lookup_6_5_2_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_5_2_5_3 c0 fallback
  | 4 => lookup_6_5_2_5_4 c0 fallback
  | 5 => lookup_6_5_2_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_5_2_6_2 c0 fallback
  | 3 => lookup_6_5_2_6_3 c0 fallback
  | 4 => lookup_6_5_2_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_5_3_2_4 c0 fallback
  | 5 => lookup_6_5_3_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_5_3_3_3 c0 fallback
  | 4 => lookup_6_5_3_3_4 c0 fallback
  | 5 => lookup_6_5_3_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_5_3_4_2 c0 fallback
  | 3 => lookup_6_5_3_4_3 c0 fallback
  | 4 => lookup_6_5_3_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_5_3_5_2 c0 fallback
  | 3 => lookup_6_5_3_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_4_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_5_4_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_5_4_2_2 c0 fallback
  | 3 => lookup_6_5_4_2_3 c0 fallback
  | 4 => lookup_6_5_4_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_5_4_3_2 c0 fallback
  | 3 => lookup_6_5_4_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_6_5_4_4_1 c0 fallback
  | 2 => lookup_6_5_4_4_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_6_1_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_6_1_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_6_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_6_1_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_6_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_6_2_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_6_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_6_2_4_3 c0 fallback
  | 4 => lookup_6_6_2_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_0_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_7_0_5_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_0_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_0_5_5_4 c0 fallback
  | 5 => lookup_7_0_5_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_0_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_0_6_3_4 c0 fallback
  | 5 => lookup_7_0_6_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_0_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_0_6_4_3 c0 fallback
  | 4 => lookup_7_0_6_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_0_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_0_6_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_0_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_0_7_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_1_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_7_1_3_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_1_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_7_1_3_6_5 c0 fallback
  | 6 => lookup_7_1_3_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_1_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_7_1_4_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_1_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_7_1_4_4_5 c0 fallback
  | 6 => lookup_7_1_4_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_1_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_1_4_5_4 c0 fallback
  | 5 => lookup_7_1_4_5_5 c0 fallback
  | 6 => lookup_7_1_4_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_1_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_1_4_6_3 c0 fallback
  | 4 => lookup_7_1_4_6_4 c0 fallback
  | 5 => lookup_7_1_4_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_1_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_7_1_5_2_5 c0 fallback
  | 6 => lookup_7_1_5_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_1_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_1_5_3_4 c0 fallback
  | 5 => lookup_7_1_5_3_5 c0 fallback
  | 6 => lookup_7_1_5_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_1_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_1_5_4_3 c0 fallback
  | 4 => lookup_7_1_5_4_4 c0 fallback
  | 5 => lookup_7_1_5_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_1_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_1_5_5_2 c0 fallback
  | 3 => lookup_7_1_5_5_3 c0 fallback
  | 4 => lookup_7_1_5_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_1_5_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_1_5_6_2 c0 fallback
  | 3 => lookup_7_1_5_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_1_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_1_6_2_3 c0 fallback
  | 4 => lookup_7_1_6_2_4 c0 fallback
  | 5 => lookup_7_1_6_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_1_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_1_6_3_2 c0 fallback
  | 3 => lookup_7_1_6_3_3 c0 fallback
  | 4 => lookup_7_1_6_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_1_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_1_6_4_2 c0 fallback
  | 3 => lookup_7_1_6_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_1_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_1_6_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_1_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_1_7_2_2 c0 fallback
  | 3 => lookup_7_1_7_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_1_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_1_7_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_7_2_2_5_6 c0 fallback
  | 7 => lookup_7_2_2_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_7_2_2_6_5 c0 fallback
  | 6 => lookup_7_2_2_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_7_2_2_7_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_7_2_3_3_6 c0 fallback
  | 7 => lookup_7_2_3_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_7_2_3_4_5 c0 fallback
  | 6 => lookup_7_2_3_4_6 c0 fallback
  | 7 => lookup_7_2_3_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_2_3_5_4 c0 fallback
  | 5 => lookup_7_2_3_5_5 c0 fallback
  | 6 => lookup_7_2_3_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_2_3_6_3 c0 fallback
  | 4 => lookup_7_2_3_6_4 c0 fallback
  | 5 => lookup_7_2_3_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_3_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_2_3_7_3 c0 fallback
  | 4 => lookup_7_2_3_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_7_2_4_2_5 c0 fallback
  | 6 => lookup_7_2_4_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_2_4_3_4 c0 fallback
  | 5 => lookup_7_2_4_3_5 c0 fallback
  | 6 => lookup_7_2_4_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_2_4_4_3 c0 fallback
  | 4 => lookup_7_2_4_4_4 c0 fallback
  | 5 => lookup_7_2_4_4_5 c0 fallback
  | 6 => lookup_7_2_4_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_2_4_5_2 c0 fallback
  | 3 => lookup_7_2_4_5_3 c0 fallback
  | 4 => lookup_7_2_4_5_4 c0 fallback
  | 5 => lookup_7_2_4_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_2_4_6_2 c0 fallback
  | 3 => lookup_7_2_4_6_3 c0 fallback
  | 4 => lookup_7_2_4_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_7_2_5_1_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_2_5_2_3 c0 fallback
  | 4 => lookup_7_2_5_2_4 c0 fallback
  | 5 => lookup_7_2_5_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_2_5_3_2 c0 fallback
  | 3 => lookup_7_2_5_3_3 c0 fallback
  | 4 => lookup_7_2_5_3_4 c0 fallback
  | 5 => lookup_7_2_5_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_2_5_4_2 c0 fallback
  | 3 => lookup_7_2_5_4_3 c0 fallback
  | 4 => lookup_7_2_5_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_7_2_5_5_1 c0 fallback
  | 2 => lookup_7_2_5_5_2 c0 fallback
  | 3 => lookup_7_2_5_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_2_6_1_3 c0 fallback
  | 4 => lookup_7_2_6_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_2_6_2_2 c0 fallback
  | 3 => lookup_7_2_6_2_3 c0 fallback
  | 4 => lookup_7_2_6_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_7_2_6_3_1 c0 fallback
  | 2 => lookup_7_2_6_3_2 c0 fallback
  | 3 => lookup_7_2_6_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_7_2_6_4_1 c0 fallback
  | 2 => lookup_7_2_6_4_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_7_3_1_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_7_3_2_4_5 c0 fallback
  | 6 => lookup_7_3_2_4_6 c0 fallback
  | 7 => lookup_7_3_2_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_3_2_5_4 c0 fallback
  | 5 => lookup_7_3_2_5_5 c0 fallback
  | 6 => lookup_7_3_2_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_3_2_6_4 c0 fallback
  | 5 => lookup_7_3_2_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_3_2_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_7_3_3_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_3_3_3_4 c0 fallback
  | 5 => lookup_7_3_3_3_5 c0 fallback
  | 6 => lookup_7_3_3_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_3_3_4_3 c0 fallback
  | 4 => lookup_7_3_3_4_4 c0 fallback
  | 5 => lookup_7_3_3_4_5 c0 fallback
  | 6 => lookup_7_3_3_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_3_3_5_3 c0 fallback
  | 4 => lookup_7_3_3_5_4 c0 fallback
  | 5 => lookup_7_3_3_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_3_3_6_2 c0 fallback
  | 3 => lookup_7_3_3_6_3 c0 fallback
  | 4 => lookup_7_3_3_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_3_4_2_4 c0 fallback
  | 5 => lookup_7_3_4_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_3_4_3_3 c0 fallback
  | 4 => lookup_7_3_4_3_4 c0 fallback
  | 5 => lookup_7_3_4_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_3_4_4_2 c0 fallback
  | 3 => lookup_7_3_4_4_3 c0 fallback
  | 4 => lookup_7_3_4_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_3_4_5_2 c0 fallback
  | 3 => lookup_7_3_4_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_3_5_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_3_5_2_2 c0 fallback
  | 3 => lookup_7_3_5_2_3 c0 fallback
  | 4 => lookup_7_3_5_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_3_5_3_2 c0 fallback
  | 3 => lookup_7_3_5_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_7_3_5_4_1 c0 fallback
  | 2 => lookup_7_3_5_4_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_4_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_7_4_1_5_5 c0 fallback
  | 6 => lookup_7_4_1_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_4_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_7_4_1_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_4_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_7_4_2_3_5 c0 fallback
  | 6 => lookup_7_4_2_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_4_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_4_2_4_4 c0 fallback
  | 5 => lookup_7_4_2_4_5 c0 fallback
  | 6 => lookup_7_4_2_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_4_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_4_2_5_3 c0 fallback
  | 4 => lookup_7_4_2_5_4 c0 fallback
  | 5 => lookup_7_4_2_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_4_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_4_2_6_3 c0 fallback
  | 4 => lookup_7_4_2_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_4_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_7_4_3_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_4_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_4_3_3_3 c0 fallback
  | 4 => lookup_7_4_3_3_4 c0 fallback
  | 5 => lookup_7_4_3_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_4_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_4_3_4_3 c0 fallback
  | 4 => lookup_7_4_3_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_4_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_4_3_5_2 c0 fallback
  | 3 => lookup_7_4_3_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_4_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_4_4_2_3 c0 fallback
  | 4 => lookup_7_4_4_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_4_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_4_4_3_2 c0 fallback
  | 3 => lookup_7_4_4_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_4_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_4_4_4_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_8_1_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_8_1_4_4_4 c0 fallback
  | 5 => lookup_8_1_4_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_8_1_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_8_1_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_8_1_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_8_1_5_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_8_1_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_8_1_5_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_8_2_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_8_2_3_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_8_2_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_8_2_3_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_8_2_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_8_2_4_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_8_2_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_8_2_4_4_3 c0 fallback
  | 4 => lookup_8_2_4_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_2_4_5_4 c0 c1 fallback
  | 5 => lookup_2_4_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_4_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_2_4_6_3 c0 c1 fallback
  | 4 => lookup_2_4_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_5_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_2_5_3_5 c0 c1 fallback
  | 6 => lookup_2_5_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_5_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_2_5_4_3 c0 c1 fallback
  | 4 => lookup_2_5_4_4 c0 c1 fallback
  | 5 => lookup_2_5_4_5 c0 c1 fallback
  | 6 => lookup_2_5_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_5_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_2_5_5_2 c0 c1 fallback
  | 3 => lookup_2_5_5_3 c0 c1 fallback
  | 4 => lookup_2_5_5_4 c0 c1 fallback
  | 5 => lookup_2_5_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_5_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_2_5_6_2 c0 c1 fallback
  | 3 => lookup_2_5_6_3 c0 c1 fallback
  | 4 => lookup_2_5_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_6_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_2_6_2_5 c0 c1 fallback
  | 6 => lookup_2_6_2_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_6_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_2_6_3_3 c0 c1 fallback
  | 4 => lookup_2_6_3_4 c0 c1 fallback
  | 5 => lookup_2_6_3_5 c0 c1 fallback
  | 6 => lookup_2_6_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_6_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_2_6_4_2 c0 c1 fallback
  | 3 => lookup_2_6_4_3 c0 c1 fallback
  | 4 => lookup_2_6_4_4 c0 c1 fallback
  | 5 => lookup_2_6_4_5 c0 c1 fallback
  | 6 => lookup_2_6_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_6_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_2_6_5_2 c0 c1 fallback
  | 3 => lookup_2_6_5_3 c0 c1 fallback
  | 4 => lookup_2_6_5_4 c0 c1 fallback
  | 5 => lookup_2_6_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_6_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_2_6_6_2 c0 c1 fallback
  | 3 => lookup_2_6_6_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_7_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_2_7_2_4 c0 c1 fallback
  | 5 => lookup_2_7_2_5 c0 c1 fallback
  | 6 => lookup_2_7_2_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_7_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_2_7_3_3 c0 c1 fallback
  | 4 => lookup_2_7_3_4 c0 c1 fallback
  | 5 => lookup_2_7_3_5 c0 c1 fallback
  | 6 => lookup_2_7_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_7_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_2_7_4_2 c0 c1 fallback
  | 3 => lookup_2_7_4_3 c0 c1 fallback
  | 4 => lookup_2_7_4_4 c0 c1 fallback
  | 5 => lookup_2_7_4_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_7_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_2_7_5_2 c0 c1 fallback
  | 3 => lookup_2_7_5_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_8_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_2_8_2_4 c0 c1 fallback
  | 5 => lookup_2_8_2_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_8_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_2_8_3_3 c0 c1 fallback
  | 4 => lookup_2_8_3_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_3_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_3_3_4_5 c0 c1 fallback
  | 6 => lookup_3_3_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_3_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_3_3_5_3 c0 c1 fallback
  | 4 => lookup_3_3_5_4 c0 c1 fallback
  | 5 => lookup_3_3_5_5 c0 c1 fallback
  | 6 => lookup_3_3_5_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_3_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_3_3_6_2 c0 c1 fallback
  | 3 => lookup_3_3_6_3 c0 c1 fallback
  | 4 => lookup_3_3_6_4 c0 c1 fallback
  | 5 => lookup_3_3_6_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_3_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_3_3_7_2 c0 c1 fallback
  | 3 => lookup_3_3_7_3 c0 c1 fallback
  | 4 => lookup_3_3_7_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_4_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_3_4_3_4 c0 c1 fallback
  | 5 => lookup_3_4_3_5 c0 c1 fallback
  | 6 => lookup_3_4_3_6 c0 c1 fallback
  | 7 => lookup_3_4_3_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_4_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_3_4_4_3 c0 c1 fallback
  | 4 => lookup_3_4_4_4 c0 c1 fallback
  | 5 => lookup_3_4_4_5 c0 c1 fallback
  | 6 => lookup_3_4_4_6 c0 c1 fallback
  | 7 => lookup_3_4_4_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_4_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_3_4_5_2 c0 c1 fallback
  | 3 => lookup_3_4_5_3 c0 c1 fallback
  | 4 => lookup_3_4_5_4 c0 c1 fallback
  | 5 => lookup_3_4_5_5 c0 c1 fallback
  | 6 => lookup_3_4_5_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_4_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_3_4_6_1 c0 c1 fallback
  | 2 => lookup_3_4_6_2 c0 c1 fallback
  | 3 => lookup_3_4_6_3 c0 c1 fallback
  | 4 => lookup_3_4_6_4 c0 c1 fallback
  | 5 => lookup_3_4_6_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_4_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_3_4_7_1 c0 c1 fallback
  | 2 => lookup_3_4_7_2 c0 c1 fallback
  | 3 => lookup_3_4_7_3 c0 c1 fallback
  | 4 => lookup_3_4_7_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_5_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_3_5_2_4 c0 c1 fallback
  | 5 => lookup_3_5_2_5 c0 c1 fallback
  | 6 => lookup_3_5_2_6 c0 c1 fallback
  | 7 => lookup_3_5_2_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_5_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_3_5_3_3 c0 c1 fallback
  | 4 => lookup_3_5_3_4 c0 c1 fallback
  | 5 => lookup_3_5_3_5 c0 c1 fallback
  | 6 => lookup_3_5_3_6 c0 c1 fallback
  | 7 => lookup_3_5_3_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_5_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_3_5_4_2 c0 c1 fallback
  | 3 => lookup_3_5_4_3 c0 c1 fallback
  | 4 => lookup_3_5_4_4 c0 c1 fallback
  | 5 => lookup_3_5_4_5 c0 c1 fallback
  | 6 => lookup_3_5_4_6 c0 c1 fallback
  | 7 => lookup_3_5_4_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_5_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_3_5_5_1 c0 c1 fallback
  | 2 => lookup_3_5_5_2 c0 c1 fallback
  | 3 => lookup_3_5_5_3 c0 c1 fallback
  | 4 => lookup_3_5_5_4 c0 c1 fallback
  | 5 => lookup_3_5_5_5 c0 c1 fallback
  | 6 => lookup_3_5_5_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_5_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_3_5_6_1 c0 c1 fallback
  | 2 => lookup_3_5_6_2 c0 c1 fallback
  | 3 => lookup_3_5_6_3 c0 c1 fallback
  | 4 => lookup_3_5_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_5_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_3_5_7_1 c0 c1 fallback
  | 2 => lookup_3_5_7_2 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_6_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_3_6_1_5 c0 c1 fallback
  | 6 => lookup_3_6_1_6 c0 c1 fallback
  | 7 => lookup_3_6_1_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_6_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_3_6_2_3 c0 c1 fallback
  | 4 => lookup_3_6_2_4 c0 c1 fallback
  | 5 => lookup_3_6_2_5 c0 c1 fallback
  | 6 => lookup_3_6_2_6 c0 c1 fallback
  | 7 => lookup_3_6_2_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_6_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_3_6_3_2 c0 c1 fallback
  | 3 => lookup_3_6_3_3 c0 c1 fallback
  | 4 => lookup_3_6_3_4 c0 c1 fallback
  | 5 => lookup_3_6_3_5 c0 c1 fallback
  | 6 => lookup_3_6_3_6 c0 c1 fallback
  | 7 => lookup_3_6_3_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_6_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_3_6_4_1 c0 c1 fallback
  | 2 => lookup_3_6_4_2 c0 c1 fallback
  | 3 => lookup_3_6_4_3 c0 c1 fallback
  | 4 => lookup_3_6_4_4 c0 c1 fallback
  | 5 => lookup_3_6_4_5 c0 c1 fallback
  | 6 => lookup_3_6_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_6_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_3_6_5_1 c0 c1 fallback
  | 2 => lookup_3_6_5_2 c0 c1 fallback
  | 3 => lookup_3_6_5_3 c0 c1 fallback
  | 4 => lookup_3_6_5_4 c0 c1 fallback
  | 5 => lookup_3_6_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_6_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_3_6_6_1 c0 c1 fallback
  | 2 => lookup_3_6_6_2 c0 c1 fallback
  | 3 => lookup_3_6_6_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_7_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_3_7_1_4 c0 c1 fallback
  | 5 => lookup_3_7_1_5 c0 c1 fallback
  | 6 => lookup_3_7_1_6 c0 c1 fallback
  | 7 => lookup_3_7_1_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_7_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_3_7_2_3 c0 c1 fallback
  | 4 => lookup_3_7_2_4 c0 c1 fallback
  | 5 => lookup_3_7_2_5 c0 c1 fallback
  | 6 => lookup_3_7_2_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_7_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_3_7_3_2 c0 c1 fallback
  | 3 => lookup_3_7_3_3 c0 c1 fallback
  | 4 => lookup_3_7_3_4 c0 c1 fallback
  | 5 => lookup_3_7_3_5 c0 c1 fallback
  | 6 => lookup_3_7_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_7_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_3_7_4_1 c0 c1 fallback
  | 2 => lookup_3_7_4_2 c0 c1 fallback
  | 3 => lookup_3_7_4_3 c0 c1 fallback
  | 4 => lookup_3_7_4_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_7_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_3_7_5_2 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_8_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_3_8_1_4 c0 c1 fallback
  | 5 => lookup_3_8_1_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_8_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_3_8_2_3 c0 c1 fallback
  | 4 => lookup_3_8_2_4 c0 c1 fallback
  | 5 => lookup_3_8_2_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_8_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_3_8_3_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_2_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_4_2_4_5 c0 c1 fallback
  | 6 => lookup_4_2_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_2_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_4_2_5_3 c0 c1 fallback
  | 4 => lookup_4_2_5_4 c0 c1 fallback
  | 5 => lookup_4_2_5_5 c0 c1 fallback
  | 6 => lookup_4_2_5_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_2_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_4_2_6_2 c0 c1 fallback
  | 3 => lookup_4_2_6_3 c0 c1 fallback
  | 4 => lookup_4_2_6_4 c0 c1 fallback
  | 5 => lookup_4_2_6_5 c0 c1 fallback
  | 6 => lookup_4_2_6_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_2_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_4_2_7_2 c0 c1 fallback
  | 3 => lookup_4_2_7_3 c0 c1 fallback
  | 4 => lookup_4_2_7_4 c0 c1 fallback
  | 5 => lookup_4_2_7_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_2_8 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_4_2_8_2 c0 c1 fallback
  | 3 => lookup_4_2_8_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_3_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_4_3_3_4 c0 c1 fallback
  | 5 => lookup_4_3_3_5 c0 c1 fallback
  | 6 => lookup_4_3_3_6 c0 c1 fallback
  | 7 => lookup_4_3_3_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_3_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_4_3_4_3 c0 c1 fallback
  | 4 => lookup_4_3_4_4 c0 c1 fallback
  | 5 => lookup_4_3_4_5 c0 c1 fallback
  | 6 => lookup_4_3_4_6 c0 c1 fallback
  | 7 => lookup_4_3_4_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_3_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_4_3_5_2 c0 c1 fallback
  | 3 => lookup_4_3_5_3 c0 c1 fallback
  | 4 => lookup_4_3_5_4 c0 c1 fallback
  | 5 => lookup_4_3_5_5 c0 c1 fallback
  | 6 => lookup_4_3_5_6 c0 c1 fallback
  | 7 => lookup_4_3_5_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_3_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_4_3_6_1 c0 c1 fallback
  | 2 => lookup_4_3_6_2 c0 c1 fallback
  | 3 => lookup_4_3_6_3 c0 c1 fallback
  | 4 => lookup_4_3_6_4 c0 c1 fallback
  | 5 => lookup_4_3_6_5 c0 c1 fallback
  | 6 => lookup_4_3_6_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_3_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_4_3_7_1 c0 c1 fallback
  | 2 => lookup_4_3_7_2 c0 c1 fallback
  | 3 => lookup_4_3_7_3 c0 c1 fallback
  | 4 => lookup_4_3_7_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_3_8 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_4_3_8_1 c0 c1 fallback
  | 2 => lookup_4_3_8_2 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_4_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_4_4_2_4 c0 c1 fallback
  | 5 => lookup_4_4_2_5 c0 c1 fallback
  | 6 => lookup_4_4_2_6 c0 c1 fallback
  | 7 => lookup_4_4_2_7 c0 c1 fallback
  | 8 => lookup_4_4_2_8 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_4_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_4_4_3_3 c0 c1 fallback
  | 4 => lookup_4_4_3_4 c0 c1 fallback
  | 5 => lookup_4_4_3_5 c0 c1 fallback
  | 6 => lookup_4_4_3_6 c0 c1 fallback
  | 7 => lookup_4_4_3_7 c0 c1 fallback
  | 8 => lookup_4_4_3_8 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_4_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_4_4_4_2 c0 c1 fallback
  | 3 => lookup_4_4_4_3 c0 c1 fallback
  | 4 => lookup_4_4_4_4 c0 c1 fallback
  | 5 => lookup_4_4_4_5 c0 c1 fallback
  | 6 => lookup_4_4_4_6 c0 c1 fallback
  | 7 => lookup_4_4_4_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_4_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_4_4_5_1 c0 c1 fallback
  | 2 => lookup_4_4_5_2 c0 c1 fallback
  | 3 => lookup_4_4_5_3 c0 c1 fallback
  | 4 => lookup_4_4_5_4 c0 c1 fallback
  | 5 => lookup_4_4_5_5 c0 c1 fallback
  | 6 => lookup_4_4_5_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_4_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 0 => lookup_4_4_6_0 c0 c1 fallback
  | 1 => lookup_4_4_6_1 c0 c1 fallback
  | 2 => lookup_4_4_6_2 c0 c1 fallback
  | 3 => lookup_4_4_6_3 c0 c1 fallback
  | 4 => lookup_4_4_6_4 c0 c1 fallback
  | 5 => lookup_4_4_6_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_4_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 0 => lookup_4_4_7_0 c0 c1 fallback
  | 1 => lookup_4_4_7_1 c0 c1 fallback
  | 2 => lookup_4_4_7_2 c0 c1 fallback
  | 3 => lookup_4_4_7_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_5_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_4_5_1_5 c0 c1 fallback
  | 6 => lookup_4_5_1_6 c0 c1 fallback
  | 7 => lookup_4_5_1_7 c0 c1 fallback
  | 8 => lookup_4_5_1_8 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_5_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_4_5_2_3 c0 c1 fallback
  | 4 => lookup_4_5_2_4 c0 c1 fallback
  | 5 => lookup_4_5_2_5 c0 c1 fallback
  | 6 => lookup_4_5_2_6 c0 c1 fallback
  | 7 => lookup_4_5_2_7 c0 c1 fallback
  | 8 => lookup_4_5_2_8 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_5_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_4_5_3_2 c0 c1 fallback
  | 3 => lookup_4_5_3_3 c0 c1 fallback
  | 4 => lookup_4_5_3_4 c0 c1 fallback
  | 5 => lookup_4_5_3_5 c0 c1 fallback
  | 6 => lookup_4_5_3_6 c0 c1 fallback
  | 7 => lookup_4_5_3_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_5_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_4_5_4_1 c0 c1 fallback
  | 2 => lookup_4_5_4_2 c0 c1 fallback
  | 3 => lookup_4_5_4_3 c0 c1 fallback
  | 4 => lookup_4_5_4_4 c0 c1 fallback
  | 5 => lookup_4_5_4_5 c0 c1 fallback
  | 6 => lookup_4_5_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_5_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 0 => lookup_4_5_5_0 c0 c1 fallback
  | 1 => lookup_4_5_5_1 c0 c1 fallback
  | 2 => lookup_4_5_5_2 c0 c1 fallback
  | 3 => lookup_4_5_5_3 c0 c1 fallback
  | 4 => lookup_4_5_5_4 c0 c1 fallback
  | 5 => lookup_4_5_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_5_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 0 => lookup_4_5_6_0 c0 c1 fallback
  | 1 => lookup_4_5_6_1 c0 c1 fallback
  | 2 => lookup_4_5_6_2 c0 c1 fallback
  | 3 => lookup_4_5_6_3 c0 c1 fallback
  | 4 => lookup_4_5_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_6_0 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 6 => lookup_4_6_0_6 c0 c1 fallback
  | 7 => lookup_4_6_0_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_6_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_4_6_1_4 c0 c1 fallback
  | 5 => lookup_4_6_1_5 c0 c1 fallback
  | 6 => lookup_4_6_1_6 c0 c1 fallback
  | 7 => lookup_4_6_1_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_6_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_4_6_2_2 c0 c1 fallback
  | 3 => lookup_4_6_2_3 c0 c1 fallback
  | 4 => lookup_4_6_2_4 c0 c1 fallback
  | 5 => lookup_4_6_2_5 c0 c1 fallback
  | 6 => lookup_4_6_2_6 c0 c1 fallback
  | 7 => lookup_4_6_2_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_6_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_4_6_3_1 c0 c1 fallback
  | 2 => lookup_4_6_3_2 c0 c1 fallback
  | 3 => lookup_4_6_3_3 c0 c1 fallback
  | 4 => lookup_4_6_3_4 c0 c1 fallback
  | 5 => lookup_4_6_3_5 c0 c1 fallback
  | 6 => lookup_4_6_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_6_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_4_6_4_1 c0 c1 fallback
  | 2 => lookup_4_6_4_2 c0 c1 fallback
  | 3 => lookup_4_6_4_3 c0 c1 fallback
  | 4 => lookup_4_6_4_4 c0 c1 fallback
  | 5 => lookup_4_6_4_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_6_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_4_6_5_1 c0 c1 fallback
  | 2 => lookup_4_6_5_2 c0 c1 fallback
  | 3 => lookup_4_6_5_3 c0 c1 fallback
  | 4 => lookup_4_6_5_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_7_0 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_4_7_0_5 c0 c1 fallback
  | 6 => lookup_4_7_0_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_7_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_4_7_1_3 c0 c1 fallback
  | 4 => lookup_4_7_1_4 c0 c1 fallback
  | 5 => lookup_4_7_1_5 c0 c1 fallback
  | 6 => lookup_4_7_1_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_7_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_4_7_2_2 c0 c1 fallback
  | 3 => lookup_4_7_2_3 c0 c1 fallback
  | 4 => lookup_4_7_2_4 c0 c1 fallback
  | 5 => lookup_4_7_2_5 c0 c1 fallback
  | 6 => lookup_4_7_2_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_7_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_4_7_3_2 c0 c1 fallback
  | 3 => lookup_4_7_3_3 c0 c1 fallback
  | 4 => lookup_4_7_3_4 c0 c1 fallback
  | 5 => lookup_4_7_3_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_7_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_4_7_4_2 c0 c1 fallback
  | 3 => lookup_4_7_4_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_1_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_5_1_5_4 c0 c1 fallback
  | 5 => lookup_5_1_5_5 c0 c1 fallback
  | 6 => lookup_5_1_5_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_1_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_5_1_6_3 c0 c1 fallback
  | 4 => lookup_5_1_6_4 c0 c1 fallback
  | 5 => lookup_5_1_6_5 c0 c1 fallback
  | 6 => lookup_5_1_6_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_1_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_5_1_7_2 c0 c1 fallback
  | 3 => lookup_5_1_7_3 c0 c1 fallback
  | 4 => lookup_5_1_7_4 c0 c1 fallback
  | 5 => lookup_5_1_7_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_1_8 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_5_1_8_2 c0 c1 fallback
  | 3 => lookup_5_1_8_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_2_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_5_2_3_5 c0 c1 fallback
  | 6 => lookup_5_2_3_6 c0 c1 fallback
  | 7 => lookup_5_2_3_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_2_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_5_2_4_3 c0 c1 fallback
  | 4 => lookup_5_2_4_4 c0 c1 fallback
  | 5 => lookup_5_2_4_5 c0 c1 fallback
  | 6 => lookup_5_2_4_6 c0 c1 fallback
  | 7 => lookup_5_2_4_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_2_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_5_2_5_2 c0 c1 fallback
  | 3 => lookup_5_2_5_3 c0 c1 fallback
  | 4 => lookup_5_2_5_4 c0 c1 fallback
  | 5 => lookup_5_2_5_5 c0 c1 fallback
  | 6 => lookup_5_2_5_6 c0 c1 fallback
  | 7 => lookup_5_2_5_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_2_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_5_2_6_1 c0 c1 fallback
  | 2 => lookup_5_2_6_2 c0 c1 fallback
  | 3 => lookup_5_2_6_3 c0 c1 fallback
  | 4 => lookup_5_2_6_4 c0 c1 fallback
  | 5 => lookup_5_2_6_5 c0 c1 fallback
  | 6 => lookup_5_2_6_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_2_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_5_2_7_1 c0 c1 fallback
  | 2 => lookup_5_2_7_2 c0 c1 fallback
  | 3 => lookup_5_2_7_3 c0 c1 fallback
  | 4 => lookup_5_2_7_4 c0 c1 fallback
  | 5 => lookup_5_2_7_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_2_8 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_5_2_8_1 c0 c1 fallback
  | 2 => lookup_5_2_8_2 c0 c1 fallback
  | 3 => lookup_5_2_8_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_3_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_5_3_2_5 c0 c1 fallback
  | 6 => lookup_5_3_2_6 c0 c1 fallback
  | 7 => lookup_5_3_2_7 c0 c1 fallback
  | 8 => lookup_5_3_2_8 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_3_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_5_3_3_3 c0 c1 fallback
  | 4 => lookup_5_3_3_4 c0 c1 fallback
  | 5 => lookup_5_3_3_5 c0 c1 fallback
  | 6 => lookup_5_3_3_6 c0 c1 fallback
  | 7 => lookup_5_3_3_7 c0 c1 fallback
  | 8 => lookup_5_3_3_8 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_3_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_5_3_4_2 c0 c1 fallback
  | 3 => lookup_5_3_4_3 c0 c1 fallback
  | 4 => lookup_5_3_4_4 c0 c1 fallback
  | 5 => lookup_5_3_4_5 c0 c1 fallback
  | 6 => lookup_5_3_4_6 c0 c1 fallback
  | 7 => lookup_5_3_4_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_3_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_5_3_5_1 c0 c1 fallback
  | 2 => lookup_5_3_5_2 c0 c1 fallback
  | 3 => lookup_5_3_5_3 c0 c1 fallback
  | 4 => lookup_5_3_5_4 c0 c1 fallback
  | 5 => lookup_5_3_5_5 c0 c1 fallback
  | 6 => lookup_5_3_5_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_3_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 0 => lookup_5_3_6_0 c0 c1 fallback
  | 1 => lookup_5_3_6_1 c0 c1 fallback
  | 2 => lookup_5_3_6_2 c0 c1 fallback
  | 3 => lookup_5_3_6_3 c0 c1 fallback
  | 4 => lookup_5_3_6_4 c0 c1 fallback
  | 5 => lookup_5_3_6_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_3_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 0 => lookup_5_3_7_0 c0 c1 fallback
  | 1 => lookup_5_3_7_1 c0 c1 fallback
  | 2 => lookup_5_3_7_2 c0 c1 fallback
  | 3 => lookup_5_3_7_3 c0 c1 fallback
  | 4 => lookup_5_3_7_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_4_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_5_4_1_5 c0 c1 fallback
  | 6 => lookup_5_4_1_6 c0 c1 fallback
  | 7 => lookup_5_4_1_7 c0 c1 fallback
  | 8 => lookup_5_4_1_8 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_4_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_5_4_2_3 c0 c1 fallback
  | 4 => lookup_5_4_2_4 c0 c1 fallback
  | 5 => lookup_5_4_2_5 c0 c1 fallback
  | 6 => lookup_5_4_2_6 c0 c1 fallback
  | 7 => lookup_5_4_2_7 c0 c1 fallback
  | 8 => lookup_5_4_2_8 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_4_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_5_4_3_2 c0 c1 fallback
  | 3 => lookup_5_4_3_3 c0 c1 fallback
  | 4 => lookup_5_4_3_4 c0 c1 fallback
  | 5 => lookup_5_4_3_5 c0 c1 fallback
  | 6 => lookup_5_4_3_6 c0 c1 fallback
  | 7 => lookup_5_4_3_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_4_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_5_4_4_1 c0 c1 fallback
  | 2 => lookup_5_4_4_2 c0 c1 fallback
  | 3 => lookup_5_4_4_3 c0 c1 fallback
  | 4 => lookup_5_4_4_4 c0 c1 fallback
  | 5 => lookup_5_4_4_5 c0 c1 fallback
  | 6 => lookup_5_4_4_6 c0 c1 fallback
  | 7 => lookup_5_4_4_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_4_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 0 => lookup_5_4_5_0 c0 c1 fallback
  | 1 => lookup_5_4_5_1 c0 c1 fallback
  | 2 => lookup_5_4_5_2 c0 c1 fallback
  | 3 => lookup_5_4_5_3 c0 c1 fallback
  | 4 => lookup_5_4_5_4 c0 c1 fallback
  | 5 => lookup_5_4_5_5 c0 c1 fallback
  | 6 => lookup_5_4_5_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_4_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 0 => lookup_5_4_6_0 c0 c1 fallback
  | 1 => lookup_5_4_6_1 c0 c1 fallback
  | 2 => lookup_5_4_6_2 c0 c1 fallback
  | 3 => lookup_5_4_6_3 c0 c1 fallback
  | 4 => lookup_5_4_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_4_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_5_4_7_1 c0 c1 fallback
  | 2 => lookup_5_4_7_2 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_5_0 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 6 => lookup_5_5_0_6 c0 c1 fallback
  | 7 => lookup_5_5_0_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_5_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_5_5_1_4 c0 c1 fallback
  | 5 => lookup_5_5_1_5 c0 c1 fallback
  | 6 => lookup_5_5_1_6 c0 c1 fallback
  | 7 => lookup_5_5_1_7 c0 c1 fallback
  | 8 => lookup_5_5_1_8 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_5_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_5_5_2_2 c0 c1 fallback
  | 3 => lookup_5_5_2_3 c0 c1 fallback
  | 4 => lookup_5_5_2_4 c0 c1 fallback
  | 5 => lookup_5_5_2_5 c0 c1 fallback
  | 6 => lookup_5_5_2_6 c0 c1 fallback
  | 7 => lookup_5_5_2_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_5_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_5_5_3_1 c0 c1 fallback
  | 2 => lookup_5_5_3_2 c0 c1 fallback
  | 3 => lookup_5_5_3_3 c0 c1 fallback
  | 4 => lookup_5_5_3_4 c0 c1 fallback
  | 5 => lookup_5_5_3_5 c0 c1 fallback
  | 6 => lookup_5_5_3_6 c0 c1 fallback
  | 7 => lookup_5_5_3_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_5_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_5_5_4_1 c0 c1 fallback
  | 2 => lookup_5_5_4_2 c0 c1 fallback
  | 3 => lookup_5_5_4_3 c0 c1 fallback
  | 4 => lookup_5_5_4_4 c0 c1 fallback
  | 5 => lookup_5_5_4_5 c0 c1 fallback
  | 6 => lookup_5_5_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_5_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 0 => lookup_5_5_5_0 c0 c1 fallback
  | 1 => lookup_5_5_5_1 c0 c1 fallback
  | 2 => lookup_5_5_5_2 c0 c1 fallback
  | 3 => lookup_5_5_5_3 c0 c1 fallback
  | 4 => lookup_5_5_5_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_5_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_5_5_6_1 c0 c1 fallback
  | 2 => lookup_5_5_6_2 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_6_0 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_5_6_0_5 c0 c1 fallback
  | 6 => lookup_5_6_0_6 c0 c1 fallback
  | 7 => lookup_5_6_0_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_6_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_5_6_1_3 c0 c1 fallback
  | 4 => lookup_5_6_1_4 c0 c1 fallback
  | 5 => lookup_5_6_1_5 c0 c1 fallback
  | 6 => lookup_5_6_1_6 c0 c1 fallback
  | 7 => lookup_5_6_1_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_6_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_5_6_2_2 c0 c1 fallback
  | 3 => lookup_5_6_2_3 c0 c1 fallback
  | 4 => lookup_5_6_2_4 c0 c1 fallback
  | 5 => lookup_5_6_2_5 c0 c1 fallback
  | 6 => lookup_5_6_2_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_6_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_5_6_3_1 c0 c1 fallback
  | 2 => lookup_5_6_3_2 c0 c1 fallback
  | 3 => lookup_5_6_3_3 c0 c1 fallback
  | 4 => lookup_5_6_3_4 c0 c1 fallback
  | 5 => lookup_5_6_3_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_6_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_5_6_4_1 c0 c1 fallback
  | 2 => lookup_5_6_4_2 c0 c1 fallback
  | 3 => lookup_5_6_4_3 c0 c1 fallback
  | 4 => lookup_5_6_4_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_7_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_5_7_1_4 c0 c1 fallback
  | 5 => lookup_5_7_1_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_7_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_5_7_2_3 c0 c1 fallback
  | 4 => lookup_5_7_2_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_0_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_6_0_6_4 c0 c1 fallback
  | 5 => lookup_6_0_6_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_0_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_6_0_7_3 c0 c1 fallback
  | 4 => lookup_6_0_7_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_1_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_6_1_4_4 c0 c1 fallback
  | 5 => lookup_6_1_4_5 c0 c1 fallback
  | 6 => lookup_6_1_4_6 c0 c1 fallback
  | 7 => lookup_6_1_4_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_1_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_6_1_5_3 c0 c1 fallback
  | 4 => lookup_6_1_5_4 c0 c1 fallback
  | 5 => lookup_6_1_5_5 c0 c1 fallback
  | 6 => lookup_6_1_5_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_1_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_6_1_6_2 c0 c1 fallback
  | 3 => lookup_6_1_6_3 c0 c1 fallback
  | 4 => lookup_6_1_6_4 c0 c1 fallback
  | 5 => lookup_6_1_6_5 c0 c1 fallback
  | 6 => lookup_6_1_6_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_1_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_6_1_7_1 c0 c1 fallback
  | 2 => lookup_6_1_7_2 c0 c1 fallback
  | 3 => lookup_6_1_7_3 c0 c1 fallback
  | 4 => lookup_6_1_7_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_1_8 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_6_1_8_2 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_2_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 6 => lookup_6_2_2_6 c0 c1 fallback
  | 7 => lookup_6_2_2_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_2_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_6_2_3_4 c0 c1 fallback
  | 5 => lookup_6_2_3_5 c0 c1 fallback
  | 6 => lookup_6_2_3_6 c0 c1 fallback
  | 7 => lookup_6_2_3_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_2_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_6_2_4_2 c0 c1 fallback
  | 3 => lookup_6_2_4_3 c0 c1 fallback
  | 4 => lookup_6_2_4_4 c0 c1 fallback
  | 5 => lookup_6_2_4_5 c0 c1 fallback
  | 6 => lookup_6_2_4_6 c0 c1 fallback
  | 7 => lookup_6_2_4_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_2_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_6_2_5_1 c0 c1 fallback
  | 2 => lookup_6_2_5_2 c0 c1 fallback
  | 3 => lookup_6_2_5_3 c0 c1 fallback
  | 4 => lookup_6_2_5_4 c0 c1 fallback
  | 5 => lookup_6_2_5_5 c0 c1 fallback
  | 6 => lookup_6_2_5_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_2_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_6_2_6_1 c0 c1 fallback
  | 2 => lookup_6_2_6_2 c0 c1 fallback
  | 3 => lookup_6_2_6_3 c0 c1 fallback
  | 4 => lookup_6_2_6_4 c0 c1 fallback
  | 5 => lookup_6_2_6_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_2_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_6_2_7_1 c0 c1 fallback
  | 2 => lookup_6_2_7_2 c0 c1 fallback
  | 3 => lookup_6_2_7_3 c0 c1 fallback
  | 4 => lookup_6_2_7_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_3_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 6 => lookup_6_3_1_6 c0 c1 fallback
  | 7 => lookup_6_3_1_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_3_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_6_3_2_4 c0 c1 fallback
  | 5 => lookup_6_3_2_5 c0 c1 fallback
  | 6 => lookup_6_3_2_6 c0 c1 fallback
  | 7 => lookup_6_3_2_7 c0 c1 fallback
  | 8 => lookup_6_3_2_8 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_3_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_6_3_3_2 c0 c1 fallback
  | 3 => lookup_6_3_3_3 c0 c1 fallback
  | 4 => lookup_6_3_3_4 c0 c1 fallback
  | 5 => lookup_6_3_3_5 c0 c1 fallback
  | 6 => lookup_6_3_3_6 c0 c1 fallback
  | 7 => lookup_6_3_3_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_3_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_6_3_4_1 c0 c1 fallback
  | 2 => lookup_6_3_4_2 c0 c1 fallback
  | 3 => lookup_6_3_4_3 c0 c1 fallback
  | 4 => lookup_6_3_4_4 c0 c1 fallback
  | 5 => lookup_6_3_4_5 c0 c1 fallback
  | 6 => lookup_6_3_4_6 c0 c1 fallback
  | 7 => lookup_6_3_4_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_3_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_6_3_5_1 c0 c1 fallback
  | 2 => lookup_6_3_5_2 c0 c1 fallback
  | 3 => lookup_6_3_5_3 c0 c1 fallback
  | 4 => lookup_6_3_5_4 c0 c1 fallback
  | 5 => lookup_6_3_5_5 c0 c1 fallback
  | 6 => lookup_6_3_5_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_3_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 0 => lookup_6_3_6_0 c0 c1 fallback
  | 1 => lookup_6_3_6_1 c0 c1 fallback
  | 2 => lookup_6_3_6_2 c0 c1 fallback
  | 3 => lookup_6_3_6_3 c0 c1 fallback
  | 4 => lookup_6_3_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_3_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_6_3_7_1 c0 c1 fallback
  | 2 => lookup_6_3_7_2 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_4_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_6_4_1_4 c0 c1 fallback
  | 5 => lookup_6_4_1_5 c0 c1 fallback
  | 6 => lookup_6_4_1_6 c0 c1 fallback
  | 7 => lookup_6_4_1_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_4_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_6_4_2_3 c0 c1 fallback
  | 4 => lookup_6_4_2_4 c0 c1 fallback
  | 5 => lookup_6_4_2_5 c0 c1 fallback
  | 6 => lookup_6_4_2_6 c0 c1 fallback
  | 7 => lookup_6_4_2_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_4_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_6_4_3_2 c0 c1 fallback
  | 3 => lookup_6_4_3_3 c0 c1 fallback
  | 4 => lookup_6_4_3_4 c0 c1 fallback
  | 5 => lookup_6_4_3_5 c0 c1 fallback
  | 6 => lookup_6_4_3_6 c0 c1 fallback
  | 7 => lookup_6_4_3_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_4_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_6_4_4_1 c0 c1 fallback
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
  | 1 => lookup_6_4_6_1 c0 c1 fallback
  | 2 => lookup_6_4_6_2 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_5_0 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 6 => lookup_6_5_0_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_5_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_6_5_1_4 c0 c1 fallback
  | 5 => lookup_6_5_1_5 c0 c1 fallback
  | 6 => lookup_6_5_1_6 c0 c1 fallback
  | 7 => lookup_6_5_1_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_5_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_6_5_2_2 c0 c1 fallback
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
  | 1 => lookup_6_5_4_1 c0 c1 fallback
  | 2 => lookup_6_5_4_2 c0 c1 fallback
  | 3 => lookup_6_5_4_3 c0 c1 fallback
  | 4 => lookup_6_5_4_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_6_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_6_6_1_4 c0 c1 fallback
  | 5 => lookup_6_6_1_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_6_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_6_6_2_3 c0 c1 fallback
  | 4 => lookup_6_6_2_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_0_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_7_0_5_4 c0 c1 fallback
  | 5 => lookup_7_0_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_0_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_7_0_6_3 c0 c1 fallback
  | 4 => lookup_7_0_6_4 c0 c1 fallback
  | 5 => lookup_7_0_6_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_0_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_7_0_7_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_1_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_7_1_3_5 c0 c1 fallback
  | 6 => lookup_7_1_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_1_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_7_1_4_3 c0 c1 fallback
  | 4 => lookup_7_1_4_4 c0 c1 fallback
  | 5 => lookup_7_1_4_5 c0 c1 fallback
  | 6 => lookup_7_1_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_1_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_7_1_5_2 c0 c1 fallback
  | 3 => lookup_7_1_5_3 c0 c1 fallback
  | 4 => lookup_7_1_5_4 c0 c1 fallback
  | 5 => lookup_7_1_5_5 c0 c1 fallback
  | 6 => lookup_7_1_5_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_1_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_7_1_6_2 c0 c1 fallback
  | 3 => lookup_7_1_6_3 c0 c1 fallback
  | 4 => lookup_7_1_6_4 c0 c1 fallback
  | 5 => lookup_7_1_6_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_1_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_7_1_7_2 c0 c1 fallback
  | 3 => lookup_7_1_7_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_2_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_7_2_2_5 c0 c1 fallback
  | 6 => lookup_7_2_2_6 c0 c1 fallback
  | 7 => lookup_7_2_2_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_2_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_7_2_3_3 c0 c1 fallback
  | 4 => lookup_7_2_3_4 c0 c1 fallback
  | 5 => lookup_7_2_3_5 c0 c1 fallback
  | 6 => lookup_7_2_3_6 c0 c1 fallback
  | 7 => lookup_7_2_3_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_2_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_7_2_4_2 c0 c1 fallback
  | 3 => lookup_7_2_4_3 c0 c1 fallback
  | 4 => lookup_7_2_4_4 c0 c1 fallback
  | 5 => lookup_7_2_4_5 c0 c1 fallback
  | 6 => lookup_7_2_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_2_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_7_2_5_1 c0 c1 fallback
  | 2 => lookup_7_2_5_2 c0 c1 fallback
  | 3 => lookup_7_2_5_3 c0 c1 fallback
  | 4 => lookup_7_2_5_4 c0 c1 fallback
  | 5 => lookup_7_2_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_2_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_7_2_6_1 c0 c1 fallback
  | 2 => lookup_7_2_6_2 c0 c1 fallback
  | 3 => lookup_7_2_6_3 c0 c1 fallback
  | 4 => lookup_7_2_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_3_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 6 => lookup_7_3_1_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_3_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_7_3_2_4 c0 c1 fallback
  | 5 => lookup_7_3_2_5 c0 c1 fallback
  | 6 => lookup_7_3_2_6 c0 c1 fallback
  | 7 => lookup_7_3_2_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_3_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_7_3_3_2 c0 c1 fallback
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
  | 1 => lookup_7_3_5_1 c0 c1 fallback
  | 2 => lookup_7_3_5_2 c0 c1 fallback
  | 3 => lookup_7_3_5_3 c0 c1 fallback
  | 4 => lookup_7_3_5_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_4_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_7_4_1_5 c0 c1 fallback
  | 6 => lookup_7_4_1_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_4_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_7_4_2_3 c0 c1 fallback
  | 4 => lookup_7_4_2_4 c0 c1 fallback
  | 5 => lookup_7_4_2_5 c0 c1 fallback
  | 6 => lookup_7_4_2_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_4_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_7_4_3_2 c0 c1 fallback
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

@[reducible] def lookup_8_1_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_8_1_4_4 c0 c1 fallback
  | 5 => lookup_8_1_4_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_8_1_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_8_1_5_3 c0 c1 fallback
  | 4 => lookup_8_1_5_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_8_2_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_8_2_3_4 c0 c1 fallback
  | 5 => lookup_8_2_3_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_8_2_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_8_2_4_3 c0 c1 fallback
  | 4 => lookup_8_2_4_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_4 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 5 => lookup_2_4_5 c0 c1 c2 fallback
  | 6 => lookup_2_4_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_2_5 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_2_5_3 c0 c1 c2 fallback
  | 4 => lookup_2_5_4 c0 c1 c2 fallback
  | 5 => lookup_2_5_5 c0 c1 c2 fallback
  | 6 => lookup_2_5_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_2_6 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_2_6_2 c0 c1 c2 fallback
  | 3 => lookup_2_6_3 c0 c1 c2 fallback
  | 4 => lookup_2_6_4 c0 c1 c2 fallback
  | 5 => lookup_2_6_5 c0 c1 c2 fallback
  | 6 => lookup_2_6_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_2_7 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_2_7_2 c0 c1 c2 fallback
  | 3 => lookup_2_7_3 c0 c1 c2 fallback
  | 4 => lookup_2_7_4 c0 c1 c2 fallback
  | 5 => lookup_2_7_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_2_8 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_2_8_2 c0 c1 c2 fallback
  | 3 => lookup_2_8_3 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_3_3 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 4 => lookup_3_3_4 c0 c1 c2 fallback
  | 5 => lookup_3_3_5 c0 c1 c2 fallback
  | 6 => lookup_3_3_6 c0 c1 c2 fallback
  | 7 => lookup_3_3_7 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_3_4 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_3_4_3 c0 c1 c2 fallback
  | 4 => lookup_3_4_4 c0 c1 c2 fallback
  | 5 => lookup_3_4_5 c0 c1 c2 fallback
  | 6 => lookup_3_4_6 c0 c1 c2 fallback
  | 7 => lookup_3_4_7 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_3_5 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_3_5_2 c0 c1 c2 fallback
  | 3 => lookup_3_5_3 c0 c1 c2 fallback
  | 4 => lookup_3_5_4 c0 c1 c2 fallback
  | 5 => lookup_3_5_5 c0 c1 c2 fallback
  | 6 => lookup_3_5_6 c0 c1 c2 fallback
  | 7 => lookup_3_5_7 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_3_6 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 1 => lookup_3_6_1 c0 c1 c2 fallback
  | 2 => lookup_3_6_2 c0 c1 c2 fallback
  | 3 => lookup_3_6_3 c0 c1 c2 fallback
  | 4 => lookup_3_6_4 c0 c1 c2 fallback
  | 5 => lookup_3_6_5 c0 c1 c2 fallback
  | 6 => lookup_3_6_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_3_7 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 1 => lookup_3_7_1 c0 c1 c2 fallback
  | 2 => lookup_3_7_2 c0 c1 c2 fallback
  | 3 => lookup_3_7_3 c0 c1 c2 fallback
  | 4 => lookup_3_7_4 c0 c1 c2 fallback
  | 5 => lookup_3_7_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_3_8 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 1 => lookup_3_8_1 c0 c1 c2 fallback
  | 2 => lookup_3_8_2 c0 c1 c2 fallback
  | 3 => lookup_3_8_3 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_4_2 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 4 => lookup_4_2_4 c0 c1 c2 fallback
  | 5 => lookup_4_2_5 c0 c1 c2 fallback
  | 6 => lookup_4_2_6 c0 c1 c2 fallback
  | 7 => lookup_4_2_7 c0 c1 c2 fallback
  | 8 => lookup_4_2_8 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_4_3 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_4_3_3 c0 c1 c2 fallback
  | 4 => lookup_4_3_4 c0 c1 c2 fallback
  | 5 => lookup_4_3_5 c0 c1 c2 fallback
  | 6 => lookup_4_3_6 c0 c1 c2 fallback
  | 7 => lookup_4_3_7 c0 c1 c2 fallback
  | 8 => lookup_4_3_8 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_4_4 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_4_4_2 c0 c1 c2 fallback
  | 3 => lookup_4_4_3 c0 c1 c2 fallback
  | 4 => lookup_4_4_4 c0 c1 c2 fallback
  | 5 => lookup_4_4_5 c0 c1 c2 fallback
  | 6 => lookup_4_4_6 c0 c1 c2 fallback
  | 7 => lookup_4_4_7 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_4_5 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 1 => lookup_4_5_1 c0 c1 c2 fallback
  | 2 => lookup_4_5_2 c0 c1 c2 fallback
  | 3 => lookup_4_5_3 c0 c1 c2 fallback
  | 4 => lookup_4_5_4 c0 c1 c2 fallback
  | 5 => lookup_4_5_5 c0 c1 c2 fallback
  | 6 => lookup_4_5_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_4_6 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 0 => lookup_4_6_0 c0 c1 c2 fallback
  | 1 => lookup_4_6_1 c0 c1 c2 fallback
  | 2 => lookup_4_6_2 c0 c1 c2 fallback
  | 3 => lookup_4_6_3 c0 c1 c2 fallback
  | 4 => lookup_4_6_4 c0 c1 c2 fallback
  | 5 => lookup_4_6_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_4_7 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 0 => lookup_4_7_0 c0 c1 c2 fallback
  | 1 => lookup_4_7_1 c0 c1 c2 fallback
  | 2 => lookup_4_7_2 c0 c1 c2 fallback
  | 3 => lookup_4_7_3 c0 c1 c2 fallback
  | 4 => lookup_4_7_4 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_5_1 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 5 => lookup_5_1_5 c0 c1 c2 fallback
  | 6 => lookup_5_1_6 c0 c1 c2 fallback
  | 7 => lookup_5_1_7 c0 c1 c2 fallback
  | 8 => lookup_5_1_8 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_5_2 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_5_2_3 c0 c1 c2 fallback
  | 4 => lookup_5_2_4 c0 c1 c2 fallback
  | 5 => lookup_5_2_5 c0 c1 c2 fallback
  | 6 => lookup_5_2_6 c0 c1 c2 fallback
  | 7 => lookup_5_2_7 c0 c1 c2 fallback
  | 8 => lookup_5_2_8 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_5_3 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_5_3_2 c0 c1 c2 fallback
  | 3 => lookup_5_3_3 c0 c1 c2 fallback
  | 4 => lookup_5_3_4 c0 c1 c2 fallback
  | 5 => lookup_5_3_5 c0 c1 c2 fallback
  | 6 => lookup_5_3_6 c0 c1 c2 fallback
  | 7 => lookup_5_3_7 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_5_4 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 1 => lookup_5_4_1 c0 c1 c2 fallback
  | 2 => lookup_5_4_2 c0 c1 c2 fallback
  | 3 => lookup_5_4_3 c0 c1 c2 fallback
  | 4 => lookup_5_4_4 c0 c1 c2 fallback
  | 5 => lookup_5_4_5 c0 c1 c2 fallback
  | 6 => lookup_5_4_6 c0 c1 c2 fallback
  | 7 => lookup_5_4_7 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_5_5 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 0 => lookup_5_5_0 c0 c1 c2 fallback
  | 1 => lookup_5_5_1 c0 c1 c2 fallback
  | 2 => lookup_5_5_2 c0 c1 c2 fallback
  | 3 => lookup_5_5_3 c0 c1 c2 fallback
  | 4 => lookup_5_5_4 c0 c1 c2 fallback
  | 5 => lookup_5_5_5 c0 c1 c2 fallback
  | 6 => lookup_5_5_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_5_6 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 0 => lookup_5_6_0 c0 c1 c2 fallback
  | 1 => lookup_5_6_1 c0 c1 c2 fallback
  | 2 => lookup_5_6_2 c0 c1 c2 fallback
  | 3 => lookup_5_6_3 c0 c1 c2 fallback
  | 4 => lookup_5_6_4 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_5_7 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 1 => lookup_5_7_1 c0 c1 c2 fallback
  | 2 => lookup_5_7_2 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_6_0 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 6 => lookup_6_0_6 c0 c1 c2 fallback
  | 7 => lookup_6_0_7 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_6_1 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 4 => lookup_6_1_4 c0 c1 c2 fallback
  | 5 => lookup_6_1_5 c0 c1 c2 fallback
  | 6 => lookup_6_1_6 c0 c1 c2 fallback
  | 7 => lookup_6_1_7 c0 c1 c2 fallback
  | 8 => lookup_6_1_8 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_6_2 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_6_2_2 c0 c1 c2 fallback
  | 3 => lookup_6_2_3 c0 c1 c2 fallback
  | 4 => lookup_6_2_4 c0 c1 c2 fallback
  | 5 => lookup_6_2_5 c0 c1 c2 fallback
  | 6 => lookup_6_2_6 c0 c1 c2 fallback
  | 7 => lookup_6_2_7 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_6_3 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 1 => lookup_6_3_1 c0 c1 c2 fallback
  | 2 => lookup_6_3_2 c0 c1 c2 fallback
  | 3 => lookup_6_3_3 c0 c1 c2 fallback
  | 4 => lookup_6_3_4 c0 c1 c2 fallback
  | 5 => lookup_6_3_5 c0 c1 c2 fallback
  | 6 => lookup_6_3_6 c0 c1 c2 fallback
  | 7 => lookup_6_3_7 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_6_4 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 1 => lookup_6_4_1 c0 c1 c2 fallback
  | 2 => lookup_6_4_2 c0 c1 c2 fallback
  | 3 => lookup_6_4_3 c0 c1 c2 fallback
  | 4 => lookup_6_4_4 c0 c1 c2 fallback
  | 5 => lookup_6_4_5 c0 c1 c2 fallback
  | 6 => lookup_6_4_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_6_5 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 0 => lookup_6_5_0 c0 c1 c2 fallback
  | 1 => lookup_6_5_1 c0 c1 c2 fallback
  | 2 => lookup_6_5_2 c0 c1 c2 fallback
  | 3 => lookup_6_5_3 c0 c1 c2 fallback
  | 4 => lookup_6_5_4 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_6_6 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 1 => lookup_6_6_1 c0 c1 c2 fallback
  | 2 => lookup_6_6_2 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_7_0 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 5 => lookup_7_0_5 c0 c1 c2 fallback
  | 6 => lookup_7_0_6 c0 c1 c2 fallback
  | 7 => lookup_7_0_7 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_7_1 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_7_1_3 c0 c1 c2 fallback
  | 4 => lookup_7_1_4 c0 c1 c2 fallback
  | 5 => lookup_7_1_5 c0 c1 c2 fallback
  | 6 => lookup_7_1_6 c0 c1 c2 fallback
  | 7 => lookup_7_1_7 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_7_2 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_7_2_2 c0 c1 c2 fallback
  | 3 => lookup_7_2_3 c0 c1 c2 fallback
  | 4 => lookup_7_2_4 c0 c1 c2 fallback
  | 5 => lookup_7_2_5 c0 c1 c2 fallback
  | 6 => lookup_7_2_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_7_3 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 1 => lookup_7_3_1 c0 c1 c2 fallback
  | 2 => lookup_7_3_2 c0 c1 c2 fallback
  | 3 => lookup_7_3_3 c0 c1 c2 fallback
  | 4 => lookup_7_3_4 c0 c1 c2 fallback
  | 5 => lookup_7_3_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_7_4 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 1 => lookup_7_4_1 c0 c1 c2 fallback
  | 2 => lookup_7_4_2 c0 c1 c2 fallback
  | 3 => lookup_7_4_3 c0 c1 c2 fallback
  | 4 => lookup_7_4_4 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_8_1 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 4 => lookup_8_1_4 c0 c1 c2 fallback
  | 5 => lookup_8_1_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_8_2 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_8_2_3 c0 c1 c2 fallback
  | 4 => lookup_8_2_4 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_2 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 4 => lookup_2_4 c0 c1 c2 c3 fallback
  | 5 => lookup_2_5 c0 c1 c2 c3 fallback
  | 6 => lookup_2_6 c0 c1 c2 c3 fallback
  | 7 => lookup_2_7 c0 c1 c2 c3 fallback
  | 8 => lookup_2_8 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup_3 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 3 => lookup_3_3 c0 c1 c2 c3 fallback
  | 4 => lookup_3_4 c0 c1 c2 c3 fallback
  | 5 => lookup_3_5 c0 c1 c2 c3 fallback
  | 6 => lookup_3_6 c0 c1 c2 c3 fallback
  | 7 => lookup_3_7 c0 c1 c2 c3 fallback
  | 8 => lookup_3_8 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup_4 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 2 => lookup_4_2 c0 c1 c2 c3 fallback
  | 3 => lookup_4_3 c0 c1 c2 c3 fallback
  | 4 => lookup_4_4 c0 c1 c2 c3 fallback
  | 5 => lookup_4_5 c0 c1 c2 c3 fallback
  | 6 => lookup_4_6 c0 c1 c2 c3 fallback
  | 7 => lookup_4_7 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup_5 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 1 => lookup_5_1 c0 c1 c2 c3 fallback
  | 2 => lookup_5_2 c0 c1 c2 c3 fallback
  | 3 => lookup_5_3 c0 c1 c2 c3 fallback
  | 4 => lookup_5_4 c0 c1 c2 c3 fallback
  | 5 => lookup_5_5 c0 c1 c2 c3 fallback
  | 6 => lookup_5_6 c0 c1 c2 c3 fallback
  | 7 => lookup_5_7 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup_6 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 0 => lookup_6_0 c0 c1 c2 c3 fallback
  | 1 => lookup_6_1 c0 c1 c2 c3 fallback
  | 2 => lookup_6_2 c0 c1 c2 c3 fallback
  | 3 => lookup_6_3 c0 c1 c2 c3 fallback
  | 4 => lookup_6_4 c0 c1 c2 c3 fallback
  | 5 => lookup_6_5 c0 c1 c2 c3 fallback
  | 6 => lookup_6_6 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup_7 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 0 => lookup_7_0 c0 c1 c2 c3 fallback
  | 1 => lookup_7_1 c0 c1 c2 c3 fallback
  | 2 => lookup_7_2 c0 c1 c2 c3 fallback
  | 3 => lookup_7_3 c0 c1 c2 c3 fallback
  | 4 => lookup_7_4 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup_8 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 1 => lookup_8_1 c0 c1 c2 c3 fallback
  | 2 => lookup_8_2 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup (c0 c1 c2 c3 c4 c5 : Int) (fallback : Nat) : Nat :=
  match (c5 + 4).toNat with
  | 2 => lookup_2 c0 c1 c2 c3 c4 fallback
  | 3 => lookup_3 c0 c1 c2 c3 c4 fallback
  | 4 => lookup_4 c0 c1 c2 c3 c4 fallback
  | 5 => lookup_5 c0 c1 c2 c3 c4 fallback
  | 6 => lookup_6 c0 c1 c2 c3 c4 fallback
  | 7 => lookup_7 c0 c1 c2 c3 c4 fallback
  | 8 => lookup_8 c0 c1 c2 c3 c4 fallback
  | _ => fallback

end Submission.E8OrbitLookup.Part26
