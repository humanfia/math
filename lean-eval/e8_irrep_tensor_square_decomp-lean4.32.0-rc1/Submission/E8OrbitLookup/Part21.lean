import Submission.E8OrbitLookup.Part18

namespace Submission.E8OrbitLookup.Part21

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

@[reducible] def lookup_0_5_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32646
  | _ => fallback

@[reducible] def lookup_0_6_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34108
  | _ => fallback

@[reducible] def lookup_0_6_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 35526
  | _ => fallback

@[reducible] def lookup_0_6_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50385
  | 5 => 17760
  | _ => fallback

@[reducible] def lookup_0_6_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36895
  | _ => fallback

@[reducible] def lookup_0_6_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35576
  | _ => fallback

@[reducible] def lookup_0_6_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 19158
  | _ => fallback

@[reducible] def lookup_0_6_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36960
  | _ => fallback

@[reducible] def lookup_0_6_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20589
  | _ => fallback

@[reducible] def lookup_0_6_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38286
  | _ => fallback

@[reducible] def lookup_0_7_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38380
  | _ => fallback

@[reducible] def lookup_0_7_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 22041
  | _ => fallback

@[reducible] def lookup_0_7_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39667
  | _ => fallback

@[reducible] def lookup_0_7_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41002
  | _ => fallback

@[reducible] def lookup_0_7_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23469
  | _ => fallback

@[reducible] def lookup_1_3_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34158
  | _ => fallback

@[reducible] def lookup_1_4_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 32790
  | _ => fallback

@[reducible] def lookup_1_4_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48944
  | 5 => 18747
  | _ => fallback

@[reducible] def lookup_1_4_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47978
  | _ => fallback

@[reducible] def lookup_1_4_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34828
  | _ => fallback

@[reducible] def lookup_1_4_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 20161
  | _ => fallback

@[reducible] def lookup_1_4_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48919
  | 4 => 19028
  | _ => fallback

@[reducible] def lookup_1_4_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 34296
  | _ => fallback

@[reducible] def lookup_1_4_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 48891
  | _ => fallback

@[reducible] def lookup_1_4_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36292
  | _ => fallback

@[reducible] def lookup_1_4_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 21615
  | _ => fallback

@[reducible] def lookup_1_4_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 34285
  | _ => fallback

@[reducible] def lookup_1_4_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50214
  | 5 => 17060
  | _ => fallback

@[reducible] def lookup_1_4_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37704
  | 4 => 5910
  | _ => fallback

@[reducible] def lookup_1_4_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36306
  | _ => fallback

@[reducible] def lookup_1_4_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 49769
  | 3 => 18443
  | _ => fallback

@[reducible] def lookup_1_4_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 35769
  | _ => fallback

@[reducible] def lookup_1_4_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49797
  | 6 => 20472
  | _ => fallback

@[reducible] def lookup_1_4_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35781
  | _ => fallback

@[reducible] def lookup_1_4_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37736
  | _ => fallback

@[reducible] def lookup_1_4_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50585
  | 4 => 19871
  | _ => fallback

@[reducible] def lookup_1_4_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49820
  | 5 => 20177
  | _ => fallback

@[reducible] def lookup_1_4_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39113
  | 4 => 6692
  | _ => fallback

@[reducible] def lookup_1_4_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 21942
  | _ => fallback

@[reducible] def lookup_1_4_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 21620
  | _ => fallback

@[reducible] def lookup_1_4_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37226
  | _ => fallback

@[reducible] def lookup_1_4_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23103
  | _ => fallback

@[reducible] def lookup_1_5_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35646
  | _ => fallback

@[reducible] def lookup_1_5_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 49764
  | _ => fallback

@[reducible] def lookup_1_5_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37725
  | _ => fallback

@[reducible] def lookup_1_5_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23098
  | _ => fallback

@[reducible] def lookup_1_5_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 35752
  | _ => fallback

@[reducible] def lookup_1_5_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50990
  | 5 => 18426
  | _ => fallback

@[reducible] def lookup_1_5_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39102
  | 4 => 6681
  | _ => fallback

@[reducible] def lookup_1_5_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37750
  | _ => fallback

@[reducible] def lookup_1_5_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 50579
  | 3 => 19854
  | _ => fallback

@[reducible] def lookup_1_5_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 37208
  | _ => fallback

@[reducible] def lookup_1_5_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 37107
  | _ => fallback

@[reducible] def lookup_1_5_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 37146
  | _ => fallback

@[reducible] def lookup_1_5_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51702
  | 6 => 19781
  | _ => fallback

@[reducible] def lookup_1_5_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40445
  | 5 => 7510
  | _ => fallback

@[reducible] def lookup_1_5_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 50574
  | _ => fallback

@[reducible] def lookup_1_5_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55782
  | 5 => 31549
  | 6 => 7258
  | _ => fallback

@[reducible] def lookup_1_5_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52354
  | 4 => 12923
  | _ => fallback

@[reducible] def lookup_1_5_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 38532
  | 3 => 8399
  | _ => fallback

@[reducible] def lookup_1_5_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51687
  | 5 => 19842
  | _ => fallback

@[reducible] def lookup_1_5_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33057
  | 4 => 5513
  | _ => fallback

@[reducible] def lookup_1_5_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 21241
  | _ => fallback

@[reducible] def lookup_1_5_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37106
  | _ => fallback

@[reducible] def lookup_1_5_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 51324
  | 3 => 21303
  | _ => fallback

@[reducible] def lookup_1_5_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 38568
  | 2 => 8143
  | _ => fallback

@[reducible] def lookup_1_5_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 39158
  | _ => fallback

@[reducible] def lookup_1_5_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51330
  | 5 => 21317
  | _ => fallback

@[reducible] def lookup_1_5_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52337
  | 6 => 21229
  | _ => fallback

@[reducible] def lookup_1_5_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34547
  | 5 => 6225
  | _ => fallback

@[reducible] def lookup_1_5_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 22729
  | _ => fallback

@[reducible] def lookup_1_5_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39134
  | _ => fallback

@[reducible] def lookup_1_5_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52930
  | 4 => 14142
  | _ => fallback

@[reducible] def lookup_1_5_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 40516
  | 3 => 7028
  | _ => fallback

@[reducible] def lookup_1_5_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40461
  | 4 => 7526
  | _ => fallback

@[reducible] def lookup_1_5_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 22715
  | _ => fallback

@[reducible] def lookup_1_5_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38630
  | _ => fallback

@[reducible] def lookup_1_5_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 38531
  | _ => fallback

@[reducible] def lookup_1_5_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52014
  | 5 => 22793
  | _ => fallback

@[reducible] def lookup_1_5_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39950
  | 4 => 9086
  | _ => fallback

@[reducible] def lookup_1_5_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41761
  | 5 => 8420
  | _ => fallback

@[reducible] def lookup_1_5_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24227
  | _ => fallback

@[reducible] def lookup_1_5_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24606
  | _ => fallback

@[reducible] def lookup_1_5_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 39915
  | 3 => 9366
  | _ => fallback

@[reducible] def lookup_1_6_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50610
  | 6 => 21944
  | _ => fallback

@[reducible] def lookup_1_6_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37236
  | _ => fallback

@[reducible] def lookup_1_6_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39146
  | _ => fallback

@[reducible] def lookup_1_6_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51335
  | 4 => 21333
  | _ => fallback

@[reducible] def lookup_1_6_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50632
  | 5 => 21638
  | _ => fallback

@[reducible] def lookup_1_6_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40473
  | 4 => 7538
  | _ => fallback

@[reducible] def lookup_1_6_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 23442
  | _ => fallback

@[reducible] def lookup_1_6_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 23109
  | _ => fallback

@[reducible] def lookup_1_6_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 40506
  | _ => fallback

@[reducible] def lookup_1_6_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52019
  | 5 => 22807
  | _ => fallback

@[reducible] def lookup_1_6_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52918
  | 6 => 22706
  | _ => fallback

@[reducible] def lookup_1_6_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36015
  | 5 => 7020
  | _ => fallback

@[reducible] def lookup_1_6_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24241
  | _ => fallback

@[reducible] def lookup_1_6_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40495
  | _ => fallback

@[reducible] def lookup_1_6_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53456
  | 4 => 15416
  | _ => fallback

@[reducible] def lookup_1_6_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 41822
  | 3 => 7888
  | _ => fallback

@[reducible] def lookup_1_6_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41779
  | 4 => 8438
  | _ => fallback

@[reducible] def lookup_1_6_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 24216
  | _ => fallback

@[reducible] def lookup_1_6_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 51377
  | 7 => 23126
  | _ => fallback

@[reducible] def lookup_1_6_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41790
  | 6 => 8449
  | _ => fallback

@[reducible] def lookup_1_6_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24962
  | _ => fallback

@[reducible] def lookup_1_6_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 41812
  | _ => fallback

@[reducible] def lookup_1_6_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53938
  | 5 => 16735
  | _ => fallback

@[reducible] def lookup_1_6_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43053
  | 4 => 8819
  | _ => fallback

@[reducible] def lookup_1_6_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51357
  | 6 => 23443
  | _ => fallback

@[reducible] def lookup_1_6_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37444
  | 5 => 7859
  | _ => fallback

@[reducible] def lookup_1_6_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 52062
  | 3 => 18100
  | 4 => 2011
  | _ => fallback

@[reducible] def lookup_1_6_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 9416
  | _ => fallback

@[reducible] def lookup_1_6_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52023
  | 4 => 22820
  | _ => fallback

@[reducible] def lookup_1_6_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 43075
  | 3 => 8784
  | _ => fallback

@[reducible] def lookup_1_6_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 24633
  | _ => fallback

@[reducible] def lookup_1_6_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 24961
  | _ => fallback

@[reducible] def lookup_1_6_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 24617
  | _ => fallback

@[reducible] def lookup_1_6_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43043
  | 6 => 9406
  | _ => fallback

@[reducible] def lookup_1_6_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 25744
  | _ => fallback

@[reducible] def lookup_1_6_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52647
  | 5 => 24317
  | _ => fallback

@[reducible] def lookup_1_6_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44255
  | 4 => 9772
  | _ => fallback

@[reducible] def lookup_1_6_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 26141
  | _ => fallback

@[reducible] def lookup_1_6_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38655
  | _ => fallback

@[reducible] def lookup_1_6_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25769
  | _ => fallback

@[reducible] def lookup_1_6_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 10436
  | _ => fallback

@[reducible] def lookup_1_6_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26497
  | _ => fallback

@[reducible] def lookup_1_7_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38646
  | _ => fallback

@[reducible] def lookup_1_7_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24612
  | _ => fallback

@[reducible] def lookup_1_7_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40008
  | _ => fallback

@[reducible] def lookup_1_7_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 39916
  | _ => fallback

@[reducible] def lookup_1_7_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52643
  | 5 => 24304
  | _ => fallback

@[reducible] def lookup_1_7_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41284
  | 4 => 10095
  | _ => fallback

@[reducible] def lookup_1_7_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43026
  | 5 => 9389
  | _ => fallback

@[reducible] def lookup_1_7_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25756
  | _ => fallback

@[reducible] def lookup_1_7_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26132
  | _ => fallback

@[reducible] def lookup_1_7_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 41251
  | 3 => 10397
  | _ => fallback

@[reducible] def lookup_1_7_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 26137
  | _ => fallback

@[reducible] def lookup_1_7_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44239
  | 6 => 10420
  | _ => fallback

@[reducible] def lookup_1_7_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 27287
  | _ => fallback

@[reducible] def lookup_1_7_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53214
  | 5 => 25832
  | _ => fallback

@[reducible] def lookup_1_7_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45389
  | 4 => 10821
  | _ => fallback

@[reducible] def lookup_1_7_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 27672
  | _ => fallback

@[reducible] def lookup_1_7_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40022
  | _ => fallback

@[reducible] def lookup_1_7_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27298
  | _ => fallback

@[reducible] def lookup_1_7_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 11511
  | _ => fallback

@[reducible] def lookup_1_7_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 27668
  | _ => fallback

@[reducible] def lookup_1_7_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42541
  | 5 => 11489
  | _ => fallback

@[reducible] def lookup_1_7_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41338
  | _ => fallback

@[reducible] def lookup_1_7_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28833
  | _ => fallback

@[reducible] def lookup_1_7_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 12643
  | _ => fallback

@[reducible] def lookup_1_7_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42571
  | 4 => 11163
  | _ => fallback

@[reducible] def lookup_1_7_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 29208
  | _ => fallback

@[reducible] def lookup_1_8_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28042
  | _ => fallback

@[reducible] def lookup_2_2_5_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35598
  | _ => fallback

@[reducible] def lookup_2_2_6_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36990
  | _ => fallback

@[reducible] def lookup_2_2_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51145
  | 5 => 19166
  | _ => fallback

@[reducible] def lookup_2_2_6_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38324
  | _ => fallback

@[reducible] def lookup_2_2_6_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37038
  | _ => fallback

@[reducible] def lookup_2_2_6_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 20605
  | _ => fallback

@[reducible] def lookup_2_2_7_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38388
  | _ => fallback

@[reducible] def lookup_2_2_7_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 22065
  | _ => fallback

@[reducible] def lookup_2_2_7_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39675
  | _ => fallback

@[reducible] def lookup_2_3_3_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37059
  | _ => fallback

@[reducible] def lookup_2_3_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 50568
  | _ => fallback

@[reducible] def lookup_2_3_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39129
  | _ => fallback

@[reducible] def lookup_2_3_4_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24601
  | _ => fallback

@[reducible] def lookup_2_3_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 37185
  | _ => fallback

@[reducible] def lookup_2_3_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51708
  | 5 => 19824
  | _ => fallback

@[reducible] def lookup_2_3_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40456
  | 4 => 7521
  | _ => fallback

@[reducible] def lookup_2_3_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 39159
  | _ => fallback

@[reducible] def lookup_2_3_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 51318
  | 3 => 21286
  | _ => fallback

@[reducible] def lookup_2_3_4_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 38606
  | _ => fallback

@[reducible] def lookup_2_3_5_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 38485
  | _ => fallback

@[reducible] def lookup_2_3_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 38524
  | _ => fallback

@[reducible] def lookup_2_3_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52361
  | 6 => 21197
  | _ => fallback

@[reducible] def lookup_2_3_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41756
  | 5 => 8415
  | _ => fallback

@[reducible] def lookup_2_3_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 51313
  | _ => fallback

@[reducible] def lookup_2_3_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55987
  | 5 => 33065
  | 6 => 8141
  | _ => fallback

@[reducible] def lookup_2_3_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52952
  | 4 => 14137
  | _ => fallback

@[reducible] def lookup_2_3_5_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 39870
  | 3 => 9361
  | _ => fallback

@[reducible] def lookup_2_3_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52348
  | 5 => 21274
  | _ => fallback

@[reducible] def lookup_2_3_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34555
  | 4 => 6259
  | _ => fallback

@[reducible] def lookup_2_3_5_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 22681
  | _ => fallback

@[reducible] def lookup_2_3_5_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38484
  | _ => fallback

@[reducible] def lookup_2_3_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 52003
  | 3 => 22763
  | _ => fallback

@[reducible] def lookup_2_3_5_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 39906
  | 2 => 9083
  | _ => fallback

@[reducible] def lookup_2_3_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 40518
  | _ => fallback

@[reducible] def lookup_2_3_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52009
  | 5 => 22777
  | _ => fallback

@[reducible] def lookup_2_3_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52938
  | 6 => 22669
  | _ => fallback

@[reducible] def lookup_2_3_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36023
  | 5 => 7033
  | _ => fallback

@[reducible] def lookup_2_3_6_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24192
  | _ => fallback

@[reducible] def lookup_2_3_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40489
  | _ => fallback

@[reducible] def lookup_2_3_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53475
  | 4 => 15410
  | _ => fallback

@[reducible] def lookup_2_3_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 41832
  | 3 => 7902
  | _ => fallback

@[reducible] def lookup_2_3_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41773
  | 4 => 8432
  | _ => fallback

@[reducible] def lookup_2_3_6_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 24178
  | _ => fallback

@[reducible] def lookup_2_3_7_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39986
  | _ => fallback

@[reducible] def lookup_2_3_7_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 39869
  | _ => fallback

@[reducible] def lookup_2_3_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52633
  | 5 => 24276
  | _ => fallback

@[reducible] def lookup_2_3_7_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41243
  | 4 => 10091
  | _ => fallback

@[reducible] def lookup_2_3_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43020
  | 5 => 9383
  | _ => fallback

@[reducible] def lookup_2_3_7_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25706
  | _ => fallback

@[reducible] def lookup_2_3_7_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26126
  | _ => fallback

@[reducible] def lookup_2_3_7_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 41208
  | 3 => 10391
  | _ => fallback

@[reducible] def lookup_2_4_2_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38416
  | _ => fallback

@[reducible] def lookup_2_4_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51844
  | 5 => 20612
  | _ => fallback

@[reducible] def lookup_2_4_2_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39711
  | _ => fallback

@[reducible] def lookup_2_4_2_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38463
  | _ => fallback

@[reducible] def lookup_2_4_2_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 22079
  | _ => fallback

@[reducible] def lookup_2_4_3_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 39802
  | _ => fallback

@[reducible] def lookup_2_4_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 39841
  | _ => fallback

@[reducible] def lookup_2_4_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52958
  | 6 => 22624
  | _ => fallback

@[reducible] def lookup_2_4_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43015
  | 5 => 9378
  | _ => fallback

@[reducible] def lookup_2_4_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 51998
  | _ => fallback

@[reducible] def lookup_2_4_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56161
  | 5 => 34562
  | 6 => 9081
  | _ => fallback

@[reducible] def lookup_2_4_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53494
  | 4 => 15405
  | _ => fallback

@[reducible] def lookup_2_4_3_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 41142
  | 3 => 10386
  | _ => fallback

@[reducible] def lookup_2_4_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52947
  | 5 => 22754
  | _ => fallback

@[reducible] def lookup_2_4_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36030
  | 4 => 7069
  | _ => fallback

@[reducible] def lookup_2_4_3_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 24130
  | _ => fallback

@[reducible] def lookup_2_4_3_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 39847
  | _ => fallback

@[reducible] def lookup_2_4_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 52627
  | 3 => 24265
  | _ => fallback

@[reducible] def lookup_2_4_3_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 41178
  | 2 => 10088
  | _ => fallback

@[reducible] def lookup_2_4_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 52484
  | 7 => 22087
  | _ => fallback

@[reducible] def lookup_2_4_4_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41053
  | _ => fallback

@[reducible] def lookup_2_4_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 52622
  | _ => fallback

@[reducible] def lookup_2_4_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56308
  | 6 => 36038
  | 7 => 10081
  | _ => fallback

@[reducible] def lookup_2_4_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53981
  | 5 => 16719
  | _ => fallback

@[reducible] def lookup_2_4_4_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42350
  | 4 => 11473
  | _ => fallback

@[reducible] def lookup_2_4_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 41092
  | _ => fallback

@[reducible] def lookup_2_4_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51551
  | 6 => 16658
  | _ => fallback

@[reducible] def lookup_2_4_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56431
  | 4 => 35120
  | 5 => 2628
  | _ => fallback

@[reducible] def lookup_2_4_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 53066
  | 3 => 18080
  | 4 => 1522
  | _ => fallback

@[reducible] def lookup_2_4_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56306
  | 5 => 36037
  | 6 => 10086
  | _ => fallback

@[reducible] def lookup_2_4_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52216
  | 4 => 11088
  | 5 => 1235
  | _ => fallback

@[reducible] def lookup_2_4_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 37483
  | 3 => 3075
  | _ => fallback

@[reducible] def lookup_2_4_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 23589
  | _ => fallback

@[reducible] def lookup_2_4_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52483
  | 5 => 22086
  | _ => fallback

@[reducible] def lookup_2_4_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37474
  | 4 => 7944
  | _ => fallback

@[reducible] def lookup_2_4_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 53195
  | 2 => 18019
  | 3 => 1495
  | _ => fallback

@[reducible] def lookup_2_4_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 11147
  | _ => fallback

@[reducible] def lookup_2_4_4_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 23580
  | _ => fallback

@[reducible] def lookup_2_4_4_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 42386
  | 2 => 11153
  | _ => fallback

@[reducible] def lookup_2_4_5_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 39848
  | _ => fallback

@[reducible] def lookup_2_4_5_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 23581
  | _ => fallback

@[reducible] def lookup_2_4_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 53490
  | 7 => 24256
  | _ => fallback

@[reducible] def lookup_2_4_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37475
  | 6 => 7945
  | _ => fallback

@[reducible] def lookup_2_4_5_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 25654
  | _ => fallback

@[reducible] def lookup_2_4_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56429
  | 6 => 37482
  | 7 => 11145
  | _ => fallback

@[reducible] def lookup_2_4_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52822
  | 5 => 12208
  | 6 => 1482
  | _ => fallback

@[reducible] def lookup_2_4_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38882
  | 4 => 3578
  | _ => fallback

@[reducible] def lookup_2_4_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 25101
  | _ => fallback

@[reducible] def lookup_2_4_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53500
  | 6 => 24118
  | _ => fallback

@[reducible] def lookup_2_4_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56528
  | 4 => 36583
  | 5 => 3063
  | _ => fallback

@[reducible] def lookup_2_4_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 53977
  | 3 => 13393
  | 4 => 724
  | _ => fallback

@[reducible] def lookup_2_4_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 41187
  | 2 => 8881
  | _ => fallback

@[reducible] def lookup_2_4_5_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39801
  | _ => fallback

@[reducible] def lookup_2_4_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53980
  | 4 => 16724
  | _ => fallback

@[reducible] def lookup_2_4_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 38889
  | 3 => 3564
  | _ => fallback

@[reducible] def lookup_2_4_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 25783
  | 2 => 1781
  | _ => fallback

@[reducible] def lookup_2_4_5_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41052
  | _ => fallback

@[reducible] def lookup_2_4_5_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 25640
  | _ => fallback

@[reducible] def lookup_2_4_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 12275
  | _ => fallback

@[reducible] def lookup_2_4_6_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 41186
  | _ => fallback

@[reducible] def lookup_2_4_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53201
  | 6 => 25794
  | _ => fallback

@[reducible] def lookup_2_4_6_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42472
  | 5 => 11156
  | _ => fallback

@[reducible] def lookup_2_4_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 53065
  | 7 => 23588
  | _ => fallback

@[reducible] def lookup_2_4_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38881
  | 6 => 8880
  | _ => fallback

@[reducible] def lookup_2_4_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53711
  | 4 => 19424
  | 5 => 1796
  | _ => fallback

@[reducible] def lookup_2_4_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 12278
  | _ => fallback

@[reducible] def lookup_2_4_6_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 41141
  | _ => fallback

@[reducible] def lookup_2_4_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54414
  | 5 => 18085
  | _ => fallback

@[reducible] def lookup_2_4_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40245
  | 4 => 4122
  | _ => fallback

@[reducible] def lookup_2_4_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 27324
  | 3 => 2123
  | _ => fallback

@[reducible] def lookup_2_4_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44228
  | 5 => 10409
  | _ => fallback

@[reducible] def lookup_2_4_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 53591
  | 3 => 19489
  | 4 => 1825
  | _ => fallback

@[reducible] def lookup_2_4_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 42480
  | 2 => 9878
  | _ => fallback

@[reducible] def lookup_2_4_6_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 42437
  | 3 => 11478
  | _ => fallback

@[reducible] def lookup_2_4_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 25108
  | _ => fallback

@[reducible] def lookup_2_4_7_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 25100
  | _ => fallback

@[reducible] def lookup_2_4_7_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43629
  | 5 => 12285
  | _ => fallback

@[reducible] def lookup_2_4_7_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42349
  | _ => fallback

@[reducible] def lookup_2_4_7_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 27180
  | _ => fallback

@[reducible] def lookup_2_4_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 13462
  | _ => fallback

@[reducible] def lookup_2_4_7_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43594
  | 4 => 12628
  | _ => fallback

@[reducible] def lookup_2_4_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 26636
  | _ => fallback

@[reducible] def lookup_2_5_1_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39773
  | _ => fallback

@[reducible] def lookup_2_5_1_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23566
  | _ => fallback

@[reducible] def lookup_2_5_1_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41017
  | _ => fallback

@[reducible] def lookup_2_5_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 41835
  | _ => fallback

@[reducible] def lookup_2_5_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52638
  | 5 => 24290
  | _ => fallback

@[reducible] def lookup_2_5_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53482
  | 6 => 24169
  | _ => fallback

@[reducible] def lookup_2_5_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37467
  | 5 => 7908
  | _ => fallback

@[reducible] def lookup_2_5_2_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25720
  | _ => fallback

@[reducible] def lookup_2_5_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41807
  | _ => fallback

@[reducible] def lookup_2_5_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53963
  | 4 => 16730
  | _ => fallback

@[reducible] def lookup_2_5_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 43097
  | 3 => 8837
  | _ => fallback

@[reducible] def lookup_2_5_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43038
  | 4 => 9401
  | _ => fallback

@[reducible] def lookup_2_5_2_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 25695
  | _ => fallback

@[reducible] def lookup_2_5_3_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 41113
  | _ => fallback

@[reducible] def lookup_2_5_3_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 25086
  | _ => fallback

@[reducible] def lookup_2_5_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 53971
  | 7 => 25678
  | _ => fallback

@[reducible] def lookup_2_5_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38874
  | 6 => 8845
  | _ => fallback

@[reducible] def lookup_2_5_3_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 27194
  | _ => fallback

@[reducible] def lookup_2_5_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56531
  | 6 => 38890
  | 7 => 12273
  | _ => fallback

@[reducible] def lookup_2_5_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53372
  | 5 => 13392
  | 6 => 1772
  | _ => fallback

@[reducible] def lookup_2_5_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40238
  | 4 => 4136
  | _ => fallback

@[reducible] def lookup_2_5_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 26622
  | _ => fallback

@[reducible] def lookup_2_5_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53970
  | 6 => 25631
  | _ => fallback

@[reducible] def lookup_2_5_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56611
  | 4 => 38011
  | 5 => 3555
  | _ => fallback

@[reducible] def lookup_2_5_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 54407
  | 3 => 14632
  | 4 => 898
  | _ => fallback

@[reducible] def lookup_2_5_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 42409
  | 2 => 9842
  | _ => fallback

@[reducible] def lookup_2_5_3_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41112
  | _ => fallback

@[reducible] def lookup_2_5_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54398
  | 4 => 18091
  | _ => fallback

@[reducible] def lookup_2_5_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 40252
  | 3 => 4111
  | _ => fallback

@[reducible] def lookup_2_5_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 27216
  | 2 => 2112
  | _ => fallback

@[reducible] def lookup_2_5_3_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42313
  | _ => fallback

@[reducible] def lookup_2_5_3_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 27169
  | _ => fallback

@[reducible] def lookup_2_5_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 13459
  | _ => fallback

@[reducible] def lookup_2_5_4_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 42314
  | _ => fallback

@[reducible] def lookup_2_5_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 43071
  | _ => fallback

@[reducible] def lookup_2_5_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54399
  | 6 => 18096
  | _ => fallback

@[reducible] def lookup_2_5_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44310
  | 5 => 9833
  | _ => fallback

@[reducible] def lookup_2_5_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 54406
  | 7 => 27152
  | _ => fallback

@[reducible] def lookup_2_5_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56675
  | 5 => 39400
  | 6 => 4094
  | _ => fallback

@[reducible] def lookup_2_5_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54785
  | 4 => 15922
  | 5 => 1101
  | _ => fallback

@[reducible] def lookup_2_5_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 43559
  | 3 => 10891
  | _ => fallback

@[reducible] def lookup_2_5_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 43099
  | _ => fallback

@[reducible] def lookup_2_5_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53866
  | 5 => 14625
  | 6 => 2095
  | _ => fallback

@[reducible] def lookup_2_5_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40742
  | 4 => 1662
  | _ => fallback

@[reducible] def lookup_2_5_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 19504
  | 3 => 1340
  | _ => fallback

@[reducible] def lookup_2_5_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38873
  | 5 => 8844
  | _ => fallback

@[reducible] def lookup_2_5_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 54792
  | 3 => 15914
  | 4 => 1097
  | _ => fallback

@[reducible] def lookup_2_5_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 44283
  | 2 => 4701
  | _ => fallback

@[reducible] def lookup_2_5_4_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 25085
  | _ => fallback

@[reducible] def lookup_2_5_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 44309
  | 3 => 9832
  | _ => fallback

@[reducible] def lookup_2_5_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 28692
  | 2 => 2477
  | _ => fallback

@[reducible] def lookup_2_5_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 44251
  | 7 => 10432
  | _ => fallback

@[reducible] def lookup_2_5_5_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 27237
  | _ => fallback

@[reducible] def lookup_2_5_5_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 42408
  | _ => fallback

@[reducible] def lookup_2_5_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54784
  | 6 => 19500
  | _ => fallback

@[reducible] def lookup_2_5_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41569
  | 5 => 4722
  | _ => fallback

@[reducible] def lookup_2_5_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28762
  | 4 => 2498
  | _ => fallback

@[reducible] def lookup_2_5_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40237
  | 6 => 9841
  | _ => fallback

@[reducible] def lookup_2_5_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55128
  | 4 => 17252
  | 5 => 1335
  | _ => fallback

@[reducible] def lookup_2_5_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 45402
  | 3 => 5369
  | _ => fallback

@[reducible] def lookup_2_5_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53210
  | 5 => 25819
  | _ => fallback

@[reducible] def lookup_2_5_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41555
  | 4 => 4747
  | _ => fallback

@[reducible] def lookup_2_5_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 20946
  | 3 => 1608
  | _ => fallback

@[reducible] def lookup_2_5_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 11524
  | _ => fallback

@[reducible] def lookup_2_5_5_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27262
  | _ => fallback

@[reducible] def lookup_2_5_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 43651
  | 2 => 10900
  | _ => fallback

@[reducible] def lookup_2_5_6_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 43558
  | _ => fallback

@[reducible] def lookup_2_5_6_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 28713
  | _ => fallback

@[reducible] def lookup_2_5_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 14704
  | _ => fallback

@[reducible] def lookup_2_5_6_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 26621
  | _ => fallback

@[reducible] def lookup_2_5_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45461
  | 5 => 10890
  | _ => fallback

@[reducible] def lookup_2_5_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30237
  | 4 => 2910
  | _ => fallback

@[reducible] def lookup_2_5_6_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28738
  | _ => fallback

@[reducible] def lookup_2_5_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 44749
  | 3 => 12014
  | _ => fallback

@[reducible] def lookup_2_5_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 28166
  | _ => fallback

@[reducible] def lookup_2_6_1_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41318
  | _ => fallback

@[reducible] def lookup_2_6_1_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 41209
  | _ => fallback

@[reducible] def lookup_2_6_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53206
  | 5 => 25806
  | _ => fallback

@[reducible] def lookup_2_6_1_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42533
  | 4 => 11160
  | _ => fallback

@[reducible] def lookup_2_6_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44234
  | 5 => 10415
  | _ => fallback

@[reducible] def lookup_2_6_1_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27249
  | _ => fallback

@[reducible] def lookup_2_6_1_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 27663
  | _ => fallback

@[reducible] def lookup_2_6_1_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 42500
  | 3 => 11484
  | _ => fallback

@[reducible] def lookup_2_6_2_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 42481
  | _ => fallback

@[reducible] def lookup_2_6_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53716
  | 6 => 27336
  | _ => fallback

@[reducible] def lookup_2_6_2_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43711
  | 5 => 12289
  | _ => fallback

@[reducible] def lookup_2_6_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 53592
  | 7 => 25109
  | _ => fallback

@[reducible] def lookup_2_6_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40246
  | 6 => 9879
  | _ => fallback

@[reducible] def lookup_2_6_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54173
  | 4 => 20868
  | 5 => 2139
  | _ => fallback

@[reducible] def lookup_2_6_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 13466
  | _ => fallback

@[reducible] def lookup_2_6_2_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 42438
  | _ => fallback

@[reducible] def lookup_2_6_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54797
  | 5 => 19495
  | _ => fallback

@[reducible] def lookup_2_6_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41562
  | 4 => 4734
  | _ => fallback

@[reducible] def lookup_2_6_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 28872
  | 3 => 2510
  | _ => fallback

@[reducible] def lookup_2_6_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45380
  | 5 => 11502
  | _ => fallback

@[reducible] def lookup_2_6_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 54062
  | 3 => 20937
  | 4 => 2170
  | _ => fallback

@[reducible] def lookup_2_6_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 43719
  | 2 => 10936
  | _ => fallback

@[reducible] def lookup_2_6_2_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 43678
  | 3 => 12634
  | _ => fallback

@[reducible] def lookup_2_6_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 26643
  | _ => fallback

@[reducible] def lookup_2_6_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 45385
  | 7 => 11507
  | _ => fallback

@[reducible] def lookup_2_6_3_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 28785
  | _ => fallback

@[reducible] def lookup_2_6_3_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 43652
  | _ => fallback

@[reducible] def lookup_2_6_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55129
  | 6 => 20942
  | _ => fallback

@[reducible] def lookup_2_6_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42833
  | 5 => 5392
  | _ => fallback

@[reducible] def lookup_2_6_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30308
  | 4 => 2933
  | _ => fallback

@[reducible] def lookup_2_6_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41556
  | 6 => 10901
  | _ => fallback

@[reducible] def lookup_2_6_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55426
  | 4 => 18636
  | 5 => 1610
  | _ => fallback

@[reducible] def lookup_2_6_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 46477
  | 3 => 6099
  | _ => fallback

@[reducible] def lookup_2_6_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53720
  | 5 => 27347
  | _ => fallback

@[reducible] def lookup_2_6_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42826
  | 4 => 5403
  | _ => fallback

@[reducible] def lookup_2_6_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 22413
  | 3 => 1922
  | _ => fallback

@[reducible] def lookup_2_6_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 12662
  | _ => fallback

@[reducible] def lookup_2_6_3_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28796
  | _ => fallback

@[reducible] def lookup_2_6_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 44838
  | 2 => 12024
  | _ => fallback

@[reducible] def lookup_2_6_4_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 29204
  | _ => fallback

@[reducible] def lookup_2_6_4_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43738
  | 6 => 12639
  | _ => fallback

@[reducible] def lookup_2_6_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 46473
  | 7 => 12658
  | _ => fallback

@[reducible] def lookup_2_6_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54482
  | 5 => 22409
  | 6 => 2559
  | _ => fallback

@[reducible] def lookup_2_6_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44902
  | 4 => 12059
  | _ => fallback

@[reducible] def lookup_2_6_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54177
  | 6 => 28883
  | _ => fallback

@[reducible] def lookup_2_6_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44044
  | 5 => 6122
  | _ => fallback

@[reducible] def lookup_2_6_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 23905
  | 4 => 2278
  | _ => fallback

@[reducible] def lookup_2_6_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 13848
  | _ => fallback

@[reducible] def lookup_2_6_4_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42603
  | _ => fallback

@[reducible] def lookup_2_6_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54582
  | 4 => 22337
  | 5 => 2526
  | _ => fallback

@[reducible] def lookup_2_6_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 47501
  | 3 => 6894
  | _ => fallback

@[reducible] def lookup_2_6_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 30739
  | 2 => 2995
  | _ => fallback

@[reducible] def lookup_2_6_4_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43768
  | 4 => 12292
  | _ => fallback

@[reducible] def lookup_2_6_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 30417
  | 3 => 2944
  | _ => fallback

@[reducible] def lookup_2_6_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 13868
  | _ => fallback

@[reducible] def lookup_2_6_5_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44864
  | 6 => 13844
  | _ => fallback

@[reducible] def lookup_2_6_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28187
  | _ => fallback

@[reducible] def lookup_2_6_5_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 30331
  | _ => fallback

@[reducible] def lookup_2_6_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45963
  | 4 => 13207
  | _ => fallback

@[reducible] def lookup_2_6_5_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44894
  | 5 => 13477
  | _ => fallback

@[reducible] def lookup_2_6_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31841
  | 4 => 3420
  | _ => fallback

@[reducible] def lookup_2_6_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 15109
  | _ => fallback

@[reducible] def lookup_2_6_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 14711
  | _ => fallback

@[reducible] def lookup_2_7_1_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 26637
  | _ => fallback

@[reducible] def lookup_2_7_1_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44816
  | 5 => 13474
  | _ => fallback

@[reducible] def lookup_2_7_1_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43595
  | _ => fallback

@[reducible] def lookup_2_7_1_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28725
  | _ => fallback

@[reducible] def lookup_2_7_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 14708
  | _ => fallback

@[reducible] def lookup_2_7_1_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44783
  | 4 => 13839
  | _ => fallback

@[reducible] def lookup_2_7_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 28180
  | _ => fallback

@[reducible] def lookup_2_7_2_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 44750
  | _ => fallback

@[reducible] def lookup_2_7_2_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 30260
  | _ => fallback

@[reducible] def lookup_2_7_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 15997
  | _ => fallback

@[reducible] def lookup_2_7_2_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 28167
  | _ => fallback

@[reducible] def lookup_2_7_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46553
  | 5 => 12015
  | _ => fallback

@[reducible] def lookup_2_7_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31768
  | 4 => 3397
  | _ => fallback

@[reducible] def lookup_2_7_2_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30271
  | _ => fallback

@[reducible] def lookup_2_7_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 45878
  | 3 => 13196
  | _ => fallback

@[reducible] def lookup_2_7_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 29714
  | _ => fallback

@[reducible] def lookup_2_7_3_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45911
  | 6 => 15105
  | _ => fallback

@[reducible] def lookup_2_7_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29728
  | _ => fallback

@[reducible] def lookup_2_7_3_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 31791
  | _ => fallback

@[reducible] def lookup_2_7_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46946
  | 4 => 14434
  | _ => fallback

@[reducible] def lookup_2_7_3_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45941
  | 5 => 14719
  | _ => fallback

@[reducible] def lookup_2_7_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33287
  | 4 => 3939
  | _ => fallback

@[reducible] def lookup_2_7_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 16417
  | _ => fallback

@[reducible] def lookup_2_7_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 16000
  | _ => fallback

@[reducible] def lookup_2_7_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31254
  | _ => fallback

@[reducible] def lookup_2_7_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 17338
  | _ => fallback

@[reducible] def lookup_3_1_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39766
  | _ => fallback

@[reducible] def lookup_3_1_6_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23544
  | _ => fallback

@[reducible] def lookup_3_1_6_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41010
  | _ => fallback

@[reducible] def lookup_3_1_7_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42299
  | _ => fallback

@[reducible] def lookup_3_1_7_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24990
  | _ => fallback

@[reducible] def lookup_3_2_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51358
  | 6 => 23444
  | _ => fallback

@[reducible] def lookup_3_2_4_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38656
  | _ => fallback

@[reducible] def lookup_3_2_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40507
  | _ => fallback

@[reducible] def lookup_3_2_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52024
  | 4 => 22821
  | _ => fallback

@[reducible] def lookup_3_2_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51378
  | 5 => 23127
  | _ => fallback

@[reducible] def lookup_3_2_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41791
  | 4 => 8450
  | _ => fallback

@[reducible] def lookup_3_2_4_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 24963
  | _ => fallback

@[reducible] def lookup_3_2_4_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24618
  | _ => fallback

@[reducible] def lookup_3_2_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 41824
  | _ => fallback

@[reducible] def lookup_3_2_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52648
  | 5 => 24318
  | _ => fallback

@[reducible] def lookup_3_2_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53464
  | 6 => 24211
  | _ => fallback

@[reducible] def lookup_3_2_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37460
  | 5 => 7893
  | _ => fallback

@[reducible] def lookup_3_2_5_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25770
  | _ => fallback

@[reducible] def lookup_3_2_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41813
  | _ => fallback

@[reducible] def lookup_3_2_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53946
  | 4 => 16736
  | _ => fallback

@[reducible] def lookup_3_2_5_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 43087
  | 3 => 8823
  | _ => fallback

@[reducible] def lookup_3_2_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43044
  | 4 => 9407
  | _ => fallback

@[reducible] def lookup_3_2_5_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 25737
  | _ => fallback

@[reducible] def lookup_3_2_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 52063
  | 7 => 24635
  | _ => fallback

@[reducible] def lookup_3_2_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43055
  | 6 => 9418
  | _ => fallback

@[reducible] def lookup_3_2_6_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26499
  | _ => fallback

@[reducible] def lookup_3_2_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 43077
  | _ => fallback

@[reducible] def lookup_3_2_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54375
  | 5 => 18102
  | _ => fallback

@[reducible] def lookup_3_2_6_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44268
  | 4 => 9813
  | _ => fallback

@[reducible] def lookup_3_2_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52044
  | 6 => 24964
  | _ => fallback

@[reducible] def lookup_3_2_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38852
  | 5 => 8789
  | _ => fallback

@[reducible] def lookup_3_2_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 52687
  | 3 => 19510
  | 4 => 2380
  | _ => fallback

@[reducible] def lookup_3_2_6_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 10449
  | _ => fallback

@[reducible] def lookup_3_2_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52651
  | 4 => 24330
  | _ => fallback

@[reducible] def lookup_3_2_6_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 44289
  | 3 => 9776
  | _ => fallback

@[reducible] def lookup_3_2_6_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 26160
  | _ => fallback

@[reducible] def lookup_3_2_6_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 26498
  | _ => fallback

@[reducible] def lookup_3_2_7_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 26143
  | _ => fallback

@[reducible] def lookup_3_2_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44257
  | 6 => 10438
  | _ => fallback

@[reducible] def lookup_3_2_7_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 27279
  | _ => fallback

@[reducible] def lookup_3_2_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53218
  | 5 => 25845
  | _ => fallback

@[reducible] def lookup_3_2_7_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45408
  | 4 => 10824
  | _ => fallback

@[reducible] def lookup_3_2_7_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 27678
  | _ => fallback

@[reducible] def lookup_3_2_7_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40030
  | _ => fallback

@[reducible] def lookup_3_2_7_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27311
  | _ => fallback

@[reducible] def lookup_3_2_7_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 11530
  | _ => fallback

@[reducible] def lookup_3_2_8_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28043
  | _ => fallback

@[reducible] def lookup_3_3_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41105
  | _ => fallback

@[reducible] def lookup_3_3_2_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 25064
  | _ => fallback

@[reducible] def lookup_3_3_2_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42306
  | _ => fallback

@[reducible] def lookup_3_3_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 43090
  | _ => fallback

@[reducible] def lookup_3_3_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53211
  | 5 => 25820
  | _ => fallback

@[reducible] def lookup_3_3_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53953
  | 6 => 25690
  | _ => fallback

@[reducible] def lookup_3_3_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38866
  | 5 => 8829
  | _ => fallback

@[reducible] def lookup_3_3_3_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27263
  | _ => fallback

@[reducible] def lookup_3_3_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43072
  | _ => fallback

@[reducible] def lookup_3_3_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54382
  | 4 => 18097
  | _ => fallback

@[reducible] def lookup_3_3_3_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 44302
  | 3 => 9817
  | _ => fallback

@[reducible] def lookup_3_3_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44252
  | 4 => 10433
  | _ => fallback

@[reducible] def lookup_3_3_3_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 27230
  | _ => fallback

@[reducible] def lookup_3_3_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 42401
  | _ => fallback

@[reducible] def lookup_3_3_4_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 26600
  | _ => fallback

@[reducible] def lookup_3_3_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 54390
  | 7 => 27211
  | _ => fallback

@[reducible] def lookup_3_3_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40230
  | 6 => 9825
  | _ => fallback

@[reducible] def lookup_3_3_4_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28739
  | _ => fallback

@[reducible] def lookup_3_3_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56614
  | 6 => 40253
  | 7 => 13457
  | _ => fallback

@[reducible] def lookup_3_3_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53867
  | 5 => 14630
  | 6 => 2107
  | _ => fallback

@[reducible] def lookup_3_3_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41548
  | 4 => 4748
  | _ => fallback

@[reducible] def lookup_3_3_4_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 28145
  | _ => fallback

@[reducible] def lookup_3_3_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54389
  | 6 => 27164
  | _ => fallback

@[reducible] def lookup_3_3_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56677
  | 4 => 39401
  | 5 => 4106
  | _ => fallback

@[reducible] def lookup_3_3_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 54777
  | 3 => 15920
  | 4 => 1102
  | _ => fallback

@[reducible] def lookup_3_3_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 43644
  | 2 => 10883
  | _ => fallback

@[reducible] def lookup_3_3_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42400
  | _ => fallback

@[reducible] def lookup_3_3_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54768
  | 4 => 19501
  | _ => fallback

@[reducible] def lookup_3_3_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 41570
  | 3 => 4715
  | _ => fallback

@[reducible] def lookup_3_3_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 28755
  | 2 => 2491
  | _ => fallback

@[reducible] def lookup_3_3_4_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43550
  | _ => fallback

@[reducible] def lookup_3_3_4_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 28706
  | _ => fallback

@[reducible] def lookup_3_3_4_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 14701
  | _ => fallback

@[reducible] def lookup_3_3_5_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 43551
  | _ => fallback

@[reducible] def lookup_3_3_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 44285
  | _ => fallback

@[reducible] def lookup_3_3_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54769
  | 6 => 19506
  | _ => fallback

@[reducible] def lookup_3_3_5_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45455
  | 5 => 10874
  | _ => fallback

@[reducible] def lookup_3_3_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 54776
  | 7 => 28687
  | _ => fallback

@[reducible] def lookup_3_3_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56728
  | 5 => 40744
  | 6 => 4696
  | _ => fallback

@[reducible] def lookup_3_3_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55113
  | 4 => 17259
  | 5 => 1342
  | _ => fallback

@[reducible] def lookup_3_3_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 44742
  | 3 => 11997
  | _ => fallback

@[reducible] def lookup_3_3_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 44304
  | _ => fallback

@[reducible] def lookup_3_3_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54307
  | 5 => 15912
  | 6 => 2472
  | _ => fallback

@[reducible] def lookup_3_3_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42041
  | 4 => 1984
  | _ => fallback

@[reducible] def lookup_3_3_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 20952
  | 3 => 1618
  | _ => fallback

@[reducible] def lookup_3_3_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40229
  | 5 => 9824
  | _ => fallback

@[reducible] def lookup_3_3_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 55120
  | 3 => 17249
  | 4 => 1337
  | _ => fallback

@[reducible] def lookup_3_3_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 45436
  | 2 => 5362
  | _ => fallback

@[reducible] def lookup_3_3_5_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26599
  | _ => fallback

@[reducible] def lookup_3_3_5_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 45454
  | 3 => 10873
  | _ => fallback

@[reducible] def lookup_3_3_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 30230
  | 2 => 2903
  | _ => fallback

@[reducible] def lookup_3_3_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 45404
  | 7 => 11526
  | _ => fallback

@[reducible] def lookup_3_3_6_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 28777
  | _ => fallback

@[reducible] def lookup_3_3_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 43643
  | _ => fallback

@[reducible] def lookup_3_3_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55112
  | 6 => 20948
  | _ => fallback

@[reducible] def lookup_3_3_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42840
  | 5 => 5384
  | _ => fallback

@[reducible] def lookup_3_3_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30300
  | 4 => 2925
  | _ => fallback

@[reducible] def lookup_3_3_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41547
  | 6 => 10882
  | _ => fallback

@[reducible] def lookup_3_3_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55413
  | 4 => 18633
  | 5 => 1612
  | _ => fallback

@[reducible] def lookup_3_3_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 46497
  | 3 => 6091
  | _ => fallback

@[reducible] def lookup_3_3_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53724
  | 5 => 27360
  | _ => fallback

@[reducible] def lookup_3_3_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42819
  | 4 => 5416
  | _ => fallback

@[reducible] def lookup_3_3_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 22419
  | 3 => 1924
  | _ => fallback

@[reducible] def lookup_3_3_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 12682
  | _ => fallback

@[reducible] def lookup_3_3_6_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28809
  | _ => fallback

@[reducible] def lookup_3_3_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 44831
  | 2 => 12006
  | _ => fallback

@[reducible] def lookup_3_3_7_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 44741
  | _ => fallback

@[reducible] def lookup_3_3_7_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 30252
  | _ => fallback

@[reducible] def lookup_3_3_7_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 15993
  | _ => fallback

@[reducible] def lookup_3_3_7_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 28144
  | _ => fallback

@[reducible] def lookup_3_3_7_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46547
  | 5 => 11996
  | _ => fallback

@[reducible] def lookup_3_3_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31760
  | 4 => 3389
  | _ => fallback

@[reducible] def lookup_3_3_7_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30284
  | _ => fallback

@[reducible] def lookup_3_3_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 45871
  | 3 => 13178
  | _ => fallback

@[reducible] def lookup_3_3_7_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 29693
  | _ => fallback

@[reducible] def lookup_3_4_1_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43543
  | _ => fallback

@[reducible] def lookup_3_4_1_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26526
  | _ => fallback

@[reducible] def lookup_3_4_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 52688
  | 7 => 26163
  | _ => fallback

@[reducible] def lookup_3_4_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44271
  | 6 => 10452
  | _ => fallback

@[reducible] def lookup_3_4_2_4_8 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28045
  | _ => fallback

@[reducible] def lookup_3_4_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 44292
  | _ => fallback

@[reducible] def lookup_3_4_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54761
  | 5 => 19513
  | _ => fallback

@[reducible] def lookup_3_4_2_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45423
  | 4 => 10868
  | _ => fallback

@[reducible] def lookup_3_4_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52671
  | 6 => 26500
  | _ => fallback

@[reducible] def lookup_3_4_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40215
  | 5 => 9782
  | _ => fallback

@[reducible] def lookup_3_4_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 53255
  | 3 => 20960
  | 4 => 2798
  | _ => fallback

@[reducible] def lookup_3_4_2_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 11545
  | _ => fallback

@[reducible] def lookup_3_4_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53222
  | 4 => 25857
  | _ => fallback

@[reducible] def lookup_3_4_2_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 45444
  | 3 => 10828
  | _ => fallback

@[reducible] def lookup_3_4_2_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 27700
  | _ => fallback

@[reducible] def lookup_3_4_2_8_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 28044
  | _ => fallback

@[reducible] def lookup_3_4_3_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 44734
  | _ => fallback

@[reducible] def lookup_3_4_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 45439
  | _ => fallback

@[reducible] def lookup_3_4_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55105
  | 6 => 20955
  | _ => fallback

@[reducible] def lookup_3_4_3_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46519
  | 5 => 11990
  | _ => fallback

@[reducible] def lookup_3_4_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 55121
  | 7 => 30222
  | _ => fallback

@[reducible] def lookup_3_4_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56769
  | 5 => 42044
  | 6 => 5354
  | _ => fallback

@[reducible] def lookup_3_4_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55406
  | 4 => 18644
  | 5 => 1621
  | _ => fallback

@[reducible] def lookup_3_4_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 45864
  | 3 => 13171
  | _ => fallback

@[reducible] def lookup_3_4_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 45446
  | _ => fallback

@[reducible] def lookup_3_4_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54698
  | 5 => 17244
  | 6 => 2895
  | _ => fallback

@[reducible] def lookup_3_4_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43290
  | 4 => 2349
  | _ => fallback

@[reducible] def lookup_3_4_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 22427
  | 3 => 1939
  | _ => fallback

@[reducible] def lookup_3_4_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41532
  | 5 => 10835
  | _ => fallback

@[reducible] def lookup_3_4_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 55420
  | 3 => 18627
  | 4 => 1615
  | _ => fallback

@[reducible] def lookup_3_4_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 46531
  | 2 => 6081
  | _ => fallback

@[reducible] def lookup_3_4_3_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28071
  | _ => fallback

@[reducible] def lookup_3_4_3_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 46537
  | 3 => 11946
  | _ => fallback

@[reducible] def lookup_3_4_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 31750
  | 2 => 3379
  | _ => fallback

@[reducible] def lookup_3_4_4_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 28072
  | _ => fallback

@[reducible] def lookup_3_4_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 53241
  | 8 => 28046
  | _ => fallback

@[reducible] def lookup_3_4_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 41533
  | 7 => 10836
  | _ => fallback

@[reducible] def lookup_3_4_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53767
  | 5 => 22434
  | 6 => 3269
  | _ => fallback

@[reducible] def lookup_3_4_4_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 12704
  | _ => fallback

@[reducible] def lookup_3_4_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 46533
  | _ => fallback

@[reducible] def lookup_3_4_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55046
  | 6 => 18620
  | 7 => 3369
  | _ => fallback

@[reducible] def lookup_3_4_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44486
  | 5 => 2763
  | _ => fallback

@[reducible] def lookup_3_4_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 23926
  | 4 => 2301
  | _ => fallback

@[reducible] def lookup_3_4_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 53256
  | 7 => 27702
  | _ => fallback

@[reducible] def lookup_3_4_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56800
  | 5 => 43292
  | 6 => 6071
  | _ => fallback

@[reducible] def lookup_3_4_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55351
  | 4 => 6816
  | 5 => 261
  | _ => fallback

@[reducible] def lookup_3_4_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 42805
  | 3 => 3228
  | 4 => 94
  | _ => fallback

@[reducible] def lookup_3_4_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 29621
  | 2 => 3795
  | _ => fallback

@[reducible] def lookup_3_4_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55104
  | 5 => 20962
  | _ => fallback

@[reducible] def lookup_3_4_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44485
  | 4 => 2761
  | _ => fallback

@[reducible] def lookup_3_4_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 53754
  | 2 => 20041
  | 3 => 337
  | _ => fallback

@[reducible] def lookup_3_4_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 11956
  | _ => fallback

@[reducible] def lookup_3_4_4_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44733
  | _ => fallback

@[reducible] def lookup_3_4_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 53766
  | 3 => 22433
  | 4 => 3268
  | _ => fallback

@[reducible] def lookup_3_4_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 47559
  | 2 => 6862
  | _ => fallback

@[reducible] def lookup_3_4_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 0 => 29595
  | 1 => 3907
  | _ => fallback

@[reducible] def lookup_3_4_4_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 29242
  | _ => fallback

@[reducible] def lookup_3_4_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 53736
  | 7 => 27397
  | _ => fallback

@[reducible] def lookup_3_4_5_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46538
  | 6 => 11947
  | _ => fallback

@[reducible] def lookup_3_4_5_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29243
  | _ => fallback

@[reducible] def lookup_3_4_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 42804
  | 7 => 11955
  | _ => fallback

@[reducible] def lookup_3_4_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55680
  | 5 => 20050
  | 6 => 1934
  | _ => fallback

@[reducible] def lookup_3_4_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47560
  | 4 => 6875
  | _ => fallback

@[reducible] def lookup_3_4_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55405
  | 6 => 22429
  | _ => fallback

@[reducible] def lookup_3_4_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45621
  | 5 => 3226
  | _ => fallback

@[reducible] def lookup_3_4_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 54197
  | 3 => 21498
  | 4 => 432
  | _ => fallback

@[reducible] def lookup_3_4_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 13125
  | _ => fallback

@[reducible] def lookup_3_4_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45425
  | 6 => 11547
  | _ => fallback

@[reducible] def lookup_3_4_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55667
  | 4 => 20068
  | 5 => 1941
  | _ => fallback

@[reducible] def lookup_3_4_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 44023
  | 3 => 3743
  | 4 => 128
  | _ => fallback

@[reducible] def lookup_3_4_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 28944
  | 2 => 2296
  | _ => fallback

@[reducible] def lookup_3_4_5_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46518
  | 4 => 11989
  | _ => fallback

@[reducible] def lookup_3_4_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 23925
  | 3 => 2300
  | _ => fallback

@[reducible] def lookup_3_4_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 13134
  | _ => fallback

@[reducible] def lookup_3_4_5_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 12703
  | _ => fallback

@[reducible] def lookup_3_4_6_0_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 29593
  | _ => fallback

@[reducible] def lookup_3_4_6_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 29620
  | _ => fallback

@[reducible] def lookup_3_4_6_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47566
  | 6 => 13124
  | _ => fallback

@[reducible] def lookup_3_4_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33268
  | 5 => 3920
  | _ => fallback

@[reducible] def lookup_3_4_6_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 45863
  | _ => fallback

@[reducible] def lookup_3_4_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54223
  | 5 => 23932
  | 6 => 3794
  | _ => fallback

@[reducible] def lookup_3_4_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48526
  | 4 => 7717
  | _ => fallback

@[reducible] def lookup_3_4_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 31136
  | 3 => 4501
  | _ => fallback

@[reducible] def lookup_3_4_6_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47548
  | 5 => 13170
  | _ => fallback

@[reducible] def lookup_3_4_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25442
  | 4 => 2711
  | _ => fallback

@[reducible] def lookup_3_4_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 14358
  | _ => fallback

@[reducible] def lookup_3_4_6_4_0 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29594
  | _ => fallback

@[reducible] def lookup_3_4_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 46932
  | 3 => 14408
  | _ => fallback

@[reducible] def lookup_3_4_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 31162
  | 2 => 4373
  | _ => fallback

@[reducible] def lookup_3_4_7_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30780
  | _ => fallback

@[reducible] def lookup_3_4_7_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 13916
  | _ => fallback

@[reducible] def lookup_3_5_1_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 27681
  | _ => fallback

@[reducible] def lookup_3_5_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45411
  | 6 => 11533
  | _ => fallback

@[reducible] def lookup_3_5_1_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28826
  | _ => fallback

@[reducible] def lookup_3_5_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53732
  | 5 => 27385
  | _ => fallback

@[reducible] def lookup_3_5_1_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46505
  | 4 => 11941
  | _ => fallback

@[reducible] def lookup_3_5_1_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 29222
  | _ => fallback

@[reducible] def lookup_3_5_1_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41359
  | _ => fallback

@[reducible] def lookup_3_5_1_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28859
  | _ => fallback

@[reducible] def lookup_3_5_1_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 12690
  | _ => fallback

@[reducible] def lookup_3_5_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 46500
  | 7 => 12685
  | _ => fallback

@[reducible] def lookup_3_5_2_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 30324
  | _ => fallback

@[reducible] def lookup_3_5_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 44832
  | _ => fallback

@[reducible] def lookup_3_5_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55414
  | 6 => 22422
  | _ => fallback

@[reducible] def lookup_3_5_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44057
  | 5 => 6115
  | _ => fallback

@[reducible] def lookup_3_5_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31834
  | 4 => 3413
  | _ => fallback

@[reducible] def lookup_3_5_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42820
  | 6 => 12007
  | _ => fallback

@[reducible] def lookup_3_5_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55674
  | 4 => 20058
  | 5 => 1931
  | _ => fallback

@[reducible] def lookup_3_5_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 47529
  | 3 => 6887
  | _ => fallback

@[reducible] def lookup_3_5_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54185
  | 5 => 28909
  | _ => fallback

@[reducible] def lookup_3_5_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44037
  | 4 => 6148
  | _ => fallback

@[reducible] def lookup_3_5_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 23919
  | 3 => 2284
  | _ => fallback

@[reducible] def lookup_3_5_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 13896
  | _ => fallback

@[reducible] def lookup_3_5_2_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30357
  | _ => fallback

@[reducible] def lookup_3_5_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 45956
  | 2 => 13188
  | _ => fallback

@[reducible] def lookup_3_5_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 54193
  | 7 => 28933
  | _ => fallback

@[reducible] def lookup_3_5_3_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47536
  | 6 => 13118
  | _ => fallback

@[reducible] def lookup_3_5_3_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30760
  | _ => fallback

@[reducible] def lookup_3_5_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 44024
  | 7 => 13135
  | _ => fallback

@[reducible] def lookup_3_5_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55897
  | 5 => 21509
  | 6 => 2293
  | _ => fallback

@[reducible] def lookup_3_5_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48498
  | 4 => 7732
  | _ => fallback

@[reducible] def lookup_3_5_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55668
  | 6 => 23921
  | _ => fallback

@[reducible] def lookup_3_5_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46696
  | 5 => 3745
  | _ => fallback

@[reducible] def lookup_3_5_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 54602
  | 3 => 22981
  | 4 => 550
  | _ => fallback

@[reducible] def lookup_3_5_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 14351
  | _ => fallback

@[reducible] def lookup_3_5_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46507
  | 6 => 12692
  | _ => fallback

@[reducible] def lookup_3_5_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55890
  | 4 => 21516
  | 5 => 2291
  | _ => fallback

@[reducible] def lookup_3_5_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 45184
  | 3 => 4317
  | 4 => 173
  | _ => fallback

@[reducible] def lookup_3_5_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 30478
  | 2 => 2704
  | _ => fallback

@[reducible] def lookup_3_5_3_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47535
  | 4 => 13117
  | _ => fallback

@[reducible] def lookup_3_5_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 25435
  | 3 => 2690
  | _ => fallback

@[reducible] def lookup_3_5_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 14368
  | _ => fallback

@[reducible] def lookup_3_5_3_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 13902
  | _ => fallback

@[reducible] def lookup_3_5_4_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 42641
  | _ => fallback

@[reducible] def lookup_3_5_4_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 30406
  | _ => fallback

@[reducible] def lookup_3_5_4_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 13903
  | _ => fallback

@[reducible] def lookup_3_5_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 54594
  | 7 => 30455
  | _ => fallback

@[reducible] def lookup_3_5_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45198
  | 6 => 6944
  | _ => fallback

@[reducible] def lookup_3_5_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 25436
  | 5 => 2692
  | _ => fallback

@[reducible] def lookup_3_5_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 15165
  | _ => fallback

@[reducible] def lookup_3_5_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 47531
  | 7 => 13898
  | _ => fallback

@[reducible] def lookup_3_5_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56081
  | 5 => 22992
  | 6 => 2702
  | _ => fallback

@[reducible] def lookup_3_5_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46284
  | 4 => 4947
  | 5 => 226
  | _ => fallback

@[reducible] def lookup_3_5_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 31941
  | 3 => 3152
  | _ => fallback

@[reducible] def lookup_3_5_4_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 29224
  | _ => fallback

@[reducible] def lookup_3_5_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45216
  | 5 => 6911
  | _ => fallback

@[reducible] def lookup_3_5_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 54958
  | 3 => 24486
  | 4 => 687
  | _ => fallback

@[reducible] def lookup_3_5_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 43871
  | 2 => 7804
  | 3 => 294
  | _ => fallback

@[reducible] def lookup_3_5_4_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30373
  | _ => fallback

@[reducible] def lookup_3_5_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 48497
  | 3 => 7743
  | _ => fallback

@[reducible] def lookup_3_5_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 31991
  | 2 => 3162
  | _ => fallback

@[reducible] def lookup_3_5_4_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 30759
  | _ => fallback

@[reducible] def lookup_3_5_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 15164
  | _ => fallback

@[reducible] def lookup_3_5_5_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 31891
  | _ => fallback

@[reducible] def lookup_3_5_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47020
  | 5 => 14427
  | _ => fallback

@[reducible] def lookup_3_5_5_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48504
  | 6 => 14350
  | _ => fallback

@[reducible] def lookup_3_5_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26967
  | 5 => 3150
  | _ => fallback

@[reducible] def lookup_3_5_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 15655
  | _ => fallback

@[reducible] def lookup_3_5_5_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 31858
  | _ => fallback

@[reducible] def lookup_3_5_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49401
  | 4 => 8651
  | _ => fallback

@[reducible] def lookup_3_5_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 33413
  | 3 => 3663
  | _ => fallback

@[reducible] def lookup_3_5_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33352
  | 4 => 3956
  | _ => fallback

@[reducible] def lookup_3_5_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 15636
  | _ => fallback

@[reducible] def lookup_3_5_6_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 15171
  | _ => fallback

@[reducible] def lookup_3_5_6_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32286
  | _ => fallback

@[reducible] def lookup_3_5_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 16479
  | _ => fallback

@[reducible] def lookup_3_6_0_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29592
  | _ => fallback

@[reducible] def lookup_3_6_1_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 45872
  | _ => fallback

@[reducible] def lookup_3_6_1_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 31784
  | _ => fallback

@[reducible] def lookup_3_6_1_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 17335
  | _ => fallback

@[reducible] def lookup_3_6_1_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 29694
  | _ => fallback

@[reducible] def lookup_3_6_1_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47575
  | 5 => 13179
  | _ => fallback

@[reducible] def lookup_3_6_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33280
  | 4 => 3932
  | _ => fallback

@[reducible] def lookup_3_6_1_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31817
  | _ => fallback

@[reducible] def lookup_3_6_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 46939
  | 3 => 14416
  | _ => fallback

@[reducible] def lookup_3_6_1_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 31233
  | _ => fallback

@[reducible] def lookup_3_6_2_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 31135
  | _ => fallback

@[reducible] def lookup_3_6_2_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 31163
  | _ => fallback

@[reducible] def lookup_3_6_2_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48533
  | 6 => 14359
  | _ => fallback

@[reducible] def lookup_3_6_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34764
  | 5 => 4516
  | _ => fallback

@[reducible] def lookup_3_6_2_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 46933
  | _ => fallback

@[reducible] def lookup_3_6_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54627
  | 5 => 25449
  | 6 => 4374
  | _ => fallback

@[reducible] def lookup_3_6_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49429
  | 4 => 8636
  | _ => fallback

@[reducible] def lookup_3_6_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 32665
  | 3 => 5154
  | _ => fallback

@[reducible] def lookup_3_6_2_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48516
  | 5 => 14409
  | _ => fallback

@[reducible] def lookup_3_6_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 26974
  | 4 => 3171
  | _ => fallback

@[reducible] def lookup_3_6_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 15644
  | _ => fallback

@[reducible] def lookup_3_6_2_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31134
  | _ => fallback

@[reducible] def lookup_3_6_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 47937
  | 3 => 15697
  | _ => fallback

@[reducible] def lookup_3_6_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 32691
  | 2 => 5010
  | _ => fallback

@[reducible] def lookup_3_6_3_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 33337
  | _ => fallback

@[reducible] def lookup_3_6_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47944
  | 5 => 15706
  | _ => fallback

@[reducible] def lookup_3_6_3_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49408
  | 6 => 15637
  | _ => fallback

@[reducible] def lookup_3_6_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28506
  | 5 => 3665
  | _ => fallback

@[reducible] def lookup_3_6_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 16978
  | _ => fallback

@[reducible] def lookup_3_6_3_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 33304
  | _ => fallback

@[reducible] def lookup_3_6_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50243
  | 4 => 9612
  | _ => fallback

@[reducible] def lookup_3_6_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 34836
  | 3 => 4232
  | _ => fallback

@[reducible] def lookup_3_6_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34775
  | 4 => 4527
  | _ => fallback

@[reducible] def lookup_3_6_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 16969
  | _ => fallback

@[reducible] def lookup_3_6_4_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 32761
  | _ => fallback

@[reducible] def lookup_3_6_4_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 32664
  | _ => fallback

@[reducible] def lookup_3_6_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48881
  | 5 => 17034
  | _ => fallback

@[reducible] def lookup_3_6_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34202
  | 4 => 5706
  | _ => fallback

@[reducible] def lookup_3_6_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36238
  | 5 => 5169
  | _ => fallback

@[reducible] def lookup_3_6_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 18348
  | _ => fallback

@[reducible] def lookup_3_6_4_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 18720
  | _ => fallback

@[reducible] def lookup_3_6_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 34176
  | 3 => 5867
  | _ => fallback

@[reducible] def lookup_3_7_1_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32307
  | _ => fallback

@[reducible] def lookup_3_7_1_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 15185
  | _ => fallback

@[reducible] def lookup_3_7_2_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 16486
  | _ => fallback

@[reducible] def lookup_3_7_2_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33796
  | _ => fallback

@[reducible] def lookup_3_7_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 17842
  | _ => fallback

@[reducible] def lookup_4_1_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40023
  | _ => fallback

@[reducible] def lookup_4_1_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26138
  | _ => fallback

@[reducible] def lookup_4_1_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41339
  | _ => fallback

@[reducible] def lookup_4_1_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 41252
  | _ => fallback

@[reducible] def lookup_4_1_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53215
  | 5 => 25833
  | _ => fallback

@[reducible] def lookup_4_1_5_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42572
  | 4 => 11164
  | _ => fallback

@[reducible] def lookup_4_1_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44240
  | 5 => 10421
  | _ => fallback

@[reducible] def lookup_4_1_5_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27299
  | _ => fallback

@[reducible] def lookup_4_1_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 27669
  | _ => fallback

@[reducible] def lookup_4_1_5_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 42542
  | 3 => 11490
  | _ => fallback

@[reducible] def lookup_4_1_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 27674
  | _ => fallback

@[reducible] def lookup_4_1_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45391
  | 6 => 11513
  | _ => fallback

@[reducible] def lookup_4_1_6_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28834
  | _ => fallback

@[reducible] def lookup_4_1_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53728
  | 5 => 27372
  | _ => fallback

@[reducible] def lookup_4_1_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46483
  | 4 => 11938
  | _ => fallback

@[reducible] def lookup_4_1_6_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 29214
  | _ => fallback

@[reducible] def lookup_4_1_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41351
  | _ => fallback

@[reducible] def lookup_4_1_6_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28846
  | _ => fallback

@[reducible] def lookup_4_1_6_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 12668
  | _ => fallback

@[reducible] def lookup_4_1_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 29210
  | _ => fallback

@[reducible] def lookup_4_1_7_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43777
  | 5 => 12645
  | _ => fallback

@[reducible] def lookup_4_1_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42621
  | _ => fallback

@[reducible] def lookup_4_1_7_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30381
  | _ => fallback

@[reducible] def lookup_4_1_7_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 13854
  | _ => fallback

@[reducible] def lookup_4_1_7_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43804
  | 4 => 12296
  | _ => fallback

@[reducible] def lookup_4_1_7_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 30745
  | _ => fallback

@[reducible] def lookup_4_2_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42604
  | _ => fallback

@[reducible] def lookup_4_2_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 42501
  | _ => fallback

@[reducible] def lookup_4_2_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53721
  | 5 => 27348
  | _ => fallback

@[reducible] def lookup_4_2_3_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43769
  | 4 => 12293
  | _ => fallback

@[reducible] def lookup_4_2_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45386
  | 5 => 11508
  | _ => fallback

@[reducible] def lookup_4_2_3_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28797
  | _ => fallback

@[reducible] def lookup_4_2_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29205
  | _ => fallback

@[reducible] def lookup_4_2_3_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 43739
  | 3 => 12640
  | _ => fallback

@[reducible] def lookup_4_2_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 43720
  | _ => fallback

@[reducible] def lookup_4_2_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54178
  | 6 => 28884
  | _ => fallback

@[reducible] def lookup_4_2_4_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44895
  | 5 => 13478
  | _ => fallback

@[reducible] def lookup_4_2_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 54063
  | 7 => 26644
  | _ => fallback

@[reducible] def lookup_4_2_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41563
  | 6 => 10937
  | _ => fallback

@[reducible] def lookup_4_2_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54583
  | 4 => 22338
  | 5 => 2527
  | _ => fallback

@[reducible] def lookup_4_2_4_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 14712
  | _ => fallback

@[reducible] def lookup_4_2_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 43679
  | _ => fallback

@[reducible] def lookup_4_2_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55136
  | 5 => 20943
  | _ => fallback

@[reducible] def lookup_4_2_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42834
  | 4 => 5404
  | _ => fallback

@[reducible] def lookup_4_2_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 30418
  | 3 => 2945
  | _ => fallback

@[reducible] def lookup_4_2_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46474
  | 5 => 12659
  | _ => fallback

@[reducible] def lookup_4_2_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 54483
  | 3 => 22410
  | 4 => 2560
  | _ => fallback

@[reducible] def lookup_4_2_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 44903
  | 2 => 12060
  | _ => fallback

@[reducible] def lookup_4_2_4_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 44865
  | 3 => 13845
  | _ => fallback

@[reducible] def lookup_4_2_4_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 28188
  | _ => fallback

@[reducible] def lookup_4_2_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 46479
  | 7 => 12664
  | _ => fallback

@[reducible] def lookup_4_2_5_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 30332
  | _ => fallback

@[reducible] def lookup_4_2_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 44839
  | _ => fallback

@[reducible] def lookup_4_2_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55427
  | 6 => 22415
  | _ => fallback

@[reducible] def lookup_4_2_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44051
  | 5 => 6123
  | _ => fallback

@[reducible] def lookup_4_2_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31842
  | 4 => 3421
  | _ => fallback

@[reducible] def lookup_4_2_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42827
  | 6 => 12025
  | _ => fallback

@[reducible] def lookup_4_2_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55685
  | 4 => 20061
  | 5 => 1927
  | _ => fallback

@[reducible] def lookup_4_2_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 47507
  | 3 => 6895
  | _ => fallback

@[reducible] def lookup_4_2_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54181
  | 5 => 28896
  | _ => fallback

@[reducible] def lookup_4_2_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44045
  | 4 => 6135
  | _ => fallback

@[reducible] def lookup_4_2_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 23911
  | 3 => 2280
  | _ => fallback

@[reducible] def lookup_4_2_5_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 13874
  | _ => fallback

@[reducible] def lookup_4_2_5_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30344
  | _ => fallback

@[reducible] def lookup_4_2_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 45964
  | 2 => 13208
  | _ => fallback

@[reducible] def lookup_4_2_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 30741
  | _ => fallback

@[reducible] def lookup_4_2_6_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44921
  | 6 => 13850
  | _ => fallback

@[reducible] def lookup_4_2_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 47503
  | 7 => 13870
  | _ => fallback

@[reducible] def lookup_4_2_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54855
  | 5 => 23907
  | 6 => 2997
  | _ => fallback

@[reducible] def lookup_4_2_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46024
  | 4 => 13242
  | _ => fallback

@[reducible] def lookup_4_2_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54586
  | 6 => 30430
  | _ => fallback

@[reducible] def lookup_4_2_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45205
  | 5 => 6919
  | _ => fallback

@[reducible] def lookup_4_2_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25421
  | 4 => 2683
  | _ => fallback

@[reducible] def lookup_4_2_6_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 15115
  | _ => fallback

@[reducible] def lookup_4_2_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43834
  | _ => fallback

@[reducible] def lookup_4_2_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54946
  | 4 => 23832
  | 5 => 2962
  | _ => fallback

@[reducible] def lookup_4_2_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 48469
  | 3 => 7751
  | _ => fallback

@[reducible] def lookup_4_2_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 32265
  | 2 => 3488
  | _ => fallback

@[reducible] def lookup_4_2_6_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44948
  | 4 => 13481
  | _ => fallback

@[reducible] def lookup_4_2_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 31951
  | 3 => 3433
  | _ => fallback

@[reducible] def lookup_4_2_6_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 15136
  | _ => fallback

@[reducible] def lookup_4_2_7_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45988
  | 6 => 15111
  | _ => fallback

@[reducible] def lookup_4_2_7_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29735
  | _ => fallback

@[reducible] def lookup_4_2_7_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 31866
  | _ => fallback

@[reducible] def lookup_4_2_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47027
  | 4 => 14447
  | _ => fallback

@[reducible] def lookup_4_2_7_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46015
  | 5 => 14723
  | _ => fallback

@[reducible] def lookup_4_2_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33360
  | 4 => 3964
  | _ => fallback

@[reducible] def lookup_4_2_7_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 16423
  | _ => fallback

@[reducible] def lookup_4_2_7_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 16004
  | _ => fallback

@[reducible] def lookup_4_3_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 29217
  | _ => fallback

@[reducible] def lookup_4_3_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46486
  | 6 => 12671
  | _ => fallback

@[reducible] def lookup_4_3_2_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30374
  | _ => fallback

@[reducible] def lookup_4_3_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54189
  | 5 => 28921
  | _ => fallback

@[reducible] def lookup_4_3_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47515
  | 4 => 13114
  | _ => fallback

@[reducible] def lookup_4_3_2_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 30753
  | _ => fallback

@[reducible] def lookup_4_3_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42633
  | _ => fallback

@[reducible] def lookup_4_3_2_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30394
  | _ => fallback

@[reducible] def lookup_4_3_2_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 13882
  | _ => fallback

@[reducible] def lookup_4_3_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 47510
  | 7 => 13877
  | _ => fallback

@[reducible] def lookup_4_3_3_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 31859
  | _ => fallback

@[reducible] def lookup_4_3_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 45957
  | _ => fallback

@[reducible] def lookup_4_3_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55675
  | 6 => 23914
  | _ => fallback

@[reducible] def lookup_4_3_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45211
  | 5 => 6912
  | _ => fallback

@[reducible] def lookup_4_3_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33353
  | 4 => 3957
  | _ => fallback

@[reducible] def lookup_4_3_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44038
  | 6 => 13189
  | _ => fallback

@[reducible] def lookup_4_3_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55898
  | 4 => 21517
  | 5 => 2288
  | _ => fallback

@[reducible] def lookup_4_3_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 48477
  | 3 => 7744
  | _ => fallback

@[reducible] def lookup_4_3_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54590
  | 5 => 30443
  | _ => fallback

@[reducible] def lookup_4_3_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45199
  | 4 => 6932
  | _ => fallback

@[reducible] def lookup_4_3_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 25429
  | 3 => 2687
  | _ => fallback

@[reducible] def lookup_4_3_3_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 15144
  | _ => fallback

@[reducible] def lookup_4_3_3_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31879
  | _ => fallback

@[reducible] def lookup_4_3_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 47021
  | 2 => 14428
  | _ => fallback

@[reducible] def lookup_4_3_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 54598
  | 7 => 30466
  | _ => fallback

@[reducible] def lookup_4_3_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48484
  | 6 => 14346
  | _ => fallback

@[reducible] def lookup_4_3_4_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32280
  | _ => fallback

@[reducible] def lookup_4_3_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 45185
  | 7 => 14369
  | _ => fallback

@[reducible] def lookup_4_3_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56088
  | 5 => 22993
  | 6 => 2698
  | _ => fallback

@[reducible] def lookup_4_3_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49382
  | 4 => 8652
  | _ => fallback

@[reducible] def lookup_4_3_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55891
  | 6 => 25431
  | _ => fallback

@[reducible] def lookup_4_3_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47708
  | 5 => 4319
  | _ => fallback

@[reducible] def lookup_4_3_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 54961
  | 3 => 24487
  | 4 => 690
  | _ => fallback

@[reducible] def lookup_4_3_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 15631
  | _ => fallback

@[reducible] def lookup_4_3_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47517
  | 6 => 13884
  | _ => fallback

@[reducible] def lookup_4_3_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56082
  | 4 => 23000
  | 5 => 2696
  | _ => fallback

@[reducible] def lookup_4_3_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 46285
  | 3 => 4948
  | 4 => 229
  | _ => fallback

@[reducible] def lookup_4_3_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 32001
  | 2 => 3159
  | _ => fallback

@[reducible] def lookup_4_3_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48483
  | 4 => 14345
  | _ => fallback

@[reducible] def lookup_4_3_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 26960
  | 3 => 3143
  | _ => fallback

@[reducible] def lookup_4_3_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 15656
  | _ => fallback

@[reducible] def lookup_4_3_4_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 15150
  | _ => fallback

@[reducible] def lookup_4_3_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 43863
  | _ => fallback

@[reducible] def lookup_4_3_5_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 31929
  | _ => fallback

@[reducible] def lookup_4_3_5_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 15151
  | _ => fallback

@[reducible] def lookup_4_3_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 54954
  | 7 => 31979
  | _ => fallback

@[reducible] def lookup_4_3_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46297
  | 6 => 7792
  | _ => fallback

@[reducible] def lookup_4_3_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26961
  | 5 => 3145
  | _ => fallback

@[reducible] def lookup_4_3_5_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 16459
  | _ => fallback

@[reducible] def lookup_4_3_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 48479
  | 7 => 15146
  | _ => fallback

@[reducible] def lookup_4_3_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56242
  | 5 => 24498
  | 6 => 3157
  | _ => fallback

@[reducible] def lookup_4_3_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47323
  | 4 => 5635
  | 5 => 298
  | _ => fallback

@[reducible] def lookup_4_3_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 33451
  | 3 => 3659
  | _ => fallback

@[reducible] def lookup_4_3_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 30755
  | _ => fallback

@[reducible] def lookup_4_3_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46309
  | 5 => 7769
  | _ => fallback

@[reducible] def lookup_4_3_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 55274
  | 3 => 26007
  | 4 => 851
  | _ => fallback

@[reducible] def lookup_4_3_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 45038
  | 2 => 8715
  | 3 => 380
  | _ => fallback

@[reducible] def lookup_4_3_5_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31906
  | _ => fallback

@[reducible] def lookup_4_3_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 49381
  | 3 => 8663
  | _ => fallback

@[reducible] def lookup_4_3_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 33499
  | 2 => 3672
  | _ => fallback

@[reducible] def lookup_4_3_5_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 32279
  | _ => fallback

@[reducible] def lookup_4_3_5_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 16458
  | _ => fallback

@[reducible] def lookup_4_3_6_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 33401
  | _ => fallback

@[reducible] def lookup_4_3_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48021
  | 5 => 15719
  | _ => fallback

@[reducible] def lookup_4_3_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49388
  | 6 => 15630
  | _ => fallback

@[reducible] def lookup_4_3_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28499
  | 5 => 3657
  | _ => fallback

@[reducible] def lookup_4_3_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 16991
  | _ => fallback

@[reducible] def lookup_4_3_6_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 33378
  | _ => fallback

@[reducible] def lookup_4_3_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50224
  | 4 => 9628
  | _ => fallback

@[reducible] def lookup_4_3_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 34902
  | 3 => 4223
  | _ => fallback

@[reducible] def lookup_4_3_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34850
  | 4 => 4553
  | _ => fallback

@[reducible] def lookup_4_3_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 16963
  | _ => fallback

@[reducible] def lookup_4_3_7_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 16465
  | _ => fallback

@[reducible] def lookup_4_3_7_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33789
  | _ => fallback

@[reducible] def lookup_4_3_7_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 17821
  | _ => fallback

@[reducible] def lookup_4_4_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 30748
  | _ => fallback

@[reducible] def lookup_4_4_1_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44957
  | 5 => 13857
  | _ => fallback

@[reducible] def lookup_4_4_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43851
  | _ => fallback

@[reducible] def lookup_4_4_1_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31915
  | _ => fallback

@[reducible] def lookup_4_4_1_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 15123
  | _ => fallback

@[reducible] def lookup_4_4_1_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44982
  | 4 => 13485
  | _ => fallback

@[reducible] def lookup_4_4_1_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 32273
  | _ => fallback

@[reducible] def lookup_4_4_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 32268
  | _ => fallback

@[reducible] def lookup_4_4_2_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46042
  | 6 => 15118
  | _ => fallback

@[reducible] def lookup_4_4_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 48472
  | 7 => 15139
  | _ => fallback

@[reducible] def lookup_4_4_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55184
  | 5 => 25424
  | 6 => 3491
  | _ => fallback

@[reducible] def lookup_4_4_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47085
  | 4 => 14480
  | _ => fallback

@[reducible] def lookup_4_4_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54950
  | 6 => 31965
  | _ => fallback

@[reducible] def lookup_4_4_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46303
  | 5 => 7778
  | _ => fallback

@[reducible] def lookup_4_4_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 26954
  | 4 => 3140
  | _ => fallback

@[reducible] def lookup_4_4_2_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 16431
  | _ => fallback

@[reducible] def lookup_4_4_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45010
  | _ => fallback

@[reducible] def lookup_4_4_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55266
  | 4 => 25345
  | 5 => 3453
  | _ => fallback

@[reducible] def lookup_4_4_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 49375
  | 3 => 8672
  | _ => fallback

@[reducible] def lookup_4_4_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 33776
  | 2 => 4038
  | _ => fallback

@[reducible] def lookup_4_4_2_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46067
  | 4 => 14727
  | _ => fallback

@[reducible] def lookup_4_4_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 33470
  | 3 => 3978
  | _ => fallback

@[reducible] def lookup_4_4_2_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 16452
  | _ => fallback

@[reducible] def lookup_4_4_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 45026
  | _ => fallback

@[reducible] def lookup_4_4_3_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 33437
  | _ => fallback

@[reducible] def lookup_4_4_3_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 16438
  | _ => fallback

@[reducible] def lookup_4_4_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 55270
  | 7 => 33485
  | _ => fallback

@[reducible] def lookup_4_4_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47335
  | 6 => 8701
  | _ => fallback

@[reducible] def lookup_4_4_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28493
  | 5 => 3652
  | _ => fallback

@[reducible] def lookup_4_4_3_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 17794
  | _ => fallback

@[reducible] def lookup_4_4_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 49377
  | 7 => 16454
  | _ => fallback

@[reducible] def lookup_4_4_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56378
  | 5 => 26019
  | 6 => 3673
  | _ => fallback

@[reducible] def lookup_4_4_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48298
  | 4 => 6387
  | 5 => 386
  | _ => fallback

@[reducible] def lookup_4_4_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 34937
  | 3 => 4219
  | _ => fallback

@[reducible] def lookup_4_4_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 32275
  | _ => fallback

@[reducible] def lookup_4_4_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47341
  | 5 => 8691
  | _ => fallback

@[reducible] def lookup_4_4_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 55549
  | 3 => 27542
  | 4 => 1044
  | _ => fallback

@[reducible] def lookup_4_4_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 46141
  | 2 => 9683
  | 3 => 488
  | _ => fallback

@[reducible] def lookup_4_4_3_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33427
  | _ => fallback

@[reducible] def lookup_4_4_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 50217
  | 3 => 9641
  | _ => fallback

@[reducible] def lookup_4_4_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 34984
  | 2 => 4242
  | _ => fallback

@[reducible] def lookup_4_4_3_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 33782
  | _ => fallback

@[reducible] def lookup_4_4_3_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 17814
  | _ => fallback

@[reducible] def lookup_4_4_4_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 46099
  | 7 => 14732
  | _ => fallback

@[reducible] def lookup_4_4_4_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 33783
  | _ => fallback

@[reducible] def lookup_4_4_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 46125
  | _ => fallback

@[reducible] def lookup_4_4_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55545
  | 6 => 26874
  | 7 => 4000
  | _ => fallback

@[reducible] def lookup_4_4_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50218
  | 5 => 9651
  | _ => fallback

@[reducible] def lookup_4_4_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 35264
  | 4 => 4641
  | _ => fallback

@[reducible] def lookup_4_4_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 33778
  | _ => fallback

@[reducible] def lookup_4_4_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48310
  | 6 => 9672
  | _ => fallback

@[reducible] def lookup_4_4_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55785
  | 4 => 29080
  | 5 => 1272
  | _ => fallback

@[reducible] def lookup_4_4_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 47155
  | 3 => 10695
  | 4 => 617
  | _ => fallback

@[reducible] def lookup_4_4_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55470
  | 5 => 26956
  | 6 => 4040
  | _ => fallback

@[reducible] def lookup_4_4_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49213
  | 4 => 7203
  | 5 => 496
  | _ => fallback

@[reducible] def lookup_4_4_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 28411
  | 3 => 1536
  | _ => fallback

@[reducible] def lookup_4_4_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 16026
  | _ => fallback

@[reducible] def lookup_4_4_4_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46076
  | 5 => 15125
  | _ => fallback

@[reducible] def lookup_4_4_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28492
  | 4 => 3650
  | _ => fallback

@[reducible] def lookup_4_4_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 47179
  | 2 => 10716
  | 3 => 615
  | _ => fallback

@[reducible] def lookup_4_4_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 4601
  | _ => fallback

@[reducible] def lookup_4_4_4_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 16437
  | _ => fallback

@[reducible] def lookup_4_4_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 35263
  | 2 => 4640
  | _ => fallback

@[reducible] def lookup_4_4_5_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 47125
  | 7 => 16021
  | _ => fallback

@[reducible] def lookup_4_4_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34968
  | 6 => 4578
  | _ => fallback

@[reducible] def lookup_4_4_5_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 17815
  | _ => fallback

@[reducible] def lookup_4_4_5_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 34926
  | _ => fallback

@[reducible] def lookup_4_4_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50995
  | 5 => 10684
  | _ => fallback

@[reducible] def lookup_4_4_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36442
  | 4 => 4870
  | _ => fallback

@[reducible] def lookup_4_4_5_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47102
  | 6 => 16433
  | _ => fallback

@[reducible] def lookup_4_4_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30033
  | 5 => 4217
  | _ => fallback

@[reducible] def lookup_4_4_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 48119
  | 3 => 11789
  | 4 => 766
  | _ => fallback

@[reducible] def lookup_4_4_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 5237
  | _ => fallback

@[reducible] def lookup_4_4_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48082
  | 4 => 15768
  | _ => fallback

@[reducible] def lookup_4_4_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 36403
  | 3 => 4839
  | _ => fallback

@[reducible] def lookup_4_4_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 17365
  | _ => fallback

@[reducible] def lookup_4_4_5_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 17793
  | _ => fallback

@[reducible] def lookup_4_4_6_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 35270
  | _ => fallback

@[reducible] def lookup_4_4_6_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 19220
  | _ => fallback

@[reducible] def lookup_4_4_6_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 17800
  | _ => fallback

@[reducible] def lookup_4_4_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36726
  | 4 => 5301
  | _ => fallback

@[reducible] def lookup_4_4_6_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 19199
  | _ => fallback

@[reducible] def lookup_4_5_1_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47051
  | 6 => 16426
  | _ => fallback

@[reducible] def lookup_4_5_1_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31273
  | _ => fallback

@[reducible] def lookup_4_5_1_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 33387
  | _ => fallback

@[reducible] def lookup_4_5_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48027
  | 4 => 15737
  | _ => fallback

@[reducible] def lookup_4_5_1_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47076
  | 5 => 16016
  | _ => fallback

@[reducible] def lookup_4_5_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34859
  | 4 => 4562
  | _ => fallback

@[reducible] def lookup_4_5_1_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 17787
  | _ => fallback

@[reducible] def lookup_4_5_1_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 17346
  | _ => fallback

@[reducible] def lookup_4_5_2_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 34888
  | _ => fallback

@[reducible] def lookup_4_5_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48961
  | 5 => 17057
  | _ => fallback

@[reducible] def lookup_4_5_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50231
  | 6 => 16964
  | _ => fallback

@[reducible] def lookup_4_5_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30040
  | 5 => 4225
  | _ => fallback

@[reducible] def lookup_4_5_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 18371
  | _ => fallback

@[reducible] def lookup_4_5_2_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34878
  | _ => fallback

@[reducible] def lookup_4_5_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51002
  | 4 => 10669
  | _ => fallback

@[reducible] def lookup_4_5_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 36367
  | 3 => 4849
  | _ => fallback

@[reducible] def lookup_4_5_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36325
  | 4 => 5210
  | _ => fallback

@[reducible] def lookup_4_5_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 18342
  | _ => fallback

@[reducible] def lookup_4_5_3_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 48073
  | 7 => 17360
  | _ => fallback

@[reducible] def lookup_4_5_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36335
  | 6 => 5220
  | _ => fallback

@[reducible] def lookup_4_5_3_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 19193
  | _ => fallback

@[reducible] def lookup_4_5_3_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 36356
  | _ => fallback

@[reducible] def lookup_4_5_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51711
  | 5 => 11773
  | _ => fallback

@[reducible] def lookup_4_5_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37779
  | 4 => 5531
  | _ => fallback

@[reducible] def lookup_4_5_3_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48050
  | 6 => 17789
  | _ => fallback

@[reducible] def lookup_4_5_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31562
  | 5 => 4841
  | _ => fallback

@[reducible] def lookup_4_5_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 49010
  | 3 => 12940
  | 4 => 944
  | _ => fallback

@[reducible] def lookup_4_5_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 5939
  | _ => fallback

@[reducible] def lookup_4_5_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48967
  | 4 => 17075
  | _ => fallback

@[reducible] def lookup_4_5_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 37800
  | 3 => 5521
  | _ => fallback

@[reducible] def lookup_4_5_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 18748
  | _ => fallback

@[reducible] def lookup_4_5_3_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 19192
  | _ => fallback

@[reducible] def lookup_4_5_4_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 18733
  | _ => fallback

@[reducible] def lookup_4_5_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37768
  | 6 => 5928
  | _ => fallback

@[reducible] def lookup_4_5_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 19764
  | _ => fallback

@[reducible] def lookup_4_5_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49836
  | 5 => 18441
  | _ => fallback

@[reducible] def lookup_4_5_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39174
  | 4 => 6265
  | _ => fallback

@[reducible] def lookup_4_5_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 20162
  | _ => fallback

@[reducible] def lookup_4_5_4_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32799
  | _ => fallback

@[reducible] def lookup_4_5_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 19796
  | _ => fallback

@[reducible] def lookup_4_5_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 6711
  | _ => fallback

@[reducible] def lookup_4_5_5_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20639
  | _ => fallback

@[reducible] def lookup_4_6_1_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 17828
  | _ => fallback

@[reducible] def lookup_4_6_1_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35277
  | _ => fallback

@[reducible] def lookup_4_6_1_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 19227
  | _ => fallback

@[reducible] def lookup_4_6_2_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36733
  | _ => fallback

@[reducible] def lookup_4_6_2_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20668
  | _ => fallback

@[reducible] def lookup_4_6_2_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 19206
  | _ => fallback

@[reducible] def lookup_4_6_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38155
  | 4 => 6023
  | _ => fallback

@[reducible] def lookup_4_6_2_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 20646
  | _ => fallback

@[reducible] def lookup_4_6_3_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 22113
  | _ => fallback

@[reducible] def lookup_5_0_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29591
  | _ => fallback

@[reducible] def lookup_5_1_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 28181
  | _ => fallback

@[reducible] def lookup_5_1_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45942
  | 5 => 14720
  | _ => fallback

@[reducible] def lookup_5_1_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44784
  | _ => fallback

@[reducible] def lookup_5_1_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30272
  | _ => fallback

@[reducible] def lookup_5_1_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 16001
  | _ => fallback

@[reducible] def lookup_5_1_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45912
  | 4 => 15106
  | _ => fallback

@[reducible] def lookup_5_1_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 29729
  | _ => fallback

@[reducible] def lookup_5_1_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 45879
  | _ => fallback

@[reducible] def lookup_5_1_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 31792
  | _ => fallback

@[reducible] def lookup_5_1_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 17339
  | _ => fallback

@[reducible] def lookup_5_1_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 29715
  | _ => fallback

@[reducible] def lookup_5_1_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47580
  | 5 => 13197
  | _ => fallback

@[reducible] def lookup_5_1_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33288
  | 4 => 3940
  | _ => fallback

@[reducible] def lookup_5_1_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31804
  | _ => fallback

@[reducible] def lookup_5_1_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 46947
  | 3 => 14435
  | _ => fallback

@[reducible] def lookup_5_1_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 31255
  | _ => fallback

@[reducible] def lookup_5_1_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46978
  | 6 => 16419
  | _ => fallback

@[reducible] def lookup_5_1_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31267
  | _ => fallback

@[reducible] def lookup_5_1_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 33312
  | _ => fallback

@[reducible] def lookup_5_1_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47951
  | 4 => 15725
  | _ => fallback

@[reducible] def lookup_5_1_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47005
  | 5 => 16012
  | _ => fallback

@[reducible] def lookup_5_1_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34783
  | 4 => 4535
  | _ => fallback

@[reducible] def lookup_5_1_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 17779
  | _ => fallback

@[reducible] def lookup_5_1_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 17342
  | _ => fallback

@[reducible] def lookup_5_1_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32781
  | _ => fallback

@[reducible] def lookup_5_1_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 18724
  | _ => fallback

@[reducible] def lookup_5_2_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31133
  | _ => fallback

@[reducible] def lookup_5_2_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 46940
  | _ => fallback

@[reducible] def lookup_5_2_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 33305
  | _ => fallback

@[reducible] def lookup_5_2_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 18721
  | _ => fallback

@[reducible] def lookup_5_2_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 31234
  | _ => fallback

@[reducible] def lookup_5_2_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48541
  | 5 => 14417
  | _ => fallback

@[reducible] def lookup_5_2_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34776
  | 4 => 4528
  | _ => fallback

@[reducible] def lookup_5_2_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33325
  | _ => fallback

@[reducible] def lookup_5_2_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 47945
  | 3 => 15707
  | _ => fallback

@[reducible] def lookup_5_2_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 32762
  | _ => fallback

@[reducible] def lookup_5_2_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 32663
  | _ => fallback

@[reducible] def lookup_5_2_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 32692
  | _ => fallback

@[reducible] def lookup_5_2_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49436
  | 6 => 15645
  | _ => fallback

@[reducible] def lookup_5_2_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36239
  | 5 => 5170
  | _ => fallback

@[reducible] def lookup_5_2_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 47938
  | _ => fallback

@[reducible] def lookup_5_2_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54986
  | 5 => 26981
  | 6 => 5011
  | _ => fallback

@[reducible] def lookup_5_2_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50270
  | 4 => 9613
  | _ => fallback

@[reducible] def lookup_5_2_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 34175
  | 3 => 5868
  | _ => fallback

@[reducible] def lookup_5_2_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49419
  | 5 => 15698
  | _ => fallback

@[reducible] def lookup_5_2_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28513
  | 4 => 3687
  | _ => fallback

@[reducible] def lookup_5_2_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 16979
  | _ => fallback

@[reducible] def lookup_5_2_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32662
  | _ => fallback

@[reducible] def lookup_5_2_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 48882
  | 3 => 17035
  | _ => fallback

@[reducible] def lookup_5_2_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 34203
  | 2 => 5707
  | _ => fallback

@[reducible] def lookup_5_2_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 34824
  | _ => fallback

@[reducible] def lookup_5_2_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48888
  | 5 => 17045
  | _ => fallback

@[reducible] def lookup_5_2_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50250
  | 6 => 16970
  | _ => fallback

@[reducible] def lookup_5_2_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30047
  | 5 => 4235
  | _ => fallback

@[reducible] def lookup_5_2_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 18359
  | _ => fallback

@[reducible] def lookup_5_2_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34801
  | _ => fallback

@[reducible] def lookup_5_2_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51021
  | 4 => 10652
  | _ => fallback

@[reducible] def lookup_5_2_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 36302
  | 3 => 4859
  | _ => fallback

@[reducible] def lookup_5_2_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36250
  | 4 => 5181
  | _ => fallback

@[reducible] def lookup_5_2_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 18349
  | _ => fallback

@[reducible] def lookup_5_2_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34270
  | _ => fallback

@[reducible] def lookup_5_2_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 34174
  | _ => fallback

@[reducible] def lookup_5_2_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49761
  | 5 => 18417
  | _ => fallback

@[reducible] def lookup_5_2_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 35690
  | 4 => 6468
  | _ => fallback

@[reducible] def lookup_5_2_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37677
  | 5 => 5883
  | _ => fallback

@[reducible] def lookup_5_2_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 19772
  | _ => fallback

@[reducible] def lookup_5_2_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20148
  | _ => fallback

@[reducible] def lookup_5_2_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 35663
  | 3 => 6645
  | _ => fallback

@[reducible] def lookup_5_3_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47981
  | 6 => 17782
  | _ => fallback

@[reducible] def lookup_5_3_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32793
  | _ => fallback

@[reducible] def lookup_5_3_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34810
  | _ => fallback

@[reducible] def lookup_5_3_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48894
  | 4 => 17064
  | _ => fallback

@[reducible] def lookup_5_3_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48006
  | 5 => 17355
  | _ => fallback

@[reducible] def lookup_5_3_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36259
  | 4 => 5190
  | _ => fallback

@[reducible] def lookup_5_3_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 19186
  | _ => fallback

@[reducible] def lookup_5_3_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 18728
  | _ => fallback

@[reducible] def lookup_5_3_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 36288
  | _ => fallback

@[reducible] def lookup_5_3_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49767
  | 5 => 18430
  | _ => fallback

@[reducible] def lookup_5_3_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51009
  | 6 => 18343
  | _ => fallback

@[reducible] def lookup_5_3_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31569
  | 5 => 4852
  | _ => fallback

@[reducible] def lookup_5_3_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 19785
  | _ => fallback

@[reducible] def lookup_5_3_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36278
  | _ => fallback

@[reducible] def lookup_5_3_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51718
  | 4 => 11754
  | _ => fallback

@[reducible] def lookup_5_3_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 37732
  | 3 => 5533
  | _ => fallback

@[reducible] def lookup_5_3_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37690
  | 4 => 5896
  | _ => fallback

@[reducible] def lookup_5_3_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 19765
  | _ => fallback

@[reducible] def lookup_5_3_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 48946
  | 7 => 18743
  | _ => fallback

@[reducible] def lookup_5_3_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37700
  | 6 => 5906
  | _ => fallback

@[reducible] def lookup_5_3_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20633
  | _ => fallback

@[reducible] def lookup_5_3_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 37721
  | _ => fallback

@[reducible] def lookup_5_3_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52367
  | 5 => 12919
  | _ => fallback

@[reducible] def lookup_5_3_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39109
  | 4 => 6279
  | _ => fallback

@[reducible] def lookup_5_3_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48923
  | 6 => 19188
  | _ => fallback

@[reducible] def lookup_5_3_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33077
  | 5 => 5524
  | _ => fallback

@[reducible] def lookup_5_3_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 49822
  | 3 => 14138
  | 4 => 1154
  | _ => fallback

@[reducible] def lookup_5_3_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 6688
  | _ => fallback

@[reducible] def lookup_5_3_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49773
  | 4 => 18449
  | _ => fallback

@[reducible] def lookup_5_3_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 39130
  | 3 => 6267
  | _ => fallback

@[reducible] def lookup_5_3_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 20173
  | _ => fallback

@[reducible] def lookup_5_3_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 20632
  | _ => fallback

@[reducible] def lookup_5_3_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 20157
  | _ => fallback

@[reducible] def lookup_5_3_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39098
  | 6 => 6677
  | _ => fallback

@[reducible] def lookup_5_3_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 21224
  | _ => fallback

@[reducible] def lookup_5_3_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50583
  | 5 => 19860
  | _ => fallback

@[reducible] def lookup_5_3_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40457
  | 4 => 7076
  | _ => fallback

@[reducible] def lookup_5_3_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 21616
  | _ => fallback

@[reducible] def lookup_5_3_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34300
  | _ => fallback

@[reducible] def lookup_5_3_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 21247
  | _ => fallback

@[reducible] def lookup_5_3_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 7522
  | _ => fallback

@[reducible] def lookup_5_3_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 22106
  | _ => fallback

@[reducible] def lookup_5_4_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34288
  | _ => fallback

@[reducible] def lookup_5_4_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20152
  | _ => fallback

@[reducible] def lookup_5_4_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 35755
  | _ => fallback

@[reducible] def lookup_5_4_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 35664
  | _ => fallback

@[reducible] def lookup_5_4_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50577
  | 5 => 19846
  | _ => fallback

@[reducible] def lookup_5_4_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37149
  | 4 => 7293
  | _ => fallback

@[reducible] def lookup_5_4_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 39083
  | 5 => 6662
  | _ => fallback

@[reducible] def lookup_5_4_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 21233
  | _ => fallback

@[reducible] def lookup_5_4_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 21606
  | _ => fallback

@[reducible] def lookup_5_4_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 37124
  | 3 => 7487
  | _ => fallback

@[reducible] def lookup_5_4_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 21611
  | _ => fallback

@[reducible] def lookup_5_4_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40441
  | 6 => 7506
  | _ => fallback

@[reducible] def lookup_5_4_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 22710
  | _ => fallback

@[reducible] def lookup_5_4_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51328
  | 5 => 21309
  | _ => fallback

@[reducible] def lookup_5_4_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41757
  | 4 => 7950
  | _ => fallback

@[reducible] def lookup_5_4_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 23099
  | _ => fallback

@[reducible] def lookup_5_4_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35773
  | _ => fallback

@[reducible] def lookup_5_4_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 22721
  | _ => fallback

@[reducible] def lookup_5_4_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 8416
  | _ => fallback

@[reducible] def lookup_5_4_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 23094
  | _ => fallback

@[reducible] def lookup_5_4_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38548
  | 5 => 8395
  | _ => fallback

@[reducible] def lookup_5_4_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37212
  | _ => fallback

@[reducible] def lookup_5_4_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24222
  | _ => fallback

@[reducible] def lookup_5_4_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 9362
  | _ => fallback

@[reducible] def lookup_5_4_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38572
  | 4 => 8184
  | _ => fallback

@[reducible] def lookup_5_4_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 24602
  | _ => fallback

@[reducible] def lookup_5_5_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23607
  | _ => fallback

@[reducible] def lookup_6_1_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33817
  | _ => fallback

@[reducible] def lookup_6_1_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 16500
  | _ => fallback

@[reducible] def lookup_6_1_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 17849
  | _ => fallback

@[reducible] def lookup_6_1_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35284
  | _ => fallback

@[reducible] def lookup_6_1_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 19249
  | _ => fallback

@[reducible] def lookup_6_2_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 19234
  | _ => fallback

@[reducible] def lookup_6_2_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36740
  | _ => fallback

@[reducible] def lookup_6_2_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 20675
  | _ => fallback

@[reducible] def lookup_6_2_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38162
  | _ => fallback

@[reducible] def lookup_6_2_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 22143
  | _ => fallback

@[reducible] def lookup_6_2_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 20653
  | _ => fallback

@[reducible] def lookup_6_2_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39544
  | 4 => 6809
  | _ => fallback

@[reducible] def lookup_6_2_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 22120
  | _ => fallback

@[reducible] def lookup_6_2_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23614
  | _ => fallback

@[reducible] def lookup_6_3_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 25126
  | _ => fallback

@[reducible] def lookup_0_5_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_0_5_5_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_0_6_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_0_6_3_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_0_6_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_0_6_4_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_0_6_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_0_6_4_4_4 c0 fallback
  | 5 => lookup_0_6_4_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_0_6_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_0_6_4_5_3 c0 fallback
  | 4 => lookup_0_6_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_0_6_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_0_6_5_3_3 c0 fallback
  | 4 => lookup_0_6_5_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_0_6_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_0_6_5_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_0_7_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_0_7_3_4_4 c0 fallback
  | 5 => lookup_0_7_3_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_0_7_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_0_7_3_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_0_7_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_0_7_4_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_0_7_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_0_7_4_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_3_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_3_6_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_4_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_1_4_4_4_5 c0 fallback
  | 6 => lookup_1_4_4_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_4_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_4_4_5_4 c0 fallback
  | 5 => lookup_1_4_4_5_5 c0 fallback
  | 6 => lookup_1_4_4_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_4_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_4_4_6_4 c0 fallback
  | 5 => lookup_1_4_4_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_4_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_4_5_3_4 c0 fallback
  | 5 => lookup_1_4_5_3_5 c0 fallback
  | 6 => lookup_1_4_5_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_4_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_1_4_5_4_3 c0 fallback
  | 4 => lookup_1_4_5_4_4 c0 fallback
  | 5 => lookup_1_4_5_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_4_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_1_4_5_5_3 c0 fallback
  | 4 => lookup_1_4_5_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_4_5_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_1_4_5_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_4_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_4_6_2_4 c0 fallback
  | 5 => lookup_1_4_6_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_4_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_1_4_6_3_3 c0 fallback
  | 4 => lookup_1_4_6_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_4_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_1_4_6_4_2 c0 fallback
  | 3 => lookup_1_4_6_4_3 c0 fallback
  | 4 => lookup_1_4_6_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_4_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_1_4_6_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_4_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_1_4_7_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_4_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_1_4_7_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_1_5_2_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_1_5_3_4_5 c0 fallback
  | 6 => lookup_1_5_3_4_6 c0 fallback
  | 7 => lookup_1_5_3_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_5_3_5_4 c0 fallback
  | 5 => lookup_1_5_3_5_5 c0 fallback
  | 6 => lookup_1_5_3_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_5_3_6_4 c0 fallback
  | 5 => lookup_1_5_3_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_3_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_5_3_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_1_5_4_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_5_4_3_4 c0 fallback
  | 5 => lookup_1_5_4_3_5 c0 fallback
  | 6 => lookup_1_5_4_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_1_5_4_4_3 c0 fallback
  | 4 => lookup_1_5_4_4_4 c0 fallback
  | 5 => lookup_1_5_4_4_5 c0 fallback
  | 6 => lookup_1_5_4_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_1_5_4_5_3 c0 fallback
  | 4 => lookup_1_5_4_5_4 c0 fallback
  | 5 => lookup_1_5_4_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_1_5_4_6_2 c0 fallback
  | 3 => lookup_1_5_4_6_3 c0 fallback
  | 4 => lookup_1_5_4_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_5_5_2_4 c0 fallback
  | 5 => lookup_1_5_5_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_1_5_5_3_3 c0 fallback
  | 4 => lookup_1_5_5_3_4 c0 fallback
  | 5 => lookup_1_5_5_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_1_5_5_4_2 c0 fallback
  | 3 => lookup_1_5_5_4_3 c0 fallback
  | 4 => lookup_1_5_5_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_1_5_5_5_2 c0 fallback
  | 3 => lookup_1_5_5_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_5_6_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_1_5_6_2_2 c0 fallback
  | 3 => lookup_1_5_6_2_3 c0 fallback
  | 4 => lookup_1_5_6_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_1_5_6_3_2 c0 fallback
  | 3 => lookup_1_5_6_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_1_5_6_4_1 c0 fallback
  | 2 => lookup_1_5_6_4_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_6_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_1_6_2_4_6 c0 fallback
  | 7 => lookup_1_6_2_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_6_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_1_6_2_5_5 c0 fallback
  | 6 => lookup_1_6_2_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_6_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_6_2_6_4 c0 fallback
  | 5 => lookup_1_6_2_6_5 c0 fallback
  | 6 => lookup_1_6_2_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_6_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_6_2_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_6_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_1_6_3_3_5 c0 fallback
  | 6 => lookup_1_6_3_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_6_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_6_3_4_4 c0 fallback
  | 5 => lookup_1_6_3_4_5 c0 fallback
  | 6 => lookup_1_6_3_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_6_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_1_6_3_5_3 c0 fallback
  | 4 => lookup_1_6_3_5_4 c0 fallback
  | 5 => lookup_1_6_3_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_6_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_1_6_3_6_3 c0 fallback
  | 4 => lookup_1_6_3_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_6_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_6_4_2_4 c0 fallback
  | 5 => lookup_1_6_4_2_5 c0 fallback
  | 6 => lookup_1_6_4_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_6_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_1_6_4_3_3 c0 fallback
  | 4 => lookup_1_6_4_3_4 c0 fallback
  | 5 => lookup_1_6_4_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_6_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_1_6_4_4_2 c0 fallback
  | 3 => lookup_1_6_4_4_3 c0 fallback
  | 4 => lookup_1_6_4_4_4 c0 fallback
  | 5 => lookup_1_6_4_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_6_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_1_6_4_5_2 c0 fallback
  | 3 => lookup_1_6_4_5_3 c0 fallback
  | 4 => lookup_1_6_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_6_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_1_6_4_6_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_6_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_6_5_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_6_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_1_6_5_2_3 c0 fallback
  | 4 => lookup_1_6_5_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_6_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_1_6_5_3_2 c0 fallback
  | 3 => lookup_1_6_5_3_3 c0 fallback
  | 4 => lookup_1_6_5_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_6_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_1_6_5_4_1 c0 fallback
  | 2 => lookup_1_6_5_4_2 c0 fallback
  | 3 => lookup_1_6_5_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_6_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_1_6_6_2_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_7_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_1_7_1_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_7_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_1_7_1_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_7_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_1_7_2_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_7_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_7_2_4_4 c0 fallback
  | 5 => lookup_1_7_2_4_5 c0 fallback
  | 6 => lookup_1_7_2_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_7_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_7_2_5_4 c0 fallback
  | 5 => lookup_1_7_2_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_7_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_1_7_2_6_3 c0 fallback
  | 4 => lookup_1_7_2_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_7_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_1_7_3_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_7_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_7_3_3_4 c0 fallback
  | 5 => lookup_1_7_3_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_7_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_1_7_3_4_3 c0 fallback
  | 4 => lookup_1_7_3_4_4 c0 fallback
  | 5 => lookup_1_7_3_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_7_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_1_7_3_5_2 c0 fallback
  | 3 => lookup_1_7_3_5_3 c0 fallback
  | 4 => lookup_1_7_3_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_7_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_1_7_4_2_3 c0 fallback
  | 4 => lookup_1_7_4_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_7_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_1_7_4_3_2 c0 fallback
  | 3 => lookup_1_7_4_3_3 c0 fallback
  | 4 => lookup_1_7_4_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_7_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_1_7_4_4_2 c0 fallback
  | 3 => lookup_1_7_4_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_8_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_8_2_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_2_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_2_5_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_2_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_2_6_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_2_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_2_6_4_4 c0 fallback
  | 5 => lookup_2_2_6_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_2_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_2_6_5_3 c0 fallback
  | 4 => lookup_2_2_6_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_2_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_2_7_3_3 c0 fallback
  | 4 => lookup_2_2_7_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_2_7_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_2_7_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_2_3_3_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_3_4_4_5 c0 fallback
  | 6 => lookup_2_3_4_4_6 c0 fallback
  | 7 => lookup_2_3_4_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_3_4_5_4 c0 fallback
  | 5 => lookup_2_3_4_5_5 c0 fallback
  | 6 => lookup_2_3_4_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_3_4_6_4 c0 fallback
  | 5 => lookup_2_3_4_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_4_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_3_4_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_2_3_5_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_3_5_3_4 c0 fallback
  | 5 => lookup_2_3_5_3_5 c0 fallback
  | 6 => lookup_2_3_5_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_3_5_4_3 c0 fallback
  | 4 => lookup_2_3_5_4_4 c0 fallback
  | 5 => lookup_2_3_5_4_5 c0 fallback
  | 6 => lookup_2_3_5_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_3_5_5_3 c0 fallback
  | 4 => lookup_2_3_5_5_4 c0 fallback
  | 5 => lookup_2_3_5_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_5_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_3_5_6_2 c0 fallback
  | 3 => lookup_2_3_5_6_3 c0 fallback
  | 4 => lookup_2_3_5_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_3_6_2_4 c0 fallback
  | 5 => lookup_2_3_6_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_3_6_3_3 c0 fallback
  | 4 => lookup_2_3_6_3_4 c0 fallback
  | 5 => lookup_2_3_6_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_3_6_4_2 c0 fallback
  | 3 => lookup_2_3_6_4_3 c0 fallback
  | 4 => lookup_2_3_6_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_3_6_5_2 c0 fallback
  | 3 => lookup_2_3_6_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_7_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_3_7_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_3_7_2_2 c0 fallback
  | 3 => lookup_2_3_7_2_3 c0 fallback
  | 4 => lookup_2_3_7_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_3_7_3_2 c0 fallback
  | 3 => lookup_2_3_7_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_7_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_2_3_7_4_1 c0 fallback
  | 2 => lookup_2_3_7_4_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_2_4_2_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_2_4_2_6_6 c0 fallback
  | 7 => lookup_2_4_2_6_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_4_2_7_5 c0 fallback
  | 6 => lookup_2_4_2_7_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_2_4_3_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_4_3_4_5 c0 fallback
  | 6 => lookup_2_4_3_4_6 c0 fallback
  | 7 => lookup_2_4_3_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_4_3_5_4 c0 fallback
  | 5 => lookup_2_4_3_5_5 c0 fallback
  | 6 => lookup_2_4_3_5_6 c0 fallback
  | 7 => lookup_2_4_3_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_4_3_6_4 c0 fallback
  | 5 => lookup_2_4_3_6_5 c0 fallback
  | 6 => lookup_2_4_3_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_3_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_4_3_7_3 c0 fallback
  | 4 => lookup_2_4_3_7_4 c0 fallback
  | 5 => lookup_2_4_3_7_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_2_4_4_2_6 c0 fallback
  | 7 => lookup_2_4_4_2_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_4_4_3_4 c0 fallback
  | 5 => lookup_2_4_4_3_5 c0 fallback
  | 6 => lookup_2_4_4_3_6 c0 fallback
  | 7 => lookup_2_4_4_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_4_4_4_3 c0 fallback
  | 4 => lookup_2_4_4_4_4 c0 fallback
  | 5 => lookup_2_4_4_4_5 c0 fallback
  | 6 => lookup_2_4_4_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_4_4_5_3 c0 fallback
  | 4 => lookup_2_4_4_5_4 c0 fallback
  | 5 => lookup_2_4_4_5_5 c0 fallback
  | 6 => lookup_2_4_4_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_4_4_6_2 c0 fallback
  | 3 => lookup_2_4_4_6_3 c0 fallback
  | 4 => lookup_2_4_4_6_4 c0 fallback
  | 5 => lookup_2_4_4_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_4_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_4_4_7_2 c0 fallback
  | 3 => lookup_2_4_4_7_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_4_5_1_5 c0 fallback
  | 6 => lookup_2_4_5_1_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_4_5_2_4 c0 fallback
  | 5 => lookup_2_4_5_2_5 c0 fallback
  | 6 => lookup_2_4_5_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_4_5_3_3 c0 fallback
  | 4 => lookup_2_4_5_3_4 c0 fallback
  | 5 => lookup_2_4_5_3_5 c0 fallback
  | 6 => lookup_2_4_5_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_4_5_4_2 c0 fallback
  | 3 => lookup_2_4_5_4_3 c0 fallback
  | 4 => lookup_2_4_5_4_4 c0 fallback
  | 5 => lookup_2_4_5_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_2_4_5_5_1 c0 fallback
  | 2 => lookup_2_4_5_5_2 c0 fallback
  | 3 => lookup_2_4_5_5_3 c0 fallback
  | 4 => lookup_2_4_5_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_5_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_2_4_5_6_1 c0 fallback
  | 2 => lookup_2_4_5_6_2 c0 fallback
  | 3 => lookup_2_4_5_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_4_6_1_3 c0 fallback
  | 4 => lookup_2_4_6_1_4 c0 fallback
  | 5 => lookup_2_4_6_1_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_4_6_2_2 c0 fallback
  | 3 => lookup_2_4_6_2_3 c0 fallback
  | 4 => lookup_2_4_6_2_4 c0 fallback
  | 5 => lookup_2_4_6_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_2_4_6_3_1 c0 fallback
  | 2 => lookup_2_4_6_3_2 c0 fallback
  | 3 => lookup_2_4_6_3_3 c0 fallback
  | 4 => lookup_2_4_6_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_2_4_6_4_1 c0 fallback
  | 2 => lookup_2_4_6_4_2 c0 fallback
  | 3 => lookup_2_4_6_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_2_4_6_5_1 c0 fallback
  | 2 => lookup_2_4_6_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_7_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_4_7_1_2 c0 fallback
  | 3 => lookup_2_4_7_1_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_2_4_7_2_1 c0 fallback
  | 2 => lookup_2_4_7_2_2 c0 fallback
  | 3 => lookup_2_4_7_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_2_4_7_3_1 c0 fallback
  | 2 => lookup_2_4_7_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_2_5_1_6_6 c0 fallback
  | 7 => lookup_2_5_1_6_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_1_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_2_5_1_7_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_2_5_2_4_6 c0 fallback
  | 7 => lookup_2_5_2_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_5_2_5_5 c0 fallback
  | 6 => lookup_2_5_2_5_6 c0 fallback
  | 7 => lookup_2_5_2_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_5_2_6_4 c0 fallback
  | 5 => lookup_2_5_2_6_5 c0 fallback
  | 6 => lookup_2_5_2_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_5_2_7_4 c0 fallback
  | 5 => lookup_2_5_2_7_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_2_5_3_2_6 c0 fallback
  | 7 => lookup_2_5_3_2_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_5_3_3_5 c0 fallback
  | 6 => lookup_2_5_3_3_6 c0 fallback
  | 7 => lookup_2_5_3_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_5_3_4_4 c0 fallback
  | 5 => lookup_2_5_3_4_5 c0 fallback
  | 6 => lookup_2_5_3_4_6 c0 fallback
  | 7 => lookup_2_5_3_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_5_3_5_3 c0 fallback
  | 4 => lookup_2_5_3_5_4 c0 fallback
  | 5 => lookup_2_5_3_5_5 c0 fallback
  | 6 => lookup_2_5_3_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_5_3_6_2 c0 fallback
  | 3 => lookup_2_5_3_6_3 c0 fallback
  | 4 => lookup_2_5_3_6_4 c0 fallback
  | 5 => lookup_2_5_3_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_3_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_5_3_7_2 c0 fallback
  | 3 => lookup_2_5_3_7_3 c0 fallback
  | 4 => lookup_2_5_3_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_4_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_2_5_4_1_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_5_4_2_4 c0 fallback
  | 5 => lookup_2_5_4_2_5 c0 fallback
  | 6 => lookup_2_5_4_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_5_4_3_3 c0 fallback
  | 4 => lookup_2_5_4_3_4 c0 fallback
  | 5 => lookup_2_5_4_3_5 c0 fallback
  | 6 => lookup_2_5_4_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_5_4_4_2 c0 fallback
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

@[reducible] def lookup_2_5_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_2_5_4_6_1 c0 fallback
  | 2 => lookup_2_5_4_6_2 c0 fallback
  | 3 => lookup_2_5_4_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_5_5_1_4 c0 fallback
  | 5 => lookup_2_5_5_1_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_5_5_2_2 c0 fallback
  | 3 => lookup_2_5_5_2_3 c0 fallback
  | 4 => lookup_2_5_5_2_4 c0 fallback
  | 5 => lookup_2_5_5_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_5_5_3_2 c0 fallback
  | 3 => lookup_2_5_5_3_3 c0 fallback
  | 4 => lookup_2_5_5_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_2_5_5_4_1 c0 fallback
  | 2 => lookup_2_5_5_4_2 c0 fallback
  | 3 => lookup_2_5_5_4_3 c0 fallback
  | 4 => lookup_2_5_5_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_2_5_5_5_1 c0 fallback
  | 2 => lookup_2_5_5_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_5_6_1_2 c0 fallback
  | 3 => lookup_2_5_6_1_3 c0 fallback
  | 4 => lookup_2_5_6_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_2_5_6_2_1 c0 fallback
  | 2 => lookup_2_5_6_2_2 c0 fallback
  | 3 => lookup_2_5_6_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_2_5_6_3_1 c0 fallback
  | 2 => lookup_2_5_6_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_2_5_6_4_1 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_1_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_2_6_1_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_6_1_5_5 c0 fallback
  | 6 => lookup_2_6_1_5_6 c0 fallback
  | 7 => lookup_2_6_1_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_6_1_6_5 c0 fallback
  | 6 => lookup_2_6_1_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_1_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_6_1_7_4 c0 fallback
  | 5 => lookup_2_6_1_7_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_6_2_3_5 c0 fallback
  | 6 => lookup_2_6_2_3_6 c0 fallback
  | 7 => lookup_2_6_2_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_6_2_4_4 c0 fallback
  | 5 => lookup_2_6_2_4_5 c0 fallback
  | 6 => lookup_2_6_2_4_6 c0 fallback
  | 7 => lookup_2_6_2_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_6_2_5_3 c0 fallback
  | 4 => lookup_2_6_2_5_4 c0 fallback
  | 5 => lookup_2_6_2_5_5 c0 fallback
  | 6 => lookup_2_6_2_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_6_2_6_3 c0 fallback
  | 4 => lookup_2_6_2_6_4 c0 fallback
  | 5 => lookup_2_6_2_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_6_2_7_3 c0 fallback
  | 4 => lookup_2_6_2_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_6_3_2_5 c0 fallback
  | 6 => lookup_2_6_3_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_6_3_3_3 c0 fallback
  | 4 => lookup_2_6_3_3_4 c0 fallback
  | 5 => lookup_2_6_3_3_5 c0 fallback
  | 6 => lookup_2_6_3_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_6_3_4_3 c0 fallback
  | 4 => lookup_2_6_3_4_4 c0 fallback
  | 5 => lookup_2_6_3_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_6_3_5_2 c0 fallback
  | 3 => lookup_2_6_3_5_3 c0 fallback
  | 4 => lookup_2_6_3_5_4 c0 fallback
  | 5 => lookup_2_6_3_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_6_3_6_2 c0 fallback
  | 3 => lookup_2_6_3_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_4_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_6_4_1_4 c0 fallback
  | 5 => lookup_2_6_4_1_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_6_4_2_3 c0 fallback
  | 4 => lookup_2_6_4_2_4 c0 fallback
  | 5 => lookup_2_6_4_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_6_4_3_2 c0 fallback
  | 3 => lookup_2_6_4_3_3 c0 fallback
  | 4 => lookup_2_6_4_3_4 c0 fallback
  | 5 => lookup_2_6_4_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_2_6_4_4_1 c0 fallback
  | 2 => lookup_2_6_4_4_2 c0 fallback
  | 3 => lookup_2_6_4_4_3 c0 fallback
  | 4 => lookup_2_6_4_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_2_6_4_5_1 c0 fallback
  | 2 => lookup_2_6_4_5_2 c0 fallback
  | 3 => lookup_2_6_4_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_6_5_1_3 c0 fallback
  | 4 => lookup_2_6_5_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_6_5_2_2 c0 fallback
  | 3 => lookup_2_6_5_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_2_6_5_3_1 c0 fallback
  | 2 => lookup_2_6_5_3_2 c0 fallback
  | 3 => lookup_2_6_5_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_2_6_5_4_1 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_1_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_7_1_4_5 c0 fallback
  | 6 => lookup_2_7_1_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_7_1_5_4 c0 fallback
  | 5 => lookup_2_7_1_5_5 c0 fallback
  | 6 => lookup_2_7_1_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_7_1_6_4 c0 fallback
  | 5 => lookup_2_7_1_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_7_2_3_4 c0 fallback
  | 5 => lookup_2_7_2_3_5 c0 fallback
  | 6 => lookup_2_7_2_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_7_2_4_3 c0 fallback
  | 4 => lookup_2_7_2_4_4 c0 fallback
  | 5 => lookup_2_7_2_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_7_2_5_3 c0 fallback
  | 4 => lookup_2_7_2_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_7_2_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_7_3_2_4 c0 fallback
  | 5 => lookup_2_7_3_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_7_3_3_3 c0 fallback
  | 4 => lookup_2_7_3_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_7_3_4_2 c0 fallback
  | 3 => lookup_2_7_3_4_3 c0 fallback
  | 4 => lookup_2_7_3_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_7_3_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_7_4_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_7_4_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_1_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_1_6_4_4 c0 fallback
  | 5 => lookup_3_1_6_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_1_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_1_6_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_1_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_1_7_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_1_7_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_1_7_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_2_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_2_4_4_6 c0 fallback
  | 7 => lookup_3_2_4_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_2_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_2_4_5_5 c0 fallback
  | 6 => lookup_3_2_4_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_2_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_2_4_6_4 c0 fallback
  | 5 => lookup_3_2_4_6_5 c0 fallback
  | 6 => lookup_3_2_4_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_2_4_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_2_4_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_2_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_2_5_3_5 c0 fallback
  | 6 => lookup_3_2_5_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_2_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_2_5_4_4 c0 fallback
  | 5 => lookup_3_2_5_4_5 c0 fallback
  | 6 => lookup_3_2_5_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_2_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_2_5_5_3 c0 fallback
  | 4 => lookup_3_2_5_5_4 c0 fallback
  | 5 => lookup_3_2_5_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_2_5_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_2_5_6_3 c0 fallback
  | 4 => lookup_3_2_5_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_2_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_2_6_2_4 c0 fallback
  | 5 => lookup_3_2_6_2_5 c0 fallback
  | 6 => lookup_3_2_6_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_2_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_2_6_3_3 c0 fallback
  | 4 => lookup_3_2_6_3_4 c0 fallback
  | 5 => lookup_3_2_6_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_2_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_2_6_4_2 c0 fallback
  | 3 => lookup_3_2_6_4_3 c0 fallback
  | 4 => lookup_3_2_6_4_4 c0 fallback
  | 5 => lookup_3_2_6_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_2_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_2_6_5_2 c0 fallback
  | 3 => lookup_3_2_6_5_3 c0 fallback
  | 4 => lookup_3_2_6_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_2_6_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_2_6_6_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_2_7_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_2_7_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_2_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_2_7_2_3 c0 fallback
  | 4 => lookup_3_2_7_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_2_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_2_7_3_2 c0 fallback
  | 3 => lookup_3_2_7_3_3 c0 fallback
  | 4 => lookup_3_2_7_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_2_7_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_2_7_4_1 c0 fallback
  | 2 => lookup_3_2_7_4_2 c0 fallback
  | 3 => lookup_3_2_7_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_2_8_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_2_8_2_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_3_2_6_6 c0 fallback
  | 7 => lookup_3_3_2_6_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_3_2_7_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_3_3_4_6 c0 fallback
  | 7 => lookup_3_3_3_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_3_3_5_5 c0 fallback
  | 6 => lookup_3_3_3_5_6 c0 fallback
  | 7 => lookup_3_3_3_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_3_3_6_4 c0 fallback
  | 5 => lookup_3_3_3_6_5 c0 fallback
  | 6 => lookup_3_3_3_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_3_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_3_3_7_4 c0 fallback
  | 5 => lookup_3_3_3_7_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_3_4_2_6 c0 fallback
  | 7 => lookup_3_3_4_2_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_3_4_3_5 c0 fallback
  | 6 => lookup_3_3_4_3_6 c0 fallback
  | 7 => lookup_3_3_4_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_3_4_4_4 c0 fallback
  | 5 => lookup_3_3_4_4_5 c0 fallback
  | 6 => lookup_3_3_4_4_6 c0 fallback
  | 7 => lookup_3_3_4_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_3_4_5_3 c0 fallback
  | 4 => lookup_3_3_4_5_4 c0 fallback
  | 5 => lookup_3_3_4_5_5 c0 fallback
  | 6 => lookup_3_3_4_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_3_4_6_2 c0 fallback
  | 3 => lookup_3_3_4_6_3 c0 fallback
  | 4 => lookup_3_3_4_6_4 c0 fallback
  | 5 => lookup_3_3_4_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_4_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_3_4_7_2 c0 fallback
  | 3 => lookup_3_3_4_7_3 c0 fallback
  | 4 => lookup_3_3_4_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_3_5_1_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_3_5_2_4 c0 fallback
  | 5 => lookup_3_3_5_2_5 c0 fallback
  | 6 => lookup_3_3_5_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_3_5_3_3 c0 fallback
  | 4 => lookup_3_3_5_3_4 c0 fallback
  | 5 => lookup_3_3_5_3_5 c0 fallback
  | 6 => lookup_3_3_5_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_3_5_4_2 c0 fallback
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

@[reducible] def lookup_3_3_5_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_3_5_6_1 c0 fallback
  | 2 => lookup_3_3_5_6_2 c0 fallback
  | 3 => lookup_3_3_5_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_3_6_1_4 c0 fallback
  | 5 => lookup_3_3_6_1_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_3_6_2_2 c0 fallback
  | 3 => lookup_3_3_6_2_3 c0 fallback
  | 4 => lookup_3_3_6_2_4 c0 fallback
  | 5 => lookup_3_3_6_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_3_6_3_2 c0 fallback
  | 3 => lookup_3_3_6_3_3 c0 fallback
  | 4 => lookup_3_3_6_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_3_6_4_1 c0 fallback
  | 2 => lookup_3_3_6_4_2 c0 fallback
  | 3 => lookup_3_3_6_4_3 c0 fallback
  | 4 => lookup_3_3_6_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_3_6_5_1 c0 fallback
  | 2 => lookup_3_3_6_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_7_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_3_7_1_2 c0 fallback
  | 3 => lookup_3_3_7_1_3 c0 fallback
  | 4 => lookup_3_3_7_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_3_7_2_1 c0 fallback
  | 2 => lookup_3_3_7_2_2 c0 fallback
  | 3 => lookup_3_3_7_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_3_7_3_1 c0 fallback
  | 2 => lookup_3_3_7_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_7_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_3_7_4_1 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_3_4_1_6_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_1_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_4_1_7_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_4_2_4_6 c0 fallback
  | 7 => lookup_3_4_2_4_7 c0 fallback
  | 8 => lookup_3_4_2_4_8 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_4_2_5_5 c0 fallback
  | 6 => lookup_3_4_2_5_6 c0 fallback
  | 7 => lookup_3_4_2_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_4_2_6_4 c0 fallback
  | 5 => lookup_3_4_2_6_5 c0 fallback
  | 6 => lookup_3_4_2_6_6 c0 fallback
  | 7 => lookup_3_4_2_6_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_4_2_7_4 c0 fallback
  | 5 => lookup_3_4_2_7_5 c0 fallback
  | 6 => lookup_3_4_2_7_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_2_8 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_4_2_8_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_3_4_3_2_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_4_3_3_5 c0 fallback
  | 6 => lookup_3_4_3_3_6 c0 fallback
  | 7 => lookup_3_4_3_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_4_3_4_4 c0 fallback
  | 5 => lookup_3_4_3_4_5 c0 fallback
  | 6 => lookup_3_4_3_4_6 c0 fallback
  | 7 => lookup_3_4_3_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_4_3_5_3 c0 fallback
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

@[reducible] def lookup_3_4_3_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_4_3_7_2 c0 fallback
  | 3 => lookup_3_4_3_7_3 c0 fallback
  | 4 => lookup_3_4_3_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_4_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_4_4_1_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_4_4_2_4 c0 fallback
  | 5 => lookup_3_4_4_2_5 c0 fallback
  | 6 => lookup_3_4_4_2_6 c0 fallback
  | 7 => lookup_3_4_4_2_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_4_4_3_3 c0 fallback
  | 4 => lookup_3_4_4_3_4 c0 fallback
  | 5 => lookup_3_4_4_3_5 c0 fallback
  | 6 => lookup_3_4_4_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_4_4_4_2 c0 fallback
  | 3 => lookup_3_4_4_4_3 c0 fallback
  | 4 => lookup_3_4_4_4_4 c0 fallback
  | 5 => lookup_3_4_4_4_5 c0 fallback
  | 6 => lookup_3_4_4_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_4_4_5_2 c0 fallback
  | 3 => lookup_3_4_4_5_3 c0 fallback
  | 4 => lookup_3_4_4_5_4 c0 fallback
  | 5 => lookup_3_4_4_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_4_4_6_1 c0 fallback
  | 2 => lookup_3_4_4_6_2 c0 fallback
  | 3 => lookup_3_4_4_6_3 c0 fallback
  | 4 => lookup_3_4_4_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_4_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_4_4_7_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_4_5_1_4 c0 fallback
  | 5 => lookup_3_4_5_1_5 c0 fallback
  | 6 => lookup_3_4_5_1_6 c0 fallback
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
  | 5 => lookup_3_4_5_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_4_5_4_1 c0 fallback
  | 2 => lookup_3_4_5_4_2 c0 fallback
  | 3 => lookup_3_4_5_4_3 c0 fallback
  | 4 => lookup_3_4_5_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_4_5_5_1 c0 fallback
  | 2 => lookup_3_4_5_5_2 c0 fallback
  | 3 => lookup_3_4_5_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_5_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_4_5_6_1 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_6_0 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_4_6_0_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_4_6_1_2 c0 fallback
  | 3 => lookup_3_4_6_1_3 c0 fallback
  | 4 => lookup_3_4_6_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_4_6_2_1 c0 fallback
  | 2 => lookup_3_4_6_2_2 c0 fallback
  | 3 => lookup_3_4_6_2_3 c0 fallback
  | 4 => lookup_3_4_6_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_4_6_3_1 c0 fallback
  | 2 => lookup_3_4_6_3_2 c0 fallback
  | 3 => lookup_3_4_6_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 0 => lookup_3_4_6_4_0 c0 fallback
  | 1 => lookup_3_4_6_4_1 c0 fallback
  | 2 => lookup_3_4_6_4_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_7_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_4_7_1_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_4_7_2_1 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_1_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_3_5_1_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_5_1_5_6 c0 fallback
  | 7 => lookup_3_5_1_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_5_1_6_5 c0 fallback
  | 6 => lookup_3_5_1_6_6 c0 fallback
  | 7 => lookup_3_5_1_6_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_1_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_5_1_7_4 c0 fallback
  | 5 => lookup_3_5_1_7_5 c0 fallback
  | 6 => lookup_3_5_1_7_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_5_2_3_6 c0 fallback
  | 7 => lookup_3_5_2_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_5_2_4_4 c0 fallback
  | 5 => lookup_3_5_2_4_5 c0 fallback
  | 6 => lookup_3_5_2_4_6 c0 fallback
  | 7 => lookup_3_5_2_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_5_2_5_4 c0 fallback
  | 5 => lookup_3_5_2_5_5 c0 fallback
  | 6 => lookup_3_5_2_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_5_2_6_3 c0 fallback
  | 4 => lookup_3_5_2_6_4 c0 fallback
  | 5 => lookup_3_5_2_6_5 c0 fallback
  | 6 => lookup_3_5_2_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_5_2_7_3 c0 fallback
  | 4 => lookup_3_5_2_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_5_3_2_5 c0 fallback
  | 6 => lookup_3_5_3_2_6 c0 fallback
  | 7 => lookup_3_5_3_2_7 c0 fallback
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
  | 6 => lookup_3_5_3_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_5_3_5_2 c0 fallback
  | 3 => lookup_3_5_3_5_3 c0 fallback
  | 4 => lookup_3_5_3_5_4 c0 fallback
  | 5 => lookup_3_5_3_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_5_3_6_2 c0 fallback
  | 3 => lookup_3_5_3_6_3 c0 fallback
  | 4 => lookup_3_5_3_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_3_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_5_3_7_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_4_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_5_4_1_4 c0 fallback
  | 5 => lookup_3_5_4_1_5 c0 fallback
  | 6 => lookup_3_5_4_1_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_5_4_2_3 c0 fallback
  | 4 => lookup_3_5_4_2_4 c0 fallback
  | 5 => lookup_3_5_4_2_5 c0 fallback
  | 6 => lookup_3_5_4_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_5_4_3_2 c0 fallback
  | 3 => lookup_3_5_4_3_3 c0 fallback
  | 4 => lookup_3_5_4_3_4 c0 fallback
  | 5 => lookup_3_5_4_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_5_4_4_1 c0 fallback
  | 2 => lookup_3_5_4_4_2 c0 fallback
  | 3 => lookup_3_5_4_4_3 c0 fallback
  | 4 => lookup_3_5_4_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_5_4_5_1 c0 fallback
  | 2 => lookup_3_5_4_5_2 c0 fallback
  | 3 => lookup_3_5_4_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_5_4_6_1 c0 fallback
  | 2 => lookup_3_5_4_6_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_5_5_1_3 c0 fallback
  | 4 => lookup_3_5_5_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_5_5_2_2 c0 fallback
  | 3 => lookup_3_5_5_2_3 c0 fallback
  | 4 => lookup_3_5_5_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_5_5_3_1 c0 fallback
  | 2 => lookup_3_5_5_3_2 c0 fallback
  | 3 => lookup_3_5_5_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_5_5_4_1 c0 fallback
  | 2 => lookup_3_5_5_4_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_5_6_1_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_5_6_2_1 c0 fallback
  | 2 => lookup_3_5_6_2_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_0_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_6_0_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_1_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_6_1_4_5 c0 fallback
  | 6 => lookup_3_6_1_4_6 c0 fallback
  | 7 => lookup_3_6_1_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_6_1_5_4 c0 fallback
  | 5 => lookup_3_6_1_5_5 c0 fallback
  | 6 => lookup_3_6_1_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_6_1_6_4 c0 fallback
  | 5 => lookup_3_6_1_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_1_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_6_1_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_2_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_6_2_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_6_2_3_4 c0 fallback
  | 5 => lookup_3_6_2_3_5 c0 fallback
  | 6 => lookup_3_6_2_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_6_2_4_3 c0 fallback
  | 4 => lookup_3_6_2_4_4 c0 fallback
  | 5 => lookup_3_6_2_4_5 c0 fallback
  | 6 => lookup_3_6_2_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_6_2_5_3 c0 fallback
  | 4 => lookup_3_6_2_5_4 c0 fallback
  | 5 => lookup_3_6_2_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_6_2_6_2 c0 fallback
  | 3 => lookup_3_6_2_6_3 c0 fallback
  | 4 => lookup_3_6_2_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_6_3_2_4 c0 fallback
  | 5 => lookup_3_6_3_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_6_3_3_3 c0 fallback
  | 4 => lookup_3_6_3_3_4 c0 fallback
  | 5 => lookup_3_6_3_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_6_3_4_2 c0 fallback
  | 3 => lookup_3_6_3_4_3 c0 fallback
  | 4 => lookup_3_6_3_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_6_3_5_2 c0 fallback
  | 3 => lookup_3_6_3_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_4_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_6_4_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_6_4_2_2 c0 fallback
  | 3 => lookup_3_6_4_2_3 c0 fallback
  | 4 => lookup_3_6_4_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_6_4_3_2 c0 fallback
  | 3 => lookup_3_6_4_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_6_4_4_1 c0 fallback
  | 2 => lookup_3_6_4_4_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_1_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_7_1_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_7_1_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_7_2_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_7_2_4_3 c0 fallback
  | 4 => lookup_3_7_2_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_1_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_1_4_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_1_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_1_4_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_1_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_1_5_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_1_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_1_5_4_4 c0 fallback
  | 5 => lookup_4_1_5_4_5 c0 fallback
  | 6 => lookup_4_1_5_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_1_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_1_5_5_4 c0 fallback
  | 5 => lookup_4_1_5_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_1_5_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_1_5_6_3 c0 fallback
  | 4 => lookup_4_1_5_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_1_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_1_6_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_1_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_1_6_3_4 c0 fallback
  | 5 => lookup_4_1_6_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_1_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_1_6_4_3 c0 fallback
  | 4 => lookup_4_1_6_4_4 c0 fallback
  | 5 => lookup_4_1_6_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_1_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_1_6_5_2 c0 fallback
  | 3 => lookup_4_1_6_5_3 c0 fallback
  | 4 => lookup_4_1_6_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_1_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_1_7_2_3 c0 fallback
  | 4 => lookup_4_1_7_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_1_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_1_7_3_2 c0 fallback
  | 3 => lookup_4_1_7_3_3 c0 fallback
  | 4 => lookup_4_1_7_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_1_7_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_1_7_4_2 c0 fallback
  | 3 => lookup_4_1_7_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_4_2_3_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_2_3_5_5 c0 fallback
  | 6 => lookup_4_2_3_5_6 c0 fallback
  | 7 => lookup_4_2_3_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_2_3_6_5 c0 fallback
  | 6 => lookup_4_2_3_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_3_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_2_3_7_4 c0 fallback
  | 5 => lookup_4_2_3_7_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_2_4_3_5 c0 fallback
  | 6 => lookup_4_2_4_3_6 c0 fallback
  | 7 => lookup_4_2_4_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_2_4_4_4 c0 fallback
  | 5 => lookup_4_2_4_4_5 c0 fallback
  | 6 => lookup_4_2_4_4_6 c0 fallback
  | 7 => lookup_4_2_4_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_2_4_5_3 c0 fallback
  | 4 => lookup_4_2_4_5_4 c0 fallback
  | 5 => lookup_4_2_4_5_5 c0 fallback
  | 6 => lookup_4_2_4_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_2_4_6_3 c0 fallback
  | 4 => lookup_4_2_4_6_4 c0 fallback
  | 5 => lookup_4_2_4_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_4_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_2_4_7_3 c0 fallback
  | 4 => lookup_4_2_4_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_2_5_2_5 c0 fallback
  | 6 => lookup_4_2_5_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_2_5_3_3 c0 fallback
  | 4 => lookup_4_2_5_3_4 c0 fallback
  | 5 => lookup_4_2_5_3_5 c0 fallback
  | 6 => lookup_4_2_5_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_2_5_4_3 c0 fallback
  | 4 => lookup_4_2_5_4_4 c0 fallback
  | 5 => lookup_4_2_5_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_2_5_5_2 c0 fallback
  | 3 => lookup_4_2_5_5_3 c0 fallback
  | 4 => lookup_4_2_5_5_4 c0 fallback
  | 5 => lookup_4_2_5_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_5_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_2_5_6_2 c0 fallback
  | 3 => lookup_4_2_5_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_2_6_1_4 c0 fallback
  | 5 => lookup_4_2_6_1_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_2_6_2_3 c0 fallback
  | 4 => lookup_4_2_6_2_4 c0 fallback
  | 5 => lookup_4_2_6_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_2_6_3_2 c0 fallback
  | 3 => lookup_4_2_6_3_3 c0 fallback
  | 4 => lookup_4_2_6_3_4 c0 fallback
  | 5 => lookup_4_2_6_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_2_6_4_1 c0 fallback
  | 2 => lookup_4_2_6_4_2 c0 fallback
  | 3 => lookup_4_2_6_4_3 c0 fallback
  | 4 => lookup_4_2_6_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_2_6_5_1 c0 fallback
  | 2 => lookup_4_2_6_5_2 c0 fallback
  | 3 => lookup_4_2_6_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_7_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_2_7_1_3 c0 fallback
  | 4 => lookup_4_2_7_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_2_7_2_2 c0 fallback
  | 3 => lookup_4_2_7_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_2_7_3_1 c0 fallback
  | 2 => lookup_4_2_7_3_2 c0 fallback
  | 3 => lookup_4_2_7_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_7_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_2_7_4_1 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_4_3_2_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_3_2_5_6 c0 fallback
  | 7 => lookup_4_3_2_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_3_2_6_5 c0 fallback
  | 6 => lookup_4_3_2_6_6 c0 fallback
  | 7 => lookup_4_3_2_6_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_3_2_7_4 c0 fallback
  | 5 => lookup_4_3_2_7_5 c0 fallback
  | 6 => lookup_4_3_2_7_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_3_3_3_6 c0 fallback
  | 7 => lookup_4_3_3_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_3_3_4_4 c0 fallback
  | 5 => lookup_4_3_3_4_5 c0 fallback
  | 6 => lookup_4_3_3_4_6 c0 fallback
  | 7 => lookup_4_3_3_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_3_3_5_4 c0 fallback
  | 5 => lookup_4_3_3_5_5 c0 fallback
  | 6 => lookup_4_3_3_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_3_3_6_3 c0 fallback
  | 4 => lookup_4_3_3_6_4 c0 fallback
  | 5 => lookup_4_3_3_6_5 c0 fallback
  | 6 => lookup_4_3_3_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_3_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_3_3_7_3 c0 fallback
  | 4 => lookup_4_3_3_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_3_4_2_5 c0 fallback
  | 6 => lookup_4_3_4_2_6 c0 fallback
  | 7 => lookup_4_3_4_2_7 c0 fallback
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
  | 6 => lookup_4_3_4_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_3_4_5_2 c0 fallback
  | 3 => lookup_4_3_4_5_3 c0 fallback
  | 4 => lookup_4_3_4_5_4 c0 fallback
  | 5 => lookup_4_3_4_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_3_4_6_2 c0 fallback
  | 3 => lookup_4_3_4_6_3 c0 fallback
  | 4 => lookup_4_3_4_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_4_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_3_4_7_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_3_5_1_4 c0 fallback
  | 5 => lookup_4_3_5_1_5 c0 fallback
  | 6 => lookup_4_3_5_1_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_3_5_2_3 c0 fallback
  | 4 => lookup_4_3_5_2_4 c0 fallback
  | 5 => lookup_4_3_5_2_5 c0 fallback
  | 6 => lookup_4_3_5_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_3_5_3_2 c0 fallback
  | 3 => lookup_4_3_5_3_3 c0 fallback
  | 4 => lookup_4_3_5_3_4 c0 fallback
  | 5 => lookup_4_3_5_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_3_5_4_1 c0 fallback
  | 2 => lookup_4_3_5_4_2 c0 fallback
  | 3 => lookup_4_3_5_4_3 c0 fallback
  | 4 => lookup_4_3_5_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_3_5_5_1 c0 fallback
  | 2 => lookup_4_3_5_5_2 c0 fallback
  | 3 => lookup_4_3_5_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_5_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_3_5_6_1 c0 fallback
  | 2 => lookup_4_3_5_6_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_3_6_1_3 c0 fallback
  | 4 => lookup_4_3_6_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_3_6_2_2 c0 fallback
  | 3 => lookup_4_3_6_2_3 c0 fallback
  | 4 => lookup_4_3_6_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_3_6_3_1 c0 fallback
  | 2 => lookup_4_3_6_3_2 c0 fallback
  | 3 => lookup_4_3_6_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_3_6_4_1 c0 fallback
  | 2 => lookup_4_3_6_4_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_7_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_3_7_1_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_3_7_2_1 c0 fallback
  | 2 => lookup_4_3_7_2_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_4_1_5_6 c0 fallback
  | 7 => lookup_4_4_1_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_4_1_6_5 c0 fallback
  | 6 => lookup_4_4_1_6_6 c0 fallback
  | 7 => lookup_4_4_1_6_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_1_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_4_1_7_5 c0 fallback
  | 6 => lookup_4_4_1_7_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_4_2_3_6 c0 fallback
  | 7 => lookup_4_4_2_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_4_2_4_5 c0 fallback
  | 6 => lookup_4_4_2_4_6 c0 fallback
  | 7 => lookup_4_4_2_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_4_2_5_4 c0 fallback
  | 5 => lookup_4_4_2_5_5 c0 fallback
  | 6 => lookup_4_4_2_5_6 c0 fallback
  | 7 => lookup_4_4_2_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_4_2_6_3 c0 fallback
  | 4 => lookup_4_4_2_6_4 c0 fallback
  | 5 => lookup_4_4_2_6_5 c0 fallback
  | 6 => lookup_4_4_2_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_4_2_7_3 c0 fallback
  | 4 => lookup_4_4_2_7_4 c0 fallback
  | 5 => lookup_4_4_2_7_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_4_3_2_5 c0 fallback
  | 6 => lookup_4_4_3_2_6 c0 fallback
  | 7 => lookup_4_4_3_2_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_4_3_3_4 c0 fallback
  | 5 => lookup_4_4_3_3_5 c0 fallback
  | 6 => lookup_4_4_3_3_6 c0 fallback
  | 7 => lookup_4_4_3_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_4_3_4_3 c0 fallback
  | 4 => lookup_4_4_3_4_4 c0 fallback
  | 5 => lookup_4_4_3_4_5 c0 fallback
  | 6 => lookup_4_4_3_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_4_3_5_2 c0 fallback
  | 3 => lookup_4_4_3_5_3 c0 fallback
  | 4 => lookup_4_4_3_5_4 c0 fallback
  | 5 => lookup_4_4_3_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_4_3_6_2 c0 fallback
  | 3 => lookup_4_4_3_6_3 c0 fallback
  | 4 => lookup_4_4_3_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_3_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_4_3_7_2 c0 fallback
  | 3 => lookup_4_4_3_7_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_4_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_4_4_1_5 c0 fallback
  | 6 => lookup_4_4_4_1_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_4_4_2_3 c0 fallback
  | 4 => lookup_4_4_4_2_4 c0 fallback
  | 5 => lookup_4_4_4_2_5 c0 fallback
  | 6 => lookup_4_4_4_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_4_4_3_2 c0 fallback
  | 3 => lookup_4_4_4_3_3 c0 fallback
  | 4 => lookup_4_4_4_3_4 c0 fallback
  | 5 => lookup_4_4_4_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_4_4_4_2 c0 fallback
  | 3 => lookup_4_4_4_4_3 c0 fallback
  | 4 => lookup_4_4_4_4_4 c0 fallback
  | 5 => lookup_4_4_4_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_4_4_5_1 c0 fallback
  | 2 => lookup_4_4_4_5_2 c0 fallback
  | 3 => lookup_4_4_4_5_3 c0 fallback
  | 4 => lookup_4_4_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_4_4_6_1 c0 fallback
  | 2 => lookup_4_4_4_6_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_4_5_1_3 c0 fallback
  | 4 => lookup_4_4_5_1_4 c0 fallback
  | 5 => lookup_4_4_5_1_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_4_5_2_2 c0 fallback
  | 3 => lookup_4_4_5_2_3 c0 fallback
  | 4 => lookup_4_4_5_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_4_5_3_1 c0 fallback
  | 2 => lookup_4_4_5_3_2 c0 fallback
  | 3 => lookup_4_4_5_3_3 c0 fallback
  | 4 => lookup_4_4_5_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_4_5_4_1 c0 fallback
  | 2 => lookup_4_4_5_4_2 c0 fallback
  | 3 => lookup_4_4_5_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_4_5_5_1 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_4_6_1_2 c0 fallback
  | 3 => lookup_4_4_6_1_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_4_6_2_1 c0 fallback
  | 2 => lookup_4_4_6_2_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_4_6_3_1 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_1_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_5_1_4_6 c0 fallback
  | 7 => lookup_4_5_1_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_5_1_5_5 c0 fallback
  | 6 => lookup_4_5_1_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_5_1_6_4 c0 fallback
  | 5 => lookup_4_5_1_6_5 c0 fallback
  | 6 => lookup_4_5_1_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_1_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_5_1_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_5_2_3_5 c0 fallback
  | 6 => lookup_4_5_2_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_5_2_4_4 c0 fallback
  | 5 => lookup_4_5_2_4_5 c0 fallback
  | 6 => lookup_4_5_2_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_5_2_5_3 c0 fallback
  | 4 => lookup_4_5_2_5_4 c0 fallback
  | 5 => lookup_4_5_2_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_5_2_6_3 c0 fallback
  | 4 => lookup_4_5_2_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_5_3_2_4 c0 fallback
  | 5 => lookup_4_5_3_2_5 c0 fallback
  | 6 => lookup_4_5_3_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_5_3_3_3 c0 fallback
  | 4 => lookup_4_5_3_3_4 c0 fallback
  | 5 => lookup_4_5_3_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_5_3_4_2 c0 fallback
  | 3 => lookup_4_5_3_4_3 c0 fallback
  | 4 => lookup_4_5_3_4_4 c0 fallback
  | 5 => lookup_4_5_3_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_5_3_5_2 c0 fallback
  | 3 => lookup_4_5_3_5_3 c0 fallback
  | 4 => lookup_4_5_3_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_5_3_6_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_4_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_5_4_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_5_4_2_3 c0 fallback
  | 4 => lookup_4_5_4_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_5_4_3_2 c0 fallback
  | 3 => lookup_4_5_4_3_3 c0 fallback
  | 4 => lookup_4_5_4_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_5_4_4_1 c0 fallback
  | 2 => lookup_4_5_4_4_2 c0 fallback
  | 3 => lookup_4_5_4_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_5_5_2_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_1_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_6_1_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_6_1_5_4 c0 fallback
  | 5 => lookup_4_6_1_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_6_2_3_4 c0 fallback
  | 5 => lookup_4_6_2_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_6_2_4_3 c0 fallback
  | 4 => lookup_4_6_2_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_6_2_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_6_3_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_0_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_0_6_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_1_4_4_5 c0 fallback
  | 6 => lookup_5_1_4_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_1_4_5_4 c0 fallback
  | 5 => lookup_5_1_4_5_5 c0 fallback
  | 6 => lookup_5_1_4_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_1_4_6_4 c0 fallback
  | 5 => lookup_5_1_4_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_1_5_3_4 c0 fallback
  | 5 => lookup_5_1_5_3_5 c0 fallback
  | 6 => lookup_5_1_5_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_1_5_4_3 c0 fallback
  | 4 => lookup_5_1_5_4_4 c0 fallback
  | 5 => lookup_5_1_5_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_1_5_5_3 c0 fallback
  | 4 => lookup_5_1_5_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_5_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_1_5_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_1_6_2_4 c0 fallback
  | 5 => lookup_5_1_6_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_1_6_3_3 c0 fallback
  | 4 => lookup_5_1_6_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_1_6_4_2 c0 fallback
  | 3 => lookup_5_1_6_4_3 c0 fallback
  | 4 => lookup_5_1_6_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_1_6_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_1_7_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_1_7_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_2_2_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_2_3_4_5 c0 fallback
  | 6 => lookup_5_2_3_4_6 c0 fallback
  | 7 => lookup_5_2_3_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_2_3_5_4 c0 fallback
  | 5 => lookup_5_2_3_5_5 c0 fallback
  | 6 => lookup_5_2_3_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_2_3_6_4 c0 fallback
  | 5 => lookup_5_2_3_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_3_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_2_3_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_2_4_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_2_4_3_4 c0 fallback
  | 5 => lookup_5_2_4_3_5 c0 fallback
  | 6 => lookup_5_2_4_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_2_4_4_3 c0 fallback
  | 4 => lookup_5_2_4_4_4 c0 fallback
  | 5 => lookup_5_2_4_4_5 c0 fallback
  | 6 => lookup_5_2_4_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_2_4_5_3 c0 fallback
  | 4 => lookup_5_2_4_5_4 c0 fallback
  | 5 => lookup_5_2_4_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_2_4_6_2 c0 fallback
  | 3 => lookup_5_2_4_6_3 c0 fallback
  | 4 => lookup_5_2_4_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_2_5_2_4 c0 fallback
  | 5 => lookup_5_2_5_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_2_5_3_3 c0 fallback
  | 4 => lookup_5_2_5_3_4 c0 fallback
  | 5 => lookup_5_2_5_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_2_5_4_2 c0 fallback
  | 3 => lookup_5_2_5_4_3 c0 fallback
  | 4 => lookup_5_2_5_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_2_5_5_2 c0 fallback
  | 3 => lookup_5_2_5_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_2_6_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_2_6_2_2 c0 fallback
  | 3 => lookup_5_2_6_2_3 c0 fallback
  | 4 => lookup_5_2_6_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_2_6_3_2 c0 fallback
  | 3 => lookup_5_2_6_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_2_6_4_1 c0 fallback
  | 2 => lookup_5_2_6_4_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_3_2_4_6 c0 fallback
  | 7 => lookup_5_3_2_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_3_2_5_5 c0 fallback
  | 6 => lookup_5_3_2_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_3_2_6_4 c0 fallback
  | 5 => lookup_5_3_2_6_5 c0 fallback
  | 6 => lookup_5_3_2_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_3_2_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_3_3_3_5 c0 fallback
  | 6 => lookup_5_3_3_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_3_3_4_4 c0 fallback
  | 5 => lookup_5_3_3_4_5 c0 fallback
  | 6 => lookup_5_3_3_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_3_3_5_3 c0 fallback
  | 4 => lookup_5_3_3_5_4 c0 fallback
  | 5 => lookup_5_3_3_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_3_3_6_3 c0 fallback
  | 4 => lookup_5_3_3_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_3_4_2_4 c0 fallback
  | 5 => lookup_5_3_4_2_5 c0 fallback
  | 6 => lookup_5_3_4_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_3_4_3_3 c0 fallback
  | 4 => lookup_5_3_4_3_4 c0 fallback
  | 5 => lookup_5_3_4_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_3_4_4_2 c0 fallback
  | 3 => lookup_5_3_4_4_3 c0 fallback
  | 4 => lookup_5_3_4_4_4 c0 fallback
  | 5 => lookup_5_3_4_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_3_4_5_2 c0 fallback
  | 3 => lookup_5_3_4_5_3 c0 fallback
  | 4 => lookup_5_3_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_3_4_6_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_3_5_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_3_5_2_3 c0 fallback
  | 4 => lookup_5_3_5_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_3_5_3_2 c0 fallback
  | 3 => lookup_5_3_5_3_3 c0 fallback
  | 4 => lookup_5_3_5_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_3_5_4_1 c0 fallback
  | 2 => lookup_5_3_5_4_2 c0 fallback
  | 3 => lookup_5_3_5_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_3_6_2_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_4_1_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_4_1_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_4_2_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_4_2_4_4 c0 fallback
  | 5 => lookup_5_4_2_4_5 c0 fallback
  | 6 => lookup_5_4_2_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_4_2_5_4 c0 fallback
  | 5 => lookup_5_4_2_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_4_2_6_3 c0 fallback
  | 4 => lookup_5_4_2_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_4_3_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_4_3_3_4 c0 fallback
  | 5 => lookup_5_4_3_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_4_3_4_3 c0 fallback
  | 4 => lookup_5_4_3_4_4 c0 fallback
  | 5 => lookup_5_4_3_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_4_3_5_2 c0 fallback
  | 3 => lookup_5_4_3_5_3 c0 fallback
  | 4 => lookup_5_4_3_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_4_4_2_3 c0 fallback
  | 4 => lookup_5_4_4_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_4_4_3_2 c0 fallback
  | 3 => lookup_5_4_4_3_3 c0 fallback
  | 4 => lookup_5_4_4_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_4_4_4_2 c0 fallback
  | 3 => lookup_5_4_4_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_5_2_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_1_4_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_1_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_1_5_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_1_5_4_3 c0 fallback
  | 4 => lookup_6_1_5_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_2_3_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_2_3_5_4 c0 fallback
  | 5 => lookup_6_2_3_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_2_4_3_4 c0 fallback
  | 5 => lookup_6_2_4_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_2_4_4_3 c0 fallback
  | 4 => lookup_6_2_4_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_2_4_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_2_5_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_3_3_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_0_5_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_0_5_5_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_0_6_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_0_6_3_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_0_6_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_0_6_4_3 c0 c1 fallback
  | 4 => lookup_0_6_4_4 c0 c1 fallback
  | 5 => lookup_0_6_4_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_0_6_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_0_6_5_3 c0 c1 fallback
  | 4 => lookup_0_6_5_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_0_7_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_0_7_3_4 c0 c1 fallback
  | 5 => lookup_0_7_3_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_0_7_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_0_7_4_3 c0 c1 fallback
  | 4 => lookup_0_7_4_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_3_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_1_3_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_4_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_1_4_4_4 c0 c1 fallback
  | 5 => lookup_1_4_4_5 c0 c1 fallback
  | 6 => lookup_1_4_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_4_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_1_4_5_3 c0 c1 fallback
  | 4 => lookup_1_4_5_4 c0 c1 fallback
  | 5 => lookup_1_4_5_5 c0 c1 fallback
  | 6 => lookup_1_4_5_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_4_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_1_4_6_2 c0 c1 fallback
  | 3 => lookup_1_4_6_3 c0 c1 fallback
  | 4 => lookup_1_4_6_4 c0 c1 fallback
  | 5 => lookup_1_4_6_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_4_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_1_4_7_2 c0 c1 fallback
  | 3 => lookup_1_4_7_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_5_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 6 => lookup_1_5_2_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_5_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_1_5_3_4 c0 c1 fallback
  | 5 => lookup_1_5_3_5 c0 c1 fallback
  | 6 => lookup_1_5_3_6 c0 c1 fallback
  | 7 => lookup_1_5_3_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_5_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_1_5_4_2 c0 c1 fallback
  | 3 => lookup_1_5_4_3 c0 c1 fallback
  | 4 => lookup_1_5_4_4 c0 c1 fallback
  | 5 => lookup_1_5_4_5 c0 c1 fallback
  | 6 => lookup_1_5_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_5_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_1_5_5_2 c0 c1 fallback
  | 3 => lookup_1_5_5_3 c0 c1 fallback
  | 4 => lookup_1_5_5_4 c0 c1 fallback
  | 5 => lookup_1_5_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_5_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_1_5_6_1 c0 c1 fallback
  | 2 => lookup_1_5_6_2 c0 c1 fallback
  | 3 => lookup_1_5_6_3 c0 c1 fallback
  | 4 => lookup_1_5_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_6_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_1_6_2_4 c0 c1 fallback
  | 5 => lookup_1_6_2_5 c0 c1 fallback
  | 6 => lookup_1_6_2_6 c0 c1 fallback
  | 7 => lookup_1_6_2_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_6_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_1_6_3_3 c0 c1 fallback
  | 4 => lookup_1_6_3_4 c0 c1 fallback
  | 5 => lookup_1_6_3_5 c0 c1 fallback
  | 6 => lookup_1_6_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_6_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_1_6_4_2 c0 c1 fallback
  | 3 => lookup_1_6_4_3 c0 c1 fallback
  | 4 => lookup_1_6_4_4 c0 c1 fallback
  | 5 => lookup_1_6_4_5 c0 c1 fallback
  | 6 => lookup_1_6_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_6_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_1_6_5_1 c0 c1 fallback
  | 2 => lookup_1_6_5_2 c0 c1 fallback
  | 3 => lookup_1_6_5_3 c0 c1 fallback
  | 4 => lookup_1_6_5_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_6_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_1_6_6_2 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_7_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_1_7_1_5 c0 c1 fallback
  | 6 => lookup_1_7_1_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_7_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_1_7_2_3 c0 c1 fallback
  | 4 => lookup_1_7_2_4 c0 c1 fallback
  | 5 => lookup_1_7_2_5 c0 c1 fallback
  | 6 => lookup_1_7_2_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_7_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_1_7_3_2 c0 c1 fallback
  | 3 => lookup_1_7_3_3 c0 c1 fallback
  | 4 => lookup_1_7_3_4 c0 c1 fallback
  | 5 => lookup_1_7_3_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_7_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_1_7_4_2 c0 c1 fallback
  | 3 => lookup_1_7_4_3 c0 c1 fallback
  | 4 => lookup_1_7_4_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_8_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_1_8_2_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_2_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_2_2_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_2_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_2_2_6_3 c0 c1 fallback
  | 4 => lookup_2_2_6_4 c0 c1 fallback
  | 5 => lookup_2_2_6_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_2_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_2_2_7_3 c0 c1 fallback
  | 4 => lookup_2_2_7_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_3_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 6 => lookup_2_3_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_3_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_2_3_4_4 c0 c1 fallback
  | 5 => lookup_2_3_4_5 c0 c1 fallback
  | 6 => lookup_2_3_4_6 c0 c1 fallback
  | 7 => lookup_2_3_4_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_3_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_2_3_5_2 c0 c1 fallback
  | 3 => lookup_2_3_5_3 c0 c1 fallback
  | 4 => lookup_2_3_5_4 c0 c1 fallback
  | 5 => lookup_2_3_5_5 c0 c1 fallback
  | 6 => lookup_2_3_5_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_3_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_2_3_6_2 c0 c1 fallback
  | 3 => lookup_2_3_6_3 c0 c1 fallback
  | 4 => lookup_2_3_6_4 c0 c1 fallback
  | 5 => lookup_2_3_6_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_3_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_2_3_7_1 c0 c1 fallback
  | 2 => lookup_2_3_7_2 c0 c1 fallback
  | 3 => lookup_2_3_7_3 c0 c1 fallback
  | 4 => lookup_2_3_7_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_4_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_2_4_2_5 c0 c1 fallback
  | 6 => lookup_2_4_2_6 c0 c1 fallback
  | 7 => lookup_2_4_2_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_4_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_2_4_3_3 c0 c1 fallback
  | 4 => lookup_2_4_3_4 c0 c1 fallback
  | 5 => lookup_2_4_3_5 c0 c1 fallback
  | 6 => lookup_2_4_3_6 c0 c1 fallback
  | 7 => lookup_2_4_3_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_4_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_2_4_4_2 c0 c1 fallback
  | 3 => lookup_2_4_4_3 c0 c1 fallback
  | 4 => lookup_2_4_4_4 c0 c1 fallback
  | 5 => lookup_2_4_4_5 c0 c1 fallback
  | 6 => lookup_2_4_4_6 c0 c1 fallback
  | 7 => lookup_2_4_4_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_4_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_2_4_5_1 c0 c1 fallback
  | 2 => lookup_2_4_5_2 c0 c1 fallback
  | 3 => lookup_2_4_5_3 c0 c1 fallback
  | 4 => lookup_2_4_5_4 c0 c1 fallback
  | 5 => lookup_2_4_5_5 c0 c1 fallback
  | 6 => lookup_2_4_5_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_4_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_2_4_6_1 c0 c1 fallback
  | 2 => lookup_2_4_6_2 c0 c1 fallback
  | 3 => lookup_2_4_6_3 c0 c1 fallback
  | 4 => lookup_2_4_6_4 c0 c1 fallback
  | 5 => lookup_2_4_6_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_4_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_2_4_7_1 c0 c1 fallback
  | 2 => lookup_2_4_7_2 c0 c1 fallback
  | 3 => lookup_2_4_7_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_5_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 6 => lookup_2_5_1_6 c0 c1 fallback
  | 7 => lookup_2_5_1_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_5_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_2_5_2_4 c0 c1 fallback
  | 5 => lookup_2_5_2_5 c0 c1 fallback
  | 6 => lookup_2_5_2_6 c0 c1 fallback
  | 7 => lookup_2_5_2_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_5_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_2_5_3_2 c0 c1 fallback
  | 3 => lookup_2_5_3_3 c0 c1 fallback
  | 4 => lookup_2_5_3_4 c0 c1 fallback
  | 5 => lookup_2_5_3_5 c0 c1 fallback
  | 6 => lookup_2_5_3_6 c0 c1 fallback
  | 7 => lookup_2_5_3_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_5_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_2_5_4_1 c0 c1 fallback
  | 2 => lookup_2_5_4_2 c0 c1 fallback
  | 3 => lookup_2_5_4_3 c0 c1 fallback
  | 4 => lookup_2_5_4_4 c0 c1 fallback
  | 5 => lookup_2_5_4_5 c0 c1 fallback
  | 6 => lookup_2_5_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_5_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_2_5_5_1 c0 c1 fallback
  | 2 => lookup_2_5_5_2 c0 c1 fallback
  | 3 => lookup_2_5_5_3 c0 c1 fallback
  | 4 => lookup_2_5_5_4 c0 c1 fallback
  | 5 => lookup_2_5_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_5_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_2_5_6_1 c0 c1 fallback
  | 2 => lookup_2_5_6_2 c0 c1 fallback
  | 3 => lookup_2_5_6_3 c0 c1 fallback
  | 4 => lookup_2_5_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_6_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_2_6_1_4 c0 c1 fallback
  | 5 => lookup_2_6_1_5 c0 c1 fallback
  | 6 => lookup_2_6_1_6 c0 c1 fallback
  | 7 => lookup_2_6_1_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_6_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_2_6_2_3 c0 c1 fallback
  | 4 => lookup_2_6_2_4 c0 c1 fallback
  | 5 => lookup_2_6_2_5 c0 c1 fallback
  | 6 => lookup_2_6_2_6 c0 c1 fallback
  | 7 => lookup_2_6_2_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_6_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_2_6_3_2 c0 c1 fallback
  | 3 => lookup_2_6_3_3 c0 c1 fallback
  | 4 => lookup_2_6_3_4 c0 c1 fallback
  | 5 => lookup_2_6_3_5 c0 c1 fallback
  | 6 => lookup_2_6_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_6_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_2_6_4_1 c0 c1 fallback
  | 2 => lookup_2_6_4_2 c0 c1 fallback
  | 3 => lookup_2_6_4_3 c0 c1 fallback
  | 4 => lookup_2_6_4_4 c0 c1 fallback
  | 5 => lookup_2_6_4_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_6_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_2_6_5_1 c0 c1 fallback
  | 2 => lookup_2_6_5_2 c0 c1 fallback
  | 3 => lookup_2_6_5_3 c0 c1 fallback
  | 4 => lookup_2_6_5_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_7_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_2_7_1_4 c0 c1 fallback
  | 5 => lookup_2_7_1_5 c0 c1 fallback
  | 6 => lookup_2_7_1_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_7_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_2_7_2_3 c0 c1 fallback
  | 4 => lookup_2_7_2_4 c0 c1 fallback
  | 5 => lookup_2_7_2_5 c0 c1 fallback
  | 6 => lookup_2_7_2_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_7_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_2_7_3_2 c0 c1 fallback
  | 3 => lookup_2_7_3_3 c0 c1 fallback
  | 4 => lookup_2_7_3_4 c0 c1 fallback
  | 5 => lookup_2_7_3_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_7_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_2_7_4_2 c0 c1 fallback
  | 3 => lookup_2_7_4_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_1_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_3_1_6_4 c0 c1 fallback
  | 5 => lookup_3_1_6_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_1_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_3_1_7_3 c0 c1 fallback
  | 4 => lookup_3_1_7_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_2_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_3_2_4_4 c0 c1 fallback
  | 5 => lookup_3_2_4_5 c0 c1 fallback
  | 6 => lookup_3_2_4_6 c0 c1 fallback
  | 7 => lookup_3_2_4_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_2_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_3_2_5_3 c0 c1 fallback
  | 4 => lookup_3_2_5_4 c0 c1 fallback
  | 5 => lookup_3_2_5_5 c0 c1 fallback
  | 6 => lookup_3_2_5_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_2_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_3_2_6_2 c0 c1 fallback
  | 3 => lookup_3_2_6_3 c0 c1 fallback
  | 4 => lookup_3_2_6_4 c0 c1 fallback
  | 5 => lookup_3_2_6_5 c0 c1 fallback
  | 6 => lookup_3_2_6_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_2_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_3_2_7_1 c0 c1 fallback
  | 2 => lookup_3_2_7_2 c0 c1 fallback
  | 3 => lookup_3_2_7_3 c0 c1 fallback
  | 4 => lookup_3_2_7_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_2_8 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_3_2_8_2 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_3_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 6 => lookup_3_3_2_6 c0 c1 fallback
  | 7 => lookup_3_3_2_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_3_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_3_3_3_4 c0 c1 fallback
  | 5 => lookup_3_3_3_5 c0 c1 fallback
  | 6 => lookup_3_3_3_6 c0 c1 fallback
  | 7 => lookup_3_3_3_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_3_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_3_3_4_2 c0 c1 fallback
  | 3 => lookup_3_3_4_3 c0 c1 fallback
  | 4 => lookup_3_3_4_4 c0 c1 fallback
  | 5 => lookup_3_3_4_5 c0 c1 fallback
  | 6 => lookup_3_3_4_6 c0 c1 fallback
  | 7 => lookup_3_3_4_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_3_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_3_3_5_1 c0 c1 fallback
  | 2 => lookup_3_3_5_2 c0 c1 fallback
  | 3 => lookup_3_3_5_3 c0 c1 fallback
  | 4 => lookup_3_3_5_4 c0 c1 fallback
  | 5 => lookup_3_3_5_5 c0 c1 fallback
  | 6 => lookup_3_3_5_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_3_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_3_3_6_1 c0 c1 fallback
  | 2 => lookup_3_3_6_2 c0 c1 fallback
  | 3 => lookup_3_3_6_3 c0 c1 fallback
  | 4 => lookup_3_3_6_4 c0 c1 fallback
  | 5 => lookup_3_3_6_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_3_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_3_3_7_1 c0 c1 fallback
  | 2 => lookup_3_3_7_2 c0 c1 fallback
  | 3 => lookup_3_3_7_3 c0 c1 fallback
  | 4 => lookup_3_3_7_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_4_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 6 => lookup_3_4_1_6 c0 c1 fallback
  | 7 => lookup_3_4_1_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_4_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_3_4_2_4 c0 c1 fallback
  | 5 => lookup_3_4_2_5 c0 c1 fallback
  | 6 => lookup_3_4_2_6 c0 c1 fallback
  | 7 => lookup_3_4_2_7 c0 c1 fallback
  | 8 => lookup_3_4_2_8 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_4_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_3_4_3_2 c0 c1 fallback
  | 3 => lookup_3_4_3_3 c0 c1 fallback
  | 4 => lookup_3_4_3_4 c0 c1 fallback
  | 5 => lookup_3_4_3_5 c0 c1 fallback
  | 6 => lookup_3_4_3_6 c0 c1 fallback
  | 7 => lookup_3_4_3_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_4_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_3_4_4_1 c0 c1 fallback
  | 2 => lookup_3_4_4_2 c0 c1 fallback
  | 3 => lookup_3_4_4_3 c0 c1 fallback
  | 4 => lookup_3_4_4_4 c0 c1 fallback
  | 5 => lookup_3_4_4_5 c0 c1 fallback
  | 6 => lookup_3_4_4_6 c0 c1 fallback
  | 7 => lookup_3_4_4_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_4_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_3_4_5_1 c0 c1 fallback
  | 2 => lookup_3_4_5_2 c0 c1 fallback
  | 3 => lookup_3_4_5_3 c0 c1 fallback
  | 4 => lookup_3_4_5_4 c0 c1 fallback
  | 5 => lookup_3_4_5_5 c0 c1 fallback
  | 6 => lookup_3_4_5_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_4_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 0 => lookup_3_4_6_0 c0 c1 fallback
  | 1 => lookup_3_4_6_1 c0 c1 fallback
  | 2 => lookup_3_4_6_2 c0 c1 fallback
  | 3 => lookup_3_4_6_3 c0 c1 fallback
  | 4 => lookup_3_4_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_4_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_3_4_7_1 c0 c1 fallback
  | 2 => lookup_3_4_7_2 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_5_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_3_5_1_4 c0 c1 fallback
  | 5 => lookup_3_5_1_5 c0 c1 fallback
  | 6 => lookup_3_5_1_6 c0 c1 fallback
  | 7 => lookup_3_5_1_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_5_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_3_5_2_3 c0 c1 fallback
  | 4 => lookup_3_5_2_4 c0 c1 fallback
  | 5 => lookup_3_5_2_5 c0 c1 fallback
  | 6 => lookup_3_5_2_6 c0 c1 fallback
  | 7 => lookup_3_5_2_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_5_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_3_5_3_2 c0 c1 fallback
  | 3 => lookup_3_5_3_3 c0 c1 fallback
  | 4 => lookup_3_5_3_4 c0 c1 fallback
  | 5 => lookup_3_5_3_5 c0 c1 fallback
  | 6 => lookup_3_5_3_6 c0 c1 fallback
  | 7 => lookup_3_5_3_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_5_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_3_5_4_1 c0 c1 fallback
  | 2 => lookup_3_5_4_2 c0 c1 fallback
  | 3 => lookup_3_5_4_3 c0 c1 fallback
  | 4 => lookup_3_5_4_4 c0 c1 fallback
  | 5 => lookup_3_5_4_5 c0 c1 fallback
  | 6 => lookup_3_5_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_5_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_3_5_5_1 c0 c1 fallback
  | 2 => lookup_3_5_5_2 c0 c1 fallback
  | 3 => lookup_3_5_5_3 c0 c1 fallback
  | 4 => lookup_3_5_5_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_5_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_3_5_6_1 c0 c1 fallback
  | 2 => lookup_3_5_6_2 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_6_0 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 6 => lookup_3_6_0_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_6_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_3_6_1_4 c0 c1 fallback
  | 5 => lookup_3_6_1_5 c0 c1 fallback
  | 6 => lookup_3_6_1_6 c0 c1 fallback
  | 7 => lookup_3_6_1_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_6_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_3_6_2_2 c0 c1 fallback
  | 3 => lookup_3_6_2_3 c0 c1 fallback
  | 4 => lookup_3_6_2_4 c0 c1 fallback
  | 5 => lookup_3_6_2_5 c0 c1 fallback
  | 6 => lookup_3_6_2_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_6_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_3_6_3_2 c0 c1 fallback
  | 3 => lookup_3_6_3_3 c0 c1 fallback
  | 4 => lookup_3_6_3_4 c0 c1 fallback
  | 5 => lookup_3_6_3_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_6_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_3_6_4_1 c0 c1 fallback
  | 2 => lookup_3_6_4_2 c0 c1 fallback
  | 3 => lookup_3_6_4_3 c0 c1 fallback
  | 4 => lookup_3_6_4_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_7_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_3_7_1_4 c0 c1 fallback
  | 5 => lookup_3_7_1_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_7_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_3_7_2_3 c0 c1 fallback
  | 4 => lookup_3_7_2_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_1_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_4_1_4_5 c0 c1 fallback
  | 6 => lookup_4_1_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_1_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_4_1_5_3 c0 c1 fallback
  | 4 => lookup_4_1_5_4 c0 c1 fallback
  | 5 => lookup_4_1_5_5 c0 c1 fallback
  | 6 => lookup_4_1_5_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_1_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_4_1_6_2 c0 c1 fallback
  | 3 => lookup_4_1_6_3 c0 c1 fallback
  | 4 => lookup_4_1_6_4 c0 c1 fallback
  | 5 => lookup_4_1_6_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_1_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_4_1_7_2 c0 c1 fallback
  | 3 => lookup_4_1_7_3 c0 c1 fallback
  | 4 => lookup_4_1_7_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_2_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_4_2_3_4 c0 c1 fallback
  | 5 => lookup_4_2_3_5 c0 c1 fallback
  | 6 => lookup_4_2_3_6 c0 c1 fallback
  | 7 => lookup_4_2_3_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_2_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_4_2_4_3 c0 c1 fallback
  | 4 => lookup_4_2_4_4 c0 c1 fallback
  | 5 => lookup_4_2_4_5 c0 c1 fallback
  | 6 => lookup_4_2_4_6 c0 c1 fallback
  | 7 => lookup_4_2_4_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_2_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_4_2_5_2 c0 c1 fallback
  | 3 => lookup_4_2_5_3 c0 c1 fallback
  | 4 => lookup_4_2_5_4 c0 c1 fallback
  | 5 => lookup_4_2_5_5 c0 c1 fallback
  | 6 => lookup_4_2_5_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_2_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_4_2_6_1 c0 c1 fallback
  | 2 => lookup_4_2_6_2 c0 c1 fallback
  | 3 => lookup_4_2_6_3 c0 c1 fallback
  | 4 => lookup_4_2_6_4 c0 c1 fallback
  | 5 => lookup_4_2_6_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_2_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_4_2_7_1 c0 c1 fallback
  | 2 => lookup_4_2_7_2 c0 c1 fallback
  | 3 => lookup_4_2_7_3 c0 c1 fallback
  | 4 => lookup_4_2_7_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_3_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_4_3_2_4 c0 c1 fallback
  | 5 => lookup_4_3_2_5 c0 c1 fallback
  | 6 => lookup_4_3_2_6 c0 c1 fallback
  | 7 => lookup_4_3_2_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_3_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_4_3_3_3 c0 c1 fallback
  | 4 => lookup_4_3_3_4 c0 c1 fallback
  | 5 => lookup_4_3_3_5 c0 c1 fallback
  | 6 => lookup_4_3_3_6 c0 c1 fallback
  | 7 => lookup_4_3_3_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_3_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_4_3_4_2 c0 c1 fallback
  | 3 => lookup_4_3_4_3 c0 c1 fallback
  | 4 => lookup_4_3_4_4 c0 c1 fallback
  | 5 => lookup_4_3_4_5 c0 c1 fallback
  | 6 => lookup_4_3_4_6 c0 c1 fallback
  | 7 => lookup_4_3_4_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_3_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_4_3_5_1 c0 c1 fallback
  | 2 => lookup_4_3_5_2 c0 c1 fallback
  | 3 => lookup_4_3_5_3 c0 c1 fallback
  | 4 => lookup_4_3_5_4 c0 c1 fallback
  | 5 => lookup_4_3_5_5 c0 c1 fallback
  | 6 => lookup_4_3_5_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_3_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_4_3_6_1 c0 c1 fallback
  | 2 => lookup_4_3_6_2 c0 c1 fallback
  | 3 => lookup_4_3_6_3 c0 c1 fallback
  | 4 => lookup_4_3_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_3_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_4_3_7_1 c0 c1 fallback
  | 2 => lookup_4_3_7_2 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_4_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_4_4_1_5 c0 c1 fallback
  | 6 => lookup_4_4_1_6 c0 c1 fallback
  | 7 => lookup_4_4_1_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_4_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_4_4_2_3 c0 c1 fallback
  | 4 => lookup_4_4_2_4 c0 c1 fallback
  | 5 => lookup_4_4_2_5 c0 c1 fallback
  | 6 => lookup_4_4_2_6 c0 c1 fallback
  | 7 => lookup_4_4_2_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_4_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_4_4_3_2 c0 c1 fallback
  | 3 => lookup_4_4_3_3 c0 c1 fallback
  | 4 => lookup_4_4_3_4 c0 c1 fallback
  | 5 => lookup_4_4_3_5 c0 c1 fallback
  | 6 => lookup_4_4_3_6 c0 c1 fallback
  | 7 => lookup_4_4_3_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_4_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_4_4_4_1 c0 c1 fallback
  | 2 => lookup_4_4_4_2 c0 c1 fallback
  | 3 => lookup_4_4_4_3 c0 c1 fallback
  | 4 => lookup_4_4_4_4 c0 c1 fallback
  | 5 => lookup_4_4_4_5 c0 c1 fallback
  | 6 => lookup_4_4_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_4_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_4_4_5_1 c0 c1 fallback
  | 2 => lookup_4_4_5_2 c0 c1 fallback
  | 3 => lookup_4_4_5_3 c0 c1 fallback
  | 4 => lookup_4_4_5_4 c0 c1 fallback
  | 5 => lookup_4_4_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_4_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_4_4_6_1 c0 c1 fallback
  | 2 => lookup_4_4_6_2 c0 c1 fallback
  | 3 => lookup_4_4_6_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_5_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_4_5_1_4 c0 c1 fallback
  | 5 => lookup_4_5_1_5 c0 c1 fallback
  | 6 => lookup_4_5_1_6 c0 c1 fallback
  | 7 => lookup_4_5_1_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_5_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_4_5_2_3 c0 c1 fallback
  | 4 => lookup_4_5_2_4 c0 c1 fallback
  | 5 => lookup_4_5_2_5 c0 c1 fallback
  | 6 => lookup_4_5_2_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_5_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_4_5_3_2 c0 c1 fallback
  | 3 => lookup_4_5_3_3 c0 c1 fallback
  | 4 => lookup_4_5_3_4 c0 c1 fallback
  | 5 => lookup_4_5_3_5 c0 c1 fallback
  | 6 => lookup_4_5_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_5_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_4_5_4_1 c0 c1 fallback
  | 2 => lookup_4_5_4_2 c0 c1 fallback
  | 3 => lookup_4_5_4_3 c0 c1 fallback
  | 4 => lookup_4_5_4_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_5_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_4_5_5_2 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_6_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_4_6_1_4 c0 c1 fallback
  | 5 => lookup_4_6_1_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_6_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_4_6_2_3 c0 c1 fallback
  | 4 => lookup_4_6_2_4 c0 c1 fallback
  | 5 => lookup_4_6_2_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_6_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_4_6_3_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_0_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_5_0_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_1_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_5_1_4_4 c0 c1 fallback
  | 5 => lookup_5_1_4_5 c0 c1 fallback
  | 6 => lookup_5_1_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_1_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_5_1_5_3 c0 c1 fallback
  | 4 => lookup_5_1_5_4 c0 c1 fallback
  | 5 => lookup_5_1_5_5 c0 c1 fallback
  | 6 => lookup_5_1_5_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_1_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_5_1_6_2 c0 c1 fallback
  | 3 => lookup_5_1_6_3 c0 c1 fallback
  | 4 => lookup_5_1_6_4 c0 c1 fallback
  | 5 => lookup_5_1_6_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_1_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_5_1_7_2 c0 c1 fallback
  | 3 => lookup_5_1_7_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_2_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 6 => lookup_5_2_2_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_2_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_5_2_3_4 c0 c1 fallback
  | 5 => lookup_5_2_3_5 c0 c1 fallback
  | 6 => lookup_5_2_3_6 c0 c1 fallback
  | 7 => lookup_5_2_3_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_2_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_5_2_4_2 c0 c1 fallback
  | 3 => lookup_5_2_4_3 c0 c1 fallback
  | 4 => lookup_5_2_4_4 c0 c1 fallback
  | 5 => lookup_5_2_4_5 c0 c1 fallback
  | 6 => lookup_5_2_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_2_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_5_2_5_2 c0 c1 fallback
  | 3 => lookup_5_2_5_3 c0 c1 fallback
  | 4 => lookup_5_2_5_4 c0 c1 fallback
  | 5 => lookup_5_2_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_2_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_5_2_6_1 c0 c1 fallback
  | 2 => lookup_5_2_6_2 c0 c1 fallback
  | 3 => lookup_5_2_6_3 c0 c1 fallback
  | 4 => lookup_5_2_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_3_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_5_3_2_4 c0 c1 fallback
  | 5 => lookup_5_3_2_5 c0 c1 fallback
  | 6 => lookup_5_3_2_6 c0 c1 fallback
  | 7 => lookup_5_3_2_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_3_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_5_3_3_3 c0 c1 fallback
  | 4 => lookup_5_3_3_4 c0 c1 fallback
  | 5 => lookup_5_3_3_5 c0 c1 fallback
  | 6 => lookup_5_3_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_3_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_5_3_4_2 c0 c1 fallback
  | 3 => lookup_5_3_4_3 c0 c1 fallback
  | 4 => lookup_5_3_4_4 c0 c1 fallback
  | 5 => lookup_5_3_4_5 c0 c1 fallback
  | 6 => lookup_5_3_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_3_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_5_3_5_1 c0 c1 fallback
  | 2 => lookup_5_3_5_2 c0 c1 fallback
  | 3 => lookup_5_3_5_3 c0 c1 fallback
  | 4 => lookup_5_3_5_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_3_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_5_3_6_2 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_4_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_5_4_1_5 c0 c1 fallback
  | 6 => lookup_5_4_1_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_4_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_5_4_2_3 c0 c1 fallback
  | 4 => lookup_5_4_2_4 c0 c1 fallback
  | 5 => lookup_5_4_2_5 c0 c1 fallback
  | 6 => lookup_5_4_2_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_4_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_5_4_3_2 c0 c1 fallback
  | 3 => lookup_5_4_3_3 c0 c1 fallback
  | 4 => lookup_5_4_3_4 c0 c1 fallback
  | 5 => lookup_5_4_3_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_4_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_5_4_4_2 c0 c1 fallback
  | 3 => lookup_5_4_4_3 c0 c1 fallback
  | 4 => lookup_5_4_4_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_5_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_5_5_2_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_1_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_6_1_4_4 c0 c1 fallback
  | 5 => lookup_6_1_4_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_1_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_6_1_5_3 c0 c1 fallback
  | 4 => lookup_6_1_5_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_2_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_6_2_3_4 c0 c1 fallback
  | 5 => lookup_6_2_3_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_2_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_6_2_4_3 c0 c1 fallback
  | 4 => lookup_6_2_4_4 c0 c1 fallback
  | 5 => lookup_6_2_4_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_2_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_6_2_5_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_3_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_6_3_3_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_0_5 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 5 => lookup_0_5_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_0_6 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_0_6_3 c0 c1 c2 fallback
  | 4 => lookup_0_6_4 c0 c1 c2 fallback
  | 5 => lookup_0_6_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_0_7 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_0_7_3 c0 c1 c2 fallback
  | 4 => lookup_0_7_4 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_1_3 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 6 => lookup_1_3_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_1_4 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 4 => lookup_1_4_4 c0 c1 c2 fallback
  | 5 => lookup_1_4_5 c0 c1 c2 fallback
  | 6 => lookup_1_4_6 c0 c1 c2 fallback
  | 7 => lookup_1_4_7 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_1_5 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_1_5_2 c0 c1 c2 fallback
  | 3 => lookup_1_5_3 c0 c1 c2 fallback
  | 4 => lookup_1_5_4 c0 c1 c2 fallback
  | 5 => lookup_1_5_5 c0 c1 c2 fallback
  | 6 => lookup_1_5_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_1_6 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_1_6_2 c0 c1 c2 fallback
  | 3 => lookup_1_6_3 c0 c1 c2 fallback
  | 4 => lookup_1_6_4 c0 c1 c2 fallback
  | 5 => lookup_1_6_5 c0 c1 c2 fallback
  | 6 => lookup_1_6_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_1_7 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 1 => lookup_1_7_1 c0 c1 c2 fallback
  | 2 => lookup_1_7_2 c0 c1 c2 fallback
  | 3 => lookup_1_7_3 c0 c1 c2 fallback
  | 4 => lookup_1_7_4 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_1_8 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_1_8_2 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_2_2 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 5 => lookup_2_2_5 c0 c1 c2 fallback
  | 6 => lookup_2_2_6 c0 c1 c2 fallback
  | 7 => lookup_2_2_7 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_2_3 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_2_3_3 c0 c1 c2 fallback
  | 4 => lookup_2_3_4 c0 c1 c2 fallback
  | 5 => lookup_2_3_5 c0 c1 c2 fallback
  | 6 => lookup_2_3_6 c0 c1 c2 fallback
  | 7 => lookup_2_3_7 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_2_4 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_2_4_2 c0 c1 c2 fallback
  | 3 => lookup_2_4_3 c0 c1 c2 fallback
  | 4 => lookup_2_4_4 c0 c1 c2 fallback
  | 5 => lookup_2_4_5 c0 c1 c2 fallback
  | 6 => lookup_2_4_6 c0 c1 c2 fallback
  | 7 => lookup_2_4_7 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_2_5 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 1 => lookup_2_5_1 c0 c1 c2 fallback
  | 2 => lookup_2_5_2 c0 c1 c2 fallback
  | 3 => lookup_2_5_3 c0 c1 c2 fallback
  | 4 => lookup_2_5_4 c0 c1 c2 fallback
  | 5 => lookup_2_5_5 c0 c1 c2 fallback
  | 6 => lookup_2_5_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_2_6 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 1 => lookup_2_6_1 c0 c1 c2 fallback
  | 2 => lookup_2_6_2 c0 c1 c2 fallback
  | 3 => lookup_2_6_3 c0 c1 c2 fallback
  | 4 => lookup_2_6_4 c0 c1 c2 fallback
  | 5 => lookup_2_6_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_2_7 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 1 => lookup_2_7_1 c0 c1 c2 fallback
  | 2 => lookup_2_7_2 c0 c1 c2 fallback
  | 3 => lookup_2_7_3 c0 c1 c2 fallback
  | 4 => lookup_2_7_4 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_3_1 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 6 => lookup_3_1_6 c0 c1 c2 fallback
  | 7 => lookup_3_1_7 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_3_2 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 4 => lookup_3_2_4 c0 c1 c2 fallback
  | 5 => lookup_3_2_5 c0 c1 c2 fallback
  | 6 => lookup_3_2_6 c0 c1 c2 fallback
  | 7 => lookup_3_2_7 c0 c1 c2 fallback
  | 8 => lookup_3_2_8 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_3_3 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_3_3_2 c0 c1 c2 fallback
  | 3 => lookup_3_3_3 c0 c1 c2 fallback
  | 4 => lookup_3_3_4 c0 c1 c2 fallback
  | 5 => lookup_3_3_5 c0 c1 c2 fallback
  | 6 => lookup_3_3_6 c0 c1 c2 fallback
  | 7 => lookup_3_3_7 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_3_4 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 1 => lookup_3_4_1 c0 c1 c2 fallback
  | 2 => lookup_3_4_2 c0 c1 c2 fallback
  | 3 => lookup_3_4_3 c0 c1 c2 fallback
  | 4 => lookup_3_4_4 c0 c1 c2 fallback
  | 5 => lookup_3_4_5 c0 c1 c2 fallback
  | 6 => lookup_3_4_6 c0 c1 c2 fallback
  | 7 => lookup_3_4_7 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_3_5 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 1 => lookup_3_5_1 c0 c1 c2 fallback
  | 2 => lookup_3_5_2 c0 c1 c2 fallback
  | 3 => lookup_3_5_3 c0 c1 c2 fallback
  | 4 => lookup_3_5_4 c0 c1 c2 fallback
  | 5 => lookup_3_5_5 c0 c1 c2 fallback
  | 6 => lookup_3_5_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_3_6 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 0 => lookup_3_6_0 c0 c1 c2 fallback
  | 1 => lookup_3_6_1 c0 c1 c2 fallback
  | 2 => lookup_3_6_2 c0 c1 c2 fallback
  | 3 => lookup_3_6_3 c0 c1 c2 fallback
  | 4 => lookup_3_6_4 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_3_7 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 1 => lookup_3_7_1 c0 c1 c2 fallback
  | 2 => lookup_3_7_2 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_4_1 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 4 => lookup_4_1_4 c0 c1 c2 fallback
  | 5 => lookup_4_1_5 c0 c1 c2 fallback
  | 6 => lookup_4_1_6 c0 c1 c2 fallback
  | 7 => lookup_4_1_7 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_4_2 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_4_2_3 c0 c1 c2 fallback
  | 4 => lookup_4_2_4 c0 c1 c2 fallback
  | 5 => lookup_4_2_5 c0 c1 c2 fallback
  | 6 => lookup_4_2_6 c0 c1 c2 fallback
  | 7 => lookup_4_2_7 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_4_3 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_4_3_2 c0 c1 c2 fallback
  | 3 => lookup_4_3_3 c0 c1 c2 fallback
  | 4 => lookup_4_3_4 c0 c1 c2 fallback
  | 5 => lookup_4_3_5 c0 c1 c2 fallback
  | 6 => lookup_4_3_6 c0 c1 c2 fallback
  | 7 => lookup_4_3_7 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_4_4 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 1 => lookup_4_4_1 c0 c1 c2 fallback
  | 2 => lookup_4_4_2 c0 c1 c2 fallback
  | 3 => lookup_4_4_3 c0 c1 c2 fallback
  | 4 => lookup_4_4_4 c0 c1 c2 fallback
  | 5 => lookup_4_4_5 c0 c1 c2 fallback
  | 6 => lookup_4_4_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_4_5 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 1 => lookup_4_5_1 c0 c1 c2 fallback
  | 2 => lookup_4_5_2 c0 c1 c2 fallback
  | 3 => lookup_4_5_3 c0 c1 c2 fallback
  | 4 => lookup_4_5_4 c0 c1 c2 fallback
  | 5 => lookup_4_5_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_4_6 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 1 => lookup_4_6_1 c0 c1 c2 fallback
  | 2 => lookup_4_6_2 c0 c1 c2 fallback
  | 3 => lookup_4_6_3 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_5_0 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 6 => lookup_5_0_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_5_1 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 4 => lookup_5_1_4 c0 c1 c2 fallback
  | 5 => lookup_5_1_5 c0 c1 c2 fallback
  | 6 => lookup_5_1_6 c0 c1 c2 fallback
  | 7 => lookup_5_1_7 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_5_2 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_5_2_2 c0 c1 c2 fallback
  | 3 => lookup_5_2_3 c0 c1 c2 fallback
  | 4 => lookup_5_2_4 c0 c1 c2 fallback
  | 5 => lookup_5_2_5 c0 c1 c2 fallback
  | 6 => lookup_5_2_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_5_3 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_5_3_2 c0 c1 c2 fallback
  | 3 => lookup_5_3_3 c0 c1 c2 fallback
  | 4 => lookup_5_3_4 c0 c1 c2 fallback
  | 5 => lookup_5_3_5 c0 c1 c2 fallback
  | 6 => lookup_5_3_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_5_4 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 1 => lookup_5_4_1 c0 c1 c2 fallback
  | 2 => lookup_5_4_2 c0 c1 c2 fallback
  | 3 => lookup_5_4_3 c0 c1 c2 fallback
  | 4 => lookup_5_4_4 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_5_5 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_5_5_2 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_6_1 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 4 => lookup_6_1_4 c0 c1 c2 fallback
  | 5 => lookup_6_1_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_6_2 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_6_2_3 c0 c1 c2 fallback
  | 4 => lookup_6_2_4 c0 c1 c2 fallback
  | 5 => lookup_6_2_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_6_3 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_6_3_3 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_0 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 5 => lookup_0_5 c0 c1 c2 c3 fallback
  | 6 => lookup_0_6 c0 c1 c2 c3 fallback
  | 7 => lookup_0_7 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup_1 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 3 => lookup_1_3 c0 c1 c2 c3 fallback
  | 4 => lookup_1_4 c0 c1 c2 c3 fallback
  | 5 => lookup_1_5 c0 c1 c2 c3 fallback
  | 6 => lookup_1_6 c0 c1 c2 c3 fallback
  | 7 => lookup_1_7 c0 c1 c2 c3 fallback
  | 8 => lookup_1_8 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup_2 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 2 => lookup_2_2 c0 c1 c2 c3 fallback
  | 3 => lookup_2_3 c0 c1 c2 c3 fallback
  | 4 => lookup_2_4 c0 c1 c2 c3 fallback
  | 5 => lookup_2_5 c0 c1 c2 c3 fallback
  | 6 => lookup_2_6 c0 c1 c2 c3 fallback
  | 7 => lookup_2_7 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup_3 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 1 => lookup_3_1 c0 c1 c2 c3 fallback
  | 2 => lookup_3_2 c0 c1 c2 c3 fallback
  | 3 => lookup_3_3 c0 c1 c2 c3 fallback
  | 4 => lookup_3_4 c0 c1 c2 c3 fallback
  | 5 => lookup_3_5 c0 c1 c2 c3 fallback
  | 6 => lookup_3_6 c0 c1 c2 c3 fallback
  | 7 => lookup_3_7 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup_4 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 1 => lookup_4_1 c0 c1 c2 c3 fallback
  | 2 => lookup_4_2 c0 c1 c2 c3 fallback
  | 3 => lookup_4_3 c0 c1 c2 c3 fallback
  | 4 => lookup_4_4 c0 c1 c2 c3 fallback
  | 5 => lookup_4_5 c0 c1 c2 c3 fallback
  | 6 => lookup_4_6 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup_5 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 0 => lookup_5_0 c0 c1 c2 c3 fallback
  | 1 => lookup_5_1 c0 c1 c2 c3 fallback
  | 2 => lookup_5_2 c0 c1 c2 c3 fallback
  | 3 => lookup_5_3 c0 c1 c2 c3 fallback
  | 4 => lookup_5_4 c0 c1 c2 c3 fallback
  | 5 => lookup_5_5 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup_6 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 1 => lookup_6_1 c0 c1 c2 c3 fallback
  | 2 => lookup_6_2 c0 c1 c2 c3 fallback
  | 3 => lookup_6_3 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup (c0 c1 c2 c3 c4 c5 : Int) (fallback : Nat) : Nat :=
  match (c5 + 4).toNat with
  | 0 => lookup_0 c0 c1 c2 c3 c4 fallback
  | 1 => lookup_1 c0 c1 c2 c3 c4 fallback
  | 2 => lookup_2 c0 c1 c2 c3 c4 fallback
  | 3 => lookup_3 c0 c1 c2 c3 c4 fallback
  | 4 => lookup_4 c0 c1 c2 c3 c4 fallback
  | 5 => lookup_5 c0 c1 c2 c3 c4 fallback
  | 6 => lookup_6 c0 c1 c2 c3 c4 fallback
  | _ => fallback

end Submission.E8OrbitLookup.Part21
