import Submission.E8OrbitLookup.Part27

namespace Submission.E8OrbitLookup.Part30

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

@[reducible] def lookup_0_5_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 30810
  | _ => fallback

@[reducible] def lookup_0_5_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 15282
  | _ => fallback

@[reducible] def lookup_0_5_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 32330
  | _ => fallback

@[reducible] def lookup_0_5_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33833
  | _ => fallback

@[reducible] def lookup_0_5_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 16569
  | _ => fallback

@[reducible] def lookup_0_6_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35315
  | _ => fallback

@[reducible] def lookup_0_6_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 17911
  | _ => fallback

@[reducible] def lookup_0_6_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 19303
  | _ => fallback

@[reducible] def lookup_0_6_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36756
  | _ => fallback

@[reducible] def lookup_0_6_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 20743
  | _ => fallback

@[reducible] def lookup_1_3_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 32338
  | _ => fallback

@[reducible] def lookup_1_3_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 16598
  | _ => fallback

@[reducible] def lookup_1_3_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33841
  | _ => fallback

@[reducible] def lookup_1_3_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35323
  | _ => fallback

@[reducible] def lookup_1_3_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 17933
  | _ => fallback

@[reducible] def lookup_1_4_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 33848
  | _ => fallback

@[reducible] def lookup_1_4_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 17961
  | _ => fallback

@[reducible] def lookup_1_4_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 35330
  | _ => fallback

@[reducible] def lookup_1_4_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 35338
  | _ => fallback

@[reducible] def lookup_1_4_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 19368
  | _ => fallback

@[reducible] def lookup_1_4_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43980
  | 6 => 26050
  | _ => fallback

@[reducible] def lookup_1_4_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33625
  | 5 => 6629
  | _ => fallback

@[reducible] def lookup_1_4_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 20816
  | _ => fallback

@[reducible] def lookup_1_4_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 35337
  | _ => fallback

@[reducible] def lookup_1_4_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45141
  | 4 => 16872
  | _ => fallback

@[reducible] def lookup_1_4_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 36803
  | 3 => 7469
  | _ => fallback

@[reducible] def lookup_1_4_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36794
  | _ => fallback

@[reducible] def lookup_1_4_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 27581
  | _ => fallback

@[reducible] def lookup_1_4_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36795
  | _ => fallback

@[reducible] def lookup_1_4_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 36802
  | _ => fallback

@[reducible] def lookup_1_4_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46242
  | 5 => 18234
  | _ => fallback

@[reducible] def lookup_1_4_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38224
  | 4 => 8375
  | _ => fallback

@[reducible] def lookup_1_4_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35109
  | 5 => 7367
  | _ => fallback

@[reducible] def lookup_1_4_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 19647
  | _ => fallback

@[reducible] def lookup_1_4_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 19367
  | _ => fallback

@[reducible] def lookup_1_4_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 38231
  | 3 => 8265
  | _ => fallback

@[reducible] def lookup_1_4_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38223
  | _ => fallback

@[reducible] def lookup_1_4_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29117
  | _ => fallback

@[reducible] def lookup_1_4_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 20815
  | _ => fallback

@[reducible] def lookup_1_4_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39612
  | 4 => 9222
  | _ => fallback

@[reducible] def lookup_1_4_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 22288
  | _ => fallback

@[reducible] def lookup_1_5_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36787
  | _ => fallback

@[reducible] def lookup_1_5_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 19339
  | _ => fallback

@[reducible] def lookup_1_5_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38216
  | _ => fallback

@[reducible] def lookup_1_5_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 38232
  | _ => fallback

@[reducible] def lookup_1_5_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47281
  | 5 => 19646
  | _ => fallback

@[reducible] def lookup_1_5_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39605
  | 4 => 9341
  | _ => fallback

@[reducible] def lookup_1_5_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36571
  | 5 => 8239
  | _ => fallback

@[reducible] def lookup_1_5_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 21096
  | _ => fallback

@[reducible] def lookup_1_5_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20786
  | _ => fallback

@[reducible] def lookup_1_5_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 39619
  | 3 => 9193
  | _ => fallback

@[reducible] def lookup_1_5_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 20787
  | _ => fallback

@[reducible] def lookup_1_5_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37995
  | 6 => 9184
  | _ => fallback

@[reducible] def lookup_1_5_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 22571
  | _ => fallback

@[reducible] def lookup_1_5_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48254
  | 5 => 21087
  | _ => fallback

@[reducible] def lookup_1_5_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39337
  | 4 => 6363
  | _ => fallback

@[reducible] def lookup_1_5_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 22261
  | _ => fallback

@[reducible] def lookup_1_5_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38215
  | _ => fallback

@[reducible] def lookup_1_5_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 22561
  | _ => fallback

@[reducible] def lookup_1_5_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 10202
  | _ => fallback

@[reducible] def lookup_1_5_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 22260
  | _ => fallback

@[reducible] def lookup_1_5_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40962
  | 5 => 10213
  | _ => fallback

@[reducible] def lookup_1_5_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39604
  | _ => fallback

@[reducible] def lookup_1_5_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24062
  | _ => fallback

@[reducible] def lookup_1_5_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 11283
  | _ => fallback

@[reducible] def lookup_1_5_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40948
  | 4 => 10369
  | _ => fallback

@[reducible] def lookup_1_5_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 23761
  | _ => fallback

@[reducible] def lookup_1_6_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39613
  | _ => fallback

@[reducible] def lookup_1_6_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30650
  | _ => fallback

@[reducible] def lookup_1_6_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 22289
  | _ => fallback

@[reducible] def lookup_1_6_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40955
  | 4 => 10245
  | _ => fallback

@[reducible] def lookup_1_6_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 23787
  | _ => fallback

@[reducible] def lookup_1_6_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 23762
  | _ => fallback

@[reducible] def lookup_1_6_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42253
  | 5 => 11295
  | _ => fallback

@[reducible] def lookup_1_6_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40949
  | _ => fallback

@[reducible] def lookup_1_6_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 25581
  | _ => fallback

@[reducible] def lookup_1_6_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 12429
  | _ => fallback

@[reducible] def lookup_1_6_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42246
  | 4 => 11328
  | _ => fallback

@[reducible] def lookup_1_6_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 25278
  | _ => fallback

@[reducible] def lookup_1_6_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 25303
  | _ => fallback

@[reducible] def lookup_1_6_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43491
  | 5 => 12440
  | _ => fallback

@[reducible] def lookup_1_6_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 26810
  | _ => fallback

@[reducible] def lookup_1_6_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32170
  | _ => fallback

@[reducible] def lookup_1_6_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 13628
  | _ => fallback

@[reducible] def lookup_2_2_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36780
  | _ => fallback

@[reducible] def lookup_2_2_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 19318
  | _ => fallback

@[reducible] def lookup_2_2_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 20751
  | _ => fallback

@[reducible] def lookup_2_2_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38186
  | _ => fallback

@[reducible] def lookup_2_2_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 22217
  | _ => fallback

@[reducible] def lookup_2_3_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38208
  | _ => fallback

@[reducible] def lookup_2_3_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20765
  | _ => fallback

@[reducible] def lookup_2_3_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39597
  | _ => fallback

@[reducible] def lookup_2_3_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 39620
  | _ => fallback

@[reducible] def lookup_2_3_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48257
  | 5 => 21094
  | _ => fallback

@[reducible] def lookup_2_3_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40941
  | 4 => 10370
  | _ => fallback

@[reducible] def lookup_2_3_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37998
  | 5 => 9157
  | _ => fallback

@[reducible] def lookup_2_3_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 22569
  | _ => fallback

@[reducible] def lookup_2_3_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 22238
  | _ => fallback

@[reducible] def lookup_2_3_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 40963
  | 3 => 10173
  | _ => fallback

@[reducible] def lookup_2_3_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 22239
  | _ => fallback

@[reducible] def lookup_2_3_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39385
  | 6 => 10161
  | _ => fallback

@[reducible] def lookup_2_3_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24072
  | _ => fallback

@[reducible] def lookup_2_3_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49170
  | 5 => 22559
  | _ => fallback

@[reducible] def lookup_2_3_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40683
  | 4 => 7162
  | _ => fallback

@[reducible] def lookup_2_3_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 23740
  | _ => fallback

@[reducible] def lookup_2_3_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 39596
  | _ => fallback

@[reducible] def lookup_2_3_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24059
  | _ => fallback

@[reducible] def lookup_2_3_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 11237
  | _ => fallback

@[reducible] def lookup_2_3_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 23739
  | _ => fallback

@[reducible] def lookup_2_3_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42260
  | 5 => 11251
  | _ => fallback

@[reducible] def lookup_2_3_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40940
  | _ => fallback

@[reducible] def lookup_2_3_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 25578
  | _ => fallback

@[reducible] def lookup_2_3_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 12379
  | _ => fallback

@[reducible] def lookup_2_3_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42239
  | 4 => 11460
  | _ => fallback

@[reducible] def lookup_2_3_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 25258
  | _ => fallback

@[reducible] def lookup_2_4_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 22224
  | _ => fallback

@[reducible] def lookup_2_4_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 39575
  | _ => fallback

@[reducible] def lookup_2_4_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 23717
  | _ => fallback

@[reducible] def lookup_2_4_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 23725
  | _ => fallback

@[reducible] def lookup_2_4_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40727
  | 6 => 11235
  | _ => fallback

@[reducible] def lookup_2_4_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 25592
  | _ => fallback

@[reducible] def lookup_2_4_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50021
  | 5 => 24052
  | _ => fallback

@[reducible] def lookup_2_4_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41984
  | 4 => 8040
  | _ => fallback

@[reducible] def lookup_2_4_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 25244
  | _ => fallback

@[reducible] def lookup_2_4_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40918
  | _ => fallback

@[reducible] def lookup_2_4_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25569
  | _ => fallback

@[reducible] def lookup_2_4_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 12376
  | _ => fallback

@[reducible] def lookup_2_4_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 40919
  | _ => fallback

@[reducible] def lookup_2_4_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 25236
  | _ => fallback

@[reducible] def lookup_2_4_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50806
  | 6 => 25556
  | _ => fallback

@[reducible] def lookup_2_4_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43232
  | 5 => 8979
  | _ => fallback

@[reducible] def lookup_2_4_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 26770
  | _ => fallback

@[reducible] def lookup_2_4_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42022
  | 6 => 12374
  | _ => fallback

@[reducible] def lookup_2_4_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51506
  | 4 => 16834
  | 5 => 1732
  | _ => fallback

@[reducible] def lookup_2_4_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 42218
  | 3 => 9980
  | _ => fallback

@[reducible] def lookup_2_4_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 23724
  | _ => fallback

@[reducible] def lookup_2_4_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43204
  | 4 => 8977
  | _ => fallback

@[reducible] def lookup_2_4_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 27086
  | 3 => 2066
  | _ => fallback

@[reducible] def lookup_2_4_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25235
  | _ => fallback

@[reducible] def lookup_2_4_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 13570
  | _ => fallback

@[reducible] def lookup_2_4_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 42217
  | _ => fallback

@[reducible] def lookup_2_4_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 27102
  | _ => fallback

@[reducible] def lookup_2_4_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 13573
  | _ => fallback

@[reducible] def lookup_2_4_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 25243
  | _ => fallback

@[reducible] def lookup_2_4_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44381
  | 5 => 9971
  | _ => fallback

@[reducible] def lookup_2_4_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28624
  | 4 => 2445
  | _ => fallback

@[reducible] def lookup_2_4_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 27127
  | _ => fallback

@[reducible] def lookup_2_4_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 43463
  | 3 => 11033
  | _ => fallback

@[reducible] def lookup_2_4_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 26777
  | _ => fallback

@[reducible] def lookup_2_4_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 26769
  | _ => fallback

@[reducible] def lookup_2_4_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 14823
  | _ => fallback

@[reducible] def lookup_2_4_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28312
  | _ => fallback

@[reducible] def lookup_2_5_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 25259
  | _ => fallback

@[reducible] def lookup_2_5_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43504
  | 5 => 12395
  | _ => fallback

@[reducible] def lookup_2_5_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42240
  | _ => fallback

@[reducible] def lookup_2_5_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 27113
  | _ => fallback

@[reducible] def lookup_2_5_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 13577
  | _ => fallback

@[reducible] def lookup_2_5_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43484
  | 4 => 12614
  | _ => fallback

@[reducible] def lookup_2_5_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 26791
  | _ => fallback

@[reducible] def lookup_2_5_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 43464
  | _ => fallback

@[reducible] def lookup_2_5_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 28643
  | _ => fallback

@[reducible] def lookup_2_5_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 14827
  | _ => fallback

@[reducible] def lookup_2_5_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 26778
  | _ => fallback

@[reducible] def lookup_2_5_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45466
  | 5 => 11032
  | _ => fallback

@[reducible] def lookup_2_5_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30164
  | 4 => 2873
  | _ => fallback

@[reducible] def lookup_2_5_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28654
  | _ => fallback

@[reducible] def lookup_2_5_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 44656
  | 3 => 12157
  | _ => fallback

@[reducible] def lookup_2_5_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 28319
  | _ => fallback

@[reducible] def lookup_2_5_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44677
  | 6 => 13824
  | _ => fallback

@[reducible] def lookup_2_5_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28332
  | _ => fallback

@[reducible] def lookup_2_5_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 30185
  | _ => fallback

@[reducible] def lookup_2_5_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45789
  | 4 => 13342
  | _ => fallback

@[reducible] def lookup_2_5_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44696
  | 5 => 13592
  | _ => fallback

@[reducible] def lookup_2_5_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31692
  | 4 => 3354
  | _ => fallback

@[reducible] def lookup_2_5_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 15090
  | _ => fallback

@[reducible] def lookup_2_5_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 14830
  | _ => fallback

@[reducible] def lookup_2_5_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29864
  | _ => fallback

@[reducible] def lookup_2_5_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 16127
  | _ => fallback

@[reducible] def lookup_2_6_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 28313
  | _ => fallback

@[reducible] def lookup_2_6_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 16124
  | _ => fallback

@[reducible] def lookup_2_6_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 29857
  | _ => fallback

@[reducible] def lookup_2_6_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31392
  | _ => fallback

@[reducible] def lookup_2_6_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 17474
  | _ => fallback

@[reducible] def lookup_3_2_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40956
  | _ => fallback

@[reducible] def lookup_3_2_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32171
  | _ => fallback

@[reducible] def lookup_3_2_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 23788
  | _ => fallback

@[reducible] def lookup_3_2_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42254
  | 4 => 11329
  | _ => fallback

@[reducible] def lookup_3_2_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25304
  | _ => fallback

@[reducible] def lookup_3_2_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 25279
  | _ => fallback

@[reducible] def lookup_3_2_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43498
  | 5 => 12441
  | _ => fallback

@[reducible] def lookup_3_2_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42247
  | _ => fallback

@[reducible] def lookup_3_2_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 27116
  | _ => fallback

@[reducible] def lookup_3_2_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 13629
  | _ => fallback

@[reducible] def lookup_3_2_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43492
  | 4 => 12476
  | _ => fallback

@[reducible] def lookup_3_2_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 26811
  | _ => fallback

@[reducible] def lookup_3_2_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 26835
  | _ => fallback

@[reducible] def lookup_3_2_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44684
  | 5 => 13641
  | _ => fallback

@[reducible] def lookup_3_2_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28351
  | _ => fallback

@[reducible] def lookup_3_2_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33676
  | _ => fallback

@[reducible] def lookup_3_2_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 14885
  | _ => fallback

@[reducible] def lookup_3_3_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 26792
  | _ => fallback

@[reducible] def lookup_3_3_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44690
  | 5 => 13593
  | _ => fallback

@[reducible] def lookup_3_3_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43485
  | _ => fallback

@[reducible] def lookup_3_3_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28655
  | _ => fallback

@[reducible] def lookup_3_3_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 14831
  | _ => fallback

@[reducible] def lookup_3_3_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44678
  | 4 => 13679
  | _ => fallback

@[reducible] def lookup_3_3_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 28333
  | _ => fallback

@[reducible] def lookup_3_3_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 44657
  | _ => fallback

@[reducible] def lookup_3_3_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 30186
  | _ => fallback

@[reducible] def lookup_3_3_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 16128
  | _ => fallback

@[reducible] def lookup_3_3_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 28320
  | _ => fallback

@[reducible] def lookup_3_3_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46469
  | 5 => 12155
  | _ => fallback

@[reducible] def lookup_3_3_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31693
  | 4 => 3355
  | _ => fallback

@[reducible] def lookup_3_3_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30197
  | _ => fallback

@[reducible] def lookup_3_3_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 45790
  | 3 => 13340
  | _ => fallback

@[reducible] def lookup_3_3_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 29865
  | _ => fallback

@[reducible] def lookup_3_3_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45809
  | 6 => 14940
  | _ => fallback

@[reducible] def lookup_3_3_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29877
  | _ => fallback

@[reducible] def lookup_3_3_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 31715
  | _ => fallback

@[reducible] def lookup_3_3_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46861
  | 4 => 14580
  | _ => fallback

@[reducible] def lookup_3_3_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45821
  | 5 => 14847
  | _ => fallback

@[reducible] def lookup_3_3_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33207
  | 4 => 3891
  | _ => fallback

@[reducible] def lookup_3_3_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 16249
  | _ => fallback

@[reducible] def lookup_3_3_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 16131
  | _ => fallback

@[reducible] def lookup_3_3_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31399
  | _ => fallback

@[reducible] def lookup_3_3_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 17478
  | _ => fallback

@[reducible] def lookup_3_4_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 28374
  | _ => fallback

@[reducible] def lookup_3_4_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45815
  | 5 => 14899
  | _ => fallback

@[reducible] def lookup_3_4_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 29895
  | _ => fallback

@[reducible] def lookup_3_4_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35160
  | _ => fallback

@[reducible] def lookup_3_4_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 16190
  | _ => fallback

@[reducible] def lookup_3_4_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46879
  | 6 => 16206
  | _ => fallback

@[reducible] def lookup_3_4_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31411
  | _ => fallback

@[reducible] def lookup_3_4_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 33231
  | _ => fallback

@[reducible] def lookup_3_4_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47868
  | 4 => 15871
  | _ => fallback

@[reducible] def lookup_3_4_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46885
  | 5 => 16149
  | _ => fallback

@[reducible] def lookup_3_4_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34703
  | 4 => 4483
  | _ => fallback

@[reducible] def lookup_3_4_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 17563
  | _ => fallback

@[reducible] def lookup_3_4_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 17482
  | _ => fallback

@[reducible] def lookup_3_4_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 36620
  | _ => fallback

@[reducible] def lookup_3_4_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 17546
  | _ => fallback

@[reducible] def lookup_3_4_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47886
  | 6 => 17503
  | _ => fallback

@[reducible] def lookup_3_4_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36176
  | 5 => 5134
  | _ => fallback

@[reducible] def lookup_3_4_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 18946
  | _ => fallback

@[reducible] def lookup_3_4_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 29917
  | _ => fallback

@[reducible] def lookup_3_4_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48815
  | 4 => 17208
  | _ => fallback

@[reducible] def lookup_3_4_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 38045
  | 3 => 5845
  | _ => fallback

@[reducible] def lookup_3_4_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31428
  | _ => fallback

@[reducible] def lookup_3_4_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 18901
  | _ => fallback

@[reducible] def lookup_3_4_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 18879
  | _ => fallback

@[reducible] def lookup_3_4_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32932
  | _ => fallback

@[reducible] def lookup_3_4_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 20318
  | _ => fallback

@[reducible] def lookup_3_5_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32920
  | _ => fallback

@[reducible] def lookup_3_5_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 18874
  | _ => fallback

@[reducible] def lookup_3_5_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 20313
  | _ => fallback

@[reducible] def lookup_3_5_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34423
  | _ => fallback

@[reducible] def lookup_3_5_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 21780
  | _ => fallback

@[reducible] def lookup_4_2_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 29858
  | _ => fallback

@[reducible] def lookup_4_2_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 17475
  | _ => fallback

@[reducible] def lookup_4_2_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31393
  | _ => fallback

@[reducible] def lookup_4_2_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32914
  | _ => fallback

@[reducible] def lookup_4_2_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 18870
  | _ => fallback

@[reducible] def lookup_4_3_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34417
  | _ => fallback

@[reducible] def lookup_4_3_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20308
  | _ => fallback

@[reducible] def lookup_4_3_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 21775
  | _ => fallback

@[reducible] def lookup_4_3_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35896
  | _ => fallback

@[reducible] def lookup_4_3_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 23269
  | _ => fallback

@[reducible] def lookup_0_5_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_0_5_4_4_4 c0 fallback
  | 5 => lookup_0_5_4_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_0_5_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_0_5_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_0_5_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_0_5_5_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_0_5_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_0_5_5_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_0_6_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_0_6_3_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_0_6_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_0_6_3_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_0_6_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_0_6_4_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_0_6_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_0_6_4_4_3 c0 fallback
  | 4 => lookup_0_6_4_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_3_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_3_5_4_4 c0 fallback
  | 5 => lookup_1_3_5_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_3_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_3_5_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_3_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_3_6_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_3_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_1_3_6_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_4_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_1_4_3_5_5 c0 fallback
  | 6 => lookup_1_4_3_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_4_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_1_4_3_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_4_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_1_4_4_3_5 c0 fallback
  | 6 => lookup_1_4_4_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_4_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_4_4_4_4 c0 fallback
  | 5 => lookup_1_4_4_4_5 c0 fallback
  | 6 => lookup_1_4_4_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_4_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_1_4_4_5_3 c0 fallback
  | 4 => lookup_1_4_4_5_4 c0 fallback
  | 5 => lookup_1_4_4_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_4_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_1_4_4_6_3 c0 fallback
  | 4 => lookup_1_4_4_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_4_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_1_4_5_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_4_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_1_4_5_3_3 c0 fallback
  | 4 => lookup_1_4_5_3_4 c0 fallback
  | 5 => lookup_1_4_5_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_4_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_1_4_5_4_3 c0 fallback
  | 4 => lookup_1_4_5_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_4_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_1_4_5_5_2 c0 fallback
  | 3 => lookup_1_4_5_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_4_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_1_4_6_2_3 c0 fallback
  | 4 => lookup_1_4_6_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_4_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_1_4_6_3_2 c0 fallback
  | 3 => lookup_1_4_6_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_4_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_1_4_6_4_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_1_5_2_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_1_5_2_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_1_5_3_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_5_3_4_4 c0 fallback
  | 5 => lookup_1_5_3_4_5 c0 fallback
  | 6 => lookup_1_5_3_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_5_3_5_4 c0 fallback
  | 5 => lookup_1_5_3_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_1_5_3_6_3 c0 fallback
  | 4 => lookup_1_5_3_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_1_5_4_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_5_4_3_4 c0 fallback
  | 5 => lookup_1_5_4_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_1_5_4_4_3 c0 fallback
  | 4 => lookup_1_5_4_4_4 c0 fallback
  | 5 => lookup_1_5_4_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_1_5_4_5_2 c0 fallback
  | 3 => lookup_1_5_4_5_3 c0 fallback
  | 4 => lookup_1_5_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_1_5_5_2_3 c0 fallback
  | 4 => lookup_1_5_5_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_1_5_5_3_2 c0 fallback
  | 3 => lookup_1_5_5_3_3 c0 fallback
  | 4 => lookup_1_5_5_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_1_5_5_4_2 c0 fallback
  | 3 => lookup_1_5_5_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_6_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_1_6_2_4_5 c0 fallback
  | 6 => lookup_1_6_2_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_6_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_6_2_5_4 c0 fallback
  | 5 => lookup_1_6_2_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_6_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_6_2_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_6_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_6_3_3_4 c0 fallback
  | 5 => lookup_1_6_3_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_6_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_1_6_3_4_3 c0 fallback
  | 4 => lookup_1_6_3_4_4 c0 fallback
  | 5 => lookup_1_6_3_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_6_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_1_6_3_5_3 c0 fallback
  | 4 => lookup_1_6_3_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_6_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_6_4_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_6_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_1_6_4_3_3 c0 fallback
  | 4 => lookup_1_6_4_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_6_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_1_6_4_4_2 c0 fallback
  | 3 => lookup_1_6_4_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_2_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_2_5_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_2_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_2_5_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_2_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_2_6_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_2_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_2_6_4_3 c0 fallback
  | 4 => lookup_2_2_6_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_2_3_3_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_3_3_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_2_3_4_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_3_4_4_4 c0 fallback
  | 5 => lookup_2_3_4_4_5 c0 fallback
  | 6 => lookup_2_3_4_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_3_4_5_4 c0 fallback
  | 5 => lookup_2_3_4_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_3_4_6_3 c0 fallback
  | 4 => lookup_2_3_4_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_3_5_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_3_5_3_4 c0 fallback
  | 5 => lookup_2_3_5_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_3_5_4_3 c0 fallback
  | 4 => lookup_2_3_5_4_4 c0 fallback
  | 5 => lookup_2_3_5_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_3_5_5_2 c0 fallback
  | 3 => lookup_2_3_5_5_3 c0 fallback
  | 4 => lookup_2_3_5_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_3_6_2_3 c0 fallback
  | 4 => lookup_2_3_6_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_3_6_3_2 c0 fallback
  | 3 => lookup_2_3_6_3_3 c0 fallback
  | 4 => lookup_2_3_6_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_3_6_4_2 c0 fallback
  | 3 => lookup_2_3_6_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_2_4_2_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_4_2_6_5 c0 fallback
  | 6 => lookup_2_4_2_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_2_4_3_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_4_3_4_5 c0 fallback
  | 6 => lookup_2_4_3_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_4_3_5_4 c0 fallback
  | 5 => lookup_2_4_3_5_5 c0 fallback
  | 6 => lookup_2_4_3_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_4_3_6_3 c0 fallback
  | 4 => lookup_2_4_3_6_4 c0 fallback
  | 5 => lookup_2_4_3_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_4_4_2_5 c0 fallback
  | 6 => lookup_2_4_4_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_4_4_3_4 c0 fallback
  | 5 => lookup_2_4_4_3_5 c0 fallback
  | 6 => lookup_2_4_4_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_4_4_4_3 c0 fallback
  | 4 => lookup_2_4_4_4_4 c0 fallback
  | 5 => lookup_2_4_4_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_4_4_5_2 c0 fallback
  | 3 => lookup_2_4_4_5_3 c0 fallback
  | 4 => lookup_2_4_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_4_4_6_2 c0 fallback
  | 3 => lookup_2_4_4_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_4_5_2_3 c0 fallback
  | 4 => lookup_2_4_5_2_4 c0 fallback
  | 5 => lookup_2_4_5_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_4_5_3_2 c0 fallback
  | 3 => lookup_2_4_5_3_3 c0 fallback
  | 4 => lookup_2_4_5_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_4_5_4_2 c0 fallback
  | 3 => lookup_2_4_5_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_4_5_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_4_6_2_2 c0 fallback
  | 3 => lookup_2_4_6_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_4_6_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_5_2_4_5 c0 fallback
  | 6 => lookup_2_5_2_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_5_2_5_4 c0 fallback
  | 5 => lookup_2_5_2_5_5 c0 fallback
  | 6 => lookup_2_5_2_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_5_2_6_4 c0 fallback
  | 5 => lookup_2_5_2_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_5_3_3_4 c0 fallback
  | 5 => lookup_2_5_3_3_5 c0 fallback
  | 6 => lookup_2_5_3_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_5_3_4_3 c0 fallback
  | 4 => lookup_2_5_3_4_4 c0 fallback
  | 5 => lookup_2_5_3_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_5_3_5_3 c0 fallback
  | 4 => lookup_2_5_3_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_5_3_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_5_4_2_4 c0 fallback
  | 5 => lookup_2_5_4_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_5_4_3_3 c0 fallback
  | 4 => lookup_2_5_4_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_5_4_4_2 c0 fallback
  | 3 => lookup_2_5_4_4_3 c0 fallback
  | 4 => lookup_2_5_4_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_5_4_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_5_5_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_5_5_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_6_2_4_4 c0 fallback
  | 5 => lookup_2_6_2_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_6_2_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_6_3_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_6_3_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_2_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_2_4_4_5 c0 fallback
  | 6 => lookup_3_2_4_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_2_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_2_4_5_4 c0 fallback
  | 5 => lookup_3_2_4_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_2_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_2_4_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_2_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_2_5_3_4 c0 fallback
  | 5 => lookup_3_2_5_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_2_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_2_5_4_3 c0 fallback
  | 4 => lookup_3_2_5_4_4 c0 fallback
  | 5 => lookup_3_2_5_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_2_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_2_5_5_3 c0 fallback
  | 4 => lookup_3_2_5_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_2_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_2_6_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_2_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_2_6_3_3 c0 fallback
  | 4 => lookup_3_2_6_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_2_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_2_6_4_2 c0 fallback
  | 3 => lookup_3_2_6_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_3_3_4_5 c0 fallback
  | 6 => lookup_3_3_3_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_3_3_5_4 c0 fallback
  | 5 => lookup_3_3_3_5_5 c0 fallback
  | 6 => lookup_3_3_3_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_3_3_6_4 c0 fallback
  | 5 => lookup_3_3_3_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_3_4_3_4 c0 fallback
  | 5 => lookup_3_3_4_3_5 c0 fallback
  | 6 => lookup_3_3_4_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_3_4_4_3 c0 fallback
  | 4 => lookup_3_3_4_4_4 c0 fallback
  | 5 => lookup_3_3_4_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_3_4_5_3 c0 fallback
  | 4 => lookup_3_3_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_3_4_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_3_5_2_4 c0 fallback
  | 5 => lookup_3_3_5_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_3_5_3_3 c0 fallback
  | 4 => lookup_3_3_5_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_3_5_4_2 c0 fallback
  | 3 => lookup_3_3_5_4_3 c0 fallback
  | 4 => lookup_3_3_5_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_3_5_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_3_6_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_3_6_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_4_2_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_4_2_5_5 c0 fallback
  | 6 => lookup_3_4_2_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_4_2_6_4 c0 fallback
  | 5 => lookup_3_4_2_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_4_3_3_5 c0 fallback
  | 6 => lookup_3_4_3_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_4_3_4_4 c0 fallback
  | 5 => lookup_3_4_3_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_4_3_5_3 c0 fallback
  | 4 => lookup_3_4_3_5_4 c0 fallback
  | 5 => lookup_3_4_3_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_4_3_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_4_4_2_4 c0 fallback
  | 5 => lookup_3_4_4_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_4_4_3_3 c0 fallback
  | 4 => lookup_3_4_4_3_4 c0 fallback
  | 5 => lookup_3_4_4_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_4_4_4_2 c0 fallback
  | 3 => lookup_3_4_4_4_3 c0 fallback
  | 4 => lookup_3_4_4_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_4_4_5_2 c0 fallback
  | 3 => lookup_3_4_4_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_4_5_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_4_5_3_2 c0 fallback
  | 3 => lookup_3_4_5_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_5_2_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_5_2_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_5_3_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_5_3_4_3 c0 fallback
  | 4 => lookup_3_5_3_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_2_4_4_4 c0 fallback
  | 5 => lookup_4_2_4_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_2_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_2_5_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_2_5_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_3_3_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_3_3_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_3_4_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_3_4_4_3 c0 fallback
  | 4 => lookup_4_3_4_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_0_5_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_0_5_4_4 c0 c1 fallback
  | 5 => lookup_0_5_4_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_0_5_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_0_5_5_3 c0 c1 fallback
  | 4 => lookup_0_5_5_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_0_6_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_0_6_3_4 c0 c1 fallback
  | 5 => lookup_0_6_3_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_0_6_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_0_6_4_3 c0 c1 fallback
  | 4 => lookup_0_6_4_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_3_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_1_3_5_4 c0 c1 fallback
  | 5 => lookup_1_3_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_3_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_1_3_6_3 c0 c1 fallback
  | 4 => lookup_1_3_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_4_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_1_4_3_5 c0 c1 fallback
  | 6 => lookup_1_4_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_4_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_1_4_4_3 c0 c1 fallback
  | 4 => lookup_1_4_4_4 c0 c1 fallback
  | 5 => lookup_1_4_4_5 c0 c1 fallback
  | 6 => lookup_1_4_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_4_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_1_4_5_2 c0 c1 fallback
  | 3 => lookup_1_4_5_3 c0 c1 fallback
  | 4 => lookup_1_4_5_4 c0 c1 fallback
  | 5 => lookup_1_4_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_4_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_1_4_6_2 c0 c1 fallback
  | 3 => lookup_1_4_6_3 c0 c1 fallback
  | 4 => lookup_1_4_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_5_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_1_5_2_5 c0 c1 fallback
  | 6 => lookup_1_5_2_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_5_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_1_5_3_3 c0 c1 fallback
  | 4 => lookup_1_5_3_4 c0 c1 fallback
  | 5 => lookup_1_5_3_5 c0 c1 fallback
  | 6 => lookup_1_5_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_5_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_1_5_4_2 c0 c1 fallback
  | 3 => lookup_1_5_4_3 c0 c1 fallback
  | 4 => lookup_1_5_4_4 c0 c1 fallback
  | 5 => lookup_1_5_4_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_5_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_1_5_5_2 c0 c1 fallback
  | 3 => lookup_1_5_5_3 c0 c1 fallback
  | 4 => lookup_1_5_5_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_6_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_1_6_2_4 c0 c1 fallback
  | 5 => lookup_1_6_2_5 c0 c1 fallback
  | 6 => lookup_1_6_2_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_6_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_1_6_3_3 c0 c1 fallback
  | 4 => lookup_1_6_3_4 c0 c1 fallback
  | 5 => lookup_1_6_3_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_6_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_1_6_4_2 c0 c1 fallback
  | 3 => lookup_1_6_4_3 c0 c1 fallback
  | 4 => lookup_1_6_4_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_2_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_2_2_5_4 c0 c1 fallback
  | 5 => lookup_2_2_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_2_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_2_2_6_3 c0 c1 fallback
  | 4 => lookup_2_2_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_3_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_2_3_3_5 c0 c1 fallback
  | 6 => lookup_2_3_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_3_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_2_3_4_3 c0 c1 fallback
  | 4 => lookup_2_3_4_4 c0 c1 fallback
  | 5 => lookup_2_3_4_5 c0 c1 fallback
  | 6 => lookup_2_3_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_3_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_2_3_5_2 c0 c1 fallback
  | 3 => lookup_2_3_5_3 c0 c1 fallback
  | 4 => lookup_2_3_5_4 c0 c1 fallback
  | 5 => lookup_2_3_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_3_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_2_3_6_2 c0 c1 fallback
  | 3 => lookup_2_3_6_3 c0 c1 fallback
  | 4 => lookup_2_3_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_4_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_2_4_2_5 c0 c1 fallback
  | 6 => lookup_2_4_2_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_4_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_2_4_3_3 c0 c1 fallback
  | 4 => lookup_2_4_3_4 c0 c1 fallback
  | 5 => lookup_2_4_3_5 c0 c1 fallback
  | 6 => lookup_2_4_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_4_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_2_4_4_2 c0 c1 fallback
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
  | _ => fallback

@[reducible] def lookup_2_5_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_2_5_2_4 c0 c1 fallback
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
  | _ => fallback

@[reducible] def lookup_2_6_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_2_6_2_4 c0 c1 fallback
  | 5 => lookup_2_6_2_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_6_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_2_6_3_3 c0 c1 fallback
  | 4 => lookup_2_6_3_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_2_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_3_2_4_4 c0 c1 fallback
  | 5 => lookup_3_2_4_5 c0 c1 fallback
  | 6 => lookup_3_2_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_2_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_3_2_5_3 c0 c1 fallback
  | 4 => lookup_3_2_5_4 c0 c1 fallback
  | 5 => lookup_3_2_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_2_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_3_2_6_2 c0 c1 fallback
  | 3 => lookup_3_2_6_3 c0 c1 fallback
  | 4 => lookup_3_2_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_3_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_3_3_3_4 c0 c1 fallback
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
  | _ => fallback

@[reducible] def lookup_3_4_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_3_4_2_4 c0 c1 fallback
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
  | _ => fallback

@[reducible] def lookup_3_4_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_3_4_5_2 c0 c1 fallback
  | 3 => lookup_3_4_5_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_5_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_3_5_2_4 c0 c1 fallback
  | 5 => lookup_3_5_2_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_5_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_3_5_3_3 c0 c1 fallback
  | 4 => lookup_3_5_3_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_2_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_4_2_4_4 c0 c1 fallback
  | 5 => lookup_4_2_4_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_2_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_4_2_5_3 c0 c1 fallback
  | 4 => lookup_4_2_5_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_3_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_4_3_3_4 c0 c1 fallback
  | 5 => lookup_4_3_3_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_3_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_4_3_4_3 c0 c1 fallback
  | 4 => lookup_4_3_4_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_0_5 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 4 => lookup_0_5_4 c0 c1 c2 fallback
  | 5 => lookup_0_5_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_0_6 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_0_6_3 c0 c1 c2 fallback
  | 4 => lookup_0_6_4 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_1_3 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 5 => lookup_1_3_5 c0 c1 c2 fallback
  | 6 => lookup_1_3_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_1_4 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_1_4_3 c0 c1 c2 fallback
  | 4 => lookup_1_4_4 c0 c1 c2 fallback
  | 5 => lookup_1_4_5 c0 c1 c2 fallback
  | 6 => lookup_1_4_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_1_5 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_1_5_2 c0 c1 c2 fallback
  | 3 => lookup_1_5_3 c0 c1 c2 fallback
  | 4 => lookup_1_5_4 c0 c1 c2 fallback
  | 5 => lookup_1_5_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_1_6 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_1_6_2 c0 c1 c2 fallback
  | 3 => lookup_1_6_3 c0 c1 c2 fallback
  | 4 => lookup_1_6_4 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_2_2 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 5 => lookup_2_2_5 c0 c1 c2 fallback
  | 6 => lookup_2_2_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_2_3 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_2_3_3 c0 c1 c2 fallback
  | 4 => lookup_2_3_4 c0 c1 c2 fallback
  | 5 => lookup_2_3_5 c0 c1 c2 fallback
  | 6 => lookup_2_3_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_2_4 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_2_4_2 c0 c1 c2 fallback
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
  | _ => fallback

@[reducible] def lookup_3_2 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 4 => lookup_3_2_4 c0 c1 c2 fallback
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
  | _ => fallback

@[reducible] def lookup_3_5 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_3_5_2 c0 c1 c2 fallback
  | 3 => lookup_3_5_3 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_4_2 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 4 => lookup_4_2_4 c0 c1 c2 fallback
  | 5 => lookup_4_2_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_4_3 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_4_3_3 c0 c1 c2 fallback
  | 4 => lookup_4_3_4 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_0 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 5 => lookup_0_5 c0 c1 c2 c3 fallback
  | 6 => lookup_0_6 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup_1 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 3 => lookup_1_3 c0 c1 c2 c3 fallback
  | 4 => lookup_1_4 c0 c1 c2 c3 fallback
  | 5 => lookup_1_5 c0 c1 c2 c3 fallback
  | 6 => lookup_1_6 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup_2 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 2 => lookup_2_2 c0 c1 c2 c3 fallback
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
  | _ => fallback

@[reducible] def lookup_4 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 2 => lookup_4_2 c0 c1 c2 c3 fallback
  | 3 => lookup_4_3 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup (c0 c1 c2 c3 c4 c5 : Int) (fallback : Nat) : Nat :=
  match (c5 + 4).toNat with
  | 0 => lookup_0 c0 c1 c2 c3 c4 fallback
  | 1 => lookup_1 c0 c1 c2 c3 c4 fallback
  | 2 => lookup_2 c0 c1 c2 c3 c4 fallback
  | 3 => lookup_3 c0 c1 c2 c3 c4 fallback
  | 4 => lookup_4 c0 c1 c2 c3 c4 fallback
  | _ => fallback

end Submission.E8OrbitLookup.Part30
