import Submission.E8OrbitLookup.Part11

namespace Submission.E8OrbitLookup.Part14

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

@[reducible] def lookup_0_6_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31276
  | _ => fallback

@[reducible] def lookup_1_4_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43618
  | _ => fallback

@[reducible] def lookup_1_4_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35169
  | _ => fallback

@[reducible] def lookup_1_4_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 26838
  | _ => fallback

@[reducible] def lookup_1_4_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44805
  | 4 => 13688
  | _ => fallback

@[reducible] def lookup_1_4_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28376
  | _ => fallback

@[reducible] def lookup_1_4_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 28354
  | _ => fallback

@[reducible] def lookup_1_4_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45932
  | 5 => 14908
  | _ => fallback

@[reducible] def lookup_1_4_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44800
  | _ => fallback

@[reducible] def lookup_1_4_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30283
  | _ => fallback

@[reducible] def lookup_1_4_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 16199
  | _ => fallback

@[reducible] def lookup_1_4_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45926
  | 4 => 14949
  | _ => fallback

@[reducible] def lookup_1_4_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 29897
  | _ => fallback

@[reducible] def lookup_1_4_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 29919
  | _ => fallback

@[reducible] def lookup_1_4_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46992
  | 5 => 16215
  | _ => fallback

@[reducible] def lookup_1_4_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31430
  | _ => fallback

@[reducible] def lookup_1_4_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36629
  | _ => fallback

@[reducible] def lookup_1_4_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 17555
  | _ => fallback

@[reducible] def lookup_1_5_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 29880
  | _ => fallback

@[reducible] def lookup_1_5_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46997
  | 5 => 16158
  | _ => fallback

@[reducible] def lookup_1_5_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45921
  | _ => fallback

@[reducible] def lookup_1_5_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31815
  | _ => fallback

@[reducible] def lookup_1_5_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 17496
  | _ => fallback

@[reducible] def lookup_1_5_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46986
  | 4 => 16259
  | _ => fallback

@[reducible] def lookup_1_5_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 31413
  | _ => fallback

@[reducible] def lookup_1_5_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 46969
  | _ => fallback

@[reducible] def lookup_1_5_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 33324
  | _ => fallback

@[reducible] def lookup_1_5_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 18888
  | _ => fallback

@[reducible] def lookup_1_5_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 31402
  | _ => fallback

@[reducible] def lookup_1_5_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48466
  | 5 => 14575
  | _ => fallback

@[reducible] def lookup_1_5_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34796
  | 4 => 4548
  | _ => fallback

@[reducible] def lookup_1_5_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33335
  | _ => fallback

@[reducible] def lookup_1_5_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 47971
  | 3 => 15864
  | _ => fallback

@[reducible] def lookup_1_5_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 32922
  | _ => fallback

@[reducible] def lookup_1_5_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47989
  | 6 => 17617
  | _ => fallback

@[reducible] def lookup_1_5_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32934
  | _ => fallback

@[reducible] def lookup_1_5_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34822
  | _ => fallback

@[reducible] def lookup_1_5_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48914
  | 4 => 17201
  | _ => fallback

@[reducible] def lookup_1_5_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47998
  | 5 => 17512
  | _ => fallback

@[reducible] def lookup_1_5_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36272
  | 4 => 5204
  | _ => fallback

@[reducible] def lookup_1_5_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 19017
  | _ => fallback

@[reducible] def lookup_1_5_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 18893
  | _ => fallback

@[reducible] def lookup_1_5_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34425
  | _ => fallback

@[reducible] def lookup_1_5_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20328
  | _ => fallback

@[reducible] def lookup_1_6_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 31449
  | _ => fallback

@[reducible] def lookup_1_6_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47994
  | 5 => 17573
  | _ => fallback

@[reducible] def lookup_1_6_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 32949
  | _ => fallback

@[reducible] def lookup_1_6_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38055
  | _ => fallback

@[reducible] def lookup_1_6_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 18956
  | _ => fallback

@[reducible] def lookup_1_6_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48930
  | 6 => 18973
  | _ => fallback

@[reducible] def lookup_1_6_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34435
  | _ => fallback

@[reducible] def lookup_1_6_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36300
  | _ => fallback

@[reducible] def lookup_1_6_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49792
  | 4 => 18584
  | _ => fallback

@[reducible] def lookup_1_6_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48934
  | 5 => 18911
  | _ => fallback

@[reducible] def lookup_1_6_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37714
  | 4 => 5921
  | _ => fallback

@[reducible] def lookup_1_6_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 20413
  | _ => fallback

@[reducible] def lookup_1_6_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 20334
  | _ => fallback

@[reducible] def lookup_1_6_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 39441
  | _ => fallback

@[reducible] def lookup_1_6_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 20397
  | _ => fallback

@[reducible] def lookup_1_6_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49806
  | 6 => 20351
  | _ => fallback

@[reducible] def lookup_1_6_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 39122
  | 5 => 6703
  | _ => fallback

@[reducible] def lookup_1_6_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 21864
  | _ => fallback

@[reducible] def lookup_1_6_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 32966
  | _ => fallback

@[reducible] def lookup_1_6_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50605
  | 4 => 20005
  | _ => fallback

@[reducible] def lookup_1_6_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 40780
  | 3 => 7547
  | _ => fallback

@[reducible] def lookup_1_6_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34448
  | _ => fallback

@[reducible] def lookup_1_6_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 21817
  | _ => fallback

@[reducible] def lookup_1_6_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 21801
  | _ => fallback

@[reducible] def lookup_1_6_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35912
  | _ => fallback

@[reducible] def lookup_1_6_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 23294
  | _ => fallback

@[reducible] def lookup_1_7_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35903
  | _ => fallback

@[reducible] def lookup_1_7_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 21796
  | _ => fallback

@[reducible] def lookup_1_7_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 23290
  | _ => fallback

@[reducible] def lookup_1_7_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37351
  | _ => fallback

@[reducible] def lookup_1_7_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24803
  | _ => fallback

@[reducible] def lookup_2_2_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32802
  | _ => fallback

@[reducible] def lookup_2_3_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 31378
  | _ => fallback

@[reducible] def lookup_2_3_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47999
  | 5 => 17442
  | _ => fallback

@[reducible] def lookup_2_3_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46981
  | _ => fallback

@[reducible] def lookup_2_3_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33334
  | _ => fallback

@[reducible] def lookup_2_3_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 18820
  | _ => fallback

@[reducible] def lookup_2_3_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47983
  | 4 => 17618
  | _ => fallback

@[reducible] def lookup_2_3_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 32899
  | _ => fallback

@[reducible] def lookup_2_3_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 47966
  | _ => fallback

@[reducible] def lookup_2_3_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34819
  | _ => fallback

@[reducible] def lookup_2_3_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20250
  | _ => fallback

@[reducible] def lookup_2_3_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 32888
  | _ => fallback

@[reducible] def lookup_2_3_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49369
  | 5 => 15836
  | _ => fallback

@[reducible] def lookup_2_3_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36268
  | 4 => 5199
  | _ => fallback

@[reducible] def lookup_2_3_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34833
  | _ => fallback

@[reducible] def lookup_2_3_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 48908
  | 3 => 17175
  | _ => fallback

@[reducible] def lookup_2_3_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 34391
  | _ => fallback

@[reducible] def lookup_2_3_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48925
  | 6 => 19019
  | _ => fallback

@[reducible] def lookup_2_3_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34403
  | _ => fallback

@[reducible] def lookup_2_3_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36297
  | _ => fallback

@[reducible] def lookup_2_3_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49787
  | 4 => 18561
  | _ => fallback

@[reducible] def lookup_2_3_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48938
  | 5 => 18836
  | _ => fallback

@[reducible] def lookup_2_3_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37709
  | 4 => 5915
  | _ => fallback

@[reducible] def lookup_2_3_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 20460
  | _ => fallback

@[reducible] def lookup_2_3_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 20255
  | _ => fallback

@[reducible] def lookup_2_3_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35873
  | _ => fallback

@[reducible] def lookup_2_3_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 21715
  | _ => fallback

@[reducible] def lookup_2_4_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34308
  | _ => fallback

@[reducible] def lookup_2_4_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 48903
  | _ => fallback

@[reducible] def lookup_2_4_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36287
  | _ => fallback

@[reducible] def lookup_2_4_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 21710
  | _ => fallback

@[reducible] def lookup_2_4_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 34374
  | _ => fallback

@[reducible] def lookup_2_4_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50209
  | 5 => 17158
  | _ => fallback

@[reducible] def lookup_2_4_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37699
  | 4 => 5905
  | _ => fallback

@[reducible] def lookup_2_4_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36311
  | _ => fallback

@[reducible] def lookup_2_4_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 49781
  | 3 => 18544
  | _ => fallback

@[reducible] def lookup_2_4_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 35855
  | _ => fallback

@[reducible] def lookup_2_4_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 35793
  | _ => fallback

@[reducible] def lookup_2_4_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 35832
  | _ => fallback

@[reducible] def lookup_2_4_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50982
  | 6 => 18514
  | _ => fallback

@[reducible] def lookup_2_4_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 39092
  | 5 => 6671
  | _ => fallback

@[reducible] def lookup_2_4_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 49776
  | _ => fallback

@[reducible] def lookup_2_4_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55543
  | 5 => 30018
  | 6 => 6440
  | _ => fallback

@[reducible] def lookup_2_4_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51694
  | 4 => 11763
  | _ => fallback

@[reducible] def lookup_2_4_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 37248
  | 3 => 7496
  | _ => fallback

@[reducible] def lookup_2_4_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50966
  | 5 => 18532
  | _ => fallback

@[reducible] def lookup_2_4_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31540
  | 4 => 4831
  | _ => fallback

@[reducible] def lookup_2_4_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 19939
  | _ => fallback

@[reducible] def lookup_2_4_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35792
  | _ => fallback

@[reducible] def lookup_2_4_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 50590
  | 3 => 19956
  | _ => fallback

@[reducible] def lookup_2_4_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 37284
  | 2 => 7260
  | _ => fallback

@[reducible] def lookup_2_4_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 37754
  | _ => fallback

@[reducible] def lookup_2_4_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50596
  | 5 => 19970
  | _ => fallback

@[reducible] def lookup_2_4_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51674
  | 6 => 19927
  | _ => fallback

@[reducible] def lookup_2_4_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33048
  | 5 => 5479
  | _ => fallback

@[reducible] def lookup_2_4_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 21401
  | _ => fallback

@[reducible] def lookup_2_4_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37730
  | _ => fallback

@[reducible] def lookup_2_4_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52328
  | 4 => 12928
  | _ => fallback

@[reducible] def lookup_2_4_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 39161
  | 3 => 6219
  | _ => fallback

@[reducible] def lookup_2_4_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39107
  | 4 => 6686
  | _ => fallback

@[reducible] def lookup_2_4_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 21387
  | _ => fallback

@[reducible] def lookup_2_4_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37308
  | _ => fallback

@[reducible] def lookup_2_4_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 37247
  | _ => fallback

@[reducible] def lookup_2_4_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51340
  | 5 => 21417
  | _ => fallback

@[reducible] def lookup_2_4_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38702
  | 4 => 8146
  | _ => fallback

@[reducible] def lookup_2_4_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40450
  | 5 => 7515
  | _ => fallback

@[reducible] def lookup_2_4_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 22875
  | _ => fallback

@[reducible] def lookup_2_4_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23202
  | _ => fallback

@[reducible] def lookup_2_4_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 38667
  | 3 => 8404
  | _ => fallback

@[reducible] def lookup_2_5_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49802
  | 6 => 20463
  | _ => fallback

@[reducible] def lookup_2_5_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35883
  | _ => fallback

@[reducible] def lookup_2_5_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37742
  | _ => fallback

@[reducible] def lookup_2_5_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50601
  | 4 => 19986
  | _ => fallback

@[reducible] def lookup_2_5_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49814
  | 5 => 20273
  | _ => fallback

@[reducible] def lookup_2_5_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39119
  | 4 => 6698
  | _ => fallback

@[reducible] def lookup_2_5_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 21933
  | _ => fallback

@[reducible] def lookup_2_5_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 21721
  | _ => fallback

@[reducible] def lookup_2_5_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 39151
  | _ => fallback

@[reducible] def lookup_2_5_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51345
  | 5 => 21431
  | _ => fallback

@[reducible] def lookup_2_5_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52315
  | 6 => 21378
  | _ => fallback

@[reducible] def lookup_2_5_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34538
  | 5 => 6211
  | _ => fallback

@[reducible] def lookup_2_5_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 22889
  | _ => fallback

@[reducible] def lookup_2_5_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39140
  | _ => fallback

@[reducible] def lookup_2_5_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52909
  | 4 => 14148
  | _ => fallback

@[reducible] def lookup_2_5_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 40510
  | 3 => 7014
  | _ => fallback

@[reducible] def lookup_2_5_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40467
  | 4 => 7532
  | _ => fallback

@[reducible] def lookup_2_5_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 22864
  | _ => fallback

@[reducible] def lookup_2_5_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 50626
  | 7 => 21738
  | _ => fallback

@[reducible] def lookup_2_5_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40478
  | 6 => 7543
  | _ => fallback

@[reducible] def lookup_2_5_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23433
  | _ => fallback

@[reducible] def lookup_2_5_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 40500
  | _ => fallback

@[reducible] def lookup_2_5_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53447
  | 5 => 15421
  | _ => fallback

@[reducible] def lookup_2_5_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41794
  | 4 => 7883
  | _ => fallback

@[reducible] def lookup_2_5_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50614
  | 6 => 21935
  | _ => fallback

@[reducible] def lookup_2_5_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35998
  | 5 => 6989
  | _ => fallback

@[reducible] def lookup_2_5_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 51373
  | 3 => 16739
  | 4 => 1684
  | _ => fallback

@[reducible] def lookup_2_5_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 8453
  | _ => fallback

@[reducible] def lookup_2_5_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51349
  | 4 => 21444
  | _ => fallback

@[reducible] def lookup_2_5_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 41816
  | 3 => 7853
  | _ => fallback

@[reducible] def lookup_2_5_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 23229
  | _ => fallback

@[reducible] def lookup_2_5_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 23432
  | _ => fallback

@[reducible] def lookup_2_5_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 23213
  | _ => fallback

@[reducible] def lookup_2_5_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41784
  | 6 => 8443
  | _ => fallback

@[reducible] def lookup_2_5_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24373
  | _ => fallback

@[reducible] def lookup_2_5_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52032
  | 5 => 22916
  | _ => fallback

@[reducible] def lookup_2_5_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43047
  | 4 => 8779
  | _ => fallback

@[reducible] def lookup_2_5_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 24724
  | _ => fallback

@[reducible] def lookup_2_5_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37333
  | _ => fallback

@[reducible] def lookup_2_5_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24398
  | _ => fallback

@[reducible] def lookup_2_5_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 9410
  | _ => fallback

@[reducible] def lookup_2_5_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24952
  | _ => fallback

@[reducible] def lookup_2_6_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37324
  | _ => fallback

@[reducible] def lookup_2_6_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23208
  | _ => fallback

@[reducible] def lookup_2_6_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38724
  | _ => fallback

@[reducible] def lookup_2_6_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 38668
  | _ => fallback

@[reducible] def lookup_2_6_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52028
  | 5 => 22903
  | _ => fallback

@[reducible] def lookup_2_6_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40075
  | 4 => 9090
  | _ => fallback

@[reducible] def lookup_2_6_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41767
  | 5 => 8426
  | _ => fallback

@[reducible] def lookup_2_6_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24385
  | _ => fallback

@[reducible] def lookup_2_6_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24715
  | _ => fallback

@[reducible] def lookup_2_6_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 40042
  | 3 => 9372
  | _ => fallback

@[reducible] def lookup_2_6_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 24720
  | _ => fallback

@[reducible] def lookup_2_6_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43031
  | 6 => 9394
  | _ => fallback

@[reducible] def lookup_2_6_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 25898
  | _ => fallback

@[reducible] def lookup_2_6_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52655
  | 5 => 24411
  | _ => fallback

@[reducible] def lookup_2_6_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44243
  | 4 => 9768
  | _ => fallback

@[reducible] def lookup_2_6_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 26248
  | _ => fallback

@[reducible] def lookup_2_6_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38738
  | _ => fallback

@[reducible] def lookup_2_6_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25909
  | _ => fallback

@[reducible] def lookup_2_6_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 10424
  | _ => fallback

@[reducible] def lookup_2_6_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 26244
  | _ => fallback

@[reducible] def lookup_2_6_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41371
  | 5 => 10402
  | _ => fallback

@[reducible] def lookup_2_6_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40095
  | _ => fallback

@[reducible] def lookup_2_6_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 27436
  | _ => fallback

@[reducible] def lookup_2_6_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 11493
  | _ => fallback

@[reducible] def lookup_2_6_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41401
  | 4 => 10098
  | _ => fallback

@[reducible] def lookup_2_6_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 27784
  | _ => fallback

@[reducible] def lookup_2_7_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26488
  | _ => fallback

@[reducible] def lookup_3_2_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 32967
  | _ => fallback

@[reducible] def lookup_3_2_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48935
  | 5 => 18974
  | _ => fallback

@[reducible] def lookup_3_2_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34449
  | _ => fallback

@[reducible] def lookup_3_2_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 39442
  | _ => fallback

@[reducible] def lookup_3_2_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 20398
  | _ => fallback

@[reducible] def lookup_3_2_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49807
  | 6 => 20415
  | _ => fallback

@[reducible] def lookup_3_2_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35913
  | _ => fallback

@[reducible] def lookup_3_2_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37744
  | _ => fallback

@[reducible] def lookup_3_2_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50606
  | 4 => 20006
  | _ => fallback

@[reducible] def lookup_3_2_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49810
  | 5 => 20352
  | _ => fallback

@[reducible] def lookup_3_2_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39123
  | 4 => 6704
  | _ => fallback

@[reducible] def lookup_3_2_5_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 21883
  | _ => fallback

@[reducible] def lookup_3_2_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 21802
  | _ => fallback

@[reducible] def lookup_3_2_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 40782
  | _ => fallback

@[reducible] def lookup_3_2_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 21866
  | _ => fallback

@[reducible] def lookup_3_2_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50618
  | 6 => 21819
  | _ => fallback

@[reducible] def lookup_3_2_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40482
  | 5 => 7549
  | _ => fallback

@[reducible] def lookup_3_2_6_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 23361
  | _ => fallback

@[reducible] def lookup_3_2_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34464
  | _ => fallback

@[reducible] def lookup_3_2_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51353
  | 4 => 21463
  | _ => fallback

@[reducible] def lookup_3_2_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 42077
  | 3 => 8459
  | _ => fallback

@[reducible] def lookup_3_2_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 35924
  | _ => fallback

@[reducible] def lookup_3_2_6_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 23313
  | _ => fallback

@[reducible] def lookup_3_2_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 23296
  | _ => fallback

@[reducible] def lookup_3_2_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37359
  | _ => fallback

@[reducible] def lookup_3_2_7_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24809
  | _ => fallback

@[reducible] def lookup_3_3_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50615
  | 6 => 21886
  | _ => fallback

@[reducible] def lookup_3_3_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37334
  | _ => fallback

@[reducible] def lookup_3_3_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39152
  | _ => fallback

@[reducible] def lookup_3_3_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51350
  | 4 => 21445
  | _ => fallback

@[reducible] def lookup_3_3_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50622
  | 5 => 21739
  | _ => fallback

@[reducible] def lookup_3_3_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40479
  | 4 => 7544
  | _ => fallback

@[reducible] def lookup_3_3_3_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 23383
  | _ => fallback

@[reducible] def lookup_3_3_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 23214
  | _ => fallback

@[reducible] def lookup_3_3_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 40511
  | _ => fallback

@[reducible] def lookup_3_3_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52033
  | 5 => 22917
  | _ => fallback

@[reducible] def lookup_3_3_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52888
  | 6 => 22859
  | _ => fallback

@[reducible] def lookup_3_3_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36006
  | 5 => 7003
  | _ => fallback

@[reducible] def lookup_3_3_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24399
  | _ => fallback

@[reducible] def lookup_3_3_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40501
  | _ => fallback

@[reducible] def lookup_3_3_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53426
  | 4 => 15422
  | _ => fallback

@[reducible] def lookup_3_3_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 41827
  | 3 => 7870
  | _ => fallback

@[reducible] def lookup_3_3_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41785
  | 4 => 8444
  | _ => fallback

@[reducible] def lookup_3_3_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 24366
  | _ => fallback

@[reducible] def lookup_3_3_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 51369
  | 7 => 23231
  | _ => fallback

@[reducible] def lookup_3_3_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41796
  | 6 => 8455
  | _ => fallback

@[reducible] def lookup_3_3_5_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24902
  | _ => fallback

@[reducible] def lookup_3_3_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 41818
  | _ => fallback

@[reducible] def lookup_3_3_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53909
  | 5 => 16741
  | _ => fallback

@[reducible] def lookup_3_3_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43059
  | 4 => 8800
  | _ => fallback

@[reducible] def lookup_3_3_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51361
  | 6 => 23385
  | _ => fallback

@[reducible] def lookup_3_3_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37435
  | 5 => 7841
  | _ => fallback

@[reducible] def lookup_3_3_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 52056
  | 3 => 18106
  | 4 => 2009
  | _ => fallback

@[reducible] def lookup_3_3_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 9422
  | _ => fallback

@[reducible] def lookup_3_3_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52036
  | 4 => 22929
  | _ => fallback

@[reducible] def lookup_3_3_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 43081
  | 3 => 8764
  | _ => fallback

@[reducible] def lookup_3_3_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 24743
  | _ => fallback

@[reducible] def lookup_3_3_5_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 24901
  | _ => fallback

@[reducible] def lookup_3_3_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 24726
  | _ => fallback

@[reducible] def lookup_3_3_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43049
  | 6 => 9412
  | _ => fallback

@[reducible] def lookup_3_3_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 25890
  | _ => fallback

@[reducible] def lookup_3_3_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52659
  | 5 => 24424
  | _ => fallback

@[reducible] def lookup_3_3_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44261
  | 4 => 9749
  | _ => fallback

@[reducible] def lookup_3_3_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 26254
  | _ => fallback

@[reducible] def lookup_3_3_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38746
  | _ => fallback

@[reducible] def lookup_3_3_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25922
  | _ => fallback

@[reducible] def lookup_3_3_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 10442
  | _ => fallback

@[reducible] def lookup_3_3_7_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26437
  | _ => fallback

@[reducible] def lookup_3_4_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 42080
  | _ => fallback

@[reducible] def lookup_3_4_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 23364
  | _ => fallback

@[reducible] def lookup_3_4_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51365
  | 6 => 23316
  | _ => fallback

@[reducible] def lookup_3_4_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41800
  | 5 => 8462
  | _ => fallback

@[reducible] def lookup_3_4_2_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24881
  | _ => fallback

@[reducible] def lookup_3_4_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 35940
  | _ => fallback

@[reducible] def lookup_3_4_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52040
  | 4 => 22946
  | _ => fallback

@[reducible] def lookup_3_4_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 43324
  | 3 => 9430
  | _ => fallback

@[reducible] def lookup_3_4_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37371
  | _ => fallback

@[reducible] def lookup_3_4_2_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 24831
  | _ => fallback

@[reducible] def lookup_3_4_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 52052
  | 7 => 24746
  | _ => fallback

@[reducible] def lookup_3_4_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43062
  | 6 => 9425
  | _ => fallback

@[reducible] def lookup_3_4_3_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26417
  | _ => fallback

@[reducible] def lookup_3_4_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 43083
  | _ => fallback

@[reducible] def lookup_3_4_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54339
  | 5 => 18109
  | _ => fallback

@[reducible] def lookup_3_4_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44275
  | 4 => 9791
  | _ => fallback

@[reducible] def lookup_3_4_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52048
  | 6 => 24833
  | _ => fallback

@[reducible] def lookup_3_4_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38835
  | 5 => 8752
  | _ => fallback

@[reducible] def lookup_3_4_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 52679
  | 3 => 19518
  | 4 => 2377
  | _ => fallback

@[reducible] def lookup_3_4_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 10457
  | _ => fallback

@[reducible] def lookup_3_4_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52663
  | 4 => 24436
  | _ => fallback

@[reducible] def lookup_3_4_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 44296
  | 3 => 9733
  | _ => fallback

@[reducible] def lookup_3_4_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 26276
  | _ => fallback

@[reducible] def lookup_3_4_3_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 26365
  | _ => fallback

@[reducible] def lookup_3_4_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 37386
  | _ => fallback

@[reducible] def lookup_3_4_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52667
  | 6 => 24452
  | _ => fallback

@[reducible] def lookup_3_4_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44517
  | 5 => 10464
  | _ => fallback

@[reducible] def lookup_3_4_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 52675
  | 7 => 26278
  | _ => fallback

@[reducible] def lookup_3_4_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40191
  | 6 => 9721
  | _ => fallback

@[reducible] def lookup_3_4_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53238
  | 4 => 20967
  | 5 => 2794
  | _ => fallback

@[reducible] def lookup_3_4_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 11552
  | _ => fallback

@[reducible] def lookup_3_4_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 43326
  | _ => fallback

@[reducible] def lookup_3_4_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54719
  | 5 => 19520
  | _ => fallback

@[reducible] def lookup_3_4_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41501
  | 4 => 6044
  | _ => fallback

@[reducible] def lookup_3_4_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 25973
  | 3 => 3263
  | _ => fallback

@[reducible] def lookup_3_4_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43065
  | 5 => 9432
  | _ => fallback

@[reducible] def lookup_3_4_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 53245
  | 3 => 20966
  | 4 => 2792
  | _ => fallback

@[reducible] def lookup_3_4_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 38797
  | 2 => 10760
  | _ => fallback

@[reducible] def lookup_3_4_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 44516
  | 3 => 10463
  | _ => fallback

@[reducible] def lookup_3_4_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 27818
  | _ => fallback

@[reducible] def lookup_3_4_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 38783
  | _ => fallback

@[reducible] def lookup_3_4_5_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 26366
  | _ => fallback

@[reducible] def lookup_3_4_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53234
  | 6 => 25959
  | _ => fallback

@[reducible] def lookup_3_4_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45449
  | 5 => 10776
  | _ => fallback

@[reducible] def lookup_3_4_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27819
  | _ => fallback

@[reducible] def lookup_3_4_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44277
  | 6 => 10459
  | _ => fallback

@[reducible] def lookup_3_4_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53748
  | 4 => 22440
  | 5 => 3261
  | _ => fallback

@[reducible] def lookup_3_4_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 40151
  | 3 => 11864
  | _ => fallback

@[reducible] def lookup_3_4_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 24883
  | _ => fallback

@[reducible] def lookup_3_4_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45428
  | 4 => 10842
  | _ => fallback

@[reducible] def lookup_3_4_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 27497
  | 3 => 3783
  | _ => fallback

@[reducible] def lookup_3_4_5_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 26416
  | _ => fallback

@[reducible] def lookup_3_4_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 11551
  | _ => fallback

@[reducible] def lookup_3_4_6_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 27910
  | _ => fallback

@[reducible] def lookup_3_4_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45649
  | 5 => 11558
  | _ => fallback

@[reducible] def lookup_3_4_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 29365
  | _ => fallback

@[reducible] def lookup_3_4_6_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 27961
  | _ => fallback

@[reducible] def lookup_3_4_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 12710
  | _ => fallback

@[reducible] def lookup_3_5_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 24812
  | _ => fallback

@[reducible] def lookup_3_5_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38771
  | _ => fallback

@[reducible] def lookup_3_5_1_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 26345
  | _ => fallback

@[reducible] def lookup_3_5_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 26257
  | _ => fallback

@[reducible] def lookup_3_5_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44264
  | 6 => 10445
  | _ => fallback

@[reducible] def lookup_3_5_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 27429
  | _ => fallback

@[reducible] def lookup_3_5_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53230
  | 5 => 25947
  | _ => fallback

@[reducible] def lookup_3_5_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45416
  | 4 => 10797
  | _ => fallback

@[reducible] def lookup_3_5_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 27798
  | _ => fallback

@[reducible] def lookup_3_5_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40116
  | _ => fallback

@[reducible] def lookup_3_5_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27462
  | _ => fallback

@[reducible] def lookup_3_5_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 11538
  | _ => fallback

@[reducible] def lookup_3_5_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 40140
  | _ => fallback

@[reducible] def lookup_3_5_3_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 27890
  | _ => fallback

@[reducible] def lookup_3_5_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53744
  | 6 => 27486
  | _ => fallback

@[reducible] def lookup_3_5_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46512
  | 5 => 11885
  | _ => fallback

@[reducible] def lookup_3_5_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 29345
  | _ => fallback

@[reducible] def lookup_3_5_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45418
  | 6 => 11540
  | _ => fallback

@[reducible] def lookup_3_5_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54204
  | 4 => 23939
  | 5 => 3785
  | _ => fallback

@[reducible] def lookup_3_5_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 41462
  | 3 => 13029
  | _ => fallback

@[reducible] def lookup_3_5_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 26347
  | _ => fallback

@[reducible] def lookup_3_5_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46511
  | 4 => 11907
  | _ => fallback

@[reducible] def lookup_3_5_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 29027
  | 3 => 4360
  | _ => fallback

@[reducible] def lookup_3_5_3_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27889
  | _ => fallback

@[reducible] def lookup_3_5_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 12696
  | _ => fallback

@[reducible] def lookup_3_5_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 41439
  | _ => fallback

@[reducible] def lookup_3_5_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 29004
  | _ => fallback

@[reducible] def lookup_3_5_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 12697
  | _ => fallback

@[reducible] def lookup_3_5_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 27800
  | _ => fallback

@[reducible] def lookup_3_5_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47541
  | 5 => 13051
  | _ => fallback

@[reducible] def lookup_3_5_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30547
  | 4 => 4994
  | _ => fallback

@[reducible] def lookup_3_5_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28971
  | _ => fallback

@[reducible] def lookup_3_5_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 42717
  | 3 => 14246
  | _ => fallback

@[reducible] def lookup_3_5_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 29344
  | _ => fallback

@[reducible] def lookup_3_5_5_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 29437
  | _ => fallback

@[reducible] def lookup_3_5_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 13909
  | _ => fallback

@[reducible] def lookup_3_5_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30884
  | _ => fallback

@[reducible] def lookup_3_6_1_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 27982
  | _ => fallback

@[reducible] def lookup_3_6_2_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 29458
  | _ => fallback

@[reducible] def lookup_3_6_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46722
  | 5 => 12717
  | _ => fallback

@[reducible] def lookup_3_6_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30905
  | _ => fallback

@[reducible] def lookup_3_6_2_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29509
  | _ => fallback

@[reducible] def lookup_3_6_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 13923
  | _ => fallback

@[reducible] def lookup_3_6_3_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 30977
  | _ => fallback

@[reducible] def lookup_3_6_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 15178
  | _ => fallback

@[reducible] def lookup_3_6_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 32412
  | _ => fallback

@[reducible] def lookup_4_1_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37352
  | _ => fallback

@[reducible] def lookup_4_1_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23291
  | _ => fallback

@[reducible] def lookup_4_1_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 24805
  | _ => fallback

@[reducible] def lookup_4_1_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38763
  | _ => fallback

@[reducible] def lookup_4_1_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 26337
  | _ => fallback

@[reducible] def lookup_4_2_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38739
  | _ => fallback

@[reducible] def lookup_4_2_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24721
  | _ => fallback

@[reducible] def lookup_4_2_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40096
  | _ => fallback

@[reducible] def lookup_4_2_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 40043
  | _ => fallback

@[reducible] def lookup_4_2_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52656
  | 5 => 24412
  | _ => fallback

@[reducible] def lookup_4_2_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41402
  | 4 => 10099
  | _ => fallback

@[reducible] def lookup_4_2_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43032
  | 5 => 9395
  | _ => fallback

@[reducible] def lookup_4_2_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25910
  | _ => fallback

@[reducible] def lookup_4_2_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26245
  | _ => fallback

@[reducible] def lookup_4_2_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 41372
  | 3 => 10403
  | _ => fallback

@[reducible] def lookup_4_2_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 26250
  | _ => fallback

@[reducible] def lookup_4_2_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44245
  | 6 => 10426
  | _ => fallback

@[reducible] def lookup_4_2_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 27437
  | _ => fallback

@[reducible] def lookup_4_2_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53226
  | 5 => 25934
  | _ => fallback

@[reducible] def lookup_4_2_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45395
  | 4 => 10818
  | _ => fallback

@[reducible] def lookup_4_2_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 27790
  | _ => fallback

@[reducible] def lookup_4_2_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40108
  | _ => fallback

@[reducible] def lookup_4_2_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27449
  | _ => fallback

@[reducible] def lookup_4_2_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 11517
  | _ => fallback

@[reducible] def lookup_4_2_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 27786
  | _ => fallback

@[reducible] def lookup_4_2_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42653
  | 5 => 11495
  | _ => fallback

@[reducible] def lookup_4_2_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41419
  | _ => fallback

@[reducible] def lookup_4_2_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28979
  | _ => fallback

@[reducible] def lookup_4_2_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 12649
  | _ => fallback

@[reducible] def lookup_4_2_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42680
  | 4 => 11167
  | _ => fallback

@[reducible] def lookup_4_2_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 29330
  | _ => fallback

@[reducible] def lookup_4_3_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 26340
  | _ => fallback

@[reducible] def lookup_4_3_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40132
  | _ => fallback

@[reducible] def lookup_4_3_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27883
  | _ => fallback

@[reducible] def lookup_4_3_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 27793
  | _ => fallback

@[reducible] def lookup_4_3_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45398
  | 6 => 11520
  | _ => fallback

@[reducible] def lookup_4_3_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28972
  | _ => fallback

@[reducible] def lookup_4_3_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53740
  | 5 => 27474
  | _ => fallback

@[reducible] def lookup_4_3_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46491
  | 4 => 11910
  | _ => fallback

@[reducible] def lookup_4_3_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 29338
  | _ => fallback

@[reducible] def lookup_4_3_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41431
  | _ => fallback

@[reducible] def lookup_4_3_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28992
  | _ => fallback

@[reducible] def lookup_4_3_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 12676
  | _ => fallback

@[reducible] def lookup_4_3_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 41454
  | _ => fallback

@[reducible] def lookup_4_3_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 29431
  | _ => fallback

@[reducible] def lookup_4_3_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54200
  | 6 => 29015
  | _ => fallback

@[reducible] def lookup_4_3_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47522
  | 5 => 13054
  | _ => fallback

@[reducible] def lookup_4_3_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30878
  | _ => fallback

@[reducible] def lookup_4_3_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46493
  | 6 => 12678
  | _ => fallback

@[reducible] def lookup_4_3_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54608
  | 4 => 25455
  | 5 => 4362
  | _ => fallback

@[reducible] def lookup_4_3_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 42731
  | 3 => 14249
  | _ => fallback

@[reducible] def lookup_4_3_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 27885
  | _ => fallback

@[reducible] def lookup_4_3_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47521
  | 4 => 13078
  | _ => fallback

@[reducible] def lookup_4_3_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 30557
  | 3 => 4995
  | _ => fallback

@[reducible] def lookup_4_3_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 29430
  | _ => fallback

@[reducible] def lookup_4_3_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 13888
  | _ => fallback

@[reducible] def lookup_4_3_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 42709
  | _ => fallback

@[reducible] def lookup_4_3_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 30535
  | _ => fallback

@[reducible] def lookup_4_3_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 13889
  | _ => fallback

@[reducible] def lookup_4_3_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 29340
  | _ => fallback

@[reducible] def lookup_4_3_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48490
  | 5 => 14274
  | _ => fallback

@[reducible] def lookup_4_3_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 32065
  | 4 => 5687
  | _ => fallback

@[reducible] def lookup_4_3_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30512
  | _ => fallback

@[reducible] def lookup_4_3_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 43935
  | 3 => 15518
  | _ => fallback

@[reducible] def lookup_4_3_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 30877
  | _ => fallback

@[reducible] def lookup_4_3_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 30970
  | _ => fallback

@[reducible] def lookup_4_3_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 15157
  | _ => fallback

@[reducible] def lookup_4_3_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 32405
  | _ => fallback

@[reducible] def lookup_4_4_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 29333
  | _ => fallback

@[reducible] def lookup_4_4_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43882
  | 5 => 12652
  | _ => fallback

@[reducible] def lookup_4_4_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42697
  | _ => fallback

@[reducible] def lookup_4_4_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30521
  | _ => fallback

@[reducible] def lookup_4_4_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 13862
  | _ => fallback

@[reducible] def lookup_4_4_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43907
  | 4 => 12300
  | _ => fallback

@[reducible] def lookup_4_4_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 30871
  | _ => fallback

@[reducible] def lookup_4_4_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 43923
  | _ => fallback

@[reducible] def lookup_4_4_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 32051
  | _ => fallback

@[reducible] def lookup_4_4_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 15130
  | _ => fallback

@[reducible] def lookup_4_4_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 30873
  | _ => fallback

@[reducible] def lookup_4_4_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49394
  | 5 => 15550
  | _ => fallback

@[reducible] def lookup_4_4_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33566
  | 4 => 6445
  | _ => fallback

@[reducible] def lookup_4_4_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32041
  | _ => fallback

@[reducible] def lookup_4_4_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 45093
  | 3 => 16837
  | _ => fallback

@[reducible] def lookup_4_4_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 32398
  | _ => fallback

@[reducible] def lookup_4_4_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45077
  | 6 => 13490
  | _ => fallback

@[reducible] def lookup_4_4_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32399
  | _ => fallback

@[reducible] def lookup_4_4_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 33555
  | _ => fallback

@[reducible] def lookup_4_4_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46187
  | 4 => 18201
  | _ => fallback

@[reducible] def lookup_4_4_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45054
  | 5 => 13864
  | _ => fallback

@[reducible] def lookup_4_4_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 35046
  | 4 => 7266
  | _ => fallback

@[reducible] def lookup_4_4_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 14737
  | _ => fallback

@[reducible] def lookup_4_4_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 15129
  | _ => fallback

@[reducible] def lookup_4_4_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33909
  | _ => fallback

@[reducible] def lookup_4_4_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 16444
  | _ => fallback

@[reducible] def lookup_4_5_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 32498
  | _ => fallback

@[reducible] def lookup_4_5_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 16472
  | _ => fallback

@[reducible] def lookup_4_5_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33916
  | _ => fallback

@[reducible] def lookup_4_5_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35399
  | _ => fallback

@[reducible] def lookup_4_5_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 17807
  | _ => fallback

@[reducible] def lookup_5_1_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28033
  | _ => fallback

@[reducible] def lookup_5_2_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29530
  | _ => fallback

@[reducible] def lookup_5_2_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 30998
  | _ => fallback

@[reducible] def lookup_5_2_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47732
  | 5 => 13930
  | _ => fallback

@[reducible] def lookup_5_2_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 32433
  | _ => fallback

@[reducible] def lookup_5_2_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31049
  | _ => fallback

@[reducible] def lookup_5_2_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 15192
  | _ => fallback

@[reducible] def lookup_5_2_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 32505
  | _ => fallback

@[reducible] def lookup_5_2_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 16493
  | _ => fallback

@[reducible] def lookup_5_2_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33923
  | _ => fallback

@[reducible] def lookup_5_3_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34010
  | _ => fallback

@[reducible] def lookup_5_3_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 17835
  | _ => fallback

@[reducible] def lookup_5_3_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 35406
  | _ => fallback

@[reducible] def lookup_5_3_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36864
  | _ => fallback

@[reducible] def lookup_5_3_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 19213
  | _ => fallback

@[reducible] def lookup_0_6_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_0_6_4_4_4 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_1_4_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_4_4_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_4_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_4_5_3_4 c0 fallback
  | 5 => lookup_1_4_5_3_5 c0 fallback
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

@[reducible] def lookup_1_4_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_4_6_2_4 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_1_5_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_1_5_3_4_5 c0 fallback
  | 6 => lookup_1_5_3_4_6 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_1_5_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_1_5_4_5_3 c0 fallback
  | 4 => lookup_1_5_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_1_5_4_6_3 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_1_5_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_1_5_6_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_1_5_6_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_6_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_1_6_2_4_6 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_1_6_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_6_4_2_4 c0 fallback
  | 5 => lookup_1_6_4_2_5 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_1_6_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_1_6_4_5_2 c0 fallback
  | 3 => lookup_1_6_4_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_6_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_1_6_5_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_6_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_1_6_5_3_2 c0 fallback
  | 3 => lookup_1_6_5_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_7_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_1_7_2_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_7_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_7_2_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_7_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_7_3_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_7_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_1_7_3_4_3 c0 fallback
  | 4 => lookup_1_7_3_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_2_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_2_6_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_3_4_4_5 c0 fallback
  | 6 => lookup_2_3_4_4_6 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_2_3_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_3_5_5_3 c0 fallback
  | 4 => lookup_2_3_5_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_5_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_3_5_6_3 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_2_3_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_3_7_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_3_7_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_2_4_2_6_6 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_2_4_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_4_3_6_4 c0 fallback
  | 5 => lookup_2_4_3_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_3_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_4_3_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 2 => lookup_2_4_4_6_2 c0 fallback
  | 3 => lookup_2_4_4_6_3 c0 fallback
  | 4 => lookup_2_4_4_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_4_5_2_4 c0 fallback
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
  | 2 => lookup_2_4_5_4_2 c0 fallback
  | 3 => lookup_2_4_5_4_3 c0 fallback
  | 4 => lookup_2_4_5_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_4_5_5_2 c0 fallback
  | 3 => lookup_2_4_5_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_4_6_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_4_6_2_2 c0 fallback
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
  | 1 => lookup_2_4_6_4_1 c0 fallback
  | 2 => lookup_2_4_6_4_2 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_2_5_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_5_3_3_5 c0 fallback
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
  | 3 => lookup_2_5_3_5_3 c0 fallback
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
  | 4 => lookup_2_5_4_2_4 c0 fallback
  | 5 => lookup_2_5_4_2_5 c0 fallback
  | 6 => lookup_2_5_4_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_5_4_3_3 c0 fallback
  | 4 => lookup_2_5_4_3_4 c0 fallback
  | 5 => lookup_2_5_4_3_5 c0 fallback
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
  | 2 => lookup_2_5_4_6_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_5_5_1_4 c0 fallback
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
  | 1 => lookup_2_5_5_4_1 c0 fallback
  | 2 => lookup_2_5_5_4_2 c0 fallback
  | 3 => lookup_2_5_5_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_5_6_2_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_2_6_1_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_6_1_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_2_6_2_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_6_2_4_4 c0 fallback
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
  | 3 => lookup_2_6_2_6_3 c0 fallback
  | 4 => lookup_2_6_2_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_6_3_2_5 c0 fallback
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
  | 2 => lookup_2_6_3_5_2 c0 fallback
  | 3 => lookup_2_6_3_5_3 c0 fallback
  | 4 => lookup_2_6_3_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_6_4_2_3 c0 fallback
  | 4 => lookup_2_6_4_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_6_4_3_2 c0 fallback
  | 3 => lookup_2_6_4_3_3 c0 fallback
  | 4 => lookup_2_6_4_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_6_4_4_2 c0 fallback
  | 3 => lookup_2_6_4_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_7_2_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_2_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_2_4_4_6 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_3_2_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_2_6_2_4 c0 fallback
  | 5 => lookup_3_2_6_2_5 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_3_2_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_2_6_5_2 c0 fallback
  | 3 => lookup_3_2_6_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_2_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_2_7_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_2_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_2_7_3_2 c0 fallback
  | 3 => lookup_3_2_7_3_3 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_3_3_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_3_4_3_5 c0 fallback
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
  | 3 => lookup_3_3_4_5_3 c0 fallback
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
  | 4 => lookup_3_3_5_2_4 c0 fallback
  | 5 => lookup_3_3_5_2_5 c0 fallback
  | 6 => lookup_3_3_5_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_3_5_3_3 c0 fallback
  | 4 => lookup_3_3_5_3_4 c0 fallback
  | 5 => lookup_3_3_5_3_5 c0 fallback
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
  | 2 => lookup_3_3_5_6_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_3_6_1_4 c0 fallback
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
  | 1 => lookup_3_3_6_4_1 c0 fallback
  | 2 => lookup_3_3_6_4_2 c0 fallback
  | 3 => lookup_3_3_6_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_3_7_2_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_4_2_4_6 c0 fallback
  | 7 => lookup_3_4_2_4_7 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_3_4_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_4_2_7_4 c0 fallback
  | 5 => lookup_3_4_2_7_5 c0 fallback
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
  | 3 => lookup_3_4_3_7_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_4_4_2_4 c0 fallback
  | 5 => lookup_3_4_4_2_5 c0 fallback
  | 6 => lookup_3_4_4_2_6 c0 fallback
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

@[reducible] def lookup_3_4_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_4_5_1_4 c0 fallback
  | 5 => lookup_3_4_5_1_5 c0 fallback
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
  | 1 => lookup_3_4_5_4_1 c0 fallback
  | 2 => lookup_3_4_5_4_2 c0 fallback
  | 3 => lookup_3_4_5_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_4_5_5_1 c0 fallback
  | 2 => lookup_3_4_5_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_4_6_1_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_4_6_2_2 c0 fallback
  | 3 => lookup_3_4_6_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_4_6_3_1 c0 fallback
  | 2 => lookup_3_4_6_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_5_1_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_5_1_6_5 c0 fallback
  | 6 => lookup_3_5_1_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_5_2_3_6 c0 fallback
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
  | 3 => lookup_3_5_2_6_3 c0 fallback
  | 4 => lookup_3_5_2_6_4 c0 fallback
  | 5 => lookup_3_5_2_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_5_3_2_5 c0 fallback
  | 6 => lookup_3_5_3_2_6 c0 fallback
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
  | 2 => lookup_3_5_3_5_2 c0 fallback
  | 3 => lookup_3_5_3_5_3 c0 fallback
  | 4 => lookup_3_5_3_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_5_3_6_2 c0 fallback
  | 3 => lookup_3_5_3_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_5_4_2_3 c0 fallback
  | 4 => lookup_3_5_4_2_4 c0 fallback
  | 5 => lookup_3_5_4_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_5_4_3_2 c0 fallback
  | 3 => lookup_3_5_4_3_3 c0 fallback
  | 4 => lookup_3_5_4_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_5_4_4_2 c0 fallback
  | 3 => lookup_3_5_4_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_5_4_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_5_5_2_2 c0 fallback
  | 3 => lookup_3_5_5_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_5_5_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_6_1_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_6_2_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_6_2_4_4 c0 fallback
  | 5 => lookup_3_6_2_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_6_2_5_3 c0 fallback
  | 4 => lookup_3_6_2_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_6_3_3_3 c0 fallback
  | 4 => lookup_3_6_3_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_6_3_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_1_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_1_5_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_1_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_1_5_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_1_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_1_6_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_1_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_1_6_4_3 c0 fallback
  | 4 => lookup_4_1_6_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_2_3_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_2_3_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_2_4_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_2_4_4_4 c0 fallback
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
  | 3 => lookup_4_2_4_6_3 c0 fallback
  | 4 => lookup_4_2_4_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_2_5_2_5 c0 fallback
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
  | 2 => lookup_4_2_5_5_2 c0 fallback
  | 3 => lookup_4_2_5_5_3 c0 fallback
  | 4 => lookup_4_2_5_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_2_6_2_3 c0 fallback
  | 4 => lookup_4_2_6_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_2_6_3_2 c0 fallback
  | 3 => lookup_4_2_6_3_3 c0 fallback
  | 4 => lookup_4_2_6_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_2_6_4_2 c0 fallback
  | 3 => lookup_4_2_6_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_3_2_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_3_2_6_5 c0 fallback
  | 6 => lookup_4_3_2_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_3_3_3_6 c0 fallback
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
  | 3 => lookup_4_3_3_6_3 c0 fallback
  | 4 => lookup_4_3_3_6_4 c0 fallback
  | 5 => lookup_4_3_3_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_3_4_2_5 c0 fallback
  | 6 => lookup_4_3_4_2_6 c0 fallback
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
  | 2 => lookup_4_3_4_5_2 c0 fallback
  | 3 => lookup_4_3_4_5_3 c0 fallback
  | 4 => lookup_4_3_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_3_4_6_2 c0 fallback
  | 3 => lookup_4_3_4_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_3_5_2_3 c0 fallback
  | 4 => lookup_4_3_5_2_4 c0 fallback
  | 5 => lookup_4_3_5_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_3_5_3_2 c0 fallback
  | 3 => lookup_4_3_5_3_3 c0 fallback
  | 4 => lookup_4_3_5_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_3_5_4_2 c0 fallback
  | 3 => lookup_4_3_5_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_3_5_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_3_6_2_2 c0 fallback
  | 3 => lookup_4_3_6_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_3_6_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_4_2_4_5 c0 fallback
  | 6 => lookup_4_4_2_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_4_2_5_4 c0 fallback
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
  | 4 => lookup_4_4_3_3_4 c0 fallback
  | 5 => lookup_4_4_3_3_5 c0 fallback
  | 6 => lookup_4_4_3_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_4_3_4_3 c0 fallback
  | 4 => lookup_4_4_3_4_4 c0 fallback
  | 5 => lookup_4_4_3_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_4_3_5_3 c0 fallback
  | 4 => lookup_4_4_3_5_4 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_4_4_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_4_5_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_4_5_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_5_2_4_4 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_5_1_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_1_5_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_2_3_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_2_4_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_2_4_4_4 c0 fallback
  | 5 => lookup_5_2_4_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_2_4_5_3 c0 fallback
  | 4 => lookup_5_2_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_2_5_3_3 c0 fallback
  | 4 => lookup_5_2_5_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_2_5_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_3_3_4_4 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_0_6_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_0_6_4_4 c0 c1 fallback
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
  | _ => fallback

@[reducible] def lookup_1_4_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_1_4_6_2 c0 c1 fallback
  | 3 => lookup_1_4_6_3 c0 c1 fallback
  | 4 => lookup_1_4_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_5_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_1_5_3_4 c0 c1 fallback
  | 5 => lookup_1_5_3_5 c0 c1 fallback
  | 6 => lookup_1_5_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_5_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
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
  | 2 => lookup_1_5_6_2 c0 c1 fallback
  | 3 => lookup_1_5_6_3 c0 c1 fallback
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
  | 6 => lookup_1_6_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_6_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_1_6_4_2 c0 c1 fallback
  | 3 => lookup_1_6_4_3 c0 c1 fallback
  | 4 => lookup_1_6_4_4 c0 c1 fallback
  | 5 => lookup_1_6_4_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_6_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_1_6_5_2 c0 c1 fallback
  | 3 => lookup_1_6_5_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_7_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_1_7_2_4 c0 c1 fallback
  | 5 => lookup_1_7_2_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_7_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_1_7_3_3 c0 c1 fallback
  | 4 => lookup_1_7_3_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_2_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_2_2_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_3_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_2_3_4_4 c0 c1 fallback
  | 5 => lookup_2_3_4_5 c0 c1 fallback
  | 6 => lookup_2_3_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_3_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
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
  | 2 => lookup_2_3_7_2 c0 c1 fallback
  | 3 => lookup_2_3_7_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_4_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 6 => lookup_2_4_2_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_4_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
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
  | 1 => lookup_2_4_6_1 c0 c1 fallback
  | 2 => lookup_2_4_6_2 c0 c1 fallback
  | 3 => lookup_2_4_6_3 c0 c1 fallback
  | 4 => lookup_2_4_6_4 c0 c1 fallback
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
  | 6 => lookup_2_5_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_5_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_2_5_5_1 c0 c1 fallback
  | 2 => lookup_2_5_5_2 c0 c1 fallback
  | 3 => lookup_2_5_5_3 c0 c1 fallback
  | 4 => lookup_2_5_5_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_5_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_2_5_6_2 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_6_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_2_6_1_5 c0 c1 fallback
  | 6 => lookup_2_6_1_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_6_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_2_6_2_3 c0 c1 fallback
  | 4 => lookup_2_6_2_4 c0 c1 fallback
  | 5 => lookup_2_6_2_5 c0 c1 fallback
  | 6 => lookup_2_6_2_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_6_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_2_6_3_2 c0 c1 fallback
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

@[reducible] def lookup_2_7_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_2_7_2_4 c0 c1 fallback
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
  | 6 => lookup_3_2_5_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_2_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_3_2_6_2 c0 c1 fallback
  | 3 => lookup_3_2_6_3 c0 c1 fallback
  | 4 => lookup_3_2_6_4 c0 c1 fallback
  | 5 => lookup_3_2_6_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_2_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_3_2_7_2 c0 c1 fallback
  | 3 => lookup_3_2_7_3 c0 c1 fallback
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
  | 6 => lookup_3_3_5_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_3_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_3_3_6_1 c0 c1 fallback
  | 2 => lookup_3_3_6_2 c0 c1 fallback
  | 3 => lookup_3_3_6_3 c0 c1 fallback
  | 4 => lookup_3_3_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_3_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_3_3_7_2 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_4_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_3_4_2_4 c0 c1 fallback
  | 5 => lookup_3_4_2_5 c0 c1 fallback
  | 6 => lookup_3_4_2_6 c0 c1 fallback
  | 7 => lookup_3_4_2_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_4_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_3_4_3_3 c0 c1 fallback
  | 4 => lookup_3_4_3_4 c0 c1 fallback
  | 5 => lookup_3_4_3_5 c0 c1 fallback
  | 6 => lookup_3_4_3_6 c0 c1 fallback
  | 7 => lookup_3_4_3_7 c0 c1 fallback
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
  | 1 => lookup_3_4_5_1 c0 c1 fallback
  | 2 => lookup_3_4_5_2 c0 c1 fallback
  | 3 => lookup_3_4_5_3 c0 c1 fallback
  | 4 => lookup_3_4_5_4 c0 c1 fallback
  | 5 => lookup_3_4_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_4_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_3_4_6_1 c0 c1 fallback
  | 2 => lookup_3_4_6_2 c0 c1 fallback
  | 3 => lookup_3_4_6_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_5_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_3_5_1_5 c0 c1 fallback
  | 6 => lookup_3_5_1_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_5_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_3_5_2_3 c0 c1 fallback
  | 4 => lookup_3_5_2_4 c0 c1 fallback
  | 5 => lookup_3_5_2_5 c0 c1 fallback
  | 6 => lookup_3_5_2_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_5_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_3_5_3_2 c0 c1 fallback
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

@[reducible] def lookup_3_6_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_3_6_1_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_6_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_3_6_2_3 c0 c1 fallback
  | 4 => lookup_3_6_2_4 c0 c1 fallback
  | 5 => lookup_3_6_2_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_6_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_3_6_3_3 c0 c1 fallback
  | 4 => lookup_3_6_3_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_1_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_4_1_5_4 c0 c1 fallback
  | 5 => lookup_4_1_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_1_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_4_1_6_3 c0 c1 fallback
  | 4 => lookup_4_1_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_2_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_4_2_3_5 c0 c1 fallback
  | 6 => lookup_4_2_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_2_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_4_2_4_3 c0 c1 fallback
  | 4 => lookup_4_2_4_4 c0 c1 fallback
  | 5 => lookup_4_2_4_5 c0 c1 fallback
  | 6 => lookup_4_2_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_2_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_4_2_5_2 c0 c1 fallback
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

@[reducible] def lookup_4_3_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_4_3_2_5 c0 c1 fallback
  | 6 => lookup_4_3_2_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_3_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_4_3_3_3 c0 c1 fallback
  | 4 => lookup_4_3_3_4 c0 c1 fallback
  | 5 => lookup_4_3_3_5 c0 c1 fallback
  | 6 => lookup_4_3_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_3_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_4_3_4_2 c0 c1 fallback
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

@[reducible] def lookup_5_1_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_5_1_5_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_2_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_5_2_3_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_2_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_5_2_4_3 c0 c1 fallback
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

@[reducible] def lookup_0_6 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 4 => lookup_0_6_4 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_1_4 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 4 => lookup_1_4_4 c0 c1 c2 fallback
  | 5 => lookup_1_4_5 c0 c1 c2 fallback
  | 6 => lookup_1_4_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_1_5 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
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
  | _ => fallback

@[reducible] def lookup_1_7 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_1_7_2 c0 c1 c2 fallback
  | 3 => lookup_1_7_3 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_2_2 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 6 => lookup_2_2_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_2_3 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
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
  | _ => fallback

@[reducible] def lookup_2_5 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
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
  | _ => fallback

@[reducible] def lookup_2_7 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_2_7_2 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_3_2 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 4 => lookup_3_2_4 c0 c1 c2 fallback
  | 5 => lookup_3_2_5 c0 c1 c2 fallback
  | 6 => lookup_3_2_6 c0 c1 c2 fallback
  | 7 => lookup_3_2_7 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_3_3 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_3_3_3 c0 c1 c2 fallback
  | 4 => lookup_3_3_4 c0 c1 c2 fallback
  | 5 => lookup_3_3_5 c0 c1 c2 fallback
  | 6 => lookup_3_3_6 c0 c1 c2 fallback
  | 7 => lookup_3_3_7 c0 c1 c2 fallback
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
  | 1 => lookup_3_5_1 c0 c1 c2 fallback
  | 2 => lookup_3_5_2 c0 c1 c2 fallback
  | 3 => lookup_3_5_3 c0 c1 c2 fallback
  | 4 => lookup_3_5_4 c0 c1 c2 fallback
  | 5 => lookup_3_5_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_3_6 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 1 => lookup_3_6_1 c0 c1 c2 fallback
  | 2 => lookup_3_6_2 c0 c1 c2 fallback
  | 3 => lookup_3_6_3 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_4_1 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 5 => lookup_4_1_5 c0 c1 c2 fallback
  | 6 => lookup_4_1_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_4_2 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_4_2_3 c0 c1 c2 fallback
  | 4 => lookup_4_2_4 c0 c1 c2 fallback
  | 5 => lookup_4_2_5 c0 c1 c2 fallback
  | 6 => lookup_4_2_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_4_3 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_4_3_2 c0 c1 c2 fallback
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

@[reducible] def lookup_5_1 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 5 => lookup_5_1_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_5_2 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_5_2_3 c0 c1 c2 fallback
  | 4 => lookup_5_2_4 c0 c1 c2 fallback
  | 5 => lookup_5_2_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_5_3 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_5_3_3 c0 c1 c2 fallback
  | 4 => lookup_5_3_4 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_0 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 6 => lookup_0_6 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup_1 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 4 => lookup_1_4 c0 c1 c2 c3 fallback
  | 5 => lookup_1_5 c0 c1 c2 c3 fallback
  | 6 => lookup_1_6 c0 c1 c2 c3 fallback
  | 7 => lookup_1_7 c0 c1 c2 c3 fallback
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
  | 2 => lookup_3_2 c0 c1 c2 c3 fallback
  | 3 => lookup_3_3 c0 c1 c2 c3 fallback
  | 4 => lookup_3_4 c0 c1 c2 c3 fallback
  | 5 => lookup_3_5 c0 c1 c2 c3 fallback
  | 6 => lookup_3_6 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup_4 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 1 => lookup_4_1 c0 c1 c2 c3 fallback
  | 2 => lookup_4_2 c0 c1 c2 c3 fallback
  | 3 => lookup_4_3 c0 c1 c2 c3 fallback
  | 4 => lookup_4_4 c0 c1 c2 c3 fallback
  | 5 => lookup_4_5 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup_5 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 1 => lookup_5_1 c0 c1 c2 c3 fallback
  | 2 => lookup_5_2 c0 c1 c2 c3 fallback
  | 3 => lookup_5_3 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup (c0 c1 c2 c3 c4 c5 : Int) (fallback : Nat) : Nat :=
  match (c5 + 4).toNat with
  | 0 => lookup_0 c0 c1 c2 c3 c4 fallback
  | 1 => lookup_1 c0 c1 c2 c3 c4 fallback
  | 2 => lookup_2 c0 c1 c2 c3 c4 fallback
  | 3 => lookup_3 c0 c1 c2 c3 c4 fallback
  | 4 => lookup_4 c0 c1 c2 c3 c4 fallback
  | 5 => lookup_5 c0 c1 c2 c3 c4 fallback
  | _ => fallback

end Submission.E8OrbitLookup.Part14
