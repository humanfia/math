import Submission.E8OrbitLookup.Part16

namespace Submission.E8OrbitLookup.Part19

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

@[reducible] def lookup_1_6_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42391
  | _ => fallback

@[reducible] def lookup_1_6_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26568
  | _ => fallback

@[reducible] def lookup_1_6_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43534
  | _ => fallback

@[reducible] def lookup_1_6_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44717
  | _ => fallback

@[reducible] def lookup_1_6_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28018
  | _ => fallback

@[reducible] def lookup_1_7_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45839
  | _ => fallback

@[reducible] def lookup_1_7_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29494
  | _ => fallback

@[reducible] def lookup_1_7_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 30941
  | _ => fallback

@[reducible] def lookup_1_7_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46900
  | _ => fallback

@[reducible] def lookup_1_7_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 32343
  | _ => fallback

@[reducible] def lookup_2_4_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37384
  | _ => fallback

@[reducible] def lookup_2_4_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51287
  | 5 => 23380
  | _ => fallback

@[reducible] def lookup_2_4_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38781
  | _ => fallback

@[reducible] def lookup_2_4_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43321
  | _ => fallback

@[reducible] def lookup_2_4_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24878
  | _ => fallback

@[reducible] def lookup_2_4_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51976
  | 6 => 24899
  | _ => fallback

@[reducible] def lookup_2_4_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40138
  | _ => fallback

@[reducible] def lookup_2_4_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41733
  | _ => fallback

@[reducible] def lookup_2_4_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52596
  | 4 => 24456
  | _ => fallback

@[reducible] def lookup_2_4_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51980
  | 5 => 24828
  | _ => fallback

@[reducible] def lookup_2_4_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42971
  | 4 => 9339
  | _ => fallback

@[reducible] def lookup_2_4_5_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 26433
  | _ => fallback

@[reducible] def lookup_2_4_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 26335
  | _ => fallback

@[reducible] def lookup_2_4_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 44514
  | _ => fallback

@[reducible] def lookup_2_4_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 26414
  | _ => fallback

@[reducible] def lookup_2_4_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52608
  | 6 => 26363
  | _ => fallback

@[reducible] def lookup_2_4_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44186
  | 5 => 10368
  | _ => fallback

@[reducible] def lookup_2_4_6_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27957
  | _ => fallback

@[reducible] def lookup_2_4_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38795
  | _ => fallback

@[reducible] def lookup_2_4_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53172
  | 4 => 25977
  | _ => fallback

@[reducible] def lookup_2_4_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 45645
  | 3 => 11457
  | _ => fallback

@[reducible] def lookup_2_4_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40149
  | _ => fallback

@[reducible] def lookup_2_4_6_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 27906
  | _ => fallback

@[reducible] def lookup_2_4_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 27880
  | _ => fallback

@[reducible] def lookup_2_4_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41460
  | _ => fallback

@[reducible] def lookup_2_4_7_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 29426
  | _ => fallback

@[reducible] def lookup_2_5_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52604
  | 6 => 26435
  | _ => fallback

@[reducible] def lookup_2_5_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41437
  | _ => fallback

@[reducible] def lookup_2_5_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42999
  | _ => fallback

@[reducible] def lookup_2_5_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53168
  | 4 => 25963
  | _ => fallback

@[reducible] def lookup_2_5_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52612
  | 5 => 26273
  | _ => fallback

@[reducible] def lookup_2_5_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44183
  | 4 => 10361
  | _ => fallback

@[reducible] def lookup_2_5_3_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 27978
  | _ => fallback

@[reducible] def lookup_2_5_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27782
  | _ => fallback

@[reducible] def lookup_2_5_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 44213
  | _ => fallback

@[reducible] def lookup_2_5_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53683
  | 5 => 27490
  | _ => fallback

@[reducible] def lookup_2_5_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54361
  | 6 => 27427
  | _ => fallback

@[reducible] def lookup_2_5_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40220
  | 5 => 9803
  | _ => fallback

@[reducible] def lookup_2_5_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 29008
  | _ => fallback

@[reducible] def lookup_2_5_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44204
  | _ => fallback

@[reducible] def lookup_2_5_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54741
  | 4 => 19484
  | _ => fallback

@[reducible] def lookup_2_5_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 45367
  | 3 => 10851
  | _ => fallback

@[reducible] def lookup_2_5_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45326
  | 4 => 11438
  | _ => fallback

@[reducible] def lookup_2_5_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 28970
  | _ => fallback

@[reducible] def lookup_2_5_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 53186
  | 7 => 27816
  | _ => fallback

@[reducible] def lookup_2_5_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45339
  | 6 => 11452
  | _ => fallback

@[reducible] def lookup_2_5_5_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29526
  | _ => fallback

@[reducible] def lookup_2_5_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 45359
  | _ => fallback

@[reducible] def lookup_2_5_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55078
  | 5 => 20932
  | _ => fallback

@[reducible] def lookup_2_5_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46433
  | 4 => 11966
  | _ => fallback

@[reducible] def lookup_2_5_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53180
  | 6 => 27979
  | _ => fallback

@[reducible] def lookup_2_5_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41523
  | 5 => 10809
  | _ => fallback

@[reducible] def lookup_2_5_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 53702
  | 3 => 22403
  | 4 => 3254
  | _ => fallback

@[reducible] def lookup_2_5_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 12604
  | _ => fallback

@[reducible] def lookup_2_5_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53687
  | 4 => 27501
  | _ => fallback

@[reducible] def lookup_2_5_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 46454
  | 3 => 11918
  | _ => fallback

@[reducible] def lookup_2_5_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 29361
  | _ => fallback

@[reducible] def lookup_2_5_5_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 29525
  | _ => fallback

@[reducible] def lookup_2_5_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 29328
  | _ => fallback

@[reducible] def lookup_2_5_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46423
  | 6 => 12592
  | _ => fallback

@[reducible] def lookup_2_5_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30511
  | _ => fallback

@[reducible] def lookup_2_5_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54149
  | 5 => 29031
  | _ => fallback

@[reducible] def lookup_2_5_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47456
  | 4 => 13088
  | _ => fallback

@[reducible] def lookup_2_5_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 30866
  | _ => fallback

@[reducible] def lookup_2_5_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42715
  | _ => fallback

@[reducible] def lookup_2_5_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30551
  | _ => fallback

@[reducible] def lookup_2_5_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 13800
  | _ => fallback

@[reducible] def lookup_2_5_7_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31066
  | _ => fallback

@[reducible] def lookup_2_6_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 45647
  | _ => fallback

@[reducible] def lookup_2_6_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 27959
  | _ => fallback

@[reducible] def lookup_2_6_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53184
  | 6 => 27908
  | _ => fallback

@[reducible] def lookup_2_6_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45341
  | 5 => 11459
  | _ => fallback

@[reducible] def lookup_2_6_2_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 29505
  | _ => fallback

@[reducible] def lookup_2_6_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40161
  | _ => fallback

@[reducible] def lookup_2_6_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53691
  | 4 => 27513
  | _ => fallback

@[reducible] def lookup_2_6_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 46718
  | 3 => 12611
  | _ => fallback

@[reducible] def lookup_2_6_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41470
  | _ => fallback

@[reducible] def lookup_2_6_2_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 29454
  | _ => fallback

@[reducible] def lookup_2_6_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 53700
  | 7 => 29363
  | _ => fallback

@[reducible] def lookup_2_6_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46435
  | 6 => 12606
  | _ => fallback

@[reducible] def lookup_2_6_3_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31045
  | _ => fallback

@[reducible] def lookup_2_6_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 46455
  | _ => fallback

@[reducible] def lookup_2_6_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55371
  | 5 => 22405
  | _ => fallback

@[reducible] def lookup_2_6_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47467
  | 4 => 13141
  | _ => fallback

@[reducible] def lookup_2_6_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53698
  | 6 => 29455
  | _ => fallback

@[reducible] def lookup_2_6_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42787
  | 5 => 11897
  | _ => fallback

@[reducible] def lookup_2_6_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 54163
  | 3 => 23901
  | 4 => 3775
  | _ => fallback

@[reducible] def lookup_2_6_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 13814
  | _ => fallback

@[reducible] def lookup_2_6_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54153
  | 4 => 29041
  | _ => fallback

@[reducible] def lookup_2_6_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 47486
  | 3 => 13062
  | _ => fallback

@[reducible] def lookup_2_6_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 30901
  | _ => fallback

@[reducible] def lookup_2_6_3_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 30993
  | _ => fallback

@[reducible] def lookup_2_6_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 41479
  | _ => fallback

@[reducible] def lookup_2_6_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54155
  | 6 => 29050
  | _ => fallback

@[reducible] def lookup_2_6_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47728
  | 5 => 13821
  | _ => fallback

@[reducible] def lookup_2_6_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 54161
  | 7 => 30902
  | _ => fallback

@[reducible] def lookup_2_6_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43998
  | 6 => 13041
  | _ => fallback

@[reducible] def lookup_2_6_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54567
  | 4 => 25417
  | 5 => 4349
  | _ => fallback

@[reducible] def lookup_2_6_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 15080
  | _ => fallback

@[reducible] def lookup_2_6_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 46719
  | _ => fallback

@[reducible] def lookup_2_6_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55626
  | 5 => 23902
  | _ => fallback

@[reducible] def lookup_2_6_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45152
  | 4 => 8596
  | _ => fallback

@[reducible] def lookup_2_6_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 30586
  | 3 => 4982
  | _ => fallback

@[reducible] def lookup_2_6_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46436
  | 5 => 12612
  | _ => fallback

@[reducible] def lookup_2_6_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 54572
  | 3 => 25416
  | 4 => 4347
  | _ => fallback

@[reducible] def lookup_2_6_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 42751
  | 2 => 14257
  | _ => fallback

@[reducible] def lookup_2_6_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 47727
  | 3 => 13820
  | _ => fallback

@[reducible] def lookup_2_6_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 32428
  | _ => fallback

@[reducible] def lookup_2_6_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 42743
  | _ => fallback

@[reducible] def lookup_2_6_5_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 30994
  | _ => fallback

@[reducible] def lookup_2_6_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54565
  | 6 => 30579
  | _ => fallback

@[reducible] def lookup_2_6_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48455
  | 5 => 14284
  | _ => fallback

@[reducible] def lookup_2_6_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 32429
  | _ => fallback

@[reducible] def lookup_2_6_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47468
  | 6 => 13815
  | _ => fallback

@[reducible] def lookup_2_6_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54931
  | 4 => 26948
  | 5 => 4980
  | _ => fallback

@[reducible] def lookup_2_6_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 43963
  | 3 => 15528
  | _ => fallback

@[reducible] def lookup_2_6_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 29506
  | _ => fallback

@[reducible] def lookup_2_6_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48437
  | 4 => 14372
  | _ => fallback

@[reducible] def lookup_2_6_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 32102
  | 3 => 5667
  | _ => fallback

@[reducible] def lookup_2_6_5_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31044
  | _ => fallback

@[reducible] def lookup_2_6_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 15079
  | _ => fallback

@[reducible] def lookup_2_6_6_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 32522
  | _ => fallback

@[reducible] def lookup_2_6_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48676
  | 5 => 15086
  | _ => fallback

@[reducible] def lookup_2_6_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33940
  | _ => fallback

@[reducible] def lookup_2_6_6_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32573
  | _ => fallback

@[reducible] def lookup_2_6_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 16392
  | _ => fallback

@[reducible] def lookup_2_7_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 29428
  | _ => fallback

@[reducible] def lookup_2_7_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42736
  | _ => fallback

@[reducible] def lookup_2_7_1_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30966
  | _ => fallback

@[reducible] def lookup_2_7_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 30868
  | _ => fallback

@[reducible] def lookup_2_7_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47458
  | 6 => 13802
  | _ => fallback

@[reducible] def lookup_2_7_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32040
  | _ => fallback

@[reducible] def lookup_2_7_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54563
  | 5 => 30572
  | _ => fallback

@[reducible] def lookup_2_7_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48427
  | 4 => 14314
  | _ => fallback

@[reducible] def lookup_2_7_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 32394
  | _ => fallback

@[reducible] def lookup_2_7_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43940
  | _ => fallback

@[reducible] def lookup_2_7_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 32080
  | _ => fallback

@[reducible] def lookup_2_7_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 15066
  | _ => fallback

@[reducible] def lookup_2_7_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 43957
  | _ => fallback

@[reducible] def lookup_2_7_3_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 32494
  | _ => fallback

@[reducible] def lookup_2_7_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54929
  | 6 => 32097
  | _ => fallback

@[reducible] def lookup_2_7_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49336
  | 5 => 15560
  | _ => fallback

@[reducible] def lookup_2_7_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33905
  | _ => fallback

@[reducible] def lookup_2_7_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48428
  | 6 => 15067
  | _ => fallback

@[reducible] def lookup_2_7_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55250
  | 4 => 28486
  | 5 => 5670
  | _ => fallback

@[reducible] def lookup_2_7_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 45121
  | 3 => 16847
  | _ => fallback

@[reducible] def lookup_2_7_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 30967
  | _ => fallback

@[reducible] def lookup_2_7_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49335
  | 4 => 15589
  | _ => fallback

@[reducible] def lookup_2_7_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 33606
  | 3 => 6421
  | _ => fallback

@[reducible] def lookup_2_7_3_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 32493
  | _ => fallback

@[reducible] def lookup_2_7_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 16378
  | _ => fallback

@[reducible] def lookup_2_7_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 45107
  | _ => fallback

@[reducible] def lookup_2_7_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 33593
  | _ => fallback

@[reducible] def lookup_2_7_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 16379
  | _ => fallback

@[reducible] def lookup_2_7_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 32395
  | _ => fallback

@[reducible] def lookup_2_7_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50180
  | 5 => 16879
  | _ => fallback

@[reducible] def lookup_2_7_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 35080
  | 4 => 7236
  | _ => fallback

@[reducible] def lookup_2_7_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33552
  | _ => fallback

@[reducible] def lookup_2_7_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 46212
  | 3 => 18208
  | _ => fallback

@[reducible] def lookup_2_7_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 33904
  | _ => fallback

@[reducible] def lookup_2_7_5_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34005
  | _ => fallback

@[reducible] def lookup_2_7_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 17739
  | _ => fallback

@[reducible] def lookup_2_7_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 35394
  | _ => fallback

@[reducible] def lookup_2_8_1_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32596
  | _ => fallback

@[reducible] def lookup_2_8_2_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34035
  | _ => fallback

@[reducible] def lookup_2_8_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49562
  | 5 => 16399
  | _ => fallback

@[reducible] def lookup_2_8_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 35431
  | _ => fallback

@[reducible] def lookup_2_8_2_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34086
  | _ => fallback

@[reducible] def lookup_2_8_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 17753
  | _ => fallback

@[reducible] def lookup_2_8_3_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 35496
  | _ => fallback

@[reducible] def lookup_2_8_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 19143
  | _ => fallback

@[reducible] def lookup_2_8_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36858
  | _ => fallback

@[reducible] def lookup_3_2_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43633
  | _ => fallback

@[reducible] def lookup_3_2_6_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28113
  | _ => fallback

@[reducible] def lookup_3_2_6_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44724
  | _ => fallback

@[reducible] def lookup_3_2_7_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45846
  | _ => fallback

@[reducible] def lookup_3_2_7_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29566
  | _ => fallback

@[reducible] def lookup_3_3_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53176
  | 6 => 27980
  | _ => fallback

@[reducible] def lookup_3_3_4_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42639
  | _ => fallback

@[reducible] def lookup_3_3_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44211
  | _ => fallback

@[reducible] def lookup_3_3_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53671
  | 4 => 27401
  | _ => fallback

@[reducible] def lookup_3_3_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53187
  | 5 => 27697
  | _ => fallback

@[reducible] def lookup_3_3_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45333
  | 4 => 11445
  | _ => fallback

@[reducible] def lookup_3_3_4_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 29527
  | _ => fallback

@[reducible] def lookup_3_3_4_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 29200
  | _ => fallback

@[reducible] def lookup_3_3_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 45366
  | _ => fallback

@[reducible] def lookup_3_3_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54133
  | 5 => 28937
  | _ => fallback

@[reducible] def lookup_3_3_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54748
  | 6 => 28824
  | _ => fallback

@[reducible] def lookup_3_3_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41537
  | 5 => 10858
  | _ => fallback

@[reducible] def lookup_3_3_5_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30410
  | _ => fallback

@[reducible] def lookup_3_3_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45354
  | _ => fallback

@[reducible] def lookup_3_3_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55085
  | 4 => 20925
  | _ => fallback

@[reducible] def lookup_3_3_5_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 46460
  | 3 => 11971
  | _ => fallback

@[reducible] def lookup_3_3_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46416
  | 4 => 12585
  | _ => fallback

@[reducible] def lookup_3_3_5_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 30372
  | _ => fallback

@[reducible] def lookup_3_3_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 53703
  | 7 => 29240
  | _ => fallback

@[reducible] def lookup_3_3_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46430
  | 6 => 12599
  | _ => fallback

@[reducible] def lookup_3_3_6_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31068
  | _ => fallback

@[reducible] def lookup_3_3_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 46451
  | _ => fallback

@[reducible] def lookup_3_3_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55378
  | 5 => 22398
  | _ => fallback

@[reducible] def lookup_3_3_6_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47463
  | 4 => 13144
  | _ => fallback

@[reducible] def lookup_3_3_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53694
  | 6 => 29528
  | _ => fallback

@[reducible] def lookup_3_3_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42794
  | 5 => 11925
  | _ => fallback

@[reducible] def lookup_3_3_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 54165
  | 3 => 23894
  | 4 => 3776
  | _ => fallback

@[reducible] def lookup_3_3_6_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 13807
  | _ => fallback

@[reducible] def lookup_3_3_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54137
  | 4 => 28948
  | _ => fallback

@[reducible] def lookup_3_3_6_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 47482
  | 3 => 13093
  | _ => fallback

@[reducible] def lookup_3_3_6_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 30776
  | _ => fallback

@[reducible] def lookup_3_3_6_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 31067
  | _ => fallback

@[reducible] def lookup_3_3_7_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 30737
  | _ => fallback

@[reducible] def lookup_3_3_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47451
  | 6 => 13795
  | _ => fallback

@[reducible] def lookup_3_3_7_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31905
  | _ => fallback

@[reducible] def lookup_3_3_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54548
  | 5 => 30482
  | _ => fallback

@[reducible] def lookup_3_3_7_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48421
  | 4 => 14317
  | _ => fallback

@[reducible] def lookup_3_3_7_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 32261
  | _ => fallback

@[reducible] def lookup_3_3_7_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43869
  | _ => fallback

@[reducible] def lookup_3_3_7_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31945
  | _ => fallback

@[reducible] def lookup_3_3_7_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 15059
  | _ => fallback

@[reducible] def lookup_3_3_8_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32597
  | _ => fallback

@[reducible] def lookup_3_4_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44820
  | _ => fallback

@[reducible] def lookup_3_4_2_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29661
  | _ => fallback

@[reducible] def lookup_3_4_2_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45853
  | _ => fallback

@[reducible] def lookup_3_4_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 46462
  | _ => fallback

@[reducible] def lookup_3_4_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54536
  | 5 => 30459
  | _ => fallback

@[reducible] def lookup_3_4_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55092
  | 6 => 30322
  | _ => fallback

@[reducible] def lookup_3_4_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42808
  | 5 => 11979
  | _ => fallback

@[reducible] def lookup_3_4_3_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31895
  | _ => fallback

@[reducible] def lookup_3_4_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46444
  | _ => fallback

@[reducible] def lookup_3_4_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55385
  | 4 => 22391
  | _ => fallback

@[reducible] def lookup_3_4_3_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 47492
  | 3 => 13150
  | _ => fallback

@[reducible] def lookup_3_4_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47444
  | 4 => 13788
  | _ => fallback

@[reducible] def lookup_3_4_3_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 31857
  | _ => fallback

@[reducible] def lookup_3_4_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 45946
  | _ => fallback

@[reducible] def lookup_3_4_4_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 31202
  | _ => fallback

@[reducible] def lookup_3_4_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 55393
  | 7 => 31832
  | _ => fallback

@[reducible] def lookup_3_4_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44027
  | 6 => 13160
  | _ => fallback

@[reducible] def lookup_3_4_4_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33341
  | _ => fallback

@[reducible] def lookup_3_4_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56775
  | 6 => 44054
  | 7 => 17333
  | _ => fallback

@[reducible] def lookup_3_4_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55044
  | 5 => 18642
  | 6 => 3411
  | _ => fallback

@[reducible] def lookup_3_4_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45188
  | 4 => 6948
  | _ => fallback

@[reducible] def lookup_3_4_4_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 32730
  | _ => fallback

@[reducible] def lookup_3_4_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55392
  | 6 => 31782
  | _ => fallback

@[reducible] def lookup_3_4_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56806
  | 4 => 43287
  | 5 => 6113
  | _ => fallback

@[reducible] def lookup_3_4_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 55655
  | 3 => 20067
  | 4 => 1918
  | _ => fallback

@[reducible] def lookup_3_4_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 47010
  | 2 => 14397
  | _ => fallback

@[reducible] def lookup_3_4_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45945
  | _ => fallback

@[reducible] def lookup_3_4_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55647
  | 4 => 23882
  | _ => fallback

@[reducible] def lookup_3_4_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 45213
  | 3 => 6910
  | _ => fallback

@[reducible] def lookup_3_4_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 33351
  | 2 => 3955
  | _ => fallback

@[reducible] def lookup_3_4_4_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46921
  | _ => fallback

@[reducible] def lookup_3_4_4_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 33303
  | _ => fallback

@[reducible] def lookup_3_4_4_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 18719
  | _ => fallback

@[reducible] def lookup_3_4_5_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 46922
  | _ => fallback

@[reducible] def lookup_3_4_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 47477
  | _ => fallback

@[reducible] def lookup_3_4_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55648
  | 6 => 23889
  | _ => fallback

@[reducible] def lookup_3_4_5_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48461
  | 5 => 14387
  | _ => fallback

@[reducible] def lookup_3_4_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 55654
  | 7 => 33278
  | _ => fallback

@[reducible] def lookup_3_4_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56829
  | 5 => 44483
  | 6 => 6885
  | _ => fallback

@[reducible] def lookup_3_4_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55873
  | 4 => 21525
  | 5 => 2276
  | _ => fallback

@[reducible] def lookup_3_4_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 47927
  | 3 => 15676
  | _ => fallback

@[reducible] def lookup_3_4_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 47493
  | _ => fallback

@[reducible] def lookup_3_4_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55349
  | 5 => 20056
  | 6 => 3930
  | _ => fallback

@[reducible] def lookup_3_4_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45617
  | 4 => 3223
  | _ => fallback

@[reducible] def lookup_3_4_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 25403
  | 3 => 2679
  | _ => fallback

@[reducible] def lookup_3_4_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44026
  | 5 => 13159
  | _ => fallback

@[reducible] def lookup_3_4_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 55879
  | 3 => 21515
  | 4 => 2269
  | _ => fallback

@[reducible] def lookup_3_4_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 48445
  | 2 => 7742
  | _ => fallback

@[reducible] def lookup_3_4_5_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31201
  | _ => fallback

@[reducible] def lookup_3_4_5_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 48460
  | 3 => 14386
  | _ => fallback

@[reducible] def lookup_3_4_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 34774
  | 2 => 4526
  | _ => fallback

@[reducible] def lookup_3_4_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 48416
  | 7 => 15054
  | _ => fallback

@[reducible] def lookup_3_4_6_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 33377
  | _ => fallback

@[reducible] def lookup_3_4_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 47009
  | _ => fallback

@[reducible] def lookup_3_4_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55872
  | 6 => 25398
  | _ => fallback

@[reducible] def lookup_3_4_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46311
  | 5 => 7768
  | _ => fallback

@[reducible] def lookup_3_4_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34849
  | 4 => 4552
  | _ => fallback

@[reducible] def lookup_3_4_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45187
  | 6 => 14396
  | _ => fallback

@[reducible] def lookup_3_4_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56065
  | 4 => 22999
  | 5 => 2671
  | _ => fallback

@[reducible] def lookup_3_4_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 49324
  | 3 => 8662
  | _ => fallback

@[reducible] def lookup_3_4_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54905
  | 5 => 31995
  | _ => fallback

@[reducible] def lookup_3_4_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46286
  | 4 => 7808
  | _ => fallback

@[reducible] def lookup_3_4_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 26928
  | 3 => 3111
  | _ => fallback

@[reducible] def lookup_3_4_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 16365
  | _ => fallback

@[reducible] def lookup_3_4_6_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33417
  | _ => fallback

@[reducible] def lookup_3_4_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 48010
  | 2 => 15686
  | _ => fallback

@[reducible] def lookup_3_4_7_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 47926
  | _ => fallback

@[reducible] def lookup_3_4_7_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34800
  | _ => fallback

@[reducible] def lookup_3_4_7_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20147
  | _ => fallback

@[reducible] def lookup_3_4_7_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 32729
  | _ => fallback

@[reducible] def lookup_3_4_7_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49367
  | 5 => 15675
  | _ => fallback

@[reducible] def lookup_3_4_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36249
  | 4 => 5180
  | _ => fallback

@[reducible] def lookup_3_4_7_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34840
  | _ => fallback

@[reducible] def lookup_3_4_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 48871
  | 3 => 17012
  | _ => fallback

@[reducible] def lookup_3_4_7_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 34239
  | _ => fallback

@[reducible] def lookup_3_5_1_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46914
  | _ => fallback

@[reducible] def lookup_3_5_1_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31107
  | _ => fallback

@[reducible] def lookup_3_5_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 54166
  | 7 => 30778
  | _ => fallback

@[reducible] def lookup_3_5_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47465
  | 6 => 13809
  | _ => fallback

@[reducible] def lookup_3_5_2_4_8 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32599
  | _ => fallback

@[reducible] def lookup_3_5_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 47484
  | _ => fallback

@[reducible] def lookup_3_5_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55640
  | 5 => 23896
  | _ => fallback

@[reducible] def lookup_3_5_2_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48434
  | 4 => 14379
  | _ => fallback

@[reducible] def lookup_3_5_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54159
  | 6 => 31069
  | _ => fallback

@[reducible] def lookup_3_5_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44012
  | 5 => 13101
  | _ => fallback

@[reducible] def lookup_3_5_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 54576
  | 3 => 25410
  | 4 => 4351
  | _ => fallback

@[reducible] def lookup_3_5_2_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 15073
  | _ => fallback

@[reducible] def lookup_3_5_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54552
  | 4 => 30492
  | _ => fallback

@[reducible] def lookup_3_5_2_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 48452
  | 3 => 14323
  | _ => fallback

@[reducible] def lookup_3_5_2_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 32303
  | _ => fallback

@[reducible] def lookup_3_5_2_8_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 32598
  | _ => fallback

@[reducible] def lookup_3_5_3_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 47920
  | _ => fallback

@[reducible] def lookup_3_5_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 48447
  | _ => fallback

@[reducible] def lookup_3_5_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55866
  | 6 => 25405
  | _ => fallback

@[reducible] def lookup_3_5_3_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49343
  | 5 => 15668
  | _ => fallback

@[reducible] def lookup_3_5_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 55880
  | 7 => 34762
  | _ => fallback

@[reducible] def lookup_3_5_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56846
  | 5 => 45619
  | 6 => 7730
  | _ => fallback

@[reducible] def lookup_3_5_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56059
  | 4 => 23009
  | 5 => 2681
  | _ => fallback

@[reducible] def lookup_3_5_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 48865
  | 3 => 17004
  | _ => fallback

@[reducible] def lookup_3_5_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 48453
  | _ => fallback

@[reducible] def lookup_3_5_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55614
  | 5 => 21507
  | 6 => 4514
  | _ => fallback

@[reducible] def lookup_3_5_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46692
  | 4 => 3741
  | _ => fallback

@[reducible] def lookup_3_5_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 26935
  | 3 => 3135
  | _ => fallback

@[reducible] def lookup_3_5_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45173
  | 5 => 14332
  | _ => fallback

@[reducible] def lookup_3_5_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 56071
  | 3 => 22991
  | 4 => 2674
  | _ => fallback

@[reducible] def lookup_3_5_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 49353
  | 2 => 8650
  | _ => fallback

@[reducible] def lookup_3_5_3_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32637
  | _ => fallback

@[reducible] def lookup_3_5_3_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 49359
  | 3 => 15606
  | _ => fallback

@[reducible] def lookup_3_5_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 36237
  | 2 => 5168
  | _ => fallback

@[reducible] def lookup_3_5_4_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 32638
  | _ => fallback

@[reducible] def lookup_3_5_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 54570
  | 8 => 32600
  | _ => fallback

@[reducible] def lookup_3_5_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 45174
  | 7 => 14333
  | _ => fallback

@[reducible] def lookup_3_5_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54942
  | 5 => 26942
  | 6 => 4986
  | _ => fallback

@[reducible] def lookup_3_5_4_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 16386
  | _ => fallback

@[reducible] def lookup_3_5_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 49354
  | _ => fallback

@[reducible] def lookup_3_5_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55841
  | 6 => 22979
  | 7 => 5152
  | _ => fallback

@[reducible] def lookup_3_5_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47705
  | 5 => 4313
  | _ => fallback

@[reducible] def lookup_3_5_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28474
  | 4 => 3646
  | _ => fallback

@[reducible] def lookup_3_5_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 54577
  | 7 => 32304
  | _ => fallback

@[reducible] def lookup_3_5_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56857
  | 5 => 46693
  | 6 => 8634
  | _ => fallback

@[reducible] def lookup_3_5_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56035
  | 4 => 9554
  | 5 => 562
  | _ => fallback

@[reducible] def lookup_3_5_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 46274
  | 3 => 4944
  | 4 => 237
  | _ => fallback

@[reducible] def lookup_3_5_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 34150
  | 2 => 5678
  | _ => fallback

@[reducible] def lookup_3_5_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55865
  | 5 => 25411
  | _ => fallback

@[reducible] def lookup_3_5_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47704
  | 4 => 4311
  | _ => fallback

@[reducible] def lookup_3_5_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 54935
  | 2 => 24485
  | 3 => 698
  | _ => fallback

@[reducible] def lookup_3_5_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 15617
  | _ => fallback

@[reducible] def lookup_3_5_4_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47919
  | _ => fallback

@[reducible] def lookup_3_5_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 54941
  | 3 => 26941
  | 4 => 4985
  | _ => fallback

@[reducible] def lookup_3_5_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 50197
  | 2 => 9611
  | _ => fallback

@[reducible] def lookup_3_5_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 0 => 34113
  | 1 => 5866
  | _ => fallback

@[reducible] def lookup_3_5_4_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 33812
  | _ => fallback

@[reducible] def lookup_3_5_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 54919
  | 7 => 32023
  | _ => fallback

@[reducible] def lookup_3_5_5_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49360
  | 6 => 15607
  | _ => fallback

@[reducible] def lookup_3_5_5_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33813
  | _ => fallback

@[reducible] def lookup_3_5_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 46273
  | 7 => 15616
  | _ => fallback

@[reducible] def lookup_3_5_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56232
  | 5 => 24497
  | 6 => 3129
  | _ => fallback

@[reducible] def lookup_3_5_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50198
  | 4 => 9627
  | _ => fallback

@[reducible] def lookup_3_5_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56058
  | 6 => 26936
  | _ => fallback

@[reducible] def lookup_3_5_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48655
  | 5 => 4942
  | _ => fallback

@[reducible] def lookup_3_5_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 55242
  | 3 => 26006
  | 4 => 861
  | _ => fallback

@[reducible] def lookup_3_5_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 16938
  | _ => fallback

@[reducible] def lookup_3_5_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48435
  | 6 => 15074
  | _ => fallback

@[reducible] def lookup_3_5_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56220
  | 4 => 24513
  | 5 => 3136
  | _ => fallback

@[reducible] def lookup_3_5_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 47312
  | 3 => 5626
  | 4 => 308
  | _ => fallback

@[reducible] def lookup_3_5_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 33536
  | 2 => 3640
  | _ => fallback

@[reducible] def lookup_3_5_5_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49342
  | 4 => 15667
  | _ => fallback

@[reducible] def lookup_3_5_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 28473
  | 3 => 3645
  | _ => fallback

@[reducible] def lookup_3_5_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 16948
  | _ => fallback

@[reducible] def lookup_3_5_5_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 16385
  | _ => fallback

@[reducible] def lookup_3_5_6_0_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 34111
  | _ => fallback

@[reducible] def lookup_3_5_6_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 34149
  | _ => fallback

@[reducible] def lookup_3_5_6_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50204
  | 6 => 16937
  | _ => fallback

@[reducible] def lookup_3_5_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37676
  | 5 => 5882
  | _ => fallback

@[reducible] def lookup_3_5_6_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 48864
  | _ => fallback

@[reducible] def lookup_3_5_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55262
  | 5 => 28480
  | 6 => 5677
  | _ => fallback

@[reducible] def lookup_3_5_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50977
  | 4 => 10651
  | _ => fallback

@[reducible] def lookup_3_5_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 35602
  | 3 => 6644
  | _ => fallback

@[reducible] def lookup_3_5_6_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50187
  | 5 => 17003
  | _ => fallback

@[reducible] def lookup_3_5_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30013
  | 4 => 4211
  | _ => fallback

@[reducible] def lookup_3_5_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 18315
  | _ => fallback

@[reducible] def lookup_3_5_6_4_0 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34112
  | _ => fallback

@[reducible] def lookup_3_5_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 49744
  | 3 => 18384
  | _ => fallback

@[reducible] def lookup_3_5_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 35638
  | 2 => 6434
  | _ => fallback

@[reducible] def lookup_3_5_7_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35301
  | _ => fallback

@[reducible] def lookup_3_5_7_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 17746
  | _ => fallback

@[reducible] def lookup_3_6_1_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 32263
  | _ => fallback

@[reducible] def lookup_3_6_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48423
  | 6 => 15061
  | _ => fallback

@[reducible] def lookup_3_6_1_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33426
  | _ => fallback

@[reducible] def lookup_3_6_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54917
  | 5 => 32016
  | _ => fallback

@[reducible] def lookup_3_6_1_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49331
  | 4 => 15599
  | _ => fallback

@[reducible] def lookup_3_6_1_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 33771
  | _ => fallback

@[reducible] def lookup_3_6_1_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45043
  | _ => fallback

@[reducible] def lookup_3_6_1_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33466
  | _ => fallback

@[reducible] def lookup_3_6_1_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 16372
  | _ => fallback

@[reducible] def lookup_3_6_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 49326
  | 7 => 16367
  | _ => fallback

@[reducible] def lookup_3_6_2_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34877
  | _ => fallback

@[reducible] def lookup_3_6_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 48011
  | _ => fallback

@[reducible] def lookup_3_6_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56066
  | 6 => 26930
  | _ => fallback

@[reducible] def lookup_3_6_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47348
  | 5 => 8690
  | _ => fallback

@[reducible] def lookup_3_6_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36324
  | 4 => 5209
  | _ => fallback

@[reducible] def lookup_3_6_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46287
  | 6 => 15687
  | _ => fallback

@[reducible] def lookup_3_6_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56226
  | 4 => 24505
  | 5 => 3127
  | _ => fallback

@[reducible] def lookup_3_6_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 50170
  | 3 => 9640
  | _ => fallback

@[reducible] def lookup_3_6_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55231
  | 5 => 33514
  | _ => fallback

@[reducible] def lookup_3_6_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47324
  | 4 => 8730
  | _ => fallback

@[reducible] def lookup_3_6_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 28467
  | 3 => 3620
  | _ => fallback

@[reducible] def lookup_3_6_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 17726
  | _ => fallback

@[reducible] def lookup_3_6_2_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34917
  | _ => fallback

@[reducible] def lookup_3_6_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 48950
  | 2 => 17024
  | _ => fallback

@[reducible] def lookup_3_6_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 55240
  | 7 => 33531
  | _ => fallback

@[reducible] def lookup_3_6_3_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50177
  | 6 => 16930
  | _ => fallback

@[reducible] def lookup_3_6_3_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35259
  | _ => fallback

@[reducible] def lookup_3_6_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 47313
  | 7 => 16949
  | _ => fallback

@[reducible] def lookup_3_6_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56364
  | 5 => 26018
  | 6 => 3638
  | _ => fallback

@[reducible] def lookup_3_6_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50951
  | 4 => 10668
  | _ => fallback

@[reducible] def lookup_3_6_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56221
  | 6 => 28468
  | _ => fallback

@[reducible] def lookup_3_6_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49542
  | 5 => 5629
  | _ => fallback

@[reducible] def lookup_3_6_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 55521
  | 3 => 27541
  | 4 => 1054
  | _ => fallback

@[reducible] def lookup_3_6_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 18307
  | _ => fallback

@[reducible] def lookup_3_6_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49332
  | 6 => 16373
  | _ => fallback

@[reducible] def lookup_3_6_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56358
  | 4 => 26026
  | 5 => 3636
  | _ => fallback

@[reducible] def lookup_3_6_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 48287
  | 3 => 6377
  | 4 => 396
  | _ => fallback

@[reducible] def lookup_3_6_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 35024
  | 2 => 4204
  | _ => fallback

@[reducible] def lookup_3_6_3_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50176
  | 4 => 16929
  | _ => fallback

@[reducible] def lookup_3_6_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 30006
  | 3 => 4182
  | _ => fallback

@[reducible] def lookup_3_6_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 18327
  | _ => fallback

@[reducible] def lookup_3_6_3_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 17732
  | _ => fallback

@[reducible] def lookup_3_6_4_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 46155
  | _ => fallback

@[reducible] def lookup_3_6_4_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 34964
  | _ => fallback

@[reducible] def lookup_3_6_4_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 17733
  | _ => fallback

@[reducible] def lookup_3_6_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 55513
  | 7 => 35011
  | _ => fallback

@[reducible] def lookup_3_6_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48299
  | 6 => 9710
  | _ => fallback

@[reducible] def lookup_3_6_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30007
  | 5 => 4184
  | _ => fallback

@[reducible] def lookup_3_6_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 19130
  | _ => fallback

@[reducible] def lookup_3_6_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 50171
  | 7 => 17727
  | _ => fallback

@[reducible] def lookup_3_6_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56472
  | 5 => 27553
  | 6 => 4202
  | _ => fallback

@[reducible] def lookup_3_6_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49202
  | 4 => 7190
  | 5 => 503
  | _ => fallback

@[reducible] def lookup_3_6_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 36437
  | 3 => 4804
  | _ => fallback

@[reducible] def lookup_3_6_4_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 33772
  | _ => fallback

@[reducible] def lookup_3_6_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48321
  | 5 => 9669
  | _ => fallback

@[reducible] def lookup_3_6_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 55757
  | 3 => 29077
  | 4 => 1279
  | _ => fallback

@[reducible] def lookup_3_6_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 47204
  | 2 => 10750
  | 3 => 624
  | _ => fallback

@[reducible] def lookup_3_6_4_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34923
  | _ => fallback

@[reducible] def lookup_3_6_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 50950
  | 3 => 10681
  | _ => fallback

@[reducible] def lookup_3_6_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 36480
  | 2 => 4823
  | _ => fallback

@[reducible] def lookup_3_6_4_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 35258
  | _ => fallback

@[reducible] def lookup_3_6_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 19129
  | _ => fallback

@[reducible] def lookup_3_6_5_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 36394
  | _ => fallback

@[reducible] def lookup_3_6_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49825
  | 5 => 18406
  | _ => fallback

@[reducible] def lookup_3_6_5_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50957
  | 6 => 18306
  | _ => fallback

@[reducible] def lookup_3_6_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31535
  | 5 => 4802
  | _ => fallback

@[reducible] def lookup_3_6_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 19748
  | _ => fallback

@[reducible] def lookup_3_6_5_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36353
  | _ => fallback

@[reducible] def lookup_3_6_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51669
  | 4 => 11770
  | _ => fallback

@[reducible] def lookup_3_6_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 37834
  | 3 => 5477
  | _ => fallback

@[reducible] def lookup_3_6_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37765
  | 4 => 5925
  | _ => fallback

@[reducible] def lookup_3_6_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 19726
  | _ => fallback

@[reducible] def lookup_3_6_6_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 19136
  | _ => fallback

@[reducible] def lookup_3_6_6_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36721
  | _ => fallback

@[reducible] def lookup_3_6_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 20575
  | _ => fallback

@[reducible] def lookup_3_7_0_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34110
  | _ => fallback

@[reducible] def lookup_3_7_1_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 48872
  | _ => fallback

@[reducible] def lookup_3_7_1_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36277
  | _ => fallback

@[reducible] def lookup_3_7_1_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 21605
  | _ => fallback

@[reducible] def lookup_3_7_1_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 34240
  | _ => fallback

@[reducible] def lookup_3_7_1_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50211
  | 5 => 17013
  | _ => fallback

@[reducible] def lookup_3_7_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37689
  | 4 => 5895
  | _ => fallback

@[reducible] def lookup_3_7_1_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36317
  | _ => fallback

@[reducible] def lookup_3_7_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 49750
  | 3 => 18394
  | _ => fallback

@[reducible] def lookup_3_7_1_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 35725
  | _ => fallback

@[reducible] def lookup_3_7_2_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 35601
  | _ => fallback

@[reducible] def lookup_3_7_2_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 35639
  | _ => fallback

@[reducible] def lookup_3_7_2_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50984
  | 6 => 18316
  | _ => fallback

@[reducible] def lookup_3_7_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 39082
  | 5 => 6661
  | _ => fallback

@[reducible] def lookup_3_7_2_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 49745
  | _ => fallback

@[reducible] def lookup_3_7_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55541
  | 5 => 30020
  | 6 => 6435
  | _ => fallback

@[reducible] def lookup_3_7_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51696
  | 4 => 11753
  | _ => fallback

@[reducible] def lookup_3_7_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 37063
  | 3 => 7486
  | _ => fallback

@[reducible] def lookup_3_7_2_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50968
  | 5 => 18385
  | _ => fallback

@[reducible] def lookup_3_7_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31542
  | 4 => 4833
  | _ => fallback

@[reducible] def lookup_3_7_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 19736
  | _ => fallback

@[reducible] def lookup_3_7_2_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35600
  | _ => fallback

@[reducible] def lookup_3_7_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 50560
  | 3 => 19810
  | _ => fallback

@[reducible] def lookup_3_7_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 37098
  | 2 => 7254
  | _ => fallback

@[reducible] def lookup_3_7_3_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 37759
  | _ => fallback

@[reducible] def lookup_3_7_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50566
  | 5 => 19822
  | _ => fallback

@[reducible] def lookup_3_7_3_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51676
  | 6 => 19727
  | _ => fallback

@[reducible] def lookup_3_7_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33050
  | 5 => 5481
  | _ => fallback

@[reducible] def lookup_3_7_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 21195
  | _ => fallback

@[reducible] def lookup_3_7_3_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37718
  | _ => fallback

@[reducible] def lookup_3_7_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52330
  | 4 => 12916
  | _ => fallback

@[reducible] def lookup_3_7_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 39164
  | 3 => 6221
  | _ => fallback

@[reducible] def lookup_3_7_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39095
  | 4 => 6674
  | _ => fallback

@[reducible] def lookup_3_7_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 21183
  | _ => fallback

@[reducible] def lookup_3_7_4_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37183
  | _ => fallback

@[reducible] def lookup_3_7_4_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 37062
  | _ => fallback

@[reducible] def lookup_3_7_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51311
  | 5 => 21272
  | _ => fallback

@[reducible] def lookup_3_7_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38522
  | 4 => 8139
  | _ => fallback

@[reducible] def lookup_3_7_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40438
  | 5 => 7503
  | _ => fallback

@[reducible] def lookup_3_7_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 22667
  | _ => fallback

@[reducible] def lookup_3_7_4_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23091
  | _ => fallback

@[reducible] def lookup_3_7_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 38488
  | 3 => 8392
  | _ => fallback

@[reducible] def lookup_3_8_1_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36765
  | _ => fallback

@[reducible] def lookup_3_8_1_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 19151
  | _ => fallback

@[reducible] def lookup_3_8_2_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 20582
  | _ => fallback

@[reducible] def lookup_3_8_2_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38149
  | _ => fallback

@[reducible] def lookup_3_8_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 22050
  | _ => fallback

@[reducible] def lookup_4_1_6_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46907
  | _ => fallback

@[reducible] def lookup_4_1_6_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31034
  | _ => fallback

@[reducible] def lookup_4_1_7_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 32469
  | _ => fallback

@[reducible] def lookup_4_1_7_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47905
  | _ => fallback

@[reducible] def lookup_4_1_7_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33853
  | _ => fallback

@[reducible] def lookup_4_2_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 46720
  | _ => fallback

@[reducible] def lookup_4_2_4_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 29507
  | _ => fallback

@[reducible] def lookup_4_2_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53701
  | 6 => 29456
  | _ => fallback

@[reducible] def lookup_4_2_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46437
  | 5 => 12613
  | _ => fallback

@[reducible] def lookup_4_2_4_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31046
  | _ => fallback

@[reducible] def lookup_4_2_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41480
  | _ => fallback

@[reducible] def lookup_4_2_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54156
  | 4 => 29051
  | _ => fallback

@[reducible] def lookup_4_2_4_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 47729
  | 3 => 13822
  | _ => fallback

@[reducible] def lookup_4_2_4_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42744
  | _ => fallback

@[reducible] def lookup_4_2_4_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 30995
  | _ => fallback

@[reducible] def lookup_4_2_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 54164
  | 7 => 30903
  | _ => fallback

@[reducible] def lookup_4_2_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47469
  | 6 => 13816
  | _ => fallback

@[reducible] def lookup_4_2_5_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32575
  | _ => fallback

@[reducible] def lookup_4_2_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 47487
  | _ => fallback

@[reducible] def lookup_4_2_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55633
  | 5 => 23903
  | _ => fallback

@[reducible] def lookup_4_2_5_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48438
  | 4 => 14375
  | _ => fallback

@[reducible] def lookup_4_2_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54162
  | 6 => 30996
  | _ => fallback

@[reducible] def lookup_4_2_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44005
  | 5 => 13069
  | _ => fallback

@[reducible] def lookup_4_2_5_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 54574
  | 3 => 25418
  | 4 => 4350
  | _ => fallback

@[reducible] def lookup_4_2_5_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 15081
  | _ => fallback

@[reducible] def lookup_4_2_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54566
  | 4 => 30580
  | _ => fallback

@[reducible] def lookup_4_2_5_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 48456
  | 3 => 14289
  | _ => fallback

@[reducible] def lookup_4_2_5_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 32430
  | _ => fallback

@[reducible] def lookup_4_2_5_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 32523
  | _ => fallback

@[reducible] def lookup_4_2_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 42752
  | _ => fallback

@[reducible] def lookup_4_2_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54568
  | 6 => 30588
  | _ => fallback

@[reducible] def lookup_4_2_6_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48678
  | 5 => 15088
  | _ => fallback

@[reducible] def lookup_4_2_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 54573
  | 7 => 32431
  | _ => fallback

@[reducible] def lookup_4_2_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45159
  | 6 => 14264
  | _ => fallback

@[reducible] def lookup_4_2_6_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54933
  | 4 => 26950
  | 5 => 4983
  | _ => fallback

@[reducible] def lookup_4_2_6_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 16394
  | _ => fallback

@[reducible] def lookup_4_2_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 47730
  | _ => fallback

@[reducible] def lookup_4_2_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55851
  | 5 => 25419
  | _ => fallback

@[reducible] def lookup_4_2_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46252
  | 4 => 9568
  | _ => fallback

@[reducible] def lookup_4_2_6_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 32110
  | 3 => 5673
  | _ => fallback

@[reducible] def lookup_4_2_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47470
  | 5 => 13823
  | _ => fallback

@[reducible] def lookup_4_2_6_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 54937
  | 3 => 26949
  | 4 => 4981
  | _ => fallback

@[reducible] def lookup_4_2_6_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 43971
  | 2 => 15533
  | _ => fallback

@[reducible] def lookup_4_2_6_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 48677
  | 3 => 15087
  | _ => fallback

@[reducible] def lookup_4_2_6_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 33941
  | _ => fallback

@[reducible] def lookup_4_2_7_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 43964
  | _ => fallback

@[reducible] def lookup_4_2_7_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 32524
  | _ => fallback

@[reducible] def lookup_4_2_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54932
  | 6 => 32104
  | _ => fallback

@[reducible] def lookup_4_2_7_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49363
  | 5 => 15563
  | _ => fallback

@[reducible] def lookup_4_2_7_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33942
  | _ => fallback

@[reducible] def lookup_4_2_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48439
  | 6 => 15082
  | _ => fallback

@[reducible] def lookup_4_2_7_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55252
  | 4 => 28487
  | 5 => 5671
  | _ => fallback

@[reducible] def lookup_4_2_7_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 45127
  | 3 => 16850
  | _ => fallback

@[reducible] def lookup_4_2_7_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 31047
  | _ => fallback

@[reducible] def lookup_4_2_7_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49346
  | 4 => 15658
  | _ => fallback

@[reducible] def lookup_4_2_7_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 33612
  | 3 => 6422
  | _ => fallback

@[reducible] def lookup_4_2_7_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 32574
  | _ => fallback

@[reducible] def lookup_4_2_7_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 16393
  | _ => fallback

@[reducible] def lookup_4_2_8_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34036
  | _ => fallback

@[reducible] def lookup_4_2_8_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49563
  | 5 => 16400
  | _ => fallback

@[reducible] def lookup_4_2_8_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 35432
  | _ => fallback

@[reducible] def lookup_4_2_8_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34087
  | _ => fallback

@[reducible] def lookup_4_2_8_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 17754
  | _ => fallback

@[reducible] def lookup_4_3_2_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47912
  | _ => fallback

@[reducible] def lookup_4_3_2_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32563
  | _ => fallback

@[reducible] def lookup_4_3_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 54575
  | 7 => 32305
  | _ => fallback

@[reducible] def lookup_4_3_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48436
  | 6 => 15075
  | _ => fallback

@[reducible] def lookup_4_3_3_4_8 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34089
  | _ => fallback

@[reducible] def lookup_4_3_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 48454
  | _ => fallback

@[reducible] def lookup_4_3_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55858
  | 5 => 25412
  | _ => fallback

@[reducible] def lookup_4_3_3_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49344
  | 4 => 15662
  | _ => fallback

@[reducible] def lookup_4_3_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54571
  | 6 => 32525
  | _ => fallback

@[reducible] def lookup_4_3_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45166
  | 5 => 14297
  | _ => fallback

@[reducible] def lookup_4_3_3_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 54939
  | 3 => 26943
  | 4 => 4984
  | _ => fallback

@[reducible] def lookup_4_3_3_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 16387
  | _ => fallback

@[reducible] def lookup_4_3_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54920
  | 4 => 32024
  | _ => fallback

@[reducible] def lookup_4_3_3_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 49361
  | 3 => 15569
  | _ => fallback

@[reducible] def lookup_4_3_3_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 33814
  | _ => fallback

@[reducible] def lookup_4_3_3_8_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 34037
  | _ => fallback

@[reducible] def lookup_4_3_4_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 48858
  | _ => fallback

@[reducible] def lookup_4_3_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 49355
  | _ => fallback

@[reducible] def lookup_4_3_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56052
  | 6 => 26937
  | _ => fallback

@[reducible] def lookup_4_3_4_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50189
  | 5 => 16998
  | _ => fallback

@[reducible] def lookup_4_3_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 56072
  | 7 => 36233
  | _ => fallback

@[reducible] def lookup_4_3_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56858
  | 5 => 46694
  | 6 => 8646
  | _ => fallback

@[reducible] def lookup_4_3_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56214
  | 4 => 24514
  | 5 => 3137
  | _ => fallback

@[reducible] def lookup_4_3_4_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 49738
  | 3 => 18379
  | _ => fallback

@[reducible] def lookup_4_3_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 49362
  | _ => fallback

@[reducible] def lookup_4_3_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55842
  | 5 => 22987
  | 6 => 5164
  | _ => fallback

@[reducible] def lookup_4_3_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47706
  | 4 => 4314
  | _ => fallback

@[reducible] def lookup_4_3_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 28475
  | 3 => 3647
  | _ => fallback

@[reducible] def lookup_4_3_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46266
  | 5 => 15578
  | _ => fallback

@[reducible] def lookup_4_3_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 56233
  | 3 => 24493
  | 4 => 3130
  | _ => fallback

@[reducible] def lookup_4_3_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 50199
  | 2 => 9623
  | _ => fallback

@[reducible] def lookup_4_3_4_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34076
  | _ => fallback

@[reducible] def lookup_4_3_4_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 50205
  | 3 => 16896
  | _ => fallback

@[reducible] def lookup_4_3_4_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 37672
  | 2 => 5878
  | _ => fallback

@[reducible] def lookup_4_3_5_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 34077
  | _ => fallback

@[reducible] def lookup_4_3_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 54936
  | 8 => 34039
  | _ => fallback

@[reducible] def lookup_4_3_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 46267
  | 7 => 15579
  | _ => fallback

@[reducible] def lookup_4_3_5_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55261
  | 5 => 28482
  | 6 => 5676
  | _ => fallback

@[reducible] def lookup_4_3_5_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 17748
  | _ => fallback

@[reducible] def lookup_4_3_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 50200
  | _ => fallback

@[reducible] def lookup_4_3_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56036
  | 6 => 24481
  | 7 => 5862
  | _ => fallback

@[reducible] def lookup_4_3_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48657
  | 5 => 4945
  | _ => fallback

@[reducible] def lookup_4_3_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30015
  | 4 => 4213
  | _ => fallback

@[reducible] def lookup_4_3_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 54940
  | 7 => 33815
  | _ => fallback

@[reducible] def lookup_4_3_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56866
  | 5 => 47707
  | 6 => 9607
  | _ => fallback

@[reducible] def lookup_4_3_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56199
  | 4 => 10589
  | 5 => 705
  | _ => fallback

@[reducible] def lookup_4_3_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 47306
  | 3 => 5632
  | 4 => 313
  | _ => fallback

@[reducible] def lookup_4_3_5_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 35568
  | 2 => 6433
  | _ => fallback

@[reducible] def lookup_4_3_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56051
  | 5 => 26944
  | _ => fallback

@[reducible] def lookup_4_3_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48656
  | 4 => 4943
  | _ => fallback

@[reducible] def lookup_4_3_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 55256
  | 2 => 26002
  | 3 => 866
  | _ => fallback

@[reducible] def lookup_4_3_5_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 16907
  | _ => fallback

@[reducible] def lookup_4_3_5_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48857
  | _ => fallback

@[reducible] def lookup_4_3_5_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 55260
  | 3 => 28481
  | 4 => 5675
  | _ => fallback

@[reducible] def lookup_4_3_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 50978
  | 2 => 10647
  | _ => fallback

@[reducible] def lookup_4_3_5_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 0 => 35531
  | 1 => 6640
  | _ => fallback

@[reducible] def lookup_4_3_5_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 35302
  | _ => fallback

@[reducible] def lookup_4_3_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 55243
  | 7 => 33538
  | _ => fallback

@[reducible] def lookup_4_3_6_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50206
  | 6 => 16897
  | _ => fallback

@[reducible] def lookup_4_3_6_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35303
  | _ => fallback

@[reducible] def lookup_4_3_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 47305
  | 7 => 16906
  | _ => fallback

@[reducible] def lookup_4_3_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56370
  | 5 => 26014
  | 6 => 3641
  | _ => fallback

@[reducible] def lookup_4_3_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50979
  | 4 => 10664
  | _ => fallback

@[reducible] def lookup_4_3_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56213
  | 6 => 28476
  | _ => fallback

@[reducible] def lookup_4_3_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49543
  | 5 => 5630
  | _ => fallback

@[reducible] def lookup_4_3_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 55523
  | 3 => 27537
  | 4 => 1057
  | _ => fallback

@[reducible] def lookup_4_3_6_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 18271
  | _ => fallback

@[reducible] def lookup_4_3_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49345
  | 6 => 16388
  | _ => fallback

@[reducible] def lookup_4_3_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56352
  | 4 => 26035
  | 5 => 3648
  | _ => fallback

@[reducible] def lookup_4_3_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 48281
  | 3 => 6378
  | 4 => 399
  | _ => fallback

@[reducible] def lookup_4_3_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 35030
  | 2 => 4206
  | _ => fallback

@[reducible] def lookup_4_3_6_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50188
  | 4 => 16997
  | _ => fallback

@[reducible] def lookup_4_3_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 30014
  | 3 => 4212
  | _ => fallback

@[reducible] def lookup_4_3_6_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 18281
  | _ => fallback

@[reducible] def lookup_4_3_6_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 17747
  | _ => fallback

@[reducible] def lookup_4_3_7_0_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 35529
  | _ => fallback

@[reducible] def lookup_4_3_7_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 35567
  | _ => fallback

@[reducible] def lookup_4_3_7_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50985
  | 6 => 18270
  | _ => fallback

@[reducible] def lookup_4_3_7_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 39078
  | 5 => 6657
  | _ => fallback

@[reducible] def lookup_4_3_7_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 49737
  | _ => fallback

@[reducible] def lookup_4_3_7_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55540
  | 5 => 30021
  | 6 => 6432
  | _ => fallback

@[reducible] def lookup_4_3_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51697
  | 4 => 11749
  | _ => fallback

@[reducible] def lookup_4_3_7_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 36994
  | 3 => 7482
  | _ => fallback

@[reducible] def lookup_4_3_7_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50969
  | 5 => 18378
  | _ => fallback

@[reducible] def lookup_4_3_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31543
  | 4 => 4834
  | _ => fallback

@[reducible] def lookup_4_3_7_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 19687
  | _ => fallback

@[reducible] def lookup_4_3_7_4_0 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35580
  | _ => fallback

@[reducible] def lookup_4_3_7_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 50554
  | 3 => 19803
  | _ => fallback

@[reducible] def lookup_4_3_7_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 37030
  | 2 => 7252
  | _ => fallback

@[reducible] def lookup_4_3_8_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36766
  | _ => fallback

@[reducible] def lookup_4_3_8_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 19152
  | _ => fallback

@[reducible] def lookup_4_4_1_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 33981
  | _ => fallback

@[reducible] def lookup_4_4_1_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48850
  | _ => fallback

@[reducible] def lookup_4_4_1_7_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 35342
  | _ => fallback

@[reducible] def lookup_4_4_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 43972
  | _ => fallback

@[reducible] def lookup_4_4_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54934
  | 6 => 32112
  | _ => fallback

@[reducible] def lookup_4_4_2_4_8 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49565
  | 5 => 16402
  | _ => fallback

@[reducible] def lookup_4_4_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 54938
  | 7 => 33943
  | _ => fallback

@[reducible] def lookup_4_4_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46259
  | 6 => 15541
  | _ => fallback

@[reducible] def lookup_4_4_2_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55254
  | 4 => 28489
  | 5 => 5674
  | _ => fallback

@[reducible] def lookup_4_4_2_5_8 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 17756
  | _ => fallback

@[reducible] def lookup_4_4_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 48679
  | _ => fallback

@[reducible] def lookup_4_4_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56044
  | 5 => 26951
  | _ => fallback

@[reducible] def lookup_4_4_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47291
  | 4 => 10603
  | _ => fallback

@[reducible] def lookup_4_4_2_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 33620
  | 3 => 6429
  | _ => fallback

@[reducible] def lookup_4_4_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48440
  | 5 => 15089
  | _ => fallback

@[reducible] def lookup_4_4_2_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 55258
  | 3 => 28488
  | 4 => 5672
  | _ => fallback

@[reducible] def lookup_4_4_2_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 45134
  | 2 => 16856
  | _ => fallback

@[reducible] def lookup_4_4_2_8_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 49564
  | 3 => 16401
  | _ => fallback

@[reducible] def lookup_4_4_2_8_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 35433
  | _ => fallback

@[reducible] def lookup_4_4_3_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 35473
  | _ => fallback

@[reducible] def lookup_4_4_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 55257
  | 8 => 35435
  | _ => fallback

@[reducible] def lookup_4_4_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 47299
  | 7 => 16866
  | _ => fallback

@[reducible] def lookup_4_4_3_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55535
  | 5 => 30023
  | 6 => 6431
  | _ => fallback

@[reducible] def lookup_4_4_3_3_8 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 19154
  | _ => fallback

@[reducible] def lookup_4_4_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 50980
  | _ => fallback

@[reducible] def lookup_4_4_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56200
  | 6 => 25998
  | 7 => 6636
  | _ => fallback

@[reducible] def lookup_4_4_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49545
  | 5 => 5633
  | _ => fallback

@[reducible] def lookup_4_4_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31545
  | 4 => 4836
  | _ => fallback

@[reducible] def lookup_4_4_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 55259
  | 7 => 35304
  | _ => fallback

@[reducible] def lookup_4_4_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56872
  | 5 => 48658
  | 6 => 10643
  | _ => fallback

@[reducible] def lookup_4_4_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56339
  | 4 => 11686
  | 5 => 874
  | _ => fallback

@[reducible] def lookup_4_4_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 48275
  | 3 => 6384
  | 4 => 405
  | _ => fallback

@[reducible] def lookup_4_4_3_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 36937
  | 2 => 7251
  | _ => fallback

@[reducible] def lookup_4_4_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56206
  | 5 => 28483
  | _ => fallback

@[reducible] def lookup_4_4_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49544
  | 4 => 5631
  | _ => fallback

@[reducible] def lookup_4_4_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 55536
  | 2 => 27533
  | 3 => 1063
  | _ => fallback

@[reducible] def lookup_4_4_3_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 18236
  | _ => fallback

@[reducible] def lookup_4_4_3_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49730
  | _ => fallback

@[reducible] def lookup_4_4_3_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 55538
  | 3 => 30022
  | 4 => 6427
  | _ => fallback

@[reducible] def lookup_4_4_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 51698
  | 2 => 11745
  | _ => fallback

@[reducible] def lookup_4_4_3_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 0 => 36900
  | 1 => 7478
  | _ => fallback

@[reducible] def lookup_4_4_3_8_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 36767
  | _ => fallback

@[reducible] def lookup_4_4_4_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 49731
  | _ => fallback

@[reducible] def lookup_4_4_4_1_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 36807
  | _ => fallback

@[reducible] def lookup_4_4_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 8 => 49566
  | _ => fallback

@[reducible] def lookup_4_4_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 56207
  | 7 => 28490
  | _ => fallback

@[reducible] def lookup_4_4_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48268
  | 6 => 11701
  | _ => fallback

@[reducible] def lookup_4_4_4_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35106
  | 5 => 7249
  | _ => fallback

@[reducible] def lookup_4_4_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 55537
  | 8 => 36769
  | _ => fallback

@[reducible] def lookup_4_4_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56876
  | 6 => 49546
  | 7 => 11741
  | _ => fallback

@[reducible] def lookup_4_4_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56457
  | 5 => 12847
  | 6 => 1073
  | _ => fallback

@[reducible] def lookup_4_4_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49184
  | 4 => 7202
  | 5 => 521
  | _ => fallback

@[reducible] def lookup_4_4_4_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 38235
  | 3 => 8134
  | _ => fallback

@[reducible] def lookup_4_4_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 45135
  | _ => fallback

@[reducible] def lookup_4_4_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56340
  | 6 => 27529
  | 7 => 7474
  | _ => fallback

@[reducible] def lookup_4_4_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56878
  | 4 => 45143
  | 5 => 423
  | 6 => 537
  | _ => fallback

@[reducible] def lookup_4_4_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 56346
  | 3 => 14061
  | 4 => 123
  | _ => fallback

@[reducible] def lookup_4_4_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 50548
  | 2 => 12861
  | 3 => 658
  | _ => fallback

@[reducible] def lookup_4_4_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47298
  | 6 => 16865
  | _ => fallback

@[reducible] def lookup_4_4_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56456
  | 4 => 12846
  | 5 => 1072
  | _ => fallback

@[reducible] def lookup_4_4_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 50372
  | 3 => 541
  | 4 => 85
  | _ => fallback

@[reducible] def lookup_4_4_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 30031
  | 2 => 1307
  | _ => fallback

@[reducible] def lookup_4_4_4_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 35472
  | _ => fallback

@[reducible] def lookup_4_4_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48267
  | 4 => 11700
  | _ => fallback

@[reducible] def lookup_4_4_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 55777
  | 2 => 29066
  | 3 => 1296
  | _ => fallback

@[reducible] def lookup_4_4_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 0 => 50390
  | 1 => 12905
  | 2 => 676
  | _ => fallback

@[reducible] def lookup_4_4_4_7_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36806
  | _ => fallback

@[reducible] def lookup_4_4_4_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 46237
  | 2 => 18225
  | _ => fallback

@[reducible] def lookup_4_4_4_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 0 => 38198
  | 1 => 8381
  | _ => fallback

@[reducible] def lookup_4_4_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 49348
  | 8 => 16403
  | _ => fallback

@[reducible] def lookup_4_4_5_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55539
  | 6 => 30029
  | 7 => 6428
  | _ => fallback

@[reducible] def lookup_4_4_5_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46238
  | 5 => 18226
  | _ => fallback

@[reducible] def lookup_4_4_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 56345
  | 7 => 30024
  | _ => fallback

@[reducible] def lookup_4_4_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50370
  | 6 => 6383
  | _ => fallback

@[reducible] def lookup_4_4_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55778
  | 4 => 29070
  | 5 => 1297
  | _ => fallback

@[reducible] def lookup_4_4_5_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 19639
  | _ => fallback

@[reducible] def lookup_4_4_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 48274
  | 7 => 18235
  | _ => fallback

@[reducible] def lookup_4_4_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56552
  | 5 => 14060
  | 6 => 1306
  | _ => fallback

@[reducible] def lookup_4_4_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51134
  | 4 => 680
  | 5 => 119
  | _ => fallback

@[reducible] def lookup_4_4_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 31560
  | 3 => 1568
  | _ => fallback

@[reducible] def lookup_4_4_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55255
  | 6 => 33621
  | _ => fallback

@[reducible] def lookup_4_4_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50371
  | 5 => 6385
  | _ => fallback

@[reducible] def lookup_4_4_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 56460
  | 3 => 15330
  | 4 => 167
  | _ => fallback

@[reducible] def lookup_4_4_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 50193
  | 2 => 7200
  | 3 => 158
  | _ => fallback

@[reducible] def lookup_4_4_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 7247
  | _ => fallback

@[reducible] def lookup_4_4_5_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55534
  | 4 => 30030
  | 5 => 6430
  | _ => fallback

@[reducible] def lookup_4_4_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 49190
  | 3 => 7201
  | 4 => 520
  | _ => fallback

@[reducible] def lookup_4_4_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 31554
  | 2 => 1578
  | _ => fallback

@[reducible] def lookup_4_4_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 0 => 17765
  | _ => fallback

@[reducible] def lookup_4_4_5_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 35105
  | 3 => 7248
  | _ => fallback

@[reducible] def lookup_4_4_5_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 19649
  | _ => fallback

@[reducible] def lookup_4_4_6_0_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 50388
  | 7 => 17763
  | _ => fallback

@[reducible] def lookup_4_4_6_0_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36898
  | _ => fallback

@[reducible] def lookup_4_4_6_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 50547
  | _ => fallback

@[reducible] def lookup_4_4_6_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55779
  | 6 => 31552
  | 7 => 7246
  | _ => fallback

@[reducible] def lookup_4_4_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52357
  | 5 => 12909
  | _ => fallback

@[reducible] def lookup_4_4_6_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38328
  | 4 => 8385
  | _ => fallback

@[reducible] def lookup_4_4_6_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 36936
  | _ => fallback

@[reducible] def lookup_4_4_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49183
  | 6 => 12860
  | _ => fallback

@[reducible] def lookup_4_4_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55984
  | 4 => 30602
  | 5 => 1567
  | _ => fallback

@[reducible] def lookup_4_4_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 51149
  | 3 => 14123
  | 4 => 840
  | _ => fallback

@[reducible] def lookup_4_4_6_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55776
  | 5 => 31553
  | 6 => 7250
  | _ => fallback

@[reducible] def lookup_4_4_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50036
  | 4 => 8082
  | 5 => 657
  | _ => fallback

@[reducible] def lookup_4_4_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 33069
  | 3 => 1877
  | _ => fallback

@[reducible] def lookup_4_4_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 19170
  | _ => fallback

@[reducible] def lookup_4_4_6_4_0 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50389
  | 5 => 17764
  | _ => fallback

@[reducible] def lookup_4_4_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33061
  | 4 => 5517
  | _ => fallback

@[reducible] def lookup_4_4_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 51299
  | 2 => 14074
  | 3 => 819
  | _ => fallback

@[reducible] def lookup_4_4_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 8131
  | _ => fallback

@[reducible] def lookup_4_4_6_5_0 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 19162
  | _ => fallback

@[reducible] def lookup_4_4_6_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 38364
  | 2 => 8135
  | _ => fallback

@[reducible] def lookup_4_4_7_0_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38196
  | _ => fallback

@[reducible] def lookup_4_4_7_1_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 38234
  | _ => fallback

@[reducible] def lookup_4_4_7_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47278
  | 5 => 19638
  | _ => fallback

@[reducible] def lookup_4_4_7_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39586
  | 4 => 9347
  | _ => fallback

@[reducible] def lookup_4_4_7_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36569
  | 5 => 8133
  | _ => fallback

@[reducible] def lookup_4_4_7_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 21088
  | _ => fallback

@[reducible] def lookup_4_4_7_3_0 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20601
  | _ => fallback

@[reducible] def lookup_4_4_7_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 39622
  | 3 => 9075
  | _ => fallback

@[reducible] def lookup_4_5_1_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 45128
  | _ => fallback

@[reducible] def lookup_4_5_1_4_8 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34038
  | _ => fallback

@[reducible] def lookup_4_5_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55253
  | 6 => 33614
  | _ => fallback

@[reducible] def lookup_4_5_1_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50207
  | 5 => 16889
  | _ => fallback

@[reducible] def lookup_4_5_1_5_8 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 35434
  | _ => fallback

@[reducible] def lookup_4_5_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49347
  | 6 => 16395
  | _ => fallback

@[reducible] def lookup_4_5_1_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55532
  | 4 => 30028
  | 5 => 6426
  | _ => fallback

@[reducible] def lookup_4_5_1_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 46231
  | 3 => 18218
  | _ => fallback

@[reducible] def lookup_4_5_1_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 32576
  | _ => fallback

@[reducible] def lookup_4_5_1_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50191
  | 4 => 16992
  | _ => fallback

@[reducible] def lookup_4_5_1_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 35100
  | 3 => 7240
  | _ => fallback

@[reducible] def lookup_4_5_1_8_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34088
  | _ => fallback

@[reducible] def lookup_4_5_1_8_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 17755
  | _ => fallback

@[reducible] def lookup_4_5_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 55524
  | 7 => 35032
  | _ => fallback

@[reducible] def lookup_4_5_2_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50986
  | 6 => 18263
  | _ => fallback

@[reducible] def lookup_4_5_2_3_8 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36768
  | _ => fallback

@[reducible] def lookup_4_5_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 48282
  | 7 => 18282
  | _ => fallback

@[reducible] def lookup_4_5_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56484
  | 5 => 27550
  | 6 => 4207
  | _ => fallback

@[reducible] def lookup_4_5_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51699
  | 4 => 11767
  | _ => fallback

@[reducible] def lookup_4_5_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56353
  | 6 => 30016
  | _ => fallback

@[reducible] def lookup_4_5_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50369
  | 5 => 6382
  | _ => fallback

@[reducible] def lookup_4_5_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 55766
  | 3 => 29074
  | 4 => 1289
  | _ => fallback

@[reducible] def lookup_4_5_2_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 19679
  | _ => fallback

@[reducible] def lookup_4_5_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50190
  | 6 => 17749
  | _ => fallback

@[reducible] def lookup_4_5_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56466
  | 4 => 27569
  | 5 => 4214
  | _ => fallback

@[reducible] def lookup_4_5_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 49196
  | 3 => 7194
  | 4 => 513
  | _ => fallback

@[reducible] def lookup_4_5_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 36500
  | 2 => 4828
  | _ => fallback

@[reducible] def lookup_4_5_2_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50970
  | 4 => 18372
  | _ => fallback

@[reducible] def lookup_4_5_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 31544
  | 3 => 4835
  | _ => fallback

@[reducible] def lookup_4_5_2_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 19699
  | _ => fallback

@[reducible] def lookup_4_5_2_8_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 19153
  | _ => fallback

@[reducible] def lookup_4_5_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 50192
  | 8 => 17757
  | _ => fallback

@[reducible] def lookup_4_5_3_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55775
  | 6 => 31559
  | 7 => 7245
  | _ => fallback

@[reducible] def lookup_4_5_3_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47274
  | 5 => 19631
  | _ => fallback

@[reducible] def lookup_4_5_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 56461
  | 7 => 31546
  | _ => fallback

@[reducible] def lookup_4_5_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51133
  | 6 => 7199
  | _ => fallback

@[reducible] def lookup_4_5_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55975
  | 4 => 30606
  | 5 => 1560
  | _ => fallback

@[reducible] def lookup_4_5_3_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 21080
  | _ => fallback

@[reducible] def lookup_4_5_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 49191
  | 7 => 19650
  | _ => fallback

@[reducible] def lookup_4_5_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56629
  | 5 => 15331
  | 6 => 1579
  | _ => fallback

@[reducible] def lookup_4_5_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51834
  | 4 => 844
  | 5 => 162
  | _ => fallback

@[reducible] def lookup_4_5_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 33075
  | 3 => 1869
  | _ => fallback

@[reducible] def lookup_4_5_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55533
  | 6 => 35101
  | _ => fallback

@[reducible] def lookup_4_5_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51132
  | 5 => 7198
  | _ => fallback

@[reducible] def lookup_4_5_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 56555
  | 3 => 16644
  | 4 => 221
  | _ => fallback

@[reducible] def lookup_4_5_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 50973
  | 2 => 8081
  | 3 => 211
  | _ => fallback

@[reducible] def lookup_4_5_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 8130
  | _ => fallback

@[reducible] def lookup_4_5_3_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55774
  | 4 => 31558
  | 5 => 7244
  | _ => fallback

@[reducible] def lookup_4_5_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 50042
  | 3 => 8074
  | 4 => 649
  | _ => fallback

@[reducible] def lookup_4_5_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 33062
  | 2 => 1889
  | _ => fallback

@[reducible] def lookup_4_5_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 0 => 19163
  | _ => fallback

@[reducible] def lookup_4_5_3_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 36564
  | 3 => 8123
  | _ => fallback

@[reducible] def lookup_4_5_3_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 21100
  | _ => fallback

@[reducible] def lookup_4_5_4_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 8 => 34090
  | _ => fallback

@[reducible] def lookup_4_5_4_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 50972
  | 7 => 18373
  | _ => fallback

@[reducible] def lookup_4_5_4_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36565
  | 6 => 8124
  | _ => fallback

@[reducible] def lookup_4_5_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 50971
  | 8 => 19155
  | _ => fallback

@[reducible] def lookup_4_5_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56561
  | 6 => 29107
  | 7 => 4837
  | _ => fallback

@[reducible] def lookup_4_5_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50048
  | 5 => 8075
  | 6 => 650
  | _ => fallback

@[reducible] def lookup_4_5_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37936
  | 4 => 5510
  | _ => fallback

@[reducible] def lookup_4_5_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 55767
  | 7 => 36501
  | _ => fallback

@[reducible] def lookup_4_5_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51833
  | 6 => 8080
  | _ => fallback

@[reducible] def lookup_4_5_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56631
  | 4 => 18006
  | 5 => 289
  | _ => fallback

@[reducible] def lookup_4_5_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 51692
  | 3 => 9015
  | 4 => 277
  | _ => fallback

@[reducible] def lookup_4_5_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 9065
  | _ => fallback

@[reducible] def lookup_4_5_4_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 46232
  | _ => fallback

@[reducible] def lookup_4_5_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56578
  | 5 => 29087
  | 6 => 4829
  | _ => fallback

@[reducible] def lookup_4_5_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52475
  | 4 => 1034
  | 5 => 214
  | _ => fallback

@[reducible] def lookup_4_5_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 30641
  | 3 => 372
  | _ => fallback

@[reducible] def lookup_4_5_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 19798
  | 2 => 811
  | _ => fallback

@[reducible] def lookup_4_5_4_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50987
  | 5 => 18262
  | _ => fallback

@[reducible] def lookup_4_5_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 55974
  | 3 => 30609
  | 4 => 1559
  | _ => fallback

@[reducible] def lookup_4_5_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 51691
  | 2 => 9021
  | 3 => 274
  | _ => fallback

@[reducible] def lookup_4_5_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 0 => 35581
  | 1 => 5518
  | _ => fallback

@[reducible] def lookup_4_5_4_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 47273
  | 3 => 19630
  | _ => fallback

@[reducible] def lookup_4_5_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 37935
  | 2 => 5509
  | _ => fallback

@[reducible] def lookup_4_5_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 0 => 20602
  | _ => fallback

@[reducible] def lookup_4_5_5_0_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 35579
  | _ => fallback

@[reducible] def lookup_4_5_5_0_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 19161
  | _ => fallback

@[reducible] def lookup_4_5_5_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 51690
  | 7 => 19797
  | _ => fallback

@[reducible] def lookup_4_5_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 33060
  | 6 => 5516
  | _ => fallback

@[reducible] def lookup_4_5_5_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 21153
  | _ => fallback

@[reducible] def lookup_4_5_5_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55982
  | 6 => 33074
  | 7 => 8129
  | _ => fallback

@[reducible] def lookup_4_5_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50830
  | 5 => 9014
  | 6 => 810
  | _ => fallback

@[reducible] def lookup_4_5_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34559
  | 4 => 2240
  | _ => fallback

@[reducible] def lookup_4_5_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 20609
  | _ => fallback

@[reducible] def lookup_4_5_5_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51705
  | 6 => 19678
  | _ => fallback

@[reducible] def lookup_4_5_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56151
  | 4 => 32128
  | 5 => 1868
  | _ => fallback

@[reducible] def lookup_4_5_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 52351
  | 3 => 10017
  | 4 => 354
  | _ => fallback

@[reducible] def lookup_4_5_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 37042
  | 2 => 6263
  | _ => fallback

@[reducible] def lookup_4_5_5_4_0 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 35530
  | _ => fallback

@[reducible] def lookup_4_5_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52358
  | 4 => 12932
  | _ => fallback

@[reducible] def lookup_4_5_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 34572
  | 3 => 2218
  | _ => fallback

@[reducible] def lookup_4_5_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 21257
  | 2 => 998
  | _ => fallback

@[reducible] def lookup_4_5_5_5_0 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36899
  | _ => fallback

@[reducible] def lookup_4_5_5_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 21131
  | _ => fallback

@[reducible] def lookup_4_5_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 9071
  | _ => fallback

@[reducible] def lookup_4_5_6_0_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 20600
  | _ => fallback

@[reducible] def lookup_4_5_6_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37993
  | 6 => 9064
  | _ => fallback

@[reducible] def lookup_4_5_6_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 22575
  | _ => fallback

@[reducible] def lookup_4_5_6_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48251
  | 5 => 21079
  | _ => fallback

@[reducible] def lookup_4_5_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39332
  | 4 => 6256
  | _ => fallback

@[reducible] def lookup_4_5_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 22076
  | _ => fallback

@[reducible] def lookup_4_5_6_3_0 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38197
  | _ => fallback

@[reducible] def lookup_4_5_6_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 22553
  | _ => fallback

@[reducible] def lookup_4_5_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 10069
  | _ => fallback

@[reducible] def lookup_4_6_0_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 35528
  | _ => fallback

@[reducible] def lookup_4_6_0_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50387
  | 5 => 17762
  | _ => fallback

@[reducible] def lookup_4_6_0_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36897
  | _ => fallback

@[reducible] def lookup_4_6_0_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35578
  | _ => fallback

@[reducible] def lookup_4_6_0_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 19160
  | _ => fallback

@[reducible] def lookup_4_6_1_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 36993
  | _ => fallback

@[reducible] def lookup_4_6_1_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 37031
  | _ => fallback

@[reducible] def lookup_4_6_1_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51704
  | 6 => 19688
  | _ => fallback

@[reducible] def lookup_4_6_1_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40435
  | 5 => 7500
  | _ => fallback

@[reducible] def lookup_4_6_1_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 50555
  | _ => fallback

@[reducible] def lookup_4_6_1_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55780
  | 5 => 31551
  | 6 => 7253
  | _ => fallback

@[reducible] def lookup_4_6_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52356
  | 4 => 12913
  | _ => fallback

@[reducible] def lookup_4_6_1_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 38420
  | 3 => 8389
  | _ => fallback

@[reducible] def lookup_4_6_1_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51689
  | 5 => 19804
  | _ => fallback

@[reducible] def lookup_4_6_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33059
  | 4 => 5515
  | _ => fallback

@[reducible] def lookup_4_6_1_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 21141
  | _ => fallback

@[reducible] def lookup_4_6_1_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37040
  | _ => fallback

@[reducible] def lookup_4_6_1_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 51305
  | 3 => 21264
  | _ => fallback

@[reducible] def lookup_4_6_1_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 38455
  | 2 => 8137
  | _ => fallback

@[reducible] def lookup_4_6_2_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 51148
  | 7 => 19169
  | _ => fallback

@[reducible] def lookup_4_6_2_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38327
  | _ => fallback

@[reducible] def lookup_4_6_2_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 51300
  | _ => fallback

@[reducible] def lookup_4_6_2_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55985
  | 6 => 33068
  | 7 => 8132
  | _ => fallback

@[reducible] def lookup_4_6_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52955
  | 5 => 14127
  | _ => fallback

@[reducible] def lookup_4_6_2_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39715
  | 4 => 9351
  | _ => fallback

@[reducible] def lookup_4_6_2_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 38365
  | _ => fallback

@[reducible] def lookup_4_6_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50037
  | 6 => 14075
  | _ => fallback

@[reducible] def lookup_4_6_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56159
  | 4 => 32125
  | 5 => 1878
  | _ => fallback

@[reducible] def lookup_4_6_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 51848
  | 3 => 15395
  | 4 => 1031
  | _ => fallback

@[reducible] def lookup_4_6_2_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55983
  | 5 => 33067
  | 6 => 8136
  | _ => fallback

@[reducible] def lookup_4_6_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50824
  | 4 => 9022
  | 5 => 820
  | _ => fallback

@[reducible] def lookup_4_6_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 34566
  | 3 => 2228
  | _ => fallback

@[reducible] def lookup_4_6_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 20616
  | _ => fallback

@[reducible] def lookup_4_6_2_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51147
  | 5 => 19168
  | _ => fallback

@[reducible] def lookup_4_6_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34557
  | 4 => 6261
  | _ => fallback

@[reducible] def lookup_4_6_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 51990
  | 2 => 15342
  | 3 => 1008
  | _ => fallback

@[reducible] def lookup_4_6_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 9073
  | _ => fallback

@[reducible] def lookup_4_6_2_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 20607
  | _ => fallback

@[reducible] def lookup_4_6_2_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 39750
  | 2 => 9077
  | _ => fallback

@[reducible] def lookup_4_6_3_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 37041
  | _ => fallback

@[reducible] def lookup_4_6_3_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 20608
  | _ => fallback

@[reducible] def lookup_4_6_3_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 52350
  | 7 => 21258
  | _ => fallback

@[reducible] def lookup_4_6_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34558
  | 6 => 6262
  | _ => fallback

@[reducible] def lookup_4_6_3_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 22622
  | _ => fallback

@[reducible] def lookup_4_6_3_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56157
  | 6 => 34565
  | 7 => 9072
  | _ => fallback

@[reducible] def lookup_4_6_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51549
  | 5 => 10018
  | 6 => 999
  | _ => fallback

@[reducible] def lookup_4_6_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36034
  | 4 => 2626
  | _ => fallback

@[reducible] def lookup_4_6_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 22083
  | _ => fallback

@[reducible] def lookup_4_6_3_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52363
  | 6 => 21132
  | _ => fallback

@[reducible] def lookup_4_6_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56300
  | 4 => 33632
  | 5 => 2219
  | _ => fallback

@[reducible] def lookup_4_6_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 52949
  | 3 => 11081
  | 4 => 453
  | _ => fallback

@[reducible] def lookup_4_6_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 38467
  | 2 => 7073
  | _ => fallback

@[reducible] def lookup_4_6_3_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36992
  | _ => fallback

@[reducible] def lookup_4_6_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52954
  | 4 => 14130
  | _ => fallback

@[reducible] def lookup_4_6_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 36041
  | 3 => 2614
  | _ => fallback

@[reducible] def lookup_4_6_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 22744
  | 2 => 1221
  | _ => fallback

@[reducible] def lookup_4_6_3_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38326
  | _ => fallback

@[reducible] def lookup_4_6_3_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 22610
  | _ => fallback

@[reducible] def lookup_4_6_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 10077
  | _ => fallback

@[reducible] def lookup_4_6_4_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 38466
  | _ => fallback

@[reducible] def lookup_4_6_4_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51996
  | 6 => 22752
  | _ => fallback

@[reducible] def lookup_4_6_4_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 39839
  | 5 => 9079
  | _ => fallback

@[reducible] def lookup_4_6_4_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 51847
  | 7 => 20615
  | _ => fallback

@[reducible] def lookup_4_6_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36033
  | 6 => 7072
  | _ => fallback

@[reducible] def lookup_4_6_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52620
  | 4 => 16656
  | 5 => 1233
  | _ => fallback

@[reducible] def lookup_4_6_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 10079
  | _ => fallback

@[reducible] def lookup_4_6_4_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 38419
  | _ => fallback

@[reducible] def lookup_4_6_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53497
  | 5 => 15398
  | _ => fallback

@[reducible] def lookup_4_6_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37478
  | 4 => 3061
  | _ => fallback

@[reducible] def lookup_4_6_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 24254
  | 3 => 1480
  | _ => fallback

@[reducible] def lookup_4_6_4_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41749
  | 5 => 8408
  | _ => fallback

@[reducible] def lookup_4_6_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 52487
  | 3 => 16712
  | 4 => 1257
  | _ => fallback

@[reducible] def lookup_4_6_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 39851
  | 2 => 7948
  | _ => fallback

@[reducible] def lookup_4_6_4_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 39805
  | 3 => 9354
  | _ => fallback

@[reducible] def lookup_4_6_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 22090
  | _ => fallback

@[reducible] def lookup_4_6_5_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 22082
  | _ => fallback

@[reducible] def lookup_4_6_5_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41090
  | 5 => 10084
  | _ => fallback

@[reducible] def lookup_4_6_5_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39714
  | _ => fallback

@[reducible] def lookup_4_6_5_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24116
  | _ => fallback

@[reducible] def lookup_4_6_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 11143
  | _ => fallback

@[reducible] def lookup_4_6_5_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41056
  | 4 => 10379
  | _ => fallback

@[reducible] def lookup_4_6_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 23584
  | _ => fallback

@[reducible] def lookup_4_7_0_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38195
  | _ => fallback

@[reducible] def lookup_4_7_0_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20599
  | _ => fallback

@[reducible] def lookup_4_7_1_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39585
  | _ => fallback

@[reducible] def lookup_4_7_1_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 39623
  | _ => fallback

@[reducible] def lookup_4_7_1_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48255
  | 5 => 21089
  | _ => fallback

@[reducible] def lookup_4_7_1_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40929
  | 4 => 10376
  | _ => fallback

@[reducible] def lookup_4_7_1_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37997
  | 5 => 9076
  | _ => fallback

@[reducible] def lookup_4_7_1_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 22563
  | _ => fallback

@[reducible] def lookup_4_7_1_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 22074
  | _ => fallback

@[reducible] def lookup_4_7_1_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 40964
  | 3 => 10082
  | _ => fallback

@[reducible] def lookup_4_7_2_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 22075
  | _ => fallback

@[reducible] def lookup_4_7_2_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39384
  | 6 => 10070
  | _ => fallback

@[reducible] def lookup_4_7_2_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24065
  | _ => fallback

@[reducible] def lookup_4_7_2_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49168
  | 5 => 22554
  | _ => fallback

@[reducible] def lookup_4_7_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40682
  | 4 => 7066
  | _ => fallback

@[reducible] def lookup_4_7_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 23577
  | _ => fallback

@[reducible] def lookup_4_7_2_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 39584
  | _ => fallback

@[reducible] def lookup_4_7_2_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24053
  | _ => fallback

@[reducible] def lookup_4_7_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 11135
  | _ => fallback

@[reducible] def lookup_4_7_3_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 23576
  | _ => fallback

@[reducible] def lookup_4_7_3_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42261
  | 5 => 11149
  | _ => fallback

@[reducible] def lookup_4_7_3_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40928
  | _ => fallback

@[reducible] def lookup_4_7_3_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 25571
  | _ => fallback

@[reducible] def lookup_4_7_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 12264
  | _ => fallback

@[reducible] def lookup_4_7_3_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42227
  | 4 => 11466
  | _ => fallback

@[reducible] def lookup_4_7_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 25096
  | _ => fallback

@[reducible] def lookup_5_1_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 30968
  | _ => fallback

@[reducible] def lookup_5_1_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43958
  | _ => fallback

@[reducible] def lookup_5_1_4_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 32495
  | _ => fallback

@[reducible] def lookup_5_1_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 32396
  | _ => fallback

@[reducible] def lookup_5_1_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48429
  | 6 => 15068
  | _ => fallback

@[reducible] def lookup_5_1_5_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33554
  | _ => fallback

@[reducible] def lookup_5_1_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54930
  | 5 => 32098
  | _ => fallback

@[reducible] def lookup_5_1_5_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49337
  | 4 => 15595
  | _ => fallback

@[reducible] def lookup_5_1_5_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 33906
  | _ => fallback

@[reducible] def lookup_5_1_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45108
  | _ => fallback

@[reducible] def lookup_5_1_5_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33594
  | _ => fallback

@[reducible] def lookup_5_1_5_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 16380
  | _ => fallback

@[reducible] def lookup_5_1_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 45122
  | _ => fallback

@[reducible] def lookup_5_1_6_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34007
  | _ => fallback

@[reducible] def lookup_5_1_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55251
  | 6 => 33608
  | _ => fallback

@[reducible] def lookup_5_1_6_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50182
  | 5 => 16885
  | _ => fallback

@[reducible] def lookup_5_1_6_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 35396
  | _ => fallback

@[reducible] def lookup_5_1_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49338
  | 6 => 16381
  | _ => fallback

@[reducible] def lookup_5_1_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55530
  | 4 => 30027
  | 5 => 6425
  | _ => fallback

@[reducible] def lookup_5_1_6_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 46225
  | 3 => 18214
  | _ => fallback

@[reducible] def lookup_5_1_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 32496
  | _ => fallback

@[reducible] def lookup_5_1_6_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50181
  | 4 => 16917
  | _ => fallback

@[reducible] def lookup_5_1_6_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 35093
  | 3 => 7239
  | _ => fallback

@[reducible] def lookup_5_1_6_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34006
  | _ => fallback

@[reducible] def lookup_5_1_6_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 17740
  | _ => fallback

@[reducible] def lookup_5_1_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 46213
  | _ => fallback

@[reducible] def lookup_5_1_7_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 35082
  | _ => fallback

@[reducible] def lookup_5_1_7_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 17741
  | _ => fallback

@[reducible] def lookup_5_1_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 33907
  | _ => fallback

@[reducible] def lookup_5_1_7_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50961
  | 5 => 18250
  | _ => fallback

@[reducible] def lookup_5_1_7_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36547
  | 4 => 8119
  | _ => fallback

@[reducible] def lookup_5_1_7_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35044
  | _ => fallback

@[reducible] def lookup_5_1_7_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 47256
  | 3 => 19618
  | _ => fallback

@[reducible] def lookup_5_1_7_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 35395
  | _ => fallback

@[reducible] def lookup_5_1_8_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 35497
  | _ => fallback

@[reducible] def lookup_5_1_8_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 19144
  | _ => fallback

@[reducible] def lookup_5_1_8_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36859
  | _ => fallback

@[reducible] def lookup_5_2_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 33773
  | _ => fallback

@[reducible] def lookup_5_2_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49333
  | 6 => 16374
  | _ => fallback

@[reducible] def lookup_5_2_3_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34925
  | _ => fallback

@[reducible] def lookup_5_2_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55241
  | 5 => 33532
  | _ => fallback

@[reducible] def lookup_5_2_3_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50178
  | 4 => 16924
  | _ => fallback

@[reducible] def lookup_5_2_3_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 35260
  | _ => fallback

@[reducible] def lookup_5_2_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46156
  | _ => fallback

@[reducible] def lookup_5_2_3_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34965
  | _ => fallback

@[reducible] def lookup_5_2_3_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 17734
  | _ => fallback

@[reducible] def lookup_5_2_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 50172
  | 7 => 17728
  | _ => fallback

@[reducible] def lookup_5_2_4_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36355
  | _ => fallback

@[reducible] def lookup_5_2_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 48951
  | _ => fallback

@[reducible] def lookup_5_2_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56227
  | 6 => 28469
  | _ => fallback

@[reducible] def lookup_5_2_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48322
  | 5 => 9671
  | _ => fallback

@[reducible] def lookup_5_2_4_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37767
  | 4 => 5927
  | _ => fallback

@[reducible] def lookup_5_2_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47325
  | 6 => 17025
  | _ => fallback

@[reducible] def lookup_5_2_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56365
  | 4 => 26028
  | 5 => 3639
  | _ => fallback

@[reducible] def lookup_5_2_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 50952
  | 3 => 10683
  | _ => fallback

@[reducible] def lookup_5_2_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55514
  | 5 => 35012
  | _ => fallback

@[reducible] def lookup_5_2_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48300
  | 4 => 9711
  | _ => fallback

@[reducible] def lookup_5_2_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 30008
  | 3 => 4185
  | _ => fallback

@[reducible] def lookup_5_2_4_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 19131
  | _ => fallback

@[reducible] def lookup_5_2_4_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36395
  | _ => fallback

@[reducible] def lookup_5_2_4_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 49826
  | 2 => 18407
  | _ => fallback

@[reducible] def lookup_5_2_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 55522
  | 7 => 35026
  | _ => fallback

@[reducible] def lookup_5_2_5_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50959
  | 6 => 18301
  | _ => fallback

@[reducible] def lookup_5_2_5_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36723
  | _ => fallback

@[reducible] def lookup_5_2_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 48288
  | 7 => 18328
  | _ => fallback

@[reducible] def lookup_5_2_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56478
  | 5 => 27555
  | 6 => 4205
  | _ => fallback

@[reducible] def lookup_5_2_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51671
  | 4 => 11772
  | _ => fallback

@[reducible] def lookup_5_2_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56359
  | 6 => 30009
  | _ => fallback

@[reducible] def lookup_5_2_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50368
  | 5 => 6381
  | _ => fallback

@[reducible] def lookup_5_2_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 55764
  | 3 => 29079
  | 4 => 1285
  | _ => fallback

@[reducible] def lookup_5_2_5_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 19721
  | _ => fallback

@[reducible] def lookup_5_2_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50179
  | 6 => 17735
  | _ => fallback

@[reducible] def lookup_5_2_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56473
  | 4 => 27563
  | 5 => 4203
  | _ => fallback

@[reducible] def lookup_5_2_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 49203
  | 3 => 7193
  | 4 => 509
  | _ => fallback

@[reducible] def lookup_5_2_5_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 36493
  | 2 => 4826
  | _ => fallback

@[reducible] def lookup_5_2_5_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50958
  | 4 => 18300
  | _ => fallback

@[reducible] def lookup_5_2_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 31536
  | 3 => 4803
  | _ => fallback

@[reducible] def lookup_5_2_5_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 19749
  | _ => fallback

@[reducible] def lookup_5_2_5_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 19137
  | _ => fallback

@[reducible] def lookup_5_2_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 47205
  | _ => fallback

@[reducible] def lookup_5_2_6_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 36439
  | _ => fallback

@[reducible] def lookup_5_2_6_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 19138
  | _ => fallback

@[reducible] def lookup_5_2_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 55758
  | 7 => 36482
  | _ => fallback

@[reducible] def lookup_5_2_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49214
  | 6 => 10752
  | _ => fallback

@[reducible] def lookup_5_2_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31537
  | 5 => 4805
  | _ => fallback

@[reducible] def lookup_5_2_6_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 20577
  | _ => fallback

@[reducible] def lookup_5_2_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 50953
  | 7 => 19132
  | _ => fallback

@[reducible] def lookup_5_2_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56567
  | 5 => 29093
  | 6 => 4824
  | _ => fallback

@[reducible] def lookup_5_2_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50054
  | 4 => 8070
  | 5 => 637
  | _ => fallback

@[reducible] def lookup_5_2_6_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 37877
  | 3 => 5484
  | _ => fallback

@[reducible] def lookup_5_2_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 35261
  | _ => fallback

@[reducible] def lookup_5_2_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49234
  | 5 => 10714
  | _ => fallback

@[reducible] def lookup_5_2_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 55966
  | 3 => 30615
  | 4 => 1547
  | _ => fallback

@[reducible] def lookup_5_2_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 48190
  | 2 => 11855
  | 3 => 780
  | _ => fallback

@[reducible] def lookup_5_2_6_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36401
  | _ => fallback

@[reducible] def lookup_5_2_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 51670
  | 3 => 11787
  | _ => fallback

@[reducible] def lookup_5_2_6_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 37918
  | 2 => 5504
  | _ => fallback

@[reducible] def lookup_5_2_6_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 36722
  | _ => fallback

@[reducible] def lookup_5_2_6_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 20576
  | _ => fallback

@[reducible] def lookup_5_2_7_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 37836
  | _ => fallback

@[reducible] def lookup_5_2_7_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50636
  | 5 => 19834
  | _ => fallback

@[reducible] def lookup_5_2_7_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51677
  | 6 => 19720
  | _ => fallback

@[reducible] def lookup_5_2_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33051
  | 5 => 5482
  | _ => fallback

@[reducible] def lookup_5_2_7_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 21207
  | _ => fallback

@[reducible] def lookup_5_2_7_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37798
  | _ => fallback

@[reducible] def lookup_5_2_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52331
  | 4 => 12938
  | _ => fallback

@[reducible] def lookup_5_2_7_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 39240
  | 3 => 6222
  | _ => fallback

@[reducible] def lookup_5_2_7_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39172
  | 4 => 6709
  | _ => fallback

@[reducible] def lookup_5_2_7_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 21176
  | _ => fallback

@[reducible] def lookup_5_2_8_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 20583
  | _ => fallback

@[reducible] def lookup_5_2_8_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38150
  | _ => fallback

@[reducible] def lookup_5_2_8_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 22051
  | _ => fallback

@[reducible] def lookup_5_3_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 46226
  | _ => fallback

@[reducible] def lookup_5_3_2_4_8 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 35499
  | _ => fallback

@[reducible] def lookup_5_3_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55531
  | 6 => 35095
  | _ => fallback

@[reducible] def lookup_5_3_2_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50963
  | 5 => 18257
  | _ => fallback

@[reducible] def lookup_5_3_2_5_8 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36861
  | _ => fallback

@[reducible] def lookup_5_3_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50183
  | 6 => 17742
  | _ => fallback

@[reducible] def lookup_5_3_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55772
  | 4 => 31557
  | 5 => 7243
  | _ => fallback

@[reducible] def lookup_5_3_2_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 47268
  | 3 => 19625
  | _ => fallback

@[reducible] def lookup_5_3_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34008
  | _ => fallback

@[reducible] def lookup_5_3_2_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50962
  | 4 => 18291
  | _ => fallback

@[reducible] def lookup_5_3_2_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 36560
  | 3 => 8122
  | _ => fallback

@[reducible] def lookup_5_3_2_8_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 35498
  | _ => fallback

@[reducible] def lookup_5_3_2_8_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 19145
  | _ => fallback

@[reducible] def lookup_5_3_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 55765
  | 7 => 36495
  | _ => fallback

@[reducible] def lookup_5_3_3_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51679
  | 6 => 19673
  | _ => fallback

@[reducible] def lookup_5_3_3_3_8 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38152
  | _ => fallback

@[reducible] def lookup_5_3_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 49197
  | 7 => 19700
  | _ => fallback

@[reducible] def lookup_5_3_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56573
  | 5 => 29089
  | 6 => 4827
  | _ => fallback

@[reducible] def lookup_5_3_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52333
  | 4 => 12934
  | _ => fallback

@[reducible] def lookup_5_3_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56467
  | 6 => 31538
  | _ => fallback

@[reducible] def lookup_5_3_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51131
  | 5 => 7197
  | _ => fallback

@[reducible] def lookup_5_3_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 55972
  | 3 => 30611
  | 4 => 1554
  | _ => fallback

@[reducible] def lookup_5_3_3_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 21126
  | _ => fallback

@[reducible] def lookup_5_3_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50960
  | 6 => 19139
  | _ => fallback

@[reducible] def lookup_5_3_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56562
  | 4 => 29102
  | 5 => 4825
  | _ => fallback

@[reducible] def lookup_5_3_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 50049
  | 3 => 8073
  | 4 => 644
  | _ => fallback

@[reducible] def lookup_5_3_3_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 37931
  | 2 => 5507
  | _ => fallback

@[reducible] def lookup_5_3_3_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51678
  | 4 => 19709
  | _ => fallback

@[reducible] def lookup_5_3_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 33052
  | 3 => 5483
  | _ => fallback

@[reducible] def lookup_5_3_3_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 21154
  | _ => fallback

@[reducible] def lookup_5_3_3_8_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 20584
  | _ => fallback

@[reducible] def lookup_5_3_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 50964
  | 8 => 19147
  | _ => fallback

@[reducible] def lookup_5_3_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55981
  | 6 => 33073
  | 7 => 8128
  | _ => fallback

@[reducible] def lookup_5_3_4_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48248
  | 5 => 21074
  | _ => fallback

@[reducible] def lookup_5_3_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 56556
  | 7 => 33054
  | _ => fallback

@[reducible] def lookup_5_3_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51832
  | 6 => 8079
  | _ => fallback

@[reducible] def lookup_5_3_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56150
  | 4 => 32130
  | 5 => 1863
  | _ => fallback

@[reducible] def lookup_5_3_4_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 22548
  | _ => fallback

@[reducible] def lookup_5_3_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 50043
  | 7 => 21101
  | _ => fallback

@[reducible] def lookup_5_3_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56691
  | 5 => 16645
  | 6 => 1890
  | _ => fallback

@[reducible] def lookup_5_3_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52474
  | 4 => 1036
  | 5 => 216
  | _ => fallback

@[reducible] def lookup_5_3_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 34571
  | 3 => 2213
  | _ => fallback

@[reducible] def lookup_5_3_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55773
  | 6 => 36561
  | _ => fallback

@[reducible] def lookup_5_3_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51831
  | 5 => 8078
  | _ => fallback

@[reducible] def lookup_5_3_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 56632
  | 3 => 18007
  | 4 => 291
  | _ => fallback

@[reducible] def lookup_5_3_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 51684
  | 2 => 9020
  | 3 => 279
  | _ => fallback

@[reducible] def lookup_5_3_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 9070
  | _ => fallback

@[reducible] def lookup_5_3_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55980
  | 4 => 33072
  | 5 => 8127
  | _ => fallback

@[reducible] def lookup_5_3_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 50831
  | 3 => 9012
  | 4 => 804
  | _ => fallback

@[reducible] def lookup_5_3_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 34552
  | 2 => 2241
  | _ => fallback

@[reducible] def lookup_5_3_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 0 => 20594
  | _ => fallback

@[reducible] def lookup_5_3_4_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 37989
  | 3 => 9062
  | _ => fallback

@[reducible] def lookup_5_3_4_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 22576
  | _ => fallback

@[reducible] def lookup_5_3_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 8 => 35500
  | _ => fallback

@[reducible] def lookup_5_3_5_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 51682
  | 7 => 19710
  | _ => fallback

@[reducible] def lookup_5_3_5_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37990
  | 6 => 9063
  | _ => fallback

@[reducible] def lookup_5_3_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 51680
  | 8 => 20586
  | _ => fallback

@[reducible] def lookup_5_3_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56637
  | 6 => 30638
  | 7 => 5506
  | _ => fallback

@[reducible] def lookup_5_3_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50836
  | 5 => 9013
  | 6 => 805
  | _ => fallback

@[reducible] def lookup_5_3_5_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39329
  | 4 => 6255
  | _ => fallback

@[reducible] def lookup_5_3_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 55973
  | 7 => 37932
  | _ => fallback

@[reducible] def lookup_5_3_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52473
  | 6 => 9019
  | _ => fallback

@[reducible] def lookup_5_3_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56693
  | 4 => 19411
  | 5 => 376
  | _ => fallback

@[reducible] def lookup_5_3_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 52345
  | 3 => 10016
  | 4 => 362
  | _ => fallback

@[reducible] def lookup_5_3_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 10068
  | _ => fallback

@[reducible] def lookup_5_3_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 47269
  | _ => fallback

@[reducible] def lookup_5_3_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56648
  | 5 => 30625
  | 6 => 5508
  | _ => fallback

@[reducible] def lookup_5_3_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53056
  | 4 => 1263
  | 5 => 283
  | _ => fallback

@[reducible] def lookup_5_3_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 32162
  | 3 => 479
  | _ => fallback

@[reducible] def lookup_5_3_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 21165
  | 2 => 993
  | _ => fallback

@[reducible] def lookup_5_3_5_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51683
  | 5 => 19672
  | _ => fallback

@[reducible] def lookup_5_3_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 56149
  | 3 => 32134
  | 4 => 1862
  | _ => fallback

@[reducible] def lookup_5_3_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 52342
  | 2 => 10023
  | 3 => 358
  | _ => fallback

@[reducible] def lookup_5_3_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 0 => 36965
  | 1 => 6253
  | _ => fallback

@[reducible] def lookup_5_3_5_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 48247
  | 3 => 21073
  | _ => fallback

@[reducible] def lookup_5_3_5_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 39328
  | 2 => 6254
  | _ => fallback

@[reducible] def lookup_5_3_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 0 => 22062
  | _ => fallback

@[reducible] def lookup_5_3_6_0_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 36963
  | _ => fallback

@[reducible] def lookup_5_3_6_0_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 20592
  | _ => fallback

@[reducible] def lookup_5_3_6_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 52340
  | 7 => 21164
  | _ => fallback

@[reducible] def lookup_5_3_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34550
  | 6 => 6228
  | _ => fallback

@[reducible] def lookup_5_3_6_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 22634
  | _ => fallback

@[reducible] def lookup_5_3_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56156
  | 6 => 34570
  | 7 => 9069
  | _ => fallback

@[reducible] def lookup_5_3_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51555
  | 5 => 10015
  | 6 => 992
  | _ => fallback

@[reducible] def lookup_5_3_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36027
  | 4 => 2638
  | _ => fallback

@[reducible] def lookup_5_3_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 22069
  | _ => fallback

@[reducible] def lookup_5_3_6_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52341
  | 6 => 21125
  | _ => fallback

@[reducible] def lookup_5_3_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56299
  | 4 => 33638
  | 5 => 2212
  | _ => fallback

@[reducible] def lookup_5_3_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 52942
  | 3 => 11079
  | 4 => 458
  | _ => fallback

@[reducible] def lookup_5_3_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 38392
  | 2 => 7037
  | _ => fallback

@[reducible] def lookup_5_3_6_4_0 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36964
  | _ => fallback

@[reducible] def lookup_5_3_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52934
  | 4 => 14153
  | _ => fallback

@[reducible] def lookup_5_3_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 36046
  | 3 => 2607
  | _ => fallback

@[reducible] def lookup_5_3_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 22646
  | 2 => 1214
  | _ => fallback

@[reducible] def lookup_5_3_6_5_0 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38290
  | _ => fallback

@[reducible] def lookup_5_3_6_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 22603
  | _ => fallback

@[reducible] def lookup_5_3_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 10075
  | _ => fallback

@[reducible] def lookup_5_3_7_0_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 22060
  | _ => fallback

@[reducible] def lookup_5_3_7_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39381
  | 6 => 10067
  | _ => fallback

@[reducible] def lookup_5_3_7_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24077
  | _ => fallback

@[reducible] def lookup_5_3_7_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49165
  | 5 => 22547
  | _ => fallback

@[reducible] def lookup_5_3_7_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40679
  | 4 => 7065
  | _ => fallback

@[reducible] def lookup_5_3_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 23563
  | _ => fallback

@[reducible] def lookup_5_3_7_3_0 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 39541
  | _ => fallback

@[reducible] def lookup_5_3_7_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24046
  | _ => fallback

@[reducible] def lookup_5_3_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 11133
  | _ => fallback

@[reducible] def lookup_5_4_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 47257
  | _ => fallback

@[reducible] def lookup_5_4_1_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36549
  | _ => fallback

@[reducible] def lookup_5_4_1_5_8 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 19146
  | _ => fallback

@[reducible] def lookup_5_4_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 35397
  | _ => fallback

@[reducible] def lookup_5_4_1_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51681
  | 5 => 19663
  | _ => fallback

@[reducible] def lookup_5_4_1_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37979
  | 4 => 9059
  | _ => fallback

@[reducible] def lookup_5_4_1_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36512
  | _ => fallback

@[reducible] def lookup_5_4_1_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 48236
  | 3 => 21064
  | _ => fallback

@[reducible] def lookup_5_4_1_8_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 36860
  | _ => fallback

@[reducible] def lookup_5_4_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 48191
  | _ => fallback

@[reducible] def lookup_5_4_2_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 37879
  | _ => fallback

@[reducible] def lookup_5_4_2_3_8 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 20585
  | _ => fallback

@[reducible] def lookup_5_4_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 55967
  | 7 => 37920
  | _ => fallback

@[reducible] def lookup_5_4_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50065
  | 6 => 11857
  | _ => fallback

@[reducible] def lookup_5_4_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33053
  | 5 => 5485
  | _ => fallback

@[reducible] def lookup_5_4_2_4_8 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 22053
  | _ => fallback

@[reducible] def lookup_5_4_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 51672
  | 7 => 20578
  | _ => fallback

@[reducible] def lookup_5_4_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56643
  | 5 => 30630
  | 6 => 5505
  | _ => fallback

@[reducible] def lookup_5_4_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50842
  | 4 => 9009
  | 5 => 795
  | _ => fallback

@[reducible] def lookup_5_4_2_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 39281
  | 3 => 6229
  | _ => fallback

@[reducible] def lookup_5_4_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 36724
  | _ => fallback

@[reducible] def lookup_5_4_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50083
  | 5 => 11820
  | _ => fallback

@[reducible] def lookup_5_4_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 56143
  | 3 => 32139
  | 4 => 1853
  | _ => fallback

@[reducible] def lookup_5_4_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 49114
  | 2 => 13022
  | 3 => 963
  | _ => fallback

@[reducible] def lookup_5_4_2_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37842
  | _ => fallback

@[reducible] def lookup_5_4_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 52332
  | 3 => 12955
  | _ => fallback

@[reducible] def lookup_5_4_2_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 39318
  | 2 => 6250
  | _ => fallback

@[reducible] def lookup_5_4_2_8_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 38151
  | _ => fallback

@[reducible] def lookup_5_4_2_8_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 22052
  | _ => fallback

@[reducible] def lookup_5_4_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 8 => 36862
  | _ => fallback

@[reducible] def lookup_5_4_3_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 52344
  | 7 => 21115
  | _ => fallback

@[reducible] def lookup_5_4_3_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39373
  | 6 => 10063
  | _ => fallback

@[reducible] def lookup_5_4_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 52334
  | 8 => 22054
  | _ => fallback

@[reducible] def lookup_5_4_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56699
  | 6 => 32155
  | 7 => 6252
  | _ => fallback

@[reducible] def lookup_5_4_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51561
  | 5 => 10011
  | 6 => 982
  | _ => fallback

@[reducible] def lookup_5_4_3_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40636
  | 4 => 7039
  | _ => fallback

@[reducible] def lookup_5_4_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 56144
  | 7 => 39319
  | _ => fallback

@[reducible] def lookup_5_4_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53057
  | 6 => 10024
  | _ => fallback

@[reducible] def lookup_5_4_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56741
  | 4 => 20857
  | 5 => 482
  | _ => fallback

@[reducible] def lookup_5_4_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 52944
  | 3 => 11074
  | 4 => 466
  | _ => fallback

@[reducible] def lookup_5_4_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 11128
  | _ => fallback

@[reducible] def lookup_5_4_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 48237
  | _ => fallback

@[reducible] def lookup_5_4_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56704
  | 5 => 32150
  | 6 => 6251
  | _ => fallback

@[reducible] def lookup_5_4_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53583
  | 4 => 1526
  | 5 => 367
  | _ => fallback

@[reducible] def lookup_5_4_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 33663
  | 3 => 606
  | _ => fallback

@[reducible] def lookup_5_4_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 22592
  | 2 => 1203
  | _ => fallback

@[reducible] def lookup_5_4_3_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52343
  | 5 => 21114
  | _ => fallback

@[reducible] def lookup_5_4_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 56293
  | 3 => 33643
  | 4 => 2201
  | _ => fallback

@[reducible] def lookup_5_4_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 52935
  | 2 => 11087
  | 3 => 462
  | _ => fallback

@[reducible] def lookup_5_4_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 0 => 38291
  | 1 => 7064
  | _ => fallback

@[reducible] def lookup_5_4_3_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 49156
  | 3 => 22536
  | _ => fallback

@[reducible] def lookup_5_4_3_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 40670
  | 2 => 7061
  | _ => fallback

@[reducible] def lookup_5_4_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 0 => 23556
  | _ => fallback

@[reducible] def lookup_5_4_4_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 37945
  | _ => fallback

@[reducible] def lookup_5_4_4_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49157
  | 6 => 22537
  | _ => fallback

@[reducible] def lookup_5_4_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 8 => 38153
  | _ => fallback

@[reducible] def lookup_5_4_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 50868
  | 7 => 12988
  | _ => fallback

@[reducible] def lookup_5_4_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56294
  | 5 => 33648
  | 6 => 2202
  | _ => fallback

@[reducible] def lookup_5_4_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49976
  | 4 => 14242
  | 5 => 1181
  | _ => fallback

@[reducible] def lookup_5_4_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 49115
  | _ => fallback

@[reducible] def lookup_5_4_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56746
  | 6 => 33658
  | 7 => 7063
  | _ => fallback

@[reducible] def lookup_5_4_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54055
  | 5 => 1829
  | 6 => 471
  | _ => fallback

@[reducible] def lookup_5_4_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 35134
  | 4 => 756
  | _ => fallback

@[reducible] def lookup_5_4_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 24035
  | 3 => 1434
  | _ => fallback

@[reducible] def lookup_5_4_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50852
  | 6 => 13023
  | _ => fallback

@[reducible] def lookup_5_4_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56780
  | 4 => 22327
  | 5 => 609
  | _ => fallback

@[reducible] def lookup_5_4_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 51590
  | 3 => 2173
  | 4 => 17
  | _ => fallback

@[reducible] def lookup_5_4_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 39339
  | 2 => 2596
  | _ => fallback

@[reducible] def lookup_5_4_4_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37980
  | _ => fallback

@[reducible] def lookup_5_4_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51566
  | 4 => 10010
  | 5 => 981
  | _ => fallback

@[reducible] def lookup_5_4_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 35144
  | 3 => 754
  | _ => fallback

@[reducible] def lookup_5_4_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 14208
  | 2 => 597
  | _ => fallback

@[reducible] def lookup_5_4_4_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39372
  | 4 => 10062
  | _ => fallback

@[reducible] def lookup_5_4_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 49975
  | 2 => 14241
  | 3 => 1180
  | _ => fallback

@[reducible] def lookup_5_4_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 0 => 39542
  | 1 => 7939
  | _ => fallback

@[reducible] def lookup_5_4_5_0_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 38289
  | _ => fallback

@[reducible] def lookup_5_4_5_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 39247
  | _ => fallback

@[reducible] def lookup_5_4_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52933
  | 6 => 14175
  | _ => fallback

@[reducible] def lookup_5_4_5_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40671
  | 5 => 7062
  | _ => fallback

@[reducible] def lookup_5_4_5_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 52943
  | 7 => 22591
  | _ => fallback

@[reducible] def lookup_5_4_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56420
  | 5 => 35129
  | 6 => 2595
  | _ => fallback

@[reducible] def lookup_5_4_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53479
  | 4 => 12213
  | 5 => 587
  | _ => fallback

@[reducible] def lookup_5_4_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 39679
  | 3 => 7938
  | _ => fallback

@[reducible] def lookup_5_4_5_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 39282
  | _ => fallback

@[reducible] def lookup_5_4_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52226
  | 5 => 11073
  | 6 => 1202
  | _ => fallback

@[reducible] def lookup_5_4_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36592
  | 4 => 931
  | _ => fallback

@[reducible] def lookup_5_4_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 15449
  | 3 => 736
  | _ => fallback

@[reducible] def lookup_5_4_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34551
  | 5 => 6230
  | _ => fallback

@[reducible] def lookup_5_4_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 53487
  | 3 => 12199
  | 4 => 592
  | _ => fallback

@[reducible] def lookup_5_4_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 40602
  | 2 => 3040
  | _ => fallback

@[reducible] def lookup_5_4_5_5_0 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20593
  | _ => fallback

@[reducible] def lookup_5_4_5_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 40635
  | 3 => 7038
  | _ => fallback

@[reducible] def lookup_5_4_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 24095
  | 2 => 1459
  | _ => fallback

@[reducible] def lookup_5_4_6_0_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 39540
  | _ => fallback

@[reducible] def lookup_5_4_6_0_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 23554
  | _ => fallback

@[reducible] def lookup_5_4_6_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50012
  | 6 => 24034
  | _ => fallback

@[reducible] def lookup_5_4_6_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41976
  | 5 => 7937
  | _ => fallback

@[reducible] def lookup_5_4_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25075
  | _ => fallback

@[reducible] def lookup_5_4_6_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40719
  | 6 => 11127
  | _ => fallback

@[reducible] def lookup_5_4_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50772
  | 4 => 15514
  | 5 => 1433
  | _ => fallback

@[reducible] def lookup_5_4_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 40885
  | 3 => 8873
  | _ => fallback

@[reducible] def lookup_5_4_6_3_0 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 22061
  | _ => fallback

@[reducible] def lookup_5_4_6_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41945
  | 4 => 7913
  | _ => fallback

@[reducible] def lookup_5_4_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 25550
  | 3 => 1726
  | _ => fallback

@[reducible] def lookup_5_4_6_4_0 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 23555
  | _ => fallback

@[reducible] def lookup_5_4_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 12256
  | _ => fallback

@[reducible] def lookup_5_5_0_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36962
  | _ => fallback

@[reducible] def lookup_5_5_0_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20591
  | _ => fallback

@[reducible] def lookup_5_5_0_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38288
  | _ => fallback

@[reducible] def lookup_5_5_1_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 39242
  | _ => fallback

@[reducible] def lookup_5_5_1_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51381
  | 5 => 21297
  | _ => fallback

@[reducible] def lookup_5_5_1_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52339
  | 6 => 21177
  | _ => fallback

@[reducible] def lookup_5_5_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34549
  | 5 => 6227
  | _ => fallback

@[reducible] def lookup_5_5_1_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 22692
  | _ => fallback

@[reducible] def lookup_5_5_1_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39205
  | _ => fallback

@[reducible] def lookup_5_5_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52932
  | 4 => 14158
  | _ => fallback

@[reducible] def lookup_5_5_1_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 40598
  | 3 => 7030
  | _ => fallback

@[reducible] def lookup_5_5_1_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40531
  | 4 => 7555
  | _ => fallback

@[reducible] def lookup_5_5_1_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 22659
  | _ => fallback

@[reducible] def lookup_5_5_2_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 38391
  | _ => fallback

@[reducible] def lookup_5_5_2_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 22068
  | _ => fallback

@[reducible] def lookup_5_5_2_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 52941
  | 7 => 22647
  | _ => fallback

@[reducible] def lookup_5_5_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36026
  | 6 => 7036
  | _ => fallback

@[reducible] def lookup_5_5_2_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24141
  | _ => fallback

@[reducible] def lookup_5_5_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56304
  | 6 => 36047
  | 7 => 10076
  | _ => fallback

@[reducible] def lookup_5_5_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52221
  | 5 => 11080
  | 6 => 1215
  | _ => fallback

@[reducible] def lookup_5_5_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37471
  | 4 => 3086
  | _ => fallback

@[reducible] def lookup_5_5_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 23570
  | _ => fallback

@[reducible] def lookup_5_5_2_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52940
  | 6 => 22604
  | _ => fallback

@[reducible] def lookup_5_5_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56424
  | 4 => 35124
  | 5 => 2608
  | _ => fallback

@[reducible] def lookup_5_5_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 53486
  | 3 => 12205
  | 4 => 583
  | _ => fallback

@[reducible] def lookup_5_5_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 39777
  | 2 => 7912
  | _ => fallback

@[reducible] def lookup_5_5_2_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38390
  | _ => fallback

@[reducible] def lookup_5_5_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53477
  | 4 => 15427
  | _ => fallback

@[reducible] def lookup_5_5_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 37490
  | 3 => 3053
  | _ => fallback

@[reducible] def lookup_5_5_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 24152
  | 2 => 1472
  | _ => fallback

@[reducible] def lookup_5_5_2_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39677
  | _ => fallback

@[reducible] def lookup_5_5_2_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 24108
  | _ => fallback

@[reducible] def lookup_5_5_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 11141
  | _ => fallback

@[reducible] def lookup_5_5_3_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 39678
  | _ => fallback

@[reducible] def lookup_5_5_3_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 40564
  | _ => fallback

@[reducible] def lookup_5_5_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53478
  | 6 => 15432
  | _ => fallback

@[reducible] def lookup_5_5_3_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41911
  | 5 => 7905
  | _ => fallback

@[reducible] def lookup_5_5_3_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 53485
  | 7 => 24096
  | _ => fallback

@[reducible] def lookup_5_5_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56524
  | 5 => 36587
  | 6 => 3041
  | _ => fallback

@[reducible] def lookup_5_5_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53967
  | 4 => 13390
  | 5 => 731
  | _ => fallback

@[reducible] def lookup_5_5_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 41021
  | 3 => 8841
  | _ => fallback

@[reducible] def lookup_5_5_3_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 40599
  | _ => fallback

@[reducible] def lookup_5_5_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52826
  | 5 => 12200
  | 6 => 1460
  | _ => fallback

@[reducible] def lookup_5_5_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38014
  | 4 => 1138
  | _ => fallback

@[reducible] def lookup_5_5_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 16751
  | 3 => 906
  | _ => fallback

@[reducible] def lookup_5_5_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36025
  | 5 => 7035
  | _ => fallback

@[reducible] def lookup_5_5_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 53974
  | 3 => 13384
  | 4 => 728
  | _ => fallback

@[reducible] def lookup_5_5_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 41877
  | 2 => 3538
  | _ => fallback

@[reducible] def lookup_5_5_3_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 22067
  | _ => fallback

@[reducible] def lookup_5_5_3_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 41910
  | 3 => 7904
  | _ => fallback

@[reducible] def lookup_5_5_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 25614
  | 2 => 1755
  | _ => fallback

@[reducible] def lookup_5_5_4_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 41844
  | 7 => 8467
  | _ => fallback

@[reducible] def lookup_5_5_4_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 24167
  | _ => fallback

@[reducible] def lookup_5_5_4_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 39776
  | _ => fallback

@[reducible] def lookup_5_5_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53966
  | 6 => 16746
  | _ => fallback

@[reducible] def lookup_5_5_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38896
  | 5 => 3553
  | _ => fallback

@[reducible] def lookup_5_5_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25676
  | 4 => 1770
  | _ => fallback

@[reducible] def lookup_5_5_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37470
  | 6 => 7911
  | _ => fallback

@[reducible] def lookup_5_5_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54402
  | 4 => 14623
  | 5 => 902
  | _ => fallback

@[reducible] def lookup_5_5_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 43106
  | 3 => 4092
  | _ => fallback

@[reducible] def lookup_5_5_4_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52066
  | 5 => 22787
  | _ => fallback

@[reducible] def lookup_5_5_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38877
  | 4 => 3588
  | _ => fallback

@[reducible] def lookup_5_5_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 18113
  | 3 => 1105
  | _ => fallback

@[reducible] def lookup_5_5_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 9436
  | _ => fallback

@[reducible] def lookup_5_5_4_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24202
  | _ => fallback

@[reducible] def lookup_5_5_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 41116
  | 2 => 8848
  | _ => fallback

@[reducible] def lookup_5_5_5_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 41020
  | _ => fallback

@[reducible] def lookup_5_5_5_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 25629
  | _ => fallback

@[reducible] def lookup_5_5_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 12271
  | _ => fallback

@[reducible] def lookup_5_5_5_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 23569
  | _ => fallback

@[reducible] def lookup_5_5_5_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43171
  | 5 => 8840
  | _ => fallback

@[reducible] def lookup_5_5_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27150
  | 4 => 2093
  | _ => fallback

@[reducible] def lookup_5_5_5_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 25664
  | _ => fallback

@[reducible] def lookup_5_5_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 42317
  | 3 => 9836
  | _ => fallback

@[reducible] def lookup_5_5_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 25089
  | _ => fallback

@[reducible] def lookup_5_6_0_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 22059
  | _ => fallback

@[reducible] def lookup_5_6_0_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 39539
  | _ => fallback

@[reducible] def lookup_5_6_0_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 23553
  | _ => fallback

@[reducible] def lookup_5_6_1_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 23562
  | _ => fallback

@[reducible] def lookup_5_6_1_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40726
  | 6 => 11134
  | _ => fallback

@[reducible] def lookup_5_6_1_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 25596
  | _ => fallback

@[reducible] def lookup_5_6_1_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50019
  | 5 => 24047
  | _ => fallback

@[reducible] def lookup_5_6_1_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41983
  | 4 => 7940
  | _ => fallback

@[reducible] def lookup_5_6_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 25082
  | _ => fallback

@[reducible] def lookup_5_6_1_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40883
  | _ => fallback

@[reducible] def lookup_5_6_1_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25563
  | _ => fallback

@[reducible] def lookup_5_6_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 12262
  | _ => fallback

@[reducible] def lookup_5_6_2_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 40884
  | _ => fallback

@[reducible] def lookup_5_6_2_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 25074
  | _ => fallback

@[reducible] def lookup_5_6_2_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50804
  | 6 => 25551
  | _ => fallback

@[reducible] def lookup_5_6_2_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43231
  | 5 => 8874
  | _ => fallback

@[reducible] def lookup_5_6_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 26610
  | _ => fallback

@[reducible] def lookup_5_6_2_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42021
  | 6 => 12257
  | _ => fallback

@[reducible] def lookup_5_6_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51504
  | 4 => 16833
  | 5 => 1727
  | _ => fallback

@[reducible] def lookup_5_6_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 42184
  | 3 => 9870
  | _ => fallback

@[reducible] def lookup_5_6_2_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 23561
  | _ => fallback

@[reducible] def lookup_5_6_2_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43203
  | 4 => 8849
  | _ => fallback

@[reducible] def lookup_5_6_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 27080
  | 3 => 2060
  | _ => fallback

@[reducible] def lookup_5_6_2_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25073
  | _ => fallback

@[reducible] def lookup_5_6_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 13441
  | _ => fallback

@[reducible] def lookup_5_6_3_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 42183
  | _ => fallback

@[reducible] def lookup_5_6_3_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 27095
  | _ => fallback

@[reducible] def lookup_5_6_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 13447
  | _ => fallback

@[reducible] def lookup_5_6_3_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 25081
  | _ => fallback

@[reducible] def lookup_5_6_3_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44380
  | 5 => 9837
  | _ => fallback

@[reducible] def lookup_5_6_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28617
  | 4 => 2438
  | _ => fallback

@[reducible] def lookup_5_6_3_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 27130
  | _ => fallback

@[reducible] def lookup_5_6_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 43430
  | 3 => 10894
  | _ => fallback

@[reducible] def lookup_5_6_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 26617
  | _ => fallback

@[reducible] def lookup_5_6_4_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 26609
  | _ => fallback

@[reducible] def lookup_5_6_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 14682
  | _ => fallback

@[reducible] def lookup_5_6_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28154
  | _ => fallback

@[reducible] def lookup_6_0_5_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34109
  | _ => fallback

@[reducible] def lookup_6_0_6_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 35527
  | _ => fallback

@[reducible] def lookup_6_0_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50386
  | 5 => 17761
  | _ => fallback

@[reducible] def lookup_6_0_6_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36896
  | _ => fallback

@[reducible] def lookup_6_0_6_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35577
  | _ => fallback

@[reducible] def lookup_6_0_6_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 19159
  | _ => fallback

@[reducible] def lookup_6_0_7_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36961
  | _ => fallback

@[reducible] def lookup_6_0_7_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20590
  | _ => fallback

@[reducible] def lookup_6_0_7_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38287
  | _ => fallback

@[reducible] def lookup_6_1_3_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35599
  | _ => fallback

@[reducible] def lookup_6_1_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 49751
  | _ => fallback

@[reducible] def lookup_6_1_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37720
  | _ => fallback

@[reducible] def lookup_6_1_4_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23093
  | _ => fallback

@[reducible] def lookup_6_1_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 35726
  | _ => fallback

@[reducible] def lookup_6_1_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50991
  | 5 => 18395
  | _ => fallback

@[reducible] def lookup_6_1_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39097
  | 4 => 6676
  | _ => fallback

@[reducible] def lookup_6_1_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37760
  | _ => fallback

@[reducible] def lookup_6_1_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 50567
  | 3 => 19823
  | _ => fallback

@[reducible] def lookup_6_1_4_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 37184
  | _ => fallback

@[reducible] def lookup_6_1_5_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 37061
  | _ => fallback

@[reducible] def lookup_6_1_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 37099
  | _ => fallback

@[reducible] def lookup_6_1_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51703
  | 6 => 19737
  | _ => fallback

@[reducible] def lookup_6_1_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40440
  | 5 => 7505
  | _ => fallback

@[reducible] def lookup_6_1_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 50561
  | _ => fallback

@[reducible] def lookup_6_1_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55781
  | 5 => 31550
  | 6 => 7255
  | _ => fallback

@[reducible] def lookup_6_1_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52355
  | 4 => 12918
  | _ => fallback

@[reducible] def lookup_6_1_5_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 38487
  | 3 => 8394
  | _ => fallback

@[reducible] def lookup_6_1_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51688
  | 5 => 19811
  | _ => fallback

@[reducible] def lookup_6_1_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33058
  | 4 => 5514
  | _ => fallback

@[reducible] def lookup_6_1_5_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 21196
  | _ => fallback

@[reducible] def lookup_6_1_5_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37060
  | _ => fallback

@[reducible] def lookup_6_1_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 51312
  | 3 => 21273
  | _ => fallback

@[reducible] def lookup_6_1_5_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 38523
  | 2 => 8140
  | _ => fallback

@[reducible] def lookup_6_1_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 39166
  | _ => fallback

@[reducible] def lookup_6_1_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51317
  | 5 => 21285
  | _ => fallback

@[reducible] def lookup_6_1_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52338
  | 6 => 21184
  | _ => fallback

@[reducible] def lookup_6_1_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34548
  | 5 => 6226
  | _ => fallback

@[reducible] def lookup_6_1_6_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 22680
  | _ => fallback

@[reducible] def lookup_6_1_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39128
  | _ => fallback

@[reducible] def lookup_6_1_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52931
  | 4 => 14136
  | _ => fallback

@[reducible] def lookup_6_1_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 40523
  | 3 => 7029
  | _ => fallback

@[reducible] def lookup_6_1_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40455
  | 4 => 7520
  | _ => fallback

@[reducible] def lookup_6_1_6_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 22668
  | _ => fallback

@[reducible] def lookup_6_1_7_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38605
  | _ => fallback

@[reducible] def lookup_6_1_7_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 38486
  | _ => fallback

@[reducible] def lookup_6_1_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52002
  | 5 => 22762
  | _ => fallback

@[reducible] def lookup_6_1_7_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39905
  | 4 => 9082
  | _ => fallback

@[reducible] def lookup_6_1_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41755
  | 5 => 8414
  | _ => fallback

@[reducible] def lookup_6_1_7_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24177
  | _ => fallback

@[reducible] def lookup_6_1_7_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24600
  | _ => fallback

@[reducible] def lookup_6_1_7_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 39871
  | 3 => 9360
  | _ => fallback

@[reducible] def lookup_6_2_2_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36991
  | _ => fallback

@[reducible] def lookup_6_2_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51146
  | 5 => 19167
  | _ => fallback

@[reducible] def lookup_6_2_2_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38325
  | _ => fallback

@[reducible] def lookup_6_2_2_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37039
  | _ => fallback

@[reducible] def lookup_6_2_2_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 20606
  | _ => fallback

@[reducible] def lookup_6_2_3_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 38418
  | _ => fallback

@[reducible] def lookup_6_2_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 38456
  | _ => fallback

@[reducible] def lookup_6_2_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52362
  | 6 => 21142
  | _ => fallback

@[reducible] def lookup_6_2_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41751
  | 5 => 8410
  | _ => fallback

@[reducible] def lookup_6_2_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 51306
  | _ => fallback

@[reducible] def lookup_6_2_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55986
  | 5 => 33066
  | 6 => 8138
  | _ => fallback

@[reducible] def lookup_6_2_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52953
  | 4 => 14132
  | _ => fallback

@[reducible] def lookup_6_2_3_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 39804
  | 3 => 9356
  | _ => fallback

@[reducible] def lookup_6_2_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52349
  | 5 => 21265
  | _ => fallback

@[reducible] def lookup_6_2_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34556
  | 4 => 6260
  | _ => fallback

@[reducible] def lookup_6_2_3_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 22623
  | _ => fallback

@[reducible] def lookup_6_2_3_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38464
  | _ => fallback

@[reducible] def lookup_6_2_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 51997
  | 3 => 22753
  | _ => fallback

@[reducible] def lookup_6_2_3_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 39840
  | 2 => 9080
  | _ => fallback

@[reducible] def lookup_6_2_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 51846
  | 7 => 20614
  | _ => fallback

@[reducible] def lookup_6_2_4_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39713
  | _ => fallback

@[reducible] def lookup_6_2_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 51991
  | _ => fallback

@[reducible] def lookup_6_2_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56160
  | 6 => 34564
  | 7 => 9074
  | _ => fallback

@[reducible] def lookup_6_2_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53496
  | 5 => 15400
  | _ => fallback

@[reducible] def lookup_6_2_4_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41055
  | 4 => 10381
  | _ => fallback

@[reducible] def lookup_6_2_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 39751
  | _ => fallback

@[reducible] def lookup_6_2_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50825
  | 6 => 15343
  | _ => fallback

@[reducible] def lookup_6_2_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56307
  | 4 => 33634
  | 5 => 2229
  | _ => fallback

@[reducible] def lookup_6_2_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 52486
  | 3 => 16714
  | 4 => 1259
  | _ => fallback

@[reducible] def lookup_6_2_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56158
  | 5 => 34563
  | 6 => 9078
  | _ => fallback

@[reducible] def lookup_6_2_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51550
  | 4 => 10025
  | 5 => 1009
  | _ => fallback

@[reducible] def lookup_6_2_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 36040
  | 3 => 2627
  | _ => fallback

@[reducible] def lookup_6_2_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 22089
  | _ => fallback

@[reducible] def lookup_6_2_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51845
  | 5 => 20613
  | _ => fallback

@[reducible] def lookup_6_2_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36031
  | 4 => 7070
  | _ => fallback

@[reducible] def lookup_6_2_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 52621
  | 2 => 16657
  | 3 => 1234
  | _ => fallback

@[reducible] def lookup_6_2_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 10080
  | _ => fallback

@[reducible] def lookup_6_2_4_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 22080
  | _ => fallback

@[reducible] def lookup_6_2_4_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 41091
  | 2 => 10085
  | _ => fallback

@[reducible] def lookup_6_2_5_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 38465
  | _ => fallback

@[reducible] def lookup_6_2_5_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 22081
  | _ => fallback

@[reducible] def lookup_6_2_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 52948
  | 7 => 22745
  | _ => fallback

@[reducible] def lookup_6_2_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36032
  | 6 => 7071
  | _ => fallback

@[reducible] def lookup_6_2_5_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24129
  | _ => fallback

@[reducible] def lookup_6_2_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56305
  | 6 => 36039
  | 7 => 10078
  | _ => fallback

@[reducible] def lookup_6_2_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52215
  | 5 => 11082
  | 6 => 1222
  | _ => fallback

@[reducible] def lookup_6_2_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37477
  | 4 => 3074
  | _ => fallback

@[reducible] def lookup_6_2_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 23583
  | _ => fallback

@[reducible] def lookup_6_2_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52959
  | 6 => 22611
  | _ => fallback

@[reducible] def lookup_6_2_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56425
  | 4 => 35119
  | 5 => 2615
  | _ => fallback

@[reducible] def lookup_6_2_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 53491
  | 3 => 12207
  | 4 => 577
  | _ => fallback

@[reducible] def lookup_6_2_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 39850
  | 2 => 7947
  | _ => fallback

@[reducible] def lookup_6_2_5_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38417
  | _ => fallback

@[reducible] def lookup_6_2_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53495
  | 4 => 15404
  | _ => fallback

@[reducible] def lookup_6_2_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 37484
  | 3 => 3062
  | _ => fallback

@[reducible] def lookup_6_2_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 24255
  | 2 => 1481
  | _ => fallback

@[reducible] def lookup_6_2_5_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39712
  | _ => fallback

@[reducible] def lookup_6_2_5_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 24117
  | _ => fallback

@[reducible] def lookup_6_2_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 11144
  | _ => fallback

@[reducible] def lookup_6_2_6_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 39849
  | _ => fallback

@[reducible] def lookup_6_2_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52626
  | 6 => 24264
  | _ => fallback

@[reducible] def lookup_6_2_6_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41177
  | 5 => 10087
  | _ => fallback

@[reducible] def lookup_6_2_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 52485
  | 7 => 22088
  | _ => fallback

@[reducible] def lookup_6_2_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37476
  | 6 => 7946
  | _ => fallback

@[reducible] def lookup_6_2_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53194
  | 4 => 18018
  | 5 => 1494
  | _ => fallback

@[reducible] def lookup_6_2_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 11146
  | _ => fallback

@[reducible] def lookup_6_2_6_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 39803
  | _ => fallback

@[reducible] def lookup_6_2_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53982
  | 5 => 16718
  | _ => fallback

@[reducible] def lookup_6_2_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38883
  | 4 => 3563
  | _ => fallback

@[reducible] def lookup_6_2_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 25782
  | 3 => 1780
  | _ => fallback

@[reducible] def lookup_6_2_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43014
  | 5 => 9377
  | _ => fallback

@[reducible] def lookup_6_2_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 53067
  | 3 => 18079
  | 4 => 1521
  | _ => fallback

@[reducible] def lookup_6_2_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 41188
  | 2 => 8882
  | _ => fallback

@[reducible] def lookup_6_2_6_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 41143
  | 3 => 10385
  | _ => fallback

@[reducible] def lookup_6_2_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 23590
  | _ => fallback

@[reducible] def lookup_6_2_7_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 23582
  | _ => fallback

@[reducible] def lookup_6_2_7_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42385
  | 5 => 11152
  | _ => fallback

@[reducible] def lookup_6_2_7_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41054
  | _ => fallback

@[reducible] def lookup_6_2_7_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 25639
  | _ => fallback

@[reducible] def lookup_6_2_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 12274
  | _ => fallback

@[reducible] def lookup_6_2_7_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42351
  | 4 => 11472
  | _ => fallback

@[reducible] def lookup_6_2_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 25102
  | _ => fallback

@[reducible] def lookup_6_3_1_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38389
  | _ => fallback

@[reducible] def lookup_6_3_1_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 22066
  | _ => fallback

@[reducible] def lookup_6_3_1_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39676
  | _ => fallback

@[reducible] def lookup_6_3_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 40525
  | _ => fallback

@[reducible] def lookup_6_3_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52008
  | 5 => 22776
  | _ => fallback

@[reducible] def lookup_6_3_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52939
  | 6 => 22660
  | _ => fallback

@[reducible] def lookup_6_3_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36024
  | 5 => 7034
  | _ => fallback

@[reducible] def lookup_6_3_2_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24191
  | _ => fallback

@[reducible] def lookup_6_3_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40488
  | _ => fallback

@[reducible] def lookup_6_3_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53476
  | 4 => 15409
  | _ => fallback

@[reducible] def lookup_6_3_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 41839
  | 3 => 7903
  | _ => fallback

@[reducible] def lookup_6_3_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41772
  | 4 => 8431
  | _ => fallback

@[reducible] def lookup_6_3_2_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 24168
  | _ => fallback

@[reducible] def lookup_6_3_3_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 39775
  | _ => fallback

@[reducible] def lookup_6_3_3_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 23568
  | _ => fallback

@[reducible] def lookup_6_3_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 53484
  | 7 => 24153
  | _ => fallback

@[reducible] def lookup_6_3_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37469
  | 6 => 7910
  | _ => fallback

@[reducible] def lookup_6_3_3_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 25653
  | _ => fallback

@[reducible] def lookup_6_3_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56428
  | 6 => 37485
  | 7 => 11142
  | _ => fallback

@[reducible] def lookup_6_3_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52821
  | 5 => 12206
  | 6 => 1473
  | _ => fallback

@[reducible] def lookup_6_3_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38876
  | 4 => 3577
  | _ => fallback

@[reducible] def lookup_6_3_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 25088
  | _ => fallback

@[reducible] def lookup_6_3_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53483
  | 6 => 24109
  | _ => fallback

@[reducible] def lookup_6_3_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56527
  | 4 => 36582
  | 5 => 3054
  | _ => fallback

@[reducible] def lookup_6_3_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 53973
  | 3 => 13391
  | 4 => 723
  | _ => fallback

@[reducible] def lookup_6_3_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 41115
  | 2 => 8847
  | _ => fallback

@[reducible] def lookup_6_3_3_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39774
  | _ => fallback

@[reducible] def lookup_6_3_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53964
  | 4 => 16723
  | _ => fallback

@[reducible] def lookup_6_3_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 38891
  | 3 => 3554
  | _ => fallback

@[reducible] def lookup_6_3_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 25677
  | 2 => 1771
  | _ => fallback

@[reducible] def lookup_6_3_3_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41018
  | _ => fallback

@[reducible] def lookup_6_3_3_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 25630
  | _ => fallback

@[reducible] def lookup_6_3_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 12272
  | _ => fallback

@[reducible] def lookup_6_3_4_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 41019
  | _ => fallback

@[reducible] def lookup_6_3_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 41805
  | _ => fallback

@[reducible] def lookup_6_3_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53965
  | 6 => 16728
  | _ => fallback

@[reducible] def lookup_6_3_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43103
  | 5 => 8839
  | _ => fallback

@[reducible] def lookup_6_3_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 53972
  | 7 => 25615
  | _ => fallback

@[reducible] def lookup_6_3_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56608
  | 5 => 38009
  | 6 => 3539
  | _ => fallback

@[reducible] def lookup_6_3_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54401
  | 4 => 14631
  | 5 => 896
  | _ => fallback

@[reducible] def lookup_6_3_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 42316
  | 3 => 9835
  | _ => fallback

@[reducible] def lookup_6_3_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 41840
  | _ => fallback

@[reducible] def lookup_6_3_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53371
  | 5 => 13385
  | 6 => 1756
  | _ => fallback

@[reducible] def lookup_6_3_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39398
  | 4 => 1380
  | _ => fallback

@[reducible] def lookup_6_3_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 18094
  | 3 => 1099
  | _ => fallback

@[reducible] def lookup_6_3_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37468
  | 5 => 7909
  | _ => fallback

@[reducible] def lookup_6_3_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 54408
  | 3 => 14624
  | 4 => 893
  | _ => fallback

@[reducible] def lookup_6_3_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 43069
  | 2 => 4093
  | _ => fallback

@[reducible] def lookup_6_3_4_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23567
  | _ => fallback

@[reducible] def lookup_6_3_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 43102
  | 3 => 8838
  | _ => fallback

@[reducible] def lookup_6_3_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 27151
  | 2 => 2094
  | _ => fallback

@[reducible] def lookup_6_3_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 43036
  | 7 => 9399
  | _ => fallback

@[reducible] def lookup_6_3_5_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 25694
  | _ => fallback

@[reducible] def lookup_6_3_5_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 41114
  | _ => fallback

@[reducible] def lookup_6_3_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54400
  | 6 => 18089
  | _ => fallback

@[reducible] def lookup_6_3_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40254
  | 5 => 4110
  | _ => fallback

@[reducible] def lookup_6_3_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27215
  | 4 => 2111
  | _ => fallback

@[reducible] def lookup_6_3_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38875
  | 6 => 8846
  | _ => fallback

@[reducible] def lookup_6_3_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54786
  | 4 => 15913
  | 5 => 1095
  | _ => fallback

@[reducible] def lookup_6_3_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 44249
  | 3 => 4700
  | _ => fallback

@[reducible] def lookup_6_3_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52637
  | 5 => 24289
  | _ => fallback

@[reducible] def lookup_6_3_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40239
  | 4 => 4135
  | _ => fallback

@[reducible] def lookup_6_3_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 19498
  | 3 => 1331
  | _ => fallback

@[reducible] def lookup_6_3_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 10430
  | _ => fallback

@[reducible] def lookup_6_3_5_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25719
  | _ => fallback

@[reducible] def lookup_6_3_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 42410
  | 2 => 9843
  | _ => fallback

@[reducible] def lookup_6_3_6_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 42315
  | _ => fallback

@[reducible] def lookup_6_3_6_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 27168
  | _ => fallback

@[reducible] def lookup_6_3_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 13458
  | _ => fallback

@[reducible] def lookup_6_3_6_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 25087
  | _ => fallback

@[reducible] def lookup_6_3_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44314
  | 5 => 9834
  | _ => fallback

@[reducible] def lookup_6_3_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28691
  | 4 => 2476
  | _ => fallback

@[reducible] def lookup_6_3_6_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 27193
  | _ => fallback

@[reducible] def lookup_6_3_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 43560
  | 3 => 10892
  | _ => fallback

@[reducible] def lookup_6_3_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 26623
  | _ => fallback

@[reducible] def lookup_6_4_1_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39985
  | _ => fallback

@[reducible] def lookup_6_4_1_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 39872
  | _ => fallback

@[reducible] def lookup_6_4_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52632
  | 5 => 24275
  | _ => fallback

@[reducible] def lookup_6_4_1_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41242
  | 4 => 10090
  | _ => fallback

@[reducible] def lookup_6_4_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43019
  | 5 => 9382
  | _ => fallback

@[reducible] def lookup_6_4_1_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25705
  | _ => fallback

@[reducible] def lookup_6_4_1_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26125
  | _ => fallback

@[reducible] def lookup_6_4_1_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 41210
  | 3 => 10390
  | _ => fallback

@[reducible] def lookup_6_4_2_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 41189
  | _ => fallback

@[reducible] def lookup_6_4_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53200
  | 6 => 25793
  | _ => fallback

@[reducible] def lookup_6_4_2_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42471
  | 5 => 11155
  | _ => fallback

@[reducible] def lookup_6_4_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 53068
  | 7 => 23591
  | _ => fallback

@[reducible] def lookup_6_4_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38884
  | 6 => 8883
  | _ => fallback

@[reducible] def lookup_6_4_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53710
  | 4 => 19423
  | 5 => 1795
  | _ => fallback

@[reducible] def lookup_6_4_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 12277
  | _ => fallback

@[reducible] def lookup_6_4_2_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 41144
  | _ => fallback

@[reducible] def lookup_6_4_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54415
  | 5 => 18084
  | _ => fallback

@[reducible] def lookup_6_4_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40247
  | 4 => 4121
  | _ => fallback

@[reducible] def lookup_6_4_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 27323
  | 3 => 2122
  | _ => fallback

@[reducible] def lookup_6_4_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44227
  | 5 => 10408
  | _ => fallback

@[reducible] def lookup_6_4_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 53593
  | 3 => 19488
  | 4 => 1824
  | _ => fallback

@[reducible] def lookup_6_4_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 42482
  | 2 => 9880
  | _ => fallback

@[reducible] def lookup_6_4_2_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 42439
  | 3 => 11477
  | _ => fallback

@[reducible] def lookup_6_4_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 25110
  | _ => fallback

@[reducible] def lookup_6_4_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 44232
  | 7 => 10413
  | _ => fallback

@[reducible] def lookup_6_4_3_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 27236
  | _ => fallback

@[reducible] def lookup_6_4_3_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 42411
  | _ => fallback

@[reducible] def lookup_6_4_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54787
  | 6 => 19493
  | _ => fallback

@[reducible] def lookup_6_4_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41564
  | 5 => 4721
  | _ => fallback

@[reducible] def lookup_6_4_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28761
  | 4 => 2497
  | _ => fallback

@[reducible] def lookup_6_4_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40240
  | 6 => 9844
  | _ => fallback

@[reducible] def lookup_6_4_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55130
  | 4 => 17251
  | 5 => 1333
  | _ => fallback

@[reducible] def lookup_6_4_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 45383
  | 3 => 5368
  | _ => fallback

@[reducible] def lookup_6_4_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53205
  | 5 => 25805
  | _ => fallback

@[reducible] def lookup_6_4_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41557
  | 4 => 4733
  | _ => fallback

@[reducible] def lookup_6_4_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 20940
  | 3 => 1606
  | _ => fallback

@[reducible] def lookup_6_4_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 11505
  | _ => fallback

@[reducible] def lookup_6_4_3_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27248
  | _ => fallback

@[reducible] def lookup_6_4_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 43653
  | 2 => 10902
  | _ => fallback

@[reducible] def lookup_6_4_4_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 27661
  | _ => fallback

@[reducible] def lookup_6_4_4_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42502
  | 6 => 11482
  | _ => fallback

@[reducible] def lookup_6_4_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 45378
  | 7 => 11500
  | _ => fallback

@[reducible] def lookup_6_4_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54064
  | 5 => 20935
  | 6 => 2168
  | _ => fallback

@[reducible] def lookup_6_4_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43721
  | 4 => 10938
  | _ => fallback

@[reducible] def lookup_6_4_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53715
  | 6 => 27335
  | _ => fallback

@[reducible] def lookup_6_4_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42828
  | 5 => 5391
  | _ => fallback

@[reducible] def lookup_6_4_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 22407
  | 4 => 1920
  | _ => fallback

@[reducible] def lookup_6_4_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 12637
  | _ => fallback

@[reducible] def lookup_6_4_4_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41317
  | _ => fallback

@[reducible] def lookup_6_4_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54172
  | 4 => 20867
  | 5 => 2138
  | _ => fallback

@[reducible] def lookup_6_4_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 46471
  | 3 => 6098
  | _ => fallback

@[reducible] def lookup_6_4_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 29202
  | 2 => 2557
  | _ => fallback

@[reducible] def lookup_6_4_4_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42532
  | 4 => 11159
  | _ => fallback

@[reducible] def lookup_6_4_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 28871
  | 3 => 2509
  | _ => fallback

@[reducible] def lookup_6_4_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 12656
  | _ => fallback

@[reducible] def lookup_6_4_5_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43680
  | 6 => 12632
  | _ => fallback

@[reducible] def lookup_6_4_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26645
  | _ => fallback

@[reducible] def lookup_6_4_5_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 28784
  | _ => fallback

@[reducible] def lookup_6_4_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44840
  | 4 => 12026
  | _ => fallback

@[reducible] def lookup_6_4_5_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43710
  | 5 => 12288
  | _ => fallback

@[reducible] def lookup_6_4_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30307
  | 4 => 2932
  | _ => fallback

@[reducible] def lookup_6_4_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 13842
  | _ => fallback

@[reducible] def lookup_6_4_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 13465
  | _ => fallback

@[reducible] def lookup_6_5_1_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 25103
  | _ => fallback

@[reducible] def lookup_6_5_1_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43628
  | 5 => 12284
  | _ => fallback

@[reducible] def lookup_6_5_1_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42352
  | _ => fallback

@[reducible] def lookup_6_5_1_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 27179
  | _ => fallback

@[reducible] def lookup_6_5_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 13461
  | _ => fallback

@[reducible] def lookup_6_5_1_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43596
  | 4 => 12627
  | _ => fallback

@[reducible] def lookup_6_5_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 26638
  | _ => fallback

@[reducible] def lookup_6_5_2_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 43561
  | _ => fallback

@[reducible] def lookup_6_5_2_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 28712
  | _ => fallback

@[reducible] def lookup_6_5_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 14703
  | _ => fallback

@[reducible] def lookup_6_5_2_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 26624
  | _ => fallback

@[reducible] def lookup_6_5_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45465
  | 5 => 10893
  | _ => fallback

@[reducible] def lookup_6_5_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30236
  | 4 => 2909
  | _ => fallback

@[reducible] def lookup_6_5_2_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28724
  | _ => fallback

@[reducible] def lookup_6_5_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 44751
  | 3 => 12016
  | _ => fallback

@[reducible] def lookup_6_5_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 28168
  | _ => fallback

@[reducible] def lookup_6_5_3_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44785
  | 6 => 13837
  | _ => fallback

@[reducible] def lookup_6_5_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28182
  | _ => fallback

@[reducible] def lookup_6_5_3_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 30259
  | _ => fallback

@[reducible] def lookup_6_5_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45880
  | 4 => 13198
  | _ => fallback

@[reducible] def lookup_6_5_3_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44815
  | 5 => 13473
  | _ => fallback

@[reducible] def lookup_6_5_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31767
  | 4 => 3396
  | _ => fallback

@[reducible] def lookup_6_5_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 15103
  | _ => fallback

@[reducible] def lookup_6_5_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 14707
  | _ => fallback

@[reducible] def lookup_6_5_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29716
  | _ => fallback

@[reducible] def lookup_6_5_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 15996
  | _ => fallback

@[reducible] def lookup_7_0_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38194
  | _ => fallback

@[reducible] def lookup_7_0_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20598
  | _ => fallback

@[reducible] def lookup_7_0_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 22058
  | _ => fallback

@[reducible] def lookup_7_0_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 39538
  | _ => fallback

@[reducible] def lookup_7_0_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 23552
  | _ => fallback

@[reducible] def lookup_7_1_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 39583
  | _ => fallback

@[reducible] def lookup_7_1_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 22073
  | _ => fallback

@[reducible] def lookup_7_1_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40927
  | _ => fallback

@[reducible] def lookup_7_1_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 40965
  | _ => fallback

@[reducible] def lookup_7_1_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49172
  | 5 => 22564
  | _ => fallback

@[reducible] def lookup_7_1_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42226
  | 4 => 11468
  | _ => fallback

@[reducible] def lookup_7_1_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 39388
  | 5 => 10083
  | _ => fallback

@[reducible] def lookup_7_1_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24066
  | _ => fallback

@[reducible] def lookup_7_1_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23574
  | _ => fallback

@[reducible] def lookup_7_1_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 42262
  | 3 => 11150
  | _ => fallback

@[reducible] def lookup_7_1_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 23575
  | _ => fallback

@[reducible] def lookup_7_1_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40729
  | 6 => 11136
  | _ => fallback

@[reducible] def lookup_7_1_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 25584
  | _ => fallback

@[reducible] def lookup_7_1_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50022
  | 5 => 24054
  | _ => fallback

@[reducible] def lookup_7_1_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41986
  | 4 => 7941
  | _ => fallback

@[reducible] def lookup_7_1_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 25095
  | _ => fallback

@[reducible] def lookup_7_1_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40926
  | _ => fallback

@[reducible] def lookup_7_1_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25572
  | _ => fallback

@[reducible] def lookup_7_1_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 12265
  | _ => fallback

@[reducible] def lookup_7_1_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 25094
  | _ => fallback

@[reducible] def lookup_7_1_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43505
  | 5 => 12281
  | _ => fallback

@[reducible] def lookup_7_1_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42225
  | _ => fallback

@[reducible] def lookup_7_1_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 27105
  | _ => fallback

@[reducible] def lookup_7_1_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 13450
  | _ => fallback

@[reducible] def lookup_7_1_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43471
  | 4 => 12622
  | _ => fallback

@[reducible] def lookup_7_1_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 26630
  | _ => fallback

@[reducible] def lookup_7_2_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 23560
  | _ => fallback

@[reducible] def lookup_7_2_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40882
  | _ => fallback

@[reducible] def lookup_7_2_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25072
  | _ => fallback

@[reducible] def lookup_7_2_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 25080
  | _ => fallback

@[reducible] def lookup_7_2_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42027
  | 6 => 12263
  | _ => fallback

@[reducible] def lookup_7_2_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 27119
  | _ => fallback

@[reducible] def lookup_7_2_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50810
  | 5 => 25564
  | _ => fallback

@[reducible] def lookup_7_2_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43237
  | 4 => 8875
  | _ => fallback

@[reducible] def lookup_7_2_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 26616
  | _ => fallback

@[reducible] def lookup_7_2_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42181
  | _ => fallback

@[reducible] def lookup_7_2_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27096
  | _ => fallback

@[reducible] def lookup_7_2_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 13448
  | _ => fallback

@[reducible] def lookup_7_2_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 42182
  | _ => fallback

@[reducible] def lookup_7_2_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 26608
  | _ => fallback

@[reducible] def lookup_7_2_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51531
  | 6 => 27081
  | _ => fallback

@[reducible] def lookup_7_2_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44433
  | 5 => 9871
  | _ => fallback

@[reducible] def lookup_7_2_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28153
  | _ => fallback

@[reducible] def lookup_7_2_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43270
  | 6 => 13442
  | _ => fallback

@[reducible] def lookup_7_2_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52176
  | 4 => 18198
  | 5 => 2061
  | _ => fallback

@[reducible] def lookup_7_2_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 43429
  | 3 => 10928
  | _ => fallback

@[reducible] def lookup_7_2_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 25079
  | _ => fallback

@[reducible] def lookup_7_2_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44409
  | 4 => 9845
  | _ => fallback

@[reducible] def lookup_7_2_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 28618
  | 3 => 2439
  | _ => fallback

@[reducible] def lookup_7_2_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 26607
  | _ => fallback

@[reducible] def lookup_7_2_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 14683
  | _ => fallback

@[reducible] def lookup_7_2_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 43428
  | _ => fallback

@[reducible] def lookup_7_2_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 28635
  | _ => fallback

@[reducible] def lookup_7_2_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 14690
  | _ => fallback

@[reducible] def lookup_7_2_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 26615
  | _ => fallback

@[reducible] def lookup_7_2_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45527
  | 5 => 10895
  | _ => fallback

@[reducible] def lookup_7_2_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30156
  | 4 => 2865
  | _ => fallback

@[reducible] def lookup_7_2_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28660
  | _ => fallback

@[reducible] def lookup_7_2_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 44622
  | 3 => 12018
  | _ => fallback

@[reducible] def lookup_7_2_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 28160
  | _ => fallback

@[reducible] def lookup_7_2_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 28152
  | _ => fallback

@[reducible] def lookup_7_2_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 15972
  | _ => fallback

@[reducible] def lookup_7_2_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 29701
  | _ => fallback

@[reducible] def lookup_7_3_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 26631
  | _ => fallback

@[reducible] def lookup_7_3_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44697
  | 5 => 13469
  | _ => fallback

@[reducible] def lookup_7_3_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43472
  | _ => fallback

@[reducible] def lookup_7_3_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28646
  | _ => fallback

@[reducible] def lookup_7_3_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 14693
  | _ => fallback

@[reducible] def lookup_7_3_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44665
  | 4 => 13832
  | _ => fallback

@[reducible] def lookup_7_3_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 28175
  | _ => fallback

@[reducible] def lookup_7_3_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 44623
  | _ => fallback

@[reducible] def lookup_7_3_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 30177
  | _ => fallback

@[reducible] def lookup_7_3_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 15981
  | _ => fallback

@[reducible] def lookup_7_3_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 28161
  | _ => fallback

@[reducible] def lookup_7_3_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46556
  | 5 => 12017
  | _ => fallback

@[reducible] def lookup_7_3_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31684
  | 4 => 3346
  | _ => fallback

@[reducible] def lookup_7_3_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30189
  | _ => fallback

@[reducible] def lookup_7_3_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 45756
  | 3 => 13199
  | _ => fallback

@[reducible] def lookup_7_3_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 29709
  | _ => fallback

@[reducible] def lookup_7_3_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45797
  | 6 => 15098
  | _ => fallback

@[reducible] def lookup_7_3_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29723
  | _ => fallback

@[reducible] def lookup_7_3_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 31707
  | _ => fallback

@[reducible] def lookup_7_3_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46828
  | 4 => 14437
  | _ => fallback

@[reducible] def lookup_7_3_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45827
  | 5 => 14715
  | _ => fallback

@[reducible] def lookup_7_3_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33199
  | 4 => 3883
  | _ => fallback

@[reducible] def lookup_7_3_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 16411
  | _ => fallback

@[reducible] def lookup_7_3_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 15985
  | _ => fallback

@[reducible] def lookup_7_3_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31249
  | _ => fallback

@[reducible] def lookup_7_3_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 17322
  | _ => fallback

@[reducible] def lookup_7_4_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 29702
  | _ => fallback

@[reducible] def lookup_7_4_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 17311
  | _ => fallback

@[reducible] def lookup_7_4_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31242
  | _ => fallback

@[reducible] def lookup_7_4_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32769
  | _ => fallback

@[reducible] def lookup_7_4_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 18696
  | _ => fallback

@[reducible] def lookup_1_6_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_6_4_4_4 c0 fallback
  | 5 => lookup_1_6_4_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_6_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_6_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_6_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_6_5_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_6_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_1_6_5_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_7_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_1_7_3_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_7_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_7_3_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_7_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_7_4_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_7_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_1_7_4_4_3 c0 fallback
  | 4 => lookup_1_7_4_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_2_4_4_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_4_4_5_5 c0 fallback
  | 6 => lookup_2_4_4_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_4_4_6_4 c0 fallback
  | 5 => lookup_2_4_4_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_4_5_3_5 c0 fallback
  | 6 => lookup_2_4_5_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_4_5_4_4 c0 fallback
  | 5 => lookup_2_4_5_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_4_5_5_3 c0 fallback
  | 4 => lookup_2_4_5_5_4 c0 fallback
  | 5 => lookup_2_4_5_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_5_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_4_5_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_4_6_2_4 c0 fallback
  | 5 => lookup_2_4_6_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_4_6_3_3 c0 fallback
  | 4 => lookup_2_4_6_3_4 c0 fallback
  | 5 => lookup_2_4_6_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_4_6_4_2 c0 fallback
  | 3 => lookup_2_4_6_4_3 c0 fallback
  | 4 => lookup_2_4_6_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_4_6_5_2 c0 fallback
  | 3 => lookup_2_4_6_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_4_7_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_4_7_3_2 c0 fallback
  | 3 => lookup_2_4_7_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_2_5_3_4_6 c0 fallback
  | 7 => lookup_2_5_3_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_5_3_5_5 c0 fallback
  | 6 => lookup_2_5_3_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_5_3_6_4 c0 fallback
  | 5 => lookup_2_5_3_6_5 c0 fallback
  | 6 => lookup_2_5_3_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_3_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_5_3_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_5_4_3_5 c0 fallback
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
  | 3 => lookup_2_5_4_5_3 c0 fallback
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
  | 4 => lookup_2_5_5_2_4 c0 fallback
  | 5 => lookup_2_5_5_2_5 c0 fallback
  | 6 => lookup_2_5_5_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_5_5_3_3 c0 fallback
  | 4 => lookup_2_5_5_3_4 c0 fallback
  | 5 => lookup_2_5_5_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_5_5_4_2 c0 fallback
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

@[reducible] def lookup_2_5_5_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_5_5_6_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_5_6_1_4 c0 fallback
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
  | 1 => lookup_2_5_6_4_1 c0 fallback
  | 2 => lookup_2_5_6_4_2 c0 fallback
  | 3 => lookup_2_5_6_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_5_7_2_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_2_6_2_4_6 c0 fallback
  | 7 => lookup_2_6_2_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_6_2_5_5 c0 fallback
  | 6 => lookup_2_6_2_5_6 c0 fallback
  | 7 => lookup_2_6_2_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_6_2_6_4 c0 fallback
  | 5 => lookup_2_6_2_6_5 c0 fallback
  | 6 => lookup_2_6_2_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_6_2_7_4 c0 fallback
  | 5 => lookup_2_6_2_7_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_6_3_3_5 c0 fallback
  | 6 => lookup_2_6_3_3_6 c0 fallback
  | 7 => lookup_2_6_3_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_6_3_4_4 c0 fallback
  | 5 => lookup_2_6_3_4_5 c0 fallback
  | 6 => lookup_2_6_3_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_6_3_5_3 c0 fallback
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

@[reducible] def lookup_2_6_3_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_6_3_7_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_6_4_2_4 c0 fallback
  | 5 => lookup_2_6_4_2_5 c0 fallback
  | 6 => lookup_2_6_4_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_6_4_3_3 c0 fallback
  | 4 => lookup_2_6_4_3_4 c0 fallback
  | 5 => lookup_2_6_4_3_5 c0 fallback
  | 6 => lookup_2_6_4_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_6_4_4_2 c0 fallback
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

@[reducible] def lookup_2_6_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_6_5_1_4 c0 fallback
  | 5 => lookup_2_6_5_1_5 c0 fallback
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
  | 1 => lookup_2_6_5_4_1 c0 fallback
  | 2 => lookup_2_6_5_4_2 c0 fallback
  | 3 => lookup_2_6_5_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_2_6_5_5_1 c0 fallback
  | 2 => lookup_2_6_5_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_6_6_1_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_6_6_2_2 c0 fallback
  | 3 => lookup_2_6_6_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_2_6_6_3_1 c0 fallback
  | 2 => lookup_2_6_6_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_2_7_1_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_7_1_6_5 c0 fallback
  | 6 => lookup_2_7_1_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_2_7_2_3_6 c0 fallback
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
  | 3 => lookup_2_7_2_6_3 c0 fallback
  | 4 => lookup_2_7_2_6_4 c0 fallback
  | 5 => lookup_2_7_2_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_7_3_2_5 c0 fallback
  | 6 => lookup_2_7_3_2_6 c0 fallback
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
  | 2 => lookup_2_7_3_5_2 c0 fallback
  | 3 => lookup_2_7_3_5_3 c0 fallback
  | 4 => lookup_2_7_3_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_7_3_6_2 c0 fallback
  | 3 => lookup_2_7_3_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_7_4_2_3 c0 fallback
  | 4 => lookup_2_7_4_2_4 c0 fallback
  | 5 => lookup_2_7_4_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_7_4_3_2 c0 fallback
  | 3 => lookup_2_7_4_3_3 c0 fallback
  | 4 => lookup_2_7_4_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_7_4_4_2 c0 fallback
  | 3 => lookup_2_7_4_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_7_4_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_7_5_2_2 c0 fallback
  | 3 => lookup_2_7_5_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_7_5_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_8_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_8_1_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_8_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_8_2_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_8_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_8_2_4_4 c0 fallback
  | 5 => lookup_2_8_2_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_8_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_8_2_5_3 c0 fallback
  | 4 => lookup_2_8_2_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_8_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_8_3_3_3 c0 fallback
  | 4 => lookup_2_8_3_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_8_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_8_3_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_2_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_2_6_4_4 c0 fallback
  | 5 => lookup_3_2_6_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_2_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_2_6_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_2_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_2_7_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_2_7_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_2_7_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_3_4_4_6 c0 fallback
  | 7 => lookup_3_3_4_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_3_4_5_5 c0 fallback
  | 6 => lookup_3_3_4_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_3_4_6_4 c0 fallback
  | 5 => lookup_3_3_4_6_5 c0 fallback
  | 6 => lookup_3_3_4_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_4_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_3_4_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_3_5_3_5 c0 fallback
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
  | 3 => lookup_3_3_5_5_3 c0 fallback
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
  | 4 => lookup_3_3_6_2_4 c0 fallback
  | 5 => lookup_3_3_6_2_5 c0 fallback
  | 6 => lookup_3_3_6_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_3_6_3_3 c0 fallback
  | 4 => lookup_3_3_6_3_4 c0 fallback
  | 5 => lookup_3_3_6_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_3_6_4_2 c0 fallback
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

@[reducible] def lookup_3_3_6_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_3_6_6_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_7_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_3_7_1_4 c0 fallback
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
  | 1 => lookup_3_3_7_4_1 c0 fallback
  | 2 => lookup_3_3_7_4_2 c0 fallback
  | 3 => lookup_3_3_7_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_8_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_3_8_2_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_4_2_6_6 c0 fallback
  | 7 => lookup_3_4_2_6_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_4_2_7_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_4_3_4_6 c0 fallback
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
  | 4 => lookup_3_4_3_6_4 c0 fallback
  | 5 => lookup_3_4_3_6_5 c0 fallback
  | 6 => lookup_3_4_3_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_3_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_4_3_7_4 c0 fallback
  | 5 => lookup_3_4_3_7_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_4_4_2_6 c0 fallback
  | 7 => lookup_3_4_4_2_7 c0 fallback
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
  | 2 => lookup_3_4_4_6_2 c0 fallback
  | 3 => lookup_3_4_4_6_3 c0 fallback
  | 4 => lookup_3_4_4_6_4 c0 fallback
  | 5 => lookup_3_4_4_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_4_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_4_4_7_2 c0 fallback
  | 3 => lookup_3_4_4_7_3 c0 fallback
  | 4 => lookup_3_4_4_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_4_5_1_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_4_5_2_4 c0 fallback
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
  | 2 => lookup_3_4_5_4_2 c0 fallback
  | 3 => lookup_3_4_5_4_3 c0 fallback
  | 4 => lookup_3_4_5_4_4 c0 fallback
  | 5 => lookup_3_4_5_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_4_5_5_2 c0 fallback
  | 3 => lookup_3_4_5_5_3 c0 fallback
  | 4 => lookup_3_4_5_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_5_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_4_5_6_1 c0 fallback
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
  | 2 => lookup_3_4_6_2_2 c0 fallback
  | 3 => lookup_3_4_6_2_3 c0 fallback
  | 4 => lookup_3_4_6_2_4 c0 fallback
  | 5 => lookup_3_4_6_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_4_6_3_2 c0 fallback
  | 3 => lookup_3_4_6_3_3 c0 fallback
  | 4 => lookup_3_4_6_3_4 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_3_4_7_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_4_7_1_2 c0 fallback
  | 3 => lookup_3_4_7_1_3 c0 fallback
  | 4 => lookup_3_4_7_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_4_7_2_1 c0 fallback
  | 2 => lookup_3_4_7_2_2 c0 fallback
  | 3 => lookup_3_4_7_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_4_7_3_1 c0 fallback
  | 2 => lookup_3_4_7_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_7_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_4_7_4_1 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_3_5_1_6_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_1_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_5_1_7_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_5_2_4_6 c0 fallback
  | 7 => lookup_3_5_2_4_7 c0 fallback
  | 8 => lookup_3_5_2_4_8 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_5_2_5_5 c0 fallback
  | 6 => lookup_3_5_2_5_6 c0 fallback
  | 7 => lookup_3_5_2_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_5_2_6_4 c0 fallback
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

@[reducible] def lookup_3_5_2_8 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_5_2_8_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_3_5_3_2_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_5_3_3_5 c0 fallback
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
  | 3 => lookup_3_5_3_5_3 c0 fallback
  | 4 => lookup_3_5_3_5_4 c0 fallback
  | 5 => lookup_3_5_3_5_5 c0 fallback
  | 6 => lookup_3_5_3_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_5_3_6_3 c0 fallback
  | 4 => lookup_3_5_3_6_4 c0 fallback
  | 5 => lookup_3_5_3_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_3_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_5_3_7_2 c0 fallback
  | 3 => lookup_3_5_3_7_3 c0 fallback
  | 4 => lookup_3_5_3_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_4_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_5_4_1_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_5_4_2_4 c0 fallback
  | 5 => lookup_3_5_4_2_5 c0 fallback
  | 6 => lookup_3_5_4_2_6 c0 fallback
  | 7 => lookup_3_5_4_2_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_5_4_3_3 c0 fallback
  | 4 => lookup_3_5_4_3_4 c0 fallback
  | 5 => lookup_3_5_4_3_5 c0 fallback
  | 6 => lookup_3_5_4_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_5_4_4_2 c0 fallback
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
  | 1 => lookup_3_5_4_6_1 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_3_5_6_0 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_5_6_0_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_5_6_1_2 c0 fallback
  | 3 => lookup_3_5_6_1_3 c0 fallback
  | 4 => lookup_3_5_6_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_5_6_2_1 c0 fallback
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
  | 0 => lookup_3_5_6_4_0 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_3_6_1_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_3_6_1_4_7 c0 fallback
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
  | 4 => lookup_3_6_1_7_4 c0 fallback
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
  | 4 => lookup_3_6_2_4_4 c0 fallback
  | 5 => lookup_3_6_2_4_5 c0 fallback
  | 6 => lookup_3_6_2_4_6 c0 fallback
  | 7 => lookup_3_6_2_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_6_2_5_4 c0 fallback
  | 5 => lookup_3_6_2_5_5 c0 fallback
  | 6 => lookup_3_6_2_5_6 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_3_6_4_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_6_4_1_4 c0 fallback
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
  | 1 => lookup_3_6_4_4_1 c0 fallback
  | 2 => lookup_3_6_4_4_2 c0 fallback
  | 3 => lookup_3_6_4_4_3 c0 fallback
  | 4 => lookup_3_6_4_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_6_4_5_1 c0 fallback
  | 2 => lookup_3_6_4_5_2 c0 fallback
  | 3 => lookup_3_6_4_5_3 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_3_6_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_6_5_4_1 c0 fallback
  | 2 => lookup_3_6_5_4_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_6_6_1_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_6_6_2_1 c0 fallback
  | 2 => lookup_3_6_6_2_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_0_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_7_0_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_1_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_7_1_4_5 c0 fallback
  | 6 => lookup_3_7_1_4_6 c0 fallback
  | 7 => lookup_3_7_1_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_7_1_5_4 c0 fallback
  | 5 => lookup_3_7_1_5_5 c0 fallback
  | 6 => lookup_3_7_1_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_7_1_6_4 c0 fallback
  | 5 => lookup_3_7_1_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_1_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_7_1_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_2_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_7_2_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_7_2_3_4 c0 fallback
  | 5 => lookup_3_7_2_3_5 c0 fallback
  | 6 => lookup_3_7_2_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_7_2_4_3 c0 fallback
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
  | 2 => lookup_3_7_2_6_2 c0 fallback
  | 3 => lookup_3_7_2_6_3 c0 fallback
  | 4 => lookup_3_7_2_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_7_3_2_4 c0 fallback
  | 5 => lookup_3_7_3_2_5 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_3_7_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_7_3_5_2 c0 fallback
  | 3 => lookup_3_7_3_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_4_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_7_4_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_7_4_2_2 c0 fallback
  | 3 => lookup_3_7_4_2_3 c0 fallback
  | 4 => lookup_3_7_4_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_7_4_3_2 c0 fallback
  | 3 => lookup_3_7_4_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_7_4_4_1 c0 fallback
  | 2 => lookup_3_7_4_4_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_8_1_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_8_1_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_8_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_8_1_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_8_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_8_2_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_8_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_8_2_4_3 c0 fallback
  | 4 => lookup_3_8_2_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_1_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_1_6_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_1_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_1_6_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_1_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_1_7_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_1_7_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_1_7_4_3 c0 fallback
  | 4 => lookup_4_1_7_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_2_4_4_6 c0 fallback
  | 7 => lookup_4_2_4_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_2_4_5_5 c0 fallback
  | 6 => lookup_4_2_4_5_6 c0 fallback
  | 7 => lookup_4_2_4_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_2_4_6_4 c0 fallback
  | 5 => lookup_4_2_4_6_5 c0 fallback
  | 6 => lookup_4_2_4_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_4_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_2_4_7_4 c0 fallback
  | 5 => lookup_4_2_4_7_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_2_5_3_5 c0 fallback
  | 6 => lookup_4_2_5_3_6 c0 fallback
  | 7 => lookup_4_2_5_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_2_5_4_4 c0 fallback
  | 5 => lookup_4_2_5_4_5 c0 fallback
  | 6 => lookup_4_2_5_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_2_5_5_3 c0 fallback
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

@[reducible] def lookup_4_2_5_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_2_5_7_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_2_6_2_4 c0 fallback
  | 5 => lookup_4_2_6_2_5 c0 fallback
  | 6 => lookup_4_2_6_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_2_6_3_3 c0 fallback
  | 4 => lookup_4_2_6_3_4 c0 fallback
  | 5 => lookup_4_2_6_3_5 c0 fallback
  | 6 => lookup_4_2_6_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_2_6_4_2 c0 fallback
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

@[reducible] def lookup_4_2_7_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_2_7_1_4 c0 fallback
  | 5 => lookup_4_2_7_1_5 c0 fallback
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
  | 1 => lookup_4_2_7_4_1 c0 fallback
  | 2 => lookup_4_2_7_4_2 c0 fallback
  | 3 => lookup_4_2_7_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_7_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_2_7_5_1 c0 fallback
  | 2 => lookup_4_2_7_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_8_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_2_8_1_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_8_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_2_8_2_2 c0 fallback
  | 3 => lookup_4_2_8_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_8_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_2_8_3_1 c0 fallback
  | 2 => lookup_4_2_8_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_4_3_2_6_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_3_2_7_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_3_3_4_6 c0 fallback
  | 7 => lookup_4_3_3_4_7 c0 fallback
  | 8 => lookup_4_3_3_4_8 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_3_3_5_5 c0 fallback
  | 6 => lookup_4_3_3_5_6 c0 fallback
  | 7 => lookup_4_3_3_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_3_3_6_4 c0 fallback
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

@[reducible] def lookup_4_3_3_8 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_3_3_8_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_4_3_4_2_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_3_4_3_5 c0 fallback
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
  | 3 => lookup_4_3_4_5_3 c0 fallback
  | 4 => lookup_4_3_4_5_4 c0 fallback
  | 5 => lookup_4_3_4_5_5 c0 fallback
  | 6 => lookup_4_3_4_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_3_4_6_3 c0 fallback
  | 4 => lookup_4_3_4_6_4 c0 fallback
  | 5 => lookup_4_3_4_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_4_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_3_4_7_2 c0 fallback
  | 3 => lookup_4_3_4_7_3 c0 fallback
  | 4 => lookup_4_3_4_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_3_5_1_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_3_5_2_4 c0 fallback
  | 5 => lookup_4_3_5_2_5 c0 fallback
  | 6 => lookup_4_3_5_2_6 c0 fallback
  | 7 => lookup_4_3_5_2_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_3_5_3_3 c0 fallback
  | 4 => lookup_4_3_5_3_4 c0 fallback
  | 5 => lookup_4_3_5_3_5 c0 fallback
  | 6 => lookup_4_3_5_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_3_5_4_2 c0 fallback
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
  | 1 => lookup_4_3_5_6_1 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_4_3_7_0 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_3_7_0_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_7_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_3_7_1_2 c0 fallback
  | 3 => lookup_4_3_7_1_3 c0 fallback
  | 4 => lookup_4_3_7_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_3_7_2_1 c0 fallback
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
  | 0 => lookup_4_3_7_4_0 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_4_4_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_4_4_1_6_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_1_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_4_1_7_6 c0 fallback
  | 7 => lookup_4_4_1_7_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_4_2_4_6 c0 fallback
  | 7 => lookup_4_4_2_4_7 c0 fallback
  | 8 => lookup_4_4_2_4_8 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_4_2_5_5 c0 fallback
  | 6 => lookup_4_4_2_5_6 c0 fallback
  | 7 => lookup_4_4_2_5_7 c0 fallback
  | 8 => lookup_4_4_2_5_8 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_4_2_6_4 c0 fallback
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

@[reducible] def lookup_4_4_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_4_4_3_2_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_4_3_3_5 c0 fallback
  | 6 => lookup_4_4_3_3_6 c0 fallback
  | 7 => lookup_4_4_3_3_7 c0 fallback
  | 8 => lookup_4_4_3_3_8 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_4_3_4_4 c0 fallback
  | 5 => lookup_4_4_3_4_5 c0 fallback
  | 6 => lookup_4_4_3_4_6 c0 fallback
  | 7 => lookup_4_4_3_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_4_3_5_3 c0 fallback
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
  | 2 => lookup_4_4_3_7_2 c0 fallback
  | 3 => lookup_4_4_3_7_3 c0 fallback
  | 4 => lookup_4_4_3_7_4 c0 fallback
  | 5 => lookup_4_4_3_7_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_3_8 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_4_3_8_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_4_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_4_4_1_6 c0 fallback
  | 7 => lookup_4_4_4_1_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_4_4_2_4 c0 fallback
  | 5 => lookup_4_4_4_2_5 c0 fallback
  | 6 => lookup_4_4_4_2_6 c0 fallback
  | 7 => lookup_4_4_4_2_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_4_4_3_3 c0 fallback
  | 4 => lookup_4_4_4_3_4 c0 fallback
  | 5 => lookup_4_4_4_3_5 c0 fallback
  | 6 => lookup_4_4_4_3_6 c0 fallback
  | 7 => lookup_4_4_4_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_4_4_4_2 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_4_4_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_4_4_6_1 c0 fallback
  | 2 => lookup_4_4_4_6_2 c0 fallback
  | 3 => lookup_4_4_4_6_3 c0 fallback
  | 4 => lookup_4_4_4_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_4_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_4_4_7_1 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_4_4_6_0 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_4_6_0_4 c0 fallback
  | 5 => lookup_4_4_6_0_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_4_6_1_2 c0 fallback
  | 3 => lookup_4_4_6_1_3 c0 fallback
  | 4 => lookup_4_4_6_1_4 c0 fallback
  | 5 => lookup_4_4_6_1_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_4_6_2_1 c0 fallback
  | 2 => lookup_4_4_6_2_2 c0 fallback
  | 3 => lookup_4_4_6_2_3 c0 fallback
  | 4 => lookup_4_4_6_2_4 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_4_4_7_0 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_4_7_0_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_7_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_4_7_1_1 c0 fallback
  | 2 => lookup_4_4_7_1_2 c0 fallback
  | 3 => lookup_4_4_7_1_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_4_7_2_1 c0 fallback
  | 2 => lookup_4_4_7_2_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 0 => lookup_4_4_7_3_0 c0 fallback
  | 1 => lookup_4_4_7_3_1 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_1_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_4_5_1_4_7 c0 fallback
  | 8 => lookup_4_5_1_4_8 c0 fallback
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
  | 4 => lookup_4_5_1_7_4 c0 fallback
  | 5 => lookup_4_5_1_7_5 c0 fallback
  | 6 => lookup_4_5_1_7_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_1_8 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_5_1_8_4 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_4_5_4_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_5_4_1_4 c0 fallback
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
  | 1 => lookup_4_5_4_4_1 c0 fallback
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
  | 4 => lookup_4_5_5_0_4 c0 fallback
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
  | 0 => lookup_4_5_5_4_0 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_4_5_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_5_6_1_2 c0 fallback
  | 3 => lookup_4_5_6_1_3 c0 fallback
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

@[reducible] def lookup_4_6_0_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_4_6_0_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_0_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_6_0_6_6 c0 fallback
  | 7 => lookup_4_6_0_6_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_0_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_6_0_7_5 c0 fallback
  | 6 => lookup_4_6_0_7_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_1_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_4_6_1_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_1_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_6_1_4_5 c0 fallback
  | 6 => lookup_4_6_1_4_6 c0 fallback
  | 7 => lookup_4_6_1_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_6_1_5_4 c0 fallback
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
  | 3 => lookup_4_6_1_7_3 c0 fallback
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
  | 4 => lookup_4_6_2_3_4 c0 fallback
  | 5 => lookup_4_6_2_3_5 c0 fallback
  | 6 => lookup_4_6_2_3_6 c0 fallback
  | 7 => lookup_4_6_2_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_6_2_4_3 c0 fallback
  | 4 => lookup_4_6_2_4_4 c0 fallback
  | 5 => lookup_4_6_2_4_5 c0 fallback
  | 6 => lookup_4_6_2_4_6 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_4_6_3_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_6_3_1_5 c0 fallback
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
  | 1 => lookup_4_6_3_5_1 c0 fallback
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
  | 3 => lookup_4_6_4_1_3 c0 fallback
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
  | 1 => lookup_4_6_4_3_1 c0 fallback
  | 2 => lookup_4_6_4_3_2 c0 fallback
  | 3 => lookup_4_6_4_3_3 c0 fallback
  | 4 => lookup_4_6_4_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_6_4_4_1 c0 fallback
  | 2 => lookup_4_6_4_4_2 c0 fallback
  | 3 => lookup_4_6_4_4_3 c0 fallback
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

@[reducible] def lookup_4_7_0_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_7_0_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_7_0_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_7_0_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_7_1_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_7_1_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_7_1_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_7_1_4_4 c0 fallback
  | 5 => lookup_4_7_1_4_5 c0 fallback
  | 6 => lookup_4_7_1_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_7_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_7_1_5_4 c0 fallback
  | 5 => lookup_4_7_1_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_7_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_7_1_6_3 c0 fallback
  | 4 => lookup_4_7_1_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_7_2_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_7_2_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_7_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_7_2_3_4 c0 fallback
  | 5 => lookup_4_7_2_3_5 c0 fallback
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

@[reducible] def lookup_4_7_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_7_3_2_3 c0 fallback
  | 4 => lookup_4_7_3_2_4 c0 fallback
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

@[reducible] def lookup_5_1_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_1_4_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_1_4_6_5 c0 fallback
  | 6 => lookup_5_1_4_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_1_5_3_6 c0 fallback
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
  | 3 => lookup_5_1_5_6_3 c0 fallback
  | 4 => lookup_5_1_5_6_4 c0 fallback
  | 5 => lookup_5_1_5_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_1_6_2_5 c0 fallback
  | 6 => lookup_5_1_6_2_6 c0 fallback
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
  | 2 => lookup_5_1_6_5_2 c0 fallback
  | 3 => lookup_5_1_6_5_3 c0 fallback
  | 4 => lookup_5_1_6_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_6_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_1_6_6_2 c0 fallback
  | 3 => lookup_5_1_6_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_1_7_2_3 c0 fallback
  | 4 => lookup_5_1_7_2_4 c0 fallback
  | 5 => lookup_5_1_7_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_1_7_3_2 c0 fallback
  | 3 => lookup_5_1_7_3_3 c0 fallback
  | 4 => lookup_5_1_7_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_7_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_1_7_4_2 c0 fallback
  | 3 => lookup_5_1_7_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_7_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_1_7_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_8_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_1_8_2_2 c0 fallback
  | 3 => lookup_5_1_8_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_8_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_1_8_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_5_2_3_4_7 c0 fallback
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
  | 4 => lookup_5_2_3_7_4 c0 fallback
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
  | 4 => lookup_5_2_4_4_4 c0 fallback
  | 5 => lookup_5_2_4_4_5 c0 fallback
  | 6 => lookup_5_2_4_4_6 c0 fallback
  | 7 => lookup_5_2_4_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_2_4_5_4 c0 fallback
  | 5 => lookup_5_2_4_5_5 c0 fallback
  | 6 => lookup_5_2_4_5_6 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_5_2_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_2_6_1_4 c0 fallback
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
  | 1 => lookup_5_2_6_4_1 c0 fallback
  | 2 => lookup_5_2_6_4_2 c0 fallback
  | 3 => lookup_5_2_6_4_3 c0 fallback
  | 4 => lookup_5_2_6_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_2_6_5_1 c0 fallback
  | 2 => lookup_5_2_6_5_2 c0 fallback
  | 3 => lookup_5_2_6_5_3 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_5_2_7_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_2_7_4_1 c0 fallback
  | 2 => lookup_5_2_7_4_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_8_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_2_8_1_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_8_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_2_8_2_1 c0 fallback
  | 2 => lookup_5_2_8_2_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_5_3_2_4_7 c0 fallback
  | 8 => lookup_5_3_2_4_8 c0 fallback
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
  | 4 => lookup_5_3_2_7_4 c0 fallback
  | 5 => lookup_5_3_2_7_5 c0 fallback
  | 6 => lookup_5_3_2_7_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_2_8 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_3_2_8_4 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_5_3_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_3_5_1_4 c0 fallback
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
  | 1 => lookup_5_3_5_4_1 c0 fallback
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
  | 4 => lookup_5_3_6_0_4 c0 fallback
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
  | 0 => lookup_5_3_6_4_0 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_5_3_7_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_3_7_1_2 c0 fallback
  | 3 => lookup_5_3_7_1_3 c0 fallback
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

@[reducible] def lookup_5_4_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_4_1_5_6 c0 fallback
  | 7 => lookup_5_4_1_5_7 c0 fallback
  | 8 => lookup_5_4_1_5_8 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_4_1_6_5 c0 fallback
  | 6 => lookup_5_4_1_6_6 c0 fallback
  | 7 => lookup_5_4_1_6_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_1_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_4_1_7_5 c0 fallback
  | 6 => lookup_5_4_1_7_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_1_8 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_4_1_8_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_4_2_3_6 c0 fallback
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
  | 3 => lookup_5_4_2_6_3 c0 fallback
  | 4 => lookup_5_4_2_6_4 c0 fallback
  | 5 => lookup_5_4_2_6_5 c0 fallback
  | 6 => lookup_5_4_2_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_4_2_7_3 c0 fallback
  | 4 => lookup_5_4_2_7_4 c0 fallback
  | 5 => lookup_5_4_2_7_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_2_8 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_4_2_8_3 c0 fallback
  | 4 => lookup_5_4_2_8_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_4_3_2_5 c0 fallback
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
  | 2 => lookup_5_4_3_5_2 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_5_4_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_4_4_2_3 c0 fallback
  | 4 => lookup_5_4_4_2_4 c0 fallback
  | 5 => lookup_5_4_4_2_5 c0 fallback
  | 6 => lookup_5_4_4_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_4_4_3_2 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_5_4_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_4_4_5_1 c0 fallback
  | 2 => lookup_5_4_4_5_2 c0 fallback
  | 3 => lookup_5_4_4_5_3 c0 fallback
  | 4 => lookup_5_4_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_4_4_6_1 c0 fallback
  | 2 => lookup_5_4_4_6_2 c0 fallback
  | 3 => lookup_5_4_4_6_3 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_5_4_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_4_5_4_1 c0 fallback
  | 2 => lookup_5_4_5_4_2 c0 fallback
  | 3 => lookup_5_4_5_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 0 => lookup_5_4_5_5_0 c0 fallback
  | 1 => lookup_5_4_5_5_1 c0 fallback
  | 2 => lookup_5_4_5_5_2 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_5_4_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 0 => lookup_5_4_6_3_0 c0 fallback
  | 1 => lookup_5_4_6_3_1 c0 fallback
  | 2 => lookup_5_4_6_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 0 => lookup_5_4_6_4_0 c0 fallback
  | 1 => lookup_5_4_6_4_1 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_0_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_5_0_6_6 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_5_5_1_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_5_1_7_4 c0 fallback
  | 5 => lookup_5_5_1_7_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_2_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_5_2_2_6 c0 fallback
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
  | 2 => lookup_5_5_2_6_2 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_5_5_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_5_3_5_2 c0 fallback
  | 3 => lookup_5_5_3_5_3 c0 fallback
  | 4 => lookup_5_5_3_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_5_3_6_1 c0 fallback
  | 2 => lookup_5_5_3_6_2 c0 fallback
  | 3 => lookup_5_5_3_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_4_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_5_4_1_4 c0 fallback
  | 5 => lookup_5_5_4_1_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_5_4_2_2 c0 fallback
  | 3 => lookup_5_5_4_2_3 c0 fallback
  | 4 => lookup_5_5_4_2_4 c0 fallback
  | 5 => lookup_5_5_4_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_5_4_3_2 c0 fallback
  | 3 => lookup_5_5_4_3_3 c0 fallback
  | 4 => lookup_5_5_4_3_4 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_5_5_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_5_5_3_1 c0 fallback
  | 2 => lookup_5_5_5_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_5_5_4_1 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_0_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_6_0_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_0_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_6_0_6_5 c0 fallback
  | 6 => lookup_5_6_0_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_1_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_6_1_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_1_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_6_1_4_5 c0 fallback
  | 6 => lookup_5_6_1_4_6 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_5_6_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_6_2_5_2 c0 fallback
  | 3 => lookup_5_6_2_5_3 c0 fallback
  | 4 => lookup_5_6_2_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_6_2_6_2 c0 fallback
  | 3 => lookup_5_6_2_6_3 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_5_6_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_6_3_4_2 c0 fallback
  | 3 => lookup_5_6_3_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_6_3_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_6_4_2_2 c0 fallback
  | 3 => lookup_5_6_4_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_6_4_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_0_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_0_5_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_0_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_0_6_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_0_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_0_6_4_4 c0 fallback
  | 5 => lookup_6_0_6_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_0_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_0_6_5_3 c0 fallback
  | 4 => lookup_6_0_6_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_0_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_0_7_3_3 c0 fallback
  | 4 => lookup_6_0_7_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_0_7_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_0_7_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_6_1_3_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_1_4_4_5 c0 fallback
  | 6 => lookup_6_1_4_4_6 c0 fallback
  | 7 => lookup_6_1_4_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_1_4_5_4 c0 fallback
  | 5 => lookup_6_1_4_5_5 c0 fallback
  | 6 => lookup_6_1_4_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_1_4_6_4 c0 fallback
  | 5 => lookup_6_1_4_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_4_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_1_4_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_6_1_5_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_1_5_3_4 c0 fallback
  | 5 => lookup_6_1_5_3_5 c0 fallback
  | 6 => lookup_6_1_5_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_1_5_4_3 c0 fallback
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
  | 2 => lookup_6_1_5_6_2 c0 fallback
  | 3 => lookup_6_1_5_6_3 c0 fallback
  | 4 => lookup_6_1_5_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_1_6_2_4 c0 fallback
  | 5 => lookup_6_1_6_2_5 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_6_1_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_1_6_5_2 c0 fallback
  | 3 => lookup_6_1_6_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_7_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_1_7_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_1_7_2_2 c0 fallback
  | 3 => lookup_6_1_7_2_3 c0 fallback
  | 4 => lookup_6_1_7_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_1_7_3_2 c0 fallback
  | 3 => lookup_6_1_7_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_7_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_6_1_7_4_1 c0 fallback
  | 2 => lookup_6_1_7_4_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_6_2_2_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_6_2_2_6_6 c0 fallback
  | 7 => lookup_6_2_2_6_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_2_2_7_5 c0 fallback
  | 6 => lookup_6_2_2_7_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_6_2_3_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_2_3_4_5 c0 fallback
  | 6 => lookup_6_2_3_4_6 c0 fallback
  | 7 => lookup_6_2_3_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_2_3_5_4 c0 fallback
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
  | 3 => lookup_6_2_3_7_3 c0 fallback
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
  | 4 => lookup_6_2_4_3_4 c0 fallback
  | 5 => lookup_6_2_4_3_5 c0 fallback
  | 6 => lookup_6_2_4_3_6 c0 fallback
  | 7 => lookup_6_2_4_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_2_4_4_3 c0 fallback
  | 4 => lookup_6_2_4_4_4 c0 fallback
  | 5 => lookup_6_2_4_4_5 c0 fallback
  | 6 => lookup_6_2_4_4_6 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_6_2_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_2_5_1_5 c0 fallback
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
  | 1 => lookup_6_2_5_5_1 c0 fallback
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
  | 3 => lookup_6_2_6_1_3 c0 fallback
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
  | 1 => lookup_6_2_6_3_1 c0 fallback
  | 2 => lookup_6_2_6_3_2 c0 fallback
  | 3 => lookup_6_2_6_3_3 c0 fallback
  | 4 => lookup_6_2_6_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_6_2_6_4_1 c0 fallback
  | 2 => lookup_6_2_6_4_2 c0 fallback
  | 3 => lookup_6_2_6_4_3 c0 fallback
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

@[reducible] def lookup_6_3_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_6_3_1_6_6 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_6_3_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_3_2_7_4 c0 fallback
  | 5 => lookup_6_3_2_7_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_6_3_3_2_6 c0 fallback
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
  | 2 => lookup_6_3_3_6_2 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_6_3_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_3_4_5_2 c0 fallback
  | 3 => lookup_6_3_4_5_3 c0 fallback
  | 4 => lookup_6_3_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_6_3_4_6_1 c0 fallback
  | 2 => lookup_6_3_4_6_2 c0 fallback
  | 3 => lookup_6_3_4_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_3_5_1_4 c0 fallback
  | 5 => lookup_6_3_5_1_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_3_5_2_2 c0 fallback
  | 3 => lookup_6_3_5_2_3 c0 fallback
  | 4 => lookup_6_3_5_2_4 c0 fallback
  | 5 => lookup_6_3_5_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_3_5_3_2 c0 fallback
  | 3 => lookup_6_3_5_3_3 c0 fallback
  | 4 => lookup_6_3_5_3_4 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_6_3_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_6_3_6_3_1 c0 fallback
  | 2 => lookup_6_3_6_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_6_3_6_4_1 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_1_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_6_4_1_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_4_1_5_5 c0 fallback
  | 6 => lookup_6_4_1_5_6 c0 fallback
  | 7 => lookup_6_4_1_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_4_1_6_5 c0 fallback
  | 6 => lookup_6_4_1_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_1_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_4_1_7_4 c0 fallback
  | 5 => lookup_6_4_1_7_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_4_2_3_5 c0 fallback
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
  | 3 => lookup_6_4_2_5_3 c0 fallback
  | 4 => lookup_6_4_2_5_4 c0 fallback
  | 5 => lookup_6_4_2_5_5 c0 fallback
  | 6 => lookup_6_4_2_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_4_2_6_3 c0 fallback
  | 4 => lookup_6_4_2_6_4 c0 fallback
  | 5 => lookup_6_4_2_6_5 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_6_4_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_4_3_3_3 c0 fallback
  | 4 => lookup_6_4_3_3_4 c0 fallback
  | 5 => lookup_6_4_3_3_5 c0 fallback
  | 6 => lookup_6_4_3_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_4_3_4_3 c0 fallback
  | 4 => lookup_6_4_3_4_4 c0 fallback
  | 5 => lookup_6_4_3_4_5 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_6_4_4_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_4_4_1_4 c0 fallback
  | 5 => lookup_6_4_4_1_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_4_4_2_3 c0 fallback
  | 4 => lookup_6_4_4_2_4 c0 fallback
  | 5 => lookup_6_4_4_2_5 c0 fallback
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

@[reducible] def lookup_6_4_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_4_5_1_3 c0 fallback
  | 4 => lookup_6_4_5_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_4_5_2_2 c0 fallback
  | 3 => lookup_6_4_5_2_3 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_6_5_1_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_5_1_4_5 c0 fallback
  | 6 => lookup_6_5_1_4_6 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_6_5_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_5_2_5_3 c0 fallback
  | 4 => lookup_6_5_2_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_5_2_6_3 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_6_5_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_5_4_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_5_4_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_0_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_7_0_5_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_0_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_0_5_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_0_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_0_6_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_0_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_0_6_4_3 c0 fallback
  | 4 => lookup_7_0_6_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_1_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_7_1_3_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_1_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_7_1_3_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_1_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_7_1_4_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_1_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_1_4_4_4 c0 fallback
  | 5 => lookup_7_1_4_4_5 c0 fallback
  | 6 => lookup_7_1_4_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_1_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_1_4_5_4 c0 fallback
  | 5 => lookup_7_1_4_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_1_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_1_4_6_3 c0 fallback
  | 4 => lookup_7_1_4_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_1_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_7_1_5_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_1_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_1_5_3_4 c0 fallback
  | 5 => lookup_7_1_5_3_5 c0 fallback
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

@[reducible] def lookup_7_1_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_1_6_2_3 c0 fallback
  | 4 => lookup_7_1_6_2_4 c0 fallback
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

@[reducible] def lookup_7_2_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_7_2_2_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_7_2_2_6_5 c0 fallback
  | 6 => lookup_7_2_2_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_7_2_3_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_7_2_3_4_5 c0 fallback
  | 6 => lookup_7_2_3_4_6 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_7_2_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_2_4_5_2 c0 fallback
  | 3 => lookup_7_2_4_5_3 c0 fallback
  | 4 => lookup_7_2_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_2_4_6_2 c0 fallback
  | 3 => lookup_7_2_4_6_3 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_7_2_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_2_5_4_2 c0 fallback
  | 3 => lookup_7_2_5_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_2_5_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_2_6_2_2 c0 fallback
  | 3 => lookup_7_2_6_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_2_6_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_7_3_2_4_5 c0 fallback
  | 6 => lookup_7_3_2_4_6 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_7_3_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_3_3_5_3 c0 fallback
  | 4 => lookup_7_3_3_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_3_3_6_3 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_7_3_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_3_5_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_3_5_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_4_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_4_2_4_4 c0 fallback
  | 5 => lookup_7_4_2_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_4_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_4_2_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_4_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_4_3_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_4_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_4_3_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_6_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_1_6_4_4 c0 c1 fallback
  | 5 => lookup_1_6_4_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_6_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_1_6_5_3 c0 c1 fallback
  | 4 => lookup_1_6_5_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_7_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_1_7_3_4 c0 c1 fallback
  | 5 => lookup_1_7_3_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_7_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_1_7_4_3 c0 c1 fallback
  | 4 => lookup_1_7_4_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_4_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_2_4_4_4 c0 c1 fallback
  | 5 => lookup_2_4_4_5 c0 c1 fallback
  | 6 => lookup_2_4_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_4_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_2_4_5_3 c0 c1 fallback
  | 4 => lookup_2_4_5_4 c0 c1 fallback
  | 5 => lookup_2_4_5_5 c0 c1 fallback
  | 6 => lookup_2_4_5_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_4_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_2_4_6_2 c0 c1 fallback
  | 3 => lookup_2_4_6_3 c0 c1 fallback
  | 4 => lookup_2_4_6_4 c0 c1 fallback
  | 5 => lookup_2_4_6_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_4_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_2_4_7_2 c0 c1 fallback
  | 3 => lookup_2_4_7_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_5_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_2_5_3_4 c0 c1 fallback
  | 5 => lookup_2_5_3_5 c0 c1 fallback
  | 6 => lookup_2_5_3_6 c0 c1 fallback
  | 7 => lookup_2_5_3_7 c0 c1 fallback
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
  | 6 => lookup_2_5_5_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_5_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_2_5_6_1 c0 c1 fallback
  | 2 => lookup_2_5_6_2 c0 c1 fallback
  | 3 => lookup_2_5_6_3 c0 c1 fallback
  | 4 => lookup_2_5_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_5_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_2_5_7_2 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_6_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_2_6_2_4 c0 c1 fallback
  | 5 => lookup_2_6_2_5 c0 c1 fallback
  | 6 => lookup_2_6_2_6 c0 c1 fallback
  | 7 => lookup_2_6_2_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_6_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_2_6_3_3 c0 c1 fallback
  | 4 => lookup_2_6_3_4 c0 c1 fallback
  | 5 => lookup_2_6_3_5 c0 c1 fallback
  | 6 => lookup_2_6_3_6 c0 c1 fallback
  | 7 => lookup_2_6_3_7 c0 c1 fallback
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
  | 1 => lookup_2_6_5_1 c0 c1 fallback
  | 2 => lookup_2_6_5_2 c0 c1 fallback
  | 3 => lookup_2_6_5_3 c0 c1 fallback
  | 4 => lookup_2_6_5_4 c0 c1 fallback
  | 5 => lookup_2_6_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_6_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_2_6_6_1 c0 c1 fallback
  | 2 => lookup_2_6_6_2 c0 c1 fallback
  | 3 => lookup_2_6_6_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_7_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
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

@[reducible] def lookup_2_8_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_2_8_1_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_8_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_2_8_2_3 c0 c1 fallback
  | 4 => lookup_2_8_2_4 c0 c1 fallback
  | 5 => lookup_2_8_2_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_8_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_2_8_3_3 c0 c1 fallback
  | 4 => lookup_2_8_3_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_2_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_3_2_6_4 c0 c1 fallback
  | 5 => lookup_3_2_6_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_2_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_3_2_7_3 c0 c1 fallback
  | 4 => lookup_3_2_7_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_3_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_3_3_4_4 c0 c1 fallback
  | 5 => lookup_3_3_4_5 c0 c1 fallback
  | 6 => lookup_3_3_4_6 c0 c1 fallback
  | 7 => lookup_3_3_4_7 c0 c1 fallback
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
  | 6 => lookup_3_3_6_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_3_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_3_3_7_1 c0 c1 fallback
  | 2 => lookup_3_3_7_2 c0 c1 fallback
  | 3 => lookup_3_3_7_3 c0 c1 fallback
  | 4 => lookup_3_3_7_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_3_8 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_3_3_8_2 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_4_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 6 => lookup_3_4_2_6 c0 c1 fallback
  | 7 => lookup_3_4_2_7 c0 c1 fallback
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

@[reducible] def lookup_3_5_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 6 => lookup_3_5_1_6 c0 c1 fallback
  | 7 => lookup_3_5_1_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_5_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_3_5_2_4 c0 c1 fallback
  | 5 => lookup_3_5_2_5 c0 c1 fallback
  | 6 => lookup_3_5_2_6 c0 c1 fallback
  | 7 => lookup_3_5_2_7 c0 c1 fallback
  | 8 => lookup_3_5_2_8 c0 c1 fallback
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
  | 0 => lookup_3_5_6_0 c0 c1 fallback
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
  | 4 => lookup_3_6_1_4 c0 c1 fallback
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
  | _ => fallback

@[reducible] def lookup_3_6_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_3_6_6_1 c0 c1 fallback
  | 2 => lookup_3_6_6_2 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_7_0 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 6 => lookup_3_7_0_6 c0 c1 fallback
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
  | 2 => lookup_3_7_2_2 c0 c1 fallback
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
  | _ => fallback

@[reducible] def lookup_3_7_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_3_7_4_1 c0 c1 fallback
  | 2 => lookup_3_7_4_2 c0 c1 fallback
  | 3 => lookup_3_7_4_3 c0 c1 fallback
  | 4 => lookup_3_7_4_4 c0 c1 fallback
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
  | _ => fallback

@[reducible] def lookup_4_1_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_4_1_6_4 c0 c1 fallback
  | 5 => lookup_4_1_6_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_1_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_4_1_7_3 c0 c1 fallback
  | 4 => lookup_4_1_7_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_2_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_4_2_4_4 c0 c1 fallback
  | 5 => lookup_4_2_4_5 c0 c1 fallback
  | 6 => lookup_4_2_4_6 c0 c1 fallback
  | 7 => lookup_4_2_4_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_2_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_4_2_5_3 c0 c1 fallback
  | 4 => lookup_4_2_5_4 c0 c1 fallback
  | 5 => lookup_4_2_5_5 c0 c1 fallback
  | 6 => lookup_4_2_5_6 c0 c1 fallback
  | 7 => lookup_4_2_5_7 c0 c1 fallback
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
  | 1 => lookup_4_2_7_1 c0 c1 fallback
  | 2 => lookup_4_2_7_2 c0 c1 fallback
  | 3 => lookup_4_2_7_3 c0 c1 fallback
  | 4 => lookup_4_2_7_4 c0 c1 fallback
  | 5 => lookup_4_2_7_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_2_8 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_4_2_8_1 c0 c1 fallback
  | 2 => lookup_4_2_8_2 c0 c1 fallback
  | 3 => lookup_4_2_8_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_3_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 6 => lookup_4_3_2_6 c0 c1 fallback
  | 7 => lookup_4_3_2_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_3_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_4_3_3_4 c0 c1 fallback
  | 5 => lookup_4_3_3_5 c0 c1 fallback
  | 6 => lookup_4_3_3_6 c0 c1 fallback
  | 7 => lookup_4_3_3_7 c0 c1 fallback
  | 8 => lookup_4_3_3_8 c0 c1 fallback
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
  | 0 => lookup_4_3_7_0 c0 c1 fallback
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

@[reducible] def lookup_4_4_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 6 => lookup_4_4_1_6 c0 c1 fallback
  | 7 => lookup_4_4_1_7 c0 c1 fallback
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
  | 2 => lookup_4_4_3_2 c0 c1 fallback
  | 3 => lookup_4_4_3_3 c0 c1 fallback
  | 4 => lookup_4_4_3_4 c0 c1 fallback
  | 5 => lookup_4_4_3_5 c0 c1 fallback
  | 6 => lookup_4_4_3_6 c0 c1 fallback
  | 7 => lookup_4_4_3_7 c0 c1 fallback
  | 8 => lookup_4_4_3_8 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_4_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_4_4_4_1 c0 c1 fallback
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
  | 4 => lookup_4_5_1_4 c0 c1 fallback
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
  | _ => fallback

@[reducible] def lookup_4_6_0 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_4_6_0_5 c0 c1 fallback
  | 6 => lookup_4_6_0_6 c0 c1 fallback
  | 7 => lookup_4_6_0_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_6_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_4_6_1_3 c0 c1 fallback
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
  | _ => fallback

@[reducible] def lookup_4_7_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_4_7_3_2 c0 c1 fallback
  | 3 => lookup_4_7_3_3 c0 c1 fallback
  | 4 => lookup_4_7_3_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_1_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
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
  | 4 => lookup_5_2_3_4 c0 c1 fallback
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
  | _ => fallback

@[reducible] def lookup_5_2_8 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_5_2_8_1 c0 c1 fallback
  | 2 => lookup_5_2_8_2 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_3_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_5_3_2_4 c0 c1 fallback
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
  | _ => fallback

@[reducible] def lookup_5_4_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 0 => lookup_5_4_5_0 c0 c1 fallback
  | 1 => lookup_5_4_5_1 c0 c1 fallback
  | 2 => lookup_5_4_5_2 c0 c1 fallback
  | 3 => lookup_5_4_5_3 c0 c1 fallback
  | 4 => lookup_5_4_5_4 c0 c1 fallback
  | 5 => lookup_5_4_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_4_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 0 => lookup_5_4_6_0 c0 c1 fallback
  | 1 => lookup_5_4_6_1 c0 c1 fallback
  | 2 => lookup_5_4_6_2 c0 c1 fallback
  | 3 => lookup_5_4_6_3 c0 c1 fallback
  | 4 => lookup_5_4_6_4 c0 c1 fallback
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
  | _ => fallback

@[reducible] def lookup_5_5_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_5_5_4_1 c0 c1 fallback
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

@[reducible] def lookup_5_6_0 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_5_6_0_5 c0 c1 fallback
  | 6 => lookup_5_6_0_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_6_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_5_6_1_3 c0 c1 fallback
  | 4 => lookup_5_6_1_4 c0 c1 fallback
  | 5 => lookup_5_6_1_5 c0 c1 fallback
  | 6 => lookup_5_6_1_6 c0 c1 fallback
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
  | 2 => lookup_5_6_3_2 c0 c1 fallback
  | 3 => lookup_5_6_3_3 c0 c1 fallback
  | 4 => lookup_5_6_3_4 c0 c1 fallback
  | 5 => lookup_5_6_3_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_6_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_5_6_4_2 c0 c1 fallback
  | 3 => lookup_5_6_4_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_0_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_6_0_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_0_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_6_0_6_3 c0 c1 fallback
  | 4 => lookup_6_0_6_4 c0 c1 fallback
  | 5 => lookup_6_0_6_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_0_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_6_0_7_3 c0 c1 fallback
  | 4 => lookup_6_0_7_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_1_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 6 => lookup_6_1_3_6 c0 c1 fallback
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
  | 2 => lookup_6_1_5_2 c0 c1 fallback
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
  | _ => fallback

@[reducible] def lookup_6_1_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_6_1_7_1 c0 c1 fallback
  | 2 => lookup_6_1_7_2 c0 c1 fallback
  | 3 => lookup_6_1_7_3 c0 c1 fallback
  | 4 => lookup_6_1_7_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_2_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_6_2_2_5 c0 c1 fallback
  | 6 => lookup_6_2_2_6 c0 c1 fallback
  | 7 => lookup_6_2_2_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_2_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_6_2_3_3 c0 c1 fallback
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
  | _ => fallback

@[reducible] def lookup_6_3_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_6_3_5_1 c0 c1 fallback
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
  | _ => fallback

@[reducible] def lookup_6_4_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_6_4_4_1 c0 c1 fallback
  | 2 => lookup_6_4_4_2 c0 c1 fallback
  | 3 => lookup_6_4_4_3 c0 c1 fallback
  | 4 => lookup_6_4_4_4 c0 c1 fallback
  | 5 => lookup_6_4_4_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_4_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_6_4_5_1 c0 c1 fallback
  | 2 => lookup_6_4_5_2 c0 c1 fallback
  | 3 => lookup_6_4_5_3 c0 c1 fallback
  | 4 => lookup_6_4_5_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_5_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_6_5_1_4 c0 c1 fallback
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
  | _ => fallback

@[reducible] def lookup_7_1_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_7_1_6_2 c0 c1 fallback
  | 3 => lookup_7_1_6_3 c0 c1 fallback
  | 4 => lookup_7_1_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_2_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_7_2_2_5 c0 c1 fallback
  | 6 => lookup_7_2_2_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_2_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_7_2_3_3 c0 c1 fallback
  | 4 => lookup_7_2_3_4 c0 c1 fallback
  | 5 => lookup_7_2_3_5 c0 c1 fallback
  | 6 => lookup_7_2_3_6 c0 c1 fallback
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
  | 2 => lookup_7_2_5_2 c0 c1 fallback
  | 3 => lookup_7_2_5_3 c0 c1 fallback
  | 4 => lookup_7_2_5_4 c0 c1 fallback
  | 5 => lookup_7_2_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_2_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_7_2_6_2 c0 c1 fallback
  | 3 => lookup_7_2_6_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_3_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_7_3_2_4 c0 c1 fallback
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
  | _ => fallback

@[reducible] def lookup_7_4_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_7_4_2_4 c0 c1 fallback
  | 5 => lookup_7_4_2_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_4_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_7_4_3_3 c0 c1 fallback
  | 4 => lookup_7_4_3_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_6 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 4 => lookup_1_6_4 c0 c1 c2 fallback
  | 5 => lookup_1_6_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_1_7 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_1_7_3 c0 c1 c2 fallback
  | 4 => lookup_1_7_4 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_2_4 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 4 => lookup_2_4_4 c0 c1 c2 fallback
  | 5 => lookup_2_4_5 c0 c1 c2 fallback
  | 6 => lookup_2_4_6 c0 c1 c2 fallback
  | 7 => lookup_2_4_7 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_2_5 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_2_5_3 c0 c1 c2 fallback
  | 4 => lookup_2_5_4 c0 c1 c2 fallback
  | 5 => lookup_2_5_5 c0 c1 c2 fallback
  | 6 => lookup_2_5_6 c0 c1 c2 fallback
  | 7 => lookup_2_5_7 c0 c1 c2 fallback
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
  | 1 => lookup_2_7_1 c0 c1 c2 fallback
  | 2 => lookup_2_7_2 c0 c1 c2 fallback
  | 3 => lookup_2_7_3 c0 c1 c2 fallback
  | 4 => lookup_2_7_4 c0 c1 c2 fallback
  | 5 => lookup_2_7_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_2_8 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 1 => lookup_2_8_1 c0 c1 c2 fallback
  | 2 => lookup_2_8_2 c0 c1 c2 fallback
  | 3 => lookup_2_8_3 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_3_2 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 6 => lookup_3_2_6 c0 c1 c2 fallback
  | 7 => lookup_3_2_7 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_3_3 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 4 => lookup_3_3_4 c0 c1 c2 fallback
  | 5 => lookup_3_3_5 c0 c1 c2 fallback
  | 6 => lookup_3_3_6 c0 c1 c2 fallback
  | 7 => lookup_3_3_7 c0 c1 c2 fallback
  | 8 => lookup_3_3_8 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_3_4 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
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
  | 0 => lookup_3_7_0 c0 c1 c2 fallback
  | 1 => lookup_3_7_1 c0 c1 c2 fallback
  | 2 => lookup_3_7_2 c0 c1 c2 fallback
  | 3 => lookup_3_7_3 c0 c1 c2 fallback
  | 4 => lookup_3_7_4 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_3_8 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 1 => lookup_3_8_1 c0 c1 c2 fallback
  | 2 => lookup_3_8_2 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_4_1 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 6 => lookup_4_1_6 c0 c1 c2 fallback
  | 7 => lookup_4_1_7 c0 c1 c2 fallback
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
  | 2 => lookup_4_3_2 c0 c1 c2 fallback
  | 3 => lookup_4_3_3 c0 c1 c2 fallback
  | 4 => lookup_4_3_4 c0 c1 c2 fallback
  | 5 => lookup_4_3_5 c0 c1 c2 fallback
  | 6 => lookup_4_3_6 c0 c1 c2 fallback
  | 7 => lookup_4_3_7 c0 c1 c2 fallback
  | 8 => lookup_4_3_8 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_4_4 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 1 => lookup_4_4_1 c0 c1 c2 fallback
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
  | _ => fallback

@[reducible] def lookup_5_1 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 4 => lookup_5_1_4 c0 c1 c2 fallback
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
  | _ => fallback

@[reducible] def lookup_5_5 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 0 => lookup_5_5_0 c0 c1 c2 fallback
  | 1 => lookup_5_5_1 c0 c1 c2 fallback
  | 2 => lookup_5_5_2 c0 c1 c2 fallback
  | 3 => lookup_5_5_3 c0 c1 c2 fallback
  | 4 => lookup_5_5_4 c0 c1 c2 fallback
  | 5 => lookup_5_5_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_5_6 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 0 => lookup_5_6_0 c0 c1 c2 fallback
  | 1 => lookup_5_6_1 c0 c1 c2 fallback
  | 2 => lookup_5_6_2 c0 c1 c2 fallback
  | 3 => lookup_5_6_3 c0 c1 c2 fallback
  | 4 => lookup_5_6_4 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_6_0 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 5 => lookup_6_0_5 c0 c1 c2 fallback
  | 6 => lookup_6_0_6 c0 c1 c2 fallback
  | 7 => lookup_6_0_7 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_6_1 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_6_1_3 c0 c1 c2 fallback
  | 4 => lookup_6_1_4 c0 c1 c2 fallback
  | 5 => lookup_6_1_5 c0 c1 c2 fallback
  | 6 => lookup_6_1_6 c0 c1 c2 fallback
  | 7 => lookup_6_1_7 c0 c1 c2 fallback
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
  | _ => fallback

@[reducible] def lookup_6_4 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 1 => lookup_6_4_1 c0 c1 c2 fallback
  | 2 => lookup_6_4_2 c0 c1 c2 fallback
  | 3 => lookup_6_4_3 c0 c1 c2 fallback
  | 4 => lookup_6_4_4 c0 c1 c2 fallback
  | 5 => lookup_6_4_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_6_5 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 1 => lookup_6_5_1 c0 c1 c2 fallback
  | 2 => lookup_6_5_2 c0 c1 c2 fallback
  | 3 => lookup_6_5_3 c0 c1 c2 fallback
  | 4 => lookup_6_5_4 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_7_0 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 5 => lookup_7_0_5 c0 c1 c2 fallback
  | 6 => lookup_7_0_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_7_1 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_7_1_3 c0 c1 c2 fallback
  | 4 => lookup_7_1_4 c0 c1 c2 fallback
  | 5 => lookup_7_1_5 c0 c1 c2 fallback
  | 6 => lookup_7_1_6 c0 c1 c2 fallback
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
  | 2 => lookup_7_3_2 c0 c1 c2 fallback
  | 3 => lookup_7_3_3 c0 c1 c2 fallback
  | 4 => lookup_7_3_4 c0 c1 c2 fallback
  | 5 => lookup_7_3_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_7_4 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_7_4_2 c0 c1 c2 fallback
  | 3 => lookup_7_4_3 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_1 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 6 => lookup_1_6 c0 c1 c2 c3 fallback
  | 7 => lookup_1_7 c0 c1 c2 c3 fallback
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
  | 2 => lookup_3_2 c0 c1 c2 c3 fallback
  | 3 => lookup_3_3 c0 c1 c2 c3 fallback
  | 4 => lookup_3_4 c0 c1 c2 c3 fallback
  | 5 => lookup_3_5 c0 c1 c2 c3 fallback
  | 6 => lookup_3_6 c0 c1 c2 c3 fallback
  | 7 => lookup_3_7 c0 c1 c2 c3 fallback
  | 8 => lookup_3_8 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup_4 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 1 => lookup_4_1 c0 c1 c2 c3 fallback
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
  | _ => fallback

@[reducible] def lookup_6 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 0 => lookup_6_0 c0 c1 c2 c3 fallback
  | 1 => lookup_6_1 c0 c1 c2 c3 fallback
  | 2 => lookup_6_2 c0 c1 c2 c3 fallback
  | 3 => lookup_6_3 c0 c1 c2 c3 fallback
  | 4 => lookup_6_4 c0 c1 c2 c3 fallback
  | 5 => lookup_6_5 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup_7 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 0 => lookup_7_0 c0 c1 c2 c3 fallback
  | 1 => lookup_7_1 c0 c1 c2 c3 fallback
  | 2 => lookup_7_2 c0 c1 c2 c3 fallback
  | 3 => lookup_7_3 c0 c1 c2 c3 fallback
  | 4 => lookup_7_4 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup (c0 c1 c2 c3 c4 c5 : Int) (fallback : Nat) : Nat :=
  match (c5 + 4).toNat with
  | 1 => lookup_1 c0 c1 c2 c3 c4 fallback
  | 2 => lookup_2 c0 c1 c2 c3 c4 fallback
  | 3 => lookup_3 c0 c1 c2 c3 c4 fallback
  | 4 => lookup_4 c0 c1 c2 c3 c4 fallback
  | 5 => lookup_5 c0 c1 c2 c3 c4 fallback
  | 6 => lookup_6 c0 c1 c2 c3 c4 fallback
  | 7 => lookup_7 c0 c1 c2 c3 c4 fallback
  | _ => fallback

end Submission.E8OrbitLookup.Part19
