import Submission.E8OrbitLookup.Part15

namespace Submission.E8OrbitLookup.Part18

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

@[reducible] def lookup_2_5_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35644
  | _ => fallback

@[reducible] def lookup_2_6_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37057
  | _ => fallback

@[reducible] def lookup_2_6_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38414
  | _ => fallback

@[reducible] def lookup_2_6_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51842
  | 5 => 20610
  | _ => fallback

@[reducible] def lookup_2_6_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39709
  | _ => fallback

@[reducible] def lookup_2_6_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38461
  | _ => fallback

@[reducible] def lookup_2_6_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 22077
  | _ => fallback

@[reducible] def lookup_2_6_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39771
  | _ => fallback

@[reducible] def lookup_2_6_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23564
  | _ => fallback

@[reducible] def lookup_2_6_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41015
  | _ => fallback

@[reducible] def lookup_2_7_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41103
  | _ => fallback

@[reducible] def lookup_2_7_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 25062
  | _ => fallback

@[reducible] def lookup_2_7_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42304
  | _ => fallback

@[reducible] def lookup_2_7_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43541
  | _ => fallback

@[reducible] def lookup_2_7_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26524
  | _ => fallback

@[reducible] def lookup_3_3_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37104
  | _ => fallback

@[reducible] def lookup_3_4_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 35776
  | _ => fallback

@[reducible] def lookup_3_4_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50538
  | 5 => 21633
  | _ => fallback

@[reducible] def lookup_3_4_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49700
  | _ => fallback

@[reducible] def lookup_3_4_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37655
  | _ => fallback

@[reducible] def lookup_3_4_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 23088
  | _ => fallback

@[reducible] def lookup_3_4_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50520
  | 4 => 21930
  | _ => fallback

@[reducible] def lookup_3_4_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 37232
  | _ => fallback

@[reducible] def lookup_3_4_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 50486
  | _ => fallback

@[reducible] def lookup_3_4_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39049
  | _ => fallback

@[reducible] def lookup_3_4_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24590
  | _ => fallback

@[reducible] def lookup_3_4_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 37221
  | _ => fallback

@[reducible] def lookup_3_4_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51709
  | 5 => 19873
  | _ => fallback

@[reducible] def lookup_3_4_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40377
  | 4 => 7455
  | _ => fallback

@[reducible] def lookup_3_4_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 39063
  | _ => fallback

@[reducible] def lookup_3_4_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 51243
  | 3 => 21335
  | _ => fallback

@[reducible] def lookup_3_4_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 38642
  | _ => fallback

@[reducible] def lookup_3_4_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51274
  | 6 => 23430
  | _ => fallback

@[reducible] def lookup_3_4_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38652
  | _ => fallback

@[reducible] def lookup_3_4_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40410
  | _ => fallback

@[reducible] def lookup_3_4_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51939
  | 4 => 22823
  | _ => fallback

@[reducible] def lookup_3_4_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51291
  | 5 => 23122
  | _ => fallback

@[reducible] def lookup_3_4_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41693
  | 4 => 8361
  | _ => fallback

@[reducible] def lookup_3_4_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 24948
  | _ => fallback

@[reducible] def lookup_3_4_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24596
  | _ => fallback

@[reducible] def lookup_3_4_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40019
  | _ => fallback

@[reducible] def lookup_3_4_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26115
  | _ => fallback

@[reducible] def lookup_3_5_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38528
  | _ => fallback

@[reducible] def lookup_3_5_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 51237
  | _ => fallback

@[reducible] def lookup_3_5_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40398
  | _ => fallback

@[reducible] def lookup_3_5_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26109
  | _ => fallback

@[reducible] def lookup_3_5_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 38625
  | _ => fallback

@[reducible] def lookup_3_5_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52364
  | 5 => 21319
  | _ => fallback

@[reducible] def lookup_3_5_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41681
  | 4 => 8349
  | _ => fallback

@[reducible] def lookup_3_5_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40423
  | _ => fallback

@[reducible] def lookup_3_5_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 51934
  | 3 => 22809
  | _ => fallback

@[reducible] def lookup_3_5_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 40004
  | _ => fallback

@[reducible] def lookup_3_5_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 39912
  | _ => fallback

@[reducible] def lookup_3_5_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 39945
  | _ => fallback

@[reducible] def lookup_3_5_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52956
  | 6 => 22731
  | _ => fallback

@[reducible] def lookup_3_5_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42931
  | 5 => 9296
  | _ => fallback

@[reducible] def lookup_3_5_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 51928
  | _ => fallback

@[reducible] def lookup_3_5_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56163
  | 5 => 34560
  | 6 => 9088
  | _ => fallback

@[reducible] def lookup_3_5_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53492
  | 4 => 15385
  | _ => fallback

@[reducible] def lookup_3_5_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 41248
  | 3 => 10271
  | _ => fallback

@[reducible] def lookup_3_5_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52945
  | 5 => 22795
  | _ => fallback

@[reducible] def lookup_3_5_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36028
  | 4 => 7067
  | _ => fallback

@[reducible] def lookup_3_5_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 24243
  | _ => fallback

@[reducible] def lookup_3_5_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 39911
  | _ => fallback

@[reducible] def lookup_3_5_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 52564
  | 3 => 24306
  | _ => fallback

@[reducible] def lookup_3_5_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 41280
  | 2 => 10097
  | _ => fallback

@[reducible] def lookup_3_5_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 41738
  | _ => fallback

@[reducible] def lookup_3_5_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52569
  | 5 => 24320
  | _ => fallback

@[reducible] def lookup_3_5_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53480
  | 6 => 24229
  | _ => fallback

@[reducible] def lookup_3_5_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37465
  | 5 => 7906
  | _ => fallback

@[reducible] def lookup_3_5_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25772
  | _ => fallback

@[reducible] def lookup_3_5_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41715
  | _ => fallback

@[reducible] def lookup_3_5_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53961
  | 4 => 16703
  | _ => fallback

@[reducible] def lookup_3_5_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 43002
  | 3 => 8835
  | _ => fallback

@[reducible] def lookup_3_5_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42949
  | 4 => 9314
  | _ => fallback

@[reducible] def lookup_3_5_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 25758
  | _ => fallback

@[reducible] def lookup_3_5_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41335
  | _ => fallback

@[reducible] def lookup_3_5_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 41247
  | _ => fallback

@[reducible] def lookup_3_5_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53142
  | 5 => 25835
  | _ => fallback

@[reducible] def lookup_3_5_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42568
  | 4 => 11166
  | _ => fallback

@[reducible] def lookup_3_5_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44146
  | 5 => 10324
  | _ => fallback

@[reducible] def lookup_3_5_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27301
  | _ => fallback

@[reducible] def lookup_3_5_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 27646
  | _ => fallback

@[reducible] def lookup_3_5_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 42537
  | 3 => 11357
  | _ => fallback

@[reducible] def lookup_3_6_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51968
  | 6 => 24950
  | _ => fallback

@[reducible] def lookup_3_6_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40028
  | _ => fallback

@[reducible] def lookup_3_6_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41727
  | _ => fallback

@[reducible] def lookup_3_6_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52574
  | 4 => 24333
  | _ => fallback

@[reducible] def lookup_3_6_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51984
  | 5 => 24631
  | _ => fallback

@[reducible] def lookup_3_6_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42961
  | 4 => 9326
  | _ => fallback

@[reducible] def lookup_3_6_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 26484
  | _ => fallback

@[reducible] def lookup_3_6_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 26121
  | _ => fallback

@[reducible] def lookup_3_6_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 42994
  | _ => fallback

@[reducible] def lookup_3_6_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53147
  | 5 => 25848
  | _ => fallback

@[reducible] def lookup_3_6_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53951
  | 6 => 25746
  | _ => fallback

@[reducible] def lookup_3_6_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38864
  | 5 => 8827
  | _ => fallback

@[reducible] def lookup_3_6_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27314
  | _ => fallback

@[reducible] def lookup_3_6_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42983
  | _ => fallback

@[reducible] def lookup_3_6_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54380
  | 4 => 18069
  | _ => fallback

@[reducible] def lookup_3_6_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 44207
  | 3 => 9815
  | _ => fallback

@[reducible] def lookup_3_6_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44164
  | 4 => 10342
  | _ => fallback

@[reducible] def lookup_3_6_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 27289
  | _ => fallback

@[reducible] def lookup_3_6_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 52614
  | 7 => 26157
  | _ => fallback

@[reducible] def lookup_3_6_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44175
  | 6 => 10353
  | _ => fallback

@[reducible] def lookup_3_6_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28029
  | _ => fallback

@[reducible] def lookup_3_6_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 44197
  | _ => fallback

@[reducible] def lookup_3_6_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54759
  | 5 => 19476
  | _ => fallback

@[reducible] def lookup_3_6_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45329
  | 4 => 10866
  | _ => fallback

@[reducible] def lookup_3_6_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52599
  | 6 => 26485
  | _ => fallback

@[reducible] def lookup_3_6_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40213
  | 5 => 9780
  | _ => fallback

@[reducible] def lookup_3_6_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 53188
  | 3 => 20921
  | 4 => 2788
  | _ => fallback

@[reducible] def lookup_3_6_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 11441
  | _ => fallback

@[reducible] def lookup_3_6_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53150
  | 4 => 25859
  | _ => fallback

@[reducible] def lookup_3_6_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 45350
  | 3 => 10826
  | _ => fallback

@[reducible] def lookup_3_6_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 27693
  | _ => fallback

@[reducible] def lookup_3_6_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 28028
  | _ => fallback

@[reducible] def lookup_3_6_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 27657
  | _ => fallback

@[reducible] def lookup_3_6_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45318
  | 6 => 11430
  | _ => fallback

@[reducible] def lookup_3_6_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28836
  | _ => fallback

@[reducible] def lookup_3_6_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53666
  | 5 => 27387
  | _ => fallback

@[reducible] def lookup_3_6_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46412
  | 4 => 11939
  | _ => fallback

@[reducible] def lookup_3_6_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 29196
  | _ => fallback

@[reducible] def lookup_3_6_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41356
  | _ => fallback

@[reducible] def lookup_3_6_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28861
  | _ => fallback

@[reducible] def lookup_3_6_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 12581
  | _ => fallback

@[reducible] def lookup_3_6_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29576
  | _ => fallback

@[reducible] def lookup_3_7_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41349
  | _ => fallback

@[reducible] def lookup_3_7_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 27652
  | _ => fallback

@[reducible] def lookup_3_7_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42619
  | _ => fallback

@[reducible] def lookup_3_7_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 42538
  | _ => fallback

@[reducible] def lookup_3_7_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53663
  | 5 => 27375
  | _ => fallback

@[reducible] def lookup_3_7_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43802
  | 4 => 12299
  | _ => fallback

@[reducible] def lookup_3_7_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45301
  | 5 => 11413
  | _ => fallback

@[reducible] def lookup_3_7_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28849
  | _ => fallback

@[reducible] def lookup_3_7_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29187
  | _ => fallback

@[reducible] def lookup_3_7_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 43772
  | 3 => 12507
  | _ => fallback

@[reducible] def lookup_3_7_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 29192
  | _ => fallback

@[reducible] def lookup_3_7_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46395
  | 6 => 12564
  | _ => fallback

@[reducible] def lookup_3_7_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30384
  | _ => fallback

@[reducible] def lookup_3_7_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54128
  | 5 => 28923
  | _ => fallback

@[reducible] def lookup_3_7_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47426
  | 4 => 13112
  | _ => fallback

@[reducible] def lookup_3_7_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 30726
  | _ => fallback

@[reducible] def lookup_3_7_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42630
  | _ => fallback

@[reducible] def lookup_3_7_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30396
  | _ => fallback

@[reducible] def lookup_3_7_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 13770
  | _ => fallback

@[reducible] def lookup_3_7_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 30722
  | _ => fallback

@[reducible] def lookup_3_7_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44952
  | 5 => 13711
  | _ => fallback

@[reducible] def lookup_3_7_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43848
  | _ => fallback

@[reducible] def lookup_3_7_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31917
  | _ => fallback

@[reducible] def lookup_3_7_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 14971
  | _ => fallback

@[reducible] def lookup_3_7_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44979
  | 4 => 13487
  | _ => fallback

@[reducible] def lookup_3_7_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 32245
  | _ => fallback

@[reducible] def lookup_3_8_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31117
  | _ => fallback

@[reducible] def lookup_4_2_5_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38482
  | _ => fallback

@[reducible] def lookup_4_2_6_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39799
  | _ => fallback

@[reducible] def lookup_4_2_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52481
  | 5 => 22084
  | _ => fallback

@[reducible] def lookup_4_2_6_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41050
  | _ => fallback

@[reducible] def lookup_4_2_6_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 39845
  | _ => fallback

@[reducible] def lookup_4_2_6_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 23578
  | _ => fallback

@[reducible] def lookup_4_2_7_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41110
  | _ => fallback

@[reducible] def lookup_4_2_7_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 25083
  | _ => fallback

@[reducible] def lookup_4_2_7_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42311
  | _ => fallback

@[reducible] def lookup_4_3_3_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 39866
  | _ => fallback

@[reducible] def lookup_4_3_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 51916
  | _ => fallback

@[reducible] def lookup_4_3_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41709
  | _ => fallback

@[reducible] def lookup_4_3_4_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 27640
  | _ => fallback

@[reducible] def lookup_4_3_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 39981
  | _ => fallback

@[reducible] def lookup_4_3_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52960
  | 5 => 22779
  | _ => fallback

@[reducible] def lookup_4_3_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42943
  | 4 => 9308
  | _ => fallback

@[reducible] def lookup_4_3_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41739
  | _ => fallback

@[reducible] def lookup_4_3_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 52553
  | 3 => 24292
  | _ => fallback

@[reducible] def lookup_4_3_4_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 41314
  | _ => fallback

@[reducible] def lookup_4_3_5_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 41205
  | _ => fallback

@[reducible] def lookup_4_3_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 41238
  | _ => fallback

@[reducible] def lookup_4_3_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53498
  | 6 => 24194
  | _ => fallback

@[reducible] def lookup_4_3_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44140
  | 5 => 10318
  | _ => fallback

@[reducible] def lookup_4_3_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 52547
  | _ => fallback

@[reducible] def lookup_4_3_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56310
  | 5 => 36035
  | 6 => 10093
  | _ => fallback

@[reducible] def lookup_4_3_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53978
  | 4 => 16697
  | _ => fallback

@[reducible] def lookup_4_3_5_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 42497
  | 3 => 11351
  | _ => fallback

@[reducible] def lookup_4_3_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53488
  | 5 => 24278
  | _ => fallback

@[reducible] def lookup_4_3_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37472
  | 4 => 7942
  | _ => fallback

@[reducible] def lookup_4_3_5_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 25722
  | _ => fallback

@[reducible] def lookup_4_3_5_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41204
  | _ => fallback

@[reducible] def lookup_4_3_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 53127
  | 3 => 25808
  | _ => fallback

@[reducible] def lookup_4_3_5_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 42529
  | 2 => 11162
  | _ => fallback

@[reducible] def lookup_4_3_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 43005
  | _ => fallback

@[reducible] def lookup_4_3_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53132
  | 5 => 25822
  | _ => fallback

@[reducible] def lookup_4_3_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53968
  | 6 => 25708
  | _ => fallback

@[reducible] def lookup_4_3_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38871
  | 5 => 8842
  | _ => fallback

@[reducible] def lookup_4_3_6_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27265
  | _ => fallback

@[reducible] def lookup_4_3_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42977
  | _ => fallback

@[reducible] def lookup_4_3_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54396
  | 4 => 18063
  | _ => fallback

@[reducible] def lookup_4_3_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 44217
  | 3 => 9830
  | _ => fallback

@[reducible] def lookup_4_3_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44158
  | 4 => 10336
  | _ => fallback

@[reducible] def lookup_4_3_6_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 27251
  | _ => fallback

@[reducible] def lookup_4_3_7_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42600
  | _ => fallback

@[reducible] def lookup_4_3_7_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 42496
  | _ => fallback

@[reducible] def lookup_4_3_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53649
  | 5 => 27350
  | _ => fallback

@[reducible] def lookup_4_3_7_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43765
  | 4 => 12295
  | _ => fallback

@[reducible] def lookup_4_3_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45295
  | 5 => 11407
  | _ => fallback

@[reducible] def lookup_4_3_7_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28799
  | _ => fallback

@[reducible] def lookup_4_3_7_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29181
  | _ => fallback

@[reducible] def lookup_4_3_7_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 43734
  | 3 => 12501
  | _ => fallback

@[reducible] def lookup_4_4_2_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41138
  | _ => fallback

@[reducible] def lookup_4_4_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53062
  | 5 => 23585
  | _ => fallback

@[reducible] def lookup_4_4_2_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42346
  | _ => fallback

@[reducible] def lookup_4_4_2_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41183
  | _ => fallback

@[reducible] def lookup_4_4_2_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25097
  | _ => fallback

@[reducible] def lookup_4_4_3_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 42434
  | _ => fallback

@[reducible] def lookup_4_4_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 42467
  | _ => fallback

@[reducible] def lookup_4_4_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53983
  | 6 => 25656
  | _ => fallback

@[reducible] def lookup_4_4_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45289
  | 5 => 11401
  | _ => fallback

@[reducible] def lookup_4_4_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 53115
  | _ => fallback

@[reducible] def lookup_4_4_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56433
  | 5 => 37479
  | 6 => 11158
  | _ => fallback

@[reducible] def lookup_4_4_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54411
  | 4 => 18057
  | _ => fallback

@[reducible] def lookup_4_4_3_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 43675
  | 3 => 12495
  | _ => fallback

@[reducible] def lookup_4_4_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53975
  | 5 => 25796
  | _ => fallback

@[reducible] def lookup_4_4_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38878
  | 4 => 8877
  | _ => fallback

@[reducible] def lookup_4_4_3_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 27196
  | _ => fallback

@[reducible] def lookup_4_4_3_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42476
  | _ => fallback

@[reducible] def lookup_4_4_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 53639
  | 3 => 27338
  | _ => fallback

@[reducible] def lookup_4_4_3_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 43707
  | 2 => 12291
  | _ => fallback

@[reducible] def lookup_4_4_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 53588
  | 7 => 25105
  | _ => fallback

@[reducible] def lookup_4_4_4_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43591
  | _ => fallback

@[reducible] def lookup_4_4_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 53621
  | _ => fallback

@[reducible] def lookup_4_4_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56535
  | 6 => 38886
  | 7 => 12280
  | _ => fallback

@[reducible] def lookup_4_4_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54795
  | 5 => 19459
  | _ => fallback

@[reducible] def lookup_4_4_4_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44780
  | 4 => 13694
  | _ => fallback

@[reducible] def lookup_4_4_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 43624
  | _ => fallback

@[reducible] def lookup_4_4_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52817
  | 6 => 19426
  | _ => fallback

@[reducible] def lookup_4_4_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56617
  | 4 => 38006
  | 5 => 3580
  | _ => fallback

@[reducible] def lookup_4_4_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 54059
  | 3 => 20894
  | 4 => 2165
  | _ => fallback

@[reducible] def lookup_4_4_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56533
  | 5 => 38885
  | 6 => 12287
  | _ => fallback

@[reducible] def lookup_4_4_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53368
  | 4 => 13399
  | 5 => 1798
  | _ => fallback

@[reducible] def lookup_4_4_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 40249
  | 3 => 4138
  | _ => fallback

@[reducible] def lookup_4_4_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 26640
  | _ => fallback

@[reducible] def lookup_4_4_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53587
  | 5 => 25104
  | _ => fallback

@[reducible] def lookup_4_4_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40241
  | 4 => 9874
  | _ => fallback

@[reducible] def lookup_4_4_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 54091
  | 2 => 20870
  | 3 => 2141
  | _ => fallback

@[reducible] def lookup_4_4_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 13468
  | _ => fallback

@[reducible] def lookup_4_4_4_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 26632
  | _ => fallback

@[reducible] def lookup_4_4_4_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 44812
  | 2 => 13476
  | _ => fallback

@[reducible] def lookup_4_4_5_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 42477
  | _ => fallback

@[reducible] def lookup_4_4_5_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 26633
  | _ => fallback

@[reducible] def lookup_4_4_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 54409
  | 7 => 27326
  | _ => fallback

@[reducible] def lookup_4_4_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40242
  | 6 => 9875
  | _ => fallback

@[reducible] def lookup_4_4_5_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28741
  | _ => fallback

@[reducible] def lookup_4_4_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56616
  | 6 => 40248
  | 7 => 13464
  | _ => fallback

@[reducible] def lookup_4_4_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53863
  | 5 => 14635
  | 6 => 2125
  | _ => fallback

@[reducible] def lookup_4_4_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41559
  | 4 => 4750
  | _ => fallback

@[reducible] def lookup_4_4_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 28177
  | _ => fallback

@[reducible] def lookup_4_4_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54416
  | 6 => 27182
  | _ => fallback

@[reducible] def lookup_4_4_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56679
  | 4 => 39396
  | 5 => 4124
  | _ => fallback

@[reducible] def lookup_4_4_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 54793
  | 3 => 15925
  | 4 => 1090
  | _ => fallback

@[reducible] def lookup_4_4_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 43716
  | 2 => 10933
  | _ => fallback

@[reducible] def lookup_4_4_5_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42433
  | _ => fallback

@[reducible] def lookup_4_4_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54794
  | 4 => 19465
  | _ => fallback

@[reducible] def lookup_4_4_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 41565
  | 3 => 4736
  | _ => fallback

@[reducible] def lookup_4_4_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 28874
  | 2 => 2512
  | _ => fallback

@[reducible] def lookup_4_4_5_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43590
  | _ => fallback

@[reducible] def lookup_4_4_5_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 28727
  | _ => fallback

@[reducible] def lookup_4_4_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 14710
  | _ => fallback

@[reducible] def lookup_4_4_6_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 43715
  | _ => fallback

@[reducible] def lookup_4_4_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54107
  | 6 => 28886
  | _ => fallback

@[reducible] def lookup_4_4_6_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44891
  | 5 => 13480
  | _ => fallback

@[reducible] def lookup_4_4_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 54058
  | 7 => 26639
  | _ => fallback

@[reducible] def lookup_4_4_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41558
  | 6 => 10932
  | _ => fallback

@[reducible] def lookup_4_4_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54509
  | 4 => 22340
  | 5 => 2529
  | _ => fallback

@[reducible] def lookup_4_4_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 14714
  | _ => fallback

@[reducible] def lookup_4_4_6_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 43674
  | _ => fallback

@[reducible] def lookup_4_4_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55134
  | 5 => 20906
  | _ => fallback

@[reducible] def lookup_4_4_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42829
  | 4 => 5406
  | _ => fallback

@[reducible] def lookup_4_4_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 30420
  | 3 => 2947
  | _ => fallback

@[reducible] def lookup_4_4_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46384
  | 5 => 12553
  | _ => fallback

@[reducible] def lookup_4_4_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 54478
  | 3 => 22366
  | 4 => 2555
  | _ => fallback

@[reducible] def lookup_4_4_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 44898
  | 2 => 12055
  | _ => fallback

@[reducible] def lookup_4_4_6_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 44860
  | 3 => 13700
  | _ => fallback

@[reducible] def lookup_4_4_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 28183
  | _ => fallback

@[reducible] def lookup_4_4_7_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 28176
  | _ => fallback

@[reducible] def lookup_4_4_7_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45938
  | 5 => 14722
  | _ => fallback

@[reducible] def lookup_4_4_7_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44779
  | _ => fallback

@[reducible] def lookup_4_4_7_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30274
  | _ => fallback

@[reducible] def lookup_4_4_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 16003
  | _ => fallback

@[reducible] def lookup_4_4_7_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45907
  | 4 => 14956
  | _ => fallback

@[reducible] def lookup_4_4_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 29724
  | _ => fallback

@[reducible] def lookup_4_5_1_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42405
  | _ => fallback

@[reducible] def lookup_4_5_1_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26618
  | _ => fallback

@[reducible] def lookup_4_5_1_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43555
  | _ => fallback

@[reducible] def lookup_4_5_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 44219
  | _ => fallback

@[reducible] def lookup_4_5_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53654
  | 5 => 27363
  | _ => fallback

@[reducible] def lookup_4_5_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54403
  | 6 => 27239
  | _ => fallback

@[reducible] def lookup_4_5_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40234
  | 5 => 9838
  | _ => fallback

@[reducible] def lookup_4_5_2_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28812
  | _ => fallback

@[reducible] def lookup_4_5_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44192
  | _ => fallback

@[reducible] def lookup_4_5_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54781
  | 4 => 19471
  | _ => fallback

@[reducible] def lookup_4_5_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 45371
  | 3 => 10887
  | _ => fallback

@[reducible] def lookup_4_5_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45313
  | 4 => 11425
  | _ => fallback

@[reducible] def lookup_4_5_2_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 28787
  | _ => fallback

@[reducible] def lookup_4_5_3_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 43648
  | _ => fallback

@[reducible] def lookup_4_5_3_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 28163
  | _ => fallback

@[reducible] def lookup_4_5_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 54789
  | 7 => 28764
  | _ => fallback

@[reducible] def lookup_4_5_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41552
  | 6 => 10897
  | _ => fallback

@[reducible] def lookup_4_5_3_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30287
  | _ => fallback

@[reducible] def lookup_4_5_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56682
  | 6 => 41566
  | 7 => 14706
  | _ => fallback

@[reducible] def lookup_4_5_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54305
  | 5 => 15924
  | 6 => 2500
  | _ => fallback

@[reducible] def lookup_4_5_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42823
  | 4 => 5419
  | _ => fallback

@[reducible] def lookup_4_5_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 29711
  | _ => fallback

@[reducible] def lookup_4_5_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54788
  | 6 => 28715
  | _ => fallback

@[reducible] def lookup_4_5_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56732
  | 4 => 40740
  | 5 => 4724
  | _ => fallback

@[reducible] def lookup_4_5_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 55132
  | 3 => 17263
  | 4 => 1327
  | _ => fallback

@[reducible] def lookup_4_5_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 44835
  | 2 => 12021
  | _ => fallback

@[reducible] def lookup_4_5_3_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43647
  | _ => fallback

@[reducible] def lookup_4_5_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55124
  | 4 => 20912
  | _ => fallback

@[reducible] def lookup_4_5_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 42835
  | 3 => 5394
  | _ => fallback

@[reducible] def lookup_4_5_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 30310
  | 2 => 2935
  | _ => fallback

@[reducible] def lookup_4_5_3_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44745
  | _ => fallback

@[reducible] def lookup_4_5_3_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 30262
  | _ => fallback

@[reducible] def lookup_4_5_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 15999
  | _ => fallback

@[reducible] def lookup_4_5_4_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 44746
  | _ => fallback

@[reducible] def lookup_4_5_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 45346
  | _ => fallback

@[reducible] def lookup_4_5_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55125
  | 6 => 20917
  | _ => fallback

@[reducible] def lookup_4_5_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46466
  | 5 => 12011
  | _ => fallback

@[reducible] def lookup_4_5_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 55131
  | 7 => 30239
  | _ => fallback

@[reducible] def lookup_4_5_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56772
  | 5 => 42038
  | 6 => 5371
  | _ => fallback

@[reducible] def lookup_4_5_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55423
  | 4 => 18647
  | 5 => 1602
  | _ => fallback

@[reducible] def lookup_4_5_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 45875
  | 3 => 13193
  | _ => fallback

@[reducible] def lookup_4_5_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 45372
  | _ => fallback

@[reducible] def lookup_4_5_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54695
  | 5 => 17254
  | 6 => 2912
  | _ => fallback

@[reducible] def lookup_4_5_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43283
  | 4 => 2346
  | _ => fallback

@[reducible] def lookup_4_5_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 22387
  | 3 => 1914
  | _ => fallback

@[reducible] def lookup_4_5_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41551
  | 5 => 10896
  | _ => fallback

@[reducible] def lookup_4_5_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 55428
  | 3 => 18638
  | 4 => 1597
  | _ => fallback

@[reducible] def lookup_4_5_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 46440
  | 2 => 6101
  | _ => fallback

@[reducible] def lookup_4_5_4_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28162
  | _ => fallback

@[reducible] def lookup_4_5_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 46465
  | 3 => 12010
  | _ => fallback

@[reducible] def lookup_4_5_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 31770
  | 2 => 3399
  | _ => fallback

@[reducible] def lookup_4_5_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 46408
  | 7 => 12577
  | _ => fallback

@[reducible] def lookup_4_5_5_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 30334
  | _ => fallback

@[reducible] def lookup_4_5_5_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 44834
  | _ => fallback

@[reducible] def lookup_4_5_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55422
  | 6 => 22383
  | _ => fallback

@[reducible] def lookup_4_5_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44052
  | 5 => 6125
  | _ => fallback

@[reducible] def lookup_4_5_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31844
  | 4 => 3423
  | _ => fallback

@[reducible] def lookup_4_5_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42822
  | 6 => 12020
  | _ => fallback

@[reducible] def lookup_4_5_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55681
  | 4 => 20063
  | 5 => 1908
  | _ => fallback

@[reducible] def lookup_4_5_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 47440
  | 3 => 6897
  | _ => fallback

@[reducible] def lookup_4_5_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54120
  | 5 => 28911
  | _ => fallback

@[reducible] def lookup_4_5_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44040
  | 4 => 6150
  | _ => fallback

@[reducible] def lookup_4_5_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 23878
  | 3 => 2256
  | _ => fallback

@[reducible] def lookup_4_5_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 13784
  | _ => fallback

@[reducible] def lookup_4_5_5_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30359
  | _ => fallback

@[reducible] def lookup_4_5_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 45959
  | 2 => 13203
  | _ => fallback

@[reducible] def lookup_4_5_6_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 45874
  | _ => fallback

@[reducible] def lookup_4_5_6_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 31794
  | _ => fallback

@[reducible] def lookup_4_5_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 17341
  | _ => fallback

@[reducible] def lookup_4_5_6_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 29710
  | _ => fallback

@[reducible] def lookup_4_5_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47496
  | 5 => 13192
  | _ => fallback

@[reducible] def lookup_4_5_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33290
  | 4 => 3942
  | _ => fallback

@[reducible] def lookup_4_5_6_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31819
  | _ => fallback

@[reducible] def lookup_4_5_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 46942
  | 3 => 14430
  | _ => fallback

@[reducible] def lookup_4_5_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 31250
  | _ => fallback

@[reducible] def lookup_4_6_1_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43832
  | _ => fallback

@[reducible] def lookup_4_6_1_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 43735
  | _ => fallback

@[reducible] def lookup_4_6_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54117
  | 5 => 28899
  | _ => fallback

@[reducible] def lookup_4_6_1_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44946
  | 4 => 13484
  | _ => fallback

@[reducible] def lookup_4_6_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46390
  | 5 => 12559
  | _ => fallback

@[reducible] def lookup_4_6_1_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30347
  | _ => fallback

@[reducible] def lookup_4_6_1_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30717
  | _ => fallback

@[reducible] def lookup_4_6_1_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 44916
  | 3 => 13706
  | _ => fallback

@[reducible] def lookup_4_6_2_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 44899
  | _ => fallback

@[reducible] def lookup_4_6_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54524
  | 6 => 30433
  | _ => fallback

@[reducible] def lookup_4_6_2_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46013
  | 5 => 14726
  | _ => fallback

@[reducible] def lookup_4_6_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 54479
  | 7 => 28184
  | _ => fallback

@[reducible] def lookup_4_6_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42830
  | 6 => 12056
  | _ => fallback

@[reducible] def lookup_4_6_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54880
  | 4 => 23835
  | 5 => 2965
  | _ => fallback

@[reducible] def lookup_4_6_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 16007
  | _ => fallback

@[reducible] def lookup_4_6_2_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 44861
  | _ => fallback

@[reducible] def lookup_4_6_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55429
  | 5 => 22378
  | _ => fallback

@[reducible] def lookup_4_6_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44046
  | 4 => 6138
  | _ => fallback

@[reducible] def lookup_4_6_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 31954
  | 3 => 3436
  | _ => fallback

@[reducible] def lookup_4_6_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47417
  | 5 => 13761
  | _ => fallback

@[reducible] def lookup_4_6_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 54850
  | 3 => 23863
  | 4 => 2993
  | _ => fallback

@[reducible] def lookup_4_6_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 46019
  | 2 => 13237
  | _ => fallback

@[reducible] def lookup_4_6_2_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 45983
  | 3 => 14962
  | _ => fallback

@[reducible] def lookup_4_6_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 29730
  | _ => fallback

@[reducible] def lookup_4_6_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 47422
  | 7 => 13766
  | _ => fallback

@[reducible] def lookup_4_6_3_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 31869
  | _ => fallback

@[reducible] def lookup_4_6_3_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 45960
  | _ => fallback

@[reducible] def lookup_4_6_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55682
  | 6 => 23874
  | _ => fallback

@[reducible] def lookup_4_6_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45206
  | 5 => 6922
  | _ => fallback

@[reducible] def lookup_4_6_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33363
  | 4 => 3967
  | _ => fallback

@[reducible] def lookup_4_6_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44041
  | 6 => 13204
  | _ => fallback

@[reducible] def lookup_4_6_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55901
  | 4 => 21521
  | 5 => 2261
  | _ => fallback

@[reducible] def lookup_4_6_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 48391
  | 3 => 7754
  | _ => fallback

@[reducible] def lookup_4_6_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54531
  | 5 => 30445
  | _ => fallback

@[reducible] def lookup_4_6_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45200
  | 4 => 6934
  | _ => fallback

@[reducible] def lookup_4_6_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 25387
  | 3 => 2654
  | _ => fallback

@[reducible] def lookup_4_6_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 15029
  | _ => fallback

@[reducible] def lookup_4_6_3_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31881
  | _ => fallback

@[reducible] def lookup_4_6_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 47022
  | 2 => 14442
  | _ => fallback

@[reducible] def lookup_4_6_4_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 32241
  | _ => fallback

@[reducible] def lookup_4_6_4_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46037
  | 6 => 14967
  | _ => fallback

@[reducible] def lookup_4_6_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 48387
  | 7 => 15025
  | _ => fallback

@[reducible] def lookup_4_6_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55179
  | 5 => 25377
  | 6 => 3485
  | _ => fallback

@[reducible] def lookup_4_6_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47080
  | 4 => 14475
  | _ => fallback

@[reducible] def lookup_4_6_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54892
  | 6 => 31967
  | _ => fallback

@[reducible] def lookup_4_6_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46298
  | 5 => 7780
  | _ => fallback

@[reducible] def lookup_4_6_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 26905
  | 4 => 3098
  | _ => fallback

@[reducible] def lookup_4_6_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 16275
  | _ => fallback

@[reducible] def lookup_4_6_4_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45007
  | _ => fallback

@[reducible] def lookup_4_6_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55206
  | 4 => 25347
  | 5 => 3455
  | _ => fallback

@[reducible] def lookup_4_6_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 49294
  | 3 => 8674
  | _ => fallback

@[reducible] def lookup_4_6_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 33748
  | 2 => 4031
  | _ => fallback

@[reducible] def lookup_4_6_4_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46064
  | 4 => 14729
  | _ => fallback

@[reducible] def lookup_4_6_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 33472
  | 3 => 3980
  | _ => fallback

@[reducible] def lookup_4_6_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 16335
  | _ => fallback

@[reducible] def lookup_4_6_5_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47046
  | 6 => 16271
  | _ => fallback

@[reducible] def lookup_4_6_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31268
  | _ => fallback

@[reducible] def lookup_4_6_5_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 33389
  | _ => fallback

@[reducible] def lookup_4_6_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48022
  | 4 => 15732
  | _ => fallback

@[reducible] def lookup_4_6_5_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47073
  | 5 => 16018
  | _ => fallback

@[reducible] def lookup_4_6_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34861
  | 4 => 4564
  | _ => fallback

@[reducible] def lookup_4_6_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 17628
  | _ => fallback

@[reducible] def lookup_4_6_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 17348
  | _ => fallback

@[reducible] def lookup_4_7_1_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 29725
  | _ => fallback

@[reducible] def lookup_4_7_1_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47003
  | 5 => 16015
  | _ => fallback

@[reducible] def lookup_4_7_1_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45908
  | _ => fallback

@[reducible] def lookup_4_7_1_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31807
  | _ => fallback

@[reducible] def lookup_4_7_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 17345
  | _ => fallback

@[reducible] def lookup_4_7_1_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46973
  | 4 => 16266
  | _ => fallback

@[reducible] def lookup_4_7_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 31262
  | _ => fallback

@[reducible] def lookup_4_7_2_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 46943
  | _ => fallback

@[reducible] def lookup_4_7_2_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 33315
  | _ => fallback

@[reducible] def lookup_4_7_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 18727
  | _ => fallback

@[reducible] def lookup_4_7_2_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 31251
  | _ => fallback

@[reducible] def lookup_4_7_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48464
  | 5 => 14431
  | _ => fallback

@[reducible] def lookup_4_7_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34786
  | 4 => 4538
  | _ => fallback

@[reducible] def lookup_4_7_2_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33327
  | _ => fallback

@[reducible] def lookup_4_7_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 47946
  | 3 => 15720
  | _ => fallback

@[reducible] def lookup_4_7_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 32776
  | _ => fallback

@[reducible] def lookup_4_7_3_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47976
  | 6 => 17624
  | _ => fallback

@[reducible] def lookup_4_7_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32788
  | _ => fallback

@[reducible] def lookup_4_7_3_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34812
  | _ => fallback

@[reducible] def lookup_4_7_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48889
  | 4 => 17058
  | _ => fallback

@[reducible] def lookup_4_7_3_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48003
  | 5 => 17357
  | _ => fallback

@[reducible] def lookup_4_7_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36261
  | 4 => 5192
  | _ => fallback

@[reducible] def lookup_4_7_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 19024
  | _ => fallback

@[reducible] def lookup_4_7_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 18730
  | _ => fallback

@[reducible] def lookup_4_7_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34283
  | _ => fallback

@[reducible] def lookup_4_7_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20154
  | _ => fallback

@[reducible] def lookup_5_1_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42398
  | _ => fallback

@[reducible] def lookup_5_1_6_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26597
  | _ => fallback

@[reducible] def lookup_5_1_6_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43548
  | _ => fallback

@[reducible] def lookup_5_1_7_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44731
  | _ => fallback

@[reducible] def lookup_5_1_7_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28069
  | _ => fallback

@[reducible] def lookup_5_2_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52600
  | 6 => 26486
  | _ => fallback

@[reducible] def lookup_5_2_4_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41357
  | _ => fallback

@[reducible] def lookup_5_2_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42995
  | _ => fallback

@[reducible] def lookup_5_2_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53151
  | 4 => 25861
  | _ => fallback

@[reducible] def lookup_5_2_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52615
  | 5 => 26158
  | _ => fallback

@[reducible] def lookup_5_2_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44176
  | 4 => 10354
  | _ => fallback

@[reducible] def lookup_5_2_4_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 28030
  | _ => fallback

@[reducible] def lookup_5_2_4_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27658
  | _ => fallback

@[reducible] def lookup_5_2_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 44210
  | _ => fallback

@[reducible] def lookup_5_2_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53667
  | 5 => 27389
  | _ => fallback

@[reducible] def lookup_5_2_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54387
  | 6 => 27281
  | _ => fallback

@[reducible] def lookup_5_2_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40227
  | 5 => 9822
  | _ => fallback

@[reducible] def lookup_5_2_5_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28863
  | _ => fallback

@[reducible] def lookup_5_2_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44198
  | _ => fallback

@[reducible] def lookup_5_2_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54766
  | 4 => 19477
  | _ => fallback

@[reducible] def lookup_5_2_5_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 45363
  | 3 => 10871
  | _ => fallback

@[reducible] def lookup_5_2_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45319
  | 4 => 11431
  | _ => fallback

@[reducible] def lookup_5_2_5_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 28828
  | _ => fallback

@[reducible] def lookup_5_2_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 53189
  | 7 => 27696
  | _ => fallback

@[reducible] def lookup_5_2_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45332
  | 6 => 11444
  | _ => fallback

@[reducible] def lookup_5_2_6_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29578
  | _ => fallback

@[reducible] def lookup_5_2_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 45353
  | _ => fallback

@[reducible] def lookup_5_2_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55102
  | 5 => 20924
  | _ => fallback

@[reducible] def lookup_5_2_6_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46427
  | 4 => 11987
  | _ => fallback

@[reducible] def lookup_5_2_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53175
  | 6 => 28031
  | _ => fallback

@[reducible] def lookup_5_2_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41530
  | 5 => 10833
  | _ => fallback

@[reducible] def lookup_5_2_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 53704
  | 3 => 22395
  | 4 => 3255
  | _ => fallback

@[reducible] def lookup_5_2_6_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 12596
  | _ => fallback

@[reducible] def lookup_5_2_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53670
  | 4 => 27400
  | _ => fallback

@[reducible] def lookup_5_2_6_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 46448
  | 3 => 11944
  | _ => fallback

@[reducible] def lookup_5_2_6_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 29237
  | _ => fallback

@[reducible] def lookup_5_2_6_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 29577
  | _ => fallback

@[reducible] def lookup_5_2_7_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 29199
  | _ => fallback

@[reducible] def lookup_5_2_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46415
  | 6 => 12584
  | _ => fallback

@[reducible] def lookup_5_2_7_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30376
  | _ => fallback

@[reducible] def lookup_5_2_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54132
  | 5 => 28936
  | _ => fallback

@[reducible] def lookup_5_2_7_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47448
  | 4 => 13115
  | _ => fallback

@[reducible] def lookup_5_2_7_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 30734
  | _ => fallback

@[reducible] def lookup_5_2_7_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42638
  | _ => fallback

@[reducible] def lookup_5_2_7_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30409
  | _ => fallback

@[reducible] def lookup_5_2_7_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 13792
  | _ => fallback

@[reducible] def lookup_5_2_8_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31118
  | _ => fallback

@[reducible] def lookup_5_3_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43640
  | _ => fallback

@[reducible] def lookup_5_3_2_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28141
  | _ => fallback

@[reducible] def lookup_5_3_2_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44738
  | _ => fallback

@[reducible] def lookup_5_3_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 45365
  | _ => fallback

@[reducible] def lookup_5_3_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54121
  | 5 => 28913
  | _ => fallback

@[reducible] def lookup_5_3_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54773
  | 6 => 28779
  | _ => fallback

@[reducible] def lookup_5_3_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41544
  | 5 => 10879
  | _ => fallback

@[reducible] def lookup_5_3_3_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30361
  | _ => fallback

@[reducible] def lookup_5_3_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45347
  | _ => fallback

@[reducible] def lookup_5_3_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55109
  | 4 => 20918
  | _ => fallback

@[reducible] def lookup_5_3_3_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 46459
  | 3 => 11993
  | _ => fallback

@[reducible] def lookup_5_3_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46409
  | 4 => 12578
  | _ => fallback

@[reducible] def lookup_5_3_3_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 30326
  | _ => fallback

@[reducible] def lookup_5_3_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 44828
  | _ => fallback

@[reducible] def lookup_5_3_4_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 29690
  | _ => fallback

@[reducible] def lookup_5_3_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 55117
  | 7 => 30302
  | _ => fallback

@[reducible] def lookup_5_3_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42816
  | 6 => 12003
  | _ => fallback

@[reducible] def lookup_5_3_4_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31821
  | _ => fallback

@[reducible] def lookup_5_3_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56734
  | 6 => 42836
  | 7 => 15995
  | _ => fallback

@[reducible] def lookup_5_3_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54696
  | 5 => 17261
  | 6 => 2927
  | _ => fallback

@[reducible] def lookup_5_3_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44034
  | 4 => 6152
  | _ => fallback

@[reducible] def lookup_5_3_4_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 31230
  | _ => fallback

@[reducible] def lookup_5_3_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55116
  | 6 => 30254
  | _ => fallback

@[reducible] def lookup_5_3_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56774
  | 4 => 42039
  | 5 => 5386
  | _ => fallback

@[reducible] def lookup_5_3_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 55417
  | 3 => 18646
  | 4 => 1603
  | _ => fallback

@[reducible] def lookup_5_3_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 45953
  | 2 => 13185
  | _ => fallback

@[reducible] def lookup_5_3_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44827
  | _ => fallback

@[reducible] def lookup_5_3_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55409
  | 4 => 22384
  | _ => fallback

@[reducible] def lookup_5_3_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 44053
  | 3 => 6117
  | _ => fallback

@[reducible] def lookup_5_3_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 31836
  | 2 => 3415
  | _ => fallback

@[reducible] def lookup_5_3_4_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45867
  | _ => fallback

@[reducible] def lookup_5_3_4_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 31786
  | _ => fallback

@[reducible] def lookup_5_3_4_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 17337
  | _ => fallback

@[reducible] def lookup_5_3_5_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 45868
  | _ => fallback

@[reducible] def lookup_5_3_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 46443
  | _ => fallback

@[reducible] def lookup_5_3_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55410
  | 6 => 22390
  | _ => fallback

@[reducible] def lookup_5_3_5_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47491
  | 5 => 13175
  | _ => fallback

@[reducible] def lookup_5_3_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 55416
  | 7 => 31762
  | _ => fallback

@[reducible] def lookup_5_3_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56805
  | 5 => 43286
  | 6 => 6093
  | _ => fallback

@[reducible] def lookup_5_3_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55671
  | 4 => 20070
  | 5 => 1917
  | _ => fallback

@[reducible] def lookup_5_3_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 46936
  | 3 => 14413
  | _ => fallback

@[reducible] def lookup_5_3_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 46461
  | _ => fallback

@[reducible] def lookup_5_3_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55043
  | 5 => 18635
  | 6 => 3391
  | _ => fallback

@[reducible] def lookup_5_3_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44480
  | 4 => 2759
  | _ => fallback

@[reducible] def lookup_5_3_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 23886
  | 3 => 2273
  | _ => fallback

@[reducible] def lookup_5_3_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42815
  | 5 => 12002
  | _ => fallback

@[reducible] def lookup_5_3_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 55677
  | 3 => 20060
  | 4 => 1911
  | _ => fallback

@[reducible] def lookup_5_3_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 47474
  | 2 => 6889
  | _ => fallback

@[reducible] def lookup_5_3_5_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29689
  | _ => fallback

@[reducible] def lookup_5_3_5_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 47490
  | 3 => 13174
  | _ => fallback

@[reducible] def lookup_5_3_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 33282
  | 2 => 3934
  | _ => fallback

@[reducible] def lookup_5_3_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 47443
  | 7 => 13787
  | _ => fallback

@[reducible] def lookup_5_3_6_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 31861
  | _ => fallback

@[reducible] def lookup_5_3_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 45952
  | _ => fallback

@[reducible] def lookup_5_3_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55670
  | 6 => 23881
  | _ => fallback

@[reducible] def lookup_5_3_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45212
  | 5 => 6914
  | _ => fallback

@[reducible] def lookup_5_3_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33355
  | 4 => 3959
  | _ => fallback

@[reducible] def lookup_5_3_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44033
  | 6 => 13184
  | _ => fallback

@[reducible] def lookup_5_3_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55893
  | 4 => 21519
  | 5 => 2265
  | _ => fallback

@[reducible] def lookup_5_3_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 48413
  | 3 => 7746
  | _ => fallback

@[reducible] def lookup_5_3_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54535
  | 5 => 30458
  | _ => fallback

@[reducible] def lookup_5_3_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45194
  | 4 => 6947
  | _ => fallback

@[reducible] def lookup_5_3_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 25395
  | 3 => 2658
  | _ => fallback

@[reducible] def lookup_5_3_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 15051
  | _ => fallback

@[reducible] def lookup_5_3_6_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31894
  | _ => fallback

@[reducible] def lookup_5_3_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 47016
  | 2 => 14423
  | _ => fallback

@[reducible] def lookup_5_3_7_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 46935
  | _ => fallback

@[reducible] def lookup_5_3_7_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 33307
  | _ => fallback

@[reducible] def lookup_5_3_7_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 18723
  | _ => fallback

@[reducible] def lookup_5_3_7_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 31229
  | _ => fallback

@[reducible] def lookup_5_3_7_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48459
  | 5 => 14412
  | _ => fallback

@[reducible] def lookup_5_3_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34778
  | 4 => 4530
  | _ => fallback

@[reducible] def lookup_5_3_7_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33340
  | _ => fallback

@[reducible] def lookup_5_3_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 47940
  | 3 => 15702
  | _ => fallback

@[reducible] def lookup_5_3_7_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 32757
  | _ => fallback

@[reducible] def lookup_5_4_1_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45860
  | _ => fallback

@[reducible] def lookup_5_4_1_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29617
  | _ => fallback

@[reducible] def lookup_5_4_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 53705
  | 7 => 29239
  | _ => fallback

@[reducible] def lookup_5_4_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46429
  | 6 => 12598
  | _ => fallback

@[reducible] def lookup_5_4_2_4_8 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31120
  | _ => fallback

@[reducible] def lookup_5_4_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 46450
  | _ => fallback

@[reducible] def lookup_5_4_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55402
  | 5 => 22397
  | _ => fallback

@[reducible] def lookup_5_4_2_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47462
  | 4 => 13167
  | _ => fallback

@[reducible] def lookup_5_4_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53693
  | 6 => 29579
  | _ => fallback

@[reducible] def lookup_5_4_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42801
  | 5 => 11952
  | _ => fallback

@[reducible] def lookup_5_4_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 54167
  | 3 => 23893
  | 4 => 3777
  | _ => fallback

@[reducible] def lookup_5_4_2_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 13806
  | _ => fallback

@[reducible] def lookup_5_4_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54136
  | 4 => 28947
  | _ => fallback

@[reducible] def lookup_5_4_2_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 47481
  | 3 => 13121
  | _ => fallback

@[reducible] def lookup_5_4_2_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 30775
  | _ => fallback

@[reducible] def lookup_5_4_2_8_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 31119
  | _ => fallback

@[reducible] def lookup_5_4_3_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 46929
  | _ => fallback

@[reducible] def lookup_5_4_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 47476
  | _ => fallback

@[reducible] def lookup_5_4_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55664
  | 6 => 23888
  | _ => fallback

@[reducible] def lookup_5_4_3_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48433
  | 5 => 14405
  | _ => fallback

@[reducible] def lookup_5_4_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 55678
  | 7 => 33270
  | _ => fallback

@[reducible] def lookup_5_4_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56828
  | 5 => 44482
  | 6 => 6877
  | _ => fallback

@[reducible] def lookup_5_4_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55887
  | 4 => 21527
  | 5 => 2275
  | _ => fallback

@[reducible] def lookup_5_4_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 47934
  | 3 => 15694
  | _ => fallback

@[reducible] def lookup_5_4_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 47483
  | _ => fallback

@[reducible] def lookup_5_4_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55348
  | 5 => 20052
  | 6 => 3922
  | _ => fallback

@[reducible] def lookup_5_4_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45616
  | 4 => 3222
  | _ => fallback

@[reducible] def lookup_5_4_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 25402
  | 3 => 2678
  | _ => fallback

@[reducible] def lookup_5_4_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44019
  | 5 => 13130
  | _ => fallback

@[reducible] def lookup_5_4_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 55899
  | 3 => 21511
  | 4 => 2268
  | _ => fallback

@[reducible] def lookup_5_4_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 48444
  | 2 => 7734
  | _ => fallback

@[reducible] def lookup_5_4_3_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31158
  | _ => fallback

@[reducible] def lookup_5_4_3_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 48450
  | 3 => 14354
  | _ => fallback

@[reducible] def lookup_5_4_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 34766
  | 2 => 4518
  | _ => fallback

@[reducible] def lookup_5_4_4_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 31159
  | _ => fallback

@[reducible] def lookup_5_4_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 54158
  | 8 => 31121
  | _ => fallback

@[reducible] def lookup_5_4_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 44020
  | 7 => 13131
  | _ => fallback

@[reducible] def lookup_5_4_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54579
  | 5 => 25409
  | 6 => 4353
  | _ => fallback

@[reducible] def lookup_5_4_4_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 15072
  | _ => fallback

@[reducible] def lookup_5_4_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 48446
  | _ => fallback

@[reducible] def lookup_5_4_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55613
  | 6 => 21500
  | 7 => 4503
  | _ => fallback

@[reducible] def lookup_5_4_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46691
  | 5 => 3740
  | _ => fallback

@[reducible] def lookup_5_4_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 26934
  | 4 => 3134
  | _ => fallback

@[reducible] def lookup_5_4_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 54168
  | 7 => 30777
  | _ => fallback

@[reducible] def lookup_5_4_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56844
  | 5 => 45618
  | 6 => 7719
  | _ => fallback

@[reducible] def lookup_5_4_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55840
  | 4 => 8582
  | 5 => 440
  | _ => fallback

@[reducible] def lookup_5_4_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 45181
  | 3 => 4312
  | 4 => 179
  | _ => fallback

@[reducible] def lookup_5_4_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 32688
  | 2 => 4988
  | _ => fallback

@[reducible] def lookup_5_4_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55663
  | 5 => 23895
  | _ => fallback

@[reducible] def lookup_5_4_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46690
  | 4 => 3738
  | _ => fallback

@[reducible] def lookup_5_4_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 54569
  | 2 => 22983
  | 3 => 556
  | _ => fallback

@[reducible] def lookup_5_4_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 14365
  | _ => fallback

@[reducible] def lookup_5_4_4_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46928
  | _ => fallback

@[reducible] def lookup_5_4_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 54578
  | 3 => 25408
  | 4 => 4352
  | _ => fallback

@[reducible] def lookup_5_4_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 49351
  | 2 => 8638
  | _ => fallback

@[reducible] def lookup_5_4_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 0 => 32651
  | 1 => 5156
  | _ => fallback

@[reducible] def lookup_5_4_4_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 32301
  | _ => fallback

@[reducible] def lookup_5_4_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 54551
  | 7 => 30490
  | _ => fallback

@[reducible] def lookup_5_4_5_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48451
  | 6 => 14355
  | _ => fallback

@[reducible] def lookup_5_4_5_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32302
  | _ => fallback

@[reducible] def lookup_5_4_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 45180
  | 7 => 14364
  | _ => fallback

@[reducible] def lookup_5_4_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56089
  | 5 => 22995
  | 6 => 2673
  | _ => fallback

@[reducible] def lookup_5_4_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49352
  | 4 => 8654
  | _ => fallback

@[reducible] def lookup_5_4_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55886
  | 6 => 25404
  | _ => fallback

@[reducible] def lookup_5_4_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47703
  | 5 => 4310
  | _ => fallback

@[reducible] def lookup_5_4_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 54918
  | 3 => 24489
  | 4 => 694
  | _ => fallback

@[reducible] def lookup_5_4_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 15641
  | _ => fallback

@[reducible] def lookup_5_4_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47464
  | 6 => 13808
  | _ => fallback

@[reducible] def lookup_5_4_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56077
  | 4 => 23010
  | 5 => 2680
  | _ => fallback

@[reducible] def lookup_5_4_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 46280
  | 3 => 4938
  | 4 => 233
  | _ => fallback

@[reducible] def lookup_5_4_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 32021
  | 2 => 3128
  | _ => fallback

@[reducible] def lookup_5_4_5_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48432
  | 4 => 14404
  | _ => fallback

@[reducible] def lookup_5_4_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 26933
  | 3 => 3133
  | _ => fallback

@[reducible] def lookup_5_4_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 15651
  | _ => fallback

@[reducible] def lookup_5_4_5_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 15071
  | _ => fallback

@[reducible] def lookup_5_4_6_0_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 32649
  | _ => fallback

@[reducible] def lookup_5_4_6_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 32687
  | _ => fallback

@[reducible] def lookup_5_4_6_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49358
  | 6 => 15640
  | _ => fallback

@[reducible] def lookup_5_4_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36241
  | 5 => 5172
  | _ => fallback

@[reducible] def lookup_5_4_6_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 47933
  | _ => fallback

@[reducible] def lookup_5_4_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54943
  | 5 => 26940
  | 6 => 4987
  | _ => fallback

@[reducible] def lookup_5_4_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50196
  | 4 => 9615
  | _ => fallback

@[reducible] def lookup_5_4_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 34162
  | 3 => 5870
  | _ => fallback

@[reducible] def lookup_5_4_6_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49341
  | 5 => 15693
  | _ => fallback

@[reducible] def lookup_5_4_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28472
  | 4 => 3644
  | _ => fallback

@[reducible] def lookup_5_4_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 16974
  | _ => fallback

@[reducible] def lookup_5_4_6_4_0 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32650
  | _ => fallback

@[reducible] def lookup_5_4_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 48877
  | 3 => 17030
  | _ => fallback

@[reducible] def lookup_5_4_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 34198
  | 2 => 5679
  | _ => fallback

@[reducible] def lookup_5_4_7_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33811
  | _ => fallback

@[reducible] def lookup_5_4_7_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 16384
  | _ => fallback

@[reducible] def lookup_5_5_1_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 30736
  | _ => fallback

@[reducible] def lookup_5_5_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47450
  | 6 => 13794
  | _ => fallback

@[reducible] def lookup_5_5_1_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31909
  | _ => fallback

@[reducible] def lookup_5_5_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54547
  | 5 => 30481
  | _ => fallback

@[reducible] def lookup_5_5_1_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48420
  | 4 => 14347
  | _ => fallback

@[reducible] def lookup_5_5_1_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 32260
  | _ => fallback

@[reducible] def lookup_5_5_1_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43868
  | _ => fallback

@[reducible] def lookup_5_5_1_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31944
  | _ => fallback

@[reducible] def lookup_5_5_1_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 15058
  | _ => fallback

@[reducible] def lookup_5_5_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 48415
  | 7 => 15053
  | _ => fallback

@[reducible] def lookup_5_5_2_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 33381
  | _ => fallback

@[reducible] def lookup_5_5_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 47017
  | _ => fallback

@[reducible] def lookup_5_5_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55894
  | 6 => 25397
  | _ => fallback

@[reducible] def lookup_5_5_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46310
  | 5 => 7772
  | _ => fallback

@[reducible] def lookup_5_5_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34853
  | 4 => 4556
  | _ => fallback

@[reducible] def lookup_5_5_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45195
  | 6 => 14424
  | _ => fallback

@[reducible] def lookup_5_5_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56083
  | 4 => 23003
  | 5 => 2670
  | _ => fallback

@[reducible] def lookup_5_5_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 49323
  | 3 => 8666
  | _ => fallback

@[reducible] def lookup_5_5_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54904
  | 5 => 31994
  | _ => fallback

@[reducible] def lookup_5_5_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46292
  | 4 => 7807
  | _ => fallback

@[reducible] def lookup_5_5_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 26927
  | 3 => 3110
  | _ => fallback

@[reducible] def lookup_5_5_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 16364
  | _ => fallback

@[reducible] def lookup_5_5_2_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33416
  | _ => fallback

@[reducible] def lookup_5_5_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 48016
  | 2 => 15714
  | _ => fallback

@[reducible] def lookup_5_5_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 54916
  | 7 => 32014
  | _ => fallback

@[reducible] def lookup_5_5_3_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49330
  | 6 => 15633
  | _ => fallback

@[reducible] def lookup_5_5_3_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33770
  | _ => fallback

@[reducible] def lookup_5_5_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 46281
  | 7 => 15652
  | _ => fallback

@[reducible] def lookup_5_5_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56243
  | 5 => 24501
  | 6 => 3126
  | _ => fallback

@[reducible] def lookup_5_5_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50169
  | 4 => 9631
  | _ => fallback

@[reducible] def lookup_5_5_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56078
  | 6 => 26929
  | _ => fallback

@[reducible] def lookup_5_5_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48654
  | 5 => 4941
  | _ => fallback

@[reducible] def lookup_5_5_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 55239
  | 3 => 26010
  | 4 => 858
  | _ => fallback

@[reducible] def lookup_5_5_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 16966
  | _ => fallback

@[reducible] def lookup_5_5_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48422
  | 6 => 15060
  | _ => fallback

@[reducible] def lookup_5_5_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56237
  | 4 => 24507
  | 5 => 3124
  | _ => fallback

@[reducible] def lookup_5_5_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 47318
  | 3 => 5625
  | 4 => 305
  | _ => fallback

@[reducible] def lookup_5_5_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 33529
  | 2 => 3637
  | _ => fallback

@[reducible] def lookup_5_5_3_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49329
  | 4 => 15632
  | _ => fallback

@[reducible] def lookup_5_5_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 28465
  | 3 => 3617
  | _ => fallback

@[reducible] def lookup_5_5_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 16986
  | _ => fallback

@[reducible] def lookup_5_5_3_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 16370
  | _ => fallback

@[reducible] def lookup_5_5_4_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 45042
  | _ => fallback

@[reducible] def lookup_5_5_4_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 33464
  | _ => fallback

@[reducible] def lookup_5_5_4_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 16371
  | _ => fallback

@[reducible] def lookup_5_5_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 55230
  | 7 => 33512
  | _ => fallback

@[reducible] def lookup_5_5_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47330
  | 6 => 8728
  | _ => fallback

@[reducible] def lookup_5_5_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28466
  | 5 => 3619
  | _ => fallback

@[reducible] def lookup_5_5_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 17725
  | _ => fallback

@[reducible] def lookup_5_5_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 49325
  | 7 => 16366
  | _ => fallback

@[reducible] def lookup_5_5_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56373
  | 5 => 26021
  | 6 => 3635
  | _ => fallback

@[reducible] def lookup_5_5_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48293
  | 4 => 6374
  | 5 => 390
  | _ => fallback

@[reducible] def lookup_5_5_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 34962
  | 3 => 4183
  | _ => fallback

@[reducible] def lookup_5_5_4_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 32262
  | _ => fallback

@[reducible] def lookup_5_5_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47347
  | 5 => 8693
  | _ => fallback

@[reducible] def lookup_5_5_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 55512
  | 3 => 27544
  | 4 => 1048
  | _ => fallback

@[reducible] def lookup_5_5_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 46154
  | 2 => 9708
  | 3 => 492
  | _ => fallback

@[reducible] def lookup_5_5_4_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33429
  | _ => fallback

@[reducible] def lookup_5_5_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 50168
  | 3 => 9643
  | _ => fallback

@[reducible] def lookup_5_5_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 35009
  | 2 => 4201
  | _ => fallback

@[reducible] def lookup_5_5_4_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 33769
  | _ => fallback

@[reducible] def lookup_5_5_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 17724
  | _ => fallback

@[reducible] def lookup_5_5_5_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 34915
  | _ => fallback

@[reducible] def lookup_5_5_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48956
  | 5 => 17052
  | _ => fallback

@[reducible] def lookup_5_5_5_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50175
  | 6 => 16965
  | _ => fallback

@[reducible] def lookup_5_5_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30005
  | 5 => 4181
  | _ => fallback

@[reducible] def lookup_5_5_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 18366
  | _ => fallback

@[reducible] def lookup_5_5_5_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34880
  | _ => fallback

@[reducible] def lookup_5_5_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50949
  | 4 => 10671
  | _ => fallback

@[reducible] def lookup_5_5_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 36392
  | 3 => 4798
  | _ => fallback

@[reducible] def lookup_5_5_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36327
  | 4 => 5212
  | _ => fallback

@[reducible] def lookup_5_5_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 18344
  | _ => fallback

@[reducible] def lookup_5_5_6_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 17731
  | _ => fallback

@[reducible] def lookup_5_5_6_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35257
  | _ => fallback

@[reducible] def lookup_5_5_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 19128
  | _ => fallback

@[reducible] def lookup_5_6_0_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32648
  | _ => fallback

@[reducible] def lookup_5_6_1_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 47941
  | _ => fallback

@[reducible] def lookup_5_6_1_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34804
  | _ => fallback

@[reducible] def lookup_5_6_1_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20151
  | _ => fallback

@[reducible] def lookup_5_6_1_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 32758
  | _ => fallback

@[reducible] def lookup_5_6_1_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49366
  | 5 => 15703
  | _ => fallback

@[reducible] def lookup_5_6_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36253
  | 4 => 5184
  | _ => fallback

@[reducible] def lookup_5_6_1_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34839
  | _ => fallback

@[reducible] def lookup_5_6_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 48883
  | 3 => 17040
  | _ => fallback

@[reducible] def lookup_5_6_1_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 34265
  | _ => fallback

@[reducible] def lookup_5_6_2_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 34161
  | _ => fallback

@[reducible] def lookup_5_6_2_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 34199
  | _ => fallback

@[reducible] def lookup_5_6_2_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50203
  | 6 => 16975
  | _ => fallback

@[reducible] def lookup_5_6_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37680
  | 5 => 5886
  | _ => fallback

@[reducible] def lookup_5_6_2_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 48878
  | _ => fallback

@[reducible] def lookup_5_6_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55263
  | 5 => 28479
  | 6 => 5680
  | _ => fallback

@[reducible] def lookup_5_6_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50976
  | 4 => 10655
  | _ => fallback

@[reducible] def lookup_5_6_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 35650
  | 3 => 6648
  | _ => fallback

@[reducible] def lookup_5_6_2_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50186
  | 5 => 17031
  | _ => fallback

@[reducible] def lookup_5_6_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30012
  | 4 => 4210
  | _ => fallback

@[reducible] def lookup_5_6_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 18354
  | _ => fallback

@[reducible] def lookup_5_6_2_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34160
  | _ => fallback

@[reducible] def lookup_5_6_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 49756
  | 3 => 18412
  | _ => fallback

@[reducible] def lookup_5_6_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 35685
  | 2 => 6436
  | _ => fallback

@[reducible] def lookup_5_6_3_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 36315
  | _ => fallback

@[reducible] def lookup_5_6_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49762
  | 5 => 18424
  | _ => fallback

@[reducible] def lookup_5_6_3_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50956
  | 6 => 18345
  | _ => fallback

@[reducible] def lookup_5_6_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31534
  | 5 => 4801
  | _ => fallback

@[reducible] def lookup_5_6_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 19779
  | _ => fallback

@[reducible] def lookup_5_6_3_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36280
  | _ => fallback

@[reducible] def lookup_5_6_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51668
  | 4 => 11756
  | _ => fallback

@[reducible] def lookup_5_6_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 37757
  | 3 => 5476
  | _ => fallback

@[reducible] def lookup_5_6_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37692
  | 4 => 5898
  | _ => fallback

@[reducible] def lookup_5_6_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 19767
  | _ => fallback

@[reducible] def lookup_5_6_4_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 35750
  | _ => fallback

@[reducible] def lookup_5_6_4_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 35649
  | _ => fallback

@[reducible] def lookup_5_6_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50572
  | 5 => 19840
  | _ => fallback

@[reducible] def lookup_5_6_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37144
  | 4 => 7256
  | _ => fallback

@[reducible] def lookup_5_6_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 39085
  | 5 => 6664
  | _ => fallback

@[reducible] def lookup_5_6_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 21227
  | _ => fallback

@[reducible] def lookup_5_6_4_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 21608
  | _ => fallback

@[reducible] def lookup_5_6_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 37110
  | 3 => 7489
  | _ => fallback

@[reducible] def lookup_5_7_1_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35300
  | _ => fallback

@[reducible] def lookup_5_7_1_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 17745
  | _ => fallback

@[reducible] def lookup_5_7_2_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 19135
  | _ => fallback

@[reducible] def lookup_5_7_2_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36720
  | _ => fallback

@[reducible] def lookup_5_7_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 20574
  | _ => fallback

@[reducible] def lookup_6_1_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42631
  | _ => fallback

@[reducible] def lookup_6_1_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29193
  | _ => fallback

@[reducible] def lookup_6_1_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43849
  | _ => fallback

@[reducible] def lookup_6_1_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 43773
  | _ => fallback

@[reducible] def lookup_6_1_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54129
  | 5 => 28925
  | _ => fallback

@[reducible] def lookup_6_1_5_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44980
  | 4 => 13489
  | _ => fallback

@[reducible] def lookup_6_1_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46396
  | 5 => 12565
  | _ => fallback

@[reducible] def lookup_6_1_5_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30398
  | _ => fallback

@[reducible] def lookup_6_1_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30723
  | _ => fallback

@[reducible] def lookup_6_1_5_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 44953
  | 3 => 13712
  | _ => fallback

@[reducible] def lookup_6_1_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 30729
  | _ => fallback

@[reducible] def lookup_6_1_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47429
  | 6 => 13773
  | _ => fallback

@[reducible] def lookup_6_1_6_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31919
  | _ => fallback

@[reducible] def lookup_6_1_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54543
  | 5 => 30469
  | _ => fallback

@[reducible] def lookup_6_1_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48399
  | 4 => 14343
  | _ => fallback

@[reducible] def lookup_6_1_6_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 32253
  | _ => fallback

@[reducible] def lookup_6_1_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43860
  | _ => fallback

@[reducible] def lookup_6_1_6_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31932
  | _ => fallback

@[reducible] def lookup_6_1_6_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 15037
  | _ => fallback

@[reducible] def lookup_6_1_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 32248
  | _ => fallback

@[reducible] def lookup_6_1_7_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46071
  | 5 => 14974
  | _ => fallback

@[reducible] def lookup_6_1_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45023
  | _ => fallback

@[reducible] def lookup_6_1_7_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33440
  | _ => fallback

@[reducible] def lookup_6_1_7_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 16283
  | _ => fallback

@[reducible] def lookup_6_1_7_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46096
  | 4 => 14735
  | _ => fallback

@[reducible] def lookup_6_1_7_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 33756
  | _ => fallback

@[reducible] def lookup_6_2_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45008
  | _ => fallback

@[reducible] def lookup_6_2_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 44917
  | _ => fallback

@[reducible] def lookup_6_2_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54532
  | 5 => 30447
  | _ => fallback

@[reducible] def lookup_6_2_3_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46065
  | 4 => 14731
  | _ => fallback

@[reducible] def lookup_6_2_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47423
  | 5 => 13767
  | _ => fallback

@[reducible] def lookup_6_2_3_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31883
  | _ => fallback

@[reducible] def lookup_6_2_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32242
  | _ => fallback

@[reducible] def lookup_6_2_3_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 46038
  | 3 => 14968
  | _ => fallback

@[reducible] def lookup_6_2_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 46020
  | _ => fallback

@[reducible] def lookup_6_2_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54893
  | 6 => 31969
  | _ => fallback

@[reducible] def lookup_6_2_4_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47074
  | 5 => 16020
  | _ => fallback

@[reducible] def lookup_6_2_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 54851
  | 7 => 29731
  | _ => fallback

@[reducible] def lookup_6_2_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44047
  | 6 => 13238
  | _ => fallback

@[reducible] def lookup_6_2_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55207
  | 4 => 25349
  | 5 => 3457
  | _ => fallback

@[reducible] def lookup_6_2_4_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 17350
  | _ => fallback

@[reducible] def lookup_6_2_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 45984
  | _ => fallback

@[reducible] def lookup_6_2_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55686
  | 5 => 23875
  | _ => fallback

@[reducible] def lookup_6_2_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45207
  | 4 => 6936
  | _ => fallback

@[reducible] def lookup_6_2_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 33474
  | 3 => 3982
  | _ => fallback

@[reducible] def lookup_6_2_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48388
  | 5 => 15026
  | _ => fallback

@[reducible] def lookup_6_2_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 55180
  | 3 => 25378
  | 4 => 3486
  | _ => fallback

@[reducible] def lookup_6_2_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 47081
  | 2 => 14476
  | _ => fallback

@[reducible] def lookup_6_2_4_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 47047
  | 3 => 16272
  | _ => fallback

@[reducible] def lookup_6_2_4_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 31269
  | _ => fallback

@[reducible] def lookup_6_2_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 48394
  | 7 => 15032
  | _ => fallback

@[reducible] def lookup_6_2_5_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 33391
  | _ => fallback

@[reducible] def lookup_6_2_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 47023
  | _ => fallback

@[reducible] def lookup_6_2_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55902
  | 6 => 25390
  | _ => fallback

@[reducible] def lookup_6_2_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46304
  | 5 => 7782
  | _ => fallback

@[reducible] def lookup_6_2_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34863
  | 4 => 4566
  | _ => fallback

@[reducible] def lookup_6_2_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45201
  | 6 => 14443
  | _ => fallback

@[reducible] def lookup_6_2_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56090
  | 4 => 23005
  | 5 => 2665
  | _ => fallback

@[reducible] def lookup_6_2_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 49302
  | 3 => 8676
  | _ => fallback

@[reducible] def lookup_6_2_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54900
  | 5 => 31982
  | _ => fallback

@[reducible] def lookup_6_2_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46299
  | 4 => 7795
  | _ => fallback

@[reducible] def lookup_6_2_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 26920
  | 3 => 3105
  | _ => fallback

@[reducible] def lookup_6_2_5_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 16343
  | _ => fallback

@[reducible] def lookup_6_2_5_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33404
  | _ => fallback

@[reducible] def lookup_6_2_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 48023
  | 2 => 15733
  | _ => fallback

@[reducible] def lookup_6_2_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 33751
  | _ => fallback

@[reducible] def lookup_6_2_6_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47097
  | 6 => 16278
  | _ => fallback

@[reducible] def lookup_6_2_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 49297
  | 7 => 16338
  | _ => fallback

@[reducible] def lookup_6_2_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55465
  | 5 => 26908
  | 6 => 4034
  | _ => fallback

@[reducible] def lookup_6_2_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48077
  | 4 => 15763
  | _ => fallback

@[reducible] def lookup_6_2_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55218
  | 6 => 33488
  | _ => fallback

@[reducible] def lookup_6_2_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47336
  | 5 => 8704
  | _ => fallback

@[reducible] def lookup_6_2_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28445
  | 4 => 3603
  | _ => fallback

@[reducible] def lookup_6_2_6_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 17636
  | _ => fallback

@[reducible] def lookup_6_2_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46122
  | _ => fallback

@[reducible] def lookup_6_2_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55490
  | 4 => 26877
  | 5 => 4003
  | _ => fallback

@[reducible] def lookup_6_2_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 50142
  | 3 => 9654
  | _ => fallback

@[reducible] def lookup_6_2_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 35237
  | 2 => 4635
  | _ => fallback

@[reducible] def lookup_6_2_6_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47122
  | 4 => 16024
  | _ => fallback

@[reducible] def lookup_6_2_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 34971
  | 3 => 4581
  | _ => fallback

@[reducible] def lookup_6_2_6_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 17697
  | _ => fallback

@[reducible] def lookup_6_2_7_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48045
  | 6 => 17631
  | _ => fallback

@[reducible] def lookup_6_2_7_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32794
  | _ => fallback

@[reducible] def lookup_6_2_7_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34891
  | _ => fallback

@[reducible] def lookup_6_2_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48962
  | 4 => 17070
  | _ => fallback

@[reducible] def lookup_6_2_7_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48070
  | 5 => 17363
  | _ => fallback

@[reducible] def lookup_6_2_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36338
  | 4 => 5223
  | _ => fallback

@[reducible] def lookup_6_2_7_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 19032
  | _ => fallback

@[reducible] def lookup_6_2_7_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 18736
  | _ => fallback

@[reducible] def lookup_6_3_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 32255
  | _ => fallback

@[reducible] def lookup_6_3_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48401
  | 6 => 15039
  | _ => fallback

@[reducible] def lookup_6_3_2_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33431
  | _ => fallback

@[reducible] def lookup_6_3_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54912
  | 5 => 32004
  | _ => fallback

@[reducible] def lookup_6_3_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49309
  | 4 => 15627
  | _ => fallback

@[reducible] def lookup_6_3_2_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 33763
  | _ => fallback

@[reducible] def lookup_6_3_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45035
  | _ => fallback

@[reducible] def lookup_6_3_2_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33454
  | _ => fallback

@[reducible] def lookup_6_3_2_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 16350
  | _ => fallback

@[reducible] def lookup_6_3_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 49304
  | 7 => 16345
  | _ => fallback

@[reducible] def lookup_6_3_3_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34882
  | _ => fallback

@[reducible] def lookup_6_3_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 48017
  | _ => fallback

@[reducible] def lookup_6_3_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56084
  | 6 => 26922
  | _ => fallback

@[reducible] def lookup_6_3_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47342
  | 5 => 8695
  | _ => fallback

@[reducible] def lookup_6_3_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36329
  | 4 => 5214
  | _ => fallback

@[reducible] def lookup_6_3_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46293
  | 6 => 15715
  | _ => fallback

@[reducible] def lookup_6_3_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56244
  | 4 => 24509
  | 5 => 3120
  | _ => fallback

@[reducible] def lookup_6_3_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 50149
  | 3 => 9645
  | _ => fallback

@[reducible] def lookup_6_3_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55226
  | 5 => 33502
  | _ => fallback

@[reducible] def lookup_6_3_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47331
  | 4 => 8718
  | _ => fallback

@[reducible] def lookup_6_3_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 28459
  | 3 => 3612
  | _ => fallback

@[reducible] def lookup_6_3_3_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 17704
  | _ => fallback

@[reducible] def lookup_6_3_3_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34905
  | _ => fallback

@[reducible] def lookup_6_3_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 48957
  | 2 => 17053
  | _ => fallback

@[reducible] def lookup_6_3_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 55237
  | 7 => 33520
  | _ => fallback

@[reducible] def lookup_6_3_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50156
  | 6 => 16960
  | _ => fallback

@[reducible] def lookup_6_3_4_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35251
  | _ => fallback

@[reducible] def lookup_6_3_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 47319
  | 7 => 16987
  | _ => fallback

@[reducible] def lookup_6_3_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56379
  | 5 => 26023
  | 6 => 3632
  | _ => fallback

@[reducible] def lookup_6_3_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50931
  | 4 => 10673
  | _ => fallback

@[reducible] def lookup_6_3_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56238
  | 6 => 28461
  | _ => fallback

@[reducible] def lookup_6_3_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49541
  | 5 => 5628
  | _ => fallback

@[reducible] def lookup_6_3_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 55518
  | 3 => 27546
  | 4 => 1052
  | _ => fallback

@[reducible] def lookup_6_3_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 18339
  | _ => fallback

@[reducible] def lookup_6_3_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49311
  | 6 => 16352
  | _ => fallback

@[reducible] def lookup_6_3_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56374
  | 4 => 26030
  | 5 => 3630
  | _ => fallback

@[reducible] def lookup_6_3_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 48294
  | 3 => 6376
  | 4 => 394
  | _ => fallback

@[reducible] def lookup_6_3_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 35016
  | 2 => 4198
  | _ => fallback

@[reducible] def lookup_6_3_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50155
  | 4 => 16959
  | _ => fallback

@[reducible] def lookup_6_3_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 29998
  | 3 => 4173
  | _ => fallback

@[reducible] def lookup_6_3_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 18367
  | _ => fallback

@[reducible] def lookup_6_3_4_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 17710
  | _ => fallback

@[reducible] def lookup_6_3_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 46149
  | _ => fallback

@[reducible] def lookup_6_3_5_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 34953
  | _ => fallback

@[reducible] def lookup_6_3_5_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 17711
  | _ => fallback

@[reducible] def lookup_6_3_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 55510
  | 7 => 35000
  | _ => fallback

@[reducible] def lookup_6_3_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48305
  | 6 => 9699
  | _ => fallback

@[reducible] def lookup_6_3_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29999
  | 5 => 4175
  | _ => fallback

@[reducible] def lookup_6_3_5_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 19108
  | _ => fallback

@[reducible] def lookup_6_3_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 50151
  | 7 => 17706
  | _ => fallback

@[reducible] def lookup_6_3_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56486
  | 5 => 27558
  | 6 => 4196
  | _ => fallback

@[reducible] def lookup_6_3_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49208
  | 4 => 7189
  | 5 => 501
  | _ => fallback

@[reducible] def lookup_6_3_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 36429
  | 3 => 4793
  | _ => fallback

@[reducible] def lookup_6_3_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 33765
  | _ => fallback

@[reducible] def lookup_6_3_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48316
  | 5 => 9675
  | _ => fallback

@[reducible] def lookup_6_3_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 55754
  | 3 => 29083
  | 4 => 1277
  | _ => fallback

@[reducible] def lookup_6_3_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 47199
  | 2 => 10742
  | 3 => 622
  | _ => fallback

@[reducible] def lookup_6_3_5_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34929
  | _ => fallback

@[reducible] def lookup_6_3_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 50930
  | 3 => 10687
  | _ => fallback

@[reducible] def lookup_6_3_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 36472
  | 2 => 4817
  | _ => fallback

@[reducible] def lookup_6_3_5_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 35250
  | _ => fallback

@[reducible] def lookup_6_3_5_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 19107
  | _ => fallback

@[reducible] def lookup_6_3_6_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 36383
  | _ => fallback

@[reducible] def lookup_6_3_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49831
  | 5 => 18436
  | _ => fallback

@[reducible] def lookup_6_3_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50937
  | 6 => 18338
  | _ => fallback

@[reducible] def lookup_6_3_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31527
  | 5 => 4791
  | _ => fallback

@[reducible] def lookup_6_3_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 19791
  | _ => fallback

@[reducible] def lookup_6_3_6_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36359
  | _ => fallback

@[reducible] def lookup_6_3_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51649
  | 4 => 11776
  | _ => fallback

@[reducible] def lookup_6_3_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 37826
  | 3 => 5466
  | _ => fallback

@[reducible] def lookup_6_3_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37771
  | 4 => 5931
  | _ => fallback

@[reducible] def lookup_6_3_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 19760
  | _ => fallback

@[reducible] def lookup_6_3_7_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 19114
  | _ => fallback

@[reducible] def lookup_6_3_7_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36713
  | _ => fallback

@[reducible] def lookup_6_3_7_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 20552
  | _ => fallback

@[reducible] def lookup_6_4_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 33758
  | _ => fallback

@[reducible] def lookup_6_4_1_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47129
  | 5 => 16285
  | _ => fallback

@[reducible] def lookup_6_4_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46138
  | _ => fallback

@[reducible] def lookup_6_4_1_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34940
  | _ => fallback

@[reducible] def lookup_6_4_1_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 17643
  | _ => fallback

@[reducible] def lookup_6_4_1_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47152
  | 4 => 16029
  | _ => fallback

@[reducible] def lookup_6_4_1_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 35244
  | _ => fallback

@[reducible] def lookup_6_4_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 35239
  | _ => fallback

@[reducible] def lookup_6_4_2_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48093
  | 6 => 17638
  | _ => fallback

@[reducible] def lookup_6_4_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 50144
  | 7 => 17699
  | _ => fallback

@[reducible] def lookup_6_4_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55714
  | 5 => 28447
  | 6 => 4637
  | _ => fallback

@[reducible] def lookup_6_4_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49013
  | 4 => 17100
  | _ => fallback

@[reducible] def lookup_6_4_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55502
  | 6 => 34987
  | _ => fallback

@[reducible] def lookup_6_4_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48311
  | 5 => 9686
  | _ => fallback

@[reducible] def lookup_6_4_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 29985
  | 4 => 4162
  | _ => fallback

@[reducible] def lookup_6_4_2_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 19039
  | _ => fallback

@[reducible] def lookup_6_4_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47176
  | _ => fallback

@[reducible] def lookup_6_4_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55737
  | 4 => 28414
  | 5 => 4604
  | _ => fallback

@[reducible] def lookup_6_4_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 50924
  | 3 => 10698
  | _ => fallback

@[reducible] def lookup_6_4_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 36700
  | 2 => 5296
  | _ => fallback

@[reducible] def lookup_6_4_2_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48116
  | 4 => 17368
  | _ => fallback

@[reducible] def lookup_6_4_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 36445
  | 3 => 5240
  | _ => fallback

@[reducible] def lookup_6_4_2_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 19101
  | _ => fallback

@[reducible] def lookup_6_4_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 47191
  | _ => fallback

@[reducible] def lookup_6_4_3_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 36417
  | _ => fallback

@[reducible] def lookup_6_4_3_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 19046
  | _ => fallback

@[reducible] def lookup_6_4_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 55749
  | 7 => 36460
  | _ => fallback

@[reducible] def lookup_6_4_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49220
  | 6 => 10730
  | _ => fallback

@[reducible] def lookup_6_4_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31514
  | 5 => 4778
  | _ => fallback

@[reducible] def lookup_6_4_3_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 20483
  | _ => fallback

@[reducible] def lookup_6_4_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 50926
  | 7 => 19103
  | _ => fallback

@[reducible] def lookup_6_4_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56579
  | 5 => 29096
  | 6 => 4818
  | _ => fallback

@[reducible] def lookup_6_4_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50060
  | 4 => 8067
  | 5 => 632
  | _ => fallback

@[reducible] def lookup_6_4_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 37858
  | 3 => 5451
  | _ => fallback

@[reducible] def lookup_6_4_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 35246
  | _ => fallback

@[reducible] def lookup_6_4_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49225
  | 5 => 10719
  | _ => fallback

@[reducible] def lookup_6_4_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 55958
  | 3 => 30619
  | 4 => 1542
  | _ => fallback

@[reducible] def lookup_6_4_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 48178
  | 2 => 11836
  | 3 => 775
  | _ => fallback

@[reducible] def lookup_6_4_3_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36406
  | _ => fallback

@[reducible] def lookup_6_4_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 51642
  | 3 => 11792
  | _ => fallback

@[reducible] def lookup_6_4_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 37899
  | 2 => 5497
  | _ => fallback

@[reducible] def lookup_6_4_3_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 36706
  | _ => fallback

@[reducible] def lookup_6_4_3_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 20545
  | _ => fallback

@[reducible] def lookup_6_4_4_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 48144
  | 7 => 17373
  | _ => fallback

@[reducible] def lookup_6_4_4_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36707
  | _ => fallback

@[reducible] def lookup_6_4_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 48166
  | _ => fallback

@[reducible] def lookup_6_4_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55949
  | 6 => 29952
  | 7 => 5263
  | _ => fallback

@[reducible] def lookup_6_4_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51643
  | 5 => 11803
  | _ => fallback

@[reducible] def lookup_6_4_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38128
  | 4 => 6018
  | _ => fallback

@[reducible] def lookup_6_4_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 36702
  | _ => fallback

@[reducible] def lookup_6_4_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50070
  | 6 => 11825
  | _ => fallback

@[reducible] def lookup_6_4_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56128
  | 4 => 32143
  | 5 => 1844
  | _ => fallback

@[reducible] def lookup_6_4_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 49073
  | 3 => 12971
  | 4 => 954
  | _ => fallback

@[reducible] def lookup_6_4_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55927
  | 5 => 29987
  | 6 => 5298
  | _ => fallback

@[reducible] def lookup_6_4_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50847
  | 4 => 9003
  | 5 => 786
  | _ => fallback

@[reducible] def lookup_6_4_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 31479
  | 3 => 2186
  | _ => fallback

@[reducible] def lookup_6_4_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 18761
  | _ => fallback

@[reducible] def lookup_6_4_4_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48122
  | 5 => 17645
  | _ => fallback

@[reducible] def lookup_6_4_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31513
  | 4 => 4776
  | _ => fallback

@[reducible] def lookup_6_4_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 49093
  | 2 => 12993
  | 3 => 950
  | _ => fallback

@[reducible] def lookup_6_4_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 5983
  | _ => fallback

@[reducible] def lookup_6_4_4_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 19045
  | _ => fallback

@[reducible] def lookup_6_4_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 38127
  | 2 => 6017
  | _ => fallback

@[reducible] def lookup_6_4_5_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 49049
  | 7 => 18756
  | _ => fallback

@[reducible] def lookup_6_4_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37884
  | 6 => 5959
  | _ => fallback

@[reducible] def lookup_6_4_5_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20546
  | _ => fallback

@[reducible] def lookup_6_4_5_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 37847
  | _ => fallback

@[reducible] def lookup_6_4_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52302
  | 5 => 12960
  | _ => fallback

@[reducible] def lookup_6_4_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39285
  | 4 => 6242
  | _ => fallback

@[reducible] def lookup_6_4_5_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49027
  | 6 => 19041
  | _ => fallback

@[reducible] def lookup_6_4_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33028
  | 5 => 5449
  | _ => fallback

@[reducible] def lookup_6_4_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 49915
  | 3 => 14180
  | 4 => 1160
  | _ => fallback

@[reducible] def lookup_6_4_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 6742
  | _ => fallback

@[reducible] def lookup_6_4_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49883
  | 4 => 18482
  | _ => fallback

@[reducible] def lookup_6_4_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 39252
  | 3 => 6185
  | _ => fallback

@[reducible] def lookup_6_4_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 20186
  | _ => fallback

@[reducible] def lookup_6_4_5_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 20482
  | _ => fallback

@[reducible] def lookup_6_4_6_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38134
  | _ => fallback

@[reducible] def lookup_6_4_6_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 22019
  | _ => fallback

@[reducible] def lookup_6_4_6_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 20489
  | _ => fallback

@[reducible] def lookup_6_4_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39515
  | 4 => 6803
  | _ => fallback

@[reducible] def lookup_6_4_6_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 21954
  | _ => fallback

@[reducible] def lookup_6_5_1_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48984
  | 6 => 19034
  | _ => fallback

@[reducible] def lookup_6_5_1_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34301
  | _ => fallback

@[reducible] def lookup_6_5_1_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36370
  | _ => fallback

@[reducible] def lookup_6_5_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49837
  | 4 => 18454
  | _ => fallback

@[reducible] def lookup_6_5_1_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49007
  | 5 => 18751
  | _ => fallback

@[reducible] def lookup_6_5_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37782
  | 4 => 5942
  | _ => fallback

@[reducible] def lookup_6_5_1_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 20476
  | _ => fallback

@[reducible] def lookup_6_5_1_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 20165
  | _ => fallback

@[reducible] def lookup_6_5_2_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 37814
  | _ => fallback

@[reducible] def lookup_6_5_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50642
  | 5 => 19865
  | _ => fallback

@[reducible] def lookup_6_5_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51656
  | 6 => 19761
  | _ => fallback

@[reducible] def lookup_6_5_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33042
  | 5 => 5469
  | _ => fallback

@[reducible] def lookup_6_5_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 21252
  | _ => fallback

@[reducible] def lookup_6_5_2_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37803
  | _ => fallback

@[reducible] def lookup_6_5_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52309
  | 4 => 12943
  | _ => fallback

@[reducible] def lookup_6_5_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 39221
  | 3 => 6208
  | _ => fallback

@[reducible] def lookup_6_5_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39177
  | 4 => 6714
  | _ => fallback

@[reducible] def lookup_6_5_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 21219
  | _ => fallback

@[reducible] def lookup_6_5_3_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 49878
  | 7 => 20181
  | _ => fallback

@[reducible] def lookup_6_5_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39188
  | 6 => 6725
  | _ => fallback

@[reducible] def lookup_6_5_3_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 21948
  | _ => fallback

@[reducible] def lookup_6_5_3_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 39210
  | _ => fallback

@[reducible] def lookup_6_5_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52903
  | 5 => 14163
  | _ => fallback

@[reducible] def lookup_6_5_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40547
  | 4 => 7012
  | _ => fallback

@[reducible] def lookup_6_5_3_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49856
  | 6 => 20478
  | _ => fallback

@[reducible] def lookup_6_5_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34525
  | 5 => 6188
  | _ => fallback

@[reducible] def lookup_6_5_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 50684
  | 3 => 15437
  | 4 => 1404
  | _ => fallback

@[reducible] def lookup_6_5_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 7571
  | _ => fallback

@[reducible] def lookup_6_5_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50647
  | 4 => 19881
  | _ => fallback

@[reducible] def lookup_6_5_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 40569
  | 3 => 6986
  | _ => fallback

@[reducible] def lookup_6_5_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 21641
  | _ => fallback

@[reducible] def lookup_6_5_3_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 21947
  | _ => fallback

@[reducible] def lookup_6_5_4_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 21624
  | _ => fallback

@[reducible] def lookup_6_5_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40536
  | 6 => 7560
  | _ => fallback

@[reducible] def lookup_6_5_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 22704
  | _ => fallback

@[reducible] def lookup_6_5_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51386
  | 5 => 21327
  | _ => fallback

@[reducible] def lookup_6_5_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41849
  | 4 => 7851
  | _ => fallback

@[reducible] def lookup_6_5_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 23112
  | _ => fallback

@[reducible] def lookup_6_5_4_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35785
  | _ => fallback

@[reducible] def lookup_6_5_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 22739
  | _ => fallback

@[reducible] def lookup_6_5_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 8472
  | _ => fallback

@[reducible] def lookup_6_5_5_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23447
  | _ => fallback

@[reducible] def lookup_6_6_1_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 20559
  | _ => fallback

@[reducible] def lookup_6_6_1_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38141
  | _ => fallback

@[reducible] def lookup_6_6_1_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 22026
  | _ => fallback

@[reducible] def lookup_6_6_2_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39522
  | _ => fallback

@[reducible] def lookup_6_6_2_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23521
  | _ => fallback

@[reducible] def lookup_6_6_2_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 21961
  | _ => fallback

@[reducible] def lookup_6_6_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40858
  | 4 => 7653
  | _ => fallback

@[reducible] def lookup_6_6_2_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 23454
  | _ => fallback

@[reducible] def lookup_6_6_3_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24967
  | _ => fallback

@[reducible] def lookup_7_0_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32647
  | _ => fallback

@[reducible] def lookup_7_1_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 31263
  | _ => fallback

@[reducible] def lookup_7_1_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48004
  | 5 => 17359
  | _ => fallback

@[reducible] def lookup_7_1_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46974
  | _ => fallback

@[reducible] def lookup_7_1_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33329
  | _ => fallback

@[reducible] def lookup_7_1_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 18732
  | _ => fallback

@[reducible] def lookup_7_1_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47977
  | 4 => 17625
  | _ => fallback

@[reducible] def lookup_7_1_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 32789
  | _ => fallback

@[reducible] def lookup_7_1_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 47947
  | _ => fallback

@[reducible] def lookup_7_1_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34814
  | _ => fallback

@[reducible] def lookup_7_1_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20156
  | _ => fallback

@[reducible] def lookup_7_1_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 32777
  | _ => fallback

@[reducible] def lookup_7_1_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49370
  | 5 => 15721
  | _ => fallback

@[reducible] def lookup_7_1_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36263
  | 4 => 5194
  | _ => fallback

@[reducible] def lookup_7_1_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34827
  | _ => fallback

@[reducible] def lookup_7_1_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 48890
  | 3 => 17059
  | _ => fallback

@[reducible] def lookup_7_1_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 34284
  | _ => fallback

@[reducible] def lookup_7_1_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48918
  | 6 => 19027
  | _ => fallback

@[reducible] def lookup_7_1_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34295
  | _ => fallback

@[reducible] def lookup_7_1_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36291
  | _ => fallback

@[reducible] def lookup_7_1_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49768
  | 4 => 18442
  | _ => fallback

@[reducible] def lookup_7_1_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48943
  | 5 => 18746
  | _ => fallback

@[reducible] def lookup_7_1_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37703
  | 4 => 5909
  | _ => fallback

@[reducible] def lookup_7_1_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 20469
  | _ => fallback

@[reducible] def lookup_7_1_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 20160
  | _ => fallback

@[reducible] def lookup_7_1_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35768
  | _ => fallback

@[reducible] def lookup_7_1_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 21614
  | _ => fallback

@[reducible] def lookup_7_2_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34159
  | _ => fallback

@[reducible] def lookup_7_2_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 48884
  | _ => fallback

@[reducible] def lookup_7_2_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36282
  | _ => fallback

@[reducible] def lookup_7_2_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 21610
  | _ => fallback

@[reducible] def lookup_7_2_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 34266
  | _ => fallback

@[reducible] def lookup_7_2_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50210
  | 5 => 17041
  | _ => fallback

@[reducible] def lookup_7_2_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37694
  | 4 => 5900
  | _ => fallback

@[reducible] def lookup_7_2_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36305
  | _ => fallback

@[reducible] def lookup_7_2_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 49763
  | 3 => 18425
  | _ => fallback

@[reducible] def lookup_7_2_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 35751
  | _ => fallback

@[reducible] def lookup_7_2_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 35648
  | _ => fallback

@[reducible] def lookup_7_2_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 35686
  | _ => fallback

@[reducible] def lookup_7_2_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50983
  | 6 => 18355
  | _ => fallback

@[reducible] def lookup_7_2_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 39087
  | 5 => 6666
  | _ => fallback

@[reducible] def lookup_7_2_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 49757
  | _ => fallback

@[reducible] def lookup_7_2_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55542
  | 5 => 30019
  | 6 => 6437
  | _ => fallback

@[reducible] def lookup_7_2_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51695
  | 4 => 11758
  | _ => fallback

@[reducible] def lookup_7_2_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 37109
  | 3 => 7491
  | _ => fallback

@[reducible] def lookup_7_2_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50967
  | 5 => 18413
  | _ => fallback

@[reducible] def lookup_7_2_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31541
  | 4 => 4832
  | _ => fallback

@[reducible] def lookup_7_2_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 19780
  | _ => fallback

@[reducible] def lookup_7_2_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35647
  | _ => fallback

@[reducible] def lookup_7_2_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 50573
  | 3 => 19841
  | _ => fallback

@[reducible] def lookup_7_2_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 37145
  | 2 => 7257
  | _ => fallback

@[reducible] def lookup_7_2_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 37748
  | _ => fallback

@[reducible] def lookup_7_2_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50578
  | 5 => 19853
  | _ => fallback

@[reducible] def lookup_7_2_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51675
  | 6 => 19768
  | _ => fallback

@[reducible] def lookup_7_2_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33049
  | 5 => 5480
  | _ => fallback

@[reducible] def lookup_7_2_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 21240
  | _ => fallback

@[reducible] def lookup_7_2_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37724
  | _ => fallback

@[reducible] def lookup_7_2_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52329
  | 4 => 12922
  | _ => fallback

@[reducible] def lookup_7_2_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 39156
  | 3 => 6220
  | _ => fallback

@[reducible] def lookup_7_2_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39101
  | 4 => 6680
  | _ => fallback

@[reducible] def lookup_7_2_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 21228
  | _ => fallback

@[reducible] def lookup_7_2_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37207
  | _ => fallback

@[reducible] def lookup_7_2_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 37108
  | _ => fallback

@[reducible] def lookup_7_2_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51323
  | 5 => 21302
  | _ => fallback

@[reducible] def lookup_7_2_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38567
  | 4 => 8142
  | _ => fallback

@[reducible] def lookup_7_2_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40444
  | 5 => 7509
  | _ => fallback

@[reducible] def lookup_7_2_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 22714
  | _ => fallback

@[reducible] def lookup_7_2_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23097
  | _ => fallback

@[reducible] def lookup_7_2_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 38533
  | 3 => 8398
  | _ => fallback

@[reducible] def lookup_7_3_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49796
  | 6 => 20471
  | _ => fallback

@[reducible] def lookup_7_3_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35780
  | _ => fallback

@[reducible] def lookup_7_3_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37735
  | _ => fallback

@[reducible] def lookup_7_3_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50584
  | 4 => 19870
  | _ => fallback

@[reducible] def lookup_7_3_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49819
  | 5 => 20176
  | _ => fallback

@[reducible] def lookup_7_3_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39112
  | 4 => 6691
  | _ => fallback

@[reducible] def lookup_7_3_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 21941
  | _ => fallback

@[reducible] def lookup_7_3_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 21619
  | _ => fallback

@[reducible] def lookup_7_3_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 39144
  | _ => fallback

@[reducible] def lookup_7_3_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51329
  | 5 => 21316
  | _ => fallback

@[reducible] def lookup_7_3_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52316
  | 6 => 21220
  | _ => fallback

@[reducible] def lookup_7_3_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34539
  | 5 => 6212
  | _ => fallback

@[reducible] def lookup_7_3_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 22728
  | _ => fallback

@[reducible] def lookup_7_3_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39133
  | _ => fallback

@[reducible] def lookup_7_3_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52910
  | 4 => 14141
  | _ => fallback

@[reducible] def lookup_7_3_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 40504
  | 3 => 7015
  | _ => fallback

@[reducible] def lookup_7_3_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40460
  | 4 => 7525
  | _ => fallback

@[reducible] def lookup_7_3_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 22705
  | _ => fallback

@[reducible] def lookup_7_3_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 50631
  | 7 => 21636
  | _ => fallback

@[reducible] def lookup_7_3_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40471
  | 6 => 7536
  | _ => fallback

@[reducible] def lookup_7_3_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23441
  | _ => fallback

@[reducible] def lookup_7_3_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 40493
  | _ => fallback

@[reducible] def lookup_7_3_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53448
  | 5 => 15414
  | _ => fallback

@[reducible] def lookup_7_3_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41788
  | 4 => 7884
  | _ => fallback

@[reducible] def lookup_7_3_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50609
  | 6 => 21943
  | _ => fallback

@[reducible] def lookup_7_3_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35999
  | 5 => 6990
  | _ => fallback

@[reducible] def lookup_7_3_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 51376
  | 3 => 16733
  | 4 => 1685
  | _ => fallback

@[reducible] def lookup_7_3_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 8447
  | _ => fallback

@[reducible] def lookup_7_3_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51334
  | 4 => 21332
  | _ => fallback

@[reducible] def lookup_7_3_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 41810
  | 3 => 7854
  | _ => fallback

@[reducible] def lookup_7_3_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 23124
  | _ => fallback

@[reducible] def lookup_7_3_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 23440
  | _ => fallback

@[reducible] def lookup_7_3_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 23107
  | _ => fallback

@[reducible] def lookup_7_3_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41777
  | 6 => 8436
  | _ => fallback

@[reducible] def lookup_7_3_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24215
  | _ => fallback

@[reducible] def lookup_7_3_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52018
  | 5 => 22806
  | _ => fallback

@[reducible] def lookup_7_3_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43041
  | 4 => 8780
  | _ => fallback

@[reducible] def lookup_7_3_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 24615
  | _ => fallback

@[reducible] def lookup_7_3_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37235
  | _ => fallback

@[reducible] def lookup_7_3_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24240
  | _ => fallback

@[reducible] def lookup_7_3_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 9404
  | _ => fallback

@[reducible] def lookup_7_3_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24960
  | _ => fallback

@[reducible] def lookup_7_4_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37225
  | _ => fallback

@[reducible] def lookup_7_4_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23102
  | _ => fallback

@[reducible] def lookup_7_4_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38629
  | _ => fallback

@[reducible] def lookup_7_4_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 38534
  | _ => fallback

@[reducible] def lookup_7_4_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52013
  | 5 => 22792
  | _ => fallback

@[reducible] def lookup_7_4_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39949
  | 4 => 9085
  | _ => fallback

@[reducible] def lookup_7_4_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41760
  | 5 => 8419
  | _ => fallback

@[reducible] def lookup_7_4_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24226
  | _ => fallback

@[reducible] def lookup_7_4_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24605
  | _ => fallback

@[reducible] def lookup_7_4_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 39917
  | 3 => 9365
  | _ => fallback

@[reducible] def lookup_7_4_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 24610
  | _ => fallback

@[reducible] def lookup_7_4_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43024
  | 6 => 9387
  | _ => fallback

@[reducible] def lookup_7_4_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 25743
  | _ => fallback

@[reducible] def lookup_7_4_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52642
  | 5 => 24303
  | _ => fallback

@[reducible] def lookup_7_4_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44237
  | 4 => 9769
  | _ => fallback

@[reducible] def lookup_7_4_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 26135
  | _ => fallback

@[reducible] def lookup_7_4_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38645
  | _ => fallback

@[reducible] def lookup_7_4_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25755
  | _ => fallback

@[reducible] def lookup_7_4_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 10418
  | _ => fallback

@[reducible] def lookup_7_4_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 26130
  | _ => fallback

@[reducible] def lookup_7_4_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41253
  | 5 => 10395
  | _ => fallback

@[reducible] def lookup_7_4_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40007
  | _ => fallback

@[reducible] def lookup_7_4_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 27286
  | _ => fallback

@[reducible] def lookup_7_4_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 11487
  | _ => fallback

@[reducible] def lookup_7_4_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41283
  | 4 => 10094
  | _ => fallback

@[reducible] def lookup_7_4_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 27666
  | _ => fallback

@[reducible] def lookup_7_5_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26496
  | _ => fallback

@[reducible] def lookup_8_1_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36764
  | _ => fallback

@[reducible] def lookup_8_1_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 19150
  | _ => fallback

@[reducible] def lookup_8_1_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 20581
  | _ => fallback

@[reducible] def lookup_8_1_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38148
  | _ => fallback

@[reducible] def lookup_8_1_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 22049
  | _ => fallback

@[reducible] def lookup_8_2_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 22033
  | _ => fallback

@[reducible] def lookup_8_2_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 39529
  | _ => fallback

@[reducible] def lookup_8_2_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 23528
  | _ => fallback

@[reducible] def lookup_8_2_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40865
  | _ => fallback

@[reducible] def lookup_8_2_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 25041
  | _ => fallback

@[reducible] def lookup_8_2_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 23461
  | _ => fallback

@[reducible] def lookup_8_2_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42157
  | 4 => 8568
  | _ => fallback

@[reducible] def lookup_8_2_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24974
  | _ => fallback

@[reducible] def lookup_8_2_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26503
  | _ => fallback

@[reducible] def lookup_8_3_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28041
  | _ => fallback

@[reducible] def lookup_2_5_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_5_5_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_6_3_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_6_4_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_6_4_4_4 c0 fallback
  | 5 => lookup_2_6_4_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_6_4_5_3 c0 fallback
  | 4 => lookup_2_6_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_6_5_3_3 c0 fallback
  | 4 => lookup_2_6_5_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_6_5_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_7_3_4_4 c0 fallback
  | 5 => lookup_2_7_3_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_7_3_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_7_4_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_7_4_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_3_6_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_4_4_4_5 c0 fallback
  | 6 => lookup_3_4_4_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_4_4_5_4 c0 fallback
  | 5 => lookup_3_4_4_5_5 c0 fallback
  | 6 => lookup_3_4_4_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_4_4_6_4 c0 fallback
  | 5 => lookup_3_4_4_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 3 => lookup_3_4_5_5_3 c0 fallback
  | 4 => lookup_3_4_5_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_5_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_4_5_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_4_6_2_4 c0 fallback
  | 5 => lookup_3_4_6_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_4_6_3_3 c0 fallback
  | 4 => lookup_3_4_6_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_4_6_4_2 c0 fallback
  | 3 => lookup_3_4_6_4_3 c0 fallback
  | 4 => lookup_3_4_6_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_4_6_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_4_7_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_4_7_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_5_2_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 4 => lookup_3_5_3_6_4 c0 fallback
  | 5 => lookup_3_5_3_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_3_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_5_3_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_5_4_2_6 c0 fallback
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

@[reducible] def lookup_3_5_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_5_5_2_4 c0 fallback
  | 5 => lookup_3_5_5_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_5_5_3_3 c0 fallback
  | 4 => lookup_3_5_5_3_4 c0 fallback
  | 5 => lookup_3_5_5_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_5_5_4_2 c0 fallback
  | 3 => lookup_3_5_5_4_3 c0 fallback
  | 4 => lookup_3_5_5_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_5_5_5_2 c0 fallback
  | 3 => lookup_3_5_5_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 2 => lookup_3_5_6_3_2 c0 fallback
  | 3 => lookup_3_5_6_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_5_6_4_1 c0 fallback
  | 2 => lookup_3_5_6_4_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_6_2_4_6 c0 fallback
  | 7 => lookup_3_6_2_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_6_2_5_5 c0 fallback
  | 6 => lookup_3_6_2_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_6_2_6_4 c0 fallback
  | 5 => lookup_3_6_2_6_5 c0 fallback
  | 6 => lookup_3_6_2_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_6_2_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_6_3_3_5 c0 fallback
  | 6 => lookup_3_6_3_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_6_3_4_4 c0 fallback
  | 5 => lookup_3_6_3_4_5 c0 fallback
  | 6 => lookup_3_6_3_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_6_3_5_3 c0 fallback
  | 4 => lookup_3_6_3_5_4 c0 fallback
  | 5 => lookup_3_6_3_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_6_3_6_3 c0 fallback
  | 4 => lookup_3_6_3_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_6_4_2_4 c0 fallback
  | 5 => lookup_3_6_4_2_5 c0 fallback
  | 6 => lookup_3_6_4_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 2 => lookup_3_6_4_5_2 c0 fallback
  | 3 => lookup_3_6_4_5_3 c0 fallback
  | 4 => lookup_3_6_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_6_4_6_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_6_5_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_6_5_2_3 c0 fallback
  | 4 => lookup_3_6_5_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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

@[reducible] def lookup_3_6_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_6_6_2_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_7_1_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_7_1_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 5 => lookup_3_7_3_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_7_3_3_4 c0 fallback
  | 5 => lookup_3_7_3_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 2 => lookup_3_7_4_4_2 c0 fallback
  | 3 => lookup_3_7_4_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_8_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_8_2_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_2_5_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_2_6_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_2_6_4_4 c0 fallback
  | 5 => lookup_4_2_6_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_2_6_5_3 c0 fallback
  | 4 => lookup_4_2_6_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_2_7_3_3 c0 fallback
  | 4 => lookup_4_2_7_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_7_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_2_7_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_3_3_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 4 => lookup_4_3_4_6_4 c0 fallback
  | 5 => lookup_4_3_4_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_4_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_3_4_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_3_5_2_6 c0 fallback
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

@[reducible] def lookup_4_3_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_3_6_2_4 c0 fallback
  | 5 => lookup_4_3_6_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_3_6_3_3 c0 fallback
  | 4 => lookup_4_3_6_3_4 c0 fallback
  | 5 => lookup_4_3_6_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_3_6_4_2 c0 fallback
  | 3 => lookup_4_3_6_4_3 c0 fallback
  | 4 => lookup_4_3_6_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_3_6_5_2 c0 fallback
  | 3 => lookup_4_3_6_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_7_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 2 => lookup_4_3_7_3_2 c0 fallback
  | 3 => lookup_4_3_7_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_7_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_3_7_4_1 c0 fallback
  | 2 => lookup_4_3_7_4_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_4_4_2_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_4_2_6_6 c0 fallback
  | 7 => lookup_4_4_2_6_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_4_2_7_5 c0 fallback
  | 6 => lookup_4_4_2_7_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_4_4_3_3_7 c0 fallback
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

@[reducible] def lookup_4_4_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 5 => lookup_4_4_5_1_5 c0 fallback
  | 6 => lookup_4_4_5_1_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_4_5_2_4 c0 fallback
  | 5 => lookup_4_4_5_2_5 c0 fallback
  | 6 => lookup_4_4_5_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_4_5_3_3 c0 fallback
  | 4 => lookup_4_4_5_3_4 c0 fallback
  | 5 => lookup_4_4_5_3_5 c0 fallback
  | 6 => lookup_4_4_5_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 1 => lookup_4_4_6_4_1 c0 fallback
  | 2 => lookup_4_4_6_4_2 c0 fallback
  | 3 => lookup_4_4_6_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_4_6_5_1 c0 fallback
  | 2 => lookup_4_4_6_5_2 c0 fallback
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
  | 1 => lookup_4_4_7_3_1 c0 fallback
  | 2 => lookup_4_4_7_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_5_1_6_6 c0 fallback
  | 7 => lookup_4_5_1_6_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_1_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_5_1_7_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_5_2_4_6 c0 fallback
  | 7 => lookup_4_5_2_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_5_2_5_5 c0 fallback
  | 6 => lookup_4_5_2_5_6 c0 fallback
  | 7 => lookup_4_5_2_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_5_2_6_4 c0 fallback
  | 5 => lookup_4_5_2_6_5 c0 fallback
  | 6 => lookup_4_5_2_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_5_2_7_4 c0 fallback
  | 5 => lookup_4_5_2_7_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_5_3_2_6 c0 fallback
  | 7 => lookup_4_5_3_2_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_5_3_3_5 c0 fallback
  | 6 => lookup_4_5_3_3_6 c0 fallback
  | 7 => lookup_4_5_3_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_5_3_4_4 c0 fallback
  | 5 => lookup_4_5_3_4_5 c0 fallback
  | 6 => lookup_4_5_3_4_6 c0 fallback
  | 7 => lookup_4_5_3_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 6 => lookup_4_5_4_1_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_5_4_2_4 c0 fallback
  | 5 => lookup_4_5_4_2_5 c0 fallback
  | 6 => lookup_4_5_4_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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

@[reducible] def lookup_4_5_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 2 => lookup_4_5_5_3_2 c0 fallback
  | 3 => lookup_4_5_5_3_3 c0 fallback
  | 4 => lookup_4_5_5_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_5_5_4_1 c0 fallback
  | 2 => lookup_4_5_5_4_2 c0 fallback
  | 3 => lookup_4_5_5_4_3 c0 fallback
  | 4 => lookup_4_5_5_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_5_5_5_1 c0 fallback
  | 2 => lookup_4_5_5_5_2 c0 fallback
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
  | 1 => lookup_4_5_6_3_1 c0 fallback
  | 2 => lookup_4_5_6_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_5_6_4_1 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_1_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 5 => lookup_4_6_1_6_5 c0 fallback
  | 6 => lookup_4_6_1_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_1_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_6_1_7_4 c0 fallback
  | 5 => lookup_4_6_1_7_5 c0 fallback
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
  | 3 => lookup_4_6_2_6_3 c0 fallback
  | 4 => lookup_4_6_2_6_4 c0 fallback
  | 5 => lookup_4_6_2_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_6_2_7_3 c0 fallback
  | 4 => lookup_4_6_2_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 3 => lookup_4_6_3_4_3 c0 fallback
  | 4 => lookup_4_6_3_4_4 c0 fallback
  | 5 => lookup_4_6_3_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_6_3_5_2 c0 fallback
  | 3 => lookup_4_6_3_5_3 c0 fallback
  | 4 => lookup_4_6_3_5_4 c0 fallback
  | 5 => lookup_4_6_3_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 3 => lookup_4_6_4_2_3 c0 fallback
  | 4 => lookup_4_6_4_2_4 c0 fallback
  | 5 => lookup_4_6_4_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_6_4_3_2 c0 fallback
  | 3 => lookup_4_6_4_3_3 c0 fallback
  | 4 => lookup_4_6_4_3_4 c0 fallback
  | 5 => lookup_4_6_4_3_5 c0 fallback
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
  | 3 => lookup_4_6_4_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_6_5_1_3 c0 fallback
  | 4 => lookup_4_6_5_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_6_5_2_2 c0 fallback
  | 3 => lookup_4_6_5_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_6_5_3_1 c0 fallback
  | 2 => lookup_4_6_5_3_2 c0 fallback
  | 3 => lookup_4_6_5_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_6_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_6_5_4_1 c0 fallback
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
  | 4 => lookup_4_7_1_6_4 c0 fallback
  | 5 => lookup_4_7_1_6_5 c0 fallback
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
  | 3 => lookup_4_7_2_5_3 c0 fallback
  | 4 => lookup_4_7_2_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_7_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_7_2_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_7_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_7_3_2_4 c0 fallback
  | 5 => lookup_4_7_3_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_7_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_7_3_3_3 c0 fallback
  | 4 => lookup_4_7_3_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_7_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_7_3_4_2 c0 fallback
  | 3 => lookup_4_7_3_4_3 c0 fallback
  | 4 => lookup_4_7_3_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_7_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_7_3_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_7_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_7_4_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_7_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_7_4_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_1_6_4_4 c0 fallback
  | 5 => lookup_5_1_6_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_1_6_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_1_7_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_7_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_1_7_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_2_4_4_6 c0 fallback
  | 7 => lookup_5_2_4_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_2_4_5_5 c0 fallback
  | 6 => lookup_5_2_4_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_2_4_6_4 c0 fallback
  | 5 => lookup_5_2_4_6_5 c0 fallback
  | 6 => lookup_5_2_4_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_4_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_2_4_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_2_5_3_5 c0 fallback
  | 6 => lookup_5_2_5_3_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_2_5_4_4 c0 fallback
  | 5 => lookup_5_2_5_4_5 c0 fallback
  | 6 => lookup_5_2_5_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_2_5_5_3 c0 fallback
  | 4 => lookup_5_2_5_5_4 c0 fallback
  | 5 => lookup_5_2_5_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_5_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_2_5_6_3 c0 fallback
  | 4 => lookup_5_2_5_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_2_6_2_4 c0 fallback
  | 5 => lookup_5_2_6_2_5 c0 fallback
  | 6 => lookup_5_2_6_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 2 => lookup_5_2_6_5_2 c0 fallback
  | 3 => lookup_5_2_6_5_3 c0 fallback
  | 4 => lookup_5_2_6_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_6_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_2_6_6_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_7_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_2_7_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_2_7_2_3 c0 fallback
  | 4 => lookup_5_2_7_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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

@[reducible] def lookup_5_2_8_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_2_8_2_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_3_2_6_6 c0 fallback
  | 7 => lookup_5_3_2_6_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_3_2_7_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_3_3_4_6 c0 fallback
  | 7 => lookup_5_3_3_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_3_3_5_5 c0 fallback
  | 6 => lookup_5_3_3_5_6 c0 fallback
  | 7 => lookup_5_3_3_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_3_3_6_4 c0 fallback
  | 5 => lookup_5_3_3_6_5 c0 fallback
  | 6 => lookup_5_3_3_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_3_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_3_3_7_4 c0 fallback
  | 5 => lookup_5_3_3_7_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_3_4_2_6 c0 fallback
  | 7 => lookup_5_3_4_2_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_3_4_3_5 c0 fallback
  | 6 => lookup_5_3_4_3_6 c0 fallback
  | 7 => lookup_5_3_4_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_3_4_4_4 c0 fallback
  | 5 => lookup_5_3_4_4_5 c0 fallback
  | 6 => lookup_5_3_4_4_6 c0 fallback
  | 7 => lookup_5_3_4_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 6 => lookup_5_3_5_1_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_3_5_2_4 c0 fallback
  | 5 => lookup_5_3_5_2_5 c0 fallback
  | 6 => lookup_5_3_5_2_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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

@[reducible] def lookup_5_3_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 2 => lookup_5_3_6_3_2 c0 fallback
  | 3 => lookup_5_3_6_3_3 c0 fallback
  | 4 => lookup_5_3_6_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_3_6_4_1 c0 fallback
  | 2 => lookup_5_3_6_4_2 c0 fallback
  | 3 => lookup_5_3_6_4_3 c0 fallback
  | 4 => lookup_5_3_6_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_3_6_5_1 c0 fallback
  | 2 => lookup_5_3_6_5_2 c0 fallback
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
  | 1 => lookup_5_3_7_3_1 c0 fallback
  | 2 => lookup_5_3_7_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_7_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_3_7_4_1 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_5_4_1_6_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_1_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_4_1_7_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_4_2_4_6 c0 fallback
  | 7 => lookup_5_4_2_4_7 c0 fallback
  | 8 => lookup_5_4_2_4_8 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 4 => lookup_5_4_2_7_4 c0 fallback
  | 5 => lookup_5_4_2_7_5 c0 fallback
  | 6 => lookup_5_4_2_7_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_2_8 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_4_2_8_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_5_4_3_2_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_4_3_3_5 c0 fallback
  | 6 => lookup_5_4_3_3_6 c0 fallback
  | 7 => lookup_5_4_3_3_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 6 => lookup_5_4_4_1_6 c0 fallback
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
  | 2 => lookup_5_4_4_7_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_4_5_1_4 c0 fallback
  | 5 => lookup_5_4_5_1_5 c0 fallback
  | 6 => lookup_5_4_5_1_6 c0 fallback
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
  | 1 => lookup_5_4_5_4_1 c0 fallback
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

@[reducible] def lookup_5_4_5_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_4_5_6_1 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_6_0 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 2 => lookup_5_4_7_1_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_4_7_2_1 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_1_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_5_5_1_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_5_1_5_6 c0 fallback
  | 7 => lookup_5_5_1_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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

@[reducible] def lookup_5_5_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 4 => lookup_5_5_2_5_4 c0 fallback
  | 5 => lookup_5_5_2_5_5 c0 fallback
  | 6 => lookup_5_5_2_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_5_2_6_3 c0 fallback
  | 4 => lookup_5_5_2_6_4 c0 fallback
  | 5 => lookup_5_5_2_6_5 c0 fallback
  | 6 => lookup_5_5_2_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_5_2_7_3 c0 fallback
  | 4 => lookup_5_5_2_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_5_3_2_5 c0 fallback
  | 6 => lookup_5_5_3_2_6 c0 fallback
  | 7 => lookup_5_5_3_2_7 c0 fallback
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
  | 2 => lookup_5_5_3_5_2 c0 fallback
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
  | 6 => lookup_5_5_4_2_6 c0 fallback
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
  | 2 => lookup_5_5_4_6_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_5_5_1_3 c0 fallback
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
  | 1 => lookup_5_5_5_3_1 c0 fallback
  | 2 => lookup_5_5_5_3_2 c0 fallback
  | 3 => lookup_5_5_5_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 2 => lookup_5_5_6_2_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_0_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_6_0_6_6 c0 fallback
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
  | 4 => lookup_5_6_1_6_4 c0 fallback
  | 5 => lookup_5_6_1_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_1_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_6_1_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_2_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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

@[reducible] def lookup_5_6_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_6_3_2_4 c0 fallback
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
  | 2 => lookup_5_6_3_4_2 c0 fallback
  | 3 => lookup_5_6_3_4_3 c0 fallback
  | 4 => lookup_5_6_3_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_6_3_5_2 c0 fallback
  | 3 => lookup_5_6_3_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_4_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 4 => lookup_5_7_2_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_6_1_4_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_1_4_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 5 => lookup_6_1_6_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_1_6_3_4 c0 fallback
  | 5 => lookup_6_1_6_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 2 => lookup_6_1_7_4_2 c0 fallback
  | 3 => lookup_6_1_7_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 5 => lookup_6_2_3_6_5 c0 fallback
  | 6 => lookup_6_2_3_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_3_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_2_3_7_4 c0 fallback
  | 5 => lookup_6_2_3_7_5 c0 fallback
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
  | 3 => lookup_6_2_4_6_3 c0 fallback
  | 4 => lookup_6_2_4_6_4 c0 fallback
  | 5 => lookup_6_2_4_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_4_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_2_4_7_3 c0 fallback
  | 4 => lookup_6_2_4_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 3 => lookup_6_2_5_4_3 c0 fallback
  | 4 => lookup_6_2_5_4_4 c0 fallback
  | 5 => lookup_6_2_5_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_2_5_5_2 c0 fallback
  | 3 => lookup_6_2_5_5_3 c0 fallback
  | 4 => lookup_6_2_5_5_4 c0 fallback
  | 5 => lookup_6_2_5_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_5_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 3 => lookup_6_2_6_2_3 c0 fallback
  | 4 => lookup_6_2_6_2_4 c0 fallback
  | 5 => lookup_6_2_6_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_2_6_3_2 c0 fallback
  | 3 => lookup_6_2_6_3_3 c0 fallback
  | 4 => lookup_6_2_6_3_4 c0 fallback
  | 5 => lookup_6_2_6_3_5 c0 fallback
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
  | 3 => lookup_6_2_6_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_7_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_2_7_1_3 c0 fallback
  | 4 => lookup_6_2_7_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_2_7_2_2 c0 fallback
  | 3 => lookup_6_2_7_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_6_2_7_3_1 c0 fallback
  | 2 => lookup_6_2_7_3_2 c0 fallback
  | 3 => lookup_6_2_7_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_2_7_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_6_2_7_4_1 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_6_3_2_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_6_3_2_5_6 c0 fallback
  | 7 => lookup_6_3_2_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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

@[reducible] def lookup_6_3_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 4 => lookup_6_3_3_5_4 c0 fallback
  | 5 => lookup_6_3_3_5_5 c0 fallback
  | 6 => lookup_6_3_3_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_3_3_6_3 c0 fallback
  | 4 => lookup_6_3_3_6_4 c0 fallback
  | 5 => lookup_6_3_3_6_5 c0 fallback
  | 6 => lookup_6_3_3_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_3_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_3_3_7_3 c0 fallback
  | 4 => lookup_6_3_3_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_3_4_2_5 c0 fallback
  | 6 => lookup_6_3_4_2_6 c0 fallback
  | 7 => lookup_6_3_4_2_7 c0 fallback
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
  | 2 => lookup_6_3_4_5_2 c0 fallback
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
  | 6 => lookup_6_3_5_2_6 c0 fallback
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
  | 2 => lookup_6_3_5_6_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_3_6_1_3 c0 fallback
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
  | 1 => lookup_6_3_6_3_1 c0 fallback
  | 2 => lookup_6_3_6_3_2 c0 fallback
  | 3 => lookup_6_3_6_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 2 => lookup_6_3_7_2_2 c0 fallback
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
  | 5 => lookup_6_4_2_4_5 c0 fallback
  | 6 => lookup_6_4_2_4_6 c0 fallback
  | 7 => lookup_6_4_2_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_4_2_5_4 c0 fallback
  | 5 => lookup_6_4_2_5_5 c0 fallback
  | 6 => lookup_6_4_2_5_6 c0 fallback
  | 7 => lookup_6_4_2_5_7 c0 fallback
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
  | 5 => lookup_6_4_2_7_5 c0 fallback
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
  | 7 => lookup_6_4_3_3_7 c0 fallback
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
  | 3 => lookup_6_4_3_7_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_4_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 2 => lookup_6_4_4_4_2 c0 fallback
  | 3 => lookup_6_4_4_4_3 c0 fallback
  | 4 => lookup_6_4_4_4_4 c0 fallback
  | 5 => lookup_6_4_4_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_6_4_4_5_1 c0 fallback
  | 2 => lookup_6_4_4_5_2 c0 fallback
  | 3 => lookup_6_4_4_5_3 c0 fallback
  | 4 => lookup_6_4_4_5_4 c0 fallback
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
  | 5 => lookup_6_4_5_1_5 c0 fallback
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
  | 4 => lookup_6_4_5_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_6_4_5_4_1 c0 fallback
  | 2 => lookup_6_4_5_4_2 c0 fallback
  | 3 => lookup_6_4_5_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_6_4_5_5_1 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_4_6_1_2 c0 fallback
  | 3 => lookup_6_4_6_1_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_6_4_6_2_1 c0 fallback
  | 2 => lookup_6_4_6_2_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_6_4_6_3_1 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_1_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_6_5_1_4_6 c0 fallback
  | 7 => lookup_6_5_1_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_5_1_5_5 c0 fallback
  | 6 => lookup_6_5_1_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_5_1_6_4 c0 fallback
  | 5 => lookup_6_5_1_6_5 c0 fallback
  | 6 => lookup_6_5_1_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_1_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_5_1_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_5_2_3_5 c0 fallback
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
  | 3 => lookup_6_5_2_5_3 c0 fallback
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
  | 4 => lookup_6_5_3_2_4 c0 fallback
  | 5 => lookup_6_5_3_2_5 c0 fallback
  | 6 => lookup_6_5_3_2_6 c0 fallback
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
  | 5 => lookup_6_5_3_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_5_3_5_2 c0 fallback
  | 3 => lookup_6_5_3_5_3 c0 fallback
  | 4 => lookup_6_5_3_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_5_3_6_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_4_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_5_4_1_4 c0 fallback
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
  | 1 => lookup_6_5_4_4_1 c0 fallback
  | 2 => lookup_6_5_4_4_2 c0 fallback
  | 3 => lookup_6_5_4_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_5_5_2_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_6_1_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_6_1_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_6_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_6_1_5_4 c0 fallback
  | 5 => lookup_6_6_1_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_6_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_6_2_3_4 c0 fallback
  | 5 => lookup_6_6_2_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_6_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_6_2_4_3 c0 fallback
  | 4 => lookup_6_6_2_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_6_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_6_2_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_6_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_6_3_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_0_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_0_6_4_4 c0 fallback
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
  | 4 => lookup_7_1_4_6_4 c0 fallback
  | 5 => lookup_7_1_4_6_5 c0 fallback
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
  | 3 => lookup_7_1_5_5_3 c0 fallback
  | 4 => lookup_7_1_5_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_1_5_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_1_5_6_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_1_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_1_6_2_4 c0 fallback
  | 5 => lookup_7_1_6_2_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_1_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_1_6_3_3 c0 fallback
  | 4 => lookup_7_1_6_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_1_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_1_6_4_2 c0 fallback
  | 3 => lookup_7_1_6_4_3 c0 fallback
  | 4 => lookup_7_1_6_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_1_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_1_6_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_1_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_1_7_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_1_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_1_7_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_7_2_2_6_6 c0 fallback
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
  | 4 => lookup_7_2_3_6_4 c0 fallback
  | 5 => lookup_7_2_3_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_3_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_2_3_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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

@[reducible] def lookup_7_2_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_2_5_2_4 c0 fallback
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
  | 2 => lookup_7_2_5_4_2 c0 fallback
  | 3 => lookup_7_2_5_4_3 c0 fallback
  | 4 => lookup_7_2_5_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_2_5_5_2 c0 fallback
  | 3 => lookup_7_2_5_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 2 => lookup_7_2_6_3_2 c0 fallback
  | 3 => lookup_7_2_6_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_7_2_6_4_1 c0 fallback
  | 2 => lookup_7_2_6_4_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_7_3_2_4_6 c0 fallback
  | 7 => lookup_7_3_2_4_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_7_3_2_5_5 c0 fallback
  | 6 => lookup_7_3_2_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_3_2_6_4 c0 fallback
  | 5 => lookup_7_3_2_6_5 c0 fallback
  | 6 => lookup_7_3_2_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_3_2_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_7_3_3_3_5 c0 fallback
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
  | 3 => lookup_7_3_3_5_3 c0 fallback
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
  | 4 => lookup_7_3_4_2_4 c0 fallback
  | 5 => lookup_7_3_4_2_5 c0 fallback
  | 6 => lookup_7_3_4_2_6 c0 fallback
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
  | 5 => lookup_7_3_4_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_3_4_5_2 c0 fallback
  | 3 => lookup_7_3_4_5_3 c0 fallback
  | 4 => lookup_7_3_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_3_4_6_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_3_5_1_4 c0 fallback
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
  | 1 => lookup_7_3_5_4_1 c0 fallback
  | 2 => lookup_7_3_5_4_2 c0 fallback
  | 3 => lookup_7_3_5_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_3_6_2_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_4_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_7_4_1_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_4_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_7_4_1_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_4_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 2 => lookup_7_4_3_5_2 c0 fallback
  | 3 => lookup_7_4_3_5_3 c0 fallback
  | 4 => lookup_7_4_3_5_4 c0 fallback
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
  | 4 => lookup_7_4_4_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_4_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_4_4_4_2 c0 fallback
  | 3 => lookup_7_4_4_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_5_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_5_2_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_8_1_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 4 => lookup_8_1_5_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_8_2_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_8_2_3_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_8_2_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_8_2_3_5_4 c0 fallback
  | 5 => lookup_8_2_3_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_8_2_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_8_2_4_3_4 c0 fallback
  | 5 => lookup_8_2_4_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_8_2_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_8_2_4_4_3 c0 fallback
  | 4 => lookup_8_2_4_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_8_2_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_8_2_4_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_8_2_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_8_2_5_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_8_3_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_8_3_3_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_2_5_5_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_6_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_2_6_3_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_6_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_2_6_4_3 c0 c1 fallback
  | 4 => lookup_2_6_4_4 c0 c1 fallback
  | 5 => lookup_2_6_4_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_6_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_2_6_5_3 c0 c1 fallback
  | 4 => lookup_2_6_5_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_7_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_2_7_3_4 c0 c1 fallback
  | 5 => lookup_2_7_3_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_7_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_2_7_4_3 c0 c1 fallback
  | 4 => lookup_2_7_4_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_3_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_3_3_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_4_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_3_4_4_4 c0 c1 fallback
  | 5 => lookup_3_4_4_5 c0 c1 fallback
  | 6 => lookup_3_4_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_4_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_3_4_5_3 c0 c1 fallback
  | 4 => lookup_3_4_5_4 c0 c1 fallback
  | 5 => lookup_3_4_5_5 c0 c1 fallback
  | 6 => lookup_3_4_5_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_4_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_3_4_6_2 c0 c1 fallback
  | 3 => lookup_3_4_6_3 c0 c1 fallback
  | 4 => lookup_3_4_6_4 c0 c1 fallback
  | 5 => lookup_3_4_6_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_4_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_3_4_7_2 c0 c1 fallback
  | 3 => lookup_3_4_7_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_5_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 6 => lookup_3_5_2_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_5_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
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
  | _ => fallback

@[reducible] def lookup_3_5_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_3_5_5_2 c0 c1 fallback
  | 3 => lookup_3_5_5_3 c0 c1 fallback
  | 4 => lookup_3_5_5_4 c0 c1 fallback
  | 5 => lookup_3_5_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_5_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_3_5_6_1 c0 c1 fallback
  | 2 => lookup_3_5_6_2 c0 c1 fallback
  | 3 => lookup_3_5_6_3 c0 c1 fallback
  | 4 => lookup_3_5_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_6_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_3_6_2_4 c0 c1 fallback
  | 5 => lookup_3_6_2_5 c0 c1 fallback
  | 6 => lookup_3_6_2_6 c0 c1 fallback
  | 7 => lookup_3_6_2_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_6_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_3_6_3_3 c0 c1 fallback
  | 4 => lookup_3_6_3_4 c0 c1 fallback
  | 5 => lookup_3_6_3_5 c0 c1 fallback
  | 6 => lookup_3_6_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_6_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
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
  | 2 => lookup_3_6_6_2 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_7_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_3_7_1_5 c0 c1 fallback
  | 6 => lookup_3_7_1_6 c0 c1 fallback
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
  | _ => fallback

@[reducible] def lookup_3_7_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_3_7_4_2 c0 c1 fallback
  | 3 => lookup_3_7_4_3 c0 c1 fallback
  | 4 => lookup_3_7_4_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_8_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_3_8_2_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_2_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_4_2_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_2_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_4_2_6_3 c0 c1 fallback
  | 4 => lookup_4_2_6_4 c0 c1 fallback
  | 5 => lookup_4_2_6_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_2_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_4_2_7_3 c0 c1 fallback
  | 4 => lookup_4_2_7_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_3_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 6 => lookup_4_3_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_3_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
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
  | _ => fallback

@[reducible] def lookup_4_3_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_4_3_6_2 c0 c1 fallback
  | 3 => lookup_4_3_6_3 c0 c1 fallback
  | 4 => lookup_4_3_6_4 c0 c1 fallback
  | 5 => lookup_4_3_6_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_3_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_4_3_7_1 c0 c1 fallback
  | 2 => lookup_4_3_7_2 c0 c1 fallback
  | 3 => lookup_4_3_7_3 c0 c1 fallback
  | 4 => lookup_4_3_7_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_4_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_4_4_2_5 c0 c1 fallback
  | 6 => lookup_4_4_2_6 c0 c1 fallback
  | 7 => lookup_4_4_2_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_4_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_4_4_3_3 c0 c1 fallback
  | 4 => lookup_4_4_3_4 c0 c1 fallback
  | 5 => lookup_4_4_3_5 c0 c1 fallback
  | 6 => lookup_4_4_3_6 c0 c1 fallback
  | 7 => lookup_4_4_3_7 c0 c1 fallback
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
  | 1 => lookup_4_4_6_1 c0 c1 fallback
  | 2 => lookup_4_4_6_2 c0 c1 fallback
  | 3 => lookup_4_4_6_3 c0 c1 fallback
  | 4 => lookup_4_4_6_4 c0 c1 fallback
  | 5 => lookup_4_4_6_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_4_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_4_4_7_1 c0 c1 fallback
  | 2 => lookup_4_4_7_2 c0 c1 fallback
  | 3 => lookup_4_4_7_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_5_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 6 => lookup_4_5_1_6 c0 c1 fallback
  | 7 => lookup_4_5_1_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_5_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_4_5_2_4 c0 c1 fallback
  | 5 => lookup_4_5_2_5 c0 c1 fallback
  | 6 => lookup_4_5_2_6 c0 c1 fallback
  | 7 => lookup_4_5_2_7 c0 c1 fallback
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
  | 1 => lookup_4_5_5_1 c0 c1 fallback
  | 2 => lookup_4_5_5_2 c0 c1 fallback
  | 3 => lookup_4_5_5_3 c0 c1 fallback
  | 4 => lookup_4_5_5_4 c0 c1 fallback
  | 5 => lookup_4_5_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_5_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_4_5_6_1 c0 c1 fallback
  | 2 => lookup_4_5_6_2 c0 c1 fallback
  | 3 => lookup_4_5_6_3 c0 c1 fallback
  | 4 => lookup_4_5_6_4 c0 c1 fallback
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
  | 3 => lookup_4_6_2_3 c0 c1 fallback
  | 4 => lookup_4_6_2_4 c0 c1 fallback
  | 5 => lookup_4_6_2_5 c0 c1 fallback
  | 6 => lookup_4_6_2_6 c0 c1 fallback
  | 7 => lookup_4_6_2_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_6_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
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

@[reducible] def lookup_4_7_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_4_7_1_4 c0 c1 fallback
  | 5 => lookup_4_7_1_5 c0 c1 fallback
  | 6 => lookup_4_7_1_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_7_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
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

@[reducible] def lookup_5_1_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_5_1_6_4 c0 c1 fallback
  | 5 => lookup_5_1_6_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_1_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_5_1_7_3 c0 c1 fallback
  | 4 => lookup_5_1_7_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_2_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_5_2_4_4 c0 c1 fallback
  | 5 => lookup_5_2_4_5 c0 c1 fallback
  | 6 => lookup_5_2_4_6 c0 c1 fallback
  | 7 => lookup_5_2_4_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_2_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_5_2_5_3 c0 c1 fallback
  | 4 => lookup_5_2_5_4 c0 c1 fallback
  | 5 => lookup_5_2_5_5 c0 c1 fallback
  | 6 => lookup_5_2_5_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_2_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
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
  | 2 => lookup_5_2_8_2 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_3_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 6 => lookup_5_3_2_6 c0 c1 fallback
  | 7 => lookup_5_3_2_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_3_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_5_3_3_4 c0 c1 fallback
  | 5 => lookup_5_3_3_5 c0 c1 fallback
  | 6 => lookup_5_3_3_6 c0 c1 fallback
  | 7 => lookup_5_3_3_7 c0 c1 fallback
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
  | 1 => lookup_5_3_6_1 c0 c1 fallback
  | 2 => lookup_5_3_6_2 c0 c1 fallback
  | 3 => lookup_5_3_6_3 c0 c1 fallback
  | 4 => lookup_5_3_6_4 c0 c1 fallback
  | 5 => lookup_5_3_6_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_3_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_5_3_7_1 c0 c1 fallback
  | 2 => lookup_5_3_7_2 c0 c1 fallback
  | 3 => lookup_5_3_7_3 c0 c1 fallback
  | 4 => lookup_5_3_7_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_4_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 6 => lookup_5_4_1_6 c0 c1 fallback
  | 7 => lookup_5_4_1_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_4_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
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

@[reducible] def lookup_5_5_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_5_5_1_4 c0 c1 fallback
  | 5 => lookup_5_5_1_5 c0 c1 fallback
  | 6 => lookup_5_5_1_6 c0 c1 fallback
  | 7 => lookup_5_5_1_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_5_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_5_5_2_3 c0 c1 fallback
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
  | 6 => lookup_5_6_0_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_6_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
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

@[reducible] def lookup_6_1_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_6_1_4_5 c0 c1 fallback
  | 6 => lookup_6_1_4_6 c0 c1 fallback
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
  | _ => fallback

@[reducible] def lookup_6_1_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_6_1_7_2 c0 c1 fallback
  | 3 => lookup_6_1_7_3 c0 c1 fallback
  | 4 => lookup_6_1_7_4 c0 c1 fallback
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
  | 3 => lookup_6_2_4_3 c0 c1 fallback
  | 4 => lookup_6_2_4_4 c0 c1 fallback
  | 5 => lookup_6_2_4_5 c0 c1 fallback
  | 6 => lookup_6_2_4_6 c0 c1 fallback
  | 7 => lookup_6_2_4_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_2_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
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

@[reducible] def lookup_6_3_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_6_3_2_4 c0 c1 fallback
  | 5 => lookup_6_3_2_5 c0 c1 fallback
  | 6 => lookup_6_3_2_6 c0 c1 fallback
  | 7 => lookup_6_3_2_7 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_3_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_6_3_3_3 c0 c1 fallback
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
  | 5 => lookup_6_4_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_4_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_6_4_6_1 c0 c1 fallback
  | 2 => lookup_6_4_6_2 c0 c1 fallback
  | 3 => lookup_6_4_6_3 c0 c1 fallback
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
  | 6 => lookup_6_5_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_5_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_6_5_4_1 c0 c1 fallback
  | 2 => lookup_6_5_4_2 c0 c1 fallback
  | 3 => lookup_6_5_4_3 c0 c1 fallback
  | 4 => lookup_6_5_4_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_5_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_6_5_5_2 c0 c1 fallback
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
  | 5 => lookup_6_6_2_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_6_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_6_6_3_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_0_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_7_0_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_1_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_7_1_4_4 c0 c1 fallback
  | 5 => lookup_7_1_4_5 c0 c1 fallback
  | 6 => lookup_7_1_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_1_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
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
  | 6 => lookup_7_2_2_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_2_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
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

@[reducible] def lookup_7_3_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_7_3_2_4 c0 c1 fallback
  | 5 => lookup_7_3_2_5 c0 c1 fallback
  | 6 => lookup_7_3_2_6 c0 c1 fallback
  | 7 => lookup_7_3_2_7 c0 c1 fallback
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
  | 6 => lookup_7_3_4_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_3_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_7_3_5_1 c0 c1 fallback
  | 2 => lookup_7_3_5_2 c0 c1 fallback
  | 3 => lookup_7_3_5_3 c0 c1 fallback
  | 4 => lookup_7_3_5_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_3_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_7_3_6_2 c0 c1 fallback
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

@[reducible] def lookup_7_5_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_7_5_2_4 c0 c1 fallback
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
  | 5 => lookup_8_2_4_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_8_2_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_8_2_5_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_8_3_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_8_3_3_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_5 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 5 => lookup_2_5_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_2_6 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_2_6_3 c0 c1 c2 fallback
  | 4 => lookup_2_6_4 c0 c1 c2 fallback
  | 5 => lookup_2_6_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_2_7 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_2_7_3 c0 c1 c2 fallback
  | 4 => lookup_2_7_4 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_3_3 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 6 => lookup_3_3_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_3_4 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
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
  | _ => fallback

@[reducible] def lookup_3_6 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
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
  | _ => fallback

@[reducible] def lookup_3_8 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_3_8_2 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_4_2 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 5 => lookup_4_2_5 c0 c1 c2 fallback
  | 6 => lookup_4_2_6 c0 c1 c2 fallback
  | 7 => lookup_4_2_7 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_4_3 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_4_3_3 c0 c1 c2 fallback
  | 4 => lookup_4_3_4 c0 c1 c2 fallback
  | 5 => lookup_4_3_5 c0 c1 c2 fallback
  | 6 => lookup_4_3_6 c0 c1 c2 fallback
  | 7 => lookup_4_3_7 c0 c1 c2 fallback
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
  | 1 => lookup_4_6_1 c0 c1 c2 fallback
  | 2 => lookup_4_6_2 c0 c1 c2 fallback
  | 3 => lookup_4_6_3 c0 c1 c2 fallback
  | 4 => lookup_4_6_4 c0 c1 c2 fallback
  | 5 => lookup_4_6_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_4_7 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 1 => lookup_4_7_1 c0 c1 c2 fallback
  | 2 => lookup_4_7_2 c0 c1 c2 fallback
  | 3 => lookup_4_7_3 c0 c1 c2 fallback
  | 4 => lookup_4_7_4 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_5_1 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 6 => lookup_5_1_6 c0 c1 c2 fallback
  | 7 => lookup_5_1_7 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_5_2 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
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

@[reducible] def lookup_6_1 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 4 => lookup_6_1_4 c0 c1 c2 fallback
  | 5 => lookup_6_1_5 c0 c1 c2 fallback
  | 6 => lookup_6_1_6 c0 c1 c2 fallback
  | 7 => lookup_6_1_7 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_6_2 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_6_2_3 c0 c1 c2 fallback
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
  | 1 => lookup_6_5_1 c0 c1 c2 fallback
  | 2 => lookup_6_5_2 c0 c1 c2 fallback
  | 3 => lookup_6_5_3 c0 c1 c2 fallback
  | 4 => lookup_6_5_4 c0 c1 c2 fallback
  | 5 => lookup_6_5_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_6_6 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 1 => lookup_6_6_1 c0 c1 c2 fallback
  | 2 => lookup_6_6_2 c0 c1 c2 fallback
  | 3 => lookup_6_6_3 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_7_0 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 6 => lookup_7_0_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_7_1 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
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
  | 2 => lookup_7_3_2 c0 c1 c2 fallback
  | 3 => lookup_7_3_3 c0 c1 c2 fallback
  | 4 => lookup_7_3_4 c0 c1 c2 fallback
  | 5 => lookup_7_3_5 c0 c1 c2 fallback
  | 6 => lookup_7_3_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_7_4 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 1 => lookup_7_4_1 c0 c1 c2 fallback
  | 2 => lookup_7_4_2 c0 c1 c2 fallback
  | 3 => lookup_7_4_3 c0 c1 c2 fallback
  | 4 => lookup_7_4_4 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_7_5 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_7_5_2 c0 c1 c2 fallback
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
  | 5 => lookup_8_2_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_8_3 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_8_3_3 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_2 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 5 => lookup_2_5 c0 c1 c2 c3 fallback
  | 6 => lookup_2_6 c0 c1 c2 c3 fallback
  | 7 => lookup_2_7 c0 c1 c2 c3 fallback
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
  | 5 => lookup_7_5 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup_8 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 1 => lookup_8_1 c0 c1 c2 c3 fallback
  | 2 => lookup_8_2 c0 c1 c2 c3 fallback
  | 3 => lookup_8_3 c0 c1 c2 c3 fallback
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

end Submission.E8OrbitLookup.Part18
