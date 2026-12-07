import Submission.E8OrbitLookup.Part12

namespace Submission.E8OrbitLookup.Part15

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

@[reducible] def lookup_1_4_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36763
  | _ => fallback

@[reducible] def lookup_1_4_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 19149
  | _ => fallback

@[reducible] def lookup_1_4_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 20580
  | _ => fallback

@[reducible] def lookup_1_4_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38147
  | _ => fallback

@[reducible] def lookup_1_4_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 22048
  | _ => fallback

@[reducible] def lookup_1_5_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 22032
  | _ => fallback

@[reducible] def lookup_1_5_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 39528
  | _ => fallback

@[reducible] def lookup_1_5_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 23527
  | _ => fallback

@[reducible] def lookup_1_5_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40864
  | _ => fallback

@[reducible] def lookup_1_5_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 25040
  | _ => fallback

@[reducible] def lookup_1_5_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 23460
  | _ => fallback

@[reducible] def lookup_1_5_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42156
  | 4 => 8567
  | _ => fallback

@[reducible] def lookup_1_5_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24973
  | _ => fallback

@[reducible] def lookup_1_5_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26502
  | _ => fallback

@[reducible] def lookup_1_6_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28040
  | _ => fallback

@[reducible] def lookup_2_3_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 23504
  | _ => fallback

@[reducible] def lookup_2_3_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40849
  | _ => fallback

@[reducible] def lookup_2_3_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25017
  | _ => fallback

@[reducible] def lookup_2_3_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42140
  | _ => fallback

@[reducible] def lookup_2_3_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26546
  | _ => fallback

@[reducible] def lookup_2_3_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 24929
  | _ => fallback

@[reducible] def lookup_2_3_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43380
  | 4 => 9532
  | _ => fallback

@[reducible] def lookup_2_3_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 26458
  | _ => fallback

@[reducible] def lookup_2_3_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 27996
  | _ => fallback

@[reducible] def lookup_2_4_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43372
  | _ => fallback

@[reducible] def lookup_2_4_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28084
  | _ => fallback

@[reducible] def lookup_2_4_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 26393
  | _ => fallback

@[reducible] def lookup_2_4_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44559
  | 4 => 10560
  | _ => fallback

@[reducible] def lookup_2_4_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27931
  | _ => fallback

@[reducible] def lookup_2_4_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 27846
  | _ => fallback

@[reducible] def lookup_2_4_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45686
  | 5 => 11650
  | _ => fallback

@[reducible] def lookup_2_4_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44544
  | _ => fallback

@[reducible] def lookup_2_4_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 6824
  | _ => fallback

@[reducible] def lookup_2_4_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 12803
  | _ => fallback

@[reducible] def lookup_2_4_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45670
  | 4 => 11628
  | _ => fallback

@[reducible] def lookup_2_4_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 29386
  | _ => fallback

@[reducible] def lookup_2_4_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 29472
  | _ => fallback

@[reducible] def lookup_2_4_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46736
  | 5 => 12780
  | _ => fallback

@[reducible] def lookup_2_4_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30919
  | _ => fallback

@[reducible] def lookup_2_4_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29625
  | _ => fallback

@[reducible] def lookup_2_4_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 13987
  | _ => fallback

@[reducible] def lookup_2_5_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29537
  | _ => fallback

@[reducible] def lookup_2_5_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 31005
  | _ => fallback

@[reducible] def lookup_2_5_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47739
  | 5 => 13972
  | _ => fallback

@[reducible] def lookup_2_5_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 32440
  | _ => fallback

@[reducible] def lookup_2_5_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31056
  | _ => fallback

@[reducible] def lookup_2_5_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 15235
  | _ => fallback

@[reducible] def lookup_2_5_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 32512
  | _ => fallback

@[reducible] def lookup_2_5_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 16537
  | _ => fallback

@[reducible] def lookup_2_5_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33930
  | _ => fallback

@[reducible] def lookup_3_2_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29581
  | _ => fallback

@[reducible] def lookup_3_3_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31071
  | _ => fallback

@[reducible] def lookup_3_3_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 32527
  | _ => fallback

@[reducible] def lookup_3_3_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48681
  | 5 => 15199
  | _ => fallback

@[reducible] def lookup_3_3_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33945
  | _ => fallback

@[reducible] def lookup_3_3_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32578
  | _ => fallback

@[reducible] def lookup_3_3_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 16507
  | _ => fallback

@[reducible] def lookup_3_3_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34017
  | _ => fallback

@[reducible] def lookup_3_3_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 17856
  | _ => fallback

@[reducible] def lookup_3_3_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 35413
  | _ => fallback

@[reducible] def lookup_3_4_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 35502
  | _ => fallback

@[reducible] def lookup_3_4_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 19241
  | _ => fallback

@[reducible] def lookup_3_4_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36871
  | _ => fallback

@[reducible] def lookup_3_4_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38293
  | _ => fallback

@[reducible] def lookup_3_4_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20660
  | _ => fallback

@[reducible] def lookup_1_4_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_1_4_4_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_4_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_4_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_4_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_4_5_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_4_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_1_4_5_4_3 c0 fallback
  | 4 => lookup_1_4_5_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_1_5_3_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_5_3_5_4 c0 fallback
  | 5 => lookup_1_5_3_5_5 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_1_5_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_1_5_4_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_5_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_1_5_5_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_6_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_1_6_3_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_3_4_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_3_4_5_4 c0 fallback
  | 5 => lookup_2_3_4_5_5 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_2_3_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_3_5_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_3_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_3_6_3_3 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_2_4_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_4_3_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_4_4_3_4 c0 fallback
  | 5 => lookup_2_4_4_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_4_4_4_3 c0 fallback
  | 4 => lookup_2_4_4_4_4 c0 fallback
  | 5 => lookup_2_4_4_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_4_4_5_3 c0 fallback
  | 4 => lookup_2_4_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_4_5_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_4_5_3_3 c0 fallback
  | 4 => lookup_2_4_5_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_4_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_4_5_4_2 c0 fallback
  | 3 => lookup_2_4_5_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_5_2_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_5_3_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_5_3_4_4 c0 fallback
  | 5 => lookup_2_5_3_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_5_3_5_3 c0 fallback
  | 4 => lookup_2_5_3_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_5_4_3_3 c0 fallback
  | 4 => lookup_2_5_4_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_5_4_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_2_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_2_5_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_3_3_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_3_4_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_3_4_4_4 c0 fallback
  | 5 => lookup_3_3_4_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_3_4_5_3 c0 fallback
  | 4 => lookup_3_3_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_3_5_3_3 c0 fallback
  | 4 => lookup_3_3_5_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_3_5_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_4_3_4_4 c0 fallback
  | 5 => lookup_3_4_3_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_4_3_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_4_4_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_4_4_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_1_4_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_1_4_4_4 c0 c1 fallback
  | 5 => lookup_1_4_4_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_4_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_1_4_5_3 c0 c1 fallback
  | 4 => lookup_1_4_5_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_5_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_1_5_3_4 c0 c1 fallback
  | 5 => lookup_1_5_3_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_5_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_1_5_4_3 c0 c1 fallback
  | 4 => lookup_1_5_4_4 c0 c1 fallback
  | 5 => lookup_1_5_4_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_5_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_1_5_5_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_6_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_1_6_3_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_3_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_2_3_4_4 c0 c1 fallback
  | 5 => lookup_2_3_4_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_3_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_2_3_5_3 c0 c1 fallback
  | 4 => lookup_2_3_5_4 c0 c1 fallback
  | 5 => lookup_2_3_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_3_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_2_3_6_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_4_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_2_4_3_4 c0 c1 fallback
  | 5 => lookup_2_4_3_5 c0 c1 fallback
  | 6 => lookup_2_4_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_4_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_2_4_4_3 c0 c1 fallback
  | 4 => lookup_2_4_4_4 c0 c1 fallback
  | 5 => lookup_2_4_4_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_4_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_2_4_5_2 c0 c1 fallback
  | 3 => lookup_2_4_5_3 c0 c1 fallback
  | 4 => lookup_2_4_5_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_5_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_2_5_2_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_5_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_2_5_3_3 c0 c1 fallback
  | 4 => lookup_2_5_3_4 c0 c1 fallback
  | 5 => lookup_2_5_3_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_5_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_2_5_4_3 c0 c1 fallback
  | 4 => lookup_2_5_4_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_2_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_3_2_5_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_3_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_3_3_3_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_3_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_3_3_4_3 c0 c1 fallback
  | 4 => lookup_3_3_4_4 c0 c1 fallback
  | 5 => lookup_3_3_4_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_3_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_3_3_5_3 c0 c1 fallback
  | 4 => lookup_3_3_5_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_4_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_3_4_3_4 c0 c1 fallback
  | 5 => lookup_3_4_3_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_4_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_3_4_4_3 c0 c1 fallback
  | 4 => lookup_3_4_4_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_1_4 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 4 => lookup_1_4_4 c0 c1 c2 fallback
  | 5 => lookup_1_4_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_1_5 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_1_5_3 c0 c1 c2 fallback
  | 4 => lookup_1_5_4 c0 c1 c2 fallback
  | 5 => lookup_1_5_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_1_6 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_1_6_3 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_2_3 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 4 => lookup_2_3_4 c0 c1 c2 fallback
  | 5 => lookup_2_3_5 c0 c1 c2 fallback
  | 6 => lookup_2_3_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_2_4 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_2_4_3 c0 c1 c2 fallback
  | 4 => lookup_2_4_4 c0 c1 c2 fallback
  | 5 => lookup_2_4_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_2_5 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_2_5_2 c0 c1 c2 fallback
  | 3 => lookup_2_5_3 c0 c1 c2 fallback
  | 4 => lookup_2_5_4 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_3_2 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 5 => lookup_3_2_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_3_3 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_3_3_3 c0 c1 c2 fallback
  | 4 => lookup_3_3_4 c0 c1 c2 fallback
  | 5 => lookup_3_3_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_3_4 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_3_4_3 c0 c1 c2 fallback
  | 4 => lookup_3_4_4 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_1 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 4 => lookup_1_4 c0 c1 c2 c3 fallback
  | 5 => lookup_1_5 c0 c1 c2 c3 fallback
  | 6 => lookup_1_6 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup_2 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 3 => lookup_2_3 c0 c1 c2 c3 fallback
  | 4 => lookup_2_4 c0 c1 c2 c3 fallback
  | 5 => lookup_2_5 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup_3 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 2 => lookup_3_2 c0 c1 c2 c3 fallback
  | 3 => lookup_3_3 c0 c1 c2 c3 fallback
  | 4 => lookup_3_4 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup (c0 c1 c2 c3 c4 c5 : Int) (fallback : Nat) : Nat :=
  match (c5 + 4).toNat with
  | 1 => lookup_1 c0 c1 c2 c3 c4 fallback
  | 2 => lookup_2 c0 c1 c2 c3 c4 fallback
  | 3 => lookup_3 c0 c1 c2 c3 c4 fallback
  | _ => fallback

end Submission.E8OrbitLookup.Part15
