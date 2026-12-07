import Submission.E8OrbitLookup.Part06

namespace Submission.E8OrbitLookup.Part09

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

@[reducible] def lookup_5_4_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 39580
  | _ => fallback

@[reducible] def lookup_5_4_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 22070
  | _ => fallback

@[reducible] def lookup_5_4_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 23557
  | _ => fallback

@[reducible] def lookup_5_4_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40879
  | _ => fallback

@[reducible] def lookup_5_4_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25069
  | _ => fallback

@[reducible] def lookup_5_5_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 25055
  | _ => fallback

@[reducible] def lookup_5_5_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42171
  | _ => fallback

@[reducible] def lookup_5_5_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 26583
  | _ => fallback

@[reducible] def lookup_5_5_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43410
  | _ => fallback

@[reducible] def lookup_5_5_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28120
  | _ => fallback

@[reducible] def lookup_5_5_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 26517
  | _ => fallback

@[reducible] def lookup_5_5_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44596
  | 4 => 10575
  | _ => fallback

@[reducible] def lookup_5_5_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28055
  | _ => fallback

@[reducible] def lookup_5_5_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29596
  | _ => fallback

@[reducible] def lookup_5_6_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31130
  | _ => fallback

@[reducible] def lookup_6_3_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 26561
  | _ => fallback

@[reducible] def lookup_6_3_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43395
  | _ => fallback

@[reducible] def lookup_6_3_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28099
  | _ => fallback

@[reducible] def lookup_6_3_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44582
  | _ => fallback

@[reducible] def lookup_6_3_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29640
  | _ => fallback

@[reducible] def lookup_6_3_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 28011
  | _ => fallback

@[reducible] def lookup_6_3_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45708
  | 4 => 11665
  | _ => fallback

@[reducible] def lookup_6_3_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 29552
  | _ => fallback

@[reducible] def lookup_6_3_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31086
  | _ => fallback

@[reducible] def lookup_6_4_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45701
  | _ => fallback

@[reducible] def lookup_6_4_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31173
  | _ => fallback

@[reducible] def lookup_6_4_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 29487
  | _ => fallback

@[reducible] def lookup_6_4_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46766
  | 4 => 12818
  | _ => fallback

@[reducible] def lookup_6_4_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31020
  | _ => fallback

@[reducible] def lookup_6_4_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 30934
  | _ => fallback

@[reducible] def lookup_6_4_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47768
  | 5 => 14025
  | _ => fallback

@[reducible] def lookup_6_4_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46751
  | _ => fallback

@[reducible] def lookup_6_4_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 8589
  | _ => fallback

@[reducible] def lookup_6_4_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 15288
  | _ => fallback

@[reducible] def lookup_6_4_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47754
  | 4 => 14002
  | _ => fallback

@[reducible] def lookup_6_4_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 32455
  | _ => fallback

@[reducible] def lookup_6_4_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 32542
  | _ => fallback

@[reducible] def lookup_6_4_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48696
  | 5 => 15266
  | _ => fallback

@[reducible] def lookup_6_4_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33960
  | _ => fallback

@[reducible] def lookup_6_4_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32694
  | _ => fallback

@[reducible] def lookup_6_4_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 16575
  | _ => fallback

@[reducible] def lookup_6_5_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32609
  | _ => fallback

@[reducible] def lookup_6_5_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34048
  | _ => fallback

@[reducible] def lookup_6_5_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49575
  | 5 => 16560
  | _ => fallback

@[reducible] def lookup_6_5_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 35444
  | _ => fallback

@[reducible] def lookup_6_5_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34099
  | _ => fallback

@[reducible] def lookup_6_5_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 17917
  | _ => fallback

@[reducible] def lookup_6_5_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 35517
  | _ => fallback

@[reducible] def lookup_6_5_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 19309
  | _ => fallback

@[reducible] def lookup_6_5_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36886
  | _ => fallback

@[reducible] def lookup_7_2_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32652
  | _ => fallback

@[reducible] def lookup_7_3_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34114
  | _ => fallback

@[reducible] def lookup_7_3_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 35532
  | _ => fallback

@[reducible] def lookup_7_3_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50391
  | 5 => 17879
  | _ => fallback

@[reducible] def lookup_7_3_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36901
  | _ => fallback

@[reducible] def lookup_7_3_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35582
  | _ => fallback

@[reducible] def lookup_7_3_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 19279
  | _ => fallback

@[reducible] def lookup_7_3_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36974
  | _ => fallback

@[reducible] def lookup_7_3_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20713
  | _ => fallback

@[reducible] def lookup_7_3_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38308
  | _ => fallback

@[reducible] def lookup_7_4_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38393
  | _ => fallback

@[reducible] def lookup_7_4_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 22165
  | _ => fallback

@[reducible] def lookup_7_4_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39688
  | _ => fallback

@[reducible] def lookup_7_4_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41022
  | _ => fallback

@[reducible] def lookup_7_4_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23636
  | _ => fallback

@[reducible] def lookup_5_4_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_4_4_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_4_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_4_5_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_4_5_4_3 c0 fallback
  | 4 => lookup_5_4_5_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_5_3_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_5_3_5_4 c0 fallback
  | 5 => lookup_5_5_3_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_5_4_3_4 c0 fallback
  | 5 => lookup_5_5_4_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_5_4_4_3 c0 fallback
  | 4 => lookup_5_5_4_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_5_4_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_5_5_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_6_3_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_3_4_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_3_4_5_4 c0 fallback
  | 5 => lookup_6_3_4_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_3_5_3_4 c0 fallback
  | 5 => lookup_6_3_5_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_3_5_4_3 c0 fallback
  | 4 => lookup_6_3_5_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_3_5_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_3_6_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_4_3_4_5 c0 fallback
  | 6 => lookup_6_4_3_4_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_4_3_5_4 c0 fallback
  | 5 => lookup_6_4_3_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_4_3_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_4_4_3_4 c0 fallback
  | 5 => lookup_6_4_4_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_4_4_4_3 c0 fallback
  | 4 => lookup_6_4_4_4_4 c0 fallback
  | 5 => lookup_6_4_4_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_4_4_5_3 c0 fallback
  | 4 => lookup_6_4_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_4_5_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_4_5_3_3 c0 fallback
  | 4 => lookup_6_4_5_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_4_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_4_5_4_2 c0 fallback
  | 3 => lookup_6_4_5_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_5_2_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_5_3_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_5_3_4_4 c0 fallback
  | 5 => lookup_6_5_3_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_5_3_5_3 c0 fallback
  | 4 => lookup_6_5_3_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_5_4_3_3 c0 fallback
  | 4 => lookup_6_5_4_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_5_4_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_2_5_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_7_3_3_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_7_3_4_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_3_4_4_4 c0 fallback
  | 5 => lookup_7_3_4_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_3_4_5_3 c0 fallback
  | 4 => lookup_7_3_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_3_5_3_3 c0 fallback
  | 4 => lookup_7_3_5_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_3_5_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_4_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_4_3_4_4 c0 fallback
  | 5 => lookup_7_4_3_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_4_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_4_3_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_4_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_4_4_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_4_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_4_4_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_5_4_4_4 c0 c1 fallback
  | 5 => lookup_5_4_4_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_4_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_5_4_5_3 c0 c1 fallback
  | 4 => lookup_5_4_5_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_5_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_5_5_3_4 c0 c1 fallback
  | 5 => lookup_5_5_3_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_5_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_5_5_4_3 c0 c1 fallback
  | 4 => lookup_5_5_4_4 c0 c1 fallback
  | 5 => lookup_5_5_4_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_5_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_5_5_5_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_6_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_5_6_3_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_3_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_6_3_4_4 c0 c1 fallback
  | 5 => lookup_6_3_4_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_3_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_6_3_5_3 c0 c1 fallback
  | 4 => lookup_6_3_5_4 c0 c1 fallback
  | 5 => lookup_6_3_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_3_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_6_3_6_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_4_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_6_4_3_4 c0 c1 fallback
  | 5 => lookup_6_4_3_5 c0 c1 fallback
  | 6 => lookup_6_4_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_4_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_6_4_4_3 c0 c1 fallback
  | 4 => lookup_6_4_4_4 c0 c1 fallback
  | 5 => lookup_6_4_4_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_4_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_6_4_5_2 c0 c1 fallback
  | 3 => lookup_6_4_5_3 c0 c1 fallback
  | 4 => lookup_6_4_5_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_5_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_6_5_2_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_5_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_6_5_3_3 c0 c1 fallback
  | 4 => lookup_6_5_3_4 c0 c1 fallback
  | 5 => lookup_6_5_3_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_6_5_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_6_5_4_3 c0 c1 fallback
  | 4 => lookup_6_5_4_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_2_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_7_2_5_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_3_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_7_3_3_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_3_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_7_3_4_3 c0 c1 fallback
  | 4 => lookup_7_3_4_4 c0 c1 fallback
  | 5 => lookup_7_3_4_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_3_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_7_3_5_3 c0 c1 fallback
  | 4 => lookup_7_3_5_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_4_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_7_4_3_4 c0 c1 fallback
  | 5 => lookup_7_4_3_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_4_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_7_4_4_3 c0 c1 fallback
  | 4 => lookup_7_4_4_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_4 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 4 => lookup_5_4_4 c0 c1 c2 fallback
  | 5 => lookup_5_4_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_5_5 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_5_5_3 c0 c1 c2 fallback
  | 4 => lookup_5_5_4 c0 c1 c2 fallback
  | 5 => lookup_5_5_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_5_6 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_5_6_3 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_6_3 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 4 => lookup_6_3_4 c0 c1 c2 fallback
  | 5 => lookup_6_3_5 c0 c1 c2 fallback
  | 6 => lookup_6_3_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_6_4 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_6_4_3 c0 c1 c2 fallback
  | 4 => lookup_6_4_4 c0 c1 c2 fallback
  | 5 => lookup_6_4_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_6_5 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_6_5_2 c0 c1 c2 fallback
  | 3 => lookup_6_5_3 c0 c1 c2 fallback
  | 4 => lookup_6_5_4 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_7_2 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 5 => lookup_7_2_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_7_3 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_7_3_3 c0 c1 c2 fallback
  | 4 => lookup_7_3_4 c0 c1 c2 fallback
  | 5 => lookup_7_3_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_7_4 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_7_4_3 c0 c1 c2 fallback
  | 4 => lookup_7_4_4 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_5 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 4 => lookup_5_4 c0 c1 c2 c3 fallback
  | 5 => lookup_5_5 c0 c1 c2 c3 fallback
  | 6 => lookup_5_6 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup_6 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 3 => lookup_6_3 c0 c1 c2 c3 fallback
  | 4 => lookup_6_4 c0 c1 c2 c3 fallback
  | 5 => lookup_6_5 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup_7 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 2 => lookup_7_2 c0 c1 c2 c3 fallback
  | 3 => lookup_7_3 c0 c1 c2 c3 fallback
  | 4 => lookup_7_4 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup (c0 c1 c2 c3 c4 c5 : Int) (fallback : Nat) : Nat :=
  match (c5 + 4).toNat with
  | 5 => lookup_5 c0 c1 c2 c3 c4 fallback
  | 6 => lookup_6 c0 c1 c2 c3 c4 fallback
  | 7 => lookup_7 c0 c1 c2 c3 c4 fallback
  | _ => fallback

end Submission.E8OrbitLookup.Part09
