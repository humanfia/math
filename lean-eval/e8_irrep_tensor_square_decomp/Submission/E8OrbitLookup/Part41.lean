import Submission.E8OrbitLookup.Part38

namespace Submission.E8OrbitLookup.Part41

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

@[reducible] def lookup_2_5_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 26562
  | _ => fallback

@[reducible] def lookup_2_5_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43396
  | _ => fallback

@[reducible] def lookup_2_5_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28100
  | _ => fallback

@[reducible] def lookup_2_5_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44583
  | _ => fallback

@[reducible] def lookup_2_5_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29641
  | _ => fallback

@[reducible] def lookup_2_5_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 28012
  | _ => fallback

@[reducible] def lookup_2_5_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45709
  | 4 => 11666
  | _ => fallback

@[reducible] def lookup_2_5_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 29553
  | _ => fallback

@[reducible] def lookup_2_5_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31087
  | _ => fallback

@[reducible] def lookup_2_6_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45702
  | _ => fallback

@[reducible] def lookup_2_6_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31174
  | _ => fallback

@[reducible] def lookup_2_6_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 29488
  | _ => fallback

@[reducible] def lookup_2_6_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46767
  | 4 => 12819
  | _ => fallback

@[reducible] def lookup_2_6_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31021
  | _ => fallback

@[reducible] def lookup_2_6_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 30935
  | _ => fallback

@[reducible] def lookup_2_6_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47769
  | 5 => 14026
  | _ => fallback

@[reducible] def lookup_2_6_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46752
  | _ => fallback

@[reducible] def lookup_2_6_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 8590
  | _ => fallback

@[reducible] def lookup_2_6_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 15289
  | _ => fallback

@[reducible] def lookup_2_6_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47755
  | 4 => 14003
  | _ => fallback

@[reducible] def lookup_2_6_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 32456
  | _ => fallback

@[reducible] def lookup_2_6_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 32543
  | _ => fallback

@[reducible] def lookup_2_6_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48697
  | 5 => 15267
  | _ => fallback

@[reducible] def lookup_2_6_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33961
  | _ => fallback

@[reducible] def lookup_2_6_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32695
  | _ => fallback

@[reducible] def lookup_2_6_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 16576
  | _ => fallback

@[reducible] def lookup_2_7_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32610
  | _ => fallback

@[reducible] def lookup_2_7_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34049
  | _ => fallback

@[reducible] def lookup_2_7_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49576
  | 5 => 16561
  | _ => fallback

@[reducible] def lookup_2_7_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 35445
  | _ => fallback

@[reducible] def lookup_2_7_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34100
  | _ => fallback

@[reducible] def lookup_2_7_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 17918
  | _ => fallback

@[reducible] def lookup_2_7_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 35518
  | _ => fallback

@[reducible] def lookup_2_7_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 19310
  | _ => fallback

@[reducible] def lookup_2_7_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36887
  | _ => fallback

@[reducible] def lookup_3_3_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 28107
  | _ => fallback

@[reducible] def lookup_3_3_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44590
  | _ => fallback

@[reducible] def lookup_3_3_5_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 29648
  | _ => fallback

@[reducible] def lookup_3_3_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45716
  | _ => fallback

@[reducible] def lookup_3_3_6_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31181
  | _ => fallback

@[reducible] def lookup_3_3_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 29560
  | _ => fallback

@[reducible] def lookup_3_3_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46781
  | 4 => 12826
  | _ => fallback

@[reducible] def lookup_3_3_6_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31094
  | _ => fallback

@[reducible] def lookup_3_3_7_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32617
  | _ => fallback

@[reducible] def lookup_3_4_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 29655
  | _ => fallback

@[reducible] def lookup_3_4_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45723
  | _ => fallback

@[reducible] def lookup_3_4_3_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31188
  | _ => fallback

@[reducible] def lookup_3_4_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 31196
  | _ => fallback

@[reducible] def lookup_3_4_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46687
  | 6 => 17317
  | _ => fallback

@[reducible] def lookup_3_4_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33252
  | _ => fallback

@[reducible] def lookup_3_4_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53364
  | 5 => 31698
  | _ => fallback

@[reducible] def lookup_3_4_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47679
  | 4 => 13226
  | _ => fallback

@[reducible] def lookup_3_4_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 32725
  | _ => fallback

@[reducible] def lookup_3_4_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46795
  | _ => fallback

@[reducible] def lookup_3_4_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33213
  | _ => fallback

@[reducible] def lookup_3_4_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 18702
  | _ => fallback

@[reducible] def lookup_3_4_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 46796
  | _ => fallback

@[reducible] def lookup_3_4_5_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 32717
  | _ => fallback

@[reducible] def lookup_3_4_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53858
  | 6 => 33190
  | _ => fallback

@[reducible] def lookup_3_4_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48633
  | 5 => 14462
  | _ => fallback

@[reducible] def lookup_3_4_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34228
  | _ => fallback

@[reducible] def lookup_3_4_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47699
  | 6 => 18691
  | _ => fallback

@[reducible] def lookup_3_4_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54289
  | 4 => 24017
  | 5 => 3874
  | _ => fallback

@[reducible] def lookup_3_4_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 47806
  | 3 => 15753
  | _ => fallback

@[reducible] def lookup_3_4_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 31195
  | _ => fallback

@[reducible] def lookup_3_4_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48618
  | 4 => 14403
  | _ => fallback

@[reducible] def lookup_3_4_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 34685
  | 3 => 4465
  | _ => fallback

@[reducible] def lookup_3_4_5_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 32716
  | _ => fallback

@[reducible] def lookup_3_4_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 20117
  | _ => fallback

@[reducible] def lookup_3_4_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 47805
  | _ => fallback

@[reducible] def lookup_3_4_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34710
  | _ => fallback

@[reducible] def lookup_3_4_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20129
  | _ => fallback

@[reducible] def lookup_3_4_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 32724
  | _ => fallback

@[reducible] def lookup_3_4_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49496
  | 5 => 15685
  | _ => fallback

@[reducible] def lookup_3_4_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36157
  | 4 => 5115
  | _ => fallback

@[reducible] def lookup_3_4_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34747
  | _ => fallback

@[reducible] def lookup_3_4_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 48754
  | 3 => 17022
  | _ => fallback

@[reducible] def lookup_3_4_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 34234
  | _ => fallback

@[reducible] def lookup_3_4_7_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34227
  | _ => fallback

@[reducible] def lookup_3_4_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 21574
  | _ => fallback

@[reducible] def lookup_3_4_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 35714
  | _ => fallback

@[reducible] def lookup_3_5_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46788
  | _ => fallback

@[reducible] def lookup_3_5_2_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32709
  | _ => fallback

@[reducible] def lookup_3_5_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 31101
  | _ => fallback

@[reducible] def lookup_3_5_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47790
  | 4 => 14040
  | _ => fallback

@[reducible] def lookup_3_5_2_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 32624
  | _ => fallback

@[reducible] def lookup_3_5_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 47798
  | _ => fallback

@[reducible] def lookup_3_5_3_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34220
  | _ => fallback

@[reducible] def lookup_3_5_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54300
  | 6 => 34674
  | _ => fallback

@[reducible] def lookup_3_5_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49523
  | 5 => 15752
  | _ => fallback

@[reducible] def lookup_3_5_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 35708
  | _ => fallback

@[reducible] def lookup_3_5_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48649
  | 6 => 20110
  | _ => fallback

@[reducible] def lookup_3_5_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54683
  | 4 => 25528
  | 5 => 4454
  | _ => fallback

@[reducible] def lookup_3_5_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 48748
  | 3 => 17090
  | _ => fallback

@[reducible] def lookup_3_5_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 32631
  | _ => fallback

@[reducible] def lookup_3_5_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49511
  | 4 => 15623
  | _ => fallback

@[reducible] def lookup_3_5_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 36145
  | 3 => 5103
  | _ => fallback

@[reducible] def lookup_3_5_3_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34136
  | _ => fallback

@[reducible] def lookup_3_5_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 21566
  | _ => fallback

@[reducible] def lookup_3_5_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 32632
  | _ => fallback

@[reducible] def lookup_3_5_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48740
  | 6 => 15311
  | _ => fallback

@[reducible] def lookup_3_5_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 49534
  | 7 => 21556
  | _ => fallback

@[reducible] def lookup_3_5_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55032
  | 5 => 27053
  | 6 => 5071
  | _ => fallback

@[reducible] def lookup_3_5_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49627
  | 4 => 18475
  | _ => fallback

@[reducible] def lookup_3_5_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54690
  | 6 => 36131
  | _ => fallback

@[reducible] def lookup_3_5_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45146
  | 5 => 8614
  | _ => fallback

@[reducible] def lookup_3_5_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28583
  | 4 => 3729
  | _ => fallback

@[reducible] def lookup_3_5_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 16627
  | _ => fallback

@[reducible] def lookup_3_5_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47797
  | _ => fallback

@[reducible] def lookup_3_5_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55027
  | 4 => 27040
  | 5 => 5089
  | _ => fallback

@[reducible] def lookup_3_5_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 50356
  | 3 => 9588
  | _ => fallback

@[reducible] def lookup_3_5_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 34145
  | 2 => 5776
  | _ => fallback

@[reducible] def lookup_3_5_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48739
  | 4 => 15310
  | _ => fallback

@[reducible] def lookup_3_5_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 37568
  | 3 => 5796
  | _ => fallback

@[reducible] def lookup_3_5_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 23038
  | _ => fallback

@[reducible] def lookup_3_5_5_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 34137
  | _ => fallback

@[reducible] def lookup_3_5_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 34144
  | _ => fallback

@[reducible] def lookup_3_5_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50341
  | 6 => 16947
  | _ => fallback

@[reducible] def lookup_3_5_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37584
  | 5 => 5812
  | _ => fallback

@[reducible] def lookup_3_5_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 48747
  | _ => fallback

@[reducible] def lookup_3_5_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55331
  | 5 => 28569
  | 6 => 5755
  | _ => fallback

@[reducible] def lookup_3_5_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51104
  | 4 => 10627
  | _ => fallback

@[reducible] def lookup_3_5_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 35627
  | 3 => 6547
  | _ => fallback

@[reducible] def lookup_3_5_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50348
  | 5 => 17085
  | _ => fallback

@[reducible] def lookup_3_5_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30102
  | 4 => 4292
  | _ => fallback

@[reducible] def lookup_3_5_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 18325
  | _ => fallback

@[reducible] def lookup_3_5_5_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34219
  | _ => fallback

@[reducible] def lookup_3_5_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 49633
  | 3 => 18469
  | _ => fallback

@[reducible] def lookup_3_5_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 35633
  | 2 => 6523
  | _ => fallback

@[reducible] def lookup_3_5_6_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 35626
  | _ => fallback

@[reducible] def lookup_3_5_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 23050
  | _ => fallback

@[reducible] def lookup_3_5_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49626
  | 6 => 16626
  | _ => fallback

@[reducible] def lookup_3_5_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38971
  | 5 => 6569
  | _ => fallback

@[reducible] def lookup_3_5_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24543
  | _ => fallback

@[reducible] def lookup_3_5_6_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 35707
  | _ => fallback

@[reducible] def lookup_3_5_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50449
  | 4 => 19897
  | _ => fallback

@[reducible] def lookup_3_5_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 37087
  | 3 => 7355
  | _ => fallback

@[reducible] def lookup_3_5_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37166
  | _ => fallback

@[reducible] def lookup_3_5_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 17989
  | _ => fallback

@[reducible] def lookup_3_6_1_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34129
  | _ => fallback

@[reducible] def lookup_3_6_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 48755
  | _ => fallback

@[reducible] def lookup_3_6_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36183
  | _ => fallback

@[reducible] def lookup_3_6_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 21586
  | _ => fallback

@[reducible] def lookup_3_6_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 34235
  | _ => fallback

@[reducible] def lookup_3_6_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50330
  | 5 => 17021
  | _ => fallback

@[reducible] def lookup_3_6_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37596
  | 4 => 5824
  | _ => fallback

@[reducible] def lookup_3_6_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36222
  | _ => fallback

@[reducible] def lookup_3_6_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 49640
  | 3 => 18403
  | _ => fallback

@[reducible] def lookup_3_6_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 35721
  | _ => fallback

@[reducible] def lookup_3_6_3_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 35619
  | _ => fallback

@[reducible] def lookup_3_6_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 35634
  | _ => fallback

@[reducible] def lookup_3_6_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51097
  | 6 => 18324
  | _ => fallback

@[reducible] def lookup_3_6_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38987
  | 5 => 6585
  | _ => fallback

@[reducible] def lookup_3_6_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 49634
  | _ => fallback

@[reducible] def lookup_3_6_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55592
  | 5 => 30091
  | 6 => 6496
  | _ => fallback

@[reducible] def lookup_3_6_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51799
  | 4 => 11727
  | _ => fallback

@[reducible] def lookup_3_6_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 37081
  | 3 => 7381
  | _ => fallback

@[reducible] def lookup_3_6_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51084
  | 5 => 18393
  | _ => fallback

@[reducible] def lookup_3_6_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31612
  | 4 => 4914
  | _ => fallback

@[reducible] def lookup_3_6_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 19745
  | _ => fallback

@[reducible] def lookup_3_6_3_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35618
  | _ => fallback

@[reducible] def lookup_3_6_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 50456
  | 3 => 19820
  | _ => fallback

@[reducible] def lookup_3_6_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 37094
  | 2 => 7324
  | _ => fallback

@[reducible] def lookup_3_6_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 37662
  | _ => fallback

@[reducible] def lookup_3_6_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50462
  | 5 => 19832
  | _ => fallback

@[reducible] def lookup_3_6_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51785
  | 6 => 19735
  | _ => fallback

@[reducible] def lookup_3_6_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33119
  | 5 => 5585
  | _ => fallback

@[reducible] def lookup_3_6_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 21205
  | _ => fallback

@[reducible] def lookup_3_6_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37623
  | _ => fallback

@[reducible] def lookup_3_6_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52427
  | 4 => 12889
  | _ => fallback

@[reducible] def lookup_3_6_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 39068
  | 3 => 6331
  | _ => fallback

@[reducible] def lookup_3_6_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38999
  | 4 => 6597
  | _ => fallback

@[reducible] def lookup_3_6_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 21193
  | _ => fallback

@[reducible] def lookup_3_6_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37179
  | _ => fallback

@[reducible] def lookup_3_6_5_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 37080
  | _ => fallback

@[reducible] def lookup_3_6_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51213
  | 5 => 21283
  | _ => fallback

@[reducible] def lookup_3_6_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38518
  | 4 => 8219
  | _ => fallback

@[reducible] def lookup_3_6_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40343
  | 5 => 7421
  | _ => fallback

@[reducible] def lookup_3_6_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 22678
  | _ => fallback

@[reducible] def lookup_3_6_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23070
  | _ => fallback

@[reducible] def lookup_3_6_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 38505
  | 3 => 8280
  | _ => fallback

@[reducible] def lookup_3_7_1_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 35715
  | _ => fallback

@[reducible] def lookup_3_7_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23058
  | _ => fallback

@[reducible] def lookup_3_7_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37173
  | _ => fallback

@[reducible] def lookup_3_7_2_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 37088
  | _ => fallback

@[reducible] def lookup_3_7_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 24555
  | _ => fallback

@[reducible] def lookup_3_7_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50450
  | 6 => 17990
  | _ => fallback

@[reducible] def lookup_3_7_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40327
  | 5 => 7405
  | _ => fallback

@[reducible] def lookup_3_7_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 26064
  | _ => fallback

@[reducible] def lookup_3_7_2_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37167
  | _ => fallback

@[reducible] def lookup_3_7_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51207
  | 4 => 21358
  | _ => fallback

@[reducible] def lookup_3_7_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 38512
  | 3 => 8253
  | _ => fallback

@[reducible] def lookup_3_7_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38589
  | _ => fallback

@[reducible] def lookup_3_7_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 19395
  | _ => fallback

@[reducible] def lookup_3_7_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38595
  | _ => fallback

@[reducible] def lookup_3_7_3_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 38506
  | _ => fallback

@[reducible] def lookup_3_7_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51904
  | 5 => 22774
  | _ => fallback

@[reducible] def lookup_3_7_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39895
  | 4 => 9171
  | _ => fallback

@[reducible] def lookup_3_7_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41638
  | 5 => 8306
  | _ => fallback

@[reducible] def lookup_3_7_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24189
  | _ => fallback

@[reducible] def lookup_3_7_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24562
  | _ => fallback

@[reducible] def lookup_3_7_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 39889
  | 3 => 9208
  | _ => fallback

@[reducible] def lookup_3_7_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39969
  | _ => fallback

@[reducible] def lookup_3_7_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20841
  | _ => fallback

@[reducible] def lookup_3_7_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 26075
  | _ => fallback

@[reducible] def lookup_3_7_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41226
  | 4 => 10188
  | _ => fallback

@[reducible] def lookup_3_7_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27596
  | _ => fallback

@[reducible] def lookup_4_2_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46774
  | _ => fallback

@[reducible] def lookup_4_2_5_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32702
  | _ => fallback

@[reducible] def lookup_4_2_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 31028
  | _ => fallback

@[reducible] def lookup_4_2_5_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47776
  | 4 => 14033
  | _ => fallback

@[reducible] def lookup_4_2_5_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 32550
  | _ => fallback

@[reducible] def lookup_4_2_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 32463
  | _ => fallback

@[reducible] def lookup_4_2_6_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48718
  | 5 => 15296
  | _ => fallback

@[reducible] def lookup_4_2_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47762
  | _ => fallback

@[reducible] def lookup_4_2_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 9562
  | _ => fallback

@[reducible] def lookup_4_2_6_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 16604
  | _ => fallback

@[reducible] def lookup_4_2_6_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48704
  | 4 => 15274
  | _ => fallback

@[reducible] def lookup_4_2_6_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 33968
  | _ => fallback

@[reducible] def lookup_4_2_7_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34056
  | _ => fallback

@[reducible] def lookup_4_2_7_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49583
  | 5 => 16583
  | _ => fallback

@[reducible] def lookup_4_2_7_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 35452
  | _ => fallback

@[reducible] def lookup_4_2_7_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34205
  | _ => fallback

@[reducible] def lookup_4_2_7_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 17939
  | _ => fallback

@[reducible] def lookup_4_3_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47783
  | _ => fallback

@[reducible] def lookup_4_3_3_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34212
  | _ => fallback

@[reducible] def lookup_4_3_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 32557
  | _ => fallback

@[reducible] def lookup_4_3_3_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48725
  | 4 => 15303
  | _ => fallback

@[reducible] def lookup_4_3_3_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34063
  | _ => fallback

@[reducible] def lookup_4_3_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 48733
  | _ => fallback

@[reducible] def lookup_4_3_4_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 35700
  | _ => fallback

@[reducible] def lookup_4_3_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54692
  | 6 => 36142
  | _ => fallback

@[reducible] def lookup_4_3_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50354
  | 5 => 17088
  | _ => fallback

@[reducible] def lookup_4_3_4_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37160
  | _ => fallback

@[reducible] def lookup_4_3_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49539
  | 6 => 21563
  | _ => fallback

@[reducible] def lookup_4_3_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55034
  | 4 => 27058
  | 5 => 5100
  | _ => fallback

@[reducible] def lookup_4_3_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 49620
  | 3 => 18473
  | _ => fallback

@[reducible] def lookup_4_3_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34070
  | _ => fallback

@[reducible] def lookup_4_3_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50346
  | 4 => 16913
  | _ => fallback

@[reducible] def lookup_4_3_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 37580
  | 3 => 5808
  | _ => fallback

@[reducible] def lookup_4_3_4_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 35554
  | _ => fallback

@[reducible] def lookup_4_3_4_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 23046
  | _ => fallback

@[reducible] def lookup_4_3_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 34071
  | _ => fallback

@[reducible] def lookup_4_3_5_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49612
  | 6 => 16619
  | _ => fallback

@[reducible] def lookup_4_3_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 50362
  | 7 => 23035
  | _ => fallback

@[reducible] def lookup_4_3_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55340
  | 5 => 28589
  | 6 => 5773
  | _ => fallback

@[reducible] def lookup_4_3_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50436
  | 4 => 19901
  | _ => fallback

@[reducible] def lookup_4_3_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55039
  | 6 => 37565
  | _ => fallback

@[reducible] def lookup_4_3_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46246
  | 5 => 9585
  | _ => fallback

@[reducible] def lookup_4_3_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30121
  | 4 => 4300
  | _ => fallback

@[reducible] def lookup_4_3_5_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 17983
  | _ => fallback

@[reducible] def lookup_4_3_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48732
  | _ => fallback

@[reducible] def lookup_4_3_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55336
  | 4 => 28578
  | 5 => 5793
  | _ => fallback

@[reducible] def lookup_4_3_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 51121
  | 3 => 10623
  | _ => fallback

@[reducible] def lookup_4_3_5_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 35563
  | 2 => 6543
  | _ => fallback

@[reducible] def lookup_4_3_5_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49611
  | 4 => 16618
  | _ => fallback

@[reducible] def lookup_4_3_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 38967
  | 3 => 6565
  | _ => fallback

@[reducible] def lookup_4_3_5_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 24539
  | _ => fallback

@[reducible] def lookup_4_3_6_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 35555
  | _ => fallback

@[reducible] def lookup_4_3_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 35562
  | _ => fallback

@[reducible] def lookup_4_3_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51110
  | 6 => 18280
  | _ => fallback

@[reducible] def lookup_4_3_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38983
  | 5 => 6581
  | _ => fallback

@[reducible] def lookup_4_3_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 49619
  | _ => fallback

@[reducible] def lookup_4_3_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55600
  | 5 => 30109
  | 6 => 6520
  | _ => fallback

@[reducible] def lookup_4_3_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51810
  | 4 => 11723
  | _ => fallback

@[reducible] def lookup_4_3_6_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 37019
  | 3 => 7377
  | _ => fallback

@[reducible] def lookup_4_3_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51115
  | 5 => 18466
  | _ => fallback

@[reducible] def lookup_4_3_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31629
  | 4 => 4921
  | _ => fallback

@[reducible] def lookup_4_3_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 19697
  | _ => fallback

@[reducible] def lookup_4_3_6_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35699
  | _ => fallback

@[reducible] def lookup_4_3_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 50442
  | 3 => 19894
  | _ => fallback

@[reducible] def lookup_4_3_6_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 37025
  | 2 => 7351
  | _ => fallback

@[reducible] def lookup_4_3_7_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 37018
  | _ => fallback

@[reducible] def lookup_4_3_7_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 24551
  | _ => fallback

@[reducible] def lookup_4_3_7_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50435
  | 6 => 17982
  | _ => fallback

@[reducible] def lookup_4_3_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40323
  | 5 => 7401
  | _ => fallback

@[reducible] def lookup_4_3_7_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 26060
  | _ => fallback

@[reducible] def lookup_4_3_7_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37159
  | _ => fallback

@[reducible] def lookup_4_3_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51194
  | 4 => 21355
  | _ => fallback

@[reducible] def lookup_4_3_7_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 38444
  | 3 => 8249
  | _ => fallback

@[reducible] def lookup_4_3_7_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38582
  | _ => fallback

@[reducible] def lookup_4_3_7_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 19388
  | _ => fallback

@[reducible] def lookup_4_4_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 33975
  | _ => fallback

@[reducible] def lookup_4_4_2_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 49604
  | 5 => 16611
  | _ => fallback

@[reducible] def lookup_4_4_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48711
  | _ => fallback

@[reducible] def lookup_4_4_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 10597
  | _ => fallback

@[reducible] def lookup_4_4_2_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 17967
  | _ => fallback

@[reducible] def lookup_4_4_2_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49590
  | 4 => 16590
  | _ => fallback

@[reducible] def lookup_4_4_2_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 35459
  | _ => fallback

@[reducible] def lookup_4_4_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 35467
  | _ => fallback

@[reducible] def lookup_4_4_3_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50428
  | 6 => 17975
  | _ => fallback

@[reducible] def lookup_4_4_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 51127
  | 7 => 24536
  | _ => fallback

@[reducible] def lookup_4_4_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55607
  | 5 => 30127
  | 6 => 6540
  | _ => fallback

@[reducible] def lookup_4_4_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51188
  | 4 => 21361
  | _ => fallback

@[reducible] def lookup_4_4_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55345
  | 6 => 38964
  | _ => fallback

@[reducible] def lookup_4_4_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 47285
  | 5 => 10620
  | _ => fallback

@[reducible] def lookup_4_4_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31646
  | 4 => 4929
  | _ => fallback

@[reducible] def lookup_4_4_3_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 19382
  | _ => fallback

@[reducible] def lookup_4_4_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49597
  | _ => fallback

@[reducible] def lookup_4_4_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55604
  | 4 => 30117
  | 5 => 6562
  | _ => fallback

@[reducible] def lookup_4_4_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 51823
  | 3 => 11719
  | _ => fallback

@[reducible] def lookup_4_4_3_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 36932
  | 2 => 7373
  | _ => fallback

@[reducible] def lookup_4_4_3_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50413
  | 4 => 17953
  | _ => fallback

@[reducible] def lookup_4_4_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 40319
  | 3 => 7397
  | _ => fallback

@[reducible] def lookup_4_4_3_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 26056
  | _ => fallback

@[reducible] def lookup_4_4_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 49598
  | _ => fallback

@[reducible] def lookup_4_4_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 11695
  | _ => fallback

@[reducible] def lookup_4_4_4_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 19374
  | _ => fallback

@[reducible] def lookup_4_4_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 55610
  | 7 => 40316
  | _ => fallback

@[reducible] def lookup_4_4_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48262
  | 6 => 11713
  | _ => fallback

@[reducible] def lookup_4_4_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33158
  | 5 => 5616
  | _ => fallback

@[reducible] def lookup_4_4_4_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 20822
  | _ => fallback

@[reducible] def lookup_4_4_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 51828
  | 7 => 26053
  | _ => fallback

@[reducible] def lookup_4_4_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43982
  | 5 => 27525
  | 6 => 331
  | _ => fallback

@[reducible] def lookup_4_4_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49179
  | 4 => 7230
  | 5 => 533
  | _ => fallback

@[reducible] def lookup_4_4_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 12856
  | 3 => 6367
  | _ => fallback

@[reducible] def lookup_4_4_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 35466
  | _ => fallback

@[reducible] def lookup_4_4_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 48261
  | 5 => 11716
  | _ => fallback

@[reducible] def lookup_4_4_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 55838
  | 3 => 29061
  | 4 => 1313
  | _ => fallback

@[reducible] def lookup_4_4_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 50422
  | 2 => 12874
  | 3 => 671
  | _ => fallback

@[reducible] def lookup_4_4_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 11694
  | _ => fallback

@[reducible] def lookup_4_4_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 52465
  | 3 => 12878
  | _ => fallback

@[reducible] def lookup_4_4_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 41627
  | 2 => 426
  | _ => fallback

@[reducible] def lookup_4_4_4_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 36923
  | _ => fallback

@[reducible] def lookup_4_4_4_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 27585
  | _ => fallback

@[reducible] def lookup_4_4_5_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 50414
  | 7 => 17954
  | _ => fallback

@[reducible] def lookup_4_4_5_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36924
  | _ => fallback

@[reducible] def lookup_4_4_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 50421
  | _ => fallback

@[reducible] def lookup_4_4_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55834
  | 6 => 31643
  | 7 => 7394
  | _ => fallback

@[reducible] def lookup_4_4_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52466
  | 5 => 12882
  | _ => fallback

@[reducible] def lookup_4_4_5_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38353
  | 4 => 8273
  | _ => fallback

@[reducible] def lookup_4_4_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 36931
  | _ => fallback

@[reducible] def lookup_4_4_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 49178
  | 6 => 12871
  | _ => fallback

@[reducible] def lookup_4_4_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56031
  | 4 => 30597
  | 5 => 1577
  | _ => fallback

@[reducible] def lookup_4_4_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 51174
  | 3 => 14090
  | 4 => 835
  | _ => fallback

@[reducible] def lookup_4_4_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55836
  | 5 => 31651
  | 6 => 7370
  | _ => fallback

@[reducible] def lookup_4_4_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50031
  | 4 => 8110
  | 5 => 668
  | _ => fallback

@[reducible] def lookup_4_4_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 33155
  | 3 => 1887
  | _ => fallback

@[reducible] def lookup_4_4_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 19361
  | _ => fallback

@[reducible] def lookup_4_4_5_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50427
  | 5 => 17974
  | _ => fallback

@[reducible] def lookup_4_4_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33157
  | 4 => 5615
  | _ => fallback

@[reducible] def lookup_4_4_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 51180
  | 2 => 14086
  | 3 => 831
  | _ => fallback

@[reducible] def lookup_4_4_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 8295
  | _ => fallback

@[reducible] def lookup_4_4_5_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 19373
  | _ => fallback

@[reducible] def lookup_4_4_5_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 38359
  | 2 => 8269
  | _ => fallback

@[reducible] def lookup_4_4_6_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 51173
  | 7 => 19360
  | _ => fallback

@[reducible] def lookup_4_4_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41631
  | 6 => 8299
  | _ => fallback

@[reducible] def lookup_4_4_6_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 27589
  | _ => fallback

@[reducible] def lookup_4_4_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 12855
  | _ => fallback

@[reducible] def lookup_4_4_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53050
  | 5 => 14094
  | _ => fallback

@[reducible] def lookup_4_4_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42890
  | 4 => 544
  | _ => fallback

@[reducible] def lookup_4_4_6_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51187
  | 6 => 19381
  | _ => fallback

@[reducible] def lookup_4_4_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34651
  | 5 => 6366
  | _ => fallback

@[reducible] def lookup_4_4_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 51872
  | 3 => 15356
  | 4 => 1022
  | _ => fallback

@[reducible] def lookup_4_4_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 9255
  | _ => fallback

@[reducible] def lookup_4_4_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51885
  | 4 => 22847
  | _ => fallback

@[reducible] def lookup_4_4_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 14069
  | 3 => 7180
  | _ => fallback

@[reducible] def lookup_4_4_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 20807
  | _ => fallback

@[reducible] def lookup_4_4_6_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 20828
  | _ => fallback

@[reducible] def lookup_4_4_7_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38352
  | _ => fallback

@[reducible] def lookup_4_4_7_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29122
  | _ => fallback

@[reducible] def lookup_4_4_7_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 20821
  | _ => fallback

@[reducible] def lookup_4_4_7_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39739
  | 4 => 9227
  | _ => fallback

@[reducible] def lookup_4_4_7_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 22293
  | _ => fallback

@[reducible] def lookup_4_5_1_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 35547
  | _ => fallback

@[reducible] def lookup_4_5_1_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50406
  | 5 => 17946
  | _ => fallback

@[reducible] def lookup_4_5_1_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36916
  | _ => fallback

@[reducible] def lookup_4_5_1_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35692
  | _ => fallback

@[reducible] def lookup_4_5_1_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 19345
  | _ => fallback

@[reducible] def lookup_4_5_2_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 37011
  | _ => fallback

@[reducible] def lookup_4_5_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 37026
  | _ => fallback

@[reducible] def lookup_4_5_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51816
  | 6 => 19696
  | _ => fallback

@[reducible] def lookup_4_5_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40340
  | 5 => 7418
  | _ => fallback

@[reducible] def lookup_4_5_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 50443
  | _ => fallback

@[reducible] def lookup_4_5_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55831
  | 5 => 31636
  | 6 => 7348
  | _ => fallback

@[reducible] def lookup_4_5_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52455
  | 4 => 12886
  | _ => fallback

@[reducible] def lookup_4_5_2_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 38438
  | 3 => 8277
  | _ => fallback

@[reducible] def lookup_4_5_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51819
  | 5 => 19891
  | _ => fallback

@[reducible] def lookup_4_5_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33142
  | 4 => 5607
  | _ => fallback

@[reducible] def lookup_4_5_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 21150
  | _ => fallback

@[reducible] def lookup_4_5_2_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37151
  | _ => fallback

@[reducible] def lookup_4_5_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 51201
  | 3 => 21351
  | _ => fallback

@[reducible] def lookup_4_5_2_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 38451
  | 2 => 8245
  | _ => fallback

@[reducible] def lookup_4_5_3_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 51166
  | 7 => 19353
  | _ => fallback

@[reducible] def lookup_4_5_3_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38345
  | _ => fallback

@[reducible] def lookup_4_5_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 51181
  | _ => fallback

@[reducible] def lookup_4_5_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56029
  | 6 => 33150
  | 7 => 8236
  | _ => fallback

@[reducible] def lookup_4_5_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53042
  | 5 => 14098
  | _ => fallback

@[reducible] def lookup_4_5_3_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39733
  | 4 => 9231
  | _ => fallback

@[reducible] def lookup_4_5_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 38360
  | _ => fallback

@[reducible] def lookup_4_5_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50032
  | 6 => 14083
  | _ => fallback

@[reducible] def lookup_4_5_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56196
  | 4 => 32120
  | 5 => 1886
  | _ => fallback

@[reducible] def lookup_4_5_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 51866
  | 3 => 15360
  | 4 => 1026
  | _ => fallback

@[reducible] def lookup_4_5_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56027
  | 5 => 33149
  | 6 => 8242
  | _ => fallback

@[reducible] def lookup_4_5_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 50820
  | 4 => 9049
  | 5 => 828
  | _ => fallback

@[reducible] def lookup_4_5_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 34646
  | 3 => 2237
  | _ => fallback

@[reducible] def lookup_4_5_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 20801
  | _ => fallback

@[reducible] def lookup_4_5_3_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51165
  | 5 => 19352
  | _ => fallback

@[reducible] def lookup_4_5_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34637
  | 4 => 6357
  | _ => fallback

@[reducible] def lookup_4_5_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 51879
  | 2 => 15352
  | 3 => 1018
  | _ => fallback

@[reducible] def lookup_4_5_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 9190
  | _ => fallback

@[reducible] def lookup_4_5_3_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 20792
  | _ => fallback

@[reducible] def lookup_4_5_3_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 39746
  | 2 => 9197
  | _ => fallback

@[reducible] def lookup_4_5_4_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 37152
  | _ => fallback

@[reducible] def lookup_4_5_4_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 20793
  | _ => fallback

@[reducible] def lookup_4_5_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 52462
  | 7 => 21348
  | _ => fallback

@[reducible] def lookup_4_5_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 34638
  | 6 => 6358
  | _ => fallback

@[reducible] def lookup_4_5_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 22632
  | _ => fallback

@[reducible] def lookup_4_5_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56194
  | 6 => 34645
  | 7 => 9187
  | _ => fallback

@[reducible] def lookup_4_5_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51545
  | 5 => 10051
  | 6 => 1007
  | _ => fallback

@[reducible] def lookup_4_5_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36112
  | 4 => 2636
  | _ => fallback

@[reducible] def lookup_4_5_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 22267
  | _ => fallback

@[reducible] def lookup_4_5_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52460
  | 6 => 21140
  | _ => fallback

@[reducible] def lookup_4_5_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56336
  | 4 => 33627
  | 5 => 2227
  | _ => fallback

@[reducible] def lookup_4_5_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 53047
  | 3 => 11114
  | 4 => 450
  | _ => fallback

@[reducible] def lookup_4_5_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 38576
  | 2 => 7173
  | _ => fallback

@[reducible] def lookup_4_5_4_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37010
  | _ => fallback

@[reducible] def lookup_4_5_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53041
  | 4 => 14101
  | _ => fallback

@[reducible] def lookup_4_5_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 36118
  | 3 => 2624
  | _ => fallback

@[reducible] def lookup_4_5_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 22835
  | 2 => 1231
  | _ => fallback

@[reducible] def lookup_4_5_4_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38344
  | _ => fallback

@[reducible] def lookup_4_5_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 22620
  | _ => fallback

@[reducible] def lookup_4_5_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 10206
  | _ => fallback

@[reducible] def lookup_4_5_5_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 38575
  | _ => fallback

@[reducible] def lookup_4_5_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51898
  | 6 => 22839
  | _ => fallback

@[reducible] def lookup_4_5_5_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 39835
  | 5 => 9201
  | _ => fallback

@[reducible] def lookup_4_5_5_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 51865
  | 7 => 20800
  | _ => fallback

@[reducible] def lookup_4_5_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36111
  | 6 => 7172
  | _ => fallback

@[reducible] def lookup_4_5_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52517
  | 4 => 16668
  | 5 => 1245
  | _ => fallback

@[reducible] def lookup_4_5_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 10210
  | _ => fallback

@[reducible] def lookup_4_5_5_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 38437
  | _ => fallback

@[reducible] def lookup_4_5_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53573
  | 5 => 15367
  | _ => fallback

@[reducible] def lookup_4_5_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37551
  | 4 => 3072
  | _ => fallback

@[reducible] def lookup_4_5_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 24344
  | 3 => 1492
  | _ => fallback

@[reducible] def lookup_4_5_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41652
  | 5 => 8320
  | _ => fallback

@[reducible] def lookup_4_5_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 52504
  | 3 => 16675
  | 4 => 1252
  | _ => fallback

@[reducible] def lookup_4_5_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 39956
  | 2 => 8051
  | _ => fallback

@[reducible] def lookup_4_5_5_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 39822
  | 3 => 9234
  | _ => fallback

@[reducible] def lookup_4_5_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 22273
  | _ => fallback

@[reducible] def lookup_4_5_6_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 22266
  | _ => fallback

@[reducible] def lookup_4_5_6_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41086
  | 5 => 10218
  | _ => fallback

@[reducible] def lookup_4_5_6_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39732
  | _ => fallback

@[reducible] def lookup_4_5_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24127
  | _ => fallback

@[reducible] def lookup_4_5_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 11288
  | _ => fallback

@[reducible] def lookup_4_5_6_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41073
  | 4 => 10253
  | _ => fallback

@[reducible] def lookup_4_5_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 23766
  | _ => fallback

@[reducible] def lookup_4_6_1_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 38445
  | _ => fallback

@[reducible] def lookup_4_6_1_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 26072
  | _ => fallback

@[reducible] def lookup_4_6_1_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51195
  | 6 => 19389
  | _ => fallback

@[reducible] def lookup_4_6_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41635
  | 5 => 8303
  | _ => fallback

@[reducible] def lookup_4_6_1_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27593
  | _ => fallback

@[reducible] def lookup_4_6_1_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38583
  | _ => fallback

@[reducible] def lookup_4_6_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51892
  | 4 => 22843
  | _ => fallback

@[reducible] def lookup_4_6_1_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 39829
  | 3 => 9205
  | _ => fallback

@[reducible] def lookup_4_6_1_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39963
  | _ => fallback

@[reducible] def lookup_4_6_1_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 20835
  | _ => fallback

@[reducible] def lookup_4_6_2_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 51873
  | 7 => 20808
  | _ => fallback

@[reducible] def lookup_4_6_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42894
  | 6 => 9259
  | _ => fallback

@[reducible] def lookup_4_6_2_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29126
  | _ => fallback

@[reducible] def lookup_4_6_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 14070
  | _ => fallback

@[reducible] def lookup_4_6_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53577
  | 5 => 15364
  | _ => fallback

@[reducible] def lookup_4_6_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44102
  | 4 => 683
  | _ => fallback

@[reducible] def lookup_4_6_2_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51886
  | 6 => 20829
  | _ => fallback

@[reducible] def lookup_4_6_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36120
  | 5 => 7181
  | _ => fallback

@[reducible] def lookup_4_6_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 52511
  | 3 => 16672
  | 4 => 1249
  | _ => fallback

@[reducible] def lookup_4_6_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 10280
  | _ => fallback

@[reducible] def lookup_4_6_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52523
  | 4 => 24351
  | _ => fallback

@[reducible] def lookup_4_6_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 15338
  | 3 => 8059
  | _ => fallback

@[reducible] def lookup_4_6_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 22280
  | _ => fallback

@[reducible] def lookup_4_6_2_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 22300
  | _ => fallback

@[reducible] def lookup_4_6_3_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 39957
  | _ => fallback

@[reducible] def lookup_4_6_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52529
  | 6 => 24348
  | _ => fallback

@[reducible] def lookup_4_6_3_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41167
  | 5 => 10222
  | _ => fallback

@[reducible] def lookup_4_6_3_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 52505
  | 7 => 22274
  | _ => fallback

@[reducible] def lookup_4_6_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37552
  | 6 => 8052
  | _ => fallback

@[reducible] def lookup_4_6_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53091
  | 4 => 18031
  | 5 => 1507
  | _ => fallback

@[reducible] def lookup_4_6_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 11292
  | _ => fallback

@[reducible] def lookup_4_6_3_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 39823
  | _ => fallback

@[reducible] def lookup_4_6_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54047
  | 5 => 16679
  | _ => fallback

@[reducible] def lookup_4_6_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38954
  | 4 => 3575
  | _ => fallback

@[reducible] def lookup_4_6_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 25871
  | 3 => 1793
  | _ => fallback

@[reducible] def lookup_4_6_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42897
  | 5 => 9262
  | _ => fallback

@[reducible] def lookup_4_6_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 53085
  | 3 => 18034
  | 4 => 1510
  | _ => fallback

@[reducible] def lookup_4_6_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 41290
  | 2 => 8991
  | _ => fallback

@[reducible] def lookup_4_6_3_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 41161
  | 3 => 10225
  | _ => fallback

@[reducible] def lookup_4_6_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 23773
  | _ => fallback

@[reducible] def lookup_4_6_4_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 41296
  | _ => fallback

@[reducible] def lookup_4_6_4_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 22306
  | _ => fallback

@[reducible] def lookup_4_6_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53103
  | 6 => 25874
  | _ => fallback

@[reducible] def lookup_4_6_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 16652
  | 5 => 8997
  | _ => fallback

@[reducible] def lookup_4_6_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 23779
  | _ => fallback

@[reducible] def lookup_4_6_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44105
  | 6 => 10283
  | _ => fallback

@[reducible] def lookup_4_6_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53609
  | 4 => 19436
  | 5 => 1808
  | _ => fallback

@[reducible] def lookup_4_6_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 42577
  | 3 => 9991
  | _ => fallback

@[reducible] def lookup_4_6_4_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 27605
  | _ => fallback

@[reducible] def lookup_4_6_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45253
  | 4 => 846
  | _ => fallback

@[reducible] def lookup_4_6_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 27409
  | 3 => 2135
  | _ => fallback

@[reducible] def lookup_4_6_4_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 29129
  | _ => fallback

@[reducible] def lookup_4_6_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 11365
  | _ => fallback

@[reducible] def lookup_4_6_5_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 23798
  | _ => fallback

@[reducible] def lookup_4_6_5_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42455
  | 5 => 11303
  | _ => fallback

@[reducible] def lookup_4_6_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25289
  | _ => fallback

@[reducible] def lookup_4_6_5_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30658
  | _ => fallback

@[reducible] def lookup_4_6_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 12437
  | _ => fallback

@[reducible] def lookup_4_7_1_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39740
  | _ => fallback

@[reducible] def lookup_4_7_1_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30655
  | _ => fallback

@[reducible] def lookup_4_7_1_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 22294
  | _ => fallback

@[reducible] def lookup_4_7_1_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41080
  | 4 => 10250
  | _ => fallback

@[reducible] def lookup_4_7_1_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 23792
  | _ => fallback

@[reducible] def lookup_4_7_2_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 23767
  | _ => fallback

@[reducible] def lookup_4_7_2_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42375
  | 5 => 11300
  | _ => fallback

@[reducible] def lookup_4_7_2_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41074
  | _ => fallback

@[reducible] def lookup_4_7_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 25651
  | _ => fallback

@[reducible] def lookup_4_7_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 12434
  | _ => fallback

@[reducible] def lookup_4_7_2_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42369
  | 4 => 11333
  | _ => fallback

@[reducible] def lookup_4_7_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 25283
  | _ => fallback

@[reducible] def lookup_4_7_3_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 25307
  | _ => fallback

@[reducible] def lookup_4_7_3_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43612
  | 5 => 12445
  | _ => fallback

@[reducible] def lookup_4_7_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 26814
  | _ => fallback

@[reducible] def lookup_4_7_3_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32175
  | _ => fallback

@[reducible] def lookup_4_7_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 13633
  | _ => fallback

@[reducible] def lookup_5_1_5_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34122
  | _ => fallback

@[reducible] def lookup_5_1_6_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 35540
  | _ => fallback

@[reducible] def lookup_5_1_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 50399
  | 5 => 17925
  | _ => fallback

@[reducible] def lookup_5_1_6_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36909
  | _ => fallback

@[reducible] def lookup_5_1_6_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35590
  | _ => fallback

@[reducible] def lookup_5_1_6_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 19324
  | _ => fallback

@[reducible] def lookup_5_1_7_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36982
  | _ => fallback

@[reducible] def lookup_5_1_7_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20757
  | _ => fallback

@[reducible] def lookup_5_1_7_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38316
  | _ => fallback

@[reducible] def lookup_5_2_3_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35611
  | _ => fallback

@[reducible] def lookup_5_2_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 49641
  | _ => fallback

@[reducible] def lookup_5_2_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37624
  | _ => fallback

@[reducible] def lookup_5_2_4_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23071
  | _ => fallback

@[reducible] def lookup_5_2_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 35722
  | _ => fallback

@[reducible] def lookup_5_2_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51102
  | 5 => 18401
  | _ => fallback

@[reducible] def lookup_5_2_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39000
  | 4 => 6598
  | _ => fallback

@[reducible] def lookup_5_2_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37664
  | _ => fallback

@[reducible] def lookup_5_2_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 50463
  | 3 => 19830
  | _ => fallback

@[reducible] def lookup_5_2_4_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 37180
  | _ => fallback

@[reducible] def lookup_5_2_5_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 37073
  | _ => fallback

@[reducible] def lookup_5_2_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 37095
  | _ => fallback

@[reducible] def lookup_5_2_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51805
  | 6 => 19743
  | _ => fallback

@[reducible] def lookup_5_2_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40344
  | 5 => 7422
  | _ => fallback

@[reducible] def lookup_5_2_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 50457
  | _ => fallback

@[reducible] def lookup_5_2_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55824
  | 5 => 31619
  | 6 => 7321
  | _ => fallback

@[reducible] def lookup_5_2_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52446
  | 4 => 12890
  | _ => fallback

@[reducible] def lookup_5_2_5_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 38499
  | 3 => 8281
  | _ => fallback

@[reducible] def lookup_5_2_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51794
  | 5 => 19817
  | _ => fallback

@[reducible] def lookup_5_2_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33126
  | 4 => 5600
  | _ => fallback

@[reducible] def lookup_5_2_5_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 21203
  | _ => fallback

@[reducible] def lookup_5_2_5_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37072
  | _ => fallback

@[reducible] def lookup_5_2_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 51214
  | 3 => 21280
  | _ => fallback

@[reducible] def lookup_5_2_5_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 38519
  | 2 => 8215
  | _ => fallback

@[reducible] def lookup_5_2_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 39070
  | _ => fallback

@[reducible] def lookup_5_2_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51220
  | 5 => 21294
  | _ => fallback

@[reducible] def lookup_5_2_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52434
  | 6 => 21190
  | _ => fallback

@[reducible] def lookup_5_2_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34615
  | 5 => 6337
  | _ => fallback

@[reducible] def lookup_5_2_6_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 22689
  | _ => fallback

@[reducible] def lookup_5_2_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39029
  | _ => fallback

@[reducible] def lookup_5_2_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53017
  | 4 => 14105
  | _ => fallback

@[reducible] def lookup_5_2_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 40426
  | 3 => 7145
  | _ => fallback

@[reducible] def lookup_5_2_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40357
  | 4 => 7435
  | _ => fallback

@[reducible] def lookup_5_2_6_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 22675
  | _ => fallback

@[reducible] def lookup_5_2_7_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38602
  | _ => fallback

@[reducible] def lookup_5_2_7_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 38498
  | _ => fallback

@[reducible] def lookup_5_2_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51911
  | 5 => 22771
  | _ => fallback

@[reducible] def lookup_5_2_7_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39902
  | 4 => 9167
  | _ => fallback

@[reducible] def lookup_5_2_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41656
  | 5 => 8324
  | _ => fallback

@[reducible] def lookup_5_2_7_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24186
  | _ => fallback

@[reducible] def lookup_5_2_7_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24576
  | _ => fallback

@[reducible] def lookup_5_2_7_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 39882
  | 3 => 9238
  | _ => fallback

@[reducible] def lookup_5_3_2_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37003
  | _ => fallback

@[reducible] def lookup_5_3_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51158
  | 5 => 19331
  | _ => fallback

@[reducible] def lookup_5_3_2_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38337
  | _ => fallback

@[reducible] def lookup_5_3_2_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37051
  | _ => fallback

@[reducible] def lookup_5_3_2_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 20771
  | _ => fallback

@[reducible] def lookup_5_3_3_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 38430
  | _ => fallback

@[reducible] def lookup_5_3_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 38452
  | _ => fallback

@[reducible] def lookup_5_3_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52452
  | 6 => 21148
  | _ => fallback

@[reducible] def lookup_5_3_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41653
  | 5 => 8321
  | _ => fallback

@[reducible] def lookup_5_3_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 51202
  | _ => fallback

@[reducible] def lookup_5_3_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56023
  | 5 => 33133
  | 6 => 8212
  | _ => fallback

@[reducible] def lookup_5_3_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53034
  | 4 => 14102
  | _ => fallback

@[reducible] def lookup_5_3_3_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 39816
  | 3 => 9235
  | _ => fallback

@[reducible] def lookup_5_3_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52442
  | 5 => 21271
  | _ => fallback

@[reducible] def lookup_5_3_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34622
  | 4 => 6350
  | _ => fallback

@[reducible] def lookup_5_3_3_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 22630
  | _ => fallback

@[reducible] def lookup_5_3_3_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 38476
  | _ => fallback

@[reducible] def lookup_5_3_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 51899
  | 3 => 22760
  | _ => fallback

@[reducible] def lookup_5_3_3_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 39836
  | 2 => 9163
  | _ => fallback

@[reducible] def lookup_5_3_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 51858
  | 7 => 20779
  | _ => fallback

@[reducible] def lookup_5_3_4_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39725
  | _ => fallback

@[reducible] def lookup_5_3_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 51880
  | _ => fallback

@[reducible] def lookup_5_3_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56191
  | 6 => 34630
  | 7 => 9154
  | _ => fallback

@[reducible] def lookup_5_3_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53567
  | 5 => 15368
  | _ => fallback

@[reducible] def lookup_5_3_4_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41067
  | 4 => 10254
  | _ => fallback

@[reducible] def lookup_5_3_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 39747
  | _ => fallback

@[reducible] def lookup_5_3_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 50821
  | 6 => 15349
  | _ => fallback

@[reducible] def lookup_5_3_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56334
  | 4 => 33628
  | 5 => 2235
  | _ => fallback

@[reducible] def lookup_5_3_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 52498
  | 3 => 16676
  | 4 => 1253
  | _ => fallback

@[reducible] def lookup_5_3_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56189
  | 5 => 34629
  | 6 => 9160
  | _ => fallback

@[reducible] def lookup_5_3_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51546
  | 4 => 10049
  | 5 => 1015
  | _ => fallback

@[reducible] def lookup_5_3_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 36104
  | 3 => 2634
  | _ => fallback

@[reducible] def lookup_5_3_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 22253
  | _ => fallback

@[reducible] def lookup_5_3_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51857
  | 5 => 20778
  | _ => fallback

@[reducible] def lookup_5_3_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 36095
  | 4 => 7164
  | _ => fallback

@[reducible] def lookup_5_3_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 52518
  | 2 => 16664
  | 3 => 1241
  | _ => fallback

@[reducible] def lookup_5_3_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 10170
  | _ => fallback

@[reducible] def lookup_5_3_4_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 22244
  | _ => fallback

@[reducible] def lookup_5_3_4_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 41087
  | 2 => 10177
  | _ => fallback

@[reducible] def lookup_5_3_5_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 38477
  | _ => fallback

@[reducible] def lookup_5_3_5_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 22245
  | _ => fallback

@[reducible] def lookup_5_3_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 53031
  | 7 => 22751
  | _ => fallback

@[reducible] def lookup_5_3_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 36096
  | 6 => 7165
  | _ => fallback

@[reducible] def lookup_5_3_5_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24138
  | _ => fallback

@[reducible] def lookup_5_3_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56332
  | 6 => 36103
  | 7 => 10167
  | _ => fallback

@[reducible] def lookup_5_3_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52212
  | 5 => 11112
  | 6 => 1228
  | _ => fallback

@[reducible] def lookup_5_3_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 37539
  | 4 => 3083
  | _ => fallback

@[reducible] def lookup_5_3_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 23746
  | _ => fallback

@[reducible] def lookup_5_3_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53039
  | 6 => 22617
  | _ => fallback

@[reducible] def lookup_5_3_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56451
  | 4 => 35112
  | 5 => 2621
  | _ => fallback

@[reducible] def lookup_5_3_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 53564
  | 3 => 12239
  | 4 => 571
  | _ => fallback

@[reducible] def lookup_5_3_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 39862
  | 2 => 8045
  | _ => fallback

@[reducible] def lookup_5_3_5_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38429
  | _ => fallback

@[reducible] def lookup_5_3_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53566
  | 4 => 15371
  | _ => fallback

@[reducible] def lookup_5_3_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 37545
  | 3 => 3069
  | _ => fallback

@[reducible] def lookup_5_3_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 24262
  | 2 => 1488
  | _ => fallback

@[reducible] def lookup_5_3_5_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39724
  | _ => fallback

@[reducible] def lookup_5_3_5_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 24124
  | _ => fallback

@[reducible] def lookup_5_3_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 11244
  | _ => fallback

@[reducible] def lookup_5_3_6_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 39861
  | _ => fallback

@[reducible] def lookup_5_3_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52536
  | 6 => 24273
  | _ => fallback

@[reducible] def lookup_5_3_6_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41174
  | 5 => 10181
  | _ => fallback

@[reducible] def lookup_5_3_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 52497
  | 7 => 22252
  | _ => fallback

@[reducible] def lookup_5_3_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37538
  | 6 => 8044
  | _ => fallback

@[reducible] def lookup_5_3_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53098
  | 4 => 18027
  | 5 => 1503
  | _ => fallback

@[reducible] def lookup_5_3_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 11248
  | _ => fallback

@[reducible] def lookup_5_3_6_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 39815
  | _ => fallback

@[reducible] def lookup_5_3_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54044
  | 5 => 16683
  | _ => fallback

@[reducible] def lookup_5_3_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38943
  | 4 => 3572
  | _ => fallback

@[reducible] def lookup_5_3_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 25791
  | 3 => 1789
  | _ => fallback

@[reducible] def lookup_5_3_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42917
  | 5 => 9282
  | _ => fallback

@[reducible] def lookup_5_3_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 53078
  | 3 => 18038
  | 4 => 1514
  | _ => fallback

@[reducible] def lookup_5_3_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 41199
  | 2 => 8984
  | _ => fallback

@[reducible] def lookup_5_3_6_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 41154
  | 3 => 10257
  | _ => fallback

@[reducible] def lookup_5_3_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 23752
  | _ => fallback

@[reducible] def lookup_5_3_7_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 23745
  | _ => fallback

@[reducible] def lookup_5_3_7_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42382
  | 5 => 11256
  | _ => fallback

@[reducible] def lookup_5_3_7_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41066
  | _ => fallback

@[reducible] def lookup_5_3_7_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 25648
  | _ => fallback

@[reducible] def lookup_5_3_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 12388
  | _ => fallback

@[reducible] def lookup_5_3_7_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42362
  | 4 => 11337
  | _ => fallback

@[reducible] def lookup_5_3_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 25263
  | _ => fallback

@[reducible] def lookup_5_4_1_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38408
  | _ => fallback

@[reducible] def lookup_5_4_1_6_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 22230
  | _ => fallback

@[reducible] def lookup_5_4_1_7_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39703
  | _ => fallback

@[reducible] def lookup_5_4_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 40428
  | _ => fallback

@[reducible] def lookup_5_4_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 51917
  | 5 => 22785
  | _ => fallback

@[reducible] def lookup_5_4_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53024
  | 6 => 22666
  | _ => fallback

@[reducible] def lookup_5_4_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36088
  | 5 => 7152
  | _ => fallback

@[reducible] def lookup_5_4_2_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 24200
  | _ => fallback

@[reducible] def lookup_5_4_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40389
  | _ => fallback

@[reducible] def lookup_5_4_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53551
  | 4 => 15376
  | _ => fallback

@[reducible] def lookup_5_4_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 41741
  | 3 => 8023
  | _ => fallback

@[reducible] def lookup_5_4_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41672
  | 4 => 8340
  | _ => fallback

@[reducible] def lookup_5_4_2_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 24175
  | _ => fallback

@[reducible] def lookup_5_4_3_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 39794
  | _ => fallback

@[reducible] def lookup_5_4_3_2_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 23731
  | _ => fallback

@[reducible] def lookup_5_4_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 53559
  | 7 => 24159
  | _ => fallback

@[reducible] def lookup_5_4_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37531
  | 6 => 8032
  | _ => fallback

@[reducible] def lookup_5_4_3_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 25662
  | _ => fallback

@[reducible] def lookup_5_4_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 56452
  | 6 => 37546
  | 7 => 11241
  | _ => fallback

@[reducible] def lookup_5_4_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52818
  | 5 => 12238
  | 6 => 1479
  | _ => fallback

@[reducible] def lookup_5_4_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38937
  | 4 => 3586
  | _ => fallback

@[reducible] def lookup_5_4_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 25250
  | _ => fallback

@[reducible] def lookup_5_4_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53558
  | 6 => 24115
  | _ => fallback

@[reducible] def lookup_5_4_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 56549
  | 4 => 36575
  | 5 => 3060
  | _ => fallback

@[reducible] def lookup_5_4_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 54039
  | 3 => 13422
  | 4 => 715
  | _ => fallback

@[reducible] def lookup_5_4_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 41134
  | 2 => 8973
  | _ => fallback

@[reducible] def lookup_5_4_3_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39793
  | _ => fallback

@[reducible] def lookup_5_4_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54030
  | 4 => 16688
  | _ => fallback

@[reducible] def lookup_5_4_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 38950
  | 3 => 3561
  | _ => fallback

@[reducible] def lookup_5_4_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 25684
  | 2 => 1778
  | _ => fallback

@[reducible] def lookup_5_4_3_7_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41044
  | _ => fallback

@[reducible] def lookup_5_4_3_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 25637
  | _ => fallback

@[reducible] def lookup_5_4_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 12384
  | _ => fallback

@[reducible] def lookup_5_4_4_1_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 41045
  | _ => fallback

@[reducible] def lookup_5_4_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 41705
  | _ => fallback

@[reducible] def lookup_5_4_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54031
  | 6 => 16693
  | _ => fallback

@[reducible] def lookup_5_4_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43007
  | 5 => 8963
  | _ => fallback

@[reducible] def lookup_5_4_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 54038
  | 7 => 25621
  | _ => fallback

@[reducible] def lookup_5_4_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 56627
  | 5 => 38002
  | 6 => 3545
  | _ => fallback

@[reducible] def lookup_5_4_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54459
  | 4 => 14662
  | 5 => 885
  | _ => fallback

@[reducible] def lookup_5_4_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 42342
  | 3 => 9965
  | _ => fallback

@[reducible] def lookup_5_4_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 41743
  | _ => fallback

@[reducible] def lookup_5_4_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53369
  | 5 => 13420
  | 6 => 1762
  | _ => fallback

@[reducible] def lookup_5_4_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39391
  | 4 => 1378
  | _ => fallback

@[reducible] def lookup_5_4_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 18058
  | 3 => 1085
  | _ => fallback

@[reducible] def lookup_5_4_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37530
  | 5 => 8031
  | _ => fallback

@[reducible] def lookup_5_4_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 54465
  | 3 => 14660
  | 4 => 883
  | _ => fallback

@[reducible] def lookup_5_4_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 42972
  | 2 => 4100
  | _ => fallback

@[reducible] def lookup_5_4_4_6_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23730
  | _ => fallback

@[reducible] def lookup_5_4_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 43006
  | 3 => 8962
  | _ => fallback

@[reducible] def lookup_5_4_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 27158
  | 2 => 2101
  | _ => fallback

@[reducible] def lookup_5_4_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 42939
  | 7 => 9304
  | _ => fallback

@[reducible] def lookup_5_4_5_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 25703
  | _ => fallback

@[reducible] def lookup_5_4_5_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 41133
  | _ => fallback

@[reducible] def lookup_5_4_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54458
  | 6 => 18053
  | _ => fallback

@[reducible] def lookup_5_4_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 40308
  | 5 => 4119
  | _ => fallback

@[reducible] def lookup_5_4_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27224
  | 4 => 2120
  | _ => fallback

@[reducible] def lookup_5_4_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38936
  | 6 => 8972
  | _ => fallback

@[reducible] def lookup_5_4_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54835
  | 4 => 15949
  | 5 => 1082
  | _ => fallback

@[reducible] def lookup_5_4_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 44153
  | 3 => 4709
  | _ => fallback

@[reducible] def lookup_5_4_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52554
  | 5 => 24297
  | _ => fallback

@[reducible] def lookup_5_4_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40296
  | 4 => 4143
  | _ => fallback

@[reducible] def lookup_5_4_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 19460
  | 3 => 1315
  | _ => fallback

@[reducible] def lookup_5_4_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 10331
  | _ => fallback

@[reducible] def lookup_5_4_5_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25727
  | _ => fallback

@[reducible] def lookup_5_4_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 42428
  | 2 => 9974
  | _ => fallback

@[reducible] def lookup_5_4_6_1_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 42341
  | _ => fallback

@[reducible] def lookup_5_4_6_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 27177
  | _ => fallback

@[reducible] def lookup_5_4_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 13582
  | _ => fallback

@[reducible] def lookup_5_4_6_2_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 25249
  | _ => fallback

@[reducible] def lookup_5_4_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44220
  | 5 => 9964
  | _ => fallback

@[reducible] def lookup_5_4_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28700
  | 4 => 2485
  | _ => fallback

@[reducible] def lookup_5_4_6_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 27201
  | _ => fallback

@[reducible] def lookup_5_4_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 43585
  | 3 => 11026
  | _ => fallback

@[reducible] def lookup_5_4_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 26782
  | _ => fallback

@[reducible] def lookup_5_5_1_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39982
  | _ => fallback

@[reducible] def lookup_5_5_1_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 39883
  | _ => fallback

@[reducible] def lookup_5_5_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52548
  | 5 => 24285
  | _ => fallback

@[reducible] def lookup_5_5_1_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41239
  | 4 => 10185
  | _ => fallback

@[reducible] def lookup_5_5_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42922
  | 5 => 9287
  | _ => fallback

@[reducible] def lookup_5_5_1_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25715
  | _ => fallback

@[reducible] def lookup_5_5_1_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26100
  | _ => fallback

@[reducible] def lookup_5_5_1_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 41220
  | 3 => 10262
  | _ => fallback

@[reducible] def lookup_5_5_2_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 41200
  | _ => fallback

@[reducible] def lookup_5_5_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53116
  | 6 => 25803
  | _ => fallback

@[reducible] def lookup_5_5_2_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42468
  | 5 => 11260
  | _ => fallback

@[reducible] def lookup_5_5_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 53079
  | 7 => 23753
  | _ => fallback

@[reducible] def lookup_5_5_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38944
  | 6 => 8985
  | _ => fallback

@[reducible] def lookup_5_5_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53622
  | 4 => 19433
  | 5 => 1805
  | _ => fallback

@[reducible] def lookup_5_5_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 12392
  | _ => fallback

@[reducible] def lookup_5_5_2_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 41155
  | _ => fallback

@[reducible] def lookup_5_5_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54467
  | 5 => 18048
  | _ => fallback

@[reducible] def lookup_5_5_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40303
  | 4 => 4131
  | _ => fallback

@[reducible] def lookup_5_5_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 27333
  | 3 => 2132
  | _ => fallback

@[reducible] def lookup_5_5_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44131
  | 5 => 10309
  | _ => fallback

@[reducible] def lookup_5_5_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 53603
  | 3 => 19445
  | 4 => 1817
  | _ => fallback

@[reducible] def lookup_5_5_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 42492
  | 2 => 9985
  | _ => fallback

@[reducible] def lookup_5_5_2_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 42449
  | 3 => 11342
  | _ => fallback

@[reducible] def lookup_5_5_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 25270
  | _ => fallback

@[reducible] def lookup_5_5_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 44136
  | 7 => 10314
  | _ => fallback

@[reducible] def lookup_5_5_3_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 27246
  | _ => fallback

@[reducible] def lookup_5_5_3_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 42429
  | _ => fallback

@[reducible] def lookup_5_5_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54836
  | 6 => 19455
  | _ => fallback

@[reducible] def lookup_5_5_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41616
  | 5 => 4731
  | _ => fallback

@[reducible] def lookup_5_5_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28771
  | 4 => 2507
  | _ => fallback

@[reducible] def lookup_5_5_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40297
  | 6 => 9975
  | _ => fallback

@[reducible] def lookup_5_5_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55168
  | 4 => 17286
  | 5 => 1317
  | _ => fallback

@[reducible] def lookup_5_5_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 45290
  | 3 => 5378
  | _ => fallback

@[reducible] def lookup_5_5_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53128
  | 5 => 25814
  | _ => fallback

@[reducible] def lookup_5_5_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41610
  | 4 => 4742
  | _ => fallback

@[reducible] def lookup_5_5_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 20901
  | 3 => 1587
  | _ => fallback

@[reducible] def lookup_5_5_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 11402
  | _ => fallback

@[reducible] def lookup_5_5_3_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27257
  | _ => fallback

@[reducible] def lookup_5_5_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 43670
  | 2 => 11037
  | _ => fallback

@[reducible] def lookup_5_5_4_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 27636
  | _ => fallback

@[reducible] def lookup_5_5_4_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42511
  | 6 => 11347
  | _ => fallback

@[reducible] def lookup_5_5_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 45285
  | 7 => 11397
  | _ => fallback

@[reducible] def lookup_5_5_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54073
  | 5 => 20890
  | 6 => 2161
  | _ => fallback

@[reducible] def lookup_5_5_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43730
  | 4 => 11046
  | _ => fallback

@[reducible] def lookup_5_5_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53640
  | 6 => 27344
  | _ => fallback

@[reducible] def lookup_5_5_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42877
  | 5 => 5400
  | _ => fallback

@[reducible] def lookup_5_5_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 22361
  | 4 => 1896
  | _ => fallback

@[reducible] def lookup_5_5_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 12496
  | _ => fallback

@[reducible] def lookup_5_5_4_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41315
  | _ => fallback

@[reducible] def lookup_5_5_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54092
  | 4 => 20876
  | 5 => 2147
  | _ => fallback

@[reducible] def lookup_5_5_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 46379
  | 3 => 6107
  | _ => fallback

@[reducible] def lookup_5_5_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 29176
  | 2 => 2550
  | _ => fallback

@[reducible] def lookup_5_5_4_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42530
  | 4 => 11263
  | _ => fallback

@[reducible] def lookup_5_5_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 28880
  | 3 => 2518
  | _ => fallback

@[reducible] def lookup_5_5_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 12548
  | _ => fallback

@[reducible] def lookup_5_5_5_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43689
  | 6 => 12491
  | _ => fallback

@[reducible] def lookup_5_5_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26802
  | _ => fallback

@[reducible] def lookup_5_5_5_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 28793
  | _ => fallback

@[reducible] def lookup_5_5_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44856
  | 4 => 12163
  | _ => fallback

@[reducible] def lookup_5_5_5_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43708
  | 5 => 12403
  | _ => fallback

@[reducible] def lookup_5_5_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30316
  | 4 => 2941
  | _ => fallback

@[reducible] def lookup_5_5_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 13695
  | _ => fallback

@[reducible] def lookup_5_5_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 13589
  | _ => fallback

@[reducible] def lookup_5_6_1_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 25264
  | _ => fallback

@[reducible] def lookup_5_6_1_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43625
  | 5 => 12400
  | _ => fallback

@[reducible] def lookup_5_6_1_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42363
  | _ => fallback

@[reducible] def lookup_5_6_1_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 27189
  | _ => fallback

@[reducible] def lookup_5_6_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 13586
  | _ => fallback

@[reducible] def lookup_5_6_1_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43606
  | 4 => 12486
  | _ => fallback

@[reducible] def lookup_5_6_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 26796
  | _ => fallback

@[reducible] def lookup_5_6_2_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 43586
  | _ => fallback

@[reducible] def lookup_5_6_2_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 28722
  | _ => fallback

@[reducible] def lookup_5_6_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 14836
  | _ => fallback

@[reducible] def lookup_5_6_2_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 26783
  | _ => fallback

@[reducible] def lookup_5_6_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45373
  | 5 => 11027
  | _ => fallback

@[reducible] def lookup_5_6_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30246
  | 4 => 2919
  | _ => fallback

@[reducible] def lookup_5_6_2_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28733
  | _ => fallback

@[reducible] def lookup_5_6_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 44775
  | 3 => 12151
  | _ => fallback

@[reducible] def lookup_5_6_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 28324
  | _ => fallback

@[reducible] def lookup_5_6_3_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44794
  | 6 => 13690
  | _ => fallback

@[reducible] def lookup_5_6_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28336
  | _ => fallback

@[reducible] def lookup_5_6_3_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 30268
  | _ => fallback

@[reducible] def lookup_5_6_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45903
  | 4 => 13336
  | _ => fallback

@[reducible] def lookup_5_6_3_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44813
  | 5 => 13597
  | _ => fallback

@[reducible] def lookup_5_6_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31776
  | 4 => 3405
  | _ => fallback

@[reducible] def lookup_5_6_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 14951
  | _ => fallback

@[reducible] def lookup_5_6_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 14839
  | _ => fallback

@[reducible] def lookup_5_6_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29868
  | _ => fallback

@[reducible] def lookup_5_6_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 16136
  | _ => fallback

@[reducible] def lookup_6_1_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 37174
  | _ => fallback

@[reducible] def lookup_6_1_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 24563
  | _ => fallback

@[reducible] def lookup_6_1_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 38596
  | _ => fallback

@[reducible] def lookup_6_1_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 38513
  | _ => fallback

@[reducible] def lookup_6_1_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 26076
  | _ => fallback

@[reducible] def lookup_6_1_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51208
  | 6 => 19396
  | _ => fallback

@[reducible] def lookup_6_1_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 41639
  | 5 => 8307
  | _ => fallback

@[reducible] def lookup_6_1_5_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27597
  | _ => fallback

@[reducible] def lookup_6_1_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38590
  | _ => fallback

@[reducible] def lookup_6_1_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 51905
  | 4 => 22845
  | _ => fallback

@[reducible] def lookup_6_1_5_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 39896
  | 3 => 9209
  | _ => fallback

@[reducible] def lookup_6_1_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 39970
  | _ => fallback

@[reducible] def lookup_6_1_5_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 20842
  | _ => fallback

@[reducible] def lookup_6_1_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39976
  | _ => fallback

@[reducible] def lookup_6_1_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 39890
  | _ => fallback

@[reducible] def lookup_6_1_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 52542
  | 5 => 24287
  | _ => fallback

@[reducible] def lookup_6_1_6_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41233
  | 4 => 10189
  | _ => fallback

@[reducible] def lookup_6_1_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42901
  | 5 => 9266
  | _ => fallback

@[reducible] def lookup_6_1_6_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25717
  | _ => fallback

@[reducible] def lookup_6_1_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 26084
  | _ => fallback

@[reducible] def lookup_6_1_6_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 41227
  | 3 => 10229
  | _ => fallback

@[reducible] def lookup_6_1_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41303
  | _ => fallback

@[reducible] def lookup_6_1_7_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 22313
  | _ => fallback

@[reducible] def lookup_6_1_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 27609
  | _ => fallback

@[reducible] def lookup_6_1_7_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42518
  | 4 => 11267
  | _ => fallback

@[reducible] def lookup_6_1_7_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 29133
  | _ => fallback

@[reducible] def lookup_6_2_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 39830
  | _ => fallback

@[reducible] def lookup_6_2_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 27606
  | _ => fallback

@[reducible] def lookup_6_2_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 51893
  | 6 => 20836
  | _ => fallback

@[reducible] def lookup_6_2_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42898
  | 5 => 9263
  | _ => fallback

@[reducible] def lookup_6_2_3_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 29130
  | _ => fallback

@[reducible] def lookup_6_2_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 39964
  | _ => fallback

@[reducible] def lookup_6_2_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 52530
  | 4 => 24352
  | _ => fallback

@[reducible] def lookup_6_2_3_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 41168
  | 3 => 10226
  | _ => fallback

@[reducible] def lookup_6_2_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41297
  | _ => fallback

@[reducible] def lookup_6_2_3_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 22307
  | _ => fallback

@[reducible] def lookup_6_2_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 52512
  | 7 => 22281
  | _ => fallback

@[reducible] def lookup_6_2_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44106
  | 6 => 10284
  | _ => fallback

@[reducible] def lookup_6_2_4_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30659
  | _ => fallback

@[reducible] def lookup_6_2_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 15339
  | _ => fallback

@[reducible] def lookup_6_2_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54050
  | 5 => 16680
  | _ => fallback

@[reducible] def lookup_6_2_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45254
  | 4 => 847
  | _ => fallback

@[reducible] def lookup_6_2_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 52524
  | 6 => 22301
  | _ => fallback

@[reducible] def lookup_6_2_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 37557
  | 5 => 8060
  | _ => fallback

@[reducible] def lookup_6_2_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 53092
  | 3 => 18035
  | 4 => 1511
  | _ => fallback

@[reducible] def lookup_6_2_4_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 11366
  | _ => fallback

@[reducible] def lookup_6_2_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53104
  | 4 => 25877
  | _ => fallback

@[reducible] def lookup_6_2_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 16653
  | 3 => 8998
  | _ => fallback

@[reducible] def lookup_6_2_4_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 23780
  | _ => fallback

@[reducible] def lookup_6_2_4_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 23799
  | _ => fallback

@[reducible] def lookup_6_2_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 41291
  | _ => fallback

@[reducible] def lookup_6_2_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53110
  | 6 => 25875
  | _ => fallback

@[reducible] def lookup_6_2_5_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42462
  | 5 => 11304
  | _ => fallback

@[reducible] def lookup_6_2_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 53086
  | 7 => 23774
  | _ => fallback

@[reducible] def lookup_6_2_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 38955
  | 6 => 8992
  | _ => fallback

@[reducible] def lookup_6_2_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 53616
  | 4 => 19437
  | 5 => 1809
  | _ => fallback

@[reducible] def lookup_6_2_5_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 12438
  | _ => fallback

@[reducible] def lookup_6_2_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 41162
  | _ => fallback

@[reducible] def lookup_6_2_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54470
  | 5 => 18043
  | _ => fallback

@[reducible] def lookup_6_2_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 40311
  | 4 => 4133
  | _ => fallback

@[reducible] def lookup_6_2_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 27410
  | 3 => 2136
  | _ => fallback

@[reducible] def lookup_6_2_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44109
  | 5 => 10287
  | _ => fallback

@[reducible] def lookup_6_2_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 53610
  | 3 => 19440
  | 4 => 1812
  | _ => fallback

@[reducible] def lookup_6_2_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 42578
  | 2 => 9992
  | _ => fallback

@[reducible] def lookup_6_2_5_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 42456
  | 3 => 11307
  | _ => fallback

@[reducible] def lookup_6_2_5_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 25290
  | _ => fallback

@[reducible] def lookup_6_2_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 42584
  | _ => fallback

@[reducible] def lookup_6_2_6_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 23805
  | _ => fallback

@[reducible] def lookup_6_2_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53628
  | 6 => 27413
  | _ => fallback

@[reducible] def lookup_6_2_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 18015
  | 5 => 9998
  | _ => fallback

@[reducible] def lookup_6_2_6_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25296
  | _ => fallback

@[reducible] def lookup_6_2_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45257
  | 6 => 11369
  | _ => fallback

@[reducible] def lookup_6_2_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54080
  | 4 => 20880
  | 5 => 2151
  | _ => fallback

@[reducible] def lookup_6_2_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 43811
  | 3 => 11053
  | _ => fallback

@[reducible] def lookup_6_2_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 29143
  | _ => fallback

@[reducible] def lookup_6_2_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46346
  | 4 => 1038
  | _ => fallback

@[reducible] def lookup_6_2_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 28955
  | 3 => 2522
  | _ => fallback

@[reducible] def lookup_6_2_6_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30662
  | _ => fallback

@[reducible] def lookup_6_2_6_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 12515
  | _ => fallback

@[reducible] def lookup_6_2_7_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 25314
  | _ => fallback

@[reducible] def lookup_6_2_7_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43696
  | 5 => 12449
  | _ => fallback

@[reducible] def lookup_6_2_7_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 26821
  | _ => fallback

@[reducible] def lookup_6_2_7_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32179
  | _ => fallback

@[reducible] def lookup_6_2_7_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 13637
  | _ => fallback

@[reducible] def lookup_6_3_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41309
  | _ => fallback

@[reducible] def lookup_6_3_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 41221
  | _ => fallback

@[reducible] def lookup_6_3_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53122
  | 5 => 25815
  | _ => fallback

@[reducible] def lookup_6_3_2_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42524
  | 4 => 11264
  | _ => fallback

@[reducible] def lookup_6_3_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44114
  | 5 => 10292
  | _ => fallback

@[reducible] def lookup_6_3_2_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 27258
  | _ => fallback

@[reducible] def lookup_6_3_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 27619
  | _ => fallback

@[reducible] def lookup_6_3_2_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 42512
  | 3 => 11312
  | _ => fallback

@[reducible] def lookup_6_3_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 42493
  | _ => fallback

@[reducible] def lookup_6_3_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 53634
  | 6 => 27345
  | _ => fallback

@[reducible] def lookup_6_3_3_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43702
  | 5 => 12404
  | _ => fallback

@[reducible] def lookup_6_3_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 53604
  | 7 => 25271
  | _ => fallback

@[reducible] def lookup_6_3_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 40304
  | 6 => 9986
  | _ => fallback

@[reducible] def lookup_6_3_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54086
  | 4 => 20877
  | 5 => 2148
  | _ => fallback

@[reducible] def lookup_6_3_3_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 13590
  | _ => fallback

@[reducible] def lookup_6_3_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 42450
  | _ => fallback

@[reducible] def lookup_6_3_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54841
  | 5 => 19450
  | _ => fallback

@[reducible] def lookup_6_3_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 41617
  | 4 => 4743
  | _ => fallback

@[reducible] def lookup_6_3_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 28881
  | 3 => 2519
  | _ => fallback

@[reducible] def lookup_6_3_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45262
  | 5 => 11374
  | _ => fallback

@[reducible] def lookup_6_3_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 54074
  | 3 => 20885
  | 4 => 2156
  | _ => fallback

@[reducible] def lookup_6_3_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 43731
  | 2 => 11047
  | _ => fallback

@[reducible] def lookup_6_3_3_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 43690
  | 3 => 12454
  | _ => fallback

@[reducible] def lookup_6_3_3_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 26803
  | _ => fallback

@[reducible] def lookup_6_3_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 45267
  | 7 => 11379
  | _ => fallback

@[reducible] def lookup_6_3_4_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 28794
  | _ => fallback

@[reducible] def lookup_6_3_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 43671
  | _ => fallback

@[reducible] def lookup_6_3_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 55169
  | 6 => 20896
  | _ => fallback

@[reducible] def lookup_6_3_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 42884
  | 5 => 5401
  | _ => fallback

@[reducible] def lookup_6_3_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30317
  | 4 => 2942
  | _ => fallback

@[reducible] def lookup_6_3_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41611
  | 6 => 11038
  | _ => fallback

@[reducible] def lookup_6_3_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 55458
  | 4 => 18667
  | 5 => 1590
  | _ => fallback

@[reducible] def lookup_6_3_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 46361
  | 3 => 6108
  | _ => fallback

@[reducible] def lookup_6_3_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 53645
  | 5 => 27355
  | _ => fallback

@[reducible] def lookup_6_3_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42878
  | 4 => 5411
  | _ => fallback

@[reducible] def lookup_6_3_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 22367
  | 3 => 1897
  | _ => fallback

@[reducible] def lookup_6_3_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 12530
  | _ => fallback

@[reducible] def lookup_6_3_4_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28804
  | _ => fallback

@[reducible] def lookup_6_3_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 44857
  | 2 => 12164
  | _ => fallback

@[reducible] def lookup_6_3_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 29159
  | _ => fallback

@[reducible] def lookup_6_3_5_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43749
  | 6 => 12459
  | _ => fallback

@[reducible] def lookup_6_3_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 46356
  | 7 => 12525
  | _ => fallback

@[reducible] def lookup_6_3_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54493
  | 5 => 22356
  | 6 => 2545
  | _ => fallback

@[reducible] def lookup_6_3_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44913
  | 4 => 12171
  | _ => fallback

@[reducible] def lookup_6_3_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54103
  | 6 => 28892
  | _ => fallback

@[reducible] def lookup_6_3_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44092
  | 5 => 6131
  | _ => fallback

@[reducible] def lookup_6_3_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 23852
  | 4 => 2247
  | _ => fallback

@[reducible] def lookup_6_3_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 13661
  | _ => fallback

@[reducible] def lookup_6_3_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42596
  | _ => fallback

@[reducible] def lookup_6_3_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54505
  | 4 => 22346
  | 5 => 2535
  | _ => fallback

@[reducible] def lookup_6_3_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 47387
  | 3 => 6903
  | _ => fallback

@[reducible] def lookup_6_3_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 30694
  | 2 => 2982
  | _ => fallback

@[reducible] def lookup_6_3_5_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43761
  | 4 => 12407
  | _ => fallback

@[reducible] def lookup_6_3_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 30426
  | 3 => 2953
  | _ => fallback

@[reducible] def lookup_6_3_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 13731
  | _ => fallback

@[reducible] def lookup_6_3_6_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44875
  | 6 => 13656
  | _ => fallback

@[reducible] def lookup_6_3_6_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28343
  | _ => fallback

@[reducible] def lookup_6_3_6_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 30340
  | _ => fallback

@[reducible] def lookup_6_3_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 45980
  | 4 => 13349
  | _ => fallback

@[reducible] def lookup_6_3_6_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44887
  | 5 => 13601
  | _ => fallback

@[reducible] def lookup_6_3_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31850
  | 4 => 3429
  | _ => fallback

@[reducible] def lookup_6_3_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 14915
  | _ => fallback

@[reducible] def lookup_6_3_6_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 14843
  | _ => fallback

@[reducible] def lookup_6_4_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42590
  | _ => fallback

@[reducible] def lookup_6_4_1_5_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 23811
  | _ => fallback

@[reducible] def lookup_6_4_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 29148
  | _ => fallback

@[reducible] def lookup_6_4_1_6_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43755
  | 4 => 12412
  | _ => fallback

@[reducible] def lookup_6_4_1_7_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 30667
  | _ => fallback

@[reducible] def lookup_6_4_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 43817
  | _ => fallback

@[reducible] def lookup_6_4_2_3_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 25320
  | _ => fallback

@[reducible] def lookup_6_4_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54097
  | 6 => 28959
  | _ => fallback

@[reducible] def lookup_6_4_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 19420
  | 5 => 11059
  | _ => fallback

@[reducible] def lookup_6_4_2_4_7 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 26827
  | _ => fallback

@[reducible] def lookup_6_4_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46351
  | 6 => 12520
  | _ => fallback

@[reducible] def lookup_6_4_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54499
  | 4 => 22351
  | 5 => 2540
  | _ => fallback

@[reducible] def lookup_6_4_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 44989
  | 3 => 12177
  | _ => fallback

@[reducible] def lookup_6_4_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 30678
  | _ => fallback

@[reducible] def lookup_6_4_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47377
  | 4 => 1266
  | _ => fallback

@[reducible] def lookup_6_4_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 30497
  | 3 => 2958
  | _ => fallback

@[reducible] def lookup_6_4_2_7_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 32184
  | _ => fallback

@[reducible] def lookup_6_4_2_7_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 13721
  | _ => fallback

@[reducible] def lookup_6_4_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 30683
  | _ => fallback

@[reducible] def lookup_6_4_3_2_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 44931
  | 6 => 13611
  | _ => fallback

@[reducible] def lookup_6_4_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 47382
  | 7 => 13726
  | _ => fallback

@[reducible] def lookup_6_4_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 54865
  | 5 => 23847
  | 6 => 2977
  | _ => fallback

@[reducible] def lookup_6_4_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46034
  | 4 => 13355
  | _ => fallback

@[reducible] def lookup_6_4_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 54515
  | 6 => 30439
  | _ => fallback

@[reducible] def lookup_6_4_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45248
  | 5 => 6928
  | _ => fallback

@[reducible] def lookup_6_4_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25361
  | 4 => 2645
  | _ => fallback

@[reducible] def lookup_6_4_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 14867
  | _ => fallback

@[reducible] def lookup_6_4_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43823
  | _ => fallback

@[reducible] def lookup_6_4_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 54871
  | 4 => 23842
  | 5 => 2972
  | _ => fallback

@[reducible] def lookup_6_4_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 48351
  | 3 => 7761
  | _ => fallback

@[reducible] def lookup_6_4_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 32206
  | 2 => 3469
  | _ => fallback

@[reducible] def lookup_6_4_3_6_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44937
  | 4 => 13606
  | _ => fallback

@[reducible] def lookup_6_4_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 31961
  | 3 => 3443
  | _ => fallback

@[reducible] def lookup_6_4_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 14989
  | _ => fallback

@[reducible] def lookup_6_4_4_1_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 32189
  | _ => fallback

@[reducible] def lookup_6_4_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 7 => 32201
  | _ => fallback

@[reducible] def lookup_6_4_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 48346
  | 6 => 1530
  | _ => fallback

@[reducible] def lookup_6_4_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32027
  | 5 => 3448
  | _ => fallback

@[reducible] def lookup_6_4_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 44995
  | _ => fallback

@[reducible] def lookup_6_4_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 55194
  | 5 => 25356
  | 6 => 3464
  | _ => fallback

@[reducible] def lookup_6_4_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 49253
  | 4 => 8682
  | _ => fallback

@[reducible] def lookup_6_4_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 33696
  | 3 => 3994
  | _ => fallback

@[reducible] def lookup_6_4_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 20865
  | 5 => 12183
  | _ => fallback

@[reducible] def lookup_6_4_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 26885
  | 4 => 3091
  | _ => fallback

@[reducible] def lookup_6_4_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 1833
  | _ => fallback

@[reducible] def lookup_6_4_4_5_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 25326
  | _ => fallback

@[reducible] def lookup_6_4_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 46106
  | 3 => 13361
  | _ => fallback

@[reducible] def lookup_6_4_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 1 => 33708
  | 2 => 4011
  | _ => fallback

@[reducible] def lookup_6_4_5_1_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 33691
  | _ => fallback

@[reducible] def lookup_6_4_5_1_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 14984
  | _ => fallback

@[reducible] def lookup_6_4_5_2_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46052
  | 6 => 14862
  | _ => fallback

@[reducible] def lookup_6_4_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33480
  | 5 => 3989
  | _ => fallback

@[reducible] def lookup_6_4_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 16294
  | _ => fallback

@[reducible] def lookup_6_4_5_3_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 26851
  | _ => fallback

@[reducible] def lookup_6_4_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47095
  | 4 => 14594
  | _ => fallback

@[reducible] def lookup_6_4_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 35176
  | 3 => 4589
  | _ => fallback

@[reducible] def lookup_6_4_5_4_1 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28367
  | _ => fallback

@[reducible] def lookup_6_4_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 16165
  | _ => fallback

@[reducible] def lookup_6_5_1_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 26845
  | _ => fallback

@[reducible] def lookup_6_5_1_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44881
  | 5 => 13651
  | _ => fallback

@[reducible] def lookup_6_5_1_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28361
  | _ => fallback

@[reducible] def lookup_6_5_1_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33686
  | _ => fallback

@[reducible] def lookup_6_5_1_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 14895
  | _ => fallback

@[reducible] def lookup_6_5_2_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45998
  | 6 => 14910
  | _ => fallback

@[reducible] def lookup_6_5_2_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29887
  | _ => fallback

@[reducible] def lookup_6_5_2_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 31875
  | _ => fallback

@[reducible] def lookup_6_5_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47043
  | 4 => 14588
  | _ => fallback

@[reducible] def lookup_6_5_2_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46004
  | 5 => 14857
  | _ => fallback

@[reducible] def lookup_6_5_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33370
  | 4 => 3974
  | _ => fallback

@[reducible] def lookup_6_5_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 16217
  | _ => fallback

@[reducible] def lookup_6_5_2_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 16145
  | _ => fallback

@[reducible] def lookup_6_5_3_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 35171
  | _ => fallback

@[reducible] def lookup_6_5_3_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 16201
  | _ => fallback

@[reducible] def lookup_6_5_3_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47061
  | 6 => 16160
  | _ => fallback

@[reducible] def lookup_6_5_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34869
  | 5 => 4573
  | _ => fallback

@[reducible] def lookup_6_5_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 17557
  | _ => fallback

@[reducible] def lookup_6_5_3_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 28384
  | _ => fallback

@[reducible] def lookup_6_5_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48043
  | 4 => 15878
  | _ => fallback

@[reducible] def lookup_6_5_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 36631
  | 3 => 5231
  | _ => fallback

@[reducible] def lookup_6_5_3_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 29905
  | _ => fallback

@[reducible] def lookup_6_5_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 17514
  | _ => fallback

@[reducible] def lookup_6_5_4_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 17498
  | _ => fallback

@[reducible] def lookup_6_5_4_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31421
  | _ => fallback

@[reducible] def lookup_6_5_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 18895
  | _ => fallback

@[reducible] def lookup_7_1_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 41081
  | _ => fallback

@[reducible] def lookup_7_1_4_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32176
  | _ => fallback

@[reducible] def lookup_7_1_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 23793
  | _ => fallback

@[reducible] def lookup_7_1_4_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 42376
  | 4 => 11334
  | _ => fallback

@[reducible] def lookup_7_1_4_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 25308
  | _ => fallback

@[reducible] def lookup_7_1_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 25284
  | _ => fallback

@[reducible] def lookup_7_1_5_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 43619
  | 5 => 12446
  | _ => fallback

@[reducible] def lookup_7_1_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 42370
  | _ => fallback

@[reducible] def lookup_7_1_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 27191
  | _ => fallback

@[reducible] def lookup_7_1_5_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 13634
  | _ => fallback

@[reducible] def lookup_7_1_5_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 43613
  | 4 => 12481
  | _ => fallback

@[reducible] def lookup_7_1_5_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 26815
  | _ => fallback

@[reducible] def lookup_7_1_6_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 26839
  | _ => fallback

@[reducible] def lookup_7_1_6_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44801
  | 5 => 13646
  | _ => fallback

@[reducible] def lookup_7_1_6_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 28355
  | _ => fallback

@[reducible] def lookup_7_1_6_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 33681
  | _ => fallback

@[reducible] def lookup_7_1_6_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 14890
  | _ => fallback

@[reducible] def lookup_7_2_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 26797
  | _ => fallback

@[reducible] def lookup_7_2_3_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 44807
  | 5 => 13598
  | _ => fallback

@[reducible] def lookup_7_2_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 43607
  | _ => fallback

@[reducible] def lookup_7_2_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 28734
  | _ => fallback

@[reducible] def lookup_7_2_3_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 14840
  | _ => fallback

@[reducible] def lookup_7_2_3_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 44795
  | 4 => 13685
  | _ => fallback

@[reducible] def lookup_7_2_3_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 28337
  | _ => fallback

@[reducible] def lookup_7_2_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 44776
  | _ => fallback

@[reducible] def lookup_7_2_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 30269
  | _ => fallback

@[reducible] def lookup_7_2_4_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 16137
  | _ => fallback

@[reducible] def lookup_7_2_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 28325
  | _ => fallback

@[reducible] def lookup_7_2_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46467
  | 5 => 12152
  | _ => fallback

@[reducible] def lookup_7_2_4_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31777
  | 4 => 3406
  | _ => fallback

@[reducible] def lookup_7_2_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 30279
  | _ => fallback

@[reducible] def lookup_7_2_4_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 45904
  | 3 => 13337
  | _ => fallback

@[reducible] def lookup_7_2_4_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 29869
  | _ => fallback

@[reducible] def lookup_7_2_5_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 45922
  | 6 => 14946
  | _ => fallback

@[reducible] def lookup_7_2_5_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 29881
  | _ => fallback

@[reducible] def lookup_7_2_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 31800
  | _ => fallback

@[reducible] def lookup_7_2_5_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 46970
  | 4 => 14576
  | _ => fallback

@[reducible] def lookup_7_2_5_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45934
  | 5 => 14852
  | _ => fallback

@[reducible] def lookup_7_2_5_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 33296
  | 4 => 3948
  | _ => fallback

@[reducible] def lookup_7_2_5_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 16255
  | _ => fallback

@[reducible] def lookup_7_2_5_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 16140
  | _ => fallback

@[reducible] def lookup_7_2_6_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31403
  | _ => fallback

@[reducible] def lookup_7_2_6_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 17488
  | _ => fallback

@[reducible] def lookup_7_3_2_4_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 28378
  | _ => fallback

@[reducible] def lookup_7_3_2_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 45928
  | 5 => 14905
  | _ => fallback

@[reducible] def lookup_7_3_2_5_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 29899
  | _ => fallback

@[reducible] def lookup_7_3_2_6_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 35166
  | _ => fallback

@[reducible] def lookup_7_3_2_6_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 16196
  | _ => fallback

@[reducible] def lookup_7_3_3_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 46988
  | 6 => 16212
  | _ => fallback

@[reducible] def lookup_7_3_3_3_6 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 31415
  | _ => fallback

@[reducible] def lookup_7_3_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 33321
  | _ => fallback

@[reducible] def lookup_7_3_3_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 47973
  | 4 => 15866
  | _ => fallback

@[reducible] def lookup_7_3_3_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 46994
  | 5 => 16155
  | _ => fallback

@[reducible] def lookup_7_3_3_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 34793
  | 4 => 4545
  | _ => fallback

@[reducible] def lookup_7_3_3_5_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 17569
  | _ => fallback

@[reducible] def lookup_7_3_3_6_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 17493
  | _ => fallback

@[reducible] def lookup_7_3_4_2_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 6 => 36626
  | _ => fallback

@[reducible] def lookup_7_3_4_2_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 17552
  | _ => fallback

@[reducible] def lookup_7_3_4_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 47991
  | 6 => 17509
  | _ => fallback

@[reducible] def lookup_7_3_4_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 36269
  | 5 => 5201
  | _ => fallback

@[reducible] def lookup_7_3_4_3_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 18952
  | _ => fallback

@[reducible] def lookup_7_3_4_4_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 29921
  | _ => fallback

@[reducible] def lookup_7_3_4_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 48916
  | 4 => 17204
  | _ => fallback

@[reducible] def lookup_7_3_4_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 38051
  | 3 => 5917
  | _ => fallback

@[reducible] def lookup_7_3_4_5_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 31432
  | _ => fallback

@[reducible] def lookup_7_3_4_5_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 2 => 18907
  | _ => fallback

@[reducible] def lookup_7_3_5_2_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 18890
  | _ => fallback

@[reducible] def lookup_7_3_5_3_2 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32936
  | _ => fallback

@[reducible] def lookup_7_3_5_3_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 20330
  | _ => fallback

@[reducible] def lookup_7_4_2_4_5 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 32924
  | _ => fallback

@[reducible] def lookup_7_4_2_5_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 18885
  | _ => fallback

@[reducible] def lookup_7_4_3_3_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 5 => 20325
  | _ => fallback

@[reducible] def lookup_7_4_3_4_3 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 4 => 34427
  | _ => fallback

@[reducible] def lookup_7_4_3_4_4 (c0 : Int) (fallback : Nat) : Nat :=
  match (c0 + 4).toNat with
  | 3 => 21792
  | _ => fallback

@[reducible] def lookup_2_5_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_5_4_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_5_4_5_4 c0 fallback
  | 5 => lookup_2_5_4_5_5 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_2_5_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_5_5_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_5_6_3_3 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_2_6_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_6_3_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_6_4_3_4 c0 fallback
  | 5 => lookup_2_6_4_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_6_4_4_3 c0 fallback
  | 4 => lookup_2_6_4_4_4 c0 fallback
  | 5 => lookup_2_6_4_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_6_4_5_3 c0 fallback
  | 4 => lookup_2_6_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_6_5_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_6_5_3_3 c0 fallback
  | 4 => lookup_2_6_5_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_6_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_2_6_5_4_2 c0 fallback
  | 3 => lookup_2_6_5_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_7_2_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_2_7_3_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_3_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_2_7_3_4_4 c0 fallback
  | 5 => lookup_2_7_3_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_7_3_5_3 c0 fallback
  | 4 => lookup_2_7_3_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_7_4_3_3 c0 fallback
  | 4 => lookup_2_7_4_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_7_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_2_7_4_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_3_5_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_3_5_5_4 c0 fallback
  | 5 => lookup_3_3_5_5_5 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_3_3_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_3_6_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_3_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_3_3_7_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_4_3_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_4_3_6_5 c0 fallback
  | 6 => lookup_3_4_3_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_4_4_3_6 c0 fallback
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
  | 3 => lookup_3_4_4_6_3 c0 fallback
  | 4 => lookup_3_4_4_6_4 c0 fallback
  | 5 => lookup_3_4_4_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_4_5_2_5 c0 fallback
  | 6 => lookup_3_4_5_2_6 c0 fallback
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
  | 2 => lookup_3_4_5_5_2 c0 fallback
  | 3 => lookup_3_4_5_5_3 c0 fallback
  | 4 => lookup_3_4_5_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_5_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_4_5_6_2 c0 fallback
  | 3 => lookup_3_4_5_6_3 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_3_4_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_4_6_4_2 c0 fallback
  | 3 => lookup_3_4_6_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_4_6_5_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_4_7_2_2 c0 fallback
  | 3 => lookup_3_4_7_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_4_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_4_7_3_2 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_3_5_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_5_2_7_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_5_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_5_3_3_6 c0 fallback
  | 7 => lookup_3_5_3_3_7 c0 fallback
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
  | 3 => lookup_3_5_3_6_3 c0 fallback
  | 4 => lookup_3_5_3_6_4 c0 fallback
  | 5 => lookup_3_5_3_6_5 c0 fallback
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

@[reducible] def lookup_3_5_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_5_5_1_5 c0 fallback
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

@[reducible] def lookup_3_6_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_6_1_6_6 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_3_6_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_6_2_6_4 c0 fallback
  | 5 => lookup_3_6_2_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_6_2_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_3_6_3_2_6 c0 fallback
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

@[reducible] def lookup_3_6_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_3_6_4_2_4 c0 fallback
  | 5 => lookup_3_6_4_2_5 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_3_6_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_6_4_5_2 c0 fallback
  | 3 => lookup_3_6_4_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 2 => lookup_3_6_5_3_2 c0 fallback
  | 3 => lookup_3_6_5_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_6_5_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_3_6_5_4_1 c0 fallback
  | 2 => lookup_3_6_5_4_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_7_1_5_5 c0 fallback
  | 6 => lookup_3_7_1_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_3_7_1_6_5 c0 fallback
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
  | 3 => lookup_3_7_3_4_3 c0 fallback
  | 4 => lookup_3_7_3_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_3_7_3_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_7_3_5_2 c0 fallback
  | 3 => lookup_3_7_3_5_3 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_3_7_4_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_3_7_4_4_2 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_4_2_5_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_2_5_6_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_2_6_3_4 c0 fallback
  | 5 => lookup_4_2_6_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_2_6_4_3 c0 fallback
  | 4 => lookup_4_2_6_4_4 c0 fallback
  | 5 => lookup_4_2_6_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_2_6_5_3 c0 fallback
  | 4 => lookup_4_2_6_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_7_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_2_7_2_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_4_2_7_3_3 c0 fallback
  | 4 => lookup_4_2_7_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_2_7_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_2_7_4_2 c0 fallback
  | 3 => lookup_4_2_7_4_3 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_4_3_3_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_3_3_7_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_3_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_3_4_3_6 c0 fallback
  | 7 => lookup_4_3_4_3_7 c0 fallback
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
  | 3 => lookup_4_3_4_6_3 c0 fallback
  | 4 => lookup_4_3_4_6_4 c0 fallback
  | 5 => lookup_4_3_4_6_5 c0 fallback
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

@[reducible] def lookup_4_3_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_3_6_1_5 c0 fallback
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

@[reducible] def lookup_4_4_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_4_2_5_6 c0 fallback
  | 7 => lookup_4_4_2_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_4_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_4_2_6_5 c0 fallback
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
  | 6 => lookup_4_4_3_3_6 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_4_4_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_4_4_4_6_2 c0 fallback
  | 3 => lookup_4_4_4_6_3 c0 fallback
  | 4 => lookup_4_4_4_6_4 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_4_4_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_4_4_7_3_1 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_1_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_4_5_1_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_4_5_1_6_6 c0 fallback
  | 7 => lookup_4_5_1_6_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_1_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_4_5_1_7_5 c0 fallback
  | 6 => lookup_4_5_1_7_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_5_2_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_4_5_2_3_7 c0 fallback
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

@[reducible] def lookup_4_5_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 5 => lookup_4_5_4_1_5 c0 fallback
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
  | 1 => lookup_4_5_5_5_1 c0 fallback
  | 2 => lookup_4_5_5_5_2 c0 fallback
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
  | 1 => lookup_4_5_6_3_1 c0 fallback
  | 2 => lookup_4_5_6_3_2 c0 fallback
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
  | 3 => lookup_4_6_5_1_3 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_4_7_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_7_1_6_4 c0 fallback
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
  | 3 => lookup_4_7_2_5_3 c0 fallback
  | 4 => lookup_4_7_2_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_4_7_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_4_7_3_2_4 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_5_1_5_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_1_5_5_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_1_6_3_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_1_6_4_4 c0 fallback
  | 5 => lookup_5_1_6_4_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_1_6_5_3 c0 fallback
  | 4 => lookup_5_1_6_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_7_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_1_7_3_3 c0 fallback
  | 4 => lookup_5_1_7_3_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_1_7_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_1_7_4_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_3_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_2_3_6_6 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_5_2_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_2_4_6_4 c0 fallback
  | 5 => lookup_5_2_4_6_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_4_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_2_4_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_2_5_2_6 c0 fallback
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

@[reducible] def lookup_5_2_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_2_6_2_4 c0 fallback
  | 5 => lookup_5_2_6_2_5 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_5_2_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_2_6_5_2 c0 fallback
  | 3 => lookup_5_2_6_5_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_7_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 2 => lookup_5_2_7_3_2 c0 fallback
  | 3 => lookup_5_2_7_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_2_7_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_2_7_4_1 c0 fallback
  | 2 => lookup_5_2_7_4_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_2_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_5_3_2_5_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_3_2_6_6 c0 fallback
  | 7 => lookup_5_3_2_6_7 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_5_3_2_7_5 c0 fallback
  | 6 => lookup_5_3_2_7_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_3_3_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 7 => lookup_5_3_3_3_7 c0 fallback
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

@[reducible] def lookup_5_3_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 5 => lookup_5_3_5_1_5 c0 fallback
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
  | 1 => lookup_5_3_6_5_1 c0 fallback
  | 2 => lookup_5_3_6_5_2 c0 fallback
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
  | 1 => lookup_5_3_7_3_1 c0 fallback
  | 2 => lookup_5_3_7_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_1_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_4_1_6_6 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_5_4_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_4_2_7_4 c0 fallback
  | 5 => lookup_5_4_2_7_5 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_5_4_3_2_6 c0 fallback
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
  | 6 => lookup_5_4_4_1_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_4_4_2_4 c0 fallback
  | 5 => lookup_5_4_4_2_5 c0 fallback
  | 6 => lookup_5_4_4_2_6 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_5_4_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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

@[reducible] def lookup_5_4_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 2 => lookup_5_4_5_3_2 c0 fallback
  | 3 => lookup_5_4_5_3_3 c0 fallback
  | 4 => lookup_5_4_5_3_4 c0 fallback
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
  | 1 => lookup_5_4_6_3_1 c0 fallback
  | 2 => lookup_5_4_6_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_4_6_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 1 => lookup_5_4_6_4_1 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_1_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 5 => lookup_5_5_1_6_5 c0 fallback
  | 6 => lookup_5_5_1_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_1_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_5_1_7_4 c0 fallback
  | 5 => lookup_5_5_1_7_5 c0 fallback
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
  | 3 => lookup_5_5_2_7_3 c0 fallback
  | 4 => lookup_5_5_2_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_3_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 3 => lookup_5_5_3_4_3 c0 fallback
  | 4 => lookup_5_5_3_4_4 c0 fallback
  | 5 => lookup_5_5_3_4_5 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_5_5_4_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_5_5_4_1_4 c0 fallback
  | 5 => lookup_5_5_4_1_5 c0 fallback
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

@[reducible] def lookup_5_5_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_5_5_1_3 c0 fallback
  | 4 => lookup_5_5_5_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_5_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_5_5_2_2 c0 fallback
  | 3 => lookup_5_5_5_2_3 c0 fallback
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
  | 4 => lookup_5_6_1_6_4 c0 fallback
  | 5 => lookup_5_6_1_6_5 c0 fallback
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
  | 3 => lookup_5_6_2_5_3 c0 fallback
  | 4 => lookup_5_6_2_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_2_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_6_2_6_3 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_5_6_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_5_6_4_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_5_6_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_5_6_4_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_4_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_1_4_5_5 c0 fallback
  | 6 => lookup_6_1_4_5_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_1_4_6_5 c0 fallback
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
  | 3 => lookup_6_1_6_4_3 c0 fallback
  | 4 => lookup_6_1_6_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_1_6_5 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_1_6_5_2 c0 fallback
  | 3 => lookup_6_1_6_5_3 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_6_1_7_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_1_7_4_2 c0 fallback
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
  | 3 => lookup_6_2_7_1_3 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_6_3_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 5 => lookup_6_3_2_6_5 c0 fallback
  | 6 => lookup_6_3_2_6_6 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_2_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_3_2_7_4 c0 fallback
  | 5 => lookup_6_3_2_7_5 c0 fallback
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
  | 3 => lookup_6_3_3_7_3 c0 fallback
  | 4 => lookup_6_3_3_7_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 3 => lookup_6_3_4_4_3 c0 fallback
  | 4 => lookup_6_3_4_4_4 c0 fallback
  | 5 => lookup_6_3_4_4_5 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_6_3_5_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_6_3_5_1_4 c0 fallback
  | 5 => lookup_6_3_5_1_5 c0 fallback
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

@[reducible] def lookup_6_3_6_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_3_6_1_3 c0 fallback
  | 4 => lookup_6_3_6_1_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_3_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_3_6_2_2 c0 fallback
  | 3 => lookup_6_3_6_2_3 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_6_4_1_7 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 5 => lookup_6_4_1_7_5 c0 fallback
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

@[reducible] def lookup_6_4_4_1 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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

@[reducible] def lookup_6_5_1_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_6_5_1_4_6 c0 fallback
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

@[reducible] def lookup_6_5_4_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_6_5_4_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_6_5_4_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_6_5_4_3_2 c0 fallback
  | 3 => lookup_6_5_4_3_3 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_7_1_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_1_4_6_4 c0 fallback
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
  | 3 => lookup_7_1_5_5_3 c0 fallback
  | 4 => lookup_7_1_5_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_1_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 4 => lookup_7_1_6_2_4 c0 fallback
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
  | 4 => lookup_7_2_3_6_4 c0 fallback
  | 5 => lookup_7_2_3_6_5 c0 fallback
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
  | 3 => lookup_7_2_4_5_3 c0 fallback
  | 4 => lookup_7_2_4_5_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_4_6 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_2_4_6_3 c0 fallback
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
  | _ => fallback

@[reducible] def lookup_7_2_6_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_2_6_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_2_6_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_2_6_3_2 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 6 => lookup_7_3_2_4_6 c0 fallback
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

@[reducible] def lookup_7_3_5_2 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 3 => lookup_7_3_5_2_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_3_5_3 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
  | 2 => lookup_7_3_5_3_2 c0 fallback
  | 3 => lookup_7_3_5_3_3 c0 fallback
  | _ => fallback

@[reducible] def lookup_7_4_2_4 (c0 c1 : Int) (fallback : Nat) : Nat :=
  match (c1 + 4).toNat with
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
  | 4 => lookup_7_4_3_4_4 c0 fallback
  | _ => fallback

@[reducible] def lookup_2_5_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_2_5_4_4 c0 c1 fallback
  | 5 => lookup_2_5_4_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_5_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_2_5_5_3 c0 c1 fallback
  | 4 => lookup_2_5_5_4 c0 c1 fallback
  | 5 => lookup_2_5_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_5_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_2_5_6_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_6_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_2_6_3_4 c0 c1 fallback
  | 5 => lookup_2_6_3_5 c0 c1 fallback
  | 6 => lookup_2_6_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_6_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_2_6_4_3 c0 c1 fallback
  | 4 => lookup_2_6_4_4 c0 c1 fallback
  | 5 => lookup_2_6_4_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_6_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_2_6_5_2 c0 c1 fallback
  | 3 => lookup_2_6_5_3 c0 c1 fallback
  | 4 => lookup_2_6_5_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_7_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_2_7_2_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_7_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_2_7_3_3 c0 c1 fallback
  | 4 => lookup_2_7_3_4 c0 c1 fallback
  | 5 => lookup_2_7_3_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_2_7_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_2_7_4_3 c0 c1 fallback
  | 4 => lookup_2_7_4_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_3_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_3_3_5_4 c0 c1 fallback
  | 5 => lookup_3_3_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_3_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_3_3_6_3 c0 c1 fallback
  | 4 => lookup_3_3_6_4 c0 c1 fallback
  | 5 => lookup_3_3_6_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_3_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_3_3_7_3 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_4_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_3_4_3_5 c0 c1 fallback
  | 6 => lookup_3_4_3_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_3_4_4 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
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
  | _ => fallback

@[reducible] def lookup_3_5_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_3_5_5_1 c0 c1 fallback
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

@[reducible] def lookup_3_6_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 6 => lookup_3_6_1_6 c0 c1 fallback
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
  | 2 => lookup_3_6_3_2 c0 c1 fallback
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
  | _ => fallback

@[reducible] def lookup_3_6_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_3_6_5_1 c0 c1 fallback
  | 2 => lookup_3_6_5_2 c0 c1 fallback
  | 3 => lookup_3_6_5_3 c0 c1 fallback
  | 4 => lookup_3_6_5_4 c0 c1 fallback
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

@[reducible] def lookup_4_2_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_4_2_5_4 c0 c1 fallback
  | 5 => lookup_4_2_5_5 c0 c1 fallback
  | 6 => lookup_4_2_5_6 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_2_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_4_2_6_3 c0 c1 fallback
  | 4 => lookup_4_2_6_4 c0 c1 fallback
  | 5 => lookup_4_2_6_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_2_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_4_2_7_2 c0 c1 fallback
  | 3 => lookup_4_2_7_3 c0 c1 fallback
  | 4 => lookup_4_2_7_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_4_3_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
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
  | _ => fallback

@[reducible] def lookup_4_3_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_4_3_6_1 c0 c1 fallback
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
  | _ => fallback

@[reducible] def lookup_4_7_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_4_7_3_2 c0 c1 fallback
  | 3 => lookup_4_7_3_3 c0 c1 fallback
  | 4 => lookup_4_7_3_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_1_5 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 5 => lookup_5_1_5_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_1_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_5_1_6_3 c0 c1 fallback
  | 4 => lookup_5_1_6_4 c0 c1 fallback
  | 5 => lookup_5_1_6_5 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_1_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 3 => lookup_5_1_7_3 c0 c1 fallback
  | 4 => lookup_5_1_7_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_2_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 6 => lookup_5_2_3_6 c0 c1 fallback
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
  | 2 => lookup_5_2_5_2 c0 c1 fallback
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
  | _ => fallback

@[reducible] def lookup_5_2_7 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 1 => lookup_5_2_7_1 c0 c1 fallback
  | 2 => lookup_5_2_7_2 c0 c1 fallback
  | 3 => lookup_5_2_7_3 c0 c1 fallback
  | 4 => lookup_5_2_7_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_5_3_2 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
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

@[reducible] def lookup_5_6_1 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_5_6_1_4 c0 c1 fallback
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
  | _ => fallback

@[reducible] def lookup_7_1_6 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 2 => lookup_7_1_6_2 c0 c1 fallback
  | 3 => lookup_7_1_6_3 c0 c1 fallback
  | 4 => lookup_7_1_6_4 c0 c1 fallback
  | _ => fallback

@[reducible] def lookup_7_2_3 (c0 c1 c2 : Int) (fallback : Nat) : Nat :=
  match (c2 + 4).toNat with
  | 4 => lookup_7_2_3_4 c0 c1 fallback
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

@[reducible] def lookup_2_5 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 4 => lookup_2_5_4 c0 c1 c2 fallback
  | 5 => lookup_2_5_5 c0 c1 c2 fallback
  | 6 => lookup_2_5_6 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_2_6 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_2_6_3 c0 c1 c2 fallback
  | 4 => lookup_2_6_4 c0 c1 c2 fallback
  | 5 => lookup_2_6_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_2_7 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 2 => lookup_2_7_2 c0 c1 c2 fallback
  | 3 => lookup_2_7_3 c0 c1 c2 fallback
  | 4 => lookup_2_7_4 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_3_3 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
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
  | _ => fallback

@[reducible] def lookup_3_6 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 1 => lookup_3_6_1 c0 c1 c2 fallback
  | 2 => lookup_3_6_2 c0 c1 c2 fallback
  | 3 => lookup_3_6_3 c0 c1 c2 fallback
  | 4 => lookup_3_6_4 c0 c1 c2 fallback
  | 5 => lookup_3_6_5 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_3_7 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 1 => lookup_3_7_1 c0 c1 c2 fallback
  | 2 => lookup_3_7_2 c0 c1 c2 fallback
  | 3 => lookup_3_7_3 c0 c1 c2 fallback
  | 4 => lookup_3_7_4 c0 c1 c2 fallback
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
  | _ => fallback

@[reducible] def lookup_5_1 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 5 => lookup_5_1_5 c0 c1 c2 fallback
  | 6 => lookup_5_1_6 c0 c1 c2 fallback
  | 7 => lookup_5_1_7 c0 c1 c2 fallback
  | _ => fallback

@[reducible] def lookup_5_2 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 3 => lookup_5_2_3 c0 c1 c2 fallback
  | 4 => lookup_5_2_4 c0 c1 c2 fallback
  | 5 => lookup_5_2_5 c0 c1 c2 fallback
  | 6 => lookup_5_2_6 c0 c1 c2 fallback
  | 7 => lookup_5_2_7 c0 c1 c2 fallback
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

@[reducible] def lookup_7_1 (c0 c1 c2 c3 : Int) (fallback : Nat) : Nat :=
  match (c3 + 4).toNat with
  | 4 => lookup_7_1_4 c0 c1 c2 fallback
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
  | _ => fallback

@[reducible] def lookup_6 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 1 => lookup_6_1 c0 c1 c2 c3 fallback
  | 2 => lookup_6_2 c0 c1 c2 c3 fallback
  | 3 => lookup_6_3 c0 c1 c2 c3 fallback
  | 4 => lookup_6_4 c0 c1 c2 c3 fallback
  | 5 => lookup_6_5 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup_7 (c0 c1 c2 c3 c4 : Int) (fallback : Nat) : Nat :=
  match (c4 + 4).toNat with
  | 1 => lookup_7_1 c0 c1 c2 c3 fallback
  | 2 => lookup_7_2 c0 c1 c2 c3 fallback
  | 3 => lookup_7_3 c0 c1 c2 c3 fallback
  | 4 => lookup_7_4 c0 c1 c2 c3 fallback
  | _ => fallback

@[reducible] def lookup (c0 c1 c2 c3 c4 c5 : Int) (fallback : Nat) : Nat :=
  match (c5 + 4).toNat with
  | 2 => lookup_2 c0 c1 c2 c3 c4 fallback
  | 3 => lookup_3 c0 c1 c2 c3 c4 fallback
  | 4 => lookup_4 c0 c1 c2 c3 c4 fallback
  | 5 => lookup_5 c0 c1 c2 c3 c4 fallback
  | 6 => lookup_6 c0 c1 c2 c3 c4 fallback
  | 7 => lookup_7 c0 c1 c2 c3 c4 fallback
  | _ => fallback

end Submission.E8OrbitLookup.Part41
