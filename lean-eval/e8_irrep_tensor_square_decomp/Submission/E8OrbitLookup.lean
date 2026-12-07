import Submission.E8OrbitLookup.Part52
import Submission.E8OrbitLookup.Part53
import Submission.E8OrbitLookup.Part54

namespace Submission.E8OrbitLookup

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

@[reducible] def lookupC7_0
    (c0 c1 c2 c3 c4 c5 c6 : Int) (fallback : Nat) : Nat :=
  match (c6 + 4).toNat with
  | 5 => Part00.lookup c0 c1 c2 c3 c4 c5 fallback
  | 6 => Part01.lookup c0 c1 c2 c3 c4 c5 fallback
  | 7 => Part02.lookup c0 c1 c2 c3 c4 c5 fallback
  | _ => fallback

@[reducible] def lookupC7_1
    (c0 c1 c2 c3 c4 c5 c6 : Int) (fallback : Nat) : Nat :=
  match (c6 + 4).toNat with
  | 3 => Part03.lookup c0 c1 c2 c3 c4 c5 fallback
  | 4 => Part04.lookup c0 c1 c2 c3 c4 c5 fallback
  | 5 => Part05.lookup c0 c1 c2 c3 c4 c5 fallback
  | 6 => Part06.lookup c0 c1 c2 c3 c4 c5 fallback
  | 7 => Part07.lookup c0 c1 c2 c3 c4 c5 fallback
  | 8 => Part08.lookup c0 c1 c2 c3 c4 c5 fallback
  | _ => fallback

@[reducible] def lookupC7_2
    (c0 c1 c2 c3 c4 c5 c6 : Int) (fallback : Nat) : Nat :=
  match (c6 + 4).toNat with
  | 2 => Part09.lookup c0 c1 c2 c3 c4 c5 fallback
  | 3 => Part10.lookup c0 c1 c2 c3 c4 c5 fallback
  | 4 => Part11.lookup c0 c1 c2 c3 c4 c5 fallback
  | 5 => Part12.lookup c0 c1 c2 c3 c4 c5 fallback
  | 6 => Part13.lookup c0 c1 c2 c3 c4 c5 fallback
  | 7 => Part14.lookup c0 c1 c2 c3 c4 c5 fallback
  | 8 => Part15.lookup c0 c1 c2 c3 c4 c5 fallback
  | _ => fallback

@[reducible] def lookupC7_3
    (c0 c1 c2 c3 c4 c5 c6 : Int) (fallback : Nat) : Nat :=
  match (c6 + 4).toNat with
  | 1 => Part16.lookup c0 c1 c2 c3 c4 c5 fallback
  | 2 => Part17.lookup c0 c1 c2 c3 c4 c5 fallback
  | 3 => Part18.lookup c0 c1 c2 c3 c4 c5 fallback
  | 4 => Part19.lookup c0 c1 c2 c3 c4 c5 fallback
  | 5 => Part20.lookup c0 c1 c2 c3 c4 c5 fallback
  | 6 => Part21.lookup c0 c1 c2 c3 c4 c5 fallback
  | 7 => Part22.lookup c0 c1 c2 c3 c4 c5 fallback
  | 8 => Part23.lookup c0 c1 c2 c3 c4 c5 fallback
  | _ => fallback

@[reducible] def lookupC7_4
    (c0 c1 c2 c3 c4 c5 c6 : Int) (fallback : Nat) : Nat :=
  match (c6 + 4).toNat with
  | 1 => Part24.lookup c0 c1 c2 c3 c4 c5 fallback
  | 2 => Part25.lookup c0 c1 c2 c3 c4 c5 fallback
  | 3 => Part26.lookup c0 c1 c2 c3 c4 c5 fallback
  | 4 => Part27.lookup c0 c1 c2 c3 c4 c5 fallback
  | 5 => Part28.lookup c0 c1 c2 c3 c4 c5 fallback
  | 6 => Part29.lookup c0 c1 c2 c3 c4 c5 fallback
  | 7 => Part30.lookup c0 c1 c2 c3 c4 c5 fallback
  | _ => fallback

@[reducible] def lookupC7_5
    (c0 c1 c2 c3 c4 c5 c6 : Int) (fallback : Nat) : Nat :=
  match (c6 + 4).toNat with
  | 0 => Part31.lookup c0 c1 c2 c3 c4 c5 fallback
  | 1 => Part32.lookup c0 c1 c2 c3 c4 c5 fallback
  | 2 => Part33.lookup c0 c1 c2 c3 c4 c5 fallback
  | 3 => Part34.lookup c0 c1 c2 c3 c4 c5 fallback
  | 4 => Part35.lookup c0 c1 c2 c3 c4 c5 fallback
  | 5 => Part36.lookup c0 c1 c2 c3 c4 c5 fallback
  | 6 => Part37.lookup c0 c1 c2 c3 c4 c5 fallback
  | 7 => Part38.lookup c0 c1 c2 c3 c4 c5 fallback
  | _ => fallback

@[reducible] def lookupC7_6
    (c0 c1 c2 c3 c4 c5 c6 : Int) (fallback : Nat) : Nat :=
  match (c6 + 4).toNat with
  | 0 => Part39.lookup c0 c1 c2 c3 c4 c5 fallback
  | 1 => Part40.lookup c0 c1 c2 c3 c4 c5 fallback
  | 2 => Part41.lookup c0 c1 c2 c3 c4 c5 fallback
  | 3 => Part42.lookup c0 c1 c2 c3 c4 c5 fallback
  | 4 => Part43.lookup c0 c1 c2 c3 c4 c5 fallback
  | 5 => Part44.lookup c0 c1 c2 c3 c4 c5 fallback
  | 6 => Part45.lookup c0 c1 c2 c3 c4 c5 fallback
  | _ => fallback

@[reducible] def lookupC7_7
    (c0 c1 c2 c3 c4 c5 c6 : Int) (fallback : Nat) : Nat :=
  match (c6 + 4).toNat with
  | 0 => Part46.lookup c0 c1 c2 c3 c4 c5 fallback
  | 1 => Part47.lookup c0 c1 c2 c3 c4 c5 fallback
  | 2 => Part48.lookup c0 c1 c2 c3 c4 c5 fallback
  | 3 => Part49.lookup c0 c1 c2 c3 c4 c5 fallback
  | 4 => Part50.lookup c0 c1 c2 c3 c4 c5 fallback
  | 5 => Part51.lookup c0 c1 c2 c3 c4 c5 fallback
  | _ => fallback

@[reducible] def lookupC7_8
    (c0 c1 c2 c3 c4 c5 c6 : Int) (fallback : Nat) : Nat :=
  match (c6 + 4).toNat with
  | 1 => Part52.lookup c0 c1 c2 c3 c4 c5 fallback
  | 2 => Part53.lookup c0 c1 c2 c3 c4 c5 fallback
  | 3 => Part54.lookup c0 c1 c2 c3 c4 c5 fallback
  | _ => fallback

@[reducible] def lookup
    (c0 c1 c2 c3 c4 c5 c6 c7 : Int) (fallback : Nat) : Nat :=
  match (c7 + 4).toNat with
  | 0 => lookupC7_0 c0 c1 c2 c3 c4 c5 c6 fallback
  | 1 => lookupC7_1 c0 c1 c2 c3 c4 c5 c6 fallback
  | 2 => lookupC7_2 c0 c1 c2 c3 c4 c5 c6 fallback
  | 3 => lookupC7_3 c0 c1 c2 c3 c4 c5 c6 fallback
  | 4 => lookupC7_4 c0 c1 c2 c3 c4 c5 c6 fallback
  | 5 => lookupC7_5 c0 c1 c2 c3 c4 c5 c6 fallback
  | 6 => lookupC7_6 c0 c1 c2 c3 c4 c5 c6 fallback
  | 7 => lookupC7_7 c0 c1 c2 c3 c4 c5 c6 fallback
  | 8 => lookupC7_8 c0 c1 c2 c3 c4 c5 c6 fallback
  | _ => fallback

end Submission.E8OrbitLookup
