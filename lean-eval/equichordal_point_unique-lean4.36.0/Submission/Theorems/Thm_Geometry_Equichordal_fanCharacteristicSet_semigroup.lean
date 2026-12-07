import Submission.P2M.Sol_698e5b5ec2494249af6bfd0a613e2882
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics

open Geometry.Equichordal Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanCharacteristicSet_semigroup (b : ℝ) (hb : 0 < b) (hb' : b < 1 / 2) :
    1 ∈ fanCharacteristicSet b ∧
    (∀ ν ∈ fanCharacteristicSet b, 0 < ν ∧ ν ≤ 1) ∧
    (∀ ν ∈ fanCharacteristicSet b, ∀ η ∈ fanCharacteristicSet b,
      ν * η ∈ fanCharacteristicSet b) ∧
    fanWordCharacteristic b [true, true] ∈ fanCharacteristicSet b ∧
    0 < fanWordCharacteristic b [true, true] ∧
    fanWordCharacteristic b [true, true] < 1 := by
  first
    | (revert b hb hb'; exact @_root_.P2M_Sol_698e5b5ec2494249af6bfd0a613e2882.solution)
    | (revert b hb hb'; exact no_implicit_lambda% _root_.P2M_Sol_698e5b5ec2494249af6bfd0a613e2882.solution)
    | (revert b hb hb'; exact _root_.P2M_Sol_698e5b5ec2494249af6bfd0a613e2882.solution)
    | (apply _root_.P2M_Sol_698e5b5ec2494249af6bfd0a613e2882.solution <;> assumption)
    | exact _root_.P2M_Sol_698e5b5ec2494249af6bfd0a613e2882.solution
    | (intros; apply _root_.P2M_Sol_698e5b5ec2494249af6bfd0a613e2882.solution <;> assumption)
