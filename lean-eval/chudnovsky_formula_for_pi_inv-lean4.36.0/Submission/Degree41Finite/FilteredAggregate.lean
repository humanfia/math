import Submission.Degree41Finite.Powers

set_option warningAsError false

namespace Degree41Finite

theorem filteredPowerCoefficient_eq_powerCoefficient
    (k q : Nat) (hk0 : 0 < k) (hk41 : k ≤ 41) (hq3 : q ≤ 3)
    (hindex : residue k + 41 * q < cutoff) :
    filteredPowerCoefficient k q =
      powerCoefficient k (residue k + 41 * q) := by
  interval_cases k <;> interval_cases q
  · exact filtered_verified_chunk_00.1
  · exact filtered_verified_chunk_00.2.1
  · exact filtered_verified_chunk_00.2.2.1
  · exact filtered_verified_chunk_00.2.2.2.1
  · exact filtered_verified_chunk_00.2.2.2.2.1
  · exact filtered_verified_chunk_00.2.2.2.2.2.1
  · exact filtered_verified_chunk_00.2.2.2.2.2.2.1
  · norm_num [residue, cutoff] at hindex
  · exact filtered_verified_chunk_00.2.2.2.2.2.2.2
  · exact filtered_verified_chunk_01.1
  · exact filtered_verified_chunk_01.2.1
  · norm_num [residue, cutoff] at hindex
  · exact filtered_verified_chunk_01.2.2.1
  · exact filtered_verified_chunk_01.2.2.2.1
  · exact filtered_verified_chunk_01.2.2.2.2.1
  · exact filtered_verified_chunk_01.2.2.2.2.2.1
  · exact filtered_verified_chunk_01.2.2.2.2.2.2.1
  · exact filtered_verified_chunk_01.2.2.2.2.2.2.2
  · exact filtered_verified_chunk_02.1
  · norm_num [residue, cutoff] at hindex
  · exact filtered_verified_chunk_02.2.1
  · exact filtered_verified_chunk_02.2.2.1
  · exact filtered_verified_chunk_02.2.2.2.1
  · norm_num [residue, cutoff] at hindex
  · exact filtered_verified_chunk_02.2.2.2.2.1
  · exact filtered_verified_chunk_02.2.2.2.2.2.1
  · exact filtered_verified_chunk_02.2.2.2.2.2.2.1
  · exact filtered_verified_chunk_02.2.2.2.2.2.2.2
  · exact filtered_verified_chunk_03.1
  · exact filtered_verified_chunk_03.2.1
  · exact filtered_verified_chunk_03.2.2.1
  · exact filtered_verified_chunk_03.2.2.2.1
  · exact filtered_verified_chunk_03.2.2.2.2.1
  · exact filtered_verified_chunk_03.2.2.2.2.2.1
  · exact filtered_verified_chunk_03.2.2.2.2.2.2.1
  · norm_num [residue, cutoff] at hindex
  · exact filtered_verified_chunk_03.2.2.2.2.2.2.2
  · exact filtered_verified_chunk_04.1
  · exact filtered_verified_chunk_04.2.1
  · norm_num [residue, cutoff] at hindex
  · exact filtered_verified_chunk_04.2.2.1
  · exact filtered_verified_chunk_04.2.2.2.1
  · exact filtered_verified_chunk_04.2.2.2.2.1
  · exact filtered_verified_chunk_04.2.2.2.2.2.1
  · exact filtered_verified_chunk_04.2.2.2.2.2.2.1
  · exact filtered_verified_chunk_04.2.2.2.2.2.2.2
  · exact filtered_verified_chunk_05.1
  · norm_num [residue, cutoff] at hindex
  · exact filtered_verified_chunk_05.2.1
  · exact filtered_verified_chunk_05.2.2.1
  · exact filtered_verified_chunk_05.2.2.2.1
  · norm_num [residue, cutoff] at hindex
  · exact filtered_verified_chunk_05.2.2.2.2.1
  · exact filtered_verified_chunk_05.2.2.2.2.2.1
  · exact filtered_verified_chunk_05.2.2.2.2.2.2.1
  · exact filtered_verified_chunk_05.2.2.2.2.2.2.2
  · exact filtered_verified_chunk_06.1
  · exact filtered_verified_chunk_06.2.1
  · exact filtered_verified_chunk_06.2.2.1
  · exact filtered_verified_chunk_06.2.2.2.1
  · exact filtered_verified_chunk_06.2.2.2.2.1
  · exact filtered_verified_chunk_06.2.2.2.2.2.1
  · exact filtered_verified_chunk_06.2.2.2.2.2.2.1
  · norm_num [residue, cutoff] at hindex
  · exact filtered_verified_chunk_06.2.2.2.2.2.2.2
  · exact filtered_verified_chunk_07.1
  · exact filtered_verified_chunk_07.2.1
  · norm_num [residue, cutoff] at hindex
  · exact filtered_verified_chunk_07.2.2.1
  · exact filtered_verified_chunk_07.2.2.2.1
  · exact filtered_verified_chunk_07.2.2.2.2.1
  · exact filtered_verified_chunk_07.2.2.2.2.2.1
  · exact filtered_verified_chunk_07.2.2.2.2.2.2.1
  · exact filtered_verified_chunk_07.2.2.2.2.2.2.2
  · exact filtered_verified_chunk_08.1
  · norm_num [residue, cutoff] at hindex
  · exact filtered_verified_chunk_08.2.1
  · exact filtered_verified_chunk_08.2.2.1
  · exact filtered_verified_chunk_08.2.2.2.1
  · norm_num [residue, cutoff] at hindex
  · exact filtered_verified_chunk_08.2.2.2.2.1
  · exact filtered_verified_chunk_08.2.2.2.2.2.1
  · exact filtered_verified_chunk_08.2.2.2.2.2.2.1
  · exact filtered_verified_chunk_08.2.2.2.2.2.2.2
  · exact filtered_verified_chunk_09.1
  · exact filtered_verified_chunk_09.2.1
  · exact filtered_verified_chunk_09.2.2.1
  · norm_num [residue, cutoff] at hindex
  · exact filtered_verified_chunk_09.2.2.2.1
  · exact filtered_verified_chunk_09.2.2.2.2.1
  · exact filtered_verified_chunk_09.2.2.2.2.2.1
  · norm_num [residue, cutoff] at hindex
  · exact filtered_verified_chunk_09.2.2.2.2.2.2.1
  · exact filtered_verified_chunk_09.2.2.2.2.2.2.2
  · exact filtered_verified_chunk_10.1
  · exact filtered_verified_chunk_10.2.1
  · exact filtered_verified_chunk_10.2.2.1
  · exact filtered_verified_chunk_10.2.2.2.1
  · exact filtered_verified_chunk_10.2.2.2.2.1
  · exact filtered_verified_chunk_10.2.2.2.2.2.1
  · exact filtered_verified_chunk_10.2.2.2.2.2.2.1
  · exact filtered_verified_chunk_10.2.2.2.2.2.2.2
  · exact filtered_verified_chunk_11.1
  · norm_num [residue, cutoff] at hindex
  · exact filtered_verified_chunk_11.2.1
  · exact filtered_verified_chunk_11.2.2.1
  · exact filtered_verified_chunk_11.2.2.2.1
  · norm_num [residue, cutoff] at hindex
  · exact filtered_verified_chunk_11.2.2.2.2.1
  · exact filtered_verified_chunk_11.2.2.2.2.2.1
  · exact filtered_verified_chunk_11.2.2.2.2.2.2.1
  · exact filtered_verified_chunk_11.2.2.2.2.2.2.2
  · exact filtered_verified_chunk_12.1
  · exact filtered_verified_chunk_12.2.1
  · exact filtered_verified_chunk_12.2.2.1
  · norm_num [residue, cutoff] at hindex
  · exact filtered_verified_chunk_12.2.2.2.1
  · exact filtered_verified_chunk_12.2.2.2.2.1
  · exact filtered_verified_chunk_12.2.2.2.2.2.1
  · norm_num [residue, cutoff] at hindex
  · exact filtered_verified_chunk_12.2.2.2.2.2.2.1
  · exact filtered_verified_chunk_12.2.2.2.2.2.2.2
  · exact filtered_verified_chunk_13.1
  · exact filtered_verified_chunk_13.2.1
  · exact filtered_verified_chunk_13.2.2.1
  · exact filtered_verified_chunk_13.2.2.2.1
  · exact filtered_verified_chunk_13.2.2.2.2.1
  · exact filtered_verified_chunk_13.2.2.2.2.2.1
  · exact filtered_verified_chunk_13.2.2.2.2.2.2.1
  · exact filtered_verified_chunk_13.2.2.2.2.2.2.2
  · exact filtered_verified_chunk_14.1
  · norm_num [residue, cutoff] at hindex
  · exact filtered_verified_chunk_14.2.1
  · exact filtered_verified_chunk_14.2.2.1
  · exact filtered_verified_chunk_14.2.2.2.1
  · norm_num [residue, cutoff] at hindex
  · exact filtered_verified_chunk_14.2.2.2.2.1
  · exact filtered_verified_chunk_14.2.2.2.2.2.1
  · exact filtered_verified_chunk_14.2.2.2.2.2.2.1
  · exact filtered_verified_chunk_14.2.2.2.2.2.2.2
  · exact filtered_verified_chunk_15.1
  · exact filtered_verified_chunk_15.2.1
  · exact filtered_verified_chunk_15.2.2.1
  · norm_num [residue, cutoff] at hindex
  · exact filtered_verified_chunk_15.2.2.2.1
  · exact filtered_verified_chunk_15.2.2.2.2.1
  · exact filtered_verified_chunk_15.2.2.2.2.2.1
  · norm_num [residue, cutoff] at hindex
  · exact filtered_verified_chunk_15.2.2.2.2.2.2.1
  · exact filtered_verified_chunk_15.2.2.2.2.2.2.2
  · exact filtered_verified_chunk_16.1
  · exact filtered_verified_chunk_16.2.1
  · exact filtered_verified_chunk_16.2.2.1
  · exact filtered_verified_chunk_16.2.2.2.1
  · exact filtered_verified_chunk_16.2.2.2.2.1
  · exact filtered_verified_chunk_16.2.2.2.2.2.1
  · exact filtered_verified_chunk_16.2.2.2.2.2.2.1
  · exact filtered_verified_chunk_16.2.2.2.2.2.2.2
  · exact filtered_verified_chunk_17.1
  · norm_num [residue, cutoff] at hindex
  · exact filtered_verified_chunk_17.2.1
  · exact filtered_verified_chunk_17.2.2.1
  · exact filtered_verified_chunk_17.2.2.2.1
  · exact filtered_verified_chunk_17.2.2.2.2

end Degree41Finite
