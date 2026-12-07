import Mathlib.Tactic

set_option warningAsError false

namespace Degree41Finite

abbrev Trunc := Array Int

def cutoff : Nat := 141

def coeff (p : Trunc) (n : Nat) : Int := p.getD n 0

def convolutionCoefficient (p q : Trunc) (n : Nat) : Int :=
  (List.range (n + 1)).foldl
    (fun acc m ↦ acc + coeff p m * coeff q (n - m)) 0

def logarithmFormula (m : Nat) : Int :=
  (List.range m).foldl
    (fun acc h ↦
      let d := h + 1
      if d % 2 = 1 ∧ d ∣ m then
        acc + (if (m / d) % 2 = 1 then (d : Int) else -(d : Int))
      else acc)
    0

def logarithmCoefficients : Trunc := #[0,1,-1,4,-1,6,-4,8,-1,13,-6,12,-4,14,-8,24,-1,18,-13,20,-6,32,-12,24,-4,31,-14,40,-8,30,-24,32,-1,48,-18,48,-13,38,-20,56,-6,42,-32,44,-12,78,-24,48,-4,57,-31,72,-14,54,-40,72,-8,80,-30,60,-24,62,-32,104,-1,84,-48,68,-18,96,-48,72,-13,74,-38,124,-20,96,-56,80,-6,121,-42,84,-32,108,-44,120,-12,90,-78,112,-24,128,-48,120,-4,98,-57,156,-31,102,-72,104,-14,192,-54,108,-40,110,-72,152,-8,114,-80,144,-30,182,-60,144,-24,133,-62,168,-32,156,-104,128,-1,176,-84,132,-48,160,-68,240,-18,138,-96,140,-48]
theorem logarithm_verified_chunk_00 :
    coeff logarithmCoefficients 0 = logarithmFormula 0 ∧
    coeff logarithmCoefficients 1 = logarithmFormula 1 ∧
    coeff logarithmCoefficients 2 = logarithmFormula 2 ∧
    coeff logarithmCoefficients 3 = logarithmFormula 3 ∧
    coeff logarithmCoefficients 4 = logarithmFormula 4 ∧
    coeff logarithmCoefficients 5 = logarithmFormula 5 ∧
    coeff logarithmCoefficients 6 = logarithmFormula 6 ∧
    coeff logarithmCoefficients 7 = logarithmFormula 7 := by
  decide +kernel
theorem logarithm_verified_chunk_01 :
    coeff logarithmCoefficients 8 = logarithmFormula 8 ∧
    coeff logarithmCoefficients 9 = logarithmFormula 9 ∧
    coeff logarithmCoefficients 10 = logarithmFormula 10 ∧
    coeff logarithmCoefficients 11 = logarithmFormula 11 ∧
    coeff logarithmCoefficients 12 = logarithmFormula 12 ∧
    coeff logarithmCoefficients 13 = logarithmFormula 13 ∧
    coeff logarithmCoefficients 14 = logarithmFormula 14 ∧
    coeff logarithmCoefficients 15 = logarithmFormula 15 := by
  decide +kernel
theorem logarithm_verified_chunk_02 :
    coeff logarithmCoefficients 16 = logarithmFormula 16 ∧
    coeff logarithmCoefficients 17 = logarithmFormula 17 ∧
    coeff logarithmCoefficients 18 = logarithmFormula 18 ∧
    coeff logarithmCoefficients 19 = logarithmFormula 19 ∧
    coeff logarithmCoefficients 20 = logarithmFormula 20 ∧
    coeff logarithmCoefficients 21 = logarithmFormula 21 ∧
    coeff logarithmCoefficients 22 = logarithmFormula 22 ∧
    coeff logarithmCoefficients 23 = logarithmFormula 23 := by
  decide +kernel
theorem logarithm_verified_chunk_03 :
    coeff logarithmCoefficients 24 = logarithmFormula 24 ∧
    coeff logarithmCoefficients 25 = logarithmFormula 25 ∧
    coeff logarithmCoefficients 26 = logarithmFormula 26 ∧
    coeff logarithmCoefficients 27 = logarithmFormula 27 ∧
    coeff logarithmCoefficients 28 = logarithmFormula 28 ∧
    coeff logarithmCoefficients 29 = logarithmFormula 29 ∧
    coeff logarithmCoefficients 30 = logarithmFormula 30 ∧
    coeff logarithmCoefficients 31 = logarithmFormula 31 := by
  decide +kernel
theorem logarithm_verified_chunk_04 :
    coeff logarithmCoefficients 32 = logarithmFormula 32 ∧
    coeff logarithmCoefficients 33 = logarithmFormula 33 ∧
    coeff logarithmCoefficients 34 = logarithmFormula 34 ∧
    coeff logarithmCoefficients 35 = logarithmFormula 35 ∧
    coeff logarithmCoefficients 36 = logarithmFormula 36 ∧
    coeff logarithmCoefficients 37 = logarithmFormula 37 ∧
    coeff logarithmCoefficients 38 = logarithmFormula 38 ∧
    coeff logarithmCoefficients 39 = logarithmFormula 39 := by
  decide +kernel
theorem logarithm_verified_chunk_05 :
    coeff logarithmCoefficients 40 = logarithmFormula 40 ∧
    coeff logarithmCoefficients 41 = logarithmFormula 41 ∧
    coeff logarithmCoefficients 42 = logarithmFormula 42 ∧
    coeff logarithmCoefficients 43 = logarithmFormula 43 ∧
    coeff logarithmCoefficients 44 = logarithmFormula 44 ∧
    coeff logarithmCoefficients 45 = logarithmFormula 45 ∧
    coeff logarithmCoefficients 46 = logarithmFormula 46 ∧
    coeff logarithmCoefficients 47 = logarithmFormula 47 := by
  decide +kernel
theorem logarithm_verified_chunk_06 :
    coeff logarithmCoefficients 48 = logarithmFormula 48 ∧
    coeff logarithmCoefficients 49 = logarithmFormula 49 ∧
    coeff logarithmCoefficients 50 = logarithmFormula 50 ∧
    coeff logarithmCoefficients 51 = logarithmFormula 51 ∧
    coeff logarithmCoefficients 52 = logarithmFormula 52 ∧
    coeff logarithmCoefficients 53 = logarithmFormula 53 ∧
    coeff logarithmCoefficients 54 = logarithmFormula 54 ∧
    coeff logarithmCoefficients 55 = logarithmFormula 55 := by
  decide +kernel
theorem logarithm_verified_chunk_07 :
    coeff logarithmCoefficients 56 = logarithmFormula 56 ∧
    coeff logarithmCoefficients 57 = logarithmFormula 57 ∧
    coeff logarithmCoefficients 58 = logarithmFormula 58 ∧
    coeff logarithmCoefficients 59 = logarithmFormula 59 ∧
    coeff logarithmCoefficients 60 = logarithmFormula 60 ∧
    coeff logarithmCoefficients 61 = logarithmFormula 61 ∧
    coeff logarithmCoefficients 62 = logarithmFormula 62 ∧
    coeff logarithmCoefficients 63 = logarithmFormula 63 := by
  decide +kernel
theorem logarithm_verified_chunk_08 :
    coeff logarithmCoefficients 64 = logarithmFormula 64 ∧
    coeff logarithmCoefficients 65 = logarithmFormula 65 ∧
    coeff logarithmCoefficients 66 = logarithmFormula 66 ∧
    coeff logarithmCoefficients 67 = logarithmFormula 67 ∧
    coeff logarithmCoefficients 68 = logarithmFormula 68 ∧
    coeff logarithmCoefficients 69 = logarithmFormula 69 ∧
    coeff logarithmCoefficients 70 = logarithmFormula 70 ∧
    coeff logarithmCoefficients 71 = logarithmFormula 71 := by
  decide +kernel
theorem logarithm_verified_chunk_09 :
    coeff logarithmCoefficients 72 = logarithmFormula 72 ∧
    coeff logarithmCoefficients 73 = logarithmFormula 73 ∧
    coeff logarithmCoefficients 74 = logarithmFormula 74 ∧
    coeff logarithmCoefficients 75 = logarithmFormula 75 ∧
    coeff logarithmCoefficients 76 = logarithmFormula 76 ∧
    coeff logarithmCoefficients 77 = logarithmFormula 77 ∧
    coeff logarithmCoefficients 78 = logarithmFormula 78 ∧
    coeff logarithmCoefficients 79 = logarithmFormula 79 := by
  decide +kernel
theorem logarithm_verified_chunk_10 :
    coeff logarithmCoefficients 80 = logarithmFormula 80 ∧
    coeff logarithmCoefficients 81 = logarithmFormula 81 ∧
    coeff logarithmCoefficients 82 = logarithmFormula 82 ∧
    coeff logarithmCoefficients 83 = logarithmFormula 83 ∧
    coeff logarithmCoefficients 84 = logarithmFormula 84 ∧
    coeff logarithmCoefficients 85 = logarithmFormula 85 ∧
    coeff logarithmCoefficients 86 = logarithmFormula 86 ∧
    coeff logarithmCoefficients 87 = logarithmFormula 87 := by
  decide +kernel
theorem logarithm_verified_chunk_11 :
    coeff logarithmCoefficients 88 = logarithmFormula 88 ∧
    coeff logarithmCoefficients 89 = logarithmFormula 89 ∧
    coeff logarithmCoefficients 90 = logarithmFormula 90 ∧
    coeff logarithmCoefficients 91 = logarithmFormula 91 ∧
    coeff logarithmCoefficients 92 = logarithmFormula 92 ∧
    coeff logarithmCoefficients 93 = logarithmFormula 93 ∧
    coeff logarithmCoefficients 94 = logarithmFormula 94 ∧
    coeff logarithmCoefficients 95 = logarithmFormula 95 := by
  decide +kernel
theorem logarithm_verified_chunk_12 :
    coeff logarithmCoefficients 96 = logarithmFormula 96 ∧
    coeff logarithmCoefficients 97 = logarithmFormula 97 ∧
    coeff logarithmCoefficients 98 = logarithmFormula 98 ∧
    coeff logarithmCoefficients 99 = logarithmFormula 99 ∧
    coeff logarithmCoefficients 100 = logarithmFormula 100 ∧
    coeff logarithmCoefficients 101 = logarithmFormula 101 ∧
    coeff logarithmCoefficients 102 = logarithmFormula 102 ∧
    coeff logarithmCoefficients 103 = logarithmFormula 103 := by
  decide +kernel
theorem logarithm_verified_chunk_13 :
    coeff logarithmCoefficients 104 = logarithmFormula 104 ∧
    coeff logarithmCoefficients 105 = logarithmFormula 105 ∧
    coeff logarithmCoefficients 106 = logarithmFormula 106 ∧
    coeff logarithmCoefficients 107 = logarithmFormula 107 ∧
    coeff logarithmCoefficients 108 = logarithmFormula 108 ∧
    coeff logarithmCoefficients 109 = logarithmFormula 109 ∧
    coeff logarithmCoefficients 110 = logarithmFormula 110 ∧
    coeff logarithmCoefficients 111 = logarithmFormula 111 := by
  decide +kernel
theorem logarithm_verified_chunk_14 :
    coeff logarithmCoefficients 112 = logarithmFormula 112 ∧
    coeff logarithmCoefficients 113 = logarithmFormula 113 ∧
    coeff logarithmCoefficients 114 = logarithmFormula 114 ∧
    coeff logarithmCoefficients 115 = logarithmFormula 115 ∧
    coeff logarithmCoefficients 116 = logarithmFormula 116 ∧
    coeff logarithmCoefficients 117 = logarithmFormula 117 ∧
    coeff logarithmCoefficients 118 = logarithmFormula 118 ∧
    coeff logarithmCoefficients 119 = logarithmFormula 119 := by
  decide +kernel
theorem logarithm_verified_chunk_15 :
    coeff logarithmCoefficients 120 = logarithmFormula 120 ∧
    coeff logarithmCoefficients 121 = logarithmFormula 121 ∧
    coeff logarithmCoefficients 122 = logarithmFormula 122 ∧
    coeff logarithmCoefficients 123 = logarithmFormula 123 ∧
    coeff logarithmCoefficients 124 = logarithmFormula 124 ∧
    coeff logarithmCoefficients 125 = logarithmFormula 125 ∧
    coeff logarithmCoefficients 126 = logarithmFormula 126 ∧
    coeff logarithmCoefficients 127 = logarithmFormula 127 := by
  decide +kernel
theorem logarithm_verified_chunk_16 :
    coeff logarithmCoefficients 128 = logarithmFormula 128 ∧
    coeff logarithmCoefficients 129 = logarithmFormula 129 ∧
    coeff logarithmCoefficients 130 = logarithmFormula 130 ∧
    coeff logarithmCoefficients 131 = logarithmFormula 131 ∧
    coeff logarithmCoefficients 132 = logarithmFormula 132 ∧
    coeff logarithmCoefficients 133 = logarithmFormula 133 ∧
    coeff logarithmCoefficients 134 = logarithmFormula 134 ∧
    coeff logarithmCoefficients 135 = logarithmFormula 135 := by
  decide +kernel
theorem logarithm_verified_chunk_17 :
    coeff logarithmCoefficients 136 = logarithmFormula 136 ∧
    coeff logarithmCoefficients 137 = logarithmFormula 137 ∧
    coeff logarithmCoefficients 138 = logarithmFormula 138 ∧
    coeff logarithmCoefficients 139 = logarithmFormula 139 ∧
    coeff logarithmCoefficients 140 = logarithmFormula 140 := by
  decide +kernel
theorem logarithm_coefficient (n : Fin 141) :
    coeff logarithmCoefficients n = logarithmFormula n := by
  fin_cases n
  · exact logarithm_verified_chunk_00.1
  · exact logarithm_verified_chunk_00.2.1
  · exact logarithm_verified_chunk_00.2.2.1
  · exact logarithm_verified_chunk_00.2.2.2.1
  · exact logarithm_verified_chunk_00.2.2.2.2.1
  · exact logarithm_verified_chunk_00.2.2.2.2.2.1
  · exact logarithm_verified_chunk_00.2.2.2.2.2.2.1
  · exact logarithm_verified_chunk_00.2.2.2.2.2.2.2
  · exact logarithm_verified_chunk_01.1
  · exact logarithm_verified_chunk_01.2.1
  · exact logarithm_verified_chunk_01.2.2.1
  · exact logarithm_verified_chunk_01.2.2.2.1
  · exact logarithm_verified_chunk_01.2.2.2.2.1
  · exact logarithm_verified_chunk_01.2.2.2.2.2.1
  · exact logarithm_verified_chunk_01.2.2.2.2.2.2.1
  · exact logarithm_verified_chunk_01.2.2.2.2.2.2.2
  · exact logarithm_verified_chunk_02.1
  · exact logarithm_verified_chunk_02.2.1
  · exact logarithm_verified_chunk_02.2.2.1
  · exact logarithm_verified_chunk_02.2.2.2.1
  · exact logarithm_verified_chunk_02.2.2.2.2.1
  · exact logarithm_verified_chunk_02.2.2.2.2.2.1
  · exact logarithm_verified_chunk_02.2.2.2.2.2.2.1
  · exact logarithm_verified_chunk_02.2.2.2.2.2.2.2
  · exact logarithm_verified_chunk_03.1
  · exact logarithm_verified_chunk_03.2.1
  · exact logarithm_verified_chunk_03.2.2.1
  · exact logarithm_verified_chunk_03.2.2.2.1
  · exact logarithm_verified_chunk_03.2.2.2.2.1
  · exact logarithm_verified_chunk_03.2.2.2.2.2.1
  · exact logarithm_verified_chunk_03.2.2.2.2.2.2.1
  · exact logarithm_verified_chunk_03.2.2.2.2.2.2.2
  · exact logarithm_verified_chunk_04.1
  · exact logarithm_verified_chunk_04.2.1
  · exact logarithm_verified_chunk_04.2.2.1
  · exact logarithm_verified_chunk_04.2.2.2.1
  · exact logarithm_verified_chunk_04.2.2.2.2.1
  · exact logarithm_verified_chunk_04.2.2.2.2.2.1
  · exact logarithm_verified_chunk_04.2.2.2.2.2.2.1
  · exact logarithm_verified_chunk_04.2.2.2.2.2.2.2
  · exact logarithm_verified_chunk_05.1
  · exact logarithm_verified_chunk_05.2.1
  · exact logarithm_verified_chunk_05.2.2.1
  · exact logarithm_verified_chunk_05.2.2.2.1
  · exact logarithm_verified_chunk_05.2.2.2.2.1
  · exact logarithm_verified_chunk_05.2.2.2.2.2.1
  · exact logarithm_verified_chunk_05.2.2.2.2.2.2.1
  · exact logarithm_verified_chunk_05.2.2.2.2.2.2.2
  · exact logarithm_verified_chunk_06.1
  · exact logarithm_verified_chunk_06.2.1
  · exact logarithm_verified_chunk_06.2.2.1
  · exact logarithm_verified_chunk_06.2.2.2.1
  · exact logarithm_verified_chunk_06.2.2.2.2.1
  · exact logarithm_verified_chunk_06.2.2.2.2.2.1
  · exact logarithm_verified_chunk_06.2.2.2.2.2.2.1
  · exact logarithm_verified_chunk_06.2.2.2.2.2.2.2
  · exact logarithm_verified_chunk_07.1
  · exact logarithm_verified_chunk_07.2.1
  · exact logarithm_verified_chunk_07.2.2.1
  · exact logarithm_verified_chunk_07.2.2.2.1
  · exact logarithm_verified_chunk_07.2.2.2.2.1
  · exact logarithm_verified_chunk_07.2.2.2.2.2.1
  · exact logarithm_verified_chunk_07.2.2.2.2.2.2.1
  · exact logarithm_verified_chunk_07.2.2.2.2.2.2.2
  · exact logarithm_verified_chunk_08.1
  · exact logarithm_verified_chunk_08.2.1
  · exact logarithm_verified_chunk_08.2.2.1
  · exact logarithm_verified_chunk_08.2.2.2.1
  · exact logarithm_verified_chunk_08.2.2.2.2.1
  · exact logarithm_verified_chunk_08.2.2.2.2.2.1
  · exact logarithm_verified_chunk_08.2.2.2.2.2.2.1
  · exact logarithm_verified_chunk_08.2.2.2.2.2.2.2
  · exact logarithm_verified_chunk_09.1
  · exact logarithm_verified_chunk_09.2.1
  · exact logarithm_verified_chunk_09.2.2.1
  · exact logarithm_verified_chunk_09.2.2.2.1
  · exact logarithm_verified_chunk_09.2.2.2.2.1
  · exact logarithm_verified_chunk_09.2.2.2.2.2.1
  · exact logarithm_verified_chunk_09.2.2.2.2.2.2.1
  · exact logarithm_verified_chunk_09.2.2.2.2.2.2.2
  · exact logarithm_verified_chunk_10.1
  · exact logarithm_verified_chunk_10.2.1
  · exact logarithm_verified_chunk_10.2.2.1
  · exact logarithm_verified_chunk_10.2.2.2.1
  · exact logarithm_verified_chunk_10.2.2.2.2.1
  · exact logarithm_verified_chunk_10.2.2.2.2.2.1
  · exact logarithm_verified_chunk_10.2.2.2.2.2.2.1
  · exact logarithm_verified_chunk_10.2.2.2.2.2.2.2
  · exact logarithm_verified_chunk_11.1
  · exact logarithm_verified_chunk_11.2.1
  · exact logarithm_verified_chunk_11.2.2.1
  · exact logarithm_verified_chunk_11.2.2.2.1
  · exact logarithm_verified_chunk_11.2.2.2.2.1
  · exact logarithm_verified_chunk_11.2.2.2.2.2.1
  · exact logarithm_verified_chunk_11.2.2.2.2.2.2.1
  · exact logarithm_verified_chunk_11.2.2.2.2.2.2.2
  · exact logarithm_verified_chunk_12.1
  · exact logarithm_verified_chunk_12.2.1
  · exact logarithm_verified_chunk_12.2.2.1
  · exact logarithm_verified_chunk_12.2.2.2.1
  · exact logarithm_verified_chunk_12.2.2.2.2.1
  · exact logarithm_verified_chunk_12.2.2.2.2.2.1
  · exact logarithm_verified_chunk_12.2.2.2.2.2.2.1
  · exact logarithm_verified_chunk_12.2.2.2.2.2.2.2
  · exact logarithm_verified_chunk_13.1
  · exact logarithm_verified_chunk_13.2.1
  · exact logarithm_verified_chunk_13.2.2.1
  · exact logarithm_verified_chunk_13.2.2.2.1
  · exact logarithm_verified_chunk_13.2.2.2.2.1
  · exact logarithm_verified_chunk_13.2.2.2.2.2.1
  · exact logarithm_verified_chunk_13.2.2.2.2.2.2.1
  · exact logarithm_verified_chunk_13.2.2.2.2.2.2.2
  · exact logarithm_verified_chunk_14.1
  · exact logarithm_verified_chunk_14.2.1
  · exact logarithm_verified_chunk_14.2.2.1
  · exact logarithm_verified_chunk_14.2.2.2.1
  · exact logarithm_verified_chunk_14.2.2.2.2.1
  · exact logarithm_verified_chunk_14.2.2.2.2.2.1
  · exact logarithm_verified_chunk_14.2.2.2.2.2.2.1
  · exact logarithm_verified_chunk_14.2.2.2.2.2.2.2
  · exact logarithm_verified_chunk_15.1
  · exact logarithm_verified_chunk_15.2.1
  · exact logarithm_verified_chunk_15.2.2.1
  · exact logarithm_verified_chunk_15.2.2.2.1
  · exact logarithm_verified_chunk_15.2.2.2.2.1
  · exact logarithm_verified_chunk_15.2.2.2.2.2.1
  · exact logarithm_verified_chunk_15.2.2.2.2.2.2.1
  · exact logarithm_verified_chunk_15.2.2.2.2.2.2.2
  · exact logarithm_verified_chunk_16.1
  · exact logarithm_verified_chunk_16.2.1
  · exact logarithm_verified_chunk_16.2.2.1
  · exact logarithm_verified_chunk_16.2.2.2.1
  · exact logarithm_verified_chunk_16.2.2.2.2.1
  · exact logarithm_verified_chunk_16.2.2.2.2.2.1
  · exact logarithm_verified_chunk_16.2.2.2.2.2.2.1
  · exact logarithm_verified_chunk_16.2.2.2.2.2.2.2
  · exact logarithm_verified_chunk_17.1
  · exact logarithm_verified_chunk_17.2.1
  · exact logarithm_verified_chunk_17.2.2.1
  · exact logarithm_verified_chunk_17.2.2.2.1
  · exact logarithm_verified_chunk_17.2.2.2.2

end Degree41Finite
