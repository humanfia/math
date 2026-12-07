import Submission.DyadicScale
import Submission.FiniteCertificates

namespace Submission.UpperBound

open LeanEval.NumberTheory
open Submission.OffsetReduction

private theorem offsetAfter
    (n previous a : ℕ)
    (hoverlap : lowerEndpoint a ≤ upperEndpoint previous)
    (hprevious : ¬n ≤ upperEndpoint previous)
    (hupper : n ≤ upperEndpoint a)
    (hcover : HasHalfCubeCover a) :
    IsSumOfCubes 9 n := by
  apply nine_cubes_of_offset_scale_and_cover n a
  · omega
  · exact hupper
  · exact hcover

theorem everyNatIsSumOfNineCubes (n : ℕ) : IsSumOfCubes 9 n := by
  by_cases hsmall : n < 55569
  · exact Submission.FiniteCertificates.nineCubesBelow55569 n hsmall
  by_cases h18 : n ≤ upperEndpoint 18
  · apply nine_cubes_of_offset_scale_and_cover n 18
    · (norm_num [lowerEndpoint] at hsmall ⊢; omega)
    · exact h18
    · exact Submission.FiniteCertificates.halfCubeCover18
  by_cases h20 : n ≤ upperEndpoint 20
  · exact offsetAfter n 18 20 (by norm_num [lowerEndpoint, upperEndpoint])
      h18 h20 Submission.FiniteCertificates.halfCubeCover20
  by_cases h21 : n ≤ upperEndpoint 21
  · exact offsetAfter n 20 21 (by norm_num [lowerEndpoint, upperEndpoint])
      h20 h21 Submission.FiniteCertificates.halfCubeCover21
  by_cases h23 : n ≤ upperEndpoint 23
  · exact offsetAfter n 21 23 (by norm_num [lowerEndpoint, upperEndpoint])
      h21 h23 Submission.FiniteCertificates.halfCubeCover23
  by_cases h24 : n ≤ upperEndpoint 24
  · exact offsetAfter n 23 24 (by norm_num [lowerEndpoint, upperEndpoint])
      h23 h24 Submission.FiniteCertificates.halfCubeCover24
  by_cases h26 : n ≤ upperEndpoint 26
  · exact offsetAfter n 24 26 (by norm_num [lowerEndpoint, upperEndpoint])
      h24 h26 Submission.FiniteCertificates.halfCubeCover26
  by_cases h27 : n ≤ upperEndpoint 27
  · exact offsetAfter n 26 27 (by norm_num [lowerEndpoint, upperEndpoint])
      h26 h27 Submission.FiniteCertificates.halfCubeCover27
  by_cases h29 : n ≤ upperEndpoint 29
  · exact offsetAfter n 27 29 (by norm_num [lowerEndpoint, upperEndpoint])
      h27 h29 Submission.FiniteCertificates.halfCubeCover29
  by_cases h32 : n ≤ upperEndpoint 32
  · exact offsetAfter n 29 32 (by norm_num [lowerEndpoint, upperEndpoint])
      h29 h32 Submission.FiniteCertificates.halfCubeCover32
  by_cases h35 : n ≤ upperEndpoint 35
  · exact offsetAfter n 32 35 (by norm_num [lowerEndpoint, upperEndpoint])
      h32 h35 Submission.FiniteCertificates.halfCubeCover35
  by_cases h38 : n ≤ upperEndpoint 38
  · exact offsetAfter n 35 38 (by norm_num [lowerEndpoint, upperEndpoint])
      h35 h38 Submission.FiniteCertificates.halfCubeCover38
  by_cases h42 : n ≤ upperEndpoint 42
  · exact offsetAfter n 38 42 (by norm_num [lowerEndpoint, upperEndpoint])
      h38 h42 Submission.FiniteCertificates.halfCubeCover42
  by_cases h45 : n ≤ upperEndpoint 45
  · exact offsetAfter n 42 45 (by norm_num [lowerEndpoint, upperEndpoint])
      h42 h45 Submission.FiniteCertificates.halfCubeCover45
  by_cases h48 : n ≤ upperEndpoint 48
  · exact offsetAfter n 45 48 (by norm_num [lowerEndpoint, upperEndpoint])
      h45 h48 Submission.FiniteCertificates.halfCubeCover48
  by_cases h53 : n ≤ upperEndpoint 53
  · exact offsetAfter n 48 53 (by norm_num [lowerEndpoint, upperEndpoint])
      h48 h53 Submission.FiniteCertificates.halfCubeCover53
  by_cases h57 : n ≤ upperEndpoint 57
  · exact offsetAfter n 53 57 (by norm_num [lowerEndpoint, upperEndpoint])
      h53 h57 Submission.FiniteCertificates.halfCubeCover57
  by_cases h62 : n ≤ upperEndpoint 62
  · exact offsetAfter n 57 62 (by norm_num [lowerEndpoint, upperEndpoint])
      h57 h62 Submission.FiniteCertificates.halfCubeCover62
  by_cases h68 : n ≤ upperEndpoint 68
  · exact offsetAfter n 62 68 (by norm_num [lowerEndpoint, upperEndpoint])
      h62 h68 Submission.FiniteCertificates.halfCubeCover68
  by_cases h75 : n ≤ upperEndpoint 75
  · exact offsetAfter n 68 75 (by norm_num [lowerEndpoint, upperEndpoint])
      h68 h75 Submission.FiniteCertificates.halfCubeCover75
  by_cases h81 : n ≤ upperEndpoint 81
  · exact offsetAfter n 75 81 (by norm_num [lowerEndpoint, upperEndpoint])
      h75 h81 Submission.FiniteCertificates.halfCubeCover81
  by_cases h89 : n ≤ upperEndpoint 89
  · exact offsetAfter n 81 89 (by norm_num [lowerEndpoint, upperEndpoint])
      h81 h89 Submission.FiniteCertificates.halfCubeCover89
  by_cases h98 : n ≤ upperEndpoint 98
  · exact offsetAfter n 89 98 (by norm_num [lowerEndpoint, upperEndpoint])
      h89 h98 Submission.FiniteCertificates.halfCubeCover98
  by_cases h108 : n ≤ upperEndpoint 108
  · exact offsetAfter n 98 108 (by norm_num [lowerEndpoint, upperEndpoint])
      h98 h108 Submission.FiniteCertificates.halfCubeCover108
  by_cases h119 : n ≤ upperEndpoint 119
  · exact offsetAfter n 108 119 (by norm_num [lowerEndpoint, upperEndpoint])
      h108 h119 Submission.FiniteCertificates.halfCubeCover119
  by_cases h131 : n ≤ upperEndpoint 131
  · exact offsetAfter n 119 131 (by norm_num [lowerEndpoint, upperEndpoint])
      h119 h131 Submission.FiniteCertificates.halfCubeCover131
  by_cases h144 : n ≤ upperEndpoint 144
  · exact offsetAfter n 131 144 (by norm_num [lowerEndpoint, upperEndpoint])
      h131 h144 Submission.FiniteCertificates.halfCubeCover144
  by_cases h158 : n ≤ upperEndpoint 158
  · exact offsetAfter n 144 158 (by norm_num [lowerEndpoint, upperEndpoint])
      h144 h158 Submission.FiniteCertificates.halfCubeCover158
  by_cases h174 : n ≤ upperEndpoint 174
  · exact offsetAfter n 158 174 (by norm_num [lowerEndpoint, upperEndpoint])
      h158 h174 Submission.FiniteCertificates.halfCubeCover174
  by_cases h191 : n ≤ upperEndpoint 191
  · exact offsetAfter n 174 191 (by norm_num [lowerEndpoint, upperEndpoint])
      h174 h191 Submission.FiniteCertificates.halfCubeCover191
  by_cases h210 : n ≤ upperEndpoint 210
  · exact offsetAfter n 191 210 (by norm_num [lowerEndpoint, upperEndpoint])
      h191 h210 Submission.FiniteCertificates.halfCubeCover210
  by_cases h231 : n ≤ upperEndpoint 231
  · exact offsetAfter n 210 231 (by norm_num [lowerEndpoint, upperEndpoint])
      h210 h231 Submission.FiniteCertificates.halfCubeCover231
  by_cases h254 : n ≤ upperEndpoint 254
  · exact offsetAfter n 231 254 (by norm_num [lowerEndpoint, upperEndpoint])
      h231 h254 Submission.FiniteCertificates.halfCubeCover254
  by_cases h279 : n ≤ upperEndpoint 279
  · exact offsetAfter n 254 279 (by norm_num [lowerEndpoint, upperEndpoint])
      h254 h279 Submission.FiniteCertificates.halfCubeCover279
  have hlarge : 13 * (41 * 2 ^ 3) ^ 3 ≤ 2 * n := by
    norm_num [upperEndpoint] at h279 ⊢
    omega
  obtain ⟨d, k, hd, hk, hlower, hupper⟩ :=
    Submission.DyadicScale.exists_dyadic_scale n hlarge
  have hdPrime := Submission.DyadicScale.multiplier_prime hd
  have hd3 := Submission.DyadicScale.multiplier_mod_three hd
  have hd41 := Submission.DyadicScale.multiplier_ge_41 hd
  have hpow : 8 ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) hk
  have ha : 20 ≤ d * 2 ^ k := by
    have hmul := Nat.mul_le_mul hd41 hpow
    omega
  exact Submission.ResidueReduction.nine_cubes_of_scale_and_cover
    n (d * 2 ^ k) ha hlower hupper
      (Submission.DyadicCover.hasBoundedCubeCover_dyadic
        d k hdPrime hd3 hd41 hk)

/- The former offset ladder above scale 279 and the wider dyadic net are kept
below for provenance; the sharpened construction above supersedes them.
  by_cases h306 : n ≤ upperEndpoint 306
  · exact offsetAfter n 279 306 (by norm_num [lowerEndpoint, upperEndpoint])
      h279 h306 Submission.FiniteCertificates.halfCubeCover306
  by_cases h336 : n ≤ upperEndpoint 336
  · exact offsetAfter n 306 336 (by norm_num [lowerEndpoint, upperEndpoint])
      h306 h336 Submission.FiniteCertificates.halfCubeCover336
  by_cases h369 : n ≤ upperEndpoint 369
  · exact offsetAfter n 336 369 (by norm_num [lowerEndpoint, upperEndpoint])
      h336 h369 Submission.FiniteCertificates.halfCubeCover369
  by_cases h405 : n ≤ upperEndpoint 405
  · exact offsetAfter n 369 405 (by norm_num [lowerEndpoint, upperEndpoint])
      h369 h405 Submission.FiniteCertificates.halfCubeCover405
  by_cases h444 : n ≤ upperEndpoint 444
  · exact offsetAfter n 405 444 (by norm_num [lowerEndpoint, upperEndpoint])
      h405 h444 Submission.FiniteCertificates.halfCubeCover444
  by_cases h488 : n ≤ upperEndpoint 488
  · exact offsetAfter n 444 488 (by norm_num [lowerEndpoint, upperEndpoint])
      h444 h488 Submission.FiniteCertificates.halfCubeCover488
  by_cases h537 : n ≤ upperEndpoint 537
  · exact offsetAfter n 488 537 (by norm_num [lowerEndpoint, upperEndpoint])
      h488 h537 Submission.FiniteCertificates.halfCubeCover537
  by_cases h591 : n ≤ upperEndpoint 591
  · exact offsetAfter n 537 591 (by norm_num [lowerEndpoint, upperEndpoint])
      h537 h591 Submission.FiniteCertificates.halfCubeCover591
  by_cases h650 : n ≤ upperEndpoint 650
  · exact offsetAfter n 591 650 (by norm_num [lowerEndpoint, upperEndpoint])
      h591 h650 Submission.FiniteCertificates.halfCubeCover650
  by_cases h714 : n ≤ upperEndpoint 714
  · exact offsetAfter n 650 714 (by norm_num [lowerEndpoint, upperEndpoint])
      h650 h714 Submission.FiniteCertificates.halfCubeCover714
  by_cases h786 : n ≤ upperEndpoint 786
  · exact offsetAfter n 714 786 (by norm_num [lowerEndpoint, upperEndpoint])
      h714 h786 Submission.FiniteCertificates.halfCubeCover786
  by_cases h864 : n ≤ upperEndpoint 864
  · exact offsetAfter n 786 864 (by norm_num [lowerEndpoint, upperEndpoint])
      h786 h864 Submission.FiniteCertificates.halfCubeCover864
  by_cases h951 : n ≤ upperEndpoint 951
  · exact offsetAfter n 864 951 (by norm_num [lowerEndpoint, upperEndpoint])
      h864 h951 Submission.FiniteCertificates.halfCubeCover951
  by_cases h1046 : n ≤ upperEndpoint 1046
  · exact offsetAfter n 951 1046 (by norm_num [lowerEndpoint, upperEndpoint])
      h951 h1046 Submission.FiniteCertificates.halfCubeCover1046
  by_cases h1151 : n ≤ upperEndpoint 1151
  · exact offsetAfter n 1046 1151 (by norm_num [lowerEndpoint, upperEndpoint])
      h1046 h1151 Submission.FiniteCertificates.halfCubeCover1151
  by_cases h1266 : n ≤ upperEndpoint 1266
  · exact offsetAfter n 1151 1266 (by norm_num [lowerEndpoint, upperEndpoint])
      h1151 h1266 Submission.FiniteCertificates.halfCubeCover1266
  by_cases h1392 : n ≤ upperEndpoint 1392
  · exact offsetAfter n 1266 1392 (by norm_num [lowerEndpoint, upperEndpoint])
      h1266 h1392 Submission.FiniteCertificates.halfCubeCover1392
  by_cases h1532 : n ≤ upperEndpoint 1532
  · exact offsetAfter n 1392 1532 (by norm_num [lowerEndpoint, upperEndpoint])
      h1392 h1532 Submission.FiniteCertificates.halfCubeCover1532
  by_cases h1686 : n ≤ upperEndpoint 1686
  · exact offsetAfter n 1532 1686 (by norm_num [lowerEndpoint, upperEndpoint])
      h1532 h1686 Submission.FiniteCertificates.halfCubeCover1686
  by_cases h1854 : n ≤ upperEndpoint 1854
  · exact offsetAfter n 1686 1854 (by norm_num [lowerEndpoint, upperEndpoint])
      h1686 h1854 Submission.FiniteCertificates.halfCubeCover1854
  by_cases h1868 : n ≤ upperEndpoint 1868
  · exact offsetAfter n 1854 1868 (by norm_num [lowerEndpoint, upperEndpoint])
      h1854 h1868 Submission.FiniteCertificates.halfCubeCover1868
  have hlarge : 9 * (257 * 2 ^ 3) ^ 3 ≤ n := by
    norm_num [upperEndpoint] at h1868 ⊢
    omega
  obtain ⟨d, k, hd, hk, hlower, hupper⟩ :=
    Submission.DyadicScale.exists_dyadic_scale n hlarge
  have hdPrime := Submission.DyadicScale.multiplier_prime hd
  have hd3 := Submission.DyadicScale.multiplier_mod_three hd
  have hd8 := Submission.DyadicScale.multiplier_gt_eight hd
  have hd256 := Submission.DyadicScale.multiplier_triple_ge_256 hd
  have hpow : 8 ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) hk
  have ha : 20 ≤ d * 2 ^ k := by
    have hd9 : 9 ≤ d := by omega
    have hmul := Nat.mul_le_mul hd9 hpow
    norm_num at hmul
    omega
  exact Submission.ResidueReduction.nine_cubes_of_scale_and_cover
    n (d * 2 ^ k) ha hlower hupper
      (Submission.DyadicCover.hasBoundedCubeCover_dyadic
        d k hdPrime hd3 hd256 hd8 hk)

-/

end Submission.UpperBound
