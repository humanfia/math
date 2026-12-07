import Submission.Degree41Finite.Newton

set_option warningAsError false

namespace Degree41Finite

abbrev WeberRecord := Nat × Nat × Int

def sourceRecords : List WeberRecord :=
  [(42, 0, 1),
   (41, 17, 41),
   (41, 41, -1),
   (40, 10, 943),
   (40, 34, 123),
   (39, 3, 574),
   (39, 27, -4059),
   (38, 20, 40713),
   (37, 13, -155554),
   (37, 37, 574),
   (36, 6, 72939),
   (36, 30, 3772),
   (35, 23, -160310),
   (34, 16, 733531),
   (33, 9, 701100),
   (33, 33, -2050),
   (32, 2, 15088),
   (32, 26, 339111),
   (31, 19, -1753160),
   (30, 12, -6494359),
   (29, 5, -2488864),
   (29, 29, -462726),
   (28, 22, 3112310),
   (27, 15, 20156994),
   (26, 8, 11736496),
   (25, 1, 10496),
   (25, 25, -3571756),
   (24, 18, -36004437),
   (23, 11, -28050560),
   (22, 4, 10422528),
   (21, 21, 45567400),
   (20, 14, 49796960),
   (19, 7, -41039360),
   (17, 17, -57148096),
   (16, 10, 86812416),
   (15, 3, -16625664),
   (13, 13, -118457856),
   (12, 6, 15450112),
   (9, 9, -8396800),
   (8, 2, 8060928),
   (5, 5, 37617664),
   (1, 1, -1048576)]

def swapRecord (r : WeberRecord) : WeberRecord :=
  (r.2.1, r.1, r.2.2)

def symmetrizeRecord (r : WeberRecord) : List WeberRecord :=
  if r.1 = r.2.1 then [r] else [r, swapRecord r]

def records : List WeberRecord := sourceRecords.flatMap symmetrizeRecord

def sourceExponent (r : WeberRecord) : Nat :=
  (1722 - 41 * r.1 - r.2.1) / 24

theorem source_support_arithmetic :
    records.Forall (fun r ↦
      41 * r.1 + r.2.1 ≤ 1722 ∧
      (1722 - 41 * r.1 - r.2.1) % 24 = 0) := by
  decide +kernel

def candidateCoefficient (j n : Nat) : Int :=
  records.foldl
    (fun acc r ↦
      if r.2.1 = j ∧ sourceExponent r ≤ n ∧ 41 ∣ n - sourceExponent r then
        acc + r.2.2 * powerCoefficient r.1 ((n - sourceExponent r) / 41)
      else acc)
    0

def translationCoefficient (j n : Nat) : Int :=
  if j ≤ 41 then
    (if (41 - j) % 2 = 0 then 1 else -1) * coeff (elementaryAt (41 - j)) n
  else 0

def rootCoefficient (j n : Nat) : Int :=
  -translationCoefficient j n +
    if 0 < j ∧ 70 ≤ n then translationCoefficient (j - 1) (n - 70) else 0

abbrev certificateEquation (j n : Nat) : Prop :=
  candidateCoefficient j n = rootCoefficient j n

end Degree41Finite
