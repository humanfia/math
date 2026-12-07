import Mathlib

namespace Submission.E8OrbitCertificateSumArithmetic

theorem total
    {sum block00 block01 block02 block03 block04 block05 block06 block07
      block08 block09 block10 block11 block12 block13
      suffix01 suffix02 suffix03 suffix04 suffix05 suffix06 suffix07
      suffix08 suffix09 suffix10 suffix11 suffix12 : Nat}
    (r00 : block00 = 114400)
    (r01 : block01 = 82823)
    (r02 : block02 = 71876)
    (r03 : block03 = 59679)
    (r04 : block04 = 61756)
    (r05 : block05 = 60540)
    (r06 : block06 = 49183)
    (r07 : block07 = 47935)
    (r08 : block08 = 50575)
    (r09 : block09 = 44336)
    (r10 : block10 = 38191)
    (r11 : block11 = 38180)
    (r12 : block12 = 35653)
    (r13 : block13 = 24120)
    (s00 : sum = block00 + suffix01)
    (s01 : suffix01 = block01 + suffix02)
    (s02 : suffix02 = block02 + suffix03)
    (s03 : suffix03 = block03 + suffix04)
    (s04 : suffix04 = block04 + suffix05)
    (s05 : suffix05 = block05 + suffix06)
    (s06 : suffix06 = block06 + suffix07)
    (s07 : suffix07 = block07 + suffix08)
    (s08 : suffix08 = block08 + suffix09)
    (s09 : suffix09 = block09 + suffix10)
    (s10 : suffix10 = block10 + suffix11)
    (s11 : suffix11 = block11 + suffix12)
    (s12 : suffix12 = block12 + block13) :
    sum = 779247 := by
  omega

end Submission.E8OrbitCertificateSumArithmetic
