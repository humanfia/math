import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.FastRepellingSound
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.IntegerCertificateDataSound
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalRepellingData0252

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalRepelling2016 : IntegerParameterRepelling ⟨452835083008, 1150497436523, 22010774⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨452835083008, 1150497436523, 22010774⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling2016)

theorem globalRepelling2017 : IntegerParameterRepelling ⟨452865600586, 1150466918945, 22010774⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨452865600586, 1150466918945, 22010774⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling2017)

theorem globalRepelling2018 : IntegerParameterRepelling ⟨452865600586, 1150497436523, 22010774⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨452865600586, 1150497436523, 22010774⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling2018)

theorem globalRepelling2019 : IntegerParameterRepelling ⟨452789306641, 1150543212891, 44021544⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨452789306641, 1150543212891, 44021544⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling2019)

theorem globalRepelling2020 : IntegerParameterRepelling ⟨452789306641, 1150604248047, 44021544⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨452789306641, 1150604248047, 44021544⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling2020)

theorem globalRepelling2021 : IntegerParameterRepelling ⟨452850341797, 1150543212891, 44021544⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨452850341797, 1150543212891, 44021544⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling2021)

theorem globalRepelling2022 : IntegerParameterRepelling ⟨452850341797, 1150604248047, 44021544⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨452850341797, 1150604248047, 44021544⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling2022)

theorem globalRepelling2023 : IntegerParameterRepelling ⟨452697753906, 1150695800781, 88043084⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨452697753906, 1150695800781, 88043084⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling2023)

end Submission.Obl.characteristic_ray_cover_first_quadrant_high
