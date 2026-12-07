import Submission.Escalator.RegularTernaryLeaves

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem

namespace Submission.Escalator

open Submission.Helpers

set_option maxRecDepth 100000
set_option maxHeartbeats 0

structure RegularExceptionalCertificate where
  form : Matrix (Fin 4) (Fin 4) ℤ
  complement : ℕ
  smallValues : List ℕ
  smallCodes : List ℕ


def RegularExceptionalCertificate.bound (certificate : RegularExceptionalCertificate) : ℕ :=
  4 * certificate.complement


def RegularExceptionalCertificate.expectedSmallValues
    (certificate : RegularExceptionalCertificate) : List ℕ :=
  (List.range (certificate.bound + 1)).filter
    (fun m => 0 < m ∧ (m % 25 = 10 ∨ m % 25 = 15) ∧ m ≠ 10 ∧ m ≠ 15)


def RegularExceptionalCertificate.IsValid (certificate : RegularExceptionalCertificate) : Prop :=
  certificate.smallValues = certificate.expectedSmallValues ∧
    List.Forall₂
      (fun (m : ℕ) code => evalQ certificate.form (easyRepresentationVector code) = (m : ℤ))
      certificate.smallValues certificate.smallCodes ∧
    certificate.complement % 25 ≠ 0

instance instDecidableRegularExceptionalCertificateIsValid
    (certificate : RegularExceptionalCertificate) : Decidable certificate.IsValid := by
  unfold RegularExceptionalCertificate.IsValid
  infer_instance


theorem RegularExceptionalCertificate.represents_small
    (certificate : RegularExceptionalCertificate) (hvalid : certificate.IsValid)
    (m : ℕ) (hmpos : 0 < m) (hbad : m % 25 = 10 ∨ m % 25 = 15)
    (hnotcritical : (m : ℤ) ∉ criticalValues) (hmle : m ≤ certificate.bound) :
    Represents certificate.form (m : ℤ) := by
  have hne10 : m ≠ 10 := by
    intro hm
    apply hnotcritical
    subst m
    norm_num [criticalValues]
  have hne15 : m ≠ 15 := by
    intro hm
    apply hnotcritical
    subst m
    norm_num [criticalValues]
  have hmemExpected : m ∈ certificate.expectedSmallValues := by
    unfold RegularExceptionalCertificate.expectedSmallValues
    simp only [List.mem_filter, List.mem_range]
    exact ⟨by omega, decide_eq_true ⟨hmpos, hbad, hne10, hne15⟩⟩
  have hmem : m ∈ certificate.smallValues := by
    rw [hvalid.1]
    exact hmemExpected
  obtain ⟨code, hcode⟩ := exists_right_of_forall₂ hvalid.2.1 hmem
  exact ⟨easyRepresentationVector code, hcode⟩


theorem RegularExceptionalCertificate.representsSquarefreeNoncritical
    (certificate : RegularExceptionalCertificate) (hvalid : certificate.IsValid)
    (hregular : RegularTernaryKind.oneTwoFive.RepresentsNonexceptions)
    (hsubtract : ∀ m t : ℕ, certificate.complement * t ^ 2 < m →
      Represents oneTwoFiveTernaryForm
        ((m - certificate.complement * t ^ 2 : ℕ) : ℤ) →
      Represents certificate.form (m : ℤ)) :
    RepresentsSquarefreeNoncritical certificate.form := by
  intro m hmpos hsquarefree hnotcritical
  by_cases hparent : Represents oneTwoFiveTernaryForm (m : ℤ)
  · apply hsubtract m 0
    · simpa using hmpos
    · simpa using hparent
  have hexception : IsOneTwoFiveException m := by
    by_contra hnot
    exact hparent (hregular m hnot)
  have hbad := squarefree_oneTwoFive_exception_mod_twentyFive hsquarefree hexception
  by_cases hmle : m ≤ certificate.bound
  · exact certificate.represents_small hvalid m hmpos hbad hnotcritical hmle
  have hbound : 4 * certificate.complement < m := by
    simpa [RegularExceptionalCertificate.bound] using Nat.lt_of_not_ge hmle
  have hgood := oneTwoFive_exists_good_subtractor hsquarefree hexception hvalid.2.2 hbound
  rcases hgood with hgood | hgood
  · apply hsubtract m 1
    · have : certificate.complement < m := by omega
      simpa [pow_two] using this
    · apply hregular
      simpa [RegularTernaryKind.IsException] using hgood
  · apply hsubtract m 2
    · simpa [pow_two, Nat.mul_comm] using hbound
    · apply hregular
      simpa [RegularTernaryKind.IsException, Nat.mul_comm] using hgood


def exceptionalFormTwoSquarefreeCertificate : RegularExceptionalCertificate :=
  ⟨exceptionalFormTwo, 330, [35, 40, 60, 65, 85, 90, 110, 115, 135, 140, 160, 165, 185, 190, 210, 215, 235, 240, 260, 265, 285, 290, 310, 315, 335, 340, 360, 365, 385, 390, 410, 415, 435, 440, 460, 465, 485, 490, 510, 515, 535, 540, 560, 565, 585, 590, 610, 615, 635, 640, 660, 665, 685, 690, 710, 715, 735, 740, 760, 765, 785, 790, 810, 815, 835, 840, 860, 865, 885, 890, 910, 915, 935, 940, 960, 965, 985, 990, 1010, 1015, 1035, 1040, 1060, 1065, 1085, 1090, 1110, 1115, 1135, 1140, 1160, 1165, 1185, 1190, 1210, 1215, 1235, 1240, 1260, 1265, 1285, 1290, 1310, 1315], [134200958, 134151163, 132004604, 132054139, 129891199, 129907581, 129841531, 129940864, 127744251, 127711355, 127694843, 127694715, 125597561, 125647483, 125647227, 125647228, 123451129, 123451001, 123450743, 123467387, 123467127, 123401336, 121320823, 121354106, 121320566, 121271287, 121271162, 121270901, 119174263, 119207546, 119174008, 119157364, 119124471, 119124341, 119124214, 119174013, 117011063, 117027707, 117027189, 117027190, 117060214, 116977653, 116961270, 116961271, 114913911, 114913912, 114947194, 114863988, 114831091, 114831223, 114831096, 114814579, 112750709, 112734327, 112734071, 114797809, 112734332, 112717168, 112684273, 112717173, 112667891, 112667761, 110587508, 110587378, 110570737, 110587121, 110570742, 110620279, 110620019, 110587516, 110620282, 110521332, 108473974, 108440818, 108424177, 108424309, 108424182, 108473459, 108440173, 110504044, 108440178, 108390768, 108390901, 106327413, 106294131, 106294132, 106327418, 106277361, 106277623, 106277102, 106244465, 106293619, 106359665, 106326380, 104180593, 104213876, 104180338, 104163694, 104130801, 104130671, 104130544, 104180343, 104179821, 104179822]⟩

theorem exceptionalFormTwoSquarefreeCertificate_valid :
    exceptionalFormTwoSquarefreeCertificate.IsValid := by
  rw [exceptionalFormTwoSquarefreeCertificate]
  simp only [RegularExceptionalCertificate.IsValid, List.forall₂_cons,
    List.forall₂_nil_left_iff]
  repeat' apply And.intro
  all_goals first | rfl | decide

theorem exceptionalFormTwo_representsSquarefreeNoncritical
    (hregular : RegularTernaryKind.oneTwoFive.RepresentsNonexceptions) :
    RepresentsSquarefreeNoncritical exceptionalFormTwo := by
  apply exceptionalFormTwoSquarefreeCertificate.representsSquarefreeNoncritical
    exceptionalFormTwoSquarefreeCertificate_valid hregular
  exact exceptionalFormTwo_represents_of_subtract


def exceptionalFormThreeSquarefreeCertificate : RegularExceptionalCertificate :=
  ⟨exceptionalFormThree, 430, [35, 40, 60, 65, 85, 90, 110, 115, 135, 140, 160, 165, 185, 190, 210, 215, 235, 240, 260, 265, 285, 290, 310, 315, 335, 340, 360, 365, 385, 390, 410, 415, 435, 440, 460, 465, 485, 490, 510, 515, 535, 540, 560, 565, 585, 590, 610, 615, 635, 640, 660, 665, 685, 690, 710, 715, 735, 740, 760, 765, 785, 790, 810, 815, 835, 840, 860, 865, 885, 890, 910, 915, 935, 940, 960, 965, 985, 990, 1010, 1015, 1035, 1040, 1060, 1065, 1085, 1090, 1110, 1115, 1135, 1140, 1160, 1165, 1185, 1190, 1210, 1215, 1235, 1240, 1260, 1265, 1285, 1290, 1310, 1315, 1335, 1340, 1360, 1365, 1385, 1390, 1410, 1415, 1435, 1440, 1460, 1465, 1485, 1490, 1510, 1515, 1535, 1540, 1560, 1565, 1585, 1590, 1610, 1615, 1635, 1640, 1660, 1665, 1685, 1690, 1710, 1715], [136281340, 136297725, 132004603, 132004735, 129891069, 129890939, 129890812, 129841532, 127760892, 127711354, 127711229, 127694713, 125597560, 125614463, 125564408, 125613946, 123467770, 123451000, 123450742, 123417977, 123417721, 125531128, 121304441, 121320824, 123401212, 121320698, 121320438, 121270900, 121270773, 119174264, 121238135, 125481848, 119173880, 119124340, 119108087, 119107959, 117011062, 117010934, 117010676, 119173360, 117027192, 117060344, 116961268, 116977393, 114880887, 114880888, 116944759, 114880500, 114947320, 114831093, 114830835, 114830836, 114814321, 112734325, 112717687, 112734330, 114814198, 112733680, 112767486, 112684275, 112684537, 112668021, 112667765, 110587638, 110587382, 110570739, 110571001, 110570480, 110537845, 112634737, 110586734, 110521330, 114747888, 108474100, 108440560, 108424179, 108423921, 108423922, 108424184, 108440174, 110720248, 108440044, 108374514, 108374515, 106294129, 108374127, 106293874, 106293742, 108373870, 106277101, 106244464, 106244336, 106244078, 106293358, 108357622, 106227696, 104147570, 104147442, 104180208, 104130670, 104146925, 104130675, 104146797, 104146798, 106194412, 106210537, 104179956, 104081135, 102017393, 102033776, 104080751, 102033650, 102033390, 101983852, 101983725, 101983726, 101951087, 104064242, 102033002, 102033136, 101934576, 101934317, 99887088, 99870445, 99853805, 99837551, 99837295, 99854198, 104014958, 101950840, 101933543, 99804268, 99804010, 99804273, 99787885, 104014186]⟩

theorem exceptionalFormThreeSquarefreeCertificate_valid :
    exceptionalFormThreeSquarefreeCertificate.IsValid := by
  rw [exceptionalFormThreeSquarefreeCertificate]
  simp only [RegularExceptionalCertificate.IsValid, List.forall₂_cons,
    List.forall₂_nil_left_iff]
  repeat' apply And.intro
  all_goals first | rfl | decide

theorem exceptionalFormThree_representsSquarefreeNoncritical
    (hregular : RegularTernaryKind.oneTwoFive.RepresentsNonexceptions) :
    RepresentsSquarefreeNoncritical exceptionalFormThree := by
  apply exceptionalFormThreeSquarefreeCertificate.representsSquarefreeNoncritical
    exceptionalFormThreeSquarefreeCertificate_valid hregular
  exact exceptionalFormThree_represents_of_subtract


def exceptionalFormFourSquarefreeCertificate : RegularExceptionalCertificate :=
  ⟨exceptionalFormFour, 5, [], []⟩

theorem exceptionalFormFourSquarefreeCertificate_valid :
    exceptionalFormFourSquarefreeCertificate.IsValid := by
  decide

theorem exceptionalFormFour_representsSquarefreeNoncritical
    (hregular : RegularTernaryKind.oneTwoFive.RepresentsNonexceptions) :
    RepresentsSquarefreeNoncritical exceptionalFormFour := by
  apply exceptionalFormFourSquarefreeCertificate.representsSquarefreeNoncritical
    exceptionalFormFourSquarefreeCertificate_valid hregular
  exact exceptionalFormFour_represents_of_subtract


def exceptionalFormFiveSquarefreeCertificate : RegularExceptionalCertificate :=
  ⟨exceptionalFormFive, 670, [35, 40, 60, 65, 85, 90, 110, 115, 135, 140, 160, 165, 185, 190, 210, 215, 235, 240, 260, 265, 285, 290, 310, 315, 335, 340, 360, 365, 385, 390, 410, 415, 435, 440, 460, 465, 485, 490, 510, 515, 535, 540, 560, 565, 585, 590, 610, 615, 635, 640, 660, 665, 685, 690, 710, 715, 735, 740, 760, 765, 785, 790, 810, 815, 835, 840, 860, 865, 885, 890, 910, 915, 935, 940, 960, 965, 985, 990, 1010, 1015, 1035, 1040, 1060, 1065, 1085, 1090, 1110, 1115, 1135, 1140, 1160, 1165, 1185, 1190, 1210, 1215, 1235, 1240, 1260, 1265, 1285, 1290, 1310, 1315, 1335, 1340, 1360, 1365, 1385, 1390, 1410, 1415, 1435, 1440, 1460, 1465, 1485, 1490, 1510, 1515, 1535, 1540, 1560, 1565, 1585, 1590, 1610, 1615, 1635, 1640, 1660, 1665, 1685, 1690, 1710, 1715, 1735, 1740, 1760, 1765, 1785, 1790, 1810, 1815, 1835, 1840, 1860, 1865, 1885, 1890, 1910, 1915, 1935, 1940, 1960, 1965, 1985, 1990, 2010, 2015, 2035, 2040, 2060, 2065, 2085, 2090, 2110, 2115, 2135, 2140, 2160, 2165, 2185, 2190, 2210, 2215, 2235, 2240, 2260, 2265, 2285, 2290, 2310, 2315, 2335, 2340, 2360, 2365, 2385, 2390, 2410, 2415, 2435, 2440, 2460, 2465, 2485, 2490, 2510, 2515, 2535, 2540, 2560, 2565, 2585, 2590, 2610, 2615, 2635, 2640, 2660, 2665], [134184574, 134201346, 134151295, 132038014, 132004861, 132004733, 129891584, 129891456, 129907840, 129907708, 129857915, 129858047, 127744636, 129841273, 127744641, 129824890, 129824634, 129824635, 125598077, 125631231, 125597951, 125614463, 125564926, 125565056, 125564538, 123468159, 123467901, 123451520, 123451129, 123484283, 123418366, 125597308, 121338240, 121321728, 121321472, 121304829, 121304569, 121321083, 121304574, 121337728, 121271416, 121354240, 119174908, 119175040, 119158269, 119158139, 119158012, 121254518, 121271426, 119174263, 119174529, 119124858, 119125120, 117028477, 119124470, 117011836, 121237622, 117011841, 119107828, 117011191, 119091445, 117011196, 119091319, 117011846, 121220984, 114881788, 114881663, 114881402, 114864891, 114864892, 114864632, 116945272, 121188478, 114881018, 114881020, 112785151, 112751871, 112751612, 112735101, 112735102, 112751226, 112718459, 112801022, 112767741, 112718075, 112734589, 112717814, 112750972, 112685176, 110621821, 110621696, 110605053, 110588540, 110604796, 110605058, 112668278, 112684404, 110588027, 110587898, 110571384, 110571255, 110571256, 110571389, 108491902, 108475004, 108491907, 108474878, 108458233, 108458497, 108441723, 108441463, 108458110, 108425342, 108474362, 108424825, 108458243, 108424697, 108474235, 108440949, 108424830, 108392058, 106328314, 108507126, 106311673, 108391413, 106311678, 108375157, 108425352, 108374900, 106327669, 108391025, 106311028, 108358645, 106311033, 108358390, 108358258, 104214908, 104215040, 104182016, 104215301, 104165115, 104165116, 104181371, 104148602, 104231558, 104164991, 104148218, 104132091, 104131835, 104181895, 104132096, 104131446, 104147832, 102068605, 102068480, 102051706, 102035326, 102051711, 102018683, 104163952, 104164220, 102034680, 102001914, 102001784, 102001657, 102018691, 101985272, 104163696, 104081786, 102001269, 102034164, 101984755, 99955201, 99921789, 99921529, 99938434, 99921534, 99888376, 99872123, 99871995, 99921145, 99888253, 99855483, 99855224, 99871350, 99855098, 99854838, 99838711, 99838455, 99838456, 99954043, 99888000, 99838066, 97775229, 97774971, 97758457, 97742075, 97758462, 97791488, 99805300, 99838076, 97741562, 97741433, 97724917, 97708795, 97724922, 97724660, 99804790, 99788404, 97708149, 97708018, 97691766]⟩

theorem exceptionalFormFiveSquarefreeCertificate_valid :
    exceptionalFormFiveSquarefreeCertificate.IsValid := by
  rw [exceptionalFormFiveSquarefreeCertificate]
  simp only [RegularExceptionalCertificate.IsValid, List.forall₂_cons,
    List.forall₂_nil_left_iff]
  repeat' apply And.intro
  all_goals first | rfl | decide

theorem exceptionalFormFive_representsSquarefreeNoncritical
    (hregular : RegularTernaryKind.oneTwoFive.RepresentsNonexceptions) :
    RepresentsSquarefreeNoncritical exceptionalFormFive := by
  apply exceptionalFormFiveSquarefreeCertificate.representsSquarefreeNoncritical
    exceptionalFormFiveSquarefreeCertificate_valid hregular
  exact exceptionalFormFive_represents_of_subtract


def exceptionalFormSixSquarefreeCertificate : RegularExceptionalCertificate :=
  ⟨exceptionalFormSix, 830, [35, 40, 60, 65, 85, 90, 110, 115, 135, 140, 160, 165, 185, 190, 210, 215, 235, 240, 260, 265, 285, 290, 310, 315, 335, 340, 360, 365, 385, 390, 410, 415, 435, 440, 460, 465, 485, 490, 510, 515, 535, 540, 560, 565, 585, 590, 610, 615, 635, 640, 660, 665, 685, 690, 710, 715, 735, 740, 760, 765, 785, 790, 810, 815, 835, 840, 860, 865, 885, 890, 910, 915, 935, 940, 960, 965, 985, 990, 1010, 1015, 1035, 1040, 1060, 1065, 1085, 1090, 1110, 1115, 1135, 1140, 1160, 1165, 1185, 1190, 1210, 1215, 1235, 1240, 1260, 1265, 1285, 1290, 1310, 1315, 1335, 1340, 1360, 1365, 1385, 1390, 1410, 1415, 1435, 1440, 1460, 1465, 1485, 1490, 1510, 1515, 1535, 1540, 1560, 1565, 1585, 1590, 1610, 1615, 1635, 1640, 1660, 1665, 1685, 1690, 1710, 1715, 1735, 1740, 1760, 1765, 1785, 1790, 1810, 1815, 1835, 1840, 1860, 1865, 1885, 1890, 1910, 1915, 1935, 1940, 1960, 1965, 1985, 1990, 2010, 2015, 2035, 2040, 2060, 2065, 2085, 2090, 2110, 2115, 2135, 2140, 2160, 2165, 2185, 2190, 2210, 2215, 2235, 2240, 2260, 2265, 2285, 2290, 2310, 2315, 2335, 2340, 2360, 2365, 2385, 2390, 2410, 2415, 2435, 2440, 2460, 2465, 2485, 2490, 2510, 2515, 2535, 2540, 2560, 2565, 2585, 2590, 2610, 2615, 2635, 2640, 2660, 2665, 2685, 2690, 2710, 2715, 2735, 2740, 2760, 2765, 2785, 2790, 2810, 2815, 2835, 2840, 2860, 2865, 2885, 2890, 2910, 2915, 2935, 2940, 2960, 2965, 2985, 2990, 3010, 3015, 3035, 3040, 3060, 3065, 3085, 3090, 3110, 3115, 3135, 3140, 3160, 3165, 3185, 3190, 3210, 3215, 3235, 3240, 3260, 3265, 3285, 3290, 3310, 3315], [134168192, 134168064, 134151295, 134134781, 132021375, 132021245, 131988221, 134118014, 129891454, 129874944, 129858175, 129858305, 129857787, 129841273, 129841537, 129841278, 129857662, 127711354, 129808122, 127694713, 129841153, 127694718, 125581695, 125581436, 125564796, 125564797, 125581050, 125581051, 125597695, 125531642, 123468287, 125614468, 125515130, 123418234, 123417976, 123401722, 123401597, 123401336, 123434233, 125498234, 121304956, 121321468, 121288448, 121271803, 121287931, 121271808, 121287803, 121254776, 121304184, 121238393, 121255170, 121271813, 119158399, 119141756, 119141500, 121221496, 121237618, 119124729, 119124862, 119108348, 119107957, 119207548, 119107962, 121204598, 117011836, 119124215, 117011841, 119074804, 117011191, 119074678, 116961913, 121204080, 116961918, 119058556, 116961268, 119057906, 116961273, 119041652, 114881660, 121171058, 116928636, 114864762, 114831736, 114831868, 114831741, 114847862, 114848515, 121138290, 116960628, 114798583, 114798458, 114798197, 114848260, 114847610, 112768381, 112734842, 112701820, 112701950, 112701432, 112685049, 112684789, 112701305, 112668277, 112751492, 112668282, 112668152, 112651637, 112651769, 112651771, 112652030, 110588411, 112667766, 112700792, 110571511, 110571384, 110554872, 110555005, 110555135, 110521976, 112684154, 112618100, 110571261, 110505334, 110505206, 110504948, 110521984, 110555141, 112601720, 108458362, 108475134, 108425083, 108424953, 108408311, 108408443, 108391930, 108392060, 108391542, 108391543, 108375028, 108391415, 108375033, 108374903, 108374905, 108374642, 108391290, 108374512, 108342004, 108374517, 106295032, 108341617, 106295037, 108341622, 108325494, 108325235, 106245109, 108325109, 106245114, 108324850, 106294392, 108308852, 108341108, 108407026, 106211827, 108308207, 106211832, 108308079, 106295047, 108291952, 104148602, 104148472, 104131963, 104132093, 104115191, 104131576, 104115065, 104098678, 104098422, 104098423, 104082166, 104115199, 104082171, 104114549, 104081521, 104097906, 104065138, 104114422, 104065143, 104065013, 104048885, 104048757, 102002042, 104064622, 104048240, 101985142, 102018037, 101968632, 101968374, 101968375, 101968637, 104031600, 104081536, 101951604, 101951475, 101935352, 101934961, 101967992, 101934966, 104015222, 104047468, 101918842, 101918324, 101918192, 101901937, 99888763, 99855223, 99871868, 99838584, 99838585, 99822072, 99822073, 99855361, 99821685, 99854713, 99854974, 99821428, 99821560, 99837811, 99788531, 99821563, 99788665, 99772148, 99772018, 99788668, 99771761, 99788018, 99821045, 99788541, 99755379, 97741817, 99771508, 99755124, 97692022, 97691764, 97692027, 97675254, 97675255, 97674995, 99754606, 99738222, 97658484, 97658617, 97642228, 97642103, 97641842, 97674874, 99787378, 99738490, 97625329, 97657839, 97625334, 97641460, 97642110, 97608949, 99705720]⟩

theorem exceptionalFormSixSquarefreeCertificate_valid :
    exceptionalFormSixSquarefreeCertificate.IsValid := by
  rw [exceptionalFormSixSquarefreeCertificate]
  simp only [RegularExceptionalCertificate.IsValid, List.forall₂_cons,
    List.forall₂_nil_left_iff]
  repeat' apply And.intro
  all_goals first | rfl | decide

theorem exceptionalFormSix_representsSquarefreeNoncritical
    (hregular : RegularTernaryKind.oneTwoFive.RepresentsNonexceptions) :
    RepresentsSquarefreeNoncritical exceptionalFormSix := by
  apply exceptionalFormSixSquarefreeCertificate.representsSquarefreeNoncritical
    exceptionalFormSixSquarefreeCertificate_valid hregular
  exact exceptionalFormSix_represents_of_subtract

theorem exceptionalFormOne_representsSquarefreeNoncritical :
    RepresentsSquarefreeNoncritical exceptionalFormOne := by
  intro m hmpos _hsquarefree hnotcritical
  apply exceptionalFormOne_represents_every_other_positive m hmpos
  intro hm
  apply hnotcritical
  subst m
  norm_num [criticalValues]

theorem exceptionalTernaryCertificates_representsSquarefreeNoncritical
    (hregular : RegularTernaryKind.oneTwoFive.RepresentsNonexceptions) :
    ∀ certificate ∈ exceptionalTernaryCertificates,
      RepresentsSquarefreeNoncritical certificate.quaternaryForm := by
  intro certificate hcertificate
  obtain ⟨exceptional, hexceptional, hform, _hcritical⟩ :=
    exceptionalTernaryCertificate_has_matching_quaternary hcertificate
  simp only [exceptionalQuaternaryCertificates, List.mem_cons, List.not_mem_nil, or_false]
    at hexceptional
  rw [hform]
  rcases hexceptional with rfl | rfl | rfl | rfl | rfl | rfl
  · exact exceptionalFormOne_representsSquarefreeNoncritical
  · exact exceptionalFormTwo_representsSquarefreeNoncritical hregular
  · exact exceptionalFormThree_representsSquarefreeNoncritical hregular
  · exact exceptionalFormFour_representsSquarefreeNoncritical hregular
  · exact exceptionalFormFive_representsSquarefreeNoncritical hregular
  · exact exceptionalFormSix_representsSquarefreeNoncritical hregular

end Submission.Escalator
