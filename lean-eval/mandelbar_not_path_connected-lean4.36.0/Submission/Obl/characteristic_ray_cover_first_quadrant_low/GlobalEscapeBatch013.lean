import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.CriticalBallCertificate
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalEscapeData013

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_low

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalEscape1664 : ∀ c : ℂ, ‖c - (⟨((10157 / 32768) : ℚ), ((28149 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1664
  apply criticalBallCertificate_not_mem (P := ⟨374727159113335831527424, 1038514797861700336877568, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1665 : ∀ c : ℂ, ‖c - (⟨((10157 / 32768) : ℚ), ((28151 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1665
  apply criticalBallCertificate_not_mem (P := ⟨374727159113335831527424, 1038588584837995175084032, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1666 : ∀ c : ℂ, ‖c - (⟨((10159 / 32768) : ℚ), ((28149 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1666
  apply criticalBallCertificate_not_mem (P := ⟨374800946089630669733888, 1038514797861700336877568, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1667 : ∀ c : ℂ, ‖c - (⟨((10159 / 32768) : ℚ), ((28151 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1667
  apply criticalBallCertificate_not_mem (P := ⟨374800946089630669733888, 1038588584837995175084032, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1668 : ∀ c : ℂ, ‖c - (⟨((10161 / 32768) : ℚ), ((28141 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1668
  apply criticalBallCertificate_not_mem (P := ⟨374874733065925507940352, 1038219649956520984051712, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1669 : ∀ c : ℂ, ‖c - (⟨((10161 / 32768) : ℚ), ((28143 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1669
  apply criticalBallCertificate_not_mem (P := ⟨374874733065925507940352, 1038293436932815822258176, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1670 : ∀ c : ℂ, ‖c - (⟨((10163 / 32768) : ℚ), ((28143 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1670
  apply criticalBallCertificate_not_mem (P := ⟨374948520042220346146816, 1038293436932815822258176, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1671 : ∀ c : ℂ, ‖c - (⟨((10161 / 32768) : ℚ), ((28145 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1671
  apply criticalBallCertificate_not_mem (P := ⟨374874733065925507940352, 1038367223909110660464640, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1672 : ∀ c : ℂ, ‖c - (⟨((10161 / 32768) : ℚ), ((28147 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1672
  apply criticalBallCertificate_not_mem (P := ⟨374874733065925507940352, 1038441010885405498671104, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1673 : ∀ c : ℂ, ‖c - (⟨((10163 / 32768) : ℚ), ((28145 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1673
  apply criticalBallCertificate_not_mem (P := ⟨374948520042220346146816, 1038367223909110660464640, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1674 : ∀ c : ℂ, ‖c - (⟨((10163 / 32768) : ℚ), ((28147 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1674
  apply criticalBallCertificate_not_mem (P := ⟨374948520042220346146816, 1038441010885405498671104, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1675 : ∀ c : ℂ, ‖c - (⟨((10161 / 32768) : ℚ), ((28149 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1675
  apply criticalBallCertificate_not_mem (P := ⟨374874733065925507940352, 1038514797861700336877568, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1676 : ∀ c : ℂ, ‖c - (⟨((10161 / 32768) : ℚ), ((28151 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1676
  apply criticalBallCertificate_not_mem (P := ⟨374874733065925507940352, 1038588584837995175084032, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1677 : ∀ c : ℂ, ‖c - (⟨((10163 / 32768) : ℚ), ((28149 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1677
  apply criticalBallCertificate_not_mem (P := ⟨374948520042220346146816, 1038514797861700336877568, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1678 : ∀ c : ℂ, ‖c - (⟨((10163 / 32768) : ℚ), ((28151 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1678
  apply criticalBallCertificate_not_mem (P := ⟨374948520042220346146816, 1038588584837995175084032, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1679 : ∀ c : ℂ, ‖c - (⟨((10165 / 32768) : ℚ), ((28145 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1679
  apply criticalBallCertificate_not_mem (P := ⟨375022307018515184353280, 1038367223909110660464640, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1680 : ∀ c : ℂ, ‖c - (⟨((10165 / 32768) : ℚ), ((28147 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1680
  apply criticalBallCertificate_not_mem (P := ⟨375022307018515184353280, 1038441010885405498671104, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1681 : ∀ c : ℂ, ‖c - (⟨((10167 / 32768) : ℚ), ((28147 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1681
  apply criticalBallCertificate_not_mem (P := ⟨375096093994810022559744, 1038441010885405498671104, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1682 : ∀ c : ℂ, ‖c - (⟨((10165 / 32768) : ℚ), ((28149 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1682
  apply criticalBallCertificate_not_mem (P := ⟨375022307018515184353280, 1038514797861700336877568, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1683 : ∀ c : ℂ, ‖c - (⟨((10165 / 32768) : ℚ), ((28151 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1683
  apply criticalBallCertificate_not_mem (P := ⟨375022307018515184353280, 1038588584837995175084032, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1684 : ∀ c : ℂ, ‖c - (⟨((10167 / 32768) : ℚ), ((28149 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1684
  apply criticalBallCertificate_not_mem (P := ⟨375096093994810022559744, 1038514797861700336877568, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1685 : ∀ c : ℂ, ‖c - (⟨((10167 / 32768) : ℚ), ((28151 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1685
  apply criticalBallCertificate_not_mem (P := ⟨375096093994810022559744, 1038588584837995175084032, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1686 : ∀ c : ℂ, ‖c - (⟨((10161 / 32768) : ℚ), ((28153 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1686
  apply criticalBallCertificate_not_mem (P := ⟨374874733065925507940352, 1038662371814290013290496, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1687 : ∀ c : ℂ, ‖c - (⟨((10161 / 32768) : ℚ), ((28155 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1687
  apply criticalBallCertificate_not_mem (P := ⟨374874733065925507940352, 1038736158790584851496960, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1688 : ∀ c : ℂ, ‖c - (⟨((10163 / 32768) : ℚ), ((28153 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1688
  apply criticalBallCertificate_not_mem (P := ⟨374948520042220346146816, 1038662371814290013290496, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1689 : ∀ c : ℂ, ‖c - (⟨((10163 / 32768) : ℚ), ((28155 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1689
  apply criticalBallCertificate_not_mem (P := ⟨374948520042220346146816, 1038736158790584851496960, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1690 : ∀ c : ℂ, ‖c - (⟨((10165 / 32768) : ℚ), ((28153 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1690
  apply criticalBallCertificate_not_mem (P := ⟨375022307018515184353280, 1038662371814290013290496, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1691 : ∀ c : ℂ, ‖c - (⟨((10165 / 32768) : ℚ), ((28155 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1691
  apply criticalBallCertificate_not_mem (P := ⟨375022307018515184353280, 1038736158790584851496960, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1692 : ∀ c : ℂ, ‖c - (⟨((10167 / 32768) : ℚ), ((28153 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1692
  apply criticalBallCertificate_not_mem (P := ⟨375096093994810022559744, 1038662371814290013290496, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1693 : ∀ c : ℂ, ‖c - (⟨((10167 / 32768) : ℚ), ((28155 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1693
  apply criticalBallCertificate_not_mem (P := ⟨375096093994810022559744, 1038736158790584851496960, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1694 : ∀ c : ℂ, ‖c - (⟨((10165 / 32768) : ℚ), ((28157 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1694
  apply criticalBallCertificate_not_mem (P := ⟨375022307018515184353280, 1038809945766879689703424, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1695 : ∀ c : ℂ, ‖c - (⟨((10165 / 32768) : ℚ), ((28159 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1695
  apply criticalBallCertificate_not_mem (P := ⟨375022307018515184353280, 1038883732743174527909888, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1696 : ∀ c : ℂ, ‖c - (⟨((10167 / 32768) : ℚ), ((28157 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1696
  apply criticalBallCertificate_not_mem (P := ⟨375096093994810022559744, 1038809945766879689703424, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1697 : ∀ c : ℂ, ‖c - (⟨((10167 / 32768) : ℚ), ((28159 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1697
  apply criticalBallCertificate_not_mem (P := ⟨375096093994810022559744, 1038883732743174527909888, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1698 : ∀ c : ℂ, ‖c - (⟨((10169 / 32768) : ℚ), ((28153 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1698
  apply criticalBallCertificate_not_mem (P := ⟨375169880971104860766208, 1038662371814290013290496, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1699 : ∀ c : ℂ, ‖c - (⟨((10169 / 32768) : ℚ), ((28155 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1699
  apply criticalBallCertificate_not_mem (P := ⟨375169880971104860766208, 1038736158790584851496960, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1700 : ∀ c : ℂ, ‖c - (⟨((10171 / 32768) : ℚ), ((28153 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1700
  apply criticalBallCertificate_not_mem (P := ⟨375243667947399698972672, 1038662371814290013290496, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1701 : ∀ c : ℂ, ‖c - (⟨((10171 / 32768) : ℚ), ((28155 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1701
  apply criticalBallCertificate_not_mem (P := ⟨375243667947399698972672, 1038736158790584851496960, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1702 : ∀ c : ℂ, ‖c - (⟨((10169 / 32768) : ℚ), ((28157 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1702
  apply criticalBallCertificate_not_mem (P := ⟨375169880971104860766208, 1038809945766879689703424, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1703 : ∀ c : ℂ, ‖c - (⟨((10169 / 32768) : ℚ), ((28159 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1703
  apply criticalBallCertificate_not_mem (P := ⟨375169880971104860766208, 1038883732743174527909888, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1704 : ∀ c : ℂ, ‖c - (⟨((10171 / 32768) : ℚ), ((28157 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1704
  apply criticalBallCertificate_not_mem (P := ⟨375243667947399698972672, 1038809945766879689703424, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1705 : ∀ c : ℂ, ‖c - (⟨((10171 / 32768) : ℚ), ((28159 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1705
  apply criticalBallCertificate_not_mem (P := ⟨375243667947399698972672, 1038883732743174527909888, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1706 : ∀ c : ℂ, ‖c - (⟨((153 / 512) : ℚ), ((443 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1706
  apply criticalBallCertificate_not_mem (P := ⟨361261035939527858847744, 1046004175955626414833664, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1707 : ∀ c : ℂ, ‖c - (⟨((153 / 512) : ℚ), ((445 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1707
  apply criticalBallCertificate_not_mem (P := ⟨361261035939527858847744, 1050726542438496060047360, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1708 : ∀ c : ℂ, ‖c - (⟨((153 / 512) : ℚ), ((447 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1708
  apply criticalBallCertificate_not_mem (P := ⟨361261035939527858847744, 1055448908921365705261056, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1709 : ∀ c : ℂ, ‖c - (⟨((155 / 512) : ℚ), ((445 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1709
  apply criticalBallCertificate_not_mem (P := ⟨365983402422397504061440, 1050726542438496060047360, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1710 : ∀ c : ℂ, ‖c - (⟨((155 / 512) : ℚ), ((447 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1710
  apply criticalBallCertificate_not_mem (P := ⟨365983402422397504061440, 1055448908921365705261056, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1711 : ∀ c : ℂ, ‖c - (⟨((313 / 1024) : ℚ), ((885 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1711
  apply criticalBallCertificate_not_mem (P := ⟨369525177284549737971712, 1044823584334909003530240, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1712 : ∀ c : ℂ, ‖c - (⟨((313 / 1024) : ℚ), ((887 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1712
  apply criticalBallCertificate_not_mem (P := ⟨369525177284549737971712, 1047184767576343826137088, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1713 : ∀ c : ℂ, ‖c - (⟨((315 / 1024) : ℚ), ((887 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1713
  apply criticalBallCertificate_not_mem (P := ⟨371886360525984560578560, 1047184767576343826137088, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1714 : ∀ c : ℂ, ‖c - (⟨((10165 / 32768) : ℚ), ((28161 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1714
  apply criticalBallCertificate_not_mem (P := ⟨375022307018515184353280, 1038957519719469366116352, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1715 : ∀ c : ℂ, ‖c - (⟨((10165 / 32768) : ℚ), ((28163 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1715
  apply criticalBallCertificate_not_mem (P := ⟨375022307018515184353280, 1039031306695764204322816, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1716 : ∀ c : ℂ, ‖c - (⟨((10167 / 32768) : ℚ), ((28161 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1716
  apply criticalBallCertificate_not_mem (P := ⟨375096093994810022559744, 1038957519719469366116352, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1717 : ∀ c : ℂ, ‖c - (⟨((10167 / 32768) : ℚ), ((28163 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1717
  apply criticalBallCertificate_not_mem (P := ⟨375096093994810022559744, 1039031306695764204322816, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1718 : ∀ c : ℂ, ‖c - (⟨((10169 / 32768) : ℚ), ((28161 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1718
  apply criticalBallCertificate_not_mem (P := ⟨375169880971104860766208, 1038957519719469366116352, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1719 : ∀ c : ℂ, ‖c - (⟨((10169 / 32768) : ℚ), ((28163 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1719
  apply criticalBallCertificate_not_mem (P := ⟨375169880971104860766208, 1039031306695764204322816, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1720 : ∀ c : ℂ, ‖c - (⟨((10171 / 32768) : ℚ), ((28161 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1720
  apply criticalBallCertificate_not_mem (P := ⟨375243667947399698972672, 1038957519719469366116352, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1721 : ∀ c : ℂ, ‖c - (⟨((10171 / 32768) : ℚ), ((28163 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1721
  apply criticalBallCertificate_not_mem (P := ⟨375243667947399698972672, 1039031306695764204322816, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1722 : ∀ c : ℂ, ‖c - (⟨((10169 / 32768) : ℚ), ((14083 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1722
  apply criticalBallCertificate_not_mem (P := ⟨375169880971104860766208, 1039141987160206461632512, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1723 : ∀ c : ℂ, ‖c - (⟨((10171 / 32768) : ℚ), ((14083 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1723
  apply criticalBallCertificate_not_mem (P := ⟨375243667947399698972672, 1039141987160206461632512, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1724 : ∀ c : ℂ, ‖c - (⟨((10173 / 32768) : ℚ), ((28161 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1724
  apply criticalBallCertificate_not_mem (P := ⟨375317454923694537179136, 1038957519719469366116352, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1725 : ∀ c : ℂ, ‖c - (⟨((10173 / 32768) : ℚ), ((28163 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1725
  apply criticalBallCertificate_not_mem (P := ⟨375317454923694537179136, 1039031306695764204322816, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1726 : ∀ c : ℂ, ‖c - (⟨((10175 / 32768) : ℚ), ((28161 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1726
  apply criticalBallCertificate_not_mem (P := ⟨375391241899989375385600, 1038957519719469366116352, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1727 : ∀ c : ℂ, ‖c - (⟨((10175 / 32768) : ℚ), ((28163 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1727
  apply criticalBallCertificate_not_mem (P := ⟨375391241899989375385600, 1039031306695764204322816, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1728 : ∀ c : ℂ, ‖c - (⟨((10173 / 32768) : ℚ), ((14083 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1728
  apply criticalBallCertificate_not_mem (P := ⟨375317454923694537179136, 1039141987160206461632512, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1729 : ∀ c : ℂ, ‖c - (⟨((10175 / 32768) : ℚ), ((14083 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1729
  apply criticalBallCertificate_not_mem (P := ⟨375391241899989375385600, 1039141987160206461632512, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1730 : ∀ c : ℂ, ‖c - (⟨((10173 / 32768) : ℚ), ((14085 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1730
  apply criticalBallCertificate_not_mem (P := ⟨375317454923694537179136, 1039289561112796138045440, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1731 : ∀ c : ℂ, ‖c - (⟨((10175 / 32768) : ℚ), ((14085 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1731
  apply criticalBallCertificate_not_mem (P := ⟨375391241899989375385600, 1039289561112796138045440, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1732 : ∀ c : ℂ, ‖c - (⟨((10173 / 32768) : ℚ), ((14087 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1732
  apply criticalBallCertificate_not_mem (P := ⟨375317454923694537179136, 1039437135065385814458368, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1733 : ∀ c : ℂ, ‖c - (⟨((10175 / 32768) : ℚ), ((14087 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1733
  apply criticalBallCertificate_not_mem (P := ⟨375391241899989375385600, 1039437135065385814458368, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1734 : ∀ c : ℂ, ‖c - (⟨((10177 / 32768) : ℚ), ((14083 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1734
  apply criticalBallCertificate_not_mem (P := ⟨375465028876284213592064, 1039141987160206461632512, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1735 : ∀ c : ℂ, ‖c - (⟨((10179 / 32768) : ℚ), ((28165 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1735
  apply criticalBallCertificate_not_mem (P := ⟨375538815852579051798528, 1039105093672059042529280, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1736 : ∀ c : ℂ, ‖c - (⟨((10179 / 32768) : ℚ), ((28167 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1736
  apply criticalBallCertificate_not_mem (P := ⟨375538815852579051798528, 1039178880648353880735744, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1737 : ∀ c : ℂ, ‖c - (⟨((10177 / 32768) : ℚ), ((14085 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1737
  apply criticalBallCertificate_not_mem (P := ⟨375465028876284213592064, 1039289561112796138045440, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1738 : ∀ c : ℂ, ‖c - (⟨((10179 / 32768) : ℚ), ((14085 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1738
  apply criticalBallCertificate_not_mem (P := ⟨375538815852579051798528, 1039289561112796138045440, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1739 : ∀ c : ℂ, ‖c - (⟨((10177 / 32768) : ℚ), ((14087 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1739
  apply criticalBallCertificate_not_mem (P := ⟨375465028876284213592064, 1039437135065385814458368, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1740 : ∀ c : ℂ, ‖c - (⟨((10179 / 32768) : ℚ), ((14087 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1740
  apply criticalBallCertificate_not_mem (P := ⟨375538815852579051798528, 1039437135065385814458368, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1741 : ∀ c : ℂ, ‖c - (⟨((10181 / 32768) : ℚ), ((14087 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1741
  apply criticalBallCertificate_not_mem (P := ⟨375612602828873890004992, 1039437135065385814458368, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1742 : ∀ c : ℂ, ‖c - (⟨((10183 / 32768) : ℚ), ((14087 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1742
  apply criticalBallCertificate_not_mem (P := ⟨375686389805168728211456, 1039437135065385814458368, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1743 : ∀ c : ℂ, ‖c - (⟨((10177 / 32768) : ℚ), ((14089 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1743
  apply criticalBallCertificate_not_mem (P := ⟨375465028876284213592064, 1039584709017975490871296, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1744 : ∀ c : ℂ, ‖c - (⟨((10179 / 32768) : ℚ), ((14089 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1744
  apply criticalBallCertificate_not_mem (P := ⟨375538815852579051798528, 1039584709017975490871296, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1745 : ∀ c : ℂ, ‖c - (⟨((10181 / 32768) : ℚ), ((14089 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1745
  apply criticalBallCertificate_not_mem (P := ⟨375612602828873890004992, 1039584709017975490871296, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1746 : ∀ c : ℂ, ‖c - (⟨((10183 / 32768) : ℚ), ((14089 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1746
  apply criticalBallCertificate_not_mem (P := ⟨375686389805168728211456, 1039584709017975490871296, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1747 : ∀ c : ℂ, ‖c - (⟨((10181 / 32768) : ℚ), ((14091 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1747
  apply criticalBallCertificate_not_mem (P := ⟨375612602828873890004992, 1039732282970565167284224, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1748 : ∀ c : ℂ, ‖c - (⟨((10183 / 32768) : ℚ), ((14091 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1748
  apply criticalBallCertificate_not_mem (P := ⟨375686389805168728211456, 1039732282970565167284224, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1749 : ∀ c : ℂ, ‖c - (⟨((10181 / 32768) : ℚ), ((14093 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1749
  apply criticalBallCertificate_not_mem (P := ⟨375612602828873890004992, 1039879856923154843697152, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1750 : ∀ c : ℂ, ‖c - (⟨((10183 / 32768) : ℚ), ((14093 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1750
  apply criticalBallCertificate_not_mem (P := ⟨375686389805168728211456, 1039879856923154843697152, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1751 : ∀ c : ℂ, ‖c - (⟨((10185 / 32768) : ℚ), ((14089 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1751
  apply criticalBallCertificate_not_mem (P := ⟨375760176781463566417920, 1039584709017975490871296, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1752 : ∀ c : ℂ, ‖c - (⟨((10187 / 32768) : ℚ), ((14089 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1752
  apply criticalBallCertificate_not_mem (P := ⟨375833963757758404624384, 1039584709017975490871296, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1753 : ∀ c : ℂ, ‖c - (⟨((5093 / 16384) : ℚ), ((14091 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1753
  apply criticalBallCertificate_not_mem (P := ⟨375797070269610985521152, 1039732282970565167284224, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1754 : ∀ c : ℂ, ‖c - (⟨((5095 / 16384) : ℚ), ((14091 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1754
  apply criticalBallCertificate_not_mem (P := ⟨375944644222200661934080, 1039732282970565167284224, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1755 : ∀ c : ℂ, ‖c - (⟨((5093 / 16384) : ℚ), ((14093 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1755
  apply criticalBallCertificate_not_mem (P := ⟨375797070269610985521152, 1039879856923154843697152, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1756 : ∀ c : ℂ, ‖c - (⟨((5093 / 16384) : ℚ), ((14095 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1756
  apply criticalBallCertificate_not_mem (P := ⟨375797070269610985521152, 1040027430875744520110080, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1757 : ∀ c : ℂ, ‖c - (⟨((5095 / 16384) : ℚ), ((14093 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1757
  apply criticalBallCertificate_not_mem (P := ⟨375944644222200661934080, 1039879856923154843697152, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1758 : ∀ c : ℂ, ‖c - (⟨((5095 / 16384) : ℚ), ((14095 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1758
  apply criticalBallCertificate_not_mem (P := ⟨375944644222200661934080, 1040027430875744520110080, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1759 : ∀ c : ℂ, ‖c - (⟨((5097 / 16384) : ℚ), ((14093 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1759
  apply criticalBallCertificate_not_mem (P := ⟨376092218174790338347008, 1039879856923154843697152, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1760 : ∀ c : ℂ, ‖c - (⟨((5097 / 16384) : ℚ), ((14095 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1760
  apply criticalBallCertificate_not_mem (P := ⟨376092218174790338347008, 1040027430875744520110080, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1761 : ∀ c : ℂ, ‖c - (⟨((5099 / 16384) : ℚ), ((14093 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1761
  apply criticalBallCertificate_not_mem (P := ⟨376239792127380014759936, 1039879856923154843697152, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1762 : ∀ c : ℂ, ‖c - (⟨((5099 / 16384) : ℚ), ((14095 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1762
  apply criticalBallCertificate_not_mem (P := ⟨376239792127380014759936, 1040027430875744520110080, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1763 : ∀ c : ℂ, ‖c - (⟨((5093 / 16384) : ℚ), ((14097 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1763
  apply criticalBallCertificate_not_mem (P := ⟨375797070269610985521152, 1040175004828334196523008, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1764 : ∀ c : ℂ, ‖c - (⟨((5093 / 16384) : ℚ), ((14099 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1764
  apply criticalBallCertificate_not_mem (P := ⟨375797070269610985521152, 1040322578780923872935936, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1765 : ∀ c : ℂ, ‖c - (⟨((5095 / 16384) : ℚ), ((14097 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1765
  apply criticalBallCertificate_not_mem (P := ⟨375944644222200661934080, 1040175004828334196523008, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1766 : ∀ c : ℂ, ‖c - (⟨((5095 / 16384) : ℚ), ((14099 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1766
  apply criticalBallCertificate_not_mem (P := ⟨375944644222200661934080, 1040322578780923872935936, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1767 : ∀ c : ℂ, ‖c - (⟨((5093 / 16384) : ℚ), ((14101 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1767
  apply criticalBallCertificate_not_mem (P := ⟨375797070269610985521152, 1040470152733513549348864, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1768 : ∀ c : ℂ, ‖c - (⟨((5093 / 16384) : ℚ), ((14103 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1768
  apply criticalBallCertificate_not_mem (P := ⟨375797070269610985521152, 1040617726686103225761792, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1769 : ∀ c : ℂ, ‖c - (⟨((5095 / 16384) : ℚ), ((14101 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1769
  apply criticalBallCertificate_not_mem (P := ⟨375944644222200661934080, 1040470152733513549348864, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1770 : ∀ c : ℂ, ‖c - (⟨((5095 / 16384) : ℚ), ((14103 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1770
  apply criticalBallCertificate_not_mem (P := ⟨375944644222200661934080, 1040617726686103225761792, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1771 : ∀ c : ℂ, ‖c - (⟨((5097 / 16384) : ℚ), ((14097 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1771
  apply criticalBallCertificate_not_mem (P := ⟨376092218174790338347008, 1040175004828334196523008, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1772 : ∀ c : ℂ, ‖c - (⟨((5097 / 16384) : ℚ), ((14099 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1772
  apply criticalBallCertificate_not_mem (P := ⟨376092218174790338347008, 1040322578780923872935936, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1773 : ∀ c : ℂ, ‖c - (⟨((5099 / 16384) : ℚ), ((14097 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1773
  apply criticalBallCertificate_not_mem (P := ⟨376239792127380014759936, 1040175004828334196523008, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1774 : ∀ c : ℂ, ‖c - (⟨((5099 / 16384) : ℚ), ((14099 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1774
  apply criticalBallCertificate_not_mem (P := ⟨376239792127380014759936, 1040322578780923872935936, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1775 : ∀ c : ℂ, ‖c - (⟨((5097 / 16384) : ℚ), ((14101 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1775
  apply criticalBallCertificate_not_mem (P := ⟨376092218174790338347008, 1040470152733513549348864, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1776 : ∀ c : ℂ, ‖c - (⟨((5097 / 16384) : ℚ), ((14103 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1776
  apply criticalBallCertificate_not_mem (P := ⟨376092218174790338347008, 1040617726686103225761792, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1777 : ∀ c : ℂ, ‖c - (⟨((5099 / 16384) : ℚ), ((14101 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1777
  apply criticalBallCertificate_not_mem (P := ⟨376239792127380014759936, 1040470152733513549348864, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1778 : ∀ c : ℂ, ‖c - (⟨((5099 / 16384) : ℚ), ((14103 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1778
  apply criticalBallCertificate_not_mem (P := ⟨376239792127380014759936, 1040617726686103225761792, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1779 : ∀ c : ℂ, ‖c - (⟨((5101 / 16384) : ℚ), ((14097 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1779
  apply criticalBallCertificate_not_mem (P := ⟨376387366079969691172864, 1040175004828334196523008, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1780 : ∀ c : ℂ, ‖c - (⟨((5101 / 16384) : ℚ), ((14099 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1780
  apply criticalBallCertificate_not_mem (P := ⟨376387366079969691172864, 1040322578780923872935936, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1781 : ∀ c : ℂ, ‖c - (⟨((5103 / 16384) : ℚ), ((14097 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1781
  apply criticalBallCertificate_not_mem (P := ⟨376534940032559367585792, 1040175004828334196523008, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1782 : ∀ c : ℂ, ‖c - (⟨((5103 / 16384) : ℚ), ((14099 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1782
  apply criticalBallCertificate_not_mem (P := ⟨376534940032559367585792, 1040322578780923872935936, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1783 : ∀ c : ℂ, ‖c - (⟨((5101 / 16384) : ℚ), ((14101 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1783
  apply criticalBallCertificate_not_mem (P := ⟨376387366079969691172864, 1040470152733513549348864, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1784 : ∀ c : ℂ, ‖c - (⟨((5101 / 16384) : ℚ), ((14103 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1784
  apply criticalBallCertificate_not_mem (P := ⟨376387366079969691172864, 1040617726686103225761792, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1785 : ∀ c : ℂ, ‖c - (⟨((5103 / 16384) : ℚ), ((14101 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1785
  apply criticalBallCertificate_not_mem (P := ⟨376534940032559367585792, 1040470152733513549348864, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1786 : ∀ c : ℂ, ‖c - (⟨((5103 / 16384) : ℚ), ((14103 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1786
  apply criticalBallCertificate_not_mem (P := ⟨376534940032559367585792, 1040617726686103225761792, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1787 : ∀ c : ℂ, ‖c - (⟨((5097 / 16384) : ℚ), ((14105 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1787
  apply criticalBallCertificate_not_mem (P := ⟨376092218174790338347008, 1040765300638692902174720, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1788 : ∀ c : ℂ, ‖c - (⟨((5097 / 16384) : ℚ), ((14107 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1788
  apply criticalBallCertificate_not_mem (P := ⟨376092218174790338347008, 1040912874591282578587648, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1789 : ∀ c : ℂ, ‖c - (⟨((5099 / 16384) : ℚ), ((14105 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1789
  apply criticalBallCertificate_not_mem (P := ⟨376239792127380014759936, 1040765300638692902174720, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1790 : ∀ c : ℂ, ‖c - (⟨((5099 / 16384) : ℚ), ((14107 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1790
  apply criticalBallCertificate_not_mem (P := ⟨376239792127380014759936, 1040912874591282578587648, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1791 : ∀ c : ℂ, ‖c - (⟨((5101 / 16384) : ℚ), ((14105 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1791
  apply criticalBallCertificate_not_mem (P := ⟨376387366079969691172864, 1040765300638692902174720, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

end Submission.Obl.characteristic_ray_cover_first_quadrant_low
