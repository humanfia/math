import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.CriticalBallCertificate
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalEscapeData014

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_low

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalEscape1792 : ∀ c : ℂ, ‖c - (⟨((5101 / 16384) : ℚ), ((14107 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1792
  apply criticalBallCertificate_not_mem (P := ⟨376387366079969691172864, 1040912874591282578587648, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1793 : ∀ c : ℂ, ‖c - (⟨((5103 / 16384) : ℚ), ((14105 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1793
  apply criticalBallCertificate_not_mem (P := ⟨376534940032559367585792, 1040765300638692902174720, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1794 : ∀ c : ℂ, ‖c - (⟨((5103 / 16384) : ℚ), ((14107 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1794
  apply criticalBallCertificate_not_mem (P := ⟨376534940032559367585792, 1040912874591282578587648, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1795 : ∀ c : ℂ, ‖c - (⟨((5101 / 16384) : ℚ), ((14109 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1795
  apply criticalBallCertificate_not_mem (P := ⟨376387366079969691172864, 1041060448543872255000576, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1796 : ∀ c : ℂ, ‖c - (⟨((5101 / 16384) : ℚ), ((14111 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1796
  apply criticalBallCertificate_not_mem (P := ⟨376387366079969691172864, 1041208022496461931413504, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1797 : ∀ c : ℂ, ‖c - (⟨((5103 / 16384) : ℚ), ((14109 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1797
  apply criticalBallCertificate_not_mem (P := ⟨376534940032559367585792, 1041060448543872255000576, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1798 : ∀ c : ℂ, ‖c - (⟨((5103 / 16384) : ℚ), ((14111 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1798
  apply criticalBallCertificate_not_mem (P := ⟨376534940032559367585792, 1041208022496461931413504, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1799 : ∀ c : ℂ, ‖c - (⟨((5105 / 16384) : ℚ), ((14105 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1799
  apply criticalBallCertificate_not_mem (P := ⟨376682513985149043998720, 1040765300638692902174720, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1800 : ∀ c : ℂ, ‖c - (⟨((5105 / 16384) : ℚ), ((14107 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1800
  apply criticalBallCertificate_not_mem (P := ⟨376682513985149043998720, 1040912874591282578587648, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1801 : ∀ c : ℂ, ‖c - (⟨((5107 / 16384) : ℚ), ((14105 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1801
  apply criticalBallCertificate_not_mem (P := ⟨376830087937738720411648, 1040765300638692902174720, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1802 : ∀ c : ℂ, ‖c - (⟨((5107 / 16384) : ℚ), ((14107 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1802
  apply criticalBallCertificate_not_mem (P := ⟨376830087937738720411648, 1040912874591282578587648, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1803 : ∀ c : ℂ, ‖c - (⟨((5105 / 16384) : ℚ), ((14109 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1803
  apply criticalBallCertificate_not_mem (P := ⟨376682513985149043998720, 1041060448543872255000576, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1804 : ∀ c : ℂ, ‖c - (⟨((5105 / 16384) : ℚ), ((14111 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1804
  apply criticalBallCertificate_not_mem (P := ⟨376682513985149043998720, 1041208022496461931413504, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1805 : ∀ c : ℂ, ‖c - (⟨((5107 / 16384) : ℚ), ((14109 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1805
  apply criticalBallCertificate_not_mem (P := ⟨376830087937738720411648, 1041060448543872255000576, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1806 : ∀ c : ℂ, ‖c - (⟨((5107 / 16384) : ℚ), ((14111 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1806
  apply criticalBallCertificate_not_mem (P := ⟨376830087937738720411648, 1041208022496461931413504, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1807 : ∀ c : ℂ, ‖c - (⟨((5101 / 16384) : ℚ), ((7057 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1807
  apply criticalBallCertificate_not_mem (P := ⟨376387366079969691172864, 1041429383425346446032896, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1808 : ∀ c : ℂ, ‖c - (⟨((5103 / 16384) : ℚ), ((7057 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1808
  apply criticalBallCertificate_not_mem (P := ⟨376534940032559367585792, 1041429383425346446032896, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1809 : ∀ c : ℂ, ‖c - (⟨((5105 / 16384) : ℚ), ((7057 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1809
  apply criticalBallCertificate_not_mem (P := ⟨376682513985149043998720, 1041429383425346446032896, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1810 : ∀ c : ℂ, ‖c - (⟨((5107 / 16384) : ℚ), ((7057 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1810
  apply criticalBallCertificate_not_mem (P := ⟨376830087937738720411648, 1041429383425346446032896, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1811 : ∀ c : ℂ, ‖c - (⟨((5105 / 16384) : ℚ), ((7059 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1811
  apply criticalBallCertificate_not_mem (P := ⟨376682513985149043998720, 1041724531330525798858752, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1812 : ∀ c : ℂ, ‖c - (⟨((5107 / 16384) : ℚ), ((7059 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1812
  apply criticalBallCertificate_not_mem (P := ⟨376830087937738720411648, 1041724531330525798858752, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1813 : ∀ c : ℂ, ‖c - (⟨((5109 / 16384) : ℚ), ((7057 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1813
  apply criticalBallCertificate_not_mem (P := ⟨376977661890328396824576, 1041429383425346446032896, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1814 : ∀ c : ℂ, ‖c - (⟨((5111 / 16384) : ℚ), ((7057 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1814
  apply criticalBallCertificate_not_mem (P := ⟨377125235842918073237504, 1041429383425346446032896, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1815 : ∀ c : ℂ, ‖c - (⟨((5109 / 16384) : ℚ), ((7059 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1815
  apply criticalBallCertificate_not_mem (P := ⟨376977661890328396824576, 1041724531330525798858752, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1816 : ∀ c : ℂ, ‖c - (⟨((5111 / 16384) : ℚ), ((7059 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1816
  apply criticalBallCertificate_not_mem (P := ⟨377125235842918073237504, 1041724531330525798858752, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1817 : ∀ c : ℂ, ‖c - (⟨((2553 / 8192) : ℚ), ((7061 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1817
  apply criticalBallCertificate_not_mem (P := ⟨376756300961443882205184, 1042019679235705151684608, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1818 : ∀ c : ℂ, ‖c - (⟨((2553 / 8192) : ℚ), ((7063 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1818
  apply criticalBallCertificate_not_mem (P := ⟨376756300961443882205184, 1042314827140884504510464, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1819 : ∀ c : ℂ, ‖c - (⟨((2555 / 8192) : ℚ), ((7061 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1819
  apply criticalBallCertificate_not_mem (P := ⟨377051448866623235031040, 1042019679235705151684608, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1820 : ∀ c : ℂ, ‖c - (⟨((2555 / 8192) : ℚ), ((7063 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1820
  apply criticalBallCertificate_not_mem (P := ⟨377051448866623235031040, 1042314827140884504510464, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1821 : ∀ c : ℂ, ‖c - (⟨((2557 / 8192) : ℚ), ((7059 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1821
  apply criticalBallCertificate_not_mem (P := ⟨377346596771802587856896, 1041724531330525798858752, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1822 : ∀ c : ℂ, ‖c - (⟨((2557 / 8192) : ℚ), ((7061 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1822
  apply criticalBallCertificate_not_mem (P := ⟨377346596771802587856896, 1042019679235705151684608, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1823 : ∀ c : ℂ, ‖c - (⟨((2557 / 8192) : ℚ), ((7063 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1823
  apply criticalBallCertificate_not_mem (P := ⟨377346596771802587856896, 1042314827140884504510464, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1824 : ∀ c : ℂ, ‖c - (⟨((2559 / 8192) : ℚ), ((7061 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1824
  apply criticalBallCertificate_not_mem (P := ⟨377641744676981940682752, 1042019679235705151684608, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1825 : ∀ c : ℂ, ‖c - (⟨((2559 / 8192) : ℚ), ((7063 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1825
  apply criticalBallCertificate_not_mem (P := ⟨377641744676981940682752, 1042314827140884504510464, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1826 : ∀ c : ℂ, ‖c - (⟨((2553 / 8192) : ℚ), ((7065 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1826
  apply criticalBallCertificate_not_mem (P := ⟨376756300961443882205184, 1042609975046063857336320, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1827 : ∀ c : ℂ, ‖c - (⟨((2553 / 8192) : ℚ), ((7067 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1827
  apply criticalBallCertificate_not_mem (P := ⟨376756300961443882205184, 1042905122951243210162176, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1828 : ∀ c : ℂ, ‖c - (⟨((2555 / 8192) : ℚ), ((7065 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1828
  apply criticalBallCertificate_not_mem (P := ⟨377051448866623235031040, 1042609975046063857336320, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1829 : ∀ c : ℂ, ‖c - (⟨((2555 / 8192) : ℚ), ((7067 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1829
  apply criticalBallCertificate_not_mem (P := ⟨377051448866623235031040, 1042905122951243210162176, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1830 : ∀ c : ℂ, ‖c - (⟨((2557 / 8192) : ℚ), ((7065 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1830
  apply criticalBallCertificate_not_mem (P := ⟨377346596771802587856896, 1042609975046063857336320, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1831 : ∀ c : ℂ, ‖c - (⟨((2557 / 8192) : ℚ), ((7067 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1831
  apply criticalBallCertificate_not_mem (P := ⟨377346596771802587856896, 1042905122951243210162176, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1832 : ∀ c : ℂ, ‖c - (⟨((2559 / 8192) : ℚ), ((7065 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1832
  apply criticalBallCertificate_not_mem (P := ⟨377641744676981940682752, 1042609975046063857336320, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1833 : ∀ c : ℂ, ‖c - (⟨((2559 / 8192) : ℚ), ((7067 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1833
  apply criticalBallCertificate_not_mem (P := ⟨377641744676981940682752, 1042905122951243210162176, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1834 : ∀ c : ℂ, ‖c - (⟨((2557 / 8192) : ℚ), ((3535 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1834
  apply criticalBallCertificate_not_mem (P := ⟨377346596771802587856896, 1043347844809012239400960, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1835 : ∀ c : ℂ, ‖c - (⟨((2559 / 8192) : ℚ), ((3535 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1835
  apply criticalBallCertificate_not_mem (P := ⟨377641744676981940682752, 1043347844809012239400960, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1836 : ∀ c : ℂ, ‖c - (⟨((637 / 2048) : ℚ), ((1771 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1836
  apply criticalBallCertificate_not_mem (P := ⟨376018431198495500140544, 1045413880145267709181952, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1837 : ∀ c : ℂ, ‖c - (⟨((1277 / 4096) : ℚ), ((3537 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1837
  apply criticalBallCertificate_not_mem (P := ⟨376903874914033558618112, 1043938140619370945052672, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1838 : ∀ c : ℂ, ‖c - (⟨((1277 / 4096) : ℚ), ((3539 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1838
  apply criticalBallCertificate_not_mem (P := ⟨376903874914033558618112, 1044528436429729650704384, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1839 : ∀ c : ℂ, ‖c - (⟨((2557 / 8192) : ℚ), ((3537 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1839
  apply criticalBallCertificate_not_mem (P := ⟨377346596771802587856896, 1043938140619370945052672, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1840 : ∀ c : ℂ, ‖c - (⟨((2559 / 8192) : ℚ), ((3537 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1840
  apply criticalBallCertificate_not_mem (P := ⟨377641744676981940682752, 1043938140619370945052672, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1841 : ∀ c : ℂ, ‖c - (⟨((1279 / 4096) : ℚ), ((3539 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1841
  apply criticalBallCertificate_not_mem (P := ⟨377494170724392264269824, 1044528436429729650704384, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1842 : ∀ c : ℂ, ‖c - (⟨((1277 / 4096) : ℚ), ((1771 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1842
  apply criticalBallCertificate_not_mem (P := ⟨376903874914033558618112, 1045413880145267709181952, 659970779397695177408⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1843 : ∀ c : ℂ, ‖c - (⟨((1279 / 4096) : ℚ), ((3541 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1843
  apply criticalBallCertificate_not_mem (P := ⟨377494170724392264269824, 1045118732240088356356096, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1844 : ∀ c : ℂ, ‖c - (⟨((1279 / 4096) : ℚ), ((3543 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1844
  apply criticalBallCertificate_not_mem (P := ⟨377494170724392264269824, 1045709028050447062007808, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1845 : ∀ c : ℂ, ‖c - (⟨((637 / 2048) : ℚ), ((1773 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1845
  apply criticalBallCertificate_not_mem (P := ⟨376018431198495500140544, 1046594471765985120485376, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1846 : ∀ c : ℂ, ‖c - (⟨((637 / 2048) : ℚ), ((1775 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1846
  apply criticalBallCertificate_not_mem (P := ⟨376018431198495500140544, 1047775063386702531788800, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1847 : ∀ c : ℂ, ‖c - (⟨((639 / 2048) : ℚ), ((1773 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1847
  apply criticalBallCertificate_not_mem (P := ⟨377199022819212911443968, 1046594471765985120485376, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1848 : ∀ c : ℂ, ‖c - (⟨((639 / 2048) : ℚ), ((1775 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1848
  apply criticalBallCertificate_not_mem (P := ⟨377199022819212911443968, 1047775063386702531788800, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1849 : ∀ c : ℂ, ‖c - (⟨((313 / 1024) : ℚ), ((445 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1849
  apply criticalBallCertificate_not_mem (P := ⟨369525177284549737971712, 1050726542438496060047360, 2639883117590780709627⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1850 : ∀ c : ℂ, ‖c - (⟨((315 / 1024) : ℚ), ((889 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1850
  apply criticalBallCertificate_not_mem (P := ⟨371886360525984560578560, 1049545950817778648743936, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1851 : ∀ c : ℂ, ‖c - (⟨((315 / 1024) : ℚ), ((891 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1851
  apply criticalBallCertificate_not_mem (P := ⟨371886360525984560578560, 1051907134059213471350784, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1852 : ∀ c : ℂ, ‖c - (⟨((157 / 512) : ℚ), ((447 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1852
  apply criticalBallCertificate_not_mem (P := ⟨370705768905267149275136, 1055448908921365705261056, 3339217363285192246363⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1853 : ∀ c : ℂ, ‖c - (⟨((317 / 1024) : ℚ), ((889 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1853
  apply criticalBallCertificate_not_mem (P := ⟨374247543767419383185408, 1049545950817778648743936, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1854 : ∀ c : ℂ, ‖c - (⟨((317 / 1024) : ℚ), ((891 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1854
  apply criticalBallCertificate_not_mem (P := ⟨374247543767419383185408, 1051907134059213471350784, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1855 : ∀ c : ℂ, ‖c - (⟨((637 / 2048) : ℚ), ((889 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1855
  apply criticalBallCertificate_not_mem (P := ⟨376018431198495500140544, 1049545950817778648743936, 1319941558795390354814⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1856 : ∀ c : ℂ, ‖c - (⟨((639 / 2048) : ℚ), ((889 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1856
  apply criticalBallCertificate_not_mem (P := ⟨377199022819212911443968, 1049545950817778648743936, 1319941558795390354814⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1857 : ∀ c : ℂ, ‖c - (⟨((319 / 1024) : ℚ), ((891 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1857
  apply criticalBallCertificate_not_mem (P := ⟨376608727008854205792256, 1051907134059213471350784, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1858 : ∀ c : ℂ, ‖c - (⟨((317 / 1024) : ℚ), ((447 / 512) : ℚ)⟩ : ℂ)‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1858
  apply criticalBallCertificate_not_mem (P := ⟨374247543767419383185408, 1055448908921365705261056, 2639883117590780709627⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1859 : ∀ c : ℂ, ‖c - (⟨((319 / 1024) : ℚ), ((893 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1859
  apply criticalBallCertificate_not_mem (P := ⟨376608727008854205792256, 1054268317300648293957632, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1860 : ∀ c : ℂ, ‖c - (⟨((319 / 1024) : ℚ), ((895 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1860
  apply criticalBallCertificate_not_mem (P := ⟨376608727008854205792256, 1056629500542083116564480, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1861 : ∀ c : ℂ, ‖c - (⟨((2561 / 8192) : ℚ), ((7065 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1861
  apply criticalBallCertificate_not_mem (P := ⟨377936892582161293508608, 1042609975046063857336320, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1862 : ∀ c : ℂ, ‖c - (⟨((2561 / 8192) : ℚ), ((7067 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1862
  apply criticalBallCertificate_not_mem (P := ⟨377936892582161293508608, 1042905122951243210162176, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1863 : ∀ c : ℂ, ‖c - (⟨((2563 / 8192) : ℚ), ((7065 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1863
  apply criticalBallCertificate_not_mem (P := ⟨378232040487340646334464, 1042609975046063857336320, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1864 : ∀ c : ℂ, ‖c - (⟨((2563 / 8192) : ℚ), ((7067 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1864
  apply criticalBallCertificate_not_mem (P := ⟨378232040487340646334464, 1042905122951243210162176, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1865 : ∀ c : ℂ, ‖c - (⟨((2561 / 8192) : ℚ), ((3535 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1865
  apply criticalBallCertificate_not_mem (P := ⟨377936892582161293508608, 1043347844809012239400960, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1866 : ∀ c : ℂ, ‖c - (⟨((2563 / 8192) : ℚ), ((3535 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1866
  apply criticalBallCertificate_not_mem (P := ⟨378232040487340646334464, 1043347844809012239400960, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1867 : ∀ c : ℂ, ‖c - (⟨((2565 / 8192) : ℚ), ((3535 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1867
  apply criticalBallCertificate_not_mem (P := ⟨378527188392519999160320, 1043347844809012239400960, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1868 : ∀ c : ℂ, ‖c - (⟨((2567 / 8192) : ℚ), ((3535 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1868
  apply criticalBallCertificate_not_mem (P := ⟨378822336297699351986176, 1043347844809012239400960, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1869 : ∀ c : ℂ, ‖c - (⟨((2561 / 8192) : ℚ), ((3537 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1869
  apply criticalBallCertificate_not_mem (P := ⟨377936892582161293508608, 1043938140619370945052672, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1870 : ∀ c : ℂ, ‖c - (⟨((2563 / 8192) : ℚ), ((3537 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1870
  apply criticalBallCertificate_not_mem (P := ⟨378232040487340646334464, 1043938140619370945052672, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1871 : ∀ c : ℂ, ‖c - (⟨((1281 / 4096) : ℚ), ((3539 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1871
  apply criticalBallCertificate_not_mem (P := ⟨378084466534750969921536, 1044528436429729650704384, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1872 : ∀ c : ℂ, ‖c - (⟨((2565 / 8192) : ℚ), ((3537 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1872
  apply criticalBallCertificate_not_mem (P := ⟨378527188392519999160320, 1043938140619370945052672, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1873 : ∀ c : ℂ, ‖c - (⟨((2567 / 8192) : ℚ), ((3537 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1873
  apply criticalBallCertificate_not_mem (P := ⟨378822336297699351986176, 1043938140619370945052672, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1874 : ∀ c : ℂ, ‖c - (⟨((1283 / 4096) : ℚ), ((3539 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1874
  apply criticalBallCertificate_not_mem (P := ⟨378674762345109675573248, 1044528436429729650704384, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1875 : ∀ c : ℂ, ‖c - (⟨((1281 / 4096) : ℚ), ((3541 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1875
  apply criticalBallCertificate_not_mem (P := ⟨378084466534750969921536, 1045118732240088356356096, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1876 : ∀ c : ℂ, ‖c - (⟨((1281 / 4096) : ℚ), ((3543 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1876
  apply criticalBallCertificate_not_mem (P := ⟨378084466534750969921536, 1045709028050447062007808, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1877 : ∀ c : ℂ, ‖c - (⟨((1283 / 4096) : ℚ), ((3541 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1877
  apply criticalBallCertificate_not_mem (P := ⟨378674762345109675573248, 1045118732240088356356096, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1878 : ∀ c : ℂ, ‖c - (⟨((1283 / 4096) : ℚ), ((3543 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1878
  apply criticalBallCertificate_not_mem (P := ⟨378674762345109675573248, 1045709028050447062007808, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1879 : ∀ c : ℂ, ‖c - (⟨((1285 / 4096) : ℚ), ((3539 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1879
  apply criticalBallCertificate_not_mem (P := ⟨379265058155468381224960, 1044528436429729650704384, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1880 : ∀ c : ℂ, ‖c - (⟨((1287 / 4096) : ℚ), ((3537 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1880
  apply criticalBallCertificate_not_mem (P := ⟨379855353965827086876672, 1043938140619370945052672, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1881 : ∀ c : ℂ, ‖c - (⟨((1287 / 4096) : ℚ), ((3539 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1881
  apply criticalBallCertificate_not_mem (P := ⟨379855353965827086876672, 1044528436429729650704384, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1882 : ∀ c : ℂ, ‖c - (⟨((1285 / 4096) : ℚ), ((3541 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1882
  apply criticalBallCertificate_not_mem (P := ⟨379265058155468381224960, 1045118732240088356356096, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1883 : ∀ c : ℂ, ‖c - (⟨((1285 / 4096) : ℚ), ((3543 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1883
  apply criticalBallCertificate_not_mem (P := ⟨379265058155468381224960, 1045709028050447062007808, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1884 : ∀ c : ℂ, ‖c - (⟨((1287 / 4096) : ℚ), ((3541 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1884
  apply criticalBallCertificate_not_mem (P := ⟨379855353965827086876672, 1045118732240088356356096, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1885 : ∀ c : ℂ, ‖c - (⟨((1287 / 4096) : ℚ), ((3543 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1885
  apply criticalBallCertificate_not_mem (P := ⟨379855353965827086876672, 1045709028050447062007808, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1886 : ∀ c : ℂ, ‖c - (⟨((1281 / 4096) : ℚ), ((1773 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1886
  apply criticalBallCertificate_not_mem (P := ⟨378084466534750969921536, 1046594471765985120485376, 659970779397695177408⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1887 : ∀ c : ℂ, ‖c - (⟨((1283 / 4096) : ℚ), ((1773 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1887
  apply criticalBallCertificate_not_mem (P := ⟨378674762345109675573248, 1046594471765985120485376, 659970779397695177408⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1888 : ∀ c : ℂ, ‖c - (⟨((641 / 2048) : ℚ), ((1775 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1888
  apply criticalBallCertificate_not_mem (P := ⟨378379614439930322747392, 1047775063386702531788800, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1889 : ∀ c : ℂ, ‖c - (⟨((1285 / 4096) : ℚ), ((3545 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1889
  apply criticalBallCertificate_not_mem (P := ⟨379265058155468381224960, 1046299323860805767659520, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1890 : ∀ c : ℂ, ‖c - (⟨((1285 / 4096) : ℚ), ((3547 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1890
  apply criticalBallCertificate_not_mem (P := ⟨379265058155468381224960, 1046889619671164473311232, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1891 : ∀ c : ℂ, ‖c - (⟨((1287 / 4096) : ℚ), ((3545 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1891
  apply criticalBallCertificate_not_mem (P := ⟨379855353965827086876672, 1046299323860805767659520, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1892 : ∀ c : ℂ, ‖c - (⟨((1287 / 4096) : ℚ), ((3547 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1892
  apply criticalBallCertificate_not_mem (P := ⟨379855353965827086876672, 1046889619671164473311232, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1893 : ∀ c : ℂ, ‖c - (⟨((643 / 2048) : ℚ), ((1775 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1893
  apply criticalBallCertificate_not_mem (P := ⟨379560206060647734050816, 1047775063386702531788800, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1894 : ∀ c : ℂ, ‖c - (⟨((1289 / 4096) : ℚ), ((3545 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1894
  apply criticalBallCertificate_not_mem (P := ⟨380445649776185792528384, 1046299323860805767659520, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1895 : ∀ c : ℂ, ‖c - (⟨((1289 / 4096) : ℚ), ((3547 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1895
  apply criticalBallCertificate_not_mem (P := ⟨380445649776185792528384, 1046889619671164473311232, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1896 : ∀ c : ℂ, ‖c - (⟨((1291 / 4096) : ℚ), ((3545 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1896
  apply criticalBallCertificate_not_mem (P := ⟨381035945586544498180096, 1046299323860805767659520, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1897 : ∀ c : ℂ, ‖c - (⟨((1291 / 4096) : ℚ), ((3547 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1897
  apply criticalBallCertificate_not_mem (P := ⟨381035945586544498180096, 1046889619671164473311232, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1898 : ∀ c : ℂ, ‖c - (⟨((1289 / 4096) : ℚ), ((1775 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1898
  apply criticalBallCertificate_not_mem (P := ⟨380445649776185792528384, 1047775063386702531788800, 659970779397695177408⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1899 : ∀ c : ℂ, ‖c - (⟨((1291 / 4096) : ℚ), ((1775 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1899
  apply criticalBallCertificate_not_mem (P := ⟨381035945586544498180096, 1047775063386702531788800, 659970779397695177408⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1900 : ∀ c : ℂ, ‖c - (⟨((641 / 2048) : ℚ), ((1777 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1900
  apply criticalBallCertificate_not_mem (P := ⟨378379614439930322747392, 1048955655007419943092224, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1901 : ∀ c : ℂ, ‖c - (⟨((641 / 2048) : ℚ), ((1779 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1901
  apply criticalBallCertificate_not_mem (P := ⟨378379614439930322747392, 1050136246628137354395648, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1902 : ∀ c : ℂ, ‖c - (⟨((643 / 2048) : ℚ), ((1777 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1902
  apply criticalBallCertificate_not_mem (P := ⟨379560206060647734050816, 1048955655007419943092224, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1903 : ∀ c : ℂ, ‖c - (⟨((643 / 2048) : ℚ), ((1779 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1903
  apply criticalBallCertificate_not_mem (P := ⟨379560206060647734050816, 1050136246628137354395648, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1904 : ∀ c : ℂ, ‖c - (⟨((321 / 1024) : ℚ), ((891 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1904
  apply criticalBallCertificate_not_mem (P := ⟨378969910250289028399104, 1051907134059213471350784, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1905 : ∀ c : ℂ, ‖c - (⟨((645 / 2048) : ℚ), ((1777 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1905
  apply criticalBallCertificate_not_mem (P := ⟨380740797681365145354240, 1048955655007419943092224, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1906 : ∀ c : ℂ, ‖c - (⟨((645 / 2048) : ℚ), ((1779 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1906
  apply criticalBallCertificate_not_mem (P := ⟨380740797681365145354240, 1050136246628137354395648, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1907 : ∀ c : ℂ, ‖c - (⟨((647 / 2048) : ℚ), ((1777 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1907
  apply criticalBallCertificate_not_mem (P := ⟨381921389302082556657664, 1048955655007419943092224, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1908 : ∀ c : ℂ, ‖c - (⟨((647 / 2048) : ℚ), ((1779 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1908
  apply criticalBallCertificate_not_mem (P := ⟨381921389302082556657664, 1050136246628137354395648, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1909 : ∀ c : ℂ, ‖c - (⟨((645 / 2048) : ℚ), ((891 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1909
  apply criticalBallCertificate_not_mem (P := ⟨380740797681365145354240, 1051907134059213471350784, 1319941558795390354814⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1910 : ∀ c : ℂ, ‖c - (⟨((647 / 2048) : ℚ), ((1781 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1910
  apply criticalBallCertificate_not_mem (P := ⟨381921389302082556657664, 1051316838248854765699072, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1911 : ∀ c : ℂ, ‖c - (⟨((647 / 2048) : ℚ), ((1783 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1911
  apply criticalBallCertificate_not_mem (P := ⟨381921389302082556657664, 1052497429869572177002496, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1912 : ∀ c : ℂ, ‖c - (⟨((321 / 1024) : ℚ), ((893 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1912
  apply criticalBallCertificate_not_mem (P := ⟨378969910250289028399104, 1054268317300648293957632, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1913 : ∀ c : ℂ, ‖c - (⟨((321 / 1024) : ℚ), ((895 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1913
  apply criticalBallCertificate_not_mem (P := ⟨378969910250289028399104, 1056629500542083116564480, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1914 : ∀ c : ℂ, ‖c - (⟨((323 / 1024) : ℚ), ((893 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1914
  apply criticalBallCertificate_not_mem (P := ⟨381331093491723851005952, 1054268317300648293957632, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1915 : ∀ c : ℂ, ‖c - (⟨((323 / 1024) : ℚ), ((895 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1915
  apply criticalBallCertificate_not_mem (P := ⟨381331093491723851005952, 1056629500542083116564480, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1916 : ∀ c : ℂ, ‖c - (⟨((649 / 2048) : ℚ), ((1779 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1916
  apply criticalBallCertificate_not_mem (P := ⟨383101980922799967961088, 1050136246628137354395648, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1917 : ∀ c : ℂ, ‖c - (⟨((651 / 2048) : ℚ), ((1779 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1917
  apply criticalBallCertificate_not_mem (P := ⟨384282572543517379264512, 1050136246628137354395648, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1918 : ∀ c : ℂ, ‖c - (⟨((649 / 2048) : ℚ), ((1781 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1918
  apply criticalBallCertificate_not_mem (P := ⟨383101980922799967961088, 1051316838248854765699072, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape1919 : ∀ c : ℂ, ‖c - (⟨((649 / 2048) : ℚ), ((1783 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck1919
  apply criticalBallCertificate_not_mem (P := ⟨383101980922799967961088, 1052497429869572177002496, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

end Submission.Obl.characteristic_ray_cover_first_quadrant_low
