import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.CriticalBallCertificate
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalEscapeData022

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalEscape2816 : ∀ c : ℂ, ‖c - (⟨((15409 / 16384) : ℚ), ((13355 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2816
  apply criticalBallCertificate_not_mem (P := ⟨1136983517727161923403776, 1970850136835128494653440, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2817 : ∀ c : ℂ, ‖c - (⟨((15411 / 16384) : ℚ), ((26709 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2817
  apply criticalBallCertificate_not_mem (P := ⟨1137131091679751599816704, 1970776349858833656446976, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2818 : ∀ c : ℂ, ‖c - (⟨((15411 / 16384) : ℚ), ((26711 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2818
  apply criticalBallCertificate_not_mem (P := ⟨1137131091679751599816704, 1970923923811423332859904, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2819 : ∀ c : ℂ, ‖c - (⟨((30825 / 32768) : ℚ), ((53409 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2819
  apply criticalBallCertificate_not_mem (P := ⟨1137241772144193857126400, 1970444308465506884517888, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2820 : ∀ c : ℂ, ‖c - (⟨((30825 / 32768) : ℚ), ((53411 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2820
  apply criticalBallCertificate_not_mem (P := ⟨1137241772144193857126400, 1970518095441801722724352, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2821 : ∀ c : ℂ, ‖c - (⟨((61653 / 65536) : ℚ), ((53411 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2821
  apply criticalBallCertificate_not_mem (P := ⟨1137297112376414985781248, 1970518095441801722724352, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2822 : ∀ c : ℂ, ‖c - (⟨((61655 / 65536) : ℚ), ((53411 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2822
  apply criticalBallCertificate_not_mem (P := ⟨1137334005864562404884480, 1970518095441801722724352, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2823 : ∀ c : ℂ, ‖c - (⟨((30825 / 32768) : ℚ), ((53413 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2823
  apply criticalBallCertificate_not_mem (P := ⟨1137241772144193857126400, 1970591882418096560930816, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2824 : ∀ c : ℂ, ‖c - (⟨((30825 / 32768) : ℚ), ((53415 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2824
  apply criticalBallCertificate_not_mem (P := ⟨1137241772144193857126400, 1970665669394391399137280, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2825 : ∀ c : ℂ, ‖c - (⟨((30827 / 32768) : ℚ), ((53413 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2825
  apply criticalBallCertificate_not_mem (P := ⟨1137315559120488695332864, 1970591882418096560930816, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2826 : ∀ c : ℂ, ‖c - (⟨((30827 / 32768) : ℚ), ((53415 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2826
  apply criticalBallCertificate_not_mem (P := ⟨1137315559120488695332864, 1970665669394391399137280, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2827 : ∀ c : ℂ, ‖c - (⟨((61657 / 65536) : ℚ), ((53411 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2827
  apply criticalBallCertificate_not_mem (P := ⟨1137370899352709823987712, 1970518095441801722724352, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2828 : ∀ c : ℂ, ‖c - (⟨((61659 / 65536) : ℚ), ((53411 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2828
  apply criticalBallCertificate_not_mem (P := ⟨1137407792840857243090944, 1970518095441801722724352, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2829 : ∀ c : ℂ, ‖c - (⟨((61661 / 65536) : ℚ), ((106821 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2829
  apply criticalBallCertificate_not_mem (P := ⟨1137444686329004662194176, 1970499648697728013172736, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2830 : ∀ c : ℂ, ‖c - (⟨((61661 / 65536) : ℚ), ((106823 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2830
  apply criticalBallCertificate_not_mem (P := ⟨1137444686329004662194176, 1970536542185875432275968, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2831 : ∀ c : ℂ, ‖c - (⟨((61663 / 65536) : ℚ), ((106821 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2831
  apply criticalBallCertificate_not_mem (P := ⟨1137481579817152081297408, 1970499648697728013172736, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2832 : ∀ c : ℂ, ‖c - (⟨((61663 / 65536) : ℚ), ((106823 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2832
  apply criticalBallCertificate_not_mem (P := ⟨1137481579817152081297408, 1970536542185875432275968, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2833 : ∀ c : ℂ, ‖c - (⟨((61657 / 65536) : ℚ), ((53413 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2833
  apply criticalBallCertificate_not_mem (P := ⟨1137370899352709823987712, 1970591882418096560930816, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2834 : ∀ c : ℂ, ‖c - (⟨((61659 / 65536) : ℚ), ((53413 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2834
  apply criticalBallCertificate_not_mem (P := ⟨1137407792840857243090944, 1970591882418096560930816, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2835 : ∀ c : ℂ, ‖c - (⟨((61657 / 65536) : ℚ), ((53415 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2835
  apply criticalBallCertificate_not_mem (P := ⟨1137370899352709823987712, 1970665669394391399137280, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2836 : ∀ c : ℂ, ‖c - (⟨((61659 / 65536) : ℚ), ((53415 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((41248173712355948589 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2836
  apply criticalBallCertificate_not_mem (P := ⟨1137407792840857243090944, 1970665669394391399137280, 41248173712355948589⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2837 : ∀ c : ℂ, ‖c - (⟨((61661 / 65536) : ℚ), ((106825 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2837
  apply criticalBallCertificate_not_mem (P := ⟨1137444686329004662194176, 1970573435674022851379200, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2838 : ∀ c : ℂ, ‖c - (⟨((61661 / 65536) : ℚ), ((106827 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2838
  apply criticalBallCertificate_not_mem (P := ⟨1137444686329004662194176, 1970610329162170270482432, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2839 : ∀ c : ℂ, ‖c - (⟨((61663 / 65536) : ℚ), ((106825 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2839
  apply criticalBallCertificate_not_mem (P := ⟨1137481579817152081297408, 1970573435674022851379200, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2840 : ∀ c : ℂ, ‖c - (⟨((61663 / 65536) : ℚ), ((106827 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2840
  apply criticalBallCertificate_not_mem (P := ⟨1137481579817152081297408, 1970610329162170270482432, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2841 : ∀ c : ℂ, ‖c - (⟨((61661 / 65536) : ℚ), ((106829 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2841
  apply criticalBallCertificate_not_mem (P := ⟨1137444686329004662194176, 1970647222650317689585664, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2842 : ∀ c : ℂ, ‖c - (⟨((61661 / 65536) : ℚ), ((106831 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2842
  apply criticalBallCertificate_not_mem (P := ⟨1137444686329004662194176, 1970684116138465108688896, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2843 : ∀ c : ℂ, ‖c - (⟨((61663 / 65536) : ℚ), ((106829 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2843
  apply criticalBallCertificate_not_mem (P := ⟨1137481579817152081297408, 1970647222650317689585664, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2844 : ∀ c : ℂ, ‖c - (⟨((61663 / 65536) : ℚ), ((106831 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2844
  apply criticalBallCertificate_not_mem (P := ⟨1137481579817152081297408, 1970684116138465108688896, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2845 : ∀ c : ℂ, ‖c - (⟨((30825 / 32768) : ℚ), ((26709 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2845
  apply criticalBallCertificate_not_mem (P := ⟨1137241772144193857126400, 1970776349858833656446976, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2846 : ∀ c : ℂ, ‖c - (⟨((30827 / 32768) : ℚ), ((26709 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2846
  apply criticalBallCertificate_not_mem (P := ⟨1137315559120488695332864, 1970776349858833656446976, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2847 : ∀ c : ℂ, ‖c - (⟨((15413 / 16384) : ℚ), ((26711 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2847
  apply criticalBallCertificate_not_mem (P := ⟨1137278665632341276229632, 1970923923811423332859904, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2848 : ∀ c : ℂ, ‖c - (⟨((30829 / 32768) : ℚ), ((53417 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2848
  apply criticalBallCertificate_not_mem (P := ⟨1137389346096783533539328, 1970739456370686237343744, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2849 : ∀ c : ℂ, ‖c - (⟨((30829 / 32768) : ℚ), ((53419 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2849
  apply criticalBallCertificate_not_mem (P := ⟨1137389346096783533539328, 1970813243346981075550208, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2850 : ∀ c : ℂ, ‖c - (⟨((15409 / 16384) : ℚ), ((13357 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2850
  apply criticalBallCertificate_not_mem (P := ⟨1136983517727161923403776, 1971145284740307847479296, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2851 : ∀ c : ℂ, ‖c - (⟨((15411 / 16384) : ℚ), ((13357 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2851
  apply criticalBallCertificate_not_mem (P := ⟨1137131091679751599816704, 1971145284740307847479296, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2852 : ∀ c : ℂ, ‖c - (⟨((7705 / 8192) : ℚ), ((13359 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2852
  apply criticalBallCertificate_not_mem (P := ⟨1137057304703456761610240, 1971440432645487200305152, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2853 : ∀ c : ℂ, ‖c - (⟨((61665 / 65536) : ℚ), ((106825 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2853
  apply criticalBallCertificate_not_mem (P := ⟨1137518473305299500400640, 1970573435674022851379200, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2854 : ∀ c : ℂ, ‖c - (⟨((61665 / 65536) : ℚ), ((106827 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2854
  apply criticalBallCertificate_not_mem (P := ⟨1137518473305299500400640, 1970610329162170270482432, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2855 : ∀ c : ℂ, ‖c - (⟨((123333 / 131072) : ℚ), ((106827 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2855
  apply criticalBallCertificate_not_mem (P := ⟨1137546143421410064728064, 1970610329162170270482432, 20624086856177974295⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2856 : ∀ c : ℂ, ‖c - (⟨((123335 / 131072) : ℚ), ((213653 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2856
  apply criticalBallCertificate_not_mem (P := ⟨1137564590165483774279680, 1970601105790133415706624, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2857 : ∀ c : ℂ, ‖c - (⟨((123335 / 131072) : ℚ), ((213655 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2857
  apply criticalBallCertificate_not_mem (P := ⟨1137564590165483774279680, 1970619552534207125258240, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2858 : ∀ c : ℂ, ‖c - (⟨((61665 / 65536) : ℚ), ((106829 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2858
  apply criticalBallCertificate_not_mem (P := ⟨1137518473305299500400640, 1970647222650317689585664, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2859 : ∀ c : ℂ, ‖c - (⟨((61665 / 65536) : ℚ), ((106831 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((13043817825332782213 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2859
  apply criticalBallCertificate_not_mem (P := ⟨1137518473305299500400640, 1970684116138465108688896, 26087635650665564426⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2860 : ∀ c : ℂ, ‖c - (⟨((123333 / 131072) : ℚ), ((106829 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2860
  apply criticalBallCertificate_not_mem (P := ⟨1137546143421410064728064, 1970647222650317689585664, 20624086856177974295⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2861 : ∀ c : ℂ, ‖c - (⟨((123335 / 131072) : ℚ), ((106829 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2861
  apply criticalBallCertificate_not_mem (P := ⟨1137564590165483774279680, 1970647222650317689585664, 20624086856177974295⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2862 : ∀ c : ℂ, ‖c - (⟨((123333 / 131072) : ℚ), ((106831 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2862
  apply criticalBallCertificate_not_mem (P := ⟨1137546143421410064728064, 1970684116138465108688896, 20624086856177974295⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2863 : ∀ c : ℂ, ‖c - (⟨((123335 / 131072) : ℚ), ((106831 / 65536) : ℚ)⟩ : ℂ)‖ ≤ ((20624086856177974295 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2863
  apply criticalBallCertificate_not_mem (P := ⟨1137564590165483774279680, 1970684116138465108688896, 20624086856177974295⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2864 : ∀ c : ℂ, ‖c - (⟨((123337 / 131072) : ℚ), ((213653 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2864
  apply criticalBallCertificate_not_mem (P := ⟨1137583036909557483831296, 1970601105790133415706624, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2865 : ∀ c : ℂ, ‖c - (⟨((123337 / 131072) : ℚ), ((213655 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2865
  apply criticalBallCertificate_not_mem (P := ⟨1137583036909557483831296, 1970619552534207125258240, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2866 : ∀ c : ℂ, ‖c - (⟨((123339 / 131072) : ℚ), ((213653 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2866
  apply criticalBallCertificate_not_mem (P := ⟨1137601483653631193382912, 1970601105790133415706624, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2867 : ∀ c : ℂ, ‖c - (⟨((123339 / 131072) : ℚ), ((213655 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2867
  apply criticalBallCertificate_not_mem (P := ⟨1137601483653631193382912, 1970619552534207125258240, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2868 : ∀ c : ℂ, ‖c - (⟨((123337 / 131072) : ℚ), ((213657 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2868
  apply criticalBallCertificate_not_mem (P := ⟨1137583036909557483831296, 1970637999278280834809856, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2869 : ∀ c : ℂ, ‖c - (⟨((123337 / 131072) : ℚ), ((213659 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2869
  apply criticalBallCertificate_not_mem (P := ⟨1137583036909557483831296, 1970656446022354544361472, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2870 : ∀ c : ℂ, ‖c - (⟨((123339 / 131072) : ℚ), ((213657 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2870
  apply criticalBallCertificate_not_mem (P := ⟨1137601483653631193382912, 1970637999278280834809856, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2871 : ∀ c : ℂ, ‖c - (⟨((123339 / 131072) : ℚ), ((213659 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2871
  apply criticalBallCertificate_not_mem (P := ⟨1137601483653631193382912, 1970656446022354544361472, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2872 : ∀ c : ℂ, ‖c - (⟨((123337 / 131072) : ℚ), ((213661 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2872
  apply criticalBallCertificate_not_mem (P := ⟨1137583036909557483831296, 1970674892766428253913088, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2873 : ∀ c : ℂ, ‖c - (⟨((123337 / 131072) : ℚ), ((213663 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2873
  apply criticalBallCertificate_not_mem (P := ⟨1137583036909557483831296, 1970693339510501963464704, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2874 : ∀ c : ℂ, ‖c - (⟨((123339 / 131072) : ℚ), ((213661 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2874
  apply criticalBallCertificate_not_mem (P := ⟨1137601483653631193382912, 1970674892766428253913088, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2875 : ∀ c : ℂ, ‖c - (⟨((123339 / 131072) : ℚ), ((213663 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2875
  apply criticalBallCertificate_not_mem (P := ⟨1137601483653631193382912, 1970693339510501963464704, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2876 : ∀ c : ℂ, ‖c - (⟨((123341 / 131072) : ℚ), ((213657 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2876
  apply criticalBallCertificate_not_mem (P := ⟨1137619930397704902934528, 1970637999278280834809856, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2877 : ∀ c : ℂ, ‖c - (⟨((123341 / 131072) : ℚ), ((213659 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2877
  apply criticalBallCertificate_not_mem (P := ⟨1137619930397704902934528, 1970656446022354544361472, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2878 : ∀ c : ℂ, ‖c - (⟨((123343 / 131072) : ℚ), ((213657 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2878
  apply criticalBallCertificate_not_mem (P := ⟨1137638377141778612486144, 1970637999278280834809856, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2879 : ∀ c : ℂ, ‖c - (⟨((123343 / 131072) : ℚ), ((213659 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2879
  apply criticalBallCertificate_not_mem (P := ⟨1137638377141778612486144, 1970656446022354544361472, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2880 : ∀ c : ℂ, ‖c - (⟨((123341 / 131072) : ℚ), ((213661 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2880
  apply criticalBallCertificate_not_mem (P := ⟨1137619930397704902934528, 1970674892766428253913088, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2881 : ∀ c : ℂ, ‖c - (⟨((123341 / 131072) : ℚ), ((213663 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2881
  apply criticalBallCertificate_not_mem (P := ⟨1137619930397704902934528, 1970693339510501963464704, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2882 : ∀ c : ℂ, ‖c - (⟨((123343 / 131072) : ℚ), ((213661 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2882
  apply criticalBallCertificate_not_mem (P := ⟨1137638377141778612486144, 1970674892766428253913088, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2883 : ∀ c : ℂ, ‖c - (⟨((123343 / 131072) : ℚ), ((213663 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2883
  apply criticalBallCertificate_not_mem (P := ⟨1137638377141778612486144, 1970693339510501963464704, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2884 : ∀ c : ℂ, ‖c - (⟨((123345 / 131072) : ℚ), ((213657 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2884
  apply criticalBallCertificate_not_mem (P := ⟨1137656823885852322037760, 1970637999278280834809856, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2885 : ∀ c : ℂ, ‖c - (⟨((123345 / 131072) : ℚ), ((213659 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2885
  apply criticalBallCertificate_not_mem (P := ⟨1137656823885852322037760, 1970656446022354544361472, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2886 : ∀ c : ℂ, ‖c - (⟨((123347 / 131072) : ℚ), ((213657 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2886
  apply criticalBallCertificate_not_mem (P := ⟨1137675270629926031589376, 1970637999278280834809856, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2887 : ∀ c : ℂ, ‖c - (⟨((123347 / 131072) : ℚ), ((213659 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2887
  apply criticalBallCertificate_not_mem (P := ⟨1137675270629926031589376, 1970656446022354544361472, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2888 : ∀ c : ℂ, ‖c - (⟨((123345 / 131072) : ℚ), ((213661 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2888
  apply criticalBallCertificate_not_mem (P := ⟨1137656823885852322037760, 1970674892766428253913088, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2889 : ∀ c : ℂ, ‖c - (⟨((123345 / 131072) : ℚ), ((213663 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2889
  apply criticalBallCertificate_not_mem (P := ⟨1137656823885852322037760, 1970693339510501963464704, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2890 : ∀ c : ℂ, ‖c - (⟨((123347 / 131072) : ℚ), ((213661 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((6521908912666391107 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2890
  apply criticalBallCertificate_not_mem (P := ⟨1137675270629926031589376, 1970674892766428253913088, 13043817825332782214⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2891 : ∀ c : ℂ, ‖c - (⟨((246693 / 262144) : ℚ), ((213663 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((2578010857022246787 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2891
  apply criticalBallCertificate_not_mem (P := ⟨1137670658943907604201472, 1970693339510501963464704, 10312043428088987148⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2892 : ∀ c : ℂ, ‖c - (⟨((246695 / 262144) : ℚ), ((213663 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((2578010857022246787 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2892
  apply criticalBallCertificate_not_mem (P := ⟨1137679882315944458977280, 1970693339510501963464704, 10312043428088987148⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2893 : ∀ c : ℂ, ‖c - (⟨((246697 / 262144) : ℚ), ((213663 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((2578010857022246787 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2893
  apply criticalBallCertificate_not_mem (P := ⟨1137689105687981313753088, 1970693339510501963464704, 10312043428088987148⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2894 : ∀ c : ℂ, ‖c - (⟨((246699 / 262144) : ℚ), ((213663 / 131072) : ℚ)⟩ : ℂ)‖ ≤ ((2578010857022246787 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2894
  apply criticalBallCertificate_not_mem (P := ⟨1137698329060018168528896, 1970693339510501963464704, 10312043428088987148⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2895 : ∀ c : ℂ, ‖c - (⟨((7697 / 8192) : ℚ), ((6681 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2895
  apply criticalBallCertificate_not_mem (P := ⟨1135876713082739350306816, 1971883154503256229543936, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2896 : ∀ c : ℂ, ‖c - (⟨((7699 / 8192) : ℚ), ((13361 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2896
  apply criticalBallCertificate_not_mem (P := ⟨1136171860987918703132672, 1971735580550666553131008, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2897 : ∀ c : ℂ, ‖c - (⟨((7699 / 8192) : ℚ), ((13363 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2897
  apply criticalBallCertificate_not_mem (P := ⟨1136171860987918703132672, 1972030728455845905956864, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2898 : ∀ c : ℂ, ‖c - (⟨((3849 / 4096) : ℚ), ((6683 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2898
  apply criticalBallCertificate_not_mem (P := ⟨1136024287035329026719744, 1972473450313614935195648, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2899 : ∀ c : ℂ, ‖c - (⟨((1921 / 2048) : ℚ), ((1673 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2899
  apply criticalBallCertificate_not_mem (P := ⟨1133958251699073556938752, 1975129781460229110628352, 1319941558795390354814⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2900 : ∀ c : ℂ, ‖c - (⟨((1923 / 2048) : ℚ), ((3345 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2900
  apply criticalBallCertificate_not_mem (P := ⟨1135138843319790968242176, 1974539485649870404976640, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2901 : ∀ c : ℂ, ‖c - (⟨((1923 / 2048) : ℚ), ((3347 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2901
  apply criticalBallCertificate_not_mem (P := ⟨1135138843319790968242176, 1975720077270587816280064, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2902 : ∀ c : ℂ, ‖c - (⟨((25 / 32) : ℚ), ((29 / 16) : ℚ)⟩ : ℂ)‖ ≤ ((84476259762904982708027 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2902
  apply criticalBallCertificate_not_mem (P := ⟨944473296573929042739200, 2191178048051515379154944, 84476259762904982708027⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2903 : ∀ c : ℂ, ‖c - (⟨((27 / 32) : ℚ), ((57 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2903
  apply criticalBallCertificate_not_mem (P := ⟨1020031160299843366158336, 2153399116188558217445376, 53427477812563075941785⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2904 : ∀ c : ℂ, ‖c - (⟨((27 / 32) : ℚ), ((59 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2904
  apply criticalBallCertificate_not_mem (P := ⟨1020031160299843366158336, 2228956979914472540864512, 53427477812563075941785⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2905 : ∀ c : ℂ, ‖c - (⟨((57 / 64) : ℚ), ((57 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2905
  apply criticalBallCertificate_not_mem (P := ⟨1076699558094279108722688, 2153399116188558217445376, 42238129881452491354014⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2906 : ∀ c : ℂ, ‖c - (⟨((59 / 64) : ℚ), ((57 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2906
  apply criticalBallCertificate_not_mem (P := ⟨1114478489957236270432256, 2153399116188558217445376, 42238129881452491354014⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2915 : ∀ c : ℂ, ‖c - (⟨((33 / 32) : ℚ), ((41 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2915
  apply criticalBallCertificate_not_mem (P := ⟨1246704751477586336415744, 1548936206381243630092288, 53427477812563075941785⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2916 : ∀ c : ℂ, ‖c - (⟨((33 / 32) : ℚ), ((43 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2916
  apply criticalBallCertificate_not_mem (P := ⟨1246704751477586336415744, 1624494070107157953511424, 53427477812563075941785⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2917 : ∀ c : ℂ, ‖c - (⟨((35 / 32) : ℚ), ((21 / 16) : ℚ)⟩ : ℂ)‖ ≤ ((84476259762904982708027 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2917
  apply criticalBallCertificate_not_mem (P := ⟨1322262615203500659834880, 1586715138244200791801856, 84476259762904982708027⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2918 : ∀ c : ℂ, ‖c - (⟨((33 / 32) : ℚ), ((45 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2918
  apply criticalBallCertificate_not_mem (P := ⟨1246704751477586336415744, 1700051933833072276930560, 53427477812563075941785⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2919 : ∀ c : ℂ, ‖c - (⟨((65 / 64) : ℚ), ((47 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2919
  apply criticalBallCertificate_not_mem (P := ⟨1227815285546107755560960, 1775609797558986600349696, 42238129881452491354014⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2920 : ∀ c : ℂ, ‖c - (⟨((67 / 64) : ℚ), ((47 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2920
  apply criticalBallCertificate_not_mem (P := ⟨1265594217409064917270528, 1775609797558986600349696, 42238129881452491354014⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2921 : ∀ c : ℂ, ‖c - (⟨((35 / 32) : ℚ), ((45 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2921
  apply criticalBallCertificate_not_mem (P := ⟨1322262615203500659834880, 1700051933833072276930560, 53427477812563075941785⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2922 : ∀ c : ℂ, ‖c - (⟨((35 / 32) : ℚ), ((47 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2922
  apply criticalBallCertificate_not_mem (P := ⟨1322262615203500659834880, 1775609797558986600349696, 53427477812563075941785⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2923 : ∀ c : ℂ, ‖c - (⟨((19 / 16) : ℚ), ((21 / 16) : ℚ)⟩ : ℂ)‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2923
  apply criticalBallCertificate_not_mem (P := ⟨1435599410792372144963584, 1586715138244200791801856, 106854955625126151883569⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2924 : ∀ c : ℂ, ‖c - (⟨((19 / 16) : ℚ), ((23 / 16) : ℚ)⟩ : ℂ)‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2924
  apply criticalBallCertificate_not_mem (P := ⟨1435599410792372144963584, 1737830865696029438640128, 106854955625126151883569⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2925 : ∀ c : ℂ, ‖c - (⟨((11 / 8) : ℚ), ((9 / 8) : ℚ)⟩ : ℂ)‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2925
  apply criticalBallCertificate_not_mem (P := ⟨1662273001970115115220992, 1360041547066457821544448, 213709911250252303767137⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2926 : ∀ c : ℂ, ‖c - (⟨((11 / 8) : ℚ), ((11 / 8) : ℚ)⟩ : ℂ)‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2926
  apply criticalBallCertificate_not_mem (P := ⟨1662273001970115115220992, 1662273001970115115220992, 213709911250252303767137⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2927 : ∀ c : ℂ, ‖c - (⟨((65 / 64) : ℚ), ((97 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2927
  apply criticalBallCertificate_not_mem (P := ⟨1227815285546107755560960, 1832278195353422342914048, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2928 : ∀ c : ℂ, ‖c - (⟨((65 / 64) : ℚ), ((99 / 64) : ℚ)⟩ : ℂ)‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2928
  apply criticalBallCertificate_not_mem (P := ⟨1227815285546107755560960, 1870057127216379504623616, 26713738906281537970893⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2929 : ∀ c : ℂ, ‖c - (⟨((67 / 64) : ℚ), ((49 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2929
  apply criticalBallCertificate_not_mem (P := ⟨1265594217409064917270528, 1851167661284900923768832, 42238129881452491354014⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2930 : ∀ c : ℂ, ‖c - (⟨((35 / 32) : ℚ), ((49 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2930
  apply criticalBallCertificate_not_mem (P := ⟨1322262615203500659834880, 1851167661284900923768832, 53427477812563075941785⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2931 : ∀ c : ℂ, ‖c - (⟨((35 / 32) : ℚ), ((51 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2931
  apply criticalBallCertificate_not_mem (P := ⟨1322262615203500659834880, 1926725525010815247187968, 53427477812563075941785⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2932 : ∀ c : ℂ, ‖c - (⟨((37 / 32) : ℚ), ((49 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2932
  apply criticalBallCertificate_not_mem (P := ⟨1397820478929414983254016, 1851167661284900923768832, 53427477812563075941785⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2933 : ∀ c : ℂ, ‖c - (⟨((37 / 32) : ℚ), ((51 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2933
  apply criticalBallCertificate_not_mem (P := ⟨1397820478929414983254016, 1926725525010815247187968, 53427477812563075941785⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2934 : ∀ c : ℂ, ‖c - (⟨((39 / 32) : ℚ), ((25 / 16) : ℚ)⟩ : ℂ)‖ ≤ ((84476259762904982708027 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2934
  apply criticalBallCertificate_not_mem (P := ⟨1473378342655329306673152, 1888946593147858085478400, 84476259762904982708027⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2935 : ∀ c : ℂ, ‖c - (⟨((37 / 32) : ℚ), ((53 / 32) : ℚ)⟩ : ℂ)‖ ≤ ((53427477812563075941785 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2935
  apply criticalBallCertificate_not_mem (P := ⟨1397820478929414983254016, 2002283388736729570607104, 53427477812563075941785⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2936 : ∀ c : ℂ, ‖c - (⟨((21 / 16) : ℚ), ((25 / 16) : ℚ)⟩ : ℂ)‖ ≤ ((106854955625126151883569 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2936
  apply criticalBallCertificate_not_mem (P := ⟨1586715138244200791801856, 1888946593147858085478400, 106854955625126151883569⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape2937 : ∀ c : ℂ, ‖c - (⟨((7 / 4) : ℚ), ((5 / 4) : ℚ)⟩ : ℂ)‖ ≤ ((6678434726570384492723 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck2937
  apply criticalBallCertificate_not_mem (P := ⟨2115620184325601055735808, 1511157274518286468382720, 427419822500504607534272⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

end Submission.Obl.characteristic_ray_cover_first_quadrant_high
