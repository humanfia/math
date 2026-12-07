import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_lower_half.CriticalBallCertificate
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalEscapeData001

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_lower_half

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalEscape0128 : ∀ c : ℂ, ‖c - (⟨((-53123 / 32768) : ℚ), ((-605 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0128
  apply criticalBallCertificate_not_mem (P := ⟨-1959892770855345020993536, -22320560329188557455360, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0129 : ∀ c : ℂ, ‖c - (⟨((-53121 / 32768) : ℚ), ((-607 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0129
  apply criticalBallCertificate_not_mem (P := ⟨-1959818983879050182787072, -22394347305483395661824, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0130 : ∀ c : ℂ, ‖c - (⟨((-53121 / 32768) : ℚ), ((-605 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0130
  apply criticalBallCertificate_not_mem (P := ⟨-1959818983879050182787072, -22320560329188557455360, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0131 : ∀ c : ℂ, ‖c - (⟨((-13263 / 8192) : ℚ), ((-163 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0131
  apply criticalBallCertificate_not_mem (P := ⟨-1957273333196878264664064, -24054554272117255307264, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0132 : ∀ c : ℂ, ‖c - (⟨((-13263 / 8192) : ℚ), ((-161 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0132
  apply criticalBallCertificate_not_mem (P := ⟨-1957273333196878264664064, -23759406366937902481408, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0133 : ∀ c : ℂ, ‖c - (⟨((-13261 / 8192) : ℚ), ((-81 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0133
  apply criticalBallCertificate_not_mem (P := ⟨-1956978185291698911838208, -23906980319527578894336, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0134 : ∀ c : ℂ, ‖c - (⟨((-13259 / 8192) : ℚ), ((-81 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0134
  apply criticalBallCertificate_not_mem (P := ⟨-1956683037386519559012352, -23906980319527578894336, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0135 : ∀ c : ℂ, ‖c - (⟨((-13257 / 8192) : ℚ), ((-81 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0135
  apply criticalBallCertificate_not_mem (P := ⟨-1956387889481340206186496, -23906980319527578894336, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0136 : ∀ c : ℂ, ‖c - (⟨((-6627 / 4096) : ℚ), ((-85 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0136
  apply criticalBallCertificate_not_mem (P := ⟨-1955945167623571176947712, -25087571940244990197760, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0137 : ∀ c : ℂ, ‖c - (⟨((-6625 / 4096) : ℚ), ((-87 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0137
  apply criticalBallCertificate_not_mem (P := ⟨-1955354871813212471296000, -25677867750603695849472, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0138 : ∀ c : ℂ, ‖c - (⟨((-6625 / 4096) : ℚ), ((-85 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0138
  apply criticalBallCertificate_not_mem (P := ⟨-1955354871813212471296000, -25087571940244990197760, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0139 : ∀ c : ℂ, ‖c - (⟨((-6627 / 4096) : ℚ), ((-83 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0139
  apply criticalBallCertificate_not_mem (P := ⟨-1955945167623571176947712, -24497276129886284546048, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0140 : ∀ c : ℂ, ‖c - (⟨((-13255 / 8192) : ℚ), ((-81 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0140
  apply criticalBallCertificate_not_mem (P := ⟨-1956092741576160853360640, -23906980319527578894336, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0141 : ∀ c : ℂ, ‖c - (⟨((-13253 / 8192) : ℚ), ((-81 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0141
  apply criticalBallCertificate_not_mem (P := ⟨-1955797593670981500534784, -23906980319527578894336, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0142 : ∀ c : ℂ, ‖c - (⟨((-6625 / 4096) : ℚ), ((-83 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0142
  apply criticalBallCertificate_not_mem (P := ⟨-1955354871813212471296000, -24497276129886284546048, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0143 : ∀ c : ℂ, ‖c - (⟨((-6625 / 4096) : ℚ), ((-81 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0143
  apply criticalBallCertificate_not_mem (P := ⟨-1955354871813212471296000, -23906980319527578894336, 417402170410649030797⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0144 : ∀ c : ℂ, ‖c - (⟨((-53119 / 32768) : ℚ), ((-615 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0144
  apply criticalBallCertificate_not_mem (P := ⟨-1959745196902755344580608, -22689495210662748487680, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0145 : ∀ c : ℂ, ‖c - (⟨((-53119 / 32768) : ℚ), ((-613 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0145
  apply criticalBallCertificate_not_mem (P := ⟨-1959745196902755344580608, -22615708234367910281216, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0146 : ∀ c : ℂ, ‖c - (⟨((-53117 / 32768) : ℚ), ((-615 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0146
  apply criticalBallCertificate_not_mem (P := ⟨-1959671409926460506374144, -22689495210662748487680, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0147 : ∀ c : ℂ, ‖c - (⟨((-53117 / 32768) : ℚ), ((-613 / 32768) : ℚ)⟩ : ℂ)‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0147
  apply criticalBallCertificate_not_mem (P := ⟨-1959671409926460506374144, -22615708234367910281216, 52175271301331128851⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0148 : ∀ c : ℂ, ‖c - (⟨((-53119 / 32768) : ℚ), ((-305 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0148
  apply criticalBallCertificate_not_mem (P := ⟨-1959745196902755344580608, -22505027769925652971520, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0149 : ∀ c : ℂ, ‖c - (⟨((-53117 / 32768) : ℚ), ((-305 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0149
  apply criticalBallCertificate_not_mem (P := ⟨-1959671409926460506374144, -22505027769925652971520, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0150 : ∀ c : ℂ, ‖c - (⟨((-53115 / 32768) : ℚ), ((-307 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0150
  apply criticalBallCertificate_not_mem (P := ⟨-1959597622950165668167680, -22652601722515329384448, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0151 : ∀ c : ℂ, ‖c - (⟨((-53113 / 32768) : ℚ), ((-307 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0151
  apply criticalBallCertificate_not_mem (P := ⟨-1959523835973870829961216, -22652601722515329384448, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0152 : ∀ c : ℂ, ‖c - (⟨((-53115 / 32768) : ℚ), ((-305 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0152
  apply criticalBallCertificate_not_mem (P := ⟨-1959597622950165668167680, -22505027769925652971520, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0153 : ∀ c : ℂ, ‖c - (⟨((-53113 / 32768) : ℚ), ((-305 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0153
  apply criticalBallCertificate_not_mem (P := ⟨-1959523835973870829961216, -22505027769925652971520, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0154 : ∀ c : ℂ, ‖c - (⟨((-53111 / 32768) : ℚ), ((-307 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0154
  apply criticalBallCertificate_not_mem (P := ⟨-1959450048997575991754752, -22652601722515329384448, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0155 : ∀ c : ℂ, ‖c - (⟨((-53109 / 32768) : ℚ), ((-307 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0155
  apply criticalBallCertificate_not_mem (P := ⟨-1959376262021281153548288, -22652601722515329384448, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0156 : ∀ c : ℂ, ‖c - (⟨((-53111 / 32768) : ℚ), ((-305 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0156
  apply criticalBallCertificate_not_mem (P := ⟨-1959450048997575991754752, -22505027769925652971520, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0157 : ∀ c : ℂ, ‖c - (⟨((-53109 / 32768) : ℚ), ((-305 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0157
  apply criticalBallCertificate_not_mem (P := ⟨-1959376262021281153548288, -22505027769925652971520, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0158 : ∀ c : ℂ, ‖c - (⟨((-53107 / 32768) : ℚ), ((-307 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0158
  apply criticalBallCertificate_not_mem (P := ⟨-1959302475044986315341824, -22652601722515329384448, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0159 : ∀ c : ℂ, ‖c - (⟨((-53105 / 32768) : ℚ), ((-307 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0159
  apply criticalBallCertificate_not_mem (P := ⟨-1959228688068691477135360, -22652601722515329384448, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0160 : ∀ c : ℂ, ‖c - (⟨((-53107 / 32768) : ℚ), ((-305 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0160
  apply criticalBallCertificate_not_mem (P := ⟨-1959302475044986315341824, -22505027769925652971520, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0161 : ∀ c : ℂ, ‖c - (⟨((-53105 / 32768) : ℚ), ((-305 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0161
  apply criticalBallCertificate_not_mem (P := ⟨-1959228688068691477135360, -22505027769925652971520, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0162 : ∀ c : ℂ, ‖c - (⟨((-53103 / 32768) : ℚ), ((-307 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0162
  apply criticalBallCertificate_not_mem (P := ⟨-1959154901092396638928896, -22652601722515329384448, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0163 : ∀ c : ℂ, ‖c - (⟨((-53101 / 32768) : ℚ), ((-307 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0163
  apply criticalBallCertificate_not_mem (P := ⟨-1959081114116101800722432, -22652601722515329384448, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0164 : ∀ c : ℂ, ‖c - (⟨((-26551 / 16384) : ℚ), ((-305 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0164
  apply criticalBallCertificate_not_mem (P := ⟨-1959118007604249219825664, -22505027769925652971520, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0165 : ∀ c : ℂ, ‖c - (⟨((-26549 / 16384) : ℚ), ((-307 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0165
  apply criticalBallCertificate_not_mem (P := ⟨-1958970433651659543412736, -22652601722515329384448, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0166 : ∀ c : ℂ, ‖c - (⟨((-26549 / 16384) : ℚ), ((-305 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0166
  apply criticalBallCertificate_not_mem (P := ⟨-1958970433651659543412736, -22505027769925652971520, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0167 : ∀ c : ℂ, ‖c - (⟨((-26547 / 16384) : ℚ), ((-311 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0167
  apply criticalBallCertificate_not_mem (P := ⟨-1958822859699069866999808, -22947749627694682210304, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0168 : ∀ c : ℂ, ‖c - (⟨((-26547 / 16384) : ℚ), ((-309 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0168
  apply criticalBallCertificate_not_mem (P := ⟨-1958822859699069866999808, -22800175675105005797376, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0169 : ∀ c : ℂ, ‖c - (⟨((-26545 / 16384) : ℚ), ((-311 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0169
  apply criticalBallCertificate_not_mem (P := ⟨-1958675285746480190586880, -22947749627694682210304, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0170 : ∀ c : ℂ, ‖c - (⟨((-26545 / 16384) : ℚ), ((-309 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0170
  apply criticalBallCertificate_not_mem (P := ⟨-1958675285746480190586880, -22800175675105005797376, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0171 : ∀ c : ℂ, ‖c - (⟨((-26547 / 16384) : ℚ), ((-307 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0171
  apply criticalBallCertificate_not_mem (P := ⟨-1958822859699069866999808, -22652601722515329384448, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0172 : ∀ c : ℂ, ‖c - (⟨((-26547 / 16384) : ℚ), ((-305 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0172
  apply criticalBallCertificate_not_mem (P := ⟨-1958822859699069866999808, -22505027769925652971520, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0173 : ∀ c : ℂ, ‖c - (⟨((-26545 / 16384) : ℚ), ((-307 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0173
  apply criticalBallCertificate_not_mem (P := ⟨-1958675285746480190586880, -22652601722515329384448, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0174 : ∀ c : ℂ, ‖c - (⟨((-26545 / 16384) : ℚ), ((-305 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0174
  apply criticalBallCertificate_not_mem (P := ⟨-1958675285746480190586880, -22505027769925652971520, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0175 : ∀ c : ℂ, ‖c - (⟨((-53119 / 32768) : ℚ), ((-303 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0175
  apply criticalBallCertificate_not_mem (P := ⟨-1959745196902755344580608, -22357453817335976558592, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0176 : ∀ c : ℂ, ‖c - (⟨((-53117 / 32768) : ℚ), ((-303 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0176
  apply criticalBallCertificate_not_mem (P := ⟨-1959671409926460506374144, -22357453817335976558592, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0177 : ∀ c : ℂ, ‖c - (⟨((-53115 / 32768) : ℚ), ((-303 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0177
  apply criticalBallCertificate_not_mem (P := ⟨-1959597622950165668167680, -22357453817335976558592, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0178 : ∀ c : ℂ, ‖c - (⟨((-53113 / 32768) : ℚ), ((-303 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0178
  apply criticalBallCertificate_not_mem (P := ⟨-1959523835973870829961216, -22357453817335976558592, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0179 : ∀ c : ℂ, ‖c - (⟨((-53111 / 32768) : ℚ), ((-303 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0179
  apply criticalBallCertificate_not_mem (P := ⟨-1959450048997575991754752, -22357453817335976558592, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0180 : ∀ c : ℂ, ‖c - (⟨((-53109 / 32768) : ℚ), ((-303 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0180
  apply criticalBallCertificate_not_mem (P := ⟨-1959376262021281153548288, -22357453817335976558592, 82496347424711897177⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0181 : ∀ c : ℂ, ‖c - (⟨((-26555 / 16384) : ℚ), ((-301 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0181
  apply criticalBallCertificate_not_mem (P := ⟨-1959413155509428572651520, -22209879864746300145664, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0182 : ∀ c : ℂ, ‖c - (⟨((-26553 / 16384) : ℚ), ((-303 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0182
  apply criticalBallCertificate_not_mem (P := ⟨-1959265581556838896238592, -22357453817335976558592, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0183 : ∀ c : ℂ, ‖c - (⟨((-26553 / 16384) : ℚ), ((-301 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0183
  apply criticalBallCertificate_not_mem (P := ⟨-1959265581556838896238592, -22209879864746300145664, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0184 : ∀ c : ℂ, ‖c - (⟨((-26551 / 16384) : ℚ), ((-303 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0184
  apply criticalBallCertificate_not_mem (P := ⟨-1959118007604249219825664, -22357453817335976558592, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0185 : ∀ c : ℂ, ‖c - (⟨((-26551 / 16384) : ℚ), ((-301 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0185
  apply criticalBallCertificate_not_mem (P := ⟨-1959118007604249219825664, -22209879864746300145664, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0186 : ∀ c : ℂ, ‖c - (⟨((-26549 / 16384) : ℚ), ((-303 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0186
  apply criticalBallCertificate_not_mem (P := ⟨-1958970433651659543412736, -22357453817335976558592, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0187 : ∀ c : ℂ, ‖c - (⟨((-26549 / 16384) : ℚ), ((-301 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0187
  apply criticalBallCertificate_not_mem (P := ⟨-1958970433651659543412736, -22209879864746300145664, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0188 : ∀ c : ℂ, ‖c - (⟨((-26547 / 16384) : ℚ), ((-303 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0188
  apply criticalBallCertificate_not_mem (P := ⟨-1958822859699069866999808, -22357453817335976558592, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0189 : ∀ c : ℂ, ‖c - (⟨((-26547 / 16384) : ℚ), ((-301 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0189
  apply criticalBallCertificate_not_mem (P := ⟨-1958822859699069866999808, -22209879864746300145664, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0190 : ∀ c : ℂ, ‖c - (⟨((-26545 / 16384) : ℚ), ((-303 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0190
  apply criticalBallCertificate_not_mem (P := ⟨-1958675285746480190586880, -22357453817335976558592, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0191 : ∀ c : ℂ, ‖c - (⟨((-26545 / 16384) : ℚ), ((-301 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0191
  apply criticalBallCertificate_not_mem (P := ⟨-1958675285746480190586880, -22209879864746300145664, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0192 : ∀ c : ℂ, ‖c - (⟨((-26543 / 16384) : ℚ), ((-311 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0192
  apply criticalBallCertificate_not_mem (P := ⟨-1958527711793890514173952, -22947749627694682210304, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0193 : ∀ c : ℂ, ‖c - (⟨((-26543 / 16384) : ℚ), ((-309 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0193
  apply criticalBallCertificate_not_mem (P := ⟨-1958527711793890514173952, -22800175675105005797376, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0194 : ∀ c : ℂ, ‖c - (⟨((-26541 / 16384) : ℚ), ((-311 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0194
  apply criticalBallCertificate_not_mem (P := ⟨-1958380137841300837761024, -22947749627694682210304, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0195 : ∀ c : ℂ, ‖c - (⟨((-26541 / 16384) : ℚ), ((-309 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0195
  apply criticalBallCertificate_not_mem (P := ⟨-1958380137841300837761024, -22800175675105005797376, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0196 : ∀ c : ℂ, ‖c - (⟨((-26543 / 16384) : ℚ), ((-307 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0196
  apply criticalBallCertificate_not_mem (P := ⟨-1958527711793890514173952, -22652601722515329384448, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0197 : ∀ c : ℂ, ‖c - (⟨((-26543 / 16384) : ℚ), ((-305 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0197
  apply criticalBallCertificate_not_mem (P := ⟨-1958527711793890514173952, -22505027769925652971520, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0198 : ∀ c : ℂ, ‖c - (⟨((-26541 / 16384) : ℚ), ((-307 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0198
  apply criticalBallCertificate_not_mem (P := ⟨-1958380137841300837761024, -22652601722515329384448, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0199 : ∀ c : ℂ, ‖c - (⟨((-26541 / 16384) : ℚ), ((-305 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0199
  apply criticalBallCertificate_not_mem (P := ⟨-1958380137841300837761024, -22505027769925652971520, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0200 : ∀ c : ℂ, ‖c - (⟨((-26539 / 16384) : ℚ), ((-311 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0200
  apply criticalBallCertificate_not_mem (P := ⟨-1958232563888711161348096, -22947749627694682210304, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0201 : ∀ c : ℂ, ‖c - (⟨((-26539 / 16384) : ℚ), ((-309 / 16384) : ℚ)⟩ : ℂ)‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0201
  apply criticalBallCertificate_not_mem (P := ⟨-1958232563888711161348096, -22800175675105005797376, 104350542602662257700⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0202 : ∀ c : ℂ, ‖c - (⟨((-26537 / 16384) : ℚ), ((-155 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0202
  apply criticalBallCertificate_not_mem (P := ⟨-1958084989936121484935168, -22873962651399844003840, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0203 : ∀ c : ℂ, ‖c - (⟨((-26539 / 16384) : ℚ), ((-153 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0203
  apply criticalBallCertificate_not_mem (P := ⟨-1958232563888711161348096, -22578814746220491177984, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0204 : ∀ c : ℂ, ‖c - (⟨((-26537 / 16384) : ℚ), ((-153 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0204
  apply criticalBallCertificate_not_mem (P := ⟨-1958084989936121484935168, -22578814746220491177984, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0205 : ∀ c : ℂ, ‖c - (⟨((-13267 / 8192) : ℚ), ((-159 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0205
  apply criticalBallCertificate_not_mem (P := ⟨-1957863629007236970315776, -23464258461758549655552, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0206 : ∀ c : ℂ, ‖c - (⟨((-13267 / 8192) : ℚ), ((-157 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0206
  apply criticalBallCertificate_not_mem (P := ⟨-1957863629007236970315776, -23169110556579196829696, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0207 : ∀ c : ℂ, ‖c - (⟨((-13265 / 8192) : ℚ), ((-159 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0207
  apply criticalBallCertificate_not_mem (P := ⟨-1957568481102057617489920, -23464258461758549655552, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0208 : ∀ c : ℂ, ‖c - (⟨((-13265 / 8192) : ℚ), ((-157 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0208
  apply criticalBallCertificate_not_mem (P := ⟨-1957568481102057617489920, -23169110556579196829696, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0209 : ∀ c : ℂ, ‖c - (⟨((-26535 / 16384) : ℚ), ((-155 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0209
  apply criticalBallCertificate_not_mem (P := ⟨-1957937415983531808522240, -22873962651399844003840, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0210 : ∀ c : ℂ, ‖c - (⟨((-26533 / 16384) : ℚ), ((-155 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0210
  apply criticalBallCertificate_not_mem (P := ⟨-1957789842030942132109312, -22873962651399844003840, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0211 : ∀ c : ℂ, ‖c - (⟨((-26535 / 16384) : ℚ), ((-153 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0211
  apply criticalBallCertificate_not_mem (P := ⟨-1957937415983531808522240, -22578814746220491177984, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0212 : ∀ c : ℂ, ‖c - (⟨((-26533 / 16384) : ℚ), ((-153 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0212
  apply criticalBallCertificate_not_mem (P := ⟨-1957789842030942132109312, -22578814746220491177984, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0213 : ∀ c : ℂ, ‖c - (⟨((-13265 / 8192) : ℚ), ((-155 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0213
  apply criticalBallCertificate_not_mem (P := ⟨-1957568481102057617489920, -22873962651399844003840, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0214 : ∀ c : ℂ, ‖c - (⟨((-13265 / 8192) : ℚ), ((-153 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0214
  apply criticalBallCertificate_not_mem (P := ⟨-1957568481102057617489920, -22578814746220491177984, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0215 : ∀ c : ℂ, ‖c - (⟨((-26543 / 16384) : ℚ), ((-151 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0215
  apply criticalBallCertificate_not_mem (P := ⟨-1958527711793890514173952, -22283666841041138352128, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0216 : ∀ c : ℂ, ‖c - (⟨((-26541 / 16384) : ℚ), ((-151 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0216
  apply criticalBallCertificate_not_mem (P := ⟨-1958380137841300837761024, -22283666841041138352128, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0217 : ∀ c : ℂ, ‖c - (⟨((-26539 / 16384) : ℚ), ((-151 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0217
  apply criticalBallCertificate_not_mem (P := ⟨-1958232563888711161348096, -22283666841041138352128, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0218 : ∀ c : ℂ, ‖c - (⟨((-26537 / 16384) : ℚ), ((-151 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0218
  apply criticalBallCertificate_not_mem (P := ⟨-1958084989936121484935168, -22283666841041138352128, 164992694849423794353⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0219 : ∀ c : ℂ, ‖c - (⟨((-13263 / 8192) : ℚ), ((-159 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0219
  apply criticalBallCertificate_not_mem (P := ⟨-1957273333196878264664064, -23464258461758549655552, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0220 : ∀ c : ℂ, ‖c - (⟨((-13263 / 8192) : ℚ), ((-157 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0220
  apply criticalBallCertificate_not_mem (P := ⟨-1957273333196878264664064, -23169110556579196829696, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0221 : ∀ c : ℂ, ‖c - (⟨((-13261 / 8192) : ℚ), ((-159 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0221
  apply criticalBallCertificate_not_mem (P := ⟨-1956978185291698911838208, -23464258461758549655552, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0222 : ∀ c : ℂ, ‖c - (⟨((-13261 / 8192) : ℚ), ((-157 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0222
  apply criticalBallCertificate_not_mem (P := ⟨-1956978185291698911838208, -23169110556579196829696, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0223 : ∀ c : ℂ, ‖c - (⟨((-13263 / 8192) : ℚ), ((-155 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0223
  apply criticalBallCertificate_not_mem (P := ⟨-1957273333196878264664064, -22873962651399844003840, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0224 : ∀ c : ℂ, ‖c - (⟨((-13263 / 8192) : ℚ), ((-153 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0224
  apply criticalBallCertificate_not_mem (P := ⟨-1957273333196878264664064, -22578814746220491177984, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0225 : ∀ c : ℂ, ‖c - (⟨((-13261 / 8192) : ℚ), ((-155 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0225
  apply criticalBallCertificate_not_mem (P := ⟨-1956978185291698911838208, -22873962651399844003840, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0226 : ∀ c : ℂ, ‖c - (⟨((-13261 / 8192) : ℚ), ((-153 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0226
  apply criticalBallCertificate_not_mem (P := ⟨-1956978185291698911838208, -22578814746220491177984, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0227 : ∀ c : ℂ, ‖c - (⟨((-13259 / 8192) : ℚ), ((-159 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0227
  apply criticalBallCertificate_not_mem (P := ⟨-1956683037386519559012352, -23464258461758549655552, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0228 : ∀ c : ℂ, ‖c - (⟨((-13259 / 8192) : ℚ), ((-157 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0228
  apply criticalBallCertificate_not_mem (P := ⟨-1956683037386519559012352, -23169110556579196829696, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0229 : ∀ c : ℂ, ‖c - (⟨((-13257 / 8192) : ℚ), ((-79 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0229
  apply criticalBallCertificate_not_mem (P := ⟨-1956387889481340206186496, -23316684509168873242624, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0230 : ∀ c : ℂ, ‖c - (⟨((-13259 / 8192) : ℚ), ((-155 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0230
  apply criticalBallCertificate_not_mem (P := ⟨-1956683037386519559012352, -22873962651399844003840, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0231 : ∀ c : ℂ, ‖c - (⟨((-13259 / 8192) : ℚ), ((-153 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0231
  apply criticalBallCertificate_not_mem (P := ⟨-1956683037386519559012352, -22578814746220491177984, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0232 : ∀ c : ℂ, ‖c - (⟨((-13257 / 8192) : ℚ), ((-155 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0232
  apply criticalBallCertificate_not_mem (P := ⟨-1956387889481340206186496, -22873962651399844003840, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0233 : ∀ c : ℂ, ‖c - (⟨((-13257 / 8192) : ℚ), ((-153 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0233
  apply criticalBallCertificate_not_mem (P := ⟨-1956387889481340206186496, -22578814746220491177984, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0234 : ∀ c : ℂ, ‖c - (⟨((-13255 / 8192) : ℚ), ((-79 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0234
  apply criticalBallCertificate_not_mem (P := ⟨-1956092741576160853360640, -23316684509168873242624, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0235 : ∀ c : ℂ, ‖c - (⟨((-13253 / 8192) : ℚ), ((-79 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0235
  apply criticalBallCertificate_not_mem (P := ⟨-1955797593670981500534784, -23316684509168873242624, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0236 : ∀ c : ℂ, ‖c - (⟨((-13255 / 8192) : ℚ), ((-155 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0236
  apply criticalBallCertificate_not_mem (P := ⟨-1956092741576160853360640, -22873962651399844003840, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0237 : ∀ c : ℂ, ‖c - (⟨((-13255 / 8192) : ℚ), ((-153 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0237
  apply criticalBallCertificate_not_mem (P := ⟨-1956092741576160853360640, -22578814746220491177984, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0238 : ∀ c : ℂ, ‖c - (⟨((-13253 / 8192) : ℚ), ((-155 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0238
  apply criticalBallCertificate_not_mem (P := ⟨-1955797593670981500534784, -22873962651399844003840, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0239 : ∀ c : ℂ, ‖c - (⟨((-13253 / 8192) : ℚ), ((-153 / 8192) : ℚ)⟩ : ℂ)‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0239
  apply criticalBallCertificate_not_mem (P := ⟨-1955797593670981500534784, -22578814746220491177984, 208701085205324515399⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0240 : ∀ c : ℂ, ‖c - (⟨((-13251 / 8192) : ℚ), ((-79 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0240
  apply criticalBallCertificate_not_mem (P := ⟨-1955502445765802147708928, -23316684509168873242624, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0241 : ∀ c : ℂ, ‖c - (⟨((-13249 / 8192) : ℚ), ((-79 / 4096) : ℚ)⟩ : ℂ)‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0241
  apply criticalBallCertificate_not_mem (P := ⟨-1955207297860622794883072, -23316684509168873242624, 329985389698847588705⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0242 : ∀ c : ℂ, ‖c - (⟨((-1655 / 1024) : ℚ), ((-31 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0242
  apply criticalBallCertificate_not_mem (P := ⟨-1953879132287315707166720, -36598340242239750406144, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0243 : ∀ c : ℂ, ‖c - (⟨((-1653 / 1024) : ℚ), ((-31 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0243
  apply criticalBallCertificate_not_mem (P := ⟨-1951517949045880884559872, -36598340242239750406144, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0244 : ∀ c : ℂ, ‖c - (⟨((-3307 / 2048) : ℚ), ((-51 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0244
  apply criticalBallCertificate_not_mem (P := ⟨-1952108244856239590211584, -30105086328293988237312, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0245 : ∀ c : ℂ, ‖c - (⟨((-3305 / 2048) : ℚ), ((-51 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0245
  apply criticalBallCertificate_not_mem (P := ⟨-1950927653235522178908160, -30105086328293988237312, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0246 : ∀ c : ℂ, ‖c - (⟨((-3305 / 2048) : ℚ), ((-49 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0246
  apply criticalBallCertificate_not_mem (P := ⟨-1950927653235522178908160, -28924494707576576933888, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0247 : ∀ c : ℂ, ‖c - (⟨((-1651 / 1024) : ℚ), ((-31 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0247
  apply criticalBallCertificate_not_mem (P := ⟨-1949156765804446061953024, -36598340242239750406144, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0248 : ∀ c : ℂ, ‖c - (⟨((-1651 / 1024) : ℚ), ((-29 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0248
  apply criticalBallCertificate_not_mem (P := ⟨-1949156765804446061953024, -34237157000804927799296, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0249 : ∀ c : ℂ, ‖c - (⟨((-1649 / 1024) : ℚ), ((-31 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0249
  apply criticalBallCertificate_not_mem (P := ⟨-1946795582563011239346176, -36598340242239750406144, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0250 : ∀ c : ℂ, ‖c - (⟨((-1649 / 1024) : ℚ), ((-29 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0250
  apply criticalBallCertificate_not_mem (P := ⟨-1946795582563011239346176, -34237157000804927799296, 1669608681642596123182⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0251 : ∀ c : ℂ, ‖c - (⟨((-3303 / 2048) : ℚ), ((-27 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0251
  apply criticalBallCertificate_not_mem (P := ⟨-1949747061614804767604736, -31875973759370105192448, 1319941558795390354814⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0252 : ∀ c : ℂ, ‖c - (⟨((-3301 / 2048) : ℚ), ((-27 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0252
  apply criticalBallCertificate_not_mem (P := ⟨-1948566469994087356301312, -31875973759370105192448, 1319941558795390354814⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0253 : ∀ c : ℂ, ‖c - (⟨((-3303 / 2048) : ℚ), ((-51 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0253
  apply criticalBallCertificate_not_mem (P := ⟨-1949747061614804767604736, -30105086328293988237312, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0254 : ∀ c : ℂ, ‖c - (⟨((-3303 / 2048) : ℚ), ((-49 / 2048) : ℚ)⟩ : ℂ)‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0254
  apply criticalBallCertificate_not_mem (P := ⟨-1949747061614804767604736, -28924494707576576933888, 834804340821298061592⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

theorem globalEscape0255 : ∀ c : ℂ, ‖c - (⟨((-3301 / 2048) : ℚ), ((-25 / 1024) : ℚ)⟩ : ℂ)‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar := by
  intro c hc
  obtain ⟨ss, hs⟩ := globalEscapeCheck0255
  apply criticalBallCertificate_not_mem (P := ⟨-1948566469994087356301312, -29514790517935282585600, 1319941558795390354814⟩) ss hs
  convert hc using 1 <;> norm_num [CriticalBall.center, CriticalBall.rad, criticalBallScale]

end Submission.Obl.characteristic_ray_cover_lower_half
