import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover

open Submission.Obl.attachment_periodic_access_height

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
namespace Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox0128 (h : ∀ c : ℂ, ‖c - (⟨(-111 / 64), (-7 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-7 / 4), (-55 / 32), (-1 / 8), (-3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-111 / 64), (-7 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0129 (h : IntegerParameterRepelling ⟨-1734375000000, -78125000000, 22539028654⟩) : (⟨(-7 / 4), (-55 / 32), (-3 / 32), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0130 (h : IntegerParameterRepelling ⟨-1703125000000, -109375000000, 22539028654⟩) : (⟨(-55 / 32), (-27 / 16), (-1 / 8), (-3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0131 (h : IntegerParameterRepelling ⟨-1703125000000, -78125000000, 22539028654⟩) : (⟨(-55 / 32), (-27 / 16), (-3 / 32), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0132 (h : IntegerParameterRepelling ⟨-1734375000000, -46875000000, 22539028654⟩) : (⟨(-7 / 4), (-55 / 32), (-1 / 16), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0133 (h : IntegerParameterRepelling ⟨-1734375000000, -15625000000, 22539028654⟩) : (⟨(-7 / 4), (-55 / 32), (-1 / 32), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0134 (h : IntegerParameterRepelling ⟨-1703125000000, -46875000000, 22539028654⟩) : (⟨(-55 / 32), (-27 / 16), (-1 / 16), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0135 (h : IntegerParameterRepelling ⟨-1703125000000, -15625000000, 22539028654⟩) : (⟨(-55 / 32), (-27 / 16), (-1 / 32), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0136 (h : ∀ c : ℂ, ‖c - (⟨(-215 / 128), (-7 / 64), (1319941558795390354813 / 75557863725914323419136)⟩ : RationalRayDisk).center‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar) : (⟨(-27 / 16), (-107 / 64), (-1 / 8), (-3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-215 / 128), (-7 / 64), (1319941558795390354813 / 75557863725914323419136)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0137 (h : ∀ c : ℂ, ‖c - (⟨(-213 / 128), (-7 / 64), (1319941558795390354813 / 75557863725914323419136)⟩ : RationalRayDisk).center‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar) : (⟨(-107 / 64), (-53 / 32), (-1 / 8), (-3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-213 / 128), (-7 / 64), (1319941558795390354813 / 75557863725914323419136)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0138 (h : ∀ c : ℂ, ‖c - (⟨(-215 / 128), (-11 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-27 / 16), (-107 / 64), (-3 / 32), (-5 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-215 / 128), (-11 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0139 (h : IntegerParameterRepelling ⟨-1679687500000, -70312500000, 11269514329⟩) : (⟨(-27 / 16), (-107 / 64), (-5 / 64), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0140 (h : ∀ c : ℂ, ‖c - (⟨(-213 / 128), (-11 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-107 / 64), (-53 / 32), (-3 / 32), (-5 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-213 / 128), (-11 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0141 (h : IntegerParameterRepelling ⟨-1664062500000, -70312500000, 11269514329⟩) : (⟨(-107 / 64), (-53 / 32), (-5 / 64), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0142 (h : ∀ c : ℂ, ‖c - (⟨(-211 / 128), (-15 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-53 / 32), (-105 / 64), (-1 / 8), (-7 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-211 / 128), (-15 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0143 (h : ∀ c : ℂ, ‖c - (⟨(-211 / 128), (-13 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-53 / 32), (-105 / 64), (-7 / 64), (-3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-211 / 128), (-13 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0144 (h : ∀ c : ℂ, ‖c - (⟨(-209 / 128), (-15 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-105 / 64), (-13 / 8), (-1 / 8), (-7 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-209 / 128), (-15 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0145 (h : ∀ c : ℂ, ‖c - (⟨(-209 / 128), (-13 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-105 / 64), (-13 / 8), (-7 / 64), (-3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-209 / 128), (-13 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0146 (h : ∀ c : ℂ, ‖c - (⟨(-211 / 128), (-11 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-53 / 32), (-105 / 64), (-3 / 32), (-5 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-211 / 128), (-11 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0147 (h : IntegerParameterRepelling ⟨-1648437500000, -70312500000, 11269514329⟩) : (⟨(-53 / 32), (-105 / 64), (-5 / 64), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0148 (h : ∀ c : ℂ, ‖c - (⟨(-209 / 128), (-11 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-105 / 64), (-13 / 8), (-3 / 32), (-5 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-209 / 128), (-11 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0149 (h : ∀ c : ℂ, ‖c - (⟨(-419 / 256), (-9 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-105 / 64), (-209 / 128), (-5 / 64), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-419 / 256), (-9 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0150 (h : ∀ c : ℂ, ‖c - (⟨(-417 / 256), (-9 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-209 / 128), (-13 / 8), (-5 / 64), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-417 / 256), (-9 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0151 (h : IntegerParameterRepelling ⟨-1671875000000, -46875000000, 22539028654⟩) : (⟨(-27 / 16), (-53 / 32), (-1 / 16), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0152 (h : IntegerParameterRepelling ⟨-1679687500000, -23437500000, 11269514329⟩) : (⟨(-27 / 16), (-107 / 64), (-1 / 32), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0153 (h : IntegerParameterRepelling ⟨-1679687500000, -7812500000, 11269514329⟩) : (⟨(-27 / 16), (-107 / 64), (-1 / 64), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0154 (h : IntegerParameterRepelling ⟨-1664062500000, -23437500000, 11269514329⟩) : (⟨(-107 / 64), (-53 / 32), (-1 / 32), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0155 (h : IntegerParameterRepelling ⟨-1664062500000, -7812500000, 11269514329⟩) : (⟨(-107 / 64), (-53 / 32), (-1 / 64), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0156 (h : IntegerParameterRepelling ⟨-1648437500000, -54687500000, 11269514329⟩) : (⟨(-53 / 32), (-105 / 64), (-1 / 16), (-3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0157 (h : IntegerParameterRepelling ⟨-1648437500000, -39062500000, 11269514329⟩) : (⟨(-53 / 32), (-105 / 64), (-3 / 64), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0158 (h : ∀ c : ℂ, ‖c - (⟨(-419 / 256), (-15 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-105 / 64), (-209 / 128), (-1 / 16), (-7 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-419 / 256), (-15 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0159 (h : ∀ c : ℂ, ‖c - (⟨(-419 / 256), (-13 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-105 / 64), (-209 / 128), (-7 / 128), (-3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-419 / 256), (-13 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0160 (h : ∀ c : ℂ, ‖c - (⟨(-417 / 256), (-15 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-209 / 128), (-13 / 8), (-1 / 16), (-7 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-417 / 256), (-15 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0161 (h : ∀ c : ℂ, ‖c - (⟨(-417 / 256), (-13 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-209 / 128), (-13 / 8), (-7 / 128), (-3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-417 / 256), (-13 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0162 (h : IntegerParameterRepelling ⟨-1636718750000, -42968750000, 5634757166⟩) : (⟨(-105 / 64), (-209 / 128), (-3 / 64), (-5 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0163 (h : IntegerParameterRepelling ⟨-1636718750000, -35156250000, 5634757166⟩) : (⟨(-105 / 64), (-209 / 128), (-5 / 128), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0164 (h : IntegerParameterRepelling ⟨-1628906250000, -42968750000, 5634757166⟩) : (⟨(-209 / 128), (-13 / 8), (-3 / 64), (-5 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0165 (h : IntegerParameterRepelling ⟨-1628906250000, -35156250000, 5634757166⟩) : (⟨(-209 / 128), (-13 / 8), (-5 / 128), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0166 (h : IntegerParameterRepelling ⟨-1652343750000, -27343750000, 5634757166⟩) : (⟨(-53 / 32), (-211 / 128), (-1 / 32), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0167 (h : IntegerParameterRepelling ⟨-1652343750000, -19531250000, 5634757166⟩) : (⟨(-53 / 32), (-211 / 128), (-3 / 128), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0168 (h : IntegerParameterRepelling ⟨-1644531250000, -27343750000, 5634757166⟩) : (⟨(-211 / 128), (-105 / 64), (-1 / 32), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0169 (h : IntegerParameterRepelling ⟨-1644531250000, -19531250000, 5634757166⟩) : (⟨(-211 / 128), (-105 / 64), (-3 / 128), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0170 (h : IntegerParameterRepelling ⟨-1652343750000, -11718750000, 5634757166⟩) : (⟨(-53 / 32), (-211 / 128), (-1 / 64), (-1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0171 (h : IntegerParameterRepelling ⟨-1652343750000, -3906250000, 5634757166⟩) : (⟨(-53 / 32), (-211 / 128), (-1 / 128), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0172 (h : IntegerParameterRepelling ⟨-1644531250000, -11718750000, 5634757166⟩) : (⟨(-211 / 128), (-105 / 64), (-1 / 64), (-1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0173 (h : IntegerParameterRepelling ⟨-1644531250000, -3906250000, 5634757166⟩) : (⟨(-211 / 128), (-105 / 64), (-1 / 128), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0174 (h : IntegerParameterRepelling ⟨-1636718750000, -27343750000, 5634757166⟩) : (⟨(-105 / 64), (-209 / 128), (-1 / 32), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0175 (h : IntegerParameterRepelling ⟨-1638671875000, -21484375000, 2817378585⟩) : (⟨(-105 / 64), (-419 / 256), (-3 / 128), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0176 (h : IntegerParameterRepelling ⟨-1638671875000, -17578125000, 2817378585⟩) : (⟨(-105 / 64), (-419 / 256), (-5 / 256), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0177 (h : IntegerParameterRepelling ⟨-1634765625000, -21484375000, 2817378585⟩) : (⟨(-419 / 256), (-209 / 128), (-3 / 128), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0178 (h : IntegerParameterRepelling ⟨-1634765625000, -17578125000, 2817378585⟩) : (⟨(-419 / 256), (-209 / 128), (-5 / 256), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0179 (h : IntegerParameterRepelling ⟨-1628906250000, -27343750000, 5634757166⟩) : (⟨(-209 / 128), (-13 / 8), (-1 / 32), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0180 (h : IntegerParameterRepelling ⟨-1630859375000, -21484375000, 2817378585⟩) : (⟨(-209 / 128), (-417 / 256), (-3 / 128), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0181 (h : IntegerParameterRepelling ⟨-1630859375000, -17578125000, 2817378585⟩) : (⟨(-209 / 128), (-417 / 256), (-5 / 256), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0182 (h : IntegerParameterRepelling ⟨-1627929687500, -22460937500, 1408689294⟩) : (⟨(-417 / 256), (-833 / 512), (-3 / 128), (-11 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0183 (h : IntegerParameterRepelling ⟨-1627929687500, -20507812500, 1408689294⟩) : (⟨(-417 / 256), (-833 / 512), (-11 / 512), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0184 (h : IntegerParameterRepelling ⟨-1625976562500, -22460937500, 1408689294⟩) : (⟨(-833 / 512), (-13 / 8), (-3 / 128), (-11 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0185 (h : IntegerParameterRepelling ⟨-1625976562500, -20507812500, 1408689294⟩) : (⟨(-833 / 512), (-13 / 8), (-11 / 512), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0186 (h : IntegerParameterRepelling ⟨-1627929687500, -18554687500, 1408689294⟩) : (⟨(-417 / 256), (-833 / 512), (-5 / 256), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0187 (h : IntegerParameterRepelling ⟨-1627929687500, -16601562500, 1408689294⟩) : (⟨(-417 / 256), (-833 / 512), (-9 / 512), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0188 (h : IntegerParameterRepelling ⟨-1626464843750, -19042968750, 704344649⟩) : (⟨(-833 / 512), (-1665 / 1024), (-5 / 256), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0189 (h : IntegerParameterRepelling ⟨-1626464843750, -18066406250, 704344649⟩) : (⟨(-833 / 512), (-1665 / 1024), (-19 / 1024), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0190 (h : IntegerParameterRepelling ⟨-1625488281250, -19042968750, 704344649⟩) : (⟨(-1665 / 1024), (-13 / 8), (-5 / 256), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0191 (h : IntegerParameterRepelling ⟨-1625488281250, -18066406250, 704344649⟩) : (⟨(-1665 / 1024), (-13 / 8), (-19 / 1024), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0192 (h : IntegerParameterRepelling ⟨-1625976562500, -16601562500, 1408689294⟩) : (⟨(-833 / 512), (-13 / 8), (-9 / 512), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0193 (h : IntegerParameterRepelling ⟨-1636718750000, -11718750000, 5634757166⟩) : (⟨(-105 / 64), (-209 / 128), (-1 / 64), (-1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0194 (h : IntegerParameterRepelling ⟨-1636718750000, -3906250000, 5634757166⟩) : (⟨(-105 / 64), (-209 / 128), (-1 / 128), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0195 (h : IntegerParameterRepelling ⟨-1630859375000, -13671875000, 2817378585⟩) : (⟨(-209 / 128), (-417 / 256), (-1 / 64), (-3 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0196 (h : IntegerParameterRepelling ⟨-1630859375000, -9765625000, 2817378585⟩) : (⟨(-209 / 128), (-417 / 256), (-3 / 256), (-1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0197 (h : IntegerParameterRepelling ⟨-1626953125000, -13671875000, 2817378585⟩) : (⟨(-417 / 256), (-13 / 8), (-1 / 64), (-3 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0198 (h : IntegerParameterRepelling ⟨-1626953125000, -9765625000, 2817378585⟩) : (⟨(-417 / 256), (-13 / 8), (-3 / 256), (-1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0199 (h : IntegerParameterRepelling ⟨-1628906250000, -3906250000, 5634757166⟩) : (⟨(-209 / 128), (-13 / 8), (-1 / 128), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0200 (h : ∀ c : ℂ, ‖c - (⟨(-103 / 64), (-7 / 32), (21119064940726245677007 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-13 / 8), (-51 / 32), (-1 / 4), (-3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-103 / 64), (-7 / 32), (21119064940726245677007 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0201 (h : ∀ c : ℂ, ‖c - (⟨(-101 / 64), (-7 / 32), (21119064940726245677007 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((21119064940726245677007 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-51 / 32), (-25 / 16), (-1 / 4), (-3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-101 / 64), (-7 / 32), (21119064940726245677007 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0202 (h : ∀ c : ℂ, ‖c - (⟨(-103 / 64), (-11 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-13 / 8), (-51 / 32), (-3 / 16), (-5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-103 / 64), (-11 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0203 (h : ∀ c : ℂ, ‖c - (⟨(-103 / 64), (-9 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-13 / 8), (-51 / 32), (-5 / 32), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-103 / 64), (-9 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0204 (h : ∀ c : ℂ, ‖c - (⟨(-101 / 64), (-11 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-51 / 32), (-25 / 16), (-3 / 16), (-5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-101 / 64), (-11 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0205 (h : ∀ c : ℂ, ‖c - (⟨(-203 / 128), (-9 / 64), (1319941558795390354813 / 75557863725914323419136)⟩ : RationalRayDisk).center‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar) : (⟨(-51 / 32), (-101 / 64), (-5 / 32), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-203 / 128), (-9 / 64), (1319941558795390354813 / 75557863725914323419136)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0206 (h : ∀ c : ℂ, ‖c - (⟨(-201 / 128), (-9 / 64), (1319941558795390354813 / 75557863725914323419136)⟩ : RationalRayDisk).center‖ ≤ ((1319941558795390354813 / 75557863725914323419136) : ℝ) → c ∉ Mandelbar) : (⟨(-101 / 64), (-25 / 16), (-5 / 32), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-201 / 128), (-9 / 64), (1319941558795390354813 / 75557863725914323419136)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0207 (h : IntegerParameterRepelling ⟨-1531250000000, -218750000000, 45078057304⟩) : (⟨(-25 / 16), (-3 / 2), (-1 / 4), (-3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0208 (h : ∀ c : ℂ, ‖c - (⟨(-99 / 64), (-11 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-25 / 16), (-49 / 32), (-3 / 16), (-5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-99 / 64), (-11 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0209 (h : IntegerParameterRepelling ⟨-1546875000000, -140625000000, 22539028654⟩) : (⟨(-25 / 16), (-49 / 32), (-5 / 32), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0210 (h : ∀ c : ℂ, ‖c - (⟨(-97 / 64), (-11 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((26713738906281537970893 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-49 / 32), (-3 / 2), (-3 / 16), (-5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-97 / 64), (-11 / 64), (26713738906281537970893 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0211 (h : IntegerParameterRepelling ⟨-1515625000000, -140625000000, 22539028654⟩) : (⟨(-49 / 32), (-3 / 2), (-5 / 32), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0212 (h : ∀ c : ℂ, ‖c - (⟨(-207 / 128), (-15 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-13 / 8), (-103 / 64), (-1 / 8), (-7 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-207 / 128), (-15 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0213 (h : ∀ c : ℂ, ‖c - (⟨(-207 / 128), (-13 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-13 / 8), (-103 / 64), (-7 / 64), (-3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-207 / 128), (-13 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0214 (h : ∀ c : ℂ, ‖c - (⟨(-205 / 128), (-15 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-103 / 64), (-51 / 32), (-1 / 8), (-7 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-205 / 128), (-15 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0215 (h : ∀ c : ℂ, ‖c - (⟨(-205 / 128), (-13 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-103 / 64), (-51 / 32), (-7 / 64), (-3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-205 / 128), (-13 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0216 (h : ∀ c : ℂ, ‖c - (⟨(-207 / 128), (-11 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-13 / 8), (-103 / 64), (-3 / 32), (-5 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-207 / 128), (-11 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0217 (h : ∀ c : ℂ, ‖c - (⟨(-415 / 256), (-9 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-13 / 8), (-207 / 128), (-5 / 64), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-415 / 256), (-9 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0218 (h : ∀ c : ℂ, ‖c - (⟨(-413 / 256), (-9 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-207 / 128), (-103 / 64), (-5 / 64), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-413 / 256), (-9 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0219 (h : ∀ c : ℂ, ‖c - (⟨(-205 / 128), (-11 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-103 / 64), (-51 / 32), (-3 / 32), (-5 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-205 / 128), (-11 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0220 (h : ∀ c : ℂ, ‖c - (⟨(-411 / 256), (-9 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-103 / 64), (-205 / 128), (-5 / 64), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-411 / 256), (-9 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0221 (h : ∀ c : ℂ, ‖c - (⟨(-409 / 256), (-9 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-205 / 128), (-51 / 32), (-5 / 64), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-409 / 256), (-9 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0222 (h : ∀ c : ℂ, ‖c - (⟨(-203 / 128), (-15 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-51 / 32), (-101 / 64), (-1 / 8), (-7 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-203 / 128), (-15 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0223 (h : ∀ c : ℂ, ‖c - (⟨(-203 / 128), (-13 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-51 / 32), (-101 / 64), (-7 / 64), (-3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-203 / 128), (-13 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0224 (h : ∀ c : ℂ, ‖c - (⟨(-201 / 128), (-15 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-101 / 64), (-25 / 16), (-1 / 8), (-7 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-201 / 128), (-15 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0225 (h : ∀ c : ℂ, ‖c - (⟨(-201 / 128), (-13 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-101 / 64), (-25 / 16), (-7 / 64), (-3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-201 / 128), (-13 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0226 (h : ∀ c : ℂ, ‖c - (⟨(-203 / 128), (-11 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((13356869453140768985447 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-51 / 32), (-101 / 64), (-3 / 32), (-5 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-203 / 128), (-11 / 128), (13356869453140768985447 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0227 (h : ∀ c : ℂ, ‖c - (⟨(-407 / 256), (-9 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-51 / 32), (-203 / 128), (-5 / 64), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-407 / 256), (-9 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0228 (h : ∀ c : ℂ, ‖c - (⟨(-405 / 256), (-9 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((10559532470363122838505 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-203 / 128), (-101 / 64), (-5 / 64), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-405 / 256), (-9 / 128), (10559532470363122838505 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0229 (h : IntegerParameterRepelling ⟨-1570312500000, -85937500000, 11269514329⟩) : (⟨(-101 / 64), (-25 / 16), (-3 / 32), (-5 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0230 (h : IntegerParameterRepelling ⟨-1570312500000, -70312500000, 11269514329⟩) : (⟨(-101 / 64), (-25 / 16), (-5 / 64), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0231 (h : ∀ c : ℂ, ‖c - (⟨(-415 / 256), (-15 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-13 / 8), (-207 / 128), (-1 / 16), (-7 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-415 / 256), (-15 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0232 (h : ∀ c : ℂ, ‖c - (⟨(-415 / 256), (-13 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-13 / 8), (-207 / 128), (-7 / 128), (-3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-415 / 256), (-13 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0233 (h : ∀ c : ℂ, ‖c - (⟨(-413 / 256), (-15 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-207 / 128), (-103 / 64), (-1 / 16), (-7 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-413 / 256), (-15 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0234 (h : ∀ c : ℂ, ‖c - (⟨(-413 / 256), (-13 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-207 / 128), (-103 / 64), (-7 / 128), (-3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-413 / 256), (-13 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0235 (h : IntegerParameterRepelling ⟨-1621093750000, -42968750000, 5634757166⟩) : (⟨(-13 / 8), (-207 / 128), (-3 / 64), (-5 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0236 (h : ∀ c : ℂ, ‖c - (⟨(-831 / 512), (-19 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-13 / 8), (-415 / 256), (-5 / 128), (-9 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-831 / 512), (-19 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0237 (h : ∀ c : ℂ, ‖c - (⟨(-831 / 512), (-17 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-13 / 8), (-415 / 256), (-9 / 256), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-831 / 512), (-17 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0238 (h : ∀ c : ℂ, ‖c - (⟨(-829 / 512), (-19 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-415 / 256), (-207 / 128), (-5 / 128), (-9 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-829 / 512), (-19 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0239 (h : ∀ c : ℂ, ‖c - (⟨(-829 / 512), (-17 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-415 / 256), (-207 / 128), (-9 / 256), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-829 / 512), (-17 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0240 (h : ∀ c : ℂ, ‖c - (⟨(-827 / 512), (-11 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-207 / 128), (-413 / 256), (-3 / 64), (-5 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-827 / 512), (-11 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0241 (h : ∀ c : ℂ, ‖c - (⟨(-825 / 512), (-11 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-413 / 256), (-103 / 64), (-3 / 64), (-5 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-825 / 512), (-11 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0242 (h : ∀ c : ℂ, ‖c - (⟨(-827 / 512), (-19 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-207 / 128), (-413 / 256), (-5 / 128), (-9 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-827 / 512), (-19 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0243 (h : IntegerParameterRepelling ⟨-1615234375000, -33203125000, 2817378585⟩) : (⟨(-207 / 128), (-413 / 256), (-9 / 256), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0244 (h : ∀ c : ℂ, ‖c - (⟨(-825 / 512), (-19 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-413 / 256), (-103 / 64), (-5 / 128), (-9 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-825 / 512), (-19 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0245 (h : ∀ c : ℂ, ‖c - (⟨(-1651 / 1024), (-17 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-413 / 256), (-825 / 512), (-9 / 256), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1651 / 1024), (-17 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0246 (h : ∀ c : ℂ, ‖c - (⟨(-1649 / 1024), (-17 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-825 / 512), (-103 / 64), (-9 / 256), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1649 / 1024), (-17 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0247 (h : ∀ c : ℂ, ‖c - (⟨(-411 / 256), (-15 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-103 / 64), (-205 / 128), (-1 / 16), (-7 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-411 / 256), (-15 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0248 (h : ∀ c : ℂ, ‖c - (⟨(-411 / 256), (-13 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-103 / 64), (-205 / 128), (-7 / 128), (-3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-411 / 256), (-13 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0249 (h : ∀ c : ℂ, ‖c - (⟨(-409 / 256), (-15 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-205 / 128), (-51 / 32), (-1 / 16), (-7 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-409 / 256), (-15 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0250 (h : ∀ c : ℂ, ‖c - (⟨(-409 / 256), (-13 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-205 / 128), (-51 / 32), (-7 / 128), (-3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-409 / 256), (-13 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0251 (h : ∀ c : ℂ, ‖c - (⟨(-823 / 512), (-11 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-103 / 64), (-411 / 256), (-3 / 64), (-5 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-823 / 512), (-11 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0252 (h : ∀ c : ℂ, ‖c - (⟨(-821 / 512), (-11 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-411 / 256), (-205 / 128), (-3 / 64), (-5 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-821 / 512), (-11 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0253 (h : ∀ c : ℂ, ‖c - (⟨(-823 / 512), (-19 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-103 / 64), (-411 / 256), (-5 / 128), (-9 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-823 / 512), (-19 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0254 (h : ∀ c : ℂ, ‖c - (⟨(-1647 / 1024), (-17 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-103 / 64), (-823 / 512), (-9 / 256), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1647 / 1024), (-17 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0255 (h : ∀ c : ℂ, ‖c - (⟨(-1645 / 1024), (-17 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-823 / 512), (-411 / 256), (-9 / 256), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1645 / 1024), (-17 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

end Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover
