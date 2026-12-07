import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover

open Submission.Obl.attachment_periodic_access_height

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
namespace Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox0256 (h : ∀ c : ℂ, ‖c - (⟨(-821 / 512), (-19 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-411 / 256), (-205 / 128), (-5 / 128), (-9 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-821 / 512), (-19 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0257 (h : ∀ c : ℂ, ‖c - (⟨(-1643 / 1024), (-17 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-411 / 256), (-821 / 512), (-9 / 256), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1643 / 1024), (-17 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0258 (h : ∀ c : ℂ, ‖c - (⟨(-1641 / 1024), (-17 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-821 / 512), (-205 / 128), (-9 / 256), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1641 / 1024), (-17 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0259 (h : ∀ c : ℂ, ‖c - (⟨(-819 / 512), (-11 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-205 / 128), (-409 / 256), (-3 / 64), (-5 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-819 / 512), (-11 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0260 (h : ∀ c : ℂ, ‖c - (⟨(-817 / 512), (-11 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-409 / 256), (-51 / 32), (-3 / 64), (-5 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-817 / 512), (-11 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0261 (h : ∀ c : ℂ, ‖c - (⟨(-819 / 512), (-19 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-205 / 128), (-409 / 256), (-5 / 128), (-9 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-819 / 512), (-19 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0262 (h : ∀ c : ℂ, ‖c - (⟨(-819 / 512), (-17 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-205 / 128), (-409 / 256), (-9 / 256), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-819 / 512), (-17 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0263 (h : ∀ c : ℂ, ‖c - (⟨(-817 / 512), (-19 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-409 / 256), (-51 / 32), (-5 / 128), (-9 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-817 / 512), (-19 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0264 (h : ∀ c : ℂ, ‖c - (⟨(-817 / 512), (-17 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-409 / 256), (-51 / 32), (-9 / 256), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-817 / 512), (-17 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0265 (h : IntegerParameterRepelling ⟨-1623046875000, -29296875000, 2817378585⟩) : (⟨(-13 / 8), (-415 / 256), (-1 / 32), (-7 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0266 (h : IntegerParameterRepelling ⟨-1623046875000, -25390625000, 2817378585⟩) : (⟨(-13 / 8), (-415 / 256), (-7 / 256), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0267 (h : IntegerParameterRepelling ⟨-1619140625000, -29296875000, 2817378585⟩) : (⟨(-415 / 256), (-207 / 128), (-1 / 32), (-7 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0268 (h : IntegerParameterRepelling ⟨-1619140625000, -25390625000, 2817378585⟩) : (⟨(-415 / 256), (-207 / 128), (-7 / 256), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0269 (h : IntegerParameterRepelling ⟨-1624023437500, -22460937500, 1408689294⟩) : (⟨(-13 / 8), (-831 / 512), (-3 / 128), (-11 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0270 (h : IntegerParameterRepelling ⟨-1624511718750, -20996093750, 704344649⟩) : (⟨(-13 / 8), (-1663 / 1024), (-11 / 512), (-21 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0271 (h : IntegerParameterRepelling ⟨-1624511718750, -20019531250, 704344649⟩) : (⟨(-13 / 8), (-1663 / 1024), (-21 / 1024), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0272 (h : IntegerParameterRepelling ⟨-1623535156250, -20996093750, 704344649⟩) : (⟨(-1663 / 1024), (-831 / 512), (-11 / 512), (-21 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0273 (h : IntegerParameterRepelling ⟨-1623535156250, -20019531250, 704344649⟩) : (⟨(-1663 / 1024), (-831 / 512), (-21 / 1024), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0274 (h : IntegerParameterRepelling ⟨-1622070312500, -22460937500, 1408689294⟩) : (⟨(-831 / 512), (-415 / 256), (-3 / 128), (-11 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0275 (h : IntegerParameterRepelling ⟨-1622558593750, -20996093750, 704344649⟩) : (⟨(-831 / 512), (-1661 / 1024), (-11 / 512), (-21 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0276 (h : IntegerParameterRepelling ⟨-1622802734375, -20263671875, 352172326⟩) : (⟨(-831 / 512), (-3323 / 2048), (-21 / 1024), (-41 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0277 (h : IntegerParameterRepelling ⟨-1622802734375, -19775390625, 352172326⟩) : (⟨(-831 / 512), (-3323 / 2048), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0278 (h : IntegerParameterRepelling ⟨-1622314453125, -20263671875, 352172326⟩) : (⟨(-3323 / 2048), (-1661 / 1024), (-21 / 1024), (-41 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0279 (h : IntegerParameterRepelling ⟨-1622314453125, -19775390625, 352172326⟩) : (⟨(-3323 / 2048), (-1661 / 1024), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0280 (h : IntegerParameterRepelling ⟨-1621582031250, -20996093750, 704344649⟩) : (⟨(-1661 / 1024), (-415 / 256), (-11 / 512), (-21 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0281 (h : IntegerParameterRepelling ⟨-1621826171875, -20263671875, 352172326⟩) : (⟨(-1661 / 1024), (-3321 / 2048), (-21 / 1024), (-41 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0282 (h : IntegerParameterRepelling ⟨-1621826171875, -19775390625, 352172326⟩) : (⟨(-1661 / 1024), (-3321 / 2048), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0283 (h : IntegerParameterRepelling ⟨-1621337890625, -20263671875, 352172326⟩) : (⟨(-3321 / 2048), (-415 / 256), (-21 / 1024), (-41 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0284 (h : IntegerParameterRepelling ⟨-1621337890625, -19775390625, 352172326⟩) : (⟨(-3321 / 2048), (-415 / 256), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0285 (h : IntegerParameterRepelling ⟨-1624511718750, -19042968750, 704344649⟩) : (⟨(-13 / 8), (-1663 / 1024), (-5 / 256), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0286 (h : IntegerParameterRepelling ⟨-1624511718750, -18066406250, 704344649⟩) : (⟨(-13 / 8), (-1663 / 1024), (-19 / 1024), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0287 (h : IntegerParameterRepelling ⟨-1623779296875, -19287109375, 352172326⟩) : (⟨(-1663 / 1024), (-3325 / 2048), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0288 (h : IntegerParameterRepelling ⟨-1623779296875, -18798828125, 352172326⟩) : (⟨(-1663 / 1024), (-3325 / 2048), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0289 (h : IntegerParameterRepelling ⟨-1623291015625, -19287109375, 352172326⟩) : (⟨(-3325 / 2048), (-831 / 512), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0290 (h : IntegerParameterRepelling ⟨-1623413085938, -18920898438, 176086165⟩) : (⟨(-3325 / 2048), (-6649 / 4096), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0291 (h : IntegerParameterRepelling ⟨-1623413085938, -18676757812, 176086165⟩) : (⟨(-3325 / 2048), (-6649 / 4096), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0292 (h : IntegerParameterRepelling ⟨-1623168945312, -18920898438, 176086165⟩) : (⟨(-6649 / 4096), (-831 / 512), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0293 (h : IntegerParameterRepelling ⟨-1623168945312, -18676757812, 176086165⟩) : (⟨(-6649 / 4096), (-831 / 512), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0294 (h : IntegerParameterRepelling ⟨-1623779296875, -18310546875, 352172326⟩) : (⟨(-1663 / 1024), (-3325 / 2048), (-19 / 1024), (-37 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0295 (h : IntegerParameterRepelling ⟨-1623779296875, -17822265625, 352172326⟩) : (⟨(-1663 / 1024), (-3325 / 2048), (-37 / 2048), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0296 (h : IntegerParameterRepelling ⟨-1623291015625, -18310546875, 352172326⟩) : (⟨(-3325 / 2048), (-831 / 512), (-19 / 1024), (-37 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0297 (h : IntegerParameterRepelling ⟨-1623291015625, -17822265625, 352172326⟩) : (⟨(-3325 / 2048), (-831 / 512), (-37 / 2048), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0298 (h : IntegerParameterRepelling ⟨-1624511718750, -17089843750, 704344649⟩) : (⟨(-13 / 8), (-1663 / 1024), (-9 / 512), (-17 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0299 (h : IntegerParameterRepelling ⟨-1624511718750, -16113281250, 704344649⟩) : (⟨(-13 / 8), (-1663 / 1024), (-17 / 1024), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0300 (h : IntegerParameterRepelling ⟨-1623535156250, -17089843750, 704344649⟩) : (⟨(-1663 / 1024), (-831 / 512), (-9 / 512), (-17 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0301 (h : IntegerParameterRepelling ⟨-1623535156250, -16113281250, 704344649⟩) : (⟨(-1663 / 1024), (-831 / 512), (-17 / 1024), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0302 (h : IntegerParameterRepelling ⟨-1622924804688, -19409179688, 176086165⟩) : (⟨(-831 / 512), (-6647 / 4096), (-5 / 256), (-79 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0303 (h : IntegerParameterRepelling ⟨-1622924804688, -19165039062, 176086165⟩) : (⟨(-831 / 512), (-6647 / 4096), (-79 / 4096), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0304 (h : IntegerParameterRepelling ⟨-1622680664062, -19409179688, 176086165⟩) : (⟨(-6647 / 4096), (-3323 / 2048), (-5 / 256), (-79 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0305 (h : IntegerParameterRepelling ⟨-1622680664062, -19165039062, 176086165⟩) : (⟨(-6647 / 4096), (-3323 / 2048), (-79 / 4096), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0306 (h : IntegerParameterRepelling ⟨-1622924804688, -18920898438, 176086165⟩) : (⟨(-831 / 512), (-6647 / 4096), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0307 (h : IntegerParameterRepelling ⟨-1622924804688, -18676757812, 176086165⟩) : (⟨(-831 / 512), (-6647 / 4096), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0308 (h : IntegerParameterRepelling ⟨-1622741699219, -18981933594, 88043084⟩) : (⟨(-6647 / 4096), (-13293 / 8192), (-39 / 2048), (-155 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0309 (h : IntegerParameterRepelling ⟨-1622741699219, -18859863281, 88043084⟩) : (⟨(-6647 / 4096), (-13293 / 8192), (-155 / 8192), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0310 (h : IntegerParameterRepelling ⟨-1622619628906, -18981933594, 88043084⟩) : (⟨(-13293 / 8192), (-3323 / 2048), (-39 / 2048), (-155 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0311 (h : IntegerParameterRepelling ⟨-1622619628906, -18859863281, 88043084⟩) : (⟨(-13293 / 8192), (-3323 / 2048), (-155 / 8192), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0312 (h : IntegerParameterRepelling ⟨-1622741699219, -18737792969, 88043084⟩) : (⟨(-6647 / 4096), (-13293 / 8192), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0313 (h : IntegerParameterRepelling ⟨-1622741699219, -18615722656, 88043084⟩) : (⟨(-6647 / 4096), (-13293 / 8192), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0314 (h : IntegerParameterRepelling ⟨-1622619628906, -18737792969, 88043084⟩) : (⟨(-13293 / 8192), (-3323 / 2048), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0315 (h : IntegerParameterRepelling ⟨-1622619628906, -18615722656, 88043084⟩) : (⟨(-13293 / 8192), (-3323 / 2048), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0316 (h : IntegerParameterRepelling ⟨-1622436523438, -19409179688, 176086165⟩) : (⟨(-3323 / 2048), (-6645 / 4096), (-5 / 256), (-79 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0317 (h : IntegerParameterRepelling ⟨-1622497558594, -19226074219, 88043084⟩) : (⟨(-3323 / 2048), (-13291 / 8192), (-79 / 4096), (-157 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0318 (h : IntegerParameterRepelling ⟨-1622497558594, -19104003906, 88043084⟩) : (⟨(-3323 / 2048), (-13291 / 8192), (-157 / 8192), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0319 (h : IntegerParameterRepelling ⟨-1622375488281, -19226074219, 88043084⟩) : (⟨(-13291 / 8192), (-6645 / 4096), (-79 / 4096), (-157 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0320 (h : IntegerParameterRepelling ⟨-1622375488281, -19104003906, 88043084⟩) : (⟨(-13291 / 8192), (-6645 / 4096), (-157 / 8192), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0321 (h : IntegerParameterRepelling ⟨-1622192382812, -19409179688, 176086165⟩) : (⟨(-6645 / 4096), (-1661 / 1024), (-5 / 256), (-79 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0322 (h : IntegerParameterRepelling ⟨-1622253417969, -19226074219, 88043084⟩) : (⟨(-6645 / 4096), (-13289 / 8192), (-79 / 4096), (-157 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0323 (h : IntegerParameterRepelling ⟨-1622253417969, -19104003906, 88043084⟩) : (⟨(-6645 / 4096), (-13289 / 8192), (-157 / 8192), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0324 (h : IntegerParameterRepelling ⟨-1622131347656, -19226074219, 88043084⟩) : (⟨(-13289 / 8192), (-1661 / 1024), (-79 / 4096), (-157 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0325 (h : IntegerParameterRepelling ⟨-1622131347656, -19104003906, 88043084⟩) : (⟨(-13289 / 8192), (-1661 / 1024), (-157 / 8192), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0326 (h : IntegerParameterRepelling ⟨-1622528076172, -19012451172, 44021544⟩) : (⟨(-3323 / 2048), (-26583 / 16384), (-39 / 2048), (-311 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0327 (h : IntegerParameterRepelling ⟨-1622528076172, -18951416016, 44021544⟩) : (⟨(-3323 / 2048), (-26583 / 16384), (-311 / 16384), (-155 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0328 (h : IntegerParameterRepelling ⟨-1622467041016, -19012451172, 44021544⟩) : (⟨(-26583 / 16384), (-13291 / 8192), (-39 / 2048), (-311 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0329 (h : IntegerParameterRepelling ⟨-1622467041016, -18951416016, 44021544⟩) : (⟨(-26583 / 16384), (-13291 / 8192), (-311 / 16384), (-155 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0330 (h : IntegerParameterRepelling ⟨-1622528076172, -18890380859, 44021544⟩) : (⟨(-3323 / 2048), (-26583 / 16384), (-155 / 8192), (-309 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0331 (h : IntegerParameterRepelling ⟨-1622528076172, -18829345703, 44021544⟩) : (⟨(-3323 / 2048), (-26583 / 16384), (-309 / 16384), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0332 (h : IntegerParameterRepelling ⟨-1622467041016, -18890380859, 44021544⟩) : (⟨(-26583 / 16384), (-13291 / 8192), (-155 / 8192), (-309 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0333 (h : IntegerParameterRepelling ⟨-1622467041016, -18829345703, 44021544⟩) : (⟨(-26583 / 16384), (-13291 / 8192), (-309 / 16384), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0334 (h : IntegerParameterRepelling ⟨-1622406005859, -19012451172, 44021544⟩) : (⟨(-13291 / 8192), (-26581 / 16384), (-39 / 2048), (-311 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0335 (h : IntegerParameterRepelling ⟨-1622421264648, -18966674805, 22010774⟩) : (⟨(-13291 / 8192), (-53163 / 32768), (-311 / 16384), (-621 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0336 (h : IntegerParameterRepelling ⟨-1622421264648, -18936157227, 22010774⟩) : (⟨(-13291 / 8192), (-53163 / 32768), (-621 / 32768), (-155 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0337 (h : IntegerParameterRepelling ⟨-1622390747070, -18966674805, 22010774⟩) : (⟨(-53163 / 32768), (-26581 / 16384), (-311 / 16384), (-621 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0338 (h : IntegerParameterRepelling ⟨-1622390747070, -18936157227, 22010774⟩) : (⟨(-53163 / 32768), (-26581 / 16384), (-621 / 32768), (-155 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0339 (h : IntegerParameterRepelling ⟨-1622344970703, -19012451172, 44021544⟩) : (⟨(-26581 / 16384), (-6645 / 4096), (-39 / 2048), (-311 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0340 (h : IntegerParameterRepelling ⟨-1622360229492, -18966674805, 22010774⟩) : (⟨(-26581 / 16384), (-53161 / 32768), (-311 / 16384), (-621 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0341 (h : IntegerParameterRepelling ⟨-1622367858887, -18943786621, 11005389⟩) : (⟨(-26581 / 16384), (-106323 / 65536), (-621 / 32768), (-1241 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0342 (h : IntegerParameterRepelling ⟨-1622367858887, -18928527832, 11005389⟩) : (⟨(-26581 / 16384), (-106323 / 65536), (-1241 / 65536), (-155 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0343 (h : IntegerParameterRepelling ⟨-1622352600098, -18943786621, 11005389⟩) : (⟨(-106323 / 65536), (-53161 / 32768), (-621 / 32768), (-1241 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0344 (h : IntegerParameterRepelling ⟨-1622352600098, -18928527832, 11005389⟩) : (⟨(-106323 / 65536), (-53161 / 32768), (-1241 / 65536), (-155 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0345 (h : IntegerParameterRepelling ⟨-1622337341309, -18974304199, 11005389⟩) : (⟨(-53161 / 32768), (-106321 / 65536), (-311 / 16384), (-1243 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0346 (h : IntegerParameterRepelling ⟨-1622337341309, -18959045410, 11005389⟩) : (⟨(-53161 / 32768), (-106321 / 65536), (-1243 / 65536), (-621 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0347 (h : IntegerParameterRepelling ⟨-1622322082520, -18974304199, 11005389⟩) : (⟨(-106321 / 65536), (-6645 / 4096), (-311 / 16384), (-1243 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0348 (h : IntegerParameterRepelling ⟨-1622322082520, -18959045410, 11005389⟩) : (⟨(-106321 / 65536), (-6645 / 4096), (-1243 / 65536), (-621 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0349 (h : IntegerParameterRepelling ⟨-1622337341309, -18943786621, 11005389⟩) : (⟨(-53161 / 32768), (-106321 / 65536), (-621 / 32768), (-1241 / 65536)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0350 (h : IntegerParameterNotCommon ⟨-1622307302276, -18929366795, 1000000100⟩) : (⟨(-53161 / 32768), (-212643 / 131072), (-1241 / 65536), (-155 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox0351 (h : IntegerParameterNotCommon ⟨-1622307302276, -18929366795, 1000000100⟩) : (⟨(-212643 / 131072), (-106321 / 65536), (-1241 / 65536), (-155 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox0352 (h : IntegerParameterNotCommon ⟨-1622307302276, -18929366795, 1000000100⟩) : (⟨(-106321 / 65536), (-6645 / 4096), (-621 / 32768), (-155 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox0353 (h : IntegerParameterNotCommon ⟨-1622307302276, -18929366795, 1000000100⟩) : (⟨(-13291 / 8192), (-6645 / 4096), (-155 / 8192), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox0354 (h : IntegerParameterNotCommon ⟨-1622307302276, -18929366795, 1000000100⟩) : (⟨(-3323 / 2048), (-6645 / 4096), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox0355 (h : IntegerParameterNotCommon ⟨-1622307302276, -18929366795, 1000000100⟩) : (⟨(-6645 / 4096), (-1661 / 1024), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox0356 (h : IntegerParameterNotCommon ⟨-1622307302276, -18929366795, 1000000100⟩) : (⟨(-831 / 512), (-6647 / 4096), (-19 / 1024), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox0357 (h : IntegerParameterRepelling ⟨-1622924804688, -18188476562, 176086165⟩) : (⟨(-831 / 512), (-6647 / 4096), (-75 / 4096), (-37 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0358 (h : IntegerParameterNotCommon ⟨-1622307302276, -18929366795, 1000000100⟩) : (⟨(-6647 / 4096), (-3323 / 2048), (-19 / 1024), (-37 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox0359 (h : IntegerParameterRepelling ⟨-1622802734375, -17822265625, 352172326⟩) : (⟨(-831 / 512), (-3323 / 2048), (-37 / 2048), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0360 (h : IntegerParameterNotCommon ⟨-1622307302276, -18929366795, 1000000100⟩) : (⟨(-3323 / 2048), (-1661 / 1024), (-19 / 1024), (-37 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox0361 (h : IntegerParameterRepelling ⟨-1622314453125, -17822265625, 352172326⟩) : (⟨(-3323 / 2048), (-1661 / 1024), (-37 / 2048), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0362 (h : IntegerParameterNotCommon ⟨-1622307302276, -18929366795, 1000000100⟩) : (⟨(-1661 / 1024), (-3321 / 2048), (-5 / 256), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox0363 (h : IntegerParameterRepelling ⟨-1621337890625, -19287109375, 352172326⟩) : (⟨(-3321 / 2048), (-415 / 256), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0364 (h : IntegerParameterNotCommon ⟨-1622307302276, -18929366795, 1000000100⟩) : (⟨(-3321 / 2048), (-6641 / 4096), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox0365 (h : IntegerParameterNotCommon ⟨-1622307302276, -18929366795, 1000000100⟩) : (⟨(-3321 / 2048), (-13283 / 8192), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox0366 (h : IntegerParameterNotCommon ⟨-1622307302276, -18929366795, 1000000100⟩) : (⟨(-13283 / 8192), (-26565 / 16384), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox0367 (h : IntegerParameterNotCommon ⟨-1622307302276, -18929366795, 1000000100⟩) : (⟨(-26565 / 16384), (-6641 / 4096), (-77 / 4096), (-307 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox0368 (h : ∀ c : ℂ, ‖c - (⟨(-53129 / 32768), (-613 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-26565 / 16384), (-6641 / 4096), (-307 / 16384), (-153 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53129 / 32768), (-613 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0369 (h : IntegerParameterNotCommon ⟨-1622307302276, -18929366795, 1000000100⟩) : (⟨(-13283 / 8192), (-26565 / 16384), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox0370 (h : ∀ c : ℂ, ‖c - (⟨(-53129 / 32768), (-611 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-26565 / 16384), (-6641 / 4096), (-153 / 8192), (-305 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53129 / 32768), (-611 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0371 (h : ∀ c : ℂ, ‖c - (⟨(-53129 / 32768), (-609 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-26565 / 16384), (-6641 / 4096), (-305 / 16384), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53129 / 32768), (-609 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0372 (h : IntegerParameterRepelling ⟨-1621215820312, -18920898438, 176086165⟩) : (⟨(-6641 / 4096), (-415 / 256), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0373 (h : IntegerParameterRepelling ⟨-1621307373047, -18768310547, 44021544⟩) : (⟨(-6641 / 4096), (-26563 / 16384), (-77 / 4096), (-307 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0374 (h : ∀ c : ℂ, ‖c - (⟨(-53127 / 32768), (-613 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-6641 / 4096), (-26563 / 16384), (-307 / 16384), (-153 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53127 / 32768), (-613 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0375 (h : ∀ c : ℂ, ‖c - (⟨(-53125 / 32768), (-615 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-26563 / 16384), (-13281 / 8192), (-77 / 4096), (-307 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53125 / 32768), (-615 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0376 (h : ∀ c : ℂ, ‖c - (⟨(-53125 / 32768), (-613 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-26563 / 16384), (-13281 / 8192), (-307 / 16384), (-153 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53125 / 32768), (-613 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0377 (h : ∀ c : ℂ, ‖c - (⟨(-53127 / 32768), (-611 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-6641 / 4096), (-26563 / 16384), (-153 / 8192), (-305 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53127 / 32768), (-611 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0378 (h : ∀ c : ℂ, ‖c - (⟨(-53127 / 32768), (-609 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-6641 / 4096), (-26563 / 16384), (-305 / 16384), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53127 / 32768), (-609 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0379 (h : ∀ c : ℂ, ‖c - (⟨(-53125 / 32768), (-611 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-26563 / 16384), (-13281 / 8192), (-153 / 8192), (-305 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53125 / 32768), (-611 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0380 (h : ∀ c : ℂ, ‖c - (⟨(-53125 / 32768), (-609 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-26563 / 16384), (-13281 / 8192), (-305 / 16384), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53125 / 32768), (-609 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0381 (h : ∀ c : ℂ, ‖c - (⟨(-53123 / 32768), (-615 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-13281 / 8192), (-26561 / 16384), (-77 / 4096), (-307 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53123 / 32768), (-615 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0382 (h : ∀ c : ℂ, ‖c - (⟨(-53123 / 32768), (-613 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-13281 / 8192), (-26561 / 16384), (-307 / 16384), (-153 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53123 / 32768), (-613 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0383 (h : ∀ c : ℂ, ‖c - (⟨(-53121 / 32768), (-615 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-26561 / 16384), (-415 / 256), (-77 / 4096), (-307 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53121 / 32768), (-615 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

end Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover
