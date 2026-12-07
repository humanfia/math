import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover

open Submission.Obl.attachment_periodic_access_height

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
namespace Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox0384 (h : ∀ c : ℂ, ‖c - (⟨(-53121 / 32768), (-613 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-26561 / 16384), (-415 / 256), (-307 / 16384), (-153 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53121 / 32768), (-613 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0385 (h : ∀ c : ℂ, ‖c - (⟨(-53123 / 32768), (-611 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-13281 / 8192), (-26561 / 16384), (-153 / 8192), (-305 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53123 / 32768), (-611 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0386 (h : ∀ c : ℂ, ‖c - (⟨(-53123 / 32768), (-609 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-13281 / 8192), (-26561 / 16384), (-305 / 16384), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53123 / 32768), (-609 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0387 (h : ∀ c : ℂ, ‖c - (⟨(-53121 / 32768), (-611 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-26561 / 16384), (-415 / 256), (-153 / 8192), (-305 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53121 / 32768), (-611 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0388 (h : ∀ c : ℂ, ‖c - (⟨(-53121 / 32768), (-609 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-26561 / 16384), (-415 / 256), (-305 / 16384), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53121 / 32768), (-609 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0389 (h : IntegerParameterNotCommon ⟨-1622307302276, -18929366795, 1000000100⟩) : (⟨(-1661 / 1024), (-6643 / 4096), (-19 / 1024), (-37 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox0390 (h : IntegerParameterNotCommon ⟨-1622307302276, -18929366795, 1000000100⟩) : (⟨(-6643 / 4096), (-3321 / 2048), (-19 / 1024), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox0391 (h : IntegerParameterRepelling ⟨-1621704101562, -18188476562, 176086165⟩) : (⟨(-6643 / 4096), (-3321 / 2048), (-75 / 4096), (-37 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0392 (h : IntegerParameterRepelling ⟨-1621826171875, -17822265625, 352172326⟩) : (⟨(-1661 / 1024), (-3321 / 2048), (-37 / 2048), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0393 (h : IntegerParameterNotCommon ⟨-1622307302276, -18929366795, 1000000100⟩) : (⟨(-3321 / 2048), (-13283 / 8192), (-19 / 1024), (-151 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.notCommon (by decide +kernel) h

theorem globalBox0394 (h : IntegerParameterRepelling ⟨-1621520996094, -18371582031, 88043084⟩) : (⟨(-3321 / 2048), (-13283 / 8192), (-151 / 8192), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0395 (h : ∀ c : ℂ, ‖c - (⟨(-53131 / 32768), (-607 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-13283 / 8192), (-26565 / 16384), (-19 / 1024), (-303 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53131 / 32768), (-607 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0396 (h : ∀ c : ℂ, ‖c - (⟨(-53131 / 32768), (-605 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-13283 / 8192), (-26565 / 16384), (-303 / 16384), (-151 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53131 / 32768), (-605 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0397 (h : ∀ c : ℂ, ‖c - (⟨(-53129 / 32768), (-607 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-26565 / 16384), (-6641 / 4096), (-19 / 1024), (-303 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53129 / 32768), (-607 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0398 (h : ∀ c : ℂ, ‖c - (⟨(-53129 / 32768), (-605 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-26565 / 16384), (-6641 / 4096), (-303 / 16384), (-151 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53129 / 32768), (-605 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0399 (h : IntegerParameterRepelling ⟨-1621398925781, -18371582031, 88043084⟩) : (⟨(-13283 / 8192), (-6641 / 4096), (-151 / 8192), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0400 (h : IntegerParameterRepelling ⟨-1621459960938, -18188476562, 176086165⟩) : (⟨(-3321 / 2048), (-6641 / 4096), (-75 / 4096), (-37 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0401 (h : ∀ c : ℂ, ‖c - (⟨(-53127 / 32768), (-607 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-6641 / 4096), (-26563 / 16384), (-19 / 1024), (-303 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53127 / 32768), (-607 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0402 (h : ∀ c : ℂ, ‖c - (⟨(-53127 / 32768), (-605 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-6641 / 4096), (-26563 / 16384), (-303 / 16384), (-151 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53127 / 32768), (-605 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0403 (h : ∀ c : ℂ, ‖c - (⟨(-53125 / 32768), (-607 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-26563 / 16384), (-13281 / 8192), (-19 / 1024), (-303 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53125 / 32768), (-607 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0404 (h : ∀ c : ℂ, ‖c - (⟨(-53125 / 32768), (-605 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-26563 / 16384), (-13281 / 8192), (-303 / 16384), (-151 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53125 / 32768), (-605 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0405 (h : IntegerParameterRepelling ⟨-1621276855469, -18371582031, 88043084⟩) : (⟨(-6641 / 4096), (-13281 / 8192), (-151 / 8192), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0406 (h : ∀ c : ℂ, ‖c - (⟨(-53123 / 32768), (-607 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-13281 / 8192), (-26561 / 16384), (-19 / 1024), (-303 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53123 / 32768), (-607 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0407 (h : ∀ c : ℂ, ‖c - (⟨(-53123 / 32768), (-605 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-13281 / 8192), (-26561 / 16384), (-303 / 16384), (-151 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53123 / 32768), (-605 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0408 (h : ∀ c : ℂ, ‖c - (⟨(-53121 / 32768), (-607 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-26561 / 16384), (-415 / 256), (-19 / 1024), (-303 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53121 / 32768), (-607 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0409 (h : ∀ c : ℂ, ‖c - (⟨(-53121 / 32768), (-605 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-26561 / 16384), (-415 / 256), (-303 / 16384), (-151 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53121 / 32768), (-605 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0410 (h : IntegerParameterRepelling ⟨-1621154785156, -18371582031, 88043084⟩) : (⟨(-13281 / 8192), (-415 / 256), (-151 / 8192), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0411 (h : IntegerParameterRepelling ⟨-1621215820312, -18188476562, 176086165⟩) : (⟨(-6641 / 4096), (-415 / 256), (-75 / 4096), (-37 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0412 (h : IntegerParameterRepelling ⟨-1621337890625, -17822265625, 352172326⟩) : (⟨(-3321 / 2048), (-415 / 256), (-37 / 2048), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0413 (h : IntegerParameterRepelling ⟨-1622558593750, -17089843750, 704344649⟩) : (⟨(-831 / 512), (-1661 / 1024), (-9 / 512), (-17 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0414 (h : IntegerParameterRepelling ⟨-1622558593750, -16113281250, 704344649⟩) : (⟨(-831 / 512), (-1661 / 1024), (-17 / 1024), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0415 (h : IntegerParameterRepelling ⟨-1621582031250, -17089843750, 704344649⟩) : (⟨(-1661 / 1024), (-415 / 256), (-9 / 512), (-17 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0416 (h : IntegerParameterRepelling ⟨-1621582031250, -16113281250, 704344649⟩) : (⟨(-1661 / 1024), (-415 / 256), (-17 / 1024), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0417 (h : IntegerParameterRepelling ⟨-1620117187500, -22460937500, 1408689294⟩) : (⟨(-415 / 256), (-829 / 512), (-3 / 128), (-11 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0418 (h : IntegerParameterRepelling ⟨-1620605468750, -20996093750, 704344649⟩) : (⟨(-415 / 256), (-1659 / 1024), (-11 / 512), (-21 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0419 (h : IntegerParameterRepelling ⟨-1620605468750, -20019531250, 704344649⟩) : (⟨(-415 / 256), (-1659 / 1024), (-21 / 1024), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0420 (h : IntegerParameterRepelling ⟨-1619628906250, -20996093750, 704344649⟩) : (⟨(-1659 / 1024), (-829 / 512), (-11 / 512), (-21 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0421 (h : IntegerParameterRepelling ⟨-1619873046875, -20263671875, 352172326⟩) : (⟨(-1659 / 1024), (-3317 / 2048), (-21 / 1024), (-41 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0422 (h : IntegerParameterRepelling ⟨-1619873046875, -19775390625, 352172326⟩) : (⟨(-1659 / 1024), (-3317 / 2048), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0423 (h : IntegerParameterRepelling ⟨-1619384765625, -20263671875, 352172326⟩) : (⟨(-3317 / 2048), (-829 / 512), (-21 / 1024), (-41 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0424 (h : IntegerParameterRepelling ⟨-1619384765625, -19775390625, 352172326⟩) : (⟨(-3317 / 2048), (-829 / 512), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0425 (h : IntegerParameterRepelling ⟨-1618164062500, -22460937500, 1408689294⟩) : (⟨(-829 / 512), (-207 / 128), (-3 / 128), (-11 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0426 (h : IntegerParameterRepelling ⟨-1618652343750, -20996093750, 704344649⟩) : (⟨(-829 / 512), (-1657 / 1024), (-11 / 512), (-21 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0427 (h : IntegerParameterRepelling ⟨-1618896484375, -20263671875, 352172326⟩) : (⟨(-829 / 512), (-3315 / 2048), (-21 / 1024), (-41 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0428 (h : ∀ c : ℂ, ‖c - (⟨(-13263 / 8192), (-163 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-829 / 512), (-6631 / 4096), (-41 / 2048), (-81 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13263 / 8192), (-163 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0429 (h : ∀ c : ℂ, ‖c - (⟨(-13263 / 8192), (-161 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-829 / 512), (-6631 / 4096), (-81 / 4096), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13263 / 8192), (-161 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0430 (h : ∀ c : ℂ, ‖c - (⟨(-13261 / 8192), (-81 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-6631 / 4096), (-3315 / 2048), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13261 / 8192), (-81 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0431 (h : IntegerParameterRepelling ⟨-1618408203125, -20263671875, 352172326⟩) : (⟨(-3315 / 2048), (-1657 / 1024), (-21 / 1024), (-41 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0432 (h : ∀ c : ℂ, ‖c - (⟨(-13259 / 8192), (-81 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3315 / 2048), (-6629 / 4096), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13259 / 8192), (-81 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0433 (h : ∀ c : ℂ, ‖c - (⟨(-13257 / 8192), (-81 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-6629 / 4096), (-1657 / 1024), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13257 / 8192), (-81 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0434 (h : IntegerParameterRepelling ⟨-1617919921875, -21240234375, 352172326⟩) : (⟨(-1657 / 1024), (-3313 / 2048), (-11 / 512), (-43 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0435 (h : ∀ c : ℂ, ‖c - (⟨(-6627 / 4096), (-85 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1657 / 1024), (-3313 / 2048), (-43 / 2048), (-21 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-6627 / 4096), (-85 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0436 (h : ∀ c : ℂ, ‖c - (⟨(-6625 / 4096), (-87 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3313 / 2048), (-207 / 128), (-11 / 512), (-43 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-6625 / 4096), (-87 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0437 (h : ∀ c : ℂ, ‖c - (⟨(-6625 / 4096), (-85 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3313 / 2048), (-207 / 128), (-43 / 2048), (-21 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-6625 / 4096), (-85 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0438 (h : ∀ c : ℂ, ‖c - (⟨(-6627 / 4096), (-83 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1657 / 1024), (-3313 / 2048), (-21 / 1024), (-41 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-6627 / 4096), (-83 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0439 (h : ∀ c : ℂ, ‖c - (⟨(-13255 / 8192), (-81 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1657 / 1024), (-6627 / 4096), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13255 / 8192), (-81 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0440 (h : ∀ c : ℂ, ‖c - (⟨(-13253 / 8192), (-81 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-6627 / 4096), (-3313 / 2048), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-13253 / 8192), (-81 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0441 (h : ∀ c : ℂ, ‖c - (⟨(-6625 / 4096), (-83 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3313 / 2048), (-207 / 128), (-21 / 1024), (-41 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-6625 / 4096), (-83 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0442 (h : ∀ c : ℂ, ‖c - (⟨(-6625 / 4096), (-81 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3313 / 2048), (-207 / 128), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-6625 / 4096), (-81 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0443 (h : IntegerParameterRepelling ⟨-1620849609375, -19287109375, 352172326⟩) : (⟨(-415 / 256), (-3319 / 2048), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0444 (h : IntegerParameterRepelling ⟨-1620971679688, -18920898438, 176086165⟩) : (⟨(-415 / 256), (-6639 / 4096), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0445 (h : ∀ c : ℂ, ‖c - (⟨(-53119 / 32768), (-615 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-415 / 256), (-26559 / 16384), (-77 / 4096), (-307 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53119 / 32768), (-615 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0446 (h : ∀ c : ℂ, ‖c - (⟨(-53119 / 32768), (-613 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-415 / 256), (-26559 / 16384), (-307 / 16384), (-153 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53119 / 32768), (-613 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0447 (h : ∀ c : ℂ, ‖c - (⟨(-53117 / 32768), (-615 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-26559 / 16384), (-13279 / 8192), (-77 / 4096), (-307 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53117 / 32768), (-615 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0448 (h : ∀ c : ℂ, ‖c - (⟨(-53117 / 32768), (-613 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-26559 / 16384), (-13279 / 8192), (-307 / 16384), (-153 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53117 / 32768), (-613 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0449 (h : ∀ c : ℂ, ‖c - (⟨(-53119 / 32768), (-305 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-415 / 256), (-26559 / 16384), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53119 / 32768), (-305 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0450 (h : ∀ c : ℂ, ‖c - (⟨(-53117 / 32768), (-305 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-26559 / 16384), (-13279 / 8192), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53117 / 32768), (-305 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0451 (h : ∀ c : ℂ, ‖c - (⟨(-53115 / 32768), (-307 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-13279 / 8192), (-26557 / 16384), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53115 / 32768), (-307 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0452 (h : ∀ c : ℂ, ‖c - (⟨(-53113 / 32768), (-307 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-26557 / 16384), (-6639 / 4096), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53113 / 32768), (-307 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0453 (h : ∀ c : ℂ, ‖c - (⟨(-53115 / 32768), (-305 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-13279 / 8192), (-26557 / 16384), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53115 / 32768), (-305 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0454 (h : ∀ c : ℂ, ‖c - (⟨(-53113 / 32768), (-305 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-26557 / 16384), (-6639 / 4096), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53113 / 32768), (-305 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0455 (h : IntegerParameterRepelling ⟨-1620727539062, -18920898438, 176086165⟩) : (⟨(-6639 / 4096), (-3319 / 2048), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0456 (h : ∀ c : ℂ, ‖c - (⟨(-53111 / 32768), (-307 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-6639 / 4096), (-26555 / 16384), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53111 / 32768), (-307 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0457 (h : ∀ c : ℂ, ‖c - (⟨(-53109 / 32768), (-307 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-26555 / 16384), (-13277 / 8192), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53109 / 32768), (-307 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0458 (h : ∀ c : ℂ, ‖c - (⟨(-53111 / 32768), (-305 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-6639 / 4096), (-26555 / 16384), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53111 / 32768), (-305 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0459 (h : ∀ c : ℂ, ‖c - (⟨(-53109 / 32768), (-305 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-26555 / 16384), (-13277 / 8192), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53109 / 32768), (-305 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0460 (h : ∀ c : ℂ, ‖c - (⟨(-53107 / 32768), (-307 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-13277 / 8192), (-26553 / 16384), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53107 / 32768), (-307 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0461 (h : ∀ c : ℂ, ‖c - (⟨(-53105 / 32768), (-307 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-26553 / 16384), (-3319 / 2048), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53105 / 32768), (-307 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0462 (h : ∀ c : ℂ, ‖c - (⟨(-53107 / 32768), (-305 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-13277 / 8192), (-26553 / 16384), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53107 / 32768), (-305 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0463 (h : ∀ c : ℂ, ‖c - (⟨(-53105 / 32768), (-305 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-26553 / 16384), (-3319 / 2048), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53105 / 32768), (-305 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0464 (h : IntegerParameterRepelling ⟨-1620483398438, -19409179688, 176086165⟩) : (⟨(-3319 / 2048), (-6637 / 4096), (-5 / 256), (-79 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0465 (h : IntegerParameterRepelling ⟨-1620483398438, -19165039062, 176086165⟩) : (⟨(-3319 / 2048), (-6637 / 4096), (-79 / 4096), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0466 (h : IntegerParameterRepelling ⟨-1620239257812, -19409179688, 176086165⟩) : (⟨(-6637 / 4096), (-1659 / 1024), (-5 / 256), (-79 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0467 (h : IntegerParameterRepelling ⟨-1620239257812, -19165039062, 176086165⟩) : (⟨(-6637 / 4096), (-1659 / 1024), (-79 / 4096), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0468 (h : IntegerParameterRepelling ⟨-1620544433594, -18981933594, 88043084⟩) : (⟨(-3319 / 2048), (-13275 / 8192), (-39 / 2048), (-155 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0469 (h : IntegerParameterRepelling ⟨-1620544433594, -18859863281, 88043084⟩) : (⟨(-3319 / 2048), (-13275 / 8192), (-155 / 8192), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0470 (h : IntegerParameterRepelling ⟨-1620422363281, -18981933594, 88043084⟩) : (⟨(-13275 / 8192), (-6637 / 4096), (-39 / 2048), (-155 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0471 (h : IntegerParameterRepelling ⟨-1620422363281, -18859863281, 88043084⟩) : (⟨(-13275 / 8192), (-6637 / 4096), (-155 / 8192), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0472 (h : ∀ c : ℂ, ‖c - (⟨(-53103 / 32768), (-307 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3319 / 2048), (-26551 / 16384), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53103 / 32768), (-307 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0473 (h : ∀ c : ℂ, ‖c - (⟨(-53101 / 32768), (-307 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-26551 / 16384), (-13275 / 8192), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53101 / 32768), (-307 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0474 (h : ∀ c : ℂ, ‖c - (⟨(-26551 / 16384), (-305 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-3319 / 2048), (-13275 / 8192), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26551 / 16384), (-305 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0475 (h : ∀ c : ℂ, ‖c - (⟨(-26549 / 16384), (-307 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-13275 / 8192), (-6637 / 4096), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26549 / 16384), (-307 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0476 (h : ∀ c : ℂ, ‖c - (⟨(-26549 / 16384), (-305 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-13275 / 8192), (-6637 / 4096), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26549 / 16384), (-305 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0477 (h : ∀ c : ℂ, ‖c - (⟨(-26547 / 16384), (-311 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-6637 / 4096), (-13273 / 8192), (-39 / 2048), (-155 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26547 / 16384), (-311 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0478 (h : ∀ c : ℂ, ‖c - (⟨(-26547 / 16384), (-309 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-6637 / 4096), (-13273 / 8192), (-155 / 8192), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26547 / 16384), (-309 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0479 (h : ∀ c : ℂ, ‖c - (⟨(-26545 / 16384), (-311 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-13273 / 8192), (-1659 / 1024), (-39 / 2048), (-155 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26545 / 16384), (-311 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0480 (h : ∀ c : ℂ, ‖c - (⟨(-26545 / 16384), (-309 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-13273 / 8192), (-1659 / 1024), (-155 / 8192), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26545 / 16384), (-309 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0481 (h : ∀ c : ℂ, ‖c - (⟨(-26547 / 16384), (-307 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-6637 / 4096), (-13273 / 8192), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26547 / 16384), (-307 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0482 (h : ∀ c : ℂ, ‖c - (⟨(-26547 / 16384), (-305 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-6637 / 4096), (-13273 / 8192), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26547 / 16384), (-305 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0483 (h : ∀ c : ℂ, ‖c - (⟨(-26545 / 16384), (-307 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-13273 / 8192), (-1659 / 1024), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26545 / 16384), (-307 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0484 (h : ∀ c : ℂ, ‖c - (⟨(-26545 / 16384), (-305 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-13273 / 8192), (-1659 / 1024), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26545 / 16384), (-305 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0485 (h : ∀ c : ℂ, ‖c - (⟨(-53119 / 32768), (-303 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-415 / 256), (-26559 / 16384), (-19 / 1024), (-151 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53119 / 32768), (-303 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0486 (h : ∀ c : ℂ, ‖c - (⟨(-53117 / 32768), (-303 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-26559 / 16384), (-13279 / 8192), (-19 / 1024), (-151 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53117 / 32768), (-303 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0487 (h : IntegerParameterRepelling ⟨-1621032714844, -18371582031, 88043084⟩) : (⟨(-415 / 256), (-13279 / 8192), (-151 / 8192), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0488 (h : ∀ c : ℂ, ‖c - (⟨(-53115 / 32768), (-303 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-13279 / 8192), (-26557 / 16384), (-19 / 1024), (-151 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53115 / 32768), (-303 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0489 (h : ∀ c : ℂ, ‖c - (⟨(-53113 / 32768), (-303 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-26557 / 16384), (-6639 / 4096), (-19 / 1024), (-151 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53113 / 32768), (-303 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0490 (h : IntegerParameterRepelling ⟨-1620910644531, -18371582031, 88043084⟩) : (⟨(-13279 / 8192), (-6639 / 4096), (-151 / 8192), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0491 (h : IntegerParameterRepelling ⟨-1620971679688, -18188476562, 176086165⟩) : (⟨(-415 / 256), (-6639 / 4096), (-75 / 4096), (-37 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0492 (h : ∀ c : ℂ, ‖c - (⟨(-53111 / 32768), (-303 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-6639 / 4096), (-26555 / 16384), (-19 / 1024), (-151 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53111 / 32768), (-303 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0493 (h : ∀ c : ℂ, ‖c - (⟨(-53109 / 32768), (-303 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-26555 / 16384), (-13277 / 8192), (-19 / 1024), (-151 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-53109 / 32768), (-303 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0494 (h : ∀ c : ℂ, ‖c - (⟨(-26555 / 16384), (-301 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-6639 / 4096), (-13277 / 8192), (-151 / 8192), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26555 / 16384), (-301 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0495 (h : ∀ c : ℂ, ‖c - (⟨(-26553 / 16384), (-303 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-13277 / 8192), (-3319 / 2048), (-19 / 1024), (-151 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26553 / 16384), (-303 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0496 (h : ∀ c : ℂ, ‖c - (⟨(-26553 / 16384), (-301 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-13277 / 8192), (-3319 / 2048), (-151 / 8192), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26553 / 16384), (-301 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0497 (h : IntegerParameterRepelling ⟨-1620727539062, -18188476562, 176086165⟩) : (⟨(-6639 / 4096), (-3319 / 2048), (-75 / 4096), (-37 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0498 (h : IntegerParameterRepelling ⟨-1620849609375, -17822265625, 352172326⟩) : (⟨(-415 / 256), (-3319 / 2048), (-37 / 2048), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0499 (h : ∀ c : ℂ, ‖c - (⟨(-26551 / 16384), (-303 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-3319 / 2048), (-13275 / 8192), (-19 / 1024), (-151 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26551 / 16384), (-303 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0500 (h : ∀ c : ℂ, ‖c - (⟨(-26551 / 16384), (-301 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-3319 / 2048), (-13275 / 8192), (-151 / 8192), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26551 / 16384), (-301 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0501 (h : ∀ c : ℂ, ‖c - (⟨(-26549 / 16384), (-303 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-13275 / 8192), (-6637 / 4096), (-19 / 1024), (-151 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26549 / 16384), (-303 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0502 (h : ∀ c : ℂ, ‖c - (⟨(-26549 / 16384), (-301 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-13275 / 8192), (-6637 / 4096), (-151 / 8192), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26549 / 16384), (-301 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0503 (h : IntegerParameterRepelling ⟨-1620483398438, -18188476562, 176086165⟩) : (⟨(-3319 / 2048), (-6637 / 4096), (-75 / 4096), (-37 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0504 (h : ∀ c : ℂ, ‖c - (⟨(-26547 / 16384), (-303 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-6637 / 4096), (-13273 / 8192), (-19 / 1024), (-151 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26547 / 16384), (-303 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0505 (h : ∀ c : ℂ, ‖c - (⟨(-26547 / 16384), (-301 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-6637 / 4096), (-13273 / 8192), (-151 / 8192), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26547 / 16384), (-301 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0506 (h : ∀ c : ℂ, ‖c - (⟨(-26545 / 16384), (-303 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-13273 / 8192), (-1659 / 1024), (-19 / 1024), (-151 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26545 / 16384), (-303 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0507 (h : ∀ c : ℂ, ‖c - (⟨(-26545 / 16384), (-301 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-13273 / 8192), (-1659 / 1024), (-151 / 8192), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-26545 / 16384), (-301 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0508 (h : IntegerParameterRepelling ⟨-1620239257812, -18188476562, 176086165⟩) : (⟨(-6637 / 4096), (-1659 / 1024), (-75 / 4096), (-37 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0509 (h : IntegerParameterRepelling ⟨-1620361328125, -17822265625, 352172326⟩) : (⟨(-3319 / 2048), (-1659 / 1024), (-37 / 2048), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0510 (h : IntegerParameterRepelling ⟨-1619995117188, -19409179688, 176086165⟩) : (⟨(-1659 / 1024), (-6635 / 4096), (-5 / 256), (-79 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0511 (h : IntegerParameterRepelling ⟨-1619995117188, -19165039062, 176086165⟩) : (⟨(-1659 / 1024), (-6635 / 4096), (-79 / 4096), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

end Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover
