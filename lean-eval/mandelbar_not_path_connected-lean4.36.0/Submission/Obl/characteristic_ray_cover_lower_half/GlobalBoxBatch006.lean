import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover

open Submission.Obl.attachment_periodic_access_height

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
namespace Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox0768 (h : IntegerParameterRepelling ⟨-1406250000000, -31250000000, 45078057304⟩) : (⟨(-23 / 16), (-11 / 8), (-1 / 16), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0769 (h : IntegerParameterRepelling ⟨-1312500000000, -187500000000, 90156114605⟩) : (⟨(-11 / 8), (-5 / 4), (-1 / 4), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0770 (h : IntegerParameterRepelling ⟨-1343750000000, -93750000000, 45078057304⟩) : (⟨(-11 / 8), (-21 / 16), (-1 / 8), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0771 (h : IntegerParameterRepelling ⟨-1343750000000, -31250000000, 45078057304⟩) : (⟨(-11 / 8), (-21 / 16), (-1 / 16), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0772 (h : IntegerParameterRepelling ⟨-1281250000000, -93750000000, 45078057304⟩) : (⟨(-21 / 16), (-5 / 4), (-1 / 8), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0773 (h : IntegerParameterRepelling ⟨-1281250000000, -31250000000, 45078057304⟩) : (⟨(-21 / 16), (-5 / 4), (-1 / 16), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0774 (h : IntegerParameterRepelling ⟨-1125000000000, -375000000000, 180312229206⟩) : (⟨(-5 / 4), -1, (-1 / 2), (-1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0775 (h : IntegerParameterRepelling ⟨-1187500000000, -187500000000, 90156114605⟩) : (⟨(-5 / 4), (-9 / 8), (-1 / 4), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0776 (h : IntegerParameterRepelling ⟨-1187500000000, -62500000000, 90156114605⟩) : (⟨(-5 / 4), (-9 / 8), (-1 / 8), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0777 (h : IntegerParameterRepelling ⟨-1062500000000, -187500000000, 90156114605⟩) : (⟨(-9 / 8), -1, (-1 / 4), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0778 (h : IntegerParameterRepelling ⟨-1062500000000, -62500000000, 90156114605⟩) : (⟨(-9 / 8), -1, (-1 / 8), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0779 (h : ∀ c : ℂ, ‖c - (⟨(-3 / 4), (-7 / 4), (6678434726570384492723 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((6678434726570384492723 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨-1, (-1 / 2), -2, (-3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3 / 4), (-7 / 4), (6678434726570384492723 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0780 (h : ∀ c : ℂ, ‖c - (⟨(-3 / 4), (-5 / 4), (6678434726570384492723 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((6678434726570384492723 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨-1, (-1 / 2), (-3 / 2), -1⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3 / 4), (-5 / 4), (6678434726570384492723 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0781 (h : ∀ c : ℂ, ‖c - (⟨(-1 / 4), (-7 / 4), (6678434726570384492723 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((6678434726570384492723 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-1 / 2), 0, -2, (-3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1 / 4), (-7 / 4), (6678434726570384492723 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0782 (h : ∀ c : ℂ, ‖c - (⟨(-3 / 8), (-11 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1 / 2), (-1 / 4), (-3 / 2), (-5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3 / 8), (-11 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0783 (h : ∀ c : ℂ, ‖c - (⟨(-3 / 8), (-9 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1 / 2), (-1 / 4), (-5 / 4), -1⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3 / 8), (-9 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0784 (h : ∀ c : ℂ, ‖c - (⟨(-1 / 8), (-11 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1 / 4), 0, (-3 / 2), (-5 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1 / 8), (-11 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0785 (h : ∀ c : ℂ, ‖c - (⟨(-1 / 8), (-9 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-1 / 4), 0, (-5 / 4), -1⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1 / 8), (-9 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0786 (h : ∀ c : ℂ, ‖c - (⟨(-7 / 8), (-7 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨-1, (-3 / 4), -1, (-3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-7 / 8), (-7 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0787 (h : IntegerParameterRepelling ⟨-875000000000, -625000000000, 180312229206⟩) : (⟨-1, (-3 / 4), (-3 / 4), (-1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0788 (h : ∀ c : ℂ, ‖c - (⟨(-5 / 8), (-7 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3 / 4), (-1 / 2), -1, (-3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-5 / 8), (-7 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0789 (h : IntegerParameterRepelling ⟨-625000000000, -625000000000, 180312229206⟩) : (⟨(-3 / 4), (-1 / 2), (-3 / 4), (-1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0790 (h : IntegerParameterRepelling ⟨-875000000000, -375000000000, 180312229206⟩) : (⟨-1, (-3 / 4), (-1 / 2), (-1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0791 (h : IntegerParameterRepelling ⟨-937500000000, -187500000000, 90156114605⟩) : (⟨-1, (-7 / 8), (-1 / 4), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0792 (h : IntegerParameterRepelling ⟨-937500000000, -62500000000, 90156114605⟩) : (⟨-1, (-7 / 8), (-1 / 8), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0793 (h : IntegerParameterRepelling ⟨-812500000000, -187500000000, 90156114605⟩) : (⟨(-7 / 8), (-3 / 4), (-1 / 4), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0794 (h : IntegerParameterRepelling ⟨-812500000000, -62500000000, 90156114605⟩) : (⟨(-7 / 8), (-3 / 4), (-1 / 8), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0795 (h : IntegerParameterRepelling ⟨-625000000000, -375000000000, 180312229206⟩) : (⟨(-3 / 4), (-1 / 2), (-1 / 2), (-1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0796 (h : IntegerParameterRepelling ⟨-625000000000, -125000000000, 180312229206⟩) : (⟨(-3 / 4), (-1 / 2), (-1 / 4), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0797 (h : IntegerParameterRepelling ⟨-375000000000, -875000000000, 180312229206⟩) : (⟨(-1 / 2), (-1 / 4), -1, (-3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0798 (h : IntegerParameterRepelling ⟨-375000000000, -625000000000, 180312229206⟩) : (⟨(-1 / 2), (-1 / 4), (-3 / 4), (-1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0799 (h : IntegerParameterRepelling ⟨-125000000000, -875000000000, 180312229206⟩) : (⟨(-1 / 4), 0, -1, (-3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0800 (h : IntegerParameterRepelling ⟨-125000000000, -625000000000, 180312229206⟩) : (⟨(-1 / 4), 0, (-3 / 4), (-1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0801 (h : IntegerParameterRepelling ⟨-375000000000, -375000000000, 180312229206⟩) : (⟨(-1 / 2), (-1 / 4), (-1 / 2), (-1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0802 (h : IntegerParameterRepelling ⟨-375000000000, -125000000000, 180312229206⟩) : (⟨(-1 / 2), (-1 / 4), (-1 / 4), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0803 (h : IntegerParameterRepelling ⟨-125000000000, -375000000000, 180312229206⟩) : (⟨(-1 / 4), 0, (-1 / 2), (-1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0804 (h : IntegerParameterRepelling ⟨-125000000000, -125000000000, 180312229206⟩) : (⟨(-1 / 4), 0, (-1 / 4), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

end Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover
