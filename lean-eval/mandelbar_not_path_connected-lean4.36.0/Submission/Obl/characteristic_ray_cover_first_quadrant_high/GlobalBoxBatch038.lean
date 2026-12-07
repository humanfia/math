import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

open Submission.Obl.relative_characteristic_wake Submission.Obl.localized_attachment_neutral_data
open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox4864 (h : ∀ c : ℂ, ‖c - (⟨(7345 / 8192), (6125 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(459 / 512), (3673 / 4096), (1531 / 1024), (3063 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7345 / 8192), (6125 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4865 (h : ∀ c : ℂ, ‖c - (⟨(7347 / 8192), (6125 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3673 / 4096), (1837 / 2048), (1531 / 1024), (3063 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7347 / 8192), (6125 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4866 (h : ∀ c : ℂ, ‖c - (⟨(7345 / 8192), (6127 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(459 / 512), (3673 / 4096), (3063 / 2048), (383 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7345 / 8192), (6127 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4867 (h : ∀ c : ℂ, ‖c - (⟨(7347 / 8192), (6127 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((329985389698847588705 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3673 / 4096), (1837 / 2048), (3063 / 2048), (383 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7347 / 8192), (6127 / 4096), (329985389698847588705 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4868 (h : IntegerParameterRepelling ⟨897216796875, 1495361328125, 352172326⟩) : (⟨(1837 / 2048), (919 / 1024), (1531 / 1024), (3063 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4869 (h : IntegerParameterRepelling ⟨897216796875, 1495849609375, 352172326⟩) : (⟨(1837 / 2048), (919 / 1024), (3063 / 2048), (383 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4870 (h : IntegerParameterRepelling ⟨897949218750, 1494628906250, 704344649⟩) : (⟨(919 / 1024), (115 / 128), (765 / 512), (1531 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4871 (h : IntegerParameterRepelling ⟨897949218750, 1495605468750, 704344649⟩) : (⟨(919 / 1024), (115 / 128), (1531 / 1024), (383 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4872 (h : IntegerParameterRepelling ⟨895019531250, 1496582031250, 704344649⟩) : (⟨(229 / 256), (917 / 1024), (383 / 256), (1533 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4873 (h : IntegerParameterRepelling ⟨895019531250, 1497558593750, 704344649⟩) : (⟨(229 / 256), (917 / 1024), (1533 / 1024), (767 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4874 (h : IntegerParameterRepelling ⟨895751953125, 1496337890625, 352172326⟩) : (⟨(917 / 1024), (1835 / 2048), (383 / 256), (3065 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4875 (h : IntegerParameterRepelling ⟨895751953125, 1496826171875, 352172326⟩) : (⟨(917 / 1024), (1835 / 2048), (3065 / 2048), (1533 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4876 (h : ∀ c : ℂ, ‖c - (⟨(7341 / 8192), (12257 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1835 / 2048), (3671 / 4096), (383 / 256), (6129 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7341 / 8192), (12257 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4877 (h : ∀ c : ℂ, ‖c - (⟨(7341 / 8192), (12259 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1835 / 2048), (3671 / 4096), (6129 / 4096), (3065 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7341 / 8192), (12259 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4878 (h : ∀ c : ℂ, ‖c - (⟨(7343 / 8192), (12257 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3671 / 4096), (459 / 512), (383 / 256), (6129 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7343 / 8192), (12257 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4879 (h : ∀ c : ℂ, ‖c - (⟨(7343 / 8192), (12259 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3671 / 4096), (459 / 512), (6129 / 4096), (3065 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7343 / 8192), (12259 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4880 (h : ∀ c : ℂ, ‖c - (⟨(7341 / 8192), (12261 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1835 / 2048), (3671 / 4096), (3065 / 2048), (6131 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7341 / 8192), (12261 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4881 (h : IntegerParameterRepelling ⟨896118164062, 1496948242188, 176086165⟩) : (⟨(1835 / 2048), (3671 / 4096), (6131 / 4096), (1533 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4882 (h : ∀ c : ℂ, ‖c - (⟨(7343 / 8192), (12261 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3671 / 4096), (459 / 512), (3065 / 2048), (6131 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7343 / 8192), (12261 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4883 (h : IntegerParameterRepelling ⟨896362304688, 1496948242188, 176086165⟩) : (⟨(3671 / 4096), (459 / 512), (6131 / 4096), (1533 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4884 (h : IntegerParameterRepelling ⟨895751953125, 1497314453125, 352172326⟩) : (⟨(917 / 1024), (1835 / 2048), (1533 / 1024), (3067 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4885 (h : IntegerParameterRepelling ⟨895751953125, 1497802734375, 352172326⟩) : (⟨(917 / 1024), (1835 / 2048), (3067 / 2048), (767 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4886 (h : IntegerParameterRepelling ⟨896240234375, 1497314453125, 352172326⟩) : (⟨(1835 / 2048), (459 / 512), (1533 / 1024), (3067 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4887 (h : IntegerParameterRepelling ⟨896240234375, 1497802734375, 352172326⟩) : (⟨(1835 / 2048), (459 / 512), (3067 / 2048), (767 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4888 (h : IntegerParameterRepelling ⟨895019531250, 1498535156250, 704344649⟩) : (⟨(229 / 256), (917 / 1024), (767 / 512), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4889 (h : IntegerParameterRepelling ⟨895019531250, 1499511718750, 704344649⟩) : (⟨(229 / 256), (917 / 1024), (1535 / 1024), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4890 (h : IntegerParameterRepelling ⟨895996093750, 1498535156250, 704344649⟩) : (⟨(917 / 1024), (459 / 512), (767 / 512), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4891 (h : IntegerParameterRepelling ⟨895996093750, 1499511718750, 704344649⟩) : (⟨(917 / 1024), (459 / 512), (1535 / 1024), (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4892 (h : ∀ c : ℂ, ‖c - (⟨(7345 / 8192), (12257 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(459 / 512), (3673 / 4096), (383 / 256), (6129 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7345 / 8192), (12257 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4893 (h : ∀ c : ℂ, ‖c - (⟨(7345 / 8192), (12259 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(459 / 512), (3673 / 4096), (6129 / 4096), (3065 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7345 / 8192), (12259 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4894 (h : ∀ c : ℂ, ‖c - (⟨(7347 / 8192), (12257 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3673 / 4096), (1837 / 2048), (383 / 256), (6129 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7347 / 8192), (12257 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4895 (h : ∀ c : ℂ, ‖c - (⟨(7347 / 8192), (12259 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3673 / 4096), (1837 / 2048), (6129 / 4096), (3065 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7347 / 8192), (12259 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4896 (h : ∀ c : ℂ, ‖c - (⟨(7345 / 8192), (12261 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(459 / 512), (3673 / 4096), (3065 / 2048), (6131 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7345 / 8192), (12261 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4897 (h : ∀ c : ℂ, ‖c - (⟨(7345 / 8192), (12263 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(459 / 512), (3673 / 4096), (6131 / 4096), (1533 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7345 / 8192), (12263 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4898 (h : ∀ c : ℂ, ‖c - (⟨(7347 / 8192), (12261 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3673 / 4096), (1837 / 2048), (3065 / 2048), (6131 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7347 / 8192), (12261 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4899 (h : ∀ c : ℂ, ‖c - (⟨(7347 / 8192), (12263 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3673 / 4096), (1837 / 2048), (6131 / 4096), (1533 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7347 / 8192), (12263 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4900 (h : ∀ c : ℂ, ‖c - (⟨(7349 / 8192), (12257 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1837 / 2048), (3675 / 4096), (383 / 256), (6129 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7349 / 8192), (12257 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4901 (h : ∀ c : ℂ, ‖c - (⟨(7349 / 8192), (12259 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1837 / 2048), (3675 / 4096), (6129 / 4096), (3065 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7349 / 8192), (12259 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4902 (h : ∀ c : ℂ, ‖c - (⟨(7351 / 8192), (12257 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3675 / 4096), (919 / 1024), (383 / 256), (6129 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7351 / 8192), (12257 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4903 (h : ∀ c : ℂ, ‖c - (⟨(7351 / 8192), (12259 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3675 / 4096), (919 / 1024), (6129 / 4096), (3065 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7351 / 8192), (12259 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4904 (h : ∀ c : ℂ, ‖c - (⟨(7349 / 8192), (12261 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1837 / 2048), (3675 / 4096), (3065 / 2048), (6131 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7349 / 8192), (12261 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4905 (h : ∀ c : ℂ, ‖c - (⟨(7349 / 8192), (12263 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1837 / 2048), (3675 / 4096), (6131 / 4096), (1533 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7349 / 8192), (12263 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4906 (h : ∀ c : ℂ, ‖c - (⟨(7351 / 8192), (12261 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3675 / 4096), (919 / 1024), (3065 / 2048), (6131 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7351 / 8192), (12261 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4907 (h : ∀ c : ℂ, ‖c - (⟨(7351 / 8192), (12263 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3675 / 4096), (919 / 1024), (6131 / 4096), (1533 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7351 / 8192), (12263 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4908 (h : ∀ c : ℂ, ‖c - (⟨(14689 / 16384), (12265 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(459 / 512), (7345 / 8192), (1533 / 1024), (6133 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(14689 / 16384), (12265 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4909 (h : ∀ c : ℂ, ‖c - (⟨(14691 / 16384), (12265 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7345 / 8192), (3673 / 4096), (1533 / 1024), (6133 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(14691 / 16384), (12265 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4910 (h : ∀ c : ℂ, ‖c - (⟨(14689 / 16384), (12267 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(459 / 512), (7345 / 8192), (6133 / 4096), (3067 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(14689 / 16384), (12267 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4911 (h : ∀ c : ℂ, ‖c - (⟨(14691 / 16384), (12267 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7345 / 8192), (3673 / 4096), (6133 / 4096), (3067 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(14691 / 16384), (12267 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4912 (h : ∀ c : ℂ, ‖c - (⟨(7347 / 8192), (12265 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3673 / 4096), (1837 / 2048), (1533 / 1024), (6133 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7347 / 8192), (12265 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4913 (h : ∀ c : ℂ, ‖c - (⟨(14693 / 16384), (12267 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3673 / 4096), (7347 / 8192), (6133 / 4096), (3067 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(14693 / 16384), (12267 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4914 (h : ∀ c : ℂ, ‖c - (⟨(14695 / 16384), (12267 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7347 / 8192), (1837 / 2048), (6133 / 4096), (3067 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(14695 / 16384), (12267 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4915 (h : ∀ c : ℂ, ‖c - (⟨(14689 / 16384), (24537 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(459 / 512), (7345 / 8192), (3067 / 2048), (12269 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(14689 / 16384), (24537 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4916 (h : ∀ c : ℂ, ‖c - (⟨(14689 / 16384), (24539 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(459 / 512), (7345 / 8192), (12269 / 8192), (6135 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(14689 / 16384), (24539 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4917 (h : ∀ c : ℂ, ‖c - (⟨(14691 / 16384), (24537 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(7345 / 8192), (3673 / 4096), (3067 / 2048), (12269 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(14691 / 16384), (24537 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4918 (h : ∀ c : ℂ, ‖c - (⟨(14691 / 16384), (24539 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(7345 / 8192), (3673 / 4096), (12269 / 8192), (6135 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(14691 / 16384), (24539 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4919 (h : IntegerParameterRepelling ⟨896606445312, 1497924804688, 176086165⟩) : (⟨(459 / 512), (3673 / 4096), (6135 / 4096), (767 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4920 (h : ∀ c : ℂ, ‖c - (⟨(14693 / 16384), (24537 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(3673 / 4096), (7347 / 8192), (3067 / 2048), (12269 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(14693 / 16384), (24537 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4921 (h : ∀ c : ℂ, ‖c - (⟨(14693 / 16384), (24539 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(3673 / 4096), (7347 / 8192), (12269 / 8192), (6135 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(14693 / 16384), (24539 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4922 (h : ∀ c : ℂ, ‖c - (⟨(14695 / 16384), (24537 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(7347 / 8192), (1837 / 2048), (3067 / 2048), (12269 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(14695 / 16384), (24537 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4923 (h : ∀ c : ℂ, ‖c - (⟨(14695 / 16384), (24539 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(7347 / 8192), (1837 / 2048), (12269 / 8192), (6135 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(14695 / 16384), (24539 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4924 (h : ∀ c : ℂ, ‖c - (⟨(14693 / 16384), (24541 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(3673 / 4096), (7347 / 8192), (6135 / 4096), (12271 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(14693 / 16384), (24541 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4925 (h : ∀ c : ℂ, ‖c - (⟨(14693 / 16384), (24543 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(3673 / 4096), (7347 / 8192), (12271 / 8192), (767 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(14693 / 16384), (24543 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4926 (h : ∀ c : ℂ, ‖c - (⟨(14695 / 16384), (24541 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(7347 / 8192), (1837 / 2048), (6135 / 4096), (12271 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(14695 / 16384), (24541 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4927 (h : ∀ c : ℂ, ‖c - (⟨(14695 / 16384), (24543 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(7347 / 8192), (1837 / 2048), (12271 / 8192), (767 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(14695 / 16384), (24543 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4928 (h : ∀ c : ℂ, ‖c - (⟨(7349 / 8192), (12265 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1837 / 2048), (3675 / 4096), (1533 / 1024), (6133 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7349 / 8192), (12265 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4929 (h : ∀ c : ℂ, ‖c - (⟨(14697 / 16384), (12267 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1837 / 2048), (7349 / 8192), (6133 / 4096), (3067 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(14697 / 16384), (12267 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4930 (h : ∀ c : ℂ, ‖c - (⟨(14699 / 16384), (12267 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((164992694849423794353 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7349 / 8192), (3675 / 4096), (6133 / 4096), (3067 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(14699 / 16384), (12267 / 8192), (164992694849423794353 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4931 (h : ∀ c : ℂ, ‖c - (⟨(7351 / 8192), (12265 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((208701085205324515399 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(3675 / 4096), (919 / 1024), (1533 / 1024), (6133 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(7351 / 8192), (12265 / 8192), (208701085205324515399 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4932 (h : IntegerParameterRepelling ⟨897338867188, 1497436523438, 176086165⟩) : (⟨(3675 / 4096), (919 / 1024), (6133 / 4096), (3067 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4933 (h : ∀ c : ℂ, ‖c - (⟨(14697 / 16384), (24537 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(1837 / 2048), (7349 / 8192), (3067 / 2048), (12269 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(14697 / 16384), (24537 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4934 (h : ∀ c : ℂ, ‖c - (⟨(14697 / 16384), (24539 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(1837 / 2048), (7349 / 8192), (12269 / 8192), (6135 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(14697 / 16384), (24539 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4935 (h : ∀ c : ℂ, ‖c - (⟨(14699 / 16384), (24537 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(7349 / 8192), (3675 / 4096), (3067 / 2048), (12269 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(14699 / 16384), (24537 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4936 (h : ∀ c : ℂ, ‖c - (⟨(14699 / 16384), (24539 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(7349 / 8192), (3675 / 4096), (12269 / 8192), (6135 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(14699 / 16384), (24539 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4937 (h : ∀ c : ℂ, ‖c - (⟨(14697 / 16384), (24541 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(1837 / 2048), (7349 / 8192), (6135 / 4096), (12271 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(14697 / 16384), (24541 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4938 (h : ∀ c : ℂ, ‖c - (⟨(14697 / 16384), (24543 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(1837 / 2048), (7349 / 8192), (12271 / 8192), (767 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(14697 / 16384), (24543 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4939 (h : ∀ c : ℂ, ‖c - (⟨(14699 / 16384), (24541 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(7349 / 8192), (3675 / 4096), (6135 / 4096), (12271 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(14699 / 16384), (24541 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4940 (h : ∀ c : ℂ, ‖c - (⟨(14699 / 16384), (24543 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(7349 / 8192), (3675 / 4096), (12271 / 8192), (767 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(14699 / 16384), (24543 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4941 (h : IntegerParameterRepelling ⟨897338867188, 1497680664062, 176086165⟩) : (⟨(3675 / 4096), (919 / 1024), (3067 / 2048), (6135 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4942 (h : IntegerParameterRepelling ⟨897338867188, 1497924804688, 176086165⟩) : (⟨(3675 / 4096), (919 / 1024), (6135 / 4096), (767 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4943 (h : IntegerParameterRepelling ⟨897949218750, 1496582031250, 704344649⟩) : (⟨(919 / 1024), (115 / 128), (383 / 256), (1533 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4944 (h : IntegerParameterRepelling ⟨897949218750, 1497558593750, 704344649⟩) : (⟨(919 / 1024), (115 / 128), (1533 / 1024), (767 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4945 (h : IntegerParameterRepelling ⟨896606445312, 1498168945312, 176086165⟩) : (⟨(459 / 512), (3673 / 4096), (767 / 512), (6137 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4946 (h : IntegerParameterRepelling ⟨896606445312, 1498413085938, 176086165⟩) : (⟨(459 / 512), (3673 / 4096), (6137 / 4096), (3069 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4947 (h : ∀ c : ℂ, ‖c - (⟨(14693 / 16384), (24545 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(3673 / 4096), (7347 / 8192), (767 / 512), (12273 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(14693 / 16384), (24545 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4948 (h : ∀ c : ℂ, ‖c - (⟨(14693 / 16384), (24547 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(3673 / 4096), (7347 / 8192), (12273 / 8192), (6137 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(14693 / 16384), (24547 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4949 (h : ∀ c : ℂ, ‖c - (⟨(14695 / 16384), (24545 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(7347 / 8192), (1837 / 2048), (767 / 512), (12273 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(14695 / 16384), (24545 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4950 (h : ∀ c : ℂ, ‖c - (⟨(29389 / 32768), (24547 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7347 / 8192), (14695 / 16384), (12273 / 8192), (6137 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29389 / 32768), (24547 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4951 (h : ∀ c : ℂ, ‖c - (⟨(29391 / 32768), (24547 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(14695 / 16384), (1837 / 2048), (12273 / 8192), (6137 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29391 / 32768), (24547 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4952 (h : ∀ c : ℂ, ‖c - (⟨(14693 / 16384), (24549 / 16384), (26087635650665564425 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((26087635650665564425 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(3673 / 4096), (7347 / 8192), (6137 / 4096), (12275 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(14693 / 16384), (24549 / 16384), (26087635650665564425 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4953 (h : IntegerParameterRepelling ⟨896789550781, 1498474121094, 88043084⟩) : (⟨(3673 / 4096), (7347 / 8192), (12275 / 8192), (3069 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4954 (h : ∀ c : ℂ, ‖c - (⟨(29389 / 32768), (24549 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7347 / 8192), (14695 / 16384), (6137 / 4096), (12275 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29389 / 32768), (24549 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4955 (h : ∀ c : ℂ, ‖c - (⟨(29391 / 32768), (24549 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(14695 / 16384), (1837 / 2048), (6137 / 4096), (12275 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29391 / 32768), (24549 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4956 (h : IntegerParameterRepelling ⟨896911621094, 1498474121094, 88043084⟩) : (⟨(7347 / 8192), (1837 / 2048), (12275 / 8192), (3069 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4957 (h : IntegerParameterRepelling ⟨896606445312, 1498657226562, 176086165⟩) : (⟨(459 / 512), (3673 / 4096), (3069 / 2048), (6139 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4958 (h : IntegerParameterRepelling ⟨896606445312, 1498901367188, 176086165⟩) : (⟨(459 / 512), (3673 / 4096), (6139 / 4096), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4959 (h : IntegerParameterRepelling ⟨896850585938, 1498657226562, 176086165⟩) : (⟨(3673 / 4096), (1837 / 2048), (3069 / 2048), (6139 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4960 (h : IntegerParameterRepelling ⟨896850585938, 1498901367188, 176086165⟩) : (⟨(3673 / 4096), (1837 / 2048), (6139 / 4096), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4961 (h : ∀ c : ℂ, ‖c - (⟨(29393 / 32768), (24545 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1837 / 2048), (14697 / 16384), (767 / 512), (12273 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29393 / 32768), (24545 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4962 (h : ∀ c : ℂ, ‖c - (⟨(29395 / 32768), (24545 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(14697 / 16384), (7349 / 8192), (767 / 512), (12273 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29395 / 32768), (24545 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4963 (h : ∀ c : ℂ, ‖c - (⟨(29393 / 32768), (24547 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1837 / 2048), (14697 / 16384), (12273 / 8192), (6137 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29393 / 32768), (24547 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4964 (h : ∀ c : ℂ, ‖c - (⟨(29395 / 32768), (24547 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(14697 / 16384), (7349 / 8192), (12273 / 8192), (6137 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29395 / 32768), (24547 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4965 (h : IntegerParameterRepelling ⟨897155761719, 1498107910156, 88043084⟩) : (⟨(7349 / 8192), (3675 / 4096), (767 / 512), (12273 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4966 (h : IntegerParameterRepelling ⟨897155761719, 1498229980469, 88043084⟩) : (⟨(7349 / 8192), (3675 / 4096), (12273 / 8192), (6137 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4967 (h : ∀ c : ℂ, ‖c - (⟨(29393 / 32768), (24549 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((82496347424711897177 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1837 / 2048), (14697 / 16384), (6137 / 4096), (12275 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29393 / 32768), (24549 / 16384), (82496347424711897177 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4968 (h : ∀ c : ℂ, ‖c - (⟨(29395 / 32768), (49097 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(14697 / 16384), (7349 / 8192), (6137 / 4096), (24549 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29395 / 32768), (49097 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4969 (h : ∀ c : ℂ, ‖c - (⟨(29395 / 32768), (49099 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(14697 / 16384), (7349 / 8192), (24549 / 16384), (12275 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29395 / 32768), (49099 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4970 (h : ∀ c : ℂ, ‖c - (⟨(29393 / 32768), (49101 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1837 / 2048), (14697 / 16384), (12275 / 8192), (24551 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29393 / 32768), (49101 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4971 (h : ∀ c : ℂ, ‖c - (⟨(29393 / 32768), (49103 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1837 / 2048), (14697 / 16384), (24551 / 16384), (3069 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29393 / 32768), (49103 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4972 (h : ∀ c : ℂ, ‖c - (⟨(29395 / 32768), (49101 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(14697 / 16384), (7349 / 8192), (12275 / 8192), (24551 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29395 / 32768), (49101 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4973 (h : ∀ c : ℂ, ‖c - (⟨(29395 / 32768), (49103 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(14697 / 16384), (7349 / 8192), (24551 / 16384), (3069 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29395 / 32768), (49103 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4974 (h : ∀ c : ℂ, ‖c - (⟨(29397 / 32768), (49097 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7349 / 8192), (14699 / 16384), (6137 / 4096), (24549 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29397 / 32768), (49097 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4975 (h : ∀ c : ℂ, ‖c - (⟨(29397 / 32768), (49099 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7349 / 8192), (14699 / 16384), (24549 / 16384), (12275 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29397 / 32768), (49099 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4976 (h : ∀ c : ℂ, ‖c - (⟨(29399 / 32768), (49097 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(14699 / 16384), (3675 / 4096), (6137 / 4096), (24549 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29399 / 32768), (49097 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4977 (h : ∀ c : ℂ, ‖c - (⟨(29399 / 32768), (49099 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(14699 / 16384), (3675 / 4096), (24549 / 16384), (12275 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29399 / 32768), (49099 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4978 (h : ∀ c : ℂ, ‖c - (⟨(29397 / 32768), (49101 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7349 / 8192), (14699 / 16384), (12275 / 8192), (24551 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29397 / 32768), (49101 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4979 (h : ∀ c : ℂ, ‖c - (⟨(29397 / 32768), (49103 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(7349 / 8192), (14699 / 16384), (24551 / 16384), (3069 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29397 / 32768), (49103 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4980 (h : ∀ c : ℂ, ‖c - (⟨(29399 / 32768), (49101 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(14699 / 16384), (3675 / 4096), (12275 / 8192), (24551 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29399 / 32768), (49101 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4981 (h : ∀ c : ℂ, ‖c - (⟨(29399 / 32768), (49103 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(14699 / 16384), (3675 / 4096), (24551 / 16384), (3069 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29399 / 32768), (49103 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4982 (h : IntegerParameterRepelling ⟨897338867188, 1498168945312, 176086165⟩) : (⟨(3675 / 4096), (919 / 1024), (767 / 512), (6137 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4983 (h : IntegerParameterRepelling ⟨897338867188, 1498413085938, 176086165⟩) : (⟨(3675 / 4096), (919 / 1024), (6137 / 4096), (3069 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox4984 (h : ∀ c : ℂ, ‖c - (⟨(29393 / 32768), (49105 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1837 / 2048), (14697 / 16384), (3069 / 2048), (24553 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29393 / 32768), (49105 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4985 (h : ∀ c : ℂ, ‖c - (⟨(29393 / 32768), (49107 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1837 / 2048), (14697 / 16384), (24553 / 16384), (12277 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29393 / 32768), (49107 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4986 (h : ∀ c : ℂ, ‖c - (⟨(29395 / 32768), (49105 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(14697 / 16384), (7349 / 8192), (3069 / 2048), (24553 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29395 / 32768), (49105 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4987 (h : ∀ c : ℂ, ‖c - (⟨(29395 / 32768), (49107 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(14697 / 16384), (7349 / 8192), (24553 / 16384), (12277 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29395 / 32768), (49107 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4988 (h : ∀ c : ℂ, ‖c - (⟨(29393 / 32768), (49109 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1837 / 2048), (14697 / 16384), (12277 / 8192), (24555 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29393 / 32768), (49109 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4989 (h : ∀ c : ℂ, ‖c - (⟨(29393 / 32768), (49111 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(1837 / 2048), (14697 / 16384), (24555 / 16384), (6139 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29393 / 32768), (49111 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4990 (h : ∀ c : ℂ, ‖c - (⟨(29395 / 32768), (49109 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(14697 / 16384), (7349 / 8192), (12277 / 8192), (24555 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29395 / 32768), (49109 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox4991 (h : ∀ c : ℂ, ‖c - (⟨(29395 / 32768), (49111 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((52175271301331128851 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(14697 / 16384), (7349 / 8192), (24555 / 16384), (6139 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(29395 / 32768), (49111 / 32768), (52175271301331128851 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover
