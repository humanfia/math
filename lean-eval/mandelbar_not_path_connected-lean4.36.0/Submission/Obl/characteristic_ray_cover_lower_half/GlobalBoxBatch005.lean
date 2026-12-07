import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover

open Submission.Obl.attachment_periodic_access_height

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
namespace Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalBox0640 (h : ∀ c : ℂ, ‖c - (⟨(-6613 / 4096), (-81 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3307 / 2048), (-1653 / 1024), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-6613 / 4096), (-81 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0641 (h : ∀ c : ℂ, ‖c - (⟨(-6611 / 4096), (-43 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-1653 / 1024), (-3305 / 2048), (-11 / 512), (-21 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-6611 / 4096), (-43 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0642 (h : ∀ c : ℂ, ‖c - (⟨(-6609 / 4096), (-43 / 2048), (10312043428088987147 / 18889465931478580854784)⟩ : RationalRayDisk).center‖ ≤ ((10312043428088987147 / 18889465931478580854784) : ℝ) → c ∉ Mandelbar) : (⟨(-3305 / 2048), (-413 / 256), (-11 / 512), (-21 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-6609 / 4096), (-43 / 2048), (10312043428088987147 / 18889465931478580854784)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0643 (h : IntegerParameterRepelling ⟨-1613769531250, -20019531250, 704344649⟩) : (⟨(-1653 / 1024), (-413 / 256), (-21 / 1024), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0644 (h : ∀ c : ℂ, ‖c - (⟨(-6623 / 4096), (-79 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-207 / 128), (-3311 / 2048), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-6623 / 4096), (-79 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0645 (h : IntegerParameterRepelling ⟨-1616943359375, -18798828125, 352172326⟩) : (⟨(-207 / 128), (-3311 / 2048), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0646 (h : ∀ c : ℂ, ‖c - (⟨(-6621 / 4096), (-79 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((417402170410649030797 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3311 / 2048), (-1655 / 1024), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-6621 / 4096), (-79 / 4096), (417402170410649030797 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0647 (h : IntegerParameterRepelling ⟨-1616455078125, -18798828125, 352172326⟩) : (⟨(-3311 / 2048), (-1655 / 1024), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0648 (h : IntegerParameterRepelling ⟨-1616699218750, -18066406250, 704344649⟩) : (⟨(-207 / 128), (-1655 / 1024), (-19 / 1024), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0649 (h : IntegerParameterRepelling ⟨-1615722656250, -19042968750, 704344649⟩) : (⟨(-1655 / 1024), (-827 / 512), (-5 / 256), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0650 (h : IntegerParameterRepelling ⟨-1615722656250, -18066406250, 704344649⟩) : (⟨(-1655 / 1024), (-827 / 512), (-19 / 1024), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0651 (h : IntegerParameterRepelling ⟨-1616210937500, -16601562500, 1408689294⟩) : (⟨(-207 / 128), (-827 / 512), (-9 / 512), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0652 (h : IntegerParameterRepelling ⟨-1614746093750, -19042968750, 704344649⟩) : (⟨(-827 / 512), (-1653 / 1024), (-5 / 256), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0653 (h : IntegerParameterRepelling ⟨-1614746093750, -18066406250, 704344649⟩) : (⟨(-827 / 512), (-1653 / 1024), (-19 / 1024), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0654 (h : IntegerParameterRepelling ⟨-1613769531250, -19042968750, 704344649⟩) : (⟨(-1653 / 1024), (-413 / 256), (-5 / 256), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0655 (h : IntegerParameterRepelling ⟨-1613769531250, -18066406250, 704344649⟩) : (⟨(-1653 / 1024), (-413 / 256), (-19 / 1024), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0656 (h : IntegerParameterRepelling ⟨-1614257812500, -16601562500, 1408689294⟩) : (⟨(-827 / 512), (-413 / 256), (-9 / 512), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0657 (h : ∀ c : ℂ, ‖c - (⟨(-3303 / 2048), (-47 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-413 / 256), (-1651 / 1024), (-3 / 128), (-23 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3303 / 2048), (-47 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0658 (h : ∀ c : ℂ, ‖c - (⟨(-3303 / 2048), (-45 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-413 / 256), (-1651 / 1024), (-23 / 1024), (-11 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3303 / 2048), (-45 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0659 (h : ∀ c : ℂ, ‖c - (⟨(-3301 / 2048), (-47 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-1651 / 1024), (-825 / 512), (-3 / 128), (-23 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3301 / 2048), (-47 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0660 (h : ∀ c : ℂ, ‖c - (⟨(-3301 / 2048), (-45 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-1651 / 1024), (-825 / 512), (-23 / 1024), (-11 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3301 / 2048), (-45 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0661 (h : ∀ c : ℂ, ‖c - (⟨(-3303 / 2048), (-43 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-413 / 256), (-1651 / 1024), (-11 / 512), (-21 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3303 / 2048), (-43 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0662 (h : ∀ c : ℂ, ‖c - (⟨(-3303 / 2048), (-41 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-413 / 256), (-1651 / 1024), (-21 / 1024), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3303 / 2048), (-41 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0663 (h : ∀ c : ℂ, ‖c - (⟨(-3301 / 2048), (-43 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-1651 / 1024), (-825 / 512), (-11 / 512), (-21 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3301 / 2048), (-43 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0664 (h : ∀ c : ℂ, ‖c - (⟨(-3301 / 2048), (-41 / 2048), (104350542602662257699 / 151115727451828646838272)⟩ : RationalRayDisk).center‖ ≤ ((104350542602662257699 / 151115727451828646838272) : ℝ) → c ∉ Mandelbar) : (⟨(-1651 / 1024), (-825 / 512), (-21 / 1024), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3301 / 2048), (-41 / 2048), (104350542602662257699 / 151115727451828646838272)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0665 (h : ∀ c : ℂ, ‖c - (⟨(-3299 / 2048), (-23 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-825 / 512), (-1649 / 1024), (-3 / 128), (-11 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3299 / 2048), (-23 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0666 (h : ∀ c : ℂ, ‖c - (⟨(-3297 / 2048), (-23 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-1649 / 1024), (-103 / 64), (-3 / 128), (-11 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3297 / 2048), (-23 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0667 (h : IntegerParameterRepelling ⟨-1610351562500, -20507812500, 1408689294⟩) : (⟨(-825 / 512), (-103 / 64), (-11 / 512), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0668 (h : IntegerParameterRepelling ⟨-1612304687500, -18554687500, 1408689294⟩) : (⟨(-413 / 256), (-825 / 512), (-5 / 256), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0669 (h : IntegerParameterRepelling ⟨-1612304687500, -16601562500, 1408689294⟩) : (⟨(-413 / 256), (-825 / 512), (-9 / 512), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0670 (h : IntegerParameterRepelling ⟨-1610351562500, -18554687500, 1408689294⟩) : (⟨(-825 / 512), (-103 / 64), (-5 / 256), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0671 (h : IntegerParameterRepelling ⟨-1610351562500, -16601562500, 1408689294⟩) : (⟨(-825 / 512), (-103 / 64), (-9 / 512), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0672 (h : IntegerParameterRepelling ⟨-1624023437500, -14648437500, 1408689294⟩) : (⟨(-13 / 8), (-831 / 512), (-1 / 64), (-7 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0673 (h : IntegerParameterRepelling ⟨-1624023437500, -12695312500, 1408689294⟩) : (⟨(-13 / 8), (-831 / 512), (-7 / 512), (-3 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0674 (h : IntegerParameterRepelling ⟨-1622070312500, -14648437500, 1408689294⟩) : (⟨(-831 / 512), (-415 / 256), (-1 / 64), (-7 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0675 (h : IntegerParameterRepelling ⟨-1622070312500, -12695312500, 1408689294⟩) : (⟨(-831 / 512), (-415 / 256), (-7 / 512), (-3 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0676 (h : IntegerParameterRepelling ⟨-1623046875000, -9765625000, 2817378585⟩) : (⟨(-13 / 8), (-415 / 256), (-3 / 256), (-1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0677 (h : IntegerParameterRepelling ⟨-1619140625000, -13671875000, 2817378585⟩) : (⟨(-415 / 256), (-207 / 128), (-1 / 64), (-3 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0678 (h : IntegerParameterRepelling ⟨-1619140625000, -9765625000, 2817378585⟩) : (⟨(-415 / 256), (-207 / 128), (-3 / 256), (-1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0679 (h : IntegerParameterRepelling ⟨-1621093750000, -3906250000, 5634757166⟩) : (⟨(-13 / 8), (-207 / 128), (-1 / 128), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0680 (h : IntegerParameterRepelling ⟨-1615234375000, -13671875000, 2817378585⟩) : (⟨(-207 / 128), (-413 / 256), (-1 / 64), (-3 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0681 (h : IntegerParameterRepelling ⟨-1615234375000, -9765625000, 2817378585⟩) : (⟨(-207 / 128), (-413 / 256), (-3 / 256), (-1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0682 (h : IntegerParameterRepelling ⟨-1611328125000, -13671875000, 2817378585⟩) : (⟨(-413 / 256), (-103 / 64), (-1 / 64), (-3 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0683 (h : IntegerParameterRepelling ⟨-1611328125000, -9765625000, 2817378585⟩) : (⟨(-413 / 256), (-103 / 64), (-3 / 256), (-1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0684 (h : IntegerParameterRepelling ⟨-1613281250000, -3906250000, 5634757166⟩) : (⟨(-207 / 128), (-103 / 64), (-1 / 128), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0685 (h : ∀ c : ℂ, ‖c - (⟨(-1647 / 1024), (-31 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-103 / 64), (-823 / 512), (-1 / 32), (-15 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1647 / 1024), (-31 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0686 (h : ∀ c : ℂ, ‖c - (⟨(-1647 / 1024), (-29 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-103 / 64), (-823 / 512), (-15 / 512), (-7 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1647 / 1024), (-29 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0687 (h : ∀ c : ℂ, ‖c - (⟨(-1645 / 1024), (-31 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-823 / 512), (-411 / 256), (-1 / 32), (-15 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1645 / 1024), (-31 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0688 (h : ∀ c : ℂ, ‖c - (⟨(-1645 / 1024), (-29 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-823 / 512), (-411 / 256), (-15 / 512), (-7 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1645 / 1024), (-29 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0689 (h : ∀ c : ℂ, ‖c - (⟨(-1647 / 1024), (-27 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-103 / 64), (-823 / 512), (-7 / 256), (-13 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1647 / 1024), (-27 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0690 (h : ∀ c : ℂ, ‖c - (⟨(-1647 / 1024), (-25 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-103 / 64), (-823 / 512), (-13 / 512), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1647 / 1024), (-25 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0691 (h : ∀ c : ℂ, ‖c - (⟨(-1645 / 1024), (-27 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-823 / 512), (-411 / 256), (-7 / 256), (-13 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1645 / 1024), (-27 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0692 (h : ∀ c : ℂ, ‖c - (⟨(-1645 / 1024), (-25 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-823 / 512), (-411 / 256), (-13 / 512), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1645 / 1024), (-25 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0693 (h : ∀ c : ℂ, ‖c - (⟨(-1643 / 1024), (-31 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-411 / 256), (-821 / 512), (-1 / 32), (-15 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1643 / 1024), (-31 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0694 (h : ∀ c : ℂ, ‖c - (⟨(-1643 / 1024), (-29 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-411 / 256), (-821 / 512), (-15 / 512), (-7 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1643 / 1024), (-29 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0695 (h : ∀ c : ℂ, ‖c - (⟨(-1641 / 1024), (-31 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-821 / 512), (-205 / 128), (-1 / 32), (-15 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1641 / 1024), (-31 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0696 (h : ∀ c : ℂ, ‖c - (⟨(-1641 / 1024), (-29 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-821 / 512), (-205 / 128), (-15 / 512), (-7 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1641 / 1024), (-29 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0697 (h : ∀ c : ℂ, ‖c - (⟨(-1643 / 1024), (-27 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-411 / 256), (-821 / 512), (-7 / 256), (-13 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1643 / 1024), (-27 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0698 (h : ∀ c : ℂ, ‖c - (⟨(-1643 / 1024), (-25 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-411 / 256), (-821 / 512), (-13 / 512), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1643 / 1024), (-25 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0699 (h : ∀ c : ℂ, ‖c - (⟨(-1641 / 1024), (-27 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-821 / 512), (-205 / 128), (-7 / 256), (-13 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1641 / 1024), (-27 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0700 (h : ∀ c : ℂ, ‖c - (⟨(-1641 / 1024), (-25 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-821 / 512), (-205 / 128), (-13 / 512), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1641 / 1024), (-25 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0701 (h : ∀ c : ℂ, ‖c - (⟨(-3295 / 2048), (-23 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-103 / 64), (-1647 / 1024), (-3 / 128), (-11 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3295 / 2048), (-23 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0702 (h : ∀ c : ℂ, ‖c - (⟨(-3293 / 2048), (-23 / 1024), (659970779397695177407 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((659970779397695177407 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-1647 / 1024), (-823 / 512), (-3 / 128), (-11 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-3293 / 2048), (-23 / 1024), (659970779397695177407 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0703 (h : IntegerParameterRepelling ⟨-1608398437500, -20507812500, 1408689294⟩) : (⟨(-103 / 64), (-823 / 512), (-11 / 512), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0704 (h : ∀ c : ℂ, ‖c - (⟨(-1645 / 1024), (-23 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-823 / 512), (-411 / 256), (-3 / 128), (-11 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1645 / 1024), (-23 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0705 (h : IntegerParameterRepelling ⟨-1606445312500, -20507812500, 1408689294⟩) : (⟨(-823 / 512), (-411 / 256), (-11 / 512), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0706 (h : IntegerParameterRepelling ⟨-1607421875000, -17578125000, 2817378585⟩) : (⟨(-103 / 64), (-411 / 256), (-5 / 256), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0707 (h : IntegerParameterRepelling ⟨-1603515625000, -21484375000, 2817378585⟩) : (⟨(-411 / 256), (-205 / 128), (-3 / 128), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0708 (h : IntegerParameterRepelling ⟨-1603515625000, -17578125000, 2817378585⟩) : (⟨(-411 / 256), (-205 / 128), (-5 / 256), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0709 (h : ∀ c : ℂ, ‖c - (⟨(-1639 / 1024), (-31 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-205 / 128), (-819 / 512), (-1 / 32), (-15 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1639 / 1024), (-31 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0710 (h : ∀ c : ℂ, ‖c - (⟨(-1639 / 1024), (-29 / 1024), (834804340821298061591 / 604462909807314587353088)⟩ : RationalRayDisk).center‖ ≤ ((834804340821298061591 / 604462909807314587353088) : ℝ) → c ∉ Mandelbar) : (⟨(-205 / 128), (-819 / 512), (-15 / 512), (-7 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1639 / 1024), (-29 / 1024), (834804340821298061591 / 604462909807314587353088)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0711 (h : ∀ c : ℂ, ‖c - (⟨(-1637 / 1024), (-15 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((2639883117590780709627 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-819 / 512), (-409 / 256), (-1 / 32), (-7 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-1637 / 1024), (-15 / 512), (2639883117590780709627 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0712 (h : IntegerParameterRepelling ⟨-1599609375000, -25390625000, 2817378585⟩) : (⟨(-205 / 128), (-409 / 256), (-7 / 256), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0713 (h : IntegerParameterRepelling ⟨-1595703125000, -29296875000, 2817378585⟩) : (⟨(-409 / 256), (-51 / 32), (-1 / 32), (-7 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0714 (h : IntegerParameterRepelling ⟨-1595703125000, -25390625000, 2817378585⟩) : (⟨(-409 / 256), (-51 / 32), (-7 / 256), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0715 (h : IntegerParameterRepelling ⟨-1597656250000, -19531250000, 5634757166⟩) : (⟨(-205 / 128), (-51 / 32), (-3 / 128), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0716 (h : IntegerParameterRepelling ⟨-1605468750000, -11718750000, 5634757166⟩) : (⟨(-103 / 64), (-205 / 128), (-1 / 64), (-1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0717 (h : IntegerParameterRepelling ⟨-1605468750000, -3906250000, 5634757166⟩) : (⟨(-103 / 64), (-205 / 128), (-1 / 128), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0718 (h : IntegerParameterRepelling ⟨-1597656250000, -11718750000, 5634757166⟩) : (⟨(-205 / 128), (-51 / 32), (-1 / 64), (-1 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0719 (h : IntegerParameterRepelling ⟨-1597656250000, -3906250000, 5634757166⟩) : (⟨(-205 / 128), (-51 / 32), (-1 / 128), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0720 (h : ∀ c : ℂ, ‖c - (⟨(-407 / 256), (-15 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-51 / 32), (-203 / 128), (-1 / 16), (-7 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-407 / 256), (-15 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0721 (h : ∀ c : ℂ, ‖c - (⟨(-407 / 256), (-13 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-51 / 32), (-203 / 128), (-7 / 128), (-3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-407 / 256), (-13 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0722 (h : ∀ c : ℂ, ‖c - (⟨(-405 / 256), (-15 / 256), (1669608681642596123181 / 302231454903657293676544)⟩ : RationalRayDisk).center‖ ≤ ((1669608681642596123181 / 302231454903657293676544) : ℝ) → c ∉ Mandelbar) : (⟨(-203 / 128), (-101 / 64), (-1 / 16), (-7 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-405 / 256), (-15 / 256), (1669608681642596123181 / 302231454903657293676544)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0723 (h : IntegerParameterRepelling ⟨-1582031250000, -50781250000, 5634757166⟩) : (⟨(-203 / 128), (-101 / 64), (-7 / 128), (-3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0724 (h : ∀ c : ℂ, ‖c - (⟨(-815 / 512), (-11 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((5279766235181561419253 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-51 / 32), (-407 / 256), (-3 / 64), (-5 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-815 / 512), (-11 / 256), (5279766235181561419253 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0725 (h : ∀ c : ℂ, ‖c - (⟨(-813 / 512), (-23 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-407 / 256), (-203 / 128), (-3 / 64), (-11 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-813 / 512), (-23 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0726 (h : ∀ c : ℂ, ‖c - (⟨(-813 / 512), (-21 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-407 / 256), (-203 / 128), (-11 / 256), (-5 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-813 / 512), (-21 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0727 (h : ∀ c : ℂ, ‖c - (⟨(-815 / 512), (-19 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-51 / 32), (-407 / 256), (-5 / 128), (-9 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-815 / 512), (-19 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0728 (h : ∀ c : ℂ, ‖c - (⟨(-815 / 512), (-17 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-51 / 32), (-407 / 256), (-9 / 256), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-815 / 512), (-17 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0729 (h : ∀ c : ℂ, ‖c - (⟨(-813 / 512), (-19 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-407 / 256), (-203 / 128), (-5 / 128), (-9 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-813 / 512), (-19 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0730 (h : ∀ c : ℂ, ‖c - (⟨(-813 / 512), (-17 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((3339217363285192246363 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-407 / 256), (-203 / 128), (-9 / 256), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-813 / 512), (-17 / 512), (3339217363285192246363 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0731 (h : IntegerParameterRepelling ⟨-1582031250000, -42968750000, 5634757166⟩) : (⟨(-203 / 128), (-101 / 64), (-3 / 64), (-5 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0732 (h : IntegerParameterRepelling ⟨-1582031250000, -35156250000, 5634757166⟩) : (⟨(-203 / 128), (-101 / 64), (-5 / 128), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0733 (h : IntegerParameterRepelling ⟨-1570312500000, -54687500000, 11269514329⟩) : (⟨(-101 / 64), (-25 / 16), (-1 / 16), (-3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0734 (h : IntegerParameterRepelling ⟨-1570312500000, -39062500000, 11269514329⟩) : (⟨(-101 / 64), (-25 / 16), (-3 / 64), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0735 (h : IntegerParameterRepelling ⟨-1589843750000, -27343750000, 5634757166⟩) : (⟨(-51 / 32), (-203 / 128), (-1 / 32), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0736 (h : IntegerParameterRepelling ⟨-1589843750000, -19531250000, 5634757166⟩) : (⟨(-51 / 32), (-203 / 128), (-3 / 128), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0737 (h : IntegerParameterRepelling ⟨-1582031250000, -27343750000, 5634757166⟩) : (⟨(-203 / 128), (-101 / 64), (-1 / 32), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0738 (h : IntegerParameterRepelling ⟨-1582031250000, -19531250000, 5634757166⟩) : (⟨(-203 / 128), (-101 / 64), (-3 / 128), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0739 (h : IntegerParameterRepelling ⟨-1585937500000, -7812500000, 11269514329⟩) : (⟨(-51 / 32), (-101 / 64), (-1 / 64), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0740 (h : IntegerParameterRepelling ⟨-1570312500000, -23437500000, 11269514329⟩) : (⟨(-101 / 64), (-25 / 16), (-1 / 32), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0741 (h : IntegerParameterRepelling ⟨-1570312500000, -7812500000, 11269514329⟩) : (⟨(-101 / 64), (-25 / 16), (-1 / 64), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0742 (h : IntegerParameterRepelling ⟨-1546875000000, -109375000000, 22539028654⟩) : (⟨(-25 / 16), (-49 / 32), (-1 / 8), (-3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0743 (h : IntegerParameterRepelling ⟨-1554687500000, -85937500000, 11269514329⟩) : (⟨(-25 / 16), (-99 / 64), (-3 / 32), (-5 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0744 (h : IntegerParameterRepelling ⟨-1554687500000, -70312500000, 11269514329⟩) : (⟨(-25 / 16), (-99 / 64), (-5 / 64), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0745 (h : IntegerParameterRepelling ⟨-1539062500000, -85937500000, 11269514329⟩) : (⟨(-99 / 64), (-49 / 32), (-3 / 32), (-5 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0746 (h : IntegerParameterRepelling ⟨-1539062500000, -70312500000, 11269514329⟩) : (⟨(-99 / 64), (-49 / 32), (-5 / 64), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0747 (h : IntegerParameterRepelling ⟨-1515625000000, -109375000000, 22539028654⟩) : (⟨(-49 / 32), (-3 / 2), (-1 / 8), (-3 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0748 (h : IntegerParameterRepelling ⟨-1515625000000, -78125000000, 22539028654⟩) : (⟨(-49 / 32), (-3 / 2), (-3 / 32), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0749 (h : IntegerParameterRepelling ⟨-1554687500000, -54687500000, 11269514329⟩) : (⟨(-25 / 16), (-99 / 64), (-1 / 16), (-3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0750 (h : IntegerParameterRepelling ⟨-1554687500000, -39062500000, 11269514329⟩) : (⟨(-25 / 16), (-99 / 64), (-3 / 64), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0751 (h : IntegerParameterRepelling ⟨-1539062500000, -54687500000, 11269514329⟩) : (⟨(-99 / 64), (-49 / 32), (-1 / 16), (-3 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0752 (h : IntegerParameterRepelling ⟨-1539062500000, -39062500000, 11269514329⟩) : (⟨(-99 / 64), (-49 / 32), (-3 / 64), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0753 (h : IntegerParameterRepelling ⟨-1546875000000, -15625000000, 22539028654⟩) : (⟨(-25 / 16), (-49 / 32), (-1 / 32), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0754 (h : IntegerParameterRepelling ⟨-1515625000000, -46875000000, 22539028654⟩) : (⟨(-49 / 32), (-3 / 2), (-1 / 16), (-1 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0755 (h : IntegerParameterRepelling ⟨-1515625000000, -15625000000, 22539028654⟩) : (⟨(-49 / 32), (-3 / 2), (-1 / 32), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0756 (h : ∀ c : ℂ, ‖c - (⟨(-11 / 8), (-7 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3 / 2), (-5 / 4), -1, (-3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-11 / 8), (-7 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0757 (h : ∀ c : ℂ, ‖c - (⟨(-11 / 8), (-5 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-3 / 2), (-5 / 4), (-3 / 4), (-1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-11 / 8), (-5 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0758 (h : ∀ c : ℂ, ‖c - (⟨(-9 / 8), (-7 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-5 / 4), -1, -1, (-3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9 / 8), (-7 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0759 (h : ∀ c : ℂ, ‖c - (⟨(-9 / 8), (-5 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩ : RationalRayDisk).center‖ ≤ ((213709911250252303767137 / 1208925819614629174706176) : ℝ) → c ∉ Mandelbar) : (⟨(-5 / 4), -1, (-3 / 4), (-1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.escape (D := ⟨(-9 / 8), (-5 / 8), (213709911250252303767137 / 1208925819614629174706176)⟩) (by decide +kernel) (by simpa using h)

theorem globalBox0760 (h : IntegerParameterRepelling ⟨-1375000000000, -375000000000, 180312229206⟩) : (⟨(-3 / 2), (-5 / 4), (-1 / 2), (-1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0761 (h : IntegerParameterRepelling ⟨-1468750000000, -218750000000, 45078057304⟩) : (⟨(-3 / 2), (-23 / 16), (-1 / 4), (-3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0762 (h : IntegerParameterRepelling ⟨-1468750000000, -156250000000, 45078057304⟩) : (⟨(-3 / 2), (-23 / 16), (-3 / 16), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0763 (h : IntegerParameterRepelling ⟨-1406250000000, -218750000000, 45078057304⟩) : (⟨(-23 / 16), (-11 / 8), (-1 / 4), (-3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0764 (h : IntegerParameterRepelling ⟨-1406250000000, -156250000000, 45078057304⟩) : (⟨(-23 / 16), (-11 / 8), (-3 / 16), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0765 (h : IntegerParameterRepelling ⟨-1468750000000, -93750000000, 45078057304⟩) : (⟨(-3 / 2), (-23 / 16), (-1 / 8), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0766 (h : IntegerParameterRepelling ⟨-1468750000000, -31250000000, 45078057304⟩) : (⟨(-3 / 2), (-23 / 16), (-1 / 16), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

theorem globalBox0767 (h : IntegerParameterRepelling ⟨-1406250000000, -93750000000, 45078057304⟩) : (⟨(-23 / 16), (-11 / 8), (-1 / 8), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.repelling (by decide +kernel) h

end Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover
