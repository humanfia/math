import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalBoxBatch003
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalBoxBatch004
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalCoverGlue002
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalEscapeBatch000
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalEscapeBatch001
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalNotCommonCertificates
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0031
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0032
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0033
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0034
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0035
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0036

open Submission.Obl.attachment_periodic_access_height

namespace Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode00768 : (⟨(-6643 / 4096), (-3321 / 2048), (-19 / 1024), (-37 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-75 / 4096) globalCoverNode00766 globalCoverNode00767

theorem globalCoverNode00769 : (⟨(-1661 / 1024), (-3321 / 2048), (-19 / 1024), (-37 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-6643 / 4096) globalCoverNode00765 globalCoverNode00768

theorem globalCoverNode00770 : (⟨(-1661 / 1024), (-3321 / 2048), (-37 / 2048), (-9 / 512)⟩ : Rectangle).Covered :=
  globalBox0392 globalRepelling0248

theorem globalCoverNode00771 : (⟨(-1661 / 1024), (-3321 / 2048), (-19 / 1024), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-37 / 2048) globalCoverNode00769 globalCoverNode00770

theorem globalCoverNode00772 : (⟨(-3321 / 2048), (-13283 / 8192), (-19 / 1024), (-151 / 8192)⟩ : Rectangle).Covered :=
  globalBox0393 globalNotCommon01

theorem globalCoverNode00773 : (⟨(-3321 / 2048), (-13283 / 8192), (-151 / 8192), (-75 / 4096)⟩ : Rectangle).Covered :=
  globalBox0394 globalRepelling0249

theorem globalCoverNode00774 : (⟨(-3321 / 2048), (-13283 / 8192), (-19 / 1024), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-151 / 8192) globalCoverNode00772 globalCoverNode00773

theorem globalCoverNode00775 : (⟨(-13283 / 8192), (-26565 / 16384), (-19 / 1024), (-303 / 16384)⟩ : Rectangle).Covered :=
  globalBox0395 globalEscape0119

theorem globalCoverNode00776 : (⟨(-13283 / 8192), (-26565 / 16384), (-303 / 16384), (-151 / 8192)⟩ : Rectangle).Covered :=
  globalBox0396 globalEscape0120

theorem globalCoverNode00777 : (⟨(-13283 / 8192), (-26565 / 16384), (-19 / 1024), (-151 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-303 / 16384) globalCoverNode00775 globalCoverNode00776

theorem globalCoverNode00778 : (⟨(-26565 / 16384), (-6641 / 4096), (-19 / 1024), (-303 / 16384)⟩ : Rectangle).Covered :=
  globalBox0397 globalEscape0121

theorem globalCoverNode00779 : (⟨(-26565 / 16384), (-6641 / 4096), (-303 / 16384), (-151 / 8192)⟩ : Rectangle).Covered :=
  globalBox0398 globalEscape0122

theorem globalCoverNode00780 : (⟨(-26565 / 16384), (-6641 / 4096), (-19 / 1024), (-151 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-303 / 16384) globalCoverNode00778 globalCoverNode00779

theorem globalCoverNode00781 : (⟨(-13283 / 8192), (-6641 / 4096), (-19 / 1024), (-151 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-26565 / 16384) globalCoverNode00777 globalCoverNode00780

theorem globalCoverNode00782 : (⟨(-13283 / 8192), (-6641 / 4096), (-151 / 8192), (-75 / 4096)⟩ : Rectangle).Covered :=
  globalBox0399 globalRepelling0250

theorem globalCoverNode00783 : (⟨(-13283 / 8192), (-6641 / 4096), (-19 / 1024), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-151 / 8192) globalCoverNode00781 globalCoverNode00782

theorem globalCoverNode00784 : (⟨(-3321 / 2048), (-6641 / 4096), (-19 / 1024), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-13283 / 8192) globalCoverNode00774 globalCoverNode00783

theorem globalCoverNode00785 : (⟨(-3321 / 2048), (-6641 / 4096), (-75 / 4096), (-37 / 2048)⟩ : Rectangle).Covered :=
  globalBox0400 globalRepelling0251

theorem globalCoverNode00786 : (⟨(-3321 / 2048), (-6641 / 4096), (-19 / 1024), (-37 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-75 / 4096) globalCoverNode00784 globalCoverNode00785

theorem globalCoverNode00787 : (⟨(-6641 / 4096), (-26563 / 16384), (-19 / 1024), (-303 / 16384)⟩ : Rectangle).Covered :=
  globalBox0401 globalEscape0123

theorem globalCoverNode00788 : (⟨(-6641 / 4096), (-26563 / 16384), (-303 / 16384), (-151 / 8192)⟩ : Rectangle).Covered :=
  globalBox0402 globalEscape0124

theorem globalCoverNode00789 : (⟨(-6641 / 4096), (-26563 / 16384), (-19 / 1024), (-151 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-303 / 16384) globalCoverNode00787 globalCoverNode00788

theorem globalCoverNode00790 : (⟨(-26563 / 16384), (-13281 / 8192), (-19 / 1024), (-303 / 16384)⟩ : Rectangle).Covered :=
  globalBox0403 globalEscape0125

theorem globalCoverNode00791 : (⟨(-26563 / 16384), (-13281 / 8192), (-303 / 16384), (-151 / 8192)⟩ : Rectangle).Covered :=
  globalBox0404 globalEscape0126

theorem globalCoverNode00792 : (⟨(-26563 / 16384), (-13281 / 8192), (-19 / 1024), (-151 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-303 / 16384) globalCoverNode00790 globalCoverNode00791

theorem globalCoverNode00793 : (⟨(-6641 / 4096), (-13281 / 8192), (-19 / 1024), (-151 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-26563 / 16384) globalCoverNode00789 globalCoverNode00792

theorem globalCoverNode00794 : (⟨(-6641 / 4096), (-13281 / 8192), (-151 / 8192), (-75 / 4096)⟩ : Rectangle).Covered :=
  globalBox0405 globalRepelling0252

theorem globalCoverNode00795 : (⟨(-6641 / 4096), (-13281 / 8192), (-19 / 1024), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-151 / 8192) globalCoverNode00793 globalCoverNode00794

theorem globalCoverNode00796 : (⟨(-13281 / 8192), (-26561 / 16384), (-19 / 1024), (-303 / 16384)⟩ : Rectangle).Covered :=
  globalBox0406 globalEscape0127

theorem globalCoverNode00797 : (⟨(-13281 / 8192), (-26561 / 16384), (-303 / 16384), (-151 / 8192)⟩ : Rectangle).Covered :=
  globalBox0407 globalEscape0128

theorem globalCoverNode00798 : (⟨(-13281 / 8192), (-26561 / 16384), (-19 / 1024), (-151 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-303 / 16384) globalCoverNode00796 globalCoverNode00797

theorem globalCoverNode00799 : (⟨(-26561 / 16384), (-415 / 256), (-19 / 1024), (-303 / 16384)⟩ : Rectangle).Covered :=
  globalBox0408 globalEscape0129

theorem globalCoverNode00800 : (⟨(-26561 / 16384), (-415 / 256), (-303 / 16384), (-151 / 8192)⟩ : Rectangle).Covered :=
  globalBox0409 globalEscape0130

theorem globalCoverNode00801 : (⟨(-26561 / 16384), (-415 / 256), (-19 / 1024), (-151 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-303 / 16384) globalCoverNode00799 globalCoverNode00800

theorem globalCoverNode00802 : (⟨(-13281 / 8192), (-415 / 256), (-19 / 1024), (-151 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-26561 / 16384) globalCoverNode00798 globalCoverNode00801

theorem globalCoverNode00803 : (⟨(-13281 / 8192), (-415 / 256), (-151 / 8192), (-75 / 4096)⟩ : Rectangle).Covered :=
  globalBox0410 globalRepelling0253

theorem globalCoverNode00804 : (⟨(-13281 / 8192), (-415 / 256), (-19 / 1024), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-151 / 8192) globalCoverNode00802 globalCoverNode00803

theorem globalCoverNode00805 : (⟨(-6641 / 4096), (-415 / 256), (-19 / 1024), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-13281 / 8192) globalCoverNode00795 globalCoverNode00804

theorem globalCoverNode00806 : (⟨(-6641 / 4096), (-415 / 256), (-75 / 4096), (-37 / 2048)⟩ : Rectangle).Covered :=
  globalBox0411 globalRepelling0254

theorem globalCoverNode00807 : (⟨(-6641 / 4096), (-415 / 256), (-19 / 1024), (-37 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-75 / 4096) globalCoverNode00805 globalCoverNode00806

theorem globalCoverNode00808 : (⟨(-3321 / 2048), (-415 / 256), (-19 / 1024), (-37 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-6641 / 4096) globalCoverNode00786 globalCoverNode00807

theorem globalCoverNode00809 : (⟨(-3321 / 2048), (-415 / 256), (-37 / 2048), (-9 / 512)⟩ : Rectangle).Covered :=
  globalBox0412 globalRepelling0255

theorem globalCoverNode00810 : (⟨(-3321 / 2048), (-415 / 256), (-19 / 1024), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-37 / 2048) globalCoverNode00808 globalCoverNode00809

theorem globalCoverNode00811 : (⟨(-1661 / 1024), (-415 / 256), (-19 / 1024), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3321 / 2048) globalCoverNode00771 globalCoverNode00810

theorem globalCoverNode00812 : (⟨(-1661 / 1024), (-415 / 256), (-5 / 256), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-19 / 1024) globalCoverNode00764 globalCoverNode00811

theorem globalCoverNode00813 : (⟨(-831 / 512), (-415 / 256), (-5 / 256), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1661 / 1024) globalCoverNode00711 globalCoverNode00812

theorem globalCoverNode00814 : (⟨(-831 / 512), (-1661 / 1024), (-9 / 512), (-17 / 1024)⟩ : Rectangle).Covered :=
  globalBox0413 globalRepelling0256

theorem globalCoverNode00815 : (⟨(-831 / 512), (-1661 / 1024), (-17 / 1024), (-1 / 64)⟩ : Rectangle).Covered :=
  globalBox0414 globalRepelling0257

theorem globalCoverNode00816 : (⟨(-831 / 512), (-1661 / 1024), (-9 / 512), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-17 / 1024) globalCoverNode00814 globalCoverNode00815

theorem globalCoverNode00817 : (⟨(-1661 / 1024), (-415 / 256), (-9 / 512), (-17 / 1024)⟩ : Rectangle).Covered :=
  globalBox0415 globalRepelling0258

theorem globalCoverNode00818 : (⟨(-1661 / 1024), (-415 / 256), (-17 / 1024), (-1 / 64)⟩ : Rectangle).Covered :=
  globalBox0416 globalRepelling0259

theorem globalCoverNode00819 : (⟨(-1661 / 1024), (-415 / 256), (-9 / 512), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-17 / 1024) globalCoverNode00817 globalCoverNode00818

theorem globalCoverNode00820 : (⟨(-831 / 512), (-415 / 256), (-9 / 512), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1661 / 1024) globalCoverNode00816 globalCoverNode00819

theorem globalCoverNode00821 : (⟨(-831 / 512), (-415 / 256), (-5 / 256), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-9 / 512) globalCoverNode00813 globalCoverNode00820

theorem globalCoverNode00822 : (⟨(-13 / 8), (-415 / 256), (-5 / 256), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-831 / 512) globalCoverNode00592 globalCoverNode00821

theorem globalCoverNode00823 : (⟨(-13 / 8), (-415 / 256), (-3 / 128), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 256) globalCoverNode00559 globalCoverNode00822

theorem globalCoverNode00824 : (⟨(-415 / 256), (-829 / 512), (-3 / 128), (-11 / 512)⟩ : Rectangle).Covered :=
  globalBox0417 globalRepelling0260

theorem globalCoverNode00825 : (⟨(-415 / 256), (-1659 / 1024), (-11 / 512), (-21 / 1024)⟩ : Rectangle).Covered :=
  globalBox0418 globalRepelling0261

theorem globalCoverNode00826 : (⟨(-415 / 256), (-1659 / 1024), (-21 / 1024), (-5 / 256)⟩ : Rectangle).Covered :=
  globalBox0419 globalRepelling0262

theorem globalCoverNode00827 : (⟨(-415 / 256), (-1659 / 1024), (-11 / 512), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-21 / 1024) globalCoverNode00825 globalCoverNode00826

theorem globalCoverNode00828 : (⟨(-1659 / 1024), (-829 / 512), (-11 / 512), (-21 / 1024)⟩ : Rectangle).Covered :=
  globalBox0420 globalRepelling0263

theorem globalCoverNode00829 : (⟨(-1659 / 1024), (-3317 / 2048), (-21 / 1024), (-41 / 2048)⟩ : Rectangle).Covered :=
  globalBox0421 globalRepelling0264

theorem globalCoverNode00830 : (⟨(-1659 / 1024), (-3317 / 2048), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  globalBox0422 globalRepelling0265

theorem globalCoverNode00831 : (⟨(-1659 / 1024), (-3317 / 2048), (-21 / 1024), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-41 / 2048) globalCoverNode00829 globalCoverNode00830

theorem globalCoverNode00832 : (⟨(-3317 / 2048), (-829 / 512), (-21 / 1024), (-41 / 2048)⟩ : Rectangle).Covered :=
  globalBox0423 globalRepelling0266

theorem globalCoverNode00833 : (⟨(-3317 / 2048), (-829 / 512), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  globalBox0424 globalRepelling0267

theorem globalCoverNode00834 : (⟨(-3317 / 2048), (-829 / 512), (-21 / 1024), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-41 / 2048) globalCoverNode00832 globalCoverNode00833

theorem globalCoverNode00835 : (⟨(-1659 / 1024), (-829 / 512), (-21 / 1024), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3317 / 2048) globalCoverNode00831 globalCoverNode00834

theorem globalCoverNode00836 : (⟨(-1659 / 1024), (-829 / 512), (-11 / 512), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-21 / 1024) globalCoverNode00828 globalCoverNode00835

theorem globalCoverNode00837 : (⟨(-415 / 256), (-829 / 512), (-11 / 512), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1659 / 1024) globalCoverNode00827 globalCoverNode00836

theorem globalCoverNode00838 : (⟨(-415 / 256), (-829 / 512), (-3 / 128), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-11 / 512) globalCoverNode00824 globalCoverNode00837

theorem globalCoverNode00839 : (⟨(-829 / 512), (-207 / 128), (-3 / 128), (-11 / 512)⟩ : Rectangle).Covered :=
  globalBox0425 globalRepelling0268

theorem globalCoverNode00840 : (⟨(-829 / 512), (-1657 / 1024), (-11 / 512), (-21 / 1024)⟩ : Rectangle).Covered :=
  globalBox0426 globalRepelling0269

theorem globalCoverNode00841 : (⟨(-829 / 512), (-3315 / 2048), (-21 / 1024), (-41 / 2048)⟩ : Rectangle).Covered :=
  globalBox0427 globalRepelling0270

theorem globalCoverNode00842 : (⟨(-829 / 512), (-6631 / 4096), (-41 / 2048), (-81 / 4096)⟩ : Rectangle).Covered :=
  globalBox0428 globalEscape0131

theorem globalCoverNode00843 : (⟨(-829 / 512), (-6631 / 4096), (-81 / 4096), (-5 / 256)⟩ : Rectangle).Covered :=
  globalBox0429 globalEscape0132

theorem globalCoverNode00844 : (⟨(-829 / 512), (-6631 / 4096), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-81 / 4096) globalCoverNode00842 globalCoverNode00843

theorem globalCoverNode00845 : (⟨(-6631 / 4096), (-3315 / 2048), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  globalBox0430 globalEscape0133

theorem globalCoverNode00846 : (⟨(-829 / 512), (-3315 / 2048), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-6631 / 4096) globalCoverNode00844 globalCoverNode00845

theorem globalCoverNode00847 : (⟨(-829 / 512), (-3315 / 2048), (-21 / 1024), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-41 / 2048) globalCoverNode00841 globalCoverNode00846

theorem globalCoverNode00848 : (⟨(-3315 / 2048), (-1657 / 1024), (-21 / 1024), (-41 / 2048)⟩ : Rectangle).Covered :=
  globalBox0431 globalRepelling0271

theorem globalCoverNode00849 : (⟨(-3315 / 2048), (-6629 / 4096), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  globalBox0432 globalEscape0134

theorem globalCoverNode00850 : (⟨(-6629 / 4096), (-1657 / 1024), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  globalBox0433 globalEscape0135

theorem globalCoverNode00851 : (⟨(-3315 / 2048), (-1657 / 1024), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-6629 / 4096) globalCoverNode00849 globalCoverNode00850

theorem globalCoverNode00852 : (⟨(-3315 / 2048), (-1657 / 1024), (-21 / 1024), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-41 / 2048) globalCoverNode00848 globalCoverNode00851

theorem globalCoverNode00853 : (⟨(-829 / 512), (-1657 / 1024), (-21 / 1024), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3315 / 2048) globalCoverNode00847 globalCoverNode00852

theorem globalCoverNode00854 : (⟨(-829 / 512), (-1657 / 1024), (-11 / 512), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-21 / 1024) globalCoverNode00840 globalCoverNode00853

theorem globalCoverNode00855 : (⟨(-1657 / 1024), (-3313 / 2048), (-11 / 512), (-43 / 2048)⟩ : Rectangle).Covered :=
  globalBox0434 globalRepelling0272

theorem globalCoverNode00856 : (⟨(-1657 / 1024), (-3313 / 2048), (-43 / 2048), (-21 / 1024)⟩ : Rectangle).Covered :=
  globalBox0435 globalEscape0136

theorem globalCoverNode00857 : (⟨(-1657 / 1024), (-3313 / 2048), (-11 / 512), (-21 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-43 / 2048) globalCoverNode00855 globalCoverNode00856

theorem globalCoverNode00858 : (⟨(-3313 / 2048), (-207 / 128), (-11 / 512), (-43 / 2048)⟩ : Rectangle).Covered :=
  globalBox0436 globalEscape0137

theorem globalCoverNode00859 : (⟨(-3313 / 2048), (-207 / 128), (-43 / 2048), (-21 / 1024)⟩ : Rectangle).Covered :=
  globalBox0437 globalEscape0138

theorem globalCoverNode00860 : (⟨(-3313 / 2048), (-207 / 128), (-11 / 512), (-21 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-43 / 2048) globalCoverNode00858 globalCoverNode00859

theorem globalCoverNode00861 : (⟨(-1657 / 1024), (-207 / 128), (-11 / 512), (-21 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3313 / 2048) globalCoverNode00857 globalCoverNode00860

theorem globalCoverNode00862 : (⟨(-1657 / 1024), (-3313 / 2048), (-21 / 1024), (-41 / 2048)⟩ : Rectangle).Covered :=
  globalBox0438 globalEscape0139

theorem globalCoverNode00863 : (⟨(-1657 / 1024), (-6627 / 4096), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  globalBox0439 globalEscape0140

theorem globalCoverNode00864 : (⟨(-6627 / 4096), (-3313 / 2048), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  globalBox0440 globalEscape0141

theorem globalCoverNode00865 : (⟨(-1657 / 1024), (-3313 / 2048), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-6627 / 4096) globalCoverNode00863 globalCoverNode00864

theorem globalCoverNode00866 : (⟨(-1657 / 1024), (-3313 / 2048), (-21 / 1024), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-41 / 2048) globalCoverNode00862 globalCoverNode00865

theorem globalCoverNode00867 : (⟨(-3313 / 2048), (-207 / 128), (-21 / 1024), (-41 / 2048)⟩ : Rectangle).Covered :=
  globalBox0441 globalEscape0142

theorem globalCoverNode00868 : (⟨(-3313 / 2048), (-207 / 128), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  globalBox0442 globalEscape0143

theorem globalCoverNode00869 : (⟨(-3313 / 2048), (-207 / 128), (-21 / 1024), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-41 / 2048) globalCoverNode00867 globalCoverNode00868

theorem globalCoverNode00870 : (⟨(-1657 / 1024), (-207 / 128), (-21 / 1024), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3313 / 2048) globalCoverNode00866 globalCoverNode00869

theorem globalCoverNode00871 : (⟨(-1657 / 1024), (-207 / 128), (-11 / 512), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-21 / 1024) globalCoverNode00861 globalCoverNode00870

theorem globalCoverNode00872 : (⟨(-829 / 512), (-207 / 128), (-11 / 512), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1657 / 1024) globalCoverNode00854 globalCoverNode00871

theorem globalCoverNode00873 : (⟨(-829 / 512), (-207 / 128), (-3 / 128), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-11 / 512) globalCoverNode00839 globalCoverNode00872

theorem globalCoverNode00874 : (⟨(-415 / 256), (-207 / 128), (-3 / 128), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-829 / 512) globalCoverNode00838 globalCoverNode00873

theorem globalCoverNode00875 : (⟨(-415 / 256), (-3319 / 2048), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  globalBox0443 globalRepelling0273

theorem globalCoverNode00876 : (⟨(-415 / 256), (-6639 / 4096), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  globalBox0444 globalRepelling0274

theorem globalCoverNode00877 : (⟨(-415 / 256), (-26559 / 16384), (-77 / 4096), (-307 / 16384)⟩ : Rectangle).Covered :=
  globalBox0445 globalEscape0144

theorem globalCoverNode00878 : (⟨(-415 / 256), (-26559 / 16384), (-307 / 16384), (-153 / 8192)⟩ : Rectangle).Covered :=
  globalBox0446 globalEscape0145

theorem globalCoverNode00879 : (⟨(-415 / 256), (-26559 / 16384), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-307 / 16384) globalCoverNode00877 globalCoverNode00878

theorem globalCoverNode00880 : (⟨(-26559 / 16384), (-13279 / 8192), (-77 / 4096), (-307 / 16384)⟩ : Rectangle).Covered :=
  globalBox0447 globalEscape0146

theorem globalCoverNode00881 : (⟨(-26559 / 16384), (-13279 / 8192), (-307 / 16384), (-153 / 8192)⟩ : Rectangle).Covered :=
  globalBox0448 globalEscape0147

theorem globalCoverNode00882 : (⟨(-26559 / 16384), (-13279 / 8192), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-307 / 16384) globalCoverNode00880 globalCoverNode00881

theorem globalCoverNode00883 : (⟨(-415 / 256), (-13279 / 8192), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-26559 / 16384) globalCoverNode00879 globalCoverNode00882

theorem globalCoverNode00884 : (⟨(-415 / 256), (-26559 / 16384), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0449 globalEscape0148

theorem globalCoverNode00885 : (⟨(-26559 / 16384), (-13279 / 8192), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0450 globalEscape0149

theorem globalCoverNode00886 : (⟨(-415 / 256), (-13279 / 8192), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-26559 / 16384) globalCoverNode00884 globalCoverNode00885

theorem globalCoverNode00887 : (⟨(-415 / 256), (-13279 / 8192), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-153 / 8192) globalCoverNode00883 globalCoverNode00886

theorem globalCoverNode00888 : (⟨(-13279 / 8192), (-26557 / 16384), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  globalBox0451 globalEscape0150

theorem globalCoverNode00889 : (⟨(-26557 / 16384), (-6639 / 4096), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  globalBox0452 globalEscape0151

theorem globalCoverNode00890 : (⟨(-13279 / 8192), (-6639 / 4096), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-26557 / 16384) globalCoverNode00888 globalCoverNode00889

theorem globalCoverNode00891 : (⟨(-13279 / 8192), (-26557 / 16384), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0453 globalEscape0152

theorem globalCoverNode00892 : (⟨(-26557 / 16384), (-6639 / 4096), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0454 globalEscape0153

theorem globalCoverNode00893 : (⟨(-13279 / 8192), (-6639 / 4096), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-26557 / 16384) globalCoverNode00891 globalCoverNode00892

theorem globalCoverNode00894 : (⟨(-13279 / 8192), (-6639 / 4096), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-153 / 8192) globalCoverNode00890 globalCoverNode00893

theorem globalCoverNode00895 : (⟨(-415 / 256), (-6639 / 4096), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-13279 / 8192) globalCoverNode00887 globalCoverNode00894

theorem globalCoverNode00896 : (⟨(-415 / 256), (-6639 / 4096), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-77 / 4096) globalCoverNode00876 globalCoverNode00895

theorem globalCoverNode00897 : (⟨(-6639 / 4096), (-3319 / 2048), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  globalBox0455 globalRepelling0275

theorem globalCoverNode00898 : (⟨(-6639 / 4096), (-26555 / 16384), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  globalBox0456 globalEscape0154

theorem globalCoverNode00899 : (⟨(-26555 / 16384), (-13277 / 8192), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  globalBox0457 globalEscape0155

theorem globalCoverNode00900 : (⟨(-6639 / 4096), (-13277 / 8192), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-26555 / 16384) globalCoverNode00898 globalCoverNode00899

theorem globalCoverNode00901 : (⟨(-6639 / 4096), (-26555 / 16384), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0458 globalEscape0156

theorem globalCoverNode00902 : (⟨(-26555 / 16384), (-13277 / 8192), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0459 globalEscape0157

theorem globalCoverNode00903 : (⟨(-6639 / 4096), (-13277 / 8192), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-26555 / 16384) globalCoverNode00901 globalCoverNode00902

theorem globalCoverNode00904 : (⟨(-6639 / 4096), (-13277 / 8192), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-153 / 8192) globalCoverNode00900 globalCoverNode00903

theorem globalCoverNode00905 : (⟨(-13277 / 8192), (-26553 / 16384), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  globalBox0460 globalEscape0158

theorem globalCoverNode00906 : (⟨(-26553 / 16384), (-3319 / 2048), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  globalBox0461 globalEscape0159

theorem globalCoverNode00907 : (⟨(-13277 / 8192), (-3319 / 2048), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-26553 / 16384) globalCoverNode00905 globalCoverNode00906

theorem globalCoverNode00908 : (⟨(-13277 / 8192), (-26553 / 16384), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0462 globalEscape0160

theorem globalCoverNode00909 : (⟨(-26553 / 16384), (-3319 / 2048), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0463 globalEscape0161

theorem globalCoverNode00910 : (⟨(-13277 / 8192), (-3319 / 2048), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-26553 / 16384) globalCoverNode00908 globalCoverNode00909

theorem globalCoverNode00911 : (⟨(-13277 / 8192), (-3319 / 2048), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-153 / 8192) globalCoverNode00907 globalCoverNode00910

theorem globalCoverNode00912 : (⟨(-6639 / 4096), (-3319 / 2048), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-13277 / 8192) globalCoverNode00904 globalCoverNode00911

theorem globalCoverNode00913 : (⟨(-6639 / 4096), (-3319 / 2048), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-77 / 4096) globalCoverNode00897 globalCoverNode00912

theorem globalCoverNode00914 : (⟨(-415 / 256), (-3319 / 2048), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-6639 / 4096) globalCoverNode00896 globalCoverNode00913

theorem globalCoverNode00915 : (⟨(-415 / 256), (-3319 / 2048), (-5 / 256), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-39 / 2048) globalCoverNode00875 globalCoverNode00914

theorem globalCoverNode00916 : (⟨(-3319 / 2048), (-6637 / 4096), (-5 / 256), (-79 / 4096)⟩ : Rectangle).Covered :=
  globalBox0464 globalRepelling0276

theorem globalCoverNode00917 : (⟨(-3319 / 2048), (-6637 / 4096), (-79 / 4096), (-39 / 2048)⟩ : Rectangle).Covered :=
  globalBox0465 globalRepelling0277

theorem globalCoverNode00918 : (⟨(-3319 / 2048), (-6637 / 4096), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-79 / 4096) globalCoverNode00916 globalCoverNode00917

theorem globalCoverNode00919 : (⟨(-6637 / 4096), (-1659 / 1024), (-5 / 256), (-79 / 4096)⟩ : Rectangle).Covered :=
  globalBox0466 globalRepelling0278

theorem globalCoverNode00920 : (⟨(-6637 / 4096), (-1659 / 1024), (-79 / 4096), (-39 / 2048)⟩ : Rectangle).Covered :=
  globalBox0467 globalRepelling0279

theorem globalCoverNode00921 : (⟨(-6637 / 4096), (-1659 / 1024), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-79 / 4096) globalCoverNode00919 globalCoverNode00920

theorem globalCoverNode00922 : (⟨(-3319 / 2048), (-1659 / 1024), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-6637 / 4096) globalCoverNode00918 globalCoverNode00921

theorem globalCoverNode00923 : (⟨(-3319 / 2048), (-13275 / 8192), (-39 / 2048), (-155 / 8192)⟩ : Rectangle).Covered :=
  globalBox0468 globalRepelling0280

theorem globalCoverNode00924 : (⟨(-3319 / 2048), (-13275 / 8192), (-155 / 8192), (-77 / 4096)⟩ : Rectangle).Covered :=
  globalBox0469 globalRepelling0281

theorem globalCoverNode00925 : (⟨(-3319 / 2048), (-13275 / 8192), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-155 / 8192) globalCoverNode00923 globalCoverNode00924

theorem globalCoverNode00926 : (⟨(-13275 / 8192), (-6637 / 4096), (-39 / 2048), (-155 / 8192)⟩ : Rectangle).Covered :=
  globalBox0470 globalRepelling0282

theorem globalCoverNode00927 : (⟨(-13275 / 8192), (-6637 / 4096), (-155 / 8192), (-77 / 4096)⟩ : Rectangle).Covered :=
  globalBox0471 globalRepelling0283

theorem globalCoverNode00928 : (⟨(-13275 / 8192), (-6637 / 4096), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-155 / 8192) globalCoverNode00926 globalCoverNode00927

theorem globalCoverNode00929 : (⟨(-3319 / 2048), (-6637 / 4096), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-13275 / 8192) globalCoverNode00925 globalCoverNode00928

theorem globalCoverNode00930 : (⟨(-3319 / 2048), (-26551 / 16384), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  globalBox0472 globalEscape0162

theorem globalCoverNode00931 : (⟨(-26551 / 16384), (-13275 / 8192), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  globalBox0473 globalEscape0163

theorem globalCoverNode00932 : (⟨(-3319 / 2048), (-13275 / 8192), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-26551 / 16384) globalCoverNode00930 globalCoverNode00931

theorem globalCoverNode00933 : (⟨(-3319 / 2048), (-13275 / 8192), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0474 globalEscape0164

theorem globalCoverNode00934 : (⟨(-3319 / 2048), (-13275 / 8192), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-153 / 8192) globalCoverNode00932 globalCoverNode00933

theorem globalCoverNode00935 : (⟨(-13275 / 8192), (-6637 / 4096), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  globalBox0475 globalEscape0165

theorem globalCoverNode00936 : (⟨(-13275 / 8192), (-6637 / 4096), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0476 globalEscape0166

theorem globalCoverNode00937 : (⟨(-13275 / 8192), (-6637 / 4096), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-153 / 8192) globalCoverNode00935 globalCoverNode00936

theorem globalCoverNode00938 : (⟨(-3319 / 2048), (-6637 / 4096), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-13275 / 8192) globalCoverNode00934 globalCoverNode00937

theorem globalCoverNode00939 : (⟨(-3319 / 2048), (-6637 / 4096), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-77 / 4096) globalCoverNode00929 globalCoverNode00938

theorem globalCoverNode00940 : (⟨(-6637 / 4096), (-13273 / 8192), (-39 / 2048), (-155 / 8192)⟩ : Rectangle).Covered :=
  globalBox0477 globalEscape0167

theorem globalCoverNode00941 : (⟨(-6637 / 4096), (-13273 / 8192), (-155 / 8192), (-77 / 4096)⟩ : Rectangle).Covered :=
  globalBox0478 globalEscape0168

theorem globalCoverNode00942 : (⟨(-6637 / 4096), (-13273 / 8192), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-155 / 8192) globalCoverNode00940 globalCoverNode00941

theorem globalCoverNode00943 : (⟨(-13273 / 8192), (-1659 / 1024), (-39 / 2048), (-155 / 8192)⟩ : Rectangle).Covered :=
  globalBox0479 globalEscape0169

theorem globalCoverNode00944 : (⟨(-13273 / 8192), (-1659 / 1024), (-155 / 8192), (-77 / 4096)⟩ : Rectangle).Covered :=
  globalBox0480 globalEscape0170

theorem globalCoverNode00945 : (⟨(-13273 / 8192), (-1659 / 1024), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-155 / 8192) globalCoverNode00943 globalCoverNode00944

theorem globalCoverNode00946 : (⟨(-6637 / 4096), (-1659 / 1024), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-13273 / 8192) globalCoverNode00942 globalCoverNode00945

theorem globalCoverNode00947 : (⟨(-6637 / 4096), (-13273 / 8192), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  globalBox0481 globalEscape0171

theorem globalCoverNode00948 : (⟨(-6637 / 4096), (-13273 / 8192), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0482 globalEscape0172

theorem globalCoverNode00949 : (⟨(-6637 / 4096), (-13273 / 8192), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-153 / 8192) globalCoverNode00947 globalCoverNode00948

theorem globalCoverNode00950 : (⟨(-13273 / 8192), (-1659 / 1024), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  globalBox0483 globalEscape0173

theorem globalCoverNode00951 : (⟨(-13273 / 8192), (-1659 / 1024), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0484 globalEscape0174

theorem globalCoverNode00952 : (⟨(-13273 / 8192), (-1659 / 1024), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-153 / 8192) globalCoverNode00950 globalCoverNode00951

theorem globalCoverNode00953 : (⟨(-6637 / 4096), (-1659 / 1024), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-13273 / 8192) globalCoverNode00949 globalCoverNode00952

theorem globalCoverNode00954 : (⟨(-6637 / 4096), (-1659 / 1024), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-77 / 4096) globalCoverNode00946 globalCoverNode00953

theorem globalCoverNode00955 : (⟨(-3319 / 2048), (-1659 / 1024), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-6637 / 4096) globalCoverNode00939 globalCoverNode00954

theorem globalCoverNode00956 : (⟨(-3319 / 2048), (-1659 / 1024), (-5 / 256), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-39 / 2048) globalCoverNode00922 globalCoverNode00955

theorem globalCoverNode00957 : (⟨(-415 / 256), (-1659 / 1024), (-5 / 256), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3319 / 2048) globalCoverNode00915 globalCoverNode00956

theorem globalCoverNode00958 : (⟨(-415 / 256), (-26559 / 16384), (-19 / 1024), (-151 / 8192)⟩ : Rectangle).Covered :=
  globalBox0485 globalEscape0175

theorem globalCoverNode00959 : (⟨(-26559 / 16384), (-13279 / 8192), (-19 / 1024), (-151 / 8192)⟩ : Rectangle).Covered :=
  globalBox0486 globalEscape0176

theorem globalCoverNode00960 : (⟨(-415 / 256), (-13279 / 8192), (-19 / 1024), (-151 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-26559 / 16384) globalCoverNode00958 globalCoverNode00959

theorem globalCoverNode00961 : (⟨(-415 / 256), (-13279 / 8192), (-151 / 8192), (-75 / 4096)⟩ : Rectangle).Covered :=
  globalBox0487 globalRepelling0284

theorem globalCoverNode00962 : (⟨(-415 / 256), (-13279 / 8192), (-19 / 1024), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-151 / 8192) globalCoverNode00960 globalCoverNode00961

theorem globalCoverNode00963 : (⟨(-13279 / 8192), (-26557 / 16384), (-19 / 1024), (-151 / 8192)⟩ : Rectangle).Covered :=
  globalBox0488 globalEscape0177

theorem globalCoverNode00964 : (⟨(-26557 / 16384), (-6639 / 4096), (-19 / 1024), (-151 / 8192)⟩ : Rectangle).Covered :=
  globalBox0489 globalEscape0178

theorem globalCoverNode00965 : (⟨(-13279 / 8192), (-6639 / 4096), (-19 / 1024), (-151 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-26557 / 16384) globalCoverNode00963 globalCoverNode00964

theorem globalCoverNode00966 : (⟨(-13279 / 8192), (-6639 / 4096), (-151 / 8192), (-75 / 4096)⟩ : Rectangle).Covered :=
  globalBox0490 globalRepelling0285

theorem globalCoverNode00967 : (⟨(-13279 / 8192), (-6639 / 4096), (-19 / 1024), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-151 / 8192) globalCoverNode00965 globalCoverNode00966

theorem globalCoverNode00968 : (⟨(-415 / 256), (-6639 / 4096), (-19 / 1024), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-13279 / 8192) globalCoverNode00962 globalCoverNode00967

theorem globalCoverNode00969 : (⟨(-415 / 256), (-6639 / 4096), (-75 / 4096), (-37 / 2048)⟩ : Rectangle).Covered :=
  globalBox0491 globalRepelling0286

theorem globalCoverNode00970 : (⟨(-415 / 256), (-6639 / 4096), (-19 / 1024), (-37 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-75 / 4096) globalCoverNode00968 globalCoverNode00969

theorem globalCoverNode00971 : (⟨(-6639 / 4096), (-26555 / 16384), (-19 / 1024), (-151 / 8192)⟩ : Rectangle).Covered :=
  globalBox0492 globalEscape0179

theorem globalCoverNode00972 : (⟨(-26555 / 16384), (-13277 / 8192), (-19 / 1024), (-151 / 8192)⟩ : Rectangle).Covered :=
  globalBox0493 globalEscape0180

theorem globalCoverNode00973 : (⟨(-6639 / 4096), (-13277 / 8192), (-19 / 1024), (-151 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-26555 / 16384) globalCoverNode00971 globalCoverNode00972

theorem globalCoverNode00974 : (⟨(-6639 / 4096), (-13277 / 8192), (-151 / 8192), (-75 / 4096)⟩ : Rectangle).Covered :=
  globalBox0494 globalEscape0181

theorem globalCoverNode00975 : (⟨(-6639 / 4096), (-13277 / 8192), (-19 / 1024), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-151 / 8192) globalCoverNode00973 globalCoverNode00974

theorem globalCoverNode00976 : (⟨(-13277 / 8192), (-3319 / 2048), (-19 / 1024), (-151 / 8192)⟩ : Rectangle).Covered :=
  globalBox0495 globalEscape0182

theorem globalCoverNode00977 : (⟨(-13277 / 8192), (-3319 / 2048), (-151 / 8192), (-75 / 4096)⟩ : Rectangle).Covered :=
  globalBox0496 globalEscape0183

theorem globalCoverNode00978 : (⟨(-13277 / 8192), (-3319 / 2048), (-19 / 1024), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-151 / 8192) globalCoverNode00976 globalCoverNode00977

theorem globalCoverNode00979 : (⟨(-6639 / 4096), (-3319 / 2048), (-19 / 1024), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-13277 / 8192) globalCoverNode00975 globalCoverNode00978

theorem globalCoverNode00980 : (⟨(-6639 / 4096), (-3319 / 2048), (-75 / 4096), (-37 / 2048)⟩ : Rectangle).Covered :=
  globalBox0497 globalRepelling0287

theorem globalCoverNode00981 : (⟨(-6639 / 4096), (-3319 / 2048), (-19 / 1024), (-37 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-75 / 4096) globalCoverNode00979 globalCoverNode00980

theorem globalCoverNode00982 : (⟨(-415 / 256), (-3319 / 2048), (-19 / 1024), (-37 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-6639 / 4096) globalCoverNode00970 globalCoverNode00981

theorem globalCoverNode00983 : (⟨(-415 / 256), (-3319 / 2048), (-37 / 2048), (-9 / 512)⟩ : Rectangle).Covered :=
  globalBox0498 globalRepelling0288

theorem globalCoverNode00984 : (⟨(-415 / 256), (-3319 / 2048), (-19 / 1024), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-37 / 2048) globalCoverNode00982 globalCoverNode00983

theorem globalCoverNode00985 : (⟨(-3319 / 2048), (-13275 / 8192), (-19 / 1024), (-151 / 8192)⟩ : Rectangle).Covered :=
  globalBox0499 globalEscape0184

theorem globalCoverNode00986 : (⟨(-3319 / 2048), (-13275 / 8192), (-151 / 8192), (-75 / 4096)⟩ : Rectangle).Covered :=
  globalBox0500 globalEscape0185

theorem globalCoverNode00987 : (⟨(-3319 / 2048), (-13275 / 8192), (-19 / 1024), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-151 / 8192) globalCoverNode00985 globalCoverNode00986

theorem globalCoverNode00988 : (⟨(-13275 / 8192), (-6637 / 4096), (-19 / 1024), (-151 / 8192)⟩ : Rectangle).Covered :=
  globalBox0501 globalEscape0186

theorem globalCoverNode00989 : (⟨(-13275 / 8192), (-6637 / 4096), (-151 / 8192), (-75 / 4096)⟩ : Rectangle).Covered :=
  globalBox0502 globalEscape0187

theorem globalCoverNode00990 : (⟨(-13275 / 8192), (-6637 / 4096), (-19 / 1024), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-151 / 8192) globalCoverNode00988 globalCoverNode00989

theorem globalCoverNode00991 : (⟨(-3319 / 2048), (-6637 / 4096), (-19 / 1024), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-13275 / 8192) globalCoverNode00987 globalCoverNode00990

theorem globalCoverNode00992 : (⟨(-3319 / 2048), (-6637 / 4096), (-75 / 4096), (-37 / 2048)⟩ : Rectangle).Covered :=
  globalBox0503 globalRepelling0289

theorem globalCoverNode00993 : (⟨(-3319 / 2048), (-6637 / 4096), (-19 / 1024), (-37 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-75 / 4096) globalCoverNode00991 globalCoverNode00992

theorem globalCoverNode00994 : (⟨(-6637 / 4096), (-13273 / 8192), (-19 / 1024), (-151 / 8192)⟩ : Rectangle).Covered :=
  globalBox0504 globalEscape0188

theorem globalCoverNode00995 : (⟨(-6637 / 4096), (-13273 / 8192), (-151 / 8192), (-75 / 4096)⟩ : Rectangle).Covered :=
  globalBox0505 globalEscape0189

theorem globalCoverNode00996 : (⟨(-6637 / 4096), (-13273 / 8192), (-19 / 1024), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-151 / 8192) globalCoverNode00994 globalCoverNode00995

theorem globalCoverNode00997 : (⟨(-13273 / 8192), (-1659 / 1024), (-19 / 1024), (-151 / 8192)⟩ : Rectangle).Covered :=
  globalBox0506 globalEscape0190

theorem globalCoverNode00998 : (⟨(-13273 / 8192), (-1659 / 1024), (-151 / 8192), (-75 / 4096)⟩ : Rectangle).Covered :=
  globalBox0507 globalEscape0191

theorem globalCoverNode00999 : (⟨(-13273 / 8192), (-1659 / 1024), (-19 / 1024), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-151 / 8192) globalCoverNode00997 globalCoverNode00998

theorem globalCoverNode01000 : (⟨(-6637 / 4096), (-1659 / 1024), (-19 / 1024), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-13273 / 8192) globalCoverNode00996 globalCoverNode00999

theorem globalCoverNode01001 : (⟨(-6637 / 4096), (-1659 / 1024), (-75 / 4096), (-37 / 2048)⟩ : Rectangle).Covered :=
  globalBox0508 globalRepelling0290

theorem globalCoverNode01002 : (⟨(-6637 / 4096), (-1659 / 1024), (-19 / 1024), (-37 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-75 / 4096) globalCoverNode01000 globalCoverNode01001

theorem globalCoverNode01003 : (⟨(-3319 / 2048), (-1659 / 1024), (-19 / 1024), (-37 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-6637 / 4096) globalCoverNode00993 globalCoverNode01002

theorem globalCoverNode01004 : (⟨(-3319 / 2048), (-1659 / 1024), (-37 / 2048), (-9 / 512)⟩ : Rectangle).Covered :=
  globalBox0509 globalRepelling0291

theorem globalCoverNode01005 : (⟨(-3319 / 2048), (-1659 / 1024), (-19 / 1024), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-37 / 2048) globalCoverNode01003 globalCoverNode01004

theorem globalCoverNode01006 : (⟨(-415 / 256), (-1659 / 1024), (-19 / 1024), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3319 / 2048) globalCoverNode00984 globalCoverNode01005

theorem globalCoverNode01007 : (⟨(-415 / 256), (-1659 / 1024), (-5 / 256), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-19 / 1024) globalCoverNode00957 globalCoverNode01006

theorem globalCoverNode01008 : (⟨(-1659 / 1024), (-6635 / 4096), (-5 / 256), (-79 / 4096)⟩ : Rectangle).Covered :=
  globalBox0510 globalRepelling0292

theorem globalCoverNode01009 : (⟨(-1659 / 1024), (-6635 / 4096), (-79 / 4096), (-39 / 2048)⟩ : Rectangle).Covered :=
  globalBox0511 globalRepelling0293

theorem globalCoverNode01010 : (⟨(-1659 / 1024), (-6635 / 4096), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-79 / 4096) globalCoverNode01008 globalCoverNode01009

theorem globalCoverNode01011 : (⟨(-6635 / 4096), (-3317 / 2048), (-5 / 256), (-79 / 4096)⟩ : Rectangle).Covered :=
  globalBox0512 globalRepelling0294

theorem globalCoverNode01012 : (⟨(-6635 / 4096), (-3317 / 2048), (-79 / 4096), (-39 / 2048)⟩ : Rectangle).Covered :=
  globalBox0513 globalRepelling0295

theorem globalCoverNode01013 : (⟨(-6635 / 4096), (-3317 / 2048), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-79 / 4096) globalCoverNode01011 globalCoverNode01012

theorem globalCoverNode01014 : (⟨(-1659 / 1024), (-3317 / 2048), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-6635 / 4096) globalCoverNode01010 globalCoverNode01013

theorem globalCoverNode01015 : (⟨(-1659 / 1024), (-13271 / 8192), (-39 / 2048), (-155 / 8192)⟩ : Rectangle).Covered :=
  globalBox0514 globalEscape0192

theorem globalCoverNode01016 : (⟨(-1659 / 1024), (-13271 / 8192), (-155 / 8192), (-77 / 4096)⟩ : Rectangle).Covered :=
  globalBox0515 globalEscape0193

theorem globalCoverNode01017 : (⟨(-1659 / 1024), (-13271 / 8192), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-155 / 8192) globalCoverNode01015 globalCoverNode01016

theorem globalCoverNode01018 : (⟨(-13271 / 8192), (-6635 / 4096), (-39 / 2048), (-155 / 8192)⟩ : Rectangle).Covered :=
  globalBox0516 globalEscape0194

theorem globalCoverNode01019 : (⟨(-13271 / 8192), (-6635 / 4096), (-155 / 8192), (-77 / 4096)⟩ : Rectangle).Covered :=
  globalBox0517 globalEscape0195

theorem globalCoverNode01020 : (⟨(-13271 / 8192), (-6635 / 4096), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-155 / 8192) globalCoverNode01018 globalCoverNode01019

theorem globalCoverNode01021 : (⟨(-1659 / 1024), (-6635 / 4096), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-13271 / 8192) globalCoverNode01017 globalCoverNode01020

theorem globalCoverNode01022 : (⟨(-1659 / 1024), (-13271 / 8192), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  globalBox0518 globalEscape0196

theorem globalCoverNode01023 : (⟨(-1659 / 1024), (-13271 / 8192), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0519 globalEscape0197

end Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover
