import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalCoverGlue018

open Submission.Obl.relative_characteristic_wake
open Submission.Obl.localized_attachment_neutral_data

namespace Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode04864 : (⟨(-1 / 8), (-1 / 16), (1 / 2), (9 / 16)⟩ : Rectangle).Covered :=
  globalBox2435 globalRepelling1096

theorem globalCoverNode04865 : (⟨(-1 / 8), (-1 / 16), (9 / 16), (5 / 8)⟩ : Rectangle).Covered :=
  globalBox2436 globalRepelling1097

theorem globalCoverNode04866 : (⟨(-1 / 8), (-1 / 16), (1 / 2), (5 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9 / 16) globalCoverNode04864 globalCoverNode04865

theorem globalCoverNode04867 : (⟨(-1 / 16), 0, (1 / 2), (9 / 16)⟩ : Rectangle).Covered :=
  globalBox2437 globalRepelling1098

theorem globalCoverNode04868 : (⟨(-1 / 16), 0, (9 / 16), (5 / 8)⟩ : Rectangle).Covered :=
  globalBox2438 globalRepelling1099

theorem globalCoverNode04869 : (⟨(-1 / 16), 0, (1 / 2), (5 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9 / 16) globalCoverNode04867 globalCoverNode04868

theorem globalCoverNode04870 : (⟨(-1 / 8), 0, (1 / 2), (5 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1 / 16) globalCoverNode04866 globalCoverNode04869

theorem globalCoverNode04871 : (⟨(-1 / 8), (-1 / 16), (5 / 8), (11 / 16)⟩ : Rectangle).Covered :=
  globalBox2439 globalEscape1273

theorem globalCoverNode04872 : (⟨(-1 / 8), (-1 / 16), (11 / 16), (3 / 4)⟩ : Rectangle).Covered :=
  globalBox2440 globalEscape1274

theorem globalCoverNode04873 : (⟨(-1 / 8), (-1 / 16), (5 / 8), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (11 / 16) globalCoverNode04871 globalCoverNode04872

theorem globalCoverNode04874 : (⟨(-1 / 16), 0, (5 / 8), (11 / 16)⟩ : Rectangle).Covered :=
  globalBox2441 globalRepelling1100

theorem globalCoverNode04875 : (⟨(-1 / 16), 0, (11 / 16), (3 / 4)⟩ : Rectangle).Covered :=
  globalBox2442 globalEscape1275

theorem globalCoverNode04876 : (⟨(-1 / 16), 0, (5 / 8), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (11 / 16) globalCoverNode04874 globalCoverNode04875

theorem globalCoverNode04877 : (⟨(-1 / 8), 0, (5 / 8), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1 / 16) globalCoverNode04873 globalCoverNode04876

theorem globalCoverNode04878 : (⟨(-1 / 8), 0, (1 / 2), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 8) globalCoverNode04870 globalCoverNode04877

theorem globalCoverNode04879 : (⟨(-1 / 4), 0, (1 / 2), (3 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1 / 8) globalCoverNode04863 globalCoverNode04878

theorem globalCoverNode04880 : (⟨(-1 / 4), (-1 / 8), (3 / 4), (7 / 8)⟩ : Rectangle).Covered :=
  globalBox2443 globalEscape1276

theorem globalCoverNode04881 : (⟨(-1 / 4), (-1 / 8), (7 / 8), 1⟩ : Rectangle).Covered :=
  globalBox2444 globalEscape1277

theorem globalCoverNode04882 : (⟨(-1 / 4), (-1 / 8), (3 / 4), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7 / 8) globalCoverNode04880 globalCoverNode04881

theorem globalCoverNode04883 : (⟨(-1 / 8), (-1 / 16), (3 / 4), (7 / 8)⟩ : Rectangle).Covered :=
  globalBox2445 globalEscape1278

theorem globalCoverNode04884 : (⟨(-1 / 16), 0, (3 / 4), (13 / 16)⟩ : Rectangle).Covered :=
  globalBox2446 globalEscape1279

theorem globalCoverNode04885 : (⟨(-1 / 16), 0, (13 / 16), (7 / 8)⟩ : Rectangle).Covered :=
  globalBox2447 globalEscape1280

theorem globalCoverNode04886 : (⟨(-1 / 16), 0, (3 / 4), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13 / 16) globalCoverNode04884 globalCoverNode04885

theorem globalCoverNode04887 : (⟨(-1 / 8), 0, (3 / 4), (7 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1 / 16) globalCoverNode04883 globalCoverNode04886

theorem globalCoverNode04888 : (⟨(-1 / 8), 0, (7 / 8), 1⟩ : Rectangle).Covered :=
  globalBox2448 globalEscape1281

theorem globalCoverNode04889 : (⟨(-1 / 8), 0, (3 / 4), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (7 / 8) globalCoverNode04887 globalCoverNode04888

theorem globalCoverNode04890 : (⟨(-1 / 4), 0, (3 / 4), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1 / 8) globalCoverNode04882 globalCoverNode04889

theorem globalCoverNode04891 : (⟨(-1 / 4), 0, (1 / 2), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 4) globalCoverNode04879 globalCoverNode04890

theorem globalCoverNode04892 : (⟨(-1 / 2), 0, (1 / 2), 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1 / 4) globalCoverNode04858 globalCoverNode04891

theorem globalCoverNode04893 : (⟨(-1 / 2), 0, 0, 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1 / 2) globalCoverNode04847 globalCoverNode04892

theorem globalCoverNode04894 : (⟨-1, 0, 0, 1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1 / 2) globalCoverNode04822 globalCoverNode04893

theorem globalCoverNode04895 : (⟨-1, (-1 / 2), 1, (3 / 2)⟩ : Rectangle).Covered :=
  globalBox2449 globalEscape1282

theorem globalCoverNode04896 : (⟨-1, (-1 / 2), (3 / 2), 2⟩ : Rectangle).Covered :=
  globalBox2450 globalEscape1283

theorem globalCoverNode04897 : (⟨-1, (-1 / 2), 1, 2⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 2) globalCoverNode04895 globalCoverNode04896

theorem globalCoverNode04898 : (⟨(-1 / 2), (-1 / 4), 1, (5 / 4)⟩ : Rectangle).Covered :=
  globalBox2451 globalEscape1284

theorem globalCoverNode04899 : (⟨(-1 / 2), (-1 / 4), (5 / 4), (3 / 2)⟩ : Rectangle).Covered :=
  globalBox2452 globalEscape1285

theorem globalCoverNode04900 : (⟨(-1 / 2), (-1 / 4), 1, (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 4) globalCoverNode04898 globalCoverNode04899

theorem globalCoverNode04901 : (⟨(-1 / 4), 0, 1, (5 / 4)⟩ : Rectangle).Covered :=
  globalBox2453 globalEscape1286

theorem globalCoverNode04902 : (⟨(-1 / 4), 0, (5 / 4), (3 / 2)⟩ : Rectangle).Covered :=
  globalBox2454 globalEscape1287

theorem globalCoverNode04903 : (⟨(-1 / 4), 0, 1, (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 4) globalCoverNode04901 globalCoverNode04902

theorem globalCoverNode04904 : (⟨(-1 / 2), 0, 1, (3 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1 / 4) globalCoverNode04900 globalCoverNode04903

theorem globalCoverNode04905 : (⟨(-1 / 2), 0, (3 / 2), 2⟩ : Rectangle).Covered :=
  globalBox2455 globalEscape1288

theorem globalCoverNode04906 : (⟨(-1 / 2), 0, 1, 2⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3 / 2) globalCoverNode04904 globalCoverNode04905

theorem globalCoverNode04907 : (⟨-1, 0, 1, 2⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1 / 2) globalCoverNode04897 globalCoverNode04906

theorem globalCoverNode04908 : (⟨-1, 0, 0, 2⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true 1 globalCoverNode04894 globalCoverNode04907

theorem globalCoverNode04909 : (⟨-2, 0, 0, 2⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1) globalCoverNode04735 globalCoverNode04908

end Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover
