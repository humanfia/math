import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.RegionCoverGlue006

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode08841 : (⟨(467 / 1024), (1869 / 4096), (4715 / 4096), (1179 / 1024)⟩ : Rectangle).Covered :=
  globalBox4428 globalEscape2186

theorem globalCoverNode08842 : (⟨(467 / 1024), (1869 / 4096), (2357 / 2048), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4715 / 4096) globalCoverNode08840 globalCoverNode08841

theorem globalCoverNode08843 : (⟨(1869 / 4096), (935 / 2048), (2357 / 2048), (1179 / 1024)⟩ : Rectangle).Covered :=
  globalBox4429 globalEscape2187

theorem globalCoverNode08844 : (⟨(467 / 1024), (935 / 2048), (2357 / 2048), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1869 / 4096) globalCoverNode08842 globalCoverNode08843

theorem globalCoverNode08845 : (⟨(467 / 1024), (935 / 2048), (589 / 512), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2357 / 2048) globalCoverNode08839 globalCoverNode08844

theorem globalCoverNode08846 : (⟨(935 / 2048), (117 / 256), (589 / 512), (2357 / 2048)⟩ : Rectangle).Covered :=
  globalBox4430 globalEscape2188

theorem globalCoverNode08847 : (⟨(935 / 2048), (117 / 256), (2357 / 2048), (1179 / 1024)⟩ : Rectangle).Covered :=
  globalBox4431 globalEscape2189

theorem globalCoverNode08848 : (⟨(935 / 2048), (117 / 256), (589 / 512), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2357 / 2048) globalCoverNode08846 globalCoverNode08847

theorem globalCoverNode08849 : (⟨(467 / 1024), (117 / 256), (589 / 512), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (935 / 2048) globalCoverNode08845 globalCoverNode08848

theorem globalCoverNode08850 : (⟨(467 / 1024), (1869 / 4096), (1179 / 1024), (4717 / 4096)⟩ : Rectangle).Covered :=
  globalBox4432 globalEscape2190

theorem globalCoverNode08851 : (⟨(467 / 1024), (1869 / 4096), (4717 / 4096), (2359 / 2048)⟩ : Rectangle).Covered :=
  globalBox4433 globalEscape2191

theorem globalCoverNode08852 : (⟨(467 / 1024), (1869 / 4096), (1179 / 1024), (2359 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4717 / 4096) globalCoverNode08850 globalCoverNode08851

theorem globalCoverNode08853 : (⟨(1869 / 4096), (935 / 2048), (1179 / 1024), (4717 / 4096)⟩ : Rectangle).Covered :=
  globalBox4434 globalEscape2192

theorem globalCoverNode08854 : (⟨(1869 / 4096), (935 / 2048), (4717 / 4096), (2359 / 2048)⟩ : Rectangle).Covered :=
  globalBox4435 globalEscape2193

theorem globalCoverNode08855 : (⟨(1869 / 4096), (935 / 2048), (1179 / 1024), (2359 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4717 / 4096) globalCoverNode08853 globalCoverNode08854

theorem globalCoverNode08856 : (⟨(467 / 1024), (935 / 2048), (1179 / 1024), (2359 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1869 / 4096) globalCoverNode08852 globalCoverNode08855

theorem globalCoverNode08857 : (⟨(467 / 1024), (935 / 2048), (2359 / 2048), (295 / 256)⟩ : Rectangle).Covered :=
  globalBox4436 globalRepelling2096

theorem globalCoverNode08858 : (⟨(467 / 1024), (935 / 2048), (1179 / 1024), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2359 / 2048) globalCoverNode08856 globalCoverNode08857

theorem globalCoverNode08859 : (⟨(935 / 2048), (1871 / 4096), (1179 / 1024), (2359 / 2048)⟩ : Rectangle).Covered :=
  globalBox4437 globalEscape2194

theorem globalCoverNode08860 : (⟨(1871 / 4096), (117 / 256), (1179 / 1024), (2359 / 2048)⟩ : Rectangle).Covered :=
  globalBox4438 globalEscape2195

theorem globalCoverNode08861 : (⟨(935 / 2048), (117 / 256), (1179 / 1024), (2359 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1871 / 4096) globalCoverNode08859 globalCoverNode08860

theorem globalCoverNode08862 : (⟨(935 / 2048), (117 / 256), (2359 / 2048), (295 / 256)⟩ : Rectangle).Covered :=
  globalBox4439 globalRepelling2097

theorem globalCoverNode08863 : (⟨(935 / 2048), (117 / 256), (1179 / 1024), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2359 / 2048) globalCoverNode08861 globalCoverNode08862

theorem globalCoverNode08864 : (⟨(467 / 1024), (117 / 256), (1179 / 1024), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (935 / 2048) globalCoverNode08858 globalCoverNode08863

theorem globalCoverNode08865 : (⟨(467 / 1024), (117 / 256), (589 / 512), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1179 / 1024) globalCoverNode08849 globalCoverNode08864

theorem globalCoverNode08866 : (⟨(233 / 512), (117 / 256), (589 / 512), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (467 / 1024) globalCoverNode08834 globalCoverNode08865

theorem globalCoverNode08867 : (⟨(233 / 512), (117 / 256), (147 / 128), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (589 / 512) globalCoverNode08795 globalCoverNode08866

theorem globalCoverNode08868 : (⟨(29 / 64), (117 / 256), (147 / 128), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (233 / 512) globalCoverNode08764 globalCoverNode08867

theorem globalCoverNode08869 : (⟨(29 / 64), (465 / 1024), (295 / 256), (1181 / 1024)⟩ : Rectangle).Covered :=
  globalBox4440 globalRepelling2098

theorem globalCoverNode08870 : (⟨(29 / 64), (465 / 1024), (1181 / 1024), (591 / 512)⟩ : Rectangle).Covered :=
  globalBox4441 globalRepelling2099

theorem globalCoverNode08871 : (⟨(29 / 64), (465 / 1024), (295 / 256), (591 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1181 / 1024) globalCoverNode08869 globalCoverNode08870

theorem globalCoverNode08872 : (⟨(465 / 1024), (233 / 512), (295 / 256), (1181 / 1024)⟩ : Rectangle).Covered :=
  globalBox4442 globalRepelling2100

theorem globalCoverNode08873 : (⟨(465 / 1024), (233 / 512), (1181 / 1024), (591 / 512)⟩ : Rectangle).Covered :=
  globalBox4443 globalRepelling2101

theorem globalCoverNode08874 : (⟨(465 / 1024), (233 / 512), (295 / 256), (591 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1181 / 1024) globalCoverNode08872 globalCoverNode08873

theorem globalCoverNode08875 : (⟨(29 / 64), (233 / 512), (295 / 256), (591 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (465 / 1024) globalCoverNode08871 globalCoverNode08874

theorem globalCoverNode08876 : (⟨(29 / 64), (233 / 512), (591 / 512), (37 / 32)⟩ : Rectangle).Covered :=
  globalBox4444 globalRepelling2102

theorem globalCoverNode08877 : (⟨(29 / 64), (233 / 512), (295 / 256), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (591 / 512) globalCoverNode08875 globalCoverNode08876

theorem globalCoverNode08878 : (⟨(233 / 512), (467 / 1024), (295 / 256), (1181 / 1024)⟩ : Rectangle).Covered :=
  globalBox4445 globalRepelling2103

theorem globalCoverNode08879 : (⟨(233 / 512), (467 / 1024), (1181 / 1024), (591 / 512)⟩ : Rectangle).Covered :=
  globalBox4446 globalRepelling2104

theorem globalCoverNode08880 : (⟨(233 / 512), (467 / 1024), (295 / 256), (591 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1181 / 1024) globalCoverNode08878 globalCoverNode08879

theorem globalCoverNode08881 : (⟨(467 / 1024), (117 / 256), (295 / 256), (1181 / 1024)⟩ : Rectangle).Covered :=
  globalBox4447 globalRepelling2105

theorem globalCoverNode08882 : (⟨(467 / 1024), (117 / 256), (1181 / 1024), (591 / 512)⟩ : Rectangle).Covered :=
  globalBox4448 globalRepelling2106

theorem globalCoverNode08883 : (⟨(467 / 1024), (117 / 256), (295 / 256), (591 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1181 / 1024) globalCoverNode08881 globalCoverNode08882

theorem globalCoverNode08884 : (⟨(233 / 512), (117 / 256), (295 / 256), (591 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (467 / 1024) globalCoverNode08880 globalCoverNode08883

theorem globalCoverNode08885 : (⟨(233 / 512), (117 / 256), (591 / 512), (37 / 32)⟩ : Rectangle).Covered :=
  globalBox4449 globalRepelling2107

theorem globalCoverNode08886 : (⟨(233 / 512), (117 / 256), (295 / 256), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (591 / 512) globalCoverNode08884 globalCoverNode08885

theorem globalCoverNode08887 : (⟨(29 / 64), (117 / 256), (295 / 256), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (233 / 512) globalCoverNode08877 globalCoverNode08886

theorem globalCoverNode08888 : (⟨(29 / 64), (117 / 256), (147 / 128), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (295 / 256) globalCoverNode08868 globalCoverNode08887

theorem globalCoverNode08889 : (⟨(117 / 256), (469 / 1024), (147 / 128), (1177 / 1024)⟩ : Rectangle).Covered :=
  globalBox4450 globalRepelling2108

theorem globalCoverNode08890 : (⟨(117 / 256), (469 / 1024), (1177 / 1024), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4451 globalRepelling2109

theorem globalCoverNode08891 : (⟨(117 / 256), (469 / 1024), (147 / 128), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1177 / 1024) globalCoverNode08889 globalCoverNode08890

theorem globalCoverNode08892 : (⟨(469 / 1024), (235 / 512), (147 / 128), (1177 / 1024)⟩ : Rectangle).Covered :=
  globalBox4452 globalEscape2196

theorem globalCoverNode08893 : (⟨(469 / 1024), (235 / 512), (1177 / 1024), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4453 globalEscape2197

theorem globalCoverNode08894 : (⟨(469 / 1024), (235 / 512), (147 / 128), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1177 / 1024) globalCoverNode08892 globalCoverNode08893

theorem globalCoverNode08895 : (⟨(117 / 256), (235 / 512), (147 / 128), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (469 / 1024) globalCoverNode08891 globalCoverNode08894

theorem globalCoverNode08896 : (⟨(117 / 256), (937 / 2048), (589 / 512), (2357 / 2048)⟩ : Rectangle).Covered :=
  globalBox4454 globalEscape2198

theorem globalCoverNode08897 : (⟨(117 / 256), (937 / 2048), (2357 / 2048), (1179 / 1024)⟩ : Rectangle).Covered :=
  globalBox4455 globalEscape2199

theorem globalCoverNode08898 : (⟨(117 / 256), (937 / 2048), (589 / 512), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2357 / 2048) globalCoverNode08896 globalCoverNode08897

theorem globalCoverNode08899 : (⟨(937 / 2048), (469 / 1024), (589 / 512), (2357 / 2048)⟩ : Rectangle).Covered :=
  globalBox4456 globalEscape2200

theorem globalCoverNode08900 : (⟨(937 / 2048), (469 / 1024), (2357 / 2048), (1179 / 1024)⟩ : Rectangle).Covered :=
  globalBox4457 globalEscape2201

theorem globalCoverNode08901 : (⟨(937 / 2048), (469 / 1024), (589 / 512), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2357 / 2048) globalCoverNode08899 globalCoverNode08900

theorem globalCoverNode08902 : (⟨(117 / 256), (469 / 1024), (589 / 512), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (937 / 2048) globalCoverNode08898 globalCoverNode08901

theorem globalCoverNode08903 : (⟨(117 / 256), (937 / 2048), (1179 / 1024), (2359 / 2048)⟩ : Rectangle).Covered :=
  globalBox4458 globalEscape2202

theorem globalCoverNode08904 : (⟨(117 / 256), (937 / 2048), (2359 / 2048), (295 / 256)⟩ : Rectangle).Covered :=
  globalBox4459 globalEscape2203

theorem globalCoverNode08905 : (⟨(117 / 256), (937 / 2048), (1179 / 1024), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2359 / 2048) globalCoverNode08903 globalCoverNode08904

theorem globalCoverNode08906 : (⟨(937 / 2048), (469 / 1024), (1179 / 1024), (2359 / 2048)⟩ : Rectangle).Covered :=
  globalBox4460 globalEscape2204

theorem globalCoverNode08907 : (⟨(937 / 2048), (469 / 1024), (2359 / 2048), (295 / 256)⟩ : Rectangle).Covered :=
  globalBox4461 globalEscape2205

theorem globalCoverNode08908 : (⟨(937 / 2048), (469 / 1024), (1179 / 1024), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2359 / 2048) globalCoverNode08906 globalCoverNode08907

theorem globalCoverNode08909 : (⟨(117 / 256), (469 / 1024), (1179 / 1024), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (937 / 2048) globalCoverNode08905 globalCoverNode08908

theorem globalCoverNode08910 : (⟨(117 / 256), (469 / 1024), (589 / 512), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1179 / 1024) globalCoverNode08902 globalCoverNode08909

theorem globalCoverNode08911 : (⟨(469 / 1024), (939 / 2048), (589 / 512), (1179 / 1024)⟩ : Rectangle).Covered :=
  globalBox4462 globalEscape2206

theorem globalCoverNode08912 : (⟨(939 / 2048), (235 / 512), (589 / 512), (1179 / 1024)⟩ : Rectangle).Covered :=
  globalBox4463 globalEscape2207

theorem globalCoverNode08913 : (⟨(469 / 1024), (235 / 512), (589 / 512), (1179 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (939 / 2048) globalCoverNode08911 globalCoverNode08912

theorem globalCoverNode08914 : (⟨(469 / 1024), (939 / 2048), (1179 / 1024), (2359 / 2048)⟩ : Rectangle).Covered :=
  globalBox4464 globalEscape2208

theorem globalCoverNode08915 : (⟨(469 / 1024), (939 / 2048), (2359 / 2048), (295 / 256)⟩ : Rectangle).Covered :=
  globalBox4465 globalEscape2209

theorem globalCoverNode08916 : (⟨(469 / 1024), (939 / 2048), (1179 / 1024), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2359 / 2048) globalCoverNode08914 globalCoverNode08915

theorem globalCoverNode08917 : (⟨(939 / 2048), (235 / 512), (1179 / 1024), (295 / 256)⟩ : Rectangle).Covered :=
  globalBox4466 globalEscape2210

theorem globalCoverNode08918 : (⟨(469 / 1024), (235 / 512), (1179 / 1024), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (939 / 2048) globalCoverNode08916 globalCoverNode08917

theorem globalCoverNode08919 : (⟨(469 / 1024), (235 / 512), (589 / 512), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1179 / 1024) globalCoverNode08913 globalCoverNode08918

theorem globalCoverNode08920 : (⟨(117 / 256), (235 / 512), (589 / 512), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (469 / 1024) globalCoverNode08910 globalCoverNode08919

theorem globalCoverNode08921 : (⟨(117 / 256), (235 / 512), (147 / 128), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (589 / 512) globalCoverNode08895 globalCoverNode08920

theorem globalCoverNode08922 : (⟨(235 / 512), (59 / 128), (147 / 128), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4467 globalRepelling2110

theorem globalCoverNode08923 : (⟨(235 / 512), (471 / 1024), (589 / 512), (1179 / 1024)⟩ : Rectangle).Covered :=
  globalBox4468 globalEscape2211

theorem globalCoverNode08924 : (⟨(235 / 512), (471 / 1024), (1179 / 1024), (295 / 256)⟩ : Rectangle).Covered :=
  globalBox4469 globalEscape2212

theorem globalCoverNode08925 : (⟨(235 / 512), (471 / 1024), (589 / 512), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1179 / 1024) globalCoverNode08923 globalCoverNode08924

theorem globalCoverNode08926 : (⟨(471 / 1024), (59 / 128), (589 / 512), (1179 / 1024)⟩ : Rectangle).Covered :=
  globalBox4470 globalEscape2213

theorem globalCoverNode08927 : (⟨(471 / 1024), (59 / 128), (1179 / 1024), (295 / 256)⟩ : Rectangle).Covered :=
  globalBox4471 globalEscape2214

theorem globalCoverNode08928 : (⟨(471 / 1024), (59 / 128), (589 / 512), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1179 / 1024) globalCoverNode08926 globalCoverNode08927

theorem globalCoverNode08929 : (⟨(235 / 512), (59 / 128), (589 / 512), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (471 / 1024) globalCoverNode08925 globalCoverNode08928

theorem globalCoverNode08930 : (⟨(235 / 512), (59 / 128), (147 / 128), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (589 / 512) globalCoverNode08922 globalCoverNode08929

theorem globalCoverNode08931 : (⟨(117 / 256), (59 / 128), (147 / 128), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (235 / 512) globalCoverNode08921 globalCoverNode08930

theorem globalCoverNode08932 : (⟨(117 / 256), (937 / 2048), (295 / 256), (2361 / 2048)⟩ : Rectangle).Covered :=
  globalBox4472 globalRepelling2111

theorem globalCoverNode08933 : (⟨(117 / 256), (937 / 2048), (2361 / 2048), (1181 / 1024)⟩ : Rectangle).Covered :=
  globalBox4473 globalRepelling2112

theorem globalCoverNode08934 : (⟨(117 / 256), (937 / 2048), (295 / 256), (1181 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2361 / 2048) globalCoverNode08932 globalCoverNode08933

theorem globalCoverNode08935 : (⟨(937 / 2048), (469 / 1024), (295 / 256), (2361 / 2048)⟩ : Rectangle).Covered :=
  globalBox4474 globalEscape2215

theorem globalCoverNode08936 : (⟨(937 / 2048), (469 / 1024), (2361 / 2048), (1181 / 1024)⟩ : Rectangle).Covered :=
  globalBox4475 globalEscape2216

theorem globalCoverNode08937 : (⟨(937 / 2048), (469 / 1024), (295 / 256), (1181 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2361 / 2048) globalCoverNode08935 globalCoverNode08936

theorem globalCoverNode08938 : (⟨(117 / 256), (469 / 1024), (295 / 256), (1181 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (937 / 2048) globalCoverNode08934 globalCoverNode08937

theorem globalCoverNode08939 : (⟨(117 / 256), (469 / 1024), (1181 / 1024), (591 / 512)⟩ : Rectangle).Covered :=
  globalBox4476 globalRepelling2113

theorem globalCoverNode08940 : (⟨(117 / 256), (469 / 1024), (295 / 256), (591 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1181 / 1024) globalCoverNode08938 globalCoverNode08939

theorem globalCoverNode08941 : (⟨(469 / 1024), (939 / 2048), (295 / 256), (2361 / 2048)⟩ : Rectangle).Covered :=
  globalBox4477 globalEscape2217

theorem globalCoverNode08942 : (⟨(469 / 1024), (939 / 2048), (2361 / 2048), (1181 / 1024)⟩ : Rectangle).Covered :=
  globalBox4478 globalEscape2218

theorem globalCoverNode08943 : (⟨(469 / 1024), (939 / 2048), (295 / 256), (1181 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2361 / 2048) globalCoverNode08941 globalCoverNode08942

theorem globalCoverNode08944 : (⟨(939 / 2048), (235 / 512), (295 / 256), (1181 / 1024)⟩ : Rectangle).Covered :=
  globalBox4479 globalEscape2219

theorem globalCoverNode08945 : (⟨(469 / 1024), (235 / 512), (295 / 256), (1181 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (939 / 2048) globalCoverNode08943 globalCoverNode08944

theorem globalCoverNode08946 : (⟨(469 / 1024), (939 / 2048), (1181 / 1024), (2363 / 2048)⟩ : Rectangle).Covered :=
  globalBox4480 globalEscape2220

theorem globalCoverNode08947 : (⟨(469 / 1024), (939 / 2048), (2363 / 2048), (591 / 512)⟩ : Rectangle).Covered :=
  globalBox4481 globalEscape2221

theorem globalCoverNode08948 : (⟨(469 / 1024), (939 / 2048), (1181 / 1024), (591 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2363 / 2048) globalCoverNode08946 globalCoverNode08947

theorem globalCoverNode08949 : (⟨(939 / 2048), (235 / 512), (1181 / 1024), (2363 / 2048)⟩ : Rectangle).Covered :=
  globalBox4482 globalEscape2222

theorem globalCoverNode08950 : (⟨(939 / 2048), (235 / 512), (2363 / 2048), (591 / 512)⟩ : Rectangle).Covered :=
  globalBox4483 globalEscape2223

theorem globalCoverNode08951 : (⟨(939 / 2048), (235 / 512), (1181 / 1024), (591 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2363 / 2048) globalCoverNode08949 globalCoverNode08950

theorem globalCoverNode08952 : (⟨(469 / 1024), (235 / 512), (1181 / 1024), (591 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (939 / 2048) globalCoverNode08948 globalCoverNode08951

theorem globalCoverNode08953 : (⟨(469 / 1024), (235 / 512), (295 / 256), (591 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1181 / 1024) globalCoverNode08945 globalCoverNode08952

theorem globalCoverNode08954 : (⟨(117 / 256), (235 / 512), (295 / 256), (591 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (469 / 1024) globalCoverNode08940 globalCoverNode08953

theorem globalCoverNode08955 : (⟨(117 / 256), (235 / 512), (591 / 512), (37 / 32)⟩ : Rectangle).Covered :=
  globalBox4484 globalRepelling2114

theorem globalCoverNode08956 : (⟨(117 / 256), (235 / 512), (295 / 256), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (591 / 512) globalCoverNode08954 globalCoverNode08955

theorem globalCoverNode08957 : (⟨(235 / 512), (471 / 1024), (295 / 256), (1181 / 1024)⟩ : Rectangle).Covered :=
  globalBox4485 globalEscape2224

theorem globalCoverNode08958 : (⟨(235 / 512), (941 / 2048), (1181 / 1024), (591 / 512)⟩ : Rectangle).Covered :=
  globalBox4486 globalEscape2225

theorem globalCoverNode08959 : (⟨(941 / 2048), (471 / 1024), (1181 / 1024), (591 / 512)⟩ : Rectangle).Covered :=
  globalBox4487 globalEscape2226

theorem globalCoverNode08960 : (⟨(235 / 512), (471 / 1024), (1181 / 1024), (591 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (941 / 2048) globalCoverNode08958 globalCoverNode08959

theorem globalCoverNode08961 : (⟨(235 / 512), (471 / 1024), (295 / 256), (591 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1181 / 1024) globalCoverNode08957 globalCoverNode08960

theorem globalCoverNode08962 : (⟨(471 / 1024), (59 / 128), (295 / 256), (1181 / 1024)⟩ : Rectangle).Covered :=
  globalBox4488 globalEscape2227

theorem globalCoverNode08963 : (⟨(471 / 1024), (59 / 128), (1181 / 1024), (591 / 512)⟩ : Rectangle).Covered :=
  globalBox4489 globalEscape2228

theorem globalCoverNode08964 : (⟨(471 / 1024), (59 / 128), (295 / 256), (591 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1181 / 1024) globalCoverNode08962 globalCoverNode08963

theorem globalCoverNode08965 : (⟨(235 / 512), (59 / 128), (295 / 256), (591 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (471 / 1024) globalCoverNode08961 globalCoverNode08964

theorem globalCoverNode08966 : (⟨(235 / 512), (471 / 1024), (591 / 512), (1183 / 1024)⟩ : Rectangle).Covered :=
  globalBox4490 globalRepelling2115

theorem globalCoverNode08967 : (⟨(235 / 512), (471 / 1024), (1183 / 1024), (37 / 32)⟩ : Rectangle).Covered :=
  globalBox4491 globalRepelling2116

theorem globalCoverNode08968 : (⟨(235 / 512), (471 / 1024), (591 / 512), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1183 / 1024) globalCoverNode08966 globalCoverNode08967

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover
