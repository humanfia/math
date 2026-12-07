import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.RegionCoverGlue014

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode09865 : (⟨(1837 / 2048), (919 / 1024), (3067 / 2048), (767 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3675 / 4096) globalCoverNode09861 globalCoverNode09864

theorem globalCoverNode09866 : (⟨(1837 / 2048), (919 / 1024), (1533 / 1024), (767 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3067 / 2048) globalCoverNode09846 globalCoverNode09865

theorem globalCoverNode09867 : (⟨(459 / 512), (919 / 1024), (1533 / 1024), (767 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1837 / 2048) globalCoverNode09837 globalCoverNode09866

theorem globalCoverNode09868 : (⟨(459 / 512), (919 / 1024), (383 / 256), (767 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1533 / 1024) globalCoverNode09798 globalCoverNode09867

theorem globalCoverNode09869 : (⟨(919 / 1024), (115 / 128), (383 / 256), (1533 / 1024)⟩ : Rectangle).Covered :=
  globalBox4943 globalRepelling2282

theorem globalCoverNode09870 : (⟨(919 / 1024), (115 / 128), (1533 / 1024), (767 / 512)⟩ : Rectangle).Covered :=
  globalBox4944 globalRepelling2283

theorem globalCoverNode09871 : (⟨(919 / 1024), (115 / 128), (383 / 256), (767 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1533 / 1024) globalCoverNode09869 globalCoverNode09870

theorem globalCoverNode09872 : (⟨(459 / 512), (115 / 128), (383 / 256), (767 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (919 / 1024) globalCoverNode09868 globalCoverNode09871

theorem globalCoverNode09873 : (⟨(459 / 512), (3673 / 4096), (767 / 512), (6137 / 4096)⟩ : Rectangle).Covered :=
  globalBox4945 globalRepelling2284

theorem globalCoverNode09874 : (⟨(459 / 512), (3673 / 4096), (6137 / 4096), (3069 / 2048)⟩ : Rectangle).Covered :=
  globalBox4946 globalRepelling2285

theorem globalCoverNode09875 : (⟨(459 / 512), (3673 / 4096), (767 / 512), (3069 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6137 / 4096) globalCoverNode09873 globalCoverNode09874

theorem globalCoverNode09876 : (⟨(3673 / 4096), (7347 / 8192), (767 / 512), (12273 / 8192)⟩ : Rectangle).Covered :=
  globalBox4947 globalEscape2515

theorem globalCoverNode09877 : (⟨(3673 / 4096), (7347 / 8192), (12273 / 8192), (6137 / 4096)⟩ : Rectangle).Covered :=
  globalBox4948 globalEscape2516

theorem globalCoverNode09878 : (⟨(3673 / 4096), (7347 / 8192), (767 / 512), (6137 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (12273 / 8192) globalCoverNode09876 globalCoverNode09877

theorem globalCoverNode09879 : (⟨(7347 / 8192), (1837 / 2048), (767 / 512), (12273 / 8192)⟩ : Rectangle).Covered :=
  globalBox4949 globalEscape2517

theorem globalCoverNode09880 : (⟨(7347 / 8192), (14695 / 16384), (12273 / 8192), (6137 / 4096)⟩ : Rectangle).Covered :=
  globalBox4950 globalEscape2518

theorem globalCoverNode09881 : (⟨(14695 / 16384), (1837 / 2048), (12273 / 8192), (6137 / 4096)⟩ : Rectangle).Covered :=
  globalBox4951 globalEscape2519

theorem globalCoverNode09882 : (⟨(7347 / 8192), (1837 / 2048), (12273 / 8192), (6137 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14695 / 16384) globalCoverNode09880 globalCoverNode09881

theorem globalCoverNode09883 : (⟨(7347 / 8192), (1837 / 2048), (767 / 512), (6137 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (12273 / 8192) globalCoverNode09879 globalCoverNode09882

theorem globalCoverNode09884 : (⟨(3673 / 4096), (1837 / 2048), (767 / 512), (6137 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7347 / 8192) globalCoverNode09878 globalCoverNode09883

theorem globalCoverNode09885 : (⟨(3673 / 4096), (7347 / 8192), (6137 / 4096), (12275 / 8192)⟩ : Rectangle).Covered :=
  globalBox4952 globalEscape2520

theorem globalCoverNode09886 : (⟨(3673 / 4096), (7347 / 8192), (12275 / 8192), (3069 / 2048)⟩ : Rectangle).Covered :=
  globalBox4953 globalRepelling2286

theorem globalCoverNode09887 : (⟨(3673 / 4096), (7347 / 8192), (6137 / 4096), (3069 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (12275 / 8192) globalCoverNode09885 globalCoverNode09886

theorem globalCoverNode09888 : (⟨(7347 / 8192), (14695 / 16384), (6137 / 4096), (12275 / 8192)⟩ : Rectangle).Covered :=
  globalBox4954 globalEscape2521

theorem globalCoverNode09889 : (⟨(14695 / 16384), (1837 / 2048), (6137 / 4096), (12275 / 8192)⟩ : Rectangle).Covered :=
  globalBox4955 globalEscape2522

theorem globalCoverNode09890 : (⟨(7347 / 8192), (1837 / 2048), (6137 / 4096), (12275 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14695 / 16384) globalCoverNode09888 globalCoverNode09889

theorem globalCoverNode09891 : (⟨(7347 / 8192), (1837 / 2048), (12275 / 8192), (3069 / 2048)⟩ : Rectangle).Covered :=
  globalBox4956 globalRepelling2287

theorem globalCoverNode09892 : (⟨(7347 / 8192), (1837 / 2048), (6137 / 4096), (3069 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (12275 / 8192) globalCoverNode09890 globalCoverNode09891

theorem globalCoverNode09893 : (⟨(3673 / 4096), (1837 / 2048), (6137 / 4096), (3069 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7347 / 8192) globalCoverNode09887 globalCoverNode09892

theorem globalCoverNode09894 : (⟨(3673 / 4096), (1837 / 2048), (767 / 512), (3069 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6137 / 4096) globalCoverNode09884 globalCoverNode09893

theorem globalCoverNode09895 : (⟨(459 / 512), (1837 / 2048), (767 / 512), (3069 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3673 / 4096) globalCoverNode09875 globalCoverNode09894

theorem globalCoverNode09896 : (⟨(459 / 512), (3673 / 4096), (3069 / 2048), (6139 / 4096)⟩ : Rectangle).Covered :=
  globalBox4957 globalRepelling2288

theorem globalCoverNode09897 : (⟨(459 / 512), (3673 / 4096), (6139 / 4096), (1535 / 1024)⟩ : Rectangle).Covered :=
  globalBox4958 globalRepelling2289

theorem globalCoverNode09898 : (⟨(459 / 512), (3673 / 4096), (3069 / 2048), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6139 / 4096) globalCoverNode09896 globalCoverNode09897

theorem globalCoverNode09899 : (⟨(3673 / 4096), (1837 / 2048), (3069 / 2048), (6139 / 4096)⟩ : Rectangle).Covered :=
  globalBox4959 globalRepelling2290

theorem globalCoverNode09900 : (⟨(3673 / 4096), (1837 / 2048), (6139 / 4096), (1535 / 1024)⟩ : Rectangle).Covered :=
  globalBox4960 globalRepelling2291

theorem globalCoverNode09901 : (⟨(3673 / 4096), (1837 / 2048), (3069 / 2048), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6139 / 4096) globalCoverNode09899 globalCoverNode09900

theorem globalCoverNode09902 : (⟨(459 / 512), (1837 / 2048), (3069 / 2048), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3673 / 4096) globalCoverNode09898 globalCoverNode09901

theorem globalCoverNode09903 : (⟨(459 / 512), (1837 / 2048), (767 / 512), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3069 / 2048) globalCoverNode09895 globalCoverNode09902

theorem globalCoverNode09904 : (⟨(1837 / 2048), (14697 / 16384), (767 / 512), (12273 / 8192)⟩ : Rectangle).Covered :=
  globalBox4961 globalEscape2523

theorem globalCoverNode09905 : (⟨(14697 / 16384), (7349 / 8192), (767 / 512), (12273 / 8192)⟩ : Rectangle).Covered :=
  globalBox4962 globalEscape2524

theorem globalCoverNode09906 : (⟨(1837 / 2048), (7349 / 8192), (767 / 512), (12273 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14697 / 16384) globalCoverNode09904 globalCoverNode09905

theorem globalCoverNode09907 : (⟨(1837 / 2048), (14697 / 16384), (12273 / 8192), (6137 / 4096)⟩ : Rectangle).Covered :=
  globalBox4963 globalEscape2525

theorem globalCoverNode09908 : (⟨(14697 / 16384), (7349 / 8192), (12273 / 8192), (6137 / 4096)⟩ : Rectangle).Covered :=
  globalBox4964 globalEscape2526

theorem globalCoverNode09909 : (⟨(1837 / 2048), (7349 / 8192), (12273 / 8192), (6137 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14697 / 16384) globalCoverNode09907 globalCoverNode09908

theorem globalCoverNode09910 : (⟨(1837 / 2048), (7349 / 8192), (767 / 512), (6137 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (12273 / 8192) globalCoverNode09906 globalCoverNode09909

theorem globalCoverNode09911 : (⟨(7349 / 8192), (3675 / 4096), (767 / 512), (12273 / 8192)⟩ : Rectangle).Covered :=
  globalBox4965 globalRepelling2292

theorem globalCoverNode09912 : (⟨(7349 / 8192), (3675 / 4096), (12273 / 8192), (6137 / 4096)⟩ : Rectangle).Covered :=
  globalBox4966 globalRepelling2293

theorem globalCoverNode09913 : (⟨(7349 / 8192), (3675 / 4096), (767 / 512), (6137 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (12273 / 8192) globalCoverNode09911 globalCoverNode09912

theorem globalCoverNode09914 : (⟨(1837 / 2048), (3675 / 4096), (767 / 512), (6137 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7349 / 8192) globalCoverNode09910 globalCoverNode09913

theorem globalCoverNode09915 : (⟨(1837 / 2048), (14697 / 16384), (6137 / 4096), (12275 / 8192)⟩ : Rectangle).Covered :=
  globalBox4967 globalEscape2527

theorem globalCoverNode09916 : (⟨(14697 / 16384), (7349 / 8192), (6137 / 4096), (24549 / 16384)⟩ : Rectangle).Covered :=
  globalBox4968 globalEscape2528

theorem globalCoverNode09917 : (⟨(14697 / 16384), (7349 / 8192), (24549 / 16384), (12275 / 8192)⟩ : Rectangle).Covered :=
  globalBox4969 globalEscape2529

theorem globalCoverNode09918 : (⟨(14697 / 16384), (7349 / 8192), (6137 / 4096), (12275 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (24549 / 16384) globalCoverNode09916 globalCoverNode09917

theorem globalCoverNode09919 : (⟨(1837 / 2048), (7349 / 8192), (6137 / 4096), (12275 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14697 / 16384) globalCoverNode09915 globalCoverNode09918

theorem globalCoverNode09920 : (⟨(1837 / 2048), (14697 / 16384), (12275 / 8192), (24551 / 16384)⟩ : Rectangle).Covered :=
  globalBox4970 globalEscape2530

theorem globalCoverNode09921 : (⟨(1837 / 2048), (14697 / 16384), (24551 / 16384), (3069 / 2048)⟩ : Rectangle).Covered :=
  globalBox4971 globalEscape2531

theorem globalCoverNode09922 : (⟨(1837 / 2048), (14697 / 16384), (12275 / 8192), (3069 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (24551 / 16384) globalCoverNode09920 globalCoverNode09921

theorem globalCoverNode09923 : (⟨(14697 / 16384), (7349 / 8192), (12275 / 8192), (24551 / 16384)⟩ : Rectangle).Covered :=
  globalBox4972 globalEscape2532

theorem globalCoverNode09924 : (⟨(14697 / 16384), (7349 / 8192), (24551 / 16384), (3069 / 2048)⟩ : Rectangle).Covered :=
  globalBox4973 globalEscape2533

theorem globalCoverNode09925 : (⟨(14697 / 16384), (7349 / 8192), (12275 / 8192), (3069 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (24551 / 16384) globalCoverNode09923 globalCoverNode09924

theorem globalCoverNode09926 : (⟨(1837 / 2048), (7349 / 8192), (12275 / 8192), (3069 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14697 / 16384) globalCoverNode09922 globalCoverNode09925

theorem globalCoverNode09927 : (⟨(1837 / 2048), (7349 / 8192), (6137 / 4096), (3069 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (12275 / 8192) globalCoverNode09919 globalCoverNode09926

theorem globalCoverNode09928 : (⟨(7349 / 8192), (14699 / 16384), (6137 / 4096), (24549 / 16384)⟩ : Rectangle).Covered :=
  globalBox4974 globalEscape2534

theorem globalCoverNode09929 : (⟨(7349 / 8192), (14699 / 16384), (24549 / 16384), (12275 / 8192)⟩ : Rectangle).Covered :=
  globalBox4975 globalEscape2535

theorem globalCoverNode09930 : (⟨(7349 / 8192), (14699 / 16384), (6137 / 4096), (12275 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (24549 / 16384) globalCoverNode09928 globalCoverNode09929

theorem globalCoverNode09931 : (⟨(14699 / 16384), (3675 / 4096), (6137 / 4096), (24549 / 16384)⟩ : Rectangle).Covered :=
  globalBox4976 globalEscape2536

theorem globalCoverNode09932 : (⟨(14699 / 16384), (3675 / 4096), (24549 / 16384), (12275 / 8192)⟩ : Rectangle).Covered :=
  globalBox4977 globalEscape2537

theorem globalCoverNode09933 : (⟨(14699 / 16384), (3675 / 4096), (6137 / 4096), (12275 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (24549 / 16384) globalCoverNode09931 globalCoverNode09932

theorem globalCoverNode09934 : (⟨(7349 / 8192), (3675 / 4096), (6137 / 4096), (12275 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14699 / 16384) globalCoverNode09930 globalCoverNode09933

theorem globalCoverNode09935 : (⟨(7349 / 8192), (14699 / 16384), (12275 / 8192), (24551 / 16384)⟩ : Rectangle).Covered :=
  globalBox4978 globalEscape2538

theorem globalCoverNode09936 : (⟨(7349 / 8192), (14699 / 16384), (24551 / 16384), (3069 / 2048)⟩ : Rectangle).Covered :=
  globalBox4979 globalEscape2539

theorem globalCoverNode09937 : (⟨(7349 / 8192), (14699 / 16384), (12275 / 8192), (3069 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (24551 / 16384) globalCoverNode09935 globalCoverNode09936

theorem globalCoverNode09938 : (⟨(14699 / 16384), (3675 / 4096), (12275 / 8192), (24551 / 16384)⟩ : Rectangle).Covered :=
  globalBox4980 globalEscape2540

theorem globalCoverNode09939 : (⟨(14699 / 16384), (3675 / 4096), (24551 / 16384), (3069 / 2048)⟩ : Rectangle).Covered :=
  globalBox4981 globalEscape2541

theorem globalCoverNode09940 : (⟨(14699 / 16384), (3675 / 4096), (12275 / 8192), (3069 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (24551 / 16384) globalCoverNode09938 globalCoverNode09939

theorem globalCoverNode09941 : (⟨(7349 / 8192), (3675 / 4096), (12275 / 8192), (3069 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14699 / 16384) globalCoverNode09937 globalCoverNode09940

theorem globalCoverNode09942 : (⟨(7349 / 8192), (3675 / 4096), (6137 / 4096), (3069 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (12275 / 8192) globalCoverNode09934 globalCoverNode09941

theorem globalCoverNode09943 : (⟨(1837 / 2048), (3675 / 4096), (6137 / 4096), (3069 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7349 / 8192) globalCoverNode09927 globalCoverNode09942

theorem globalCoverNode09944 : (⟨(1837 / 2048), (3675 / 4096), (767 / 512), (3069 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6137 / 4096) globalCoverNode09914 globalCoverNode09943

theorem globalCoverNode09945 : (⟨(3675 / 4096), (919 / 1024), (767 / 512), (6137 / 4096)⟩ : Rectangle).Covered :=
  globalBox4982 globalRepelling2294

theorem globalCoverNode09946 : (⟨(3675 / 4096), (919 / 1024), (6137 / 4096), (3069 / 2048)⟩ : Rectangle).Covered :=
  globalBox4983 globalRepelling2295

theorem globalCoverNode09947 : (⟨(3675 / 4096), (919 / 1024), (767 / 512), (3069 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6137 / 4096) globalCoverNode09945 globalCoverNode09946

theorem globalCoverNode09948 : (⟨(1837 / 2048), (919 / 1024), (767 / 512), (3069 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3675 / 4096) globalCoverNode09944 globalCoverNode09947

theorem globalCoverNode09949 : (⟨(1837 / 2048), (14697 / 16384), (3069 / 2048), (24553 / 16384)⟩ : Rectangle).Covered :=
  globalBox4984 globalEscape2542

theorem globalCoverNode09950 : (⟨(1837 / 2048), (14697 / 16384), (24553 / 16384), (12277 / 8192)⟩ : Rectangle).Covered :=
  globalBox4985 globalEscape2543

theorem globalCoverNode09951 : (⟨(1837 / 2048), (14697 / 16384), (3069 / 2048), (12277 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (24553 / 16384) globalCoverNode09949 globalCoverNode09950

theorem globalCoverNode09952 : (⟨(14697 / 16384), (7349 / 8192), (3069 / 2048), (24553 / 16384)⟩ : Rectangle).Covered :=
  globalBox4986 globalEscape2544

theorem globalCoverNode09953 : (⟨(14697 / 16384), (7349 / 8192), (24553 / 16384), (12277 / 8192)⟩ : Rectangle).Covered :=
  globalBox4987 globalEscape2545

theorem globalCoverNode09954 : (⟨(14697 / 16384), (7349 / 8192), (3069 / 2048), (12277 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (24553 / 16384) globalCoverNode09952 globalCoverNode09953

theorem globalCoverNode09955 : (⟨(1837 / 2048), (7349 / 8192), (3069 / 2048), (12277 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14697 / 16384) globalCoverNode09951 globalCoverNode09954

theorem globalCoverNode09956 : (⟨(1837 / 2048), (14697 / 16384), (12277 / 8192), (24555 / 16384)⟩ : Rectangle).Covered :=
  globalBox4988 globalEscape2546

theorem globalCoverNode09957 : (⟨(1837 / 2048), (14697 / 16384), (24555 / 16384), (6139 / 4096)⟩ : Rectangle).Covered :=
  globalBox4989 globalEscape2547

theorem globalCoverNode09958 : (⟨(1837 / 2048), (14697 / 16384), (12277 / 8192), (6139 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (24555 / 16384) globalCoverNode09956 globalCoverNode09957

theorem globalCoverNode09959 : (⟨(14697 / 16384), (7349 / 8192), (12277 / 8192), (24555 / 16384)⟩ : Rectangle).Covered :=
  globalBox4990 globalEscape2548

theorem globalCoverNode09960 : (⟨(14697 / 16384), (7349 / 8192), (24555 / 16384), (6139 / 4096)⟩ : Rectangle).Covered :=
  globalBox4991 globalEscape2549

theorem globalCoverNode09961 : (⟨(14697 / 16384), (7349 / 8192), (12277 / 8192), (6139 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (24555 / 16384) globalCoverNode09959 globalCoverNode09960

theorem globalCoverNode09962 : (⟨(1837 / 2048), (7349 / 8192), (12277 / 8192), (6139 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14697 / 16384) globalCoverNode09958 globalCoverNode09961

theorem globalCoverNode09963 : (⟨(1837 / 2048), (7349 / 8192), (3069 / 2048), (6139 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (12277 / 8192) globalCoverNode09955 globalCoverNode09962

theorem globalCoverNode09964 : (⟨(7349 / 8192), (14699 / 16384), (3069 / 2048), (24553 / 16384)⟩ : Rectangle).Covered :=
  globalBox4992 globalEscape2550

theorem globalCoverNode09965 : (⟨(7349 / 8192), (14699 / 16384), (24553 / 16384), (12277 / 8192)⟩ : Rectangle).Covered :=
  globalBox4993 globalEscape2551

theorem globalCoverNode09966 : (⟨(7349 / 8192), (14699 / 16384), (3069 / 2048), (12277 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (24553 / 16384) globalCoverNode09964 globalCoverNode09965

theorem globalCoverNode09967 : (⟨(14699 / 16384), (3675 / 4096), (3069 / 2048), (24553 / 16384)⟩ : Rectangle).Covered :=
  globalBox4994 globalEscape2552

theorem globalCoverNode09968 : (⟨(14699 / 16384), (3675 / 4096), (24553 / 16384), (12277 / 8192)⟩ : Rectangle).Covered :=
  globalBox4995 globalEscape2553

theorem globalCoverNode09969 : (⟨(14699 / 16384), (3675 / 4096), (3069 / 2048), (12277 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (24553 / 16384) globalCoverNode09967 globalCoverNode09968

theorem globalCoverNode09970 : (⟨(7349 / 8192), (3675 / 4096), (3069 / 2048), (12277 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14699 / 16384) globalCoverNode09966 globalCoverNode09969

theorem globalCoverNode09971 : (⟨(7349 / 8192), (14699 / 16384), (12277 / 8192), (24555 / 16384)⟩ : Rectangle).Covered :=
  globalBox4996 globalEscape2554

theorem globalCoverNode09972 : (⟨(7349 / 8192), (14699 / 16384), (24555 / 16384), (6139 / 4096)⟩ : Rectangle).Covered :=
  globalBox4997 globalEscape2555

theorem globalCoverNode09973 : (⟨(7349 / 8192), (14699 / 16384), (12277 / 8192), (6139 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (24555 / 16384) globalCoverNode09971 globalCoverNode09972

theorem globalCoverNode09974 : (⟨(14699 / 16384), (3675 / 4096), (12277 / 8192), (24555 / 16384)⟩ : Rectangle).Covered :=
  globalBox4998 globalEscape2556

theorem globalCoverNode09975 : (⟨(14699 / 16384), (3675 / 4096), (24555 / 16384), (6139 / 4096)⟩ : Rectangle).Covered :=
  globalBox4999 globalEscape2557

theorem globalCoverNode09976 : (⟨(14699 / 16384), (3675 / 4096), (12277 / 8192), (6139 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (24555 / 16384) globalCoverNode09974 globalCoverNode09975

theorem globalCoverNode09977 : (⟨(7349 / 8192), (3675 / 4096), (12277 / 8192), (6139 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14699 / 16384) globalCoverNode09973 globalCoverNode09976

theorem globalCoverNode09978 : (⟨(7349 / 8192), (3675 / 4096), (3069 / 2048), (6139 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (12277 / 8192) globalCoverNode09970 globalCoverNode09977

theorem globalCoverNode09979 : (⟨(1837 / 2048), (3675 / 4096), (3069 / 2048), (6139 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7349 / 8192) globalCoverNode09963 globalCoverNode09978

theorem globalCoverNode09980 : (⟨(1837 / 2048), (7349 / 8192), (6139 / 4096), (12279 / 8192)⟩ : Rectangle).Covered :=
  globalBox5000 globalRepelling2296

theorem globalCoverNode09981 : (⟨(1837 / 2048), (7349 / 8192), (12279 / 8192), (1535 / 1024)⟩ : Rectangle).Covered :=
  globalBox5001 globalRepelling2297

theorem globalCoverNode09982 : (⟨(1837 / 2048), (7349 / 8192), (6139 / 4096), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (12279 / 8192) globalCoverNode09980 globalCoverNode09981

theorem globalCoverNode09983 : (⟨(7349 / 8192), (14699 / 16384), (6139 / 4096), (24557 / 16384)⟩ : Rectangle).Covered :=
  globalBox5002 globalEscape2558

theorem globalCoverNode09984 : (⟨(7349 / 8192), (14699 / 16384), (24557 / 16384), (12279 / 8192)⟩ : Rectangle).Covered :=
  globalBox5003 globalEscape2559

theorem globalCoverNode09985 : (⟨(7349 / 8192), (14699 / 16384), (6139 / 4096), (12279 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (24557 / 16384) globalCoverNode09983 globalCoverNode09984

theorem globalCoverNode09986 : (⟨(14699 / 16384), (3675 / 4096), (6139 / 4096), (24557 / 16384)⟩ : Rectangle).Covered :=
  globalBox5004 globalEscape2560

theorem globalCoverNode09987 : (⟨(14699 / 16384), (3675 / 4096), (24557 / 16384), (12279 / 8192)⟩ : Rectangle).Covered :=
  globalBox5005 globalEscape2561

theorem globalCoverNode09988 : (⟨(14699 / 16384), (3675 / 4096), (6139 / 4096), (12279 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (24557 / 16384) globalCoverNode09986 globalCoverNode09987

theorem globalCoverNode09989 : (⟨(7349 / 8192), (3675 / 4096), (6139 / 4096), (12279 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14699 / 16384) globalCoverNode09985 globalCoverNode09988

theorem globalCoverNode09990 : (⟨(7349 / 8192), (14699 / 16384), (12279 / 8192), (24559 / 16384)⟩ : Rectangle).Covered :=
  globalBox5006 globalRepelling2298

theorem globalCoverNode09991 : (⟨(7349 / 8192), (14699 / 16384), (24559 / 16384), (1535 / 1024)⟩ : Rectangle).Covered :=
  globalBox5007 globalRepelling2299

theorem globalCoverNode09992 : (⟨(7349 / 8192), (14699 / 16384), (12279 / 8192), (1535 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (24559 / 16384) globalCoverNode09990 globalCoverNode09991

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover
