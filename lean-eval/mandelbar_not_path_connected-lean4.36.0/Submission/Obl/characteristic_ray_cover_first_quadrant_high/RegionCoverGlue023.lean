import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.RegionCoverGlue022

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode10889 : (⟨(7701 / 8192), (3851 / 4096), (6675 / 4096), (1669 / 1024)⟩ : Rectangle).Covered :=
  globalBox5452 globalEscape2789

theorem globalCoverNode10890 : (⟨(1925 / 2048), (3851 / 4096), (6675 / 4096), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7701 / 8192) globalCoverNode10888 globalCoverNode10889

theorem globalCoverNode10891 : (⟨(1925 / 2048), (3851 / 4096), (3337 / 2048), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6675 / 4096) globalCoverNode10887 globalCoverNode10890

theorem globalCoverNode10892 : (⟨(3851 / 4096), (963 / 1024), (3337 / 2048), (6675 / 4096)⟩ : Rectangle).Covered :=
  globalBox5453 globalRepelling2509

theorem globalCoverNode10893 : (⟨(3851 / 4096), (7703 / 8192), (6675 / 4096), (13351 / 8192)⟩ : Rectangle).Covered :=
  globalBox5454 globalEscape2790

theorem globalCoverNode10894 : (⟨(3851 / 4096), (7703 / 8192), (13351 / 8192), (1669 / 1024)⟩ : Rectangle).Covered :=
  globalBox5455 globalEscape2791

theorem globalCoverNode10895 : (⟨(3851 / 4096), (7703 / 8192), (6675 / 4096), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13351 / 8192) globalCoverNode10893 globalCoverNode10894

theorem globalCoverNode10896 : (⟨(7703 / 8192), (963 / 1024), (6675 / 4096), (13351 / 8192)⟩ : Rectangle).Covered :=
  globalBox5456 globalRepelling2510

theorem globalCoverNode10897 : (⟨(7703 / 8192), (963 / 1024), (13351 / 8192), (1669 / 1024)⟩ : Rectangle).Covered :=
  globalBox5457 globalEscape2792

theorem globalCoverNode10898 : (⟨(7703 / 8192), (963 / 1024), (6675 / 4096), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13351 / 8192) globalCoverNode10896 globalCoverNode10897

theorem globalCoverNode10899 : (⟨(3851 / 4096), (963 / 1024), (6675 / 4096), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7703 / 8192) globalCoverNode10895 globalCoverNode10898

theorem globalCoverNode10900 : (⟨(3851 / 4096), (963 / 1024), (3337 / 2048), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6675 / 4096) globalCoverNode10892 globalCoverNode10899

theorem globalCoverNode10901 : (⟨(1925 / 2048), (963 / 1024), (3337 / 2048), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3851 / 4096) globalCoverNode10891 globalCoverNode10900

theorem globalCoverNode10902 : (⟨(1925 / 2048), (963 / 1024), (417 / 256), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3337 / 2048) globalCoverNode10886 globalCoverNode10901

theorem globalCoverNode10903 : (⟨(481 / 512), (963 / 1024), (417 / 256), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1925 / 2048) globalCoverNode10885 globalCoverNode10902

theorem globalCoverNode10904 : (⟨(481 / 512), (3849 / 4096), (1669 / 1024), (6677 / 4096)⟩ : Rectangle).Covered :=
  globalBox5458 globalEscape2793

theorem globalCoverNode10905 : (⟨(481 / 512), (3849 / 4096), (6677 / 4096), (3339 / 2048)⟩ : Rectangle).Covered :=
  globalBox5459 globalEscape2794

theorem globalCoverNode10906 : (⟨(481 / 512), (3849 / 4096), (1669 / 1024), (3339 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6677 / 4096) globalCoverNode10904 globalCoverNode10905

theorem globalCoverNode10907 : (⟨(3849 / 4096), (1925 / 2048), (1669 / 1024), (6677 / 4096)⟩ : Rectangle).Covered :=
  globalBox5460 globalEscape2795

theorem globalCoverNode10908 : (⟨(3849 / 4096), (1925 / 2048), (6677 / 4096), (3339 / 2048)⟩ : Rectangle).Covered :=
  globalBox5461 globalEscape2796

theorem globalCoverNode10909 : (⟨(3849 / 4096), (1925 / 2048), (1669 / 1024), (3339 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6677 / 4096) globalCoverNode10907 globalCoverNode10908

theorem globalCoverNode10910 : (⟨(481 / 512), (1925 / 2048), (1669 / 1024), (3339 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3849 / 4096) globalCoverNode10906 globalCoverNode10909

theorem globalCoverNode10911 : (⟨(481 / 512), (3849 / 4096), (3339 / 2048), (6679 / 4096)⟩ : Rectangle).Covered :=
  globalBox5462 globalEscape2797

theorem globalCoverNode10912 : (⟨(481 / 512), (3849 / 4096), (6679 / 4096), (835 / 512)⟩ : Rectangle).Covered :=
  globalBox5463 globalEscape2798

theorem globalCoverNode10913 : (⟨(481 / 512), (3849 / 4096), (3339 / 2048), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6679 / 4096) globalCoverNode10911 globalCoverNode10912

theorem globalCoverNode10914 : (⟨(3849 / 4096), (1925 / 2048), (3339 / 2048), (6679 / 4096)⟩ : Rectangle).Covered :=
  globalBox5464 globalEscape2799

theorem globalCoverNode10915 : (⟨(3849 / 4096), (1925 / 2048), (6679 / 4096), (835 / 512)⟩ : Rectangle).Covered :=
  globalBox5465 globalEscape2800

theorem globalCoverNode10916 : (⟨(3849 / 4096), (1925 / 2048), (3339 / 2048), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6679 / 4096) globalCoverNode10914 globalCoverNode10915

theorem globalCoverNode10917 : (⟨(481 / 512), (1925 / 2048), (3339 / 2048), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3849 / 4096) globalCoverNode10913 globalCoverNode10916

theorem globalCoverNode10918 : (⟨(481 / 512), (1925 / 2048), (1669 / 1024), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3339 / 2048) globalCoverNode10910 globalCoverNode10917

theorem globalCoverNode10919 : (⟨(1925 / 2048), (3851 / 4096), (1669 / 1024), (6677 / 4096)⟩ : Rectangle).Covered :=
  globalBox5466 globalEscape2801

theorem globalCoverNode10920 : (⟨(1925 / 2048), (3851 / 4096), (6677 / 4096), (3339 / 2048)⟩ : Rectangle).Covered :=
  globalBox5467 globalEscape2802

theorem globalCoverNode10921 : (⟨(1925 / 2048), (3851 / 4096), (1669 / 1024), (3339 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6677 / 4096) globalCoverNode10919 globalCoverNode10920

theorem globalCoverNode10922 : (⟨(3851 / 4096), (7703 / 8192), (1669 / 1024), (6677 / 4096)⟩ : Rectangle).Covered :=
  globalBox5468 globalEscape2803

theorem globalCoverNode10923 : (⟨(7703 / 8192), (963 / 1024), (1669 / 1024), (6677 / 4096)⟩ : Rectangle).Covered :=
  globalBox5469 globalEscape2804

theorem globalCoverNode10924 : (⟨(3851 / 4096), (963 / 1024), (1669 / 1024), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7703 / 8192) globalCoverNode10922 globalCoverNode10923

theorem globalCoverNode10925 : (⟨(3851 / 4096), (963 / 1024), (6677 / 4096), (3339 / 2048)⟩ : Rectangle).Covered :=
  globalBox5470 globalEscape2805

theorem globalCoverNode10926 : (⟨(3851 / 4096), (963 / 1024), (1669 / 1024), (3339 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6677 / 4096) globalCoverNode10924 globalCoverNode10925

theorem globalCoverNode10927 : (⟨(1925 / 2048), (963 / 1024), (1669 / 1024), (3339 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3851 / 4096) globalCoverNode10921 globalCoverNode10926

theorem globalCoverNode10928 : (⟨(1925 / 2048), (3851 / 4096), (3339 / 2048), (6679 / 4096)⟩ : Rectangle).Covered :=
  globalBox5471 globalEscape2806

theorem globalCoverNode10929 : (⟨(1925 / 2048), (3851 / 4096), (6679 / 4096), (835 / 512)⟩ : Rectangle).Covered :=
  globalBox5472 globalEscape2807

theorem globalCoverNode10930 : (⟨(1925 / 2048), (3851 / 4096), (3339 / 2048), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6679 / 4096) globalCoverNode10928 globalCoverNode10929

theorem globalCoverNode10931 : (⟨(3851 / 4096), (963 / 1024), (3339 / 2048), (6679 / 4096)⟩ : Rectangle).Covered :=
  globalBox5473 globalEscape2808

theorem globalCoverNode10932 : (⟨(3851 / 4096), (963 / 1024), (6679 / 4096), (835 / 512)⟩ : Rectangle).Covered :=
  globalBox5474 globalEscape2809

theorem globalCoverNode10933 : (⟨(3851 / 4096), (963 / 1024), (3339 / 2048), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6679 / 4096) globalCoverNode10931 globalCoverNode10932

theorem globalCoverNode10934 : (⟨(1925 / 2048), (963 / 1024), (3339 / 2048), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3851 / 4096) globalCoverNode10930 globalCoverNode10933

theorem globalCoverNode10935 : (⟨(1925 / 2048), (963 / 1024), (1669 / 1024), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3339 / 2048) globalCoverNode10927 globalCoverNode10934

theorem globalCoverNode10936 : (⟨(481 / 512), (963 / 1024), (1669 / 1024), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1925 / 2048) globalCoverNode10918 globalCoverNode10935

theorem globalCoverNode10937 : (⟨(481 / 512), (963 / 1024), (417 / 256), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1669 / 1024) globalCoverNode10903 globalCoverNode10936

theorem globalCoverNode10938 : (⟨(963 / 1024), (1927 / 2048), (417 / 256), (3337 / 2048)⟩ : Rectangle).Covered :=
  globalBox5475 globalRepelling2511

theorem globalCoverNode10939 : (⟨(963 / 1024), (3853 / 4096), (3337 / 2048), (6675 / 4096)⟩ : Rectangle).Covered :=
  globalBox5476 globalRepelling2512

theorem globalCoverNode10940 : (⟨(963 / 1024), (7705 / 8192), (6675 / 4096), (13351 / 8192)⟩ : Rectangle).Covered :=
  globalBox5477 globalRepelling2513

theorem globalCoverNode10941 : (⟨(963 / 1024), (7705 / 8192), (13351 / 8192), (1669 / 1024)⟩ : Rectangle).Covered :=
  globalBox5478 globalRepelling2514

theorem globalCoverNode10942 : (⟨(963 / 1024), (7705 / 8192), (6675 / 4096), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13351 / 8192) globalCoverNode10940 globalCoverNode10941

theorem globalCoverNode10943 : (⟨(7705 / 8192), (3853 / 4096), (6675 / 4096), (13351 / 8192)⟩ : Rectangle).Covered :=
  globalBox5479 globalRepelling2515

theorem globalCoverNode10944 : (⟨(7705 / 8192), (3853 / 4096), (13351 / 8192), (1669 / 1024)⟩ : Rectangle).Covered :=
  globalBox5480 globalRepelling2516

theorem globalCoverNode10945 : (⟨(7705 / 8192), (3853 / 4096), (6675 / 4096), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13351 / 8192) globalCoverNode10943 globalCoverNode10944

theorem globalCoverNode10946 : (⟨(963 / 1024), (3853 / 4096), (6675 / 4096), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7705 / 8192) globalCoverNode10942 globalCoverNode10945

theorem globalCoverNode10947 : (⟨(963 / 1024), (3853 / 4096), (3337 / 2048), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6675 / 4096) globalCoverNode10939 globalCoverNode10946

theorem globalCoverNode10948 : (⟨(3853 / 4096), (1927 / 2048), (3337 / 2048), (6675 / 4096)⟩ : Rectangle).Covered :=
  globalBox5481 globalRepelling2517

theorem globalCoverNode10949 : (⟨(3853 / 4096), (7707 / 8192), (6675 / 4096), (13351 / 8192)⟩ : Rectangle).Covered :=
  globalBox5482 globalRepelling2518

theorem globalCoverNode10950 : (⟨(3853 / 4096), (7707 / 8192), (13351 / 8192), (1669 / 1024)⟩ : Rectangle).Covered :=
  globalBox5483 globalRepelling2519

theorem globalCoverNode10951 : (⟨(3853 / 4096), (7707 / 8192), (6675 / 4096), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13351 / 8192) globalCoverNode10949 globalCoverNode10950

theorem globalCoverNode10952 : (⟨(7707 / 8192), (1927 / 2048), (6675 / 4096), (13351 / 8192)⟩ : Rectangle).Covered :=
  globalBox5484 globalRepelling2520

theorem globalCoverNode10953 : (⟨(7707 / 8192), (1927 / 2048), (13351 / 8192), (1669 / 1024)⟩ : Rectangle).Covered :=
  globalBox5485 globalRepelling2521

theorem globalCoverNode10954 : (⟨(7707 / 8192), (1927 / 2048), (6675 / 4096), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13351 / 8192) globalCoverNode10952 globalCoverNode10953

theorem globalCoverNode10955 : (⟨(3853 / 4096), (1927 / 2048), (6675 / 4096), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7707 / 8192) globalCoverNode10951 globalCoverNode10954

theorem globalCoverNode10956 : (⟨(3853 / 4096), (1927 / 2048), (3337 / 2048), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6675 / 4096) globalCoverNode10948 globalCoverNode10955

theorem globalCoverNode10957 : (⟨(963 / 1024), (1927 / 2048), (3337 / 2048), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3853 / 4096) globalCoverNode10947 globalCoverNode10956

theorem globalCoverNode10958 : (⟨(963 / 1024), (1927 / 2048), (417 / 256), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3337 / 2048) globalCoverNode10938 globalCoverNode10957

theorem globalCoverNode10959 : (⟨(1927 / 2048), (241 / 256), (417 / 256), (3337 / 2048)⟩ : Rectangle).Covered :=
  globalBox5486 globalRepelling2522

theorem globalCoverNode10960 : (⟨(1927 / 2048), (3855 / 4096), (3337 / 2048), (6675 / 4096)⟩ : Rectangle).Covered :=
  globalBox5487 globalRepelling2523

theorem globalCoverNode10961 : (⟨(1927 / 2048), (3855 / 4096), (6675 / 4096), (1669 / 1024)⟩ : Rectangle).Covered :=
  globalBox5488 globalRepelling2524

theorem globalCoverNode10962 : (⟨(1927 / 2048), (3855 / 4096), (3337 / 2048), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6675 / 4096) globalCoverNode10960 globalCoverNode10961

theorem globalCoverNode10963 : (⟨(3855 / 4096), (241 / 256), (3337 / 2048), (6675 / 4096)⟩ : Rectangle).Covered :=
  globalBox5489 globalRepelling2525

theorem globalCoverNode10964 : (⟨(3855 / 4096), (241 / 256), (6675 / 4096), (1669 / 1024)⟩ : Rectangle).Covered :=
  globalBox5490 globalRepelling2526

theorem globalCoverNode10965 : (⟨(3855 / 4096), (241 / 256), (3337 / 2048), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6675 / 4096) globalCoverNode10963 globalCoverNode10964

theorem globalCoverNode10966 : (⟨(1927 / 2048), (241 / 256), (3337 / 2048), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3855 / 4096) globalCoverNode10962 globalCoverNode10965

theorem globalCoverNode10967 : (⟨(1927 / 2048), (241 / 256), (417 / 256), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3337 / 2048) globalCoverNode10959 globalCoverNode10966

theorem globalCoverNode10968 : (⟨(963 / 1024), (241 / 256), (417 / 256), (1669 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1927 / 2048) globalCoverNode10958 globalCoverNode10967

theorem globalCoverNode10969 : (⟨(963 / 1024), (7705 / 8192), (1669 / 1024), (13353 / 8192)⟩ : Rectangle).Covered :=
  globalBox5491 globalEscape2810

theorem globalCoverNode10970 : (⟨(963 / 1024), (7705 / 8192), (13353 / 8192), (6677 / 4096)⟩ : Rectangle).Covered :=
  globalBox5492 globalEscape2811

theorem globalCoverNode10971 : (⟨(963 / 1024), (7705 / 8192), (1669 / 1024), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13353 / 8192) globalCoverNode10969 globalCoverNode10970

theorem globalCoverNode10972 : (⟨(7705 / 8192), (15411 / 16384), (1669 / 1024), (13353 / 8192)⟩ : Rectangle).Covered :=
  globalBox5493 globalEscape2812

theorem globalCoverNode10973 : (⟨(15411 / 16384), (3853 / 4096), (1669 / 1024), (26705 / 16384)⟩ : Rectangle).Covered :=
  globalBox5494 globalEscape2813

theorem globalCoverNode10974 : (⟨(15411 / 16384), (3853 / 4096), (26705 / 16384), (13353 / 8192)⟩ : Rectangle).Covered :=
  globalBox5495 globalEscape2814

theorem globalCoverNode10975 : (⟨(15411 / 16384), (3853 / 4096), (1669 / 1024), (13353 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (26705 / 16384) globalCoverNode10973 globalCoverNode10974

theorem globalCoverNode10976 : (⟨(7705 / 8192), (3853 / 4096), (1669 / 1024), (13353 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (15411 / 16384) globalCoverNode10972 globalCoverNode10975

theorem globalCoverNode10977 : (⟨(7705 / 8192), (3853 / 4096), (13353 / 8192), (6677 / 4096)⟩ : Rectangle).Covered :=
  globalBox5496 globalEscape2815

theorem globalCoverNode10978 : (⟨(7705 / 8192), (3853 / 4096), (1669 / 1024), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13353 / 8192) globalCoverNode10976 globalCoverNode10977

theorem globalCoverNode10979 : (⟨(963 / 1024), (3853 / 4096), (1669 / 1024), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7705 / 8192) globalCoverNode10971 globalCoverNode10978

theorem globalCoverNode10980 : (⟨(963 / 1024), (7705 / 8192), (6677 / 4096), (3339 / 2048)⟩ : Rectangle).Covered :=
  globalBox5497 globalEscape2816

theorem globalCoverNode10981 : (⟨(7705 / 8192), (3853 / 4096), (6677 / 4096), (13355 / 8192)⟩ : Rectangle).Covered :=
  globalBox5498 globalEscape2817

theorem globalCoverNode10982 : (⟨(7705 / 8192), (3853 / 4096), (13355 / 8192), (3339 / 2048)⟩ : Rectangle).Covered :=
  globalBox5499 globalEscape2818

theorem globalCoverNode10983 : (⟨(7705 / 8192), (3853 / 4096), (6677 / 4096), (3339 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13355 / 8192) globalCoverNode10981 globalCoverNode10982

theorem globalCoverNode10984 : (⟨(963 / 1024), (3853 / 4096), (6677 / 4096), (3339 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7705 / 8192) globalCoverNode10980 globalCoverNode10983

theorem globalCoverNode10985 : (⟨(963 / 1024), (3853 / 4096), (1669 / 1024), (3339 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6677 / 4096) globalCoverNode10979 globalCoverNode10984

theorem globalCoverNode10986 : (⟨(3853 / 4096), (15413 / 16384), (1669 / 1024), (26705 / 16384)⟩ : Rectangle).Covered :=
  globalBox5500 globalEscape2819

theorem globalCoverNode10987 : (⟨(3853 / 4096), (15413 / 16384), (26705 / 16384), (13353 / 8192)⟩ : Rectangle).Covered :=
  globalBox5501 globalEscape2820

theorem globalCoverNode10988 : (⟨(3853 / 4096), (15413 / 16384), (1669 / 1024), (13353 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (26705 / 16384) globalCoverNode10986 globalCoverNode10987

theorem globalCoverNode10989 : (⟨(15413 / 16384), (7707 / 8192), (1669 / 1024), (26705 / 16384)⟩ : Rectangle).Covered :=
  globalBox5502 globalRepelling2527

theorem globalCoverNode10990 : (⟨(15413 / 16384), (30827 / 32768), (26705 / 16384), (13353 / 8192)⟩ : Rectangle).Covered :=
  globalBox5503 globalEscape2821

theorem globalCoverNode10991 : (⟨(30827 / 32768), (7707 / 8192), (26705 / 16384), (13353 / 8192)⟩ : Rectangle).Covered :=
  globalBox5504 globalEscape2822

theorem globalCoverNode10992 : (⟨(15413 / 16384), (7707 / 8192), (26705 / 16384), (13353 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (30827 / 32768) globalCoverNode10990 globalCoverNode10991

theorem globalCoverNode10993 : (⟨(15413 / 16384), (7707 / 8192), (1669 / 1024), (13353 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (26705 / 16384) globalCoverNode10989 globalCoverNode10992

theorem globalCoverNode10994 : (⟨(3853 / 4096), (7707 / 8192), (1669 / 1024), (13353 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (15413 / 16384) globalCoverNode10988 globalCoverNode10993

theorem globalCoverNode10995 : (⟨(3853 / 4096), (15413 / 16384), (13353 / 8192), (26707 / 16384)⟩ : Rectangle).Covered :=
  globalBox5505 globalEscape2823

theorem globalCoverNode10996 : (⟨(3853 / 4096), (15413 / 16384), (26707 / 16384), (6677 / 4096)⟩ : Rectangle).Covered :=
  globalBox5506 globalEscape2824

theorem globalCoverNode10997 : (⟨(3853 / 4096), (15413 / 16384), (13353 / 8192), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (26707 / 16384) globalCoverNode10995 globalCoverNode10996

theorem globalCoverNode10998 : (⟨(15413 / 16384), (7707 / 8192), (13353 / 8192), (26707 / 16384)⟩ : Rectangle).Covered :=
  globalBox5507 globalEscape2825

theorem globalCoverNode10999 : (⟨(15413 / 16384), (7707 / 8192), (26707 / 16384), (6677 / 4096)⟩ : Rectangle).Covered :=
  globalBox5508 globalEscape2826

theorem globalCoverNode11000 : (⟨(15413 / 16384), (7707 / 8192), (13353 / 8192), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (26707 / 16384) globalCoverNode10998 globalCoverNode10999

theorem globalCoverNode11001 : (⟨(3853 / 4096), (7707 / 8192), (13353 / 8192), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (15413 / 16384) globalCoverNode10997 globalCoverNode11000

theorem globalCoverNode11002 : (⟨(3853 / 4096), (7707 / 8192), (1669 / 1024), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13353 / 8192) globalCoverNode10994 globalCoverNode11001

theorem globalCoverNode11003 : (⟨(7707 / 8192), (15415 / 16384), (1669 / 1024), (26705 / 16384)⟩ : Rectangle).Covered :=
  globalBox5509 globalRepelling2528

theorem globalCoverNode11004 : (⟨(7707 / 8192), (30829 / 32768), (26705 / 16384), (13353 / 8192)⟩ : Rectangle).Covered :=
  globalBox5510 globalEscape2827

theorem globalCoverNode11005 : (⟨(30829 / 32768), (15415 / 16384), (26705 / 16384), (13353 / 8192)⟩ : Rectangle).Covered :=
  globalBox5511 globalEscape2828

theorem globalCoverNode11006 : (⟨(7707 / 8192), (15415 / 16384), (26705 / 16384), (13353 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (30829 / 32768) globalCoverNode11004 globalCoverNode11005

theorem globalCoverNode11007 : (⟨(7707 / 8192), (15415 / 16384), (1669 / 1024), (13353 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (26705 / 16384) globalCoverNode11003 globalCoverNode11006

theorem globalCoverNode11008 : (⟨(15415 / 16384), (1927 / 2048), (1669 / 1024), (26705 / 16384)⟩ : Rectangle).Covered :=
  globalBox5512 globalRepelling2529

theorem globalCoverNode11009 : (⟨(15415 / 16384), (30831 / 32768), (26705 / 16384), (53411 / 32768)⟩ : Rectangle).Covered :=
  globalBox5513 globalEscape2829

theorem globalCoverNode11010 : (⟨(15415 / 16384), (30831 / 32768), (53411 / 32768), (13353 / 8192)⟩ : Rectangle).Covered :=
  globalBox5514 globalEscape2830

theorem globalCoverNode11011 : (⟨(15415 / 16384), (30831 / 32768), (26705 / 16384), (13353 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (53411 / 32768) globalCoverNode11009 globalCoverNode11010

theorem globalCoverNode11012 : (⟨(30831 / 32768), (1927 / 2048), (26705 / 16384), (53411 / 32768)⟩ : Rectangle).Covered :=
  globalBox5515 globalEscape2831

theorem globalCoverNode11013 : (⟨(30831 / 32768), (1927 / 2048), (53411 / 32768), (13353 / 8192)⟩ : Rectangle).Covered :=
  globalBox5516 globalEscape2832

theorem globalCoverNode11014 : (⟨(30831 / 32768), (1927 / 2048), (26705 / 16384), (13353 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (53411 / 32768) globalCoverNode11012 globalCoverNode11013

theorem globalCoverNode11015 : (⟨(15415 / 16384), (1927 / 2048), (26705 / 16384), (13353 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (30831 / 32768) globalCoverNode11011 globalCoverNode11014

theorem globalCoverNode11016 : (⟨(15415 / 16384), (1927 / 2048), (1669 / 1024), (13353 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (26705 / 16384) globalCoverNode11008 globalCoverNode11015

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover
