import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.RegionCoverGlue023

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode11017 : (⟨(7707 / 8192), (1927 / 2048), (1669 / 1024), (13353 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (15415 / 16384) globalCoverNode11007 globalCoverNode11016

theorem globalCoverNode11018 : (⟨(7707 / 8192), (30829 / 32768), (13353 / 8192), (26707 / 16384)⟩ : Rectangle).Covered :=
  globalBox5517 globalEscape2833

theorem globalCoverNode11019 : (⟨(30829 / 32768), (15415 / 16384), (13353 / 8192), (26707 / 16384)⟩ : Rectangle).Covered :=
  globalBox5518 globalEscape2834

theorem globalCoverNode11020 : (⟨(7707 / 8192), (15415 / 16384), (13353 / 8192), (26707 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (30829 / 32768) globalCoverNode11018 globalCoverNode11019

theorem globalCoverNode11021 : (⟨(7707 / 8192), (30829 / 32768), (26707 / 16384), (6677 / 4096)⟩ : Rectangle).Covered :=
  globalBox5519 globalEscape2835

theorem globalCoverNode11022 : (⟨(30829 / 32768), (15415 / 16384), (26707 / 16384), (6677 / 4096)⟩ : Rectangle).Covered :=
  globalBox5520 globalEscape2836

theorem globalCoverNode11023 : (⟨(7707 / 8192), (15415 / 16384), (26707 / 16384), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (30829 / 32768) globalCoverNode11021 globalCoverNode11022

theorem globalCoverNode11024 : (⟨(7707 / 8192), (15415 / 16384), (13353 / 8192), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (26707 / 16384) globalCoverNode11020 globalCoverNode11023

theorem globalCoverNode11025 : (⟨(15415 / 16384), (30831 / 32768), (13353 / 8192), (53413 / 32768)⟩ : Rectangle).Covered :=
  globalBox5521 globalEscape2837

theorem globalCoverNode11026 : (⟨(15415 / 16384), (30831 / 32768), (53413 / 32768), (26707 / 16384)⟩ : Rectangle).Covered :=
  globalBox5522 globalEscape2838

theorem globalCoverNode11027 : (⟨(15415 / 16384), (30831 / 32768), (13353 / 8192), (26707 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (53413 / 32768) globalCoverNode11025 globalCoverNode11026

theorem globalCoverNode11028 : (⟨(30831 / 32768), (1927 / 2048), (13353 / 8192), (53413 / 32768)⟩ : Rectangle).Covered :=
  globalBox5523 globalEscape2839

theorem globalCoverNode11029 : (⟨(30831 / 32768), (1927 / 2048), (53413 / 32768), (26707 / 16384)⟩ : Rectangle).Covered :=
  globalBox5524 globalEscape2840

theorem globalCoverNode11030 : (⟨(30831 / 32768), (1927 / 2048), (13353 / 8192), (26707 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (53413 / 32768) globalCoverNode11028 globalCoverNode11029

theorem globalCoverNode11031 : (⟨(15415 / 16384), (1927 / 2048), (13353 / 8192), (26707 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (30831 / 32768) globalCoverNode11027 globalCoverNode11030

theorem globalCoverNode11032 : (⟨(15415 / 16384), (30831 / 32768), (26707 / 16384), (53415 / 32768)⟩ : Rectangle).Covered :=
  globalBox5525 globalEscape2841

theorem globalCoverNode11033 : (⟨(15415 / 16384), (30831 / 32768), (53415 / 32768), (6677 / 4096)⟩ : Rectangle).Covered :=
  globalBox5526 globalEscape2842

theorem globalCoverNode11034 : (⟨(15415 / 16384), (30831 / 32768), (26707 / 16384), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (53415 / 32768) globalCoverNode11032 globalCoverNode11033

theorem globalCoverNode11035 : (⟨(30831 / 32768), (1927 / 2048), (26707 / 16384), (53415 / 32768)⟩ : Rectangle).Covered :=
  globalBox5527 globalEscape2843

theorem globalCoverNode11036 : (⟨(30831 / 32768), (1927 / 2048), (53415 / 32768), (6677 / 4096)⟩ : Rectangle).Covered :=
  globalBox5528 globalEscape2844

theorem globalCoverNode11037 : (⟨(30831 / 32768), (1927 / 2048), (26707 / 16384), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (53415 / 32768) globalCoverNode11035 globalCoverNode11036

theorem globalCoverNode11038 : (⟨(15415 / 16384), (1927 / 2048), (26707 / 16384), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (30831 / 32768) globalCoverNode11034 globalCoverNode11037

theorem globalCoverNode11039 : (⟨(15415 / 16384), (1927 / 2048), (13353 / 8192), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (26707 / 16384) globalCoverNode11031 globalCoverNode11038

theorem globalCoverNode11040 : (⟨(7707 / 8192), (1927 / 2048), (13353 / 8192), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (15415 / 16384) globalCoverNode11024 globalCoverNode11039

theorem globalCoverNode11041 : (⟨(7707 / 8192), (1927 / 2048), (1669 / 1024), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13353 / 8192) globalCoverNode11017 globalCoverNode11040

theorem globalCoverNode11042 : (⟨(3853 / 4096), (1927 / 2048), (1669 / 1024), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7707 / 8192) globalCoverNode11002 globalCoverNode11041

theorem globalCoverNode11043 : (⟨(3853 / 4096), (15413 / 16384), (6677 / 4096), (13355 / 8192)⟩ : Rectangle).Covered :=
  globalBox5529 globalEscape2845

theorem globalCoverNode11044 : (⟨(15413 / 16384), (7707 / 8192), (6677 / 4096), (13355 / 8192)⟩ : Rectangle).Covered :=
  globalBox5530 globalEscape2846

theorem globalCoverNode11045 : (⟨(3853 / 4096), (7707 / 8192), (6677 / 4096), (13355 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (15413 / 16384) globalCoverNode11043 globalCoverNode11044

theorem globalCoverNode11046 : (⟨(3853 / 4096), (7707 / 8192), (13355 / 8192), (3339 / 2048)⟩ : Rectangle).Covered :=
  globalBox5531 globalEscape2847

theorem globalCoverNode11047 : (⟨(3853 / 4096), (7707 / 8192), (6677 / 4096), (3339 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13355 / 8192) globalCoverNode11045 globalCoverNode11046

theorem globalCoverNode11048 : (⟨(7707 / 8192), (15415 / 16384), (6677 / 4096), (26709 / 16384)⟩ : Rectangle).Covered :=
  globalBox5532 globalEscape2848

theorem globalCoverNode11049 : (⟨(7707 / 8192), (15415 / 16384), (26709 / 16384), (13355 / 8192)⟩ : Rectangle).Covered :=
  globalBox5533 globalEscape2849

theorem globalCoverNode11050 : (⟨(7707 / 8192), (15415 / 16384), (6677 / 4096), (13355 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (26709 / 16384) globalCoverNode11048 globalCoverNode11049

theorem globalCoverNode11051 : (⟨(15415 / 16384), (1927 / 2048), (6677 / 4096), (26709 / 16384)⟩ : Rectangle).Covered :=
  globalBox5534 globalRepelling2530

theorem globalCoverNode11052 : (⟨(15415 / 16384), (1927 / 2048), (26709 / 16384), (13355 / 8192)⟩ : Rectangle).Covered :=
  globalBox5535 globalRepelling2531

theorem globalCoverNode11053 : (⟨(15415 / 16384), (1927 / 2048), (6677 / 4096), (13355 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (26709 / 16384) globalCoverNode11051 globalCoverNode11052

theorem globalCoverNode11054 : (⟨(7707 / 8192), (1927 / 2048), (6677 / 4096), (13355 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (15415 / 16384) globalCoverNode11050 globalCoverNode11053

theorem globalCoverNode11055 : (⟨(7707 / 8192), (1927 / 2048), (13355 / 8192), (3339 / 2048)⟩ : Rectangle).Covered :=
  globalBox5536 globalRepelling2532

theorem globalCoverNode11056 : (⟨(7707 / 8192), (1927 / 2048), (6677 / 4096), (3339 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (13355 / 8192) globalCoverNode11054 globalCoverNode11055

theorem globalCoverNode11057 : (⟨(3853 / 4096), (1927 / 2048), (6677 / 4096), (3339 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7707 / 8192) globalCoverNode11047 globalCoverNode11056

theorem globalCoverNode11058 : (⟨(3853 / 4096), (1927 / 2048), (1669 / 1024), (3339 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6677 / 4096) globalCoverNode11042 globalCoverNode11057

theorem globalCoverNode11059 : (⟨(963 / 1024), (1927 / 2048), (1669 / 1024), (3339 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3853 / 4096) globalCoverNode10985 globalCoverNode11058

theorem globalCoverNode11060 : (⟨(963 / 1024), (7705 / 8192), (3339 / 2048), (6679 / 4096)⟩ : Rectangle).Covered :=
  globalBox5537 globalEscape2850

theorem globalCoverNode11061 : (⟨(7705 / 8192), (3853 / 4096), (3339 / 2048), (6679 / 4096)⟩ : Rectangle).Covered :=
  globalBox5538 globalEscape2851

theorem globalCoverNode11062 : (⟨(963 / 1024), (3853 / 4096), (3339 / 2048), (6679 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7705 / 8192) globalCoverNode11060 globalCoverNode11061

theorem globalCoverNode11063 : (⟨(963 / 1024), (3853 / 4096), (6679 / 4096), (835 / 512)⟩ : Rectangle).Covered :=
  globalBox5539 globalEscape2852

theorem globalCoverNode11064 : (⟨(963 / 1024), (3853 / 4096), (3339 / 2048), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6679 / 4096) globalCoverNode11062 globalCoverNode11063

theorem globalCoverNode11065 : (⟨(3853 / 4096), (1927 / 2048), (3339 / 2048), (6679 / 4096)⟩ : Rectangle).Covered :=
  globalBox5540 globalRepelling2533

theorem globalCoverNode11066 : (⟨(3853 / 4096), (1927 / 2048), (6679 / 4096), (835 / 512)⟩ : Rectangle).Covered :=
  globalBox5541 globalRepelling2534

theorem globalCoverNode11067 : (⟨(3853 / 4096), (1927 / 2048), (3339 / 2048), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (6679 / 4096) globalCoverNode11065 globalCoverNode11066

theorem globalCoverNode11068 : (⟨(963 / 1024), (1927 / 2048), (3339 / 2048), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3853 / 4096) globalCoverNode11064 globalCoverNode11067

theorem globalCoverNode11069 : (⟨(963 / 1024), (1927 / 2048), (1669 / 1024), (835 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (3339 / 2048) globalCoverNode11059 globalCoverNode11068

theorem globalCoverNode11070 : (⟨(1927 / 2048), (15417 / 16384), (1669 / 1024), (26705 / 16384)⟩ : Rectangle).Covered :=
  globalBox5542 globalRepelling2535

theorem globalCoverNode11071 : (⟨(1927 / 2048), (15417 / 16384), (26705 / 16384), (13353 / 8192)⟩ : Rectangle).Covered :=
  globalBox5543 globalRepelling2536

theorem globalCoverNode11072 : (⟨(1927 / 2048), (15417 / 16384), (1669 / 1024), (13353 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (26705 / 16384) globalCoverNode11070 globalCoverNode11071

theorem globalCoverNode11073 : (⟨(15417 / 16384), (7709 / 8192), (1669 / 1024), (26705 / 16384)⟩ : Rectangle).Covered :=
  globalBox5544 globalRepelling2537

theorem globalCoverNode11074 : (⟨(15417 / 16384), (7709 / 8192), (26705 / 16384), (13353 / 8192)⟩ : Rectangle).Covered :=
  globalBox5545 globalRepelling2538

theorem globalCoverNode11075 : (⟨(15417 / 16384), (7709 / 8192), (1669 / 1024), (13353 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (26705 / 16384) globalCoverNode11073 globalCoverNode11074

theorem globalCoverNode11076 : (⟨(1927 / 2048), (7709 / 8192), (1669 / 1024), (13353 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (15417 / 16384) globalCoverNode11072 globalCoverNode11075

theorem globalCoverNode11077 : (⟨(1927 / 2048), (30833 / 32768), (13353 / 8192), (53413 / 32768)⟩ : Rectangle).Covered :=
  globalBox5546 globalEscape2853

theorem globalCoverNode11078 : (⟨(1927 / 2048), (30833 / 32768), (53413 / 32768), (26707 / 16384)⟩ : Rectangle).Covered :=
  globalBox5547 globalEscape2854

theorem globalCoverNode11079 : (⟨(1927 / 2048), (30833 / 32768), (13353 / 8192), (26707 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (53413 / 32768) globalCoverNode11077 globalCoverNode11078

theorem globalCoverNode11080 : (⟨(30833 / 32768), (15417 / 16384), (13353 / 8192), (53413 / 32768)⟩ : Rectangle).Covered :=
  globalBox5548 globalRepelling2539

theorem globalCoverNode11081 : (⟨(30833 / 32768), (61667 / 65536), (53413 / 32768), (26707 / 16384)⟩ : Rectangle).Covered :=
  globalBox5549 globalEscape2855

theorem globalCoverNode11082 : (⟨(61667 / 65536), (15417 / 16384), (53413 / 32768), (106827 / 65536)⟩ : Rectangle).Covered :=
  globalBox5550 globalEscape2856

theorem globalCoverNode11083 : (⟨(61667 / 65536), (15417 / 16384), (106827 / 65536), (26707 / 16384)⟩ : Rectangle).Covered :=
  globalBox5551 globalEscape2857

theorem globalCoverNode11084 : (⟨(61667 / 65536), (15417 / 16384), (53413 / 32768), (26707 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (106827 / 65536) globalCoverNode11082 globalCoverNode11083

theorem globalCoverNode11085 : (⟨(30833 / 32768), (15417 / 16384), (53413 / 32768), (26707 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (61667 / 65536) globalCoverNode11081 globalCoverNode11084

theorem globalCoverNode11086 : (⟨(30833 / 32768), (15417 / 16384), (13353 / 8192), (26707 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (53413 / 32768) globalCoverNode11080 globalCoverNode11085

theorem globalCoverNode11087 : (⟨(1927 / 2048), (15417 / 16384), (13353 / 8192), (26707 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (30833 / 32768) globalCoverNode11079 globalCoverNode11086

theorem globalCoverNode11088 : (⟨(1927 / 2048), (30833 / 32768), (26707 / 16384), (53415 / 32768)⟩ : Rectangle).Covered :=
  globalBox5552 globalEscape2858

theorem globalCoverNode11089 : (⟨(1927 / 2048), (30833 / 32768), (53415 / 32768), (6677 / 4096)⟩ : Rectangle).Covered :=
  globalBox5553 globalEscape2859

theorem globalCoverNode11090 : (⟨(1927 / 2048), (30833 / 32768), (26707 / 16384), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (53415 / 32768) globalCoverNode11088 globalCoverNode11089

theorem globalCoverNode11091 : (⟨(30833 / 32768), (61667 / 65536), (26707 / 16384), (53415 / 32768)⟩ : Rectangle).Covered :=
  globalBox5554 globalEscape2860

theorem globalCoverNode11092 : (⟨(61667 / 65536), (15417 / 16384), (26707 / 16384), (53415 / 32768)⟩ : Rectangle).Covered :=
  globalBox5555 globalEscape2861

theorem globalCoverNode11093 : (⟨(30833 / 32768), (15417 / 16384), (26707 / 16384), (53415 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (61667 / 65536) globalCoverNode11091 globalCoverNode11092

theorem globalCoverNode11094 : (⟨(30833 / 32768), (61667 / 65536), (53415 / 32768), (6677 / 4096)⟩ : Rectangle).Covered :=
  globalBox5556 globalEscape2862

theorem globalCoverNode11095 : (⟨(61667 / 65536), (15417 / 16384), (53415 / 32768), (6677 / 4096)⟩ : Rectangle).Covered :=
  globalBox5557 globalEscape2863

theorem globalCoverNode11096 : (⟨(30833 / 32768), (15417 / 16384), (53415 / 32768), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (61667 / 65536) globalCoverNode11094 globalCoverNode11095

theorem globalCoverNode11097 : (⟨(30833 / 32768), (15417 / 16384), (26707 / 16384), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (53415 / 32768) globalCoverNode11093 globalCoverNode11096

theorem globalCoverNode11098 : (⟨(1927 / 2048), (15417 / 16384), (26707 / 16384), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (30833 / 32768) globalCoverNode11090 globalCoverNode11097

theorem globalCoverNode11099 : (⟨(1927 / 2048), (15417 / 16384), (13353 / 8192), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (26707 / 16384) globalCoverNode11087 globalCoverNode11098

theorem globalCoverNode11100 : (⟨(15417 / 16384), (30835 / 32768), (13353 / 8192), (53413 / 32768)⟩ : Rectangle).Covered :=
  globalBox5558 globalRepelling2540

theorem globalCoverNode11101 : (⟨(15417 / 16384), (61669 / 65536), (53413 / 32768), (106827 / 65536)⟩ : Rectangle).Covered :=
  globalBox5559 globalEscape2864

theorem globalCoverNode11102 : (⟨(15417 / 16384), (61669 / 65536), (106827 / 65536), (26707 / 16384)⟩ : Rectangle).Covered :=
  globalBox5560 globalEscape2865

theorem globalCoverNode11103 : (⟨(15417 / 16384), (61669 / 65536), (53413 / 32768), (26707 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (106827 / 65536) globalCoverNode11101 globalCoverNode11102

theorem globalCoverNode11104 : (⟨(61669 / 65536), (30835 / 32768), (53413 / 32768), (106827 / 65536)⟩ : Rectangle).Covered :=
  globalBox5561 globalEscape2866

theorem globalCoverNode11105 : (⟨(61669 / 65536), (30835 / 32768), (106827 / 65536), (26707 / 16384)⟩ : Rectangle).Covered :=
  globalBox5562 globalEscape2867

theorem globalCoverNode11106 : (⟨(61669 / 65536), (30835 / 32768), (53413 / 32768), (26707 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (106827 / 65536) globalCoverNode11104 globalCoverNode11105

theorem globalCoverNode11107 : (⟨(15417 / 16384), (30835 / 32768), (53413 / 32768), (26707 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (61669 / 65536) globalCoverNode11103 globalCoverNode11106

theorem globalCoverNode11108 : (⟨(15417 / 16384), (30835 / 32768), (13353 / 8192), (26707 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (53413 / 32768) globalCoverNode11100 globalCoverNode11107

theorem globalCoverNode11109 : (⟨(30835 / 32768), (7709 / 8192), (13353 / 8192), (53413 / 32768)⟩ : Rectangle).Covered :=
  globalBox5563 globalRepelling2541

theorem globalCoverNode11110 : (⟨(30835 / 32768), (7709 / 8192), (53413 / 32768), (26707 / 16384)⟩ : Rectangle).Covered :=
  globalBox5564 globalRepelling2542

theorem globalCoverNode11111 : (⟨(30835 / 32768), (7709 / 8192), (13353 / 8192), (26707 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (53413 / 32768) globalCoverNode11109 globalCoverNode11110

theorem globalCoverNode11112 : (⟨(15417 / 16384), (7709 / 8192), (13353 / 8192), (26707 / 16384)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (30835 / 32768) globalCoverNode11108 globalCoverNode11111

theorem globalCoverNode11113 : (⟨(15417 / 16384), (61669 / 65536), (26707 / 16384), (106829 / 65536)⟩ : Rectangle).Covered :=
  globalBox5565 globalEscape2868

theorem globalCoverNode11114 : (⟨(15417 / 16384), (61669 / 65536), (106829 / 65536), (53415 / 32768)⟩ : Rectangle).Covered :=
  globalBox5566 globalEscape2869

theorem globalCoverNode11115 : (⟨(15417 / 16384), (61669 / 65536), (26707 / 16384), (53415 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (106829 / 65536) globalCoverNode11113 globalCoverNode11114

theorem globalCoverNode11116 : (⟨(61669 / 65536), (30835 / 32768), (26707 / 16384), (106829 / 65536)⟩ : Rectangle).Covered :=
  globalBox5567 globalEscape2870

theorem globalCoverNode11117 : (⟨(61669 / 65536), (30835 / 32768), (106829 / 65536), (53415 / 32768)⟩ : Rectangle).Covered :=
  globalBox5568 globalEscape2871

theorem globalCoverNode11118 : (⟨(61669 / 65536), (30835 / 32768), (26707 / 16384), (53415 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (106829 / 65536) globalCoverNode11116 globalCoverNode11117

theorem globalCoverNode11119 : (⟨(15417 / 16384), (30835 / 32768), (26707 / 16384), (53415 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (61669 / 65536) globalCoverNode11115 globalCoverNode11118

theorem globalCoverNode11120 : (⟨(15417 / 16384), (61669 / 65536), (53415 / 32768), (106831 / 65536)⟩ : Rectangle).Covered :=
  globalBox5569 globalEscape2872

theorem globalCoverNode11121 : (⟨(15417 / 16384), (61669 / 65536), (106831 / 65536), (6677 / 4096)⟩ : Rectangle).Covered :=
  globalBox5570 globalEscape2873

theorem globalCoverNode11122 : (⟨(15417 / 16384), (61669 / 65536), (53415 / 32768), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (106831 / 65536) globalCoverNode11120 globalCoverNode11121

theorem globalCoverNode11123 : (⟨(61669 / 65536), (30835 / 32768), (53415 / 32768), (106831 / 65536)⟩ : Rectangle).Covered :=
  globalBox5571 globalEscape2874

theorem globalCoverNode11124 : (⟨(61669 / 65536), (30835 / 32768), (106831 / 65536), (6677 / 4096)⟩ : Rectangle).Covered :=
  globalBox5572 globalEscape2875

theorem globalCoverNode11125 : (⟨(61669 / 65536), (30835 / 32768), (53415 / 32768), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (106831 / 65536) globalCoverNode11123 globalCoverNode11124

theorem globalCoverNode11126 : (⟨(15417 / 16384), (30835 / 32768), (53415 / 32768), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (61669 / 65536) globalCoverNode11122 globalCoverNode11125

theorem globalCoverNode11127 : (⟨(15417 / 16384), (30835 / 32768), (26707 / 16384), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (53415 / 32768) globalCoverNode11119 globalCoverNode11126

theorem globalCoverNode11128 : (⟨(30835 / 32768), (61671 / 65536), (26707 / 16384), (106829 / 65536)⟩ : Rectangle).Covered :=
  globalBox5573 globalEscape2876

theorem globalCoverNode11129 : (⟨(30835 / 32768), (61671 / 65536), (106829 / 65536), (53415 / 32768)⟩ : Rectangle).Covered :=
  globalBox5574 globalEscape2877

theorem globalCoverNode11130 : (⟨(30835 / 32768), (61671 / 65536), (26707 / 16384), (53415 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (106829 / 65536) globalCoverNode11128 globalCoverNode11129

theorem globalCoverNode11131 : (⟨(61671 / 65536), (7709 / 8192), (26707 / 16384), (106829 / 65536)⟩ : Rectangle).Covered :=
  globalBox5575 globalEscape2878

theorem globalCoverNode11132 : (⟨(61671 / 65536), (7709 / 8192), (106829 / 65536), (53415 / 32768)⟩ : Rectangle).Covered :=
  globalBox5576 globalEscape2879

theorem globalCoverNode11133 : (⟨(61671 / 65536), (7709 / 8192), (26707 / 16384), (53415 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (106829 / 65536) globalCoverNode11131 globalCoverNode11132

theorem globalCoverNode11134 : (⟨(30835 / 32768), (7709 / 8192), (26707 / 16384), (53415 / 32768)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (61671 / 65536) globalCoverNode11130 globalCoverNode11133

theorem globalCoverNode11135 : (⟨(30835 / 32768), (61671 / 65536), (53415 / 32768), (106831 / 65536)⟩ : Rectangle).Covered :=
  globalBox5577 globalEscape2880

theorem globalCoverNode11136 : (⟨(30835 / 32768), (61671 / 65536), (106831 / 65536), (6677 / 4096)⟩ : Rectangle).Covered :=
  globalBox5578 globalEscape2881

theorem globalCoverNode11137 : (⟨(30835 / 32768), (61671 / 65536), (53415 / 32768), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (106831 / 65536) globalCoverNode11135 globalCoverNode11136

theorem globalCoverNode11138 : (⟨(61671 / 65536), (7709 / 8192), (53415 / 32768), (106831 / 65536)⟩ : Rectangle).Covered :=
  globalBox5579 globalEscape2882

theorem globalCoverNode11139 : (⟨(61671 / 65536), (7709 / 8192), (106831 / 65536), (6677 / 4096)⟩ : Rectangle).Covered :=
  globalBox5580 globalEscape2883

theorem globalCoverNode11140 : (⟨(61671 / 65536), (7709 / 8192), (53415 / 32768), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (106831 / 65536) globalCoverNode11138 globalCoverNode11139

theorem globalCoverNode11141 : (⟨(30835 / 32768), (7709 / 8192), (53415 / 32768), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (61671 / 65536) globalCoverNode11137 globalCoverNode11140

theorem globalCoverNode11142 : (⟨(30835 / 32768), (7709 / 8192), (26707 / 16384), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (53415 / 32768) globalCoverNode11134 globalCoverNode11141

theorem globalCoverNode11143 : (⟨(15417 / 16384), (7709 / 8192), (26707 / 16384), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (30835 / 32768) globalCoverNode11127 globalCoverNode11142

theorem globalCoverNode11144 : (⟨(15417 / 16384), (7709 / 8192), (13353 / 8192), (6677 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (26707 / 16384) globalCoverNode11112 globalCoverNode11143

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover
