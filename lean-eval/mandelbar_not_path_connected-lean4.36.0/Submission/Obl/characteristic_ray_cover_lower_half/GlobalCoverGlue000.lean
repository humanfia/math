import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalBoxBatch000
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalBoxBatch001
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalEscapeBatch000
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalNotCommonCertificates
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0000
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0001
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0002
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0003
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0004
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0005
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0006
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0007
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0008
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0009
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0010
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0011
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0012

open Submission.Obl.attachment_periodic_access_height

namespace Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode00000 : (⟨-2, (-3 / 2), -2, -1⟩ : Rectangle).Covered :=
  globalBox0000 globalEscape0000

theorem globalCoverNode00001 : (⟨(-3 / 2), -1, -2, -1⟩ : Rectangle).Covered :=
  globalBox0001 globalEscape0001

theorem globalCoverNode00002 : (⟨-2, -1, -2, -1⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3 / 2) globalCoverNode00000 globalCoverNode00001

theorem globalCoverNode00003 : (⟨-2, (-7 / 4), -1, (-1 / 2)⟩ : Rectangle).Covered :=
  globalBox0002 globalEscape0002

theorem globalCoverNode00004 : (⟨(-7 / 4), (-3 / 2), -1, (-3 / 4)⟩ : Rectangle).Covered :=
  globalBox0003 globalEscape0003

theorem globalCoverNode00005 : (⟨(-7 / 4), (-3 / 2), (-3 / 4), (-1 / 2)⟩ : Rectangle).Covered :=
  globalBox0004 globalEscape0004

theorem globalCoverNode00006 : (⟨(-7 / 4), (-3 / 2), -1, (-1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 4) globalCoverNode00004 globalCoverNode00005

theorem globalCoverNode00007 : (⟨-2, (-3 / 2), -1, (-1 / 2)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-7 / 4) globalCoverNode00003 globalCoverNode00006

theorem globalCoverNode00008 : (⟨-2, (-15 / 8), (-1 / 2), (-1 / 4)⟩ : Rectangle).Covered :=
  globalBox0005 globalEscape0005

theorem globalCoverNode00009 : (⟨(-15 / 8), (-7 / 4), (-1 / 2), (-3 / 8)⟩ : Rectangle).Covered :=
  globalBox0006 globalEscape0006

theorem globalCoverNode00010 : (⟨(-15 / 8), (-7 / 4), (-3 / 8), (-1 / 4)⟩ : Rectangle).Covered :=
  globalBox0007 globalEscape0007

theorem globalCoverNode00011 : (⟨(-15 / 8), (-7 / 4), (-1 / 2), (-1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 8) globalCoverNode00009 globalCoverNode00010

theorem globalCoverNode00012 : (⟨-2, (-7 / 4), (-1 / 2), (-1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-15 / 8) globalCoverNode00008 globalCoverNode00011

theorem globalCoverNode00013 : (⟨-2, (-15 / 8), (-1 / 4), (-1 / 8)⟩ : Rectangle).Covered :=
  globalBox0008 globalRepelling0000

theorem globalCoverNode00014 : (⟨-2, (-31 / 16), (-1 / 8), (-1 / 16)⟩ : Rectangle).Covered :=
  globalBox0009 globalRepelling0001

theorem globalCoverNode00015 : (⟨-2, (-31 / 16), (-1 / 16), 0⟩ : Rectangle).Covered :=
  globalBox0010 globalRepelling0002

theorem globalCoverNode00016 : (⟨-2, (-31 / 16), (-1 / 8), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 16) globalCoverNode00014 globalCoverNode00015

theorem globalCoverNode00017 : (⟨(-31 / 16), (-15 / 8), (-1 / 8), (-1 / 16)⟩ : Rectangle).Covered :=
  globalBox0011 globalRepelling0003

theorem globalCoverNode00018 : (⟨(-31 / 16), (-61 / 32), (-1 / 16), (-1 / 32)⟩ : Rectangle).Covered :=
  globalBox0012 globalRepelling0004

theorem globalCoverNode00019 : (⟨(-31 / 16), (-61 / 32), (-1 / 32), 0⟩ : Rectangle).Covered :=
  globalBox0013 globalRepelling0005

theorem globalCoverNode00020 : (⟨(-31 / 16), (-61 / 32), (-1 / 16), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 32) globalCoverNode00018 globalCoverNode00019

theorem globalCoverNode00021 : (⟨(-61 / 32), (-15 / 8), (-1 / 16), (-1 / 32)⟩ : Rectangle).Covered :=
  globalBox0014 globalRepelling0006

theorem globalCoverNode00022 : (⟨(-61 / 32), (-121 / 64), (-1 / 32), (-1 / 64)⟩ : Rectangle).Covered :=
  globalBox0015 globalRepelling0007

theorem globalCoverNode00023 : (⟨(-61 / 32), (-121 / 64), (-1 / 64), 0⟩ : Rectangle).Covered :=
  globalBox0016 globalRepelling0008

theorem globalCoverNode00024 : (⟨(-61 / 32), (-121 / 64), (-1 / 32), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 64) globalCoverNode00022 globalCoverNode00023

theorem globalCoverNode00025 : (⟨(-121 / 64), (-15 / 8), (-1 / 32), (-1 / 64)⟩ : Rectangle).Covered :=
  globalBox0017 globalRepelling0009

theorem globalCoverNode00026 : (⟨(-121 / 64), (-15 / 8), (-1 / 64), 0⟩ : Rectangle).Covered :=
  globalBox0018 globalRepelling0010

theorem globalCoverNode00027 : (⟨(-121 / 64), (-15 / 8), (-1 / 32), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 64) globalCoverNode00025 globalCoverNode00026

theorem globalCoverNode00028 : (⟨(-61 / 32), (-15 / 8), (-1 / 32), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-121 / 64) globalCoverNode00024 globalCoverNode00027

theorem globalCoverNode00029 : (⟨(-61 / 32), (-15 / 8), (-1 / 16), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 32) globalCoverNode00021 globalCoverNode00028

theorem globalCoverNode00030 : (⟨(-31 / 16), (-15 / 8), (-1 / 16), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-61 / 32) globalCoverNode00020 globalCoverNode00029

theorem globalCoverNode00031 : (⟨(-31 / 16), (-15 / 8), (-1 / 8), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 16) globalCoverNode00017 globalCoverNode00030

theorem globalCoverNode00032 : (⟨-2, (-15 / 8), (-1 / 8), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-31 / 16) globalCoverNode00016 globalCoverNode00031

theorem globalCoverNode00033 : (⟨-2, (-15 / 8), (-1 / 4), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 8) globalCoverNode00013 globalCoverNode00032

theorem globalCoverNode00034 : (⟨(-15 / 8), (-29 / 16), (-1 / 4), (-3 / 16)⟩ : Rectangle).Covered :=
  globalBox0019 globalEscape0008

theorem globalCoverNode00035 : (⟨(-15 / 8), (-29 / 16), (-3 / 16), (-1 / 8)⟩ : Rectangle).Covered :=
  globalBox0020 globalEscape0009

theorem globalCoverNode00036 : (⟨(-15 / 8), (-29 / 16), (-1 / 4), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 16) globalCoverNode00034 globalCoverNode00035

theorem globalCoverNode00037 : (⟨(-29 / 16), (-7 / 4), (-1 / 4), (-3 / 16)⟩ : Rectangle).Covered :=
  globalBox0021 globalEscape0010

theorem globalCoverNode00038 : (⟨(-29 / 16), (-57 / 32), (-3 / 16), (-1 / 8)⟩ : Rectangle).Covered :=
  globalBox0022 globalEscape0011

theorem globalCoverNode00039 : (⟨(-57 / 32), (-7 / 4), (-3 / 16), (-1 / 8)⟩ : Rectangle).Covered :=
  globalBox0023 globalEscape0012

theorem globalCoverNode00040 : (⟨(-29 / 16), (-7 / 4), (-3 / 16), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-57 / 32) globalCoverNode00038 globalCoverNode00039

theorem globalCoverNode00041 : (⟨(-29 / 16), (-7 / 4), (-1 / 4), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 16) globalCoverNode00037 globalCoverNode00040

theorem globalCoverNode00042 : (⟨(-15 / 8), (-7 / 4), (-1 / 4), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-29 / 16) globalCoverNode00036 globalCoverNode00041

theorem globalCoverNode00043 : (⟨(-15 / 8), (-29 / 16), (-1 / 8), (-1 / 16)⟩ : Rectangle).Covered :=
  globalBox0024 globalRepelling0011

theorem globalCoverNode00044 : (⟨(-15 / 8), (-59 / 32), (-1 / 16), (-1 / 32)⟩ : Rectangle).Covered :=
  globalBox0025 globalRepelling0012

theorem globalCoverNode00045 : (⟨(-15 / 8), (-119 / 64), (-1 / 32), (-1 / 64)⟩ : Rectangle).Covered :=
  globalBox0026 globalRepelling0013

theorem globalCoverNode00046 : (⟨(-15 / 8), (-239 / 128), (-1 / 64), (-1 / 128)⟩ : Rectangle).Covered :=
  globalBox0027 globalRepelling0014

theorem globalCoverNode00047 : (⟨(-15 / 8), (-239 / 128), (-1 / 128), 0⟩ : Rectangle).Covered :=
  globalBox0028 globalRepelling0015

theorem globalCoverNode00048 : (⟨(-15 / 8), (-239 / 128), (-1 / 64), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 128) globalCoverNode00046 globalCoverNode00047

theorem globalCoverNode00049 : (⟨(-239 / 128), (-119 / 64), (-1 / 64), (-1 / 128)⟩ : Rectangle).Covered :=
  globalBox0029 globalRepelling0016

theorem globalCoverNode00050 : (⟨(-239 / 128), (-119 / 64), (-1 / 128), 0⟩ : Rectangle).Covered :=
  globalBox0030 globalRepelling0017

theorem globalCoverNode00051 : (⟨(-239 / 128), (-119 / 64), (-1 / 64), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 128) globalCoverNode00049 globalCoverNode00050

theorem globalCoverNode00052 : (⟨(-15 / 8), (-119 / 64), (-1 / 64), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-239 / 128) globalCoverNode00048 globalCoverNode00051

theorem globalCoverNode00053 : (⟨(-15 / 8), (-119 / 64), (-1 / 32), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 64) globalCoverNode00045 globalCoverNode00052

theorem globalCoverNode00054 : (⟨(-119 / 64), (-59 / 32), (-1 / 32), (-1 / 64)⟩ : Rectangle).Covered :=
  globalBox0031 globalRepelling0018

theorem globalCoverNode00055 : (⟨(-119 / 64), (-237 / 128), (-1 / 64), (-1 / 128)⟩ : Rectangle).Covered :=
  globalBox0032 globalRepelling0019

theorem globalCoverNode00056 : (⟨(-119 / 64), (-475 / 256), (-1 / 128), (-1 / 256)⟩ : Rectangle).Covered :=
  globalBox0033 globalRepelling0020

theorem globalCoverNode00057 : (⟨(-119 / 64), (-475 / 256), (-1 / 256), 0⟩ : Rectangle).Covered :=
  globalBox0034 globalRepelling0021

theorem globalCoverNode00058 : (⟨(-119 / 64), (-475 / 256), (-1 / 128), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 256) globalCoverNode00056 globalCoverNode00057

theorem globalCoverNode00059 : (⟨(-475 / 256), (-237 / 128), (-1 / 128), (-1 / 256)⟩ : Rectangle).Covered :=
  globalBox0035 globalRepelling0022

theorem globalCoverNode00060 : (⟨(-475 / 256), (-237 / 128), (-1 / 256), 0⟩ : Rectangle).Covered :=
  globalBox0036 globalRepelling0023

theorem globalCoverNode00061 : (⟨(-475 / 256), (-237 / 128), (-1 / 128), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 256) globalCoverNode00059 globalCoverNode00060

theorem globalCoverNode00062 : (⟨(-119 / 64), (-237 / 128), (-1 / 128), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-475 / 256) globalCoverNode00058 globalCoverNode00061

theorem globalCoverNode00063 : (⟨(-119 / 64), (-237 / 128), (-1 / 64), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 128) globalCoverNode00055 globalCoverNode00062

theorem globalCoverNode00064 : (⟨(-237 / 128), (-59 / 32), (-1 / 64), (-1 / 128)⟩ : Rectangle).Covered :=
  globalBox0037 globalRepelling0024

theorem globalCoverNode00065 : (⟨(-237 / 128), (-473 / 256), (-1 / 128), (-1 / 256)⟩ : Rectangle).Covered :=
  globalBox0038 globalRepelling0025

theorem globalCoverNode00066 : (⟨(-237 / 128), (-947 / 512), (-1 / 256), (-1 / 512)⟩ : Rectangle).Covered :=
  globalBox0039 globalRepelling0026

theorem globalCoverNode00067 : (⟨(-237 / 128), (-947 / 512), (-1 / 512), 0⟩ : Rectangle).Covered :=
  globalBox0040 globalRepelling0027

theorem globalCoverNode00068 : (⟨(-237 / 128), (-947 / 512), (-1 / 256), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 512) globalCoverNode00066 globalCoverNode00067

theorem globalCoverNode00069 : (⟨(-947 / 512), (-473 / 256), (-1 / 256), (-1 / 512)⟩ : Rectangle).Covered :=
  globalBox0041 globalRepelling0028

theorem globalCoverNode00070 : (⟨(-947 / 512), (-1893 / 1024), (-1 / 512), (-1 / 1024)⟩ : Rectangle).Covered :=
  globalBox0042 globalRepelling0029

theorem globalCoverNode00071 : (⟨(-947 / 512), (-1893 / 1024), (-1 / 1024), 0⟩ : Rectangle).Covered :=
  globalBox0043 globalRepelling0030

theorem globalCoverNode00072 : (⟨(-947 / 512), (-1893 / 1024), (-1 / 512), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 1024) globalCoverNode00070 globalCoverNode00071

theorem globalCoverNode00073 : (⟨(-1893 / 1024), (-473 / 256), (-1 / 512), (-1 / 1024)⟩ : Rectangle).Covered :=
  globalBox0044 globalRepelling0031

theorem globalCoverNode00074 : (⟨(-1893 / 1024), (-473 / 256), (-1 / 1024), 0⟩ : Rectangle).Covered :=
  globalBox0045 globalRepelling0032

theorem globalCoverNode00075 : (⟨(-1893 / 1024), (-473 / 256), (-1 / 512), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 1024) globalCoverNode00073 globalCoverNode00074

theorem globalCoverNode00076 : (⟨(-947 / 512), (-473 / 256), (-1 / 512), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1893 / 1024) globalCoverNode00072 globalCoverNode00075

theorem globalCoverNode00077 : (⟨(-947 / 512), (-473 / 256), (-1 / 256), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 512) globalCoverNode00069 globalCoverNode00076

theorem globalCoverNode00078 : (⟨(-237 / 128), (-473 / 256), (-1 / 256), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-947 / 512) globalCoverNode00068 globalCoverNode00077

theorem globalCoverNode00079 : (⟨(-237 / 128), (-473 / 256), (-1 / 128), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 256) globalCoverNode00065 globalCoverNode00078

theorem globalCoverNode00080 : (⟨(-473 / 256), (-59 / 32), (-1 / 128), (-1 / 256)⟩ : Rectangle).Covered :=
  globalBox0046 globalRepelling0033

theorem globalCoverNode00081 : (⟨(-473 / 256), (-945 / 512), (-1 / 256), (-1 / 512)⟩ : Rectangle).Covered :=
  globalBox0047 globalRepelling0034

theorem globalCoverNode00082 : (⟨(-473 / 256), (-1891 / 1024), (-1 / 512), (-1 / 1024)⟩ : Rectangle).Covered :=
  globalBox0048 globalRepelling0035

theorem globalCoverNode00083 : (⟨(-473 / 256), (-3783 / 2048), (-1 / 1024), (-1 / 2048)⟩ : Rectangle).Covered :=
  globalBox0049 globalRepelling0036

theorem globalCoverNode00084 : (⟨(-473 / 256), (-3783 / 2048), (-1 / 2048), 0⟩ : Rectangle).Covered :=
  globalBox0050 globalRepelling0037

theorem globalCoverNode00085 : (⟨(-473 / 256), (-3783 / 2048), (-1 / 1024), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 2048) globalCoverNode00083 globalCoverNode00084

theorem globalCoverNode00086 : (⟨(-3783 / 2048), (-1891 / 1024), (-1 / 1024), (-1 / 2048)⟩ : Rectangle).Covered :=
  globalBox0051 globalRepelling0038

theorem globalCoverNode00087 : (⟨(-3783 / 2048), (-7565 / 4096), (-1 / 2048), (-1 / 4096)⟩ : Rectangle).Covered :=
  globalBox0052 globalRepelling0039

theorem globalCoverNode00088 : (⟨(-3783 / 2048), (-7565 / 4096), (-1 / 4096), 0⟩ : Rectangle).Covered :=
  globalBox0053 globalRepelling0040

theorem globalCoverNode00089 : (⟨(-3783 / 2048), (-7565 / 4096), (-1 / 2048), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 4096) globalCoverNode00087 globalCoverNode00088

theorem globalCoverNode00090 : (⟨(-7565 / 4096), (-1891 / 1024), (-1 / 2048), (-1 / 4096)⟩ : Rectangle).Covered :=
  globalBox0054 globalRepelling0041

theorem globalCoverNode00091 : (⟨(-7565 / 4096), (-15129 / 8192), (-1 / 4096), (-1 / 8192)⟩ : Rectangle).Covered :=
  globalBox0055 globalRepelling0042

theorem globalCoverNode00092 : (⟨(-7565 / 4096), (-15129 / 8192), (-1 / 8192), 0⟩ : Rectangle).Covered :=
  globalBox0056 globalRepelling0043

theorem globalCoverNode00093 : (⟨(-7565 / 4096), (-15129 / 8192), (-1 / 4096), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 8192) globalCoverNode00091 globalCoverNode00092

theorem globalCoverNode00094 : (⟨(-15129 / 8192), (-1891 / 1024), (-1 / 4096), (-1 / 8192)⟩ : Rectangle).Covered :=
  globalBox0057 globalRepelling0044

theorem globalCoverNode00095 : (⟨(-15129 / 8192), (-30257 / 16384), (-1 / 8192), (-1 / 16384)⟩ : Rectangle).Covered :=
  globalBox0058 globalRepelling0045

theorem globalCoverNode00096 : (⟨(-15129 / 8192), (-30257 / 16384), (-1 / 16384), 0⟩ : Rectangle).Covered :=
  globalBox0059 globalRepelling0046

theorem globalCoverNode00097 : (⟨(-15129 / 8192), (-30257 / 16384), (-1 / 8192), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 16384) globalCoverNode00095 globalCoverNode00096

theorem globalCoverNode00098 : (⟨(-30257 / 16384), (-1891 / 1024), (-1 / 8192), (-1 / 16384)⟩ : Rectangle).Covered :=
  globalBox0060 globalRepelling0047

theorem globalCoverNode00099 : (⟨(-30257 / 16384), (-60513 / 32768), (-1 / 16384), (-1 / 32768)⟩ : Rectangle).Covered :=
  globalBox0061 globalRepelling0048

theorem globalCoverNode00100 : (⟨(-30257 / 16384), (-60513 / 32768), (-1 / 32768), 0⟩ : Rectangle).Covered :=
  globalBox0062 globalRepelling0049

theorem globalCoverNode00101 : (⟨(-30257 / 16384), (-60513 / 32768), (-1 / 16384), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 32768) globalCoverNode00099 globalCoverNode00100

theorem globalCoverNode00102 : (⟨(-60513 / 32768), (-1891 / 1024), (-1 / 16384), (-1 / 32768)⟩ : Rectangle).Covered :=
  globalBox0063 globalRepelling0050

theorem globalCoverNode00103 : (⟨(-60513 / 32768), (-1891 / 1024), (-1 / 32768), 0⟩ : Rectangle).Covered :=
  globalBox0064 globalRepelling0051

theorem globalCoverNode00104 : (⟨(-60513 / 32768), (-1891 / 1024), (-1 / 16384), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 32768) globalCoverNode00102 globalCoverNode00103

theorem globalCoverNode00105 : (⟨(-30257 / 16384), (-1891 / 1024), (-1 / 16384), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-60513 / 32768) globalCoverNode00101 globalCoverNode00104

theorem globalCoverNode00106 : (⟨(-30257 / 16384), (-1891 / 1024), (-1 / 8192), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 16384) globalCoverNode00098 globalCoverNode00105

theorem globalCoverNode00107 : (⟨(-15129 / 8192), (-1891 / 1024), (-1 / 8192), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-30257 / 16384) globalCoverNode00097 globalCoverNode00106

theorem globalCoverNode00108 : (⟨(-15129 / 8192), (-1891 / 1024), (-1 / 4096), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 8192) globalCoverNode00094 globalCoverNode00107

theorem globalCoverNode00109 : (⟨(-7565 / 4096), (-1891 / 1024), (-1 / 4096), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-15129 / 8192) globalCoverNode00093 globalCoverNode00108

theorem globalCoverNode00110 : (⟨(-7565 / 4096), (-1891 / 1024), (-1 / 2048), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 4096) globalCoverNode00090 globalCoverNode00109

theorem globalCoverNode00111 : (⟨(-3783 / 2048), (-1891 / 1024), (-1 / 2048), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-7565 / 4096) globalCoverNode00089 globalCoverNode00110

theorem globalCoverNode00112 : (⟨(-3783 / 2048), (-1891 / 1024), (-1 / 1024), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 2048) globalCoverNode00086 globalCoverNode00111

theorem globalCoverNode00113 : (⟨(-473 / 256), (-1891 / 1024), (-1 / 1024), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3783 / 2048) globalCoverNode00085 globalCoverNode00112

theorem globalCoverNode00114 : (⟨(-473 / 256), (-1891 / 1024), (-1 / 512), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 1024) globalCoverNode00082 globalCoverNode00113

theorem globalCoverNode00115 : (⟨(-1891 / 1024), (-945 / 512), (-1 / 512), (-1 / 1024)⟩ : Rectangle).Covered :=
  globalBox0065 globalRepelling0052

theorem globalCoverNode00116 : (⟨(-1891 / 1024), (-3781 / 2048), (-1 / 1024), (-1 / 2048)⟩ : Rectangle).Covered :=
  globalBox0066 globalRepelling0053

theorem globalCoverNode00117 : (⟨(-1891 / 1024), (-7563 / 4096), (-1 / 2048), (-1 / 4096)⟩ : Rectangle).Covered :=
  globalBox0067 globalRepelling0054

theorem globalCoverNode00118 : (⟨(-1891 / 1024), (-15127 / 8192), (-1 / 4096), (-1 / 8192)⟩ : Rectangle).Covered :=
  globalBox0068 globalRepelling0055

theorem globalCoverNode00119 : (⟨(-1891 / 1024), (-30255 / 16384), (-1 / 8192), (-1 / 16384)⟩ : Rectangle).Covered :=
  globalBox0069 globalRepelling0056

theorem globalCoverNode00120 : (⟨(-1891 / 1024), (-60511 / 32768), (-1 / 16384), (-1 / 32768)⟩ : Rectangle).Covered :=
  globalBox0070 globalRepelling0057

theorem globalCoverNode00121 : (⟨(-1891 / 1024), (-121023 / 65536), (-1 / 32768), (-1 / 65536)⟩ : Rectangle).Covered :=
  globalBox0071 globalRepelling0058

theorem globalCoverNode00122 : (⟨(-1891 / 1024), (-121023 / 65536), (-1 / 65536), 0⟩ : Rectangle).Covered :=
  globalBox0072 globalRepelling0059

theorem globalCoverNode00123 : (⟨(-1891 / 1024), (-121023 / 65536), (-1 / 32768), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 65536) globalCoverNode00121 globalCoverNode00122

theorem globalCoverNode00124 : (⟨(-121023 / 65536), (-60511 / 32768), (-1 / 32768), (-1 / 65536)⟩ : Rectangle).Covered :=
  globalBox0073 globalRepelling0060

theorem globalCoverNode00125 : (⟨(-121023 / 65536), (-60511 / 32768), (-1 / 65536), 0⟩ : Rectangle).Covered :=
  globalBox0074 globalRepelling0061

theorem globalCoverNode00126 : (⟨(-121023 / 65536), (-60511 / 32768), (-1 / 32768), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 65536) globalCoverNode00124 globalCoverNode00125

theorem globalCoverNode00127 : (⟨(-1891 / 1024), (-60511 / 32768), (-1 / 32768), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-121023 / 65536) globalCoverNode00123 globalCoverNode00126

theorem globalCoverNode00128 : (⟨(-1891 / 1024), (-60511 / 32768), (-1 / 16384), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 32768) globalCoverNode00120 globalCoverNode00127

theorem globalCoverNode00129 : (⟨(-60511 / 32768), (-30255 / 16384), (-1 / 16384), (-1 / 32768)⟩ : Rectangle).Covered :=
  globalBox0075 globalRepelling0062

theorem globalCoverNode00130 : (⟨(-60511 / 32768), (-121021 / 65536), (-1 / 32768), (-1 / 65536)⟩ : Rectangle).Covered :=
  globalBox0076 globalRepelling0063

theorem globalCoverNode00131 : (⟨(-60511 / 32768), (-242043 / 131072), (-1 / 65536), 0⟩ : Rectangle).Covered :=
  globalBox0077 globalNotCommon00

theorem globalCoverNode00132 : (⟨(-242043 / 131072), (-121021 / 65536), (-1 / 65536), 0⟩ : Rectangle).Covered :=
  globalBox0078 globalNotCommon00

theorem globalCoverNode00133 : (⟨(-60511 / 32768), (-121021 / 65536), (-1 / 65536), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-242043 / 131072) globalCoverNode00131 globalCoverNode00132

theorem globalCoverNode00134 : (⟨(-60511 / 32768), (-121021 / 65536), (-1 / 32768), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 65536) globalCoverNode00130 globalCoverNode00133

theorem globalCoverNode00135 : (⟨(-121021 / 65536), (-30255 / 16384), (-1 / 32768), 0⟩ : Rectangle).Covered :=
  globalBox0079 globalNotCommon00

theorem globalCoverNode00136 : (⟨(-60511 / 32768), (-30255 / 16384), (-1 / 32768), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-121021 / 65536) globalCoverNode00134 globalCoverNode00135

theorem globalCoverNode00137 : (⟨(-60511 / 32768), (-30255 / 16384), (-1 / 16384), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 32768) globalCoverNode00129 globalCoverNode00136

theorem globalCoverNode00138 : (⟨(-1891 / 1024), (-30255 / 16384), (-1 / 16384), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-60511 / 32768) globalCoverNode00128 globalCoverNode00137

theorem globalCoverNode00139 : (⟨(-1891 / 1024), (-30255 / 16384), (-1 / 8192), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 16384) globalCoverNode00119 globalCoverNode00138

theorem globalCoverNode00140 : (⟨(-30255 / 16384), (-15127 / 8192), (-1 / 8192), 0⟩ : Rectangle).Covered :=
  globalBox0080 globalNotCommon00

theorem globalCoverNode00141 : (⟨(-1891 / 1024), (-15127 / 8192), (-1 / 8192), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-30255 / 16384) globalCoverNode00139 globalCoverNode00140

theorem globalCoverNode00142 : (⟨(-1891 / 1024), (-15127 / 8192), (-1 / 4096), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 8192) globalCoverNode00118 globalCoverNode00141

theorem globalCoverNode00143 : (⟨(-15127 / 8192), (-7563 / 4096), (-1 / 4096), 0⟩ : Rectangle).Covered :=
  globalBox0081 globalNotCommon00

theorem globalCoverNode00144 : (⟨(-1891 / 1024), (-7563 / 4096), (-1 / 4096), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-15127 / 8192) globalCoverNode00142 globalCoverNode00143

theorem globalCoverNode00145 : (⟨(-1891 / 1024), (-7563 / 4096), (-1 / 2048), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 4096) globalCoverNode00117 globalCoverNode00144

theorem globalCoverNode00146 : (⟨(-7563 / 4096), (-3781 / 2048), (-1 / 2048), 0⟩ : Rectangle).Covered :=
  globalBox0082 globalNotCommon00

theorem globalCoverNode00147 : (⟨(-1891 / 1024), (-3781 / 2048), (-1 / 2048), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-7563 / 4096) globalCoverNode00145 globalCoverNode00146

theorem globalCoverNode00148 : (⟨(-1891 / 1024), (-3781 / 2048), (-1 / 1024), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 2048) globalCoverNode00116 globalCoverNode00147

theorem globalCoverNode00149 : (⟨(-3781 / 2048), (-945 / 512), (-1 / 1024), (-1 / 2048)⟩ : Rectangle).Covered :=
  globalBox0083 globalRepelling0064

theorem globalCoverNode00150 : (⟨(-3781 / 2048), (-7561 / 4096), (-1 / 2048), 0⟩ : Rectangle).Covered :=
  globalBox0084 globalNotCommon00

theorem globalCoverNode00151 : (⟨(-7561 / 4096), (-945 / 512), (-1 / 2048), (-1 / 4096)⟩ : Rectangle).Covered :=
  globalBox0085 globalRepelling0065

theorem globalCoverNode00152 : (⟨(-7561 / 4096), (-945 / 512), (-1 / 4096), 0⟩ : Rectangle).Covered :=
  globalBox0086 globalNotCommon00

theorem globalCoverNode00153 : (⟨(-7561 / 4096), (-945 / 512), (-1 / 2048), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 4096) globalCoverNode00151 globalCoverNode00152

theorem globalCoverNode00154 : (⟨(-3781 / 2048), (-945 / 512), (-1 / 2048), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-7561 / 4096) globalCoverNode00150 globalCoverNode00153

theorem globalCoverNode00155 : (⟨(-3781 / 2048), (-945 / 512), (-1 / 1024), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 2048) globalCoverNode00149 globalCoverNode00154

theorem globalCoverNode00156 : (⟨(-1891 / 1024), (-945 / 512), (-1 / 1024), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3781 / 2048) globalCoverNode00148 globalCoverNode00155

theorem globalCoverNode00157 : (⟨(-1891 / 1024), (-945 / 512), (-1 / 512), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 1024) globalCoverNode00115 globalCoverNode00156

theorem globalCoverNode00158 : (⟨(-473 / 256), (-945 / 512), (-1 / 512), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1891 / 1024) globalCoverNode00114 globalCoverNode00157

theorem globalCoverNode00159 : (⟨(-473 / 256), (-945 / 512), (-1 / 256), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 512) globalCoverNode00081 globalCoverNode00158

theorem globalCoverNode00160 : (⟨(-945 / 512), (-59 / 32), (-1 / 256), (-1 / 512)⟩ : Rectangle).Covered :=
  globalBox0087 globalRepelling0066

theorem globalCoverNode00161 : (⟨(-945 / 512), (-1889 / 1024), (-1 / 512), (-1 / 1024)⟩ : Rectangle).Covered :=
  globalBox0088 globalRepelling0067

theorem globalCoverNode00162 : (⟨(-945 / 512), (-3779 / 2048), (-1 / 1024), (-1 / 2048)⟩ : Rectangle).Covered :=
  globalBox0089 globalRepelling0068

theorem globalCoverNode00163 : (⟨(-945 / 512), (-3779 / 2048), (-1 / 2048), 0⟩ : Rectangle).Covered :=
  globalBox0090 globalRepelling0069

theorem globalCoverNode00164 : (⟨(-945 / 512), (-3779 / 2048), (-1 / 1024), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 2048) globalCoverNode00162 globalCoverNode00163

theorem globalCoverNode00165 : (⟨(-3779 / 2048), (-1889 / 1024), (-1 / 1024), (-1 / 2048)⟩ : Rectangle).Covered :=
  globalBox0091 globalRepelling0070

theorem globalCoverNode00166 : (⟨(-3779 / 2048), (-1889 / 1024), (-1 / 2048), 0⟩ : Rectangle).Covered :=
  globalBox0092 globalRepelling0071

theorem globalCoverNode00167 : (⟨(-3779 / 2048), (-1889 / 1024), (-1 / 1024), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 2048) globalCoverNode00165 globalCoverNode00166

theorem globalCoverNode00168 : (⟨(-945 / 512), (-1889 / 1024), (-1 / 1024), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3779 / 2048) globalCoverNode00164 globalCoverNode00167

theorem globalCoverNode00169 : (⟨(-945 / 512), (-1889 / 1024), (-1 / 512), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 1024) globalCoverNode00161 globalCoverNode00168

theorem globalCoverNode00170 : (⟨(-1889 / 1024), (-59 / 32), (-1 / 512), (-1 / 1024)⟩ : Rectangle).Covered :=
  globalBox0093 globalRepelling0072

theorem globalCoverNode00171 : (⟨(-1889 / 1024), (-59 / 32), (-1 / 1024), 0⟩ : Rectangle).Covered :=
  globalBox0094 globalRepelling0073

theorem globalCoverNode00172 : (⟨(-1889 / 1024), (-59 / 32), (-1 / 512), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 1024) globalCoverNode00170 globalCoverNode00171

theorem globalCoverNode00173 : (⟨(-945 / 512), (-59 / 32), (-1 / 512), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1889 / 1024) globalCoverNode00169 globalCoverNode00172

theorem globalCoverNode00174 : (⟨(-945 / 512), (-59 / 32), (-1 / 256), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 512) globalCoverNode00160 globalCoverNode00173

theorem globalCoverNode00175 : (⟨(-473 / 256), (-59 / 32), (-1 / 256), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-945 / 512) globalCoverNode00159 globalCoverNode00174

theorem globalCoverNode00176 : (⟨(-473 / 256), (-59 / 32), (-1 / 128), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 256) globalCoverNode00080 globalCoverNode00175

theorem globalCoverNode00177 : (⟨(-237 / 128), (-59 / 32), (-1 / 128), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-473 / 256) globalCoverNode00079 globalCoverNode00176

theorem globalCoverNode00178 : (⟨(-237 / 128), (-59 / 32), (-1 / 64), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 128) globalCoverNode00064 globalCoverNode00177

theorem globalCoverNode00179 : (⟨(-119 / 64), (-59 / 32), (-1 / 64), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-237 / 128) globalCoverNode00063 globalCoverNode00178

theorem globalCoverNode00180 : (⟨(-119 / 64), (-59 / 32), (-1 / 32), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 64) globalCoverNode00054 globalCoverNode00179

theorem globalCoverNode00181 : (⟨(-15 / 8), (-59 / 32), (-1 / 32), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-119 / 64) globalCoverNode00053 globalCoverNode00180

theorem globalCoverNode00182 : (⟨(-15 / 8), (-59 / 32), (-1 / 16), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 32) globalCoverNode00044 globalCoverNode00181

theorem globalCoverNode00183 : (⟨(-59 / 32), (-29 / 16), (-1 / 16), (-1 / 32)⟩ : Rectangle).Covered :=
  globalBox0095 globalRepelling0074

theorem globalCoverNode00184 : (⟨(-59 / 32), (-117 / 64), (-1 / 32), (-1 / 64)⟩ : Rectangle).Covered :=
  globalBox0096 globalRepelling0075

theorem globalCoverNode00185 : (⟨(-59 / 32), (-235 / 128), (-1 / 64), (-1 / 128)⟩ : Rectangle).Covered :=
  globalBox0097 globalRepelling0076

theorem globalCoverNode00186 : (⟨(-59 / 32), (-471 / 256), (-1 / 128), (-1 / 256)⟩ : Rectangle).Covered :=
  globalBox0098 globalRepelling0077

theorem globalCoverNode00187 : (⟨(-59 / 32), (-943 / 512), (-1 / 256), (-1 / 512)⟩ : Rectangle).Covered :=
  globalBox0099 globalRepelling0078

theorem globalCoverNode00188 : (⟨(-59 / 32), (-943 / 512), (-1 / 512), 0⟩ : Rectangle).Covered :=
  globalBox0100 globalRepelling0079

theorem globalCoverNode00189 : (⟨(-59 / 32), (-943 / 512), (-1 / 256), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 512) globalCoverNode00187 globalCoverNode00188

theorem globalCoverNode00190 : (⟨(-943 / 512), (-471 / 256), (-1 / 256), (-1 / 512)⟩ : Rectangle).Covered :=
  globalBox0101 globalRepelling0080

theorem globalCoverNode00191 : (⟨(-943 / 512), (-471 / 256), (-1 / 512), 0⟩ : Rectangle).Covered :=
  globalBox0102 globalRepelling0081

theorem globalCoverNode00192 : (⟨(-943 / 512), (-471 / 256), (-1 / 256), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 512) globalCoverNode00190 globalCoverNode00191

theorem globalCoverNode00193 : (⟨(-59 / 32), (-471 / 256), (-1 / 256), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-943 / 512) globalCoverNode00189 globalCoverNode00192

theorem globalCoverNode00194 : (⟨(-59 / 32), (-471 / 256), (-1 / 128), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 256) globalCoverNode00186 globalCoverNode00193

theorem globalCoverNode00195 : (⟨(-471 / 256), (-235 / 128), (-1 / 128), (-1 / 256)⟩ : Rectangle).Covered :=
  globalBox0103 globalRepelling0082

theorem globalCoverNode00196 : (⟨(-471 / 256), (-235 / 128), (-1 / 256), 0⟩ : Rectangle).Covered :=
  globalBox0104 globalRepelling0083

theorem globalCoverNode00197 : (⟨(-471 / 256), (-235 / 128), (-1 / 128), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 256) globalCoverNode00195 globalCoverNode00196

theorem globalCoverNode00198 : (⟨(-59 / 32), (-235 / 128), (-1 / 128), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-471 / 256) globalCoverNode00194 globalCoverNode00197

theorem globalCoverNode00199 : (⟨(-59 / 32), (-235 / 128), (-1 / 64), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 128) globalCoverNode00185 globalCoverNode00198

theorem globalCoverNode00200 : (⟨(-235 / 128), (-117 / 64), (-1 / 64), (-1 / 128)⟩ : Rectangle).Covered :=
  globalBox0105 globalRepelling0084

theorem globalCoverNode00201 : (⟨(-235 / 128), (-117 / 64), (-1 / 128), 0⟩ : Rectangle).Covered :=
  globalBox0106 globalRepelling0085

theorem globalCoverNode00202 : (⟨(-235 / 128), (-117 / 64), (-1 / 64), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 128) globalCoverNode00200 globalCoverNode00201

theorem globalCoverNode00203 : (⟨(-59 / 32), (-117 / 64), (-1 / 64), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-235 / 128) globalCoverNode00199 globalCoverNode00202

theorem globalCoverNode00204 : (⟨(-59 / 32), (-117 / 64), (-1 / 32), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 64) globalCoverNode00184 globalCoverNode00203

theorem globalCoverNode00205 : (⟨(-117 / 64), (-29 / 16), (-1 / 32), (-1 / 64)⟩ : Rectangle).Covered :=
  globalBox0107 globalRepelling0086

theorem globalCoverNode00206 : (⟨(-117 / 64), (-29 / 16), (-1 / 64), 0⟩ : Rectangle).Covered :=
  globalBox0108 globalRepelling0087

theorem globalCoverNode00207 : (⟨(-117 / 64), (-29 / 16), (-1 / 32), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 64) globalCoverNode00205 globalCoverNode00206

theorem globalCoverNode00208 : (⟨(-59 / 32), (-29 / 16), (-1 / 32), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-117 / 64) globalCoverNode00204 globalCoverNode00207

theorem globalCoverNode00209 : (⟨(-59 / 32), (-29 / 16), (-1 / 16), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 32) globalCoverNode00183 globalCoverNode00208

theorem globalCoverNode00210 : (⟨(-15 / 8), (-29 / 16), (-1 / 16), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-59 / 32) globalCoverNode00182 globalCoverNode00209

theorem globalCoverNode00211 : (⟨(-15 / 8), (-29 / 16), (-1 / 8), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 16) globalCoverNode00043 globalCoverNode00210

theorem globalCoverNode00212 : (⟨(-29 / 16), (-7 / 4), (-1 / 8), (-1 / 16)⟩ : Rectangle).Covered :=
  globalBox0109 globalRepelling0088

theorem globalCoverNode00213 : (⟨(-29 / 16), (-57 / 32), (-1 / 16), (-1 / 32)⟩ : Rectangle).Covered :=
  globalBox0110 globalRepelling0089

theorem globalCoverNode00214 : (⟨(-29 / 16), (-57 / 32), (-1 / 32), 0⟩ : Rectangle).Covered :=
  globalBox0111 globalRepelling0090

theorem globalCoverNode00215 : (⟨(-29 / 16), (-57 / 32), (-1 / 16), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 32) globalCoverNode00213 globalCoverNode00214

theorem globalCoverNode00216 : (⟨(-57 / 32), (-7 / 4), (-1 / 16), (-1 / 32)⟩ : Rectangle).Covered :=
  globalBox0112 globalRepelling0091

theorem globalCoverNode00217 : (⟨(-57 / 32), (-7 / 4), (-1 / 32), 0⟩ : Rectangle).Covered :=
  globalBox0113 globalRepelling0092

theorem globalCoverNode00218 : (⟨(-57 / 32), (-7 / 4), (-1 / 16), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 32) globalCoverNode00216 globalCoverNode00217

theorem globalCoverNode00219 : (⟨(-29 / 16), (-7 / 4), (-1 / 16), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-57 / 32) globalCoverNode00215 globalCoverNode00218

theorem globalCoverNode00220 : (⟨(-29 / 16), (-7 / 4), (-1 / 8), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 16) globalCoverNode00212 globalCoverNode00219

theorem globalCoverNode00221 : (⟨(-15 / 8), (-7 / 4), (-1 / 8), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-29 / 16) globalCoverNode00211 globalCoverNode00220

theorem globalCoverNode00222 : (⟨(-15 / 8), (-7 / 4), (-1 / 4), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 8) globalCoverNode00042 globalCoverNode00221

theorem globalCoverNode00223 : (⟨-2, (-7 / 4), (-1 / 4), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-15 / 8) globalCoverNode00033 globalCoverNode00222

theorem globalCoverNode00224 : (⟨-2, (-7 / 4), (-1 / 2), 0⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-1 / 4) globalCoverNode00012 globalCoverNode00223

theorem globalCoverNode00225 : (⟨(-7 / 4), (-13 / 8), (-1 / 2), (-3 / 8)⟩ : Rectangle).Covered :=
  globalBox0114 globalEscape0013

theorem globalCoverNode00226 : (⟨(-7 / 4), (-27 / 16), (-3 / 8), (-1 / 4)⟩ : Rectangle).Covered :=
  globalBox0115 globalEscape0014

theorem globalCoverNode00227 : (⟨(-27 / 16), (-13 / 8), (-3 / 8), (-1 / 4)⟩ : Rectangle).Covered :=
  globalBox0116 globalEscape0015

theorem globalCoverNode00228 : (⟨(-7 / 4), (-13 / 8), (-3 / 8), (-1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-27 / 16) globalCoverNode00226 globalCoverNode00227

theorem globalCoverNode00229 : (⟨(-7 / 4), (-13 / 8), (-1 / 2), (-1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 8) globalCoverNode00225 globalCoverNode00228

theorem globalCoverNode00230 : (⟨(-13 / 8), (-3 / 2), (-1 / 2), (-3 / 8)⟩ : Rectangle).Covered :=
  globalBox0117 globalEscape0016

theorem globalCoverNode00231 : (⟨(-13 / 8), (-3 / 2), (-3 / 8), (-1 / 4)⟩ : Rectangle).Covered :=
  globalBox0118 globalRepelling0093

theorem globalCoverNode00232 : (⟨(-13 / 8), (-3 / 2), (-1 / 2), (-1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 8) globalCoverNode00230 globalCoverNode00231

theorem globalCoverNode00233 : (⟨(-7 / 4), (-3 / 2), (-1 / 2), (-1 / 4)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-13 / 8) globalCoverNode00229 globalCoverNode00232

theorem globalCoverNode00234 : (⟨(-7 / 4), (-27 / 16), (-1 / 4), (-3 / 16)⟩ : Rectangle).Covered :=
  globalBox0119 globalEscape0017

theorem globalCoverNode00235 : (⟨(-7 / 4), (-55 / 32), (-3 / 16), (-1 / 8)⟩ : Rectangle).Covered :=
  globalBox0120 globalEscape0018

theorem globalCoverNode00236 : (⟨(-55 / 32), (-27 / 16), (-3 / 16), (-5 / 32)⟩ : Rectangle).Covered :=
  globalBox0121 globalEscape0019

theorem globalCoverNode00237 : (⟨(-55 / 32), (-27 / 16), (-5 / 32), (-1 / 8)⟩ : Rectangle).Covered :=
  globalBox0122 globalEscape0020

theorem globalCoverNode00238 : (⟨(-55 / 32), (-27 / 16), (-3 / 16), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 32) globalCoverNode00236 globalCoverNode00237

theorem globalCoverNode00239 : (⟨(-7 / 4), (-27 / 16), (-3 / 16), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-55 / 32) globalCoverNode00235 globalCoverNode00238

theorem globalCoverNode00240 : (⟨(-7 / 4), (-27 / 16), (-1 / 4), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 16) globalCoverNode00234 globalCoverNode00239

theorem globalCoverNode00241 : (⟨(-27 / 16), (-13 / 8), (-1 / 4), (-3 / 16)⟩ : Rectangle).Covered :=
  globalBox0123 globalEscape0021

theorem globalCoverNode00242 : (⟨(-27 / 16), (-53 / 32), (-3 / 16), (-5 / 32)⟩ : Rectangle).Covered :=
  globalBox0124 globalEscape0022

theorem globalCoverNode00243 : (⟨(-27 / 16), (-53 / 32), (-5 / 32), (-1 / 8)⟩ : Rectangle).Covered :=
  globalBox0125 globalEscape0023

theorem globalCoverNode00244 : (⟨(-27 / 16), (-53 / 32), (-3 / 16), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 32) globalCoverNode00242 globalCoverNode00243

theorem globalCoverNode00245 : (⟨(-53 / 32), (-13 / 8), (-3 / 16), (-5 / 32)⟩ : Rectangle).Covered :=
  globalBox0126 globalEscape0024

theorem globalCoverNode00246 : (⟨(-53 / 32), (-13 / 8), (-5 / 32), (-1 / 8)⟩ : Rectangle).Covered :=
  globalBox0127 globalEscape0025

theorem globalCoverNode00247 : (⟨(-53 / 32), (-13 / 8), (-3 / 16), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 32) globalCoverNode00245 globalCoverNode00246

theorem globalCoverNode00248 : (⟨(-27 / 16), (-13 / 8), (-3 / 16), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-53 / 32) globalCoverNode00244 globalCoverNode00247

theorem globalCoverNode00249 : (⟨(-27 / 16), (-13 / 8), (-1 / 4), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 16) globalCoverNode00241 globalCoverNode00248

theorem globalCoverNode00250 : (⟨(-7 / 4), (-13 / 8), (-1 / 4), (-1 / 8)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-27 / 16) globalCoverNode00240 globalCoverNode00249

theorem globalCoverNode00251 : (⟨(-7 / 4), (-55 / 32), (-1 / 8), (-3 / 32)⟩ : Rectangle).Covered :=
  globalBox0128 globalEscape0026

theorem globalCoverNode00252 : (⟨(-7 / 4), (-55 / 32), (-3 / 32), (-1 / 16)⟩ : Rectangle).Covered :=
  globalBox0129 globalRepelling0094

theorem globalCoverNode00253 : (⟨(-7 / 4), (-55 / 32), (-1 / 8), (-1 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 32) globalCoverNode00251 globalCoverNode00252

theorem globalCoverNode00254 : (⟨(-55 / 32), (-27 / 16), (-1 / 8), (-3 / 32)⟩ : Rectangle).Covered :=
  globalBox0130 globalRepelling0095

theorem globalCoverNode00255 : (⟨(-55 / 32), (-27 / 16), (-3 / 32), (-1 / 16)⟩ : Rectangle).Covered :=
  globalBox0131 globalRepelling0096

end Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover
