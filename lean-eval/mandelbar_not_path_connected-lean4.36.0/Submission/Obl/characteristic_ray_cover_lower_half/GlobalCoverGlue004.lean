import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalBoxBatch004
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalBoxBatch005
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalCoverGlue002
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalCoverGlue003
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalEscapeBatch001
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalEscapeBatch002
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0037
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0038
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0039
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingBatch0040

open Submission.Obl.attachment_periodic_access_height

namespace Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode01024 : (⟨(-1659 / 1024), (-13271 / 8192), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-153 / 8192) globalCoverNode01022 globalCoverNode01023

theorem globalCoverNode01025 : (⟨(-13271 / 8192), (-6635 / 4096), (-77 / 4096), (-153 / 8192)⟩ : Rectangle).Covered :=
  globalBox0520 globalEscape0198

theorem globalCoverNode01026 : (⟨(-13271 / 8192), (-6635 / 4096), (-153 / 8192), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0521 globalEscape0199

theorem globalCoverNode01027 : (⟨(-13271 / 8192), (-6635 / 4096), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-153 / 8192) globalCoverNode01025 globalCoverNode01026

theorem globalCoverNode01028 : (⟨(-1659 / 1024), (-6635 / 4096), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-13271 / 8192) globalCoverNode01024 globalCoverNode01027

theorem globalCoverNode01029 : (⟨(-1659 / 1024), (-6635 / 4096), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-77 / 4096) globalCoverNode01021 globalCoverNode01028

theorem globalCoverNode01030 : (⟨(-6635 / 4096), (-13269 / 8192), (-39 / 2048), (-155 / 8192)⟩ : Rectangle).Covered :=
  globalBox0522 globalEscape0200

theorem globalCoverNode01031 : (⟨(-6635 / 4096), (-13269 / 8192), (-155 / 8192), (-77 / 4096)⟩ : Rectangle).Covered :=
  globalBox0523 globalEscape0201

theorem globalCoverNode01032 : (⟨(-6635 / 4096), (-13269 / 8192), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-155 / 8192) globalCoverNode01030 globalCoverNode01031

theorem globalCoverNode01033 : (⟨(-13269 / 8192), (-3317 / 2048), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  globalBox0524 globalEscape0202

theorem globalCoverNode01034 : (⟨(-6635 / 4096), (-3317 / 2048), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-13269 / 8192) globalCoverNode01032 globalCoverNode01033

theorem globalCoverNode01035 : (⟨(-6635 / 4096), (-13269 / 8192), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0525 globalEscape0203

theorem globalCoverNode01036 : (⟨(-13269 / 8192), (-3317 / 2048), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0526 globalEscape0204

theorem globalCoverNode01037 : (⟨(-6635 / 4096), (-3317 / 2048), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-13269 / 8192) globalCoverNode01035 globalCoverNode01036

theorem globalCoverNode01038 : (⟨(-6635 / 4096), (-3317 / 2048), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-77 / 4096) globalCoverNode01034 globalCoverNode01037

theorem globalCoverNode01039 : (⟨(-1659 / 1024), (-3317 / 2048), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-6635 / 4096) globalCoverNode01029 globalCoverNode01038

theorem globalCoverNode01040 : (⟨(-1659 / 1024), (-3317 / 2048), (-5 / 256), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-39 / 2048) globalCoverNode01014 globalCoverNode01039

theorem globalCoverNode01041 : (⟨(-3317 / 2048), (-6633 / 4096), (-5 / 256), (-79 / 4096)⟩ : Rectangle).Covered :=
  globalBox0527 globalEscape0205

theorem globalCoverNode01042 : (⟨(-3317 / 2048), (-6633 / 4096), (-79 / 4096), (-39 / 2048)⟩ : Rectangle).Covered :=
  globalBox0528 globalEscape0206

theorem globalCoverNode01043 : (⟨(-3317 / 2048), (-6633 / 4096), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-79 / 4096) globalCoverNode01041 globalCoverNode01042

theorem globalCoverNode01044 : (⟨(-6633 / 4096), (-829 / 512), (-5 / 256), (-79 / 4096)⟩ : Rectangle).Covered :=
  globalBox0529 globalEscape0207

theorem globalCoverNode01045 : (⟨(-6633 / 4096), (-829 / 512), (-79 / 4096), (-39 / 2048)⟩ : Rectangle).Covered :=
  globalBox0530 globalEscape0208

theorem globalCoverNode01046 : (⟨(-6633 / 4096), (-829 / 512), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-79 / 4096) globalCoverNode01044 globalCoverNode01045

theorem globalCoverNode01047 : (⟨(-3317 / 2048), (-829 / 512), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-6633 / 4096) globalCoverNode01043 globalCoverNode01046

theorem globalCoverNode01048 : (⟨(-3317 / 2048), (-13267 / 8192), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  globalBox0531 globalEscape0209

theorem globalCoverNode01049 : (⟨(-13267 / 8192), (-6633 / 4096), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  globalBox0532 globalEscape0210

theorem globalCoverNode01050 : (⟨(-3317 / 2048), (-6633 / 4096), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-13267 / 8192) globalCoverNode01048 globalCoverNode01049

theorem globalCoverNode01051 : (⟨(-3317 / 2048), (-13267 / 8192), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0533 globalEscape0211

theorem globalCoverNode01052 : (⟨(-13267 / 8192), (-6633 / 4096), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0534 globalEscape0212

theorem globalCoverNode01053 : (⟨(-3317 / 2048), (-6633 / 4096), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-13267 / 8192) globalCoverNode01051 globalCoverNode01052

theorem globalCoverNode01054 : (⟨(-3317 / 2048), (-6633 / 4096), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-77 / 4096) globalCoverNode01050 globalCoverNode01053

theorem globalCoverNode01055 : (⟨(-6633 / 4096), (-829 / 512), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  globalBox0535 globalEscape0213

theorem globalCoverNode01056 : (⟨(-6633 / 4096), (-829 / 512), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0536 globalEscape0214

theorem globalCoverNode01057 : (⟨(-6633 / 4096), (-829 / 512), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-77 / 4096) globalCoverNode01055 globalCoverNode01056

theorem globalCoverNode01058 : (⟨(-3317 / 2048), (-829 / 512), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-6633 / 4096) globalCoverNode01054 globalCoverNode01057

theorem globalCoverNode01059 : (⟨(-3317 / 2048), (-829 / 512), (-5 / 256), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-39 / 2048) globalCoverNode01047 globalCoverNode01058

theorem globalCoverNode01060 : (⟨(-1659 / 1024), (-829 / 512), (-5 / 256), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3317 / 2048) globalCoverNode01040 globalCoverNode01059

theorem globalCoverNode01061 : (⟨(-1659 / 1024), (-13271 / 8192), (-19 / 1024), (-75 / 4096)⟩ : Rectangle).Covered :=
  globalBox0537 globalEscape0215

theorem globalCoverNode01062 : (⟨(-13271 / 8192), (-6635 / 4096), (-19 / 1024), (-75 / 4096)⟩ : Rectangle).Covered :=
  globalBox0538 globalEscape0216

theorem globalCoverNode01063 : (⟨(-1659 / 1024), (-6635 / 4096), (-19 / 1024), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-13271 / 8192) globalCoverNode01061 globalCoverNode01062

theorem globalCoverNode01064 : (⟨(-1659 / 1024), (-6635 / 4096), (-75 / 4096), (-37 / 2048)⟩ : Rectangle).Covered :=
  globalBox0539 globalRepelling0296

theorem globalCoverNode01065 : (⟨(-1659 / 1024), (-6635 / 4096), (-19 / 1024), (-37 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-75 / 4096) globalCoverNode01063 globalCoverNode01064

theorem globalCoverNode01066 : (⟨(-6635 / 4096), (-13269 / 8192), (-19 / 1024), (-75 / 4096)⟩ : Rectangle).Covered :=
  globalBox0540 globalEscape0217

theorem globalCoverNode01067 : (⟨(-13269 / 8192), (-3317 / 2048), (-19 / 1024), (-75 / 4096)⟩ : Rectangle).Covered :=
  globalBox0541 globalEscape0218

theorem globalCoverNode01068 : (⟨(-6635 / 4096), (-3317 / 2048), (-19 / 1024), (-75 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-13269 / 8192) globalCoverNode01066 globalCoverNode01067

theorem globalCoverNode01069 : (⟨(-6635 / 4096), (-3317 / 2048), (-75 / 4096), (-37 / 2048)⟩ : Rectangle).Covered :=
  globalBox0542 globalRepelling0297

theorem globalCoverNode01070 : (⟨(-6635 / 4096), (-3317 / 2048), (-19 / 1024), (-37 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-75 / 4096) globalCoverNode01068 globalCoverNode01069

theorem globalCoverNode01071 : (⟨(-1659 / 1024), (-3317 / 2048), (-19 / 1024), (-37 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-6635 / 4096) globalCoverNode01065 globalCoverNode01070

theorem globalCoverNode01072 : (⟨(-1659 / 1024), (-3317 / 2048), (-37 / 2048), (-9 / 512)⟩ : Rectangle).Covered :=
  globalBox0543 globalRepelling0298

theorem globalCoverNode01073 : (⟨(-1659 / 1024), (-3317 / 2048), (-19 / 1024), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-37 / 2048) globalCoverNode01071 globalCoverNode01072

theorem globalCoverNode01074 : (⟨(-3317 / 2048), (-6633 / 4096), (-19 / 1024), (-75 / 4096)⟩ : Rectangle).Covered :=
  globalBox0544 globalRepelling0299

theorem globalCoverNode01075 : (⟨(-3317 / 2048), (-6633 / 4096), (-75 / 4096), (-37 / 2048)⟩ : Rectangle).Covered :=
  globalBox0545 globalRepelling0300

theorem globalCoverNode01076 : (⟨(-3317 / 2048), (-6633 / 4096), (-19 / 1024), (-37 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-75 / 4096) globalCoverNode01074 globalCoverNode01075

theorem globalCoverNode01077 : (⟨(-6633 / 4096), (-829 / 512), (-19 / 1024), (-75 / 4096)⟩ : Rectangle).Covered :=
  globalBox0546 globalRepelling0301

theorem globalCoverNode01078 : (⟨(-6633 / 4096), (-829 / 512), (-75 / 4096), (-37 / 2048)⟩ : Rectangle).Covered :=
  globalBox0547 globalRepelling0302

theorem globalCoverNode01079 : (⟨(-6633 / 4096), (-829 / 512), (-19 / 1024), (-37 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-75 / 4096) globalCoverNode01077 globalCoverNode01078

theorem globalCoverNode01080 : (⟨(-3317 / 2048), (-829 / 512), (-19 / 1024), (-37 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-6633 / 4096) globalCoverNode01076 globalCoverNode01079

theorem globalCoverNode01081 : (⟨(-3317 / 2048), (-829 / 512), (-37 / 2048), (-9 / 512)⟩ : Rectangle).Covered :=
  globalBox0548 globalRepelling0303

theorem globalCoverNode01082 : (⟨(-3317 / 2048), (-829 / 512), (-19 / 1024), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-37 / 2048) globalCoverNode01080 globalCoverNode01081

theorem globalCoverNode01083 : (⟨(-1659 / 1024), (-829 / 512), (-19 / 1024), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3317 / 2048) globalCoverNode01073 globalCoverNode01082

theorem globalCoverNode01084 : (⟨(-1659 / 1024), (-829 / 512), (-5 / 256), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-19 / 1024) globalCoverNode01060 globalCoverNode01083

theorem globalCoverNode01085 : (⟨(-415 / 256), (-829 / 512), (-5 / 256), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1659 / 1024) globalCoverNode01007 globalCoverNode01084

theorem globalCoverNode01086 : (⟨(-415 / 256), (-1659 / 1024), (-9 / 512), (-17 / 1024)⟩ : Rectangle).Covered :=
  globalBox0549 globalRepelling0304

theorem globalCoverNode01087 : (⟨(-415 / 256), (-1659 / 1024), (-17 / 1024), (-1 / 64)⟩ : Rectangle).Covered :=
  globalBox0550 globalRepelling0305

theorem globalCoverNode01088 : (⟨(-415 / 256), (-1659 / 1024), (-9 / 512), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-17 / 1024) globalCoverNode01086 globalCoverNode01087

theorem globalCoverNode01089 : (⟨(-1659 / 1024), (-829 / 512), (-9 / 512), (-17 / 1024)⟩ : Rectangle).Covered :=
  globalBox0551 globalRepelling0306

theorem globalCoverNode01090 : (⟨(-1659 / 1024), (-829 / 512), (-17 / 1024), (-1 / 64)⟩ : Rectangle).Covered :=
  globalBox0552 globalRepelling0307

theorem globalCoverNode01091 : (⟨(-1659 / 1024), (-829 / 512), (-9 / 512), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-17 / 1024) globalCoverNode01089 globalCoverNode01090

theorem globalCoverNode01092 : (⟨(-415 / 256), (-829 / 512), (-9 / 512), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1659 / 1024) globalCoverNode01088 globalCoverNode01091

theorem globalCoverNode01093 : (⟨(-415 / 256), (-829 / 512), (-5 / 256), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-9 / 512) globalCoverNode01085 globalCoverNode01092

theorem globalCoverNode01094 : (⟨(-829 / 512), (-6631 / 4096), (-5 / 256), (-79 / 4096)⟩ : Rectangle).Covered :=
  globalBox0553 globalEscape0219

theorem globalCoverNode01095 : (⟨(-829 / 512), (-6631 / 4096), (-79 / 4096), (-39 / 2048)⟩ : Rectangle).Covered :=
  globalBox0554 globalEscape0220

theorem globalCoverNode01096 : (⟨(-829 / 512), (-6631 / 4096), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-79 / 4096) globalCoverNode01094 globalCoverNode01095

theorem globalCoverNode01097 : (⟨(-6631 / 4096), (-3315 / 2048), (-5 / 256), (-79 / 4096)⟩ : Rectangle).Covered :=
  globalBox0555 globalEscape0221

theorem globalCoverNode01098 : (⟨(-6631 / 4096), (-3315 / 2048), (-79 / 4096), (-39 / 2048)⟩ : Rectangle).Covered :=
  globalBox0556 globalEscape0222

theorem globalCoverNode01099 : (⟨(-6631 / 4096), (-3315 / 2048), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-79 / 4096) globalCoverNode01097 globalCoverNode01098

theorem globalCoverNode01100 : (⟨(-829 / 512), (-3315 / 2048), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-6631 / 4096) globalCoverNode01096 globalCoverNode01099

theorem globalCoverNode01101 : (⟨(-829 / 512), (-6631 / 4096), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  globalBox0557 globalEscape0223

theorem globalCoverNode01102 : (⟨(-829 / 512), (-6631 / 4096), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0558 globalEscape0224

theorem globalCoverNode01103 : (⟨(-829 / 512), (-6631 / 4096), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-77 / 4096) globalCoverNode01101 globalCoverNode01102

theorem globalCoverNode01104 : (⟨(-6631 / 4096), (-3315 / 2048), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  globalBox0559 globalEscape0225

theorem globalCoverNode01105 : (⟨(-6631 / 4096), (-3315 / 2048), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0560 globalEscape0226

theorem globalCoverNode01106 : (⟨(-6631 / 4096), (-3315 / 2048), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-77 / 4096) globalCoverNode01104 globalCoverNode01105

theorem globalCoverNode01107 : (⟨(-829 / 512), (-3315 / 2048), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-6631 / 4096) globalCoverNode01103 globalCoverNode01106

theorem globalCoverNode01108 : (⟨(-829 / 512), (-3315 / 2048), (-5 / 256), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-39 / 2048) globalCoverNode01100 globalCoverNode01107

theorem globalCoverNode01109 : (⟨(-3315 / 2048), (-6629 / 4096), (-5 / 256), (-79 / 4096)⟩ : Rectangle).Covered :=
  globalBox0561 globalEscape0227

theorem globalCoverNode01110 : (⟨(-3315 / 2048), (-6629 / 4096), (-79 / 4096), (-39 / 2048)⟩ : Rectangle).Covered :=
  globalBox0562 globalEscape0228

theorem globalCoverNode01111 : (⟨(-3315 / 2048), (-6629 / 4096), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-79 / 4096) globalCoverNode01109 globalCoverNode01110

theorem globalCoverNode01112 : (⟨(-6629 / 4096), (-1657 / 1024), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  globalBox0563 globalEscape0229

theorem globalCoverNode01113 : (⟨(-3315 / 2048), (-1657 / 1024), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-6629 / 4096) globalCoverNode01111 globalCoverNode01112

theorem globalCoverNode01114 : (⟨(-3315 / 2048), (-6629 / 4096), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  globalBox0564 globalEscape0230

theorem globalCoverNode01115 : (⟨(-3315 / 2048), (-6629 / 4096), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0565 globalEscape0231

theorem globalCoverNode01116 : (⟨(-3315 / 2048), (-6629 / 4096), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-77 / 4096) globalCoverNode01114 globalCoverNode01115

theorem globalCoverNode01117 : (⟨(-6629 / 4096), (-1657 / 1024), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  globalBox0566 globalEscape0232

theorem globalCoverNode01118 : (⟨(-6629 / 4096), (-1657 / 1024), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0567 globalEscape0233

theorem globalCoverNode01119 : (⟨(-6629 / 4096), (-1657 / 1024), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-77 / 4096) globalCoverNode01117 globalCoverNode01118

theorem globalCoverNode01120 : (⟨(-3315 / 2048), (-1657 / 1024), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-6629 / 4096) globalCoverNode01116 globalCoverNode01119

theorem globalCoverNode01121 : (⟨(-3315 / 2048), (-1657 / 1024), (-5 / 256), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-39 / 2048) globalCoverNode01113 globalCoverNode01120

theorem globalCoverNode01122 : (⟨(-829 / 512), (-1657 / 1024), (-5 / 256), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3315 / 2048) globalCoverNode01108 globalCoverNode01121

theorem globalCoverNode01123 : (⟨(-829 / 512), (-3315 / 2048), (-19 / 1024), (-37 / 2048)⟩ : Rectangle).Covered :=
  globalBox0568 globalRepelling0308

theorem globalCoverNode01124 : (⟨(-829 / 512), (-3315 / 2048), (-37 / 2048), (-9 / 512)⟩ : Rectangle).Covered :=
  globalBox0569 globalRepelling0309

theorem globalCoverNode01125 : (⟨(-829 / 512), (-3315 / 2048), (-19 / 1024), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-37 / 2048) globalCoverNode01123 globalCoverNode01124

theorem globalCoverNode01126 : (⟨(-3315 / 2048), (-1657 / 1024), (-19 / 1024), (-37 / 2048)⟩ : Rectangle).Covered :=
  globalBox0570 globalRepelling0310

theorem globalCoverNode01127 : (⟨(-3315 / 2048), (-1657 / 1024), (-37 / 2048), (-9 / 512)⟩ : Rectangle).Covered :=
  globalBox0571 globalRepelling0311

theorem globalCoverNode01128 : (⟨(-3315 / 2048), (-1657 / 1024), (-19 / 1024), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-37 / 2048) globalCoverNode01126 globalCoverNode01127

theorem globalCoverNode01129 : (⟨(-829 / 512), (-1657 / 1024), (-19 / 1024), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3315 / 2048) globalCoverNode01125 globalCoverNode01128

theorem globalCoverNode01130 : (⟨(-829 / 512), (-1657 / 1024), (-5 / 256), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-19 / 1024) globalCoverNode01122 globalCoverNode01129

theorem globalCoverNode01131 : (⟨(-1657 / 1024), (-6627 / 4096), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  globalBox0572 globalEscape0234

theorem globalCoverNode01132 : (⟨(-6627 / 4096), (-3313 / 2048), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  globalBox0573 globalEscape0235

theorem globalCoverNode01133 : (⟨(-1657 / 1024), (-3313 / 2048), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-6627 / 4096) globalCoverNode01131 globalCoverNode01132

theorem globalCoverNode01134 : (⟨(-1657 / 1024), (-6627 / 4096), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  globalBox0574 globalEscape0236

theorem globalCoverNode01135 : (⟨(-1657 / 1024), (-6627 / 4096), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0575 globalEscape0237

theorem globalCoverNode01136 : (⟨(-1657 / 1024), (-6627 / 4096), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-77 / 4096) globalCoverNode01134 globalCoverNode01135

theorem globalCoverNode01137 : (⟨(-6627 / 4096), (-3313 / 2048), (-39 / 2048), (-77 / 4096)⟩ : Rectangle).Covered :=
  globalBox0576 globalEscape0238

theorem globalCoverNode01138 : (⟨(-6627 / 4096), (-3313 / 2048), (-77 / 4096), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0577 globalEscape0239

theorem globalCoverNode01139 : (⟨(-6627 / 4096), (-3313 / 2048), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-77 / 4096) globalCoverNode01137 globalCoverNode01138

theorem globalCoverNode01140 : (⟨(-1657 / 1024), (-3313 / 2048), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-6627 / 4096) globalCoverNode01136 globalCoverNode01139

theorem globalCoverNode01141 : (⟨(-1657 / 1024), (-3313 / 2048), (-5 / 256), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-39 / 2048) globalCoverNode01133 globalCoverNode01140

theorem globalCoverNode01142 : (⟨(-3313 / 2048), (-6625 / 4096), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  globalBox0578 globalEscape0240

theorem globalCoverNode01143 : (⟨(-6625 / 4096), (-207 / 128), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  globalBox0579 globalEscape0241

theorem globalCoverNode01144 : (⟨(-3313 / 2048), (-207 / 128), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-6625 / 4096) globalCoverNode01142 globalCoverNode01143

theorem globalCoverNode01145 : (⟨(-3313 / 2048), (-207 / 128), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0580 globalRepelling0312

theorem globalCoverNode01146 : (⟨(-3313 / 2048), (-207 / 128), (-5 / 256), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-39 / 2048) globalCoverNode01144 globalCoverNode01145

theorem globalCoverNode01147 : (⟨(-1657 / 1024), (-207 / 128), (-5 / 256), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3313 / 2048) globalCoverNode01141 globalCoverNode01146

theorem globalCoverNode01148 : (⟨(-1657 / 1024), (-207 / 128), (-19 / 1024), (-9 / 512)⟩ : Rectangle).Covered :=
  globalBox0581 globalRepelling0313

theorem globalCoverNode01149 : (⟨(-1657 / 1024), (-207 / 128), (-5 / 256), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-19 / 1024) globalCoverNode01147 globalCoverNode01148

theorem globalCoverNode01150 : (⟨(-829 / 512), (-207 / 128), (-5 / 256), (-9 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1657 / 1024) globalCoverNode01130 globalCoverNode01149

theorem globalCoverNode01151 : (⟨(-829 / 512), (-207 / 128), (-9 / 512), (-1 / 64)⟩ : Rectangle).Covered :=
  globalBox0582 globalRepelling0314

theorem globalCoverNode01152 : (⟨(-829 / 512), (-207 / 128), (-5 / 256), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-9 / 512) globalCoverNode01150 globalCoverNode01151

theorem globalCoverNode01153 : (⟨(-415 / 256), (-207 / 128), (-5 / 256), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-829 / 512) globalCoverNode01093 globalCoverNode01152

theorem globalCoverNode01154 : (⟨(-415 / 256), (-207 / 128), (-3 / 128), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-5 / 256) globalCoverNode00874 globalCoverNode01153

theorem globalCoverNode01155 : (⟨(-13 / 8), (-207 / 128), (-3 / 128), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-415 / 256) globalCoverNode00823 globalCoverNode01154

theorem globalCoverNode01156 : (⟨(-13 / 8), (-207 / 128), (-1 / 32), (-1 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-3 / 128) globalCoverNode00528 globalCoverNode01155

theorem globalCoverNode01157 : (⟨(-207 / 128), (-827 / 512), (-1 / 32), (-15 / 512)⟩ : Rectangle).Covered :=
  globalBox0583 globalEscape0242

theorem globalCoverNode01158 : (⟨(-207 / 128), (-827 / 512), (-15 / 512), (-7 / 256)⟩ : Rectangle).Covered :=
  globalBox0584 globalRepelling0315

theorem globalCoverNode01159 : (⟨(-207 / 128), (-827 / 512), (-1 / 32), (-7 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-15 / 512) globalCoverNode01157 globalCoverNode01158

theorem globalCoverNode01160 : (⟨(-827 / 512), (-413 / 256), (-1 / 32), (-15 / 512)⟩ : Rectangle).Covered :=
  globalBox0585 globalEscape0243

theorem globalCoverNode01161 : (⟨(-827 / 512), (-413 / 256), (-15 / 512), (-7 / 256)⟩ : Rectangle).Covered :=
  globalBox0586 globalRepelling0316

theorem globalCoverNode01162 : (⟨(-827 / 512), (-413 / 256), (-1 / 32), (-7 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-15 / 512) globalCoverNode01160 globalCoverNode01161

theorem globalCoverNode01163 : (⟨(-207 / 128), (-413 / 256), (-1 / 32), (-7 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-827 / 512) globalCoverNode01159 globalCoverNode01162

theorem globalCoverNode01164 : (⟨(-207 / 128), (-827 / 512), (-7 / 256), (-13 / 512)⟩ : Rectangle).Covered :=
  globalBox0587 globalRepelling0317

theorem globalCoverNode01165 : (⟨(-207 / 128), (-827 / 512), (-13 / 512), (-3 / 128)⟩ : Rectangle).Covered :=
  globalBox0588 globalRepelling0318

theorem globalCoverNode01166 : (⟨(-207 / 128), (-827 / 512), (-7 / 256), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-13 / 512) globalCoverNode01164 globalCoverNode01165

theorem globalCoverNode01167 : (⟨(-827 / 512), (-413 / 256), (-7 / 256), (-13 / 512)⟩ : Rectangle).Covered :=
  globalBox0589 globalRepelling0319

theorem globalCoverNode01168 : (⟨(-827 / 512), (-1653 / 1024), (-13 / 512), (-25 / 1024)⟩ : Rectangle).Covered :=
  globalBox0590 globalEscape0244

theorem globalCoverNode01169 : (⟨(-827 / 512), (-1653 / 1024), (-25 / 1024), (-3 / 128)⟩ : Rectangle).Covered :=
  globalBox0591 globalRepelling0320

theorem globalCoverNode01170 : (⟨(-827 / 512), (-1653 / 1024), (-13 / 512), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-25 / 1024) globalCoverNode01168 globalCoverNode01169

theorem globalCoverNode01171 : (⟨(-1653 / 1024), (-413 / 256), (-13 / 512), (-25 / 1024)⟩ : Rectangle).Covered :=
  globalBox0592 globalEscape0245

theorem globalCoverNode01172 : (⟨(-1653 / 1024), (-413 / 256), (-25 / 1024), (-3 / 128)⟩ : Rectangle).Covered :=
  globalBox0593 globalEscape0246

theorem globalCoverNode01173 : (⟨(-1653 / 1024), (-413 / 256), (-13 / 512), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-25 / 1024) globalCoverNode01171 globalCoverNode01172

theorem globalCoverNode01174 : (⟨(-827 / 512), (-413 / 256), (-13 / 512), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1653 / 1024) globalCoverNode01170 globalCoverNode01173

theorem globalCoverNode01175 : (⟨(-827 / 512), (-413 / 256), (-7 / 256), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-13 / 512) globalCoverNode01167 globalCoverNode01174

theorem globalCoverNode01176 : (⟨(-207 / 128), (-413 / 256), (-7 / 256), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-827 / 512) globalCoverNode01166 globalCoverNode01175

theorem globalCoverNode01177 : (⟨(-207 / 128), (-413 / 256), (-1 / 32), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7 / 256) globalCoverNode01163 globalCoverNode01176

theorem globalCoverNode01178 : (⟨(-413 / 256), (-825 / 512), (-1 / 32), (-15 / 512)⟩ : Rectangle).Covered :=
  globalBox0594 globalEscape0247

theorem globalCoverNode01179 : (⟨(-413 / 256), (-825 / 512), (-15 / 512), (-7 / 256)⟩ : Rectangle).Covered :=
  globalBox0595 globalEscape0248

theorem globalCoverNode01180 : (⟨(-413 / 256), (-825 / 512), (-1 / 32), (-7 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-15 / 512) globalCoverNode01178 globalCoverNode01179

theorem globalCoverNode01181 : (⟨(-825 / 512), (-103 / 64), (-1 / 32), (-15 / 512)⟩ : Rectangle).Covered :=
  globalBox0596 globalEscape0249

theorem globalCoverNode01182 : (⟨(-825 / 512), (-103 / 64), (-15 / 512), (-7 / 256)⟩ : Rectangle).Covered :=
  globalBox0597 globalEscape0250

theorem globalCoverNode01183 : (⟨(-825 / 512), (-103 / 64), (-1 / 32), (-7 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-15 / 512) globalCoverNode01181 globalCoverNode01182

theorem globalCoverNode01184 : (⟨(-413 / 256), (-103 / 64), (-1 / 32), (-7 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-825 / 512) globalCoverNode01180 globalCoverNode01183

theorem globalCoverNode01185 : (⟨(-413 / 256), (-1651 / 1024), (-7 / 256), (-13 / 512)⟩ : Rectangle).Covered :=
  globalBox0598 globalEscape0251

theorem globalCoverNode01186 : (⟨(-1651 / 1024), (-825 / 512), (-7 / 256), (-13 / 512)⟩ : Rectangle).Covered :=
  globalBox0599 globalEscape0252

theorem globalCoverNode01187 : (⟨(-413 / 256), (-825 / 512), (-7 / 256), (-13 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1651 / 1024) globalCoverNode01185 globalCoverNode01186

theorem globalCoverNode01188 : (⟨(-413 / 256), (-1651 / 1024), (-13 / 512), (-25 / 1024)⟩ : Rectangle).Covered :=
  globalBox0600 globalEscape0253

theorem globalCoverNode01189 : (⟨(-413 / 256), (-1651 / 1024), (-25 / 1024), (-3 / 128)⟩ : Rectangle).Covered :=
  globalBox0601 globalEscape0254

theorem globalCoverNode01190 : (⟨(-413 / 256), (-1651 / 1024), (-13 / 512), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-25 / 1024) globalCoverNode01188 globalCoverNode01189

theorem globalCoverNode01191 : (⟨(-1651 / 1024), (-825 / 512), (-13 / 512), (-3 / 128)⟩ : Rectangle).Covered :=
  globalBox0602 globalEscape0255

theorem globalCoverNode01192 : (⟨(-413 / 256), (-825 / 512), (-13 / 512), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1651 / 1024) globalCoverNode01190 globalCoverNode01191

theorem globalCoverNode01193 : (⟨(-413 / 256), (-825 / 512), (-7 / 256), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-13 / 512) globalCoverNode01187 globalCoverNode01192

theorem globalCoverNode01194 : (⟨(-825 / 512), (-1649 / 1024), (-7 / 256), (-13 / 512)⟩ : Rectangle).Covered :=
  globalBox0603 globalEscape0256

theorem globalCoverNode01195 : (⟨(-1649 / 1024), (-103 / 64), (-7 / 256), (-13 / 512)⟩ : Rectangle).Covered :=
  globalBox0604 globalEscape0257

theorem globalCoverNode01196 : (⟨(-825 / 512), (-103 / 64), (-7 / 256), (-13 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1649 / 1024) globalCoverNode01194 globalCoverNode01195

theorem globalCoverNode01197 : (⟨(-825 / 512), (-1649 / 1024), (-13 / 512), (-3 / 128)⟩ : Rectangle).Covered :=
  globalBox0605 globalEscape0258

theorem globalCoverNode01198 : (⟨(-1649 / 1024), (-103 / 64), (-13 / 512), (-3 / 128)⟩ : Rectangle).Covered :=
  globalBox0606 globalEscape0259

theorem globalCoverNode01199 : (⟨(-825 / 512), (-103 / 64), (-13 / 512), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1649 / 1024) globalCoverNode01197 globalCoverNode01198

theorem globalCoverNode01200 : (⟨(-825 / 512), (-103 / 64), (-7 / 256), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-13 / 512) globalCoverNode01196 globalCoverNode01199

theorem globalCoverNode01201 : (⟨(-413 / 256), (-103 / 64), (-7 / 256), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-825 / 512) globalCoverNode01193 globalCoverNode01200

theorem globalCoverNode01202 : (⟨(-413 / 256), (-103 / 64), (-1 / 32), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-7 / 256) globalCoverNode01184 globalCoverNode01201

theorem globalCoverNode01203 : (⟨(-207 / 128), (-103 / 64), (-1 / 32), (-3 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-413 / 256) globalCoverNode01177 globalCoverNode01202

theorem globalCoverNode01204 : (⟨(-207 / 128), (-1655 / 1024), (-3 / 128), (-23 / 1024)⟩ : Rectangle).Covered :=
  globalBox0607 globalRepelling0321

theorem globalCoverNode01205 : (⟨(-207 / 128), (-1655 / 1024), (-23 / 1024), (-11 / 512)⟩ : Rectangle).Covered :=
  globalBox0608 globalRepelling0322

theorem globalCoverNode01206 : (⟨(-207 / 128), (-1655 / 1024), (-3 / 128), (-11 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-23 / 1024) globalCoverNode01204 globalCoverNode01205

theorem globalCoverNode01207 : (⟨(-1655 / 1024), (-827 / 512), (-3 / 128), (-23 / 1024)⟩ : Rectangle).Covered :=
  globalBox0609 globalRepelling0323

theorem globalCoverNode01208 : (⟨(-1655 / 1024), (-3309 / 2048), (-23 / 1024), (-45 / 2048)⟩ : Rectangle).Covered :=
  globalBox0610 globalEscape0260

theorem globalCoverNode01209 : (⟨(-1655 / 1024), (-3309 / 2048), (-45 / 2048), (-11 / 512)⟩ : Rectangle).Covered :=
  globalBox0611 globalEscape0261

theorem globalCoverNode01210 : (⟨(-1655 / 1024), (-3309 / 2048), (-23 / 1024), (-11 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-45 / 2048) globalCoverNode01208 globalCoverNode01209

theorem globalCoverNode01211 : (⟨(-3309 / 2048), (-827 / 512), (-23 / 1024), (-11 / 512)⟩ : Rectangle).Covered :=
  globalBox0612 globalEscape0262

theorem globalCoverNode01212 : (⟨(-1655 / 1024), (-827 / 512), (-23 / 1024), (-11 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3309 / 2048) globalCoverNode01210 globalCoverNode01211

theorem globalCoverNode01213 : (⟨(-1655 / 1024), (-827 / 512), (-3 / 128), (-11 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-23 / 1024) globalCoverNode01207 globalCoverNode01212

theorem globalCoverNode01214 : (⟨(-207 / 128), (-827 / 512), (-3 / 128), (-11 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1655 / 1024) globalCoverNode01206 globalCoverNode01213

theorem globalCoverNode01215 : (⟨(-207 / 128), (-3311 / 2048), (-11 / 512), (-43 / 2048)⟩ : Rectangle).Covered :=
  globalBox0613 globalEscape0263

theorem globalCoverNode01216 : (⟨(-207 / 128), (-3311 / 2048), (-43 / 2048), (-21 / 1024)⟩ : Rectangle).Covered :=
  globalBox0614 globalEscape0264

theorem globalCoverNode01217 : (⟨(-207 / 128), (-3311 / 2048), (-11 / 512), (-21 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-43 / 2048) globalCoverNode01215 globalCoverNode01216

theorem globalCoverNode01218 : (⟨(-3311 / 2048), (-1655 / 1024), (-11 / 512), (-43 / 2048)⟩ : Rectangle).Covered :=
  globalBox0615 globalEscape0265

theorem globalCoverNode01219 : (⟨(-3311 / 2048), (-1655 / 1024), (-43 / 2048), (-21 / 1024)⟩ : Rectangle).Covered :=
  globalBox0616 globalEscape0266

theorem globalCoverNode01220 : (⟨(-3311 / 2048), (-1655 / 1024), (-11 / 512), (-21 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-43 / 2048) globalCoverNode01218 globalCoverNode01219

theorem globalCoverNode01221 : (⟨(-207 / 128), (-1655 / 1024), (-11 / 512), (-21 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3311 / 2048) globalCoverNode01217 globalCoverNode01220

theorem globalCoverNode01222 : (⟨(-207 / 128), (-3311 / 2048), (-21 / 1024), (-41 / 2048)⟩ : Rectangle).Covered :=
  globalBox0617 globalEscape0267

theorem globalCoverNode01223 : (⟨(-207 / 128), (-3311 / 2048), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  globalBox0618 globalEscape0268

theorem globalCoverNode01224 : (⟨(-207 / 128), (-3311 / 2048), (-21 / 1024), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-41 / 2048) globalCoverNode01222 globalCoverNode01223

theorem globalCoverNode01225 : (⟨(-3311 / 2048), (-1655 / 1024), (-21 / 1024), (-41 / 2048)⟩ : Rectangle).Covered :=
  globalBox0619 globalEscape0269

theorem globalCoverNode01226 : (⟨(-3311 / 2048), (-1655 / 1024), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  globalBox0620 globalEscape0270

theorem globalCoverNode01227 : (⟨(-3311 / 2048), (-1655 / 1024), (-21 / 1024), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-41 / 2048) globalCoverNode01225 globalCoverNode01226

theorem globalCoverNode01228 : (⟨(-207 / 128), (-1655 / 1024), (-21 / 1024), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3311 / 2048) globalCoverNode01224 globalCoverNode01227

theorem globalCoverNode01229 : (⟨(-207 / 128), (-1655 / 1024), (-11 / 512), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-21 / 1024) globalCoverNode01221 globalCoverNode01228

theorem globalCoverNode01230 : (⟨(-1655 / 1024), (-3309 / 2048), (-11 / 512), (-43 / 2048)⟩ : Rectangle).Covered :=
  globalBox0621 globalEscape0271

theorem globalCoverNode01231 : (⟨(-1655 / 1024), (-3309 / 2048), (-43 / 2048), (-21 / 1024)⟩ : Rectangle).Covered :=
  globalBox0622 globalEscape0272

theorem globalCoverNode01232 : (⟨(-1655 / 1024), (-3309 / 2048), (-11 / 512), (-21 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-43 / 2048) globalCoverNode01230 globalCoverNode01231

theorem globalCoverNode01233 : (⟨(-3309 / 2048), (-827 / 512), (-11 / 512), (-43 / 2048)⟩ : Rectangle).Covered :=
  globalBox0623 globalEscape0273

theorem globalCoverNode01234 : (⟨(-3309 / 2048), (-827 / 512), (-43 / 2048), (-21 / 1024)⟩ : Rectangle).Covered :=
  globalBox0624 globalEscape0274

theorem globalCoverNode01235 : (⟨(-3309 / 2048), (-827 / 512), (-11 / 512), (-21 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-43 / 2048) globalCoverNode01233 globalCoverNode01234

theorem globalCoverNode01236 : (⟨(-1655 / 1024), (-827 / 512), (-11 / 512), (-21 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3309 / 2048) globalCoverNode01232 globalCoverNode01235

theorem globalCoverNode01237 : (⟨(-1655 / 1024), (-3309 / 2048), (-21 / 1024), (-41 / 2048)⟩ : Rectangle).Covered :=
  globalBox0625 globalEscape0275

theorem globalCoverNode01238 : (⟨(-1655 / 1024), (-3309 / 2048), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  globalBox0626 globalEscape0276

theorem globalCoverNode01239 : (⟨(-1655 / 1024), (-3309 / 2048), (-21 / 1024), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-41 / 2048) globalCoverNode01237 globalCoverNode01238

theorem globalCoverNode01240 : (⟨(-3309 / 2048), (-827 / 512), (-21 / 1024), (-41 / 2048)⟩ : Rectangle).Covered :=
  globalBox0627 globalEscape0277

theorem globalCoverNode01241 : (⟨(-3309 / 2048), (-827 / 512), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  globalBox0628 globalEscape0278

theorem globalCoverNode01242 : (⟨(-3309 / 2048), (-827 / 512), (-21 / 1024), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-41 / 2048) globalCoverNode01240 globalCoverNode01241

theorem globalCoverNode01243 : (⟨(-1655 / 1024), (-827 / 512), (-21 / 1024), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3309 / 2048) globalCoverNode01239 globalCoverNode01242

theorem globalCoverNode01244 : (⟨(-1655 / 1024), (-827 / 512), (-11 / 512), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-21 / 1024) globalCoverNode01236 globalCoverNode01243

theorem globalCoverNode01245 : (⟨(-207 / 128), (-827 / 512), (-11 / 512), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1655 / 1024) globalCoverNode01229 globalCoverNode01244

theorem globalCoverNode01246 : (⟨(-207 / 128), (-827 / 512), (-3 / 128), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-11 / 512) globalCoverNode01214 globalCoverNode01245

theorem globalCoverNode01247 : (⟨(-827 / 512), (-3307 / 2048), (-3 / 128), (-23 / 1024)⟩ : Rectangle).Covered :=
  globalBox0629 globalEscape0279

theorem globalCoverNode01248 : (⟨(-3307 / 2048), (-1653 / 1024), (-3 / 128), (-23 / 1024)⟩ : Rectangle).Covered :=
  globalBox0630 globalEscape0280

theorem globalCoverNode01249 : (⟨(-827 / 512), (-1653 / 1024), (-3 / 128), (-23 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3307 / 2048) globalCoverNode01247 globalCoverNode01248

theorem globalCoverNode01250 : (⟨(-827 / 512), (-3307 / 2048), (-23 / 1024), (-11 / 512)⟩ : Rectangle).Covered :=
  globalBox0631 globalEscape0281

theorem globalCoverNode01251 : (⟨(-3307 / 2048), (-1653 / 1024), (-23 / 1024), (-11 / 512)⟩ : Rectangle).Covered :=
  globalBox0632 globalEscape0282

theorem globalCoverNode01252 : (⟨(-827 / 512), (-1653 / 1024), (-23 / 1024), (-11 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3307 / 2048) globalCoverNode01250 globalCoverNode01251

theorem globalCoverNode01253 : (⟨(-827 / 512), (-1653 / 1024), (-3 / 128), (-11 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-23 / 1024) globalCoverNode01249 globalCoverNode01252

theorem globalCoverNode01254 : (⟨(-1653 / 1024), (-413 / 256), (-3 / 128), (-23 / 1024)⟩ : Rectangle).Covered :=
  globalBox0633 globalEscape0283

theorem globalCoverNode01255 : (⟨(-1653 / 1024), (-413 / 256), (-23 / 1024), (-11 / 512)⟩ : Rectangle).Covered :=
  globalBox0634 globalEscape0284

theorem globalCoverNode01256 : (⟨(-1653 / 1024), (-413 / 256), (-3 / 128), (-11 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-23 / 1024) globalCoverNode01254 globalCoverNode01255

theorem globalCoverNode01257 : (⟨(-827 / 512), (-413 / 256), (-3 / 128), (-11 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1653 / 1024) globalCoverNode01253 globalCoverNode01256

theorem globalCoverNode01258 : (⟨(-827 / 512), (-3307 / 2048), (-11 / 512), (-21 / 1024)⟩ : Rectangle).Covered :=
  globalBox0635 globalEscape0285

theorem globalCoverNode01259 : (⟨(-3307 / 2048), (-1653 / 1024), (-11 / 512), (-21 / 1024)⟩ : Rectangle).Covered :=
  globalBox0636 globalEscape0286

theorem globalCoverNode01260 : (⟨(-827 / 512), (-1653 / 1024), (-11 / 512), (-21 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3307 / 2048) globalCoverNode01258 globalCoverNode01259

theorem globalCoverNode01261 : (⟨(-827 / 512), (-3307 / 2048), (-21 / 1024), (-41 / 2048)⟩ : Rectangle).Covered :=
  globalBox0637 globalEscape0287

theorem globalCoverNode01262 : (⟨(-827 / 512), (-3307 / 2048), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  globalBox0638 globalEscape0288

theorem globalCoverNode01263 : (⟨(-827 / 512), (-3307 / 2048), (-21 / 1024), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-41 / 2048) globalCoverNode01261 globalCoverNode01262

theorem globalCoverNode01264 : (⟨(-3307 / 2048), (-1653 / 1024), (-21 / 1024), (-41 / 2048)⟩ : Rectangle).Covered :=
  globalBox0639 globalEscape0289

theorem globalCoverNode01265 : (⟨(-3307 / 2048), (-1653 / 1024), (-41 / 2048), (-5 / 256)⟩ : Rectangle).Covered :=
  globalBox0640 globalEscape0290

theorem globalCoverNode01266 : (⟨(-3307 / 2048), (-1653 / 1024), (-21 / 1024), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-41 / 2048) globalCoverNode01264 globalCoverNode01265

theorem globalCoverNode01267 : (⟨(-827 / 512), (-1653 / 1024), (-21 / 1024), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3307 / 2048) globalCoverNode01263 globalCoverNode01266

theorem globalCoverNode01268 : (⟨(-827 / 512), (-1653 / 1024), (-11 / 512), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-21 / 1024) globalCoverNode01260 globalCoverNode01267

theorem globalCoverNode01269 : (⟨(-1653 / 1024), (-3305 / 2048), (-11 / 512), (-21 / 1024)⟩ : Rectangle).Covered :=
  globalBox0641 globalEscape0291

theorem globalCoverNode01270 : (⟨(-3305 / 2048), (-413 / 256), (-11 / 512), (-21 / 1024)⟩ : Rectangle).Covered :=
  globalBox0642 globalEscape0292

theorem globalCoverNode01271 : (⟨(-1653 / 1024), (-413 / 256), (-11 / 512), (-21 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-3305 / 2048) globalCoverNode01269 globalCoverNode01270

theorem globalCoverNode01272 : (⟨(-1653 / 1024), (-413 / 256), (-21 / 1024), (-5 / 256)⟩ : Rectangle).Covered :=
  globalBox0643 globalRepelling0324

theorem globalCoverNode01273 : (⟨(-1653 / 1024), (-413 / 256), (-11 / 512), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-21 / 1024) globalCoverNode01271 globalCoverNode01272

theorem globalCoverNode01274 : (⟨(-827 / 512), (-413 / 256), (-11 / 512), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1653 / 1024) globalCoverNode01268 globalCoverNode01273

theorem globalCoverNode01275 : (⟨(-827 / 512), (-413 / 256), (-3 / 128), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-11 / 512) globalCoverNode01257 globalCoverNode01274

theorem globalCoverNode01276 : (⟨(-207 / 128), (-413 / 256), (-3 / 128), (-5 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-827 / 512) globalCoverNode01246 globalCoverNode01275

theorem globalCoverNode01277 : (⟨(-207 / 128), (-3311 / 2048), (-5 / 256), (-39 / 2048)⟩ : Rectangle).Covered :=
  globalBox0644 globalEscape0293

theorem globalCoverNode01278 : (⟨(-207 / 128), (-3311 / 2048), (-39 / 2048), (-19 / 1024)⟩ : Rectangle).Covered :=
  globalBox0645 globalRepelling0325

theorem globalCoverNode01279 : (⟨(-207 / 128), (-3311 / 2048), (-5 / 256), (-19 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (-39 / 2048) globalCoverNode01277 globalCoverNode01278

end Submission.Obl.characteristic_ray_cover_lower_half.GlobalParameterCover
