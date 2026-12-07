-- Adapted from LOT tree conway_knot_not_smoothly_slice, o147/x0352-grouped at a5023b4,
-- Submission/Obl/Piccirillo__conwayClaspSurvivorToUntwistedBand/BandChords/States.lean.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.BandChords.Marks1
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.BandChords.Marks2
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.BandChords.Marks3
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.BandChords.Marks4

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.BandChords

set_option maxRecDepth 131072
set_option maxHeartbeats 0

def frame0 : List (RankedMovie.Mark chart) := [
  r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21,
  r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35, r36, r37, r38, r39, r40, r41, r42, r43,
  r44, r45, r46, r47, r48]

def frame1 : List (RankedMovie.Mark chart) := [
  r47, r106, r52, r51, r103, r102, r50, r49, r90, r100, r99, r98, r97, r96, r93, r92, r91, r89, r72, r71, r21, r70,
  r69, r87, r86, r68, r67, r25, r66, r65, r84, r83, r64, r63, r82, r81, r62, r61, r27, r60, r59, r76, r75, r58,
  r57, r32, r35, r56, r55, r74, r73, r54, r53, r36, r40, r41, r42, r43, r44, r45, r46]

def frame2 : List (RankedMovie.Mark chart) := [
  r155, r163, r162, r161, r160, r159, r158, r157, r154, r118, r120, r117, r153, r152, r74, r73, r142, r151, r150, r149, r148, r147,
  r146, r145, r144, r141, r107, r116, r111, r106, r137, r140, r139, r136, r103, r102, r131, r135, r134, r133, r130, r90, r100, r99,
  r98, r97, r96, r93, r92, r91, r89, r72, r71, r128, r127, r70, r69, r87, r86, r68, r67, r125, r124, r66, r65, r84,
  r83, r64, r63, r82, r81, r62, r61, r122, r121, r60, r59, r76, r75]

def frame3 : List (RankedMovie.Mark chart) := [
  r213, r215, r214, r212, r210, r208, r206, r86, r173, r172, r125, r124, r171, r170, r84, r83, r169, r168, r82, r81, r167, r166,
  r122, r121, r165, r164, r76, r75, r155, r163, r162, r161, r160, r159, r158, r181, r183, r185, r184, r182, r180, r117, r186, r188,
  r190, r192, r194, r196, r198, r200, r204, r205, r203, r201, r199, r197, r195, r193, r191, r189, r187, r152, r74, r73, r142, r151,
  r150, r149, r148, r147, r146, r145, r144, r141, r107, r116, r111, r106, r137, r140, r139, r136, r103, r102, r131, r135, r134, r133,
  r130, r90, r100, r99, r98, r97, r96, r93, r92, r91, r89, r177, r176, r128, r127, r175]

def frame4 : List (RankedMovie.Mark chart) := [
  r254, r256, r255, r223, r222, r220, r218, r216, r214, r212, r210, r208, r206, r86, r173, r172, r125, r124, r171, r170, r84, r83,
  r169, r168, r82, r81, r167, r166, r122, r121, r165, r164, r76, r75, r155, r163, r162, r161, r160, r158, r181, r183, r185, r184,
  r182, r180, r117, r186, r188, r190, r192, r194, r196, r198, r200, r204, r205, r203, r201, r199, r197, r195, r193, r191, r189, r187,
  r152, r74, r73, r142, r151, r150, r149, r147, r146, r145, r144, r141, r107, r116, r111, r106, r137, r140, r139, r136, r103, r102,
  r131, r134, r133, r130, r225, r227, r229, r231, r233, r235, r237, r239, r241, r240, r238, r236, r234, r232, r230, r228, r226, r224,
  r90, r100, r98, r97, r96, r93, r92, r91, r89, r177, r176, r128, r127, r242, r244, r246, r248, r250, r252]

def frame5 : List (RankedMovie.Mark chart) := [
  r152, r280, r74, r266, r268, r272, r273, r269, r267, r149, r147, r146, r145, r144, r141, r107, r116, r111, r106, r137, r140, r139,
  r136, r103, r102, r131, r134, r235, r237, r239, r241, r240, r238, r236, r234, r98, r97, r96, r93, r92, r91, r89, r177, r261,
  r263, r262, r260, r128, r127, r242, r244, r246, r248, r250, r252, r254, r256, r258, r259, r223, r222, r220, r218, r216, r214, r212,
  r210, r208, r206, r274, r276, r278, r279, r277, r172, r125, r124, r171, r170, r84, r83, r169, r168, r82, r81, r167, r166, r122,
  r121, r165, r164, r76, r75, r155, r163, r162, r161, r160, r158, r181, r183, r185, r184, r182, r180, r117, r186, r188, r190, r192,
  r194, r196, r198, r200, r204, r205, r201, r199, r197, r195, r193, r191, r189, r187]

def frame6 : List (RankedMovie.Mark chart) := [
  r294, r296, r295, r293, r291, r289, r287, r164, r76, r75, r155, r163, r162, r161, r160, r158, r181, r183, r185, r184, r204, r205,
  r285, r284, r272, r273, r269, r267, r149, r147, r146, r145, r144, r141, r107, r116, r111, r106, r137, r140, r139, r136, r103, r102,
  r131, r235, r237, r241, r240, r236, r234, r98, r97, r96, r93, r92, r91, r89, r177, r261, r263, r262, r258, r259, r223, r222,
  r278, r279, r277, r172, r125, r124, r171, r170, r84, r83, r169, r168, r82, r81, r167, r166, r122, r286, r288, r290, r292]

def frame7 : List (RankedMovie.Mark chart) := [
  r339, r241, r240, r236, r234, r93, r92, r91, r89, r177, r261, r263, r262, r258, r259, r223, r222, r278, r279, r277, r172, r125,
  r124, r171, r325, r327, r329, r331, r330, r318, r320, r322, r323, r319, r317, r315, r313, r168, r82, r81, r167, r166, r122, r286,
  r288, r290, r292, r294, r296, r298, r300, r302, r304, r306, r308, r309, r307, r305, r303, r301, r299, r297, r295, r293, r291, r289,
  r287, r164, r76, r75, r155, r163, r162, r161, r160, r158, r181, r183, r185, r184, r204, r205, r285, r284, r272, r273, r269, r267,
  r149, r147, r146, r145, r144, r141, r107, r116, r111, r106, r137, r140, r139, r136, r103, r332, r334, r336, r338]

def frame8 : List (RankedMovie.Mark chart) := [
  r366, r75, r155, r163, r162, r161, r160, r158, r181, r183, r185, r184, r204, r205, r285, r284, r272, r273, r269, r267, r149, r147,
  r146, r145, r144, r141, r107, r116, r111, r106, r137, r140, r139, r351, r355, r354, r338, r340, r341, r241, r240, r348, r349, r263,
  r262, r258, r259, r223, r222, r278, r279, r361, r360, r356, r124, r171, r325, r327, r329, r331, r330, r318, r320, r322, r323, r319,
  r317, r315, r313, r168, r82, r81, r167, r166, r122, r286, r288, r290, r292, r294, r296, r298, r300, r302, r304, r306, r308, r309,
  r307, r305, r303, r301, r299, r297, r295, r367]

def frame9 : List (RankedMovie.Mark chart) := [
  r403, r331, r330, r318, r322, r323, r319, r317, r315, r313, r168, r82, r81, r167, r166, r122, r300, r302, r304, r306, r308, r309,
  r377, r376, r374, r370, r368, r75, r155, r163, r161, r160, r158, r181, r183, r185, r184, r204, r205, r285, r284, r272, r273, r269,
  r267, r149, r147, r146, r387, r389, r391, r393, r395, r397, r399, r398, r396, r394, r392, r390, r388, r386, r380, r382, r383, r381,
  r379, r140, r139, r351, r355, r354, r338, r340, r341, r241, r240, r348, r349, r263, r262, r258, r259, r223, r222, r278, r279, r361,
  r360, r400, r402]

def frame10 : List (RankedMovie.Mark chart) := [
  r376, r436, r437, r185, r184, r204, r205, r285, r284, r272, r273, r395, r397, r399, r398, r396, r394, r392, r382, r383, r355, r354,
  r338, r340, r341, r241, r240, r348, r349, r263, r262, r258, r259, r223, r222, r278, r279, r361, r360, r402, r403, r331, r330, r318,
  r322, r323, r417, r416, r414, r412, r410, r406, r404, r81, r167, r431, r430, r428, r426, r424, r422, r420, r418, r122, r300, r302,
  r306, r308, r309, r377]

def frame11 : List (RankedMovie.Mark chart) := [
  r416, r438, r439, r431, r430, r308, r309, r377, r376, r436, r437, r185, r184, r204, r205, r285, r284, r272, r273, r399, r398, r382,
  r383, r355, r354, r340, r341, r241, r240, r348, r349, r263, r262, r258, r259, r223, r222, r278, r279, r361, r360, r402, r403, r331,
  r330, r322, r323, r417]

def state0 := frame0.map RankedMovie.Mark.vertex

def chords := frame11.map RankedMovie.Mark.vertex

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.BandChords
