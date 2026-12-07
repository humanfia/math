-- Adapted from LOT tree conway_knot_not_smoothly_slice, o147/x0352-grouped at a5023b4,
-- Submission/Obl/Piccirillo__conwayClaspSurvivorToUntwistedBand/SurvivorChords/States.lean.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.SurvivorChords.Marks1
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.SurvivorChords.Marks2
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.SurvivorChords.Marks3
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.SurvivorChords.Marks4

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.SurvivorChords

set_option maxRecDepth 131072
set_option maxHeartbeats 0

def frame0 : List (RankedMovie.Mark chart) := [
  r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21,
  r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35, r36, r37, r38, r39, r40, r41, r42, r43,
  r44, r45, r46, r47, r48, r49, r50, r51, r52, r53, r54, r55, r56, r57, r58, r59, r60, r61, r62, r63, r64, r65,
  r66, r67, r68, r69, r70, r71, r72, r73, r74, r75, r76, r77]

def frame1 : List (RankedMovie.Mark chart) := [
  r115, r116, r10, r11, r13, r114, r94, r95, r14, r15, r19, r96, r97, r20, r98, r99, r23, r24, r100, r101, r25, r28,
  r29, r30, r31, r32, r33, r34, r36, r39, r78, r79, r42, r43, r44, r45, r46, r80, r81, r50, r51, r53, r54, r55,
  r56, r60, r61, r82, r83, r102, r103, r84, r85, r68, r86, r87, r105, r106, r88, r89, r77, r90, r91, r109, r112, r110,
  r92, r93, r113]

def frame2 : List (RankedMovie.Mark chart) := [
  r89, r155, r77, r90, r91, r109, r112, r110, r92, r93, r113, r116, r114, r94, r95, r14, r15, r19, r96, r97, r120, r122,
  r121, r98, r99, r23, r24, r100, r101, r123, r127, r128, r133, r124, r78, r79, r135, r139, r136, r80, r81, r142, r144, r149,
  r150, r151, r143, r82, r83, r102, r103, r84, r85, r152, r154, r153, r86, r87, r105, r106, r88]

def frame3 : List (RankedMovie.Mark chart) := [
  r98, r204, r99, r163, r166, r164, r100, r101, r123, r127, r128, r133, r124, r167, r170, r171, r172, r168, r135, r139, r136, r173,
  r176, r177, r178, r174, r142, r144, r149, r150, r151, r143, r179, r182, r183, r184, r185, r180, r102, r103, r186, r187, r152, r154,
  r153, r188, r191, r192, r193, r189, r105, r106, r194, r195, r155, r156, r196, r197, r109, r112, r110, r198, r199, r113, r116, r114,
  r200, r201, r158, r162, r159, r202, r203, r120, r122, r121]

def frame4 : List (RankedMovie.Mark chart) := [
  r235, r249, r248, r246, r244, r242, r240, r166, r164, r206, r211, r210, r128, r133, r124, r167, r170, r171, r172, r168, r135, r139,
  r208, r209, r177, r178, r223, r222, r218, r219, r183, r184, r180, r102, r103, r186, r187, r152, r154, r153, r188, r191, r192, r213,
  r212, r106, r194, r195, r155, r214, r215, r217, r216, r109, r112, r110, r198, r199, r113, r116, r114, r200, r201, r158, r162, r159,
  r202, r203, r120, r228, r230, r232, r234, r236, r238, r239]

def frame5 : List (RankedMovie.Mark chart) := [
  r294, r295, r293, r269, r271, r270, r268, r266, r264, r262, r260, r258, r256, r154, r153, r188, r191, r192, r213, r212, r284, r285,
  r283, r281, r279, r277, r275, r273, r195, r155, r214, r215, r217, r216, r110, r198, r199, r113, r116, r114, r200, r201, r158, r162,
  r159, r202, r203, r120, r228, r230, r232, r234, r236, r238, r239, r255, r254, r252, r250, r248, r246, r244, r242, r240, r166, r164,
  r206, r211, r210, r128, r133, r124, r167, r170, r171, r172, r168, r135, r139, r208, r209, r177, r178, r223, r222, r218, r219, r183,
  r184, r180, r102, r292]

def frame6 : List (RankedMovie.Mark chart) := [
  r264, r153, r188, r191, r192, r213, r212, r284, r285, r311, r310, r308, r306, r304, r302, r300, r298, r155, r214, r215, r217, r216,
  r110, r198, r199, r113, r116, r114, r200, r201, r158, r162, r159, r202, r203, r120, r238, r239, r255, r254, r252, r250, r248, r246,
  r244, r166, r164, r206, r211, r210, r128, r322, r328, r330, r331, r329, r327, r325, r323, r168, r135, r139, r208, r209, r177, r178,
  r223, r222, r218, r219, r183, r313, r315, r319, r321, r320, r296, r297, r271, r270, r268, r266]

def frame7 : List (RankedMovie.Mark chart) := [
  r360, r361, r206, r211, r210, r330, r331, r347, r346, r208, r209, r223, r222, r218, r219, r319, r321, r320, r296, r297, r271, r270,
  r358, r359, r357, r355, r213, r212, r284, r285, r311, r310, r214, r215, r217, r216, r340, r341, r343, r342, r350, r351, r335, r334,
  r336, r337, r353, r352, r238, r239, r255, r254, r164]

def frame8 : List (RankedMovie.Mark chart) := [
  r254, r360, r361, r211, r210, r330, r331, r347, r346, r208, r209, r223, r222, r218, r219, r321, r320, r296, r297, r271, r270, r358,
  r359, r213, r212, r284, r285, r311, r310, r214, r215, r217, r216, r340, r341, r343, r342, r350, r351, r335, r334, r336, r337, r353,
  r352, r238, r239, r255]

def state0 := frame0.map RankedMovie.Mark.vertex

def chords := frame8.map RankedMovie.Mark.vertex

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.SurvivorChords
