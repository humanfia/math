-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0353 at ecc2894,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/TwistedBandProjection/Stage21.lean.
-- Pickup polygons and individual separating axes from o132/x0289 at 27a098a.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandProjection.Spatial.Groups

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandProjection

open FastPickup MeshCertificate Spatial

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private def initial21 : List ℕ := [1246,1413,1414,1415,1416,1417,1418,1419,1420,1421,1422,1423,647,649,650,651,652,653,655,656,657,658,665,1398,1399,1400,1401,1402,1403,1404,1406,1073,1074,1075,1076,1077,1078,975,976,977,623,624,625,629,631,634,768,593,595,596,597,598,601,1425,1426,1427,1428,1429,1383,1384,1385,1386,853,854,855,856,857,858,859,860,861,674,676,678,679,680,681,683,684,685,686,687,688,64,1337,1296,1297,1298,1299,1300,1301,1302,1303,1304,1305,1306,1307,1308,1309,1191,1192,1193,1195,524,526,528,529,531,533,534,535,536,538,364,383,384,385,77,415,416,79,83,542,611,613,615,618,619,498,499,86,1338,1339,1340,1341,4,5,7,500,501,502,503,505,507,508,510,512,516,1430,1431,1432,1433,1436,1437,1224,1225,1226,1227,1228,1229,1230,1232,1234,1235,1236,1237,1238,1239,1240,1241,1242]

private def moves21 : List (FastPickup.Edit geometry) := [
  .rotate 153,
  .erase 1438 ⟨[half0x2,half1x1,half3x6,half14x7,half15x0,half25x1,half30x50,half31x16,half32x34,half33x14,half36x9,half43x3],[(1225,3),(524,12),(526,7),(83,12),(1436,6)]⟩,
  .rotate 169,
  .erase 1434 ⟨[half0x2,half1x2,half3x5,half14x7,half25x0,half30x50,half31x19,half32x36,half33x13],[(1225,1),(1195,7),(524,10),(83,10),(1430,7),(1433,7)]⟩,
  .rotate 143,
  .erase 617 ⟨[half0x95,half1x40,half2x50,half30x59,half31x4,half33x32,half38x18],[(498,2),(615,3)]⟩,
  .rotate 118,
  .erase 682 ⟨[half0x108,half1x33,half14x26,half15x46,half17x7,half25x31,half26x3,half30x59,half33x32],[(684,2),(680,3)]⟩,
  .rotate 133,
  .erase 626 ⟨[half0x97,half1x38,half2x56,half14x27,half30x59,half31x4,half33x32],[(631,4),(624,2)]⟩,
  .rotate 146,
  .erase 666 ⟨[half0x5,half1x31,half15x1,half24x11,half30x28,half31x28,half32x25,half35x9,half37x2],[(1399,6),(859,7),(860,7),(861,7),(658,1)]⟩,
  .rotate 154,
  .erase 1424 ⟨[half0x1,half1x15,half3x24,half14x25,half30x62,half32x21,half34x25,half54x2,half65x0],[(649,6),(768,9),(1422,0)]⟩,
  .rotate 29,
  .insert 628 1508 ⟨[half1x38,half14x27,half24x14,half30x59,half31x4,half33x31,half37x8,half51x0,half69x0,half77x1],[(631,6),(688,8),(624,7)]⟩,
  .rotate 1,
  .erase 1509 ⟨[half1x38,half14x28,half30x58,half31x4,half32x19,half33x28,half35x1,half51x0,half55x1,half77x1],[(634,6),(628,7)]⟩,
  .erase 1510 ⟨[half1x57,half3x35,half5x8,half14x43,half18x10,half30x58,half31x5,half32x19,half65x1],[(768,1),(628,6)]⟩,
  .insert 1524 1507 ⟨[half1x57,half3x35,half5x8,half14x43,half18x10,half30x53,half31x5,half32x19,half33x17,half65x1,half74x2],[(768,1),(1386,6),(853,6),(854,6),(1401,6),(1402,6),(1403,6),(1404,6),(1406,6),(628,6)]⟩,
  .insert 1523 1505 ⟨[half1x170],[(1507,1),(628,6)]⟩,
  .insert 1522 1504 ⟨[half1x169,half3x92],[(1505,3),(628,6)]⟩,
  .insert 1521 1502 ⟨[half1x169,half3x93],[(1504,3),(628,6)]⟩,
  .insert 1520 1500 ⟨[half1x169,half3x94],[(1502,1),(628,6)]⟩,
  .insert 1519 1499 ⟨[half1x170,half3x94],[(1500,1),(628,6)]⟩,
  .insert 1518 1498 ⟨[half1x171,half3x94],[(1499,1),(628,6)]⟩,
  .insert 1517 1497 ⟨[half1x172],[(1498,3),(628,6)]⟩,
  .insert 1516 1496 ⟨[half1x172,half3x95],[(1497,3),(628,6)]⟩,
  .insert 1515 1495 ⟨[half1x173],[(1496,1),(628,6)]⟩,
  .insert 1514 1494 ⟨[half1x174],[(1495,1),(628,6)]⟩,
  .insert 1513 1493 ⟨[half1x175],[(1494,1),(628,7)]⟩,
  .insert 1512 1492 ⟨[half1x176],[(1493,1),(628,6)]⟩,
  .insert 1511 1491 ⟨[half1x175,half7x19],[(1492,3),(1493,6),(628,6)]⟩,
  .rotate 176,
  .erase 627 ⟨[half1x38,half14x27,half24x14,half30x39,half31x9,half32x17,half33x27,half35x2,half37x8,half38x7,half69x0,half77x1,half80x3],[(1491,7),(688,8),(624,1)]⟩,
  .rotate 152,
  .erase 654 ⟨[half0x114,half1x30,half2x63,half30x51,half33x26],[(656,0),(652,1)]⟩,
  .rotate 142,
  .erase 1435 ⟨[half0x3,half1x1,half3x5,half14x7,half30x50,half31x18,half32x36,half33x13,half34x14],[(1226,3),(1195,7),(83,8),(1433,0)]⟩,
  .rotate 96,
  .erase 677 ⟨[half0x107,half1x34,half2x60,half24x10,half25x31,half26x3,half30x59,half31x5],[(679,1),(674,0)]⟩,
  .rotate 172,
  .erase 675 ⟨[half0x106,half1x34,half2x60,half24x10,half25x31,half30x29,half31x5,half32x18,half33x27],[(679,1),(861,0)]⟩,
  .rotate 146,
  .erase 1506 ⟨[half0x0,half1x37,half2x2,half14x27,half30x53,half32x22,half33x17,half36x9,half47x1,half56x4],[(593,6),(1424,9),(1505,0)]⟩,
  .rotate 6,
  .insert 602 1470 ⟨[half0x98,half15x47,half25x32,half30x27,half31x36,half33x34,half40x6,half43x15],[(1425,6),(1302,9),(1235,8),(598,7)]⟩,
  .rotate 1,
  .erase 1471 ⟨[half0x174,half15x93,half25x49],[(1426,0),(602,7)]⟩,
  .erase 1472 ⟨[half0x174,half15x93],[(1427,7),(602,7)]⟩,
  .erase 1473 ⟨[half0x174,half2x93],[(1428,2),(602,7)]⟩,
  .erase 1474 ⟨[half0x174,half2x92],[(1429,2),(602,7)]⟩,
  .erase 1466 ⟨[half0x174,half2x91,half15x92],[(1383,6),(602,7)]⟩,
  .erase 1467 ⟨[half0x174,half2x91],[(1384,7),(602,6)]⟩,
  .erase 1468 ⟨[half0x174,half15x91],[(1385,6),(602,7)]⟩,
  .erase 1469 ⟨[half0x174],[(1386,4),(602,6)]⟩,
  .insert 1480 1490 ⟨[half0x174],[(1386,0),(602,6)]⟩,
  .insert 1479 1488 ⟨[half0x175],[(1490,4),(602,7)]⟩,
  .insert 1478 1487 ⟨[half0x175,half15x94],[(1488,6),(602,7)]⟩,
  .insert 1477 1486 ⟨[half0x175,half15x95],[(1487,7),(602,7)]⟩,
  .insert 1476 1485 ⟨[half0x175,half15x96],[(1486,6),(602,7)]⟩,
  .insert 1475 1484 ⟨[half0x175,half15x94,half39x6],[(1485,2),(602,7)]⟩]

theorem certificate20 : Checked geometry state20 state21 :=
  ⟨initial21, moves21, 0x33feffe05fc00780000000003e0000003fff00000000000047fd7f0000000b80000000000000000000000000007e00000000000000000000000380000000000000000000000000003fe00000000000000000000100000000000000000001fbd40207be8004a38ca8027a00000000000045eb50115afc00000000000000000001800000038000100000000000000000000000000000000000000000000000000000000000000000000048a00100000000000000b0, by rfl, by decide +kernel, by decide +kernel, by rfl, by rfl⟩

private def initial22 : List ℕ := [1475,1484,1485,1486,1487,1488,1490,1386,853,854,855,856,857,858,859,860,861,675,679,680,682,684,685,686,687,688,64,1337,1296,1297,1298,1299,1300,1301,1302,1303,1304,1305,1306,1307,1308,1309,1191,1192,1193,1195,524,526,528,529,531,533,534,535,536,538,364,383,384,385,77,415,416,79,83,542,611,613,615,617,498,499,86,1338,1339,1340,1341,4,5,7,500,501,502,503,505,507,508,510,512,516,1430,1431,1432,1433,1435,1226,1227,1228,1229,1230,1232,1234,1235,1236,1237,1238,1239,1240,1241,1242,1246,1413,1414,1415,1416,1417,1418,1419,1420,1421,1422,1424,649,650,651,652,654,656,657,658,666,1399,1400,1401,1402,1403,1404,1406,1073,1074,1075,1076,1077,1078,975,976,977,623,624,627,1491,1492,1493,1494,1495,1496,1497,1498,1499,1500,1502,1504,1505,1506,593,595,596,597,598,602]

private def moves22 : List (FastPickup.Edit geometry) := [
  .insert 1483 1527 ⟨[half0x176,half15x94,half39x2],[(1484,2),(602,7)]⟩,
  .insert 1482 1526 ⟨[half0x175,half15x94,half39x7],[(1527,7),(602,6)]⟩,
  .insert 1481 1525 ⟨[half0x175,half15x97],[(1526,6),(602,7)]⟩,
  .rotate 172,
  .erase 603 ⟨[half0x98,half15x47,half25x32,half30x29,half31x36,half33x34,half39x2,half43x13,half47x0,half57x2],[(1525,6),(1300,9),(1237,12),(598,6)]⟩,
  .rotate 163,
  .erase 1503 ⟨[half0x0,half1x169,half2x1,half3x92,half14x93],[(1505,3),(1500,2)]⟩,
  .rotate 170,
  .erase 1501 ⟨[half0x0,half1x169,half2x0,half3x92,half14x93],[(1505,3),(1499,2)]⟩,
  .rotate 17,
  .erase 1489 ⟨[half0x22,half14x0,half30x54,half32x24,half33x16,half36x7,half74x1,half75x5],[(853,0),(528,11),(1424,12),(1406,11),(1488,7)]⟩,
  .rotate 160]

theorem certificate21 : Checked geometry state21 state22 :=
  ⟨initial22, moves22, 0x75ffdf008000000000bc17fe05f800400000000003e0000003fff00000000000047fd7c0000000b80000000000000000000000000007e00000000000000000000000380000000000000000000000000003fe00000000000000000000000000000000000000001f58804075e00000982a8047a00000000000045eb50115afc00000000000000000001800000038000100000000000000000000000000000000000000000000000000000000000000000000048a00100000000000000b0, by rfl, by decide +kernel, by decide +kernel, by rfl, by rfl⟩

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandProjection
