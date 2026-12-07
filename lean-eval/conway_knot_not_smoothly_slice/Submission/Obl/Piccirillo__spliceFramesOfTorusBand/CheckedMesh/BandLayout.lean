-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0325 at f58a1ba,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/CheckedMesh/BandLayout.lean.
-- The 838-face retriangulation was contributed by o148/x0353 at 1652c8d.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.MeshCertificate
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandProjectionNormalization.Coordinates

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.CheckedMesh.BandLayout

open MeshCertificate
open TwistedBandProjectionNormalization

-- Common triangulation simplified from o148/x0325, e77e3cd, and o132/x0289, 146b68c.
-- Knot vertices use the coordinates of their first encounter on the circuit.
private def row0 : Table Vertex :=
  (.branch (.branch (.branch (.branch (.entry flatV0) (.entry flatV282)) (.branch (.entry flatV131) (.entry ⟨⟨-1329227995784915872903807060280344563, 112983515122636553138499489804963454, 0⟩, 2658455991569831745807614120560689151⟩))) (.branch (.branch (.entry flatV65) (.entry flatV363)) (.entry flatV203))) (.branch (.branch (.branch (.entry flatV32) (.entry flatV321)) (.branch (.entry flatV167) (.entry ⟨⟨6567, 14931, 0⟩, 32767⟩))) (.branch (.branch (.entry flatV98) (.entry ⟨⟨2, 2, 0⟩, 0⟩)) (.entry flatV243))))

private def row1 : Table Vertex :=
  (.branch (.branch (.branch (.branch (.entry flatV1) (.entry flatV283)) (.branch (.entry flatV132) (.entry ⟨⟨13, -27, 0⟩, 63⟩))) (.branch (.branch (.entry flatV66) (.entry flatV365)) (.entry flatV205))) (.branch (.branch (.branch (.entry flatV33) (.entry flatV322)) (.branch (.entry flatV168) (.entry ⟨⟨411, 933, 0⟩, 2047⟩))) (.branch (.branch (.entry flatV99) (.entry ⟨⟨-2, 2, 0⟩, 0⟩)) (.entry flatV245))))

private def row2 : Table Vertex :=
  (.branch (.branch (.branch (.branch (.entry flatV2) (.entry flatV284)) (.branch (.entry flatV133) (.entry ⟨⟨12629079937059, -28958383419270, 0⟩, 70368744177663⟩))) (.branch (.branch (.entry flatV67) (.entry flatV366)) (.entry flatV207))) (.branch (.branch (.branch (.entry flatV34) (.entry flatV323)) (.branch (.entry flatV169) (.entry ⟨⟨-3, -3, 0⟩, 0⟩))) (.branch (.branch (.entry flatV100) (.entry ⟨⟨-2, -2, 0⟩, 0⟩)) (.entry flatV246))))

private def row3 : Table Vertex :=
  (.branch (.branch (.branch (.branch (.entry flatV3) (.entry flatV285)) (.branch (.entry flatV134) (.entry ⟨⟨-201193672702278, -186362828473985, 0⟩, 1125899906842623⟩))) (.branch (.branch (.entry flatV68) (.entry flatV368)) (.entry flatV209))) (.branch (.branch (.branch (.entry flatV35) (.entry flatV324)) (.branch (.entry flatV170) (.entry ⟨⟨3, -3, 0⟩, 0⟩))) (.branch (.branch (.entry flatV102) (.entry ⟨⟨2, -2, 0⟩, 0⟩)) (.entry flatV247))))

private def row4 : Table Vertex :=
  (.branch (.branch (.branch (.branch (.entry flatV4) (.entry flatV286)) (.branch (.entry flatV135) (.entry ⟨⟨274882594944413512571003848867, -207578607649472527645253158547, 0⟩, 633825300114114700748351602687⟩))) (.branch (.branch (.entry flatV69) (.entry flatV369)) (.entry flatV210))) (.branch (.branch (.branch (.entry flatV36) (.entry flatV325)) (.branch (.entry flatV171) (.entry ⟨⟨3, 3, 0⟩, 0⟩))) (.branch (.branch (.entry flatV103) (.entry ⟨⟨-2, 7, 0⟩, 31⟩)) (.entry flatV248))))

private def row5 : Table Vertex :=
  (.branch (.branch (.branch (.branch (.entry flatV5) (.entry flatV287)) (.branch (.entry flatV136) (.entry ⟨⟨274882594944413512571003848867, -207578607649472527645253158549, 0⟩, 633825300114114700748351602687⟩))) (.branch (.branch (.entry flatV70) (.entry flatV370)) (.entry flatV212))) (.branch (.branch (.branch (.entry flatV37) (.entry flatV326)) (.branch (.entry flatV172) (.entry ⟨⟨-3, 3, 0⟩, 0⟩))) (.branch (.branch (.entry flatV104) (.entry ⟨⟨-3, 2, 0⟩, 15⟩)) (.entry flatV249))))

private def row6 : Table Vertex :=
  (.branch (.branch (.branch (.branch (.entry flatV6) (.entry flatV289)) (.branch (.entry flatV137) (.entry ⟨⟨8590081092012922267843870277, -6486831489046016488914161205, 0⟩, 19807040628566084398385987583⟩))) (.branch (.branch (.entry flatV71) (.entry flatV372)) (.entry flatV213))) (.branch (.branch (.branch (.entry flatV38) (.entry flatV328)) (.entry flatV173)) (.branch (.branch (.entry flatV105) (.entry ⟨⟨-5, 0, 0⟩, 15⟩)) (.entry flatV250))))

private def row7 : Table Vertex :=
  (.branch (.branch (.branch (.branch (.entry flatV7) (.entry flatV290)) (.branch (.entry flatV138) (.entry ⟨⟨35986084825974916158405884133, -26793610239074285148747324442, 0⟩, 79228162514264337593543950335⟩))) (.branch (.branch (.entry flatV72) (.entry flatV373)) (.entry flatV214))) (.branch (.branch (.branch (.entry flatV39) (.entry flatV329)) (.entry flatV174)) (.branch (.branch (.entry flatV106) (.entry ⟨⟨-147, 15, 0⟩, 511⟩)) (.entry flatV252))))

private def row8 : Table Vertex :=
  (.branch (.branch (.branch (.branch (.entry flatV8) (.entry flatV291)) (.branch (.entry flatV139) (.entry ⟨⟨232, -173, 0⟩, 511⟩))) (.branch (.branch (.entry flatV73) (.entry flatV375)) (.entry flatV216))) (.branch (.branch (.branch (.entry flatV40) (.entry flatV331)) (.entry flatV175)) (.branch (.branch (.entry flatV107) (.entry ⟨⟨-5, 5, 0⟩, 31⟩)) (.entry flatV253))))

private def row9 : Table Vertex :=
  (.branch (.branch (.branch (.branch (.entry flatV9) (.entry flatV292)) (.branch (.entry flatV141) (.entry ⟨⟨797338135361825931028152685, -1232260770506281023384015548, 0⟩, 2475880078570760549798248447⟩))) (.branch (.branch (.entry flatV74) (.entry flatV376)) (.entry flatV217))) (.branch (.branch (.branch (.entry flatV41) (.entry flatV332)) (.entry flatV176)) (.branch (.branch (.entry flatV108) (.entry ⟨⟨-7, 3, 0⟩, 31⟩)) (.entry flatV254))))

private def row10 : Table Vertex :=
  (.branch (.branch (.branch (.branch (.entry flatV10) (.entry flatV294)) (.branch (.entry flatV143) (.entry ⟨⟨127330454657356314566582774943, 288779333909023566444755909360, 0⟩, 633825300114114700748351602687⟩))) (.branch (.branch (.entry flatV75) (.entry flatV378)) (.entry flatV218))) (.branch (.branch (.branch (.entry flatV42) (.entry flatV333)) (.entry flatV178)) (.branch (.branch (.entry flatV109) (.entry ⟨⟨-15, 5, 0⟩, 63⟩)) (.entry flatV255))))

private def row11 : Table Vertex :=
  (.branch (.branch (.branch (.branch (.entry flatV11) (.entry flatV295)) (.branch (.entry flatV144) (.entry ⟨⟨31832613664339078641645693737, 72194833477255891611188977334, 0⟩, 158456325028528675187087900671⟩))) (.branch (.branch (.entry flatV76) (.entry flatV379)) (.entry flatV220))) (.branch (.branch (.branch (.entry flatV43) (.entry flatV334)) (.entry flatV179)) (.branch (.branch (.entry flatV110) (.entry ⟨⟨-4, 1, 0⟩, 15⟩)) (.entry flatV256))))

private def row12 : Table Vertex :=
  (.branch (.branch (.branch (.branch (.entry flatV12) (.entry flatV296)) (.branch (.entry flatV145) (.entry ⟨⟨31832613664339078641645693737, 72194833477255891611188977335, 0⟩, 158456325028528675187087900671⟩))) (.branch (.branch (.entry flatV77) (.entry flatV381)) (.entry flatV221))) (.branch (.branch (.branch (.entry flatV45) (.entry flatV335)) (.entry flatV180)) (.branch (.branch (.entry flatV111) (.entry ⟨⟨-94, 11, 0⟩, 255⟩)) (.entry flatV258))))

private def row13 : Table Vertex :=
  (.branch (.branch (.branch (.branch (.entry flatV13) (.entry flatV297)) (.branch (.entry flatV146) (.entry ⟨⟨127330454657356314566582774946, 288779333909023566444755909347, 0⟩, 633825300114114700748351602687⟩))) (.branch (.branch (.entry flatV78) (.entry flatV382)) (.entry flatV222))) (.branch (.branch (.branch (.entry flatV46) (.entry flatV337)) (.entry flatV182)) (.branch (.branch (.entry flatV112) (.entry ⟨⟨-97, 9, 0⟩, 255⟩)) (.entry flatV260))))

private def row14 : Table Vertex :=
  (.branch (.branch (.branch (.branch (.entry flatV14) (.entry flatV298)) (.branch (.entry flatV147) (.entry ⟨⟨13, -1, 0⟩, 7⟩))) (.branch (.branch (.entry flatV79) (.entry flatV383)) (.entry flatV223))) (.branch (.branch (.branch (.entry flatV47) (.entry flatV338)) (.entry flatV183)) (.branch (.branch (.entry flatV113) (.entry ⟨⟨-390, 35, 0⟩, 1023⟩)) (.entry flatV261))))

private def row15 : Table Vertex :=
  (.branch (.branch (.branch (.branch (.entry flatV15) (.entry flatV300)) (.branch (.entry flatV149) (.entry ⟨⟨5, -1, 0⟩, 3⟩))) (.branch (.branch (.entry flatV80) (.entry flatV385)) (.entry flatV224))) (.branch (.branch (.branch (.entry flatV48) (.entry flatV340)) (.entry flatV184)) (.branch (.branch (.entry flatV114) (.entry ⟨⟨-196, 17, 0⟩, 511⟩)) (.entry flatV262))))

private def row16 : Table Vertex :=
  (.branch (.branch (.branch (.branch (.entry flatV16) (.entry flatV301)) (.branch (.entry flatV150) (.entry ⟨⟨-1, -1, 0⟩, 0⟩))) (.branch (.branch (.entry flatV81) (.entry flatV386)) (.entry flatV225))) (.branch (.branch (.branch (.entry flatV49) (.entry flatV341)) (.entry flatV185)) (.branch (.branch (.entry flatV115) (.entry ⟨⟨-3706560367910574493, 7929928241241378987, 0⟩, 36893488147419103231⟩)) (.entry flatV264))))

private def row17 : Table Vertex :=
  (.branch (.branch (.branch (.branch (.entry flatV17) (.entry flatV302)) (.branch (.entry flatV151) (.entry ⟨⟨-7, -7, 0⟩, 3⟩))) (.branch (.branch (.entry flatV82) (.entry flatV388)) (.entry flatV226))) (.branch (.branch (.branch (.entry flatV50) (.entry flatV343)) (.entry flatV186)) (.branch (.branch (.entry flatV116) (.entry ⟨⟨-480691536551923025535244019434500866, 62092925314381311214597407305386057, 0⟩, 1329227995784915872903807060280344575⟩)) (.entry flatV265))))

private def row18 : Table Vertex :=
  (.branch (.branch (.branch (.branch (.entry flatV18) (.entry flatV303)) (.branch (.entry flatV152) (.entry ⟨⟨-2, -1, 0⟩, 1⟩))) (.branch (.branch (.entry flatV83) (.entry flatV389)) (.entry flatV227))) (.branch (.branch (.branch (.entry flatV51) (.entry flatV344)) (.entry flatV187)) (.branch (.branch (.entry flatV117) (.entry ⟨⟨-480691536551923025535244019434500874, 62092925314381311214597407305386057, 0⟩, 1329227995784915872903807060280344575⟩)) (.entry flatV267))))

private def row19 : Table Vertex :=
  (.branch (.branch (.branch (.branch (.entry flatV19) (.entry flatV304)) (.branch (.entry flatV153) (.entry ⟨⟨-5, 0, 0⟩, 7⟩))) (.branch (.branch (.entry flatV84) (.entry flatV390)) (.entry flatV228))) (.branch (.branch (.branch (.entry flatV52) (.entry flatV346)) (.entry flatV188)) (.branch (.branch (.entry flatV118) (.entry ⟨⟨-480691536551923025535244019434500884, 62092925314381311214597407305386057, 0⟩, 1329227995784915872903807060280344575⟩)) (.entry flatV268))))

private def row20 : Table Vertex :=
  (.branch (.branch (.branch (.branch (.entry flatV20) (.entry flatV305)) (.branch (.entry flatV154) (.entry ⟨⟨-7, 7, 0⟩, 3⟩))) (.branch (.branch (.entry flatV85) (.entry flatV391)) (.entry flatV229))) (.branch (.branch (.branch (.entry flatV53) (.entry flatV347)) (.entry flatV189)) (.branch (.branch (.entry flatV119) (.entry ⟨⟨-480691536551923025535244019434500891, 62092925314381311214597407305386057, 0⟩, 1329227995784915872903807060280344575⟩)) (.entry flatV269))))

private def row21 : Table Vertex :=
  (.branch (.branch (.branch (.branch (.entry flatV21) (.entry flatV306)) (.branch (.entry flatV155) (.entry ⟨⟨-1, 1, 0⟩, 0⟩))) (.branch (.branch (.entry flatV86) (.entry flatV393)) (.entry flatV230))) (.branch (.branch (.branch (.entry flatV54) (.entry flatV349)) (.entry flatV191)) (.branch (.branch (.entry flatV120) (.entry ⟨⟨-480691536551923025535244019434500897, 62092925314381311214597407305386057, 0⟩, 1329227995784915872903807060280344575⟩)) (.entry flatV270))))

private def row22 : Table Vertex :=
  (.branch (.branch (.branch (.branch (.entry flatV22) (.entry flatV307)) (.branch (.entry flatV156) (.entry ⟨⟨25815467414652796020937559776, -39614081250250146304096978239, 0⟩, 79228162514264337593543950335⟩))) (.branch (.branch (.entry flatV88) (.entry flatV394)) (.entry flatV231))) (.branch (.branch (.branch (.entry flatV55) (.entry flatV350)) (.entry flatV192)) (.branch (.branch (.entry flatV121) (.entry ⟨⟨-480691536551923025535244019434500903, 62092925314381311214597407305386057, 0⟩, 1329227995784915872903807060280344575⟩)) (.entry flatV271))))

private def row23 : Table Vertex :=
  (.branch (.branch (.branch (.branch (.entry flatV23) (.entry flatV308)) (.branch (.entry flatV157) (.entry ⟨⟨56876319698566108900949129398, -130416964776274036605936606145, 0⟩, 316912650057057350374175801343⟩))) (.branch (.branch (.entry flatV89) (.entry flatV396)) (.entry flatV233))) (.branch (.branch (.branch (.entry flatV56) (.entry flatV351)) (.entry flatV193)) (.branch (.branch (.entry flatV122) (.entry ⟨⟨-21647839946589101457691139795978799, 32521515973142426924757003310277370, 0⟩, 166153499473114484112975882535043071⟩)) (.entry flatV272))))

private def row24 : Table Vertex :=
  (.branch (.branch (.branch (.branch (.entry flatV24) (.entry flatV310)) (.branch (.entry flatV159) (.entry ⟨⟨6314539968529, -14479191709635, 0⟩, 35184372088831⟩))) (.branch (.branch (.entry flatV90) (.entry flatV397)) (.entry flatV234))) (.branch (.branch (.branch (.entry flatV57) (.entry flatV353)) (.entry flatV194)) (.branch (.branch (.entry flatV123) (.entry ⟨⟨-10823919973294550728845569897989400, 16260757986571213462378501655138685, 0⟩, 83076749736557242056487941267521535⟩)) (.entry flatV273))))

private def row25 : Table Vertex :=
  (.branch (.branch (.branch (.branch (.entry flatV25) (.entry flatV311)) (.branch (.entry flatV160) (.entry ⟨⟨789317496067, -1809898963705, 0⟩, 4398046511103⟩))) (.branch (.branch (.entry flatV91) (.entry flatV398)) (.entry flatV236))) (.branch (.branch (.branch (.entry flatV58) (.entry flatV354)) (.entry flatV195)) (.branch (.branch (.entry flatV124) (.entry ⟨⟨-5411959986647275364422784948994703, 8130378993285606731189250827569344, 0⟩, 41538374868278621028243970633760767⟩)) (.entry flatV274))))

private def row26 : Table Vertex :=
  (.branch (.branch (.branch (.branch (.entry flatV26) (.entry flatV313)) (.branch (.entry flatV161) (.entry ⟨⟨358, 357, 0⟩, 1023⟩))) (.branch (.branch (.entry flatV92) (.entry flatV399)) (.entry flatV237))) (.branch (.branch (.branch (.entry flatV59) (.entry flatV355)) (.entry flatV196)) (.branch (.branch (.entry flatV125) (.entry ⟨⟨1, 10, 0⟩, 31⟩)) (.entry flatV275))))

private def row27 : Table Vertex :=
  (.branch (.branch (.branch (.branch (.entry flatV27) (.entry flatV314)) (.branch (.entry flatV162) (.entry ⟨⟨5, 6, 0⟩, 15⟩))) (.branch (.branch (.entry flatV93) (.entry flatV401)) (.entry flatV238))) (.branch (.branch (.branch (.entry flatV60) (.entry flatV357)) (.entry flatV197)) (.branch (.branch (.entry flatV126) (.entry ⟨⟨3, 21, 0⟩, 63⟩)) (.entry flatV276))))

private def row28 : Table Vertex :=
  (.branch (.branch (.branch (.branch (.entry flatV28) (.entry flatV316)) (.branch (.entry flatV163) (.entry ⟨⟨2368, 8145, 0⟩, 16383⟩))) (.branch (.branch (.entry flatV94) (.entry flatV402)) (.entry flatV239))) (.branch (.branch (.branch (.entry flatV61) (.entry flatV358)) (.entry flatV198)) (.branch (.branch (.entry flatV127) (.entry ⟨⟨5, 23, 0⟩, 63⟩)) (.entry flatV277))))

private def row29 : Table Vertex :=
  (.branch (.branch (.branch (.branch (.entry flatV29) (.entry flatV317)) (.branch (.entry flatV164) (.entry ⟨⟨307, 1010, 0⟩, 2047⟩))) (.branch (.branch (.entry flatV95) (.entry flatV404)) (.entry flatV240))) (.branch (.branch (.branch (.entry flatV62) (.entry flatV359)) (.entry flatV199)) (.branch (.branch (.entry flatV128) (.entry ⟨⟨28, 97, 0⟩, 255⟩)) (.entry flatV279))))

private def row30 : Table Vertex :=
  (.branch (.branch (.branch (.branch (.entry flatV30) (.entry flatV318)) (.branch (.entry flatV165) (.entry ⟨⟨322, 999, 0⟩, 2047⟩))) (.branch (.branch (.entry flatV96) (.entry flatV405)) (.entry flatV241))) (.branch (.branch (.branch (.entry flatV63) (.entry flatV361)) (.entry flatV201)) (.branch (.branch (.entry flatV129) (.entry ⟨⟨8, 25, 0⟩, 63⟩)) (.entry flatV280))))

private def row31 : Table Vertex :=
  (.branch (.branch (.branch (.branch (.entry flatV31) (.entry flatV319)) (.branch (.entry flatV166) (.entry ⟨⟨6566, 14931, 0⟩, 32767⟩))) (.branch (.branch (.entry flatV97) (.entry ⟨⟨2, 0, 0⟩, 0⟩)) (.entry flatV242))) (.branch (.branch (.branch (.entry flatV64) (.entry flatV362)) (.entry flatV202)) (.branch (.branch (.entry flatV130) (.entry ⟨⟨-2658455991569831745807614120560689143, 225967030245273106276998979609926905, 0⟩, 5316911983139663491615228241121378303⟩)) (.entry flatV281))))

def points : ℕ → Vertex :=
  ((.branch (.branch (.branch (.branch (.branch row0 row16) (.branch row8 row24)) (.branch (.branch row4 row20) (.branch row12 row28))) (.branch (.branch (.branch row2 row18) (.branch row10 row26)) (.branch (.branch row6 row22) (.branch row14 row30)))) (.branch (.branch (.branch (.branch row1 row17) (.branch row9 row25)) (.branch (.branch row5 row21) (.branch row13 row29))) (.branch (.branch (.branch row3 row19) (.branch row11 row27)) (.branch (.branch row7 row23) (.branch row15 row31))))) : Table Vertex).lookup

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.CheckedMesh.BandLayout
