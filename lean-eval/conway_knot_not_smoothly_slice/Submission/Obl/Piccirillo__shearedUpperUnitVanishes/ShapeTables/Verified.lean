-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Verified.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Directory
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P000To003
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P004To007
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P008To011
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P012To015
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P016To019
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P020To023
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P024To027
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P028To031
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P032To035
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P036To039
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P040To043
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P044To047
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P048To051
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P052To055
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P056To059
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P060To063
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P064To067
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P068To071
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P072To075
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P076To079
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P080To083
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P084To087
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P088To091
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P092To095
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P096To099
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P100To103
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P104To107
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P108To111
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P112To115
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P116To119
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P120To123
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P124To127
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P128To131
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P132To135
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P136To139
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P140To143
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P144To147
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P148To151
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P152To155
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P156To159
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P160To163
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Check.P164

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem part000To001Checked : ShapeBank.Valid part000To001 512 := ShapeBank.join p000Checked p001Checked

theorem part003To004Checked : ShapeBank.Valid part003To004 512 := ShapeBank.join p003Checked p004Checked

theorem part002To004Checked : ShapeBank.Valid part002To004 768 := ShapeBank.join p002Checked part003To004Checked

theorem part000To004Checked : ShapeBank.Valid part000To004 1280 := ShapeBank.join part000To001Checked part002To004Checked

theorem part005To006Checked : ShapeBank.Valid part005To006 512 := ShapeBank.join p005Checked p006Checked

theorem part008To009Checked : ShapeBank.Valid part008To009 512 := ShapeBank.join p008Checked p009Checked

theorem part007To009Checked : ShapeBank.Valid part007To009 768 := ShapeBank.join p007Checked part008To009Checked

theorem part005To009Checked : ShapeBank.Valid part005To009 1280 := ShapeBank.join part005To006Checked part007To009Checked

theorem part000To009Checked : ShapeBank.Valid part000To009 2560 := ShapeBank.join part000To004Checked part005To009Checked

theorem part010To011Checked : ShapeBank.Valid part010To011 512 := ShapeBank.join p010Checked p011Checked

theorem part013To014Checked : ShapeBank.Valid part013To014 512 := ShapeBank.join p013Checked p014Checked

theorem part012To014Checked : ShapeBank.Valid part012To014 768 := ShapeBank.join p012Checked part013To014Checked

theorem part010To014Checked : ShapeBank.Valid part010To014 1280 := ShapeBank.join part010To011Checked part012To014Checked

theorem part015To016Checked : ShapeBank.Valid part015To016 512 := ShapeBank.join p015Checked p016Checked

theorem part018To019Checked : ShapeBank.Valid part018To019 512 := ShapeBank.join p018Checked p019Checked

theorem part017To019Checked : ShapeBank.Valid part017To019 768 := ShapeBank.join p017Checked part018To019Checked

theorem part015To019Checked : ShapeBank.Valid part015To019 1280 := ShapeBank.join part015To016Checked part017To019Checked

theorem part010To019Checked : ShapeBank.Valid part010To019 2560 := ShapeBank.join part010To014Checked part015To019Checked

theorem part000To019Checked : ShapeBank.Valid part000To019 5120 := ShapeBank.join part000To009Checked part010To019Checked

theorem part020To021Checked : ShapeBank.Valid part020To021 512 := ShapeBank.join p020Checked p021Checked

theorem part023To024Checked : ShapeBank.Valid part023To024 512 := ShapeBank.join p023Checked p024Checked

theorem part022To024Checked : ShapeBank.Valid part022To024 768 := ShapeBank.join p022Checked part023To024Checked

theorem part020To024Checked : ShapeBank.Valid part020To024 1280 := ShapeBank.join part020To021Checked part022To024Checked

theorem part025To026Checked : ShapeBank.Valid part025To026 512 := ShapeBank.join p025Checked p026Checked

theorem part028To029Checked : ShapeBank.Valid part028To029 512 := ShapeBank.join p028Checked p029Checked

theorem part027To029Checked : ShapeBank.Valid part027To029 768 := ShapeBank.join p027Checked part028To029Checked

theorem part025To029Checked : ShapeBank.Valid part025To029 1280 := ShapeBank.join part025To026Checked part027To029Checked

theorem part020To029Checked : ShapeBank.Valid part020To029 2560 := ShapeBank.join part020To024Checked part025To029Checked

theorem part030To031Checked : ShapeBank.Valid part030To031 512 := ShapeBank.join p030Checked p031Checked

theorem part033To034Checked : ShapeBank.Valid part033To034 512 := ShapeBank.join p033Checked p034Checked

theorem part032To034Checked : ShapeBank.Valid part032To034 768 := ShapeBank.join p032Checked part033To034Checked

theorem part030To034Checked : ShapeBank.Valid part030To034 1280 := ShapeBank.join part030To031Checked part032To034Checked

theorem part036To037Checked : ShapeBank.Valid part036To037 512 := ShapeBank.join p036Checked p037Checked

theorem part035To037Checked : ShapeBank.Valid part035To037 768 := ShapeBank.join p035Checked part036To037Checked

theorem part039To040Checked : ShapeBank.Valid part039To040 512 := ShapeBank.join p039Checked p040Checked

theorem part038To040Checked : ShapeBank.Valid part038To040 768 := ShapeBank.join p038Checked part039To040Checked

theorem part035To040Checked : ShapeBank.Valid part035To040 1536 := ShapeBank.join part035To037Checked part038To040Checked

theorem part030To040Checked : ShapeBank.Valid part030To040 2816 := ShapeBank.join part030To034Checked part035To040Checked

theorem part020To040Checked : ShapeBank.Valid part020To040 5376 := ShapeBank.join part020To029Checked part030To040Checked

theorem part000To040Checked : ShapeBank.Valid part000To040 10496 := ShapeBank.join part000To019Checked part020To040Checked

theorem part041To042Checked : ShapeBank.Valid part041To042 512 := ShapeBank.join p041Checked p042Checked

theorem part044To045Checked : ShapeBank.Valid part044To045 512 := ShapeBank.join p044Checked p045Checked

theorem part043To045Checked : ShapeBank.Valid part043To045 768 := ShapeBank.join p043Checked part044To045Checked

theorem part041To045Checked : ShapeBank.Valid part041To045 1280 := ShapeBank.join part041To042Checked part043To045Checked

theorem part046To047Checked : ShapeBank.Valid part046To047 512 := ShapeBank.join p046Checked p047Checked

theorem part049To050Checked : ShapeBank.Valid part049To050 512 := ShapeBank.join p049Checked p050Checked

theorem part048To050Checked : ShapeBank.Valid part048To050 768 := ShapeBank.join p048Checked part049To050Checked

theorem part046To050Checked : ShapeBank.Valid part046To050 1280 := ShapeBank.join part046To047Checked part048To050Checked

theorem part041To050Checked : ShapeBank.Valid part041To050 2560 := ShapeBank.join part041To045Checked part046To050Checked

theorem part051To052Checked : ShapeBank.Valid part051To052 512 := ShapeBank.join p051Checked p052Checked

theorem part054To055Checked : ShapeBank.Valid part054To055 512 := ShapeBank.join p054Checked p055Checked

theorem part053To055Checked : ShapeBank.Valid part053To055 768 := ShapeBank.join p053Checked part054To055Checked

theorem part051To055Checked : ShapeBank.Valid part051To055 1280 := ShapeBank.join part051To052Checked part053To055Checked

theorem part056To057Checked : ShapeBank.Valid part056To057 512 := ShapeBank.join p056Checked p057Checked

theorem part059To060Checked : ShapeBank.Valid part059To060 512 := ShapeBank.join p059Checked p060Checked

theorem part058To060Checked : ShapeBank.Valid part058To060 768 := ShapeBank.join p058Checked part059To060Checked

theorem part056To060Checked : ShapeBank.Valid part056To060 1280 := ShapeBank.join part056To057Checked part058To060Checked

theorem part051To060Checked : ShapeBank.Valid part051To060 2560 := ShapeBank.join part051To055Checked part056To060Checked

theorem part041To060Checked : ShapeBank.Valid part041To060 5120 := ShapeBank.join part041To050Checked part051To060Checked

theorem part061To062Checked : ShapeBank.Valid part061To062 512 := ShapeBank.join p061Checked p062Checked

theorem part064To065Checked : ShapeBank.Valid part064To065 512 := ShapeBank.join p064Checked p065Checked

theorem part063To065Checked : ShapeBank.Valid part063To065 768 := ShapeBank.join p063Checked part064To065Checked

theorem part061To065Checked : ShapeBank.Valid part061To065 1280 := ShapeBank.join part061To062Checked part063To065Checked

theorem part066To067Checked : ShapeBank.Valid part066To067 512 := ShapeBank.join p066Checked p067Checked

theorem part069To070Checked : ShapeBank.Valid part069To070 512 := ShapeBank.join p069Checked p070Checked

theorem part068To070Checked : ShapeBank.Valid part068To070 768 := ShapeBank.join p068Checked part069To070Checked

theorem part066To070Checked : ShapeBank.Valid part066To070 1280 := ShapeBank.join part066To067Checked part068To070Checked

theorem part061To070Checked : ShapeBank.Valid part061To070 2560 := ShapeBank.join part061To065Checked part066To070Checked

theorem part071To072Checked : ShapeBank.Valid part071To072 512 := ShapeBank.join p071Checked p072Checked

theorem part074To075Checked : ShapeBank.Valid part074To075 512 := ShapeBank.join p074Checked p075Checked

theorem part073To075Checked : ShapeBank.Valid part073To075 768 := ShapeBank.join p073Checked part074To075Checked

theorem part071To075Checked : ShapeBank.Valid part071To075 1280 := ShapeBank.join part071To072Checked part073To075Checked

theorem part077To078Checked : ShapeBank.Valid part077To078 512 := ShapeBank.join p077Checked p078Checked

theorem part076To078Checked : ShapeBank.Valid part076To078 768 := ShapeBank.join p076Checked part077To078Checked

theorem part080To081Checked : ShapeBank.Valid part080To081 512 := ShapeBank.join p080Checked p081Checked

theorem part079To081Checked : ShapeBank.Valid part079To081 768 := ShapeBank.join p079Checked part080To081Checked

theorem part076To081Checked : ShapeBank.Valid part076To081 1536 := ShapeBank.join part076To078Checked part079To081Checked

theorem part071To081Checked : ShapeBank.Valid part071To081 2816 := ShapeBank.join part071To075Checked part076To081Checked

theorem part061To081Checked : ShapeBank.Valid part061To081 5376 := ShapeBank.join part061To070Checked part071To081Checked

theorem part041To081Checked : ShapeBank.Valid part041To081 10496 := ShapeBank.join part041To060Checked part061To081Checked

theorem part000To081Checked : ShapeBank.Valid part000To081 20992 := ShapeBank.join part000To040Checked part041To081Checked

theorem part082To083Checked : ShapeBank.Valid part082To083 512 := ShapeBank.join p082Checked p083Checked

theorem part085To086Checked : ShapeBank.Valid part085To086 512 := ShapeBank.join p085Checked p086Checked

theorem part084To086Checked : ShapeBank.Valid part084To086 768 := ShapeBank.join p084Checked part085To086Checked

theorem part082To086Checked : ShapeBank.Valid part082To086 1280 := ShapeBank.join part082To083Checked part084To086Checked

theorem part087To088Checked : ShapeBank.Valid part087To088 512 := ShapeBank.join p087Checked p088Checked

theorem part090To091Checked : ShapeBank.Valid part090To091 512 := ShapeBank.join p090Checked p091Checked

theorem part089To091Checked : ShapeBank.Valid part089To091 768 := ShapeBank.join p089Checked part090To091Checked

theorem part087To091Checked : ShapeBank.Valid part087To091 1280 := ShapeBank.join part087To088Checked part089To091Checked

theorem part082To091Checked : ShapeBank.Valid part082To091 2560 := ShapeBank.join part082To086Checked part087To091Checked

theorem part092To093Checked : ShapeBank.Valid part092To093 512 := ShapeBank.join p092Checked p093Checked

theorem part095To096Checked : ShapeBank.Valid part095To096 512 := ShapeBank.join p095Checked p096Checked

theorem part094To096Checked : ShapeBank.Valid part094To096 768 := ShapeBank.join p094Checked part095To096Checked

theorem part092To096Checked : ShapeBank.Valid part092To096 1280 := ShapeBank.join part092To093Checked part094To096Checked

theorem part097To098Checked : ShapeBank.Valid part097To098 512 := ShapeBank.join p097Checked p098Checked

theorem part100To101Checked : ShapeBank.Valid part100To101 512 := ShapeBank.join p100Checked p101Checked

theorem part099To101Checked : ShapeBank.Valid part099To101 768 := ShapeBank.join p099Checked part100To101Checked

theorem part097To101Checked : ShapeBank.Valid part097To101 1280 := ShapeBank.join part097To098Checked part099To101Checked

theorem part092To101Checked : ShapeBank.Valid part092To101 2560 := ShapeBank.join part092To096Checked part097To101Checked

theorem part082To101Checked : ShapeBank.Valid part082To101 5120 := ShapeBank.join part082To091Checked part092To101Checked

theorem part102To103Checked : ShapeBank.Valid part102To103 512 := ShapeBank.join p102Checked p103Checked

theorem part105To106Checked : ShapeBank.Valid part105To106 512 := ShapeBank.join p105Checked p106Checked

theorem part104To106Checked : ShapeBank.Valid part104To106 768 := ShapeBank.join p104Checked part105To106Checked

theorem part102To106Checked : ShapeBank.Valid part102To106 1280 := ShapeBank.join part102To103Checked part104To106Checked

theorem part107To108Checked : ShapeBank.Valid part107To108 512 := ShapeBank.join p107Checked p108Checked

theorem part110To111Checked : ShapeBank.Valid part110To111 512 := ShapeBank.join p110Checked p111Checked

theorem part109To111Checked : ShapeBank.Valid part109To111 768 := ShapeBank.join p109Checked part110To111Checked

theorem part107To111Checked : ShapeBank.Valid part107To111 1280 := ShapeBank.join part107To108Checked part109To111Checked

theorem part102To111Checked : ShapeBank.Valid part102To111 2560 := ShapeBank.join part102To106Checked part107To111Checked

theorem part112To113Checked : ShapeBank.Valid part112To113 512 := ShapeBank.join p112Checked p113Checked

theorem part115To116Checked : ShapeBank.Valid part115To116 512 := ShapeBank.join p115Checked p116Checked

theorem part114To116Checked : ShapeBank.Valid part114To116 768 := ShapeBank.join p114Checked part115To116Checked

theorem part112To116Checked : ShapeBank.Valid part112To116 1280 := ShapeBank.join part112To113Checked part114To116Checked

theorem part118To119Checked : ShapeBank.Valid part118To119 512 := ShapeBank.join p118Checked p119Checked

theorem part117To119Checked : ShapeBank.Valid part117To119 768 := ShapeBank.join p117Checked part118To119Checked

theorem part121To122Checked : ShapeBank.Valid part121To122 512 := ShapeBank.join p121Checked p122Checked

theorem part120To122Checked : ShapeBank.Valid part120To122 768 := ShapeBank.join p120Checked part121To122Checked

theorem part117To122Checked : ShapeBank.Valid part117To122 1536 := ShapeBank.join part117To119Checked part120To122Checked

theorem part112To122Checked : ShapeBank.Valid part112To122 2816 := ShapeBank.join part112To116Checked part117To122Checked

theorem part102To122Checked : ShapeBank.Valid part102To122 5376 := ShapeBank.join part102To111Checked part112To122Checked

theorem part082To122Checked : ShapeBank.Valid part082To122 10496 := ShapeBank.join part082To101Checked part102To122Checked

theorem part123To124Checked : ShapeBank.Valid part123To124 512 := ShapeBank.join p123Checked p124Checked

theorem part126To127Checked : ShapeBank.Valid part126To127 512 := ShapeBank.join p126Checked p127Checked

theorem part125To127Checked : ShapeBank.Valid part125To127 768 := ShapeBank.join p125Checked part126To127Checked

theorem part123To127Checked : ShapeBank.Valid part123To127 1280 := ShapeBank.join part123To124Checked part125To127Checked

theorem part128To129Checked : ShapeBank.Valid part128To129 512 := ShapeBank.join p128Checked p129Checked

theorem part131To132Checked : ShapeBank.Valid part131To132 512 := ShapeBank.join p131Checked p132Checked

theorem part130To132Checked : ShapeBank.Valid part130To132 768 := ShapeBank.join p130Checked part131To132Checked

theorem part128To132Checked : ShapeBank.Valid part128To132 1280 := ShapeBank.join part128To129Checked part130To132Checked

theorem part123To132Checked : ShapeBank.Valid part123To132 2560 := ShapeBank.join part123To127Checked part128To132Checked

theorem part133To134Checked : ShapeBank.Valid part133To134 512 := ShapeBank.join p133Checked p134Checked

theorem part136To137Checked : ShapeBank.Valid part136To137 512 := ShapeBank.join p136Checked p137Checked

theorem part135To137Checked : ShapeBank.Valid part135To137 768 := ShapeBank.join p135Checked part136To137Checked

theorem part133To137Checked : ShapeBank.Valid part133To137 1280 := ShapeBank.join part133To134Checked part135To137Checked

theorem part139To140Checked : ShapeBank.Valid part139To140 512 := ShapeBank.join p139Checked p140Checked

theorem part138To140Checked : ShapeBank.Valid part138To140 768 := ShapeBank.join p138Checked part139To140Checked

theorem part142To143Checked : ShapeBank.Valid part142To143 512 := ShapeBank.join p142Checked p143Checked

theorem part141To143Checked : ShapeBank.Valid part141To143 768 := ShapeBank.join p141Checked part142To143Checked

theorem part138To143Checked : ShapeBank.Valid part138To143 1536 := ShapeBank.join part138To140Checked part141To143Checked

theorem part133To143Checked : ShapeBank.Valid part133To143 2816 := ShapeBank.join part133To137Checked part138To143Checked

theorem part123To143Checked : ShapeBank.Valid part123To143 5376 := ShapeBank.join part123To132Checked part133To143Checked

theorem part144To145Checked : ShapeBank.Valid part144To145 512 := ShapeBank.join p144Checked p145Checked

theorem part147To148Checked : ShapeBank.Valid part147To148 512 := ShapeBank.join p147Checked p148Checked

theorem part146To148Checked : ShapeBank.Valid part146To148 768 := ShapeBank.join p146Checked part147To148Checked

theorem part144To148Checked : ShapeBank.Valid part144To148 1280 := ShapeBank.join part144To145Checked part146To148Checked

theorem part149To150Checked : ShapeBank.Valid part149To150 512 := ShapeBank.join p149Checked p150Checked

theorem part152To153Checked : ShapeBank.Valid part152To153 512 := ShapeBank.join p152Checked p153Checked

theorem part151To153Checked : ShapeBank.Valid part151To153 768 := ShapeBank.join p151Checked part152To153Checked

theorem part149To153Checked : ShapeBank.Valid part149To153 1280 := ShapeBank.join part149To150Checked part151To153Checked

theorem part144To153Checked : ShapeBank.Valid part144To153 2560 := ShapeBank.join part144To148Checked part149To153Checked

theorem part154To155Checked : ShapeBank.Valid part154To155 512 := ShapeBank.join p154Checked p155Checked

theorem part157To158Checked : ShapeBank.Valid part157To158 512 := ShapeBank.join p157Checked p158Checked

theorem part156To158Checked : ShapeBank.Valid part156To158 768 := ShapeBank.join p156Checked part157To158Checked

theorem part154To158Checked : ShapeBank.Valid part154To158 1280 := ShapeBank.join part154To155Checked part156To158Checked

theorem part160To161Checked : ShapeBank.Valid part160To161 512 := ShapeBank.join p160Checked p161Checked

theorem part159To161Checked : ShapeBank.Valid part159To161 768 := ShapeBank.join p159Checked part160To161Checked

theorem part163To164Checked : ShapeBank.Valid part163To164 301 := ShapeBank.join p163Checked p164Checked

theorem part162To164Checked : ShapeBank.Valid part162To164 557 := ShapeBank.join p162Checked part163To164Checked

theorem part159To164Checked : ShapeBank.Valid part159To164 1325 := ShapeBank.join part159To161Checked part162To164Checked

theorem part154To164Checked : ShapeBank.Valid part154To164 2605 := ShapeBank.join part154To158Checked part159To164Checked

theorem part144To164Checked : ShapeBank.Valid part144To164 5165 := ShapeBank.join part144To153Checked part154To164Checked

theorem part123To164Checked : ShapeBank.Valid part123To164 10541 := ShapeBank.join part123To143Checked part144To164Checked

theorem part082To164Checked : ShapeBank.Valid part082To164 21037 := ShapeBank.join part082To122Checked part123To164Checked

theorem pairsChecked : ShapeBank.Valid pairs 42029 := ShapeBank.join part000To081Checked part082To164Checked


end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables
