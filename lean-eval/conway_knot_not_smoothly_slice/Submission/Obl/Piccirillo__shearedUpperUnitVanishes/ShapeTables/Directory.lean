-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Directory.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P000To003
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P004To007
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P008To011
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P012To015
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P016To019
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P020To023
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P024To027
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P028To031
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P032To035
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P036To039
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P040To043
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P044To047
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P048To051
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P052To055
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P056To059
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P060To063
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P064To067
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P068To071
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P072To075
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P076To079
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P080To083
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P084To087
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P088To091
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P092To095
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P096To099
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P100To103
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P104To107
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P108To111
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P112To115
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P116To119
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P120To123
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P124To127
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P128To131
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P132To135
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P136To139
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P140To143
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P144To147
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P148To151
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P152To155
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P156To159
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P160To163
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P164

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

def part000To001 : WordTape := .join 256 p000 p001

def part003To004 : WordTape := .join 256 p003 p004

def part002To004 : WordTape := .join 256 p002 part003To004

def part000To004 : WordTape := .join 512 part000To001 part002To004

def part005To006 : WordTape := .join 256 p005 p006

def part008To009 : WordTape := .join 256 p008 p009

def part007To009 : WordTape := .join 256 p007 part008To009

def part005To009 : WordTape := .join 512 part005To006 part007To009

def part000To009 : WordTape := .join 1280 part000To004 part005To009

def part010To011 : WordTape := .join 256 p010 p011

def part013To014 : WordTape := .join 256 p013 p014

def part012To014 : WordTape := .join 256 p012 part013To014

def part010To014 : WordTape := .join 512 part010To011 part012To014

def part015To016 : WordTape := .join 256 p015 p016

def part018To019 : WordTape := .join 256 p018 p019

def part017To019 : WordTape := .join 256 p017 part018To019

def part015To019 : WordTape := .join 512 part015To016 part017To019

def part010To019 : WordTape := .join 1280 part010To014 part015To019

def part000To019 : WordTape := .join 2560 part000To009 part010To019

def part020To021 : WordTape := .join 256 p020 p021

def part023To024 : WordTape := .join 256 p023 p024

def part022To024 : WordTape := .join 256 p022 part023To024

def part020To024 : WordTape := .join 512 part020To021 part022To024

def part025To026 : WordTape := .join 256 p025 p026

def part028To029 : WordTape := .join 256 p028 p029

def part027To029 : WordTape := .join 256 p027 part028To029

def part025To029 : WordTape := .join 512 part025To026 part027To029

def part020To029 : WordTape := .join 1280 part020To024 part025To029

def part030To031 : WordTape := .join 256 p030 p031

def part033To034 : WordTape := .join 256 p033 p034

def part032To034 : WordTape := .join 256 p032 part033To034

def part030To034 : WordTape := .join 512 part030To031 part032To034

def part036To037 : WordTape := .join 256 p036 p037

def part035To037 : WordTape := .join 256 p035 part036To037

def part039To040 : WordTape := .join 256 p039 p040

def part038To040 : WordTape := .join 256 p038 part039To040

def part035To040 : WordTape := .join 768 part035To037 part038To040

def part030To040 : WordTape := .join 1280 part030To034 part035To040

def part020To040 : WordTape := .join 2560 part020To029 part030To040

def part000To040 : WordTape := .join 5120 part000To019 part020To040

def part041To042 : WordTape := .join 256 p041 p042

def part044To045 : WordTape := .join 256 p044 p045

def part043To045 : WordTape := .join 256 p043 part044To045

def part041To045 : WordTape := .join 512 part041To042 part043To045

def part046To047 : WordTape := .join 256 p046 p047

def part049To050 : WordTape := .join 256 p049 p050

def part048To050 : WordTape := .join 256 p048 part049To050

def part046To050 : WordTape := .join 512 part046To047 part048To050

def part041To050 : WordTape := .join 1280 part041To045 part046To050

def part051To052 : WordTape := .join 256 p051 p052

def part054To055 : WordTape := .join 256 p054 p055

def part053To055 : WordTape := .join 256 p053 part054To055

def part051To055 : WordTape := .join 512 part051To052 part053To055

def part056To057 : WordTape := .join 256 p056 p057

def part059To060 : WordTape := .join 256 p059 p060

def part058To060 : WordTape := .join 256 p058 part059To060

def part056To060 : WordTape := .join 512 part056To057 part058To060

def part051To060 : WordTape := .join 1280 part051To055 part056To060

def part041To060 : WordTape := .join 2560 part041To050 part051To060

def part061To062 : WordTape := .join 256 p061 p062

def part064To065 : WordTape := .join 256 p064 p065

def part063To065 : WordTape := .join 256 p063 part064To065

def part061To065 : WordTape := .join 512 part061To062 part063To065

def part066To067 : WordTape := .join 256 p066 p067

def part069To070 : WordTape := .join 256 p069 p070

def part068To070 : WordTape := .join 256 p068 part069To070

def part066To070 : WordTape := .join 512 part066To067 part068To070

def part061To070 : WordTape := .join 1280 part061To065 part066To070

def part071To072 : WordTape := .join 256 p071 p072

def part074To075 : WordTape := .join 256 p074 p075

def part073To075 : WordTape := .join 256 p073 part074To075

def part071To075 : WordTape := .join 512 part071To072 part073To075

def part077To078 : WordTape := .join 256 p077 p078

def part076To078 : WordTape := .join 256 p076 part077To078

def part080To081 : WordTape := .join 256 p080 p081

def part079To081 : WordTape := .join 256 p079 part080To081

def part076To081 : WordTape := .join 768 part076To078 part079To081

def part071To081 : WordTape := .join 1280 part071To075 part076To081

def part061To081 : WordTape := .join 2560 part061To070 part071To081

def part041To081 : WordTape := .join 5120 part041To060 part061To081

def part000To081 : WordTape := .join 10496 part000To040 part041To081

def part082To083 : WordTape := .join 256 p082 p083

def part085To086 : WordTape := .join 256 p085 p086

def part084To086 : WordTape := .join 256 p084 part085To086

def part082To086 : WordTape := .join 512 part082To083 part084To086

def part087To088 : WordTape := .join 256 p087 p088

def part090To091 : WordTape := .join 256 p090 p091

def part089To091 : WordTape := .join 256 p089 part090To091

def part087To091 : WordTape := .join 512 part087To088 part089To091

def part082To091 : WordTape := .join 1280 part082To086 part087To091

def part092To093 : WordTape := .join 256 p092 p093

def part095To096 : WordTape := .join 256 p095 p096

def part094To096 : WordTape := .join 256 p094 part095To096

def part092To096 : WordTape := .join 512 part092To093 part094To096

def part097To098 : WordTape := .join 256 p097 p098

def part100To101 : WordTape := .join 256 p100 p101

def part099To101 : WordTape := .join 256 p099 part100To101

def part097To101 : WordTape := .join 512 part097To098 part099To101

def part092To101 : WordTape := .join 1280 part092To096 part097To101

def part082To101 : WordTape := .join 2560 part082To091 part092To101

def part102To103 : WordTape := .join 256 p102 p103

def part105To106 : WordTape := .join 256 p105 p106

def part104To106 : WordTape := .join 256 p104 part105To106

def part102To106 : WordTape := .join 512 part102To103 part104To106

def part107To108 : WordTape := .join 256 p107 p108

def part110To111 : WordTape := .join 256 p110 p111

def part109To111 : WordTape := .join 256 p109 part110To111

def part107To111 : WordTape := .join 512 part107To108 part109To111

def part102To111 : WordTape := .join 1280 part102To106 part107To111

def part112To113 : WordTape := .join 256 p112 p113

def part115To116 : WordTape := .join 256 p115 p116

def part114To116 : WordTape := .join 256 p114 part115To116

def part112To116 : WordTape := .join 512 part112To113 part114To116

def part118To119 : WordTape := .join 256 p118 p119

def part117To119 : WordTape := .join 256 p117 part118To119

def part121To122 : WordTape := .join 256 p121 p122

def part120To122 : WordTape := .join 256 p120 part121To122

def part117To122 : WordTape := .join 768 part117To119 part120To122

def part112To122 : WordTape := .join 1280 part112To116 part117To122

def part102To122 : WordTape := .join 2560 part102To111 part112To122

def part082To122 : WordTape := .join 5120 part082To101 part102To122

def part123To124 : WordTape := .join 256 p123 p124

def part126To127 : WordTape := .join 256 p126 p127

def part125To127 : WordTape := .join 256 p125 part126To127

def part123To127 : WordTape := .join 512 part123To124 part125To127

def part128To129 : WordTape := .join 256 p128 p129

def part131To132 : WordTape := .join 256 p131 p132

def part130To132 : WordTape := .join 256 p130 part131To132

def part128To132 : WordTape := .join 512 part128To129 part130To132

def part123To132 : WordTape := .join 1280 part123To127 part128To132

def part133To134 : WordTape := .join 256 p133 p134

def part136To137 : WordTape := .join 256 p136 p137

def part135To137 : WordTape := .join 256 p135 part136To137

def part133To137 : WordTape := .join 512 part133To134 part135To137

def part139To140 : WordTape := .join 256 p139 p140

def part138To140 : WordTape := .join 256 p138 part139To140

def part142To143 : WordTape := .join 256 p142 p143

def part141To143 : WordTape := .join 256 p141 part142To143

def part138To143 : WordTape := .join 768 part138To140 part141To143

def part133To143 : WordTape := .join 1280 part133To137 part138To143

def part123To143 : WordTape := .join 2560 part123To132 part133To143

def part144To145 : WordTape := .join 256 p144 p145

def part147To148 : WordTape := .join 256 p147 p148

def part146To148 : WordTape := .join 256 p146 part147To148

def part144To148 : WordTape := .join 512 part144To145 part146To148

def part149To150 : WordTape := .join 256 p149 p150

def part152To153 : WordTape := .join 256 p152 p153

def part151To153 : WordTape := .join 256 p151 part152To153

def part149To153 : WordTape := .join 512 part149To150 part151To153

def part144To153 : WordTape := .join 1280 part144To148 part149To153

def part154To155 : WordTape := .join 256 p154 p155

def part157To158 : WordTape := .join 256 p157 p158

def part156To158 : WordTape := .join 256 p156 part157To158

def part154To158 : WordTape := .join 512 part154To155 part156To158

def part160To161 : WordTape := .join 256 p160 p161

def part159To161 : WordTape := .join 256 p159 part160To161

def part163To164 : WordTape := .join 256 p163 p164

def part162To164 : WordTape := .join 256 p162 part163To164

def part159To164 : WordTape := .join 768 part159To161 part162To164

def part154To164 : WordTape := .join 1280 part154To158 part159To164

def part144To164 : WordTape := .join 2560 part144To153 part154To164

def part123To164 : WordTape := .join 5376 part123To143 part144To164

def part082To164 : WordTape := .join 10496 part082To122 part123To164

def pairs : WordTape := .join 20992 part000To081 part082To164


end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables
