import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.RegionCoverGlue000

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode08073 : (⟨(7 / 16), (57 / 128), (147 / 128), (37 / 32)⟩ : Rectangle).Covered :=
  globalBox4041 globalRepelling1906

theorem globalCoverNode08074 : (⟨(7 / 16), (57 / 128), (73 / 64), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (147 / 128) globalCoverNode08072 globalCoverNode08073

theorem globalCoverNode08075 : (⟨(57 / 128), (115 / 256), (73 / 64), (293 / 256)⟩ : Rectangle).Covered :=
  globalBox4042 globalRepelling1907

theorem globalCoverNode08076 : (⟨(57 / 128), (229 / 512), (293 / 256), (587 / 512)⟩ : Rectangle).Covered :=
  globalBox4043 globalRepelling1908

theorem globalCoverNode08077 : (⟨(57 / 128), (229 / 512), (587 / 512), (147 / 128)⟩ : Rectangle).Covered :=
  globalBox4044 globalRepelling1909

theorem globalCoverNode08078 : (⟨(57 / 128), (229 / 512), (293 / 256), (147 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (587 / 512) globalCoverNode08076 globalCoverNode08077

theorem globalCoverNode08079 : (⟨(229 / 512), (115 / 256), (293 / 256), (587 / 512)⟩ : Rectangle).Covered :=
  globalBox4045 globalRepelling1910

theorem globalCoverNode08080 : (⟨(229 / 512), (115 / 256), (587 / 512), (147 / 128)⟩ : Rectangle).Covered :=
  globalBox4046 globalRepelling1911

theorem globalCoverNode08081 : (⟨(229 / 512), (115 / 256), (293 / 256), (147 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (587 / 512) globalCoverNode08079 globalCoverNode08080

theorem globalCoverNode08082 : (⟨(57 / 128), (115 / 256), (293 / 256), (147 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (229 / 512) globalCoverNode08078 globalCoverNode08081

theorem globalCoverNode08083 : (⟨(57 / 128), (115 / 256), (73 / 64), (147 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (293 / 256) globalCoverNode08075 globalCoverNode08082

theorem globalCoverNode08084 : (⟨(115 / 256), (29 / 64), (73 / 64), (293 / 256)⟩ : Rectangle).Covered :=
  globalBox4047 globalRepelling1912

theorem globalCoverNode08085 : (⟨(115 / 256), (231 / 512), (293 / 256), (587 / 512)⟩ : Rectangle).Covered :=
  globalBox4048 globalRepelling1913

theorem globalCoverNode08086 : (⟨(115 / 256), (461 / 1024), (587 / 512), (1175 / 1024)⟩ : Rectangle).Covered :=
  globalBox4049 globalRepelling1914

theorem globalCoverNode08087 : (⟨(115 / 256), (461 / 1024), (1175 / 1024), (147 / 128)⟩ : Rectangle).Covered :=
  globalBox4050 globalRepelling1915

theorem globalCoverNode08088 : (⟨(115 / 256), (461 / 1024), (587 / 512), (147 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1175 / 1024) globalCoverNode08086 globalCoverNode08087

theorem globalCoverNode08089 : (⟨(461 / 1024), (231 / 512), (587 / 512), (1175 / 1024)⟩ : Rectangle).Covered :=
  globalBox4051 globalRepelling1916

theorem globalCoverNode08090 : (⟨(461 / 1024), (231 / 512), (1175 / 1024), (147 / 128)⟩ : Rectangle).Covered :=
  globalBox4052 globalRepelling1917

theorem globalCoverNode08091 : (⟨(461 / 1024), (231 / 512), (587 / 512), (147 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1175 / 1024) globalCoverNode08089 globalCoverNode08090

theorem globalCoverNode08092 : (⟨(115 / 256), (231 / 512), (587 / 512), (147 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (461 / 1024) globalCoverNode08088 globalCoverNode08091

theorem globalCoverNode08093 : (⟨(115 / 256), (231 / 512), (293 / 256), (147 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (587 / 512) globalCoverNode08085 globalCoverNode08092

theorem globalCoverNode08094 : (⟨(231 / 512), (29 / 64), (293 / 256), (587 / 512)⟩ : Rectangle).Covered :=
  globalBox4053 globalRepelling1918

theorem globalCoverNode08095 : (⟨(231 / 512), (463 / 1024), (587 / 512), (1175 / 1024)⟩ : Rectangle).Covered :=
  globalBox4054 globalRepelling1919

theorem globalCoverNode08096 : (⟨(231 / 512), (463 / 1024), (1175 / 1024), (147 / 128)⟩ : Rectangle).Covered :=
  globalBox4055 globalRepelling1920

theorem globalCoverNode08097 : (⟨(231 / 512), (463 / 1024), (587 / 512), (147 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1175 / 1024) globalCoverNode08095 globalCoverNode08096

theorem globalCoverNode08098 : (⟨(463 / 1024), (29 / 64), (587 / 512), (1175 / 1024)⟩ : Rectangle).Covered :=
  globalBox4056 globalRepelling1921

theorem globalCoverNode08099 : (⟨(463 / 1024), (29 / 64), (1175 / 1024), (147 / 128)⟩ : Rectangle).Covered :=
  globalBox4057 globalRepelling1922

theorem globalCoverNode08100 : (⟨(463 / 1024), (29 / 64), (587 / 512), (147 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1175 / 1024) globalCoverNode08098 globalCoverNode08099

theorem globalCoverNode08101 : (⟨(231 / 512), (29 / 64), (587 / 512), (147 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (463 / 1024) globalCoverNode08097 globalCoverNode08100

theorem globalCoverNode08102 : (⟨(231 / 512), (29 / 64), (293 / 256), (147 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (587 / 512) globalCoverNode08094 globalCoverNode08101

theorem globalCoverNode08103 : (⟨(115 / 256), (29 / 64), (293 / 256), (147 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (231 / 512) globalCoverNode08093 globalCoverNode08102

theorem globalCoverNode08104 : (⟨(115 / 256), (29 / 64), (73 / 64), (147 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (293 / 256) globalCoverNode08084 globalCoverNode08103

theorem globalCoverNode08105 : (⟨(57 / 128), (29 / 64), (73 / 64), (147 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (115 / 256) globalCoverNode08083 globalCoverNode08104

theorem globalCoverNode08106 : (⟨(57 / 128), (115 / 256), (147 / 128), (295 / 256)⟩ : Rectangle).Covered :=
  globalBox4058 globalRepelling1923

theorem globalCoverNode08107 : (⟨(57 / 128), (115 / 256), (295 / 256), (37 / 32)⟩ : Rectangle).Covered :=
  globalBox4059 globalRepelling1924

theorem globalCoverNode08108 : (⟨(57 / 128), (115 / 256), (147 / 128), (37 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (295 / 256) globalCoverNode08106 globalCoverNode08107

theorem globalCoverNode08109 : (⟨(115 / 256), (461 / 1024), (147 / 128), (1177 / 1024)⟩ : Rectangle).Covered :=
  globalBox4060 globalRepelling1925

theorem globalCoverNode08110 : (⟨(115 / 256), (461 / 1024), (1177 / 1024), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4061 globalRepelling1926

theorem globalCoverNode08111 : (⟨(115 / 256), (461 / 1024), (147 / 128), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1177 / 1024) globalCoverNode08109 globalCoverNode08110

theorem globalCoverNode08112 : (⟨(461 / 1024), (231 / 512), (147 / 128), (1177 / 1024)⟩ : Rectangle).Covered :=
  globalBox4062 globalRepelling1927

theorem globalCoverNode08113 : (⟨(461 / 1024), (231 / 512), (1177 / 1024), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4063 globalRepelling1928

theorem globalCoverNode08114 : (⟨(461 / 1024), (231 / 512), (147 / 128), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1177 / 1024) globalCoverNode08112 globalCoverNode08113

theorem globalCoverNode08115 : (⟨(115 / 256), (231 / 512), (147 / 128), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (461 / 1024) globalCoverNode08111 globalCoverNode08114

theorem globalCoverNode08116 : (⟨(115 / 256), (231 / 512), (589 / 512), (295 / 256)⟩ : Rectangle).Covered :=
  globalBox4064 globalRepelling1929

theorem globalCoverNode08117 : (⟨(115 / 256), (231 / 512), (147 / 128), (295 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (589 / 512) globalCoverNode08115 globalCoverNode08116

theorem globalCoverNode08118 : (⟨(231 / 512), (925 / 2048), (147 / 128), (2353 / 2048)⟩ : Rectangle).Covered :=
  globalBox4065 globalRepelling1930

theorem globalCoverNode08119 : (⟨(231 / 512), (925 / 2048), (2353 / 2048), (1177 / 1024)⟩ : Rectangle).Covered :=
  globalBox4066 globalRepelling1931

theorem globalCoverNode08120 : (⟨(231 / 512), (925 / 2048), (147 / 128), (1177 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2353 / 2048) globalCoverNode08118 globalCoverNode08119

theorem globalCoverNode08121 : (⟨(925 / 2048), (463 / 1024), (147 / 128), (2353 / 2048)⟩ : Rectangle).Covered :=
  globalBox4067 globalRepelling1932

theorem globalCoverNode08122 : (⟨(925 / 2048), (463 / 1024), (2353 / 2048), (1177 / 1024)⟩ : Rectangle).Covered :=
  globalBox4068 globalRepelling1933

theorem globalCoverNode08123 : (⟨(925 / 2048), (463 / 1024), (147 / 128), (1177 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2353 / 2048) globalCoverNode08121 globalCoverNode08122

theorem globalCoverNode08124 : (⟨(231 / 512), (463 / 1024), (147 / 128), (1177 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (925 / 2048) globalCoverNode08120 globalCoverNode08123

theorem globalCoverNode08125 : (⟨(231 / 512), (925 / 2048), (1177 / 1024), (2355 / 2048)⟩ : Rectangle).Covered :=
  globalBox4069 globalRepelling1934

theorem globalCoverNode08126 : (⟨(231 / 512), (925 / 2048), (2355 / 2048), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4070 globalRepelling1935

theorem globalCoverNode08127 : (⟨(231 / 512), (925 / 2048), (1177 / 1024), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2355 / 2048) globalCoverNode08125 globalCoverNode08126

theorem globalCoverNode08128 : (⟨(925 / 2048), (463 / 1024), (1177 / 1024), (2355 / 2048)⟩ : Rectangle).Covered :=
  globalBox4071 globalRepelling1936

theorem globalCoverNode08129 : (⟨(925 / 2048), (463 / 1024), (2355 / 2048), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4072 globalRepelling1937

theorem globalCoverNode08130 : (⟨(925 / 2048), (463 / 1024), (1177 / 1024), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2355 / 2048) globalCoverNode08128 globalCoverNode08129

theorem globalCoverNode08131 : (⟨(231 / 512), (463 / 1024), (1177 / 1024), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (925 / 2048) globalCoverNode08127 globalCoverNode08130

theorem globalCoverNode08132 : (⟨(231 / 512), (463 / 1024), (147 / 128), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (1177 / 1024) globalCoverNode08124 globalCoverNode08131

theorem globalCoverNode08133 : (⟨(463 / 1024), (927 / 2048), (147 / 128), (2353 / 2048)⟩ : Rectangle).Covered :=
  globalBox4073 globalRepelling1938

theorem globalCoverNode08134 : (⟨(463 / 1024), (927 / 2048), (2353 / 2048), (1177 / 1024)⟩ : Rectangle).Covered :=
  globalBox4074 globalRepelling1939

theorem globalCoverNode08135 : (⟨(463 / 1024), (927 / 2048), (147 / 128), (1177 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2353 / 2048) globalCoverNode08133 globalCoverNode08134

theorem globalCoverNode08136 : (⟨(927 / 2048), (29 / 64), (147 / 128), (2353 / 2048)⟩ : Rectangle).Covered :=
  globalBox4075 globalRepelling1940

theorem globalCoverNode08137 : (⟨(927 / 2048), (29 / 64), (2353 / 2048), (1177 / 1024)⟩ : Rectangle).Covered :=
  globalBox4076 globalRepelling1941

theorem globalCoverNode08138 : (⟨(927 / 2048), (29 / 64), (147 / 128), (1177 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2353 / 2048) globalCoverNode08136 globalCoverNode08137

theorem globalCoverNode08139 : (⟨(463 / 1024), (29 / 64), (147 / 128), (1177 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (927 / 2048) globalCoverNode08135 globalCoverNode08138

theorem globalCoverNode08140 : (⟨(463 / 1024), (1853 / 4096), (1177 / 1024), (4709 / 4096)⟩ : Rectangle).Covered :=
  globalBox4077 globalRepelling1942

theorem globalCoverNode08141 : (⟨(463 / 1024), (1853 / 4096), (4709 / 4096), (2355 / 2048)⟩ : Rectangle).Covered :=
  globalBox4078 globalRepelling1943

theorem globalCoverNode08142 : (⟨(463 / 1024), (1853 / 4096), (1177 / 1024), (2355 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4709 / 4096) globalCoverNode08140 globalCoverNode08141

theorem globalCoverNode08143 : (⟨(1853 / 4096), (927 / 2048), (1177 / 1024), (4709 / 4096)⟩ : Rectangle).Covered :=
  globalBox4079 globalRepelling1944

theorem globalCoverNode08144 : (⟨(1853 / 4096), (927 / 2048), (4709 / 4096), (2355 / 2048)⟩ : Rectangle).Covered :=
  globalBox4080 globalRepelling1945

theorem globalCoverNode08145 : (⟨(1853 / 4096), (927 / 2048), (1177 / 1024), (2355 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4709 / 4096) globalCoverNode08143 globalCoverNode08144

theorem globalCoverNode08146 : (⟨(463 / 1024), (927 / 2048), (1177 / 1024), (2355 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1853 / 4096) globalCoverNode08142 globalCoverNode08145

theorem globalCoverNode08147 : (⟨(463 / 1024), (1853 / 4096), (2355 / 2048), (4711 / 4096)⟩ : Rectangle).Covered :=
  globalBox4081 globalRepelling1946

theorem globalCoverNode08148 : (⟨(463 / 1024), (1853 / 4096), (4711 / 4096), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4082 globalRepelling1947

theorem globalCoverNode08149 : (⟨(463 / 1024), (1853 / 4096), (2355 / 2048), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4711 / 4096) globalCoverNode08147 globalCoverNode08148

theorem globalCoverNode08150 : (⟨(1853 / 4096), (927 / 2048), (2355 / 2048), (4711 / 4096)⟩ : Rectangle).Covered :=
  globalBox4083 globalRepelling1948

theorem globalCoverNode08151 : (⟨(1853 / 4096), (927 / 2048), (4711 / 4096), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4084 globalRepelling1949

theorem globalCoverNode08152 : (⟨(1853 / 4096), (927 / 2048), (2355 / 2048), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4711 / 4096) globalCoverNode08150 globalCoverNode08151

theorem globalCoverNode08153 : (⟨(463 / 1024), (927 / 2048), (2355 / 2048), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1853 / 4096) globalCoverNode08149 globalCoverNode08152

theorem globalCoverNode08154 : (⟨(463 / 1024), (927 / 2048), (1177 / 1024), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (2355 / 2048) globalCoverNode08146 globalCoverNode08153

theorem globalCoverNode08155 : (⟨(927 / 2048), (1855 / 4096), (1177 / 1024), (4709 / 4096)⟩ : Rectangle).Covered :=
  globalBox4085 globalRepelling1950

theorem globalCoverNode08156 : (⟨(927 / 2048), (1855 / 4096), (4709 / 4096), (2355 / 2048)⟩ : Rectangle).Covered :=
  globalBox4086 globalRepelling1951

theorem globalCoverNode08157 : (⟨(927 / 2048), (1855 / 4096), (1177 / 1024), (2355 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4709 / 4096) globalCoverNode08155 globalCoverNode08156

theorem globalCoverNode08158 : (⟨(1855 / 4096), (29 / 64), (1177 / 1024), (4709 / 4096)⟩ : Rectangle).Covered :=
  globalBox4087 globalRepelling1952

theorem globalCoverNode08159 : (⟨(1855 / 4096), (3711 / 8192), (4709 / 4096), (9419 / 8192)⟩ : Rectangle).Covered :=
  globalBox4088 globalRepelling1953

theorem globalCoverNode08160 : (⟨(1855 / 4096), (3711 / 8192), (9419 / 8192), (2355 / 2048)⟩ : Rectangle).Covered :=
  globalBox4089 globalRepelling1954

theorem globalCoverNode08161 : (⟨(1855 / 4096), (3711 / 8192), (4709 / 4096), (2355 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9419 / 8192) globalCoverNode08159 globalCoverNode08160

theorem globalCoverNode08162 : (⟨(3711 / 8192), (29 / 64), (4709 / 4096), (9419 / 8192)⟩ : Rectangle).Covered :=
  globalBox4090 globalRepelling1955

theorem globalCoverNode08163 : (⟨(3711 / 8192), (29 / 64), (9419 / 8192), (2355 / 2048)⟩ : Rectangle).Covered :=
  globalBox4091 globalRepelling1956

theorem globalCoverNode08164 : (⟨(3711 / 8192), (29 / 64), (4709 / 4096), (2355 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9419 / 8192) globalCoverNode08162 globalCoverNode08163

theorem globalCoverNode08165 : (⟨(1855 / 4096), (29 / 64), (4709 / 4096), (2355 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3711 / 8192) globalCoverNode08161 globalCoverNode08164

theorem globalCoverNode08166 : (⟨(1855 / 4096), (29 / 64), (1177 / 1024), (2355 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (4709 / 4096) globalCoverNode08158 globalCoverNode08165

theorem globalCoverNode08167 : (⟨(927 / 2048), (29 / 64), (1177 / 1024), (2355 / 2048)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (1855 / 4096) globalCoverNode08157 globalCoverNode08166

theorem globalCoverNode08168 : (⟨(927 / 2048), (3709 / 8192), (2355 / 2048), (9421 / 8192)⟩ : Rectangle).Covered :=
  globalBox4092 globalRepelling1957

theorem globalCoverNode08169 : (⟨(927 / 2048), (3709 / 8192), (9421 / 8192), (4711 / 4096)⟩ : Rectangle).Covered :=
  globalBox4093 globalRepelling1958

theorem globalCoverNode08170 : (⟨(927 / 2048), (3709 / 8192), (2355 / 2048), (4711 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9421 / 8192) globalCoverNode08168 globalCoverNode08169

theorem globalCoverNode08171 : (⟨(3709 / 8192), (1855 / 4096), (2355 / 2048), (9421 / 8192)⟩ : Rectangle).Covered :=
  globalBox4094 globalRepelling1959

theorem globalCoverNode08172 : (⟨(3709 / 8192), (7419 / 16384), (9421 / 8192), (18843 / 16384)⟩ : Rectangle).Covered :=
  globalBox4095 globalRepelling1960

theorem globalCoverNode08173 : (⟨(3709 / 8192), (7419 / 16384), (18843 / 16384), (4711 / 4096)⟩ : Rectangle).Covered :=
  globalBox4096 globalRepelling1961

theorem globalCoverNode08174 : (⟨(3709 / 8192), (7419 / 16384), (9421 / 8192), (4711 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (18843 / 16384) globalCoverNode08172 globalCoverNode08173

theorem globalCoverNode08175 : (⟨(7419 / 16384), (1855 / 4096), (9421 / 8192), (18843 / 16384)⟩ : Rectangle).Covered :=
  globalBox4097 globalRepelling1962

theorem globalCoverNode08176 : (⟨(7419 / 16384), (1855 / 4096), (18843 / 16384), (4711 / 4096)⟩ : Rectangle).Covered :=
  globalBox4098 globalRepelling1963

theorem globalCoverNode08177 : (⟨(7419 / 16384), (1855 / 4096), (9421 / 8192), (4711 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (18843 / 16384) globalCoverNode08175 globalCoverNode08176

theorem globalCoverNode08178 : (⟨(3709 / 8192), (1855 / 4096), (9421 / 8192), (4711 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7419 / 16384) globalCoverNode08174 globalCoverNode08177

theorem globalCoverNode08179 : (⟨(3709 / 8192), (1855 / 4096), (2355 / 2048), (4711 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9421 / 8192) globalCoverNode08171 globalCoverNode08178

theorem globalCoverNode08180 : (⟨(927 / 2048), (1855 / 4096), (2355 / 2048), (4711 / 4096)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (3709 / 8192) globalCoverNode08170 globalCoverNode08179

theorem globalCoverNode08181 : (⟨(927 / 2048), (3709 / 8192), (4711 / 4096), (9423 / 8192)⟩ : Rectangle).Covered :=
  globalBox4099 globalRepelling1964

theorem globalCoverNode08182 : (⟨(927 / 2048), (3709 / 8192), (9423 / 8192), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4100 globalRepelling1965

theorem globalCoverNode08183 : (⟨(927 / 2048), (3709 / 8192), (4711 / 4096), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9423 / 8192) globalCoverNode08181 globalCoverNode08182

theorem globalCoverNode08184 : (⟨(3709 / 8192), (7419 / 16384), (4711 / 4096), (18845 / 16384)⟩ : Rectangle).Covered :=
  globalBox4101 globalRepelling1966

theorem globalCoverNode08185 : (⟨(3709 / 8192), (7419 / 16384), (18845 / 16384), (9423 / 8192)⟩ : Rectangle).Covered :=
  globalBox4102 globalRepelling1967

theorem globalCoverNode08186 : (⟨(3709 / 8192), (7419 / 16384), (4711 / 4096), (9423 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (18845 / 16384) globalCoverNode08184 globalCoverNode08185

theorem globalCoverNode08187 : (⟨(7419 / 16384), (1855 / 4096), (4711 / 4096), (18845 / 16384)⟩ : Rectangle).Covered :=
  globalBox4103 globalRepelling1968

theorem globalCoverNode08188 : (⟨(7419 / 16384), (14839 / 32768), (18845 / 16384), (37691 / 32768)⟩ : Rectangle).Covered :=
  globalBox4104 globalRepelling1969

theorem globalCoverNode08189 : (⟨(7419 / 16384), (14839 / 32768), (37691 / 32768), (9423 / 8192)⟩ : Rectangle).Covered :=
  globalBox4105 globalRepelling1970

theorem globalCoverNode08190 : (⟨(7419 / 16384), (14839 / 32768), (18845 / 16384), (9423 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37691 / 32768) globalCoverNode08188 globalCoverNode08189

theorem globalCoverNode08191 : (⟨(14839 / 32768), (1855 / 4096), (18845 / 16384), (37691 / 32768)⟩ : Rectangle).Covered :=
  globalBox4106 globalEscape2008

theorem globalCoverNode08192 : (⟨(14839 / 32768), (1855 / 4096), (37691 / 32768), (9423 / 8192)⟩ : Rectangle).Covered :=
  globalBox4107 globalRepelling1971

theorem globalCoverNode08193 : (⟨(14839 / 32768), (1855 / 4096), (18845 / 16384), (9423 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (37691 / 32768) globalCoverNode08191 globalCoverNode08192

theorem globalCoverNode08194 : (⟨(7419 / 16384), (1855 / 4096), (18845 / 16384), (9423 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (14839 / 32768) globalCoverNode08190 globalCoverNode08193

theorem globalCoverNode08195 : (⟨(7419 / 16384), (1855 / 4096), (4711 / 4096), (9423 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (18845 / 16384) globalCoverNode08187 globalCoverNode08194

theorem globalCoverNode08196 : (⟨(3709 / 8192), (1855 / 4096), (4711 / 4096), (9423 / 8192)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (7419 / 16384) globalCoverNode08186 globalCoverNode08195

theorem globalCoverNode08197 : (⟨(3709 / 8192), (7419 / 16384), (9423 / 8192), (18847 / 16384)⟩ : Rectangle).Covered :=
  globalBox4108 globalRepelling1972

theorem globalCoverNode08198 : (⟨(3709 / 8192), (7419 / 16384), (18847 / 16384), (589 / 512)⟩ : Rectangle).Covered :=
  globalBox4109 globalRepelling1973

theorem globalCoverNode08199 : (⟨(3709 / 8192), (7419 / 16384), (9423 / 8192), (589 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (18847 / 16384) globalCoverNode08197 globalCoverNode08198

theorem globalCoverNode08200 : (⟨(7419 / 16384), (14839 / 32768), (9423 / 8192), (37693 / 32768)⟩ : Rectangle).Covered :=
  globalBox4110 globalRepelling1974

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalParameterCover
