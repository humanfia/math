import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalCoverGlue014

open Submission.Obl.relative_characteristic_wake
open Submission.Obl.localized_attachment_neutral_data

namespace Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalCoverNode03840 : (⟨(-1187 / 1024), (-2373 / 2048), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (369 / 2048) globalCoverNode03838 globalCoverNode03839

theorem globalCoverNode03841 : (⟨(-2373 / 2048), (-593 / 512), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  globalBox1927 globalEscape0965

theorem globalCoverNode03842 : (⟨(-2373 / 2048), (-593 / 512), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  globalBox1928 globalEscape0966

theorem globalCoverNode03843 : (⟨(-2373 / 2048), (-593 / 512), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (369 / 2048) globalCoverNode03841 globalCoverNode03842

theorem globalCoverNode03844 : (⟨(-1187 / 1024), (-593 / 512), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2373 / 2048) globalCoverNode03840 globalCoverNode03843

theorem globalCoverNode03845 : (⟨(-1187 / 1024), (-2373 / 2048), (185 / 1024), (371 / 2048)⟩ : Rectangle).Covered :=
  globalBox1929 globalRepelling0896

theorem globalCoverNode03846 : (⟨(-1187 / 1024), (-2373 / 2048), (371 / 2048), (93 / 512)⟩ : Rectangle).Covered :=
  globalBox1930 globalRepelling0897

theorem globalCoverNode03847 : (⟨(-1187 / 1024), (-2373 / 2048), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (371 / 2048) globalCoverNode03845 globalCoverNode03846

theorem globalCoverNode03848 : (⟨(-2373 / 2048), (-593 / 512), (185 / 1024), (371 / 2048)⟩ : Rectangle).Covered :=
  globalBox1931 globalEscape0967

theorem globalCoverNode03849 : (⟨(-2373 / 2048), (-593 / 512), (371 / 2048), (93 / 512)⟩ : Rectangle).Covered :=
  globalBox1932 globalRepelling0898

theorem globalCoverNode03850 : (⟨(-2373 / 2048), (-593 / 512), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (371 / 2048) globalCoverNode03848 globalCoverNode03849

theorem globalCoverNode03851 : (⟨(-1187 / 1024), (-593 / 512), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2373 / 2048) globalCoverNode03847 globalCoverNode03850

theorem globalCoverNode03852 : (⟨(-1187 / 1024), (-593 / 512), (23 / 128), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (185 / 1024) globalCoverNode03844 globalCoverNode03851

theorem globalCoverNode03853 : (⟨(-297 / 256), (-593 / 512), (23 / 128), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1187 / 1024) globalCoverNode03835 globalCoverNode03852

theorem globalCoverNode03854 : (⟨(-297 / 256), (-593 / 512), (93 / 512), (47 / 256)⟩ : Rectangle).Covered :=
  globalBox1933 globalRepelling0899

theorem globalCoverNode03855 : (⟨(-297 / 256), (-593 / 512), (23 / 128), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (93 / 512) globalCoverNode03853 globalCoverNode03854

theorem globalCoverNode03856 : (⟨(-593 / 512), (-2371 / 2048), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  globalBox1934 globalEscape0968

theorem globalCoverNode03857 : (⟨(-593 / 512), (-2371 / 2048), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  globalBox1935 globalEscape0969

theorem globalCoverNode03858 : (⟨(-593 / 512), (-2371 / 2048), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (369 / 2048) globalCoverNode03856 globalCoverNode03857

theorem globalCoverNode03859 : (⟨(-2371 / 2048), (-1185 / 1024), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  globalBox1936 globalEscape0970

theorem globalCoverNode03860 : (⟨(-2371 / 2048), (-1185 / 1024), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  globalBox1937 globalEscape0971

theorem globalCoverNode03861 : (⟨(-2371 / 2048), (-1185 / 1024), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (369 / 2048) globalCoverNode03859 globalCoverNode03860

theorem globalCoverNode03862 : (⟨(-593 / 512), (-1185 / 1024), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2371 / 2048) globalCoverNode03858 globalCoverNode03861

theorem globalCoverNode03863 : (⟨(-593 / 512), (-2371 / 2048), (185 / 1024), (371 / 2048)⟩ : Rectangle).Covered :=
  globalBox1938 globalEscape0972

theorem globalCoverNode03864 : (⟨(-593 / 512), (-2371 / 2048), (371 / 2048), (93 / 512)⟩ : Rectangle).Covered :=
  globalBox1939 globalEscape0973

theorem globalCoverNode03865 : (⟨(-593 / 512), (-2371 / 2048), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (371 / 2048) globalCoverNode03863 globalCoverNode03864

theorem globalCoverNode03866 : (⟨(-2371 / 2048), (-1185 / 1024), (185 / 1024), (371 / 2048)⟩ : Rectangle).Covered :=
  globalBox1940 globalEscape0974

theorem globalCoverNode03867 : (⟨(-2371 / 2048), (-1185 / 1024), (371 / 2048), (93 / 512)⟩ : Rectangle).Covered :=
  globalBox1941 globalEscape0975

theorem globalCoverNode03868 : (⟨(-2371 / 2048), (-1185 / 1024), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (371 / 2048) globalCoverNode03866 globalCoverNode03867

theorem globalCoverNode03869 : (⟨(-593 / 512), (-1185 / 1024), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2371 / 2048) globalCoverNode03865 globalCoverNode03868

theorem globalCoverNode03870 : (⟨(-593 / 512), (-1185 / 1024), (23 / 128), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (185 / 1024) globalCoverNode03862 globalCoverNode03869

theorem globalCoverNode03871 : (⟨(-1185 / 1024), (-2369 / 2048), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  globalBox1942 globalEscape0976

theorem globalCoverNode03872 : (⟨(-1185 / 1024), (-2369 / 2048), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  globalBox1943 globalEscape0977

theorem globalCoverNode03873 : (⟨(-1185 / 1024), (-2369 / 2048), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (369 / 2048) globalCoverNode03871 globalCoverNode03872

theorem globalCoverNode03874 : (⟨(-2369 / 2048), (-37 / 32), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  globalBox1944 globalEscape0978

theorem globalCoverNode03875 : (⟨(-2369 / 2048), (-37 / 32), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  globalBox1945 globalEscape0979

theorem globalCoverNode03876 : (⟨(-2369 / 2048), (-37 / 32), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (369 / 2048) globalCoverNode03874 globalCoverNode03875

theorem globalCoverNode03877 : (⟨(-1185 / 1024), (-37 / 32), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2369 / 2048) globalCoverNode03873 globalCoverNode03876

theorem globalCoverNode03878 : (⟨(-1185 / 1024), (-2369 / 2048), (185 / 1024), (371 / 2048)⟩ : Rectangle).Covered :=
  globalBox1946 globalEscape0980

theorem globalCoverNode03879 : (⟨(-1185 / 1024), (-2369 / 2048), (371 / 2048), (93 / 512)⟩ : Rectangle).Covered :=
  globalBox1947 globalEscape0981

theorem globalCoverNode03880 : (⟨(-1185 / 1024), (-2369 / 2048), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (371 / 2048) globalCoverNode03878 globalCoverNode03879

theorem globalCoverNode03881 : (⟨(-2369 / 2048), (-37 / 32), (185 / 1024), (371 / 2048)⟩ : Rectangle).Covered :=
  globalBox1948 globalEscape0982

theorem globalCoverNode03882 : (⟨(-2369 / 2048), (-37 / 32), (371 / 2048), (93 / 512)⟩ : Rectangle).Covered :=
  globalBox1949 globalEscape0983

theorem globalCoverNode03883 : (⟨(-2369 / 2048), (-37 / 32), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (371 / 2048) globalCoverNode03881 globalCoverNode03882

theorem globalCoverNode03884 : (⟨(-1185 / 1024), (-37 / 32), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2369 / 2048) globalCoverNode03880 globalCoverNode03883

theorem globalCoverNode03885 : (⟨(-1185 / 1024), (-37 / 32), (23 / 128), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (185 / 1024) globalCoverNode03877 globalCoverNode03884

theorem globalCoverNode03886 : (⟨(-593 / 512), (-37 / 32), (23 / 128), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1185 / 1024) globalCoverNode03870 globalCoverNode03885

theorem globalCoverNode03887 : (⟨(-593 / 512), (-1185 / 1024), (93 / 512), (187 / 1024)⟩ : Rectangle).Covered :=
  globalBox1950 globalRepelling0900

theorem globalCoverNode03888 : (⟨(-593 / 512), (-1185 / 1024), (187 / 1024), (47 / 256)⟩ : Rectangle).Covered :=
  globalBox1951 globalRepelling0901

theorem globalCoverNode03889 : (⟨(-593 / 512), (-1185 / 1024), (93 / 512), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (187 / 1024) globalCoverNode03887 globalCoverNode03888

theorem globalCoverNode03890 : (⟨(-1185 / 1024), (-2369 / 2048), (93 / 512), (373 / 2048)⟩ : Rectangle).Covered :=
  globalBox1952 globalRepelling0902

theorem globalCoverNode03891 : (⟨(-1185 / 1024), (-2369 / 2048), (373 / 2048), (187 / 1024)⟩ : Rectangle).Covered :=
  globalBox1953 globalRepelling0903

theorem globalCoverNode03892 : (⟨(-1185 / 1024), (-2369 / 2048), (93 / 512), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (373 / 2048) globalCoverNode03890 globalCoverNode03891

theorem globalCoverNode03893 : (⟨(-2369 / 2048), (-37 / 32), (93 / 512), (373 / 2048)⟩ : Rectangle).Covered :=
  globalBox1954 globalEscape0984

theorem globalCoverNode03894 : (⟨(-2369 / 2048), (-37 / 32), (373 / 2048), (187 / 1024)⟩ : Rectangle).Covered :=
  globalBox1955 globalRepelling0904

theorem globalCoverNode03895 : (⟨(-2369 / 2048), (-37 / 32), (93 / 512), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (373 / 2048) globalCoverNode03893 globalCoverNode03894

theorem globalCoverNode03896 : (⟨(-1185 / 1024), (-37 / 32), (93 / 512), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2369 / 2048) globalCoverNode03892 globalCoverNode03895

theorem globalCoverNode03897 : (⟨(-1185 / 1024), (-37 / 32), (187 / 1024), (47 / 256)⟩ : Rectangle).Covered :=
  globalBox1956 globalRepelling0905

theorem globalCoverNode03898 : (⟨(-1185 / 1024), (-37 / 32), (93 / 512), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (187 / 1024) globalCoverNode03896 globalCoverNode03897

theorem globalCoverNode03899 : (⟨(-593 / 512), (-37 / 32), (93 / 512), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1185 / 1024) globalCoverNode03889 globalCoverNode03898

theorem globalCoverNode03900 : (⟨(-593 / 512), (-37 / 32), (23 / 128), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (93 / 512) globalCoverNode03886 globalCoverNode03899

theorem globalCoverNode03901 : (⟨(-297 / 256), (-37 / 32), (23 / 128), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-593 / 512) globalCoverNode03855 globalCoverNode03900

theorem globalCoverNode03902 : (⟨(-297 / 256), (-593 / 512), (47 / 256), (95 / 512)⟩ : Rectangle).Covered :=
  globalBox1957 globalRepelling0906

theorem globalCoverNode03903 : (⟨(-297 / 256), (-593 / 512), (95 / 512), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox1958 globalRepelling0907

theorem globalCoverNode03904 : (⟨(-297 / 256), (-593 / 512), (47 / 256), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (95 / 512) globalCoverNode03902 globalCoverNode03903

theorem globalCoverNode03905 : (⟨(-593 / 512), (-37 / 32), (47 / 256), (95 / 512)⟩ : Rectangle).Covered :=
  globalBox1959 globalRepelling0908

theorem globalCoverNode03906 : (⟨(-593 / 512), (-37 / 32), (95 / 512), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox1960 globalRepelling0909

theorem globalCoverNode03907 : (⟨(-593 / 512), (-37 / 32), (47 / 256), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (95 / 512) globalCoverNode03905 globalCoverNode03906

theorem globalCoverNode03908 : (⟨(-297 / 256), (-37 / 32), (47 / 256), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-593 / 512) globalCoverNode03904 globalCoverNode03907

theorem globalCoverNode03909 : (⟨(-297 / 256), (-37 / 32), (23 / 128), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (47 / 256) globalCoverNode03901 globalCoverNode03908

theorem globalCoverNode03910 : (⟨(-149 / 128), (-37 / 32), (23 / 128), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-297 / 256) globalCoverNode03818 globalCoverNode03909

theorem globalCoverNode03911 : (⟨(-149 / 128), (-37 / 32), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (23 / 128) globalCoverNode03747 globalCoverNode03910

theorem globalCoverNode03912 : (⟨(-75 / 64), (-37 / 32), (11 / 64), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-149 / 128) globalCoverNode03584 globalCoverNode03911

theorem globalCoverNode03913 : (⟨(-75 / 64), (-37 / 32), (5 / 32), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (11 / 64) globalCoverNode03209 globalCoverNode03912

theorem globalCoverNode03914 : (⟨(-19 / 16), (-37 / 32), (5 / 32), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-75 / 64) globalCoverNode03196 globalCoverNode03913

theorem globalCoverNode03915 : (⟨(-19 / 16), (-37 / 32), (1 / 8), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (5 / 32) globalCoverNode02847 globalCoverNode03914

theorem globalCoverNode03916 : (⟨(-37 / 32), (-73 / 64), (1 / 8), (9 / 64)⟩ : Rectangle).Covered :=
  globalBox1961 globalRepelling0910

theorem globalCoverNode03917 : (⟨(-37 / 32), (-73 / 64), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1962 globalRepelling0911

theorem globalCoverNode03918 : (⟨(-37 / 32), (-73 / 64), (1 / 8), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9 / 64) globalCoverNode03916 globalCoverNode03917

theorem globalCoverNode03919 : (⟨(-73 / 64), (-9 / 8), (1 / 8), (9 / 64)⟩ : Rectangle).Covered :=
  globalBox1963 globalRepelling0912

theorem globalCoverNode03920 : (⟨(-73 / 64), (-9 / 8), (9 / 64), (5 / 32)⟩ : Rectangle).Covered :=
  globalBox1964 globalRepelling0913

theorem globalCoverNode03921 : (⟨(-73 / 64), (-9 / 8), (1 / 8), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (9 / 64) globalCoverNode03919 globalCoverNode03920

theorem globalCoverNode03922 : (⟨(-37 / 32), (-9 / 8), (1 / 8), (5 / 32)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-73 / 64) globalCoverNode03918 globalCoverNode03921

theorem globalCoverNode03923 : (⟨(-37 / 32), (-147 / 128), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1965 globalRepelling0914

theorem globalCoverNode03924 : (⟨(-37 / 32), (-147 / 128), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1966 globalRepelling0915

theorem globalCoverNode03925 : (⟨(-37 / 32), (-147 / 128), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (21 / 128) globalCoverNode03923 globalCoverNode03924

theorem globalCoverNode03926 : (⟨(-147 / 128), (-73 / 64), (5 / 32), (21 / 128)⟩ : Rectangle).Covered :=
  globalBox1967 globalRepelling0916

theorem globalCoverNode03927 : (⟨(-147 / 128), (-73 / 64), (21 / 128), (11 / 64)⟩ : Rectangle).Covered :=
  globalBox1968 globalRepelling0917

theorem globalCoverNode03928 : (⟨(-147 / 128), (-73 / 64), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (21 / 128) globalCoverNode03926 globalCoverNode03927

theorem globalCoverNode03929 : (⟨(-37 / 32), (-73 / 64), (5 / 32), (11 / 64)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-147 / 128) globalCoverNode03925 globalCoverNode03928

theorem globalCoverNode03930 : (⟨(-37 / 32), (-295 / 256), (11 / 64), (45 / 256)⟩ : Rectangle).Covered :=
  globalBox1969 globalRepelling0918

theorem globalCoverNode03931 : (⟨(-37 / 32), (-591 / 512), (45 / 256), (91 / 512)⟩ : Rectangle).Covered :=
  globalBox1970 globalRepelling0919

theorem globalCoverNode03932 : (⟨(-37 / 32), (-591 / 512), (91 / 512), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1971 globalRepelling0920

theorem globalCoverNode03933 : (⟨(-37 / 32), (-591 / 512), (45 / 256), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (91 / 512) globalCoverNode03931 globalCoverNode03932

theorem globalCoverNode03934 : (⟨(-591 / 512), (-295 / 256), (45 / 256), (91 / 512)⟩ : Rectangle).Covered :=
  globalBox1972 globalRepelling0921

theorem globalCoverNode03935 : (⟨(-591 / 512), (-295 / 256), (91 / 512), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1973 globalRepelling0922

theorem globalCoverNode03936 : (⟨(-591 / 512), (-295 / 256), (45 / 256), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (91 / 512) globalCoverNode03934 globalCoverNode03935

theorem globalCoverNode03937 : (⟨(-37 / 32), (-295 / 256), (45 / 256), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-591 / 512) globalCoverNode03933 globalCoverNode03936

theorem globalCoverNode03938 : (⟨(-37 / 32), (-295 / 256), (11 / 64), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (45 / 256) globalCoverNode03930 globalCoverNode03937

theorem globalCoverNode03939 : (⟨(-295 / 256), (-147 / 128), (11 / 64), (45 / 256)⟩ : Rectangle).Covered :=
  globalBox1974 globalRepelling0923

theorem globalCoverNode03940 : (⟨(-295 / 256), (-147 / 128), (45 / 256), (23 / 128)⟩ : Rectangle).Covered :=
  globalBox1975 globalRepelling0924

theorem globalCoverNode03941 : (⟨(-295 / 256), (-147 / 128), (11 / 64), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (45 / 256) globalCoverNode03939 globalCoverNode03940

theorem globalCoverNode03942 : (⟨(-37 / 32), (-147 / 128), (11 / 64), (23 / 128)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-295 / 256) globalCoverNode03938 globalCoverNode03941

theorem globalCoverNode03943 : (⟨(-37 / 32), (-2367 / 2048), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  globalBox1976 globalEscape0985

theorem globalCoverNode03944 : (⟨(-37 / 32), (-2367 / 2048), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  globalBox1977 globalEscape0986

theorem globalCoverNode03945 : (⟨(-37 / 32), (-2367 / 2048), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (369 / 2048) globalCoverNode03943 globalCoverNode03944

theorem globalCoverNode03946 : (⟨(-2367 / 2048), (-1183 / 1024), (23 / 128), (369 / 2048)⟩ : Rectangle).Covered :=
  globalBox1978 globalEscape0987

theorem globalCoverNode03947 : (⟨(-2367 / 2048), (-1183 / 1024), (369 / 2048), (185 / 1024)⟩ : Rectangle).Covered :=
  globalBox1979 globalEscape0988

theorem globalCoverNode03948 : (⟨(-2367 / 2048), (-1183 / 1024), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (369 / 2048) globalCoverNode03946 globalCoverNode03947

theorem globalCoverNode03949 : (⟨(-37 / 32), (-1183 / 1024), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2367 / 2048) globalCoverNode03945 globalCoverNode03948

theorem globalCoverNode03950 : (⟨(-37 / 32), (-2367 / 2048), (185 / 1024), (371 / 2048)⟩ : Rectangle).Covered :=
  globalBox1980 globalEscape0989

theorem globalCoverNode03951 : (⟨(-37 / 32), (-2367 / 2048), (371 / 2048), (93 / 512)⟩ : Rectangle).Covered :=
  globalBox1981 globalEscape0990

theorem globalCoverNode03952 : (⟨(-37 / 32), (-2367 / 2048), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (371 / 2048) globalCoverNode03950 globalCoverNode03951

theorem globalCoverNode03953 : (⟨(-2367 / 2048), (-1183 / 1024), (185 / 1024), (371 / 2048)⟩ : Rectangle).Covered :=
  globalBox1982 globalEscape0991

theorem globalCoverNode03954 : (⟨(-2367 / 2048), (-1183 / 1024), (371 / 2048), (93 / 512)⟩ : Rectangle).Covered :=
  globalBox1983 globalEscape0992

theorem globalCoverNode03955 : (⟨(-2367 / 2048), (-1183 / 1024), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (371 / 2048) globalCoverNode03953 globalCoverNode03954

theorem globalCoverNode03956 : (⟨(-37 / 32), (-1183 / 1024), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2367 / 2048) globalCoverNode03952 globalCoverNode03955

theorem globalCoverNode03957 : (⟨(-37 / 32), (-1183 / 1024), (23 / 128), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (185 / 1024) globalCoverNode03949 globalCoverNode03956

theorem globalCoverNode03958 : (⟨(-1183 / 1024), (-591 / 512), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  globalBox1984 globalRepelling0925

theorem globalCoverNode03959 : (⟨(-1183 / 1024), (-2365 / 2048), (185 / 1024), (371 / 2048)⟩ : Rectangle).Covered :=
  globalBox1985 globalEscape0993

theorem globalCoverNode03960 : (⟨(-1183 / 1024), (-2365 / 2048), (371 / 2048), (93 / 512)⟩ : Rectangle).Covered :=
  globalBox1986 globalEscape0994

theorem globalCoverNode03961 : (⟨(-1183 / 1024), (-2365 / 2048), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (371 / 2048) globalCoverNode03959 globalCoverNode03960

theorem globalCoverNode03962 : (⟨(-2365 / 2048), (-591 / 512), (185 / 1024), (371 / 2048)⟩ : Rectangle).Covered :=
  globalBox1987 globalEscape0995

theorem globalCoverNode03963 : (⟨(-2365 / 2048), (-591 / 512), (371 / 2048), (93 / 512)⟩ : Rectangle).Covered :=
  globalBox1988 globalEscape0996

theorem globalCoverNode03964 : (⟨(-2365 / 2048), (-591 / 512), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (371 / 2048) globalCoverNode03962 globalCoverNode03963

theorem globalCoverNode03965 : (⟨(-1183 / 1024), (-591 / 512), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2365 / 2048) globalCoverNode03961 globalCoverNode03964

theorem globalCoverNode03966 : (⟨(-1183 / 1024), (-591 / 512), (23 / 128), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (185 / 1024) globalCoverNode03958 globalCoverNode03965

theorem globalCoverNode03967 : (⟨(-37 / 32), (-591 / 512), (23 / 128), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1183 / 1024) globalCoverNode03957 globalCoverNode03966

theorem globalCoverNode03968 : (⟨(-37 / 32), (-2367 / 2048), (93 / 512), (373 / 2048)⟩ : Rectangle).Covered :=
  globalBox1989 globalEscape0997

theorem globalCoverNode03969 : (⟨(-37 / 32), (-2367 / 2048), (373 / 2048), (187 / 1024)⟩ : Rectangle).Covered :=
  globalBox1990 globalRepelling0926

theorem globalCoverNode03970 : (⟨(-37 / 32), (-2367 / 2048), (93 / 512), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (373 / 2048) globalCoverNode03968 globalCoverNode03969

theorem globalCoverNode03971 : (⟨(-2367 / 2048), (-1183 / 1024), (93 / 512), (373 / 2048)⟩ : Rectangle).Covered :=
  globalBox1991 globalEscape0998

theorem globalCoverNode03972 : (⟨(-2367 / 2048), (-1183 / 1024), (373 / 2048), (187 / 1024)⟩ : Rectangle).Covered :=
  globalBox1992 globalEscape0999

theorem globalCoverNode03973 : (⟨(-2367 / 2048), (-1183 / 1024), (93 / 512), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (373 / 2048) globalCoverNode03971 globalCoverNode03972

theorem globalCoverNode03974 : (⟨(-37 / 32), (-1183 / 1024), (93 / 512), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2367 / 2048) globalCoverNode03970 globalCoverNode03973

theorem globalCoverNode03975 : (⟨(-37 / 32), (-1183 / 1024), (187 / 1024), (47 / 256)⟩ : Rectangle).Covered :=
  globalBox1993 globalRepelling0927

theorem globalCoverNode03976 : (⟨(-37 / 32), (-1183 / 1024), (93 / 512), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (187 / 1024) globalCoverNode03974 globalCoverNode03975

theorem globalCoverNode03977 : (⟨(-1183 / 1024), (-2365 / 2048), (93 / 512), (373 / 2048)⟩ : Rectangle).Covered :=
  globalBox1994 globalEscape1000

theorem globalCoverNode03978 : (⟨(-1183 / 1024), (-2365 / 2048), (373 / 2048), (187 / 1024)⟩ : Rectangle).Covered :=
  globalBox1995 globalEscape1001

theorem globalCoverNode03979 : (⟨(-1183 / 1024), (-2365 / 2048), (93 / 512), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (373 / 2048) globalCoverNode03977 globalCoverNode03978

theorem globalCoverNode03980 : (⟨(-2365 / 2048), (-591 / 512), (93 / 512), (373 / 2048)⟩ : Rectangle).Covered :=
  globalBox1996 globalEscape1002

theorem globalCoverNode03981 : (⟨(-2365 / 2048), (-591 / 512), (373 / 2048), (187 / 1024)⟩ : Rectangle).Covered :=
  globalBox1997 globalEscape1003

theorem globalCoverNode03982 : (⟨(-2365 / 2048), (-591 / 512), (93 / 512), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (373 / 2048) globalCoverNode03980 globalCoverNode03981

theorem globalCoverNode03983 : (⟨(-1183 / 1024), (-591 / 512), (93 / 512), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2365 / 2048) globalCoverNode03979 globalCoverNode03982

theorem globalCoverNode03984 : (⟨(-1183 / 1024), (-2365 / 2048), (187 / 1024), (375 / 2048)⟩ : Rectangle).Covered :=
  globalBox1998 globalEscape1004

theorem globalCoverNode03985 : (⟨(-1183 / 1024), (-2365 / 2048), (375 / 2048), (47 / 256)⟩ : Rectangle).Covered :=
  globalBox1999 globalEscape1005

theorem globalCoverNode03986 : (⟨(-1183 / 1024), (-2365 / 2048), (187 / 1024), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (375 / 2048) globalCoverNode03984 globalCoverNode03985

theorem globalCoverNode03987 : (⟨(-2365 / 2048), (-591 / 512), (187 / 1024), (375 / 2048)⟩ : Rectangle).Covered :=
  globalBox2000 globalEscape1006

theorem globalCoverNode03988 : (⟨(-2365 / 2048), (-591 / 512), (375 / 2048), (47 / 256)⟩ : Rectangle).Covered :=
  globalBox2001 globalEscape1007

theorem globalCoverNode03989 : (⟨(-2365 / 2048), (-591 / 512), (187 / 1024), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (375 / 2048) globalCoverNode03987 globalCoverNode03988

theorem globalCoverNode03990 : (⟨(-1183 / 1024), (-591 / 512), (187 / 1024), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2365 / 2048) globalCoverNode03986 globalCoverNode03989

theorem globalCoverNode03991 : (⟨(-1183 / 1024), (-591 / 512), (93 / 512), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (187 / 1024) globalCoverNode03983 globalCoverNode03990

theorem globalCoverNode03992 : (⟨(-37 / 32), (-591 / 512), (93 / 512), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1183 / 1024) globalCoverNode03976 globalCoverNode03991

theorem globalCoverNode03993 : (⟨(-37 / 32), (-591 / 512), (23 / 128), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (93 / 512) globalCoverNode03967 globalCoverNode03992

theorem globalCoverNode03994 : (⟨(-591 / 512), (-1181 / 1024), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  globalBox2002 globalRepelling0928

theorem globalCoverNode03995 : (⟨(-591 / 512), (-2363 / 2048), (185 / 1024), (371 / 2048)⟩ : Rectangle).Covered :=
  globalBox2003 globalEscape1008

theorem globalCoverNode03996 : (⟨(-591 / 512), (-2363 / 2048), (371 / 2048), (93 / 512)⟩ : Rectangle).Covered :=
  globalBox2004 globalEscape1009

theorem globalCoverNode03997 : (⟨(-591 / 512), (-2363 / 2048), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (371 / 2048) globalCoverNode03995 globalCoverNode03996

theorem globalCoverNode03998 : (⟨(-2363 / 2048), (-1181 / 1024), (185 / 1024), (371 / 2048)⟩ : Rectangle).Covered :=
  globalBox2005 globalEscape1010

theorem globalCoverNode03999 : (⟨(-2363 / 2048), (-1181 / 1024), (371 / 2048), (93 / 512)⟩ : Rectangle).Covered :=
  globalBox2006 globalEscape1011

theorem globalCoverNode04000 : (⟨(-2363 / 2048), (-1181 / 1024), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (371 / 2048) globalCoverNode03998 globalCoverNode03999

theorem globalCoverNode04001 : (⟨(-591 / 512), (-1181 / 1024), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2363 / 2048) globalCoverNode03997 globalCoverNode04000

theorem globalCoverNode04002 : (⟨(-591 / 512), (-1181 / 1024), (23 / 128), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (185 / 1024) globalCoverNode03994 globalCoverNode04001

theorem globalCoverNode04003 : (⟨(-1181 / 1024), (-295 / 256), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  globalBox2007 globalRepelling0929

theorem globalCoverNode04004 : (⟨(-1181 / 1024), (-295 / 256), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  globalBox2008 globalRepelling0930

theorem globalCoverNode04005 : (⟨(-1181 / 1024), (-295 / 256), (23 / 128), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (185 / 1024) globalCoverNode04003 globalCoverNode04004

theorem globalCoverNode04006 : (⟨(-591 / 512), (-295 / 256), (23 / 128), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1181 / 1024) globalCoverNode04002 globalCoverNode04005

theorem globalCoverNode04007 : (⟨(-591 / 512), (-2363 / 2048), (93 / 512), (373 / 2048)⟩ : Rectangle).Covered :=
  globalBox2009 globalEscape1012

theorem globalCoverNode04008 : (⟨(-591 / 512), (-2363 / 2048), (373 / 2048), (187 / 1024)⟩ : Rectangle).Covered :=
  globalBox2010 globalEscape1013

theorem globalCoverNode04009 : (⟨(-591 / 512), (-2363 / 2048), (93 / 512), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (373 / 2048) globalCoverNode04007 globalCoverNode04008

theorem globalCoverNode04010 : (⟨(-2363 / 2048), (-1181 / 1024), (93 / 512), (373 / 2048)⟩ : Rectangle).Covered :=
  globalBox2011 globalEscape1014

theorem globalCoverNode04011 : (⟨(-2363 / 2048), (-1181 / 1024), (373 / 2048), (187 / 1024)⟩ : Rectangle).Covered :=
  globalBox2012 globalEscape1015

theorem globalCoverNode04012 : (⟨(-2363 / 2048), (-1181 / 1024), (93 / 512), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (373 / 2048) globalCoverNode04010 globalCoverNode04011

theorem globalCoverNode04013 : (⟨(-591 / 512), (-1181 / 1024), (93 / 512), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2363 / 2048) globalCoverNode04009 globalCoverNode04012

theorem globalCoverNode04014 : (⟨(-591 / 512), (-2363 / 2048), (187 / 1024), (375 / 2048)⟩ : Rectangle).Covered :=
  globalBox2013 globalEscape1016

theorem globalCoverNode04015 : (⟨(-591 / 512), (-2363 / 2048), (375 / 2048), (47 / 256)⟩ : Rectangle).Covered :=
  globalBox2014 globalEscape1017

theorem globalCoverNode04016 : (⟨(-591 / 512), (-2363 / 2048), (187 / 1024), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (375 / 2048) globalCoverNode04014 globalCoverNode04015

theorem globalCoverNode04017 : (⟨(-2363 / 2048), (-1181 / 1024), (187 / 1024), (375 / 2048)⟩ : Rectangle).Covered :=
  globalBox2015 globalEscape1018

theorem globalCoverNode04018 : (⟨(-2363 / 2048), (-1181 / 1024), (375 / 2048), (47 / 256)⟩ : Rectangle).Covered :=
  globalBox2016 globalEscape1019

theorem globalCoverNode04019 : (⟨(-2363 / 2048), (-1181 / 1024), (187 / 1024), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (375 / 2048) globalCoverNode04017 globalCoverNode04018

theorem globalCoverNode04020 : (⟨(-591 / 512), (-1181 / 1024), (187 / 1024), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2363 / 2048) globalCoverNode04016 globalCoverNode04019

theorem globalCoverNode04021 : (⟨(-591 / 512), (-1181 / 1024), (93 / 512), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (187 / 1024) globalCoverNode04013 globalCoverNode04020

theorem globalCoverNode04022 : (⟨(-1181 / 1024), (-2361 / 2048), (93 / 512), (373 / 2048)⟩ : Rectangle).Covered :=
  globalBox2017 globalEscape1020

theorem globalCoverNode04023 : (⟨(-1181 / 1024), (-2361 / 2048), (373 / 2048), (187 / 1024)⟩ : Rectangle).Covered :=
  globalBox2018 globalEscape1021

theorem globalCoverNode04024 : (⟨(-1181 / 1024), (-2361 / 2048), (93 / 512), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (373 / 2048) globalCoverNode04022 globalCoverNode04023

theorem globalCoverNode04025 : (⟨(-2361 / 2048), (-295 / 256), (93 / 512), (373 / 2048)⟩ : Rectangle).Covered :=
  globalBox2019 globalEscape1022

theorem globalCoverNode04026 : (⟨(-2361 / 2048), (-295 / 256), (373 / 2048), (187 / 1024)⟩ : Rectangle).Covered :=
  globalBox2020 globalEscape1023

theorem globalCoverNode04027 : (⟨(-2361 / 2048), (-295 / 256), (93 / 512), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (373 / 2048) globalCoverNode04025 globalCoverNode04026

theorem globalCoverNode04028 : (⟨(-1181 / 1024), (-295 / 256), (93 / 512), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2361 / 2048) globalCoverNode04024 globalCoverNode04027

theorem globalCoverNode04029 : (⟨(-1181 / 1024), (-2361 / 2048), (187 / 1024), (375 / 2048)⟩ : Rectangle).Covered :=
  globalBox2021 globalEscape1024

theorem globalCoverNode04030 : (⟨(-1181 / 1024), (-2361 / 2048), (375 / 2048), (47 / 256)⟩ : Rectangle).Covered :=
  globalBox2022 globalEscape1025

theorem globalCoverNode04031 : (⟨(-1181 / 1024), (-2361 / 2048), (187 / 1024), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (375 / 2048) globalCoverNode04029 globalCoverNode04030

theorem globalCoverNode04032 : (⟨(-2361 / 2048), (-295 / 256), (187 / 1024), (375 / 2048)⟩ : Rectangle).Covered :=
  globalBox2023 globalEscape1026

theorem globalCoverNode04033 : (⟨(-2361 / 2048), (-295 / 256), (375 / 2048), (47 / 256)⟩ : Rectangle).Covered :=
  globalBox2024 globalEscape1027

theorem globalCoverNode04034 : (⟨(-2361 / 2048), (-295 / 256), (187 / 1024), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (375 / 2048) globalCoverNode04032 globalCoverNode04033

theorem globalCoverNode04035 : (⟨(-1181 / 1024), (-295 / 256), (187 / 1024), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2361 / 2048) globalCoverNode04031 globalCoverNode04034

theorem globalCoverNode04036 : (⟨(-1181 / 1024), (-295 / 256), (93 / 512), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (187 / 1024) globalCoverNode04028 globalCoverNode04035

theorem globalCoverNode04037 : (⟨(-591 / 512), (-295 / 256), (93 / 512), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1181 / 1024) globalCoverNode04021 globalCoverNode04036

theorem globalCoverNode04038 : (⟨(-591 / 512), (-295 / 256), (23 / 128), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (93 / 512) globalCoverNode04006 globalCoverNode04037

theorem globalCoverNode04039 : (⟨(-37 / 32), (-295 / 256), (23 / 128), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-591 / 512) globalCoverNode03993 globalCoverNode04038

theorem globalCoverNode04040 : (⟨(-37 / 32), (-1183 / 1024), (47 / 256), (189 / 1024)⟩ : Rectangle).Covered :=
  globalBox2025 globalRepelling0931

theorem globalCoverNode04041 : (⟨(-37 / 32), (-1183 / 1024), (189 / 1024), (95 / 512)⟩ : Rectangle).Covered :=
  globalBox2026 globalRepelling0932

theorem globalCoverNode04042 : (⟨(-37 / 32), (-1183 / 1024), (47 / 256), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (189 / 1024) globalCoverNode04040 globalCoverNode04041

theorem globalCoverNode04043 : (⟨(-1183 / 1024), (-591 / 512), (47 / 256), (189 / 1024)⟩ : Rectangle).Covered :=
  globalBox2027 globalRepelling0933

theorem globalCoverNode04044 : (⟨(-1183 / 1024), (-591 / 512), (189 / 1024), (95 / 512)⟩ : Rectangle).Covered :=
  globalBox2028 globalRepelling0934

theorem globalCoverNode04045 : (⟨(-1183 / 1024), (-591 / 512), (47 / 256), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (189 / 1024) globalCoverNode04043 globalCoverNode04044

theorem globalCoverNode04046 : (⟨(-37 / 32), (-591 / 512), (47 / 256), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1183 / 1024) globalCoverNode04042 globalCoverNode04045

theorem globalCoverNode04047 : (⟨(-37 / 32), (-591 / 512), (95 / 512), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox2029 globalRepelling0935

theorem globalCoverNode04048 : (⟨(-37 / 32), (-591 / 512), (47 / 256), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (95 / 512) globalCoverNode04046 globalCoverNode04047

theorem globalCoverNode04049 : (⟨(-591 / 512), (-2363 / 2048), (47 / 256), (377 / 2048)⟩ : Rectangle).Covered :=
  globalBox2030 globalEscape1028

theorem globalCoverNode04050 : (⟨(-591 / 512), (-2363 / 2048), (377 / 2048), (189 / 1024)⟩ : Rectangle).Covered :=
  globalBox2031 globalEscape1029

theorem globalCoverNode04051 : (⟨(-591 / 512), (-2363 / 2048), (47 / 256), (189 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (377 / 2048) globalCoverNode04049 globalCoverNode04050

theorem globalCoverNode04052 : (⟨(-2363 / 2048), (-1181 / 1024), (47 / 256), (377 / 2048)⟩ : Rectangle).Covered :=
  globalBox2032 globalEscape1030

theorem globalCoverNode04053 : (⟨(-2363 / 2048), (-1181 / 1024), (377 / 2048), (189 / 1024)⟩ : Rectangle).Covered :=
  globalBox2033 globalEscape1031

theorem globalCoverNode04054 : (⟨(-2363 / 2048), (-1181 / 1024), (47 / 256), (189 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (377 / 2048) globalCoverNode04052 globalCoverNode04053

theorem globalCoverNode04055 : (⟨(-591 / 512), (-1181 / 1024), (47 / 256), (189 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2363 / 2048) globalCoverNode04051 globalCoverNode04054

theorem globalCoverNode04056 : (⟨(-591 / 512), (-1181 / 1024), (189 / 1024), (95 / 512)⟩ : Rectangle).Covered :=
  globalBox2034 globalRepelling0936

theorem globalCoverNode04057 : (⟨(-591 / 512), (-1181 / 1024), (47 / 256), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (189 / 1024) globalCoverNode04055 globalCoverNode04056

theorem globalCoverNode04058 : (⟨(-1181 / 1024), (-2361 / 2048), (47 / 256), (377 / 2048)⟩ : Rectangle).Covered :=
  globalBox2035 globalEscape1032

theorem globalCoverNode04059 : (⟨(-1181 / 1024), (-2361 / 2048), (377 / 2048), (189 / 1024)⟩ : Rectangle).Covered :=
  globalBox2036 globalEscape1033

theorem globalCoverNode04060 : (⟨(-1181 / 1024), (-2361 / 2048), (47 / 256), (189 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (377 / 2048) globalCoverNode04058 globalCoverNode04059

theorem globalCoverNode04061 : (⟨(-2361 / 2048), (-295 / 256), (47 / 256), (189 / 1024)⟩ : Rectangle).Covered :=
  globalBox2037 globalEscape1034

theorem globalCoverNode04062 : (⟨(-1181 / 1024), (-295 / 256), (47 / 256), (189 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2361 / 2048) globalCoverNode04060 globalCoverNode04061

theorem globalCoverNode04063 : (⟨(-1181 / 1024), (-2361 / 2048), (189 / 1024), (95 / 512)⟩ : Rectangle).Covered :=
  globalBox2038 globalEscape1035

theorem globalCoverNode04064 : (⟨(-2361 / 2048), (-295 / 256), (189 / 1024), (95 / 512)⟩ : Rectangle).Covered :=
  globalBox2039 globalEscape1036

theorem globalCoverNode04065 : (⟨(-1181 / 1024), (-295 / 256), (189 / 1024), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2361 / 2048) globalCoverNode04063 globalCoverNode04064

theorem globalCoverNode04066 : (⟨(-1181 / 1024), (-295 / 256), (47 / 256), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (189 / 1024) globalCoverNode04062 globalCoverNode04065

theorem globalCoverNode04067 : (⟨(-591 / 512), (-295 / 256), (47 / 256), (95 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1181 / 1024) globalCoverNode04057 globalCoverNode04066

theorem globalCoverNode04068 : (⟨(-591 / 512), (-1181 / 1024), (95 / 512), (191 / 1024)⟩ : Rectangle).Covered :=
  globalBox2040 globalRepelling0937

theorem globalCoverNode04069 : (⟨(-591 / 512), (-1181 / 1024), (191 / 1024), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox2041 globalEscape1037

theorem globalCoverNode04070 : (⟨(-591 / 512), (-1181 / 1024), (95 / 512), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (191 / 1024) globalCoverNode04068 globalCoverNode04069

theorem globalCoverNode04071 : (⟨(-1181 / 1024), (-295 / 256), (95 / 512), (191 / 1024)⟩ : Rectangle).Covered :=
  globalBox2042 globalRepelling0938

theorem globalCoverNode04072 : (⟨(-1181 / 1024), (-295 / 256), (191 / 1024), (3 / 16)⟩ : Rectangle).Covered :=
  globalBox2043 globalEscape1038

theorem globalCoverNode04073 : (⟨(-1181 / 1024), (-295 / 256), (95 / 512), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (191 / 1024) globalCoverNode04071 globalCoverNode04072

theorem globalCoverNode04074 : (⟨(-591 / 512), (-295 / 256), (95 / 512), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1181 / 1024) globalCoverNode04070 globalCoverNode04073

theorem globalCoverNode04075 : (⟨(-591 / 512), (-295 / 256), (47 / 256), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (95 / 512) globalCoverNode04067 globalCoverNode04074

theorem globalCoverNode04076 : (⟨(-37 / 32), (-295 / 256), (47 / 256), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-591 / 512) globalCoverNode04048 globalCoverNode04075

theorem globalCoverNode04077 : (⟨(-37 / 32), (-295 / 256), (23 / 128), (3 / 16)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (47 / 256) globalCoverNode04039 globalCoverNode04076

theorem globalCoverNode04078 : (⟨(-295 / 256), (-1179 / 1024), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  globalBox2044 globalRepelling0939

theorem globalCoverNode04079 : (⟨(-295 / 256), (-1179 / 1024), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  globalBox2045 globalRepelling0940

theorem globalCoverNode04080 : (⟨(-295 / 256), (-1179 / 1024), (23 / 128), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (185 / 1024) globalCoverNode04078 globalCoverNode04079

theorem globalCoverNode04081 : (⟨(-1179 / 1024), (-589 / 512), (23 / 128), (185 / 1024)⟩ : Rectangle).Covered :=
  globalBox2046 globalRepelling0941

theorem globalCoverNode04082 : (⟨(-1179 / 1024), (-589 / 512), (185 / 1024), (93 / 512)⟩ : Rectangle).Covered :=
  globalBox2047 globalRepelling0942

theorem globalCoverNode04083 : (⟨(-1179 / 1024), (-589 / 512), (23 / 128), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (185 / 1024) globalCoverNode04081 globalCoverNode04082

theorem globalCoverNode04084 : (⟨(-295 / 256), (-589 / 512), (23 / 128), (93 / 512)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-1179 / 1024) globalCoverNode04080 globalCoverNode04083

theorem globalCoverNode04085 : (⟨(-295 / 256), (-2359 / 2048), (93 / 512), (373 / 2048)⟩ : Rectangle).Covered :=
  globalBox2048 globalEscape1039

theorem globalCoverNode04086 : (⟨(-295 / 256), (-2359 / 2048), (373 / 2048), (187 / 1024)⟩ : Rectangle).Covered :=
  globalBox2049 globalEscape1040

theorem globalCoverNode04087 : (⟨(-295 / 256), (-2359 / 2048), (93 / 512), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (373 / 2048) globalCoverNode04085 globalCoverNode04086

theorem globalCoverNode04088 : (⟨(-2359 / 2048), (-1179 / 1024), (93 / 512), (373 / 2048)⟩ : Rectangle).Covered :=
  globalBox2050 globalEscape1041

theorem globalCoverNode04089 : (⟨(-2359 / 2048), (-1179 / 1024), (373 / 2048), (187 / 1024)⟩ : Rectangle).Covered :=
  globalBox2051 globalEscape1042

theorem globalCoverNode04090 : (⟨(-2359 / 2048), (-1179 / 1024), (93 / 512), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (373 / 2048) globalCoverNode04088 globalCoverNode04089

theorem globalCoverNode04091 : (⟨(-295 / 256), (-1179 / 1024), (93 / 512), (187 / 1024)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split false (-2359 / 2048) globalCoverNode04087 globalCoverNode04090

theorem globalCoverNode04092 : (⟨(-295 / 256), (-2359 / 2048), (187 / 1024), (375 / 2048)⟩ : Rectangle).Covered :=
  globalBox2052 globalEscape1043

theorem globalCoverNode04093 : (⟨(-295 / 256), (-2359 / 2048), (375 / 2048), (47 / 256)⟩ : Rectangle).Covered :=
  globalBox2053 globalEscape1044

theorem globalCoverNode04094 : (⟨(-295 / 256), (-2359 / 2048), (187 / 1024), (47 / 256)⟩ : Rectangle).Covered :=
  Rectangle.Covered.split true (375 / 2048) globalCoverNode04092 globalCoverNode04093

theorem globalCoverNode04095 : (⟨(-2359 / 2048), (-1179 / 1024), (187 / 1024), (375 / 2048)⟩ : Rectangle).Covered :=
  globalBox2054 globalEscape1045

end Submission.Obl.characteristic_ray_cover_second_quadrant.GlobalParameterCover
