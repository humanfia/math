import Submission.Obl.Mazur__level_twentyFive_quintic.EightRing
namespace Submission.Obl.Mazur__level_twentyFive_quintic.Cyclo.Eight
/-- Possible residues of a square times each of the eight class representatives.
The finite square test below certifies containment. -/
private def positions : Fin 8 → List ℕ := ![
  [0, 1, 4, 5, 9, 13, 26, 30, 32, 33, 36, 37, 41, 45, 58, 62, 64,
   96, 203, 235, 256, 260, 265, 269, 288, 292, 297, 301, 320, 352, 463, 495, 543, 575,
   576, 580, 661, 689, 707, 743, 799, 831, 832, 836, 917, 945, 967, 995, 1130, 1134, 1235,
   1239, 1354, 1358, 1491, 1495, 1560, 1592, 1625, 1661, 1664, 1700, 1768, 1772, 1820, 1852, 1885, 1913,
   1920, 1956, 1992, 1996, 2048, 2049, 2052, 2053, 2080, 2081, 2084, 2085, 2112, 2144, 2255, 2287, 2304,
   2308, 2330, 2334, 2336, 2340, 2362, 2366, 2368, 2400, 2507, 2539, 2587, 2619, 2624, 2628, 2705, 2741,
   2755, 2791, 2843, 2875, 2880, 2884, 2961, 2997, 3015, 3043, 3146, 3150, 3315, 3319, 3434, 3438, 3571,
   3575, 3608, 3640, 3677, 3705, 3712, 3748, 3816, 3820, 3868, 3900, 3929, 3965, 3968, 4004, 4040, 4044],
  [0, 4, 32, 36, 73, 80, 105, 112, 193, 197, 234, 238, 256, 260, 288, 292, 333,
   336, 365, 368, 449, 453, 458, 462, 602, 606, 610, 614, 667, 670, 699, 702, 866, 870,
   890, 894, 922, 923, 954, 955, 1027, 1031, 1059, 1063, 1418, 1422, 1450, 1454, 1669, 1686, 1697,
   1714, 1731, 1737, 1767, 1773, 1925, 1942, 1953, 1970, 1991, 1997, 2019, 2025, 2048, 2052, 2080, 2084,
   2125, 2128, 2157, 2160, 2203, 2207, 2235, 2239, 2250, 2254, 2273, 2277, 2304, 2308, 2336, 2340, 2377,
   2384, 2409, 2416, 2459, 2463, 2491, 2495, 2529, 2533, 2538, 2542, 2650, 2654, 2658, 2662, 2718, 2719,
   2750, 2751, 2914, 2918, 2938, 2942, 2970, 2975, 3002, 3007, 3075, 3079, 3107, 3111, 3210, 3214, 3242,
   3246, 3713, 3734, 3749, 3762, 3779, 3789, 3815, 3817, 3969, 3990, 4005, 4018, 4039, 4041, 4067, 4077],
  [0, 4, 8, 11, 12, 15, 17, 21, 32, 36, 40, 43, 44, 47, 49, 53, 120,
   124, 195, 199, 256, 260, 267, 271, 288, 292, 299, 303, 344, 348, 451, 455, 512, 548,
   595, 631, 650, 682, 704, 708, 768, 804, 855, 883, 910, 942, 960, 964, 1088, 1120, 1225,
   1257, 1344, 1376, 1485, 1517, 1541, 1569, 1658, 1662, 1693, 1725, 1755, 1791, 1797, 1825, 1882, 1886,
   1949, 1981, 2015, 2043, 2048, 2052, 2065, 2069, 2080, 2084, 2097, 2101, 2136, 2140, 2275, 2279, 2304,
   2308, 2312, 2316, 2336, 2340, 2344, 2348, 2424, 2428, 2531, 2535, 2560, 2596, 2643, 2679, 2698, 2730,
   2752, 2756, 2816, 2852, 2903, 2931, 2958, 2990, 3008, 3012, 3136, 3168, 3277, 3309, 3392, 3424, 3529,
   3561, 3585, 3621, 3706, 3710, 3737, 3769, 3807, 3835, 3841, 3877, 3930, 3934, 3993, 4025, 4059, 4095],
  [0, 4, 32, 36, 153, 157, 185, 189, 256, 260, 288, 292, 409, 413, 441, 445, 529,
   530, 565, 566, 706, 710, 744, 748, 785, 786, 821, 822, 962, 966, 968, 972, 1099, 1108,
   1131, 1140, 1176, 1180, 1208, 1212, 1265, 1269, 1272, 1276, 1299, 1303, 1331, 1335, 1359, 1364, 1391,
   1396, 1496, 1500, 1521, 1525, 1544, 1565, 1576, 1597, 1611, 1623, 1647, 1651, 1804, 1821, 1836, 1853,
   1871, 1875, 1899, 1911, 2048, 2052, 2080, 2084, 2304, 2308, 2336, 2340, 2578, 2581, 2609, 2614, 2754,
   2758, 2792, 2796, 2834, 2837, 2865, 2870, 3010, 3014, 3016, 3020, 3151, 3156, 3183, 3188, 3281, 3285,
   3288, 3292, 3347, 3351, 3379, 3383, 3403, 3412, 3435, 3444, 3480, 3484, 3512, 3516, 3537, 3541, 3576,
   3580, 3592, 3609, 3624, 3641, 3663, 3671, 3691, 3699, 3852, 3865, 3884, 3897, 3915, 3923, 3951, 3959],
  [0, 3, 4, 7, 10, 14, 27, 31, 32, 35, 36, 39, 42, 46, 59, 63, 89,
   121, 192, 224, 256, 260, 283, 287, 288, 292, 315, 319, 349, 381, 448, 480, 520, 552,
   632, 636, 640, 676, 715, 751, 780, 812, 856, 860, 896, 932, 975, 1003, 1105, 1109, 1242,
   1246, 1361, 1365, 1530, 1534, 1549, 1581, 1601, 1637, 1683, 1719, 1728, 1732, 1805, 1837, 1861, 1889,
   1939, 1975, 1984, 1988, 2048, 2051, 2052, 2055, 2080, 2083, 2084, 2087, 2141, 2173, 2240, 2272, 2304,
   2308, 2314, 2318, 2336, 2340, 2346, 2350, 2393, 2425, 2496, 2528, 2568, 2600, 2680, 2684, 2688, 2724,
   2767, 2795, 2828, 2860, 2904, 2908, 2944, 2980, 3019, 3055, 3185, 3189, 3322, 3326, 3441, 3445, 3546,
   3550, 3593, 3625, 3649, 3685, 3735, 3763, 3776, 3780, 3849, 3881, 3909, 3937, 3991, 4019, 4032, 4036],
  [0, 4, 32, 36, 67, 71, 122, 126, 208, 219, 240, 251, 256, 260, 288, 292, 323,
   327, 346, 350, 464, 479, 496, 511, 577, 603, 613, 639, 647, 662, 675, 690, 837, 863,
   865, 891, 903, 918, 931, 946, 1025, 1029, 1057, 1061, 1434, 1438, 1466, 1470, 1673, 1678, 1705,
   1710, 1738, 1742, 1762, 1766, 1929, 1930, 1961, 1962, 2018, 2022, 2026, 2030, 2048, 2052, 2080, 2084,
   2138, 2142, 2147, 2151, 2185, 2189, 2217, 2221, 2256, 2271, 2288, 2303, 2304, 2308, 2336, 2340, 2403,
   2407, 2426, 2430, 2441, 2445, 2473, 2477, 2512, 2523, 2544, 2555, 2625, 2655, 2661, 2683, 2691, 2710,
   2727, 2738, 2885, 2907, 2913, 2943, 2947, 2966, 2983, 2994, 3073, 3077, 3105, 3109, 3226, 3230, 3258,
   3262, 3725, 3726, 3757, 3758, 3786, 3790, 3810, 3814, 3978, 3981, 4010, 4013, 4066, 4070, 4074, 4078],
  [0, 4, 19, 23, 24, 25, 28, 29, 32, 36, 51, 55, 56, 57, 60, 61, 65,
   69, 232, 236, 256, 260, 281, 285, 288, 292, 313, 317, 321, 325, 456, 460, 519, 547,
   585, 621, 655, 687, 746, 750, 775, 803, 845, 873, 911, 943, 970, 974, 1119, 1151, 1216,
   1248, 1371, 1403, 1472, 1504, 1536, 1572, 1600, 1604, 1690, 1722, 1749, 1777, 1792, 1828, 1856, 1860,
   1950, 1982, 2001, 2037, 2048, 2052, 2067, 2071, 2080, 2084, 2099, 2103, 2145, 2149, 2248, 2252, 2304,
   2308, 2328, 2332, 2336, 2340, 2360, 2364, 2401, 2405, 2536, 2540, 2563, 2599, 2637, 2665, 2699, 2731,
   2794, 2798, 2819, 2855, 2889, 2925, 2955, 2987, 3018, 3022, 3163, 3195, 3264, 3296, 3423, 3455, 3520,
   3552, 3584, 3620, 3648, 3652, 3738, 3770, 3797, 3825, 3840, 3876, 3904, 3908, 3998, 4030, 4049, 4085],
  [0, 4, 32, 36, 139, 143, 171, 175, 256, 260, 288, 292, 395, 399, 427, 431, 527,
   536, 559, 568, 721, 729, 757, 765, 783, 796, 815, 828, 981, 989, 1009, 1017, 1096, 1100,
   1139, 1143, 1160, 1164, 1192, 1196, 1236, 1245, 1268, 1277, 1297, 1301, 1329, 1333, 1384, 1388, 1395,
   1399, 1492, 1497, 1524, 1529, 1554, 1559, 1587, 1590, 1602, 1606, 1656, 1660, 1810, 1815, 1843, 1846,
   1858, 1862, 1880, 1884, 2048, 2052, 2080, 2084, 2304, 2308, 2336, 2340, 2571, 2584, 2603, 2616, 2769,
   2781, 2805, 2809, 2827, 2844, 2859, 2876, 3029, 3033, 3057, 3069, 3155, 3159, 3176, 3180, 3284, 3289,
   3316, 3321, 3345, 3349, 3377, 3381, 3400, 3404, 3411, 3415, 3464, 3468, 3496, 3500, 3540, 3549, 3572,
   3581, 3602, 3603, 3638, 3639, 3650, 3654, 3704, 3708, 3858, 3859, 3894, 3895, 3906, 3910, 3928, 3932]]
private def packedAdd (x y : ℕ) : ℕ :=
  (x%8+y%8)%8 + 8*((x/8%8+y/8%8)%8) + 64*((x/64%8+y/64%8)%8) + 512*((x/512+y/512)%8)
private theorem pack_digits (x : R) : pack x % 8=x.re.re.val ∧ pack x / 8 % 8=x.re.im.val ∧
    pack x / 64 % 8=x.im.re.val ∧ pack x / 512=x.im.im.val := by
  have bd (z : ZMod 8) : z.val<8 := z.val_lt
  have ha := bd x.re.re; have hb := bd x.re.im; have hc := bd x.im.re
  unfold pack
  have A : (x.re.re.val+8*x.re.im.val+64*x.im.re.val+512*x.im.im.val)/8 =
      x.re.im.val+8*x.im.re.val+64*x.im.im.val := by omega
  have B : (x.re.re.val+8*x.re.im.val+64*x.im.re.val+512*x.im.im.val)/64 =
      x.im.re.val+8*x.im.im.val := by omega
  have C : (x.re.re.val+8*x.re.im.val+64*x.im.re.val+512*x.im.im.val)/512 =
      x.im.im.val := by omega
  rw [A,B,C]
  omega
private theorem pack_add (x y : R) : pack (x+y) = packedAdd (pack x) (pack y) := by
  obtain ⟨a,b,c,d⟩ := pack_digits x
  obtain ⟨A,B,C,D⟩ := pack_digits y
  rw [packedAdd,a,b,c,d,A,B,C,D]
  rfl
set_option maxHeartbeats 0 in
private theorem square_table : ∀ (i : Fin 8) (a b c d : Fin 4),
    pack (rep i*(elt a.val b.val c.val d.val)^2) ∈ positions i := by
  decide +kernel
private theorem square_mem (i : Fin 8) (u : R) :
    pack (rep i*u^2) ∈ positions i := by
  obtain ⟨a,b,c,d,hu⟩ := represent_square u
  rw [hu]
  exact square_table i a b c d
private theorem product_test : ∀ i j k : Fin 8,
    pack (rep i*rep j*rep k) ∈ positions 0 → k=xorCode i j := by
  decide +kernel
private def evenCode (n : ℕ) : Bool :=
  n%2 == 0 && n/8%2 == 0 && n/64%2 == 0 && n/512%2 == 0
private theorem four_zero_of_even {x : R} (hx : evenCode (pack x)) : 4*x=0 := by
  have bd (z : ZMod 8) : z.val<8 := z.val_lt
  have := bd x.re.re; have := bd x.re.im; have := bd x.im.re; have := bd x.im.im
  simp only [evenCode,pack,Bool.and_eq_true,beq_iff_eq] at hx
  have h4 : ∀ v : ZMod 8, v.val%2=0 → v+v+v+v=0 := by decide
  rw [show 4*x=x+x+x+x by ring]
  ext <;> apply h4 <;> omega
private def bitset : List ℕ → ℕ
  | [] => 0
  | n::ns => 2^n ||| bitset ns
private theorem bitset_mem {n : ℕ} {xs : List ℕ} (hn : n ∈ xs) :
    (bitset xs).testBit n = true := by
  induction xs with
  | nil => simp at hn
  | cons a as ih =>
    rw [bitset,Nat.testBit_lor,Bool.or_eq_true]
    rcases List.mem_cons.mp hn with ha|ha
    · exact Or.inl (ha ▸ Nat.testBit_two_pow_self)
    · exact Or.inr (ih ha)
/-- Translate the residue list from a root difference back to the numerator,
keeping primitive numerators on the two charts with an even denominator. -/
private def translate (s : Fin 3) (r : R) (i : Fin 8) : ℕ :=
  bitset (((positions i).map fun n => packedAdd n (pack (r*scalar s))).filter
    fun n => s==0 || !evenCode n)
private theorem translated_bit (r : R) (s : Fin 3) (i : Fin 8) (x g : R)
    (he : x-r*scalar s = rep i*g^2) (hp : s==0 || !evenCode (pack x)) :
    (translate s r i).testBit (pack x)=true := by
  apply bitset_mem
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨_,square_mem i g,?_⟩,hp⟩
  rw [← pack_add,← he,sub_add_cancel]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem local_table : ∀ (s : Fin 3) (i j : Fin 8), allowed i j ∨
    (translate s ra i &&& translate s rb j &&& translate s rc (xorCode i j))=0 := by
  decide +kernel
private theorem class_map (i : Fin 8) : red8 (classRep i)=rep i := by
  simp [classRep,rep,ph,la,red8_t,phi,lam]
private theorem product_index {i j k : Fin 8} {u v w g : O}
    (hn : g ≠ 0) (he : (classRep i*u^2)*(classRep j*v^2)*(classRep k*w^2)=g^2) :
    k=xorCode i j := by
  have hv : u*v*w ≠ 0 := by
    intro hh
    have he' : classRep i*classRep j*classRep k*(u*v*w)^2=g^2 := by linear_combination he
    rw [hh] at he'
    exact pow_ne_zero 2 hn (by simpa using he'.symm)
  have hK : ((u*v*w:O):K) ≠ 0 := by exact_mod_cast hv
  have H : ((classRep i*classRep j*classRep k : O):K)=((g:K)/((u*v*w:O):K))^2 := by
    field_simp
    apply_fun (algebraMap O K) at he
    push_cast at *
    linear_combination he
  obtain ⟨b,hb⟩ := integral_square H
  have hmap := congrArg red8 hb
  simp only [map_mul,map_pow,class_map] at hmap
  apply product_test i j k
  rw [hmap]
  simpa [rep] using square_mem 0 (red8 b)
private theorem local_allowed {p q : R} (hc : IsCoprime p q) {i j : Fin 8} {u v w : R}
    (ha : p-ra*q^2=rep i*u^2) (hb : p-rb*q^2=rep j*v^2)
    (hd : p-rc*q^2=rep (xorCode i j)*w^2) : allowed i j := by
  obtain ⟨s,U,hq,hprim⟩ := denominator_chart hc
  let e : R := ↑U⁻¹
  have hU : (U:R)*e=1 := Units.mul_inv U
  let x := p*e^2
  have hnorm (r : R) (I : Fin 8) (g : R) (hh : p-r*q^2=rep I*g^2) :
      x-(r*scalar s)=rep I*(g*e)^2 := by
    dsimp only [x]
    rw [hq] at hh
    linear_combination e^2*hh+r*scalar s*((U:R)*e+1)*hU
  have hfour : s≠0 → 4*x≠0 := by
    intro hs hx
    apply hprim hs
    change 4*(p*e^2)=0 at hx
    linear_combination (U:R)^2*hx-4*p*((U:R)*e+1)*hU
  have hpar : s==0 || !evenCode (pack x) := by
    by_cases hs : s=0
    · simp [hs]
    · cases h : evenCode (pack x) with
      | false => simp
      | true => exact False.elim (hfour hs (four_zero_of_even h))
  rcases local_table s i j with H|H
  · exact H
  · have hh := congrArg (fun n : ℕ => n.testBit (pack x)) H
    simp only [Nat.testBit_land, Nat.zero_testBit] at hh
    rw [translated_bit _ _ _ _ _ (hnorm _ _ _ ha) hpar,
      translated_bit _ _ _ _ _ (hnorm _ _ _ hb) hpar,
      translated_bit _ _ _ _ _ (hnorm _ _ _ hd) hpar] at hh
    contradiction
/-- The modulo-eight sieve permits eight pairs of global squareclasses. -/
theorem elliptic_classes {x y : K} (hxy : curve.toAffine.Equation x y) (hy : y≠0) :
    ∃ i j : Fin 8, allowed i j ∧
      (∃ u : K, x-a=(classRep i:K)*u^2) ∧
      (∃ u : K, x-b=(classRep j:K)*u^2) ∧
      (∃ u : K, x-c=(classRep (xorCode i j):K)*u^2) := by
  obtain ⟨p,q,v,hq,hc,hx,he⟩ := integral_coordinates hxy
  have hqK : (q:K)≠0 := by exact_mod_cast hq
  have vne : v≠0 := by
    intro hv
    have H := (equation_iff ..).mp hxy
    rw [hx] at H
    field_simp at H
    rw [hv,zero_pow (by decide : 2≠0)] at he
    have H' := congrArg (algebraMap O K) he
    push_cast at H'
    exact mul_ne_zero (pow_ne_zero 2 hy) (pow_ne_zero 6 hqK) (by linear_combination H+H')
  obtain ⟨I,J,L,u,w,z,hA,hB,hC⟩ := supported_classes hc vne he
  let f (n : Fin 3) := code (I n) (J n) (L n)
  rw [← classRep_code] at hA hB hC
  change p-a*q^2=classRep (f 0)*u^2 at hA
  change p-b*q^2=classRep (f 1)*w^2 at hB
  change p-c*q^2=classRep (f 2)*z^2 at hC
  have hxor : f 2=xorCode (f 0) (f 1) := product_index vne (by rwa [← hA,← hB,← hC])
  rw [hxor] at hC
  obtain ⟨ra',rb',rc'⟩ := red8_roots
  have mapFact (r : O) (I : Fin 8) (g : O) (hh : p-r*q^2=classRep I*g^2) :
      red8 p-red8 r*(red8 q)^2=rep I*(red8 g)^2 := by
    simpa only [map_sub,map_pow,map_mul,class_map] using congrArg red8 hh
  have fieldFact (r : O) (I : Fin 8) (g : O) (hh : p-r*q^2=classRep I*g^2) :
      ∃ z : K, x-r=(classRep I:K)*z^2 := by
    refine ⟨(g:K)/q,?_⟩
    rw [hx]
    field_simp
    simpa [mul_comm] using congrArg (algebraMap O K) hh
  refine ⟨f 0,f 1,?_,fieldFact _ _ _ hA,fieldFact _ _ _ hB,fieldFact _ _ _ hC⟩
  apply local_allowed (hc.map red8) (u := red8 u) (v := red8 w) (w := red8 z)
  · rw [← ra']; exact mapFact _ _ _ hA
  · rw [← rb']; exact mapFact _ _ _ hB
  · rw [← rc']; exact mapFact _ _ _ hC
end Submission.Obl.Mazur__level_twentyFive_quintic.Cyclo.Eight
