import ChallengeDeps

namespace Submission.E8RootSystem

open scoped Matrix

abbrev RootLattice := Fin 8 → ℤ

abbrev WeightSpace := Fin 8 → ℚ

def sign (b : Bool) : ℤ :=
  if b then 1 else -1

@[simp] theorem sign_mul_self (b : Bool) : sign b * sign b = 1 := by
  cases b <;> norm_num [sign]

structure PairIndex where
  i : Fin 8
  j : Fin 8
  hij : i < j
  si : Bool
  sj : Bool
deriving DecidableEq, Fintype

abbrev HalfIndex :=
  {s : Fin 8 → Bool // Even ((Finset.univ.filter fun i => s i = false).card)}

def pairRoot (a : PairIndex) : RootLattice := fun k =>
  if k = a.i then 2 * sign a.si else if k = a.j then 2 * sign a.sj else 0

def halfRoot (a : HalfIndex) : RootLattice := fun k =>
  sign (a.1 k)

abbrev Index := PairIndex ⊕ HalfIndex

def latticeRootValue : Index → RootLattice
  | .inl a => pairRoot a
  | .inr a => halfRoot a

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem latticeRootValue_injective : Function.Injective latticeRootValue := by
  decide

def latticeRoot : Index ↪ RootLattice where
  toFun := latticeRootValue
  inj' := latticeRootValue_injective

def root : Index ↪ WeightSpace where
  toFun a i := latticeRoot a i
  inj' := by
    intro a b h
    apply latticeRoot.injective
    funext i
    exact Int.cast_injective (congrFun h i)

def dotEquiv : WeightSpace ≃ₗ[ℚ] Module.Dual ℚ WeightSpace :=
  dotProductEquiv ℚ (Fin 8)

def dotInt (a b : RootLattice) : ℤ :=
  ∑ i, a i * b i

theorem pairRoot_norm (a : PairIndex) : dotInt (pairRoot a) (pairRoot a) = 8 := by
  classical
  have hterm (k : Fin 8) : pairRoot a k * pairRoot a k =
      if k = a.i then 4 else if k = a.j then 4 else 0 := by
    by_cases hi : k = a.i
    · subst k
      simp only [pairRoot, if_pos]
      calc
        2 * sign a.si * (2 * sign a.si) = 4 * (sign a.si * sign a.si) := by ring
        _ = 4 := by rw [sign_mul_self]; norm_num
    · by_cases hj : k = a.j
      · subst k
        simp only [pairRoot, hi, if_false, if_pos]
        calc
          2 * sign a.sj * (2 * sign a.sj) = 4 * (sign a.sj * sign a.sj) := by ring
          _ = 4 := by rw [sign_mul_self]; norm_num
      · simp [pairRoot, hi, hj]
  have hsplit (k : Fin 8) :
      (if k = a.i then (4 : ℤ) else if k = a.j then 4 else 0) =
        (if k = a.i then 4 else 0) + (if k = a.j then 4 else 0) := by
    by_cases hi : k = a.i
    · subst k
      simp [a.hij.ne]
    · simp [hi]
  calc
    dotInt (pairRoot a) (pairRoot a) =
        ∑ k, (if k = a.i then 4 else if k = a.j then 4 else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      exact hterm k
    _ = ∑ k, ((if k = a.i then 4 else 0) + (if k = a.j then 4 else 0)) := by
      apply Finset.sum_congr rfl
      intro k _
      exact hsplit k
    _ = (∑ k, if k = a.i then 4 else 0) + (∑ k, if k = a.j then 4 else 0) :=
      Finset.sum_add_distrib
    _ = 8 := by simp

theorem halfRoot_norm (a : HalfIndex) : dotInt (halfRoot a) (halfRoot a) = 8 := by
  have hterm (k : Fin 8) : halfRoot a k * halfRoot a k = 1 := by
    cases h : a.1 k <;> simp [halfRoot, sign, h]
  simp [dotInt, hterm]

theorem root_norm (a : Index) : dotInt (latticeRoot a) (latticeRoot a) = 8 := by
  rcases a with a | a
  · exact pairRoot_norm a
  · exact halfRoot_norm a

theorem dotInt_pairRoot_left (a : PairIndex) (v : RootLattice) :
    dotInt (pairRoot a) v =
      2 * sign a.si * v a.i + 2 * sign a.sj * v a.j := by
  rcases a with ⟨i, j, hij, si, sj⟩
  fin_cases i <;> fin_cases j <;>
    simp_all [dotInt, pairRoot, Fin.sum_univ_succ] <;> omega

theorem dotInt_pairRoot_right (v : RootLattice) (a : PairIndex) :
    dotInt v (pairRoot a) =
      v a.i * (2 * sign a.si) + v a.j * (2 * sign a.sj) := by
  rw [show dotInt v (pairRoot a) = dotInt (pairRoot a) v by
    simp only [dotInt]
    apply Finset.sum_congr rfl
    intro i _
    ring]
  rw [dotInt_pairRoot_left]
  ring

theorem dotInt_half_pair_dvd_four (a : PairIndex) (b : HalfIndex) :
    (4 : ℤ) ∣ dotInt (halfRoot b) (pairRoot a) := by
  rw [dotInt_pairRoot_right]
  cases hia : b.1 a.i <;> cases hja : b.1 a.j <;>
    cases a.si <;> cases a.sj <;> norm_num [halfRoot, sign, hia, hja]

theorem dotInt_pair_half_dvd_four (a : HalfIndex) (b : PairIndex) :
    (4 : ℤ) ∣ dotInt (pairRoot b) (halfRoot a) := by
  rw [dotInt_pairRoot_left]
  cases hib : a.1 b.i <;> cases hjb : a.1 b.j <;>
    cases b.si <;> cases b.sj <;> norm_num [halfRoot, sign, hib, hjb]

theorem dotInt_pair_pair_dvd_four (a b : PairIndex) :
    (4 : ℤ) ∣ dotInt (pairRoot b) (pairRoot a) := by
  rw [dotInt_pairRoot_left]
  have hi : (2 : ℤ) ∣ pairRoot a b.i := by
    unfold pairRoot
    split
    · use sign a.si
    · split
      · use sign a.sj
      · simp
  have hj : (2 : ℤ) ∣ pairRoot a b.j := by
    unfold pairRoot
    split
    · use sign a.si
    · split
      · use sign a.sj
      · simp
  obtain ⟨xi, hxi⟩ := hi
  obtain ⟨xj, hxj⟩ := hj
  rw [hxi, hxj]
  use sign b.si * xi + sign b.sj * xj
  ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem dotInt_half_half_dvd_four (a b : HalfIndex) :
    (4 : ℤ) ∣ dotInt (halfRoot b) (halfRoot a) := by
  decide +revert

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem index_card : Fintype.card Index = 240 := by
  decide

def reflect (a b : RootLattice) : RootLattice :=
  b - (dotInt b a / 4) • a

def InE8Lattice (v : RootLattice) : Prop :=
  (∀ i j, (2 : ℤ) ∣ v i - v j) ∧ (4 : ℤ) ∣ ∑ i, v i

theorem pairRoot_coord_even (a : PairIndex) (k : Fin 8) :
    (2 : ℤ) ∣ pairRoot a k := by
  by_cases hi : k = a.i
  · simp [pairRoot, hi]
  · by_cases hj : k = a.j
    · subst k
      simp [pairRoot, a.hij.ne']
    · simp [pairRoot, hi, hj]

theorem pairRoot_mem_lattice (a : PairIndex) : InE8Lattice (pairRoot a) := by
  constructor
  · intro i j
    exact Int.dvd_sub (pairRoot_coord_even a i) (pairRoot_coord_even a j)
  · rw [show (∑ i, pairRoot a i) =
        2 * sign a.si + 2 * sign a.sj by
      simpa [dotInt] using dotInt_pairRoot_right (fun _ => 1) a]
    cases a.si <;> cases a.sj <;> norm_num [sign]

theorem halfRoot_diff_even (a : HalfIndex) (i j : Fin 8) :
    (2 : ℤ) ∣ halfRoot a i - halfRoot a j := by
  cases hi : a.1 i <;> cases hj : a.1 j <;> norm_num [halfRoot, sign, hi, hj]

theorem sum_sign (s : Fin 8 → Bool) :
    ∑ i, sign (s i) =
      8 - 2 * ((Finset.univ.filter fun i => s i = false).card : ℤ) := by
  classical
  rw [show (∑ i, sign (s i)) =
      ∑ i, (1 - 2 * if s i = false then (1 : ℤ) else 0) by
    apply Finset.sum_congr rfl
    intro i _
    cases h : s i <;> simp [sign]]
  rw [Finset.sum_sub_distrib]
  rw [show (∑ i, 2 * if s i = false then (1 : ℤ) else 0) =
      2 * ((Finset.univ.filter fun i => s i = false).card : ℤ) by
    rw [← Finset.mul_sum, Finset.sum_boole]]
  simp

theorem halfRoot_mem_lattice (a : HalfIndex) : InE8Lattice (halfRoot a) := by
  constructor
  · exact halfRoot_diff_even a
  · rw [show (∑ i, halfRoot a i) = ∑ i, sign (a.1 i) by rfl, sum_sign]
    obtain ⟨n, hn⟩ := a.2
    rw [hn]
    use 2 - n
    norm_num [Nat.cast_add]
    ring

theorem latticeRoot_mem_lattice (a : Index) : InE8Lattice (latticeRoot a) := by
  rcases a with a | a
  · exact pairRoot_mem_lattice a
  · exact halfRoot_mem_lattice a

theorem InE8Lattice.sub_zsmul {a b : RootLattice}
    (ha : InE8Lattice a) (hb : InE8Lattice b) (q : ℤ) :
    InE8Lattice (b - q • a) := by
  constructor
  · intro i j
    obtain ⟨x, hx⟩ := ha.1 i j
    obtain ⟨y, hy⟩ := hb.1 i j
    use y - q * x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    calc
      b i - q * a i - (b j - q * a j) =
          (b i - b j) - q * (a i - a j) := by ring
      _ = 2 * (y - q * x) := by rw [hx, hy]; ring
  · obtain ⟨x, hx⟩ := ha.2
    obtain ⟨y, hy⟩ := hb.2
    use y - q * x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hx, hy]
    ring

theorem reflect_mem_lattice (a b : Index) :
    InE8Lattice (reflect (latticeRoot a) (latticeRoot b)) := by
  exact (latticeRoot_mem_lattice a).sub_zsmul (latticeRoot_mem_lattice b)
    (dotInt (latticeRoot b) (latticeRoot a) / 4)

theorem dotInt_reflect_self (a b : Index) :
    dotInt (reflect (latticeRoot a) (latticeRoot b))
      (reflect (latticeRoot a) (latticeRoot b)) = 8 := by
  let d := dotInt (latticeRoot b) (latticeRoot a)
  have hdvd : (4 : ℤ) ∣ d := by
    rcases a with a | a <;> rcases b with b | b
    · exact dotInt_pair_pair_dvd_four a b
    · exact dotInt_half_pair_dvd_four a b
    · exact dotInt_pair_half_dvd_four a b
    · exact dotInt_half_half_dvd_four a b
  obtain ⟨q, hq⟩ := hdvd
  have hdiv : d / 4 = q := by
    rw [hq]
    simp
  have hnorma : dotInt (latticeRoot a) (latticeRoot a) = 8 := root_norm a
  have hnormb : dotInt (latticeRoot b) (latticeRoot b) = 8 := root_norm b
  rw [show reflect (latticeRoot a) (latticeRoot b) =
      latticeRoot b - (d / 4) • latticeRoot a by rfl]
  simp only [dotInt, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [show (∑ x, (latticeRoot b x - d / 4 * latticeRoot a x) *
      (latticeRoot b x - d / 4 * latticeRoot a x)) =
      dotInt (latticeRoot b) (latticeRoot b) -
        2 * (d / 4) * dotInt (latticeRoot b) (latticeRoot a) +
        (d / 4) ^ 2 * dotInt (latticeRoot a) (latticeRoot a) by
    simp only [dotInt]
    simp_rw [show ∀ x y q : ℤ,
        (x - q * y) * (x - q * y) = x * x - 2 * q * (x * y) + q ^ 2 * (y * y) by
      intro x y q
      ring]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [Finset.mul_sum]]
  rw [hnorma, hnormb]
  change 8 - 2 * (d / 4) * d + (d / 4) ^ 2 * 8 = 8
  rw [hdiv, hq]
  ring

theorem coord_sq_le_dotInt_self (v : RootLattice) (i : Fin 8) :
    v i * v i ≤ dotInt v v := by
  rw [dotInt]
  exact Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)

theorem exists_index_of_mem_lattice_of_norm (v : RootLattice)
    (hv : InE8Lattice v) (hnorm : dotInt v v = 8) :
    ∃ a : Index, latticeRoot a = v := by
  classical
  have hsq (i : Fin 8) : v i * v i ≤ 8 := by
    rw [← hnorm]
    exact coord_sq_le_dotInt_self v i
  obtain ⟨k0, heven | hodd⟩ := Int.even_or_odd' (v 0)
  · have hvals (i : Fin 8) : v i = -2 ∨ v i = 0 ∨ v i = 2 := by
      obtain ⟨m, hm⟩ := hv.1 i 0
      have hvi : v i = 2 * (m + k0) := by omega
      have hb := hsq i
      rw [hvi] at hb
      have hlo : -1 ≤ m + k0 := by nlinarith [sq_nonneg (m + k0)]
      have hhi : m + k0 ≤ 1 := by nlinarith [sq_nonneg (m + k0)]
      omega
    let s : Finset (Fin 8) := Finset.univ.filter fun i => v i ≠ 0
    have hterm (i : Fin 8) : v i * v i = if i ∈ s then 4 else 0 := by
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hvals i with hi | hi | hi <;> simp [hi]
    have hsum : (∑ i, if i ∈ s then (4 : ℤ) else 0) = 8 := by
      rw [← hnorm]
      apply Finset.sum_congr rfl
      intro i _
      exact (hterm i).symm
    have hcard : s.card = 2 := by
      have hcard' : (s.card : ℤ) * 4 = 8 := by
        simpa using hsum
      exact_mod_cast (by omega : (s.card : ℤ) = 2)
    obtain ⟨i, j, hij, hs⟩ := Finset.card_eq_two.mp hcard
    have hi0 : v i ≠ 0 := by
      have : i ∈ s := by simp [hs]
      simpa [s] using this
    have hj0 : v j ≠ 0 := by
      have : j ∈ s := by simp [hs]
      simpa [s] using this
    have hi : v i = -2 ∨ v i = 2 := by
      rcases hvals i with hi | hi | hi
      · exact Or.inl hi
      · exact False.elim (hi0 hi)
      · exact Or.inr hi
    have hj : v j = -2 ∨ v j = 2 := by
      rcases hvals j with hj | hj | hj
      · exact Or.inl hj
      · exact False.elim (hj0 hj)
      · exact Or.inr hj
    have hkzero (k : Fin 8) (hki : k ≠ i) (hkj : k ≠ j) : v k = 0 := by
      have : k ∉ s := by simp [hs, hki, hkj]
      simpa [s] using this
    let si : Bool := decide (v i = 2)
    let sj : Bool := decide (v j = 2)
    have hsi : 2 * sign si = v i := by
      rcases hi with hi | hi <;> simp [si, hi, sign]
    have hsj : 2 * sign sj = v j := by
      rcases hj with hj | hj <;> simp [sj, hj, sign]
    rcases lt_or_gt_of_ne hij with hij | hji
    · let p : PairIndex := ⟨i, j, hij, si, sj⟩
      refine ⟨.inl p, ?_⟩
      funext k
      by_cases hki : k = i
      · subst k
        simp [latticeRoot, latticeRootValue, pairRoot, p, hsi]
      · by_cases hkj : k = j
        · subst k
          simp [latticeRoot, latticeRootValue, pairRoot, p, hki, hsj]
        · simp [latticeRoot, latticeRootValue, pairRoot, p, hki, hkj,
            hkzero k hki hkj]
    · let p : PairIndex := ⟨j, i, hji, sj, si⟩
      refine ⟨.inl p, ?_⟩
      funext k
      by_cases hkj : k = j
      · subst k
        simp [latticeRoot, latticeRootValue, pairRoot, p, hsj]
      · by_cases hki : k = i
        · subst k
          simp [latticeRoot, latticeRootValue, pairRoot, p, hkj, hsi]
        · simp [latticeRoot, latticeRootValue, pairRoot, p, hki, hkj,
            hkzero k hki hkj]
  · have hvals (i : Fin 8) : v i = -1 ∨ v i = 1 := by
      obtain ⟨m, hm⟩ := hv.1 i 0
      have hvi : v i = 2 * (m + k0) + 1 := by omega
      have hb := hsq i
      rw [hvi] at hb
      have hlo : -1 ≤ m + k0 := by nlinarith [sq_nonneg (m + k0)]
      have hhi : m + k0 ≤ 0 := by nlinarith [sq_nonneg (m + k0)]
      omega
    let signs : Fin 8 → Bool := fun i => decide (v i = 1)
    have hsign (i : Fin 8) : sign (signs i) = v i := by
      rcases hvals i with hi | hi <;> simp [signs, hi, sign]
    let n := (Finset.univ.filter fun i => signs i = false).card
    have hsum : ∑ i, v i = 8 - 2 * (n : ℤ) := by
      rw [← sum_sign signs]
      apply Finset.sum_congr rfl
      intro i _
      exact (hsign i).symm
    obtain ⟨q, hq⟩ := hv.2
    have hn_even_int : (2 : ℤ) ∣ (n : ℤ) := by
      use 2 - q
      nlinarith [hsum, hq]
    have hn_even_nat : 2 ∣ n := by
      exact_mod_cast hn_even_int
    have hn_even : Even n := even_iff_two_dvd.mpr hn_even_nat
    let h : HalfIndex := ⟨signs, hn_even⟩
    refine ⟨.inr h, ?_⟩
    funext i
    exact hsign i

open Function Set Submodule

theorem dot_cast (a b : RootLattice) :
    dotEquiv (fun i => (a i : ℚ)) (fun i => (b i : ℚ)) = (dotInt a b : ℚ) := by
  simp [dotEquiv, dotInt, dotProduct]

def coroot : Index ↪ WeightSpace where
  toFun a := (1 / 4 : ℚ) • root a
  inj' := by
    intro a b h
    apply root.injective
    exact smul_right_injective WeightSpace (by norm_num : (1 / 4 : ℚ) ≠ 0) h

theorem root_coroot_two (a : Index) : dotEquiv (root a) (coroot a) = 2 := by
  rw [show coroot a = (1 / 4 : ℚ) • root a from rfl]
  simp only [map_smul, smul_eq_mul]
  rw [show dotEquiv (root a) (root a) = (dotInt (latticeRoot a) (latticeRoot a) : ℚ) by
    exact dot_cast _ _]
  rw [root_norm]
  norm_num

theorem dotInt_dvd_four (a b : Index) :
    (4 : ℤ) ∣ dotInt (latticeRoot b) (latticeRoot a) := by
  rcases a with a | a <;> rcases b with b | b
  · exact dotInt_pair_pair_dvd_four a b
  · exact dotInt_half_pair_dvd_four a b
  · exact dotInt_pair_half_dvd_four a b
  · exact dotInt_half_half_dvd_four a b

theorem pairing_eq_cast_ediv (a b : Index) :
    dotEquiv.flip (coroot a) (root b) =
      ((dotInt (latticeRoot b) (latticeRoot a) / 4 : ℤ) : ℚ) := by
  rw [show dotEquiv.flip (coroot a) (root b) = dotEquiv (root b) (coroot a) from rfl]
  rw [show coroot a = (1 / 4 : ℚ) • root a from rfl]
  simp only [map_smul, smul_eq_mul]
  rw [show dotEquiv (root b) (root a) =
      (dotInt (latticeRoot b) (latticeRoot a) : ℚ) by exact dot_cast _ _]
  rw [Int.cast_div (dotInt_dvd_four a b) (by norm_num : ((4 : ℤ) : ℚ) ≠ 0)]
  ring

theorem mapsTo_reflection (a : Index) :
    MapsTo (Module.preReflection (root a) (dotEquiv.flip (coroot a)))
      (range root) (range root) := by
  rintro _ ⟨b, rfl⟩
  obtain ⟨c, hc⟩ := exists_index_of_mem_lattice_of_norm
    (reflect (latticeRoot a) (latticeRoot b)) (reflect_mem_lattice a b)
      (dotInt_reflect_self a b)
  refine ⟨c, ?_⟩
  ext k
  rw [Module.preReflection_apply]
  rw [pairing_eq_cast_ediv]
  change (latticeRoot c k : ℚ) =
    (latticeRoot b k : ℚ) - (dotInt (latticeRoot b) (latticeRoot a) / 4 : ℤ) *
      (latticeRoot a k : ℚ)
  have h := congrFun hc k
  simp only [reflect, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
  exact_mod_cast h

def simple : Fin 8 → Index :=
  ![
    .inr ⟨![true, false, false, false, false, false, false, true], by decide⟩,
    .inl ⟨0, 1, by decide, true, true⟩,
    .inl ⟨0, 1, by decide, false, true⟩,
    .inl ⟨1, 2, by decide, false, true⟩,
    .inl ⟨2, 3, by decide, false, true⟩,
    .inl ⟨3, 4, by decide, false, true⟩,
    .inl ⟨4, 5, by decide, false, true⟩,
    .inl ⟨5, 6, by decide, false, true⟩]

def simpleMatrix : Matrix (Fin 8) (Fin 8) ℚ := fun i j => root (simple i) j

theorem simpleRoot_linearIndependent :
    LinearIndependent ℚ (fun i => root (simple i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g h i
  have h7 := congrFun h (7 : Fin 8)
  have h6 := congrFun h (6 : Fin 8)
  have h5 := congrFun h (5 : Fin 8)
  have h4 := congrFun h (4 : Fin 8)
  have h3 := congrFun h (3 : Fin 8)
  have h2 := congrFun h (2 : Fin 8)
  have h1 := congrFun h (1 : Fin 8)
  have h0 := congrFun h (0 : Fin 8)
  simp [Fin.sum_univ_succ, root, simple, latticeRoot, latticeRootValue, halfRoot, pairRoot,
    sign] at h7 h6 h5 h4 h3 h2 h1 h0
  fin_cases i <;> simp at * <;> linarith

theorem span_root : span ℚ (range root) = ⊤ := by
  have hs : span ℚ (range fun i => root (simple i)) = ⊤ :=
    simpleRoot_linearIndependent.span_eq_top_of_card_eq_finrank (by simp [WeightSpace])
  apply top_unique
  rw [← hs]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨simple i, rfl⟩

noncomputable def e8Pairing : RootPairing Index ℚ WeightSpace WeightSpace :=
  RootPairing.mk'' dotEquiv.toLinearMap root coroot root_coroot_two mapsTo_reflection span_root

instance : e8Pairing.IsRootSystem :=
  RootPairing.isRootSystem_mk'' (by
    intro i j
    refine ⟨dotInt (latticeRoot i) (latticeRoot j) / 4, ?_⟩
    exact (pairing_eq_cast_ediv j i).symm)

instance : e8Pairing.IsCrystallographic where
  exists_value i j :=
    ⟨dotInt (latticeRoot i) (latticeRoot j) / 4, by
      rw [show e8Pairing.pairing i j = dotEquiv (root i) (coroot j) by rfl]
      exact (pairing_eq_cast_ediv j i).symm⟩

instance : e8Pairing.IsReduced := by
  rw [RootPairing.isReduced_iff]
  intro i j hdep
  change ¬LinearIndependent ℚ ![root i, root j] at hdep
  change root i = root j ∨ root i = -root j
  have hi0 : root i ≠ 0 := e8Pairing.ne_zero i
  rw [LinearIndependent.pair_iff' hi0] at hdep
  push Not at hdep
  obtain ⟨c, hroot⟩ := hdep
  have hnorm (k : Index) : dotEquiv (root k) (root k) = 8 := by
    rw [show root k = fun i => (latticeRoot k i : ℚ) by rfl]
    rw [dot_cast, root_norm]
    norm_num
  have h := congrArg (fun v => dotEquiv v v) hroot
  have hc2 : c * c = 1 := by
    have h' : c * (c * 8) = 8 := by
      simpa [map_smul, hnorm] using h
    nlinarith
  rcases mul_self_eq_one_iff.mp hc2 with hc | hc
  · left
    simpa [hc] using hroot
  · right
    simpa [hc] using congrArg Neg.neg hroot

def simpleCoeff (a : Index) : Fin 8 → ℤ :=
  let v := latticeRoot a
  let c0 := v 7
  let c7 := (v 6 + c0) / 2
  let c6 := (v 5 + c0 + 2 * c7) / 2
  let c5 := (v 4 + c0 + 2 * c6) / 2
  let c4 := (v 3 + c0 + 2 * c5) / 2
  let c3 := (v 2 + c0 + 2 * c4) / 2
  let d := (v 0 - c0) / 2
  let s := (v 1 + c0 + 2 * c3) / 2
  let c1 := (d + s) / 2
  let c2 := (s - d) / 2
  ![c0, c1, c2, c3, c4, c5, c6, c7]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem simpleCoeff_reconstruct (a : Index) (k : Fin 8) :
    latticeRoot a k = ∑ i, simpleCoeff a i * latticeRoot (simple i) k := by
  decide +revert

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem simpleCoeff_same_sign (a : Index) :
    (∀ i, 0 ≤ simpleCoeff a i) ∨ (∀ i, simpleCoeff a i ≤ 0) := by
  decide +revert

theorem root_eq_sum_nat_of_nonneg (a : Index)
    (h : ∀ i, 0 ≤ simpleCoeff a i) :
    root a = ∑ i, (simpleCoeff a i).toNat • root (simple i) := by
  ext k
  simp only [Finset.sum_apply, Pi.smul_apply]
  rw [show root a k = (latticeRoot a k : ℚ) by rfl]
  simp_rw [show ∀ i, root (simple i) k = (latticeRoot (simple i) k : ℚ) by
    intro i
    rfl]
  rw [simpleCoeff_reconstruct]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [← Nat.cast_smul_eq_nsmul ℚ]
  simp only [smul_eq_mul]
  have hc : ((simpleCoeff a i).toNat : ℤ) = simpleCoeff a i :=
    Int.natCast_toNat_eq_self.mpr (h i)
  rw [show ((simpleCoeff a i).toNat : ℚ) = (simpleCoeff a i : ℚ) by
    exact_mod_cast hc]

theorem neg_root_eq_sum_nat_of_nonpos (a : Index)
    (h : ∀ i, simpleCoeff a i ≤ 0) :
    -root a = ∑ i, (-simpleCoeff a i).toNat • root (simple i) := by
  ext k
  simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply]
  rw [show root a k = (latticeRoot a k : ℚ) by rfl]
  simp_rw [show ∀ i, root (simple i) k = (latticeRoot (simple i) k : ℚ) by
    intro i
    rfl]
  rw [simpleCoeff_reconstruct]
  push_cast
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Nat.cast_smul_eq_nsmul ℚ]
  simp only [smul_eq_mul]
  have hc : ((-simpleCoeff a i).toNat : ℤ) = -simpleCoeff a i :=
    Int.natCast_toNat_eq_self.mpr (neg_nonneg.mpr (h i))
  rw [show ((-simpleCoeff a i).toNat : ℚ) = (-simpleCoeff a i : ℤ) by
    exact_mod_cast hc]
  simp

def simpleSet : Set Index := Set.range simple

theorem root_mem_or_neg_mem_simple_closure (a : Index) :
    root a ∈ AddSubmonoid.closure (root '' simpleSet) ∨
      -root a ∈ AddSubmonoid.closure (root '' simpleSet) := by
  rcases simpleCoeff_same_sign a with h | h
  · left
    rw [root_eq_sum_nat_of_nonneg a h]
    exact AddSubmonoid.sum_mem _ fun i _ =>
      AddSubmonoid.nsmul_mem _
        (AddSubmonoid.subset_closure
          (show root (simple i) ∈ root '' simpleSet from
            ⟨simple i, ⟨i, rfl⟩, rfl⟩)) _
  · right
    rw [neg_root_eq_sum_nat_of_nonpos a h]
    exact AddSubmonoid.sum_mem _ fun i _ =>
      AddSubmonoid.nsmul_mem _
        (AddSubmonoid.subset_closure
          (show root (simple i) ∈ root '' simpleSet from
            ⟨simple i, ⟨i, rfl⟩, rfl⟩)) _

noncomputable def simpleBase : e8Pairing.Base :=
  RootPairing.Base.mk' e8Pairing simpleSet
    ((linearIndepOn_range_iff
      (fun i j hij => simpleRoot_linearIndependent.injective (congrArg root hij)) root).2 (by
        simpa [Function.comp_def] using simpleRoot_linearIndependent))
    root_mem_or_neg_mem_simple_closure

theorem simple_mem_simpleBase (i : Fin 8) : simple i ∈ simpleBase.support := by
  simp [simpleBase, RootPairing.Base.mk', simpleSet]

theorem simple_injective : Function.Injective simple := by
  intro i j hij
  exact simpleRoot_linearIndependent.injective (congrArg root hij)

noncomputable def simpleEquiv : Fin 8 ≃ simpleBase.support :=
  Equiv.ofBijective (fun i => (⟨simple i, simple_mem_simpleBase i⟩ : simpleBase.support))
    ⟨fun i j hij => simple_injective (Subtype.ext_iff.mp hij), fun x => by
      obtain ⟨a, ha⟩ := x
      have ha' : a ∈ simpleSet := by
        simpa [simpleBase, RootPairing.Base.mk'] using ha
      obtain ⟨i, rfl⟩ := ha'
      exact ⟨i, rfl⟩⟩

@[simp]
theorem simpleEquiv_apply (i : Fin 8) : (simpleEquiv i : Index) = simple i := rfl

theorem simpleBase_cartan (i j : Fin 8) :
    simpleBase.cartanMatrix (simpleEquiv j) (simpleEquiv i) = CartanMatrix.E₈ i j := by
  apply (Int.cast_injective : Function.Injective (fun z : ℤ => (z : ℚ)))
  calc
    (simpleBase.cartanMatrix (simpleEquiv j) (simpleEquiv i) : ℚ) =
        e8Pairing.pairing (simpleEquiv j) (simpleEquiv i) :=
      RootPairing.Base.algebraMap_cartanMatrixIn_apply ℤ simpleBase _ _
    _ = dotEquiv (root (simple j)) (coroot (simple i)) := by rfl
    _ = ((dotInt (latticeRoot (simple j)) (latticeRoot (simple i)) / 4 : ℤ) : ℚ) :=
      pairing_eq_cast_ediv (simple i) (simple j)
    _ = (CartanMatrix.E₈ i j : ℚ) := by
      norm_cast
      fin_cases i <;> fin_cases j <;> decide

theorem e8_connected_induction (p : Fin 8 → Prop) (i j : Fin 8)
    (hi : p i) (hstep : ∀ i j, p i → CartanMatrix.E₈ j i ≠ 0 → p j) : p j := by
  have h3 : p 3 := by
    fin_cases i
    · exact hstep 2 3 (hstep 0 2 hi (by decide)) (by decide)
    · exact hstep 1 3 hi (by decide)
    · exact hstep 2 3 hi (by decide)
    · exact hi
    · exact hstep 4 3 hi (by decide)
    · exact hstep 4 3 (hstep 5 4 hi (by decide)) (by decide)
    · exact hstep 4 3 (hstep 5 4 (hstep 6 5 hi (by decide)) (by decide)) (by decide)
    · exact hstep 4 3
        (hstep 5 4 (hstep 6 5 (hstep 7 6 hi (by decide)) (by decide)) (by decide))
        (by decide)
  have h2 : p 2 := hstep 3 2 h3 (by decide)
  have h0 : p 0 := hstep 2 0 h2 (by decide)
  have h1 : p 1 := hstep 3 1 h3 (by decide)
  have h4 : p 4 := hstep 3 4 h3 (by decide)
  have h5 : p 5 := hstep 4 5 h4 (by decide)
  have h6 : p 6 := hstep 5 6 h5 (by decide)
  have h7 : p 7 := hstep 6 7 h6 (by decide)
  fin_cases j <;> assumption

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem root_mem_of_invariant {q : Submodule ℚ WeightSpace}
    (hq : ∀ k, q ∈ Module.End.invtSubmodule (e8Pairing.reflection k))
    {i j : Index} (hi : root i ∈ q) (hpair : e8Pairing.pairing i j ≠ 0) :
    root j ∈ q := by
  have hi' : e8Pairing.root i ∈ q := hi
  have href : e8Pairing.reflection j (e8Pairing.root i) ∈ q := by
    exact ((Module.End.mem_invtSubmodule (e8Pairing.reflection j)).mp (hq j)) hi'
  rw [RootPairing.reflection_apply] at href
  have hscaled' : e8Pairing.coroot' j (e8Pairing.root i) • e8Pairing.root j ∈ q := by
    simpa only [sub_sub_cancel] using q.sub_mem hi' href
  rw [RootPairing.coroot_root_eq_pairing] at hscaled'
  have hscaled : e8Pairing.pairing i j • root j ∈ q := hscaled'
  have hinv := q.smul_mem (e8Pairing.pairing i j)⁻¹ hscaled
  simpa [smul_smul, hpair] using hinv

theorem pairing_ne_zero_of_cartan {i j : simpleBase.support}
    (h : simpleBase.cartanMatrix i j ≠ 0) : e8Pairing.pairing i j ≠ 0 := by
  intro hp
  apply h
  apply (Int.cast_injective : Function.Injective (fun z : ℤ => (z : ℚ)))
  calc
    (simpleBase.cartanMatrix i j : ℚ) = e8Pairing.pairing i j :=
      RootPairing.Base.algebraMap_cartanMatrixIn_apply ℤ simpleBase i j
    _ = 0 := hp
    _ = (0 : ℤ) := by simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem e8Pairing_isIrreducible : e8Pairing.IsIrreducible := by
  apply RootPairing.IsIrreducible.mk'
  intro q hq hq0
  obtain ⟨x, hxq, hx0⟩ := q.ne_bot_iff.mp hq0
  have hex : ∃ k : Index, e8Pairing.coroot' k x ≠ 0 := by
    by_contra h
    push Not at h
    apply hx0
    exact e8Pairing.eq_zero_iff_forall_coroot'_eq_zero.mpr h
  obtain ⟨k, hk⟩ := hex
  have href : e8Pairing.reflection k x ∈ q := by
    have hx := ((Module.End.mem_invtSubmodule (e8Pairing.reflection k)).mp (hq k)) hxq
    change e8Pairing.reflection k x ∈ q at hx
    exact hx
  rw [RootPairing.reflection_apply] at href
  have hscaled : e8Pairing.coroot' k x • e8Pairing.root k ∈ q := by
    simpa only [sub_sub_cancel] using q.sub_mem hxq href
  have hrootk' := q.smul_mem (e8Pairing.coroot' k x)⁻¹ hscaled
  have hrootk : root k ∈ q := by
    rw [smul_smul, inv_mul_cancel₀ hk, one_smul] at hrootk'
    exact hrootk'
  let p : Index → Prop := fun i => root i ∈ q →
    ∃ j : simpleBase.support, root j ∈ q
  have hpk : p k := simpleBase.induction_reflect k
    (fun i hi hneg => hi (by
      have hrootneg : root (e8Pairing.reflectionPerm i i) = -root i := by
        change e8Pairing.root (e8Pairing.reflectionPerm i i) = -e8Pairing.root i
        rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
      rw [hrootneg] at hneg
      simpa using q.neg_mem hneg))
    (fun i hi hmem => ⟨⟨i, hi⟩, hmem⟩)
    (fun i j hi hj hmem => hi (by
      have href' : e8Pairing.reflection j (root (e8Pairing.reflectionPerm j i)) ∈ q := by
        have hx := ((Module.End.mem_invtSubmodule (e8Pairing.reflection j)).mp (hq j)) hmem
        change e8Pairing.reflection j (root (e8Pairing.reflectionPerm j i)) ∈ q at hx
        exact hx
      change e8Pairing.reflection j (e8Pairing.root (e8Pairing.reflectionPerm j i)) ∈ q at href'
      rw [← RootPairing.root_reflectionPerm, RootPairing.reflectionPerm_self] at href'
      exact href'))
  obtain ⟨t, ht⟩ := hpk hrootk
  let i0 : Fin 8 := simpleEquiv.symm t
  have hi0 : root (simpleEquiv i0) ∈ q := by
    simpa [i0] using ht
  have hall (j : Fin 8) : root (simpleEquiv j) ∈ q :=
    e8_connected_induction (fun i => root (simpleEquiv i) ∈ q) i0 j hi0
      (fun i j hi hcart => root_mem_of_invariant hq hi <|
        pairing_ne_zero_of_cartan <| by
          rw [simpleBase_cartan j i]
          exact hcart)
  have hspan : Submodule.span ℚ (Set.range fun i => root (simple i)) = ⊤ :=
    simpleRoot_linearIndependent.span_eq_top_of_card_eq_finrank (by simp [WeightSpace])
  apply top_unique
  rw [← hspan, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  simpa using hall i

instance : e8Pairing.IsIrreducible := e8Pairing_isIrreducible

end Submission.E8RootSystem
