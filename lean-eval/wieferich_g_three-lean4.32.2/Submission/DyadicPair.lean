import Submission.ResidueReduction

namespace Submission.DyadicPair

private theorem cube_mod_two (x : ℕ) : x ^ 3 % 2 = x % 2 := by
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
    simp [Nat.pow_mod, hx]

private theorem odd_sub_of_same_parity
    {C x y : ℕ} (hxy : x + y ≤ C) (hC : Odd C)
    (hparity : x % 2 = y % 2) :
    Odd (C - x - y) := by
  rw [Nat.odd_iff] at hC ⊢
  omega

private theorem pair_value_odd
    (m C x : ℕ) (hm : 1 ≤ m) (hx : x ≤ C) (hC : Odd C) :
    Odd ((x ^ 3 + (C - x) ^ 3) % 2 ^ m) := by
  have hPtwo : 2 ∣ 2 ^ m := by
    exact pow_dvd_pow 2 hm
  have hcubeX : x ^ 3 % 2 = x % 2 := cube_mod_two x
  have hcubeY : (C - x) ^ 3 % 2 = (C - x) % 2 :=
    cube_mod_two (C - x)
  have hsum : (x + (C - x)) % 2 = 1 := by
    rw [Nat.add_sub_of_le hx]
    exact Nat.odd_iff.mp hC
  rw [Nat.odd_iff]
  rw [Nat.mod_mod_of_dvd _ hPtwo]
  rw [Nat.add_mod, hcubeX, hcubeY]
  calc
    (x % 2 + (C - x) % 2) % 2 =
        (x + (C - x)) % 2 := (Nat.add_mod x (C - x) 2).symm
    _ = 1 := hsum

private theorem pair_collision_same_parity
    (m C : ℕ) (hCbound : 2 ^ m ≤ C)
    (hCodd : Odd C)
    {x y : Fin (2 ^ m)}
    (hparity : x.val % 2 = y.val % 2)
    (hpair :
      (x.val ^ 3 + (C - x.val) ^ 3) % 2 ^ m =
        (y.val ^ 3 + (C - y.val) ^ 3) % 2 ^ m) :
    x = y := by
  let P := 2 ^ m
  have hPpos : 0 < P := by positivity
  letI : NeZero P := ⟨by positivity⟩
  have hxP : x.val < P := x.isLt
  have hyP : y.val < P := y.isLt
  have hxC : x.val ≤ C := by
    dsimp [P] at hxP
    omega
  have hyC : y.val ≤ C := by
    dsimp [P] at hyP
    omega
  have hxyBig : x.val + y.val ≤ C + 2 * P := by
    dsimp [P] at hxP hyP
    omega
  have hxBig : x.val ≤ C + 2 * P := by omega
  have hyBig : y.val ≤ C + 2 * P - x.val := by omega
  let q := C + 2 * P - x.val - y.val
  have hcenterOdd : Odd (C + 2 * P) := by
    rw [Nat.odd_iff] at hCodd ⊢
    omega
  have hqodd : Odd q :=
    odd_sub_of_same_parity hxyBig hcenterOdd hparity
  have hfactorOdd : Odd (3 * C * q) := by
    exact Odd.mul (Odd.mul (by norm_num) hCodd) hqodd
  have hfactorCop : (3 * C * q).Coprime P := by
    dsimp [P]
    exact (Nat.coprime_two_right.mpr hfactorOdd).pow_right _
  have hring :
      (x.val : ZMod P) ^ 3 + (C - x.val : ℕ) ^ 3 =
        (y.val : ZMod P) ^ 3 + (C - y.val : ℕ) ^ 3 := by
    have hcast :=
      (ZMod.natCast_eq_natCast_iff _ _ P).2 hpair
    push_cast at hcast
    exact hcast
  have hcastX : ((C - x.val : ℕ) : ZMod P) =
      (C : ZMod P) - x.val := by
    rw [Nat.cast_sub hxC]
  have hcastY : ((C - y.val : ℕ) : ZMod P) =
      (C : ZMod P) - y.val := by
    rw [Nat.cast_sub hyC]
  have hqcast : (q : ZMod P) =
      (C : ZMod P) - x.val - y.val := by
    dsimp [q]
    rw [Nat.cast_sub hyBig, Nat.cast_sub hxBig]
    push_cast
    simp
  have hprod :
      ((x.val : ZMod P) - y.val) *
          (3 * C * q : ℕ) = 0 := by
    push_cast
    rw [hcastX, hcastY] at hring
    rw [hqcast]
    calc
      ((x.val : ZMod P) - y.val) *
          (3 * (C : ZMod P) *
            ((C : ZMod P) - x.val - y.val)) =
          -((x.val ^ 3 + ((C : ZMod P) - x.val) ^ 3) -
            (y.val ^ 3 + ((C : ZMod P) - y.val) ^ 3)) := by ring
      _ = 0 := by rw [hring]; ring
  have hunit : IsUnit ((3 * C * q : ℕ) : ZMod P) :=
    (ZMod.isUnit_iff_coprime _ _).2 hfactorCop
  have hxycast : (x.val : ZMod P) = y.val := by
    have hzero : (x.val : ZMod P) - y.val = 0 := by
      apply hunit.mul_right_cancel
      simpa using hprod
    exact sub_eq_zero.mp hzero
  apply Fin.ext
  exact Nat.ModEq.eq_of_lt_of_lt
    ((ZMod.natCast_eq_natCast_iff _ _ P).mp hxycast) hxP hyP

/-- If an odd center `C` is at least `2^m`, its complementary
cube-pairs `x³ + (C-x)³` represent every odd class modulo `2^m`.

The proof is finite but uniform in `m`: every value is odd, and two inputs of
the same parity cannot collide.  Thus every fiber has at most two elements;
as the domain has twice as many elements as the odd residue classes, the map
onto those classes is surjective. -/
theorem exists_complementary_cube_pair
    (m C r : ℕ) (hm : 1 ≤ m) (hCbound : 2 ^ m ≤ C)
    (hCodd : Odd C) (hr : r < 2 ^ m) (hrodd : Odd r) :
    ∃ x y : ℕ,
      x < 2 ^ m ∧ y ≤ C ∧ x + y = C ∧
        Nat.ModEq (2 ^ m) (x ^ 3 + y ^ 3) r := by
  classical
  let P := 2 ^ m
  let H := 2 ^ (m - 1)
  have hP : P = 2 * H := by
    dsimp [P, H]
    calc
      2 ^ m = 2 ^ ((m - 1) + 1) := by
        congr 1
        omega
      _ = 2 ^ (m - 1) * 2 := by rw [pow_succ]
      _ = 2 * 2 ^ (m - 1) := by ring
  have hPpos : 0 < P := by positivity
  have hHpos : 0 < H := by positivity
  let pairValue (x : Fin P) : ℕ :=
    (x.val ^ 3 + (C - x.val) ^ 3) % P
  have hpairOdd (x : Fin P) : Odd (pairValue x) := by
    apply pair_value_odd m C x.val hm
    · have hx := x.isLt
      dsimp [P] at hx
      omega
    exact hCodd
  have hpairLt (x : Fin P) : pairValue x < P :=
    Nat.mod_lt _ hPpos
  let pairClass (x : Fin P) : Fin H :=
    ⟨pairValue x / 2, by
      obtain ⟨j, hj⟩ := hpairOdd x
      have hxlt := hpairLt x
      rw [hj, hP] at hxlt
      omega⟩
  have hcollision {x y : Fin P}
      (h : pairClass x = pairClass y)
      (hparity : x.val % 2 = y.val % 2) :
      x = y := by
    apply pair_collision_same_parity m C hCbound hCodd hparity
    have hdiv := congrArg Fin.val h
    dsimp [pairClass] at hdiv
    obtain ⟨u, hu⟩ := hpairOdd x
    obtain ⟨v, hv⟩ := hpairOdd y
    have hvalues : pairValue x = pairValue y := by omega
    change pairValue x = pairValue y
    exact hvalues
  have hfiber (t : Fin H) :
      Fintype.card {x : Fin P // pairClass x = t} ≤ 2 := by
    let parity :
        {x : Fin P // pairClass x = t} → Fin 2 :=
      fun x ↦ ⟨x.val.val % 2, Nat.mod_lt _ (by norm_num)⟩
    apply Fintype.card_le_of_injective parity
    intro x y h
    apply Subtype.ext
    apply hcollision
    · exact x.property.trans y.property.symm
    · exact congrArg Fin.val h
  have hsurj : Function.Surjective pairClass := by
    by_contra hnot
    let rangeType := Set.range pairClass
    letI : Fintype rangeType := Fintype.ofFinite rangeType
    let intoRange : Fin P → rangeType :=
      fun x ↦ ⟨pairClass x, ⟨x, rfl⟩⟩
    rw [Function.Surjective] at hnot
    push Not at hnot
    obtain ⟨missing, hmissing⟩ := hnot
    have hrange :
        Fintype.card rangeType < Fintype.card (Fin H) :=
        Fintype.card_lt_of_injective_of_notMem
        (fun z : rangeType ↦ z.val) Subtype.val_injective (by
          rintro ⟨z, hz⟩
          obtain ⟨x, hx⟩ := z.property
          exact hmissing x (hx.trans hz))
    have hsmall : Fintype.card rangeType * 2 < Fintype.card (Fin P) := by
      simp only [Fintype.card_fin] at hrange ⊢
      rw [hP]
      omega
    obtain ⟨t, ht⟩ :=
      Fintype.exists_lt_card_fiber_of_mul_lt_card
        (f := intoRange) (n := 2) hsmall
    have hle :
        Fintype.card {x : Fin P // intoRange x = t} ≤ 2 := by
      let embed :
          {x : Fin P // intoRange x = t} ↪
            {x : Fin P // pairClass x = t.val} :=
        ⟨fun x ↦ ⟨x.val, congrArg Subtype.val x.property⟩,
          fun x y h ↦ by
            apply Subtype.ext
            apply Fin.ext
            exact congrArg (fun z ↦ z.val.val) h⟩
      exact Fintype.card_le_of_embedding embed |>.trans (hfiber t.val)
    have ht' :
        2 < Fintype.card {x : Fin P // intoRange x = t} := by
      rw [Fintype.card_subtype]
      exact ht
    exact (Nat.not_lt_of_ge hle ht').elim
  have hrhalf : r / 2 < H := by
    have hrP : r < P := by
      simpa only [P] using hr
    obtain ⟨j, rfl⟩ := hrodd
    rw [hP] at hrP
    omega
  obtain ⟨x, hx⟩ := hsurj ⟨r / 2, hrhalf⟩
  let y := C - x.val
  have hxC : x.val ≤ C := by
    have hxlt := x.isLt
    dsimp [P] at hxlt
    omega
  have hvalue : pairValue x = r := by
    have hdiv := congrArg Fin.val hx
    dsimp [pairClass] at hdiv
    obtain ⟨u, hu⟩ := hpairOdd x
    obtain ⟨v, hv⟩ := hrodd
    dsimp [pairValue] at hu hdiv ⊢
    omega
  refine ⟨x.val, y, x.isLt, Nat.sub_le _ _, Nat.add_sub_of_le hxC, ?_⟩
  dsimp [y]
  simpa [Nat.ModEq, Nat.mod_eq_of_lt hr] using hvalue

end Submission.DyadicPair
