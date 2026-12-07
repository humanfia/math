import Submission.ThreeTwoPower

namespace Submission.ThreeRootReality

open NumberField

noncomputable section

def hexA (q : Fin 6) : ℤ := ![1, 0, -1, -1, 0, 1] q

def hexB (q : Fin 6) : ℤ := ![0, 1, 1, 0, -1, -1] q

lemma hex_norm (q : Fin 6) :
    hexA q ^ 2 + hexA q * hexB q + hexB q ^ 2 = 1 := by
  fin_cases q <;> decide

lemma hex_ne_zero (q : Fin 6) : hexA q ≠ 0 ∨ hexB q ≠ 0 := by
  fin_cases q <;> decide

lemma hex_zero_fixed_one (q : Fin 6) (hfixed : hexB q = 0) :
    q = 0 ∨ q = 3 := by
  fin_cases q <;> simp [hexB] at hfixed ⊢

lemma hex_not_self_fixed_one (q : Fin 6) :
    hexA q + 2 * hexB q ≠ 0 := by
  fin_cases q <;> decide

lemma hex_zero_fixed_three (q₁ q₂ q₃ : Fin 6)
    (hfixed : hexB q₁ + hexB q₂ + hexB q₃ = 0) :
    q₁ = 0 ∨ q₁ = 3 ∨ q₂ = 0 ∨ q₂ = 3 ∨ q₃ = 0 ∨ q₃ = 3 ∨
      ∃ q₄ q₅ : Fin 6,
        hexA q₁ + hexA q₂ + hexA q₃ = hexA q₄ + hexA q₅ ∧
        hexB q₁ + hexB q₂ + hexB q₃ = hexB q₄ + hexB q₅ := by
  unfold hexA hexB at *
  decide +revert

lemma hex_self_fixed_three (q₁ q₂ q₃ : Fin 6)
    (hfixed :
      hexA q₁ + hexA q₂ + hexA q₃ +
        2 * (hexB q₁ + hexB q₂ + hexB q₃) = 0) :
    ∃ q₄ q₅ : Fin 6,
      hexA q₁ + hexA q₂ + hexA q₃ = hexA q₄ + hexA q₅ ∧
      hexB q₁ + hexB q₂ + hexB q₃ = hexB q₄ + hexB q₅ := by
  unfold hexA hexB at *
  decide +revert

lemma primitive_six_power_eq_hex
    {K : Type*} [Field K] {y : K} (hy : IsPrimitiveRoot y 6)
    (q : Fin 6) :
    y ^ q.val = (hexA q : K) + (hexB q : K) * y := by
  have hpoly : y ^ 2 - y + 1 = 0 := by
    have hroot := hy.isRoot_cyclotomic (by norm_num)
    rw [Polynomial.cyclotomic_six] at hroot
    simpa [Polynomial.IsRoot] using hroot
  fin_cases q <;> norm_num [hexA, hexB]
  · linear_combination hpoly
  · have hy3 : y ^ 3 = -1 := by
      have hprimitive : IsPrimitiveRoot (y ^ 3) 2 := by
        exact hy.pow (by norm_num) (by norm_num)
      exact IsPrimitiveRoot.eq_neg_one_of_two_right hprimitive
    simpa using hy3
  · have hy3 : y ^ 3 = -1 := by
      have hprimitive : IsPrimitiveRoot (y ^ 3) 2 := by
        exact hy.pow (by norm_num) (by norm_num)
      have := IsPrimitiveRoot.eq_neg_one_of_two_right hprimitive
      simpa using this
    calc
      y ^ 4 = y ^ 3 * y := by ring
      _ = -y := by rw [hy3]; ring
  · have hy6 : y ^ 6 = 1 := hy.pow_eq_one
    have hy_ne : y ≠ 0 := hy.ne_zero (by norm_num)
    apply mul_left_cancel₀ hy_ne
    calc
      y * y ^ 5 = y ^ 6 := by ring
      _ = 1 := hy6
      _ = y * (1 - y) := by
        linear_combination hpoly
      _ = y * (1 + -y) := by ring

lemma neg_isPrimitiveRoot_six_of_three
    {K : Type*} [Field K] [CharZero K] {z : K}
    (hz : IsPrimitiveRoot z 3) :
    IsPrimitiveRoot (-z) 6 := by
  constructor
  · rw [Even.neg_pow (by norm_num : Even 6)]
    calc
      z ^ 6 = (z ^ 3) ^ 2 := by ring
      _ = 1 := by rw [hz.pow_eq_one]; norm_num
  · intro l hl
    have hl_even : Even l := by
      rcases Nat.even_or_odd l with heven | hodd
      · exact heven
      · exfalso
        rw [hodd.neg_pow] at hl
        have hzl : z ^ l = -1 := by linear_combination -hl
        have hone : z ^ (3 * l) = 1 := by
          rw [show z ^ (3 * l) = (z ^ 3) ^ l by rw [pow_mul],
            hz.pow_eq_one, one_pow]
        have hneg : z ^ (3 * l) = -1 := by
          rw [show z ^ (3 * l) = (z ^ l) ^ 3 by
            rw [Nat.mul_comm, pow_mul], hzl]
          norm_num
        rw [hone] at hneg
        norm_num at hneg
    have hzl : z ^ l = 1 := by
      rw [hl_even.neg_pow] at hl
      exact hl
    exact (by norm_num : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd
      hl_even.two_dvd (hz.dvd_of_pow_eq_one l hzl)

lemma isCyclotomicExtension_six_of_three
    {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    [IsCyclotomicExtension {3} ℚ K] :
    IsCyclotomicExtension {6} ℚ K := by
  letI : NeZero 3 := ⟨by norm_num⟩
  letI : NeZero 6 := ⟨by norm_num⟩
  let z : K := IsCyclotomicExtension.zeta 3 ℚ K
  have hz : IsPrimitiveRoot z 3 := IsCyclotomicExtension.zeta_spec 3 ℚ K
  have hunion : IsCyclotomicExtension ({3} ∪ {6}) ℚ K :=
    IsCyclotomicExtension.union_of_isPrimitiveRoot {3} ℚ K
      (neg_isPrimitiveRoot_six_of_three hz)
  have hunion' : IsCyclotomicExtension ({6} ∪ {3}) ℚ K := by
    simpa [Set.union_comm] using hunion
  apply (IsCyclotomicExtension.iff_union_of_dvd ℚ K
    (n := 3) (S := {6}) ⟨6, by simp, by norm_num, by norm_num⟩).2
  exact hunion'

lemma root_normal_form_six
    {K : Type*} [Field K] (d : ℕ) [NeZero d]
    {z u : K} (hz : IsPrimitiveRoot z (6 * d))
    (hu : u ^ (6 * d) = 1) :
    ∃ q : Fin 6, ∃ r : ℕ, r < d ∧ u = z ^ (q.val * d + r) := by
  obtain ⟨a, ha, hza⟩ := hz.eq_pow_of_pow_eq_one hu
  let q : Fin 6 := ⟨a / d, by
    apply (Nat.div_lt_iff_lt_mul (NeZero.pos d)).2
    simpa [Nat.mul_comm] using ha⟩
  refine ⟨q, a % d, Nat.mod_lt _ (NeZero.pos d), ?_⟩
  rw [← hza]
  congr 1
  dsimp only [q]
  simpa [Nat.mul_comm] using (Nat.div_add_mod a d).symm

lemma root_power_eq_hex_expansion
    {K : Type*} [Field K] (d : ℕ) [NeZero d]
    {z : K} (hz : IsPrimitiveRoot z (6 * d))
    (q : Fin 6) (r : ℕ) :
    z ^ (q.val * d + r) =
      z ^ r * ((hexA q : K) + (hexB q : K) * z ^ d) := by
  have hy : IsPrimitiveRoot (z ^ d) 6 := by
    exact hz.pow (Nat.mul_pos (by norm_num) (NeZero.pos d)) (Nat.mul_comm 6 d)
  calc
    z ^ (q.val * d + r) = z ^ (q.val * d) * z ^ r := by
      rw [pow_add]
    _ = z ^ (d * q.val) * z ^ r := by rw [Nat.mul_comm]
    _ = (z ^ d) ^ q.val * z ^ r := by rw [pow_mul]
    _ = z ^ r * ((hexA q : K) + (hexB q : K) * z ^ d) := by
      rw [primitive_six_power_eq_hex hy q]
      ring

lemma root_power_eq_hex_basis
    {K : Type*} [Field K] (d : ℕ) [NeZero d]
    {z : K} (hz : IsPrimitiveRoot z (6 * d))
    (q : Fin 6) (r : ℕ) :
    z ^ (q.val * d + r) =
      (hexA q : K) * z ^ r + (hexB q : K) * z ^ (d + r) := by
  rw [root_power_eq_hex_expansion d hz q r, pow_add]
  ring

def negQ (q : Fin 6) : Fin 6 := -q

def negSuccQ (q : Fin 6) : Fin 6 := -q - 1

lemma negQ_hexA (q : Fin 6) :
    hexA (negQ q) = hexA q + hexB q := by
  unfold negQ hexA hexB
  decide +revert

lemma negQ_hexB (q : Fin 6) :
    hexB (negQ q) = -hexB q := by
  unfold negQ hexB
  decide +revert

lemma negSuccQ_hexA (q : Fin 6) :
    hexA (negSuccQ q) = hexA q := by
  unfold negSuccQ hexA
  decide +revert

lemma negSuccQ_hexB (q : Fin 6) :
    hexB (negSuccQ q) = -hexA q - hexB q := by
  unfold negSuccQ hexA hexB
  decide +revert

lemma negQ_val (q : Fin 6) :
    q.val + (negQ q).val = 0 ∨ q.val + (negQ q).val = 6 := by
  unfold negQ
  decide +revert

lemma negSuccQ_val (q : Fin 6) :
    q.val + (negSuccQ q).val + 1 = 6 := by
  unfold negSuccQ
  decide +revert

lemma root_power_inv_zero_normal_form
    {K : Type*} [Field K] (d : ℕ) [NeZero d]
    {z : K} (hz : IsPrimitiveRoot z (6 * d)) (q : Fin 6) :
    (z ^ (q.val * d))⁻¹ = z ^ ((negQ q).val * d) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_add, ← Nat.add_mul]
  rcases negQ_val q with hq | hq
  · rw [hq]
    simp
  · rw [hq]
    exact hz.pow_eq_one

lemma root_power_inv_pos_normal_form
    {K : Type*} [Field K] (d : ℕ) [NeZero d]
    {z : K} (hz : IsPrimitiveRoot z (6 * d))
    (q : Fin 6) (r : ℕ) (hr : r < d) :
    (z ^ (q.val * d + r))⁻¹ =
      z ^ ((negSuccQ q).val * d + (d - r)) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_add]
  have hradd : r + (d - r) = d := by omega
  have hexp :
      q.val * d + r + ((negSuccQ q).val * d + (d - r)) =
        6 * d := by
    calc
      q.val * d + r + ((negSuccQ q).val * d + (d - r)) =
          q.val * d + (negSuccQ q).val * d + (r + (d - r)) := by
            omega
      _ = q.val * d + (negSuccQ q).val * d + d := by rw [hradd]
      _ = (q.val + (negSuccQ q).val + 1) * d := by ring
      _ = 6 * d := by rw [negSuccQ_val]
  rw [hexp]
  exact hz.pow_eq_one

lemma root_power_inv_eq_hex_basis_pos
    {K : Type*} [Field K] (d : ℕ) [NeZero d]
    {z : K} (hz : IsPrimitiveRoot z (6 * d))
    (q : Fin 6) (r : ℕ) (hr : r < d) :
    (z ^ (q.val * d + r))⁻¹ =
      (hexA q : K) * z ^ (d - r) +
        ((-hexA q - hexB q : ℤ) : K) * z ^ (d + (d - r)) := by
  rw [root_power_inv_pos_normal_form d hz q r hr,
    root_power_eq_hex_basis d hz (negSuccQ q) (d - r),
    negSuccQ_hexA, negSuccQ_hexB]

noncomputable def sixCoord
    {K : Type*} [Field K] [Algebra ℚ K] (d : ℕ) [NeZero d]
    [IsCyclotomicExtension {6 * d} ℚ K]
    {z : K} (hz : IsPrimitiveRoot z (6 * d))
    (hdim : (hz.powerBasis ℚ).dim = 2 * d)
    (j : ℕ) (hj : j < 2 * d) : K →ₗ[ℚ] ℚ :=
  (hz.powerBasis ℚ).basis.coord
    ⟨j, by simpa only [hdim] using hj⟩

lemma sixCoord_pow
    {K : Type*} [Field K] [Algebra ℚ K] (d : ℕ) [NeZero d]
    [IsCyclotomicExtension {6 * d} ℚ K]
    {z : K} (hz : IsPrimitiveRoot z (6 * d))
    (hdim : (hz.powerBasis ℚ).dim = 2 * d)
    (j k : ℕ) (hj : j < 2 * d) (hk : k < 2 * d) :
    sixCoord d hz hdim j hj (z ^ k) = if k = j then 1 else 0 := by
  let pb := hz.powerBasis ℚ
  let ji : Fin pb.dim := ⟨j, by simpa only [pb, hdim] using hj⟩
  let ki : Fin pb.dim := ⟨k, by simpa only [pb, hdim] using hk⟩
  have hbasis : pb.basis ki = z ^ k := by
    rw [PowerBasis.coe_basis]
    change pb.gen ^ k = z ^ k
    rw [show pb.gen = z by exact IsPrimitiveRoot.powerBasis_gen ℚ hz]
  rw [← hbasis]
  unfold sixCoord
  change pb.basis.coord ji (pb.basis ki) = _
  rw [show pb.basis.coord ji (pb.basis ki) =
      if ki = ji then 1 else 0 by
    change pb.basis.repr (pb.basis ki) ji = _
    exact pb.basis.repr_self_apply ki ji]
  simp only [Fin.ext_iff, ji, ki]

lemma sixCoord_int_mul
    {K : Type*} [Field K] [Algebra ℚ K] (d : ℕ) [NeZero d]
    [IsCyclotomicExtension {6 * d} ℚ K]
    {z : K} (hz : IsPrimitiveRoot z (6 * d))
    (hdim : (hz.powerBasis ℚ).dim = 2 * d)
    (j k : ℕ) (hj : j < 2 * d) (hk : k < 2 * d) (a : ℤ) :
    sixCoord d hz hdim j hj ((a : K) * z ^ k) =
      (a : ℚ) * (if k = j then 1 else 0) := by
  rw [show (a : K) * z ^ k = (a : ℚ) • z ^ k by
    simp only [Algebra.smul_def, map_intCast]]
  rw [map_smul, sixCoord_pow d hz hdim j k hj hk]
  rfl

def rightA (d t : ℕ) (q : Fin 6) (r : ℕ) : ℚ :=
  if r = 0 then
    if t = 0 then (hexA q + hexB q : ℤ) else 0
  else if d - r = t then hexA q else 0

def rightB (d t : ℕ) (q : Fin 6) (r : ℕ) : ℚ :=
  if r = 0 then
    if t = 0 then (-hexB q : ℤ) else 0
  else if d - r = t then (-hexA q - hexB q : ℤ) else 0

lemma sixCoord_rootA
    {K : Type*} [Field K] [Algebra ℚ K] (d : ℕ) [NeZero d]
    [IsCyclotomicExtension {6 * d} ℚ K]
    {z : K} (hz : IsPrimitiveRoot z (6 * d))
    (hdim : (hz.powerBasis ℚ).dim = 2 * d)
    (q : Fin 6) (r : ℕ) (hr : r < d) (t : ℕ) (ht : t < d) :
    sixCoord d hz hdim t (by omega) (z ^ (q.val * d + r)) =
      if r = t then (hexA q : ℚ) else 0 := by
  have ht_two : t < 2 * d := by omega
  have hr_two : r < 2 * d := by omega
  have hdr_two : d + r < 2 * d := by omega
  change sixCoord d hz hdim t ht_two (z ^ (q.val * d + r)) =
    if r = t then (hexA q : ℚ) else 0
  rw [root_power_eq_hex_basis d hz q r, map_add,
    sixCoord_int_mul d hz hdim t r ht_two hr_two,
    sixCoord_int_mul d hz hdim t (d + r) ht_two hdr_two]
  by_cases hrt : r = t
  · subst r
    simp
    omega
  · have hdrt : d + r ≠ t := by omega
    simp [hrt, hdrt]

lemma sixCoord_rootB
    {K : Type*} [Field K] [Algebra ℚ K] (d : ℕ) [NeZero d]
    [IsCyclotomicExtension {6 * d} ℚ K]
    {z : K} (hz : IsPrimitiveRoot z (6 * d))
    (hdim : (hz.powerBasis ℚ).dim = 2 * d)
    (q : Fin 6) (r : ℕ) (hr : r < d) (t : ℕ) (ht : t < d) :
    sixCoord d hz hdim (d + t) (by omega) (z ^ (q.val * d + r)) =
      if r = t then (hexB q : ℚ) else 0 := by
  have hdt_two : d + t < 2 * d := by omega
  have hr_two : r < 2 * d := by omega
  have hdr_two : d + r < 2 * d := by omega
  change sixCoord d hz hdim (d + t) hdt_two (z ^ (q.val * d + r)) =
    if r = t then (hexB q : ℚ) else 0
  rw [root_power_eq_hex_basis d hz q r, map_add,
    sixCoord_int_mul d hz hdim (d + t) r hdt_two hr_two,
    sixCoord_int_mul d hz hdim (d + t) (d + r) hdt_two hdr_two]
  by_cases hrt : r = t
  · subst r
    simp
    omega
  · have hrne : r ≠ d + t := by omega
    have haddne : d + r ≠ d + t := by omega
    simp [hrt, hrne]

lemma sixCoord_invA_zero
    {K : Type*} [Field K] [Algebra ℚ K] (d : ℕ) [NeZero d]
    [IsCyclotomicExtension {6 * d} ℚ K]
    {z : K} (hz : IsPrimitiveRoot z (6 * d))
    (hdim : (hz.powerBasis ℚ).dim = 2 * d)
    (q : Fin 6) (t : ℕ) (ht : t < d) :
    sixCoord d hz hdim t (by omega) ((z ^ (q.val * d))⁻¹) =
      rightA d t q 0 := by
  rw [root_power_inv_zero_normal_form d hz q]
  simpa [rightA, negQ_hexA, eq_comm] using
    sixCoord_rootA d hz hdim (negQ q) 0 (NeZero.pos d) t ht

lemma sixCoord_invA_pos
    {K : Type*} [Field K] [Algebra ℚ K] (d : ℕ) [NeZero d]
    [IsCyclotomicExtension {6 * d} ℚ K]
    {z : K} (hz : IsPrimitiveRoot z (6 * d))
    (hdim : (hz.powerBasis ℚ).dim = 2 * d)
    (q : Fin 6) (r : ℕ) (hr : r < d) (hr0 : r ≠ 0)
    (t : ℕ) (ht : t < d) :
    sixCoord d hz hdim t (by omega) ((z ^ (q.val * d + r))⁻¹) =
      rightA d t q r := by
  have hs : d - r < d := by omega
  rw [root_power_inv_pos_normal_form d hz q r hr,
    sixCoord_rootA d hz hdim (negSuccQ q) (d - r) hs t ht]
  simp [rightA, hr0, negSuccQ_hexA]

lemma sixCoord_invA
    {K : Type*} [Field K] [Algebra ℚ K] (d : ℕ) [NeZero d]
    [IsCyclotomicExtension {6 * d} ℚ K]
    {z : K} (hz : IsPrimitiveRoot z (6 * d))
    (hdim : (hz.powerBasis ℚ).dim = 2 * d)
    (q : Fin 6) (r : ℕ) (hr : r < d) (t : ℕ) (ht : t < d) :
    sixCoord d hz hdim t (by omega) ((z ^ (q.val * d + r))⁻¹) =
      rightA d t q r := by
  by_cases hr0 : r = 0
  · subst r
    simpa using sixCoord_invA_zero d hz hdim q t ht
  · exact sixCoord_invA_pos d hz hdim q r hr hr0 t ht

lemma sixCoord_invB_zero
    {K : Type*} [Field K] [Algebra ℚ K] (d : ℕ) [NeZero d]
    [IsCyclotomicExtension {6 * d} ℚ K]
    {z : K} (hz : IsPrimitiveRoot z (6 * d))
    (hdim : (hz.powerBasis ℚ).dim = 2 * d)
    (q : Fin 6) (t : ℕ) (ht : t < d) :
    sixCoord d hz hdim (d + t) (by omega)
        ((z ^ (q.val * d))⁻¹) = rightB d t q 0 := by
  rw [root_power_inv_zero_normal_form d hz q]
  simpa [rightB, negQ_hexB, eq_comm] using
    sixCoord_rootB d hz hdim (negQ q) 0 (NeZero.pos d) t ht

lemma sixCoord_invB_pos
    {K : Type*} [Field K] [Algebra ℚ K] (d : ℕ) [NeZero d]
    [IsCyclotomicExtension {6 * d} ℚ K]
    {z : K} (hz : IsPrimitiveRoot z (6 * d))
    (hdim : (hz.powerBasis ℚ).dim = 2 * d)
    (q : Fin 6) (r : ℕ) (hr : r < d) (hr0 : r ≠ 0)
    (t : ℕ) (ht : t < d) :
    sixCoord d hz hdim (d + t) (by omega)
        ((z ^ (q.val * d + r))⁻¹) = rightB d t q r := by
  have hs : d - r < d := by omega
  rw [root_power_inv_pos_normal_form d hz q r hr,
    sixCoord_rootB d hz hdim (negSuccQ q) (d - r) hs t ht]
  simp [rightB, hr0, negSuccQ_hexB]

lemma sixCoord_invB
    {K : Type*} [Field K] [Algebra ℚ K] (d : ℕ) [NeZero d]
    [IsCyclotomicExtension {6 * d} ℚ K]
    {z : K} (hz : IsPrimitiveRoot z (6 * d))
    (hdim : (hz.powerBasis ℚ).dim = 2 * d)
    (q : Fin 6) (r : ℕ) (hr : r < d) (t : ℕ) (ht : t < d) :
    sixCoord d hz hdim (d + t) (by omega)
        ((z ^ (q.val * d + r))⁻¹) = rightB d t q r := by
  by_cases hr0 : r = 0
  · subst r
    simpa using sixCoord_invB_zero d hz hdim q t ht
  · exact sixCoord_invB_pos d hz hdim q r hr hr0 t ht

def sameOrbit (d r s : ℕ) : Prop :=
  s = r ∨ (r ≠ 0 ∧ s = d - r)

lemma sameOrbit_refl (d r : ℕ) : sameOrbit d r r :=
  Or.inl rfl

lemma sameOrbit_symm (d : ℕ) {r s : ℕ}
    (hr : r < d) (hs : s < d) :
    sameOrbit d r s → sameOrbit d s r := by
  rintro (rfl | ⟨hr0, rfl⟩)
  · exact Or.inl rfl
  · right
    constructor <;> omega

lemma sameOrbit_trans (d : ℕ) {r s t : ℕ}
    (hr : r < d) (hs : s < d) (ht : t < d) :
    sameOrbit d r s → sameOrbit d s t → sameOrbit d r t := by
  rintro (rfl | ⟨hr0, rfl⟩) hst
  · exact hst
  · rcases hst with rfl | ⟨hs0, rfl⟩
    · exact Or.inr ⟨hr0, rfl⟩
    · left
      omega

lemma singleton_real_of_coordinates
    (d : ℕ) [NeZero d]
    (q q' q'' : Fin 6) (r r' r'' : ℕ)
    (hr : r < d) (hr' : r' < d) (hr'' : r'' < d)
    (hA : ∀ t, t < d →
      (if r = t then (hexA q : ℚ) else 0) +
          (if r' = t then (hexA q' : ℚ) else 0) +
            (if r'' = t then (hexA q'' : ℚ) else 0) =
        rightA d t q r + rightA d t q' r' + rightA d t q'' r'')
    (hB : ∀ t, t < d →
      (if r = t then (hexB q : ℚ) else 0) +
          (if r' = t then (hexB q' : ℚ) else 0) +
            (if r'' = t then (hexB q'' : ℚ) else 0) =
        rightB d t q r + rightB d t q' r' + rightB d t q'' r'')
    (hout' : ¬sameOrbit d r r') (hout'' : ¬sameOrbit d r r'') :
    r = 0 ∧ (q = 0 ∨ q = 3) := by
  by_cases hr0 : r = 0
  · subst r
    have hr'0 : r' ≠ 0 := by
      intro h
      exact hout' (Or.inl h)
    have hr''0 : r'' ≠ 0 := by
      intro h
      exact hout'' (Or.inl h)
    have hcomp' : d - r' ≠ 0 := by omega
    have hcomp'' : d - r'' ≠ 0 := by omega
    have hb := hB 0 (NeZero.pos d)
    simp only [if_pos, if_neg hr'0, if_neg hr''0, rightB] at hb
    simp [hcomp', hcomp''] at hb
    have hb0 : hexB q = 0 := by
      exact_mod_cast (show (hexB q : ℚ) = 0 by linarith)
    exact ⟨rfl, hex_zero_fixed_one q hb0⟩
  · have hr'ne : r' ≠ r := fun h => hout' (Or.inl h)
    have hr''ne : r'' ≠ r := fun h => hout'' (Or.inl h)
    have hright' (a : Fin 6) :
        rightA d r a r' = 0 ∧ rightB d r a r' = 0 := by
      by_cases hr'0 : r' = 0
      · subst r'
        simp [rightA, rightB, hr0]
      · have hcomp : d - r' ≠ r := by
          intro h
          apply hout'
          right
          constructor
          · exact hr0
          · omega
        simp [rightA, rightB, hr'0, hcomp]
    have hright'' (a : Fin 6) :
        rightA d r a r'' = 0 ∧ rightB d r a r'' = 0 := by
      by_cases hr''0 : r'' = 0
      · subst r''
        simp [rightA, rightB, hr0]
      · have hcomp : d - r'' ≠ r := by
          intro h
          apply hout''
          right
          constructor
          · exact hr0
          · omega
        simp [rightA, rightB, hr''0, hcomp]
    have ha := hA r hr
    have hb := hB r hr
    rw [(hright' q').1, (hright'' q'').1] at ha
    rw [(hright' q').2, (hright'' q'').2] at hb
    simp only [if_pos, if_neg hr'ne, if_neg hr''ne, add_zero] at ha hb
    by_cases hself : d - r = r
    · simp [rightA, rightB, hr0, hself] at ha hb
      have hfixed : hexA q + 2 * hexB q = 0 := by
        exact_mod_cast (show (hexA q : ℚ) + 2 * hexB q = 0 by linarith)
      exact (hex_not_self_fixed_one q hfixed).elim
    · simp [rightA, rightB, hr0, hself] at ha hb
      have ha0 : hexA q = 0 := by exact_mod_cast ha
      have hb0 : hexB q = 0 := by exact_mod_cast hb
      rcases hex_ne_zero q with h | h
      · exact (h ha0).elim
      · exact (h hb0).elim

lemma isOfFinOrder_inv {K : Type*} [Field K] {x : K}
    (hx : IsOfFinOrder x) : IsOfFinOrder x⁻¹ := by
  rw [isOfFinOrder_iff_pow_eq_one] at hx ⊢
  obtain ⟨k, hk, hxk⟩ := hx
  exact ⟨k, hk, by rw [inv_pow, hxk, inv_one]⟩

lemma zero_residue_three_roots_conclusion
    {K : Type*} [Field K] [Algebra ℚ K]
    (d : ℕ) [NeZero d] {z : K} (hz : IsPrimitiveRoot z (6 * d))
    (q₁ q₂ q₃ : Fin 6) {u v w : K}
    (huform : u = z ^ (q₁.val * d))
    (hvform : v = z ^ (q₂.val * d))
    (hwform : w = z ^ (q₃.val * d))
    (hfixed : hexB q₁ + hexB q₂ + hexB q₃ = 0) :
    u = 1 ∨ u = -1 ∨ v = 1 ∨ v = -1 ∨ w = 1 ∨ w = -1 ∨
      Cassels.IsSumOfTwoRootsOfUnity (u + v + w) := by
  have hz_three : z ^ (3 * d) = -1 := by
    have hprimitive : IsPrimitiveRoot (z ^ (3 * d)) 2 := by
      exact hz.pow (Nat.mul_pos (by norm_num) (NeZero.pos d)) (by ring)
    exact IsPrimitiveRoot.eq_neg_one_of_two_right hprimitive
  have hroot_real_one {x : K} {q : Fin 6}
      (hx : x = z ^ (q.val * d)) (hq : q = 0 ∨ q = 3) :
      x = 1 ∨ x = -1 := by
    rcases hq with rfl | rfl
    · left
      simpa using hx
    · right
      rw [hx]
      simpa using hz_three
  rcases hex_zero_fixed_three q₁ q₂ q₃ hfixed with
      hq₁ | hq₁ | hq₂ | hq₂ | hq₃ | hq₃ | ⟨q₄, q₅, hA, hB⟩
  · rcases hroot_real_one huform (Or.inl hq₁) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases hroot_real_one huform (Or.inr hq₁) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases hroot_real_one hvform (Or.inl hq₂) with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · rcases hroot_real_one hvform (Or.inr hq₂) with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · rcases hroot_real_one hwform (Or.inl hq₃) with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · rcases hroot_real_one hwform (Or.inr hq₃) with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · right
    right
    right
    right
    right
    right
    refine ⟨z ^ (q₄.val * d), z ^ (q₅.val * d),
      (hz.isOfFinOrder (NeZero.ne (6 * d))).pow,
      (hz.isOfFinOrder (NeZero.ne (6 * d))).pow, ?_⟩
    rw [huform, hvform, hwform]
    have hroot (q : Fin 6) :
        z ^ (q.val * d) =
          (hexA q : K) * z ^ 0 + (hexB q : K) * z ^ (d + 0) := by
      simpa using root_power_eq_hex_basis d hz q 0
    rw [hroot q₁, hroot q₂, hroot q₃, hroot q₄, hroot q₅]
    have hAK :
        ((hexA q₁ + hexA q₂ + hexA q₃ : ℤ) : K) =
          ((hexA q₄ + hexA q₅ : ℤ) : K) := by
      exact congrArg (fun a : ℤ => (a : K)) hA
    have hBK :
        ((hexB q₁ + hexB q₂ + hexB q₃ : ℤ) : K) =
          ((hexB q₄ + hexB q₅ : ℤ) : K) := by
      exact congrArg (fun a : ℤ => (a : K)) hB
    simp only [pow_zero, mul_one]
    push_cast at hAK hBK ⊢
    linear_combination hAK + hBK * z ^ d

lemma self_residue_three_roots_isSumOfTwo
    {K : Type*} [Field K] [Algebra ℚ K]
    (d : ℕ) [NeZero d] {z : K} (hz : IsPrimitiveRoot z (6 * d))
    (q₁ q₂ q₃ : Fin 6) (r : ℕ) {u v w : K}
    (huform : u = z ^ (q₁.val * d + r))
    (hvform : v = z ^ (q₂.val * d + r))
    (hwform : w = z ^ (q₃.val * d + r))
    (hfixed : hexA q₁ + hexA q₂ + hexA q₃ +
      2 * (hexB q₁ + hexB q₂ + hexB q₃) = 0) :
    Cassels.IsSumOfTwoRootsOfUnity (u + v + w) := by
  obtain ⟨q₄, q₅, hA, hB⟩ := hex_self_fixed_three q₁ q₂ q₃ hfixed
  refine ⟨z ^ (q₄.val * d + r), z ^ (q₅.val * d + r),
    (hz.isOfFinOrder (NeZero.ne (6 * d))).pow,
    (hz.isOfFinOrder (NeZero.ne (6 * d))).pow, ?_⟩
  rw [huform, hvform, hwform,
    root_power_eq_hex_basis d hz q₁ r,
    root_power_eq_hex_basis d hz q₂ r,
    root_power_eq_hex_basis d hz q₃ r,
    root_power_eq_hex_basis d hz q₄ r,
    root_power_eq_hex_basis d hz q₅ r]
  have hAK :
      ((hexA q₁ + hexA q₂ + hexA q₃ : ℤ) : K) =
        ((hexA q₄ + hexA q₅ : ℤ) : K) := by
    exact congrArg (fun a : ℤ => (a : K)) hA
  have hBK :
      ((hexB q₁ + hexB q₂ + hexB q₃ : ℤ) : K) =
        ((hexB q₄ + hexB q₅ : ℤ) : K) := by
    exact congrArg (fun a : ℤ => (a : K)) hB
  push_cast at hAK hBK ⊢
  linear_combination hAK * z ^ r + hBK * z ^ (d + r)

lemma same_residue_three_roots_isSumOfTwo
    {K : Type*} [Field K] [Algebra ℚ K]
    (d : ℕ) [NeZero d] {z : K} (hz : IsPrimitiveRoot z (6 * d))
    (q₁ q₂ q₃ : Fin 6) (r : ℕ) {u v w : K}
    (huform : u = z ^ (q₁.val * d + r))
    (hvform : v = z ^ (q₂.val * d + r))
    (hwform : w = z ^ (q₃.val * d + r))
    (hA : hexA q₁ + hexA q₂ + hexA q₃ = 0)
    (hB : hexB q₁ + hexB q₂ + hexB q₃ = 0) :
    Cassels.IsSumOfTwoRootsOfUnity (u + v + w) := by
  have hone : IsOfFinOrder (1 : K) := by
    rw [isOfFinOrder_iff_pow_eq_one]
    exact ⟨1, by simp⟩
  refine ⟨1, -1, hone, Cassels.finOrder_neg_one, ?_⟩
  rw [huform, hvform, hwform,
    root_power_eq_hex_basis d hz q₁ r,
    root_power_eq_hex_basis d hz q₂ r,
    root_power_eq_hex_basis d hz q₃ r]
  have hAK : ((hexA q₁ + hexA q₂ + hexA q₃ : ℤ) : K) = 0 := by
    simpa using congrArg (fun a : ℤ => (a : K)) hA
  have hBK : ((hexB q₁ + hexB q₂ + hexB q₃ : ℤ) : K) = 0 := by
    simpa using congrArg (fun a : ℤ => (a : K)) hB
  push_cast at hAK hBK ⊢
  linear_combination hAK * z ^ r + hBK * z ^ (d + r)

lemma two_same_one_opposite_roots_isSumOfTwo
    {K : Type*} [Field K] [Algebra ℚ K]
    (d : ℕ) [NeZero d] {z : K} (hz : IsPrimitiveRoot z (6 * d))
    (q₁ q₂ q₃ : Fin 6) (r : ℕ) (hr : r < d) (hr0 : r ≠ 0)
    {u v w : K}
    (huform : u = z ^ (q₁.val * d + r))
    (hvform : v = z ^ (q₂.val * d + r))
    (hwform : w = z ^ (q₃.val * d + (d - r)))
    (hA : hexA q₁ + hexA q₂ = hexA q₃)
    (hB : hexB q₁ + hexB q₂ = -hexA q₃ - hexB q₃) :
    Cassels.IsSumOfTwoRootsOfUnity (u + v + w) := by
  have hs : d - r < d := by omega
  have hp : u + v = w⁻¹ := by
    rw [huform, hvform, hwform,
      root_power_eq_hex_basis d hz q₁ r,
      root_power_eq_hex_basis d hz q₂ r,
      root_power_inv_eq_hex_basis_pos d hz q₃ (d - r) hs]
    have hAK : ((hexA q₁ + hexA q₂ : ℤ) : K) = (hexA q₃ : K) := by
      exact congrArg (fun a : ℤ => (a : K)) hA
    have hBK : ((hexB q₁ + hexB q₂ : ℤ) : K) =
        ((-hexA q₃ - hexB q₃ : ℤ) : K) := by
      exact congrArg (fun a : ℤ => (a : K)) hB
    rw [show d - (d - r) = r by omega]
    push_cast at hAK hBK ⊢
    linear_combination hAK * z ^ r + hBK * z ^ (d + r)
  have hworder : IsOfFinOrder w := by
    rw [hwform]
    exact (hz.isOfFinOrder (NeZero.ne (6 * d))).pow
  refine ⟨w, w⁻¹, hworder, isOfFinOrder_inv hworder, ?_⟩
  rw [← hp]
  ring

theorem real_sum_three_roots_isSumOfTwo_or_has_real_summand
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (d : ℕ) [NeZero d] [IsCyclotomicExtension {6 * d} ℚ K]
    (hdim :
      ((IsCyclotomicExtension.zeta_spec (6 * d) ℚ K).powerBasis ℚ).dim =
        2 * d)
    {u v w : K} (hu : IsOfFinOrder u) (hv : IsOfFinOrder v)
    (hw : IsOfFinOrder w)
    (hreal : u + v + w ∈ NumberField.maximalRealSubfield K) :
    u = 1 ∨ u = -1 ∨ v = 1 ∨ v = -1 ∨ w = 1 ∨ w = -1 ∨
      Cassels.IsSumOfTwoRootsOfUnity (u + v + w) := by
  let z : K := IsCyclotomicExtension.zeta (6 * d) ℚ K
  have hz : IsPrimitiveRoot z (6 * d) :=
    IsCyclotomicExtension.zeta_spec (6 * d) ℚ K
  have heven : Even (6 * d) := ⟨3 * d, by ring⟩
  obtain ⟨q₁, r₁, hr₁, huform⟩ := root_normal_form_six d hz
    (TwoPowerReality.isOfFinOrder_pow_conductor_of_even (6 * d) heven hu)
  obtain ⟨q₂, r₂, hr₂, hvform⟩ := root_normal_form_six d hz
    (TwoPowerReality.isOfFinOrder_pow_conductor_of_even (6 * d) heven hv)
  obtain ⟨q₃, r₃, hr₃, hwform⟩ := root_normal_form_six d hz
    (TwoPowerReality.isOfFinOrder_pow_conductor_of_even (6 * d) heven hw)
  let ι : K →+* ℂ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  have hfixed := Helpers.embedding_fixed_by_conj_of_mem_maximalRealSubfield hreal ι
  have hinvsum : u + v + w = u⁻¹ + v⁻¹ + w⁻¹ := by
    apply ι.injective
    simp only [map_add]
    calc
      ι u + ι v + ι w = star (ι u + ι v + ι w) := by
        simpa only [map_add] using hfixed.symm
      _ = star (ι u) + star (ι v) + star (ι w) := by
        simp only [star_add]
      _ = ι u⁻¹ + ι v⁻¹ + ι w⁻¹ := by
        rw [TwoPowerReality.complex_star_eq_inv_of_isOfFinOrder ι hu,
          TwoPowerReality.complex_star_eq_inv_of_isOfFinOrder ι hv,
          TwoPowerReality.complex_star_eq_inv_of_isOfFinOrder ι hw]
  rw [huform, hvform, hwform] at hinvsum
  have hcoordinateA (t : ℕ) (ht : t < d) :
      (if r₁ = t then (hexA q₁ : ℚ) else 0) +
          (if r₂ = t then (hexA q₂ : ℚ) else 0) +
            (if r₃ = t then (hexA q₃ : ℚ) else 0) =
        rightA d t q₁ r₁ + rightA d t q₂ r₂ + rightA d t q₃ r₃ := by
    have ht_two : t < 2 * d := by omega
    have hc := congrArg (sixCoord d hz hdim t ht_two) hinvsum
    simp only [map_add] at hc
    rw [sixCoord_rootA d hz hdim q₁ r₁ hr₁ t ht,
      sixCoord_rootA d hz hdim q₂ r₂ hr₂ t ht,
      sixCoord_rootA d hz hdim q₃ r₃ hr₃ t ht,
      sixCoord_invA d hz hdim q₁ r₁ hr₁ t ht,
      sixCoord_invA d hz hdim q₂ r₂ hr₂ t ht,
      sixCoord_invA d hz hdim q₃ r₃ hr₃ t ht] at hc
    exact hc
  have hcoordinateB (t : ℕ) (ht : t < d) :
      (if r₁ = t then (hexB q₁ : ℚ) else 0) +
          (if r₂ = t then (hexB q₂ : ℚ) else 0) +
            (if r₃ = t then (hexB q₃ : ℚ) else 0) =
        rightB d t q₁ r₁ + rightB d t q₂ r₂ + rightB d t q₃ r₃ := by
    have hdt_two : d + t < 2 * d := by omega
    have hc := congrArg (sixCoord d hz hdim (d + t) hdt_two) hinvsum
    simp only [map_add] at hc
    rw [sixCoord_rootB d hz hdim q₁ r₁ hr₁ t ht,
      sixCoord_rootB d hz hdim q₂ r₂ hr₂ t ht,
      sixCoord_rootB d hz hdim q₃ r₃ hr₃ t ht,
      sixCoord_invB d hz hdim q₁ r₁ hr₁ t ht,
      sixCoord_invB d hz hdim q₂ r₂ hr₂ t ht,
      sixCoord_invB d hz hdim q₃ r₃ hr₃ t ht] at hc
    exact hc
  have hz_three : z ^ (3 * d) = -1 := by
    have hprimitive : IsPrimitiveRoot (z ^ (3 * d)) 2 := by
      exact hz.pow (Nat.mul_pos (by norm_num) (NeZero.pos d)) (by ring)
    exact IsPrimitiveRoot.eq_neg_one_of_two_right hprimitive
  have hroot_real_one {x : K} {q : Fin 6} {r : ℕ}
      (hx : x = z ^ (q.val * d + r))
      (hr0 : r = 0) (hq : q = 0 ∨ q = 3) : x = 1 ∨ x = -1 := by
    rcases hq with rfl | rfl
    · left
      simpa [hr0] using hx
    · right
      rw [hx, hr0]
      simpa using hz_three
  by_cases hreal₁ : r₁ = 0 ∧ (q₁ = 0 ∨ q₁ = 3)
  · rcases hroot_real_one huform hreal₁.1 hreal₁.2 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  by_cases hreal₂ : r₂ = 0 ∧ (q₂ = 0 ∨ q₂ = 3)
  · rcases hroot_real_one hvform hreal₂.1 hreal₂.2 with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  by_cases hreal₃ : r₃ = 0 ∧ (q₃ = 0 ∨ q₃ = 3)
  · rcases hroot_real_one hwform hreal₃.1 hreal₃.2 with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have horbit₁ : sameOrbit d r₁ r₂ ∨ sameOrbit d r₁ r₃ := by
    by_contra hnone
    push Not at hnone
    have hsing := singleton_real_of_coordinates d q₁ q₂ q₃ r₁ r₂ r₃
      hr₁ hr₂ hr₃
      hcoordinateA hcoordinateB hnone.1 hnone.2
    exact hreal₁ hsing
  have h12 : sameOrbit d r₁ r₂ := by
    rcases horbit₁ with h12 | h13
    · exact h12
    · by_contra h12
      have h21 : ¬sameOrbit d r₂ r₁ := by
        intro h
        exact h12 (sameOrbit_symm d hr₂ hr₁ h)
      have h23 : ¬sameOrbit d r₂ r₃ := by
        intro h
        apply h12
        exact sameOrbit_trans d hr₁ hr₃ hr₂ h13
          (sameOrbit_symm d hr₂ hr₃ h)
      have hA (t : ℕ) (ht : t < d) := hcoordinateA t ht
      have hB (t : ℕ) (ht : t < d) := hcoordinateB t ht
      have hsing := singleton_real_of_coordinates d q₂ q₁ q₃ r₂ r₁ r₃
        hr₂ hr₁ hr₃
        (fun t ht => by simpa [add_comm, add_left_comm, add_assoc] using hA t ht)
        (fun t ht => by simpa [add_comm, add_left_comm, add_assoc] using hB t ht)
        h21 h23
      exact hreal₂ hsing
  have h13 : sameOrbit d r₁ r₃ := by
    by_contra h13
    have h31 : ¬sameOrbit d r₃ r₁ := by
      intro h
      exact h13 (sameOrbit_symm d hr₃ hr₁ h)
    have h32 : ¬sameOrbit d r₃ r₂ := by
      intro h
      apply h13
      exact sameOrbit_trans d hr₁ hr₂ hr₃ h12
        (sameOrbit_symm d hr₃ hr₂ h)
    have hA (t : ℕ) (ht : t < d) := hcoordinateA t ht
    have hB (t : ℕ) (ht : t < d) := hcoordinateB t ht
    have hsing := singleton_real_of_coordinates d q₃ q₁ q₂ r₃ r₁ r₂
      hr₃ hr₁ hr₂
      (fun t ht => by simpa [add_comm, add_left_comm, add_assoc] using hA t ht)
      (fun t ht => by simpa [add_comm, add_left_comm, add_assoc] using hB t ht)
      h31 h32
    exact hreal₃ hsing
  by_cases hr₁0 : r₁ = 0
  · subst r₁
    have hr₂0 : r₂ = 0 := by
      rcases h12 with h | ⟨h, -⟩
      · exact h
      · exact (h rfl).elim
    have hr₃0 : r₃ = 0 := by
      rcases h13 with h | ⟨h, -⟩
      · exact h
      · exact (h rfl).elim
    subst r₂
    subst r₃
    have hb := hcoordinateB 0 (NeZero.pos d)
    simp [rightB] at hb
    have hfixed : hexB q₁ + hexB q₂ + hexB q₃ = 0 := by
      exact_mod_cast (show (hexB q₁ : ℚ) + hexB q₂ + hexB q₃ = 0 by
        linarith)
    exact zero_residue_three_roots_conclusion d hz q₁ q₂ q₃
      (by simpa using huform) (by simpa using hvform)
      (by simpa using hwform) hfixed
  · have hs : d - r₁ < d := by omega
    by_cases hself : d - r₁ = r₁
    · have hr₂eq : r₂ = r₁ := by
        rcases h12 with h | ⟨-, h⟩ <;> omega
      have hr₃eq : r₃ = r₁ := by
        rcases h13 with h | ⟨-, h⟩ <;> omega
      subst r₂
      subst r₃
      have ha := hcoordinateA r₁ hr₁
      have hb := hcoordinateB r₁ hr₁
      simp [rightA, rightB, hr₁0, hself] at ha hb
      have hfixed :
          hexA q₁ + hexA q₂ + hexA q₃ +
            2 * (hexB q₁ + hexB q₂ + hexB q₃) = 0 := by
        exact_mod_cast (show
          (hexA q₁ : ℚ) + hexA q₂ + hexA q₃ +
              2 * ((hexB q₁ : ℚ) + hexB q₂ + hexB q₃) = 0 by
            linarith)
      right
      right
      right
      right
      right
      right
      exact self_residue_three_roots_isSumOfTwo d hz q₁ q₂ q₃ r₁
        huform hvform hwform hfixed
    · have hs0 : d - r₁ ≠ 0 := by omega
      have hcomp : d - (d - r₁) = r₁ := by omega
      have hself' : r₁ ≠ d - r₁ := Ne.symm hself
      rcases h12 with h₂ | ⟨-, h₂⟩ <;>
        rcases h13 with h₃ | ⟨-, h₃⟩
      · subst r₂
        subst r₃
        have ha := hcoordinateA r₁ hr₁
        have hb := hcoordinateB r₁ hr₁
        simp [rightA, rightB, hr₁0, hself] at ha hb
        have hA : hexA q₁ + hexA q₂ + hexA q₃ = 0 := by exact_mod_cast ha
        have hB : hexB q₁ + hexB q₂ + hexB q₃ = 0 := by exact_mod_cast hb
        right
        right
        right
        right
        right
        right
        exact same_residue_three_roots_isSumOfTwo d hz q₁ q₂ q₃ r₁
          huform hvform hwform hA hB
      · subst r₂
        subst r₃
        have ha := hcoordinateA r₁ hr₁
        have hb := hcoordinateB r₁ hr₁
        simp [rightA, rightB, hr₁0, hs0, hself, hcomp] at ha hb
        have hA : hexA q₁ + hexA q₂ = hexA q₃ := by
          exact_mod_cast
            (show (hexA q₁ : ℚ) + hexA q₂ = hexA q₃ by linarith)
        have hB : hexB q₁ + hexB q₂ = -hexA q₃ - hexB q₃ := by
          exact_mod_cast
            (show (hexB q₁ : ℚ) + hexB q₂ =
              -hexA q₃ - hexB q₃ by linarith)
        right
        right
        right
        right
        right
        right
        exact two_same_one_opposite_roots_isSumOfTwo d hz q₁ q₂ q₃
          r₁ hr₁ hr₁0 huform hvform hwform hA hB
      · subst r₂
        subst r₃
        have ha := hcoordinateA r₁ hr₁
        have hb := hcoordinateB r₁ hr₁
        simp [rightA, rightB, hr₁0, hs0, hself, hcomp] at ha hb
        have hA : hexA q₁ + hexA q₃ = hexA q₂ := by
          exact_mod_cast
            (show (hexA q₁ : ℚ) + hexA q₃ = hexA q₂ by linarith)
        have hB : hexB q₁ + hexB q₃ = -hexA q₂ - hexB q₂ := by
          exact_mod_cast
            (show (hexB q₁ : ℚ) + hexB q₃ =
              -hexA q₂ - hexB q₂ by linarith)
        right
        right
        right
        right
        right
        right
        simpa [add_comm, add_left_comm, add_assoc] using
          (two_same_one_opposite_roots_isSumOfTwo d hz q₁ q₃ q₂
            r₁ hr₁ hr₁0 huform hwform hvform hA hB)
      · subst r₂
        subst r₃
        have ha := hcoordinateA (d - r₁) hs
        have hb := hcoordinateB (d - r₁) hs
        simp [rightA, rightB, hr₁0, hs0, hself', hcomp] at ha hb
        have hA : hexA q₂ + hexA q₃ = hexA q₁ := by
          exact_mod_cast
            (show (hexA q₂ : ℚ) + hexA q₃ = hexA q₁ by linarith)
        have hB : hexB q₂ + hexB q₃ = -hexA q₁ - hexB q₁ := by
          exact_mod_cast
            (show (hexB q₂ : ℚ) + hexB q₃ =
              -hexA q₁ - hexB q₁ by linarith)
        have huform' :
            u = z ^ (q₁.val * d + (d - (d - r₁))) := by
          rw [show d - (d - r₁) = r₁ by omega]
          exact huform
        right
        right
        right
        right
        right
        right
        simpa [add_comm, add_left_comm, add_assoc] using
          (two_same_one_opposite_roots_isSumOfTwo d hz q₂ q₃ q₁
            (d - r₁) hs hs0 hvform hwform huform' hA hB)

theorem conclusion_of_three_two_power_conductor
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (k : ℕ) [NeZero (3 * 2 ^ k)]
    [IsCyclotomicExtension {3 * 2 ^ k} ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < 4) :
    house β = (Real.sqrt 7 + Real.sqrt 3) / 2 ∨
      house β = Real.sqrt 5 ∨
      house β = 1 + 2 * Real.cos (2 * Real.pi / 7) ∨
      house β = (1 + Real.sqrt 5) / Real.sqrt 2 ∨
      house β = (1 + Real.sqrt 13) / 2 := by
  obtain ⟨l, hlroots, hlsum, hllen⟩ :=
    ThreeTwoPower.hasRootListBudget_of_three_two_power k hβ_int ι hM
  have hllen_lt : (l.length : ℝ) < 4 := hllen.trans_lt hM
  have hllen_nat_lt : l.length < 4 := by exact_mod_cast hllen_lt
  have hllen_three : l.length ≤ 3 := by omega
  rcases l with _ | ⟨u, l⟩
  · simp only [List.sum_nil] at hlsum
    subst β
    have hhouse_zero : house (0 : K) = 0 := by
      simpa using NumberField.house_intCast (K := K) 0
    rw [hhouse_zero] at hβ_bounds
    norm_num at hβ_bounds
  · rcases l with _ | ⟨v, l⟩
    · have hu : IsOfFinOrder u := hlroots u (by simp)
      simp only [List.sum_cons, List.sum_nil, add_zero] at hlsum
      rw [hlsum] at hu
      have hhouse := Cassels.house_eq_one_of_isOfFinOrder hu
      linarith
    · rcases l with _ | ⟨w, l⟩
      · have hu : IsOfFinOrder u := hlroots u (by simp)
        have hv : IsOfFinOrder v := hlroots v (by simp)
        have hsum : u + v = β := by
          simpa only [List.sum_cons, List.sum_nil, add_zero] using hlsum
        have htwo : Cassels.IsSumOfTwoRootsOfUnity β :=
          ⟨u, v, hu, hv, hsum.symm⟩
        have hhouse := Cassels.house_le_two_of_isSumOfTwoRootsOfUnity htwo
        linarith
      · rcases l with _ | ⟨t, l⟩
        · have hu : IsOfFinOrder u := hlroots u (by simp)
          have hv : IsOfFinOrder v := hlroots v (by simp)
          have hw : IsOfFinOrder w := hlroots w (by simp)
          have hsum : u + v + w = β := by
            simpa only [List.sum_cons, List.sum_nil, add_zero, add_assoc]
              using hlsum
          have hsum_real :
              u + v + w ∈ NumberField.maximalRealSubfield K := by
            rw [hsum]
            exact hβ_real
          have hclass :
              u = 1 ∨ u = -1 ∨ v = 1 ∨ v = -1 ∨ w = 1 ∨ w = -1 ∨
                Cassels.IsSumOfTwoRootsOfUnity (u + v + w) := by
            by_cases hk : k = 0
            · subst k
              have hcycl3 : IsCyclotomicExtension {3} ℚ K := by
                simpa using (inferInstance :
                  IsCyclotomicExtension {3 * 2 ^ 0} ℚ K)
              letI : IsCyclotomicExtension {3} ℚ K := hcycl3
              letI : NeZero 6 := ⟨by norm_num⟩
              letI : IsCyclotomicExtension {6} ℚ K :=
                isCyclotomicExtension_six_of_three
              let hz : IsPrimitiveRoot
                  (IsCyclotomicExtension.zeta 6 ℚ K) 6 :=
                IsCyclotomicExtension.zeta_spec 6 ℚ K
              have hdim : (hz.powerBasis ℚ).dim = 2 * 1 := by
                rw [← (hz.powerBasis ℚ).finrank]
                rw [IsCyclotomicExtension.finrank K
                  (Polynomial.cyclotomic.irreducible_rat (by norm_num : 0 < 6))]
                decide
              exact real_sum_three_roots_isSumOfTwo_or_has_real_summand
                1 hdim hu hv hw hsum_real
            · let d : ℕ := 2 ^ (k - 1)
              have hd_ne : d ≠ 0 := by positivity
              letI : NeZero d := ⟨hd_ne⟩
              have hn : 3 * 2 ^ k = 6 * d := by
                obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
                simp [d, pow_succ]
                ring
              have hcycl : IsCyclotomicExtension {6 * d} ℚ K := by
                simpa only [← hn] using (inferInstance :
                  IsCyclotomicExtension {3 * 2 ^ k} ℚ K)
              letI : IsCyclotomicExtension {6 * d} ℚ K := hcycl
              let hz : IsPrimitiveRoot
                  (IsCyclotomicExtension.zeta (6 * d) ℚ K) (6 * d) :=
                IsCyclotomicExtension.zeta_spec (6 * d) ℚ K
              have htotient : (6 * d).totient = 2 * d := by
                rw [← hn, Nat.totient_mul
                  ((by norm_num : Nat.Coprime 3 2).pow_right k),
                  Nat.totient_prime_pow (by norm_num) (Nat.pos_of_ne_zero hk)]
                simp only [d]
                norm_num [Nat.totient]
                decide
              have hdim : (hz.powerBasis ℚ).dim = 2 * d := by
                rw [← (hz.powerBasis ℚ).finrank]
                rw [IsCyclotomicExtension.finrank K
                  (Polynomial.cyclotomic.irreducible_rat
                    (NeZero.pos (6 * d)))]
                exact htotient
              exact real_sum_three_roots_isSumOfTwo_or_has_real_summand
                d hdim hu hv hw hsum_real
          rcases hclass with
              hu_one | hu_neg | hv_one | hv_neg | hw_one | hw_neg | htwo
          · exact Or.inr (Or.inr (Or.inl
              (ShiftedSmallHouse.either_shift_house_le_two_cosine_candidate
                hβ_int hβ_real hβ_bounds (Or.inl (by
                  apply Cassels.house_le_two_of_isSumOfTwoRootsOfUnity
                  exact ⟨v, w, hv, hw, by rw [← hsum, hu_one]; ring⟩)))))
          · exact Or.inr (Or.inr (Or.inl
              (ShiftedSmallHouse.either_shift_house_le_two_cosine_candidate
                hβ_int hβ_real hβ_bounds (Or.inr (by
                  apply Cassels.house_le_two_of_isSumOfTwoRootsOfUnity
                  exact ⟨v, w, hv, hw, by rw [← hsum, hu_neg]; ring⟩)))))
          · exact Or.inr (Or.inr (Or.inl
              (ShiftedSmallHouse.either_shift_house_le_two_cosine_candidate
                hβ_int hβ_real hβ_bounds (Or.inl (by
                  apply Cassels.house_le_two_of_isSumOfTwoRootsOfUnity
                  exact ⟨u, w, hu, hw, by rw [← hsum, hv_one]; ring⟩)))))
          · exact Or.inr (Or.inr (Or.inl
              (ShiftedSmallHouse.either_shift_house_le_two_cosine_candidate
                hβ_int hβ_real hβ_bounds (Or.inr (by
                  apply Cassels.house_le_two_of_isSumOfTwoRootsOfUnity
                  exact ⟨u, w, hu, hw, by rw [← hsum, hv_neg]; ring⟩)))))
          · exact Or.inr (Or.inr (Or.inl
              (ShiftedSmallHouse.either_shift_house_le_two_cosine_candidate
                hβ_int hβ_real hβ_bounds (Or.inl (by
                  apply Cassels.house_le_two_of_isSumOfTwoRootsOfUnity
                  exact ⟨u, v, hu, hv, by rw [← hsum, hw_one]; ring⟩)))))
          · exact Or.inr (Or.inr (Or.inl
              (ShiftedSmallHouse.either_shift_house_le_two_cosine_candidate
                hβ_int hβ_real hβ_bounds (Or.inr (by
                  apply Cassels.house_le_two_of_isSumOfTwoRootsOfUnity
                  exact ⟨u, v, hu, hv, by rw [← hsum, hw_neg]; ring⟩)))))
          · have hhouse := Cassels.house_le_two_of_isSumOfTwoRootsOfUnity htwo
            rw [hsum] at hhouse
            exact (not_le_of_gt hβ_bounds.1 hhouse).elim
        · simp only [List.length_cons] at hllen_three
          omega
end

end Submission.ThreeRootReality
