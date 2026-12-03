import Mathlib

open Filter Topology Real Nat

noncomputable def putnam_1995_b6_box (K : ℕ) (hK : 0 < K) (x : ℝ) : Fin K :=
  ⟨⌊(K : ℝ) * Int.fract x⌋₊, by
    have hnonneg : 0 ≤ (K : ℝ) * Int.fract x :=
      mul_nonneg (Nat.cast_nonneg K) (Int.fract_nonneg x)
    have hlt : (K : ℝ) * Int.fract x < (K : ℝ) := by
      have hKreal : 0 < (K : ℝ) := by exact_mod_cast hK
      simpa [mul_one] using mul_lt_mul_of_pos_left (Int.fract_lt_one x) hKreal
    exact (Nat.floor_lt hnonneg).2 hlt⟩

lemma putnam_1995_b6_fract_diff_lt_of_box_eq {K : ℕ} (hK : 0 < K) {x y : ℝ}
    (hxy : putnam_1995_b6_box K hK x = putnam_1995_b6_box K hK y) :
    |Int.fract x - Int.fract y| < 1 / (K : ℝ) := by
  have hfloor : ⌊(K : ℝ) * Int.fract x⌋₊ = ⌊(K : ℝ) * Int.fract y⌋₊ := by
    simpa [putnam_1995_b6_box] using congrArg Fin.val hxy
  set b : ℕ := ⌊(K : ℝ) * Int.fract x⌋₊
  have hKreal : 0 < (K : ℝ) := by exact_mod_cast hK
  have hnonnegx : 0 ≤ (K : ℝ) * Int.fract x :=
    mul_nonneg (Nat.cast_nonneg K) (Int.fract_nonneg x)
  have hnonnegy : 0 ≤ (K : ℝ) * Int.fract y :=
    mul_nonneg (Nat.cast_nonneg K) (Int.fract_nonneg y)
  have hx := (Nat.floor_eq_iff hnonnegx).1 (by rfl : ⌊(K : ℝ) * Int.fract x⌋₊ = b)
  have hy := (Nat.floor_eq_iff hnonnegy).1 (by simpa [b] using hfloor.symm)
  have hx_upper : Int.fract x < ((b : ℝ) + 1) / (K : ℝ) := by
    exact (lt_div_iff₀ hKreal).2 (by simpa [mul_comm] using hx.2)
  have hx_lower : (b : ℝ) / (K : ℝ) ≤ Int.fract x := by
    exact (div_le_iff₀ hKreal).2 (by simpa [mul_comm] using hx.1)
  have hy_upper : Int.fract y < ((b : ℝ) + 1) / (K : ℝ) := by
    exact (lt_div_iff₀ hKreal).2 (by simpa [b, mul_comm] using hy.2)
  have hy_lower : (b : ℝ) / (K : ℝ) ≤ Int.fract y := by
    exact (div_le_iff₀ hKreal).2 (by simpa [b, mul_comm] using hy.1)
  have hwidth : ((b : ℝ) + 1) / (K : ℝ) - (b : ℝ) / (K : ℝ) = 1 / (K : ℝ) := by
    field_simp [ne_of_gt hKreal]
    ring
  have hxy' : Int.fract x - Int.fract y < 1 / (K : ℝ) := by linarith
  have hyx' : Int.fract y - Int.fract x < 1 / (K : ℝ) := by linarith
  exact abs_sub_lt_iff.2 ⟨hxy', hyx'⟩

lemma putnam_1995_b6_floor_eq_or_pred_of_box_eq {K m n : ℕ} (hK : 0 < K) {α : ℝ}
    (ha : 0 < α) (haK : α < (K : ℝ)) (hnm : n < m)
    (hbox :
      putnam_1995_b6_box K hK ((m : ℝ) / α) =
        putnam_1995_b6_box K hK ((n : ℝ) / α)) :
    ∃ a : ℕ, 1 ≤ a ∧
      (⌊(a : ℝ) * α⌋₊ = m - n ∨ ⌊(a : ℝ) * α⌋₊ = (m - n) - 1) := by
  set H : ℕ := m - n
  have hHpos : 0 < H := by
    dsimp [H]
    exact Nat.sub_pos_of_lt hnm
  let u : ℝ := (m : ℝ) / α
  let v : ℝ := (n : ℝ) / α
  let z : ℤ := ⌊u⌋ - ⌊v⌋
  have hfrac : |Int.fract u - Int.fract v| < 1 / (K : ℝ) := by
    simpa [u, v] using putnam_1995_b6_fract_diff_lt_of_box_eq hK hbox
  have hdecomp : (z : ℝ) + (Int.fract u - Int.fract v) = (H : ℝ) / α := by
    have hu := Int.floor_add_fract u
    have hv := Int.floor_add_fract v
    have huv : u - v = (H : ℝ) / α := by
      dsimp [u, v, H]
      rw [← sub_div]
      congr 1
      exact_mod_cast (Nat.cast_sub hnm.le :
        ((m - n : ℕ) : ℝ) = (m : ℝ) - (n : ℝ)).symm
    calc
      (z : ℝ) + (Int.fract u - Int.fract v)
          = ((⌊u⌋ : ℝ) + Int.fract u) - ((⌊v⌋ : ℝ) + Int.fract v) := by
              dsimp [z]
              rw [Int.cast_sub]
              ring
      _ = u - v := by rw [hu, hv]
      _ = (H : ℝ) / α := huv
  have hzdist : |(z : ℝ) - (H : ℝ) / α| < 1 / (K : ℝ) := by
    have hzsub : (z : ℝ) - (H : ℝ) / α = -(Int.fract u - Int.fract v) := by
      linarith
    rw [hzsub, abs_neg]
    exact hfrac
  have hKreal : 0 < (K : ℝ) := by exact_mod_cast hK
  have hscale : |(z : ℝ) * α - (H : ℝ)| < α / (K : ℝ) := by
    have htmp := mul_lt_mul_of_pos_right hzdist ha
    have habs_mul :
        |((z : ℝ) - (H : ℝ) / α) * α| = |(z : ℝ) - (H : ℝ) / α| * α := by
      rw [abs_mul, abs_of_pos ha]
    have htmp2 : |((z : ℝ) - (H : ℝ) / α) * α| < (1 / (K : ℝ)) * α := by
      rwa [habs_mul]
    have hleft_arg : ((z : ℝ) - (H : ℝ) / α) * α = (z : ℝ) * α - (H : ℝ) := by
      field_simp [ne_of_gt ha]
    have hright : ((K : ℝ)⁻¹) * α = α / (K : ℝ) := by
      rw [div_eq_mul_inv, mul_comm]
    simpa [hleft_arg, hright, one_div] using htmp2
  have hαdivK : α / (K : ℝ) < 1 := by
    exact (div_lt_iff₀ hKreal).2 (by simpa using haK)
  have hclose : |(z : ℝ) * α - (H : ℝ)| < 1 := hscale.trans hαdivK
  have hzpos : 0 < z := by
    by_contra hznot
    have hzle : z ≤ 0 := le_of_not_gt hznot
    have hzmul : (z : ℝ) * α ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hzle) ha.le
    have hHge : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hHpos
    have hnonpos : (z : ℝ) * α - (H : ℝ) ≤ 0 := by linarith
    have habs : |(z : ℝ) * α - (H : ℝ)| = (H : ℝ) - (z : ℝ) * α := by
      rw [abs_of_nonpos hnonpos]
      ring
    have hge : (1 : ℝ) ≤ |(z : ℝ) * α - (H : ℝ)| := by
      rw [habs]
      linarith
    exact not_lt_of_ge hge hclose
  let a : ℕ := z.toNat
  have hapos : 1 ≤ a := by
    have hzcast : (a : ℤ) = z := Int.toNat_of_nonneg hzpos.le
    have : (0 : ℤ) < (a : ℤ) := by simpa [hzcast] using hzpos
    exact_mod_cast this
  have hacast : (a : ℝ) = (z : ℝ) := by
    have hzcast : (a : ℤ) = z := Int.toNat_of_nonneg hzpos.le
    exact_mod_cast hzcast
  have hclosea : |(a : ℝ) * α - (H : ℝ)| < 1 := by
    simpa [hacast] using hclose
  let t : ℕ := ⌊(a : ℝ) * α⌋₊
  have hnonneg : 0 ≤ (a : ℝ) * α := mul_nonneg (Nat.cast_nonneg a) ha.le
  have hupper_real : (a : ℝ) * α < (H : ℝ) + 1 := by
    have := (abs_sub_lt_iff.1 hclosea).1
    linarith
  have ht_le_H : t ≤ H := by
    have htlt : t < H + 1 := by
      exact (Nat.floor_lt hnonneg).2 (by
        simpa [t, Nat.cast_add, Nat.cast_one] using hupper_real)
    omega
  have hlower_real : (H : ℝ) - 1 < (a : ℝ) * α := by
    have := (abs_sub_lt_iff.1 hclosea).2
    linarith
  have hHpred_le_t : H - 1 ≤ t := by
    by_contra hnot
    have htltpred : t < H - 1 := lt_of_not_ge hnot
    have hlepred : t + 1 ≤ H - 1 := by omega
    have htfloor : (a : ℝ) * α < (t : ℝ) + 1 :=
      Nat.lt_floor_add_one ((a : ℝ) * α)
    have hcastle : ((t : ℝ) + 1) ≤ (H - 1 : ℕ) := by exact_mod_cast hlepred
    have : (a : ℝ) * α < (H : ℝ) - 1 := by
      have hHcast : ((H - 1 : ℕ) : ℝ) = (H : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt hHpos)]
        norm_num
      linarith
    linarith
  have ht_cases : t = H ∨ t = H - 1 := by omega
  refine ⟨a, hapos, ?_⟩
  simpa [t, H] using ht_cases

lemma putnam_1995_b6_three_beatty_floor_collision {α β γ : ℝ}
    (ha : 0 < α) (hb : 0 < β) (hg : 0 < γ) :
    (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ ⌊(a : ℝ) * α⌋₊ = ⌊(b : ℝ) * β⌋₊) ∨
    (∃ b c : ℕ, 1 ≤ b ∧ 1 ≤ c ∧ ⌊(b : ℝ) * β⌋₊ = ⌊(c : ℝ) * γ⌋₊) ∨
    (∃ a c : ℕ, 1 ≤ a ∧ 1 ≤ c ∧ ⌊(a : ℝ) * α⌋₊ = ⌊(c : ℝ) * γ⌋₊) := by
  obtain ⟨K, hKgt⟩ := exists_nat_gt (max α (max β γ))
  have hαK : α < (K : ℝ) := (le_max_left α (max β γ)).trans_lt hKgt
  have hβK : β < (K : ℝ) :=
    (le_trans (le_max_left β γ) (le_max_right α (max β γ))).trans_lt hKgt
  have hγK : γ < (K : ℝ) :=
    (le_trans (le_max_right β γ) (le_max_right α (max β γ))).trans_lt hKgt
  have hKpos : 0 < K := by
    have : (0 : ℝ) < (K : ℝ) := ha.trans hαK
    exact_mod_cast this
  let f : ℕ → Fin K × Fin K × Fin K := fun i =>
    (putnam_1995_b6_box K hKpos ((i : ℝ) / α),
      putnam_1995_b6_box K hKpos ((i : ℝ) / β),
      putnam_1995_b6_box K hKpos ((i : ℝ) / γ))
  have collision_of_pair :
      ∀ {n m : ℕ}, n < m → f n = f m →
        (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ ⌊(a : ℝ) * α⌋₊ = ⌊(b : ℝ) * β⌋₊) ∨
        (∃ b c : ℕ, 1 ≤ b ∧ 1 ≤ c ∧ ⌊(b : ℝ) * β⌋₊ = ⌊(c : ℝ) * γ⌋₊) ∨
        (∃ a c : ℕ, 1 ≤ a ∧ 1 ≤ c ∧ ⌊(a : ℝ) * α⌋₊ = ⌊(c : ℝ) * γ⌋₊) := by
    intro n m hnm hsame'
    have hcoords :
        putnam_1995_b6_box K hKpos ((n : ℝ) / α) =
            putnam_1995_b6_box K hKpos ((m : ℝ) / α) ∧
        putnam_1995_b6_box K hKpos ((n : ℝ) / β) =
            putnam_1995_b6_box K hKpos ((m : ℝ) / β) ∧
        putnam_1995_b6_box K hKpos ((n : ℝ) / γ) =
            putnam_1995_b6_box K hKpos ((m : ℝ) / γ) := by
      simpa [f] using hsame'
    obtain ⟨a, ha1, haeq⟩ :=
      putnam_1995_b6_floor_eq_or_pred_of_box_eq hKpos ha hαK hnm hcoords.1.symm
    obtain ⟨b, hb1, hbeq⟩ :=
      putnam_1995_b6_floor_eq_or_pred_of_box_eq hKpos hb hβK hnm hcoords.2.1.symm
    obtain ⟨c, hc1, hceq⟩ :=
      putnam_1995_b6_floor_eq_or_pred_of_box_eq hKpos hg hγK hnm hcoords.2.2.symm
    rcases haeq with haeq | haeq <;>
      rcases hbeq with hbeq | hbeq <;>
      rcases hceq with hceq | hceq
    all_goals
      first
      | left; refine ⟨a, b, ha1, hb1, ?_⟩; omega
      | right; left; refine ⟨b, c, hb1, hc1, ?_⟩; omega
      | right; right; refine ⟨a, c, ha1, hc1, ?_⟩; omega
  obtain ⟨i, j, hij, hsame⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases Nat.lt_or_gt_of_ne hij with hijlt | hjilt
  · exact collision_of_pair hijlt hsame
  · exact collision_of_pair hjilt hsame.symm

/--
For a positive real number $\alpha$, define \[ S(\alpha) = \{ \lfloor n\alpha \rfloor : n = 1,2,3,\dots \}. \] Prove that $\{1,2,3,\dots\}$ cannot be expressed as the disjoint union of three sets $S(\alpha), S(\beta)$ and $S(\gamma)$. [As usual, $\lfloor x \rfloor$ is the greatest integer $\leq x$.]
-/
theorem putnam_1995_b6
  (S : ℝ → Set ℕ)
  (hS : S = fun (α : ℝ) => {x : ℕ | ∃ n : ℕ, n ≥ 1 ∧ x = floor (n * α)}) :
  ¬ ∃ α β γ,
    α > 0 ∧ β > 0 ∧ γ > 0 ∧
    (S α) ∩ (S β) = ∅ ∧ (S β) ∩ (S γ) = ∅ ∧ (S α) ∩ (S γ) = ∅ ∧
    Set.Ici 1 = (S α) ∪ (S β) ∪ (S γ) :=
by
  rintro ⟨α, β, γ, hα, hβ, hγ, hαβ, hβγ, hαγ, _hcover⟩
  rcases putnam_1995_b6_three_beatty_floor_collision hα hβ hγ with
    ⟨a, b, ha1, hb1, hab⟩ | ⟨b, c, hb1, hc1, hbc⟩ | ⟨a, c, ha1, hc1, hac⟩
  · have ha_mem : ⌊(a : ℝ) * α⌋₊ ∈ S α := by
      rw [hS]
      exact ⟨a, ha1, rfl⟩
    have hb_mem : ⌊(a : ℝ) * α⌋₊ ∈ S β := by
      rw [hS]
      exact ⟨b, hb1, hab⟩
    have : ⌊(a : ℝ) * α⌋₊ ∈ (∅ : Set ℕ) := by
      simpa [hαβ] using (show ⌊(a : ℝ) * α⌋₊ ∈ (S α) ∩ (S β) from ⟨ha_mem, hb_mem⟩)
    exact this
  · have hb_mem : ⌊(b : ℝ) * β⌋₊ ∈ S β := by
      rw [hS]
      exact ⟨b, hb1, rfl⟩
    have hc_mem : ⌊(b : ℝ) * β⌋₊ ∈ S γ := by
      rw [hS]
      exact ⟨c, hc1, hbc⟩
    have : ⌊(b : ℝ) * β⌋₊ ∈ (∅ : Set ℕ) := by
      simpa [hβγ] using (show ⌊(b : ℝ) * β⌋₊ ∈ (S β) ∩ (S γ) from ⟨hb_mem, hc_mem⟩)
    exact this
  · have ha_mem : ⌊(a : ℝ) * α⌋₊ ∈ S α := by
      rw [hS]
      exact ⟨a, ha1, rfl⟩
    have hc_mem : ⌊(a : ℝ) * α⌋₊ ∈ S γ := by
      rw [hS]
      exact ⟨c, hc1, hac⟩
    have : ⌊(a : ℝ) * α⌋₊ ∈ (∅ : Set ℕ) := by
      simpa [hαγ] using (show ⌊(a : ℝ) * α⌋₊ ∈ (S α) ∩ (S γ) from ⟨ha_mem, hc_mem⟩)
    exact this
