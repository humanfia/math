import Submission.Obl.br3_discrete_high_low.Packing

namespace Submission.Obl.br3_discrete_high_low

open scoped BigOperators

private theorem cubic_shell_identity (A R : ℝ) (n : ℕ) :
    (A * ((2 : ℝ) ^ (n + 1) * R) ^ 2) * (1 / (2 : ℝ) ^ n) ^ 3 =
      4 * A * R ^ 2 * (1 / 2 : ℝ) ^ n := by
  rw [show (1 / 2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n by simp only [one_div_pow], pow_succ]
  have hn : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp
  <;> ring

/-- A quadratic counting bound above a minimum scale controls cubic decay. -/
theorem sum_cubic_decay_le {X : Type*} [Fintype X] (f : X → ℝ)
    {A R : ℝ} (hA : 0 ≤ A) (hR : 0 < R) (hf : ∀ x, R ≤ f x)
    (hcount : ∀ r : ℝ, R ≤ r →
      ((Finset.univ.filter (fun x => f x ≤ r)).card : ℝ) ≤ A * r ^ 2) :
    ∑ x, (R / f x) ^ 3 ≤ 8 * A * R ^ 2 := by
  classical
  have hchoose : ∀ x : X, ∃ n : ℕ,
      (2 : ℝ) ^ n ≤ f x / R ∧ f x / R < (2 : ℝ) ^ (n + 1) := by
    intro x
    exact exists_nat_pow_near ((le_div_iff₀ hR).mpr (by simpa using hf x))
      (by norm_num : (1 : ℝ) < 2)
  choose k hk using hchoose
  let N : Finset ℕ := Finset.univ.image k
  have hsum : ∑ x, (R / f x) ^ 3 =
      ∑ n ∈ N, ∑ x ∈ Finset.univ.filter (fun x => k x = n), (R / f x) ^ 3 := by
    symm
    exact Finset.sum_fiberwise_of_maps_to
      (fun x _ => Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩) _
  have hshell (n : ℕ) :
      ∑ x ∈ Finset.univ.filter (fun x => k x = n), (R / f x) ^ 3 ≤
        4 * A * R ^ 2 * (1 / 2 : ℝ) ^ n := by
    let B : Finset X := Finset.univ.filter (fun x => k x = n)
    have hr : R ≤ (2 : ℝ) ^ (n + 1) * R := by
      exact le_mul_of_one_le_left hR.le (one_le_pow₀ (by norm_num))
    have hBn : (B.card : ℝ) ≤ A * ((2 : ℝ) ^ (n + 1) * R) ^ 2 := by
      have hsub : B ⊆ Finset.univ.filter (fun x => f x ≤ (2 : ℝ) ^ (n + 1) * R) := by
        intro x hx
        have hn := (Finset.mem_filter.mp hx).2
        have hh := (hk x).2
        rw [hn] at hh
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((div_lt_iff₀ hR).mp hh).le⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hcount _ hr)
    have hweight (x : X) (hx : x ∈ B) : (R / f x) ^ 3 ≤ (1 / (2 : ℝ) ^ n) ^ 3 := by
      have hn := (Finset.mem_filter.mp hx).2
      have hh := (hk x).1
      rw [hn] at hh
      have hden : 0 < f x := hR.trans_le (hf x)
      have hw : R / f x ≤ 1 / (2 : ℝ) ^ n := by
        apply (div_le_div_iff₀ hden (by positivity)).mpr
        simpa only [one_mul, mul_one, mul_comm] using (le_div_iff₀ hR).mp hh
      exact pow_le_pow_left₀ (by positivity) hw 3
    calc
      ∑ x ∈ B, (R / f x) ^ 3 ≤ ∑ _x ∈ B, (1 / (2 : ℝ) ^ n) ^ 3 :=
        Finset.sum_le_sum hweight
      _ = (B.card : ℝ) * (1 / (2 : ℝ) ^ n) ^ 3 := by simp
      _ ≤ (A * ((2 : ℝ) ^ (n + 1) * R) ^ 2) * (1 / (2 : ℝ) ^ n) ^ 3 :=
        mul_le_mul_of_nonneg_right hBn (by positivity)
      _ = _ := cubic_shell_identity A R n
  have hgeom : ∑ n ∈ N, (1 / 2 : ℝ) ^ n ≤ 2 := by
    have hh := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).sum_le_tsum N (fun n _ => by positivity)
    simpa only [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1), show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] using hh
  calc
    ∑ x, (R / f x) ^ 3 =
        ∑ n ∈ N, ∑ x ∈ Finset.univ.filter (fun x => k x = n), (R / f x) ^ 3 := hsum
    _ ≤ ∑ n ∈ N, 4 * A * R ^ 2 * (1 / 2 : ℝ) ^ n :=
      Finset.sum_le_sum (fun n _ => hshell n)
    _ = (4 * A * R ^ 2) * ∑ n ∈ N, (1 / 2 : ℝ) ^ n := (Finset.mul_sum _ _ _).symm
    _ ≤ (4 * A * R ^ 2) * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = _ := by ring

/-- The sum of radial cubic tails on a separated planar set is uniformly bounded. -/
theorem separated_cubic_decay_sum {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R)
    (S : Finset Plane) (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ρ ≤ dist x y)
    (z : Plane) :
    ∑ x ∈ S, (R / max R (dist x z)) ^ 3 ≤ 800 * (R / ρ) ^ 2 := by
  classical
  have hR : 0 < R := hρ.trans_le hρR
  have hcount (r : ℝ) (hr : R ≤ r) :
      ((Finset.univ.filter (fun x : S => max R (dist x.val z) ≤ r)).card : ℝ) ≤
        (100 / ρ ^ 2) * r ^ 2 := by
    have hcard : (Finset.univ.filter (fun x : S => max R (dist x.val z) ≤ r)).card ≤
        (S.filter (fun x => dist x z ≤ r)).card := by
      apply Finset.card_le_card_of_injOn Subtype.val
      · intro x hx
        exact Finset.mem_filter.mpr ⟨x.property,
          (le_max_right R (dist x.val z)).trans (Finset.mem_filter.mp hx).2⟩
      · exact fun _ _ _ _ h => Subtype.ext h
    calc
      _ ≤ ((S.filter (fun x => dist x z ≤ r)).card : ℝ) := Nat.cast_le.mpr hcard
      _ ≤ 100 * (r / ρ) ^ 2 := separated_ball_card hρ (hρR.trans hr) S hsep z
      _ = (100 / ρ ^ 2) * r ^ 2 := by ring
  have hh := sum_cubic_decay_le (fun x : S => max R (dist x.val z))
    (A := 100 / ρ ^ 2) (by positivity) hR (fun x => le_max_left _ _) hcount
  have heq : (∑ x : S, (R / max R (dist x.val z)) ^ 3) =
      ∑ x ∈ S, (R / max R (dist x z)) ^ 3 := by
    exact Finset.sum_coe_sort S (fun x : Plane => (R / max R (dist x z)) ^ 3)
  rw [heq] at hh
  convert hh using 1 <;> ring

end Submission.Obl.br3_discrete_high_low
