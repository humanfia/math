/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/LinearWindows.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ForwardMinimum

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection

open Finset

/-- The slope of the chord of a discrete profile. -/
noncomputable def chordSlope (f : ℕ → ℝ) (a b : ℕ) : ℝ :=
  (f b - f a) / ((b : ℝ) - a)

/-- Relative density of selected indices in a half-open window. -/
noncomputable def indexDensity (S : Finset ℕ) (a b : ℕ) : ℝ :=
  ((S ∩ Ico a b).card : ℝ) / ((b : ℝ) - a)

/-- The entire discrete window is close to its own chord. -/
def ChordControlled (f : ℕ → ℝ) (ε : ℝ) (a b : ℕ) : Prop :=
  ∀ j : ℕ, a ≤ j → j ≤ b →
    |f j - f a - chordSlope f a b * ((j : ℝ) - a)| ≤ ε * ((b : ℝ) - a)

/-- Density prevents the slope-energy refinement from abandoning the selected
indices. The slope term pays a definite amount at every nonlinear refinement. -/
noncomputable def windowPotential (f : ℕ → ℝ) (S : Finset ℕ) (w : ℝ)
    (a b : ℕ) : ℝ := indexDensity S a b + w * (chordSlope f a b) ^ 2

private theorem weighted_potential_refinement
    {x y p p₁ p₂ d d₁ d₂ w ε : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hw : 0 < w) (hε : 0 < ε)
    (hp : x * p₁ + y * p₂ = (x + y) * p)
    (hd : x * d₁ + y * d₂ = (x + y) * d)
    (hdev : ε * (x + y) < |x * (p₁ - p)|) :
    d + w * p ^ 2 + w * ε ^ 2 ≤ d₁ + w * p₁ ^ 2 ∨
      d + w * p ^ 2 + w * ε ^ 2 ≤ d₂ + w * p₂ ^ 2 := by
  have hrel : x * (p₁ - p) = -(y * (p₂ - p)) := by linarith only [hp]
  have he₁ : ε < |p₁ - p| := by
    rw [abs_mul, abs_of_pos hx] at hdev
    by_contra hh
    have : x * |p₁ - p| ≤ x * ε := mul_le_mul_of_nonneg_left (le_of_not_gt hh) hx.le
    have hh' : x * ε ≤ ε * (x + y) := by nlinarith only [mul_pos hε hy]
    exact (not_lt_of_ge (this.trans hh')) hdev
  have he₂ : ε < |p₂ - p| := by
    rw [hrel, abs_neg, abs_mul, abs_of_pos hy] at hdev
    by_contra hh
    have : y * |p₂ - p| ≤ y * ε := mul_le_mul_of_nonneg_left (le_of_not_gt hh) hy.le
    have hh' : y * ε ≤ ε * (x + y) := by nlinarith only [mul_pos hε hx]
    exact (not_lt_of_ge (this.trans hh')) hdev
  have hs₁ : ε ^ 2 < (p₁ - p) ^ 2 := by
    have := (sq_lt_sq₀ hε.le (abs_nonneg _)).mpr he₁
    simpa only [sq_abs] using this
  have hs₂ : ε ^ 2 < (p₂ - p) ^ 2 := by
    have := (sq_lt_sq₀ hε.le (abs_nonneg _)).mpr he₂
    simpa only [sq_abs] using this
  have hid : x * (d₁ + w * p₁ ^ 2) + y * (d₂ + w * p₂ ^ 2) -
      (x + y) * (d + w * p ^ 2) =
        w * (x * (p₁ - p) ^ 2 + y * (p₂ - p) ^ 2) := by
    linear_combination hd + (2 * w * p) * hp
  have hgain : (x + y) * (w * ε ^ 2) <
      w * (x * (p₁ - p) ^ 2 + y * (p₂ - p) ^ 2) := by
    have h₁ := mul_lt_mul_of_pos_left hs₁ hx
    have h₂ := mul_lt_mul_of_pos_left hs₂ hy
    convert mul_lt_mul_of_pos_left (add_lt_add h₁ h₂) hw using 1 <;> ring
  by_contra hh
  push Not at hh
  have h₁ := mul_lt_mul_of_pos_left hh.1 hx
  have h₂ := mul_lt_mul_of_pos_left hh.2 hy
  linarith only [hid, hgain, h₁, h₂]

theorem chordSlope_abs_le {f : ℕ → ℝ} {a b : ℕ} {M : ℝ}
    (hab : a < b) (hf : |f b - f a| ≤ M * ((b : ℝ) - a)) :
    |chordSlope f a b| ≤ M := by
  have hlen : 0 < (b : ℝ) - a := sub_pos.mpr (Nat.cast_lt.mpr hab)
  rw [chordSlope, abs_div, abs_of_pos hlen]
  exact (div_le_iff₀ hlen).mpr hf

theorem indexDensity_bounds (S : Finset ℕ) {a b : ℕ} (hab : a < b) :
    0 ≤ indexDensity S a b ∧ indexDensity S a b ≤ 1 := by
  have hlen : 0 < (b : ℝ) - a := sub_pos.mpr (Nat.cast_lt.mpr hab)
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) hlen.le
  · apply (div_le_iff₀ hlen).mpr
    have hcard := (Nat.cast_le (α := ℝ)).mpr (card_le_card (inter_subset_right (s₁ := S) (s₂ := Ico a b)))
    simpa only [Nat.card_Ico, Nat.cast_sub hab.le, one_mul] using hcard

theorem windowPotential_bounds {f : ℕ → ℝ} (S : Finset ℕ) {a b : ℕ}
    {w M : ℝ} (hab : a < b) (hw : 0 ≤ w)
    (hf : |f b - f a| ≤ M * ((b : ℝ) - a)) :
    indexDensity S a b ≤ windowPotential f S w a b ∧
      windowPotential f S w a b ≤ 1 + w * M ^ 2 := by
  have hp := chordSlope_abs_le hab hf
  have hM : 0 ≤ M := (abs_nonneg _).trans hp
  have hs : (chordSlope f a b) ^ 2 ≤ M ^ 2 := by
    have hh := (sq_le_sq₀ (abs_nonneg _) hM).mpr hp
    simpa only [sq_abs] using hh
  dsimp [windowPotential]
  exact ⟨le_add_of_nonneg_right (mul_nonneg hw (sq_nonneg _)),
    add_le_add (indexDensity_bounds S hab).2 (mul_le_mul_of_nonneg_left hs hw)⟩

/-- A nonlinear window has a quantitatively long child on which the
density-plus-energy potential increases. -/
theorem refine_nonlinear_window (f : ℕ → ℝ) (S : Finset ℕ)
    {a b : ℕ} {M w ε : ℝ} (hab : a < b)
    (hM : 0 < M) (hw : 0 < w) (hε : 0 < ε)
    (hf : ∀ i j : ℕ, a ≤ i → i ≤ j → j ≤ b →
      |f j - f i| ≤ M * ((j : ℝ) - i))
    (hbad : ¬ ChordControlled f ε a b) :
    ∃ a' b' : ℕ, a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧
      (ε / (2 * M)) * ((b : ℝ) - a) ≤ (b' : ℝ) - a' ∧
      windowPotential f S w a b + w * ε ^ 2 ≤ windowPotential f S w a' b' := by
  classical
  unfold ChordControlled at hbad
  push Not at hbad
  obtain ⟨j, haj, hjb, hdev⟩ := hbad
  have hL : 0 < (b : ℝ) - a := sub_pos.mpr (Nat.cast_lt.mpr hab)
  have hp := chordSlope_abs_le hab (hf a b le_rfl hab.le le_rfl)
  have hpend : chordSlope f a b * ((b : ℝ) - a) = f b - f a := by
    dsimp [chordSlope]
    field_simp
  have haj' : a < j := by
    by_contra hh
    have hj : j = a := by omega
    subst j
    simp only [sub_self, mul_zero, abs_zero] at hdev
    exact (not_lt_of_ge (mul_nonneg hε.le hL.le)) hdev
  have hjb' : j < b := by
    by_contra hh
    have hj : j = b := by omega
    subst j
    rw [hpend, sub_self, abs_zero] at hdev
    exact (not_lt_of_ge (mul_nonneg hε.le hL.le)) hdev
  have hx : 0 < (j : ℝ) - a := sub_pos.mpr (Nat.cast_lt.mpr haj')
  have hy : 0 < (b : ℝ) - j := sub_pos.mpr (Nat.cast_lt.mpr hjb')
  have hleft : |f j - f a - chordSlope f a b * ((j : ℝ) - a)| ≤
      2 * M * ((j : ℝ) - a) := by
    calc
      _ ≤ |f j - f a| + |chordSlope f a b * ((j : ℝ) - a)| := abs_sub _ _
      _ ≤ M * ((j : ℝ) - a) + M * ((j : ℝ) - a) := by
        apply add_le_add (hf a j le_rfl haj hjb)
        rw [abs_mul, abs_of_pos hx]
        exact mul_le_mul_of_nonneg_right hp hx.le
      _ = _ := by ring
  have hright : |f j - f a - chordSlope f a b * ((j : ℝ) - a)| ≤
      2 * M * ((b : ℝ) - j) := by
    have heq : f j - f a - chordSlope f a b * ((j : ℝ) - a) =
        -(f b - f j - chordSlope f a b * ((b : ℝ) - j)) := by
      linear_combination -hpend
    rw [heq, abs_neg]
    calc
      _ ≤ |f b - f j| + |chordSlope f a b * ((b : ℝ) - j)| := abs_sub _ _
      _ ≤ M * ((b : ℝ) - j) + M * ((b : ℝ) - j) := by
        apply add_le_add (hf j b haj hjb le_rfl)
        rw [abs_mul, abs_of_pos hy]
        exact mul_le_mul_of_nonneg_right hp hy.le
      _ = _ := by ring
  have hlenleft : (ε / (2 * M)) * ((b : ℝ) - a) ≤ (j : ℝ) - a := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity : 0 < 2 * M)).mpr (by nlinarith only [hdev.le.trans hleft])
  have hlenright : (ε / (2 * M)) * ((b : ℝ) - a) ≤ (b : ℝ) - j := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity : 0 < 2 * M)).mpr (by nlinarith only [hdev.le.trans hright])
  have hcount : (S ∩ Ico a j).card + (S ∩ Ico j b).card = (S ∩ Ico a b).card := by
    have hd : Disjoint (S ∩ Ico a j) (S ∩ Ico j b) := by
      apply disjoint_left.mpr
      intro k hk hk'
      simp only [mem_inter, mem_Ico] at hk hk'
      omega
    rw [← card_union_of_disjoint hd, ← inter_union_distrib_left, Ico_union_Ico_eq_Ico haj hjb]
  have hsleft : ((j : ℝ) - a) * chordSlope f a j = f j - f a := by
    dsimp [chordSlope]
    field_simp
  have hsright : ((b : ℝ) - j) * chordSlope f j b = f b - f j := by
    dsimp [chordSlope]
    field_simp
  have hdleft : ((j : ℝ) - a) * indexDensity S a j = ((S ∩ Ico a j).card : ℝ) := by
    dsimp [indexDensity]
    field_simp
  have hdright : ((b : ℝ) - j) * indexDensity S j b = ((S ∩ Ico j b).card : ℝ) := by
    dsimp [indexDensity]
    field_simp
  have hdwhole : ((b : ℝ) - a) * indexDensity S a b = ((S ∩ Ico a b).card : ℝ) := by
    dsimp [indexDensity]
    field_simp
  have hcounts : ((S ∩ Ico a j).card : ℝ) + (S ∩ Ico j b).card = (S ∩ Ico a b).card := by
    exact_mod_cast hcount
  have hg := weighted_potential_refinement hx hy hw hε
    (p := chordSlope f a b) (p₁ := chordSlope f a j) (p₂ := chordSlope f j b)
    (d := indexDensity S a b) (d₁ := indexDensity S a j) (d₂ := indexDensity S j b)
    (by linear_combination hsleft + hsright - hpend)
    (by linear_combination hdleft + hdright - hdwhole + hcounts)
    (by
      have he : ((j : ℝ) - a) * (chordSlope f a j - chordSlope f a b) =
          f j - f a - chordSlope f a b * ((j : ℝ) - a) := by linear_combination hsleft
      rw [he]
      convert hdev using 1 <;> ring)
  rcases hg with hg | hg
  · exact ⟨a, j, le_rfl, haj', hjb, hlenleft, hg⟩
  · exact ⟨j, b, haj, hjb', le_rfl, hlenright, hg⟩

private theorem linear_window_or_potential_increment
    (f : ℕ → ℝ) (S : Finset ℕ) {a b : ℕ} {M w ε : ℝ}
    (hab : a < b) (hM : 0 < M) (hw : 0 < w) (hε : 0 < ε)
    (hεM : ε ≤ 2 * M)
    (hf : ∀ i j : ℕ, a ≤ i → i ≤ j → j ≤ b →
      |f j - f i| ≤ M * ((j : ℝ) - i)) (r : ℕ) :
    ∃ i j : ℕ, a ≤ i ∧ i < j ∧ j ≤ b ∧
      (ε / (2 * M)) ^ r * ((b : ℝ) - a) ≤ (j : ℝ) - i ∧
      windowPotential f S w a b ≤ windowPotential f S w i j ∧
      (ChordControlled f ε i j ∨
        windowPotential f S w a b + r * (w * ε ^ 2) ≤ windowPotential f S w i j) := by
  have hβ : 0 < ε / (2 * M) := div_pos hε (by positivity)
  have hβ1 : ε / (2 * M) ≤ 1 := (div_le_one (by positivity : 0 < 2 * M)).mpr hεM
  induction r with
  | zero =>
    refine ⟨a, b, le_rfl, hab, le_rfl, ?_, le_rfl, Or.inr ?_⟩ <;> simp
  | succ r ih =>
    obtain ⟨i, j, hai, hij, hjb, hlen, hpot, hresult⟩ := ih
    have hshorten : (ε / (2 * M)) ^ (r + 1) * ((b : ℝ) - a) ≤ (j : ℝ) - i := by
      calc
        _ ≤ (ε / (2 * M)) ^ r * ((b : ℝ) - a) := by
          apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (Nat.cast_le.mpr hab.le))
          rw [pow_succ]
          exact mul_le_of_le_one_right (pow_nonneg hβ.le _) hβ1
        _ ≤ _ := hlen
    by_cases hgood : ChordControlled f ε i j
    · exact ⟨i, j, hai, hij, hjb, hshorten, hpot, Or.inl hgood⟩
    · obtain ⟨i', j', hii, hij', hjj, hlen', hpot'⟩ :=
        refine_nonlinear_window f S hij hM hw hε
          (fun u v hiu huv hvj => hf u v (hai.trans hiu) huv (hvj.trans hjb)) hgood
      have hhigh := hresult.resolve_left hgood
      refine ⟨i', j', hai.trans hii, hij', hjj.trans hjb, ?_, ?_, Or.inr ?_⟩
      · calc
          _ = (ε / (2 * M)) * ((ε / (2 * M)) ^ r * ((b : ℝ) - a)) := by
            rw [pow_succ]
            ring
          _ ≤ (ε / (2 * M)) * ((j : ℝ) - i) := mul_le_mul_of_nonneg_left hlen hβ.le
          _ ≤ _ := hlen'
      · exact hpot.trans ((le_add_of_nonneg_right (by positivity)).trans hpot')
      · push_cast
        linarith only [hhigh, hpot']

/-- For a uniformly Lipschitz finite profile, a positive density of selected
indices survives in a nearly linear window of a fixed relative length.
The relative length is chosen before the profile or its total depth. -/
theorem exists_dense_linear_window {M ε ζ : ℝ}
    (hM : 0 < M) (hε : 0 < ε) (hεM : ε ≤ 2 * M) (hζ : 0 < ζ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ (n : ℕ), 0 < n → ∀ (f : ℕ → ℝ) (S : Finset ℕ),
        (∀ i j : ℕ, i ≤ j → j ≤ n → |f j - f i| ≤ M * ((j : ℝ) - i)) →
        ζ * n ≤ ((S ∩ range n).card : ℝ) →
        ∃ a b : ℕ, a < b ∧ b ≤ n ∧ δ * n ≤ (b : ℝ) - a ∧
          ζ / 2 ≤ indexDensity S a b ∧ ChordControlled f ε a b := by
  let w : ℝ := ζ / (2 * M ^ 2)
  have hw : 0 < w := div_pos hζ (by positivity)
  have hweq : w * M ^ 2 = ζ / 2 := by dsimp [w]; field_simp
  have hinc : 0 < w * ε ^ 2 := by positivity
  obtain ⟨r, hr⟩ := exists_nat_gt ((1 + w * M ^ 2) / (w * ε ^ 2))
  have hrbound : 1 + w * M ^ 2 < (r : ℝ) * (w * ε ^ 2) :=
    (div_lt_iff₀ hinc).mp hr
  refine ⟨(ε / (2 * M)) ^ r, by positivity,
    pow_le_one₀ (by positivity) ((div_le_one (by positivity : 0 < 2 * M)).mpr hεM), ?_⟩
  intro n hn f S hf hmass
  have hroot : ζ ≤ indexDensity S 0 n := by
    dsimp [indexDensity]
    rw [Nat.cast_zero, sub_zero, Nat.Ico_zero_eq_range]
    exact (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr hmass
  obtain ⟨a, b, _, hab, hbn, hlen, hpot, hresult⟩ :=
    linear_window_or_potential_increment f S hn hM hw hε hεM
      (fun i j _ hij hjn => hf i j hij hjn) r
  have hrootpos : 0 ≤ windowPotential f S w 0 n :=
    (indexDensity_bounds S hn).1.trans (windowPotential_bounds S hn hw.le (hf 0 n (Nat.zero_le _) le_rfl)).1
  have hupper := (windowPotential_bounds S hab hw.le (hf a b hab.le hbn)).2
  have hgood : ChordControlled f ε a b := by
    rcases hresult with hh | hh
    · exact hh
    · exfalso
      linarith only [hrootpos, hrbound, hupper, hh]
  have henergy : w * (chordSlope f a b) ^ 2 ≤ ζ / 2 := by
    have hp := chordSlope_abs_le hab (hf a b hab.le hbn)
    have hs : (chordSlope f a b) ^ 2 ≤ M ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hM.le).mpr hp
    exact (mul_le_mul_of_nonneg_left hs hw.le).trans_eq hweq
  have hdense : ζ / 2 ≤ indexDensity S a b := by
    have hroot' := hroot.trans (windowPotential_bounds S hn hw.le (hf 0 n (Nat.zero_le _) le_rfl)).1
    dsimp [windowPotential] at hpot hroot'
    linarith only [hpot, hroot', henergy]
  refine ⟨a, b, hab, hbn, ?_, hdense, hgood⟩
  simpa only [Nat.cast_zero, sub_zero] using hlen

/-- Restricting a controlled chord costs only the ratio of the two lengths. -/
theorem ChordControlled.restrict {f : ℕ → ℝ} {ε ε' : ℝ} {a b u v : ℕ}
    (h : ChordControlled f ε a b) (hau : a ≤ u) (huv : u < v) (hvb : v ≤ b)
    (hbudget : 4 * ε * ((b : ℝ) - a) ≤ ε' * ((v : ℝ) - u)) :
    ChordControlled f ε' u v := by
  have hlen : 0 < (v : ℝ) - u := sub_pos.mpr (Nat.cast_lt.mpr huv)
  let p := chordSlope f a b
  let q := chordSlope f u v
  let e : ℕ → ℝ := fun j => f j - f a - p * ((j : ℝ) - a)
  have he (j : ℕ) (haj : a ≤ j) (hjb : j ≤ b) :
      |e j| ≤ ε * ((b : ℝ) - a) := h j haj hjb
  have hqe : (q - p) * ((v : ℝ) - u) = e v - e u := by
    have hq : q * ((v : ℝ) - u) = f v - f u := by dsimp [q, chordSlope]; field_simp
    dsimp [e]
    linear_combination hq
  have hq : |q - p| * ((v : ℝ) - u) ≤ 2 * ε * ((b : ℝ) - a) := by
    calc
      _ = |(q - p) * ((v : ℝ) - u)| := by rw [abs_mul, abs_of_pos hlen]
      _ = |e v - e u| := congrArg abs hqe
      _ ≤ |e v| + |e u| := abs_sub _ _
      _ ≤ 2 * ε * ((b : ℝ) - a) := by
        linarith only [he v (hau.trans huv.le) hvb, he u hau (huv.le.trans hvb)]
  intro j huj hjv
  have hju : 0 ≤ (j : ℝ) - u := sub_nonneg.mpr (Nat.cast_le.mpr huj)
  have hjv' : (j : ℝ) - u ≤ (v : ℝ) - u := sub_le_sub_right (Nat.cast_le.mpr hjv) _
  have hqj : |(q - p) * ((j : ℝ) - u)| ≤ 2 * ε * ((b : ℝ) - a) := by
    rw [abs_mul, abs_of_nonneg hju]
    exact (mul_le_mul_of_nonneg_left hjv' (abs_nonneg _)).trans hq
  have heq : f j - f u - q * ((j : ℝ) - u) =
      (e j - e u) - (q - p) * ((j : ℝ) - u) := by dsimp [e]; ring
  change |f j - f u - q * ((j : ℝ) - u)| ≤ _
  rw [heq]
  have htri := (abs_sub (e j - e u) ((q - p) * ((j : ℝ) - u))).trans
    (add_le_add (abs_sub (e j) (e u)) le_rfl)
  linarith only [htri, hqj, he j (hau.trans huj) (hjv.trans hvb),
    he u hau (huv.le.trans hvb), hbudget]

/-- A dense set has endpoints far apart. The additive one is the sole
discrete endpoint loss. -/
theorem selected_endpoints_span {S : Finset ℕ} (hS : S.Nonempty) :
    (S.card : ℝ) ≤ (S.max' hS : ℝ) - S.min' hS + 1 := by
  have hsub : S ⊆ Icc (S.min' hS) (S.max' hS) := by
    intro j hj
    exact mem_Icc.mpr ⟨S.min'_le j hj, S.le_max' j hj⟩
  have hminmax : S.min' hS ≤ S.max' hS := S.min'_le _ (S.max'_mem hS)
  have hcard := (Nat.cast_le (α := ℝ)).mpr (card_le_card hsub)
  simp only [Nat.card_Icc, Nat.cast_sub (by omega : S.min' hS ≤ S.max' hS + 1),
    Nat.cast_add, Nat.cast_one] at hcard
  linarith only [hcard]

/-- A nearly linear macroscopic window can be selected with both endpoints
in any prescribed positive-density set of indices. -/
theorem exists_selected_linear_window {M ε ζ : ℝ}
    (hM : 0 < M) (hε : 0 < ε) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ n₀ : ℕ,
      ∀ n : ℕ, n₀ ≤ n → 0 < n → ∀ (f : ℕ → ℝ) (S : Finset ℕ),
        (∀ i j : ℕ, i ≤ j → j ≤ n → |f j - f i| ≤ M * ((j : ℝ) - i)) →
        ζ * n ≤ ((S ∩ range n).card : ℝ) →
        ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a < b ∧ b ≤ n ∧
          δ * n ≤ (b : ℝ) - a ∧ ChordControlled f ε a b := by
  let ε₀ : ℝ := min M (ε * ζ / 16)
  have hε₀ : 0 < ε₀ := lt_min hM (by positivity)
  have hε₀M : ε₀ ≤ 2 * M := (min_le_left _ _).trans (by linarith)
  have hε₀bound : 4 * ε₀ ≤ ε * (ζ / 4) := by
    have := min_le_right M (ε * ζ / 16)
    dsimp [ε₀]
    linarith only [this]
  obtain ⟨δ₀, hδ₀, hδ₀1, hselect⟩ := exists_dense_linear_window hM hε₀ hε₀M hζ
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (4 / (ζ * δ₀))
  refine ⟨ζ / 4 * δ₀, by positivity, ?_, n₀, ?_⟩
  · have : ζ / 4 ≤ 1 := by linarith
    exact (mul_le_mul_of_nonneg_left hδ₀1 (by positivity)).trans (by simpa using this)
  intro n hnn hn f S hf hmass
  have hnlarge : 4 ≤ ζ * (δ₀ * n) := by
    have hnn' : (n₀ : ℝ) ≤ n := Nat.cast_le.mpr hnn
    have hh := (div_lt_iff₀ (mul_pos hζ hδ₀)).mp (hn₀.trans_le hnn')
    nlinarith only [hh]
  obtain ⟨a, b, hab, hbn, hlength, hdense, hlinear⟩ := hselect n hn f S hf hmass
  have hL : 0 < (b : ℝ) - a := sub_pos.mpr (Nat.cast_lt.mpr hab)
  let V := S ∩ Ico a b
  have hVcard : ζ / 2 * ((b : ℝ) - a) ≤ (V.card : ℝ) :=
    (le_div_iff₀ hL).mp hdense
  have hVtwo : 2 ≤ V.card := by
    have : (2 : ℝ) ≤ V.card := by nlinarith only [hnlarge, hlength, hVcard, hζ]
    exact_mod_cast this
  have hV : V.Nonempty := card_pos.mp (by omega)
  let u := V.min' hV
  let v := V.max' hV
  have huV : u ∈ V := V.min'_mem hV
  have hvV : v ∈ V := V.max'_mem hV
  obtain ⟨huS, hau, hub⟩ := mem_inter.mp huV |>.imp_right mem_Ico.mp
  obtain ⟨hvS, hav, hvb⟩ := mem_inter.mp hvV |>.imp_right mem_Ico.mp
  have hspan : ζ / 4 * ((b : ℝ) - a) ≤ (v : ℝ) - u := by
    have hcard := selected_endpoints_span hV
    change (V.card : ℝ) ≤ (v : ℝ) - u + 1 at hcard
    nlinarith only [hcard, hVcard, hnlarge, hlength, hζ]
  have huv : u < v := by
    have hpos : 0 < (v : ℝ) - u := (mul_pos (by positivity : 0 < ζ / 4) hL).trans_le hspan
    exact Nat.cast_lt.mp (sub_pos.mp hpos)
  refine ⟨u, v, huS, hvS, huv, hvb.le.trans hbn, ?_, ?_⟩
  · calc
      _ = ζ / 4 * (δ₀ * n) := by ring
      _ ≤ ζ / 4 * ((b : ℝ) - a) := mul_le_mul_of_nonneg_left hlength (by positivity)
      _ ≤ _ := hspan
  · apply hlinear.restrict hau huv hvb.le
    calc
      _ ≤ (ε * (ζ / 4)) * ((b : ℝ) - a) := mul_le_mul_of_nonneg_right hε₀bound hL.le
      _ = ε * (ζ / 4 * ((b : ℝ) - a)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hspan hε.le

/-- An interior slope margin selects a long controlled window whose endpoints
are forward minima. Every later chord from its right endpoint retains the
lower slope `c`. All selection constants precede the total depth. -/
theorem exists_forward_minimum_linear_window {M c Δ ε : ℝ}
    (hM : 0 < M) (hcM : c < M) (hΔ : 0 < Δ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ n₀ : ℕ,
      ∀ n : ℕ, n₀ ≤ n → 0 < n → ∀ (f : ℕ → ℝ) (E : ℝ),
        (∀ i j : ℕ, i ≤ j → j ≤ n → |f j - f i| ≤ M * ((j : ℝ) - i)) →
        (c + Δ) * n - E ≤ f n - f 0 → E ≤ Δ * n / 2 →
        ∃ a b : ℕ, a < b ∧ b ≤ n ∧ δ * n ≤ (b : ℝ) - a ∧
          c ≤ chordSlope f a b ∧ chordSlope f a b ≤ M ∧
          ChordControlled f ε a b ∧
          (∀ j : ℕ, a ≤ j → j ≤ n → c * ((j : ℝ) - a) ≤ f j - f a) ∧
          (∀ j : ℕ, b ≤ j → j ≤ n → c * ((j : ℝ) - b) ≤ f j - f b) := by
  classical
  let ζ : ℝ := min (Δ / (2 * (M - c))) 1
  have hgap : 0 < M - c := sub_pos.mpr hcM
  have hζ : 0 < ζ := lt_min (div_pos hΔ (by positivity)) zero_lt_one
  have hζ1 : ζ ≤ 1 := min_le_right _ _
  have hζgap : ζ * (M - c) ≤ Δ / 2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * (M - c))).mp
      (min_le_left (Δ / (2 * (M - c))) 1)
    dsimp [ζ]
    nlinarith only [hh]
  obtain ⟨δ, hδ, hδ1, n₀, hselect⟩ := exists_selected_linear_window hM hε hζ hζ1
  refine ⟨δ, hδ, hδ1, n₀, ?_⟩
  intro n hnn hn f E hf htotal hE
  let S := forwardMinimumIndices (fun j => f j - c * j) n
  have hstep (j : ℕ) (hj : j < n) : f (j + 1) - f j ≤ M := by
    have hh := (le_abs_self (f (j + 1) - f j)).trans (hf j (j + 1) (by omega) (by omega))
    simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, mul_one] using hh
  have hmin := profile_forward_minima f n c M Δ E hstep htotal
  have hmass : ζ * n ≤ ((S ∩ range n).card : ℝ) := by
    have hsub : S ⊆ range n := by
      intro j hj
      exact (mem_filter.mp hj).1
    rw [inter_eq_left.mpr hsub]
    have hh : Δ * n / 2 ≤ (M - c) * S.card := by
      have hcount := hmin.1
      change Δ * n - E ≤ (M - c) * S.card at hcount
      linarith only [hcount, hE]
    have hz := mul_le_mul_of_nonneg_right hζgap (Nat.cast_nonneg (α := ℝ) n)
    apply (mul_le_mul_iff_left₀ hgap).mp
    nlinarith only [hh, hz]
  obtain ⟨a, b, ha, hb, hab, hbn, hlength, hlinear⟩ := hselect n hnn hn f S hf hmass
  have hafuture := (hmin.2 a ha).2
  have hbfuture := (hmin.2 b hb).2
  have hlower : c ≤ chordSlope f a b := by
    apply (le_div_iff₀ (sub_pos.mpr (Nat.cast_lt.mpr hab))).mpr
    have hh := hafuture b hab.le hbn
    rwa [Nat.cast_sub hab.le] at hh
  refine ⟨a, b, hab, hbn, hlength, hlower,
    (le_abs_self _).trans (chordSlope_abs_le hab (hf a b hab.le hbn)),
    hlinear, ?_, ?_⟩
  · intro j haj hjn
    simpa only [Nat.cast_sub haj] using hafuture j haj hjn
  · intro j hbj hjn
    simpa only [Nat.cast_sub hbj] using hbfuture j hbj hjn

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection
