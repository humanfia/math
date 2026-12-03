-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Menu/ZeroContactArithmetic.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Menu/ZeroContactArithmetic.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
-- Ported (inlined) from this LOT tree: o005, session x0114, branch x0114 at commit a9ada096,
-- file Submission/Obl/br3_ren_wang/ZeroContactArithmetic.lean; only the module/namespace prefix Submission.Obl.br3_ren_wang was renamed to
-- Submission.Obl.br3_ren_wang.Narrow.Menu. Its own provenance notes below are kept as they were.
import Submission.Obl.br3_ren_wang.Narrow.Menu.ZeroContactLaws

/-!
A contact set separated from zero and closed under reflection/subtraction
is an equally spaced finite grid. The proof uses its least positive
contact and ordinary division with remainder, on the original unit clock.
-/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional

/-- The contact laws also close the pencil zero set under admissible sums. -/
theorem ZeroContactLaws.add {h g : ℝ → ℝ} {s d x y : ℝ}
    (laws : ZeroContactLaws h g s d)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hxy : x + y ≤ 1) (hgx : g x = s * x) (hgy : g y = s * y) :
    g (x + y) = s * (x + y) := by
  exact (laws.same (x + y) ⟨by linarith [hx.1, hy.1], hxy⟩).mp
    (laws.translate x hx y hy hxy ((laws.same x hx).mpr hgx) hgy)

/-- All admissible natural multiples of an actual pencil contact are contacts. -/
theorem ZeroContactLaws.nat_mul {h g : ℝ → ℝ} {s d c : ℝ}
    (laws : ZeroContactLaws h g s d) (hgzero : g 0 = 0)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hgc : g c = s * c) :
    ∀ j : ℕ, (j : ℝ) * c ≤ 1 → g ((j : ℝ) * c) = s * ((j : ℝ) * c) := by
  intro j
  induction j with
  | zero => simp only [Nat.cast_zero, zero_mul, hgzero, mul_zero, implies_true]
  | succ j ih =>
    intro hj
    have hja : (j : ℝ) * c ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · exact mul_nonneg (Nat.cast_nonneg j) hc.1
      · have hh : (j : ℝ) ≤ j + 1 := by linarith
        have hm := mul_le_mul_of_nonneg_right hh hc.1
        push_cast at hj
        linarith only [hj, hm]
    have hh := laws.add hja hc (by push_cast at hj; linarith only [hj]) (ih hja.2) hgc
    convert hh using 1 <;> push_cast <;> ring

/-- Every zero is an exact natural multiple of the least positive zero.
The remainder is another zero and so cannot lie strictly between zero
and that least zero. -/
theorem ZeroContactLaws.contact_nat_multiple
    {h g : ℝ → ℝ} {s d c x : ℝ}
    (laws : ZeroContactLaws h g s d) (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (hcpos : 0 < c) (hgc : g c = s * c)
    (hmin : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < t → g t = s * t → c ≤ t)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hgx : g x = s * x) :
    x = (⌊x / c⌋₊ : ℝ) * c := by
  have subnat : ∀ j : ℕ, (j : ℝ) * c ≤ x →
      g (x - (j : ℝ) * c) = s * (x - (j : ℝ) * c) := by
    intro j
    induction j with
    | zero =>
      intro _
      simpa only [Nat.cast_zero, zero_mul, sub_zero] using hgx
    | succ j ih =>
      intro hj
      have hj' : (j : ℝ) * c ≤ x := by push_cast at hj; nlinarith only [hj, hcpos]
      have hr : x - (j : ℝ) * c ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · linarith only [hj']
        · have hh := mul_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j) hc.1
          linarith only [hx.2, hh]
      have hh := laws.sub c hc (x - (j : ℝ) * c) hr
        (by push_cast at hj; nlinarith only [hj]) hgc (ih hj')
      convert hh using 1 <;> push_cast <;> ring
  let j : ℕ := ⌊x / c⌋₊
  have hfloor : (j : ℝ) * c ≤ x :=
    (le_div_iff₀ hcpos).mp (Nat.floor_le (div_nonneg hx.1 hcpos.le))
  have hlt : x - (j : ℝ) * c < c := by
    have hh := (div_lt_iff₀ hcpos).mp (Nat.lt_floor_add_one (x / c))
    change x < ((j : ℝ) + 1) * c at hh
    linarith only [hh]
  have hr : x - (j : ℝ) * c ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · linarith only [hfloor]
    · have hh := mul_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j) hc.1
      linarith only [hx.2, hh]
  have hz : x - (j : ℝ) * c = 0 := by
    by_contra hh
    have hp : 0 < x - (j : ℝ) * c := lt_of_le_of_ne hr.1 (Ne.symm hh)
    have hm := hmin _ hr hp (subnat j hfloor)
    linarith only [hm, hlt]
  change x = (j : ℝ) * c
  linarith only [hz]

/-- A closed contact set with a positive gap above zero is exactly a
finite reciprocal-integer grid. The denominator bound is explicit. -/
theorem ZeroContactLaws.finite_grid
    {h g : ℝ → ℝ} {s d δ : ℝ}
    (laws : ZeroContactLaws h g s d)
    (hgzero : g 0 = 0) (hgcont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hgap : ∀ t : ℝ, 0 < t → t < δ → g t ≠ s * t) :
    ∃ n : ℕ, 0 < n ∧ δ * n ≤ 1 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        g t = s * t ↔ ∃ j : ℕ, j ≤ n ∧ t = (j : ℝ) / n := by
  let S : Set ℝ := {t | t ∈ Set.Icc δ 1 ∧ g t = s * t}
  have hsub : Set.Icc δ (1 : ℝ) ⊆ Set.Icc (0 : ℝ) 1 :=
    fun _ ht => ⟨hδ.le.trans ht.1, ht.2⟩
  have hSclosed : IsClosed S :=
    isClosed_Icc.isClosed_eq (hgcont.mono hsub) (by fun_prop)
  have hSc : IsCompact S := isCompact_Icc.of_isClosed_subset hSclosed (fun _ ht => ht.1)
  have hg1 : g 1 = s * 1 := by
    simpa only [sub_zero] using laws.reflect 0 ⟨le_rfl, zero_le_one⟩ (by simpa using hgzero)
  obtain ⟨c, hcS, hcleast⟩ := hSc.exists_isMinOn
    (show S.Nonempty from ⟨1, ⟨⟨hδ1, le_rfl⟩, hg1⟩⟩) continuousOn_id
  have hc : c ∈ Set.Icc (0 : ℝ) 1 := hsub hcS.1
  have hcpos : 0 < c := hδ.trans_le hcS.1.1
  have hmin (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
      (htpos : 0 < t) (hgt : g t = s * t) : c ≤ t := by
    have hδt : δ ≤ t := by
      by_contra hh
      exact hgap t htpos (lt_of_not_ge hh) hgt
    exact hcleast ⟨⟨hδt, ht.2⟩, hgt⟩
  let n : ℕ := ⌊1 / c⌋₊
  have hnrel : 1 = (n : ℝ) * c :=
    laws.contact_nat_multiple hc hcpos hcS.2 hmin ⟨zero_le_one, le_rfl⟩ hg1
  have hn : 0 < n := by
    by_contra hh
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos hh
    simp only [hn0, Nat.cast_zero, zero_mul] at hnrel
    norm_num at hnrel
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨n, hn, ?_, ?_⟩
  · have hh := mul_le_mul_of_nonneg_left hcS.1.1 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    nlinarith only [hh, hnrel]
  · intro t ht
    constructor
    · intro hgt
      let j : ℕ := ⌊t / c⌋₊
      have htj : t = (j : ℝ) * c := laws.contact_nat_multiple hc hcpos hcS.2 hmin ht hgt
      have hjn : j ≤ n := by
        exact_mod_cast ((mul_le_mul_iff_left₀ hcpos).mp (show
          (j : ℝ) * c ≤ (n : ℝ) * c by nlinarith only [ht.2, htj, hnrel]))
      refine ⟨j, hjn, ?_⟩
      apply (eq_div_iff hnR.ne').mpr
      nlinarith only [htj, hnrel]
    · rintro ⟨j, hjn, rfl⟩
      have hjc : (j : ℝ) * c ≤ 1 := by
        have hh := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjn : (j : ℝ) ≤ n) hc.1
        nlinarith only [hh, hnrel]
      have hg := laws.nat_mul hgzero hc hcS.2 j hjc
      have heq : (j : ℝ) / n = (j : ℝ) * c := by
        apply (div_eq_iff hnR.ne').mpr
        nlinarith only [hnrel]
      rwa [heq]

end Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional
