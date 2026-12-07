-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Menu/RootFlatWindow.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Menu/RootFlatWindow.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
-- Ported (inlined) from this LOT tree: o005, session x0114, branch x0114 at commit a9ada096,
-- file Submission/Obl/br3_ren_wang/RootFlatWindow.lean; only the module/namespace prefix Submission.Obl.br3_ren_wang was renamed to
-- Submission.Obl.br3_ren_wang.Narrow.Menu. Its own provenance notes below are kept as they were.
import Submission.Obl.br3_ren_wang.Narrow.Menu.AmplifiedScalarGain
import Submission.Obl.br3_ren_wang.Narrow.Menu.StrictComponentReduction
import Submission.Obl.br3_ren_wang.Narrow.Menu.SmallAngularBudgetSelection

/-!
The root-flat case admits a whole approximately linear point window.
A fixed finite grid is chosen before its arbitrarily short pencil clock;
otherwise a grid amplification pays the small fine-pencil deficit.
-/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional

open Submission.Obl.br3_ren_wang.Narrow.Menu.AngularBudgetSelection
open Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileGridAmplification

/-- Absence of a genuine scalar gain in the root-flat case produces
arbitrarily short point windows uniformly close to the baseline chord.
The bound holds on every prefix in the selected window. -/
theorem exists_root_flat_window_of_no_gain
    {h g : ℝ → ℝ} {s d γ K ε R : ℝ}
    (hs : 0 < s) (hγ : 0 < γ) (hsd : s ≤ d) (hds : d + s ≤ 2)
    (hK : 0 ≤ K) (hε : 0 < ε) (hR : 0 < R)
    (profiles : ExactProfilePair h g s d K)
    (hstrict : ∀ t ∈ Set.Ioo (0 : ℝ) 1, s * t < g t)
    (hflat : sSup (rootSlopes g) = s)
    (hno : ¬ ScalarProfileGain h g s d γ) :
    ∃ L : ℝ, 0 < L ∧ L < 1 ∧ L < R ∧
      ∀ t ∈ Set.Icc (0 : ℝ) L, h t - d * t ∈ Set.Icc 0 (ε * L) := by
  let ζ := γ / 8
  let C := 4 * (K + ζ) / ζ
  have hζ : 0 < ζ := by dsimp only [ζ]; positivity
  have hC : 1 ≤ C := by
    dsimp only [C]
    apply (le_div_iff₀ hζ).mpr
    linarith only [hK, hζ]
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  obtain ⟨M, hMbound⟩ := exists_nat_gt (max 1 (2 * K / ε))
  have hMone : (1 : ℝ) < M := (le_max_left _ _).trans_lt hMbound
  have hMpos : (0 : ℝ) < M := by linarith only [hMone]
  have hM : 0 < M := Nat.cast_pos.mp hMpos
  have hKM : K ≤ ε * M / 2 := by
    have hh := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hMbound)
    linarith only [hh]
  let ν := ε / (8 * C ^ (M + 1))
  have hν : 0 < ν := by dsimp only [ν]; positivity
  let R₀ : ℝ := min (1 / (2 * (M : ℝ))) (R / M)
  have hR₀ : 0 < R₀ := lt_min (by positivity) (div_pos hR hMpos)
  have hupper : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≤ t := by
    intro t ht
    have hh := profiles.pencil_inc 0 ⟨le_rfl, zero_le_one⟩ t ht ht.1
    simpa only [profiles.pencil_zero, sub_zero] using hh
  obtain ⟨c, α, β, hc, hc1, hcR, hsα, _hα1, hαA, _hβlow, hβ, hβs,
      hcoarse, hfine, hbudget⟩ :=
    exists_small_nearly_conserved_split hs hν profiles.pencil_zero profiles.pencil_cont
      profiles.pencil_base hupper hR₀ hstrict
  have hαs : α = s := le_antisymm (by simpa only [hflat] using hαA) hsα
  subst α
  let L := (M : ℝ) * c
  have hL : 0 < L := mul_pos hMpos hc
  have hLhalf : L < 1 / 2 := by
    have hh := (lt_div_iff₀ (show (0 : ℝ) < 2 * M by positivity)).mp
      (hcR.trans_le (min_le_left _ _))
    dsimp only [L]
    nlinarith only [hh]
  have hL1 : L < 1 := by linarith only [hLhalf]
  have hLR : L < R := by
    have hh := (lt_div_iff₀ hMpos).mp (hcR.trans_le (min_le_right _ _))
    simpa only [L, mul_comm c] using hh
  refine ⟨L, hL, hL1, hLR, ?_⟩
  have hflatwindow : ∀ t ∈ Set.Icc (0 : ℝ) L, h t - d * t ≤ ε * L := by
    by_contra! hbad
    obtain ⟨x, hx, hexcess⟩ := hbad
    let E := fun t : ℝ => h t - d * t
    let i : ℕ := ⌊x / c⌋₊
    have hiM : i ≤ M := Nat.floor_le_of_le ((div_le_iff₀ hc).mpr (by
      change x ≤ (M : ℝ) * c
      exact hx.2))
    have hfloor : (i : ℝ) * c ≤ x :=
      (le_div_iff₀ hc).mp (Nat.floor_le (div_nonneg hx.1 hc.le))
    have hnear : x - (i : ℝ) * c ≤ c := by
      have hh := (div_lt_iff₀ hc).mp (Nat.lt_floor_add_one (x / c))
      change x < ((i : ℝ) + 1) * c at hh
      linarith only [hh]
    have hix : (i : ℝ) * c ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg (Nat.cast_nonneg _) hc.le, hfloor.trans (hx.2.trans hL1.le)⟩
    have hx1 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hL1.le⟩
    have hgrid : ε * L / 2 ≤ E ((i : ℝ) * c) := by
      have hh := (le_abs_self (E x - E ((i : ℝ) * c))).trans
        (profiles.point_lip x hx1 _ hix)
      rw [abs_of_nonneg (sub_nonneg.mpr hfloor)] at hh
      have hm := mul_le_mul_of_nonneg_left hnear hK
      have hkc : K * c ≤ ε * L / 2 := by
        have ht := mul_le_mul_of_nonneg_right hKM hc.le
        dsimp only [L]
        nlinarith only [ht]
      change ε * L < E x at hexcess
      linarith only [hh, hm, hkc, hexcess]
    have hEzero : E 0 = 0 := by simp only [E, profiles.point_zero, mul_zero, sub_self]
    obtain ⟨j, hjM, hjamp⟩ := exists_amplifying_step (fun j : ℕ => E ((j : ℝ) * c))
      hM hC (show 0 < ε * L / 2 by positivity) (by simpa using hEzero)
      ⟨i, hiM, hgrid⟩
    let a := (j : ℝ) * c
    let θ := ε * c / (4 * C ^ M)
    have hθ : 0 < θ := by dsimp only [θ]; positivity
    have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hc.le
    have hacL : a + c ≤ L := by
      have hj := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.succ_le_iff.mpr hjM) : (j + 1 : ℕ) ≤ (M : ℝ)) hc.le
      dsimp only [a, L]
      push_cast at hj
      nlinarith only [hj]
    have hamp : C * E a + θ ≤ E (a + c) := by
      have heq : (ε * L / 2) / (2 * (M : ℝ) * C ^ M) = θ := by
        dsimp only [L, θ]
        field_simp
        <;> ring
      rw [heq] at hjamp
      have heqj : ((j + 1 : ℕ) : ℝ) * c = a + c := by dsimp only [a]; push_cast; ring
      rw [heqj] at hjamp
      change θ ≤ E (a + c) - C * E a at hjamp
      linarith only [hjamp]
    have hbudget' : (s - β) * (1 - a - c) ≤
        ζ * θ / (4 * (K + ζ)) := by
      have hb : (s - β) * (1 - c) ≤ ν * c := by
        have hh := hbudget.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hν.le)
        nlinarith only [hh]
      have hba : (s - β) * (1 - a - c) ≤ (s - β) * (1 - c) :=
        mul_le_mul_of_nonneg_left (by linarith only [ha]) (sub_nonneg.mpr hβs)
      have heq : ζ * θ / (4 * (K + ζ)) = 2 * ν * c := by
        dsimp only [C, θ, ν]
        rw [pow_succ]
        field_simp
        <;> ring
      rw [heq]
      have hνc : 0 ≤ ν * c := mul_nonneg hν.le hc.le
      linarith only [hba, hb, hνc]
    exact hno (scalarGain_of_amplification_with_fine_deficit hs hγ hsd hds hK hθ ha hc.le
      (hacL.trans_lt hL1) hβ hβs profiles.point_zero profiles.point_base profiles.point_lip
      hcoarse (fun t ht => hfine t ⟨ht.1, by linarith only [ht.2, ha]⟩) hamp hbudget')
  intro t ht
  exact ⟨sub_nonneg.mpr (profiles.point_base t ⟨ht.1, ht.2.trans hL1.le⟩), hflatwindow t ht⟩

end Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional
