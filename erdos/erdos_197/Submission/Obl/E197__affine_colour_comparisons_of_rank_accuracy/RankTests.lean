import Submission.Lib.WideBandAnchorPaths

open Filter Set
open Submission.Lib.RankedDilation Submission.Lib.WideBandCells
open Submission.Lib.WideBandAnchorPaths

namespace Submission.Obl.E197__affine_colour_comparisons_of_rank_accuracy

/-- A cover only needs to hold inside the window where the fractions are taken. -/
theorem fraction_le_add_of_cover {lo hi : ℤ} (hle : lo ≤ hi) {A B C : Set ℤ}
    (hc : ∀ i ∈ Finset.Ico lo hi, i ∈ A → i ∈ B ∨ i ∈ C) :
    fraction lo hi A ≤ fraction lo hi B + fraction lo hi C := by
  classical
  let J := Finset.Ico lo hi
  have hsub : J.filter (· ∈ A) ⊆ J.filter (· ∈ B) ∪ J.filter (· ∈ C) := by
    intro i hi
    obtain ⟨hJ, hA⟩ := Finset.mem_filter.mp hi
    rcases hc i hJ hA with hB | hC
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hJ, hB⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hJ, hC⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  unfold fraction
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by exact_mod_cast sub_nonneg.mpr hle)
  unfold intervalCount
  exact_mod_cast hcard

private theorem mem_colour_range {e : Bool → ℕ → ℕ} (he : AvoidingPartition e)
    {n : ℤ} (hn : 0 < n) : n.toNat ∈ range (e (colour e n)) := by
  classical
  by_cases h : n.toNat ∈ range (e true)
  · simp [colour, h]
  · have hm : n.toNat ∈ range (e false) ∪ range (e true) := by
      rw [he.1.2.2]
      change 0 < n.toNat
      omega
    simpa [colour, h] using hm.resolve_right h

private theorem rankAt_mono (row : ℕ → ℕ) {scale : ℝ} (hs : 0 < scale) :
    Monotone (rankAt row scale) := by
  intro a b hab
  apply div_le_div_of_nonneg_right _ hs.le
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
    (fun i _ _ ↦ (Real.exp_pos _).le)

/-- Beyond the finite enumeration prefix through the anchor, ordered ranks at a
monochromatic reflection would give a forbidden progression of indices. -/
theorem anchor_rank_obstruction {e : Bool → ℕ → ℕ} (he : AvoidingPartition e)
    {f : ℤ} {c : Bool} (hf : 0 < f) (hfc : colour e f = c) :
    ∃ B : ℤ, ∀ x y : ℤ, B ≤ x → f + y = x + x →
      colour e x = c → colour e y = c → ∀ scale : ℝ, 0 < scale →
      ¬ rankAt (e c) scale (Function.invFun (e c) x.toNat) <
        rankAt (e c) scale (Function.invFun (e c) y.toNat) := by
  let a := Function.invFun (e c) f.toNat
  have ha : e c a = f.toNat := Function.invFun_eq (hfc ▸ mem_colour_range he hf)
  let total := ∑ k ∈ Finset.range (a+1), e c k
  refine ⟨max f (total : ℤ) + 1, ?_⟩
  intro x y hx hxy hxc hyc scale hs hr
  have hfx : f < x := by linarith [le_max_left f (total : ℤ)]
  have hxpos : 0 < x := hf.trans hfx
  have hypos : 0 < y := by omega
  let b := Function.invFun (e c) x.toNat
  let k := Function.invFun (e c) y.toNat
  have hb : e c b = x.toNat := Function.invFun_eq (hxc ▸ mem_colour_range he hxpos)
  have hk : e c k = y.toNat := Function.invFun_eq (hyc ▸ mem_colour_range he hypos)
  have hab : a < b := by
    by_contra! hba
    have hmem : b ∈ Finset.range (a+1) := Finset.mem_range.mpr (by omega)
    have hle : e c b ≤ total := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (e c i)) hmem
    have hlarge := le_max_right f (total : ℤ)
    omega
  have hbk : b < k := (rankAt_mono (e c) hs).reflect_lt hr
  exact he.2 c ⟨a, b, k, hab, hbk, by omega, by omega⟩

private def rankMiss (D : Cells) (e : Bool → ℕ → ℕ) (scale : ℝ) (s v : ℤ) : Set ℤ :=
  {i | let n := D.form s v i
       let c := colour e n
       rankAt (e c) scale (Function.invFun (e c) n.toNat) ∉ D.window (v : ZMod D.modulus) c}

/-- Both endpoint ranks fit their ordered windows off a set of fraction at most
`2 * η`. There the two observed colours pass the anchored test. -/
theorem failed_test_fraction {e : Bool → ℕ → ℕ} {D : Cells} {N : ℕ → ℝ}
    {L U η : ℝ} (he : AvoidingPartition e) (hN : ∀ j, 0 < N j)
    (hlim : Tendsto N atTop atTop) (hL : 0 < L) (hLU : L < U)
    (hR : D.RankErrors e N L U η) (t : AnchorTest e D D.residues) :
    ∀ᶠ j in atTop, let T := N j / D.modulus
      fraction (cut L T) (cut U T) {i | ¬ t.Passes (fun s v ↦ colour e (D.form s v i))} ≤
        2 * η := by
  have hs : t.slope = 1 ∨ t.slope = 2 := t.level.imp And.left And.left
  have hs' : 2*t.slope = 1 ∨ 2*t.slope = 2 ∨ 2*t.slope = 4 := by omega
  obtain ⟨B, hB⟩ := anchor_rank_obstruction he t.pos t.anchor_col
  have hM : (0 : ℝ) < D.modulus := by exact_mod_cast D.positive
  have hcut : Tendsto (fun j ↦ cut L (N j / D.modulus)) atTop atTop :=
    tendsto_ceil_atTop.comp ((hlim.atTop_div_const hM).const_mul_atTop hL)
  filter_upwards [hR t.slope (by tauto) t.x, hR (2*t.slope) hs' t.y,
    tendsto_atTop.mp hcut (max 0 (B - t.x))] with j hx hy hlate
  let lo := cut L (N j / D.modulus)
  let hi := cut U (N j / D.modulus)
  have hle : lo ≤ hi := Int.ceil_mono (mul_le_mul_of_nonneg_right hLU.le (div_pos (hN j) hM).le)
  apply le_trans (fraction_le_add_of_cover (A := {i | ¬ t.Passes (fun s v ↦ colour e (D.form s v i))})
    (B := rankMiss D e (N j) t.slope t.x) (C := rankMiss D e (N j) (2*t.slope) t.y) hle ?_)
  · exact (add_le_add hx hy).trans_eq (two_mul η).symm
  intro i hiJ hfail
  have hcols : colour e (D.form t.slope t.x i) = t.c ∧
      colour e (D.form (2*t.slope) t.y i) = t.c := Classical.not_not.mp hfail
  have hge : max 0 (B - t.x) ≤ i := hlate.trans (Finset.mem_Ico.mp hiJ).1
  have hxB : B ≤ D.form t.slope t.x i := by
    have hsm : 1 ≤ t.slope * (D.modulus : ℤ) := by
      have hm : (0 : ℤ) < D.modulus := by exact_mod_cast D.positive
      have hspos : 0 < t.slope := by omega
      exact Int.add_one_le_iff.mpr (mul_pos hspos hm)
    have h0 := (le_max_left 0 (B - t.x)).trans hge
    have h1 := (le_max_right 0 (B - t.x)).trans hge
    have hmuli := mul_le_mul_of_nonneg_right hsm h0
    dsimp [Cells.form]
    linarith
  have hsum : (2*t.x-t.y) + D.form (2*t.slope) t.y i =
      D.form t.slope t.x i + D.form t.slope t.x i := by unfold Cells.form; ring
  have hneg := hB _ _ hxB hsum hcols.1 hcols.2 (N j) (hN j)
  by_contra! hboth
  have hxwin := not_not.mp hboth.1
  have hywin := not_not.mp hboth.2
  exact hneg (D.ordered _ _ _ t.edge _ t.src_mem _ t.dst_mem _
    (by simpa only [hcols.1] using hxwin) _ (by simpa only [hcols.2] using hywin))

end Submission.Obl.E197__affine_colour_comparisons_of_rank_accuracy
