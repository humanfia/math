import Mathlib
import Submission.Lib.BR3Transport

/-!
# Uniform conditional time prefixes, finite meshes and row trimming

Adapted from: here:o065 -- session x0242's files
`Submission/Obl/br3_isotropic_regular_time_testing/RegularTime.lean`,
`PrefixMesh.lean` and `Trimming.lean` (o065 branch `x0242`, commit 7b4f83d),
which x0242 posted on o065 as an API for this use. Renamed into this
obligation's namespace; the unused `Information` import was dropped.

The time support counts positive entries, while the atom masses aggregate
all columns in the same integer time cell. Repeated exact time labels and
zero rows are retained in these definitions. Physical time grids at
different real depths need not be nested: a fine interval meets at most two
coarse intervals, and the lemmas below keep that overlap in both support and
probability comparisons.
-/

namespace Submission.Obl.br3_regular_time_mesh_transfer

open Finset
open Submission.Lib.BR3Transport

noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The physical time cell at a real depth. -/
def timePrefix (ρ u : ℝ) (c : J → ℝ) (j : J) : ℤ := ⌊c j / ρ ^ u⌋

/-- Occupied time cells of one particle row. -/
def prefixSupport (ρ u : ℝ) (p : I → J → ℝ) (c : J → ℝ) (i : I) : Finset ℤ := by
  classical
  exact (univ.filter (fun j => 0 < p i j)).image (timePrefix ρ u c)

/-- The unnormalized probability of a time prefix on one particle row. -/
def prefixMass (ρ u : ℝ) (p : I → J → ℝ) (c : J → ℝ) (i : I) (j : J) : ℝ :=
  fiberMass (p i) (timePrefix ρ u c) (timePrefix ρ u c j)

/-- Uniform upper support and atom estimates at one time depth. -/
def RegularTimeAt (ρ s η u : ℝ) (p : I → J → ℝ) (μ : I → ℝ) (c : J → ℝ) : Prop :=
  ∀ i, ((prefixSupport ρ u p c i).card : ℝ) ≤ ρ ^ (-s * u - η) ∧
    ∀ j, prefixMass ρ u p c i j ≤ ρ ^ (s * u - η) * μ i

/-- One common time exponent, on every row and at every depth. -/
def RegularTime (ρ η : ℝ) (p : I → J → ℝ) (μ : I → ℝ) (c : J → ℝ) : Prop :=
  ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
    RegularTimeAt ρ s η u p μ c

lemma prefixSupport_mono {ρ u : ℝ} {p q : I → J → ℝ} (c : J → ℝ)
    (hpq : ∀ i j, q i j ≤ p i j) (i : I) :
    prefixSupport ρ u q c i ⊆ prefixSupport ρ u p c i := by
  classical
  apply image_subset_image
  intro j hj
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  exact hj.trans_le (hpq i j)

lemma prefixMass_mono {ρ u : ℝ} {p q : I → J → ℝ} (c : J → ℝ)
    (hpq : ∀ i j, q i j ≤ p i j) (i : I) (j : J) :
    prefixMass ρ u q c i j ≤ prefixMass ρ u p c i j := by
  unfold prefixMass fiberMass
  apply sum_le_sum
  intro k hk
  split_ifs
  · exact hpq i k
  · exact le_rfl

lemma prefixSupport_scale {ρ u t : ℝ} (ht : 0 < t) (p : I → J → ℝ)
    (c : J → ℝ) (i : I) :
    prefixSupport ρ u (fun i j => t * p i j) c i = prefixSupport ρ u p c i := by
  classical
  unfold prefixSupport
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and, mul_pos_iff_of_pos_left ht]

lemma prefixMass_scale (ρ u t : ℝ) (p : I → J → ℝ) (c : J → ℝ) (i : I) (j : J) :
    prefixMass ρ u (fun i j => t * p i j) c i j = t * prefixMass ρ u p c i j := by
  unfold prefixMass fiberMass
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  split_ifs <;> simp

lemma RegularTimeAt.mono_eta {ρ s η η' u : ℝ} {p : I → J → ℝ}
    {μ : I → ℝ} {c : J → ℝ} (H : RegularTimeAt ρ s η u p μ c)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : η ≤ η') (hμ : ∀ i, 0 ≤ μ i) :
    RegularTimeAt ρ s η' u p μ c := by
  intro i
  constructor
  · exact (H i).1.trans (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith))
  · intro j
    exact ((H i).2 j).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)) (hμ i))

lemma RegularTime.mono_eta {ρ η η' : ℝ} {p : I → J → ℝ}
    {μ : I → ℝ} {c : J → ℝ} (H : RegularTime ρ η p μ c)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : η ≤ η') (hμ : ∀ i, 0 ≤ μ i) :
    RegularTime ρ η' p μ c := by
  obtain ⟨s, hs, hs1, Hs⟩ := H
  exact ⟨s, hs, hs1, fun u hu hu1 =>
    (Hs u hu hu1).mono_eta hρ hρ1 hη hμ⟩

lemma RegularTimeAt.scale {ρ s η u t : ℝ} {p : I → J → ℝ}
    {μ : I → ℝ} {c : J → ℝ} (H : RegularTimeAt ρ s η u p μ c) (ht : 0 < t) :
    RegularTimeAt ρ s η u (fun i j => t * p i j) (fun i => t * μ i) c := by
  intro i
  constructor
  · simpa only [prefixSupport_scale ht] using (H i).1
  · intro j
    rw [prefixMass_scale]
    simpa only [mul_left_comm t] using mul_le_mul_of_nonneg_left ((H i).2 j) ht.le

lemma RegularTime.scale {ρ η t : ℝ} {p : I → J → ℝ}
    {μ : I → ℝ} {c : J → ℝ} (H : RegularTime ρ η p μ c) (ht : 0 < t) :
    RegularTime ρ η (fun i j => t * p i j) (fun i => t * μ i) c := by
  obtain ⟨s, hs, hs1, Hs⟩ := H
  exact ⟨s, hs, hs1, fun u hu hu1 => (Hs u hu hu1).scale ht⟩

/-- Restricting a table costs only the exponent of the retention on each row.
There is no lower bound on the original probability of a localization cell. -/
lemma RegularTimeAt.restrict {ρ s η ζ u : ℝ} {p q : I → J → ℝ}
    {μ μ' : I → ℝ} {c : J → ℝ} (H : RegularTimeAt ρ s η u p μ c)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hζ : 0 ≤ ζ)
    (hpq : ∀ i j, q i j ≤ p i j)
    (hret : ∀ i, ρ ^ ζ * μ i ≤ μ' i) :
    RegularTimeAt ρ s (η + ζ) u q μ' c := by
  intro i
  constructor
  · exact (Nat.cast_le.mpr (card_le_card (prefixSupport_mono c hpq i))).trans
      ((H i).1.trans (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)))
  · intro j
    have ht : 0 < ρ ^ ζ := Real.rpow_pos_of_pos hρ _
    have hbound := mul_le_mul_of_nonneg_left (hret i)
      (Real.rpow_nonneg hρ.le (s * u - (η + ζ)))
    have heq : ρ ^ (s * u - (η + ζ)) * ρ ^ ζ = ρ ^ (s * u - η) := by
      rw [← Real.rpow_add hρ]
      congr 1
      ring
    rw [← mul_assoc, heq] at hbound
    exact (prefixMass_mono c hpq i j).trans (((H i).2 j).trans hbound)

lemma RegularTime.restrict {ρ η ζ : ℝ} {p q : I → J → ℝ}
    {μ μ' : I → ℝ} {c : J → ℝ} (H : RegularTime ρ η p μ c)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hζ : 0 ≤ ζ)
    (hpq : ∀ i j, q i j ≤ p i j)
    (hret : ∀ i, ρ ^ ζ * μ i ≤ μ' i) :
    RegularTime ρ (η + ζ) q μ' c := by
  obtain ⟨s, hs, hs1, Hs⟩ := H
  exact ⟨s, hs, hs1, fun u hu hu1 =>
    (Hs u hu hu1).restrict hρ hρ1 hζ hpq hret⟩


/-- One fine time cell meets only two coarse cells. -/
lemma floor_div_eq_or_eq_add_one {δ Δ x : ℝ} (hδ : 0 < δ) (hδΔ : δ ≤ Δ) :
    ⌊x / Δ⌋ = ⌊δ * (⌊x / δ⌋ : ℝ) / Δ⌋ ∨
      ⌊x / Δ⌋ = ⌊δ * (⌊x / δ⌋ : ℝ) / Δ⌋ + 1 := by
  have hΔ : 0 < Δ := hδ.trans_le hδΔ
  have hxl : δ * (⌊x / δ⌋ : ℝ) ≤ x := by
    have hh := (le_div_iff₀ hδ).mp (Int.floor_le (x / δ))
    nlinarith
  have hxu : x < δ * ((⌊x / δ⌋ : ℝ) + 1) := by
    have hh := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (x / δ))
    nlinarith
  have hlo : ⌊δ * (⌊x / δ⌋ : ℝ) / Δ⌋ ≤ ⌊x / Δ⌋ :=
    Int.floor_mono (div_le_div_of_nonneg_right hxl hΔ.le)
  have hbase := (div_lt_iff₀ hΔ).mp
    (Int.lt_floor_add_one (δ * (⌊x / δ⌋ : ℝ) / Δ))
  have hh : x / Δ < (⌊δ * (⌊x / δ⌋ : ℝ) / Δ⌋ : ℝ) + 2 := by
    apply (div_lt_iff₀ hΔ).mpr
    nlinarith
  have hhi : ⌊x / Δ⌋ < ⌊δ * (⌊x / δ⌋ : ℝ) / Δ⌋ + 2 := by
    apply Int.floor_lt.mpr
    simpa only [Int.cast_add, Int.cast_ofNat] using hh
  omega

lemma floor_image_card_le {X : Type*} (S : Finset X) (c : X → ℝ)
    {δ Δ : ℝ} (hδ : 0 < δ) (hδΔ : δ ≤ Δ) :
    (S.image (fun x => ⌊c x / Δ⌋)).card ≤ 2 * (S.image (fun x => ⌊c x / δ⌋)).card := by
  classical
  let f : ℤ → ℤ := fun z => ⌊δ * (z : ℝ) / Δ⌋
  let A := S.image (fun x => ⌊c x / δ⌋)
  have hsub : S.image (fun x => ⌊c x / Δ⌋) ⊆ A.image f ∪ A.image (fun z => f z + 1) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    have hxA : ⌊c x / δ⌋ ∈ A := mem_image_of_mem _ hx
    rcases floor_div_eq_or_eq_add_one hδ hδΔ (x := c x) with h | h
    · exact mem_union_left _ (h ▸ mem_image_of_mem f hxA)
    · exact mem_union_right _ (h ▸ mem_image_of_mem (fun z => f z + 1) hxA)
  calc
    (S.image (fun x => ⌊c x / Δ⌋)).card ≤ (A.image f ∪ A.image (fun z => f z + 1)).card :=
      card_le_card hsub
    _ ≤ (A.image f).card + (A.image (fun z => f z + 1)).card := card_union_le _ _
    _ ≤ A.card + A.card := add_le_add (card_image_le) (card_image_le)
    _ = 2 * A.card := by omega

/-- Atom bounds indexed by actual labels also bound any empty grid cell. -/
lemma fiberMass_le_of_label_bound {J X : Type*} [Fintype J] [DecidableEq X]
    (p : J → ℝ) (c : J → X) {M : ℝ} (hM : 0 ≤ M)
    (H : ∀ j, fiberMass p c (c j) ≤ M) (x : X) : fiberMass p c x ≤ M := by
  classical
  by_cases hx : ∃ j, c j = x
  · obtain ⟨j, rfl⟩ := hx
    exact H j
  · have hh : fiberMass p c x = 0 := by
      unfold fiberMass
      apply sum_eq_zero
      intro j hj
      simp only [show c j ≠ x from fun h => hx ⟨j, h⟩, ↓reduceIte]
    simpa only [hh] using hM

lemma floor_fiberMass_le_two {J : Type*} [Fintype J] (p : J → ℝ) (c : J → ℝ)
    {δ Δ M : ℝ} (hδ : 0 < δ) (hδΔ : δ ≤ Δ) (hp : ∀ j, 0 ≤ p j)
    (hM : 0 ≤ M) (H : ∀ j, fiberMass p (fun k => ⌊c k / Δ⌋) ⌊c j / Δ⌋ ≤ M)
    (j : J) : fiberMass p (fun k => ⌊c k / δ⌋) ⌊c j / δ⌋ ≤ 2 * M := by
  classical
  let z : ℤ := ⌊δ * (⌊c j / δ⌋ : ℝ) / Δ⌋
  have hb : fiberMass p (fun k => ⌊c k / δ⌋) ⌊c j / δ⌋ ≤
      fiberMass p (fun k => ⌊c k / Δ⌋) z + fiberMass p (fun k => ⌊c k / Δ⌋) (z + 1) := by
    unfold fiberMass
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro k hk
    by_cases hkj : ⌊c k / δ⌋ = ⌊c j / δ⌋
    · rw [if_pos hkj]
      have hcoarse : ⌊c k / Δ⌋ = z ∨ ⌊c k / Δ⌋ = z + 1 := by
        simpa only [hkj] using floor_div_eq_or_eq_add_one hδ hδΔ (x := c k)
      rcases hcoarse with h | h
      · rw [if_pos h]
        split_ifs <;> linarith [hp k]
      · rw [if_pos h]
        split_ifs <;> linarith [hp k]
    · rw [if_neg hkj]
      split_ifs <;> linarith [hp k]
  have h1 := fiberMass_le_of_label_bound p (fun k => ⌊c k / Δ⌋) hM H z
  have h2 := fiberMass_le_of_label_bound p (fun k => ⌊c k / Δ⌋) hM H (z + 1)
  linarith

/-- A support count at a finer depth bounds the coarser support. -/
lemma prefixSupport_card_le_two {I J : Type*} [Fintype I] [Fintype J]
    (p : I → J → ℝ) (c : J → ℝ) {ρ u v : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (huv : u ≤ v) (i : I) :
    (prefixSupport ρ u p c i).card ≤ 2 * (prefixSupport ρ v p c i).card := by
  classical
  exact floor_image_card_le (univ.filter (fun j => 0 < p i j)) c
    (Real.rpow_pos_of_pos hρ _) (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 huv)

/-- A prefix probability bound at a coarser depth controls any finer cell. -/
lemma prefixMass_le_two {I J : Type*} [Fintype I] [Fintype J]
    (p : I → J → ℝ) (c : J → ℝ) {ρ u v M : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (huv : u ≤ v)
    (hp : ∀ i j, 0 ≤ p i j) (hM : 0 ≤ M)
    (i : I) (H : ∀ j, prefixMass ρ u p c i j ≤ M) (j : J) :
    prefixMass ρ v p c i j ≤ 2 * M := by
  exact floor_fiberMass_le_two (p i) c (Real.rpow_pos_of_pos hρ _)
    (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 huv) (hp i) hM H j

/-- Two neighboring depths interpolate to every real intermediate depth.
The loss is the mesh spacing plus the exponent absorbing the overlap two. -/
lemma RegularTimeAt.interpolate {I J : Type*} [Fintype I] [Fintype J]
    {p : I → J → ℝ} {μ : I → ℝ} {c : J → ℝ} {ρ s η ξ ζ l u v : ℝ}
    (Hl : RegularTimeAt ρ s η l p μ c) (Hv : RegularTimeAt ρ s η v p μ c)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hlu : l ≤ u) (huv : u ≤ v) (hmesh : v - l ≤ ξ) (hconst : 2 ≤ ρ ^ (-ζ))
    (hp : ∀ i j, 0 ≤ p i j) (hμ : ∀ i, 0 ≤ μ i) :
    RegularTimeAt ρ s (η + ξ + ζ) u p μ c := by
  have hsv : s * (v - u) ≤ ξ := by
    have hh := mul_le_mul_of_nonneg_right hs1 (sub_nonneg.mpr huv)
    nlinarith
  have hsl : s * (u - l) ≤ ξ := by
    have hh := mul_le_mul_of_nonneg_right hs1 (sub_nonneg.mpr hlu)
    nlinarith
  intro i
  constructor
  · have hc : ((prefixSupport ρ u p c i).card : ℝ) ≤
        2 * ((prefixSupport ρ v p c i).card : ℝ) := by
      exact_mod_cast prefixSupport_card_le_two p c hρ hρ1 huv i
    calc
      ((prefixSupport ρ u p c i).card : ℝ) ≤
          2 * ((prefixSupport ρ v p c i).card : ℝ) := hc
      _ ≤ 2 * ρ ^ (-s * v - η) := mul_le_mul_of_nonneg_left (Hv i).1 (by norm_num)
      _ ≤ ρ ^ (-ζ) * ρ ^ (-s * v - η) :=
        mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hρ.le _)
      _ = ρ ^ (-ζ + (-s * v - η)) := (Real.rpow_add hρ _ _).symm
      _ ≤ ρ ^ (-s * u - (η + ξ + ζ)) :=
        Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by nlinarith)
  · intro j
    calc
      prefixMass ρ u p c i j ≤ 2 * (ρ ^ (s * l - η) * μ i) :=
        prefixMass_le_two p c hρ hρ1 hlu hp
          (mul_nonneg (Real.rpow_nonneg hρ.le _) (hμ i)) i (Hl i).2 j
      _ = (2 * ρ ^ (s * l - η)) * μ i := by ring
      _ ≤ (ρ ^ (-ζ) * ρ ^ (s * l - η)) * μ i :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hρ.le _)) (hμ i)
      _ = ρ ^ (-ζ + (s * l - η)) * μ i := by rw [Real.rpow_add hρ]
      _ ≤ ρ ^ (s * u - (η + ξ + ζ)) * μ i :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by nlinarith)) (hμ i)

/-- A fixed finite time mesh suffices for the all-real-depth testing class. -/
lemma regularTime_of_mesh {I J : Type*} [Fintype I] [Fintype J]
    {p : I → J → ℝ} {μ : I → ℝ} {c : J → ℝ} {ρ s η ξ ζ : ℝ}
    (M : Finset ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hconst : 2 ≤ ρ ^ (-ζ)) (hp : ∀ i j, 0 ≤ p i j) (hμ : ∀ i, 0 ≤ μ i)
    (H : ∀ t ∈ M, RegularTimeAt ρ s η t p μ c)
    (hcover : ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      ∃ l ∈ M, ∃ v ∈ M, l ≤ u ∧ u ≤ v ∧ v - l ≤ ξ) :
    RegularTime ρ (η + ξ + ζ) p μ c := by
  refine ⟨s, hs, hs1, fun u hu hu1 => ?_⟩
  obtain ⟨l, hlM, v, hvM, hlu, huv, hmesh⟩ := hcover u hu hu1
  exact (H l hlM).interpolate (H v hvM) hρ hρ1 hs hs1 hlu huv hmesh hconst hp hμ


/-- A lower bound on original atoms bounds the support of every retained row.
The retained atoms themselves need not satisfy a lower mass bound. -/
lemma support_card_le_of_atom_lower {J X : Type*} [Fintype J] [DecidableEq X]
    (p q : J → ℝ) (d : J → X) {μ L : ℝ} (hL : 0 < L)
    (hp : ∀ j, 0 ≤ p j) (hpq : ∀ j, q j ≤ p j) (hrow : μ = ∑ j, p j)
    (H : ∀ j, 0 < q j → L * μ ≤ fiberMass p d (d j)) :
    (((univ.filter (fun j => 0 < q j)).image d).card : ℝ) ≤ 1 / L := by
  classical
  let S := (univ.filter (fun j => 0 < q j)).image d
  have hμ : 0 ≤ μ := by rw [hrow]; exact sum_nonneg (fun j _ => hp j)
  by_cases hμ0 : μ = 0
  · have hq : ∀ j, ¬ 0 < q j := by
      intro j hj
      have hh := (hpq j).trans (single_le_sum (fun k _ => hp k) (mem_univ j))
      rw [← hrow, hμ0] at hh
      exact (not_le_of_gt hj) hh
    have hS : S = ∅ := by simp only [S, filter_false_of_mem (fun j _ => hq j), image_empty]
    change (S.card : ℝ) ≤ _
    rw [hS, card_empty, Nat.cast_zero]
    positivity
  have hμp : 0 < μ := lt_of_le_of_ne hμ (Ne.symm hμ0)
  have hsub : S ⊆ univ.image d := image_subset_image (filter_subset _ _)
  have hlower : (S.card : ℝ) * (L * μ) ≤ ∑ x ∈ S, fiberMass p d x := by
    calc
      (S.card : ℝ) * (L * μ) = ∑ x ∈ S, L * μ := by simp
      _ ≤ ∑ x ∈ S, fiberMass p d x := by
        apply sum_le_sum
        intro x hx
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
        exact H j (mem_filter.mp hj).2
  have hupper : ∑ x ∈ S, fiberMass p d x ≤ μ := by
    calc
      ∑ x ∈ S, fiberMass p d x ≤ ∑ x ∈ univ.image d, fiberMass p d x :=
        sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => fiberMass_nonneg p d hp x)
      _ = μ := (sum_fiberMass p d).trans hrow.symm
  have hh : (S.card : ℝ) * L ≤ 1 := by
    apply (mul_le_mul_iff_left₀ hμp).mp
    nlinarith [hlower.trans hupper]
  change (S.card : ℝ) ≤ _
  exact (le_div_iff₀ hL).mpr hh

/-- Two-sided sampled prefix bounds survive a restriction with controlled row retention. -/
lemma regularTimeAt_of_sampled_bounds {I J : Type*} [Fintype I] [Fintype J]
    {ρ s η ζ u : ℝ} {p q : I → J → ℝ} {μ μ' : I → ℝ} {c : J → ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hζ : 0 ≤ ζ)
    (hp : ∀ i j, 0 ≤ p i j) (hq : ∀ i j, 0 ≤ q i j)
    (hpq : ∀ i j, q i j ≤ p i j) (hrow : ∀ i, μ i = ∑ j, p i j)
    (hrow' : ∀ i, μ' i = ∑ j, q i j)
    (hret : ∀ i, (∃ j, 0 < q i j) → ρ ^ ζ * μ i ≤ μ' i)
    (H : ∀ i j, 0 < q i j →
      ρ ^ (s * u + η) * μ i ≤ prefixMass ρ u p c i j ∧
      prefixMass ρ u p c i j ≤ ρ ^ (s * u - η) * μ i) :
    RegularTimeAt ρ s (η + ζ) u q μ' c := by
  classical
  intro i
  constructor
  · have hh := support_card_le_of_atom_lower (p i) (q i) (timePrefix ρ u c)
      (Real.rpow_pos_of_pos hρ _) (hp i) (hpq i) (hrow i)
      (fun j hj => (H i j hj).1)
    have heq : 1 / ρ ^ (s * u + η) = ρ ^ (-s * u - η) := by
      rw [one_div, ← Real.rpow_neg hρ.le]
      congr 1
      ring
    rw [heq] at hh
    exact hh.trans (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith))
  · intro j
    by_cases hpos : 0 < prefixMass ρ u q c i j
    · have hex : ∃ k, 0 < q i k ∧ timePrefix ρ u c k = timePrefix ρ u c j := by
        by_contra! hh
        have hz : prefixMass ρ u q c i j ≤ 0 := by
          unfold prefixMass fiberMass
          apply sum_nonpos
          intro k hk
          split_ifs with hkj
          · by_contra! hqk
            exact hh k hqk hkj
          · exact le_rfl
        exact (not_le_of_gt hpos) hz
      obtain ⟨k, hqk, hkj⟩ := hex
      have hmass : prefixMass ρ u p c i j = prefixMass ρ u p c i k := by
        unfold prefixMass
        rw [hkj]
      have hb := (prefixMass_mono c hpq i j).trans (hmass ▸ (H i k hqk).2)
      have hret' := mul_le_mul_of_nonneg_left (hret i ⟨k, hqk⟩)
        (Real.rpow_nonneg hρ.le (s * u - (η + ζ)))
      have heq : ρ ^ (s * u - (η + ζ)) * ρ ^ ζ = ρ ^ (s * u - η) := by
        rw [← Real.rpow_add hρ]
        congr 1
        ring
      rw [← mul_assoc, heq] at hret'
      exact hb.trans hret'
    · have hz : prefixMass ρ u q c i j = 0 := le_antisymm (le_of_not_gt hpos)
        (fiberMass_nonneg (q i) (timePrefix ρ u c) (hq i) _)
      rw [hz, hrow' i]
      exact mul_nonneg (Real.rpow_nonneg hρ.le _) (sum_nonneg (fun k _ => hq i k))

/-- Delete rows retaining less than a given fraction of their original mass. -/
lemma exists_row_trim {I J : Type*} [Fintype I] [Fintype J]
    (p : I → J → ℝ) (μ : I → ℝ) (E : I → J → Prop) [DecidableRel E] {δ : ℝ}
    (hδ : 0 ≤ δ) (hp : ∀ i j, 0 ≤ p i j)
    (hrow : ∀ i, μ i = ∑ j, p i j) (hprob : (∑ i, ∑ j, p i j) = 1) :
    ∃ q : I → J → ℝ,
      (∀ i j, 0 ≤ q i j) ∧ (∀ i j, q i j ≤ p i j) ∧
      (∀ i j, 0 < q i j → E i j) ∧
      (∀ i, (∃ j, 0 < q i j) → δ * μ i ≤ ∑ j, q i j) ∧
      (∑ i, ∑ j, if E i j then p i j else 0) - δ ≤ ∑ i, ∑ j, q i j := by
  classical
  let v : I → ℝ := fun i => ∑ j, if E i j then p i j else 0
  let q : I → J → ℝ := fun i j =>
    if δ * μ i ≤ v i then (if E i j then p i j else 0) else 0
  have hμ : ∀ i, 0 ≤ μ i := by
    intro i
    rw [hrow]
    exact sum_nonneg (fun j _ => hp i j)
  have hq : ∀ i j, 0 ≤ q i j := by
    intro i j
    dsimp [q]
    split_ifs <;> simp only [hp i j, le_refl]
  have hqr : ∀ i, (∑ j, q i j) = if δ * μ i ≤ v i then v i else 0 := by
    intro i
    dsimp [q]
    split_ifs <;> simp only [sum_const_zero, v]
  refine ⟨q, hq, ?_, ?_, ?_, ?_⟩
  · intro i j
    dsimp [q]
    split_ifs <;> simp only [le_refl, hp i j]
  · intro i j hij
    by_contra hh
    simp only [q, hh, ↓reduceIte, ite_self, lt_self_iff_false] at hij
  · intro i hi
    have hgood : δ * μ i ≤ v i := by
      obtain ⟨j, hj⟩ := hi
      by_contra hh
      simp only [q, hh, ↓reduceIte, lt_self_iff_false] at hj
    rw [hqr, if_pos hgood]
    exact hgood
  · have hsumμ : ∑ i, μ i = 1 := by simp only [hrow, hprob]
    have hloss : ∀ i, v i ≤ (∑ j, q i j) + δ * μ i := by
      intro i
      rw [hqr]
      split_ifs with hi
      · exact le_add_of_nonneg_right (mul_nonneg hδ (hμ i))
      · simpa only [zero_add] using (le_of_not_ge hi)
    have hh := sum_le_sum (fun i (_ : i ∈ univ) => hloss i)
    rw [sum_add_distrib, ← mul_sum, hsumμ, mul_one] at hh
    exact sub_le_iff_le_add.mpr hh

/-- A sampled two-sided condition on a finite mesh produces a uniformly
regular table after deleting only the bad event and low-retention rows. -/
lemma exists_regular_row_trim {I J : Type*} [Fintype I] [Fintype J]
    (p : I → J → ℝ) (μ : I → ℝ) (c : J → ℝ) (M : Finset ℝ)
    {ρ s η ξ ζ χ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hζ : 0 ≤ ζ) (hconst : 2 ≤ ρ ^ (-χ))
    (hp : ∀ i j, 0 ≤ p i j) (hrow : ∀ i, μ i = ∑ j, p i j)
    (hprob : (∑ i, ∑ j, p i j) = 1)
    (hcover : ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      ∃ l ∈ M, ∃ v ∈ M, l ≤ u ∧ u ≤ v ∧ v - l ≤ ξ) :
    ∃ q : I → J → ℝ,
      (∀ i j, 0 ≤ q i j) ∧ (∀ i j, q i j ≤ p i j) ∧
      RegularTime ρ (η + ζ + ξ + χ) q (fun i => ∑ j, q i j) c ∧
      (∑ i, ∑ j, if (∀ u ∈ M,
        ρ ^ (s * u + η) * μ i ≤ prefixMass ρ u p c i j ∧
        prefixMass ρ u p c i j ≤ ρ ^ (s * u - η) * μ i)
        then p i j else 0) - ρ ^ ζ ≤ ∑ i, ∑ j, q i j := by
  classical
  let E : I → J → Prop := fun i j => ∀ u ∈ M,
    ρ ^ (s * u + η) * μ i ≤ prefixMass ρ u p c i j ∧
    prefixMass ρ u p c i j ≤ ρ ^ (s * u - η) * μ i
  obtain ⟨q, hq, hpq, hE, hret, hmass⟩ :=
    exists_row_trim p μ E (Real.rpow_nonneg hρ.le ζ) hp hrow hprob
  refine ⟨q, hq, hpq, ?_, hmass⟩
  apply regularTime_of_mesh M hρ hρ1 hs hs1 hconst hq
    (fun i => sum_nonneg (fun j _ => hq i j)) _ hcover
  intro u hu
  exact regularTimeAt_of_sampled_bounds hρ hρ1 hζ hp hq hpq hrow
    (fun _ => rfl) hret (fun i j hij => hE i j hij u hu)

end

end Submission.Obl.br3_regular_time_mesh_transfer
