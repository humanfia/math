/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/FiniteBlockProjectionTest.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/FiniteBlockProjectionTest.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 1b85da7461792b52846f51f5ea9054f641124932.
Source: Submission/Obl/br3_transport_of_cap_bounds/FiniteBlockProjectionTest.lean.
Relocated into o080; all previous provenance comments retained.
-/

-- Adapted from the SAME LOT tree g-oai-078-329f89, obligation o134,
-- session x0484, branch x0484, commit 2f33578, file Submission/Obl/br3_selected_critical_information_profile/ProjectionTest.lean
-- (that session's original code from the supplied paper and Mathlib).
-- Only the owned module paths and namespace were renamed.

import Submission.Lib.BR3RateModel

/-!
# Finite projection tests

Written by session x0484 for o134, from the supplied paper (Section 7, the
projection tests applied to a finite point–label law) and Mathlib.

* `projection_finite_types`: the frozen projection hypothesis (PROJ) restated
  for arbitrary finite point and label types, with square Frostman windows,
  an arbitrary incidence relation and per-label covering numbers.
* `blockLaw_retained_mass`: for a finite pair law whose joint mass is at most
  `K` times the product of its two marginals, every point law supported on the
  positive point marginal sees the incidences of the pair law with product mass
  at least `1 / K`.  This is the comparison used after sampling a second label
  independently given the point.
* `blockLaw_projection_test`: the two previous facts together: a pair law, a
  point law on its positive points, two point coordinates and one slope per
  label.  PROJ bounds below the number of projected cells of every label.
-/

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile.FiniteBlocks

open Finset
open Submission.Lib.BR3RateModel

universe u v

section Adapter

/-- The coordinate of a point of the Euclidean plane is controlled by the
distance. -/
theorem abs_sub_apply_le_dist (p q : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |p i - q i| ≤ dist p q := by
  rw [EuclideanSpace.dist_eq]
  have h : (p i - q i) ^ 2 ≤ ∑ j, (p j - q j) ^ 2 :=
    Finset.single_le_sum (f := fun j => (p j - q j) ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  calc |p i - q i| = Real.sqrt ((p i - q i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ _ := Real.sqrt_le_sqrt (by simpa [Real.dist_eq, sq_abs] using h)

/-- PROJ for arbitrary finite point and label types.  Points carry two real
coordinates `x, y` in `[-1,1]`, labels a slope `a` in `[-1,1]`; the Frostman
condition for points is required only on coordinate squares (which contain the
Euclidean balls), and the covering condition is per label. -/
theorem projection_finite_types (H : ProjectionHypothesis)
    {d s α : ℝ} (hd : 0 < d) (hd2 : d ≤ 2) (hs : 0 < s) (hs1 : s ≤ 1) (hα : 0 < α) :
    ∃ η ρ₁ : ℝ, 0 < η ∧ 0 < ρ₁ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₁ →
      ∀ (Pt : Type u) (Lb : Type v) [Fintype Pt] [Fintype Lb]
        (ν : Pt → ℝ) (x y : Pt → ℝ) (lam : Lb → ℝ) (a : Lb → ℝ)
        (G : Pt → Lb → Prop) [∀ P θ, Decidable (G P θ)] (M : ℕ),
      (∀ P, 0 ≤ ν P) → ∑ P, ν P = 1 → (∀ P, |x P| ≤ 1 ∧ |y P| ≤ 1) →
      (∀ θ, 0 ≤ lam θ) → ∑ θ, lam θ = 1 → (∀ θ, |a θ| ≤ 1) →
      (∀ z₀ z₁ r : ℝ, ρ ≤ r → r ≤ 1 →
        ∑ P ∈ univ.filter (fun P => |x P - z₀| ≤ r ∧ |y P - z₁| ≤ r), ν P ≤
          ρ ^ (-η) * r ^ d) →
      (∀ t r : ℝ, ρ ≤ r → r ≤ 1 →
        ∑ θ ∈ univ.filter (fun θ => |a θ - t| ≤ r), lam θ ≤ ρ ^ (-η) * r ^ s) →
      ρ ^ η ≤ ∑ P, ∑ θ, (if G P θ then ν P * lam θ else 0) →
      (∀ θ, ∃ S : Finset ℝ, S.card ≤ M ∧
        ∀ P, G P θ → ∃ c ∈ S, |y P - a θ * x P - c| ≤ ρ) →
      ρ ^ (-(min 1 (min d ((d + s) / 2))) + α) ≤ (M : ℝ) := by
  obtain ⟨η, ρ₁, hη, hρ₁, Hρ⟩ := H d s α hd hd2 hs hs1 hα
  refine ⟨η, ρ₁, hη, hρ₁, ?_⟩
  intro ρ hρ hρρ₁ Pt Lb _ _ ν x y lam a G _ M hν hν1 hxy hlam hlam1 ha hfx hfa hmass hcov
  classical
  -- the points, aggregated by their coordinates
  let pt : Pt → EuclideanSpace ℝ (Fin 2) := fun P => !₂[x P, y P]
  have pt0 : ∀ P, pt P 0 = x P := fun P => by simp [pt]
  have pt1 : ∀ P, pt P 1 = y P := fun P => by simp [pt]
  let X : Finset (EuclideanSpace ℝ (Fin 2)) := univ.image pt
  let μX : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => ∑ P ∈ univ.filter (fun P => pt P = z), ν P
  -- the labels, encoded injectively in `ℕ`
  let e : Lb ≃ Fin (Fintype.card Lb) := Fintype.equivFin Lb
  let enc : Lb → ℕ := fun θ => (e θ : ℕ)
  have enc_inj : Function.Injective enc := fun θ θ' h => e.injective (Fin.ext h)
  let B : Finset ℕ := univ.image enc
  let νB : ℕ → ℝ := fun b => ∑ θ ∈ univ.filter (fun θ => enc θ = b), lam θ
  let aB : ℕ → ℝ := fun b => ∑ θ ∈ univ.filter (fun θ => enc θ = b), a θ
  have filter_enc : ∀ θ, univ.filter (fun θ' => enc θ' = enc θ) = {θ} := by
    intro θ
    ext θ'
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h => enc_inj h, fun h => h ▸ rfl⟩
  have νB_enc : ∀ θ, νB (enc θ) = lam θ := fun θ => by
    simp only [νB, filter_enc θ, sum_singleton]
  have aB_enc : ∀ θ, aB (enc θ) = a θ := fun θ => by
    simp only [aB, filter_enc θ, sum_singleton]
  -- the incidences
  let Gset : Finset (Pt × Lb) := univ.filter (fun q => G q.1 q.2)
  let img : Pt × Lb → EuclideanSpace ℝ (Fin 2) × ℕ := fun q => (pt q.1, enc q.2)
  let G' : Finset (EuclideanSpace ℝ (Fin 2) × ℕ) := Gset.image img
  apply Hρ ρ hρ hρρ₁ X μX B νB aB G' M
  · -- point support
    intro z hz
    obtain ⟨P, -, rfl⟩ := mem_image.mp hz
    refine ⟨sum_nonneg fun P _ => hν P, ?_, ?_⟩
    · rw [pt0]; exact (hxy P).1
    · rw [pt1]; exact (hxy P).2
  · -- total point mass
    rw [← hν1]
    exact sum_fiberwise_of_maps_to (fun P _ => mem_image_of_mem pt (mem_univ P)) ν
  · -- label support
    intro b hb
    obtain ⟨θ, -, rfl⟩ := mem_image.mp hb
    rw [νB_enc, aB_enc]
    exact ⟨hlam θ, ha θ⟩
  · -- total label mass
    rw [← hlam1]
    exact sum_fiberwise_of_maps_to (fun θ _ => mem_image_of_mem enc (mem_univ θ)) lam
  · -- Frostman condition for points
    intro z r hr hr1
    have key : ∑ w ∈ X.filter (fun w => dist w z ≤ r), μX w =
        ∑ P ∈ univ.filter (fun P => dist (pt P) z ≤ r), ν P := by
      rw [← sum_fiberwise_of_maps_to (s := univ.filter (fun P => dist (pt P) z ≤ r))
        (t := X.filter (fun w => dist w z ≤ r)) (g := pt)
        (fun P hP => mem_filter.mpr ⟨mem_image_of_mem pt (mem_univ P), (mem_filter.mp hP).2⟩)]
      refine sum_congr rfl fun w hw => ?_
      have hw' := (mem_filter.mp hw).2
      simp only [μX, filter_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext P
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro h; exact ⟨h ▸ hw', h⟩
      · intro h; exact h.2
    rw [key]
    calc ∑ P ∈ univ.filter (fun P => dist (pt P) z ≤ r), ν P
        ≤ ∑ P ∈ univ.filter (fun P => |x P - z 0| ≤ r ∧ |y P - z 1| ≤ r), ν P := by
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun P _ _ => hν P)
          intro P hP
          have hd' := (mem_filter.mp hP).2
          refine mem_filter.mpr ⟨mem_univ P, ?_, ?_⟩
          · have := abs_sub_apply_le_dist (pt P) z 0
            rw [pt0] at this; linarith
          · have := abs_sub_apply_le_dist (pt P) z 1
            rw [pt1] at this; linarith
      _ ≤ ρ ^ (-η) * r ^ d := hfx (z 0) (z 1) r hr hr1
  · -- Frostman condition for slopes
    intro t r hr hr1
    have hfilt : B.filter (fun b => |aB b - t| ≤ r) =
        (univ.filter (fun θ => |a θ - t| ≤ r)).image enc := by
      rw [filter_image]
      congr 1
      ext θ
      simp only [mem_filter, mem_univ, true_and, aB_enc]
    rw [hfilt, sum_image (fun θ _ θ' _ h => enc_inj h)]
    simp only [νB_enc]
    exact hfa t r hr hr1
  · -- retained incidence mass
    refine hmass.trans ?_
    have hsub : G'.filter (fun p => p.1 ∈ X ∧ p.2 ∈ B) = G' := by
      refine filter_true_of_mem fun p hp => ?_
      obtain ⟨q, -, rfl⟩ := mem_image.mp hp
      exact ⟨mem_image_of_mem pt (mem_univ _), mem_image_of_mem enc (mem_univ _)⟩
    rw [hsub]
    have hleft : ∑ P, ∑ θ, (if G P θ then ν P * lam θ else 0) =
        ∑ q ∈ Gset, ν q.1 * lam q.2 := by
      rw [← Fintype.sum_prod_type', sum_filter]
    rw [hleft, ← sum_fiberwise_of_maps_to (s := Gset) (t := G') (g := img)
      (fun q hq => mem_image_of_mem img hq)]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨z, b⟩ := p
    calc ∑ q ∈ Gset.filter (fun q => img q = (z, b)), ν q.1 * lam q.2
        ≤ ∑ q ∈ (univ.filter (fun P => pt P = z)) ×ˢ (univ.filter (fun θ => enc θ = b)),
            ν q.1 * lam q.2 := by
          refine sum_le_sum_of_subset_of_nonneg ?_
            (fun q _ _ => mul_nonneg (hν q.1) (hlam q.2))
          intro q hq
          have h2 := (mem_filter.mp hq).2
          simp only [img, Prod.mk.injEq] at h2
          simp only [mem_product, mem_filter, mem_univ, true_and]
          exact h2
      _ = μX z * νB b := by
          rw [sum_product, sum_mul_sum]
  · -- covering of every label
    intro b hb
    obtain ⟨θ, -, rfl⟩ := mem_image.mp hb
    obtain ⟨S, hS, hcovθ⟩ := hcov θ
    refine ⟨S, hS, fun z _ hzb => ?_⟩
    obtain ⟨q, hq, hqe⟩ := mem_image.mp hzb
    simp only [img, Prod.mk.injEq] at hqe
    obtain ⟨hqz, hqb⟩ := hqe
    have hθ : q.2 = θ := enc_inj hqb
    obtain ⟨c, hc, hcle⟩ := hcovθ q.1 (by rw [← hθ]; exact (mem_filter.mp hq).2)
    refine ⟨c, hc, ?_⟩
    rw [← hqz, pt0, pt1, aB_enc]
    exact hcle

end Adapter

section BlockLaw

variable {Pt : Type u} {Lb : Type v} [Fintype Pt] [Fintype Lb]

/-- The point marginal of a finite pair law. -/
def pointMarginal (π : Pt → Lb → ℝ) (P : Pt) : ℝ := ∑ θ, π P θ

/-- The label marginal of a finite pair law. -/
def labelMarginal (π : Pt → Lb → ℝ) (θ : Lb) : ℝ := ∑ P, π P θ

theorem labelMarginal_nonneg {π : Pt → Lb → ℝ} (hπ : ∀ P θ, 0 ≤ π P θ) (θ : Lb) :
    0 ≤ labelMarginal π θ := sum_nonneg fun P _ => hπ P θ

theorem pointMarginal_nonneg {π : Pt → Lb → ℝ} (hπ : ∀ P θ, 0 ≤ π P θ) (P : Pt) :
    0 ≤ pointMarginal π P := sum_nonneg fun θ _ => hπ P θ

theorem sum_labelMarginal {π : Pt → Lb → ℝ} (h1 : ∑ P, ∑ θ, π P θ = 1) :
    ∑ θ, labelMarginal π θ = 1 := by
  rw [← h1]; unfold labelMarginal; exact sum_comm

/-- The incidences seen by an independently sampled second label.  If the
joint law is at most `K` times the product of its marginals, then for every
point law carried by points of positive marginal, the incidences of the pair
law have product mass at least `1/K`. -/
theorem blockLaw_retained_mass (π : Pt → Lb → ℝ) (hπ : ∀ P θ, 0 ≤ π P θ)
    {K : ℝ} (hK : 0 < K)
    (hpair : ∀ P θ, π P θ ≤ K * pointMarginal π P * labelMarginal π θ)
    (ν : Pt → ℝ) (hν : ∀ P, 0 ≤ ν P) (hν1 : ∑ P, ν P = 1)
    (hsupp : ∀ P, 0 < ν P → 0 < pointMarginal π P) :
    1 / K ≤ ∑ P, ∑ θ,
      (if 0 < ν P ∧ 0 < π P θ then ν P * labelMarginal π θ else 0) := by
  classical
  have hrow : ∀ P, ν P / K ≤ ∑ θ,
      (if 0 < ν P ∧ 0 < π P θ then ν P * labelMarginal π θ else 0) := by
    intro P
    by_cases hP : 0 < ν P
    · have hμ := hsupp P hP
      have hterm : ∀ θ, ν P * (π P θ / (K * pointMarginal π P)) ≤
          (if 0 < ν P ∧ 0 < π P θ then ν P * labelMarginal π θ else 0) := by
        intro θ
        by_cases hθ : 0 < π P θ
        · rw [if_pos (show 0 < ν P ∧ 0 < π P θ from ⟨hP, hθ⟩)]
          refine mul_le_mul_of_nonneg_left ?_ hP.le
          rw [div_le_iff₀ (mul_pos hK hμ)]
          calc π P θ ≤ K * pointMarginal π P * labelMarginal π θ := hpair P θ
            _ = labelMarginal π θ * (K * pointMarginal π P) := by ring
        · rw [if_neg (fun h => hθ h.2)]
          have : π P θ = 0 := le_antisymm (not_lt.mp hθ) (hπ P θ)
          simp [this]
      calc ν P / K = ν P * (∑ θ, π P θ / (K * pointMarginal π P)) := by
            rw [← sum_div]
            change ν P / K = ν P * (pointMarginal π P / (K * pointMarginal π P))
            field_simp
        _ = ∑ θ, ν P * (π P θ / (K * pointMarginal π P)) := by rw [mul_sum]
        _ ≤ _ := sum_le_sum fun θ _ => hterm θ
    · have h0 : ν P = 0 := le_antisymm (not_lt.mp hP) (hν P)
      simp [h0]
  calc 1 / K = ∑ P, ν P / K := by rw [← sum_div, hν1]
    _ ≤ _ := sum_le_sum fun P _ => hrow P

/-- The projection test for a finite pair law.  The second label is sampled
independently given the point; its incidences with a point law carried by
positive points are those of the pair law. -/
theorem blockLaw_projection_test (H : ProjectionHypothesis)
    {d s α : ℝ} (hd : 0 < d) (hd2 : d ≤ 2) (hs : 0 < s) (hs1 : s ≤ 1) (hα : 0 < α) :
    ∃ η ρ₁ : ℝ, 0 < η ∧ 0 < ρ₁ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₁ →
      ∀ (Pt : Type u) (Lb : Type v) [Fintype Pt] [Fintype Lb]
        (π : Pt → Lb → ℝ) (K : ℝ) (ν x y : Pt → ℝ) (a : Lb → ℝ) (M : ℕ),
      (∀ P θ, 0 ≤ π P θ) → ∑ P, ∑ θ, π P θ = 1 → 0 < K → K ≤ ρ ^ (-η) →
      (∀ P θ, π P θ ≤ K * pointMarginal π P * labelMarginal π θ) →
      (∀ P, 0 ≤ ν P) → ∑ P, ν P = 1 → (∀ P, 0 < ν P → 0 < pointMarginal π P) →
      (∀ P, |x P| ≤ 1 ∧ |y P| ≤ 1) → (∀ θ, |a θ| ≤ 1) →
      (∀ z₀ z₁ r : ℝ, ρ ≤ r → r ≤ 1 →
        ∑ P ∈ univ.filter (fun P => |x P - z₀| ≤ r ∧ |y P - z₁| ≤ r), ν P ≤
          ρ ^ (-η) * r ^ d) →
      (∀ t r : ℝ, ρ ≤ r → r ≤ 1 →
        ∑ θ ∈ univ.filter (fun θ => |a θ - t| ≤ r), labelMarginal π θ ≤
          ρ ^ (-η) * r ^ s) →
      (∀ θ, ∃ S : Finset ℝ, S.card ≤ M ∧
        ∀ P, 0 < ν P → 0 < π P θ → ∃ c ∈ S, |y P - a θ * x P - c| ≤ ρ) →
      ρ ^ (-(min 1 (min d ((d + s) / 2))) + α) ≤ (M : ℝ) := by
  obtain ⟨η, ρ₁, hη, hρ₁, Hρ⟩ := projection_finite_types.{u, v} H hd hd2 hs hs1 hα
  refine ⟨η, ρ₁, hη, hρ₁, ?_⟩
  intro ρ hρ hρρ₁ Pt Lb _ _ π K ν x y a M hπ hπ1 hK hKρ hpair hν hν1 hsupp hxy ha hfx hfa hcov
  classical
  refine Hρ ρ hρ hρρ₁ Pt Lb ν x y (labelMarginal π) a (fun P θ => 0 < ν P ∧ 0 < π P θ) M
    hν hν1 hxy (labelMarginal_nonneg hπ) (sum_labelMarginal hπ1) ha hfx hfa ?_
    (fun θ => ?_)
  · refine le_trans ?_ (blockLaw_retained_mass π hπ hK hpair ν hν hν1 hsupp)
    rw [one_div, ← Real.rpow_neg_one K]
    calc ρ ^ η = (ρ ^ (-η)) ^ (-1 : ℝ) := by
          rw [← Real.rpow_mul hρ.le]; ring_nf
      _ ≤ K ^ (-1 : ℝ) := by
          exact Real.rpow_le_rpow_of_nonpos hK hKρ (by norm_num)
  · obtain ⟨S, hS, hc⟩ := hcov θ
    exact ⟨S, hS, fun P hP => hc P hP.1 hP.2⟩

/-- Comparing PROJ's lower bound with an upper bound on the number of projected
cells: the exponent of the projected cells is at least PROJ's exponent, up to
the two losses. -/
theorem exponent_of_cell_bounds {ρ q α t κ M : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hlow : ρ ^ (-q + α) ≤ M) (hup : M ≤ ρ ^ (-t - κ)) : q ≤ t + α + κ := by
  have h := hlow.trans hup
  by_contra hcon
  push Not at hcon
  have : ρ ^ (-t - κ) < ρ ^ (-q + α) :=
    Real.rpow_lt_rpow_of_exponent_gt hρ hρ1 (by linarith)
  exact absurd h (not_le.mpr this)

end BlockLaw

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile.FiniteBlocks
