import Submission.Lib.BR3ScalarExpansion

namespace Submission.Obl.br3_heavy_transverse_projection_grid

open scoped BigOperators

section FiberRefinement
variable {X I : Type*} [Fintype I] [DecidableEq I]
variable {Y : I → Type*} [∀ i, DecidableEq (Y i)]

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_separated_projection_dichotomy.exists_dense_fiber_refinement, obligation o143, Submission/Obl/wz_separated_projection_dichotomy/Refinement.lean:12-70, lib da2150fe199f.
/-- Simultaneous removal of small fibers. The budget for each family of fibers is
its threshold times the number of labels appearing in the original finite set.
This is the finite hypergraph refinement used in Section 8.1.1. -/
theorem exists_dense_fiber_refinement (H : Finset X) (f : ∀ i, X → Y i)
    (t : I → ℝ) (ht : ∀ i, 0 ≤ t i) :
    ∃ S ⊆ H,
      (H.card : ℝ) - ∑ i, t i * ((H.image (f i)).card : ℝ) ≤ (S.card : ℝ) ∧
      ∀ i x, x ∈ S → t i ≤ ((S.filter (fun y => f i y = f i x)).card : ℝ) := by
  classical
  let cost (S : Finset X) : ℝ := ∑ i, t i * ((S.image (f i)).card : ℝ)
  let score (S : Finset X) : ℝ := (S.card : ℝ) - cost S
  obtain ⟨S, hSH, hmax⟩ := H.powerset.exists_max_image score ⟨∅, by simp⟩
  have hSH' : S ⊆ H := Finset.mem_powerset.mp hSH
  have hcost : 0 ≤ cost S := Finset.sum_nonneg fun i _ => mul_nonneg (ht i) (Nat.cast_nonneg _)
  refine ⟨S, hSH', ?_, ?_⟩
  · have hm := hmax H (by simp)
    change score H ≤ score S at hm
    dsimp [score, cost] at hm hcost ⊢
    linarith
  · intro i x hx
    by_contra hsmall
    have hsmall' : ((S.filter (fun y => f i y = f i x)).card : ℝ) < t i :=
      lt_of_not_ge hsmall
    let R := S.filter (fun y => f i y ≠ f i x)
    have hRS : R ⊆ S := Finset.filter_subset _ _
    have hRH : R ⊆ H := hRS.trans hSH'
    have hmaxR : score R ≤ score S := hmax R (Finset.mem_powerset.mpr hRH)
    have himage : R.image (f i) = (S.image (f i)).erase (f i x) := by
      ext a
      simp only [R, Finset.mem_image, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨y, ⟨hy, hne⟩, rfl⟩
        exact ⟨hne, y, hy, rfl⟩
      · rintro ⟨ha, y, hy, rfl⟩
        exact ⟨y, ⟨hy, ha⟩, rfl⟩
    have hximage : f i x ∈ S.image (f i) := Finset.mem_image.mpr ⟨x, hx, rfl⟩
    have hcardi : ((R.image (f i)).card : ℝ) + 1 = ((S.image (f i)).card : ℝ) := by
      rw [himage]
      exact_mod_cast Finset.card_erase_add_one hximage
    have hcostloss : cost R + t i ≤ cost S := by
      have hother :
          ∑ j ∈ Finset.univ.erase i, t j * ((R.image (f j)).card : ℝ) ≤
            ∑ j ∈ Finset.univ.erase i, t j * ((S.image (f j)).card : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        apply mul_le_mul_of_nonneg_left _ (ht j)
        exact_mod_cast Finset.card_le_card (Finset.image_subset_image hRS)
      dsimp [cost]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
        ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      nlinarith
    have hcards : (R.card : ℝ) +
        ((S.filter (fun y => f i y = f i x)).card : ℝ) = (S.card : ℝ) := by
      have hc : R.card + (S.filter (fun y => f i y = f i x)).card = S.card := by
        simpa only [R, not_not] using
          Finset.card_filter_add_card_filter_not (s := S) (fun y => f i y ≠ f i x)
      exact_mod_cast hc
    dsimp [score] at hmaxR
    linarith

end FiberRefinement

/-- Prune two labeled families of fibers simultaneously, accounting for
multiplicity in the original point set rather than only the occupied grid. -/
theorem two_fiber_core {X Y : Type*} [DecidableEq Y]
    (P : Finset X) (f g : X → Y) {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    ∃ Q ⊆ P, (P.card : ℝ) - m * (P.image f).card - n * (P.image g).card ≤ (Q.card : ℝ) ∧
      ∀ x ∈ Q,
        m ≤ ((Q.filter (fun y => f y = f x)).card : ℝ) ∧
        n ≤ ((Q.filter (fun y => g y = g x)).card : ℝ) := by
  classical
  let F : Bool → X → Y := fun b => if b then g else f
  let t : Bool → ℝ := fun b => if b then n else m
  have ht : ∀ b, 0 ≤ t b := by intro b; cases b <;> assumption
  obtain ⟨Q, hQP, hcard, hdegree⟩ := exists_dense_fiber_refinement P F t ht
  refine ⟨Q, hQP, ?_, ?_⟩
  · simp only [Fintype.sum_bool, F, t, Bool.false_eq_true, reduceIte] at hcard
    linarith
  · intro x hx
    exact ⟨hdegree false x hx, hdegree true x hx⟩

/-- A set of occupied labels with heavy point fibers inherits absolute interval
counts from any scalar function within the quantization error. -/
theorem heavy_fiber_interval_count {X : Type*} (P Q : Finset X) (f g : X → ℝ)
    {m δ u r : ℝ} (hQP : Q ⊆ P)
    (hheavy : ∀ x ∈ Q, m ≤ ((Q.filter (fun y => g y = g x)).card : ℝ))
    (hclose : ∀ x ∈ P, |f x - g x| ≤ δ) :
    m * (((Q.image g).filter (fun a => |a - u| ≤ r)).card : ℝ) ≤
      ((P.filter (fun x => |f x - u| ≤ r + δ)).card : ℝ) := by
  classical
  let A := (Q.image g).filter (fun a => |a - u| ≤ r)
  have hmass (a : ℝ) (ha : a ∈ A) : m ≤ ((Q.filter (fun x => g x = a)).card : ℝ) := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ha).1
    exact hheavy x hx
  have hsub : Q.filter (fun x => g x ∈ A) ⊆ P.filter (fun x => |f x - u| ≤ r + δ) := by
    intro x hx
    obtain ⟨hxQ, hxA⟩ := Finset.mem_filter.mp hx
    have hxP := hQP hxQ
    have hlabel : |g x - u| ≤ r := (Finset.mem_filter.mp hxA).2
    refine Finset.mem_filter.mpr ⟨hxP, ?_⟩
    have htri : |f x - u| ≤ |f x - g x| + |g x - u| := by
      have hh := abs_add_le (f x - g x) (g x - u)
      convert hh using 1 <;> congr 1 <;> ring
    linarith [hclose x hxP]
  calc
    _ = ∑ _a ∈ A, m := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ a ∈ A, ((Q.filter (fun x => g x = a)).card : ℝ) :=
      Finset.sum_le_sum (fun a ha => hmass a ha)
    _ = ((Q.filter (fun x => g x ∈ A)).card : ℝ) := by
      rw [← Nat.cast_sum, Finset.sum_card_fiberwise_eq_card_filter]
    _ ≤ _ := by exact_mod_cast Finset.card_le_card hsub

/-- A convenient absolute Frostman bound for a pruned coordinate set. -/
theorem heavy_fiber_marginal_bound {X : Type*} (P Q : Finset X) (f g : X → ℝ)
    {m δ k C : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hk : 0 ≤ k) (hk1 : k ≤ 1)
    (hC : 0 ≤ C) (hQP : Q ⊆ P)
    (hheavy : ∀ x ∈ Q, m ≤ ((Q.filter (fun y => g y = g x)).card : ℝ))
    (hclose : ∀ x ∈ P, |f x - g x| ≤ δ)
    (hnc : ∀ u R : ℝ, δ ≤ R →
      ((P.filter (fun x => |f x - u| ≤ R)).card : ℝ) ≤ C * R ^ k * P.card) :
    ∀ u r : ℝ, δ ≤ r →
      (((Q.image g).filter (fun a => |a - u| ≤ r)).card : ℝ) ≤
        (2 * C * (P.card : ℝ) / m) * r ^ k := by
  classical
  intro u r hδr
  have hr : 0 < r := hδ.trans_le hδr
  have hcount := (heavy_fiber_interval_count P Q f g (u := u) (r := r) hQP hheavy hclose).trans
    (hnc u (r + δ) (by linarith))
  have hpow : (r + δ) ^ k ≤ 2 * r ^ k := by
    calc
      _ ≤ (2 * r) ^ k := Real.rpow_le_rpow (by positivity) (by linarith) hk
      _ = (2 : ℝ) ^ k * r ^ k := Real.mul_rpow (by norm_num) hr.le
      _ ≤ 2 * r ^ k := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr.le _)
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hk1
  apply (mul_le_mul_iff_right₀ hm).mp
  calc
    m * (((Q.image g).filter (fun a => |a - u| ≤ r)).card : ℝ) ≤
        C * (r + δ) ^ k * P.card := hcount
    _ ≤ C * (2 * r ^ k) * P.card := by gcongr
    _ = m * ((2 * C * (P.card : ℝ) / m) * r ^ k) := by field_simp [hm.ne']

/-- Round down to the real grid of mesh `δ`. -/
noncomputable def floorGrid (δ v : ℝ) : ℝ := δ * (Int.floor (v / δ) : ℝ)

theorem floorGrid_error {δ : ℝ} (hδ : 0 < δ) (v : ℝ) : |v - floorGrid δ v| ≤ δ := by
  simpa only [Real.dist_eq, floorGrid] using
    Submission.Lib.BR3ScalarExpansion.dist_floor_bin_le hδ v

theorem floorGrid_image_card_le {X : Type*} (P : Finset X) (f : X → ℝ) (δ : ℝ) :
    (P.image (fun x => floorGrid δ (f x))).card ≤ (P.image (fun x => Int.floor (f x / δ))).card := by
  classical
  have heq : P.image (fun x => floorGrid δ (f x)) =
      (P.image (fun x => Int.floor (f x / δ))).image (fun z : ℤ => δ * (z : ℝ)) := by
    rw [Finset.image_image]
    rfl
  rw [heq]
  exact Finset.card_image_le

/-- Extend normalized scalar counting estimates beyond radius one. -/
theorem scalar_count_all_r {X : Type*} (P : Finset X) (f : X → ℝ)
    {δ k C : ℝ} (hk : 0 ≤ k) (hC : 1 ≤ C)
    (hnc : ∀ u R : ℝ, δ ≤ R → R ≤ 1 →
      ((P.filter (fun x => |f x - u| ≤ R)).card : ℝ) ≤ C * R ^ k * P.card) :
    ∀ u R : ℝ, δ ≤ R →
      ((P.filter (fun x => |f x - u| ≤ R)).card : ℝ) ≤ C * R ^ k * P.card := by
  classical
  intro u R hδR
  by_cases hR : R ≤ 1
  · exact hnc u R hδR hR
  · have hR1 : 1 ≤ R := (lt_of_not_ge hR).le
    have hfactor : 1 ≤ C * R ^ k := one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow hR1 hk)
    exact (show ((P.filter (fun x => |f x - u| ≤ R)).card : ℝ) ≤ P.card by
      exact_mod_cast Finset.card_filter_le P _).trans
        (le_mul_of_one_le_left (Nat.cast_nonneg P.card) hfactor)

/-- Absorb a fixed constant into an available positive power of a small scale. -/
theorem constant_mul_rpow_le {δ β A x y : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hA : A ≤ δ ^ (-β)) (hxy : x + β ≤ y) : A * δ ^ y ≤ δ ^ x := by
  calc
    _ ≤ δ ^ (-β) * δ ^ y := mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hδ.le _)
    _ = δ ^ (y - β) := by rw [← Real.rpow_add hδ]; congr 1; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)

end Submission.Obl.br3_heavy_transverse_projection_grid
