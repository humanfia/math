/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/Duality.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Config
import Submission.Lib.BR3SparseDegrees.Layers

/-!
# An actual incidence graph and its reflected dual configuration

The point and fibre population bounds in this file are explicit inputs.
No bound on reverse fibres is inferred from the point Frostman bound alone.
-/

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning
namespace Duality

open Finset
open scoped BigOperators
open Submission.Lib.BR3Incidence (residual plane_dist_sq)

/-- Reflect the intercept coordinate, for both points and line parameters. -/
noncomputable def reflect (x : Plane) : Plane := WithLp.toLp 2 ![x 0, -x 1]

@[simp] theorem reflect_zero (x : Plane) : reflect x 0 = x 0 := by simp [reflect]
@[simp] theorem reflect_one (x : Plane) : reflect x 1 = -x 1 := by simp [reflect]

@[simp] theorem reflect_reflect (x : Plane) : reflect (reflect x) = x := by
  ext i
  fin_cases i <;> simp

theorem reflect_injective : Function.Injective reflect := by
  intro x y h
  simpa only [reflect_reflect] using congrArg reflect h

@[simp] theorem reflect_dist (x y : Plane) : dist (reflect x) (reflect y) = dist x y := by
  have h₁ := plane_dist_sq (reflect x) (reflect y)
  have h₂ := plane_dist_sq x y
  simp only [reflect_zero, reflect_one] at h₁
  nlinarith [dist_nonneg (x := reflect x) (y := reflect y), dist_nonneg (x := x) (y := y)]

@[simp] theorem reflect_residual (x l : Plane) :
    residual (reflect l) (reflect x) = residual x l := by
  simp only [Submission.Lib.BR3Incidence.residual, reflect_zero, reflect_one]
  ring

theorem reflect_box {x : Plane} (hx : |x 0| ≤ 1 ∧ |x 1| ≤ 1) :
    |reflect x 0| ≤ 1 ∧ |reflect x 1| ≤ 1 := by
  simpa only [reflect_zero, reflect_one, abs_neg] using hx

@[simp] theorem reflect_image_card (S : Finset Plane) :
    (S.image reflect).card = S.card := card_image_of_injective S reflect_injective

/-- Reflection preserves ball populations, including for centres outside the set. -/
theorem reflect_ball_card (S : Finset Plane) (z : Plane) (r : ℝ) :
    ((S.image reflect).filter (fun x => dist x z ≤ r)).card =
      (S.filter (fun x => dist x (reflect z) ≤ r)).card := by
  classical
  have heq : (S.image reflect).filter (fun x => dist x z ≤ r) =
      (S.filter (fun x => dist x (reflect z) ≤ r)).image reflect := by
    rw [filter_image]
    congr 1
    ext x
    simp only [mem_filter]
    rw [← reflect_dist x (reflect z), reflect_reflect]
  rw [heq, reflect_image_card]

/-- Every row with at least `m` entries can be thinned to exactly `m`.
The choice does not change its point set and costs no additional row mass. -/
theorem exists_common_subfibres {X Y : Type*} [DecidableEq Y]
    (Q : Finset X) (V : X → Finset Y) (m : ℕ)
    (hdegree : ∀ l ∈ Q, m ≤ (V l).card) :
    ∃ W : X → Finset Y, ∀ l ∈ Q, W l ⊆ V l ∧ (W l).card = m := by
  classical
  have hchoose (l : X) : ∃ S : Finset Y, l ∈ Q → S ⊆ V l ∧ S.card = m := by
    by_cases hl : l ∈ Q
    · obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq (hdegree l hl)
      exact ⟨S, fun _ => ⟨hS, hcard⟩⟩
    · exact ⟨∅, fun h => (hl h).elim⟩
  choose W hW using hchoose
  exact ⟨W, hW⟩

/-- A separated actual bipartite graph with the stated point and reverse-fibre
populations supplies the original `C` predicate in the reflected dual plane.
The dual line union is contained in the reflection of the original points. -/
theorem cfg_of_graph {δ η σ D : ℝ} (P Q : Finset Plane)
    (V : Plane → Finset Plane) (m : ℕ) (hQ : Q.Nonempty) (hm : 0 < m)
    (hPbox : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hPsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ ≤ dist x y)
    (hQbox : ∀ l ∈ Q, |l 0| ≤ 1 ∧ |l 1| ≤ 1)
    (hQsep : ∀ l ∈ Q, ∀ l' ∈ Q, l ≠ l' → δ ≤ dist l l')
    (hQnc : ∀ (z : Plane) (r : ℝ), δ ≤ r → r ≤ 1 →
      ((Q.filter (fun l => dist l z ≤ r)).card : ℝ) ≤ δ ^ (-η) * r ^ D * Q.card)
    (hVP : ∀ l ∈ Q, V l ⊆ P)
    (hdegree : ∀ l ∈ Q, m ≤ (V l).card)
    (hVnc : ∀ l ∈ Q, ∀ (z : Plane) (r : ℝ), δ ≤ r → r ≤ 1 →
      (((V l).filter (fun x => dist x z ≤ r)).card : ℝ) ≤ δ ^ (-η) * r ^ σ * m)
    (hinc : ∀ l ∈ Q, ∀ x ∈ V l, |residual x l| ≤ δ) :
    ∃ W : Plane → Finset Plane,
      Cfg δ η σ D (Q.image reflect) m W ∧
      (Q.image reflect).biUnion W ⊆ P.image reflect ∧
      ∀ l ∈ Q, W (reflect l) ⊆ (V l).image reflect := by
  classical
  obtain ⟨S, hS⟩ := exists_common_subfibres Q V m hdegree
  let W : Plane → Finset Plane := fun l => (S (reflect l)).image reflect
  have hW (l : Plane) : W (reflect l) = (S l).image reflect := by
    simp only [W, reflect_reflect]
  have hcfg : Cfg δ η σ D (Q.image reflect) m W := by
    refine ⟨hQ.image reflect, ?_, ?_, ?_, hm, ?_⟩
    · intro l hl
      obtain ⟨l₀, hl₀, rfl⟩ := mem_image.mp hl
      exact reflect_box (hQbox l₀ hl₀)
    · intro l hl l' hl' hne
      obtain ⟨l₀, hl₀, rfl⟩ := mem_image.mp hl
      obtain ⟨l₁, hl₁, rfl⟩ := mem_image.mp hl'
      rw [reflect_dist]
      exact hQsep l₀ hl₀ l₁ hl₁ (fun heq => hne (congrArg reflect heq))
    · intro z r hδr hr1
      rw [reflect_ball_card, reflect_image_card]
      exact hQnc (reflect z) r hδr hr1
    · intro l hl
      obtain ⟨l₀, hl₀, rfl⟩ := mem_image.mp hl
      rw [hW]
      refine ⟨by rw [reflect_image_card, (hS l₀ hl₀).2], ?_, ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨x₀, hx₀, rfl⟩ := mem_image.mp hx
        exact reflect_box (hPbox x₀ (hVP l₀ hl₀ ((hS l₀ hl₀).1 hx₀)))
      · intro x hx y hy hne
        obtain ⟨x₀, hx₀, rfl⟩ := mem_image.mp hx
        obtain ⟨y₀, hy₀, rfl⟩ := mem_image.mp hy
        rw [reflect_dist]
        exact hPsep x₀ (hVP l₀ hl₀ ((hS l₀ hl₀).1 hx₀)) y₀
          (hVP l₀ hl₀ ((hS l₀ hl₀).1 hy₀)) (fun heq => hne (congrArg reflect heq))
      · intro z r hδr hr1
        rw [reflect_ball_card, reflect_image_card, (hS l₀ hl₀).2]
        exact (Nat.cast_le.mpr (card_le_card
          (filter_subset_filter _ (hS l₀ hl₀).1))).trans (hVnc l₀ hl₀ (reflect z) r hδr hr1)
      · intro x hx
        obtain ⟨x₀, hx₀, rfl⟩ := mem_image.mp hx
        change |residual (reflect l₀) (reflect x₀)| ≤ δ
        rw [reflect_residual]
        exact hinc l₀ hl₀ x₀ ((hS l₀ hl₀).1 hx₀)
  refine ⟨W, hcfg, ?_, ?_⟩
  · intro x hx
    obtain ⟨l, hl, hx⟩ := mem_biUnion.mp hx
    obtain ⟨l₀, hl₀, rfl⟩ := mem_image.mp hl
    rw [hW] at hx
    exact image_subset_image ((hS l₀ hl₀).1.trans (hVP l₀ hl₀)) hx
  · intro l hl
    rw [hW]
    exact image_subset_image (hS l hl).1

/-- A degree layer converts an original-normalized edge-population bound
into a normalized point-population bound. The layer count and degree-ratio
loss remain explicit. -/
theorem nc_of_degree_mass {X : Type*} (Q : Finset Plane) (V : Plane → Finset X)
    {δ D A I K q : ℝ} {J : ℕ} (hδ : 0 < δ) (hA : 0 ≤ A) (hK : 0 < K)
    (_hq : 0 < q)
    (hdegree : ∀ l ∈ Q, K ≤ ((V l).card : ℝ) ∧ ((V l).card : ℝ) ≤ K / q)
    (hmass : I ≤ (J : ℝ) * ∑ l ∈ Q, ((V l).card : ℝ))
    (hballs : ∀ (z : Plane) (r : ℝ), δ ≤ r → r ≤ 1 →
      (∑ l ∈ Q.filter (fun l => dist l z ≤ r), ((V l).card : ℝ)) ≤ A * r ^ D * I) :
    ∀ (z : Plane) (r : ℝ), δ ≤ r → r ≤ 1 →
      ((Q.filter (fun l => dist l z ≤ r)).card : ℝ) ≤
        (A * J / q) * r ^ D * Q.card := by
  classical
  have htotal : I ≤ (J : ℝ) * (K / q * Q.card) := by
    calc
      _ ≤ _ := hmass
      _ ≤ (J : ℝ) * ∑ _l ∈ Q, K / q :=
        mul_le_mul_of_nonneg_left (sum_le_sum (fun l hl => (hdegree l hl).2))
          (Nat.cast_nonneg _)
      _ = _ := by simp [mul_comm]
  intro z r hδr hr1
  apply (mul_le_mul_iff_right₀ hK).mp
  calc
    K * ((Q.filter (fun l => dist l z ≤ r)).card : ℝ) =
        ∑ _l ∈ Q.filter (fun l => dist l z ≤ r), K := by simp [mul_comm]
    _ ≤ ∑ l ∈ Q.filter (fun l => dist l z ≤ r), ((V l).card : ℝ) :=
      sum_le_sum (fun l hl => (hdegree l (mem_filter.mp hl).1).1)
    _ ≤ A * r ^ D * I := hballs z r hδr hr1
    _ ≤ A * r ^ D * ((J : ℝ) * (K / q * Q.card)) :=
      mul_le_mul_of_nonneg_left htotal (mul_nonneg hA (Real.rpow_nonneg (hδ.trans_le hδr).le _))
    _ = K * ((A * J / q) * r ^ D * Q.card) := by ring

/-- Normalize a layer of reverse degrees to the exact natural degree required
by `C`. The graph's retained incidence mass determines the point normalization;
the reverse-fibre bounds retain their own geometric hypothesis. -/
theorem cfg_of_degree_layer {δ η σ D A I K q : ℝ} {J : ℕ}
    (hδ : 0 < δ) (hA : 0 ≤ A) (hK : 0 < K) (hq : 0 < q)
    (P Q : Finset Plane) (V : Plane → Finset Plane) (hQ : Q.Nonempty)
    (hPbox : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hPsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ ≤ dist x y)
    (hQbox : ∀ l ∈ Q, |l 0| ≤ 1 ∧ |l 1| ≤ 1)
    (hQsep : ∀ l ∈ Q, ∀ l' ∈ Q, l ≠ l' → δ ≤ dist l l')
    (hVP : ∀ l ∈ Q, V l ⊆ P)
    (hdegree : ∀ l ∈ Q, K ≤ ((V l).card : ℝ) ∧ ((V l).card : ℝ) ≤ K / q)
    (hmass : I ≤ (J : ℝ) * ∑ l ∈ Q, ((V l).card : ℝ))
    (hballs : ∀ (z : Plane) (r : ℝ), δ ≤ r → r ≤ 1 →
      (∑ l ∈ Q.filter (fun l => dist l z ≤ r), ((V l).card : ℝ)) ≤ A * r ^ D * I)
    (hbudget : A * J / q ≤ δ ^ (-η))
    (hVnc : ∀ l ∈ Q, ∀ (z : Plane) (r : ℝ), δ ≤ r → r ≤ 1 →
      (((V l).filter (fun x => dist x z ≤ r)).card : ℝ) ≤ δ ^ (-η) * r ^ σ * K)
    (hinc : ∀ l ∈ Q, ∀ x ∈ V l, |residual x l| ≤ δ) :
    ∃ (m : ℕ) (W : Plane → Finset Plane),
      0 < m ∧ K ≤ (m : ℝ) ∧ (m : ℝ) ≤ K / q ∧
      Cfg δ η σ D (Q.image reflect) m W ∧
      (Q.image reflect).biUnion W ⊆ P.image reflect ∧
      ∀ l ∈ Q, W (reflect l) ⊆ (V l).image reflect := by
  classical
  let m := Nat.ceil K
  have hm : 0 < m := Nat.ceil_pos.mpr hK
  have hKm : K ≤ (m : ℝ) := Nat.le_ceil K
  have hdegreeM : ∀ l ∈ Q, m ≤ (V l).card := by
    intro l hl
    exact Nat.ceil_le.mpr (hdegree l hl).1
  have hmK : (m : ℝ) ≤ K / q := by
    obtain ⟨l, hl⟩ := hQ
    exact (Nat.cast_le.mpr (hdegreeM l hl)).trans (hdegree l hl).2
  have hQnc := nc_of_degree_mass Q V hδ hA hK hq hdegree hmass hballs
  obtain ⟨W, hcfg, hU, hW⟩ := cfg_of_graph P Q V m hQ hm
    hPbox hPsep hQbox hQsep
    (fun z r hδr hr1 => (hQnc z r hδr hr1).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg (hδ.trans_le hδr).le _))
        (Nat.cast_nonneg _)))
    hVP hdegreeM (fun l hl z r hδr hr1 => (hVnc l hl z r hδr hr1).trans
      (mul_le_mul_of_nonneg_left hKm (mul_nonneg (Real.rpow_nonneg hδ.le _)
        (Real.rpow_nonneg (hδ.trans_le hδr).le _)))) hinc
  exact ⟨m, W, hm, hKm, hmK, hcfg, hU, hW⟩

/-- Applying any supplied dual incidence estimate to the actual graph above
gives a bound in terms of the original point cardinality. -/
theorem bound_of_dual_cfg {δ η σ D b α c : ℝ} {P Q : Finset Plane}
    {m : ℕ} {W : Plane → Finset Plane}
    (hcfg : Cfg δ η σ D Q m W)
    (hunion : Q.biUnion W ⊆ P.image reflect)
    (hbound : ∀ (Q' : Finset Plane) (m' : ℕ) (W' : Plane → Finset Plane),
      Cfg δ η σ D Q' m' W' →
        c * δ ^ (-b + α) * m' ≤ ((Q'.biUnion W').card : ℝ)) :
    c * δ ^ (-b + α) * m ≤ (P.card : ℝ) := by
  exact (hbound Q m W hcfg).trans
    (by exact_mod_cast (card_le_card hunion).trans_eq (reflect_image_card P))

/-- The dual exponent is transferred unchanged to the original line-union
bound. In particular, an exponent merely larger than the reverse degree
exponent is not enough: it must beat the desired original exponent. -/
theorem original_bound_of_dual {p m u K C a B : ℝ}
    (hp : 0 < p) (hu : 0 ≤ u) (hC : 0 ≤ C) (hB : 0 < B)
    (hdegree : a * p * m ≤ B * K * u) (hdual : C * K ≤ p) :
    (C * a / B) * m ≤ u := by
  apply (mul_le_mul_iff_right₀ hp).mp
  apply (mul_le_mul_iff_right₀ hB).mp
  calc
    B * (p * ((C * a / B) * m)) = C * (a * p * m) := by field_simp
    _ ≤ C * (B * K * u) := mul_le_mul_of_nonneg_left hdegree hC
    _ = B * u * (C * K) := by ring
    _ ≤ B * u * p := mul_le_mul_of_nonneg_left hdual (mul_nonneg hB.le hu)
    _ = B * (p * u) := by ring

end Duality
end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
