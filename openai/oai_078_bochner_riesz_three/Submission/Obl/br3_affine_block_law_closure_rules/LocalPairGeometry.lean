import Submission.Obl.br3_affine_block_law_closure_rules.LocalPairChart
import Submission.Obl.br3_affine_block_law_closure_rules.FrameGeometry
import Submission.Obl.br3_affine_block_law_closure_rules.ParameterDirections

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset

namespace LocalPairChart

variable {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ ρ κ sep : ℝ}
    {D : GroupedBlockLaw r A s σ ρ κ} {q : Fin D.M → Fin D.M → ℝ} {b : ℕ}
    (L : LocalPairChart D q b sep)

noncomputable def parentGraph : Fin D.M → Fin D.M → ℝ :=
  parentPair q (D.parameterParent b L.anchor)

noncomputable def law : Fin D.M → Fin D.M → ℝ := columnPair L.parentGraph L.pins

noncomputable def x (a : Fin D.M) : ℝ :=
  frameX L.vertical (D.localCoord D.g b L.anchor a) (D.localCoord D.e b L.anchor a)

noncomputable def y (a : Fin D.M) : ℝ :=
  frameY L.vertical (D.localCoord D.g b L.anchor a) (D.localCoord D.e b L.anchor a)

noncomputable def rawU (k : Fin D.M) : ℝ := frameX L.vertical
  (D.g k - D.parameterCorner D.g b L.anchor) (D.e k - D.parameterCorner D.e b L.anchor)

noncomputable def rawV (k : Fin D.M) : ℝ := frameY L.vertical
  (D.g k - D.parameterCorner D.g b L.anchor) (D.e k - D.parameterCorner D.e b L.anchor)

noncomputable def u (k : Fin D.M) : ℝ := if k ∈ L.pins then L.rawU k else 1
noncomputable def v (k : Fin D.M) : ℝ := if k ∈ L.pins then L.rawV k else 0
noncomputable def slope (k : Fin D.M) : ℝ := L.v k / L.u k

theorem parentGraph_nonneg (hq : ∀ a k, 0 ≤ q a k) (a k : Fin D.M) :
    0 ≤ L.parentGraph a k := parentPair_nonneg q hq _ a k

theorem law_nonneg (hq : ∀ a k, 0 ≤ q a k) (a k : Fin D.M) : 0 ≤ L.law a k :=
  parentPair_nonneg (fun k a => L.parentGraph a k) (fun k a => L.parentGraph_nonneg hq a k) _ k a

theorem law_total : ∑ a, ∑ k, L.law a k = 1 :=
  columnPair_total L.parentGraph L.pins (by
    have h := L.mass_lower
    change 1 / 4 ≤ ∑ a, ∑ k ∈ L.pins, L.parentGraph a k at h
    linarith)

theorem law_le_parent (hq : ∀ a k, 0 ≤ q a k) (a k : Fin D.M) :
    L.law a k ≤ 4 * L.parentGraph a k :=
  columnPair_le_four L.parentGraph (L.parentGraph_nonneg hq) L.pins L.mass_lower a k

theorem law_support (hq : ∀ a k, 0 ≤ q a k) {a k : Fin D.M} (h : 0 < L.law a k) :
    k ∈ L.pins ∧ a ∈ D.parameterParent b L.anchor ∧ 0 < q a k := by
  obtain ⟨hk, hp⟩ := parentPair_support (fun k a => L.parentGraph a k)
    (fun k a => L.parentGraph_nonneg hq a k) L.pins k a h
  obtain ⟨ha, hqak⟩ := parentPair_support q hq _ a k hp
  exact ⟨hk, ha, hqak⟩

theorem law_pos {a k : Fin D.M} (ha : a ∈ D.parameterParent b L.anchor)
    (hk : k ∈ L.pins) (hqak : 0 < q a k) : 0 < L.law a k := by
  have hmass : 0 < pairMass (fun k a => L.parentGraph a k) L.pins := by
    have h := L.mass_lower
    rw [sum_comm] at h
    change 1 / 4 ≤ pairMass (fun k a => L.parentGraph a k) L.pins at h
    linarith
  change 0 < if k ∈ L.pins then L.parentGraph a k / _ else 0
  rw [ite_eq_left hk]
  apply div_pos _ hmass
  change 0 < if a ∈ D.parameterParent b L.anchor then q a k / _ else 0
  rw [ite_eq_left ha]
  exact div_pos hqak L.current_pos

theorem law_zero_of_pin_not_mem {a k : Fin D.M} (hk : k ∉ L.pins) : L.law a k = 0 := by
  change (if k ∈ L.pins then _ else 0) = 0
  rw [ite_eq_right hk]

theorem law_product (hρ : 0 < ρ) (hq : ∀ a k, 0 ≤ q a k) {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ a k, q a k ≤ C * D.parameterPair a k) (a k : Fin D.M) :
    L.law a k ≤ (4 * C * ρ ^ (-κ)) * D.localLaw b L.anchor a * D.ν k := by
  apply (L.law_le_parent hq a k).trans
  have h := mul_le_mul_of_nonneg_left
    (D.parentPair_product hρ q hC hdom b L.anchor L.original_pos L.reference_heavy a k)
    (by norm_num : (0 : ℝ) ≤ 4)
  simpa only [parentGraph, mul_assoc] using h

theorem xy_bound (a : Fin D.M) : |L.x a| ≤ 1 ∧ |L.y a| ≤ 1 := by
  cases hc : L.vertical
  · simpa only [x, y, hc, frameX, frameY, Bool.false_eq_true, ite_false] using
      D.local_point_bound b L.anchor a
  · simpa only [x, y, hc, frameX, frameY, ite_true] using
      (D.local_point_bound b L.anchor a).symm

theorem u_lower (hsep1 : sep ≤ 1) (k : Fin D.M) : sep ≤ |L.u k| := by
  unfold u
  split_ifs with hk
  · exact (L.separated k hk).1
  · simpa using hsep1

theorem u_upper (hmesh : 1 / (2 : ℝ) ^ b ≤ 1 / 2) (k : Fin D.M) : |L.u k| ≤ 1 := by
  unfold u rawU
  split_ifs
  · cases hc : L.vertical
    · exact D.corner_displacement_bound D.g (fun k => (D.parameter_bound k).1) b hmesh k L.anchor
    · exact D.corner_displacement_bound D.e (fun k => (D.parameter_bound k).2) b hmesh k L.anchor
  · norm_num

theorem slope_bound (hsep : 0 < sep) (hsep1 : sep ≤ 1) (k : Fin D.M) : |L.slope k| ≤ 1 := by
  have hu0 : 0 < |L.u k| := hsep.trans_le (L.u_lower hsep1 k)
  rw [slope, abs_div, div_le_one hu0]
  by_cases hk : k ∈ L.pins
  · simpa only [u, v, ite_eq_left hk, rawU, rawV] using (L.separated k hk).2
  · simp only [u, v, ite_eq_right hk, abs_zero, abs_one, zero_le_one]

/-- At every positive graph edge the guarded local frame records exactly
the original projective direction, with its full pin label unchanged. -/
theorem code_identity (hq : ∀ a k, 0 ≤ q a k) {a k : Fin D.M}
    (h : 0 < L.law a k) (c : ℕ) :
    ProjectiveDirection.dyadicCode c (directionInFrame L.vertical
      (L.u k - (1 / (2 : ℝ) ^ b) * L.x a)
      (L.v k - (1 / (2 : ℝ) ^ b) * L.y a)) = D.directionCode c k a := by
  obtain ⟨hk, ha, _⟩ := L.law_support hq h
  have hg := D.localCoord_identity D.g b L.anchor a ha
  have he := D.localCoord_identity D.e b L.anchor a ha
  rw [D.directionCode_symm c k a]
  unfold u v
  rw [ite_eq_left hk, ite_eq_left hk]
  unfold rawU rawV x y
  cases hc : L.vertical <;>
    simp only [hc, frameX, frameY, directionInFrame, ite_true, Bool.false_eq_true, ite_false]
  · unfold GroupedBlockLaw.directionCode
    congr 2 <;> linarith
  · unfold GroupedBlockLaw.directionCode
    congr 2 <;> linarith

theorem point_cap (ht : r 1 = r 2) (hρ : 0 < ρ) (hs : 0 ≤ s) (J : ℕ)
    (hJ : ρ * 2 ^ (b + J) ≤ 1) (z₀ z₁ R : ℝ)
    (hR : 1 / (2 : ℝ) ^ J ≤ R) (hR1 : R ≤ 1) :
    ∑ a ∈ univ.filter (fun a => |L.x a - z₀| ≤ R ∧ |L.y a - z₁| ≤ R),
      D.localLaw b L.anchor a ≤ (9 * 2 ^ s * ρ ^ (-κ)) * R ^ s := by
  cases hc : L.vertical
  · simpa only [x, y, hc, frameX, frameY, Bool.false_eq_true, ite_false] using
      D.localLaw_square_cap ht hρ hs b J hJ L.anchor L.original_pos z₀ z₁ R hR hR1
  · simpa only [x, y, hc, frameX, frameY, ite_true, and_comm] using
      D.localLaw_square_cap ht hρ hs b J hJ L.anchor L.original_pos z₁ z₀ R hR hR1

theorem coarse_count (hq : ∀ a k, 0 ≤ q a k) (hsep : 0 < sep) (hsep1 : sep ≤ 1)
    (hsmall : 2 * (1 / (2 : ℝ) ^ b) ≤ sep) (k : Fin D.M) (S : Finset (Fin D.M))
    (hS : ∀ a ∈ S, 0 < L.law a k) :
    ((S.image (D.directionCode b k)).card : ℝ) ≤ 32 / sep + 4 := by
  have heq : S.image (D.directionCode b k) = S.image (fun a =>
      ProjectiveDirection.dyadicCode b (directionInFrame L.vertical
        (L.u k - (1 / (2 : ℝ) ^ b) * L.x a)
        (L.v k - (1 / (2 : ℝ) ^ b) * L.y a))) := by
    apply image_congr
    intro a ha
    exact (L.code_identity hq (hS a ha) b).symm
  rw [heq]
  exact radial_frame_coarse_code_count S L.vertical L.x L.y (by positivity) hsep hsmall
    (L.u_lower hsep1 k) (L.slope_bound hsep hsep1 k) (fun a _ => L.xy_bound a) b rfl

noncomputable def geometry (hq : ∀ a k, 0 ≤ q a k) (hsep : 0 < sep) (hsep1 : sep ≤ 1)
    {δ : ℝ} (hδ1 : δ ≤ 1) (hsmall : 2 * (1 / (2 : ℝ) ^ b) ≤ sep)
    (herror : 4 * (1 / (2 : ℝ) ^ b) / sep ≤ δ)
    (hmesh : 1 / (2 : ℝ) ^ b ≤ 1 / 2) (c M : ℕ)
    (hfine : 1 / (2 : ℝ) ^ c ≤ 2 * ((1 / (2 : ℝ) ^ b) * δ))
    (p : Fin D.M → Fin D.M → ℝ) (hsupp : ∀ a k, 0 < p a k → 0 < L.law a k)
    (hcount : ∀ k, ((univ.filter (fun a => 0 < p a k)).image (D.directionCode c k)).card ≤ M) :
    RadialGeometry δ p L.x L.y L.slope := by
  apply radialGeometry_inFrame L.vertical p L.x L.y L.u L.v hδ1 (by positivity) hsep
    hsmall herror L.xy_bound (L.u_lower hsep1) (L.u_upper hmesh)
    (L.slope_bound hsep hsep1) c M hfine
  intro k
  have heq : (univ.filter (fun a => 0 < p a k)).image (fun a =>
      ProjectiveDirection.dyadicCode c (directionInFrame L.vertical
        (L.u k - (1 / (2 : ℝ) ^ b) * L.x a)
        (L.v k - (1 / (2 : ℝ) ^ b) * L.y a))) =
      (univ.filter (fun a => 0 < p a k)).image (D.directionCode c k) := by
    apply image_congr
    intro a ha
    exact L.code_identity hq (hsupp a k (mem_filter.mp ha).2) c
  rw [heq]
  exact hcount k

end LocalPairChart

end Submission.Obl.br3_affine_block_law_closure_rules
