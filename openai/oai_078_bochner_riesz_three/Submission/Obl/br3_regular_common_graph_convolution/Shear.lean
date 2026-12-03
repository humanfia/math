/- Adapted from session x0430, o119 branch x0430 (b52190a),
Submission/Obl/br3_abc_regular_multiscale/Shear.lean, within this LOT tree. -/
import Mathlib
import Submission.Obl.br3_regular_common_graph_convolution.Collision

/-!
# Shearing two slopes into an integer collision bound

Let `G` be a finite relation whose first coordinates are `δ`-separated within each
column. Suppose `G` has few integer bins at two slopes `c` and `c'`. Shear by `c`: send
`p` to its `c`-bin `u` and its second coordinate `y`. The `c'`-bin of `p` is then
`u + ⌊(c' - c) * y / δ⌋`, up to one unit. Cauchy-Schwarz therefore bounds `|G|^2`
by twice the number of `c'`-bins of `G` times the number of collisions of
`(u, y) ↦ u + ⌊(c' - c) * y / δ⌋` on the product of the `c`-bins of `G` with any
set containing its second coordinates.

This is the elementary cross-scale ("zooming") step. Two slopes that are both bad
on one dense relation force the `c`-image to absorb the dilate `(c' - c) • B` in the
integer collision sense.
-/

namespace Submission.Obl.br3_regular_common_graph_convolution

open Finset

/-- The integer bin of `p.1 + c * p.2` at resolution `δ`. -/
noncomputable def slopeBin (δ c : ℝ) (p : ℝ × ℝ) : ℤ :=
  ⌊(p.1 + c * p.2) / δ⌋

/-- The sheared label of a point: its `c`-bin together with its second coordinate. -/
noncomputable def shearLabel (δ c : ℝ) (p : ℝ × ℝ) : ℤ × ℝ :=
  (slopeBin δ c p, p.2)

/-- The rounded projection with the slope difference `μ`, on sheared labels. -/
noncomputable def shearProj (δ μ : ℝ) (q : ℤ × ℝ) : ℤ :=
  q.1 + ⌊μ * q.2 / δ⌋

theorem slopeBin_sub_shearProj_mem {δ c c' : ℝ} (hδ : 0 < δ) (p : ℝ × ℝ) :
    slopeBin δ c' p - shearProj δ (c' - c) (shearLabel δ c p) = 0 ∨
      slopeBin δ c' p - shearProj δ (c' - c) (shearLabel δ c p) = 1 := by
  simp only [slopeBin, shearProj, shearLabel]
  have hsplit : (p.1 + c' * p.2) / δ = (p.1 + c * p.2) / δ + (c' - c) * p.2 / δ := by
    field_simp
    ring
  rw [hsplit]
  have h1 := Int.le_floor_add ((p.1 + c * p.2) / δ) ((c' - c) * p.2 / δ)
  -- `⌊a + b⌋ ≤ ⌊a⌋ + ⌊b⌋ + 1` from `⌊a + b⌋ < ⌊a⌋ + ⌊b⌋ + 2`.
  have h3 : ⌊(p.1 + c * p.2) / δ + (c' - c) * p.2 / δ⌋ <
      ⌊(p.1 + c * p.2) / δ⌋ + ⌊(c' - c) * p.2 / δ⌋ + 2 := by
    rw [Int.floor_lt]
    push_cast
    have ha := Int.lt_floor_add_one ((p.1 + c * p.2) / δ)
    have hb := Int.lt_floor_add_one ((c' - c) * p.2 / δ)
    linarith
  omega

/-- Within one column, separated first coordinates make the sheared label injective. -/
theorem shearLabel_injOn {δ c : ℝ} (hδ : 0 < δ) (G : Finset (ℝ × ℝ))
    (hsep : ∀ p ∈ G, ∀ q ∈ G, p.2 = q.2 → p.1 ≠ q.1 → δ ≤ |p.1 - q.1|) :
    Set.InjOn (shearLabel δ c) (G : Set (ℝ × ℝ)) := by
  intro p hp q hq hpq
  simp only [shearLabel, Prod.mk.injEq] at hpq
  obtain ⟨hbin, hy⟩ := hpq
  have hlt := Int.abs_sub_lt_one_of_floor_eq_floor hbin
  rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at hlt
  have hx : p.1 = q.1 := by
    by_contra hne
    have := hsep p hp q hq hy hne
    have hrw : p.1 + c * p.2 - (q.1 + c * q.2) = p.1 - q.1 := by rw [hy]; ring
    rw [hrw] at hlt
    linarith
  exact Prod.ext hx hy

/-- Images under the sheared projection miss the true `c'`-bins by at most one unit,
so there are at most twice as many of them. -/
theorem card_image_shearProj_le {δ c c' : ℝ} (hδ : 0 < δ) (G : Finset (ℝ × ℝ)) :
    ((G.image (shearLabel δ c)).image (shearProj δ (c' - c))).card ≤
      2 * (G.image (slopeBin δ c')).card := by
  classical
  have hsub : (G.image (shearLabel δ c)).image (shearProj δ (c' - c)) ⊆
      G.image (slopeBin δ c') ∪ (G.image (slopeBin δ c')).image (fun z => z - 1) := by
    intro z hz
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hz
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    rcases slopeBin_sub_shearProj_mem (c := c) (c' := c') hδ p with h | h
    · exact mem_union_left _ (mem_image.mpr ⟨p, hp, by omega⟩)
    · refine mem_union_right _ (mem_image.mpr ⟨(slopeBin δ c' p : ℤ),
        mem_image.mpr ⟨p, hp, rfl⟩, ?_⟩)
      show slopeBin δ c' p - 1 = shearProj δ (c' - c) (shearLabel δ c p)
      omega
  calc
    _ ≤ (G.image (slopeBin δ c') ∪ (G.image (slopeBin δ c')).image (fun z => z - 1)).card :=
      card_le_card hsub
    _ ≤ (G.image (slopeBin δ c')).card + ((G.image (slopeBin δ c')).image (fun z => z - 1)).card :=
      card_union_le _ _
    _ ≤ (G.image (slopeBin δ c')).card + (G.image (slopeBin δ c')).card :=
      Nat.add_le_add_left (card_image_le (s := G.image (slopeBin δ c')) (f := fun z : ℤ => z - 1)) _
    _ = 2 * (G.image (slopeBin δ c')).card := by ring

/-- **Shear collision bound.** If the first coordinates of `G` are `δ`-separated in each
column and `B` contains its second coordinates, then
`|G|^2 ≤ 2 * #c'-bins(G) * E`. Here `E` counts ordered pairs in `F × B`, with `F` the
`c`-bins of `G`, that collide under `(u, y) ↦ u + ⌊(c' - c) * y / δ⌋`. -/
theorem card_sq_le_shear_collisions {δ c c' : ℝ} (hδ : 0 < δ)
    (G : Finset (ℝ × ℝ)) (B : Finset ℝ)
    (hB : ∀ p ∈ G, p.2 ∈ B)
    (hsep : ∀ p ∈ G, ∀ q ∈ G, p.2 = q.2 → p.1 ≠ q.1 → δ ≤ |p.1 - q.1|) :
    (G.card : ℝ) ^ 2 ≤ 2 * ((G.image (slopeBin δ c')).card : ℝ) *
      ((((G.image (slopeBin δ c)) ×ˢ B) ×ˢ ((G.image (slopeBin δ c)) ×ˢ B)).filter
        (fun r => shearProj δ (c' - c) r.1 = shearProj δ (c' - c) r.2)).card := by
  classical
  set S := G.image (shearLabel δ c) with hS
  set P := (G.image (slopeBin δ c)) ×ˢ B with hP
  have hcardS : S.card = G.card := card_image_of_injOn (shearLabel_injOn hδ G hsep)
  have hSP : S ⊆ P := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    exact mem_product.mpr ⟨mem_image.mpr ⟨p, hp, rfl⟩, hB p hp⟩
  have hCS := card_sq_le_image_mul_equal_pairs S (shearProj δ (c' - c))
  have himg : ((S.image (shearProj δ (c' - c))).card : ℝ) ≤
      2 * ((G.image (slopeBin δ c')).card : ℝ) := by
    exact_mod_cast card_image_shearProj_le (c := c) (c' := c') hδ G
  have hpairs : (((S.product S).filter
      (fun r => shearProj δ (c' - c) r.1 = shearProj δ (c' - c) r.2)).card : ℝ) ≤
      (((P ×ˢ P).filter
        (fun r => shearProj δ (c' - c) r.1 = shearProj δ (c' - c) r.2)).card : ℝ) := by
    apply Nat.cast_le.mpr
    apply card_le_card
    apply filter_subset_filter
    intro r hr
    rw [product_eq_sprod] at hr
    obtain ⟨h1, h2⟩ := mem_product.mp hr
    exact mem_product.mpr ⟨hSP h1, hSP h2⟩
  rw [hcardS] at hCS
  calc
    (G.card : ℝ) ^ 2 ≤ ((S.image (shearProj δ (c' - c))).card : ℝ) *
        (((S.product S).filter
          (fun r => shearProj δ (c' - c) r.1 = shearProj δ (c' - c) r.2)).card : ℝ) := hCS
    _ ≤ (2 * ((G.image (slopeBin δ c')).card : ℝ)) *
        (((P ×ˢ P).filter
          (fun r => shearProj δ (c' - c) r.1 = shearProj δ (c' - c) r.2)).card : ℝ) := by
      apply mul_le_mul himg hpairs (Nat.cast_nonneg _)
      positivity

/-- Parameter form of the shear bound. If `G ⊆ A ×ˢ B` has density at least `θ` and at
most `K * |A|` bins at each of the slopes `c` and `c'`, then the sheared collision count is
at least `θ^2 * |A| * |B|^2 / (2K)`. -/
theorem shear_collisions_lower {δ c c' θ K : ℝ} (hδ : 0 < δ) (hK : 0 < K)
    (A B : Finset ℝ) (G : Finset (ℝ × ℝ)) (hGAB : G ⊆ A ×ˢ B)
    (hsepA : ∀ x ∈ A, ∀ x' ∈ A, x ≠ x' → δ ≤ |x - x'|)
    (hdense : θ * A.card * B.card ≤ (G.card : ℝ))
    (hθ : 0 ≤ θ)
    (hc' : ((G.image (slopeBin δ c')).card : ℝ) ≤ K * A.card) :
    θ ^ 2 * A.card * (B.card : ℝ) ^ 2 ≤ 2 * K *
      ((((G.image (slopeBin δ c)) ×ˢ B) ×ˢ ((G.image (slopeBin δ c)) ×ˢ B)).filter
        (fun r => shearProj δ (c' - c) r.1 = shearProj δ (c' - c) r.2)).card := by
  classical
  set E := ((((G.image (slopeBin δ c)) ×ˢ B) ×ˢ ((G.image (slopeBin δ c)) ×ˢ B)).filter
        (fun r => shearProj δ (c' - c) r.1 = shearProj δ (c' - c) r.2)).card with hE
  have hB : ∀ p ∈ G, p.2 ∈ B := fun p hp => (mem_product.mp (hGAB hp)).2
  have hsep : ∀ p ∈ G, ∀ q ∈ G, p.2 = q.2 → p.1 ≠ q.1 → δ ≤ |p.1 - q.1| :=
    fun p hp q hq _ hne => hsepA p.1 (mem_product.mp (hGAB hp)).1 q.1
      (mem_product.mp (hGAB hq)).1 hne
  have hmain := card_sq_le_shear_collisions (c := c) (c' := c') hδ G B hB hsep
  rw [← hE] at hmain
  have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have hsq : (θ * A.card * B.card) ^ 2 ≤ (G.card : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdense 2
  have hstep : (θ * A.card * B.card) ^ 2 ≤ 2 * (K * A.card) * E :=
    hsq.trans (hmain.trans (by gcongr))
  rcases hA0.eq_or_lt with hA | hA
  · rw [← hA]; simp only [mul_zero, zero_mul]; positivity
  · have : A.card * (θ ^ 2 * A.card * (B.card : ℝ) ^ 2) ≤ A.card * (2 * K * E) := by
      nlinarith [hstep]
    exact le_of_mul_le_mul_left this hA

end Submission.Obl.br3_regular_common_graph_convolution
