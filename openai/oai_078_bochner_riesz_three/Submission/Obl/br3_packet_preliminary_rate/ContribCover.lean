import Submission.Obl.br3_packet_preliminary_rate.ContribGeometry
import Submission.Obl.br3_packet_preliminary_rate.Tags

/-! A finite root aperture cover for every contributor relation. -/

namespace Submission.Obl.br3_packet_preliminary_rate

namespace Tags

/-- Two clipped rounded coordinates of a point in an oriented rectangle. -/
noncomputable def pointTag (M : ℕ) (U : E2 →ₗᵢ[ℝ] E2) (z : E2)
    (w₀ w₁ : ℝ) (v : E2) : Fin (2 * M + 1) × Fin (2 * M + 1) :=
  (encIdx M (roundIdx w₀ ((U (v - z)) 0)), encIdx M (roundIdx w₁ ((U (v - z)) 1)))

/-- The center of one rectangle of the finite cover. -/
noncomputable def tagCenter (M : ℕ) (U : E2 →ₗᵢ[ℝ] E2) (z : E2)
    (w₀ w₁ : ℝ) (j : Fin (2 * M + 1) × Fin (2 * M + 1)) : E2 :=
  shiftCenter U z (2 * w₀ * decIdx M j.1) (2 * w₁ * decIdx M j.2)

/-- The clipped tag is exact for every point of the enlarged rectangle. -/
theorem mem_tagged_rect {M : ℕ} (U : E2 →ₗᵢ[ℝ] E2) (z v : E2) {w₀ w₁ : ℝ}
    (hw₀ : 0 < w₀) (hw₁ : 0 < w₁)
    (hv : InRect U z ((M : ℝ) * w₀) ((M : ℝ) * w₁) v) :
    InRect U (tagCenter M U z w₀ w₁ (pointTag M U z w₀ w₁ v)) w₀ w₁ v := by
  obtain ⟨hmem, h₀, h₁⟩ := mem_shifted_rect U z v hw₀ hw₁ hv.1 hv.2
  have hk₀ : |roundIdx w₀ ((U (v - z)) 0)| ≤ (M : ℤ) := by exact_mod_cast h₀
  have hk₁ : |roundIdx w₁ ((U (v - z)) 1)| ≤ (M : ℤ) := by exact_mod_cast h₁
  simpa only [InRect, tagCenter, pointTag, decIdx_encIdx hk₀, decIdx_encIdx hk₁]
    using hmem

/-- The four grid coordinates needed for a pair of root rectangles. -/
abbrev CoverAlphabet (M : ℕ) :=
  (Fin (2 * M + 1) × Fin (2 * M + 1)) × (Fin (2 * M + 1) × Fin (2 * M + 1))

/-- Encoding the four coordinates in one finite alphabet. -/
noncomputable def coverEncoding (M : ℕ) : CoverAlphabet M ≃ Fin ((2 * M + 1) ^ 4) :=
  (Fintype.equivFin _).trans (finCongr (by
    simp only [CoverAlphabet, Fintype.card_prod, Fintype.card_fin]
    ring))

end Tags

namespace PacketSystem

variable {S : PacketSystem} {B : ClassBounds}

/-- Every contributor relation admits a root cover with a fixed number of labels, and
with the original aperture widths and orientation. The tag depends only on the atom and
the aperture, not on the contributing observation. -/
theorem exists_contrib_cover (hS : S.InClass B) (ht : 0 ≤ S.t) {r : ℝ} (hr : 0 ≤ r)
    {k : ℕ} (D : Fin k → Aperture) :
    let M := ⌈2 * r + 7⌉₊
    ∃ tag : Fin S.n → Fin k → Fin ((2 * M + 1) ^ 4),
      ∃ zr wr : Fin k × Fin ((2 * M + 1) ^ 4) → E2,
        ∀ (O : Fin S.m) (j : Fin k) (i : Fin S.n),
          S.Admissible (D j) → S.Compat O (D j) → i ∈ S.contrib r (S.coarse O) →
          InRect (D j).U (zr (j, tag i j)) (S.ε ^ (D j).b) (S.ε ^ (D j).a) (S.V i) ∧
          InRect (D j).U (wr (j, tag i j)) (S.ε ^ (D j).b) (S.ε ^ (D j).a) (S.X i) := by
  classical
  dsimp only
  let M := ⌈2 * r + 7⌉₊
  let base (j : Fin k) := (D j).w + ((1 : ℝ) / 2 - S.boxCenter (D j).k) • (D j).z
  let raw (i : Fin S.n) (j : Fin k) : Tags.CoverAlphabet M :=
    (Tags.pointTag M (D j).U (D j).z (S.ε ^ (D j).b) (S.ε ^ (D j).a) (S.V i),
      Tags.pointTag M (D j).U (base j) (S.ε ^ (D j).b) (S.ε ^ (D j).a) (S.X i))
  let tag (i : Fin S.n) (j : Fin k) := Tags.coverEncoding M (raw i j)
  let zr (x : Fin k × Fin ((2 * M + 1) ^ 4)) :=
    Tags.tagCenter M (D x.1).U (D x.1).z (S.ε ^ (D x.1).b) (S.ε ^ (D x.1).a)
      ((Tags.coverEncoding M).symm x.2).1
  let wr (x : Fin k × Fin ((2 * M + 1) ^ 4)) :=
    Tags.tagCenter M (D x.1).U (base x.1) (S.ε ^ (D x.1).b) (S.ε ^ (D x.1).a)
      ((Tags.coverEncoding M).symm x.2).2
  refine ⟨tag, zr, wr, ?_⟩
  intro O j i hadm hcomp hi
  have hgeo := contrib_mem_enlarged_rect hS ht hadm hcomp hr hi
  have hcM : 2 * r + 7 ≤ (M : ℝ) := Nat.le_ceil _
  have hw₀ : 0 < S.ε ^ (D j).b := Real.rpow_pos_of_pos hS.1 _
  have hw₁ : 0 < S.ε ^ (D j).a := Real.rpow_pos_of_pos hS.1 _
  have hv : InRect (D j).U (D j).z ((M : ℝ) * S.ε ^ (D j).b)
      ((M : ℝ) * S.ε ^ (D j).a) (S.V i) :=
    ⟨hgeo.1.1.trans (mul_le_mul_of_nonneg_right hcM hw₀.le),
      hgeo.1.2.trans (mul_le_mul_of_nonneg_right hcM hw₁.le)⟩
  have hx : InRect (D j).U (base j) ((M : ℝ) * S.ε ^ (D j).b)
      ((M : ℝ) * S.ε ^ (D j).a) (S.X i) :=
    ⟨hgeo.2.1.trans (mul_le_mul_of_nonneg_right hcM hw₀.le),
      hgeo.2.2.trans (mul_le_mul_of_nonneg_right hcM hw₁.le)⟩
  dsimp only [zr, wr, tag]
  simp only [Equiv.symm_apply_apply]
  exact ⟨Tags.mem_tagged_rect _ _ _ hw₀ hw₁ hv, Tags.mem_tagged_rect _ _ _ hw₀ hw₁ hx⟩

end PacketSystem

end Submission.Obl.br3_packet_preliminary_rate
