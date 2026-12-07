-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/SlabGeometry.lean.
-- From this LOT tree, o061/x0175, SlabGeometry.lean at d928aaa.
import Submission.Lib.PolyhedralRegions.Cells

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

open Set LeanEval.KnotTheory Submission.Lib.AffineArrangement

namespace Slab
open Classical

/-- The third affine coordinate and its parallel projections onto horizontal planes. -/
noncomputable def height : R3 →ᵃ[ℝ] ℝ :=
  (EuclideanSpace.proj (2 : Fin 3)).toLinearMap.toAffineMap

noncomputable def vertical : R3 := EuclideanSpace.single 2 1

noncomputable def project (t : ℝ) : R3 →ᵃ[ℝ] R3 :=
  AffineMap.id ℝ R3 + ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight vertical).toAffineMap.comp
    (AffineMap.const ℝ R3 t - height)

theorem project_apply (t : ℝ) (x : R3) : project t x = x + (t - height x) • vertical := rfl

theorem height_project (t : ℝ) (x : R3) : height (project t x) = t := by
  change x 2 + (t - x 2) * (EuclideanSpace.single 2 (1 : ℝ) : R3) 2 = t
  simp

theorem project_self (x : R3) : project (height x) x = x := by simp [project_apply]

theorem project_project (s t : ℝ) (x : R3) : project s (project t x) = project s x := by
  rw [project_apply s (project t x), height_project, project_apply, project_apply, add_assoc,
    ← add_smul, show t - height x + (s - t) = s - height x by ring]

theorem continuous_project : Continuous (fun p : ℝ × R3 => project p.1 p.2) := by
  simp only [project_apply]
  exact continuous_snd.add ((continuous_fst.sub (height.continuous_of_finiteDimensional.comp
    continuous_snd)).smul continuous_const)

/-- Merging two arrangements intersects their cells. -/
noncomputable def merge (T S : Arrangement) : Arrangement where
  forms := T.forms ∪ S.forms
  neg_mem := by
    intro φ hp
    exact Finset.mem_union.mpr ((Finset.mem_union.mp hp).imp T.neg_mem S.neg_mem)

theorem dc_merge {T S : Arrangement} {x y : R3} :
    y ∈ Dc (merge T S) x ↔ y ∈ Dc T x ∧ y ∈ Dc S x := by
  constructor
  · intro h
    exact ⟨fun φ hφ => h φ (Finset.mem_union_left _ hφ), fun φ hφ => h φ (Finset.mem_union_right _ hφ)⟩
  · rintro ⟨ht, hs⟩ φ hφ
    exact (Finset.mem_union.mp hφ).elim (ht φ) (hs φ)

noncomputable def pull (T : Arrangement) (f : R3 →ᵃ[ℝ] R3) : Arrangement where
  forms := T.forms.image (fun φ => φ.comp f)
  neg_mem := by
    intro φ hp
    obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_image.mpr ⟨-ψ, T.neg_mem hψ, rfl⟩

theorem dc_pull {T : Arrangement} {f : R3 →ᵃ[ℝ] R3} {x y : R3} :
    y ∈ Dc (pull T f) x ↔ f y ∈ Dc T (f x) := by
  constructor
  · intro h φ hφ
    exact h (φ.comp f) (Finset.mem_image_of_mem _ hφ)
  · rintro h φ hφ
    obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp hφ
    exact h ψ hψ

theorem sameCell {T : Arrangement} {x y : R3} :
    y ∈ Cc T x ↔ y ∈ Dc T x ∧ x ∈ Dc T y :=
  ⟨fun h => ⟨fun φ hφ => (h φ hφ).mpr, fun φ hφ => (h φ hφ).mp⟩,
    fun ⟨h, h'⟩ φ hφ => ⟨h' φ hφ, h φ hφ⟩⟩

theorem cc_symm {T : Arrangement} {x y : R3} (h : y ∈ Cc T x) : x ∈ Cc T y :=
  fun φ hφ => (h φ hφ).symm

theorem cc_trans {T : Arrangement} {x y z : R3} (h : z ∈ Cc T y) (h' : y ∈ Cc T x) :
    z ∈ Cc T x := fun φ hφ => (h φ hφ).trans (h' φ hφ)

theorem dc_congr {T : Arrangement} {x x' y y' : R3}
    (hx : x' ∈ Cc T x) (hy : y' ∈ Cc T y) : x ∈ Dc T y ↔ x' ∈ Dc T y' :=
  ⟨fun h φ hφ hy' => (hx φ hφ).mpr (h φ hφ ((hy φ hφ).mp hy')),
    fun h φ hφ hy' => (hx φ hφ).mp (h φ hφ ((hy φ hφ).mpr hy'))⟩

theorem cc_merge {T S : Arrangement} {x y : R3} :
    y ∈ Cc (merge T S) x ↔ y ∈ Cc T x ∧ y ∈ Cc S x := by
  simp only [sameCell, dc_merge]
  tauto

theorem cc_pull {T : Arrangement} {f : R3 →ᵃ[ℝ] R3} {x y : R3} :
    y ∈ Cc (pull T f) x ↔ f y ∈ Cc T (f x) := by simp only [sameCell, dc_pull]

noncomputable def levelForm (t : ℝ) := height - AffineMap.const ℝ R3 t

noncomputable def caps (a b : ℝ) := ofForms {levelForm a, levelForm b}

private theorem form_mem_caps {a b c : ℝ} (hc : c = a ∨ c = b) : levelForm c ∈ (caps a b).forms := by
  apply mem_ofForms
  rcases hc with rfl | rfl <;> simp

theorem cap_same_height {a b : ℝ} {x y : R3} (he : height y = height x) :
    y ∈ Cc (caps a b) x := by
  intro φ hφ
  have eq (L : R3 →ᵃ[ℝ] ℝ) (hL : L ∈ ({levelForm a, levelForm b} : Finset _)) : L y = L x := by
    rcases Finset.mem_insert.mp hL with rfl | h
    · change height y - a = height x - a
      rw [he]
    · obtain rfl := Finset.mem_singleton.mp h
      change height y - b = height x - b
      rw [he]
  change φ ∈ ({levelForm a, levelForm b} : Finset _) ∪ _ at hφ
  rcases Finset.mem_union.mp hφ with h | h
  · rw [eq φ h]
  · obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp h
    change 0 ≤ -ψ y ↔ 0 ≤ -ψ x
    rw [eq ψ hψ]

theorem cap_between {a b : ℝ} {x y : R3} (h : y ∈ Dc (caps a b) x)
    (hx : height x ∈ Icc a b) : height y ∈ Icc a b := by
  have ha := h _ (form_mem_caps (Or.inl rfl)) (sub_nonneg.mpr hx.1)
  have hb := h _ ((caps a b).neg_mem (form_mem_caps (Or.inr rfl)))
    (neg_apply_nonneg.mpr (sub_nonpos.mpr hx.2))
  exact ⟨sub_nonneg.mp ha, sub_nonpos.mp (neg_apply_nonneg.mp hb)⟩

theorem cap_eq {a b c : ℝ} {x y : R3} (hc : c = a ∨ c = b) (h : y ∈ Dc (caps a b) x)
    (hx : height x = c) : height y = c := by
  have hm := form_mem_caps hc
  have he : levelForm c x = 0 := sub_eq_zero.mpr hx
  exact sub_eq_zero.mp <| le_antisymm (neg_apply_nonneg.mp
    (h _ ((caps a b).neg_mem hm) (neg_apply_nonneg.mpr he.le))) (h _ hm he.ge)

end Slab

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
