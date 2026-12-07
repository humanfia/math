import Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder.Bounds

namespace Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder

/-- The finite-dimensional vector space of algebraic curvature tensors. -/
def space (n : ℕ) : Submodule ℝ (Tensor n) where
  carrier := {R | Algebraic R}
  zero_mem' := by simp [Algebraic]
  add_mem' := by
    intro R S hR hS
    refine ⟨?_, ?_, ?_⟩
    · intro i j k l
      change R i j k l + S i j k l = -(R j i k l + S j i k l)
      rw [hR.1 i j k l, hS.1 i j k l]
      ring
    · intro i j k l
      change R i j k l + S i j k l = R k l i j + S k l i j
      rw [hR.2.1 i j k l, hS.2.1 i j k l]
    · intro i j k l
      change R i j k l + S i j k l + (R j k i l + S j k i l) +
        (R k i j l + S k i j l) = 0
      linear_combination hR.2.2 i j k l + hS.2.2 i j k l
  smul_mem' := by
    intro a R hR
    refine ⟨?_, ?_, ?_⟩
    · intro i j k l
      change a * R i j k l = -(a * R j i k l)
      rw [hR.1 i j k l]
      ring
    · intro i j k l
      change a * R i j k l = a * R k l i j
      rw [hR.2.1 i j k l]
    · intro i j k l
      change a * R i j k l + a * R j k i l + a * R k i j l = 0
      linear_combination a * hR.2.2 i j k l

/-- The index type of orthonormal two-frames. -/
def Frame (n : ℕ) :=
  {p : Vec n × Vec n // dot p.1 p.1 = 1 ∧ dot p.2 p.2 = 1 ∧ dot p.1 p.2 = 0}

noncomputable def sectionalMap (n : ℕ) : space n →ₗ[ℝ] (Frame n → ℝ) where
  toFun R p := form R.val p.val.1 p.val.2 p.val.1 p.val.2
  map_add' := by
    intro R S
    funext p
    exact form_add R.val S.val _ _ _ _
  map_smul' := by
    intro a R
    funext p
    exact form_smul a R.val _ _ _ _

lemma sectionalMap_ker (n : ℕ) : LinearMap.ker (sectionalMap n) = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro R hR
  apply Subtype.ext
  apply eq_zero_of_sectional_zero R.property
  intro u v hu hv huv
  exact congrFun hR (⟨(u, v), hu, hv, huv⟩ : Frame n)

/-- Uniform bounds on orthonormal sectional curvatures give a bounded set of tensors. -/
lemma bounded_of_sectional_bounds (n : ℕ) (a b : ℝ) :
    Bornology.IsBounded {R : Tensor n | Algebraic R ∧
      ∀ u v : Vec n, dot u u = 1 → dot v v = 1 → dot u v = 0 →
        a ≤ form R u v u v ∧ form R u v u v ≤ b} := by
  let K : Set (Frame n → ℝ) := Set.univ.pi (fun _ => Set.Icc a b)
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  have he := LinearMap.isClosedEmbedding_of_injective (sectionalMap_ker n)
  have hc : IsCompact ((sectionalMap n) ⁻¹' K) := he.isCompact_preimage hK
  have hb := (hc.image (continuous_subtype_val : Continuous (fun R : space n => R.val))).isBounded
  apply hb.subset
  intro R hR
  refine ⟨⟨R, hR.1⟩, ?_, rfl⟩
  intro p _
  exact hR.2 p.val.1 p.val.2 p.property.1 p.property.2.1 p.property.2.2

lemma shifted_remainder_bounded (n : ℕ) (ε δ h : ℝ) (hε : 0 < ε) (hεδ : ε < δ)
    (hδ : δ < 1) (hh : 0 ≤ h) :
    Bornology.IsBounded {R : Tensor n | Algebraic R ∧
      Pinched δ (R + h • round n) ∧ ¬Pinched ε R} := by
  apply (bounded_of_sectional_bounds n (-h) ((1 - δ) * h / (δ - ε))).subset
  intro R hR
  exact ⟨hR.1, sectional_bounds hε hεδ hδ hh hR.2.1 hR.2.2⟩

end Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder
