import Submission.Obl.hs304_rational_bicomplex_total_quasiIso.Coordinates

namespace Submission.Obl.hs304_rational_bicomplex_total_quasiIso

open CategoryTheory
open Submission.Lib.HS304BicomplexChains
open Submission.Obl.hs304_bicomplex_total_finite_of_e2.Convergence

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {R : Type} [CommRing R]
variable {K L : Bicomplex (R := R)}

/-- Remove a common leading column of a compatible pair of total chains. -/
lemma lower_relative_column (f : K ⟶ L) (hf : ∀ p, QuasiIso (f.f p))
    (p q : ℕ) (x : Cycle (total K) (p + q))
    (y : (total L).X (p + q + 1))
    (hxy : ((totalMap f).f (p + q)).hom x.val =
      ((total L).d (p + q + 1) (p + q)).hom y)
    (hx : x.val ∈ columnBound K (p + q) (p + 1))
    (hy : y ∈ columnBound L (p + q + 1) (p + 1)) :
    ∃ a : (total K).X (p + q + 1), ∃ b : (total L).X (p + q + 1 + 1),
      x.val - ((total K).d (p + q + 1) (p + q)).hom a ∈
        columnBound K (p + q) p ∧
      y - ((totalMap f).f (p + q + 1)).hom a -
          ((total L).d (p + q + 1 + 1) (p + q + 1)).hom b ∈
        columnBound L (p + q + 1) p := by
  have := hf p
  let s : ℤˣ := (-1) ^ p
  have hxcol := leading_cycle_condition K p q ⟨x.val, hx, x.property⟩
  let xc : Cycle (K.X p) q := mkCycle (K.X p) q
    (s • coordinate K (p + q) p q x.val) (by
      simp only [Units.smul_def, map_zsmul, hxcol, smul_zero])
  have hcol := congrArg (coordinate L (p + q) p q) hxy
  rw [coordinate_map, leading_d L (p + q) p q rfl y hy] at hcol
  have hrel : ((f.f p).f q).hom xc.val =
      ((L.X p).d (q + 1) q).hom (coordinate L (p + q + 1) p (q + 1) y) := by
    change ((f.f p).f q).hom (s • coordinate K (p + q) p q x.val) = _
    rw [Units.smul_def, map_zsmul, ← Units.smul_def]
    rw [hcol]
    change s • (s • _) = _
    rw [smul_smul, Int.units_mul_self, one_smul]
  obtain ⟨a, b, ha, hb⟩ := lift_relative_cycle (f.f p) q xc
    (coordinate L (p + q + 1) p (q + 1) y) hrel
  let A : (total K).X (p + q + 1) :=
    (K.ιTotal (ComplexShape.down ℕ) p (q + 1) (p + q + 1)
      (by dsimp [ComplexShape.π]; omega)).hom a
  let B : (total L).X (p + q + 1 + 1) :=
    (L.ιTotal (ComplexShape.down ℕ) p (q + 1 + 1) (p + q + 1 + 1)
      (by dsimp [ComplexShape.π]; omega)).hom (s • b)
  have hA : A ∈ columnBound K (p + q + 1) (p + 1) :=
    inclusion_bound K _ _ _ _ a
  have hB : B ∈ columnBound L (p + q + 1 + 1) (p + 1) :=
    inclusion_bound L _ _ _ _ (s • b)
  have hdA : coordinate K (p + q) p q
      (((total K).d (p + q + 1) (p + q)).hom A) =
      coordinate K (p + q) p q x.val := by
    rw [inclusion_d_self K (p + q) p q rfl a, ha]
    change s • (s • _) = _
    rw [smul_smul, Int.units_mul_self, one_smul]
  have hdB : coordinate L (p + q + 1) p (q + 1)
      (((total L).d (p + q + 1 + 1) (p + q + 1)).hom B) =
      ((L.X p).d (q + 1 + 1) (q + 1)).hom b := by
    rw [inclusion_d_self L (p + q + 1) p (q + 1) (by omega) (s • b)]
    exact unit_smul_linear_cancel s _ b
  refine ⟨A, B, ?_, ?_⟩
  · apply columnBound_lower K (p + q) p q rfl
    · exact (columnBound K (p + q) (p + 1)).sub_mem hx
        (columnBound_d K (p + q) (p + 1) A hA)
    · rw [map_sub, hdA, sub_self]
  · apply columnBound_lower L (p + q + 1) p (q + 1) (by omega)
    · exact (columnBound L (p + q + 1) (p + 1)).sub_mem
        ((columnBound L (p + q + 1) (p + 1)).sub_mem hy
          (columnBound_map f _ _ A hA))
        (columnBound_d L _ _ B hB)
    · rw [map_sub, map_sub, coordinate_map, hdB]
      change coordinate L (p + q + 1) p (q + 1) y -
        ((f.f p).f (q + 1)).hom
          (coordinate K (p + q + 1) p (q + 1) A) - _ = 0
      rw [coordinate_inclusion]
      have hb' := hb
      change ((f.f p).f (q + 1)).hom a +
        ((L.X p).d (q + 1 + 1) (q + 1)).hom b =
          coordinate L (p + q + 1) p (q + 1) y at hb'
      rw [← hb']
      abel

/-- The correction also covers the top row, where the source component is absent. -/
lemma correct_column (f : K ⟶ L) (hf : ∀ p, QuasiIso (f.f p))
    (n p : ℕ) (x : Cycle (total K) n) (y : (total L).X (n + 1))
    (hxy : ((totalMap f).f n).hom x.val = ((total L).d (n + 1) n).hom y)
    (hx : x.val ∈ columnBound K n (p + 1))
    (hy : y ∈ columnBound L (n + 1) (p + 1)) :
    ∃ a : (total K).X (n + 1), ∃ b : (total L).X (n + 1 + 1),
      x.val - ((total K).d (n + 1) n).hom a ∈ columnBound K n p ∧
      y - ((totalMap f).f (n + 1)).hom a -
          ((total L).d (n + 1 + 1) (n + 1)).hom b ∈ columnBound L (n + 1) p := by
  by_cases hp : p ≤ n
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp
    exact lower_relative_column f hf p q x y hxy hx hy
  · by_cases hpn : p = n + 1
    · subst p
      have := hf (n + 1)
      let s : ℤˣ := (-1) ^ (n + 1)
      let yc : Cycle (L.X (n + 1)) 0 := mkCycle _ 0
        (coordinate L (n + 1) (n + 1) 0 y) (by
          rw [(L.X (n + 1)).shape 0 0 (by simp)]
          rfl)
      obtain ⟨a, b, hb⟩ := lift_cycle (f.f (n + 1)) 0 yc
      let A : (total K).X (n + 1) :=
        (K.ιTotal (ComplexShape.down ℕ) (n + 1) 0 (n + 1) (by simp)).hom a.val
      let B : (total L).X (n + 1 + 1) :=
        (L.ιTotal (ComplexShape.down ℕ) (n + 1) 1 (n + 1 + 1) (by rfl)).hom (s • b)
      have hA : A ∈ columnBound K (n + 1) (n + 1 + 1) :=
        inclusion_bound K _ _ _ _ a.val
      have hB : B ∈ columnBound L (n + 1 + 1) (n + 1 + 1) :=
        inclusion_bound L _ _ _ _ (s • b)
      have hdB : coordinate L (n + 1) (n + 1) 0
          (((total L).d (n + 1 + 1) (n + 1)).hom B) =
          ((L.X (n + 1)).d 1 0).hom b := by
        rw [inclusion_d_self L (n + 1) (n + 1) 0 (by omega) (s • b)]
        exact unit_smul_linear_cancel s _ b
      refine ⟨A, B, ?_, ?_⟩
      · rw [columnBound_top]
        trivial
      · apply columnBound_lower L (n + 1) (n + 1) 0 (by omega)
        · exact (columnBound L (n + 1) (n + 1 + 1)).sub_mem
            ((columnBound L (n + 1) (n + 1 + 1)).sub_mem hy
              (columnBound_map f _ _ A hA))
            (columnBound_d L _ _ B hB)
        · rw [map_sub, map_sub, coordinate_map, hdB, coordinate_inclusion]
          change ((f.f (n + 1)).f 0).hom a.val +
            ((L.X (n + 1)).d 1 0).hom b =
              coordinate L (n + 1) (n + 1) 0 y at hb
          rw [← hb]
          abel
    · refine ⟨0, 0, ?_, ?_⟩
      · simp only [map_zero, sub_zero]
        apply columnBound_mono K n (show n + 1 ≤ p by omega)
        rw [columnBound_top]
        trivial
      · simp only [map_zero, sub_zero]
        apply columnBound_mono L (n + 1) (show n + 1 + 1 ≤ p by omega)
        rw [columnBound_top]
        trivial

end Submission.Obl.hs304_rational_bicomplex_total_quasiIso
