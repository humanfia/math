import Submission.Obl.hs304_bicomplex_column_zero_homology_kernel.Staircase
import Submission.Obl.hs304_bicomplex_column_one_obstruction.TotalCoords

namespace Submission.Obl.hs304_bicomplex_column_zero_homology_kernel

open CategoryTheory
open Submission.Obl.hs304_bicomplex_column_one_obstruction
open Submission.Obl.hs304_bicomplex_column_one_obstruction.TotalCoords

noncomputable section

variable {R : Type} [Ring R]

/-- A total bounding chain for a column-zero cycle supplies a column-one
vertical cycle representing the same class after applying the horizontal map. -/
theorem column_zero_boundary_lift (K : Bicomplex R)
    (hE : ∀ s t : ℕ, 0 < s →
      Subsingleton ((verticalHomologyRow K t).homology s))
    (j : K.X 0 ⟶ K.total (ComplexShape.down ℕ))
    (hj : ∀ q : ℕ, j.f q = K.ιTotal (ComplexShape.down ℕ) 0 q q (Nat.zero_add q))
    (n : ℕ) (x : Cycles.Cycle (K.X 0) n)
    (w : (K.total (ComplexShape.down ℕ)).X (n + 1))
    (hw : ((K.total (ComplexShape.down ℕ)).d (n + 1) n).hom w = (j.f n).hom x.1) :
    ∃ a : Cycles.Cycle (K.X 1) n,
      (HomologicalComplex.homologyMap (K.d 1 0) n).hom
        (Cycles.toHomology (K.X 1) n a) = Cycles.toHomology (K.X 0) n x := by
  let b : ∀ s t : ℕ, s + t = n + 1 → (K.X s).X t :=
    fun s t h => (proj K (n + 1) s t h).hom w
  have hrel : ∀ s t (h : s + t = n), 1 ≤ s →
      horizontal K s t (b (s + 1) t (by omega)) +
        ((-1 : ℤ) ^ s) • vertical K s t (b s (t + 1) (by omega)) = 0 := by
    intro s t h hs
    have he := d_proj_apply K n s t h w
    rw [hw, hj n, proj_ι_apply_of_ne K n s t 0 n _ _ (by omega)] at he
    exact he.symm
  have hcol : horizontal K 0 n (b 1 n (by omega)) +
      vertical K 0 n (b 0 (n + 1) (by omega)) = x.1 := by
    have he := d_proj_apply K n 0 n (Nat.zero_add n) w
    rw [hw, hj n, proj_ι_apply] at he
    simpa only [b, pow_zero, one_smul] using he.symm
  have hb : Staircase K 1 n (b 1 n (by omega)) := by
    cases n with
    | zero => trivial
    | succ n =>
        refine ⟨b 2 n (by omega), ?_, ?_⟩
        · exact staircase_of_total_family K n b
            (fun s t h hs => hrel s t h (by omega)) 2 n (by omega) (by omega)
        · have he := hrel 1 n (by omega) (by omega)
          simp only [pow_one, neg_smul, one_smul, ← sub_eq_add_neg] at he
          exact (sub_eq_zero.mp he).symm
  obtain ⟨a, ha⟩ := staircase_cycle_of_positive K hE 1 n (b 1 n (by omega)) hb
  refine ⟨a, ?_⟩
  rw [Cycles.naturality]
  apply (Cycles.toHomology_eq_iff (K.X 0) n _ _).mpr
  refine ⟨-(b 0 (n + 1) (by omega)), ?_⟩
  rw [map_neg, Cycles.map_val, ha]
  change -(vertical K 0 n (b 0 (n + 1) _)) =
    horizontal K 0 n (b 1 n _) - x.1
  rw [← hcol]
  abel

/-- The horizontal image of a column-one vertical cycle is a total boundary. -/
theorem column_one_image_zero (K : Bicomplex R)
    (j : K.X 0 ⟶ K.total (ComplexShape.down ℕ))
    (hj : ∀ q : ℕ, j.f q = K.ιTotal (ComplexShape.down ℕ) 0 q q (Nat.zero_add q))
    (n : ℕ) (a : Cycles.Cycle (K.X 1) n) :
    (HomologicalComplex.homologyMap j n).hom
      ((HomologicalComplex.homologyMap (K.d 1 0) n).hom
        (Cycles.toHomology (K.X 1) n a)) = 0 := by
  rw [Cycles.naturality, Cycles.naturality]
  apply (Cycles.toHomology_eq_zero_iff _ _ _).mpr
  refine ⟨(K.ιTotal (ComplexShape.down ℕ) 1 n (n + 1) (by
    change 1 + n = n + 1; omega)).hom a.1, ?_⟩
  rw [Cycles.map_val, Cycles.map_val, hj n]
  apply sub_eq_zero.mp
  apply eq_zero_of_proj K n
  intro s t h
  rw [map_sub, d_proj_apply]
  by_cases hs0 : s = 0
  · subst s
    obtain rfl : t = n := by omega
    rw [proj_ι_apply, proj_ι_apply_of_ne K (t + 1) 0 (t + 1) 1 t _ _ (by omega),
      proj_ι_apply]
    simp
  by_cases hs1 : s = 1
  · subst s
    obtain rfl : n = t + 1 := by omega
    rw [proj_ι_apply_of_ne K (t + 1 + 1) (1 + 1) t 1 (t + 1) _ _ (by omega),
      proj_ι_apply, proj_ι_apply_of_ne K (t + 1) 1 t 0 (t + 1) _ _ (by omega)]
    have ha : vertical K 1 t a.1 = 0 := by
      simpa using Cycles.condition (K.X 1) (t + 1) a
    change _ + ((-1 : ℤ) ^ 1) • vertical K 1 t a.1 - 0 = 0
    rw [ha, map_zero, smul_zero, add_zero, sub_zero]
  · rw [proj_ι_apply_of_ne K (n + 1) (s + 1) t 1 n _ _ (by omega),
      proj_ι_apply_of_ne K (n + 1) s (t + 1) 1 n _ _ (by omega),
      proj_ι_apply_of_ne K n s t 0 n _ _ (by omega)]
    simp

end

end Submission.Obl.hs304_bicomplex_column_zero_homology_kernel
