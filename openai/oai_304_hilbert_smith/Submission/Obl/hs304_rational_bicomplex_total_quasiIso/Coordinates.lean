import Submission.Obl.hs304_rational_bicomplex_total_quasiIso.Column
import Submission.Obl.hs304_bicomplex_total_finite_of_e2.Convergence

namespace Submission.Obl.hs304_rational_bicomplex_total_quasiIso

open CategoryTheory
open Submission.Lib.HS304BicomplexChains
open Submission.Obl.hs304_bicomplex_total_finite_of_e2.Convergence

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {R : Type} [CommRing R]
variable {K L : Bicomplex (R := R)}

noncomputable abbrev totalMap (f : K ⟶ L) :=
  HomologicalComplex₂.total.map f (ComplexShape.down ℕ)

/-- A map on totals acts separately on each bidegree. -/
lemma coordinate_map (f : K ⟶ L) (n p q : ℕ) (x : (total K).X n) :
    coordinate L n p q (((totalMap f).f n).hom x) =
      ((f.f p).f q).hom (coordinate K n p q x) := by
  have hcat : (totalMap f).f n ≫ ModuleCat.ofHom (coordinate L n p q) =
      ModuleCat.ofHom (coordinate K n p q) ≫ (f.f p).f q := by
    apply HomologicalComplex₂.total.hom_ext (K := K) (ComplexShape.down ℕ)
    intro i j hij
    change K.ιTotal _ i j n hij ≫ (totalMap f).f n ≫
        L.totalDesc (fun a b _ => if h : a = p ∧ b = q then
          eqToHom (by rcases h with ⟨rfl, rfl⟩; rfl) else 0) =
      K.ιTotal _ i j n hij ≫ K.totalDesc (fun a b _ =>
        if h : a = p ∧ b = q then
          eqToHom (by rcases h with ⟨rfl, rfl⟩; rfl) else 0) ≫ (f.f p).f q
    rw [HomologicalComplex₂.ιTotal_map_assoc]
    rw [L.ι_totalDesc, ← Category.assoc, K.ι_totalDesc]
    by_cases h : i = p ∧ j = q
    · rcases h with ⟨rfl, rfl⟩
      simp
    · simp [h]
  exact congrArg (fun g => g.hom x) hcat

lemma columnBound_map (f : K ⟶ L) (n r : ℕ) (x : (total K).X n)
    (hx : x ∈ columnBound K n r) :
    ((totalMap f).f n).hom x ∈ columnBound L n r := by
  intro p q hp
  rw [coordinate_map, hx p q hp, map_zero]

lemma inclusion_bound (K : Bicomplex (R := R)) (n p q : ℕ) (h : p + q = n)
    (x : (K.X p).X q) :
    (K.ιTotal (ComplexShape.down ℕ) p q n h).hom x ∈
      columnBound K n (p + 1) := by
  intro a b ha
  exact coordinate_inclusion_ne K n p q a b h (by omega) x

/-- Vanishing of the leading component lowers a column bound by one. -/
lemma columnBound_lower (K : Bicomplex (R := R)) (n p q : ℕ)
    (hpq : p + q = n) (x : (total K).X n)
    (hx : x ∈ columnBound K n (p + 1)) (hzero : coordinate K n p q x = 0) :
    x ∈ columnBound K n p := by
  intro a b ha
  by_cases hap : a = p
  · subst a
    by_cases hbq : b = q
    · subst b; exact hzero
    · rw [coordinate_eq_zero_of_degree K n p b (by omega)]
      rfl
  · exact hx a b (by omega)

/-- On the leading column the total differential is the signed vertical one. -/
lemma leading_d (K : Bicomplex (R := R)) (n p q : ℕ) (hpq : p + q = n)
    (y : (total K).X (n + 1)) (hy : y ∈ columnBound K (n + 1) (p + 1)) :
    coordinate K n p q (((total K).d (n + 1) n).hom y) =
      ((-1 : ℤˣ) ^ p) • ((K.X p).d (q + 1) q).hom
        (coordinate K (n + 1) p (q + 1) y) := by
  rw [coordinate_d K n p q hpq, hy (p + 1) q le_rfl, map_zero, zero_add]

/-- The component of the boundary of a single-column chain. -/
lemma inclusion_d_self (K : Bicomplex (R := R)) (n p q : ℕ)
    (hpq : p + q = n) (a : (K.X p).X (q + 1)) :
    coordinate K n p q (((total K).d (n + 1) n).hom
      ((K.ιTotal (ComplexShape.down ℕ) p (q + 1) (n + 1)
        (by dsimp [ComplexShape.π]; omega)).hom a)) =
      ((-1 : ℤˣ) ^ p) • ((K.X p).d (q + 1) q).hom a := by
  rw [coordinate_d K n p q hpq]
  rw [coordinate_inclusion_ne K (n + 1) p (q + 1) (p + 1) q
    (by omega) (by omega), coordinate_inclusion]
  simp

end Submission.Obl.hs304_rational_bicomplex_total_quasiIso
