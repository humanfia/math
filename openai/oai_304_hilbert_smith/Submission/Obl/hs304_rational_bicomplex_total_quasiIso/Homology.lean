import Submission.Obl.hs304_rational_bicomplex_total_quasiIso.Staircase

namespace Submission.Obl.hs304_rational_bicomplex_total_quasiIso

open CategoryTheory
open Submission.Lib.HS304BicomplexChains

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {R : Type} [CommRing R]
variable {K L : Bicomplex (R := R)}

lemma total_homology_injective (f : K ⟶ L) (hf : ∀ p, QuasiIso (f.f p)) (n : ℕ) :
    Function.Injective (HomologicalComplex.homologyMap (totalMap f) n) := by
  have hzero : ∀ c, (HomologicalComplex.homologyMap (totalMap f) n).hom c = 0 → c = 0 := by
    intro c hc
    obtain ⟨x, rfl⟩ := cycleClass_surjective (total K) n c
    rw [homologyMap_cycleClass] at hc
    obtain ⟨y, hy⟩ := (cycleClass_eq_zero_iff (total L) n _).mp hc
    rw [mapCycles_val] at hy
    obtain ⟨a, b, ha, hb⟩ := lift_relative_total f hf n x y hy.symm
    exact (cycleClass_eq_zero_iff (total K) n x).mpr ⟨a, ha⟩
  intro a b hab
  apply sub_eq_zero.mp
  apply hzero
  rw [map_sub, hab, sub_self]

lemma total_homology_surjective_succ (f : K ⟶ L) (hf : ∀ p, QuasiIso (f.f p))
    (n : ℕ) : Function.Surjective (HomologicalComplex.homologyMap (totalMap f) (n + 1)) := by
  intro c
  obtain ⟨y, rfl⟩ := cycleClass_surjective (total L) (n + 1) c
  have hy : ((total L).d (n + 1) n).hom y.val = 0 := by
    simpa using cycle_condition (total L) (n + 1) y
  obtain ⟨a, b, ha, hb⟩ := lift_relative_total f hf n 0 y.val (by
    change ((totalMap f).f n).hom 0 = _
    rw [map_zero, hy])
  let x : Cycle (total K) (n + 1) := mkCycle (total K) (n + 1) a (by
    simpa using ha)
  refine ⟨cycleClass (total K) (n + 1) x, ?_⟩
  rw [homologyMap_cycleClass]
  apply (cycleClass_eq_iff (total L) (n + 1) (mapCycles (totalMap f) (n + 1) x) y).mpr
  refine ⟨-b, ?_⟩
  rw [map_neg, mapCycles_val]
  change -(((total L).d (n + 1 + 1) (n + 1)).hom b) =
    ((totalMap f).f (n + 1)).hom a - y.val
  rw [← hb]
  abel

lemma total_homology_surjective_zero (f : K ⟶ L) (hf : ∀ p, QuasiIso (f.f p)) :
    Function.Surjective (HomologicalComplex.homologyMap (totalMap f) 0) := by
  intro c
  obtain ⟨y, rfl⟩ := cycleClass_surjective (total L) 0 c
  have := hf 0
  let yc : Cycle (L.X 0) 0 := mkCycle _ 0 (coordinate L 0 0 0 y.val) (by
    rw [(L.X 0).shape 0 0 (by simp)]
    rfl)
  obtain ⟨a, b, hb⟩ := lift_cycle (f.f 0) 0 yc
  let A : (total K).X 0 := (K.ιTotal (ComplexShape.down ℕ) 0 0 0 rfl).hom a.val
  let B : (total L).X 1 := (L.ιTotal (ComplexShape.down ℕ) 0 1 1 rfl).hom b
  have hAB : ((totalMap f).f 0).hom A + ((total L).d 1 0).hom B = y.val := by
    apply coordinate_ext L 0
    intro p q
    by_cases hpq : p + q = 0
    · have hp : p = 0 := by omega
      have hq : q = 0 := by omega
      subst p; subst q
      rw [map_add, coordinate_map, coordinate_inclusion,
        inclusion_d_self L 0 0 0 rfl b]
      change ((f.f 0).f 0).hom a.val + ((L.X 0).d 1 0).hom b =
        coordinate L 0 0 0 y.val at hb
      simpa only [pow_zero, one_smul] using hb
    · rw [coordinate_eq_zero_of_degree L 0 p q hpq]
      rfl
  let x : Cycle (total K) 0 := mkCycle _ 0 A (by
    rw [(total K).shape 0 0 (by simp)]
    rfl)
  refine ⟨cycleClass (total K) 0 x, ?_⟩
  rw [homologyMap_cycleClass]
  apply (cycleClass_eq_iff (total L) 0 (mapCycles (totalMap f) 0 x) y).mpr
  refine ⟨-B, ?_⟩
  rw [map_neg, mapCycles_val]
  change -(((total L).d 1 0).hom B) = ((totalMap f).f 0).hom A - y.val
  rw [← hAB]
  abel

/-- First-quadrant totalization preserves columnwise quasi-isomorphisms of modules. -/
lemma total_quasiIso (f : K ⟶ L) (hf : ∀ p, QuasiIso (f.f p)) : QuasiIso (totalMap f) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap,
    ConcreteCategory.isIso_iff_bijective]
  refine ⟨total_homology_injective f hf n, ?_⟩
  cases n with
  | zero => exact total_homology_surjective_zero f hf
  | succ n => exact total_homology_surjective_succ f hf n

end Submission.Obl.hs304_rational_bicomplex_total_quasiIso
