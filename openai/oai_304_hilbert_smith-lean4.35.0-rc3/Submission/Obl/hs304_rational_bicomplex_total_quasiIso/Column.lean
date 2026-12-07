import Submission.Lib.HS304BicomplexChains

namespace Submission.Obl.hs304_rational_bicomplex_total_quasiIso

open CategoryTheory
open Submission.Lib.HS304BicomplexChains

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {R : Type} [CommRing R]
variable {K L : ChainComplex (ModuleCat.{0} R) ℕ}

/-- Surjectivity on homology, expressed by cycles and a boundary correction. -/
lemma lift_cycle (f : K ⟶ L) [QuasiIso f] (n : ℕ) (y : Cycle L n) :
    ∃ x : Cycle K n, ∃ b : L.X (n + 1),
      (f.f n).hom x.val + (L.d (n + 1) n).hom b = y.val := by
  have hsurj : Function.Surjective (HomologicalComplex.homologyMap f n) :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  obtain ⟨a, ha⟩ := hsurj (cycleClass L n y)
  obtain ⟨x, rfl⟩ := cycleClass_surjective K n a
  rw [homologyMap_cycleClass] at ha
  obtain ⟨b, hb⟩ := (cycleClass_eq_iff L n y (mapCycles f n x)).mp ha.symm
  rw [mapCycles_val] at hb
  exact ⟨x, b, by rw [hb]; abel⟩

/-- A compatible pair for a quasi-isomorphism is a relative boundary. -/
lemma lift_relative_cycle (f : K ⟶ L) [QuasiIso f] (n : ℕ)
    (x : Cycle K n) (y : L.X (n + 1))
    (hxy : (f.f n).hom x.val = (L.d (n + 1) n).hom y) :
    ∃ a : K.X (n + 1), ∃ b : L.X (n + 1 + 1),
      (K.d (n + 1) n).hom a = x.val ∧
      (f.f (n + 1)).hom a + (L.d (n + 1 + 1) (n + 1)).hom b = y := by
  have hinj : Function.Injective (HomologicalComplex.homologyMap f n) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have hxclass : cycleClass K n x = 0 := by
    apply hinj
    rw [map_zero, homologyMap_cycleClass]
    exact (cycleClass_eq_zero_iff L n _).mpr
      ⟨y, (mapCycles_val f n x).trans hxy |>.symm⟩
  obtain ⟨a, ha⟩ := (cycleClass_eq_zero_iff K n x).mp hxclass
  have hcomm : (L.d (n + 1) n).hom ((f.f (n + 1)).hom a) =
      (f.f n).hom ((K.d (n + 1) n).hom a) :=
    congrArg (fun g => g.hom a) (f.comm (n + 1) n)
  have hy : (L.d (n + 1) ((n + 1) - 1)).hom
      (y - (f.f (n + 1)).hom a) = 0 := by
    rw [Nat.add_sub_cancel, map_sub, hcomm, ha, hxy, sub_self]
  obtain ⟨c, b, hb⟩ := lift_cycle f (n + 1) (mkCycle L (n + 1) _ hy)
  refine ⟨a + c.val, b, ?_, ?_⟩
  · rw [map_add, ha]
    have hc := cycle_condition K (n + 1) c
    rw [Nat.add_sub_cancel] at hc
    rw [hc, add_zero]
  · change (f.f (n + 1)).hom c.val +
        (L.d (n + 1 + 1) (n + 1)).hom b = y - (f.f (n + 1)).hom a at hb
    rw [map_add, add_assoc, hb]
    abel

end Submission.Obl.hs304_rational_bicomplex_total_quasiIso
