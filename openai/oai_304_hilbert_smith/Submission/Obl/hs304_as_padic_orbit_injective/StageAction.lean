import Submission.Obl.hs304_as_padic_orbit_injective.SmallStage

namespace Submission.Obl.hs304_as_padic_orbit_injective

open Set Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime] (k : ℕ) (E : Type*) [AddAction (PadicInt p) E]

/-- Translation by a p-adic integer on the small-subgroup quotient. -/
def stageTranslate (a : PadicInt p) : Stage p k E → Stage p k E :=
  Quotient.map (a +ᵥ ·) fun x y h => by
    obtain ⟨b, hb⟩ := AddAction.mem_orbit_iff.mp h
    change (b : PadicInt p) +ᵥ y = x at hb
    apply AddAction.mem_orbit_iff.mpr
    refine ⟨b, ?_⟩
    change (b : PadicInt p) +ᵥ (a +ᵥ y) = a +ᵥ x
    rw [vadd_comm, hb]

theorem stageTranslate_mk (a : PadicInt p) (x : E) :
    stageTranslate p k E a (Quotient.mk'' x) = Quotient.mk'' (a +ᵥ x) := rfl

theorem stageTranslate_zero (z : Stage p k E) : stageTranslate p k E 0 z = z := by
  induction z using Quotient.inductionOn with | _ x =>
    simp only [stageTranslate_mk, zero_vadd]

theorem stageTranslate_add (a b : PadicInt p) (z : Stage p k E) :
    stageTranslate p k E (a + b) z =
      stageTranslate p k E a (stageTranslate p k E b z) := by
  induction z using Quotient.inductionOn with | _ x =>
    simp only [stageTranslate_mk, add_vadd]

theorem stageTranslate_congr {a b : PadicInt p}
    (hab : PadicInt.toZModPow k a = PadicInt.toZModPow k b) :
    stageTranslate p k E a = stageTranslate p k E b := by
  funext z
  induction z using Quotient.inductionOn with | _ x =>
    apply Quotient.sound
    apply AddAction.mem_orbit_iff.mpr
    have hsub : a - b ∈ stageSubgroup p k := by
      change a - b ∈ (Ideal.span {(p : PadicInt p) ^ k} : Ideal (PadicInt p))
      rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, hab, sub_self]
    refine ⟨⟨a - b, hsub⟩, ?_⟩
    change (a - b) +ᵥ (b +ᵥ x) = a +ᵥ x
    rw [← add_vadd, sub_add_cancel]

theorem continuous_stageTranslate [TopologicalSpace E] [ContinuousVAdd (PadicInt p) E]
    (a : PadicInt p) : Continuous (stageTranslate p k E a) := by
  apply continuous_quot_lift
  exact continuous_quot_mk.comp (continuous_const.vadd continuous_id)

scoped instance stageResidueAction : AddAction (ZMod (p ^ k)) (Stage p k E) where
  vadd j := stageTranslate p k E (j.val : PadicInt p)
  zero_vadd z := by
    change stageTranslate p k E ((0 : ZMod (p ^ k)).val : PadicInt p) z = z
    rw [ZMod.val_zero, Nat.cast_zero, stageTranslate_zero]
  add_vadd a b z := by
    change stageTranslate p k E ((a + b).val : PadicInt p) z =
      stageTranslate p k E (a.val : PadicInt p)
        (stageTranslate p k E (b.val : PadicInt p) z)
    rw [← stageTranslate_add]
    apply congrFun (stageTranslate_congr p k E ?_) z
    simp only [map_natCast, map_add, ZMod.natCast_zmod_val]

theorem residue_vadd_mk (j : ZMod (p ^ k)) (x : E) :
    j +ᵥ (Quotient.mk'' x : Stage p k E) = Quotient.mk'' ((j.val : PadicInt p) +ᵥ x) := rfl

theorem residue_vadd_eq_translate (a : PadicInt p) (z : Stage p k E) :
    (PadicInt.toZModPow k a) +ᵥ z = stageTranslate p k E a z := by
  change stageTranslate p k E _ z = _
  have heq := stageTranslate_congr p k E
    (a := ((PadicInt.toZModPow k a).val : PadicInt p)) (b := a) (by
      simp only [map_natCast, ZMod.natCast_zmod_val])
  exact congrFun heq z

scoped instance stageResidueContinuousConstVAdd [TopologicalSpace E]
    [ContinuousVAdd (PadicInt p) E] :
    ContinuousConstVAdd (ZMod (p ^ k)) (Stage p k E) where
  continuous_const_vadd j := continuous_stageTranslate p k E (j.val : PadicInt p)

scoped instance stageResidueContinuousVAdd [TopologicalSpace E]
    [ContinuousVAdd (PadicInt p) E] :
    ContinuousVAdd (ZMod (p ^ k)) (Stage p k E) where
  continuous_vadd := continuous_prod_of_discrete_left.mpr fun j =>
    continuous_const_vadd j

theorem stageToOrbit_continuous [TopologicalSpace E] :
    Continuous (stageToOrbit p k E) := by
  apply continuous_quot_lift
  exact continuous_quot_mk

theorem stageToOrbit_surjective : Function.Surjective (stageToOrbit p k E) := by
  intro y
  induction y using Quotient.inductionOn with | _ x =>
    exact ⟨Quotient.mk'' x, rfl⟩

/-- The fibers of the finite-stage map are precisely finite residue-group orbits. -/
theorem stageToOrbit_eq_iff (z w : Stage p k E) :
    stageToOrbit p k E z = stageToOrbit p k E w ↔
      AddAction.orbitRel (ZMod (p ^ k)) (Stage p k E) z w := by
  induction z using Quotient.inductionOn with | _ x =>
    induction w using Quotient.inductionOn with | _ y =>
      constructor
      · intro h
        obtain ⟨a, ha⟩ := AddAction.mem_orbit_iff.mp (Quotient.exact h)
        apply AddAction.mem_orbit_iff.mpr
        refine ⟨PadicInt.toZModPow k a, ?_⟩
        rw [residue_vadd_eq_translate, stageTranslate_mk, ha]
      · intro h
        obtain ⟨j, hj⟩ := AddAction.mem_orbit_iff.mp h
        change Quotient.mk'' x = Quotient.mk'' y
        have hrel := Quotient.exact hj
        obtain ⟨b, hb⟩ := AddAction.mem_orbit_iff.mp hrel
        have hbig : AddAction.orbitRel (PadicInt p) E
            ((j.val : PadicInt p) +ᵥ y) x :=
          AddAction.mem_orbit_iff.mpr ⟨(b : PadicInt p), hb⟩
        apply Quotient.sound
        exact (AddAction.orbitRel (PadicInt p) E).trans
          ((AddAction.orbitRel (PadicInt p) E).symm hbig)
          (AddAction.mem_orbit_iff.mpr ⟨(j.val : PadicInt p), rfl⟩)

def stageOrbitEquiv :
    Quotient (AddAction.orbitRel (ZMod (p ^ k)) (Stage p k E)) ≃
      Quotient (AddAction.orbitRel (PadicInt p) E) :=
  Equiv.ofBijective
    (Quotient.lift (stageToOrbit p k E)
      (fun _ _ h => (stageToOrbit_eq_iff p k E _ _).mpr h)) (by
    constructor
    · intro z w h
      induction z using Quotient.inductionOn with | _ z =>
        induction w using Quotient.inductionOn with | _ w =>
          exact Quotient.sound ((stageToOrbit_eq_iff p k E z w).mp h)
    · intro y
      obtain ⟨z, hz⟩ := stageToOrbit_surjective p k E y
      exact ⟨Quotient.mk'' z, hz⟩)

theorem stageOrbitEquiv_mk (z : Stage p k E) :
    stageOrbitEquiv p k E (Quotient.mk'' z) = stageToOrbit p k E z := rfl

theorem stageOrbitEquiv_continuous [TopologicalSpace E] :
    Continuous (stageOrbitEquiv p k E) := by
  apply continuous_quot_lift
  exact stageToOrbit_continuous p k E

def stageOrbitHomeomorph [TopologicalSpace E] [CompactSpace E]
    [TopologicalSpace.MetrizableSpace E] [ContinuousVAdd (PadicInt p) E] :
    Quotient (AddAction.orbitRel (ZMod (p ^ k)) (Stage p k E)) ≃ₜ
      Quotient (AddAction.orbitRel (PadicInt p) E) := by
  letI : T2Space (Quotient (AddAction.orbitRel (PadicInt p) E)) :=
    Submission.Lib.HS304OrbitQuotient.addOrbitQuotient_t2Space (PadicInt p) E
  exact (stageOrbitEquiv_continuous p k E).homeoOfEquivCompactToT2

end

end Submission.Obl.hs304_as_padic_orbit_injective
