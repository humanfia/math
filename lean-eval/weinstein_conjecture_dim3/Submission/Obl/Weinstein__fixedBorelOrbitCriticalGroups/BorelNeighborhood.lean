-- Adapted from this LOT tree, o064/x0160 at 021555a, BorelNeighborhood.lean.
-- Adapted from this LOT tree, o060/x0158 at 4d37e99, BorelNeighborhood.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.AutonomousFiber
import Mathlib.Topology.LocalAtTarget

/-! # Descending invariant local Morse charts to finite Borel presentations -/

noncomputable section
namespace Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.BorelNeighborhood

open Submission.Obl.Weinstein__stoppedBorelMorseFiltration.AutonomousFiber (project_mem)
open Set Topology Function
open Submission.Lib.FiniteMorseApproximation Submission.Lib.FiniteBorelFiltration

variable {b c b' c' N : ℕ} {Y Y' : Type*} [TopologicalSpace Y] [TopologicalSpace Y']

theorem lift_open (B : Presentation b c N Y) {S : Set (State b c)} (hS : IsOpen S) :
    IsOpen (B.liftSet S) := B.quotient.isOpenMap _ (hS.prod isOpen_univ)

private def projectSubset (B : Presentation b c N Y) (S : Set (State b c)) :
    S × Sphere N → B.liftSet S := fun x => ⟨B.project (x.1.val,x.2),⟨(x.1.val,x.2),⟨x.1.property,mem_univ _⟩,rfl⟩⟩

private theorem projectSubset_open (B : Presentation b c N Y) (S : Set (State b c))
    (stable : ∀ z : ℂ, ‖z‖ = 1 → MapsTo (rotate z) S S) : IsOpenQuotientMap (projectSubset B S) := by
  let T := B.project ⁻¹' B.liftSet S
  let e : S × Sphere N ≃ₜ T := {
    toFun x := ⟨(x.1.val,x.2),(project_mem B stable _ _).mpr x.1.property⟩
    invFun w := (⟨w.val.1,(project_mem B stable _ _).mp w.property⟩,w.val.2)
    left_inv _ := rfl
    right_inv _ := rfl
    continuous_toFun := (continuous_subtype_val.fst'.prodMk continuous_snd).subtype_mk _
    continuous_invFun := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk (continuous_snd.comp continuous_subtype_val) }
  exact (B.quotient.restrictPreimage (B.liftSet S)).comp e.isOpenQuotientMap

private theorem quotient_equiv {A A' U U' : Type*} [TopologicalSpace A] [TopologicalSpace A']
    [TopologicalSpace U] [TopologicalSpace U'] (p : C(A,U)) (q : C(A',U'))
    (hp : IsQuotientMap p) (hq : IsQuotientMap q) (e : A ≃ₜ A')
    (fibers : ∀ x y, p x = p y ↔ q (e x) = q (e y)) :
    ∃ h : U ≃ₜ U', ∀ x, h (p x) = q (e x) := by
  let forward := q.comp (⟨e,e.continuous⟩ : C(A,A'))
  let backward := p.comp (⟨e.symm,e.symm.continuous⟩ : C(A',A))
  have hf : FactorsThrough forward p := fun x y h => (fibers x y).mp h
  have hb : FactorsThrough backward q := by
    intro x y h
    apply (fibers (e.symm x) (e.symm y)).mpr
    simpa only [e.apply_symm_apply] using h
  let H := hp.lift forward hf
  let K := hq.lift backward hb
  have hH (x : A) : H (p x) = q (e x) := DFunLike.congr_fun (hp.lift_comp forward hf) x
  have hK (x : A') : K (q x) = p (e.symm x) := DFunLike.congr_fun (hq.lift_comp backward hb) x
  refine ⟨{ toFun := H, invFun := K,
            left_inv := ?_, right_inv := ?_,
            continuous_toFun := H.continuous, continuous_invFun := K.continuous },hH⟩
  · intro y
    obtain ⟨x,rfl⟩ := hp.surjective y
    rw [hH,hK,e.symm_apply_apply]
  · intro y
    obtain ⟨x,rfl⟩ := hq.surjective y
    rw [hK,hH,e.apply_symm_apply]

/-- An equivariant homeomorphism of invariant physical neighborhoods
induces a homeomorphism of their lifts in any two Borel presentations for
the same auxiliary sphere, keeping its representative unchanged. -/
theorem lift_chart (B : Presentation b c N Y) (C : Presentation b' c' N Y')
    {S : Set (State b c)} {T : Set (State b' c')}
    (hS : ∀ z : ℂ, ‖z‖ = 1 → MapsTo (rotate z) S S)
    (hT : ∀ z : ℂ, ‖z‖ = 1 → MapsTo (rotate z) T T)
    (e : S ≃ₜ T) (equiv : ∀ z : ℂ, ‖z‖ = 1 → ∀ x y : S, y.val = rotate z x.val →
      (e y).val = rotate z (e x).val) :
    ∃ H : B.liftSet S ≃ₜ C.liftSet T, ∀ (x : S) (v : Sphere N),
      (H (projectSubset B S (x,v))).val = C.project ((e x).val,v) := by
  let P := projectSubset B S
  let Q := projectSubset C T
  let E := e.prodCongr (Homeomorph.refl (Sphere N))
  have hp := projectSubset_open B S hS
  have hq := projectSubset_open C T hT
  have fibers (v w : S × Sphere N) : P v = P w ↔ Q (E v) = Q (E w) := by
    constructor
    · intro h
      obtain ⟨z,hz,hv,ha⟩ := (B.fiber (v.1.val,v.2) (w.1.val,w.2)).mp (congrArg Subtype.val h)
      apply Subtype.ext
      exact (C.fiber ((e v.1).val,v.2) ((e w.1).val,w.2)).mpr ⟨z,hz,(equiv z hz w.1 v.1 hv.symm).symm,ha⟩
    · intro h
      obtain ⟨z,hz,hv,ha⟩ := (C.fiber ((e v.1).val,v.2) ((e w.1).val,w.2)).mp (congrArg Subtype.val h)
      let x : S := ⟨rotate z w.1.val,hS z hz w.1.property⟩
      have hx : e x = e v.1 := Subtype.ext ((equiv z hz w.1 x rfl).trans hv)
      apply Subtype.ext
      exact (B.fiber (v.1.val,v.2) (w.1.val,w.2)).mpr ⟨z,hz,congrArg Subtype.val (e.injective hx),ha⟩
  obtain ⟨H,hH⟩ := quotient_equiv ⟨P,hp.continuous⟩ ⟨Q,hq.continuous⟩ hp.isQuotientMap hq.isQuotientMap E fibers
  exact ⟨H,fun x v => congrArg Subtype.val (hH (x,v))⟩

end Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.BorelNeighborhood
