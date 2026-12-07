import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicard.GluedPicard
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Nilpotent
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicard
open Polynomial
open scoped Polynomial
noncomputable section
variable {A ι : Type*} [CommRing A]
/-- Restriction to a family of rational points on an affine line. -/
def nodeEvaluation (a : ι → A) : A[X] →+* (ι → A) := RingHom.pi fun i => evalRingHom (a i)
/-- Interpolate arbitrary base ring values at distinct scalar-extended field points. -/
theorem nodeEvaluation_surjective {k : Type*} [Field k] [Algebra k A] [Finite ι]
    (a : ι → k) (ha : Function.Injective a) :
    Function.Surjective (nodeEvaluation ((algebraMap k A) ∘ a)) := by
  classical
  let := Fintype.ofFinite ι
  intro v
  let L (i : ι) := Lagrange.basis Finset.univ a i
  refine ⟨∑ i, C (v i) * (L i).map (algebraMap k A),funext fun j ↦ ?_⟩
  change eval _ _ = _
  rw [eval_finsetSum]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · simp only [eval_mul,eval_C,Function.comp_apply,eval_map,eval₂_at_apply]
    rw [show (L j).eval (a j) = 1 from Lagrange.eval_basis_self ha.injOn (Finset.mem_univ j)]
    simp
  · intro i _ hij
    simp only [eval_mul,eval_C,Function.comp_apply,eval_map,eval₂_at_apply]
    rw [show (L i).eval (a j) = 0 from Lagrange.eval_basis_of_ne hij (Finset.mem_univ j)]
    simp
def unitAt (i : ι) : (ι → A)ˣ →* Aˣ := Units.map (Pi.evalRingHom (fun _ : ι => A) i).toMonoidHom
def unitsFamily (v : ι → Aˣ) : (ι → A)ˣ where
  val := fun i => v i
  inv := fun i => (v i).inv
  val_inv := funext fun i => (v i).val_inv
  inv_val := funext fun i => (v i).inv_val
def frameRatios (o : ι) : (ι → A)ˣ →* ({i // i ≠ o} → Aˣ) :=
  MonoidHom.pi fun i => unitAt i.val / unitAt o
private theorem frameRatios_surjective (o : ι) :
    Function.Surjective (frameRatios (A := A) o) := by
  classical
  intro t
  let v (i : ι) : Aˣ := if h : i=o then 1 else t ⟨i,h⟩
  refine ⟨unitsFamily v,funext fun i => ?_⟩
  have h (j : ι) : unitAt j (unitsFamily v) = v j := Units.ext rfl
  change unitAt i.val (unitsFamily v) / unitAt o (unitsFamily v) = t i
  rw [h,h]; simp [v,i.property]
private theorem eq_constant [IsReduced A] {P : A[X]} (h : IsUnit P) : C (P.coeff 0) = P :=
  (eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos fun hp ↦
    not_isUnit_of_natDegree_pos_of_isReduced P hp h)).symm
private theorem frame_constant [IsReduced A] {a b : ι → A} (x : (A[X] × A[X])ˣ) (i o : ι) :
    unitAt i (changeOfFrames (nodeEvaluation a) (nodeEvaluation b) x) =
      unitAt o (changeOfFrames (nodeEvaluation a) (nodeEvaluation b) x) := by
  have hc := eq_constant (x.isUnit.map (RingHom.fst A[X] A[X]))
  have hd := eq_constant (x.isUnit.map (RingHom.snd A[X] A[X]))
  change C (x.val.1.coeff 0) = x.val.1 at hc
  change C (x.val.2.coeff 0) = x.val.2 at hd
  let f := nodeEvaluation a
  let g := nodeEvaluation b
  let l := Units.map (f.comp (RingHom.fst _ _)).toMonoidHom x
  let r := Units.map (g.comp (RingHom.snd _ _)).toMonoidHom x
  change unitAt i (r/l) = unitAt o (r/l)
  rw [_root_.map_div,_root_.map_div]
  have h₁ : unitAt i l = unitAt o l := Units.ext (show x.val.1.eval (a i) = x.val.1.eval (a o) by rw [← hc,eval_C,eval_C])
  have h₂ : unitAt i r = unitAt o r := Units.ext (show x.val.2.eval (b i) = x.val.2.eval (b o) by rw [← hd,eval_C,eval_C])
  rw [h₁,h₂]
private theorem constant_frame_range (a b : ι → A) (c : Aˣ) :
    unitsFamily (fun _ : ι => c) ∈ (changeOfFrames (nodeEvaluation a) (nodeEvaluation b)).range := by
  let u := Units.map (C : A →+* A[X]).toMonoidHom c
  let z : (A[X] × A[X])ˣ := {
    val := (1,u.val), inv := (1,u.inv)
    val_inv := Prod.ext (one_mul 1) u.val_inv
    inv_val := Prod.ext (one_mul 1) u.inv_val }
  refine ⟨z,Units.ext (funext fun i => ?_)⟩
  change (u.val.eval (b i))*(1:A[X]).eval (a i) = c.val
  change (C (c:A)).eval (b i)*(1:A[X]).eval (a i) = c.val
  simp
/-- A choice of one crossing identifies the relative Picard group of two
affine lines glued at finitely many marked pairs with one multiplicative
group for each remaining crossing. -/
def reducedGluingTorus [IsReduced A] (a b : ι → A)
    (ha : Function.Surjective (nodeEvaluation a)) (hb : Function.Surjective (nodeEvaluation b)) (o : ι) :
    CommRing.relPic (gluedPair (nodeEvaluation a) (nodeEvaluation b)) (A[X] × A[X]) ≃*
      ({i : ι // i ≠ o} → Aˣ) := by
  classical
  let f := nodeEvaluation a
  let g := nodeEvaluation b
  have ker : (changeOfFrames f g).range = (frameRatios (A := A) o).ker := by
    ext z
    constructor
    · rintro ⟨v,rfl⟩
      change frameRatios o (changeOfFrames f g v) = 1
      funext i
      change unitAt i.val _ / unitAt o _ = 1
      rw [frame_constant v i.val o,div_self']
    · intro hz
      have h (i : ι) : unitAt i z = unitAt o z := by
        by_cases hi : i=o
        · rw [hi]
        · exact div_eq_one.mp (congrFun (show frameRatios o z = 1 from hz) ⟨i,hi⟩)
      have he : z = unitsFamily (fun _ : ι => unitAt o z) :=
        Units.ext (funext fun i => congrArg Units.val (h i))
      rw [he]
      exact constant_frame_range a b _
  exact (gluingPicardEquiv f g ha hb).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq ker).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ (frameRatios_surjective o)))
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicard
