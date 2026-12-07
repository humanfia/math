-- Adapted from this LOT tree, o064/x0160 at 021555a, FixedQuadraticModel.lean.
-- Adapted from this LOT tree, o060/x0158 at 1236e5e, FixedQuadraticModel.lean.
import Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.FixedDiagonal

/-! # Positive and negative circle representations at a regular fixed field -/

noncomputable section
namespace Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.FixedDiagonal

open Submission.Lib.FiniteMorseApproximation Set
open Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.FixedBlocks
open scoped ContDiff Classical

def splitCoords {ι : Type*} [Fintype ι] (K : Type*) [RCLike K] (N : Set ι) :
    (ι → K) ≃L[K] EuclideanSpace K N × EuclideanSpace K ↥(Nᶜ) :=
  let E : (ι → K) ≃ₗ[K] (N → K) × (↥(Nᶜ) → K) := {
    toEquiv := Equiv.piEquivPiSubtypeProd (· ∈ N) (fun _ => K)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  E.toContinuousLinearEquiv.trans ((EuclideanSpace.equiv N K).symm.prodCongr (EuclideanSpace.equiv ↥(Nᶜ) K).symm)

theorem split_norm {ι : Type*} [Fintype ι] (K : Type*) [RCLike K] (w : ι → ℝ)
    (unit : ∀ i, w i = -1 ∨ w i = 1) (z : ι → K) :
    let E := splitCoords K {i | w i < 0}
    (∑ i, w i * ‖z i‖^2) = ‖(E z).2‖^2 - ‖(E z).1‖^2 := by
  let N := {i | w i < 0}
  have neg (i : N) : w i = -1 := (unit i).resolve_right (fun e => by
    have h : w i < 0 := i.property
    rw [e] at h
    norm_num at h)
  have pos (i : ↥(Nᶜ)) : w i = 1 := (unit i).resolve_left (fun e => i.property (show w i < 0 from by rw [e]; norm_num))
  dsimp only
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  change (∑ i, w i * ‖z i‖^2) = (∑ i : ↥(Nᶜ), ‖z i‖^2) - ∑ i : N, ‖z i‖^2
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ N) (fun i => w i * ‖z i‖^2)]
  change (∑ i : N, w i * ‖z i‖^2) + (∑ i : ↥(Nᶜ), w i * ‖z i‖^2) = _
  simp only [neg,pos,neg_one_mul,one_mul,Finset.sum_neg_distrib]
  abel

/-- The Hessian equals the positive squared norms minus the negative
squared norms in real and complex representation coordinates. Every circle
rotation acts only on the two complex factors. -/
theorem fixed_model {b c : ℕ} (f : State b c → ℝ) (hf : ContDiff ℝ ∞ f)
    (inv : ∀ z : ℂ, ‖z‖ = 1 → ∀ x, f (rotate z x) = f x)
    (u : Fin b → ℝ) (reg : regularOrbit f (u,0)) :
    ∃ (D : Set (Fin b)) (S : Set (Fin c))
      (r : (Fin b → ℝ) ≃L[ℝ] EuclideanSpace ℝ D × EuclideanSpace ℝ ↥(Dᶜ))
      (s : (Fin c → ℂ) ≃L[ℂ] EuclideanSpace ℂ S × EuclideanSpace ℂ ↥(Sᶜ)),
      (∀ v : State b c, Hess f (u,0) v v =
        (‖(r v.1).2‖^2 + ‖(s v.2).2‖^2) - (‖(r v.1).1‖^2 + ‖(s v.2).1‖^2)) ∧
      index f (u,0) = D.ncard + 2*S.ncard := by
  obtain ⟨eR,eC,w,q,hw,hq,diag,idx⟩ := regular_coordinates f hf inv u reg
  let D := {i | w i < 0}
  let S := {i | q i < 0}
  refine ⟨D,S,eR.trans (splitCoords ℝ D),eC.trans (splitCoords ℂ S),fun v => ?_,idx⟩
  have realSq := split_norm ℝ w hw (eR v.1)
  simp only [Real.norm_eq_abs,sq_abs] at realSq
  change Hess f (u,0) v v =
    (‖(splitCoords ℝ D (eR v.1)).2‖^2 + ‖(splitCoords ℂ S (eC v.2)).2‖^2) -
    (‖(splitCoords ℝ D (eR v.1)).1‖^2 + ‖(splitCoords ℂ S (eC v.2)).1‖^2)
  rw [diag,realSq,split_norm ℂ q hq]
  dsimp only [D,S]
  abel

end Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.FixedDiagonal
