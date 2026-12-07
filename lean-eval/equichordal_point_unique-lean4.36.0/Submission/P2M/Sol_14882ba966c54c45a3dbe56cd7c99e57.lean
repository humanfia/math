import Submission.P2M.Context_e845bb261e0e410ea6874f175f305ff9
import Submission.Definitions.Def_Geometry_Equichordal_RegularAffineMatching
import Submission.Theorems.Thm_Geometry_Equichordal_reversible_matching_pair_invariant_forward_core
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_two_sided_shift
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_predecessor_homeomorph
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
                                                                 
                                                                                        
                                                                              
                                                                                     
                                                                          
                          
                             

open Geometry.Equichordal Set Topology Filter

theorem _root_.P2M_Sol_14882ba966c54c45a3dbe56cd7c99e57.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) :
    ∃ S : T.RegularAffineMatching ≃ₜ T.RegularAffineMatching,
      (∀ x, (S x).val.1.val = T.shift x.val.1.val ∧
        T.shift (S x).val.2.val = x.val.2.val) ∧
      (∀ x, T.shift (S.symm x).val.1.val = x.val.1.val ∧
        (S.symm x).val.2.val = T.shift x.val.2.val) ∧
      (∀ x,
        T.parameter (S x).val.1.val = (D.B.μ : ℂ) * T.parameter x.val.1.val ∧
        T.parameter (S x).val.2.val = (D.B.μ : ℂ)⁻¹ * T.parameter x.val.2.val) ∧
      (∀ x,
        T.parameter (S.symm x).val.1.val = (D.B.μ : ℂ)⁻¹ * T.parameter x.val.1.val ∧
        T.parameter (S.symm x).val.2.val = (D.B.μ : ℂ) * T.parameter x.val.2.val) ∧
      (∀ x, CartesianAffineRelation (cfg.b : ℂ)
        (T.regularAffinePhase x.val.1) (T.regularAffinePhase (S x).val.1)) ∧
      ∀ F : T.RegularAffineMatching → T.RegularAffineMatching,
        (∀ x, (F x).val.1.val = T.shift x.val.1.val ∧
          T.shift (F x).val.2.val = x.val.2.val) → F = S := by
  let W := DirectLimit (BoundaryAnchoredHistory D) T.transition
  let U := T.regularAffineLocus
  obtain ⟨J, hJ, hJa, -, -, -, -, -, S₀, hS₀, hS₀i, hscale, -, hrel, huniq⟩ :=
    rawBoundaryTrajectory_two_sided_shift cfg D T
  let H := {xy : W × W // T.phase xy.1 = J (T.phase xy.2)}
  let A : Set CP2 := {q | ∃ p : ℂ × ℂ, q = affineToCP2 p ∧
    affineDiscriminant (cfg.b : ℂ) p ≠ 0 ∧
    affineDiscriminant (-(cfg.b : ℂ)) p ≠ 0}
  have hneg (p : ℂ × ℂ) :
      affineDiscriminant (cfg.b : ℂ) (-p) = affineDiscriminant (-(cfg.b : ℂ)) p ∧
      affineDiscriminant (-(cfg.b : ℂ)) (-p) = affineDiscriminant (cfg.b : ℂ) p := by
    constructor <;> dsimp [affineDiscriminant] <;> ring
  have hJA : ∀ q, J q ∈ A ↔ q ∈ A := by
    have hm : MapsTo J A A := by
      rintro q ⟨p, rfl, hp, hm⟩
      exact ⟨-p, hJa p, by rwa [(hneg p).1], by rwa [(hneg p).2]⟩
    intro q
    exact ⟨fun h => hJ q ▸ hm h, fun h => hm h⟩
  have hcore := reversible_matching_pair_invariant_forward_core T.shift T.phase J A hJA
    S₀.toEquiv hS₀ hS₀i
  change ∀ x : H, (x.val.1 ∈ U ∧ x.val.2 ∈ U) ↔
    ((S₀ x).val.1 ∈ U ∧ (S₀ x).val.2 ∈ U) at hcore
  let R := {x : H // x.val.1 ∈ U ∧ x.val.2 ∈ U}
  let Sr : R ≃ₜ R := S₀.subtype hcore
  have hg (x : U) : affineToCP2 (T.regularAffinePhase x) = T.phase x.val :=
    (Classical.choose_spec (x.property 0)).1.symm
  have hpair (x y : U) :
      T.regularAffinePhase x = -T.regularAffinePhase y ↔
        T.phase x.val = J (T.phase y.val) := by
    rw [← hg x, ← hg y, hJa]
    exact (cartesian_projective_affine_chart (cfg.b : ℂ)).1.injective.eq_iff.symm
  let e : T.RegularAffineMatching ≃ₜ R :=
    { toFun := fun x => ⟨⟨(x.val.1.val, x.val.2.val),
        (hpair x.val.1 x.val.2).mp x.property⟩, x.val.1.property, x.val.2.property⟩
      invFun := fun x => ⟨(⟨x.val.val.1, x.property.1⟩, ⟨x.val.val.2, x.property.2⟩),
        (hpair _ _).mpr x.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by
        have hv : Continuous (fun x : R => x.val.val) :=
          (continuous_subtype_val : Continuous (Subtype.val : H → W × W)).comp
            continuous_subtype_val
        exact ((hv.fst.subtype_mk _).prodMk (hv.snd.subtype_mk _)).subtype_mk _ }
  have he₁ (x : T.RegularAffineMatching) : (e x).val.val.1 = x.val.1.val := rfl
  have he₂ (x : T.RegularAffineMatching) : (e x).val.val.2 = x.val.2.val := rfl
  let S : T.RegularAffineMatching ≃ₜ T.RegularAffineMatching := (e.trans Sr).trans e.symm
  have hf (x : T.RegularAffineMatching) :
      (S x).val.1.val = (S₀ (e x).val).val.1 ∧
      (S x).val.2.val = (S₀ (e x).val).val.2 := ⟨rfl, rfl⟩
  have hi (x : T.RegularAffineMatching) :
      (S.symm x).val.1.val = (S₀.symm (e x).val).val.1 ∧
      (S.symm x).val.2.val = (S₀.symm (e x).val).val.2 := ⟨rfl, rfl⟩
  have hs (x : T.RegularAffineMatching) :
      (S x).val.1.val = T.shift x.val.1.val ∧
      T.shift (S x).val.2.val = x.val.2.val := hS₀ (e x).val
  refine ⟨S, hs, (fun x => hS₀i (e x).val), ?_, ?_, ?_, ?_⟩
  · intro x
    rw [(hf x).1, (hf x).2]
    simpa only [zpow_one, Homeomorph.one_apply, zpow_neg_one, he₁, he₂] using hscale 1 (e x).val
  · intro x
    rw [(hi x).1, (hi x).2]
    simpa only [neg_neg, zpow_one, zpow_neg_one, Homeomorph.inv_apply, he₁, he₂] using hscale (-1) (e x).val
  · intro x
    apply ((cartesian_projective_affine_chart (cfg.b : ℂ)).2.2 _ _).mp
    rw [hg, hg, (hs x).1]
    exact T.phase_relation x.val.1.val
  · intro F hF
    funext x
    have heq : (F x).val.1 = (S x).val.1 := Subtype.ext ((hF x).1.trans (hs x).1.symm)
    have hsecond : (F x).val.2.val = (S x).val.2.val := by
      have hphase : T.phase (F x).val.2.val = T.phase (S x).val.2.val := by
        rw [← hg, ← hg]
        apply congrArg affineToCP2
        have h := (F x).property
        rw [heq, (S x).property] at h
        exact neg_injective h.symm
      obtain ⟨ep, hep, -⟩ := rawBoundaryTrajectory_predecessor_homeomorph cfg D T
      apply ep.injective
      apply Subtype.ext
      rw [hep, hep]
      exact Prod.ext hphase ((hF x).2.trans (hs x).2.symm)
    exact Subtype.ext (Prod.ext heq (Subtype.ext hsecond))

