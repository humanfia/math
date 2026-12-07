import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood.ModularJet
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodeEuler.NonspecialPoint
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.SmoothLevel
import Mathlib.RingTheory.Smooth.AdicCompletion
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood
open AlgebraicGeometry CategoryTheory IsLocalRing Polynomial
open Submission.Lib.CurvePicard Submission.Lib.SplitToricReduction
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction
open FrameSections HilbertChart LevelCrossings NodalCurve NodeEuler
open scoped TensorProduct
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra AddCommGroup.toIntModule
attribute [local instance 2100] Algebra.toModule
theorem lift_hilbert_point (R A : Type) [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    [CommRing A] [Algebra R A] {n : ℕ} (b : Fin n → A) [Algebra.FormallySmooth R (CoordinateRing R b)]
    (x : Point R b (ResidueField R)) :
    ∃ y : Point R b R, y.map b (Ideal.Quotient.mkₐ R (maximalIdeal R)) = x := by
  obtain ⟨f,hf⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (classify x)
  refine ⟨homEquiv f,?_⟩
  ext z i
  exact (congrArg (fun g : CoordinateRing R b →ₐ[R] ResidueField R ↦ g ((universal b).coeff z i)) hf).trans
    (classify_coord x z i)
/-- An integral Hilbert point and the exact branch ideal cut out by its
reduction. The pole divisor of that power of the Cartier point has one
section and vanishing first cohomology. -/
structure LiftedJet (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [IsLocalRing R] where
  Q : (ResidueField R)[X]
  degree_pos : 0 < Q.natDegree
  chart : finiteOrder p (ResidueField R) ≃ₐ[ResidueField R] polynomialGluing p Q
  marked : (chart (jParameter p (ResidueField R))).val = (X,X^p)
  t : ResidueField R
  pointIdeal : (fiber p (ResidueField R)).left.IdealSheafData
  cartier : CartierIdeal.IsCartier pointIdeal
  point_eq : pointIdeal =
    (Spec.map (CommRingCat.ofHom (branchValue p chart t)) ≫ (specialMark ℤ (ResidueField R) (inclusion p 0)).left).ker
  nonspecial : Good (modular_pencil p (ResidueField R))
    ((CartierIdeal.presentation pointIdeal cartier).frames⁻¹^(Q.natDegree-1)) 1
  s : finiteOrder p R
  at_point : branchValue p chart t (orderReduction p (residue R) s) ≠ 0
  etale : parameterEtale p R s
  smooth : Algebra.Smooth R (CoordinateRing R (powers (localizedParameter p R s) (Q.natDegree-1)))
  integralPoint : Point R (powers (localizedParameter p R s) (Q.natDegree-1)) R
  reduction_ideal : ∀ z : finiteOrder p R,
    (1:ResidueField R) ⊗ₜ[R] (algebraMap (finiteOrder p R) (Localization.Away s) z) ∈
      (integralPoint.map _ (Ideal.Quotient.mkₐ R (maximalIdeal R))).ideal ↔
        orderReduction p (residue R) z ∈ (RingHom.ker (branchValue p chart t))^(Q.natDegree-1)
set_option maxHeartbeats 600000 in
theorem witt_jet (p : ℕ) [Fact p.Prime] : Nonempty (LiftedJet p (wittRing p)) := by
  let R := wittRing p
  let k := ResidueField R
  let hπ : Irreducible (p : R) := WittVector.irreducible p
  have : IsAdicComplete (maximalIdeal R) R := hπ.maximalIdeal_eq ▸ inferInstance
  have : IsAlgClosed k := Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.witt_residue_algClosed p
  let E : k ≃+* AlgebraicClosure (ZMod p) :=
    (Ideal.quotEquivOfEq hπ.maximalIdeal_eq).trans WittVector.quotientPEquiv
  have : CharP k p := charP_of_injective_ringHom (f := E.symm.toRingHom) E.symm.injective p
  let := ZMod.algebra k p
  obtain ⟨Q,_,hn,_,e,_,t,I,hI,he,⟨u,hu,hu₂⟩,hpoint,_,_,hgood⟩ := nonspecial_marked_point p k
  let Q' := Q.map (algebraMap (ZMod p) k)
  have hd : Q'.natDegree = Q.natDegree := natDegree_map ..
  have hk : RingHom.ker (algebraMap R k) = Ideal.span {(p:R)} := ker_residue.trans hπ.maximalIdeal_eq
  obtain ⟨s,hs,het,x,hx⟩ := modular_hilbert_jet (R := R) p residue_surjective (p:R) hk e
    (congrArg Prod.fst he) t u hu hu₂ (Q'.natDegree-1)
  let a := localizedParameter p R s
  have : Algebra.Smooth R (Localization.Away s) := smooth_localized_parameter p s het
  have hsm : Algebra.Smooth R (CoordinateRing R (powers a (Q'.natDegree-1))) := smooth_powers a _
  obtain ⟨y,hy⟩ := lift_hilbert_point R (Localization.Away s) (powers a (Q'.natDegree-1)) x
  refine ⟨⟨Q',hd ▸ hn,e,he,t,I,hI,hpoint,?_,s,hs,het,hsm,y,?_⟩⟩
  · rwa [hd]
  · intro z
    rw [hy]
    exact hx z
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood
