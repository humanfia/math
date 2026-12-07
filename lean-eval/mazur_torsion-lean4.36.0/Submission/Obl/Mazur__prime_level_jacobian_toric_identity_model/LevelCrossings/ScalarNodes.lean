import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.GeometricCrossings
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicard.FrameNaturality
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open Polynomial TensorProduct NodalPicard
open scoped Polynomial TensorProduct
noncomputable section
variable {k : Type*} [Field k] [IsAlgClosed k] (A : Type*) [CommRing A] [Algebra k A]
/-- The reduced roots of a separable polynomial over k continue to test
divisibility after arbitrary extension of scalars, including nilpotent thickenings. -/
theorem mapped_dvd_iff (P : k[X]) (h : P.Separable) (q : A[X]) :
    P.map (algebraMap k A) ∣ q ↔ ∀ i : nodeSet P, q.eval (algebraMap k A i.val) = 0 := by
  classical
  let J := nodeSet P
  let r := algebraMap k A
  let factors (i : J) := (X-C (r i.val) : A[X])
  have prod : C P.leadingCoeff * (∏ i : J, (X-C i.val : k[X])) = P := by
    rw [Finset.prod_coe_sort P.roots.toFinset (fun i : k ↦ (X - C i : k[X]))]
    change C P.leadingCoeff * (P.roots.toFinset.val.map (fun x ↦ X-C x)).prod = P
    rw [Multiset.toFinset_val,(nodup_roots h).dedup]
    exact C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
  have image : P.map r = C (r P.leadingCoeff) * ∏ i, factors i := by
    apply Eq.symm
    simpa only [Polynomial.map_mul,Polynomial.map_prod,Polynomial.map_sub,map_X,map_C,factors]
      using congrArg (Polynomial.map r) prod
  have hu : IsUnit (C (r P.leadingCoeff) : A[X]) :=
    ((isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr h.ne_zero)).map r).map C
  rw [image]
  constructor
  · intro hz i
    exact dvd_iff_isRoot.mp ((Finset.dvd_prod_of_mem factors (Finset.mem_univ i)).trans
      ((dvd_mul_left _ _).trans hz))
  · intro hz
    have cp : Pairwise (fun i j ↦ IsCoprime (factors i) (factors j)) := by
      intro i j hij
      apply isCoprime_X_sub_C_of_isUnit_sub
      simpa only [← map_sub] using (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Subtype.val_injective.ne hij))).map r
    have d := Fintype.prod_dvd_of_coprime cp (fun i ↦ dvd_iff_isRoot.mpr (hz i))
    exact (show C (r P.leadingCoeff) * ∏ i, factors i ∣ ∏ i, factors i from
      ⟨(hu.unit⁻¹).val,by rw [mul_right_comm,hu.mul_val_inv,one_mul]⟩).trans d
/-- The marked polynomial conductor square over a general k-algebra A. -/
theorem scalarGluing_eq_nodes (p : ℕ) (P : k[X]) (hP : P.Separable) :
    (polynomialGluing p (P.map (algebraMap k A))).toSubring = gluedPair
      (nodeEvaluation (fun i : nodeSet P ↦ algebraMap k A (i.val^p)))
      (nodeEvaluation (fun i : nodeSet P ↦ algebraMap k A i.val)) := by
  ext z
  change z ∈ polynomialGluing p _ ↔ (fun i : nodeSet P ↦ z.1.eval (algebraMap k A (i.val^p))) =
    (fun i : nodeSet P ↦ z.2.eval (algebraMap k A i.val))
  rw [mem_polynomialGluing,mapped_dvd_iff A _ hP,funext_iff]
  simp only [eval_sub,eval_comp,eval_pow,eval_X,map_pow,sub_eq_zero]
  exact forall_congr' fun _ ↦ eq_comm
/-- The affine marked gluing coordinates on every coefficient ring. -/
def scalarNodes (p : ℕ) (P : k[X]) (hP : P.Separable) :
    (A ⊗[k] polynomialGluing p P) ≃+* gluedPair
      (nodeEvaluation (fun i : nodeSet P ↦ algebraMap k A (i.val^p)))
      (nodeEvaluation (fun i : nodeSet P ↦ algebraMap k A i.val)) :=
  (polynomialGluing_baseChange A p P).toRingEquiv.trans (RingEquiv.subringCongr (scalarGluing_eq_nodes A p P hP))
theorem scalarNodes_tmul (p : ℕ) (P : k[X]) (hP : P.Separable) (c : A) (z : polynomialGluing p P) :
    (scalarNodes A p P hP (c ⊗ₜ[k] z)).val =
      (C c * z.val.1.map (algebraMap k A),C c * z.val.2.map (algebraMap k A)) := by
  change (polynomialGluing_baseChange A p P (c ⊗ₜ[k] z)).val = _
  rw [show c ⊗ₜ[k] z = c • (1 ⊗ₜ[k] z : A ⊗[k] polynomialGluing p P) by rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one],
    map_smul]
  change c • (polynomialGluing_baseChange A p P (1 ⊗ₜ[k] z)).val = _
  rw [polynomialGluing_baseChange_one_tmul]
  exact Prod.ext (Polynomial.smul_eq_C_mul ..) (Polynomial.smul_eq_C_mul ..)
variable {A} {B : Type*} [CommRing B] [Algebra k B] (f : A →ₐ[k] B)
omit [IsAlgClosed k] in
theorem scalarEvaluation_natural {ι : Type*} (a : ι → k) :
    (nodeEvaluation ((algebraMap k B) ∘ a)).comp (mapRingHom f.toRingHom) =
      (mapNodes f.toRingHom).comp (nodeEvaluation ((algebraMap k A) ∘ a)) := by
  have h : (algebraMap k B) ∘ a = f.toRingHom ∘ ((algebraMap k A) ∘ a) :=
    funext fun i ↦ (f.commutes (a i)).symm
  rw [h]
  exact evaluation_square f.toRingHom _
/-- Both polynomial branch coordinates commute with scalar changes on the
tensor presentation of the finite chart. -/
theorem scalarNodes_natural (p : ℕ) (P : k[X]) (hP : P.Separable) (x : A ⊗[k] polynomialGluing p P) :
    pairMap (scalarEvaluation_natural f (fun i : nodeSet P ↦ i.val^p))
      (scalarEvaluation_natural f (fun i : nodeSet P ↦ i.val)) (scalarNodes A p P hP x) =
      scalarNodes B p P hP ((Algebra.TensorProduct.map f (AlgHom.id k (polynomialGluing p P))) x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul c z =>
    rw [Algebra.TensorProduct.map_tmul,AlgHom.id_apply]
    apply Subtype.ext
    change (((scalarNodes A p P hP (c ⊗ₜ[k] z)).val.1.map f.toRingHom),
      ((scalarNodes A p P hP (c ⊗ₜ[k] z)).val.2.map f.toRingHom)) = _
    rw [scalarNodes_tmul,scalarNodes_tmul]
    simp only [Polynomial.map_mul,map_C,Polynomial.map_map]
    rw [show f.toRingHom.comp (algebraMap k A) = algebraMap k B from f.comp_algebraMap]
    rfl
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
