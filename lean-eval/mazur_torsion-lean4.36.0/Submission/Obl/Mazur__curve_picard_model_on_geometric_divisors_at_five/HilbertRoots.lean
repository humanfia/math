import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertDivisor
import Mathlib.RingTheory.Polynomial.Ideal
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
open AlgebraicGeometry CategoryTheory Polynomial
open scoped TensorProduct Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
variable {R A k : Type u} [CommRing R] [CommRing A] [Field k] [Algebra R A] [Algebra R k]
variable {a : A} {n : ℕ} (p : Point R (powers a n) k)
abbrev Point.Root := {z : k // z ∈ p.equation.roots}
def Point.rootEquiv : (p.Quot →ₐ[k] k) ≃ p.Root :=
  p.powerBasis.liftEquiv.trans (Equiv.subtypeEquivRight fun x => by
    rw [Polynomial.mem_roots p.equation_monic.ne_zero, ← p.powerBasis.minpolyGen_eq]
    simp [equation, IsRoot, aeval_def])
def Point.rootEval (z : p.Root) : k ⊗[R] A →ₐ[k] k :=
  (p.rootEquiv.symm z).comp (Ideal.Quotient.mkₐ k p.ideal)
theorem Point.rootEval_coordinate (z : p.Root) (f : k[X]) :
    p.rootEval z (coordinate a f) = f.eval z.val := by
  have h : (p.rootEquiv.symm z) p.powerBasis.gen = z.val :=
    congrArg Subtype.val (p.rootEquiv.apply_symm_apply z)
  change (p.rootEquiv.symm z) (Ideal.Quotient.mk p.ideal (coordinate a f)) = _
  rw [p.mk_coordinate, ← aeval_algHom_apply]
  change aeval ((p.rootEquiv.symm z) p.powerBasis.gen) f = _
  simp [h, aeval_def]
abbrev Point.rootPrime (z : p.Root) : PrimeSpectrum (k ⊗[R] A) :=
  ⟨RingHom.ker (p.rootEval z), RingHom.ker_isPrime _⟩
theorem Point.rootPrime_injective : Function.Injective p.rootPrime := by
  intro z w h
  have hz : coordinate a (X - C z.val) ∈ (p.rootPrime z).asIdeal := by
    change p.rootEval z (coordinate a _) = 0
    rw [p.rootEval_coordinate]; simp
  rw [h] at hz
  change p.rootEval w (coordinate a _) = 0 at hz
  rw [p.rootEval_coordinate, eval_sub, eval_X, eval_C, sub_eq_zero] at hz
  exact Subtype.ext hz.symm
theorem Point.rootPrime_eq_map (z : p.Root) :
    p.rootPrime z = (Spec.map (CommRingCat.ofHom (p.rootEval z).toRingHom)) (IsLocalRing.closedPoint k) := by
  apply PrimeSpectrum.ext
  change RingHom.ker _ = (IsLocalRing.maximalIdeal k).comap _
  rw [IsLocalRing.maximalIdeal_eq_bot]
  rfl
private theorem quotient_rational {B : Type u} [CommRing B] [Algebra k B] [Module.Finite k B]
    [IsAlgClosed k] (w : PrimeSpectrum B) :
    ∃ φ : B →ₐ[k] k, RingHom.ker φ = w.asIdeal := by
  let e := AlgEquiv.ofBijective (Algebra.ofId k (B ⧸ w.asIdeal))
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k))
  let φ := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k w.asIdeal)
  refine ⟨φ,?_⟩
  ext x
  change e.symm (Ideal.Quotient.mk w.asIdeal x) = 0 ↔ _
  rw [EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
theorem Point.range_quotient [IsAlgClosed k] :
    Set.range (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk p.ideal))) = Set.range p.rootPrime := by
  have : Module.Finite k p.Quot := Module.Finite.equiv p.coordinates.symm
  ext x
  constructor
  · rintro ⟨w,rfl⟩
    obtain ⟨φ,hφ⟩ := quotient_rational (k := k) w
    refine ⟨p.rootEquiv φ, PrimeSpectrum.ext ?_⟩
    change RingHom.ker ((p.rootEquiv.symm (p.rootEquiv φ)).comp _) = w.asIdeal.comap _
    rw [Equiv.symm_apply_apply, ← hφ]
    rfl
  · rintro ⟨z,rfl⟩
    exact ⟨⟨RingHom.ker (p.rootEquiv.symm z), RingHom.ker_isPrime _⟩, PrimeSpectrum.ext rfl⟩
theorem Point.local_root_equation (z : p.Root) [Algebra.FiniteType R A]
    (hu : (aeval (R := R) a).toRingHom.FormallyUnramified) :
    let P := (p.rootPrime z).asIdeal
    let g := coordinate (R := R) (T := k) a (X - C z.val)
    g ∈ P ∧ ∃ r : k ⊗[R] A, r - 1 ∈ P ∧ r • P ≤ Ideal.span {g} := by
  let P := (p.rootPrime z).asIdeal
  let σ := coordinate (R := R) (T := k) a
  have hc : P.comap σ.toRingHom = Ideal.span {X - C z.val} := by
    rw [← ker_evalRingHom]
    ext f
    change p.rootEval z (coordinate a f) = 0 ↔ f.eval z.val = 0
    rw [p.rootEval_coordinate]
  have hs : Function.Surjective ((Ideal.Quotient.mk P).comp σ.toRingHom) := by
    intro x
    obtain ⟨d,rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨C (p.rootEval z d), Ideal.Quotient.eq.mpr ?_⟩
    change p.rootEval z (coordinate a (C _) - d) = 0
    simp only [map_sub, p.rootEval_coordinate, eval_C, sub_self]
  let := σ.toRingHom.toAlgebra
  have : Algebra.FormallyUnramified k[X] (k ⊗[R] A) := unramified_coordinate hu
  have : IsNoetherianRing (k ⊗[R] A) := Algebra.FiniteType.isNoetherianRing k (k ⊗[R] A)
  constructor
  · change p.rootEval z (coordinate a _) = 0
    rw [p.rootEval_coordinate]; simp
  · exact UnramifiedIdeal.exists_generator P (IsNoetherian.noetherian _) hs _ hc
theorem Point.card_roots [IsAlgClosed k] : p.equation.roots.card = n :=
  (IsAlgClosed.splits p.equation).natDegree_eq_card_roots.symm.trans p.powerBasis.natDegree_minpolyGen
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
