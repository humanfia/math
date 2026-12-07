import Submission.Obl.Mazur__hecke_field_factor_rational_point_height.CurveEuler
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.EulerNeighborhood
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory IsLocalRing
open Submission.Lib.CurvePicard Submission.Lib.FiniteProjectiveLineFiber
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open Submission.Obl.Mazur__hecke_field_factor_rational_point_height.CurveEuler
open HilbertChart FrameSections
universe u
noncomputable section
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
/-- Near a point of a noetherian affine scheme every point has a common
minimal prime with the chosen point. -/
theorem common_prime_near [IsNoetherianRing A] (z : PrimeSpectrum A) :
    ∃ U : (Spec (.of A)).Opens, z ∈ U ∧ ∀ y ∈ U,
      ∃ q : Ideal A, q.IsPrime ∧ q ≤ z.asIdeal ∧ q ≤ y.asIdeal := by
  classical
  let bad := {q : Ideal A | q ∈ minimalPrimes A ∧ ¬ q ≤ z.asIdeal}
  have fin : bad.Finite := ((⊥ : Ideal A).finite_minimalPrimes_of_isNoetherianRing A).sep _
  let U : (Spec (.of A)).Opens := ⟨(⋃ q ∈ bad, PrimeSpectrum.zeroLocus (q : Set A))ᶜ,
    (fin.isClosed_biUnion (fun _ _ ↦ PrimeSpectrum.isClosed_zeroLocus _)).isOpen_compl⟩
  refine ⟨U,?_,?_⟩
  · rintro (hz : z ∈ ⋃ q ∈ bad, PrimeSpectrum.zeroLocus (q : Set A))
    obtain ⟨q,hq,hz⟩ := Set.mem_iUnion₂.mp hz
    exact hq.2 hz
  · intro y hy
    have : y.asIdeal.IsPrime := y.isPrime
    obtain ⟨q,hq,hqy⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal A)) (J := y.asIdeal) bot_le
    refine ⟨q,hq.1.1,?_,hqy⟩
    by_contra h
    exact hy (Set.mem_iUnion₂.mpr ⟨q,⟨hq,h⟩,hqy⟩)
private theorem factor_quotient {E : Type u} [Field E] [Algebra R E]
    (v : affineTest R E ⟶ affineTest R A) (q : Ideal A) (hq : q ≤ (v.left (closedPoint E)).asIdeal) :
    ∃ w : affineTest R E ⟶ affineTest R (A ⧸ q), w ≫ testMap (Ideal.Quotient.mkₐ R q) = v := by
  let e := Spec.homEquivAlgHom (R := R) (A := A) (B := E)
  let f := e ⟨v.left,v.w⟩
  have hv : testMap f = v := Over.OverMorphism.ext (congrArg Subtype.val (e.symm_apply_apply _))
  rw [← hv] at hq
  change q ≤ Ideal.comap f.toRingHom (maximalIdeal E) at hq
  rw [maximalIdeal_eq_bot] at hq
  let g := Ideal.Quotient.liftₐ q f (fun a ha ↦ hq ha)
  refine ⟨testMap g,?_⟩
  rw [← hv]
  apply Over.OverMorphism.ext
  exact (Spec.map_comp (CommRingCat.ofHom (Ideal.Quotient.mk q)) (CommRingCat.ofHom g.toRingHom)).symm
variable {C : Over (Spec (.of R))} (P : PencilCover C.hom)
private theorem index_eq_on_component (q : Ideal A) [q.IsPrime]
    {E K : Type u} [Field E] [Field K] [Algebra R E] [Algebra R K]
    (x : affineTest R E ⟶ affineTest R A) (y : affineTest R K ⟶ affineTest R A)
    (hx : q ≤ (x.left (closedPoint E)).asIdeal) (hy : q ≤ (y.left (closedPoint K)).asIdeal)
    (L : Picard.Group (C ⊗ affineTest R A).left) : fiberIndex P x L = fiberIndex P y L := by
  let j := testMap (Ideal.Quotient.mkₐ R q)
  obtain ⟨x',hx'⟩ := factor_quotient x q hx
  obtain ⟨y',hy'⟩ := factor_quotient y q hy
  obtain ⟨n,hn⟩ := affine_constant P (Picard.pull (C ◁ j).left L)
  rw [← hx',← hy',fiberIndex_comp,fiberIndex_comp]
  exact (hn E x').trans (hn K y').symm
private theorem lift_field {T V : Over (Spec (.of R))} (j : V ⟶ T) [IsOpenImmersion j.left]
    {K : Type u} [Field K] [Algebra R K] (x : affineTest R K ⟶ T)
    (h : x.left (closedPoint K) ∈ Set.range j.left) : ∃ x' : affineTest R K ⟶ V, x' ≫ j = x := by
  have hi : Set.range x.left ⊆ Set.range j.left := by
    rintro _ ⟨y,rfl⟩
    exact (Subsingleton.elim (α := PrimeSpectrum K) y (closedPoint K)) ▸ h
  exact ⟨PicardDescent.lift j x hi,PicardDescent.lift_fac ..⟩
/-- The equality of two fiber Euler characteristics persists on an open
neighborhood of any test point where they agree. -/
theorem equal_near {T : Over (Spec (.of R))} [IsLocallyNoetherian T.left]
    {K : Type u} [Field K] [Algebra R K] (x : affineTest R K ⟶ T)
    (L N : Picard.Group (C ⊗ T).left) (h : fiberIndex P x L = fiberIndex P x N) :
    ∃ U : T.left.Opens, x.left (closedPoint K) ∈ U ∧
      ∀ (E : Type u) [Field E] [Algebra R E] (y : affineTest R E ⟶ T),
        y.left (closedPoint E) ∈ U → fiberIndex P y L = fiberIndex P y N := by
  obtain ⟨V,hV,hx,-⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top (x.left (closedPoint K)))
  let := openScalars T.hom V
  let j := chartTest T ⟨V,hV⟩
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion hV.fromSpec)
  have : IsNoetherianRing Γ(T.left,V) := IsLocallyNoetherian.component_noetherian ⟨V,hV⟩
  obtain ⟨x',hx'⟩ := lift_field j x (hV.range_fromSpec.symm ▸ hx)
  obtain ⟨U,hU,common⟩ := common_prime_near (x'.left (closedPoint K))
  refine ⟨j.left ''ᵁ U,⟨_,hU,congrArg (fun f : affineTest R K ⟶ T ↦ f.left (closedPoint K)) hx'⟩,?_⟩
  intro E _ _ y hy
  obtain ⟨z,hz,eq⟩ := hy
  obtain ⟨y',hy'⟩ := lift_field j y ⟨z,eq⟩
  have eq' : y'.left (closedPoint E) = z := j.left.isOpenEmbedding.injective
    ((congrArg (fun f : affineTest R E ⟶ T ↦ f.left (closedPoint E)) hy').trans eq.symm)
  obtain ⟨q,hq,hqx,hqy⟩ := common _ (eq' ▸ hz)
  have same (M : Picard.Group (C ⊗ T).left) : fiberIndex P x M = fiberIndex P y M := by
    rw [← hx',← hy',fiberIndex_comp,fiberIndex_comp]
    exact index_eq_on_component P q x' y' hqx hqy _
  exact (same L).symm.trans (h.trans (same N))
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.EulerNeighborhood
