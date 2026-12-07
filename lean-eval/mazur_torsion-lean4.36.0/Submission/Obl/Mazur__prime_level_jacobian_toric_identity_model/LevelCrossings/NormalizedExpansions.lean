-- From o098/x0227 at 2d2e165.
-- Adapted from o035/x0177, NormalizedExpansions.lean at 1ce2afd.
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.MarkedModularField
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.LevelExpansions
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open Polynomial Submission.Lib.PrimeModularPolynomial Submission.Lib.ModularPolynomialChart
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeLevelModularUnit
open scoped Polynomial
noncomputable section
private theorem poly_subring {R S : Type*} [CommRing R] [CommRing S]
    (f : R[X] →+* S) (T : Subring S) (hC : ∀ r, f (C r) ∈ T) (hX : f X ∈ T) :
    ∀ P, f P ∈ T := by
  intro P
  induction P using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add]; exact T.add_mem ha hb
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow]
    exact T.mul_mem (hC r) (T.pow_mem hX n)
private theorem bivar_subring {S : Type*} [CommRing S] (f : ℤ[X][X] →+* S) (T : Subring S)
    (hX : f (C X) ∈ T) (hY : f X ∈ T) : ∀ P, f P ∈ T :=
  poly_subring f T (poly_subring (f.comp C) T (fun r => by
    have e : ((f.comp C).comp C) r = (r:S) := DFunLike.congr_fun (Subsingleton.elim _ (Int.castRingHom S)) r
    exact e ▸ intCast_mem T r) hX) hY
variable (p : ℕ) [hp : Fact p.Prime]
private theorem all_normal_expansions {N : Type*} [CommRing N] (B : ℤ[X][X] →+* N)
    (E : N →+* CuspSeriesField) (r : N →+* LevelSeriesField p)
    (hX : (E (B (C X)),r (B (C X))) ∈ levelSeriesGraph p)
    (hY : (E (B X),r (B X)) ∈ levelSeriesGraph p)
    (hden : ∀ x : N, ∃ d a : ℤ[X][X], r (B d) ≠ 0 ∧ B a = B d*x) :
    ∀ x : N, (E x,r x) ∈ levelSeriesGraph p := by
  let f := (E.prod r).comp B
  have h (P) : f P ∈ levelSeriesGraph p := bivar_subring f _ hX hY P
  intro x
  obtain ⟨d,a,hd,ha⟩ := hden x
  apply specializes_of_mul _ _ integerSeries_injective (h d) hd
  change (E (B d)*E x,r (B d)*r x) ∈ _
  rw [← map_mul,← map_mul,← ha]
  exact h a
abbrev finiteOrderField := FractionRing (AdjoinRoot (phi p))
/-- Inclusion of the normalized finite-j model into the marked function field. -/
def normalInField (e : functionField p ≃+* finiteOrderField p) :
    primeFiniteJModel p →+* functionField p :=
  e.symm.toRingHom.comp (integralClosure ℤ[X] (finiteOrderField p)).val.toRingHom
/-- Both polynomial restrictions of every normalized section have the
q-expansions obtained by direct specialization on their marked cusps. -/
theorem normalized_level_expansions (e : functionField p ≃+* finiteOrderField p)
    (he₀ : e (jBase p) = algebraMap ℤ[X] _ X)
    (he₁ : e (jTarget p) = algebraMap (AdjoinRoot (phi p)) _ (AdjoinRoot.root _))
    (w : functionField p ≃+* functionField p) (hw : w (jBase p) = jTarget p)
    (hw' : w (jTarget p) = jBase p) :
    ∃ (F : primeFiniteJModel p →+* (ZMod p)[X] × (ZMod p)[X]) (I : Ideal (ZMod p)[X]),
      RingHom.ker F = Ideal.span {(p:primeFiniteJModel p)} ∧ X-X^(p*p) ∈ I ∧
      (∀ z, z ∈ F.range ↔ z.2-z.1.comp (X^p) ∈ I) ∧
      F (algebraMap ℤ[X] (primeFiniteJModel p) X) = (X,X^p) ∧
      ∀ b, ((normalInField p e b).val,aeval (levelJ p) (F b).1) ∈ levelSeriesGraph p ∧
        ((w (normalInField p e b)).val,aeval (levelJ p) (F b).2) ∈ levelSeriesGraph p := by
  let P := phi p
  let T := (ZMod p)[X]
  have hm := (phi_monic_natDegree p).1
  let B := (planeOrderInNormalization P hm).comp (AdjoinRoot.mk P)
  let ι := normalInField p e
  have b₀ : ι (B (C X)) = jBase p := by
    apply e.injective
    rw [he₀,show e (ι (B (C X))) = (B (C X)).val from e.apply_symm_apply _]
    change algebraMap (AdjoinRoot P) _ (AdjoinRoot.mk P (C X)) = _
    rw [AdjoinRoot.mk_C]
    exact (IsScalarTower.algebraMap_apply ℤ[X] (AdjoinRoot P) (finiteOrderField p) X).symm
  have b₁ : ι (B X) = jTarget p := by
    apply e.injective
    rw [he₁]
    exact e.apply_symm_apply _
  obtain ⟨F,I,hk,hi,hr,hmark,hden⟩ := normalized_graph_fiber_with_denominators p P
    (prime_modular_polynomial_mod_level p) hm
    (natDegree_pos_iff_degree_pos.mp (by rw [(phi_monic_natDegree p).2]; omega))
    (prime_modular_equation p)
  have F₀ : F (B (C X)) = (X,X^p) := by
    refine (hmark (C X)).trans ?_
    apply Prod.ext
    · change aevalAeval (X : T) (X^p) _ = X
      simp
    · change aevalAeval (X^p) (X : T) _ = X^p
      simp
  have F₁ : F (B X) = (X^p,X) := by
    refine (hmark X).trans ?_
    apply Prod.ext <;> change aevalAeval _ _ _ = _ <;> simp
  let g := (aeval (R := ZMod p) (levelJ p)).toRingHom
  have hg : Function.Injective g := transcendental_iff_injective.mp (levelJ_transcendental p)
  let r := g.comp ((RingHom.fst T T).comp F)
  let s := g.comp ((RingHom.snd T T).comp F)
  have G₀ : r (B (C X)) = levelJ p := by change g (F _).1 = _; rw [F₀]; exact aeval_X _
  have G₁ : r (B X) = (levelJ p)^p := by change g (F _).1 = _; rw [F₁]; exact (map_pow g X p).trans (congrArg (·^p) (aeval_X _))
  have J₀ : s (B (C X)) = (levelJ p)^p := by change g (F _).2 = _; rw [F₀]; exact (map_pow g X p).trans (congrArg (·^p) (aeval_X _))
  have J₁ : s (B X) = levelJ p := by change g (F _).2 = _; rw [F₁]; exact aeval_X _
  obtain ⟨h₀,h₁⟩ := level_j_expansions p
  let E := (functionField p).subtype.comp ι
  let E' := (functionField p).subtype.comp (w.toRingHom.comp ι)
  have direct := all_normal_expansions p B E r (by change ((ι _).val,_) ∈ _; rwa [b₀,G₀])
    (by change ((ι _).val,_) ∈ _; rwa [b₁,G₁]) (fun x => by
      obtain ⟨d,a,hd,_,ha⟩ := hden x
      exact ⟨d,a,(map_ne_zero_iff g hg).mpr hd,ha⟩)
  have reverse := all_normal_expansions p B E' s (by change ((w (ι _)).val,_) ∈ _; rwa [b₀,hw,J₀])
    (by change ((w (ι _)).val,_) ∈ _; rwa [b₁,hw',J₁]) (fun x => by
      obtain ⟨d,a,_,hd,ha⟩ := hden x
      exact ⟨d,a,(map_ne_zero_iff g hg).mpr hd,ha⟩)
  have coord : B (C X) = algebraMap ℤ[X] (primeFiniteJModel p) X := by
    apply Subtype.ext
    change algebraMap (AdjoinRoot P) _ (AdjoinRoot.mk P (C X)) = _
    rw [AdjoinRoot.mk_C]
    exact (IsScalarTower.algebraMap_apply ℤ[X] (AdjoinRoot P) (finiteOrderField p) X).symm
  exact ⟨F,I,hk,hi,hr,coord ▸ F₀,fun x => ⟨direct x,reverse x⟩⟩
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
