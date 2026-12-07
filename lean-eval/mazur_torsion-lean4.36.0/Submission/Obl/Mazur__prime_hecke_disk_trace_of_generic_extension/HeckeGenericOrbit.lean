import Submission.Obl.Mazur__prime_hecke_disk_trace_of_generic_extension.HeckeCorrespondence
import Submission.Lib.PrimeChartCusps.Fricke
namespace Submission.Obl.Mazur__prime_hecke_disk_trace_of_generic_extension
open PowerSeries Submission.Lib.ModularCuspChart Submission.Lib.ModularPolynomialChart
open Submission.Lib.PrimeModularPolynomial
open scoped PowerSeries
noncomputable section
private abbrev Fr := FractionRing BaseRing⟦X⟧
private abbrev ι := algebraMap BaseRing⟦X⟧ Fr
local instance : CharZero BaseRing⟦X⟧ := PowerSeries.constantCoeff.charZero
local instance : CharZero Fr := IsFractionRing.charZero _
/-- The two degeneracy coordinates in the actual chart function field. -/
def sourceJ (p : ℕ) : functionField p := ⟨(ι invJ)⁻¹, (functionField p).inv_mem
  (Subfield.subset_closure (Or.inl ⟨invJ, Algebra.subset_adjoin rfl, rfl⟩))⟩
def targetJ (p : ℕ) : functionField p := ⟨(ι (PowerSeries.subst (X^p) invJ))⁻¹,
  (functionField p).inv_mem (Subfield.subset_closure (Or.inr rfl))⟩
/-- All rational constants lie in the prime subfield, so j and j_p alone
generate this field even as an abstract field of characteristic zero. -/
theorem chartField_generated_by_pair (p : ℕ) :
    Subfield.closure ({sourceJ p, targetJ p} : Set (functionField p)) = ⊤ := by
  let H := Subfield.closure ({sourceJ p, targetJ p} : Set (functionField p))
  apply Submission.Lib.PrimeChartCusps.parameter_generators p H
  · have hs : (Submission.Lib.PrimeChartCusps.sourceParameter p)⁻¹ ∈ H :=
      Subfield.subset_closure (Set.mem_insert _ _ : sourceJ p ∈ ({sourceJ p, targetJ p} : Set _))
    simpa only [inv_inv] using H.inv_mem hs
  · have ht : (Submission.Lib.PrimeChartCusps.targetParameter p)⁻¹ ∈ H :=
      Subfield.subset_closure (show targetJ p ∈ ({sourceJ p,targetJ p} : Set _) by simp)
    simpa only [inv_inv] using H.inv_mem ht
theorem chartField_hom_ext {L : Type*} [Field L] (p : ℕ) {f g : functionField p →+* L}
    (h : f (sourceJ p) = g (sourceJ p)) (h' : f (targetJ p) = g (targetJ p)) : f = g := by
  apply RingHom.eq_of_eqOn_of_field_closure_eq_top (chartField_generated_by_pair p)
  rintro _ (rfl | rfl) <;> assumption
/-- The ℓ+1 Hecke branches away from p, and the p returning branches at p. -/
abbrev PrimeHeckeIndex (p l : ℕ) := {i : Option (ZMod l) // p ≠ l ∨ i ≠ none}
def primeHeckeIncidence {L : Type*} [Field L] (p l : ℕ) [Fact p.Prime] [Fact l.Prime]
    (u v x y : L) : Prop :=
  bivarEval (phi l) u x = 0 ∧ if p = l then x ≠ v ∧ y = u
    else bivarEval (phi l) v y = 0 ∧ bivarEval (phi p) x y = 0
theorem map_primeHeckeIncidence {L M : Type*} [Field L] [Field M] (f : L →+* M)
    (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (u v x y : L) :
    primeHeckeIncidence p l (f u) (f v) (f x) (f y) ↔ primeHeckeIncidence p l u v x y := by
  by_cases h : p = l <;> simp [primeHeckeIncidence,h,← map_bivarEval,f.injective.eq_iff]
theorem primeHeckeIncidence_iff {L : Type*} [Field L] (e : CuspLaurentField →+* L)
    (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (x y : L) :
    primeHeckeIncidence p l (e (branchJ (p*l) 1)) (e (branchJ (p*l*p) 1)) x y ↔
      ∃ i : PrimeHeckeIndex p l, x = e (heckeChartPair p l i.val).1 ∧ y = e (heckeChartPair p l i.val).2 := by
  by_cases h : p = l
  · subst l
    simp only [primeHeckeIncidence,ite_true,upChartPair_incidence]
    constructor
    · rintro ⟨b,he⟩
      exact ⟨⟨some b, Or.inr (Option.some_ne_none _)⟩,he⟩
    · rintro ⟨⟨(_ | b),hi⟩,he⟩
      · simp at hi
      · exact ⟨b,he⟩
  · simp only [primeHeckeIncidence,ite_eq_right h,heckeChartPair_incidence _ _ _ h]
    exact ⟨fun ⟨i,hi⟩ => ⟨⟨i,Or.inl h⟩,hi⟩,fun ⟨i,hi⟩ => ⟨i.val,hi⟩⟩
def genericHeckeBase (p l : ℕ) [NeZero p] [NeZero l] : functionField p →+* CuspLaurentField :=
  (chartBranchMap (p*l) 1 one_ne_zero).comp (functionField p).subtype
def genericHeckeBranch (p l : ℕ) [NeZero p] [NeZero l] (i : PrimeHeckeIndex p l) :
    functionField p →+* CuspLaurentField := (heckeBranchEmbedding p l i.val).comp (functionField p).subtype
theorem genericHeckeBase_pair (p l : ℕ) [NeZero p] [NeZero l] :
    (genericHeckeBase p l (sourceJ p),genericHeckeBase p l (targetJ p)) =
      (branchJ (p*l) 1, branchJ (p*l*p) 1) := by
  apply Prod.ext (chartBranchMap_j (p*l) 1 one_ne_zero)
  change (chartBranchMap (p*l) 1 one_ne_zero) (ι (subst (X^p) invJ))⁻¹ = _
  rw [chartBranchMap_jp,one_pow]
theorem genericHeckeBranch_pair (p l : ℕ) [NeZero p] [NeZero l] (i : PrimeHeckeIndex p l) :
    (genericHeckeBranch p l i (sourceJ p), genericHeckeBranch p l i (targetJ p)) = heckeChartPair p l i.val :=
  heckeChartPair_coordinates p l i.val
theorem genericHeckeBranch_injective (p l : ℕ) [Fact p.Prime] [Fact l.Prime] :
    Function.Injective (fun i : PrimeHeckeIndex p l => genericHeckeBranch p l i (sourceJ p)) := by
  have h (i : PrimeHeckeIndex p l) : genericHeckeBranch p l i (sourceJ p) = primeCuspBranches l p 1 i.val := by
    exact (congrArg Prod.fst (genericHeckeBranch_pair p l i)).trans (primeCuspBranches_at_one l p i.val).symm
  apply fun a b he => Subtype.ext (primeCuspBranches_injective l p 1 one_ne_zero ?_)
  rwa [← h, ← h]
theorem genericHeckeIncidence_iff {L : Type*} [Field L] (e : CuspLaurentField →+* L)
    (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (x y : L) :
    primeHeckeIncidence p l (e (genericHeckeBase p l (sourceJ p))) (e (genericHeckeBase p l (targetJ p))) x y ↔
      ∃ i : PrimeHeckeIndex p l, x = e (genericHeckeBranch p l i (sourceJ p)) ∧
        y = e (genericHeckeBranch p l i (targetJ p)) := by
  have hb := genericHeckeBase_pair p l
  have hh := genericHeckeBranch_pair p l
  simpa only [show genericHeckeBase p l (sourceJ p) = _ from congrArg Prod.fst hb,
    show genericHeckeBase p l (targetJ p) = _ from congrArg Prod.snd hb,
    show ∀ i, genericHeckeBranch p l i (sourceJ p) = _ from fun i => congrArg Prod.fst (hh i),
    show ∀ i, genericHeckeBranch p l i (targetJ p) = _ from fun i => congrArg Prod.snd (hh i)]
    using primeHeckeIncidence_iff e p l x y
private theorem integral_of_modular_equation {k D : Type*} [Field k] [Field D] [Algebra k D]
    (l : ℕ) [Fact l.Prime] (u : k) (x : D) (h : bivarEval (phi l) (algebraMap k D u) x = 0) :
    IsIntegral k x := by
  let G := Polynomial.eval₂RingHom (Int.castRingHom k) u
  refine ⟨(phi l).map G, (phi_monic_natDegree l).1.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  have he : (algebraMap k D).comp G = Polynomial.eval₂RingHom (Int.castRingHom D) (algebraMap k D u) :=
    Polynomial.ringHom_ext' (Subsingleton.elim _ _) (by simp [G])
  rw [he]
  exact h
/-- All generic prime Hecke branches are defined over one Galois extension,
where the Galois action permutes the actual embeddings of the chart function field. -/
theorem exists_galois_hecke_orbit (p l : ℕ) [Fact p.Prime] [Fact l.Prime] :
    ∃ (D : Type) (_ : Field D) (_ : Algebra (functionField p) D) (_ : IsGalois (functionField p) D)
      (inc : D →+* AlgebraicClosure CuspLaurentField)
      (g : PrimeHeckeIndex p l → functionField p →+* D),
      inc.comp (algebraMap (functionField p) D) =
        (algebraMap _ _).comp (genericHeckeBase p l) ∧
      (∀ i, inc.comp (g i) = (algebraMap _ _).comp (genericHeckeBranch p l i)) ∧
      (∀ σ : D ≃ₐ[functionField p] D, ∃ perm : Equiv.Perm (PrimeHeckeIndex p l),
        ∀ i, σ.toRingHom.comp (g i) = g (perm i)) := by
  classical
  let K := functionField p
  let Ω := AlgebraicClosure CuspLaurentField
  let e := algebraMap CuspLaurentField Ω
  let : Algebra K Ω := (e.comp (genericHeckeBase p l)).toAlgebra
  let C := algebraicClosure K Ω
  let b := algebraMap K C
  let t := sourceJ p
  let v := targetJ p
  let h (i : PrimeHeckeIndex p l) := e.comp (genericHeckeBranch p l i)
  have hsat (i) : primeHeckeIncidence p l (algebraMap K Ω t) (algebraMap K Ω v) (h i t) (h i v) :=
    (genericHeckeIncidence_iff e p l _ _).mpr ⟨i,rfl,rfl⟩
  have hall (i) : ∀ x, h i x ∈ C := by
    have hi := hsat i
    have h₁ := integral_of_modular_equation l t _ hi.1
    have h₂ : IsIntegral K (h i v) := by
      have hi' := hi.2
      by_cases he : p = l
      · rw [ite_eq_left he] at hi'
        rw [hi'.2]
        exact isIntegral_algebraMap
      · rw [ite_eq_right he] at hi'
        exact integral_of_modular_equation l v _ hi'.1
    have hle : Subfield.closure ({t,v} : Set K) ≤ C.toSubfield.comap (h i) := by
      apply Subfield.closure_le.mpr
      rintro x (rfl | rfl)
      · exact mem_algebraicClosure_iff'.mpr h₁
      · exact mem_algebraicClosure_iff'.mpr h₂
    rw [show Subfield.closure ({t,v} : Set K) = ⊤ from chartField_generated_by_pair p] at hle
    exact fun x => hle (Set.mem_univ x)
  let g (i : PrimeHeckeIndex p l) : K →+* C := (h i).codRestrict C (hall i)
  let inc := C.val.toRingHom
  refine ⟨C, inferInstance, inferInstance, IsAlgClosure.isGalois K C, inc, g, rfl, fun _ => rfl, ?_⟩
  intro σ
  have conj (i : PrimeHeckeIndex p l) : ∃ j, σ.toRingHom.comp (g i) = g j := by
    have hs : primeHeckeIncidence p l (b t) (b v) (g i t) (g i v) :=
      (map_primeHeckeIncidence inc p l _ _ _ _).mp (hsat i)
    have hs' := (map_primeHeckeIncidence σ.toRingHom p l _ _ _ _).mpr hs
    change primeHeckeIncidence p l (σ (algebraMap K C t)) (σ (algebraMap K C v))
      (σ (g i t)) (σ (g i v)) at hs'
    rw [σ.commutes,σ.commutes] at hs'
    have hh := (map_primeHeckeIncidence inc p l _ _ _ _).mpr hs'
    obtain ⟨j,hj,hj'⟩ := (genericHeckeIncidence_iff e p l _ _).mp hh
    exact ⟨j, chartField_hom_ext p (inc.injective hj) (inc.injective hj')⟩
  choose perm heq using conj
  have hinj : Function.Injective perm := by
    intro i j hh
    have H := (heq i).trans ((congrArg g hh).trans (heq j).symm)
    apply genericHeckeBranch_injective p l
    apply e.injective
    exact congrArg inc (σ.injective (RingHom.congr_fun H t))
  exact ⟨Equiv.ofBijective perm (Finite.injective_iff_bijective.mp hinj),heq⟩
end
end Submission.Obl.Mazur__prime_hecke_disk_trace_of_generic_extension
