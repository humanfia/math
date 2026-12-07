import Submission.Obl.Mazur__hecke_endomorphism_first_coefficient.TraceExtension
import Submission.Lib.HeckePrimeIndex
/-! Adapted from: here:o037
The integral prime Hecke correspondence and its trace on the cusp disk. -/
namespace Submission.Obl.Mazur__hecke_endomorphism_first_coefficient
open AlgebraicGeometry CategoryTheory MonObj PowerSeries
open Submission.Lib.ModularCuspChart Submission.Lib.PointedAlbanese Submission.Lib.HeckeCuspDisk
open Submission.Lib.PrimeChartNormalization Submission.Lib.PrimeModularPolynomial
open Submission.Obl.Mazur__prime_hecke_disk_trace_of_generic_extension
open scoped PowerSeries
noncomputable section
local instance : CharZero BaseRing⟦X⟧ := PowerSeries.constantCoeff.charZero
local instance : CharZero (FractionRing BaseRing⟦X⟧) := IsFractionRing.charZero _
local instance : CharZero ℂ⟦X⟧ := PowerSeries.constantCoeff.charZero
local instance : CharZero CuspLaurentField := IsFractionRing.charZero _
private abbrev cuspFieldRing (p : ℕ) [NeZero p] : ℂ⟦X⟧ →+* CuspLaurentField :=
  (algebraMap ℂ⟦X⟧ CuspLaurentField).comp (expand p (NeZero.ne p)).toRingHom
private abbrev cuspFieldPoint (p : ℕ) [NeZero p] :
    fieldDomain CuspLaurentField ⟶ testScheme (diskBaseMap complexEmbedding) :=
  testMap (cuspFieldRing p) (Submission.Lib.AbelSumDetection.baseHom_ext _ _)
private theorem cuspFieldPoint_dominant (p : ℕ) [NeZero p] : IsDominant (cuspFieldPoint p).left := by
  have hinj : Function.Injective (cuspFieldRing p) := by
    apply (IsFractionRing.injective ℂ⟦X⟧ CuspLaurentField).comp
    intro a b h
    ext m
    exact (coeff_expand_mul p (NeZero.ne p) a m).symm.trans
      ((congrArg (coeff (p*m)) h).trans (coeff_expand_mul p (NeZero.ne p) b m))
  exact ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
    (((RingHom.injective_iff_ker_eq_bot _).mp hinj).le.trans bot_le)⟩
private theorem evaluate_branch (p k : ℕ) [NeZero p] [NeZero k] (z : ℂ) (hz : z ≠ 0) :
    fieldDomainMap ((chartBranchMap (k*p) z hz).comp (functionField p).subtype) ≫ genericChartPoint p =
      cuspFieldPoint p ≫ branchArc complexEmbedding p k (NeZero.ne k) z := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change chartBranchMap (k*p) z hz (algebraMap BaseRing⟦X⟧ _ x.val) = cuspFieldRing p (branch complexEmbedding k (NeZero.ne k) z x.val)
  rw [chartBranchMap, IsFractionRing.lift_algebraMap]
  apply congrArg (algebraMap ℂ⟦X⟧ CuspLaurentField)
  change expand (k*p) (NeZero.ne _) _ = expand p (NeZero.ne p) (expand k (NeZero.ne k) _)
  rw [← expand_mul]
  simp only [Nat.mul_comm p k]
  rfl
private theorem product_rows {B : Type*} [CommMonoid B] (p l : ℕ) [NeZero l]
    (f : Option (ZMod l) → B) :
    (∏ i : PrimeHeckeIndex p l, f i.val) = (∏ b : ZMod l, f (some b)) *
      if l = p then 1 else f none := by
  classical
  let s := Finset.univ.filter fun i : Option (ZMod l) => p ≠ l ∨ i ≠ none
  rw [← Finset.prod_subtype s (by intro x; simp [s]) f, Finset.prod_filter, Fintype.prod_option]
  by_cases h : p = l
  · simp [h]
  · simp [h, Ne.symm h, _root_.mul_comm]
/-- For every prime, including the residue characteristic and the level, the trace on
the cusp disk is induced by a morphism on the full integral modular chart. -/
theorem integral_prime_trace (p : ℕ) (hp : p.Prime) {J : AbelianScheme base} (a : chart p ⟶ J.group.X)
    (l : ℕ) (hl : l.Prime) : ∃ f : chart p ⟶ J.group.X, TraceIdentity a f l hl.pos := by
  let := Fact.mk hp
  let := Fact.mk hl
  let := J.commutative
  have := J.proper
  obtain ⟨Q, hQ, _⟩ := existsUnique_prime_hecke_trace p l J.group.X a
  obtain ⟨f, hf⟩ := extend_prime_hecke_trace p l a Q hQ
  refine ⟨f, (Submission.Lib.HeckePrimeIndex.traceIdentity_prime_iff hp a f).mpr ?_⟩
  let w := cuspFieldPoint p
  have : IsDominant w.left := cuspFieldPoint_dominant p
  let W := testScheme (diskBaseMap complexEmbedding)
  have : IsReduced W.left := inferInstanceAs (IsReduced (Spec (.of ℂ⟦X⟧)))
  apply Submission.Lib.SmoothCurveExtension.restrict_injective w
  dsimp only
  have hsource : fieldDomainMap (genericHeckeBase p l) ≫ genericChartPoint p = w ≫ sourceArc p l hl.pos := by
    simpa only [genericHeckeBase, Nat.mul_comm l p] using evaluate_branch p l 1 one_ne_zero
  rw [← Category.assoc, ← hsource, Category.assoc, hf, hQ]
  let F (i : Option (ZMod l)) : W ⟶ J.group.X :=
    branchArc complexEmbedding p (heckeWidth l i) (heckeWidth l i).property.ne' (heckePhase l i) ≫ a
  have hrows : (∏ i : PrimeHeckeIndex p l, F i.val) =
      (∏ b : ZMod l, branchArc complexEmbedding p 1 one_ne_zero (zetaM l ^ b.val) ≫ a) *
        if l = p then 1 else branchArc complexEmbedding p (l^2) (pow_ne_zero 2 hl.ne_zero) 1 ≫ a := by
    simpa only [pow_two] using! product_rows p l F
  rw [← hrows, comp_prod_points]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Category.assoc]
  exact (congrArg (· ≫ a) (evaluate_branch p (heckeWidth l i.val) _ (heckePhase_ne_zero l i.val))).trans
    (Category.assoc _ _ _)
end
end Submission.Obl.Mazur__hecke_endomorphism_first_coefficient
