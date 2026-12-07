-- Adapted from: here:o058
import Mathlib
namespace Submission.Lib.FieldDerivationConstants
noncomputable section
variable {k F L : Type*} [Field k] [Field F] [Field L] [Algebra k F] [Algebra k L]
  [Algebra F L] [IsScalarTower k F L] {ι τ : Type*}
variable {B : Type*} [CommRing B] [Algebra B F] [Algebra B L]
end
end Submission.Lib.FieldDerivationConstants
namespace Submission.Lib.FieldDerivationConstants
open Polynomial IntermediateField
noncomputable section
variable {k L : Type*} [Field k] [Field L] [Algebra k L]
variable {p : ℕ} [Fact p.Prime] [CharP L p]
private theorem simple_minpoly (M : Subfield L) (hM : (frobenius L p).fieldRange ≤ M)
    (x : L) (hx : x ∉ M) :
    minpoly M x = X ^ p - C (⟨x ^ p, hM ⟨x, rfl⟩⟩ : M) := by
  apply Eq.symm
  refine minpoly.eq_of_irreducible_of_monic (irreducible_X_pow_sub_C_of_prime Fact.out ?_) ?_
    (monic_X_pow_sub_C _ (Fact.out : p.Prime).ne_zero)
  · intro b hb
    have h : (frobenius L p) (b : L) = frobenius L p x := congrArg Subtype.val hb
    exact hx ((frobenius_inj L p h) ▸ b.property)
  · simp only [map_sub, map_pow, aeval_X, aeval_C]; exact sub_self _
/-- A maximal subfield containing all p-th powers and avoiding x has simple
extension L = M(x). Every other element outside M generates a degree-p
extension containing M(x), so generates the very same extension. -/
private theorem exists_simple (x : L) (hx : x ∉ (frobenius L p).fieldRange) :
    ∃ M : Subfield L, (frobenius L p).fieldRange ≤ M ∧ x ∉ M ∧ M⟮x⟯ = ⊤ := by
  classical
  obtain ⟨M, hM, hmax⟩ := zorn_le_nonempty₀ {M : Subfield L | x ∉ M} (by
    intro c hc hchain N hN
    refine ⟨sSup c, ?_, fun z hz ↦ le_sSup hz⟩
    intro H
    obtain ⟨N', hN', hxN⟩ := (Subfield.mem_sSup_of_directedOn ⟨N, hN⟩ hchain.directedOn).mp H
    exact hc hN' hxN) _ hx
  have hxM : x ∉ M := hmax.prop
  refine ⟨M, hM, hxM, top_unique fun y _ ↦ ?_⟩
  by_cases hy : y ∈ M
  · exact (M⟮x⟯).algebraMap_mem (⟨y, hy⟩ : M)
  have hxy : x ∈ M⟮y⟯ := by
    by_contra habs
    have hm : M ≤ (M⟮y⟯).toSubfield := fun t ht ↦ (M⟮y⟯).algebraMap_mem (⟨t, ht⟩ : M)
    have e := hmax.eq_of_le (y := (M⟮y⟯).toSubfield) habs hm
    exact hy (e.symm ▸ mem_adjoin_simple_self M y)
  have H (z : L) (hz : z ∉ M) : IsIntegral M z ∧ Module.finrank M M⟮z⟯ = p := by
    have h := simple_minpoly M hM z hz
    have hi : IsIntegral M z := ⟨_, monic_X_pow_sub_C (⟨z ^ p, hM ⟨z, rfl⟩⟩ : M) (Fact.out : p.Prime).ne_zero,
      h ▸ minpoly.aeval M z⟩
    exact ⟨hi, by rw [adjoin.finrank hi, h, natDegree_sub_C, natDegree_X_pow]⟩
  have := adjoin.finiteDimensional (H y hy).1
  have E : M⟮x⟯ = M⟮y⟯ := toSubalgebra_injective (Subalgebra.toSubmodule_injective
    (Submodule.eq_of_le_of_finrank_eq (adjoin_simple_le_iff.mpr hxy) ((H x hxM).2.trans (H y hy).2.symm)))
  exact E.symm ▸ mem_adjoin_simple_self M y
/-- Over a base whose image is contained in the p-th powers, an element
outside that field admits a derivation taking it to one. -/
theorem exists_derivation_eq_one (hbase : ∀ b : k, algebraMap k L b ∈ (frobenius L p).fieldRange)
    (x : L) (hx : x ∉ (frobenius L p).fieldRange) : ∃ d : Derivation k L L, d x = 1 := by
  obtain ⟨M, hM, hxM, hgen⟩ := exists_simple x hx
  let : Algebra k M := ((algebraMap k L).codRestrict M (fun b ↦ hM (hbase b))).toAlgebra
  have : IsScalarTower k M L := .of_algebraMap_eq fun _ ↦ rfl
  let a : M := ⟨x ^ p, hM ⟨x, rfl⟩⟩
  have h := simple_minpoly M hM x hxM
  have hi : IsIntegral M x := ⟨_, monic_X_pow_sub_C a (Fact.out : p.Prime).ne_zero,
    h ▸ minpoly.aeval M x⟩
  let pb := PowerBasis.ofAdjoinSimpleEqTop hi hgen
  have hpb : pb.gen = x := PowerBasis.ofAdjoinSimpleEqTop_gen hi hgen
  let u : DualNumber L := ⟨x, 1⟩
  have hu : aeval u (minpoly M pb.gen) = 0 := by
    rw [hpb, h, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]
    apply TrivSqZeroExt.ext
    · rw [TrivSqZeroExt.fst_pow]; rfl
    · rw [TrivSqZeroExt.snd_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]; rfl
  let f := pb.lift u hu
  have hf : (TrivSqZeroExt.fstHom M L L).comp f = AlgHom.id M L := pb.algHom_ext (by
    change (f pb.gen).fst = pb.gen
    rw [show f pb.gen = u from pb.lift_gen u hu, hpb]
    rfl)
  have hfst (z : L) : (f z).fst = z := DFunLike.congr_fun hf z
  let d : Derivation M L L := Derivation.mk'
    (((TrivSqZeroExt.sndHom L L).restrictScalars M).comp f.toLinearMap) (by
      intro b c
      change (f (b*c)).snd = b • (f c).snd + c • (f b).snd
      rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst, op_smul_eq_smul])
  refine ⟨d.restrictScalars k, ?_⟩
  change (f x).snd = 1
  rw [← hpb, show f pb.gen = u from pb.lift_gen u hu]
  rfl
end
end Submission.Lib.FieldDerivationConstants
