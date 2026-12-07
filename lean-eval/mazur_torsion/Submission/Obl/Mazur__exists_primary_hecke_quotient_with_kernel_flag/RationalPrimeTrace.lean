import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ChartFunctionField
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.HeckeArc
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
open AlgebraicGeometry CategoryTheory Limits MonObj PowerSeries
open Submission.Lib.ModularCuspChart Submission.Lib.HeckeCuspDisk
open Submission.Lib.PrimeChartGenericFiber Submission.Lib.PrimeEisensteinQuotient
open Submission.Lib.PrimeModularPolynomial Submission.Lib.PointedAlbanese
open Submission.Obl.Mazur__prime_hecke_disk_trace_of_generic_extension
open scoped PowerSeries
noncomputable section
local instance : CharZero BaseRing⟦X⟧ := PowerSeries.constantCoeff.charZero
local instance : CharZero (FractionRing BaseRing⟦X⟧) := IsFractionRing.charZero _
local instance : CharZero ℂ⟦X⟧ := PowerSeries.constantCoeff.charZero
local instance : CharZero CuspLaurentField := IsFractionRing.charZero _
/-- Galois descent of the Hecke orbit over the actual rational function field of the chart. -/
theorem rational_prime_trace_point (p r : ℕ) [Fact p.Prime] [Fact r.Prime]
    {G : Over baseQ} [MonObj G] [IsCommMonObj G] (a : chartQ p ⟶ G) :
    ∃ Q : fieldQ (functionField p) ⟶ G, fieldQMap (genericHeckeBase p r) ≫ Q =
      ∏ i : PrimeHeckeIndex p r, fieldQMap (genericHeckeBranch p r i) ≫ chartFunctionPoint p ≫ a := by
  classical
  let K := functionField p
  let e := algebraMap CuspLaurentField (AlgebraicClosure CuspLaurentField)
  obtain ⟨D, _, _, _, inc, g, hbase, hbranch, horbit⟩ := exists_galois_hecke_orbit p r
  let : CharZero D := (RingHom.charZero_iff (algebraMap K D).injective).mp inferInstance
  let P (i : PrimeHeckeIndex p r) := fieldQMap (g i) ≫ chartFunctionPoint p ≫ a
  let b := ∏ i, P i
  have hfixed (σ : D ≃ₐ[K] D) : fieldQMap σ.toRingHom ≫ b = b := by
    obtain ⟨π, hπ⟩ := horbit σ
    change _ ≫ ∏ i, P i = _
    rw [comp_prod_points]
    refine (Finset.prod_congr rfl (fun i _ ↦ ?_)).trans (Equiv.prod_comp π P)
    dsimp only [P]
    rw [← Category.assoc, ← fieldQMap_comp, hπ]
  obtain ⟨c, hc⟩ := Submission.Lib.HeckeChartTrace.exists_point_of_galois_invariant b.left
    (fun σ ↦ congrArg (·.left) (hfixed σ))
  let Q : fieldQ K ⟶ G := Over.homMk c (spec_to_baseQ_unique _ _)
  have hQ : fieldQMap (algebraMap K D) ≫ Q = b := Over.OverMorphism.ext hc
  refine ⟨Q, ?_⟩
  have := fieldQMap_epi e
  apply (cancel_epi (fieldQMap e)).mp
  rw [← Category.assoc, ← fieldQMap_comp, ← hbase, fieldQMap_comp, Category.assoc, hQ]
  change fieldQMap inc ≫ ∏ i, P i = _
  rw [comp_prod_points, comp_prod_points]
  refine Finset.prod_congr rfl (fun i _ ↦ ?_)
  dsimp only [P]
  rw [← Category.assoc, ← fieldQMap_comp, hbranch, fieldQMap_comp, Category.assoc]
private abbrev laurentMap := algebraMap ℂ⟦X⟧ CuspLaurentField
/-- The generic point of the ramified complex formal disk. -/
private def ramifiedDiskPoint (d : ℕ) [NeZero d] : fieldQ CuspLaurentField ⟶ complexDiskQ :=
  testMap (laurentMap.comp (expand d (NeZero.ne d)).toRingHom) (RingHom.ext_rat _ _)
private theorem ramifiedDiskPoint_dominant (d : ℕ) [NeZero d] : IsDominant (ramifiedDiskPoint d).left := by
  let u := laurentMap.comp (expand d (NeZero.ne d)).toRingHom
  have hu : Function.Injective u := by
    apply (IsFractionRing.injective ℂ⟦X⟧ CuspLaurentField).comp
    intro f g he
    change expand d (NeZero.ne d) f = expand d (NeZero.ne d) g at he
    ext j
    simpa only [coeff_expand_mul] using
      congrArg (coeff (d*j)) he
  exact ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical u).mpr
    (((RingHom.injective_iff_ker_eq_bot _).mp hu).le.trans bot_le)⟩
private theorem ramifiedDiskPoint_branch (p d : ℕ) [NeZero d] (k : ℕ+) (z : ℂ) (hz : z ≠ 0) :
    ramifiedDiskPoint d ≫ arcQ p k z =
      fieldQMap ((chartBranchMap ((k : ℕ)*d) z hz).comp (functionField p).subtype) ≫ chartFunctionPoint p := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc, chartFunctionPoint_fst]
    change _ ≫ (genericArc _).left ≫ _ = _
    rw [genericArc_fst]
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj]
    apply CommRingCat.hom_ext
    refine RingHom.ext fun x ↦ ?_
    change laurentMap (expand d _ (branch complexEmbedding k k.pos.ne' z x.val)) =
      chartBranchMap ((k : ℕ)*d) z hz (algebraMap BaseRing⟦X⟧ _ x.val)
    rw [chartBranchMap, IsFractionRing.lift_algebraMap]
    apply congrArg laurentMap
    change expand d (NeZero.ne d) (expand (k : ℕ) k.pos.ne' _) = expand ((k : ℕ)*d) (NeZero.ne _) _
    rw [← expand_mul]
    simp only [Nat.mul_comm d (k : ℕ)]
    rfl
  · exact (Over.w _).trans (Over.w _).symm
private theorem prod_generic_branches {M : Type*} [CommMonoid M] (p r : ℕ) [Fact r.Prime]
    (F : ℕ+ → ℂ → M) :
    (∏ i : PrimeHeckeIndex p r, F (heckeWidth r i.val) (heckePhase r i.val)) =
      (∏ b : ZMod r, F 1 (zetaM r ^ b.val)) *
        if r = p then 1 else F ⟨r^2, pow_pos (NeZero.pos r) 2⟩ 1 := by
  classical
  let U := Finset.univ.filter fun i : Option (ZMod r) ↦ p ≠ r ∨ i ≠ none
  let H (i : Option (ZMod r)) := F (heckeWidth r i) (heckePhase r i)
  change (∏ i : PrimeHeckeIndex p r, H i.val) = _
  rw [← Finset.prod_subtype U (by intro x; simp [U]) H, Finset.prod_filter, Fintype.prod_option]
  by_cases h : r = p
  · simp [h, H, heckeWidth, heckePhase]
  · simp [h, Ne.symm h, H, heckeWidth, heckePhase, pow_two]
    exact _root_.mul_comm _ _
/-- The formal disk trace identity is equivalent to the sum of the function-field branches.
This also identifies an operator supplied by any presentation of the Hecke algebra. -/
theorem prime_trace_iff_generic (p r : ℕ) [Fact p.Prime] [Fact r.Prime] {J : AbelianScheme baseQ}
    (a f : chartQ p ⟶ J.group.X) : letI := J.commutative
    (genericArc (sourceArc p r (Fact.out : r.Prime).pos) ≫ f =
      ∏ i : Index p r, genericArc (targetArc i) ≫ a) ↔
    (fieldQMap (genericHeckeBase p r) ≫ chartFunctionPoint p ≫ f =
      ∏ i : PrimeHeckeIndex p r, fieldQMap (genericHeckeBranch p r i) ≫ chartFunctionPoint p ≫ a) := by
  classical
  have hp : p.Prime := Fact.out
  have hr : r.Prime := Fact.out
  have := J.commutative
  have := J.proper
  let F (k : ℕ+) (z : ℂ) := arcQ p k z ≫ a
  change (_ = ∏ i : Index p r, F ⟨ramification i, pow_pos (divisor_pos i.1) 2⟩ (phase i)) ↔ _
  have hind : (∏ i : Index p r, F ⟨ramification i, pow_pos (divisor_pos i.1) 2⟩ (phase i)) =
      ∏ i : PrimeHeckeIndex p r, F (heckeWidth r i.val) (heckePhase r i.val) :=
    (Submission.Lib.HeckePrimeIndex.prod_prime_index p r hp
      (fun k hk z ↦ F ⟨k, Nat.pos_of_ne_zero hk⟩ z)).trans (prod_generic_branches p r F).symm
  rw [hind]
  have := ramifiedDiskPoint_dominant p
  have : IsReduced complexDiskQ.left := inferInstanceAs (IsReduced (Spec (.of ℂ⟦X⟧)))
  have hsrc : ramifiedDiskPoint p ≫ genericArc (sourceArc p r hr.pos) =
      fieldQMap (genericHeckeBase p r) ≫ chartFunctionPoint p := by
    have h : ramifiedDiskPoint p ≫ genericArc (sourceArc p r hr.pos) =
        fieldQMap ((chartBranchMap (r*p) 1 one_ne_zero).comp (functionField p).subtype) ≫
          chartFunctionPoint p := ramifiedDiskPoint_branch p p ⟨r, hr.pos⟩ 1 one_ne_zero
    simpa only [genericHeckeBase, Nat.mul_comm r p] using h
  have htarget : ramifiedDiskPoint p ≫
        (∏ i : PrimeHeckeIndex p r, F (heckeWidth r i.val) (heckePhase r i.val)) =
      ∏ i : PrimeHeckeIndex p r, fieldQMap (genericHeckeBranch p r i) ≫ chartFunctionPoint p ≫ a := by
    rw [comp_prod_points]
    refine Finset.prod_congr rfl (fun i _ ↦ ?_)
    dsimp only [F]
    rw [← Category.assoc, ramifiedDiskPoint_branch p p _ _ (heckePhase_ne_zero r i.val)]
    rfl
  rw [← htarget, ← Category.assoc, ← hsrc, Category.assoc]
  exact ⟨congrArg (ramifiedDiskPoint p ≫ ·),
    fun h ↦ Submission.Lib.SmoothCurveExtension.restrict_injective (ramifiedDiskPoint p) h⟩
/-- The prime Hecke trace of any chart map to a rational abelian variety is induced by
a morphism from the entire rational chart, also at the level prime. -/
theorem exists_rational_prime_trace (p : ℕ) (hp : p.Prime) {J : AbelianScheme baseQ}
    (a : chartQ p ⟶ J.group.X) (r : ℕ) (hr : r.Prime) :
    ∃ f : chartQ p ⟶ J.group.X, letI := J.commutative
      genericArc (sourceArc p r hr.pos) ≫ f =
        ∏ i : Index p r, genericArc (targetArc i) ≫ a := by
  let := Fact.mk hp
  let := Fact.mk hr
  have := J.commutative
  have := J.proper
  obtain ⟨Q, hQ⟩ := rational_prime_trace_point p r a
  obtain ⟨f, hf⟩ := extend_chart_functionPoint p J.group.X Q
  refine ⟨f, (prime_trace_iff_generic p r a f).mpr ?_⟩
  rw [hf, hQ]
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
