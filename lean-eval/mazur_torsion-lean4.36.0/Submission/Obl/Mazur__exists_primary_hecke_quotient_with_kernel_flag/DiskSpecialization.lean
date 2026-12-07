import Submission.Lib.HeckePrimeIndex
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.DiskSpecialization
open AlgebraicGeometry CategoryTheory MonObj Polynomial PowerSeries
open Submission.Lib.HeckeCuspDisk Submission.Lib.PrimeModularPolynomial
open scoped PowerSeries
noncomputable section
variable {R B S : Type} [CommRing R] [CommRing B] [CommRing S]
/-- The integral cyclotomic phase embeds into the complex numbers and reduces
to one. The same map to the coefficient ring is used for every residue class. -/
theorem cyclotomic_phase [Algebra R ℚ] (hi : Function.Injective (algebraMap R ℚ))
    (r : ℕ) [Fact r.Prime] (red : R →+* ZMod r) :
    let P := cyclotomic r R
    ∃ (v : AdjoinRoot P →+* ℂ) (s : AdjoinRoot P →+* ZMod r),
      Function.Injective v ∧ v.comp (AdjoinRoot.of P) = (algebraMap ℚ ℂ).comp (algebraMap R ℚ) ∧
      s.comp (AdjoinRoot.of P) = red ∧ v (AdjoinRoot.root P) = zetaM r ∧ s (AdjoinRoot.root P) = 1 := by
  let P := cyclotomic r R
  let i := (algebraMap ℚ ℂ).comp (algebraMap R ℚ)
  have hr := (Fact.out : r.Prime)
  have hζ : IsPrimitiveRoot (zetaM r) r := Complex.isPrimitiveRoot_exp r hr.ne_zero
  have hz : P.eval₂ i (zetaM r) = 0 := by
    simp only [Polynomial.eval₂_eq_eval_map, P, map_cyclotomic]
    exact hζ.isRoot_cyclotomic hr.pos
  have hs : P.eval₂ red 1 = 0 := by
    simp only [Polynomial.eval₂_eq_eval_map, P, map_cyclotomic, eval_one_cyclotomic_prime, ZMod.natCast_self]
  let v := AdjoinRoot.lift i (zetaM r) hz
  refine ⟨v, AdjoinRoot.lift red 1 hs, ?_, AdjoinRoot.lift_comp_of hz, AdjoinRoot.lift_comp_of hs,
    AdjoinRoot.lift_root hz, AdjoinRoot.lift_root hs⟩
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective a
  apply AdjoinRoot.mk_eq_zero.mpr
  apply (Polynomial.map_dvd_map (algebraMap R ℚ) hi (cyclotomic.monic r R)).mp
  rw [map_cyclotomic, hζ.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hr.pos)]
  apply minpoly.dvd
  rwa [aeval_def, eval₂_map]
abbrev disk (i : R →+* S) := testScheme (PowerSeries.C.comp i)
def arc (i : R →+* S) (n : ℕ) (hn : n ≠ 0) (z : S) :
    disk i ⟶ testScheme (PowerSeries.C (R := R)) :=
  testMap (branch i n hn z) (RingHom.ext (branch_C i n hn z))
private def extend {i : R →+* S} {j : R →+* B} (f : B →+* S) (h : f.comp j = i) : disk i ⟶ disk j :=
  testMap (PowerSeries.map f) (RingHom.ext fun x ↦
    (PowerSeries.map_C f (j x)).trans (congrArg PowerSeries.C (DFunLike.congr_fun h x)))
private theorem extend_arc {i : R →+* S} {j : R →+* B} (f : B →+* S) (h : f.comp j = i)
    (n : ℕ) (hn : n ≠ 0) (z : B) :
    extend f h ≫ arc j n hn z = arc i n hn (f z) := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, Spec.map_inj]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  apply PowerSeries.ext
  intro m
  change coeff m ((PowerSeries.map f) (branch j n hn z a)) = coeff m (branch i n hn (f z) a)
  rw [PowerSeries.coeff_map]
  by_cases hd : n ∣ m
  · obtain ⟨b, rfl⟩ := hd
    rw [coeff_branch_mul, coeff_branch_mul, map_mul, map_pow]
    exact congrArg (_ * ·) (DFunLike.congr_fun h _)
  · rw [coeff_branch_of_not_dvd _ _ _ _ _ hd, coeff_branch_of_not_dvd _ _ _ _ _ hd, map_zero]
private theorem ext_on_disk {i : R →+* S} {j : R →+* B} [IsDomain S] (f : B →+* S)
    (hf : Function.Injective f) (h : f.comp j = i) {G : Over (Spec (.of R))} [IsSeparated G.hom]
    {a b : disk j ⟶ G} (eq : extend f h ≫ a = extend f h ≫ b) : a = b := by
  have := Function.Injective.isDomain f hf
  have : IsReduced (disk j).left := inferInstanceAs (IsReduced (Spec (.of B⟦X⟧)))
  have : IsDominant (extend f h).left :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
      (((RingHom.injective_iff_ker_eq_bot _).mp (PowerSeries.map_injective f hf)).le.trans bot_le)⟩
  exact Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated G.hom (a.w.trans b.w.symm) _ (congrArg Over.Hom.left eq))
/-- Suppose an integral formal point and its Hecke image satisfy the two-row
trace over the complex numbers. After reduction the ramified row becomes
the r-fold multiple of the original point. -/
theorem specialize [Algebra R ℚ] (hi : Function.Injective (algebraMap R ℚ))
    (r : ℕ) [Fact r.Prime] (red : R →+* ZMod r) {G : Over (Spec (.of R))}
    [MonObj G] [IsCommMonObj G] [IsSeparated G.hom]
    (a b : testScheme (PowerSeries.C (R := R)) ⟶ G)
    (h : let e := (algebraMap ℚ ℂ).comp (algebraMap R ℚ)
         arc e r (NeZero.ne r) 1 ≫ b =
          (∏ j : ZMod r, arc e 1 one_ne_zero (zetaM r ^ j.val) ≫ a) *
            (arc e (r^2) (pow_ne_zero _ (NeZero.ne r)) 1 ≫ a)) :
    arc red r (NeZero.ne r) 1 ≫ b =
      (arc red 1 one_ne_zero 1 ≫ a) ^ r * (arc red (r^2) (pow_ne_zero _ (NeZero.ne r)) 1 ≫ a) := by
  let P := cyclotomic r R
  let j := AdjoinRoot.of P
  let z := AdjoinRoot.root P
  obtain ⟨v, s, hv, hj, hs, hvz, hsz⟩ := cyclotomic_phase hi r red
  have lifted : arc j r (NeZero.ne r) 1 ≫ b =
      (∏ t : ZMod r, arc j 1 one_ne_zero (z ^ t.val) ≫ a) *
        (arc j (r^2) (pow_ne_zero _ (NeZero.ne r)) 1 ≫ a) := by
    apply ext_on_disk v hv hj
    rw [comp_mul, comp_prod_points]
    simpa only [← Category.assoc, extend_arc (j := j) v hj, map_one, map_pow, z, P, hvz] using h
  have e := congrArg (fun w ↦ extend s hs ≫ w) lifted
  simp only [comp_mul, comp_prod_points, ← Category.assoc, extend_arc (j := j) s hs, map_one, map_pow,
    z, P, hsz, one_pow, Finset.prod_const, Finset.card_univ, ZMod.card] at e
  exact e
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.DiskSpecialization
