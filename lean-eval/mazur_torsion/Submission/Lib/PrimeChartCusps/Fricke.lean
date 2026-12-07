import Submission.Lib.ModularPolynomialChart
import Submission.Lib.PrimeChartNormalization
namespace Submission.Lib.PrimeChartCusps
open Submission.Lib.ModularCuspChart Submission.Lib.ModularPolynomialChart
open Submission.Lib.PrimeModularPolynomial Submission.Lib.PrimeChartNormalization
open Polynomial UpperHalfPlane
open scoped PowerSeries MatrixGroups
noncomputable section
private abbrev Series := PowerSeries BaseRing
private abbrev F := FractionRing Series
private abbrev ι := algebraMap Series F
private abbrev emb := (Rat.castHom ℂ).comp (algebraMap BaseRing ℚ)
local instance : CharZero Series := PowerSeries.constantCoeff.charZero
local instance : CharZero F := IsFractionRing.charZero Series
/-- Every embedding of the coefficient ring into a field of characteristic zero
sends each element to its rational value. -/
theorem map_baseRat {L : Type*} [Field L] [CharZero L] (f : BaseRing →+* L) (r : BaseRing) :
    f r = ((r : ℚ) : L) := by
  let a : ℚ := r
  have hr : r * (a.den : BaseRing) = (a.num : BaseRing) := Subtype.ext a.mul_den_eq_num
  apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr a.den_nz : (a.den : L) ≠ 0)
  calc
    f r * (a.den : L) = f (r * (a.den : BaseRing)) := by simp
    _ = (a.num : L) := by rw [hr, map_intCast]
    _ = (a : L) * (a.den : L) := by exact_mod_cast a.mul_den_eq_num.symm
/-- The two regular parameters at the standard branch, regarded as rational functions. -/
def sourceParameter (n : ℕ) : functionField n := chartToFunction n (parameter n)
def targetParameter (n : ℕ) : functionField n :=
  ⟨ι (PowerSeries.subst (PowerSeries.X ^ n) invJ),
    Subfield.subset_closure (Or.inr (Set.mem_singleton _))⟩
/-- The two degeneracy parameters generate over the prime field. -/
theorem parameter_generators (n : ℕ) (M : Subfield (functionField n))
    (hs : sourceParameter n ∈ M) (ht : targetParameter n ∈ M) : M = ⊤ := by
  let S := M.map (functionField n).subtype
  have hs' : ι invJ ∈ S := ⟨_, hs, rfl⟩
  have ht' : ι (PowerSeries.subst (PowerSeries.X ^ n) invJ) ∈ S := ⟨_, ht, rfl⟩
  have h : functionField n ≤ S := by
    apply Subfield.closure_le.mpr
    rintro _ (⟨b, hb, rfl⟩ | rfl)
    · change ι b ∈ S
      induction hb using Algebra.adjoin_induction with
      | mem a ha => obtain rfl := Set.mem_singleton_iff.mp ha; exact hs'
      | algebraMap r =>
        change (ι.comp (algebraMap BaseRing Series)) r ∈ S
        rw [map_baseRat]
        exact SubfieldClass.ratCast_mem _ _
      | add a b _ _ ha hb => simpa only [map_add] using S.add_mem ha hb
      | mul a b _ _ ha hb => simpa only [map_mul] using S.mul_mem ha hb
    · exact ht'
  exact top_unique fun x _ => (Subfield.map_mem_map _).mp (h x.property)
private def evalPair {A : Type*} [CommRing A] (x y : A) : (ℤ[X])[X] →+* A :=
  eval₂RingHom (eval₂RingHom (Int.castRingHom A) x) y
/-- If interchanging the two coordinates preserves their integral polynomial
relations, the interchange induces an involution of the field they generate. -/
theorem involution_of_relations {K : Type*} [Field K] (x y : K)
    (hgen : ∀ M : Subfield K, x ∈ M → y ∈ M → M = ⊤)
    (hrel : ∀ P : (ℤ[X])[X], bivarEval P x y = 0 ↔ bivarEval P y x = 0) :
    ∃ w : K ≃+* K, w x = y ∧ w y = x ∧ Function.Involutive w := by
  let f := evalPair x y
  let g := evalPair y x
  let R := f.range
  have hx : x ∈ R := ⟨C X, by simp [f, evalPair]⟩
  have hy : y ∈ R := ⟨X, by simp [f, evalPair]⟩
  have htop := hgen (Subfield.closure (R : Set K)) (Subfield.subset_closure hx)
    (Subfield.subset_closure hy)
  have : IsFractionRing R K := IsFractionRing.of_field R K fun z => by
    have hz : z ∈ Subfield.closure (R : Set K) := htop ▸ Set.mem_univ z
    obtain ⟨a, ha, b, hb, h⟩ := Subfield.mem_closure_iff.mp hz
    rw [Subring.closure_eq] at ha hb
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, h.symm⟩
  have hker : RingHom.ker f.rangeRestrict ≤ RingHom.ker g := by
    intro P hP
    exact (hrel P).mp (congrArg Subtype.val (RingHom.mem_ker.mp hP))
  let d := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨g, hker⟩
  have hd (P) : d (f.rangeRestrict P) = g P :=
    RingHom.liftOfSurjective_comp_apply _ _ _ _
  have hi : Function.Injective d := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨a, P, rfl⟩ h
    change d (f.rangeRestrict P) = 0 at h
    rw [hd] at h
    exact Subtype.ext ((hrel P).mpr h)
  let v : K →+* K := IsFractionRing.lift hi
  have hv (P) : v (f P) = g P :=
    (IsFractionRing.lift_algebraMap hi (f.rangeRestrict P)).trans (hd P)
  have hvx : v x = y := by simpa [f, g, evalPair] using hv (C X)
  have hvy : v y = x := by simpa [f, g, evalPair] using hv X
  have heq := hgen ((v.comp v).eqLocusField (RingHom.id K))
    (show v (v x) = x by rw [hvx, hvy]) (show v (v y) = y by rw [hvy, hvx])
  have hvv : Function.Involutive v := fun z =>
    (show z ∈ (v.comp v).eqLocusField (RingHom.id K) from heq ▸ Set.mem_univ z)
  exact ⟨RingEquiv.ofBijective v hvv.bijective, hvx, hvy, hvv⟩
private theorem source_expansion :
    HasLaurentExpansion emb (ι invJ)⁻¹ j := by
  have h₁ (τ : ℍ) : AInf 1 • τ = τ := UpperHalfPlane.ext (by simp [coe_AInf_smul])
  simpa only [pow_one, PowerSeries.X_subst, h₁] using chart_j_expansion 1
private theorem fricke_smul (n : ℕ) [NeZero n] (τ : ℍ) :
    AInf n • (ModularGroup.S • (AInf n • τ)) = ModularGroup.S • τ := by
  apply UpperHalfPlane.ext
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [modular_S_smul, coe_AInf_smul]
  field_simp
/-- A polynomial relation on the j-pair also holds on the reversed pair,
by the analytic transformation τ ↦ −1/(nτ). -/
theorem fricke_relation (n : ℕ) [NeZero n] (P : (ℤ[X])[X]) :
    bivarEval P (sourceParameter n)⁻¹ (targetParameter n)⁻¹ = 0 ↔
    bivarEval P (targetParameter n)⁻¹ (sourceParameter n)⁻¹ = 0 := by
  let g := fun τ : ℍ => j (AInf n • τ)
  have liftRel (a b : functionField n) :
      bivarEval P a b = 0 ↔ bivarEval P (a : F) (b : F) = 0 := by
    change _ ↔ bivarEval P ((functionField n).subtype a) ((functionField n).subtype b) = 0
    rw [← map_bivarEval]
    exact (map_eq_zero_iff _ (functionField n).subtype.injective).symm
  rw [liftRel, liftRel (targetParameter n)⁻¹]
  have he : Function.Injective emb := Rat.cast_injective.comp Subtype.val_injective
  let t := ι (PowerSeries.subst (PowerSeries.X ^ n) invJ)
  change bivarEval P (ι invJ)⁻¹ t⁻¹ = 0 ↔ bivarEval P t⁻¹ (ι invJ)⁻¹ = 0
  dsimp only [t]
  rw [((source_expansion.of_bivarEval (chart_j_expansion n) P).eq_zero_iff he),
    (((chart_j_expansion n).of_bivarEval source_expansion P).eq_zero_iff he)]
  have swap (a b : ℍ → ℂ) (h : bivarEval P a b = 0)
      (ha : ∀ τ, a (ModularGroup.S • (AInf n • τ)) = b τ)
      (hb : ∀ τ, b (ModularGroup.S • (AInf n • τ)) = a τ) : bivarEval P b a = 0 := by
    funext τ
    let ev (z : ℍ) := Pi.evalRingHom (fun _ : ℍ => ℂ) z
    have H := congrArg (ev (ModularGroup.S • (AInf n • τ))) h
    change ev τ (bivarEval P b a) = 0
    rw [map_bivarEval]
    rw [map_bivarEval, map_zero] at H
    change bivarEval P (a _) (b _) = 0 at H
    rwa [ha, hb] at H
  have h₁ (τ : ℍ) : j (ModularGroup.S • (AInf n • τ)) = g τ := j_S_smul _
  have h₂ (τ : ℍ) : g (ModularGroup.S • (AInf n • τ)) = j τ := by
    rw [show g _ = j (AInf n • (ModularGroup.S • (AInf n • τ))) from rfl,
      fricke_smul, j_S_smul]
  exact ⟨fun h => swap j g h h₁ h₂, fun h => swap g j h h₂ h₁⟩
/-- The dual-isogeny involution exchanges the two reciprocal j-invariants. -/
theorem exists_fricke (n : ℕ) [NeZero n] :
    ∃ w : functionField n ≃+* functionField n, w (sourceParameter n) = targetParameter n ∧
      w (targetParameter n) = sourceParameter n ∧ Function.Involutive w := by
  obtain ⟨w, hs, ht, hinv⟩ := involution_of_relations (sourceParameter n)⁻¹
    (targetParameter n)⁻¹ (fun M hs ht => parameter_generators n M
      (by simpa using M.inv_mem hs) (by simpa using M.inv_mem ht)) (fricke_relation n)
  exact ⟨w, by simpa only [map_inv₀, inv_inj] using hs,
    by simpa only [map_inv₀, inv_inj] using ht, hinv⟩
end
end Submission.Lib.PrimeChartCusps
