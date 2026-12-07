import Submission.Lib.CuspDiskDescent.CuspParameter
import Submission.Obl.Mazur__x0_section_reducing_to_infinity.Orbit
namespace Submission.Obl.Mazur__prime_hecke_disk_trace_of_generic_extension
open PowerSeries UpperHalfPlane
open Submission.Lib.ModularCuspChart Submission.Lib.ModularPolynomialChart
open Submission.Lib.PrimeModularPolynomial
open scoped PowerSeries
noncomputable section
abbrev CuspLaurentField := FractionRing ℂ⟦X⟧
private abbrev ι := algebraMap ℂ⟦X⟧ CuspLaurentField
private abbrev Rι := algebraMap BaseRing⟦X⟧ (FractionRing BaseRing⟦X⟧)
private abbrev emb := (Rat.castHom ℂ).comp (algebraMap BaseRing ℚ)
/-- Substitution of z·X^d for the formal parameter. -/
def monomialNomeMap (d : ℕ) [NeZero d] (z : ℂ) : ℂ⟦X⟧ →+* ℂ⟦X⟧ :=
  (expand d (NeZero.ne d)).toRingHom.comp (rescale z)
private theorem monomialNomeMap_injective {d : ℕ} [NeZero d] {z : ℂ} (hz : z ≠ 0) :
    Function.Injective (monomialNomeMap d z) := by
  intro s t h
  ext k
  have h' := congrArg (coeff (d*k)) h
  simpa only [monomialNomeMap, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, coeff_expand_mul, coeff_rescale, mul_right_inj' (pow_ne_zero k hz)] using h'
private theorem rescale_expand (d : ℕ) [NeZero d] (z : ℂ) (s : ℂ⟦X⟧) :
    rescale z (expand d (NeZero.ne d) s) = expand d (NeZero.ne d) (rescale (z^d) s) := by
  ext k
  by_cases h : d ∣ k
  · obtain ⟨v,rfl⟩ := h
    simp only [coeff_rescale, coeff_expand_mul, pow_mul]
  · simp [coeff_rescale,coeff_expand_of_not_dvd _ _ _ h]
private theorem monomialNomeMap_expand (d m : ℕ) [NeZero d] [NeZero m] (z : ℂ) (s : ℂ⟦X⟧) :
    monomialNomeMap d z (expand m (NeZero.ne m) s) = monomialNomeMap (d*m) (z^m) s := by
  change expand d (NeZero.ne d) (rescale z (expand m (NeZero.ne m) s)) = expand (d*m) (NeZero.ne (d*m)) _
  rw [rescale_expand, ← expand_mul]
/-- The actual j-coordinate of the reciprocal-j chart at q=z·X^d. -/
def branchJ (d : ℕ) [NeZero d] (z : ℂ) : CuspLaurentField :=
  (ι (monomialNomeMap d z (PowerSeries.map emb invJ)))⁻¹
private theorem branchJ_coeff (d : ℕ) [NeZero d] (z : ℂ) :
    coeff d (monomialNomeMap d z (PowerSeries.map emb invJ)) = z := by
  have h := coeff_expand_mul d (NeZero.ne d) (rescale z (PowerSeries.map emb invJ)) 1
  simpa [monomialNomeMap,coeff_rescale, Submission.Lib.CuspDiskDescent.invJ_initial.2] using h
/-- The order and leading coefficient of a nome are recovered from its reciprocal j-series. -/
theorem branchJ_eq_iff {a b : ℕ} [NeZero a] [NeZero b] {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    branchJ a z = branchJ b w ↔ a = b ∧ z = w := by
  constructor
  · intro h
    have hs := IsFractionRing.injective ℂ⟦X⟧ CuspLaurentField (inv_injective h)
    have le_of_eq {a b : ℕ} [NeZero a] [NeZero b] {z w : ℂ} (hw : w ≠ 0)
        (he : monomialNomeMap a z (PowerSeries.map emb invJ) =
          monomialNomeMap b w (PowerSeries.map emb invJ)) : a ≤ b := by
      by_contra! hlt
      have hn : ¬a ∣ b := fun h => (Nat.le_of_dvd (NeZero.pos b) h).not_gt hlt
      have hzero := coeff_expand_of_not_dvd a (NeZero.ne a) (rescale z (PowerSeries.map emb invJ)) hn
      exact hw ((branchJ_coeff b w).symm.trans ((congrArg (coeff b) he).symm.trans hzero))
    obtain rfl := le_antisymm (le_of_eq hw hs) (le_of_eq hz hs.symm)
    exact ⟨rfl, (branchJ_coeff a z).symm.trans ((congrArg (coeff a) hs).trans (branchJ_coeff a w))⟩
  · rintro ⟨rfl,rfl⟩
    rfl
/-- The chart field embedded in the Laurent field at the indicated formal nome. -/
def chartBranchMap (d : ℕ) [NeZero d] (z : ℂ) (hz : z ≠ 0) :
    FractionRing BaseRing⟦X⟧ →+* CuspLaurentField :=
  IsFractionRing.lift (g := ι.comp ((monomialNomeMap d z).comp (PowerSeries.map emb)))
    ((IsFractionRing.injective _ _).comp ((monomialNomeMap_injective hz).comp
      (PowerSeries.map_injective emb (Rat.cast_injective.comp Subtype.val_injective))))
theorem chartBranchMap_j (d : ℕ) [NeZero d] (z : ℂ) (hz : z ≠ 0) :
    chartBranchMap d z hz (Rι invJ)⁻¹ = branchJ d z := by
  rw [map_inv₀,chartBranchMap,IsFractionRing.lift_algebraMap]
  rfl
theorem chartBranchMap_jp (d p : ℕ) [NeZero d] [NeZero p] (z : ℂ) (hz : z ≠ 0) :
    chartBranchMap d z hz (Rι (PowerSeries.subst (X^p) invJ))⁻¹ = branchJ (d*p) (z^p) := by
  rw [map_inv₀,chartBranchMap,IsFractionRing.lift_algebraMap, ← expand_apply p (NeZero.ne p)]
  simp only [RingHom.comp_apply, PowerSeries.map_expand, monomialNomeMap_expand, branchJ]
private theorem reverse_chart_equation (p : ℕ) [Fact p.Prime] :
    bivarEval (phi p) (Rι (PowerSeries.subst (X^p) invJ))⁻¹ (Rι invJ)⁻¹ = 0 := by
  have hbase : HasLaurentExpansion emb (Rι invJ)⁻¹ j := by
    have h1 (τ : ℍ) : AInf 1 • τ = τ := by ext; simp [coe_AInf_smul]
    simpa only [pow_one, PowerSeries.X_subst, h1] using chart_j_expansion 1
  apply (((chart_j_expansion p).of_bivarEval hbase (phi p)).eq_zero_iff
    (Rat.cast_injective.comp Subtype.val_injective)).mpr
  funext τ
  change (Pi.evalRingHom (fun _ : ℍ => ℂ) τ) (bivarEval _ _ _) = 0
  rw [map_bivarEval]
  apply Submission.Obl.Mazur__x0_section_reducing_to_infinity.phi_swap_complex
  simpa only [Pi.evalRingHom_apply, bivarEval, specializeZ, Polynomial.coe_mapRingHom,
    Polynomial.eval_map, f_none] using eval_phi p τ none
/-- Raising the nome to the p-th power gives a p-isogeny in both orientations. -/
theorem branchJ_modular_equations (p d : ℕ) [Fact p.Prime] [NeZero d] (z : ℂ) (hz : z ≠ 0) :
    bivarEval (phi p) (branchJ d z) (branchJ (d*p) (z^p)) = 0 ∧
      bivarEval (phi p) (branchJ (d*p) (z^p)) (branchJ d z) = 0 := by
  have hf := congrArg (chartBranchMap d z hz) (chart_modular_equation p)
  have hr := congrArg (chartBranchMap d z hz) (reverse_chart_equation p)
  simpa only [map_bivarEval, map_zero, chartBranchMap_j, chartBranchMap_jp] using And.intro hf hr
/-- The p+1 roots over J((z·Xᵈ)ᵖ), with their formal parameters distinguished. -/
def primeCuspBranches (p d : ℕ) [Fact p.Prime] [NeZero d] (z : ℂ) :
    Option (ZMod p) → CuspLaurentField
  | none => branchJ (d*p*p) ((z^p)^p)
  | some b => branchJ d (z*zetaM p ^ b.val)
private theorem phase_pow (p : ℕ) [NeZero p] (z : ℂ) (b : ZMod p) :
    (z*zetaM p ^ b.val)^p = z^p := by
  rw [mul_pow, ← pow_mul, Nat.mul_comm b.val p, pow_mul, zetaM_pow_m, one_pow, mul_one]
private theorem primeCuspBranches_root (p d : ℕ) [Fact p.Prime] [NeZero d] (z : ℂ) (hz : z ≠ 0)
    (i : Option (ZMod p)) :
    bivarEval (phi p) (branchJ (d*p) (z^p)) (primeCuspBranches p d z i) = 0 := by
  cases i with
  | none => exact (branchJ_modular_equations p (d*p) (z^p) (pow_ne_zero p hz)).1
  | some b =>
    have h := (branchJ_modular_equations p d (z*zetaM p ^ b.val)
      (mul_ne_zero hz (pow_ne_zero _ zetaM_ne_zero))).2
    rwa [phase_pow] at h
theorem primeCuspBranches_injective (p d : ℕ) [Fact p.Prime] [NeZero d] (z : ℂ) (hz : z ≠ 0) :
    Function.Injective (primeCuspBranches p d z) := by
  have hlt : d < d*p*p := by
    have h₁ := lt_mul_of_one_lt_right (NeZero.pos d) (Fact.out : p.Prime).one_lt
    exact h₁.trans (lt_mul_of_one_lt_right (Nat.mul_pos (NeZero.pos d) (NeZero.pos p))
      (Fact.out : p.Prime).one_lt)
  have hne (b : ZMod p) : primeCuspBranches p d z none ≠ primeCuspBranches p d z (some b) :=
    fun h => hlt.ne' ((branchJ_eq_iff (pow_ne_zero _ (pow_ne_zero _ hz))
      (mul_ne_zero hz (pow_ne_zero _ zetaM_ne_zero))).mp h).1
  rintro (_ | b) (_ | c) h
  · rfl
  · exact (hne c h).elim
  · exact (hne b h.symm).elim
  · have he := ((branchJ_eq_iff (mul_ne_zero hz (pow_ne_zero _ zetaM_ne_zero))
        (mul_ne_zero hz (pow_ne_zero _ zetaM_ne_zero))).mp h).2
    have hr : IsPrimitiveRoot (zetaM p) p := Complex.isPrimitiveRoot_exp p (NeZero.ne p)
    exact congrArg some (ZMod.val_injective p (hr.pow_inj b.val_lt c.val_lt (mul_left_cancel₀ hz he)))
/-- The modular polynomial has exactly the listed roots, including after further field extension. -/
theorem primeCuspBranches_complete {L : Type*} [Field L] (e : CuspLaurentField →+* L)
    (p d : ℕ) [Fact p.Prime] [NeZero d] (z : ℂ) (hz : z ≠ 0) (v : L) :
    bivarEval (phi p) (e (branchJ (d*p) (z^p))) v = 0 ↔
      ∃ i, v = e (primeCuspBranches p d z i) := by
  classical
  let f := (phi p).map (Polynomial.eval₂RingHom (Int.castRingHom L) (e (branchJ (d*p) (z^p))))
  let roots := Finset.univ.image (fun i => e (primeCuspBranches p d z i))
  have hmon : f.Monic := (phi_monic_natDegree p).1.map _
  have hdeg : f.natDegree = p+1 := ((phi_monic_natDegree p).1.natDegree_map _).trans (phi_monic_natDegree p).2
  have hev (u : L) : u ∈ f.roots.toFinset ↔ bivarEval (phi p) (e (branchJ (d*p) (z^p))) u = 0 := by
    simp only [Multiset.mem_toFinset,Polynomial.mem_roots hmon.ne_zero,Polynomial.IsRoot.def,
      f,Polynomial.eval_map, bivarEval]
  have hsub : roots ⊆ f.roots.toFinset := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (hev _).mpr (by rw [← map_bivarEval,primeCuspBranches_root p d z hz,map_zero])
  have hcard : roots.card = p+1 := by
    dsimp only [roots]
    rw [Finset.card_image_of_injective _ (f := fun i => e (primeCuspBranches p d z i))
      (e.injective.comp (primeCuspBranches_injective p d z hz)), Finset.card_univ, Fintype.card_option, ZMod.card]
  have heq := Finset.eq_of_subset_of_card_le hsub
    (f.roots.toFinset_card_le.trans (f.card_roots'.trans (hdeg.trans hcard.symm).le))
  rw [← hev, ← heq]
  simp [roots, eq_comm]
/-- For two monomial nomes, the two possible orientations of a prime isogeny are
raising the nome to its p-th power or taking a p-th root. -/
theorem branchJ_adjacency (p d m : ℕ) [Fact p.Prime] [NeZero d] [NeZero m]
    (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) :
    bivarEval (phi p) (branchJ (d*p) z) (branchJ m w) = 0 ↔
      (m = d*p*p ∧ w = z^p) ∨ (m = d ∧ w^p = z) := by
  obtain ⟨r,rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (NeZero.pos p)
  have hr : r ≠ 0 := fun h => hz (by simp [h,NeZero.ne p])
  constructor
  · intro h
    obtain ⟨i,hi⟩ := (primeCuspBranches_complete (RingHom.id _) p d r hr (branchJ m w)).mp h
    cases i with
    | none => exact Or.inl ((branchJ_eq_iff hw (pow_ne_zero _ (pow_ne_zero _ hr))).mp hi)
    | some b =>
      obtain ⟨he,hw'⟩ := (branchJ_eq_iff hw (mul_ne_zero hr (pow_ne_zero _ zetaM_ne_zero))).mp hi
      exact Or.inr ⟨he,(congrArg (· ^ p) hw').trans (phase_pow p r b)⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,he⟩)
    · exact (branchJ_modular_equations p (d*p) (r^p) hz).1
    · rw [← he]
      exact (branchJ_modular_equations p m w hw).2
end
end Submission.Obl.Mazur__prime_hecke_disk_trace_of_generic_extension
