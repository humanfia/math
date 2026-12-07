/-
Adapted from: here:o022
-/
import Submission.Lib.PrimeModularResultant.BranchDifferences
namespace Submission.Lib.PrimeModularResultant
open Submission.Lib.PrimeModularPolynomial Submission.Lib.PrimeModularDiscriminant
open UpperHalfPlane ModularForm Filter Topology Polynomial
open scoped Manifold MatrixGroups
noncomputable section
private theorem goodQ_prod {h : ℝ} (hh : 0 < h) {R : Subring ℂ} {ι : Type*}
    (s : Finset ι) (F : ι → ℍ → ℂ) (hF : ∀ i ∈ s, GoodQ h R (F i)) :
    GoodQ h R (fun τ => ∏ i ∈ s, F i τ) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using goodQ_one (R := R) hh
  | insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using (hF i (Finset.mem_insert_self ..)).mul hh
      (ih (fun a ha => hF a (Finset.mem_insert_of_mem ha)))
/-- After removing its leading coefficient and pole, the orbit resultant has
algebraic-integer Fourier coefficients at width p. -/
private theorem goodQ_resultant (p : ℕ) [Fact p.Prime] :
    let G := orbitResultant p
    GoodQ (p : ℝ) RI (fun τ => G.eval₂ (Int.castRingHom ℂ) (j τ) * q τ ^ G.natDegree /
      (G.leadingCoeff : ℂ)) := by
  classical
  let U (τ : ℍ) := f p none τ
  let A (b : ZMod p) (τ : ℍ) := f p (some b) τ
  let B (b : ZMod p) (τ : ℍ) := (U τ - A b τ) * wParam p τ ^ (p ^ 2)
  let V (b c : ZMod p) (τ : ℍ) :=
    (A b τ - A c τ) * wParam p τ / (branchRoot b - branchRoot c)
  let W (τ : ℍ) := (∏ b, B b τ) *
    ∏ b, (B b τ * ∏ c ∈ Finset.univ.erase b, V b c τ)
  let L := (∏ _b : ZMod p, (-1 : ℂ)) *
    ∏ b : ZMod p, ∏ c ∈ Finset.univ.erase b, (branchRoot b - branchRoot c)
  have hroot {b c : ZMod p} (hc : c ∈ Finset.univ.erase b) : branchRoot b - branchRoot c ≠ 0 :=
    sub_ne_zero.mpr (branchRoot_injective.ne (Finset.ne_of_mem_erase hc).symm)
  have h prodArg : (∏ c ∈ Finset.univ.erase prodArg, (branchRoot (p := p) prodArg - branchRoot c)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun c hc => hroot hc
  have hD : (∏ b : ZMod p, ∏ c ∈ Finset.univ.erase b, (branchRoot b - branchRoot c)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun b _ => h b
  have hL : L ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => by norm_num) hD
  let G := orbitResultant p
  let d := 2*p^2+(p-1)
  have heq (τ : ℍ) : G.eval₂ (Int.castRingHom ℂ) (j τ) * q τ ^ d = W τ * L := by
    dsimp only [G, W, B, V, L, U, A, d]
    rw [eval_orbitResultant, ← wParam_pow_m (m := p) τ]
    simp_rw [show ∀ b : ZMod p, f p (some b) τ - f p none τ =
      (-1) * (f p none τ - f p (some b) τ) by intro b; ring]
    simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_univ, Finset.card_erase_of_mem (Finset.mem_univ _), ZMod.card]
    field_simp
    ring
  have hlimB (b : ZMod p) : Tendsto (B b) atImInfty (𝓝 1) := none_sub_some_lead b
  have hlimV (b c : ZMod p) (hc : c ∈ Finset.univ.erase b) :
      Tendsto (V b c) atImInfty (𝓝 1) := by
    simpa only [V, A, sub_mul, div_self (hroot hc)] using
      ((some_lead b).sub (some_lead c)).div_const (branchRoot b - branchRoot c)
  have hlimW : Tendsto W atImInfty (𝓝 1) := by
    have h₁ := tendsto_finsetProd Finset.univ (fun b _ => hlimB b)
    have h₂ := tendsto_finsetProd Finset.univ (fun (b : ZMod p) _ =>
      (hlimB b).mul (tendsto_finsetProd (Finset.univ.erase b) (hlimV b)))
    simpa only [Finset.prod_const_one, mul_one, W] using h₁.mul h₂
  have hd := (orbitResultant_degree_leading p).1
  have hlead : (G.leadingCoeff : ℂ) = L := by
    apply tendsto_nhds_unique (eval2_qpow_tendsto G)
    rw [show G.natDegree = d from hd]
    simpa only [one_mul, heq] using hlimW.mul_const L
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hB (b : ZMod p) : GoodQ (p : ℝ) RI (B b) :=
    ((goodQ_G_none (m := p)).sub hp (goodQ_G_some b)).of_eq (fun τ => sub_mul ..)
  have hW : GoodQ (p : ℝ) RI W :=
    (goodQ_prod hp Finset.univ B (fun b _ => hB b)).mul hp
      (goodQ_prod hp Finset.univ _ (fun b _ => (hB b).mul hp
        (goodQ_prod hp (Finset.univ.erase b) (V b) (fun c hc =>
          normalized_diff_good (Finset.ne_of_mem_erase hc).symm))))
  apply hW.of_eq
  intro τ
  change G.eval₂ _ _ * _ ^ G.natDegree / (G.leadingCoeff : ℂ) = _
  rw [show G.natDegree = d from hd, heq, hlead, mul_div_cancel_right₀ _ hL]
/-- All complex zeros of the prime-level orbit resultant are algebraic integers. -/
theorem integral_of_orbitResultant_zero (p : ℕ) [Fact p.Prime] {a : ℂ}
    (ha : (orbitResultant p).eval₂ (Int.castRingHom ℂ) a = 0) : IsIntegral ℤ a := by
  let G := orbitResultant p
  let l : ℂ := G.leadingCoeff
  have hl : l ≠ 0 := by
    have h := (orbitResultant_degree_leading p).2
    have h₀ : G.leadingCoeff ≠ 0 := fun h₀ =>
      (pow_ne_zero p (Fact.out : p.Prime).ne_zero) (by simpa [G, h₀] using h.symm)
    change (G.leadingCoeff : ℂ) ≠ 0
    exact_mod_cast h₀
  let g (τ : ℍ) := G.eval₂ (Int.castRingHom ℂ) (j τ) / l
  let D : ℂ[X] := G.map (Int.castRingHom ℂ)
  have hg (τ : ℍ) : g τ = D.eval (j τ) / l := by simp only [g, D, eval_map]
  have hsmul (γ : SL(2, ℤ)) (τ : ℍ) : g (γ • τ) = g τ := by simp only [g, j_smul]
  have hhol : MDiff g := by
    rw [show g = fun τ => D.eval (j τ) / l from funext hg]
    exact (D.differentiable.mdifferentiable.comp mdifferentiable_j).div mdifferentiable_const
      (fun _ => hl)
  let F (τ : ℍ) := g τ * q τ ^ G.natDegree
  have hgood : GoodQ (p : ℝ) RI F :=
    (goodQ_resultant p).of_eq (fun τ => by dsimp only [F, g, G, l]; ring)
  have hper : Function.Periodic (F ∘ ofComplex) 1 :=
    periodic_comp_ofComplex_of_vadd (fun τ => by simp only [F, g, j_vadd_one, q_vadd_one])
  have hmero : IsCuspMeroR g G.natDegree RI :=
    ⟨hper, hgood.holo, hgood.bdd, fun n => by
      rw [widthm_coeff_eq (m := p) hper hgood.per hgood.holo hgood.bdd n]
      exact hgood.mem _⟩
  obtain ⟨P, hc, _, hP⟩ := Sk_eq_poly_j_closed _ RI g hsmul hhol hmero
  have heq : P = D * C l⁻¹ := by
    apply Polynomial.funext
    intro z
    obtain ⟨τ, rfl⟩ := j_surjective z
    simp only [eval_mul, eval_C, ← hP, hg, div_eq_mul_inv]
  have hmonic : P.Monic := by
    have hD : D.leadingCoeff = l := leadingCoeff_map_of_injective Int.cast_injective G
    rw [heq, ← hD]
    exact monic_mul_leadingCoeff_inv (fun h => hl (hD.symm.trans (h ▸ leadingCoeff_zero)))
  have hzero : P.eval a = 0 := by
    simp only [heq, eval_mul, eval_C, D, G, eval_map, ha, zero_mul]
  let S := integralClosure ℤ ℂ
  obtain ⟨Q, hQ⟩ := (mem_lifts P).mp ((lifts_iff_coeff_lifts P (f := S.val.toRingHom)).mpr
    (fun n => ⟨⟨P.coeff n, hc n⟩, rfl⟩))
  apply isIntegral_trans (A := integralClosure ℤ ℂ)
  refine ⟨Q, ?_, ?_⟩
  · apply Subtype.val_injective
    exact ((leadingCoeff_map_of_injective (f := S.val.toRingHom) Subtype.val_injective Q).symm.trans
      ((congrArg leadingCoeff hQ).trans hmonic))
  · change Q.eval₂ S.val.toRingHom a = 0
    rw [eval₂_eq_eval_map, hQ, hzero]
/-- The prime modular equation has separable fibers over nonintegral rational j. -/
theorem separable_at_nonintegral (p : ℕ) [Fact p.Prime] {r : ℚ} (hr : r.den ≠ 1) :
    ((phi p).map (Polynomial.aeval r).toRingHom).Separable := by
  have hres : aeval r (orbitResultant p) ≠ 0 := by
    intro hz
    have hz' : (orbitResultant p).eval₂ (Int.castRingHom ℂ) (r : ℂ) = 0 := by
      change aeval (algebraMap ℚ ℂ r) (orbitResultant p) = 0
      rw [aeval_algebraMap_apply, hz, map_zero]
    have hint := integral_of_orbitResultant_zero p hz'
    obtain ⟨k, hk⟩ := isInt_of_integral_of_rat hint (r := r) rfl
    have heq : r = k := by exact_mod_cast hk
    exact hr (heq ▸ Rat.den_intCast _)
  let F := (phi p).map (Polynomial.aeval r).toRingHom
  have hd : F.natDegree = p+1 := ((phi_monic_natDegree p).1.natDegree_map _).trans
    (phi_monic_natDegree p).2
  have hd' : F.derivative.natDegree = p := by rw [natDegree_derivative, hd]; omega
  have hF : F.Monic := (phi_monic_natDegree p).1.map _
  change (Polynomial.aeval r).toRingHom ((phi p).resultant (phi p).derivative (p+1) p) ≠ 0 at hres
  rw [← resultant_map_map, ← derivative_map] at hres
  change F.resultant F.derivative (p+1) p ≠ 0 at hres
  rw [← hd, ← hd'] at hres
  exact (isUnit_resultant_iff_isCoprime hF).mp (isUnit_iff_ne_zero.mpr hres)
end
end Submission.Lib.PrimeModularResultant
