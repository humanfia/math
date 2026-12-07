import Submission.Lib.PrimeModularPolynomial
namespace Submission.Obl.Mazur__x0_point_of_rational_kernel_polynomial
open Polynomial UpperHalfPlane Submission.Lib.PrimeModularPolynomial
open scoped Manifold MatrixGroups
noncomputable section
private abbrev atComplex (a : ℂ) : ℚ[X] →+* ℂ := eval₂RingHom (Rat.castHom ℂ) a
private abbrev atPair (a b : ℂ) : (ℚ[X])[X] →+* ℂ := eval₂RingHom (atComplex a) b
private theorem mdifferentiable_poly_j (C : ℚ[X]) :
    MDiff (fun τ : ℍ => atComplex (j τ) C) := by
  induction C using Polynomial.induction_on' with
  | add f g hf hg => simpa only [map_add, Pi.add_def] using hf.add hg
  | monomial n c =>
    simp only [atComplex, coe_eval₂RingHom, eval₂_monomial]
    exact mdifferentiable_const.mul (mdifferentiable_j.pow n)
private theorem mdifferentiable_branch (p : ℕ) [Fact p.Prime] (G : (ℚ[X])[X]) :
    MDiff (fun τ : ℍ => atPair (j τ) (f p none τ) G) := by
  induction G using Polynomial.induction_on' with
  | add g h hg hh => simpa only [map_add, Pi.add_def] using hg.add hh
  | monomial n c =>
    simp only [atPair, coe_eval₂RingHom, eval₂_monomial]
    exact (mdifferentiable_poly_j c).mul ((mdifferentiable_f none).pow n)
/-- The generators S and T carry the distinguished branch to all p+1 branches. -/
private theorem vanishes_on_orbit {p : ℕ} [Fact p.Prime] (G : (ℚ[X])[X])
    (h : ∀ τ, atPair (j τ) (f p none τ) G = 0) :
    ∀ i τ, atPair (j τ) (f p i τ) G = 0 := by
  have hzero (τ : ℍ) : atPair (j τ) (f p (some 0) τ) G = 0 := by
    simpa only [j_S_smul, f_S_smul, show σS p none = some 0 from rfl] using
      h (ModularGroup.S • τ)
  have hnat : ∀ (k : ℕ) (τ : ℍ), atPair (j τ) (f p (some (k : ZMod p)) τ) G = 0 := by
    intro k
    induction k with
    | zero => simpa only [Nat.cast_zero] using hzero
    | succ k ih =>
      intro τ
      simpa only [j_vadd_one, f_T_smul, σT_some, Nat.cast_succ] using ih ((1 : ℝ) +ᵥ τ)
  rintro (_ | b) τ
  · exact h τ
  · simpa using hnat b.val τ
private abbrev phiOverRat (p : ℕ) [Fact p.Prime] : (ℚ[X])[X] :=
  (phi p).map (mapRingHom (Int.castRingHom ℚ))
private theorem specialize_over_rat (p : ℕ) [Fact p.Prime] (a : ℂ) :
    (phiOverRat p).map (atComplex a) = specializeZ a (phi p) := by
  rw [phiOverRat, map_map, specializeZ, coe_mapRingHom]
  congr 1
  ext <;> simp [atComplex, coe_eval₂RingHom, coe_mapRingHom]
/-- A monic factor containing an entire orbit has degree at least p+1 as soon
as that orbit is distinct at a single point. -/
private theorem degree_of_orbit_factor {p : ℕ} [Fact p.Prime] (τ : ℍ)
    (hinj : Function.Injective (fun i => f p i τ)) {G : (ℚ[X])[X]} (hG : G.Monic)
    (h : ∀ u, atPair (j u) (f p none u) G = 0) : p + 1 ≤ G.natDegree := by
  by_contra! hdeg
  let g := G.map (atComplex (j τ))
  apply (hG.map (atComplex (j τ))).ne_zero
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero g hinj
  · intro i
    simpa only [g, eval_map, atPair, coe_eval₂RingHom] using vanishes_on_orbit G h i τ
  · simpa only [g, hG.natDegree_map, Fintype.card_option, ZMod.card] using hdeg
/-- One separable specialization and transitivity of the analytic orbit imply
irreducibility of the modular polynomial over the rational function field. -/
theorem phi_irreducible_of_separable {p : ℕ} [Fact p.Prime] (a : ℚ)
    (hsep : ((phi p).map (eval₂RingHom (Int.castRingHom ℚ) a)).Separable) :
    Irreducible (((phi p).map (mapRingHom (Int.castRingHom ℚ))).map
      (algebraMap ℚ[X] (RatFunc ℚ))) := by
  have ⟨hm, hd⟩ := phi_monic_natDegree p
  have hP : (phiOverRat p).Monic := hm.map _
  have hdegree : (phiOverRat p).natDegree = p+1 := (hm.natDegree_map _).trans hd
  obtain ⟨τ, hτ⟩ := j_surjective (a : ℂ)
  have hspecial : (orbitPoly p τ).Separable := by
    rw [← specialize_phi, hτ]
    have hs := hsep.map (f := Rat.castHom ℂ)
    rw [map_map] at hs
    convert hs using 1
    unfold specializeZ
    rw [coe_mapRingHom]
    congr 1
    ext <;> simp [coe_eval₂RingHom]
  have hinj : Function.Injective (fun i => f p i τ) := separable_prod_X_sub_C_iff.mp hspecial
  apply hP.irreducible_iff_irreducible_map_fraction_map.mp
  apply hP.irreducible_iff_natDegree.mpr
  refine ⟨fun h => ?_, ?_⟩
  · simp [h] at hdegree
  intro G H hG hH heq
  let F (P : (ℚ[X])[X]) (u : ℍ) := atPair (j u) (f p none u) P
  have hz : F G * F H = 0 := by
    funext u
    change atPair _ _ G * atPair _ _ H = 0
    rw [← map_mul, heq]
    have hr := eval_phi p u none
    rwa [← specialize_over_rat, eval_map] at hr
  have hsum : G.natDegree + H.natDegree = p+1 :=
    (hG.natDegree_mul hH).symm.trans ((congrArg natDegree heq).trans hdegree)
  rcases (UpperHalfPlane.mul_eq_zero_iff (mdifferentiable_branch p G)
    (mdifferentiable_branch p H)).mp hz with h | h
  · have := degree_of_orbit_factor τ hinj hG (congrFun h)
    exact Or.inr (by omega)
  · have := degree_of_orbit_factor τ hinj hH (congrFun h)
    exact Or.inl (by omega)
end
end Submission.Obl.Mazur__x0_point_of_rational_kernel_polynomial
