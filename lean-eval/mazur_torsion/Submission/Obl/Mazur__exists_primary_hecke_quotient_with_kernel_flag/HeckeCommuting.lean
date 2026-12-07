import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.HeckeArc
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
open Submission.Lib.PrimeModularPolynomial
noncomputable section
private abbrev rootPhase (n : ℕ+) (b : ZMod n) : ℂ := zetaM n ^ b.val
private theorem prod_phase_pow {M : Type*} [CommMonoid M] (n : ℕ+) (s : ℕ)
    (hs : s.Coprime n) (f : ℂ → M) :
    (∏ b : ZMod n, f ((rootPhase n b) ^ s)) = ∏ b : ZMod n, f (rootPhase n b) := by
  let u := ZMod.unitOfCoprime s hs
  have hm (v : ℕ) : zetaM n ^ (v % n) = zetaM n ^ v := by
    conv_rhs => rw [← Nat.mod_add_div v n, pow_add, pow_mul, zetaM_pow_m, one_pow, mul_one]
  apply Fintype.prod_equiv u.mulLeft
  intro b
  apply congrArg f
  change (zetaM n ^ b.val) ^ s = zetaM n ^ (((u : ZMod n) * b).val)
  have he : (u : ZMod n) * b = ((s * b.val : ℕ) : ZMod n) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    rfl
  rw [he, ZMod.val_natCast, hm, ← pow_mul, Nat.mul_comm]
private def MonomialTrace {M : Type*} [CommMonoid M] (p : ℕ) (r : ℕ+)
    (F : ℕ+ → ℂ → M) (t : M →* M) : Prop :=
  ∀ k w, t (F (k*r) (w ^ (r : ℕ))) =
    (∏ b : ZMod r, F k (rootPhase r b * w)) *
      if (r : ℕ) = p then 1 else F (k*r^2) (w ^ ((r : ℕ)^2))
/-- On the common disk for indices r and s the two lower rows sum over
pairs of roots of unity. A mixed pair of rows sums over one group of
roots, and the two upper rows give one dilation. -/
private theorem double_trace {M : Type*} [CommMonoid M] {p : ℕ} (r s : ℕ+)
    (hco : (s : ℕ).Coprime r) (F : ℕ+ → ℂ → M) (u v : M →* M)
    (hu : MonomialTrace p r F u) (hv : MonomialTrace p s F v) :
    v (u (F (s*r) 1)) =
      ((∏ b : ZMod r, ∏ c : ZMod s, F 1 (rootPhase s c * rootPhase r b)) *
        (if (s : ℕ) = p then 1 else ∏ b : ZMod r, F (s^2) (rootPhase r b))) *
      (if (r : ℕ) = p then 1 else
        (∏ c : ZMod s, F (r^2) (rootPhase s c)) * if (s : ℕ) = p then 1 else F (r^2*s^2) 1) := by
  classical
  have hlow :
      (∏ b : ZMod r, v (F s (rootPhase r b))) =
        (∏ b : ZMod r, ∏ c : ZMod s, F 1 (rootPhase s c * rootPhase r b)) *
          (if (s : ℕ) = p then 1 else ∏ b : ZMod r, F (s^2) (rootPhase r b)) := by
    rw [← prod_phase_pow r (s : ℕ) hco (fun z ↦ v (F s z))]
    have hval (b : ZMod r) := hv 1 (rootPhase r b)
    simp only [one_mul] at hval
    simp_rw [hval, Finset.prod_mul_distrib, Finset.prod_ite_irrel, Finset.prod_const_one]
    rw [prod_phase_pow r ((s : ℕ)^2) (hco.pow_left 2)]
  have hhigh := hv (r^2) 1
  simp only [one_pow, mul_one] at hhigh
  have hrow := hu s 1
  simp only [one_pow, mul_one] at hrow
  rw [hrow, map_mul, map_prod, hlow]
  by_cases h : (r : ℕ) = p
  · simp only [ite_eq_left h, map_one]
  · simp only [ite_eq_right h]
    rw [mul_comm s (r^2), hhigh]
private theorem trace_operators_commute_at_arc {M : Type*} [CommMonoid M] {p : ℕ} (r s : ℕ+)
    (hco : (r : ℕ).Coprime s) (F : ℕ+ → ℂ → M) (u v : M →* M)
    (hu : MonomialTrace p r F u) (hv : MonomialTrace p s F v) :
    v (u (F (s*r) 1)) = u (v (F (s*r) 1)) := by
  rw [double_trace r s hco.symm F u v hu hv, mul_comm s r, double_trace s r hco F v u hv hu]
  rw [Finset.prod_comm (f := fun b c ↦ F 1 (rootPhase s c * rootPhase r b))]
  simp_rw [mul_comm (rootPhase s _) (rootPhase r _), mul_comm (s^2) (r^2)]
  split_ifs <;> ac_rfl
open AlgebraicGeometry CategoryTheory MonObj
open Submission.Lib.PointedAlbanese Submission.Lib.PrimeChartGenericFiber
open Submission.Lib.PrimeEisensteinQuotient
/-- Endomorphisms of the pointed Albanese satisfying the prime trace
identities commute, including at the level prime. -/
theorem prime_trace_endomorphisms_commute {p r s : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hs : s.Prime) {J : AbelianScheme baseQ} (a : chartQ p ⟶ J.group.X)
    (ha : IsAlbanese (infinityQ p) J a) (u v : J.group ⟶ J.group)
    (hu : IsHeckeTrace a r hr u) (hv : IsHeckeTrace a s hs v)
    (hrs : r ≠ s) : u ≫ v = v ≫ u := by
  let R : ℕ+ := ⟨r, hr.pos⟩
  let S : ℕ+ := ⟨s, hs.pos⟩
  let := J.commutative
  let F (k : ℕ+) (w : ℂ) := arcQ p k w ≫ a
  let U := IsMonHom.monoidHom u.hom.hom complexDiskQ
  let V := IsMonHom.monoidHom v.hom.hom complexDiskQ
  have hU : MonomialTrace p R F U := by
    intro k w
    simp only [F, IsMonHom.monoidHom_apply, Category.assoc, U]
    convert! reparametrized_prime_trace hp hr a u hu k w using 5
    rename_i x y hxy
    exact congrArg (fun b : ZMod r ↦ arcQ p k (zetaM r ^ b.val * w)) (eq_of_heq hxy)
  have hV : MonomialTrace p S F V := by
    intro k w
    simp only [F, IsMonHom.monoidHom_apply, Category.assoc, V]
    convert! reparametrized_prime_trace hp hs a v hv k w using 5
    rename_i x y hxy
    exact congrArg (fun b : ZMod s ↦ arcQ p k (zetaM s ^ b.val * w)) (eq_of_heq hxy)
  have hex := trace_operators_commute_at_arc R S ((Nat.coprime_primes hr hs).mpr hrs) F U V hU hV
  let arc := arcQ p (S*R) 1
  have : IsDominant arc.left := arcQ_dominant p _ one_ne_zero
  have := J.proper
  have : GeometricallyIntegral (chartQ p).hom := geometricallyIntegral_chart_generic p
  have : IsIntegral (chartQ p).left := GeometricallyIntegral.isIntegral_of_subsingleton (chartQ p).hom
  have he : a ≫ (u ≫ v).hom.hom = a ≫ (v ≫ u).hom.hom := by
    apply Submission.Lib.SmoothCurveExtension.restrict_injective arc
    change arcQ p (S*R) 1 ≫ a ≫ u.hom.hom ≫ v.hom.hom = arcQ p (S*R) 1 ≫ a ≫ v.hom.hom ≫ u.hom.hom
    simpa only [U, V, F, IsMonHom.monoidHom_apply, Category.assoc] using hex
  have hpt : infinityQ p ≫ a ≫ (u ≫ v).hom.hom = η[J.group.X] := by
    rw [← Category.assoc, ha.1, IsMonHom.one_hom]
  apply Grp.hom_ext
  exact (ha.2 J _ hpt).unique ⟨inferInstance, rfl⟩ ⟨inferInstance, he.symm⟩
/-- A prime-level Hecke model exists as soon as the pointed Albanese and
individual trace operators exist. The commutation relations follow from
the traces and density of the disk. -/
theorem nonempty_heckeModel_of_prime_traces {p : ℕ} (hp : p.Prime)
    (J : AbelianScheme baseQ) (a : chartQ p ⟶ J.group.X)
    (ha : IsAlbanese (infinityQ p) J a)
    (ht : ∀ r (hr : r.Prime), ∃ t : J.group ⟶ J.group, IsHeckeTrace a r hr t) :
    Nonempty (Model p) := by
  classical
  let t (r : ℕ) := if hr : r.Prime then (ht r hr).choose else 𝟙 J.group
  have trace (r : ℕ) (hr : r.Prime) : IsHeckeTrace a r hr (t r) := by
    simpa only [t, dite_eq_left hr] using (ht r hr).choose_spec
  refine ⟨Model.ofOperators J a ha t trace (fun r s hr hs ↦ ?_)⟩
  by_cases h : r = s
  · subst s
    rfl
  · exact prime_trace_endomorphisms_commute hp hr hs a ha _ _ (trace r hr) (trace s hs) h
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
