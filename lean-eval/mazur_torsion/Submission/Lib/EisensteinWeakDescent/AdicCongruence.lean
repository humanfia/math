import Mathlib
namespace Submission.Lib.EisensteinWeakDescent.AdicCongruence
private theorem lift_power {B : Type*} [CommRing B] (p k : ℕ) (f : B →+* B)
    (h : ∀ x, (p:B)^(k+1) ∣ f x-x) (x : B) :
    (p:B)^(k+2) ∣ (f^p) x-x := by
  let d := (p:B)^(k+1)
  obtain ⟨a,ha⟩ := h x
  obtain ⟨b,hb⟩ := (dvd_pow_self (p:B) (Nat.succ_ne_zero k)).trans (h a)
  have hx : f x = x+d*a := by linear_combination ha
  have ha' : f a = a+p*b := by linear_combination hb
  have H (j : ℕ) : ∃ z, (f^j) x = x + (j:B)*d*a + p*d*z := by
    induction j with
    | zero => exact ⟨0,by simp⟩
    | succ j ih =>
      obtain ⟨z,hz⟩ := ih
      refine ⟨j*b + f z, ?_⟩
      rw [pow_succ']
      change f ((f^j) x) = _
      have hd : f d = d := by simp [d]
      rw [hz, map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_natCast, map_natCast, hd, hx, ha']
      push_cast
      ring
  obtain ⟨z,hz⟩ := H p
  refine ⟨a+z, ?_⟩
  rw [hz,pow_succ (p:B) (k+1)]
  dsimp [d]
  ring
/-- An endomorphism congruent to the identity modulo p improves by one
p-adic digit each time it is raised to the pth power. -/
theorem pow_iterate_dvd {B : Type*} [CommRing B] (p : ℕ) (f : B →+* B)
    (h : ∀ x, (p:B) ∣ f x-x) (n : ℕ) (x : B) :
    (p:B)^(n+1) ∣ (f^(p^n)) x-x := by
  induction n generalizing x with
  | zero => simpa using h x
  | succ n ih =>
    rw [pow_succ p n, pow_mul]
    exact lift_power p n (f^(p^n)) ih x
open AlgebraicGeometry CategoryTheory IsLocalRing
universe u
/-- The inclusion of the nth infinitesimal neighborhood cut out by t^n. -/
noncomputable def thickening {R : CommRingCat.{u}} (t : R) (n : ℕ) :
    Spec (.of (R ⧸ Ideal.span {t^n})) ⟶ Spec R := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _))
private theorem same_closed_point {R : CommRingCat.{u}} [IsLocalRing R] {X : Scheme.{u}}
    {f g : Spec R ⟶ X} {t : R} (ht : t ∈ maximalIdeal R)
    (he : thickening t 1 ≫ f = thickening t 1 ≫ g) :
    f (closedPoint R) = g (closedPoint R) := by
  let I := Ideal.span ({t^1} : Set R)
  have hI : I ≤ maximalIdeal R := (Ideal.span_singleton_le_iff_mem _).mpr (by simpa using ht)
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor hI))
  have hq : Spec.map (CommRingCat.ofHom (residue R)) = q ≫ thickening t 1 := by
    rw [thickening, ← Spec.map_comp]
    rfl
  have e := congrArg (fun v => q ≫ v) he
  simp only [← Category.assoc, ← hq] at e
  have e' := congrArg (fun v : Spec (.of (ResidueField R)) ⟶ X => v (closedPoint _)) e
  change f (PrimeSpectrum.comap (residue R) (closedPoint _)) = g (PrimeSpectrum.comap (residue R) (closedPoint _)) at e'
  rwa [PrimeSpectrum.comap_residue] at e'
/-- Over a Noetherian local ring, maps agreeing modulo every power of an element
of the maximal ideal agree on the integral base. -/
theorem section_eq_of_congruences {R : CommRingCat.{u}} [IsLocalRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} {f g : Spec R ⟶ X} (t : R) (ht : t ∈ maximalIdeal R)
    (h : ∀ n, thickening t (n+1) ≫ f = thickening t (n+1) ≫ g) : f = g := by
  let x := f (closedPoint R)
  let a := Scheme.stalkClosedPointTo f
  have ha : Spec.map a ≫ X.fromSpecStalk x = f := Scheme.Spec_stalkClosedPointTo_fromSpecStalk f
  obtain ⟨b,hb⟩ : ∃ b : X.presheaf.stalk x ⟶ R, Spec.map b ≫ X.fromSpecStalk x = g := by
    rw [show x = g (closedPoint R) from same_closed_point ht (h 0)]
    exact ⟨_, Scheme.Spec_stalkClosedPointTo_fromSpecStalk g⟩
  suffices hab : a = b by rw [← ha, ← hb, hab]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro y
  let I := Ideal.span ({t} : Set R)
  have hI : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
    ((Ideal.span_singleton_le_iff_mem _).mpr ht)
  have hy : a y-b y ∈ ⨅ n : ℕ, I^n := by
    rw [Ideal.mem_iInf]
    rintro (_ | n)
    · simp
    · let q := CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t^(n+1)}))
      have eq : a ≫ q = b ≫ q := by
        apply Spec.map_injective
        apply (cancel_mono (X.fromSpecStalk x)).mp
        simpa only [q,thickening,Spec.map_comp, Category.assoc, ha, hb] using h n
      rw [show I^(n+1) = _ from Ideal.span_singleton_pow t (n+1)]
      exact Ideal.Quotient.eq.mp (congrArg (fun v => v.hom y) eq)
  simpa only [Ideal.iInf_pow_eq_bot_of_isLocalRing I hI, Ideal.mem_bot, sub_eq_zero] using hy
/-- An endomorphism fixing the fiber in characteristic p has its p^n-th
iterate fix every integral test section modulo p^(n+1). -/
theorem end_pow_congruence {X : Scheme.{u}} (t : End X) (p : ℕ)
    (hred : ∀ (S : CommRingCat.{u}), (p:S) = 0 → ∀ a : Spec S ⟶ X, a ≫ t.asHom = a)
    {R : CommRingCat.{u}} [IsLocalRing R] (hp : (p:R) ∈ maximalIdeal R)
    (s : Spec R ⟶ X) (n : ℕ) :
    thickening (p:R) (n+1) ≫ s ≫ (t^(p^n)).asHom = thickening (p:R) (n+1) ≫ s := by
  let x := s (closedPoint R)
  let B := X.presheaf.stalk x
  let i := X.fromSpecStalk x
  have hx : t.asHom x = x := by
    have hp' : (p : ResidueField R) = 0 := by
      rw [← map_natCast (residue R)]
      exact (residue_eq_zero_iff _).mpr hp
    let r := Spec.map (CommRingCat.ofHom (residue R))
    have he := congrArg (fun g : Spec (.of (ResidueField R)) ⟶ X => g (closedPoint _))
      (hred _ hp' (r ≫ s))
    change t.asHom (s (PrimeSpectrum.comap (residue R) (closedPoint _))) =
      s (PrimeSpectrum.comap (residue R) (closedPoint _)) at he
    rwa [PrimeSpectrum.comap_residue] at he
  let F : B ⟶ B := X.presheaf.stalkSpecializes (specializes_of_eq hx) ≫ t.asHom.stalkMap x
  have hF : Spec.map F ≫ i = i ≫ t.asHom := by simp [F,i,Spec.map_comp,Category.assoc]
  have hiter (m : ℕ) : Spec.map (CommRingCat.ofHom (F.hom^m)) ≫ i = i ≫ (t^m).asHom := by
    induction m with
    | zero => change Spec.map (𝟙 B) ≫ i = i ≫ 𝟙 X; simp
    | succ m ih =>
      rw [pow_succ',pow_succ,End.mul_asHom,RingHom.mul_def]
      change Spec.map (CommRingCat.ofHom (F.hom^m) ≫ F) ≫ i = i ≫ t.asHom ≫ (t^m).asHom
      rw [Spec.map_comp,Category.assoc,ih,← Category.assoc,hF,Category.assoc]
  let I := Ideal.span ({(p:B)} : Set B)
  let q := CommRingCat.ofHom (Ideal.Quotient.mk I)
  have hq : F ≫ q = q := by
    apply Spec.map_injective
    apply (cancel_mono i).mp
    rw [Spec.map_comp,Category.assoc,hF]
    apply Eq.trans (Category.assoc ..).symm
    apply hred
    change (p : B ⧸ I) = 0
    rw [← map_natCast (Ideal.Quotient.mk I)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hdiv (y : B) : (p:B) ∣ F.hom y-y :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (congrArg (fun f => f.hom y) hq))
  let a := Scheme.stalkClosedPointTo s
  have ha : Spec.map a ≫ i = s := Scheme.Spec_stalkClosedPointTo_fromSpecStalk s
  let π := CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(p:R)^(n+1)}))
  have he : CommRingCat.ofHom (F.hom^(p^n)) ≫ a ≫ π = a ≫ π := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro y
    apply Ideal.Quotient.eq.mpr
    apply Ideal.mem_span_singleton.mpr
    change (p:R)^(n+1) ∣ a.hom ((F.hom^(p^n)) y) - a.hom y
    simpa only [map_pow,map_natCast,map_sub] using map_dvd a.hom (pow_iterate_dvd p F.hom hdiv n y)
  calc
    _ = Spec.map (CommRingCat.ofHom (F.hom^(p^n)) ≫ a ≫ π) ≫ i := by
      simp only [Spec.map_comp,Category.assoc,hiter]
      rw [← Category.assoc (Spec.map a) i,ha]
      rfl
    _ = _ := by rw [he, Spec.map_comp, Category.assoc, ha]; rfl
end Submission.Lib.EisensteinWeakDescent.AdicCongruence
