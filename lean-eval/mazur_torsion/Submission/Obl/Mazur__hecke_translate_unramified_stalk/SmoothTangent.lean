import Mathlib
namespace Submission.Obl.Mazur__hecke_translate_unramified_stalk
open AlgebraicGeometry CategoryTheory
noncomputable section
/-- Reduction of a point with values in the dual numbers. -/
abbrev jetReduction (k : Type*) [CommRing k] : DualNumber k →+* k :=
  (TrivSqZeroExt.fstHom k k k).toRingHom
/-- A positive-dimensional standard smooth algebra has a nonconstant jet through every
field-valued point. A coordinate functional on its free differential module gives the jet. -/
theorem exists_jet_of_standardSmooth {R S k : Type*} [CommRing R] [CommRing S] [Field k]
    (f : R →+* S) (d : ℕ) (hf : f.IsStandardSmoothOfRelativeDimension (d + 1))
    (e : S →+* k) :
    ∃ j : S →+* DualNumber k, (jetReduction k).comp j = e ∧ ∃ b, (j b).snd ≠ 0 := by
  let := f.toAlgebra
  let := e.toAlgebra
  let := (e.comp f).toAlgebra
  have : IsScalarTower R S k := IsScalarTower.of_algebraMap_eq' rfl
  have : Nontrivial S := e.domain_nontrivial
  have : Algebra.IsStandardSmoothOfRelativeDimension (d+1) R S := hf
  have : Algebra.IsStandardSmooth R S :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (d+1)
  let b := Module.finBasisOfFinrankEq S Ω[S⁄R]
    (Module.finrank_eq_of_rank_eq
      (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (d+1)))
  let l := b.constr S (fun _ => (1 : k))
  have hl : l ≠ 0 := by
    intro h
    have := LinearMap.congr_fun h (b 0)
    simp [l] at this
  let D := KaehlerDifferential.linearMapEquivDerivation R S l
  have hD : D ≠ 0 := fun h => hl ((KaehlerDifferential.linearMapEquivDerivation R S).map_eq_zero_iff.mp h)
  let j : S →+* DualNumber k := {
    toFun x := ⟨e x, D x⟩
    map_zero' := TrivSqZeroExt.ext (map_zero e) (map_zero D)
    map_one' := TrivSqZeroExt.ext (map_one e) D.map_one_eq_zero
    map_add' x y := TrivSqZeroExt.ext (map_add e x y) (map_add D x y)
    map_mul' x y := TrivSqZeroExt.ext (map_mul e x y) (by
      rw [D.leibniz]
      change e x * D y + e y * D x = e x * D y + D x * e y
      rw [mul_comm (D x)]) }
  refine ⟨j, rfl, ?_⟩
  by_contra! hn
  exact hD (Derivation.ext hn)
/-- Formal smoothness lifts a jet on the base through a specified point above it. -/
theorem exists_jet_lift {A B k : Type*} [CommRing A] [CommRing B] [Field k]
    (f : A →+* B) (hf : f.FormallySmooth)
    (e : B →+* k) (j : A →+* DualNumber k) (hj : (jetReduction k).comp j = e.comp f) :
    ∃ v : B →+* DualNumber k, (jetReduction k).comp v = e ∧ v.comp f = j := by
  let := f.toAlgebra
  let := j.toAlgebra
  let := (e.comp f).toAlgebra
  have : Algebra.FormallySmooth A B := hf
  let q : DualNumber k →ₐ[A] k :=
    { jetReduction k with commutes' := RingHom.congr_fun hj }
  let ev : B →ₐ[A] k := { e with commutes' := fun _ => rfl }
  have hq : Function.Surjective q := fun c => ⟨TrivSqZeroExt.inl c, rfl⟩
  have hnil : IsNilpotent (RingHom.ker q.toRingHom) := ⟨2, TrivSqZeroExt.kerIdeal_sq k k⟩
  let v := Algebra.FormallySmooth.liftOfSurjective ev q hq hnil
  exact ⟨v.toRingHom, RingHom.ext (Algebra.FormallySmooth.liftOfSurjective_apply ev q hq hnil),
    v.comp_algebraMap⟩
/-- A nonzero tangent vector at a field-valued point of a scheme smooth of positive
relative dimension, expressed on its stalk by a map to the dual numbers. -/
theorem exists_stalkJet_of_positive {X S : Scheme} (f : X ⟶ S) (d : ℕ)
    [hf : SmoothOfRelativeDimension (d + 1) f] (x : X) {k : Type*} [Field k]
    (e : X.presheaf.stalk x →+* k) :
    ∃ j : X.presheaf.stalk x →+* DualNumber k,
      (jetReduction k).comp j = e ∧ ∃ b, (j b).snd ≠ 0 := by
  obtain ⟨U, _, V, hV, hx, hVU, h⟩ := hf.exists_isStandardSmoothOfRelativeDimension x
  let := X.presheaf.algebra_section_stalk (⟨x, hx⟩ : V)
  let g := algebraMap Γ(X, V) (X.presheaf.stalk x)
  let P := (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
  have : IsLocalization P (X.presheaf.stalk x) := hV.isLocalization_stalk ⟨x, hx⟩
  obtain ⟨j, he, b, hb⟩ := exists_jet_of_standardSmooth (f.appLE U V hVU).hom d h (e.comp g)
  have hu (a : P) : IsUnit (j a.val) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    change IsUnit (((jetReduction k).comp j) a.val)
    rw [he]
    exact (IsLocalization.map_units (X.presheaf.stalk x) a).map e
  let v : X.presheaf.stalk x →+* DualNumber k := IsLocalization.lift hu
  have hv (a : Γ(X, V)) : v (g a) = j a := IsLocalization.lift_eq hu a
  refine ⟨v, ?_, g b, (hv b).symm ▸ hb⟩
  apply IsLocalization.ringHom_ext P
  exact RingHom.ext fun a => (congrArg TrivSqZeroExt.fst (hv a)).trans (RingHom.congr_fun he a)
/-- A smooth map into a positive-dimensional smooth target has a first-order point
whose image in the target has a nonzero tangent vector. -/
theorem exists_stalkJet_detecting_target {X Y S : Scheme} (f : X ⟶ Y) [Smooth f]
    (g : Y ⟶ S) (d : ℕ) [SmoothOfRelativeDimension (d + 1) g]
    (x : X) {k : Type*} [Field k] (e : X.presheaf.stalk x →+* k) :
    ∃ v : X.presheaf.stalk x →+* DualNumber k, (jetReduction k).comp v = e ∧
      ∃ b : Y.presheaf.stalk (f x), (v ((f.stalkMap x).hom b)).snd ≠ 0 := by
  let φ := (f.stalkMap x).hom
  have hφ : φ.FormallySmooth := (f.mem_smoothLocus (x := x)).mp (f.smoothLocus_eq_top.ge trivial)
  obtain ⟨j, hj, b, hb⟩ := exists_stalkJet_of_positive g d (f x) (e.comp φ)
  obtain ⟨v, hev, hv⟩ := exists_jet_lift φ hφ e j hj
  exact ⟨v, hev, b, (congrArg TrivSqZeroExt.snd (RingHom.congr_fun hv b)).symm ▸ hb⟩
end
end Submission.Obl.Mazur__hecke_translate_unramified_stalk
