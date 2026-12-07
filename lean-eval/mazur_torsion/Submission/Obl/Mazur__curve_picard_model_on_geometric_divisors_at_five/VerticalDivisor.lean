import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.OpenPicard
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.PrimeUnits
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.AffineUnits
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace VerticalDivisor
open AlgebraicGeometry CategoryTheory Filter Topology
open Submission.Lib.CurvePicard Picard
universe u
noncomputable section
variable {X : Scheme.{u}} [IsIntegral X]
abbrev restrictGlobal (p : Γ(X,⊤)) (U : X.Opens) := X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op p
private theorem rational_res {U V : X.Opens} [Nonempty U] [Nonempty V]
    (h : V ≤ U) (s : Γ(X,U)) :
    X.germToFunctionField V (X.presheaf.map (homOfLE h).op s) = X.germToFunctionField U s :=
  X.presheaf.germ_res_apply (homOfLE h) (genericPoint X) _ s
private abbrev unitsOn (U : X.Opens) [Nonempty U] :=
  Units.map (X.germToFunctionField U).hom.toMonoidHom
private theorem local_power {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U)
    (p : Γ(X,U)) (hp : Prime p) (w t : X.functionFieldˣ) (ht : t.val = X.germToFunctionField U p)
    (hw : ∀ y ∈ X.basicOpen p, w ∈ (rationalUnit y).range) :
    ∃ n : ℤ, w / t ^ n ∈ (unitsOn U).range := by
  let V := X.basicOpen p
  have : Nonempty V := by
    have h := X.mem_basicOpen p (genericPoint X)
      (((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›))
    exact ⟨_, h.mpr (isUnit_iff_ne_zero.mpr (ht ▸ t.ne_zero))⟩
  let A := Γ(X,U)
  let B := Γ(X,V)
  let := X.algebra_section_section_basicOpen p
  have : IsDomain A := IsIntegral.component_integral U
  have : IsLocalization.Away p B := hU.isLocalization_basicOpen p
  obtain ⟨s, hs⟩ := AffineUnits.of_stalk_units (hU.basicOpen p) w hw
  obtain ⟨n, a, ha⟩ := PrimeUnits.units_away hp s
  have hv (b : A) : X.germToFunctionField V (algebraMap A B b) = X.germToFunctionField U b :=
    rational_res (X.basicOpen_le p) b
  have ht' : unitsOn V (IsLocalization.Away.algebraMap_isUnit (S := B) p).unit = t :=
    Units.ext ((hv p).trans ht.symm)
  have h : unitsOn V s = unitsOn U a * t ^ n := by
    rw [ha, map_mul, map_zpow, ht']
    exact congrArg (· * t ^ n) (Units.ext (hv (a : A)))
  refine ⟨n, a, (eq_div_iff_mul_eq'.mpr ?_)⟩
  exact h.symm.trans hs
variable (p : Γ(X,⊤)) (t : X.functionFieldˣ) (ht : t.val = X.germToFunctionField ⊤ p)
    (D : LocalEquations.equations (fun x : X => (rationalUnit x).range))
    (hD : ∀ x ∈ X.basicOpen p, D.val x ∈ (rationalUnit x).range)
    (hp : ∀ (U : X.Opens), IsAffineOpen U → (∃ x ∈ U, x ∉ X.basicOpen p) →
      Prime (restrictGlobal p U))
include ht hp hD
private theorem local_vertical (x : X) (hx : x ∉ X.basicOpen p) :
    ∃ n : ℤ, D.val x / t ^ n ∈ (rationalUnit x).range := by
  obtain ⟨W, hW, hWopen, hxW⟩ := mem_nhds_iff.mp (D.property x)
  let W' : X.Opens := ⟨W,hWopen⟩
  obtain ⟨U, hU, hxU, hUW⟩ := exists_isAffineOpen_mem_and_subset (U := W') hxW
  have : Nonempty U := ⟨_,hxU⟩
  let pU := restrictGlobal p U
  have htU : t.val = X.germToFunctionField U pU := ht.trans (rational_res le_top p).symm
  have hw (y : X) (hy : y ∈ X.basicOpen pU) : D.val x ∈ (rationalUnit y).range := by
    rw [show X.basicOpen pU = U ⊓ X.basicOpen p from X.basicOpen_res ..] at hy
    simpa using (rationalUnit y).range.div_mem (hD y hy.2) (hW (hUW hy.1))
  obtain ⟨n,a,ha⟩ := local_power hU pU (hp U hU ⟨x,hxU,hx⟩) (D.val x) t htU hw
  exact ⟨n,unitGerm U x hxU a,(rationalUnit_germ x hxU a).trans ha⟩
/-- On an integral principal closed subset, the local exponents of a
vertical divisor all agree with its exponent at the generic point. -/
theorem principal (z : X) (hz : z ∉ X.basicOpen p)
    (generic : ∀ x ∉ X.basicOpen p, z ⤳ x) : D ∈ LocalEquations.principal _ := by
  obtain ⟨k,hk⟩ := local_vertical p t ht D hD hp z hz
  refine ⟨t ^ k, fun x => ?_⟩
  by_cases hx : x ∈ X.basicOpen p
  · have hu := (X.mem_basicOpen p x trivial).mp hx
    have htx : t ∈ (rationalUnit x).range :=
      ⟨hu.unit, Units.ext ((X.algebraMap_germ_eq_germToFunctionField trivial p).trans ht.symm)⟩
    exact (rationalUnit x).range.div_mem (hD x hx) ((rationalUnit x).range.zpow_mem htx k)
  obtain ⟨m,hm⟩ := local_vertical p t ht D hD hp x hx
  have h := (generic x hx).pure_le_nhds
  have he : D.val z / D.val x ∈ (rationalUnit z).range := h (D.property x)
  have hm' : D.val x / t ^ m ∈ (rationalUnit z).range := h (eventually_unit hm)
  have hdiff : t ^ (k - m) ∈ (rationalUnit z).range := by
    have hmz := (rationalUnit z).range.mul_mem he hm'
    have hq := (rationalUnit z).range.div_mem hmz hk
    simp only [div_mul_div_cancel, div_div_div_cancel_left] at hq
    simpa only [zpow_sub, div_eq_mul_inv] using hq
  have hu : ¬ IsUnit (X.presheaf.germ ⊤ z trivial p) := fun ha => hz ((X.mem_basicOpen p z trivial).mpr ha)
  have hzero := PrimeUnits.exp_zero_of_unit hu (IsFractionRing.injective (X.presheaf.stalk z) X.functionField)
    t (ht.trans (X.algebraMap_germ_eq_germToFunctionField trivial p).symm) (k - m) hdiff
  rwa [sub_eq_zero.mp hzero]
omit hD in
/-- Restricting to the complement of an integral principal divisor
is injective on line bundle classes. -/
theorem pull_injective {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (hj : Set.range j = (X.basicOpen p : Set X))
    (z : X) (hz : z ∉ X.basicOpen p) (generic : ∀ x ∉ X.basicOpen p, z ⤳ x) :
    Function.Injective (Picard.pull j) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply eq_bot_iff.mpr
  intro L hL
  obtain ⟨E,hE,hU⟩ := OpenPicard.exists_supported_equations j L hL
  apply (Cartier.ofPicard_injective (X := X))
  change Cartier.ofPicard X L = Cartier.ofPicard X 1
  rw [map_one, ← hE]
  apply (QuotientGroup.eq_one_iff _).mpr
  apply principal p t ht E _ hp z hz generic
  rintro x hx
  obtain ⟨y,rfl⟩ := (hj.symm ▸ hx : x ∈ Set.range j)
  exact hU y
end
end VerticalDivisor
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
