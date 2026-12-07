import Submission.Lib.ModularCuspChart
namespace Submission.Obl.Mazur__prime_level_eisenstein_cusp_map
open AlgebraicGeometry CategoryTheory IsLocalRing Submission.Lib.ModularCuspChart
universe u
noncomputable section
/-- In affine coordinates the stalk criterion cuts out the usual unramified locus. -/
private theorem unramified_stalk_iff {X Y : Scheme.{u}} (f : X ⟶ Y)
    {U : Y.Opens} (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V)
    (hVU : V ≤ f ⁻¹ᵁ U) {x : X} (hx : x ∈ V) :
    letI := (f.appLE U V hVU).hom.toAlgebra
    (f.stalkMap x).hom.FormallyUnramified ↔
      hV.primeIdealOf ⟨x, hx⟩ ∈ Algebra.unramifiedLocus Γ(Y, U) Γ(X, V) := by
  let := (f.appLE U V hVU).hom.toAlgebra
  let p := (hU.primeIdealOf ⟨f x, hVU hx⟩).asIdeal
  let q := (hV.primeIdealOf ⟨x, hx⟩).asIdeal
  have : q.LiesOver p := ⟨congr($(IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU hx).1).symm⟩
  let := Localization.AtPrime.algebraOfLiesOver p q
  trans Algebra.FormallyUnramified (Localization.AtPrime p) (Localization.AtPrime q)
  · rw [← RingHom.formallyUnramified_algebraMap]
    exact RingHom.FormallyUnramified.respectsIso.arrow_mk_iso_iff
      (IsAffineOpen.arrowStalkMapIso f U hU V hV hVU hx)
  · change _ ↔ Algebra.FormallyUnramified Γ(Y, U) (Localization.AtPrime q)
    exact ⟨fun _ ↦ Algebra.FormallyUnramified.comp _ (Localization.AtPrime p) _,
      fun _ ↦ Algebra.FormallyUnramified.of_restrictScalars Γ(Y, U) _ _⟩
/-- A formally unramified stalk of a locally finite type morphism has an unramified
open neighborhood. -/
theorem exists_unramified_neighborhood {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f]
    (x : X) (hx : (f.stalkMap x).hom.FormallyUnramified) :
    ∃ W : X.Opens, x ∈ W ∧ FormallyUnramified (W.ι ≫ f) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU (U.2.preimage f.continuous)
  have hf := f.finiteType_appLE hU hV hVU
  algebraize [(f.appLE U V hVU).hom]
  let O : (Spec Γ(X, V)).Opens :=
    ⟨Algebra.unramifiedLocus Γ(Y, U) Γ(X, V), Algebra.isOpen_unramifiedLocus⟩
  change IsAffineOpen V at hV
  let W : X.Opens := (Scheme.Opens.ι (X := X) V) ''ᵁ (hV.isoSpec.hom ⁻¹ᵁ O)
  have memW (z : X) : z ∈ W ↔ ∃ hz : z ∈ V, hV.primeIdealOf ⟨z, hz⟩ ∈ O := by
    change (∃ a ∈ _, (Scheme.Opens.ι (X := X) V) a = z) ↔ _
    constructor
    · rintro ⟨⟨a, ha⟩, h, rfl⟩
      exact ⟨ha, h⟩
    · rintro ⟨ha, h⟩
      exact ⟨⟨z, ha⟩, h, rfl⟩
  refine ⟨W, (memW _).mpr ⟨hxV, (unramified_stalk_iff f hU hV hVU hxV).mp hx⟩, ?_⟩
  apply HasRingHomProperty.of_stalkMap RingHom.FormallyUnramified.ofLocalizationPrime
  intro y
  obtain ⟨hyV, hyO⟩ := (memW _).mp y.property
  rw [Scheme.Hom.stalkMap_comp]
  change ((W.ι.stalkMap y).hom.comp (f.stalkMap (W.ι y)).hom).FormallyUnramified
  apply (RingHom.FormallyUnramified.respectsIso.cancel_right_isIso _ _).mpr
  exact (unramified_stalk_iff f hU hV hVU hyV).mpr hyO
theorem unramifiedAtInfinity_of_stalk {n : ℕ} {A : Over base} (f : chart n ⟶ A)
    [LocallyOfFiniteType f.left]
    (h : (f.left.stalkMap ((infinity n).left (closedPoint BaseRing))).hom.FormallyUnramified) :
    UnramifiedAtInfinity f := by
  obtain ⟨W, hxW, hf⟩ := exists_unramified_neighborhood f.left _ h
  exact ⟨W, hxW, hf, inferInstance⟩
end
end Submission.Obl.Mazur__prime_level_eisenstein_cusp_map
