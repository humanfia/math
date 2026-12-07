import Submission.CanonicalRepresentatives

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

open Matrix
open scoped MatrixGroups

namespace EuclideanCocycleRealization

variable {P : Type*} [Group P]

/--
The affine image of a realized Euclidean extension after passing to its
chosen lattice coordinates.
-/
def coordinateAffineSet
    (R : EuclideanCocycleRealization P) :
    Set (AffineGroup 2) :=
  {h | ∃ g ∈ R.extensionSubgroup,
    h =
      R.coordinates.toAffineEquiv *
        g.toAffineEquiv *
          R.coordinates.toAffineEquiv⁻¹}

/-- The linear part of a coordinate-conjugated realized motion. -/
theorem coordinateConjugate_linear
    (R : EuclideanCocycleRealization P)
    (g : EuclideanIsom 2) (A : P)
    (hg : g.linearIsometryEquiv = R.linear A) :
    (R.coordinates.toAffineEquiv *
          g.toAffineEquiv *
        R.coordinates.toAffineEquiv⁻¹).linear =
      integralGeneralLinearEquiv (R.cocycle.matrix A) := by
  change
    R.coordinates *
          g.linearIsometryEquiv.toLinearEquiv *
        R.coordinates⁻¹ =
      integralGeneralLinearEquiv (R.cocycle.matrix A)
  rw [hg]
  exact R.coordinate_linear A

/-- The translation residue is unchanged by passing to lattice coordinates. -/
theorem coordinateConjugate_residue
    (R : EuclideanCocycleRealization P)
    (g : EuclideanIsom 2) :
    standardTorusMk 2
        ((R.coordinates.toAffineEquiv *
              g.toAffineEquiv *
            R.coordinates.toAffineEquiv⁻¹) 0) =
      R.translationResidue g := by
  change
    standardTorusMk 2
        (R.coordinates
          (g (R.coordinates.symm 0))) =
      standardTorusMk 2 (R.coordinates (g 0))
  rw [map_zero]

/--
The coordinate image of a Euclidean realization is exactly the affine set
encoded by its matrix representation and translation cocycle.
-/
theorem coordinateAffineSet_eq_affineSet
    (R : EuclideanCocycleRealization P) :
    R.coordinateAffineSet = R.cocycle.affineSet := by
  ext h
  constructor
  · rintro ⟨g, hg, rfl⟩
    rcases hg with ⟨A, hgLinear, hgResidue⟩
    refine ⟨A, R.coordinateConjugate_linear g A hgLinear, ?_⟩
    rw [R.coordinateConjugate_residue, hgResidue]
  · rintro ⟨A, hLinear, hResidue⟩
    let v : E 2 := R.coordinates.symm (h 0)
    let g : EuclideanIsom 2 :=
      translation v * (R.linear A).toAffineIsometryEquiv
    have hgLinear :
        g.linearIsometryEquiv = R.linear A := by
      apply LinearIsometryEquiv.ext
      intro x
      calc
        g.linearIsometryEquiv x =
            g.linearIsometryEquiv (x - 0) := by rw [sub_zero]
        _ = g x - g 0 := g.map_vsub x 0
        _ = R.linear A x := by simp [g, translation]
    have hgZero : g 0 = v := by
      simp [g, translation]
    have hgResidue :
        R.translationResidue g = R.cocycle A := by
      change standardTorusMk 2 (R.coordinates (g 0)) = R.cocycle A
      rw [hgZero]
      simpa [v] using hResidue
    refine ⟨g, ⟨A, hgLinear, hgResidue⟩, ?_⟩
    apply AffineEquiv.ext
    intro x
    let k : AffineGroup 2 :=
      R.coordinates.toAffineEquiv *
        g.toAffineEquiv *
          R.coordinates.toAffineEquiv⁻¹
    change h x = k x
    have hkLinear :
        k.linear = h.linear := by
      rw [R.coordinateConjugate_linear g A hgLinear, hLinear]
    have hkZero : k 0 = h 0 := by
      change R.coordinates (g (R.coordinates.symm 0)) = h 0
      rw [map_zero, hgZero]
      exact R.coordinates.apply_symm_apply (h 0)
    have hhx : h x = h.linear x + h 0 := by
      simpa using h.map_vadd (0 : E 2) x
    have hkx : k x = k.linear x + k 0 := by
      simpa using k.map_vadd (0 : E 2) x
    rw [hhx, hkx, hkLinear, hkZero]

end EuclideanCocycleRealization

/--
A normal form whose cocycle graph agrees with a Euclidean realization is
affinely equivalent to the crystallographic extension supplied by that
realization.
-/
theorem affinelyEquivalent_realization_of_normalForm_graph_eq
    {P : Type*} [Group P] [Fintype P]
    {G : CrystallographicGroup 2}
    (normal : WallpaperNormalForm G)
    (R : EuclideanCocycleRealization P)
    (hgraph : normal.cocycle.graph = R.cocycle.graph) :
    AffinelyEquivalent G.1 R.extensionSubgroup := by
  let direct :=
    ((IntegralTorusCocycle.ofCrystallographicGroup G).conjugateCoordinates normal.gauge.γ).shift
        normal.gauge.c₀ normal.gauge.c₁
  have hdirectGraph : direct.graph = R.cocycle.graph :=
    normal.gauge.graph_eq.symm.trans hgraph
  have himage :
      (gaugeNormalizedAffineImage G normal.gauge.γ
          normal.gauge.c₀ normal.gauge.c₁ :
        Set (AffineGroup 2)) =
        R.coordinateAffineSet := by
    rw [gaugeNormalizedAffineImage_eq_affineSet,
      R.coordinateAffineSet_eq_affineSet]
    exact
      IntegralTorusCocycle.affineSet_eq_of_graph_eq
        direct R.cocycle hdirectGraph
  let ψ : AffineGroup 2 :=
    gaugeAffine normal.gauge.γ normal.gauge.c₀ normal.gauge.c₁
  let φ : AffineGroup 2 := normalizingAffine G
  let ρ : AffineGroup 2 := R.coordinates.toAffineEquiv
  let χ : AffineGroup 2 := ρ⁻¹ * (ψ * φ)
  refine ⟨χ, ?_⟩
  ext a
  constructor
  · rintro ⟨g, hg, rfl⟩
    have hgNormalized :
        φ * g.toAffineEquiv * φ⁻¹ ∈ normalizedAffineImage G := by
      exact
        (mem_normalizedAffineImage_iff G _).mpr
          ⟨⟨g, hg⟩, rfl⟩
    have hgGauge :
        ψ * (φ * g.toAffineEquiv * φ⁻¹) * ψ⁻¹ ∈
          gaugeNormalizedAffineImage G normal.gauge.γ
            normal.gauge.c₀ normal.gauge.c₁ :=
      ⟨φ * g.toAffineEquiv * φ⁻¹, hgNormalized, rfl⟩
    have hgCoordinate :
        ψ * (φ * g.toAffineEquiv * φ⁻¹) * ψ⁻¹ ∈
          R.coordinateAffineSet := by
      rw [← himage]
      exact hgGauge
    rcases hgCoordinate with ⟨k, hk, hkImage⟩
    refine ⟨k, hk, ?_⟩
    have heq :
        ψ * (φ * g.toAffineEquiv * φ⁻¹) * ψ⁻¹ =
          ρ * k.toAffineEquiv * ρ⁻¹ :=
      by simpa [ρ] using hkImage
    dsimp [χ]
    calc
      ρ⁻¹ * (ψ * φ) * g.toAffineEquiv *
            (ρ⁻¹ * (ψ * φ))⁻¹ =
          ρ⁻¹ *
            (ψ * (φ * g.toAffineEquiv * φ⁻¹) * ψ⁻¹) *
              ρ := by group
      _ =
          ρ⁻¹ * (ρ * k.toAffineEquiv * ρ⁻¹) * ρ := by
            rw [heq]
      _ = k.toAffineEquiv := by group
  · rintro ⟨k, hk, rfl⟩
    have hkCoordinate :
        ρ * k.toAffineEquiv * ρ⁻¹ ∈ R.coordinateAffineSet :=
      ⟨k, hk, rfl⟩
    rw [← himage] at hkCoordinate
    rcases hkCoordinate with ⟨b, hb, hbGauge⟩
    rcases (mem_normalizedAffineImage_iff G b).mp hb with
      ⟨g, hgNormalized⟩
    refine ⟨g.1, g.property, ?_⟩
    change k.toAffineEquiv = χ * g.1.toAffineEquiv * χ⁻¹
    have heq :
        ρ * k.toAffineEquiv * ρ⁻¹ =
          ψ * (φ * g.1.toAffineEquiv * φ⁻¹) * ψ⁻¹ := by
      calc
        ρ * k.toAffineEquiv * ρ⁻¹ =
            ψ * b * ψ⁻¹ := hbGauge.symm
        _ =
            ψ * (φ * g.1.toAffineEquiv * φ⁻¹) * ψ⁻¹ := by
              rw [hgNormalized]
    dsimp [χ]
    calc
      k.toAffineEquiv =
          ρ⁻¹ * (ρ * k.toAffineEquiv * ρ⁻¹) * ρ := by group
      _ =
          ρ⁻¹ *
            (ψ * (φ * g.1.toAffineEquiv * φ⁻¹) * ψ⁻¹) *
              ρ := by rw [heq]
      _ =
          ρ⁻¹ * (ψ * φ) * g.1.toAffineEquiv *
            (ρ⁻¹ * (ψ * φ))⁻¹ := by group

/--
Outside the interchangeable `pmg` axis convention, matching canonical rows
give the graph equality required by the realization bridge.
-/
theorem affinelyEquivalent_realization_of_normalForm_same_code
    {P : Type*} [Group P] [Fintype P]
    {G : CrystallographicGroup 2}
    (normal : WallpaperNormalForm G)
    (R : EuclideanCocycleRealization P)
    (code : WallpaperCode)
    (hcode : normal.code = code)
    (hcanonical : code.CanonicalData R.cocycle)
    (hne : code ≠ .pmg) :
    AffinelyEquivalent G.1 R.extensionSubgroup := by
  have hnormalCanonical :
      code.CanonicalData normal.cocycle := by
    simpa [hcode] using normal.canonical
  exact
    affinelyEquivalent_realization_of_normalForm_graph_eq
      normal R
        (code.canonicalData_graph_eq_of_ne_pmg
          normal.cocycle R.cocycle hne
            hnormalCanonical hcanonical)

/--
The realization bridge also permits one additional linear conjugation on
the normal-form side.
-/
theorem affinelyEquivalent_realization_of_conjugate_gaugeImage_eq
    {P : Type*} [Group P] [Fintype P]
    {G : CrystallographicGroup 2}
    (normal : WallpaperNormalForm G)
    (R : EuclideanCocycleRealization P)
    (η : AffineGroup 2)
    (himage :
      {h : AffineGroup 2 |
        ∃ k ∈
            gaugeNormalizedAffineImage G normal.gauge.γ
              normal.gauge.c₀ normal.gauge.c₁,
          h = η * k * η⁻¹} =
        R.coordinateAffineSet) :
    AffinelyEquivalent G.1 R.extensionSubgroup := by
  let ψ : AffineGroup 2 :=
    gaugeAffine normal.gauge.γ normal.gauge.c₀ normal.gauge.c₁
  let φ : AffineGroup 2 := normalizingAffine G
  let ρ : AffineGroup 2 := R.coordinates.toAffineEquiv
  let χ : AffineGroup 2 := ρ⁻¹ * (η * ψ * φ)
  refine ⟨χ, ?_⟩
  ext a
  constructor
  · rintro ⟨g, hg, rfl⟩
    have hgNormalized :
        φ * g.toAffineEquiv * φ⁻¹ ∈ normalizedAffineImage G := by
      exact
        (mem_normalizedAffineImage_iff G _).mpr
          ⟨⟨g, hg⟩, rfl⟩
    have hgGauge :
        ψ * (φ * g.toAffineEquiv * φ⁻¹) * ψ⁻¹ ∈
          gaugeNormalizedAffineImage G normal.gauge.γ
            normal.gauge.c₀ normal.gauge.c₁ :=
      ⟨φ * g.toAffineEquiv * φ⁻¹, hgNormalized, rfl⟩
    have hgConjugated :
        η * (ψ * (φ * g.toAffineEquiv * φ⁻¹) * ψ⁻¹) * η⁻¹ ∈
          {h : AffineGroup 2 |
            ∃ k ∈
                gaugeNormalizedAffineImage G normal.gauge.γ
                  normal.gauge.c₀ normal.gauge.c₁,
              h = η * k * η⁻¹} :=
      ⟨ψ * (φ * g.toAffineEquiv * φ⁻¹) * ψ⁻¹,
        hgGauge, rfl⟩
    rw [himage] at hgConjugated
    rcases hgConjugated with ⟨k, hk, hkImage⟩
    refine ⟨k, hk, ?_⟩
    have heq :
        η * (ψ * (φ * g.toAffineEquiv * φ⁻¹) * ψ⁻¹) * η⁻¹ =
          ρ * k.toAffineEquiv * ρ⁻¹ :=
      hkImage
    dsimp [χ]
    calc
      ρ⁻¹ * (η * ψ * φ) * g.toAffineEquiv *
            (ρ⁻¹ * (η * ψ * φ))⁻¹ =
          ρ⁻¹ *
            (η * (ψ * (φ * g.toAffineEquiv * φ⁻¹) * ψ⁻¹) *
              η⁻¹) *
              ρ := by group
      _ =
          ρ⁻¹ * (ρ * k.toAffineEquiv * ρ⁻¹) * ρ := by
            rw [heq]
      _ = k.toAffineEquiv := by group
  · rintro ⟨k, hk, rfl⟩
    have hkCoordinate :
        ρ * k.toAffineEquiv * ρ⁻¹ ∈ R.coordinateAffineSet :=
      ⟨k, hk, rfl⟩
    rw [← himage] at hkCoordinate
    rcases hkCoordinate with ⟨b, hb, hbConjugated⟩
    rcases hb with ⟨c, hc, hcb⟩
    rcases (mem_normalizedAffineImage_iff G c).mp hc with
      ⟨g, hgNormalized⟩
    refine ⟨g.1, g.property, ?_⟩
    change k.toAffineEquiv = χ * g.1.toAffineEquiv * χ⁻¹
    have heq :
        ρ * k.toAffineEquiv * ρ⁻¹ =
          η *
            (ψ * (φ * g.1.toAffineEquiv * φ⁻¹) * ψ⁻¹) *
              η⁻¹ := by
      calc
        ρ * k.toAffineEquiv * ρ⁻¹ =
            η * b * η⁻¹ := hbConjugated
        _ = η * (ψ * c * ψ⁻¹) * η⁻¹ := by
          rw [← hcb]
          simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
          rfl
        _ =
            η *
              (ψ * (φ * g.1.toAffineEquiv * φ⁻¹) * ψ⁻¹) *
                η⁻¹ := by rw [hgNormalized]
    dsimp [χ]
    calc
      k.toAffineEquiv =
          ρ⁻¹ * (ρ * k.toAffineEquiv * ρ⁻¹) * ρ := by group
      _ =
          ρ⁻¹ *
            (η *
              (ψ * (φ * g.1.toAffineEquiv * φ⁻¹) * ψ⁻¹) *
                η⁻¹) *
              ρ := by rw [heq]
      _ =
          ρ⁻¹ * (η * ψ * φ) * g.1.toAffineEquiv *
            (ρ⁻¹ * (η * ψ * φ))⁻¹ := by group

/--
An integral coordinate conjugation of the normal-form cocycle graph can be
absorbed into the ambient affine conjugator.
-/
theorem affinelyEquivalent_realization_of_normalForm_conjugate_graph_eq
    {P : Type*} [Group P] [Fintype P]
    {G : CrystallographicGroup 2}
    (normal : WallpaperNormalForm G)
    (R : EuclideanCocycleRealization P)
    (γ : SL(2, ℤ))
    (hgraph :
      (normal.cocycle.conjugateCoordinates γ).graph =
        R.cocycle.graph) :
    AffinelyEquivalent G.1 R.extensionSubgroup := by
  let direct :=
    ((IntegralTorusCocycle.ofCrystallographicGroup G).conjugateCoordinates normal.gauge.γ).shift
        normal.gauge.c₀ normal.gauge.c₁
  have hnormalSet :
      (gaugeNormalizedAffineImage G normal.gauge.γ
          normal.gauge.c₀ normal.gauge.c₁ :
        Set (AffineGroup 2)) =
        normal.cocycle.affineSet := by
    calc
      (gaugeNormalizedAffineImage G normal.gauge.γ
          normal.gauge.c₀ normal.gauge.c₁ :
        Set (AffineGroup 2)) =
          direct.affineSet :=
        gaugeNormalizedAffineImage_eq_affineSet
          G normal.gauge.γ normal.gauge.c₀ normal.gauge.c₁
      _ = normal.cocycle.affineSet :=
        IntegralTorusCocycle.affineSet_eq_of_graph_eq
          direct normal.cocycle normal.gauge.graph_eq.symm
  let η : AffineGroup 2 :=
    (integralGeneralLinearEquiv (γ : GL (Fin 2) ℤ)).toAffineEquiv
  apply
    affinelyEquivalent_realization_of_conjugate_gaugeImage_eq
      normal R η
  calc
    {h : AffineGroup 2 |
        ∃ k ∈
            gaugeNormalizedAffineImage G normal.gauge.γ
              normal.gauge.c₀ normal.gauge.c₁,
          h = η * k * η⁻¹} =
        {h : AffineGroup 2 |
          ∃ k ∈ normal.cocycle.affineSet,
            h = η * k * η⁻¹} := by
      ext h
      constructor
      · rintro ⟨k, hk, rfl⟩
        refine ⟨k, ?_, rfl⟩
        rw [← hnormalSet]
        exact hk
      · rintro ⟨k, hk, rfl⟩
        refine ⟨k, ?_, rfl⟩
        change
          k ∈
            (gaugeNormalizedAffineImage G normal.gauge.γ
              normal.gauge.c₀ normal.gauge.c₁ :
              Set (AffineGroup 2))
        rw [hnormalSet]
        exact hk
    _ = (normal.cocycle.conjugateCoordinates γ).affineSet := by
      exact conjugate_affineSet_eq normal.cocycle γ
    _ = R.cocycle.affineSet :=
      IntegralTorusCocycle.affineSet_eq_of_graph_eq
        (normal.cocycle.conjugateCoordinates γ)
        R.cocycle hgraph
    _ = R.coordinateAffineSet :=
      R.coordinateAffineSet_eq_affineSet.symm

/-- Every canonical row, including either `pmg` axis convention, is realized. -/
theorem affinelyEquivalent_realization_of_normalForm_same_code_all
    {P : Type*} [Group P] [Fintype P]
    {G : CrystallographicGroup 2}
    (normal : WallpaperNormalForm G)
    (R : EuclideanCocycleRealization P)
    (code : WallpaperCode)
    (hcode : normal.code = code)
    (hcanonical : code.CanonicalData R.cocycle) :
    AffinelyEquivalent G.1 R.extensionSubgroup := by
  by_cases hpmg : code = .pmg
  · have hnormalCode : normal.code = .pmg :=
      hcode.trans hpmg
    have hnormalCanonical :
        WallpaperCode.pmg.CanonicalData normal.cocycle := by
      simpa [hnormalCode] using normal.canonical
    have hrealizationCanonical :
        WallpaperCode.pmg.CanonicalData R.cocycle := by
      simpa [hpmg] using hcanonical
    rcases
        IntegralTorusCocycle.pmg_graph_eq_or_quarterTurn_graph_eq
          normal.cocycle R.cocycle
          hnormalCanonical hrealizationCanonical with
      hgraph | hgraph
    · exact
        affinelyEquivalent_realization_of_normalForm_graph_eq
          normal R hgraph
    · exact
        affinelyEquivalent_realization_of_normalForm_conjugate_graph_eq
          normal R quarterTurnSpecialLinear hgraph
  · exact
      affinelyEquivalent_realization_of_normalForm_same_code
        normal R code hcode hcanonical hpmg

/-- The selected normal form of every crystallographic group reaches its row representative. -/
theorem affinelyEquivalent_wallpaperCodeRepresentative
    (G : CrystallographicGroup 2) :
    AffinelyEquivalent G.1 (wallpaperCodeOf G).representative.1 := by
  let package := (wallpaperCodeOf G).realization
  letI : Group package.P := package.group
  letI : Fintype package.P := package.fintype
  change
    AffinelyEquivalent G.1
      (@EuclideanCocycleRealization.crystallographicGroup
        package.P package.group package.fintype
          package.realization).1
  exact
    affinelyEquivalent_realization_of_normalForm_same_code_all
      (wallpaperNormalFormOf G) package.realization
        (wallpaperCodeOf G) rfl
        (WallpaperCode.realization_canonical (wallpaperCodeOf G))

end

end Submission.Catalogue
