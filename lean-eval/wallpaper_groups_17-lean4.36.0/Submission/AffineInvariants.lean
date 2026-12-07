import Submission.RealizationAffineSet

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

/-- An arbitrary affine coordinate change transports a translation by its linear part. -/
theorem affineEquiv_conjugates_translation
    {d : ℕ} (φ : AffineGroup d) (v : E d) :
    φ * (translation v).toAffineEquiv * φ⁻¹ =
      (translation (φ.linear v)).toAffineEquiv := by
  apply AffineEquiv.ext
  intro x
  change φ (v + φ⁻¹ x) = φ.linear v + x
  rw [show v + φ⁻¹ x = v +ᵥ φ⁻¹ x by rfl]
  rw [φ.map_vadd]
  rw [AffineEquiv.inv_def, φ.apply_symm_apply]
  rw [vadd_eq_add]

/-- A translation followed by a linear isometry has the displayed linear part. -/
theorem translation_mul_linearIsometryEquiv_linear
    {d : ℕ} (v : E d) (L : E d ≃ₗᵢ[ℝ] E d) :
    (translation v * L.toAffineIsometryEquiv).linearIsometryEquiv = L := by
  let g : EuclideanIsom d :=
    translation v * L.toAffineIsometryEquiv
  change g.linearIsometryEquiv = L
  apply LinearIsometryEquiv.ext
  intro x
  calc
    g.linearIsometryEquiv x =
        g.linearIsometryEquiv (x - 0) := by rw [sub_zero]
    _ = g x - g 0 := g.map_vsub x 0
    _ = L x := by simp [g, translation]

/--
The linear part of an affine conjugator carries the intrinsic translation
lattice onto the intrinsic translation lattice of the target group.
-/
theorem affineConjugacy_translationLattice_iff
    {d : ℕ}
    {G H : Subgroup (EuclideanIsom d)}
    {φ : AffineGroup d}
    (hφ :
      {h : AffineGroup d |
        ∃ g ∈ G, h = φ * g.toAffineEquiv * φ⁻¹} =
      {h : AffineGroup d |
        ∃ g ∈ H, h = g.toAffineEquiv})
    (v : E d) :
    v ∈ translationLattice G ↔
      φ.linear v ∈ translationLattice H := by
  constructor
  · intro hv
    have hleft :
        φ * (translation v).toAffineEquiv * φ⁻¹ ∈
          {h : AffineGroup d |
            ∃ g ∈ G, h = φ * g.toAffineEquiv * φ⁻¹} :=
      ⟨translation v, hv, rfl⟩
    rw [hφ] at hleft
    rcases hleft with ⟨g, hg, hgeq⟩
    have hgAffine :
        g.toAffineEquiv =
          (translation (φ.linear v)).toAffineEquiv := by
      calc
        g.toAffineEquiv =
            φ * (translation v).toAffineEquiv * φ⁻¹ :=
          hgeq.symm
        _ = (translation (φ.linear v)).toAffineEquiv :=
          affineEquiv_conjugates_translation φ v
    have hgEq :
        g = translation (φ.linear v) :=
      AffineIsometryEquiv.toAffineEquiv_injective hgAffine
    simpa [hgEq] using hg
  · intro hv
    have hright :
        (translation (φ.linear v)).toAffineEquiv ∈
          {h : AffineGroup d |
            ∃ g ∈ H, h = g.toAffineEquiv} :=
      ⟨translation (φ.linear v), hv, rfl⟩
    rw [← hφ] at hright
    rcases hright with ⟨g, hg, hgeq⟩
    have hback :
        φ⁻¹ *
              (translation (φ.linear v)).toAffineEquiv *
            (φ⁻¹)⁻¹ =
          (translation v).toAffineEquiv := by
      have hlinear :
          φ⁻¹.linear (φ.linear v) = v := by
        change φ.linear.symm (φ.linear v) = v
        exact φ.linear.symm_apply_apply v
      calc
        φ⁻¹ *
              (translation (φ.linear v)).toAffineEquiv *
            (φ⁻¹)⁻¹ =
            (translation (φ⁻¹.linear (φ.linear v))).toAffineEquiv :=
          affineEquiv_conjugates_translation φ⁻¹ (φ.linear v)
        _ = (translation v).toAffineEquiv := by rw [hlinear]
    have hgAffine :
        g.toAffineEquiv = (translation v).toAffineEquiv := by
      calc
        g.toAffineEquiv =
            φ⁻¹ *
                (φ * g.toAffineEquiv * φ⁻¹) *
              φ := by group
        _ =
            φ⁻¹ *
                (translation (φ.linear v)).toAffineEquiv *
              φ := by rw [← hgeq]
        _ =
            φ⁻¹ *
                (translation (φ.linear v)).toAffineEquiv *
              (φ⁻¹)⁻¹ := by group
        _ = (translation v).toAffineEquiv := hback
    have hgEq : g = translation v :=
      AffineIsometryEquiv.toAffineEquiv_injective hgAffine
    simpa [hgEq] using hg

/-- Affine equivalence supplies a lattice-preserving linear coordinate map. -/
theorem AffinelyEquivalent.exists_translationLattice_coordinate
    {d : ℕ}
    {G H : Subgroup (EuclideanIsom d)}
    (h : AffinelyEquivalent G H) :
    ∃ φ : AffineGroup d,
      ∀ v : E d,
        v ∈ translationLattice G ↔
          φ.linear v ∈ translationLattice H := by
  rcases h with ⟨φ, hφ⟩
  exact ⟨φ, affineConjugacy_translationLattice_iff hφ⟩

/-- Conjugation induces a bijection between the two occurring point-group sets. -/
noncomputable def affineConjugacyLinearPartsEquiv
    {d : ℕ}
    {G H : Subgroup (EuclideanIsom d)}
    (φ : AffineGroup d)
    (hφ :
      {h : AffineGroup d |
        ∃ g ∈ G, h = φ * g.toAffineEquiv * φ⁻¹} =
      {h : AffineGroup d |
        ∃ g ∈ H, h = g.toAffineEquiv}) :
    linearParts G ≃ linearParts H where
  toFun A :=
    ⟨φ.linear * A.1 * φ.linear⁻¹, by
      rcases A.property with ⟨g, hg, hAg⟩
      have hleft :
          φ * g.toAffineEquiv * φ⁻¹ ∈
            {h : AffineGroup d |
              ∃ k ∈ G, h = φ * k.toAffineEquiv * φ⁻¹} :=
        ⟨g, hg, rfl⟩
      rw [hφ] at hleft
      rcases hleft with ⟨k, hk, hkEq⟩
      refine ⟨k, hk, ?_⟩
      have hkLinear := congrArg AffineEquiv.linear hkEq
      change
        φ.linear * g.toAffineEquiv.linear * φ.linear⁻¹ =
          k.toAffineEquiv.linear at hkLinear
      calc
        φ.linear * A.1 * φ.linear⁻¹ =
            φ.linear * linearPart g * φ.linear⁻¹ := by rw [hAg]
        _ = linearPart k := hkLinear⟩
  invFun B :=
    ⟨φ.linear⁻¹ * B.1 * φ.linear, by
      rcases B.property with ⟨k, hk, hBk⟩
      have hright :
          k.toAffineEquiv ∈
            {h : AffineGroup d |
              ∃ q ∈ H, h = q.toAffineEquiv} :=
        ⟨k, hk, rfl⟩
      rw [← hφ] at hright
      rcases hright with ⟨g, hg, hgEq⟩
      refine ⟨g, hg, ?_⟩
      have hgLinear := congrArg AffineEquiv.linear hgEq
      change
        k.toAffineEquiv.linear =
          φ.linear * g.toAffineEquiv.linear * φ.linear⁻¹ at hgLinear
      have hgLinear' :
          linearPart k =
            φ.linear * linearPart g * φ.linear⁻¹ :=
        hgLinear
      calc
        φ.linear⁻¹ * B.1 * φ.linear =
            φ.linear⁻¹ * linearPart k * φ.linear := by rw [hBk]
        _ = φ.linear⁻¹ *
              (φ.linear * linearPart g * φ.linear⁻¹) *
                φ.linear := by rw [hgLinear']
        _ = linearPart g := by group⟩
  left_inv A := by
    apply Subtype.ext
    change
      φ.linear⁻¹ *
          (φ.linear * A.1 * φ.linear⁻¹) *
        φ.linear =
      A.1
    group
  right_inv B := by
    apply Subtype.ext
    change
      φ.linear *
          (φ.linear⁻¹ * B.1 * φ.linear) *
        φ.linear⁻¹ =
      B.1
    group

/-- Whether a Euclidean subgroup contains an orientation-reversing linear part. -/
def HasOrientationReversing
    {d : ℕ} (G : Subgroup (EuclideanIsom d)) : Prop :=
  ∃ A ∈ linearParts G, LinearEquiv.det A = -1

/-- Orientation reversal is preserved by affine conjugation. -/
theorem hasOrientationReversing_iff_of_affineConjugacy
    {d : ℕ}
    {G H : Subgroup (EuclideanIsom d)}
    {φ : AffineGroup d}
    (hφ :
      {h : AffineGroup d |
        ∃ g ∈ G, h = φ * g.toAffineEquiv * φ⁻¹} =
      {h : AffineGroup d |
        ∃ g ∈ H, h = g.toAffineEquiv}) :
    HasOrientationReversing G ↔ HasOrientationReversing H := by
  let e := affineConjugacyLinearPartsEquiv φ hφ
  constructor
  · rintro ⟨A, hA, hdet⟩
    refine ⟨e ⟨A, hA⟩, (e ⟨A, hA⟩).property, ?_⟩
    change
      LinearEquiv.det
          (φ.linear * A * φ.linear⁻¹) =
        -1
    simpa [map_mul, map_inv] using hdet
  · rintro ⟨B, hB, hdet⟩
    refine ⟨e.symm ⟨B, hB⟩, (e.symm ⟨B, hB⟩).property, ?_⟩
    change
      LinearEquiv.det
          (φ.linear⁻¹ * B * φ.linear) =
        -1
    simpa [map_mul, map_inv] using hdet

theorem AffinelyEquivalent.hasOrientationReversing_iff
    {d : ℕ}
    {G H : Subgroup (EuclideanIsom d)}
    (h : AffinelyEquivalent G H) :
    HasOrientationReversing G ↔ HasOrientationReversing H := by
  rcases h with ⟨φ, hφ⟩
  exact hasOrientationReversing_iff_of_affineConjugacy hφ

/--
The translation lattice has a split reflection when it admits an integral
basis consisting of a fixed vector and a negated vector.
-/
def HasIntegralReflectionEigenbasis
    {d : ℕ} (G : Subgroup (EuclideanIsom d)) : Prop :=
  ∃ A : linearParts G, A.1 ≠ 1 ∧
    ∃ v w : E d,
      v ∈ translationLattice G ∧
      w ∈ translationLattice G ∧
      A.1 v = v ∧ A.1 w = -w ∧
      ∀ u : E d, u ∈ translationLattice G →
        ∃ m n : ℤ, u = m • v + n • w

/-- Having an integral reflection eigenbasis is preserved by affine conjugacy. -/
theorem hasIntegralReflectionEigenbasis_iff_of_affineConjugacy
    {d : ℕ}
    {G H : Subgroup (EuclideanIsom d)}
    {φ : AffineGroup d}
    (hφ :
      {h : AffineGroup d |
        ∃ g ∈ G, h = φ * g.toAffineEquiv * φ⁻¹} =
      {h : AffineGroup d |
        ∃ g ∈ H, h = g.toAffineEquiv}) :
    HasIntegralReflectionEigenbasis G ↔
      HasIntegralReflectionEigenbasis H := by
  let e := affineConjugacyLinearPartsEquiv φ hφ
  constructor
  · rintro ⟨A, hAne, v, w, hv, hw, hAv, hAw, hspan⟩
    refine
      ⟨e A, ?_, φ.linear v, φ.linear w,
        (affineConjugacy_translationLattice_iff hφ v).mp hv,
        (affineConjugacy_translationLattice_iff hφ w).mp hw,
        ?_, ?_, ?_⟩
    · intro hOne
      apply hAne
      have hval := hOne
      change φ.linear * A.1 * φ.linear⁻¹ = 1 at hval
      calc
        A.1 =
            φ.linear⁻¹ *
                (φ.linear * A.1 * φ.linear⁻¹) *
              φ.linear := by group
        _ = φ.linear⁻¹ * 1 * φ.linear := by rw [hval]
        _ = 1 := by group
    · change
        (φ.linear * A.1 * φ.linear⁻¹) (φ.linear v) =
          φ.linear v
      simp [hAv]
    · change
        (φ.linear * A.1 * φ.linear⁻¹) (φ.linear w) =
          -φ.linear w
      simp [hAw]
    · intro u hu
      have huBack :
          φ.linear.symm u ∈ translationLattice G := by
        apply
          (affineConjugacy_translationLattice_iff
            hφ (φ.linear.symm u)).mpr
        simpa using hu
      rcases hspan (φ.linear.symm u) huBack with ⟨m, n, hmn⟩
      refine ⟨m, n, ?_⟩
      calc
        u = φ.linear (φ.linear.symm u) := by simp
        _ = φ.linear (m • v + n • w) := by rw [hmn]
        _ = m • φ.linear v + n • φ.linear w := by simp
  · rintro ⟨B, hBne, v, w, hv, hw, hBv, hBw, hspan⟩
    refine
      ⟨e.symm B, ?_, φ.linear.symm v, φ.linear.symm w,
        ?_, ?_, ?_, ?_, ?_⟩
    · intro hOne
      apply hBne
      have hval := hOne
      change φ.linear⁻¹ * B.1 * φ.linear = 1 at hval
      calc
        B.1 =
            φ.linear *
                (φ.linear⁻¹ * B.1 * φ.linear) *
              φ.linear⁻¹ := by group
        _ = φ.linear * 1 * φ.linear⁻¹ := by rw [hval]
        _ = 1 := by group
    · apply
        (affineConjugacy_translationLattice_iff
          hφ (φ.linear.symm v)).mpr
      simpa using hv
    · apply
        (affineConjugacy_translationLattice_iff
          hφ (φ.linear.symm w)).mpr
      simpa using hw
    · change
        (φ.linear⁻¹ * B.1 * φ.linear) (φ.linear.symm v) =
          φ.linear.symm v
      simp [hBv]
    · change
        (φ.linear⁻¹ * B.1 * φ.linear) (φ.linear.symm w) =
          -φ.linear.symm w
      simp [hBw]
    · intro u hu
      have huForward :
          φ.linear u ∈ translationLattice H :=
        (affineConjugacy_translationLattice_iff hφ u).mp hu
      rcases hspan (φ.linear u) huForward with ⟨m, n, hmn⟩
      refine ⟨m, n, ?_⟩
      calc
        u = φ.linear.symm (φ.linear u) := by simp
        _ = φ.linear.symm (m • v + n • w) := by rw [hmn]
        _ =
            m • φ.linear.symm v +
              n • φ.linear.symm w := by simp

theorem AffinelyEquivalent.hasIntegralReflectionEigenbasis_iff
    {d : ℕ}
    {G H : Subgroup (EuclideanIsom d)}
    (h : AffinelyEquivalent G H) :
    HasIntegralReflectionEigenbasis G ↔
      HasIntegralReflectionEigenbasis H := by
  rcases h with ⟨φ, hφ⟩
  exact hasIntegralReflectionEigenbasis_iff_of_affineConjugacy hφ

/--
A point-group element has a fixed-point lift when some motion above that
linear part fixes a point of the Euclidean plane.
-/
def HasFixedPointLift
    {d : ℕ} (G : Subgroup (EuclideanIsom d))
    (A : linearParts G) : Prop :=
  ∃ g : G, linearPart g.1 = A.1 ∧ ∃ x : E d, g.1 x = x

/--
Affine conjugation preserves whether a given point-group element has a
fixed-point lift.
-/
theorem hasFixedPointLift_iff_of_affineConjugacy
    {d : ℕ}
    {G H : Subgroup (EuclideanIsom d)}
    {φ : AffineGroup d}
    (hφ :
      {h : AffineGroup d |
        ∃ g ∈ G, h = φ * g.toAffineEquiv * φ⁻¹} =
      {h : AffineGroup d |
        ∃ g ∈ H, h = g.toAffineEquiv})
    (A : linearParts G) :
    HasFixedPointLift G A ↔
      HasFixedPointLift H
        (affineConjugacyLinearPartsEquiv φ hφ A) := by
  constructor
  · rintro ⟨g, hglinear, x, hx⟩
    have hleft :
        φ * g.1.toAffineEquiv * φ⁻¹ ∈
          {h : AffineGroup d |
            ∃ q ∈ G, h = φ * q.toAffineEquiv * φ⁻¹} :=
      ⟨g.1, g.property, rfl⟩
    rw [hφ] at hleft
    rcases hleft with ⟨k, hk, hkEq⟩
    refine ⟨⟨k, hk⟩, ?_, φ x, ?_⟩
    · have hkLinear := congrArg AffineEquiv.linear hkEq
      change
        φ.linear * linearPart g.1 * φ.linear⁻¹ =
          linearPart k at hkLinear
      change
        linearPart k =
          φ.linear * A.1 * φ.linear⁻¹
      calc
        linearPart k =
            φ.linear * linearPart g.1 * φ.linear⁻¹ :=
          hkLinear.symm
        _ = φ.linear * A.1 * φ.linear⁻¹ := by rw [hglinear]
    · have hkAt :=
        congrArg (fun ψ : AffineGroup d => ψ (φ x)) hkEq
      change
        φ (g.1 (φ⁻¹ (φ x))) = k (φ x) at hkAt
      calc
        k (φ x) = φ (g.1 (φ⁻¹ (φ x))) := hkAt.symm
        _ = φ (g.1 x) := by
          rw [AffineEquiv.inv_def, φ.symm_apply_apply]
        _ = φ x := by rw [hx]
  · rintro ⟨k, hklinear, y, hy⟩
    have hright :
        k.1.toAffineEquiv ∈
          {h : AffineGroup d |
            ∃ q ∈ H, h = q.toAffineEquiv} :=
      ⟨k.1, k.property, rfl⟩
    rw [← hφ] at hright
    rcases hright with ⟨g, hg, hgEq⟩
    refine ⟨⟨g, hg⟩, ?_, φ⁻¹ y, ?_⟩
    · have hgLinear := congrArg AffineEquiv.linear hgEq
      change
        linearPart k.1 =
          φ.linear * linearPart g * φ.linear⁻¹ at hgLinear
      calc
        linearPart g =
            φ.linear⁻¹ *
                (φ.linear * linearPart g * φ.linear⁻¹) *
              φ.linear := by group
        _ = φ.linear⁻¹ * linearPart k.1 * φ.linear := by
          rw [← hgLinear]
        _ =
            φ.linear⁻¹ *
                (φ.linear * A.1 * φ.linear⁻¹) *
              φ.linear := by
          rw [hklinear]
          rfl
        _ = A.1 := by group
    · have hgAt :=
        congrArg (fun ψ : AffineGroup d => ψ y) hgEq
      change
        k.1 y = φ (g (φ⁻¹ y)) at hgAt
      have hgAt' :=
        congrArg (fun z : E d => (φ⁻¹ : AffineGroup d) z) hgAt
      have hpoint :
          φ⁻¹ (k.1 y) = g (φ⁻¹ y) := by
        calc
          φ⁻¹ (k.1 y) =
              φ⁻¹ (φ (g (φ⁻¹ y))) := hgAt'
          _ = g (φ⁻¹ y) := by
            rw [AffineEquiv.inv_def, φ.symm_apply_apply]
      simpa [hy, AffineEquiv.inv_def] using hpoint.symm

/-- Conjugation restricts to an equivalence of fixed-point-bearing linear parts. -/
noncomputable def fixedPointLiftEquiv_of_affineConjugacy
    {d : ℕ}
    {G H : Subgroup (EuclideanIsom d)}
    (φ : AffineGroup d)
    (hφ :
      {h : AffineGroup d |
        ∃ g ∈ G, h = φ * g.toAffineEquiv * φ⁻¹} =
      {h : AffineGroup d |
        ∃ g ∈ H, h = g.toAffineEquiv}) :
    {A : linearParts G // HasFixedPointLift G A} ≃
      {B : linearParts H // HasFixedPointLift H B} :=
  Equiv.subtypeEquiv
    (affineConjugacyLinearPartsEquiv φ hφ)
    (hasFixedPointLift_iff_of_affineConjugacy hφ)

/-- Number of point-group elements admitting a fixed-point lift. -/
noncomputable def fixedPointLiftCount
    {d : ℕ} (G : Subgroup (EuclideanIsom d)) : ℕ :=
  Nat.card {A : linearParts G // HasFixedPointLift G A}

/-- The fixed-point-lift count is an affine-conjugacy invariant. -/
theorem fixedPointLiftCount_eq_of_affineConjugacy
    {d : ℕ}
    {G H : Subgroup (EuclideanIsom d)}
    {φ : AffineGroup d}
    (hφ :
      {h : AffineGroup d |
        ∃ g ∈ G, h = φ * g.toAffineEquiv * φ⁻¹} =
      {h : AffineGroup d |
        ∃ g ∈ H, h = g.toAffineEquiv}) :
    fixedPointLiftCount G = fixedPointLiftCount H := by
  exact Nat.card_congr (fixedPointLiftEquiv_of_affineConjugacy φ hφ)

theorem AffinelyEquivalent.fixedPointLiftCount_eq
    {d : ℕ}
    {G H : Subgroup (EuclideanIsom d)}
    (h : AffinelyEquivalent G H) :
    fixedPointLiftCount G = fixedPointLiftCount H := by
  rcases h with ⟨φ, hφ⟩
  exact fixedPointLiftCount_eq_of_affineConjugacy hφ

namespace EuclideanCocycleRealization

variable {P : Type*} [Group P]

/-- A chosen vector lifting the translation residue of a point-group element. -/
noncomputable def residueLift
    (R : EuclideanCocycleRealization P) (A : P) :
    E 2 :=
  Classical.choose
    (QuotientAddGroup.mk'_surjective
      (standardLattice 2).toAddSubgroup (R.cocycle A))

theorem standardTorusMk_residueLift
    (R : EuclideanCocycleRealization P) (A : P) :
    standardTorusMk 2 (R.residueLift A) = R.cocycle A :=
  Classical.choose_spec
    (QuotientAddGroup.mk'_surjective
      (standardLattice 2).toAddSubgroup (R.cocycle A))

/-- A chosen Euclidean motion above each element of the realized point group. -/
noncomputable def pointGroupLift
    (R : EuclideanCocycleRealization P) (A : P) :
    EuclideanIsom 2 :=
  translation (R.coordinates.symm (R.residueLift A)) *
    (R.linear A).toAffineIsometryEquiv

theorem pointGroupLift_linear
    (R : EuclideanCocycleRealization P) (A : P) :
    (R.pointGroupLift A).linearIsometryEquiv = R.linear A := by
  exact
    translation_mul_linearIsometryEquiv_linear
      (R.coordinates.symm (R.residueLift A)) (R.linear A)

theorem pointGroupLift_apply_zero
    (R : EuclideanCocycleRealization P) (A : P) :
    R.pointGroupLift A 0 =
      R.coordinates.symm (R.residueLift A) := by
  simp [pointGroupLift, translation]

theorem pointGroupLift_mem_extensionSubgroup
    (R : EuclideanCocycleRealization P) (A : P) :
    R.pointGroupLift A ∈ R.extensionSubgroup := by
  refine ⟨A, R.pointGroupLift_linear A, ?_⟩
  change
    standardTorusMk 2
        (R.coordinates (R.pointGroupLift A 0)) =
      R.cocycle A
  rw [R.pointGroupLift_apply_zero,
    R.coordinates.apply_symm_apply,
    R.standardTorusMk_residueLift]

/-- A realized extension has no translations beyond its displayed lattice. -/
theorem translationLattice_extensionSubgroup
    (R : EuclideanCocycleRealization P) :
    translationLattice R.extensionSubgroup =
      basisLattice R.basis := by
  apply le_antisymm
  · intro v hv
    rcases hv with ⟨A, hlinear, hresidue⟩
    have htranslationLinear :
        (translation v).linearIsometryEquiv = 1 := by
      apply LinearIsometryEquiv.ext
      intro x
      calc
        (translation v).linearIsometryEquiv x =
            (translation v).linearIsometryEquiv (x - 0) := by
          rw [sub_zero]
        _ = translation v x - translation v 0 :=
          (translation v).map_vsub x 0
        _ = x := by simp [translation]
        _ = (1 : E 2 ≃ₗᵢ[ℝ] E 2) x := by simp
    have hA : A = 1 := by
      apply R.linear_injective
      calc
        R.linear A = (translation v).linearIsometryEquiv :=
          hlinear.symm
        _ = 1 := htranslationLinear
        _ = R.linear 1 := (map_one R.linear).symm
    subst A
    have hzero :
        standardTorusMk 2 (R.coordinates v) = 0 := by
      simpa [translationResidue, translation_apply,
        R.cocycle.residue_one] using hresidue
    have hstandard :
        R.coordinates v ∈ standardLattice 2 :=
      (QuotientAddGroup.eq_zero_iff (R.coordinates v)).mp hzero
    exact
      (basisChange_mem_basisLattice_iff
        R.basis (standardBasis 2) v).mpr hstandard
  · exact
      basisLattice_le_translationLattice
        R.extensionSubgroup R.basis
          R.basisTranslationGroup_le_extensionSubgroup

/-- The occurring linear parts are precisely the image of the displayed representation. -/
theorem linearParts_extensionSubgroup
    (R : EuclideanCocycleRealization P) :
    linearParts R.extensionSubgroup =
      Set.range (fun A : P => (R.linear A).toLinearEquiv) := by
  ext A
  constructor
  · rintro ⟨g, hg, rfl⟩
    rcases hg with ⟨B, hlinear, _⟩
    refine ⟨B, ?_⟩
    exact congrArg
      (fun L : E 2 ≃ₗᵢ[ℝ] E 2 => L.toLinearEquiv)
      hlinear.symm
  · rintro ⟨B, rfl⟩
    refine
      ⟨R.pointGroupLift B,
        R.pointGroupLift_mem_extensionSubgroup B, ?_⟩
    change
      (R.linear B).toLinearEquiv =
        (R.pointGroupLift B).linearIsometryEquiv.toLinearEquiv
    rw [R.pointGroupLift_linear]

/-- The occurring linear part selected by an element of the abstract point group. -/
def realizedLinearPart
    (R : EuclideanCocycleRealization P) (A : P) :
    linearParts R.extensionSubgroup :=
  ⟨(R.linear A).toLinearEquiv, by
    rw [R.linearParts_extensionSubgroup]
    exact ⟨A, rfl⟩⟩

@[simp]
theorem realizedLinearPart_val
    (R : EuclideanCocycleRealization P) (A : P) :
    (R.realizedLinearPart A).1 = (R.linear A).toLinearEquiv :=
  rfl

/-- The abstract point group is equivalent to the set of realized linear parts. -/
noncomputable def pointGroupEquivLinearParts
    (R : EuclideanCocycleRealization P) :
    P ≃ linearParts R.extensionSubgroup := by
  let f : P → linearParts R.extensionSubgroup :=
    fun A => R.realizedLinearPart A
  apply Equiv.ofBijective f
  constructor
  · intro A B hAB
    apply R.linear_injective
    apply LinearIsometryEquiv.ext
    intro x
    have hval := congrArg Subtype.val hAB
    exact DFunLike.congr_fun hval x
  · rintro ⟨A, hA⟩
    rw [R.linearParts_extensionSubgroup] at hA
    rcases hA with ⟨B, rfl⟩
    exact ⟨B, rfl⟩

@[simp]
theorem pointGroupEquivLinearParts_apply
    (R : EuclideanCocycleRealization P) (A : P) :
    R.pointGroupEquivLinearParts A = R.realizedLinearPart A :=
  rfl

/--
The torus displacement equation that detects whether the coset over a
point-group element contains a motion with a fixed point.
-/
def HasFixedPointResidue
    (R : EuclideanCocycleRealization P) (A : P) : Prop :=
  ∃ x : E 2,
    standardTorusMk 2
        (R.coordinates (x - R.linear A x)) =
      R.cocycle A

/-- A zero cocycle residue is realized by the fixed point at the origin. -/
theorem hasFixedPointResidue_of_cocycle_eq_zero
    (R : EuclideanCocycleRealization P) (A : P)
    (hzero : R.cocycle A = 0) :
    R.HasFixedPointResidue A := by
  refine ⟨0, ?_⟩
  simp [hzero]

/-- For an identity linear part, the displacement criterion is exactly zero residue. -/
theorem hasFixedPointResidue_iff_of_linear_eq_one
    (R : EuclideanCocycleRealization P) (A : P)
    (hlinear : R.linear A = 1) :
    R.HasFixedPointResidue A ↔ R.cocycle A = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    rw [hlinear] at hx
    simpa using hx.symm
  · exact R.hasFixedPointResidue_of_cocycle_eq_zero A

/--
For a realized extension, a linear part has a fixed-point lift exactly when
its cocycle residue is a displacement of the form `x - A x`.
-/
theorem hasFixedPointLift_realizedLinearPart_iff
    (R : EuclideanCocycleRealization P) (A : P) :
    HasFixedPointLift R.extensionSubgroup
        (R.realizedLinearPart A) ↔
      R.HasFixedPointResidue A := by
  constructor
  · rintro ⟨g, hglinear, x, hx⟩
    have hgLinearIsometry :
        g.1.linearIsometryEquiv = R.linear A := by
      apply LinearIsometryEquiv.ext
      intro v
      have hv := DFunLike.congr_fun hglinear v
      exact hv
    have hgFormula :
        g.1 x = g.1.linearIsometryEquiv x + g.1 0 := by
      simpa [add_comm] using g.1.map_vadd (0 : E 2) x
    have hgZero :
        g.1 0 = x - R.linear A x := by
      rw [hx, hgLinearIsometry] at hgFormula
      apply (eq_sub_iff_add_eq).2
      calc
        g.1 0 + R.linear A x =
            R.linear A x + g.1 0 := add_comm _ _
        _ = x := hgFormula.symm
    refine ⟨x, ?_⟩
    calc
      standardTorusMk 2
          (R.coordinates (x - R.linear A x)) =
          R.translationResidue g.1 := by
        rw [translationResidue, hgZero]
      _ = R.cocycle A :=
        R.translationResidue_eq_of_mem_of_linear
          g.property hgLinearIsometry
  · rintro ⟨x, hx⟩
    let g : EuclideanIsom 2 :=
      translation (x - R.linear A x) *
        (R.linear A).toAffineIsometryEquiv
    have hgLinear :
        g.linearIsometryEquiv = R.linear A := by
      exact
        translation_mul_linearIsometryEquiv_linear
          (x - R.linear A x) (R.linear A)
    have hgResidue :
        R.translationResidue g = R.cocycle A := by
      change standardTorusMk 2 (R.coordinates (g 0)) =
        R.cocycle A
      simpa [g, translation] using hx
    have hgMem : g ∈ R.extensionSubgroup :=
      ⟨A, hgLinear, hgResidue⟩
    refine ⟨⟨g, hgMem⟩, ?_, x, ?_⟩
    · change
        g.linearIsometryEquiv.toLinearEquiv =
          (R.linear A).toLinearEquiv
      rw [hgLinear]
    · change g x = x
      simp [g, translation]

/--
The abstract point group restricts to an equivalence between solutions of the
torus displacement equation and linear parts admitting fixed-point lifts.
-/
noncomputable def fixedPointResidueEquivFixedPointLifts
    (R : EuclideanCocycleRealization P) :
    {A : P // R.HasFixedPointResidue A} ≃
      {B : linearParts R.extensionSubgroup //
        HasFixedPointLift R.extensionSubgroup B} :=
  Equiv.subtypeEquiv R.pointGroupEquivLinearParts fun A => by
    rw [R.pointGroupEquivLinearParts_apply]
    exact (R.hasFixedPointLift_realizedLinearPart_iff A).symm

/-- The affine fixed-point-lift count is computed entirely by the cocycle. -/
theorem fixedPointLiftCount_extensionSubgroup
    (R : EuclideanCocycleRealization P) :
    fixedPointLiftCount R.extensionSubgroup =
      Nat.card {A : P // R.HasFixedPointResidue A} := by
  symm
  exact Nat.card_congr R.fixedPointResidueEquivFixedPointLifts

/-- A zero cocycle gives a fixed-point lift above every point-group element. -/
theorem fixedPointLiftCount_extensionSubgroup_eq_natCard_of_cocycle_eq_zero
    (R : EuclideanCocycleRealization P)
    (hzero : ∀ A : P, R.cocycle A = 0) :
    fixedPointLiftCount R.extensionSubgroup = Nat.card P := by
  let e : {A : P // R.HasFixedPointResidue A} ≃ P :=
    { toFun := fun A => A.1
      invFun := fun A =>
        ⟨A, R.hasFixedPointResidue_of_cocycle_eq_zero A (hzero A)⟩
      left_inv := fun A => Subtype.ext rfl
      right_inv := fun A => rfl }
  calc
    fixedPointLiftCount R.extensionSubgroup =
        Nat.card {A : P // R.HasFixedPointResidue A} :=
      R.fixedPointLiftCount_extensionSubgroup
    _ = Nat.card P := Nat.card_congr e

/-- Affinely equivalent realizations have abstract point groups of equal cardinality. -/
theorem pointGroup_natCard_eq_of_affinelyEquivalent
    {Q : Type*} [Group Q]
    (R : EuclideanCocycleRealization P)
    (S : EuclideanCocycleRealization Q)
    (h : AffinelyEquivalent R.extensionSubgroup S.extensionSubgroup) :
    Nat.card P = Nat.card Q := by
  rcases h with ⟨φ, hφ⟩
  exact
    Nat.card_congr
      ((R.pointGroupEquivLinearParts).trans
        ((affineConjugacyLinearPartsEquiv φ hφ).trans
          S.pointGroupEquivLinearParts.symm))

end EuclideanCocycleRealization

end

end Submission.Catalogue
