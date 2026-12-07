import Submission.NormalizedExtension

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

/-- Euclidean space modulo its standard integer lattice. -/
abbrev standardTorus (d : ℕ) :=
  E d ⧸ (standardLattice d).toAddSubgroup

/-- The quotient map from Euclidean space to the standard torus. -/
def standardTorusMk (d : ℕ) : E d →+ standardTorus d :=
  QuotientAddGroup.mk' (standardLattice d).toAddSubgroup

/-- Every member of the normalized point group preserves the standard lattice. -/
theorem normalizedPointGroup_preserves_standardLattice
    {d : ℕ} (G : CrystallographicGroup d)
    (A : (normalizedLinearPartHom G).range) (v : E d) :
    v ∈ standardLattice d ↔ A.1 v ∈ standardLattice d := by
  rcases A.property with ⟨h, hh⟩
  have hlinear : h.1.linear = A.1 := by
    simpa only [normalizedLinearPartHom_apply] using hh
  rw [← hlinear]
  exact
    normalizedAffineImage_linear_preserves_standardLattice
      G h.property v

/-- A chosen normalized affine lift of a normalized point-group element. -/
noncomputable def normalizedAffineLift {d : ℕ}
    (G : CrystallographicGroup d)
    (A : (normalizedLinearPartHom G).range) :
    normalizedAffineImage G :=
  A.property.choose

@[simp]
theorem normalizedAffineLift_linear {d : ℕ}
    (G : CrystallographicGroup d)
    (A : (normalizedLinearPartHom G).range) :
    (normalizedAffineLift G A).1.linear = A.1 := by
  unfold normalizedAffineLift
  simpa only [normalizedLinearPartHom_apply] using
    A.property.choose_spec

/--
The translation part of a normalized affine lift, modulo the standard
lattice.
-/
noncomputable def normalizedTranslationResidue
    (G : CrystallographicGroup 2)
    (A : (normalizedLinearPartHom G).range) :
    standardTorus 2 :=
  standardTorusMk 2 ((normalizedAffineLift G A).1 0)

/--
Two normalized affine lifts with the same linear part have equal translation
residues modulo the standard lattice.
-/
theorem normalizedAffineLift_residue_unique
    (G : CrystallographicGroup 2)
    (A : (normalizedLinearPartHom G).range)
    (h : normalizedAffineImage G)
    (hh : h.1.linear = A.1) :
    (standardTorusMk 2) (h.1 0) =
      normalizedTranslationResidue G A := by
  let k : normalizedAffineImage G := normalizedAffineLift G A
  have hk : k.1.linear = A.1 :=
    normalizedAffineLift_linear G A
  have hlinear : h.1.linear = k.1.linear :=
    hh.trans hk.symm
  let u : normalizedAffineImage G := h * k⁻¹
  have huKernel : u ∈ (normalizedLinearPartHom G).ker := by
    change normalizedLinearPartHom G (h * k⁻¹) = 1
    rw [map_mul, map_inv]
    change h.1.linear * k.1.linear⁻¹ = 1
    rw [hlinear]
    group
  have huTranslation : u ∈ normalizedTranslationSubgroup G := by
    rw [← normalizedLinearPartHom_ker G]
    exact huKernel
  change
    u.1 ∈ affineImageSubgroup (standardCrystallographicGroup 2) at huTranslation
  rcases huTranslation with ⟨t, ht⟩
  rcases t.property with ⟨v, hv⟩
  have huEq :
      u.1 =
        (translation (v.toAdd : E 2)).toAffineEquiv := by
    calc
      u.1 = t.1.toAffineEquiv := ht.symm
      _ = (translation (v.toAdd : E 2)).toAffineEquiv := by
        rw [← hv]
        rfl
  have huZero : u.1 0 = (v.toAdd : E 2) := by
    have hzero :=
      congrArg (fun a : AffineGroup 2 => a (0 : E 2)) huEq
    simpa using hzero
  let x : E 2 := k.1⁻¹ (0 : E 2)
  have hkx : k.1.linear x + k.1 0 = 0 := by
    calc
      k.1.linear x + k.1 0 = k.1 x := by
        symm
        simpa [x] using k.1.map_vadd (0 : E 2) x
      _ = 0 := k.1.apply_symm_apply 0
  have hklinearx : k.1.linear x = -k.1 0 :=
    eq_neg_of_add_eq_zero_left hkx
  have huDifference :
      u.1 0 = h.1 0 - k.1 0 := by
    calc
      u.1 0 = h.1 x := by rfl
      _ = h.1.linear x + h.1 0 := by
        simpa [x] using h.1.map_vadd (0 : E 2) x
      _ = k.1.linear x + h.1 0 := by rw [hlinear]
      _ = -k.1 0 + h.1 0 := by rw [hklinearx]
      _ = h.1 0 - k.1 0 := by abel
  have hdiff :
      h.1 0 - k.1 0 ∈ standardLattice 2 := by
    rw [← huDifference, huZero]
    exact v.toAdd.property
  change
    (↑(h.1 0) : standardTorus 2) =
      ↑((normalizedAffineLift G A).1 0)
  rw [QuotientAddGroup.eq_iff_sub_mem]
  simpa [k] using hdiff

/-- The residue of the identity point-group element is zero. -/
theorem normalizedTranslationResidue_one
    (G : CrystallographicGroup 2) :
    normalizedTranslationResidue G 1 = 0 := by
  have h :=
    normalizedAffineLift_residue_unique G
      (1 : (normalizedLinearPartHom G).range)
      (1 : normalizedAffineImage G) (by rfl)
  simpa using h.symm

/-- The action of a normalized point-group element on the standard torus. -/
def normalizedPointGroupTorusMap
    (G : CrystallographicGroup 2)
    (A : (normalizedLinearPartHom G).range) :
    standardTorus 2 →+ standardTorus 2 :=
  QuotientAddGroup.map
    (standardLattice 2).toAddSubgroup
    (standardLattice 2).toAddSubgroup
    A.1.toLinearMap.toAddMonoidHom
    (by
      intro v hv
      exact
        (normalizedPointGroup_preserves_standardLattice
          G A v).mp hv)

@[simp]
theorem normalizedPointGroupTorusMap_mk
    (G : CrystallographicGroup 2)
    (A : (normalizedLinearPartHom G).range) (v : E 2) :
    normalizedPointGroupTorusMap G A (standardTorusMk 2 v) =
      standardTorusMk 2 (A.1 v) :=
  rfl

/--
Translation residues satisfy the affine multiplication law.  This is the
concrete cocycle identity before bundling the induced point-group action on
the standard torus.
-/
theorem normalizedTranslationResidue_mul
    (G : CrystallographicGroup 2)
    (A B : (normalizedLinearPartHom G).range) :
    normalizedTranslationResidue G (A * B) =
      normalizedTranslationResidue G A +
        standardTorusMk 2
          (A.1 ((normalizedAffineLift G B).1 0)) := by
  let a : normalizedAffineImage G := normalizedAffineLift G A
  let b : normalizedAffineImage G := normalizedAffineLift G B
  let h : normalizedAffineImage G := a * b
  have ha : a.1.linear = A.1 := normalizedAffineLift_linear G A
  have hb : b.1.linear = B.1 := normalizedAffineLift_linear G B
  have hh : h.1.linear = (A * B).1 := by
    change a.1.linear * b.1.linear = A.1 * B.1
    rw [ha, hb]
  have hresidue :=
    normalizedAffineLift_residue_unique G (A * B) h hh
  have hzero :
      h.1 0 = A.1 (b.1 0) + a.1 0 := by
    change a.1 (b.1 0) = A.1 (b.1 0) + a.1 0
    simpa [ha] using a.1.map_vadd (0 : E 2) (b.1 0)
  rw [hzero] at hresidue
  simpa [a, b, normalizedTranslationResidue, add_comm] using
    hresidue.symm

/-- The translation residue is a one-cocycle for the point-group action. -/
theorem normalizedTranslationResidue_cocycle
    (G : CrystallographicGroup 2)
    (A B : (normalizedLinearPartHom G).range) :
    normalizedTranslationResidue G (A * B) =
      normalizedTranslationResidue G A +
        normalizedPointGroupTorusMap G A
          (normalizedTranslationResidue G B) := by
  simpa [normalizedTranslationResidue] using
    normalizedTranslationResidue_mul G A B

/-- Iterating the cocycle identity gives the residue of a point-group power. -/
theorem normalizedTranslationResidue_pow
    (G : CrystallographicGroup 2)
    (A : (normalizedLinearPartHom G).range) (n : ℕ) :
    normalizedTranslationResidue G (A ^ n) =
      ∑ i ∈ Finset.range n,
        normalizedPointGroupTorusMap G (A ^ i)
          (normalizedTranslationResidue G A) := by
  induction n with
  | zero =>
      simp [normalizedTranslationResidue_one]
  | succ n ih =>
      rw [pow_succ, normalizedTranslationResidue_cocycle, ih,
        Finset.sum_range_succ]

/--
If a point-group element has order dividing `n`, its orbit sum of translation
residues vanishes.
-/
theorem normalizedTranslationResidue_orbitSum_eq_zero_of_pow_eq_one
    (G : CrystallographicGroup 2)
    (A : (normalizedLinearPartHom G).range) (n : ℕ)
    (hpow : A ^ n = 1) :
    (∑ i ∈ Finset.range n,
        normalizedPointGroupTorusMap G (A ^ i)
          (normalizedTranslationResidue G A)) = 0 := by
  rw [← normalizedTranslationResidue_pow, hpow,
    normalizedTranslationResidue_one]

private theorem affineEquiv_eq_translation_mul_of_linear_eq
    (h k : AffineGroup 2) (hlinear : h.linear = k.linear) :
    h =
      (translation (h 0 - k 0)).toAffineEquiv * k := by
  apply AffineEquiv.ext
  intro x
  change h x = (h 0 - k 0) + k x
  have hhx : h x = h.linear x + h 0 := by
    simpa using h.map_vadd (0 : E 2) x
  have hkx : k x = k.linear x + k 0 := by
    simpa using k.map_vadd (0 : E 2) x
  rw [hhx, hkx, hlinear]
  abel

/--
The normalized point group together with its translation residue completely
describes membership in the normalized affine image.
-/
theorem mem_normalizedAffineImage_iff_point_residue
    (G : CrystallographicGroup 2) (h : AffineGroup 2) :
    h ∈ normalizedAffineImage G ↔
      ∃ A : (normalizedLinearPartHom G).range,
        h.linear = A.1 ∧
          standardTorusMk 2 (h 0) =
            normalizedTranslationResidue G A := by
  constructor
  · intro hh
    let hG : normalizedAffineImage G := ⟨h, hh⟩
    let A : (normalizedLinearPartHom G).range :=
      ⟨h.linear, ⟨hG, rfl⟩⟩
    refine ⟨A, rfl, ?_⟩
    exact normalizedAffineLift_residue_unique G A hG rfl
  · rintro ⟨A, hlinear, hresidue⟩
    let k : normalizedAffineImage G := normalizedAffineLift G A
    have hklinear : k.1.linear = A.1 :=
      normalizedAffineLift_linear G A
    have hlinear' : h.linear = k.1.linear :=
      hlinear.trans hklinear.symm
    have hdiff :
        h 0 - k.1 0 ∈ standardLattice 2 := by
      change
        (↑(h 0) : standardTorus 2) =
          ↑(k.1 0) at hresidue
      rw [QuotientAddGroup.eq_iff_sub_mem] at hresidue
      exact hresidue
    let v : standardLattice 2 := ⟨h 0 - k.1 0, hdiff⟩
    have htStandard :
        (translation (v : E 2)).toAffineEquiv ∈
          affineImageSubgroup (standardCrystallographicGroup 2) := by
      refine ⟨⟨translation (v : E 2), ?_⟩, rfl⟩
      exact ⟨Multiplicative.ofAdd v, rfl⟩
    have ht :
        (translation (v : E 2)).toAffineEquiv ∈
          normalizedAffineImage G :=
      standardAffineTranslations_le_normalizedAffineImage G htStandard
    rw [affineEquiv_eq_translation_mul_of_linear_eq h k.1 hlinear']
    exact (normalizedAffineImage G).mul_mem ht k.property

/--
Two normalized affine images coincide when their point groups and residue
functions coincide on the same linear transformations.
-/
theorem normalizedAffineImage_eq_of_point_residue_eq
    (G H : CrystallographicGroup 2)
    (hpoint :
      ∀ A : E 2 ≃ₗ[ℝ] E 2,
        A ∈ (normalizedLinearPartHom G).range ↔
          A ∈ (normalizedLinearPartHom H).range)
    (hresidue :
      ∀ (A : E 2 ≃ₗ[ℝ] E 2)
        (hG : A ∈ (normalizedLinearPartHom G).range)
        (hH : A ∈ (normalizedLinearPartHom H).range),
        normalizedTranslationResidue G ⟨A, hG⟩ =
          normalizedTranslationResidue H ⟨A, hH⟩) :
    normalizedAffineImage G = normalizedAffineImage H := by
  ext h
  rw [mem_normalizedAffineImage_iff_point_residue,
    mem_normalizedAffineImage_iff_point_residue]
  constructor
  · rintro ⟨A, hlinear, htranslation⟩
    have hAH :
        A.1 ∈ (normalizedLinearPartHom H).range :=
      (hpoint A.1).mp A.property
    refine ⟨⟨A.1, hAH⟩, hlinear, ?_⟩
    calc
      standardTorusMk 2 (h 0) =
          normalizedTranslationResidue G A := htranslation
      _ = normalizedTranslationResidue H ⟨A.1, hAH⟩ := by
        simpa using hresidue A.1 A.property hAH
  · rintro ⟨A, hlinear, htranslation⟩
    have hAG :
        A.1 ∈ (normalizedLinearPartHom G).range :=
      (hpoint A.1).mpr A.property
    refine ⟨⟨A.1, hAG⟩, hlinear, ?_⟩
    calc
      standardTorusMk 2 (h 0) =
          normalizedTranslationResidue H A := htranslation
      _ = normalizedTranslationResidue G ⟨A.1, hAG⟩ := by
        symm
        simpa using hresidue A.1 hAG A.property

/-- Matching normalized point/residue data implies affine equivalence. -/
theorem affinelyEquivalent_of_point_residue_eq
    (G H : CrystallographicGroup 2)
    (hpoint :
      ∀ A : E 2 ≃ₗ[ℝ] E 2,
        A ∈ (normalizedLinearPartHom G).range ↔
          A ∈ (normalizedLinearPartHom H).range)
    (hresidue :
      ∀ (A : E 2 ≃ₗ[ℝ] E 2)
        (hG : A ∈ (normalizedLinearPartHom G).range)
        (hH : A ∈ (normalizedLinearPartHom H).range),
        normalizedTranslationResidue G ⟨A, hG⟩ =
          normalizedTranslationResidue H ⟨A, hH⟩) :
    AffinelyEquivalent G.1 H.1 :=
  affinelyEquivalent_of_normalizedAffineImage_eq
    (normalizedAffineImage_eq_of_point_residue_eq
      G H hpoint hresidue)

/-- Conjugating by a translation leaves the linear part unchanged. -/
theorem translation_conjugate_linear
    (c : E 2) (h : AffineGroup 2) :
    ((translation c).toAffineEquiv * h *
        (translation c).toAffineEquiv⁻¹).linear =
      h.linear := by
  change 1 * h.linear * 1⁻¹ = h.linear
  group

/--
Conjugating an affine map by translation by `c` changes its translation part
by the coboundary `c - A c`.
-/
theorem translation_conjugate_apply_zero
    (c : E 2) (h : AffineGroup 2) :
    ((translation c).toAffineEquiv * h *
        (translation c).toAffineEquiv⁻¹) 0 =
      h 0 + c - h.linear c := by
  have hinv :
      (translation c).toAffineEquiv⁻¹ =
        (translation (-c)).toAffineEquiv := by
    change
      (AffineEquiv.constVAdd ℝ (E 2) c).symm =
        AffineEquiv.constVAdd ℝ (E 2) (-c)
    exact AffineEquiv.constVAdd_symm ℝ (E 2) c
  rw [hinv]
  have hnegzero :
      (translation (-c)).toAffineEquiv (0 : E 2) = -c := by
    simp [translation]
  have hcapply :
      (translation c).toAffineEquiv (h (-c)) = c + h (-c) := by
    exact translation_apply c (h (-c))
  simp only [AffineEquiv.coe_mul, Function.comp_apply]
  rw [hnegzero, hcapply]
  have hmap :
      h (-c) = h.linear (-c) + h 0 := by
    simpa using h.map_vadd (0 : E 2) (-c)
  rw [hmap, map_neg]
  abel

/-- The same translation-conjugacy formula after passing to the torus. -/
theorem standardTorusMk_translation_conjugate_apply_zero
    (c : E 2) (h : AffineGroup 2) :
    standardTorusMk 2
        (((translation c).toAffineEquiv * h *
          (translation c).toAffineEquiv⁻¹) 0) =
      standardTorusMk 2 (h 0) +
        standardTorusMk 2 (c - h.linear c) := by
  rw [translation_conjugate_apply_zero]
  simp [sub_eq_add_neg, add_assoc]

end

end Submission.Catalogue
