import Submission.CrystallographicRestriction
import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

open scoped EuclideanSpace RealInnerProductSpace

local instance : Fact (Module.finrank ℝ (E 2) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The linear-isometry part of a Euclidean motion, as a group homomorphism. -/
def isometricLinearPartHom {d : ℕ} (G : CrystallographicGroup d) :
    G.1 →* (E d ≃ₗᵢ[ℝ] E d) where
  toFun g := g.1.linearIsometryEquiv
  map_one' := by
    apply LinearIsometryEquiv.toLinearEquiv_injective
    rfl
  map_mul' _ _ := by
    apply LinearIsometryEquiv.toLinearEquiv_injective
    rfl

@[simp]
theorem isometricLinearPartHom_apply {d : ℕ}
    (G : CrystallographicGroup d) (g : G.1) :
    isometricLinearPartHom G g = g.1.linearIsometryEquiv :=
  rfl

/-- The point group is finite when its elements retain their isometry structure. -/
theorem isometricLinearPart_range_finite {d : ℕ}
    (G : CrystallographicGroup d) :
    ((isometricLinearPartHom G).range :
      Set (E d ≃ₗᵢ[ℝ] E d)).Finite := by
  rw [← Set.finite_coe_iff]
  letI : Finite (linearParts G.1) :=
    Set.finite_coe_iff.mpr (linearParts_finite G)
  let F : (isometricLinearPartHom G).range → linearParts G.1 :=
    fun A => ⟨A.1.toLinearEquiv, by
      rcases A.property with ⟨g, hg⟩
      refine ⟨g.1, g.property, ?_⟩
      have hlinear :=
        congrArg LinearIsometryEquiv.toLinearEquiv hg
      exact
        hlinear.symm.trans
          (AffineIsometryEquiv.linear_eq_linear_isometry g.1).symm⟩
  exact
    Finite.of_injective F fun A B hAB => by
      apply Subtype.ext
      apply LinearIsometryEquiv.toLinearEquiv_injective
      simpa [F] using congrArg Subtype.val hAB

/-- Determinant of a planar linear isometry, valued in the units of `ℝ`. -/
def planarLinearIsometryDet :
    (E 2 ≃ₗᵢ[ℝ] E 2) →* ℝˣ where
  toFun f := LinearEquiv.det f.toLinearEquiv
  map_one' := by
    change LinearEquiv.det (1 : E 2 ≃ₗ[ℝ] E 2) = 1
    exact map_one LinearEquiv.det
  map_mul' f g := by
    change
      LinearEquiv.det (f.toLinearEquiv * g.toLinearEquiv) =
        LinearEquiv.det f.toLinearEquiv *
          LinearEquiv.det g.toLinearEquiv
    exact map_mul LinearEquiv.det f.toLinearEquiv g.toLinearEquiv

@[simp]
theorem planarLinearIsometryDet_apply
    (f : E 2 ≃ₗᵢ[ℝ] E 2) :
    planarLinearIsometryDet f = LinearEquiv.det f.toLinearEquiv :=
  rfl

/-- The orientation-preserving part of the point group. -/
def orientationPreservingPointGroup (G : CrystallographicGroup 2) :
    Subgroup (E 2 ≃ₗᵢ[ℝ] E 2) :=
  (isometricLinearPartHom G).range ⊓ planarLinearIsometryDet.ker

/-- The orientation-preserving point group is finite. -/
theorem orientationPreservingPointGroup_finite
    (G : CrystallographicGroup 2) :
    (orientationPreservingPointGroup G :
      Set (E 2 ≃ₗᵢ[ℝ] E 2)).Finite :=
  (isometricLinearPart_range_finite G).subset fun _ h => h.1

/--
A finite subgroup of planar rotations is cyclic.  The proof sends a rotation
to the unit complex number recording its oriented angle on one fixed nonzero
vector.
-/
theorem finite_planar_rotation_subgroup_isCyclic
    (P : Subgroup (E 2 ≃ₗᵢ[ℝ] E 2))
    (hfinite : (P : Set (E 2 ≃ₗᵢ[ℝ] E 2)).Finite)
    (hdet :
      ∀ f : P,
        LinearMap.det
            (f.1.toLinearEquiv : E 2 →ₗ[ℝ] E 2) = 1) :
    IsCyclic P := by
  letI : Finite P := Set.finite_coe_iff.mpr hfinite
  let o : Orientation ℝ (E 2) (Fin 2) :=
    (standardBasis 2).orientation
  let x : E 2 := standardBasis 2 0
  have hx : x ≠ 0 := (standardBasis 2).ne_zero 0
  have hpositive (f : P) :
      0 <
        LinearMap.det
          (f.1.toLinearEquiv : E 2 →ₗ[ℝ] E 2) := by
    rw [hdet f]
    norm_num
  let χ : P →* ℂ :=
    { toFun := fun f =>
        (((Orientation.oangle o x (f.1 x)).toCircle : Circle) : ℂ)
      map_one' := by
        change
          (((Orientation.oangle o x x).toCircle : Circle) : ℂ) = 1
        simp
      map_mul' := by
        intro a b
        obtain ⟨θ, ha⟩ :=
          Orientation.exists_linearIsometryEquiv_eq_of_det_pos
            o (hpositive a)
        obtain ⟨ψ, hb⟩ :=
          Orientation.exists_linearIsometryEquiv_eq_of_det_pos
            o (hpositive b)
        change
          (((Orientation.oangle o x ((a.1 * b.1) x)).toCircle :
              Circle) : ℂ) =
            (((Orientation.oangle o x (a.1 x)).toCircle : Circle) : ℂ) *
              (((Orientation.oangle o x (b.1 x)).toCircle : Circle) : ℂ)
        rw [ha, hb]
        simp [hx] }
  have hχ : Function.Injective χ := by
    intro a b hab
    obtain ⟨θ, ha⟩ :=
      Orientation.exists_linearIsometryEquiv_eq_of_det_pos
        o (hpositive a)
    obtain ⟨ψ, hb⟩ :=
      Orientation.exists_linearIsometryEquiv_eq_of_det_pos
        o (hpositive b)
    change
      (((Orientation.oangle o x (a.1 x)).toCircle : Circle) : ℂ) =
        (((Orientation.oangle o x (b.1 x)).toCircle : Circle) : ℂ) at hab
    rw [ha, hb] at hab
    simp only [Orientation.oangle_rotation_self_right o hx] at hab
    have hcircle : θ.toCircle = ψ.toCircle :=
      Subtype.ext hab
    have hangle : θ = ψ := by
      simpa only [Real.Angle.arg_toCircle] using
        congrArg
          (fun z : Circle => (Complex.arg (z : ℂ) : Real.Angle))
          hcircle
    apply Subtype.ext
    calc
      a.1 = Orientation.rotation o θ := ha
      _ = Orientation.rotation o ψ :=
        congrArg (Orientation.rotation o) hangle
      _ = b.1 := hb.symm
  exact isCyclic_of_injective_ringHom χ hχ

/-- The orientation-preserving point group of a planar crystal is cyclic. -/
theorem orientationPreservingPointGroup_isCyclic
    (G : CrystallographicGroup 2) :
    IsCyclic (orientationPreservingPointGroup G) := by
  apply
    finite_planar_rotation_subgroup_isCyclic
      (orientationPreservingPointGroup G)
      (orientationPreservingPointGroup_finite G)
  intro f
  have hf :
      planarLinearIsometryDet f.1 = 1 :=
    f.property.2
  have hfval := congrArg ((↑) : ℝˣ → ℝ) hf
  simpa only [planarLinearIsometryDet_apply, LinearEquiv.coe_det,
    Units.val_one] using hfval

private theorem linearIsometryEquiv_pow_eq_one_of_toLinearEquiv_pow_eq_one
    (f : E 2 ≃ₗᵢ[ℝ] E 2) (n : ℕ)
    (h : f.toLinearEquiv ^ n = 1) :
    f ^ n = 1 := by
  have hpow :
      ∀ m : ℕ, (f ^ m).toLinearEquiv = f.toLinearEquiv ^ m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [pow_succ, pow_succ]
        change
          (f ^ m).toLinearEquiv * f.toLinearEquiv =
            f.toLinearEquiv ^ m * f.toLinearEquiv
        rw [ih]
  apply LinearIsometryEquiv.toLinearEquiv_injective
  calc
    (f ^ n).toLinearEquiv = f.toLinearEquiv ^ n := hpow n
    _ = 1 := h
    _ = (1 : E 2 ≃ₗᵢ[ℝ] E 2).toLinearEquiv := rfl

/--
The crystallographic power restriction is unchanged when transported from
normalized lattice coordinates back to the original isometric point group.
-/
theorem isometricPointGroup_crystallographicRestriction
    (G : CrystallographicGroup 2)
    (A : (isometricLinearPartHom G).range) :
    A.1 ^ 2 = 1 ∨
      A.1 ^ 3 = 1 ∨
        A.1 ^ 4 = 1 ∨
          A.1 ^ 6 = 1 := by
  rcases A.property with ⟨g, hg⟩
  have hA :
      A.1 = g.1.linearIsometryEquiv := by
    simpa only [isometricLinearPartHom_apply] using hg.symm
  rw [hA]
  let a : AffineGroup 2 :=
    normalizingAffine G * g.1.toAffineEquiv *
      (normalizingAffine G)⁻¹
  have ha : a ∈ normalizedAffineImage G :=
    (mem_normalizedAffineImage_iff G a).mpr ⟨g, rfl⟩
  let h : normalizedAffineImage G := ⟨a, ha⟩
  let e : E 2 ≃ₗ[ℝ] E 2 := normalizingLinear G
  let f : E 2 ≃ₗᵢ[ℝ] E 2 := g.1.linearIsometryEquiv
  have hlinear :
      h.1.linear = e * f.toLinearEquiv * e⁻¹ := by
    rfl
  have transfer (n : ℕ) (hn : h.1.linear ^ n = 1) :
      f.toLinearEquiv ^ n = 1 := by
    rw [hlinear] at hn
    apply (MulAut.conj e).injective
    rw [map_pow, map_one]
    exact hn
  rcases normalizedAffineElement_crystallographicRestriction G h with
    h₂ | h₃ | h₄ | h₆
  · left
    exact
      linearIsometryEquiv_pow_eq_one_of_toLinearEquiv_pow_eq_one
        f 2 (transfer 2 h₂)
  · right
    left
    exact
      linearIsometryEquiv_pow_eq_one_of_toLinearEquiv_pow_eq_one
        f 3 (transfer 3 h₃)
  · right
    right
    left
    exact
      linearIsometryEquiv_pow_eq_one_of_toLinearEquiv_pow_eq_one
        f 4 (transfer 4 h₄)
  · right
    right
    right
    exact
      linearIsometryEquiv_pow_eq_one_of_toLinearEquiv_pow_eq_one
        f 6 (transfer 6 h₆)

private theorem eq_one_or_two_or_three_or_four_or_six_of_dvd
    {n : ℕ} (hn : 0 < n)
    (hdiv : n ∣ 2 ∨ n ∣ 3 ∨ n ∣ 4 ∨ n ∣ 6) :
    n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 := by
  rcases hdiv with hdiv | hdiv | hdiv | hdiv
  · have hnle : n ≤ 2 := Nat.le_of_dvd (by norm_num) hdiv
    omega
  · have hnle : n ≤ 3 := Nat.le_of_dvd (by norm_num) hdiv
    omega
  · have hnle : n ≤ 4 := Nat.le_of_dvd (by norm_num) hdiv
    omega
  · have hnle : n ≤ 6 := Nat.le_of_dvd (by norm_num) hdiv
    by_cases hn5 : n = 5
    · subst n
      norm_num at hdiv
    · omega

/--
The rotation subgroup of a planar crystallographic point group has one of the
five crystallographic cardinalities.
-/
theorem orientationPreservingPointGroup_card_cases
    (G : CrystallographicGroup 2) :
    Nat.card (orientationPreservingPointGroup G) = 1 ∨
      Nat.card (orientationPreservingPointGroup G) = 2 ∨
        Nat.card (orientationPreservingPointGroup G) = 3 ∨
          Nat.card (orientationPreservingPointGroup G) = 4 ∨
            Nat.card (orientationPreservingPointGroup G) = 6 := by
  let P := orientationPreservingPointGroup G
  letI : Finite P :=
    Set.finite_coe_iff.mpr (orientationPreservingPointGroup_finite G)
  letI : IsCyclic P :=
    orientationPreservingPointGroup_isCyclic G
  obtain ⟨r, hr⟩ := IsCyclic.exists_generator (α := P)
  have horder : orderOf r = Nat.card P :=
    orderOf_eq_card_of_forall_mem_zpowers hr
  let A : (isometricLinearPartHom G).range :=
    ⟨r.1, r.property.1⟩
  have liftPower (n : ℕ) (hn : A.1 ^ n = 1) :
      r ^ n = 1 := by
    apply Subtype.ext
    exact hn
  have hpositive : 0 < Nat.card P :=
    Nat.card_pos
  apply
    eq_one_or_two_or_three_or_four_or_six_of_dvd hpositive
  rcases isometricPointGroup_crystallographicRestriction G A with
    h₂ | h₃ | h₄ | h₆
  · left
    rw [← horder]
    exact orderOf_dvd_iff_pow_eq_one.mpr (liftPower 2 h₂)
  · right
    left
    rw [← horder]
    exact orderOf_dvd_iff_pow_eq_one.mpr (liftPower 3 h₃)
  · right
    right
    left
    rw [← horder]
    exact orderOf_dvd_iff_pow_eq_one.mpr (liftPower 4 h₄)
  · right
    right
    right
    rw [← horder]
    exact orderOf_dvd_iff_pow_eq_one.mpr (liftPower 6 h₆)

/-- Determinant on the finite isometric point group. -/
def pointGroupDetHom (G : CrystallographicGroup 2) :
    (isometricLinearPartHom G).range →* ℝˣ :=
  planarLinearIsometryDet.comp (isometricLinearPartHom G).range.subtype

@[simp]
theorem pointGroupDetHom_apply
    (G : CrystallographicGroup 2)
    (A : (isometricLinearPartHom G).range) :
    pointGroupDetHom G A =
      LinearEquiv.det A.1.toLinearEquiv :=
  rfl

/--
The determinant kernel inside the point group is the same group as the
ambiently defined orientation-preserving point group.
-/
def pointGroupDetKernelEquivOrientationPreserving
    (G : CrystallographicGroup 2) :
    (pointGroupDetHom G).ker ≃*
      orientationPreservingPointGroup G where
  toFun f := ⟨f.1.1, f.1.property, f.property⟩
  invFun f := ⟨⟨f.1, f.property.1⟩, f.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The determinant image of a planar point group has cardinality one or two. -/
theorem pointGroupDetHom_range_card_cases
    (G : CrystallographicGroup 2) :
    Nat.card (pointGroupDetHom G).range = 1 ∨
      Nat.card (pointGroupDetHom G).range = 2 := by
  let D := pointGroupDetHom G
  have hsign (u : D.range) : u.1 = 1 ∨ u.1 = -1 := by
    rcases u.property with ⟨A, hAu⟩
    rcases planarLinearIsometry_det_eq_one_or_neg_one A.1 with h | h
    · left
      rw [← hAu]
      apply Units.ext
      simpa only [D, pointGroupDetHom_apply,
        LinearEquiv.coe_det, Units.val_one] using h
    · right
      rw [← hAu]
      apply Units.ext
      simpa only [D, pointGroupDetHom_apply,
        LinearEquiv.coe_det, Units.val_neg, Units.val_one] using h
  let oneD : D.range := ⟨1, ⟨1, map_one D⟩⟩
  by_cases hreflection : ∃ u : D.range, u.1 = -1
  · rcases hreflection with ⟨s, hs⟩
    right
    apply Nat.card_eq_two_iff.mpr
    refine ⟨oneD, s, ?_, ?_⟩
    · intro h
      have hval := congrArg Subtype.val h
      change (1 : ℝˣ) = s.1 at hval
      rw [hs] at hval
      norm_num at hval
    · ext u
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_univ, iff_true]
      rcases hsign u with hu | hu
      · left
        apply Subtype.ext
        exact hu
      · right
        apply Subtype.ext
        exact hu.trans hs.symm
  · left
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨oneD, ?_⟩
    intro u
    apply Subtype.ext
    rcases hsign u with hu | hu
    · exact hu
    · exact False.elim (hreflection ⟨u, hu⟩)

/--
The cardinality of the full point group is the cardinality of its rotation
subgroup times the size of its determinant image.
-/
theorem isometricPointGroup_card_eq_rotation_mul_det
    (G : CrystallographicGroup 2) :
    Nat.card (isometricLinearPartHom G).range =
      Nat.card (orientationPreservingPointGroup G) *
        Nat.card (pointGroupDetHom G).range := by
  let D := pointGroupDetHom G
  calc
    Nat.card (isometricLinearPartHom G).range =
        Nat.card D.ker * D.ker.index :=
      D.ker.card_mul_index.symm
    _ = Nat.card D.ker * Nat.card D.range := by
      rw [Subgroup.index_ker]
    _ = Nat.card (orientationPreservingPointGroup G) *
        Nat.card D.range := by
      rw [Nat.card_congr
        (pointGroupDetKernelEquivOrientationPreserving G).toEquiv]

/--
Consequently a planar crystallographic point group has one of the seven
possible cyclic-or-dihedral cardinalities.
-/
theorem isometricPointGroup_card_cases
    (G : CrystallographicGroup 2) :
    Nat.card (isometricLinearPartHom G).range = 1 ∨
      Nat.card (isometricLinearPartHom G).range = 2 ∨
        Nat.card (isometricLinearPartHom G).range = 3 ∨
          Nat.card (isometricLinearPartHom G).range = 4 ∨
            Nat.card (isometricLinearPartHom G).range = 6 ∨
              Nat.card (isometricLinearPartHom G).range = 8 ∨
                Nat.card (isometricLinearPartHom G).range = 12 := by
  have card_from (r d n : ℕ)
      (hr :
        Nat.card (orientationPreservingPointGroup G) = r)
      (hd : Nat.card (pointGroupDetHom G).range = d)
      (hprod : r * d = n) :
      Nat.card (isometricLinearPartHom G).range = n := by
    calc
      Nat.card (isometricLinearPartHom G).range =
          Nat.card (orientationPreservingPointGroup G) *
            Nat.card (pointGroupDetHom G).range :=
        isometricPointGroup_card_eq_rotation_mul_det G
      _ = r * d := by rw [hr, hd]
      _ = n := hprod
  rcases orientationPreservingPointGroup_card_cases G with
    h₁ | h₂ | h₃ | h₄ | h₆
  · rcases pointGroupDetHom_range_card_cases G with hdet | hdet
    · left
      exact card_from 1 1 1 h₁ hdet (by norm_num)
    · right
      left
      exact card_from 1 2 2 h₁ hdet (by norm_num)
  · rcases pointGroupDetHom_range_card_cases G with hdet | hdet
    · right
      left
      exact card_from 2 1 2 h₂ hdet (by norm_num)
    · right
      right
      right
      left
      exact card_from 2 2 4 h₂ hdet (by norm_num)
  · rcases pointGroupDetHom_range_card_cases G with hdet | hdet
    · right
      right
      left
      exact card_from 3 1 3 h₃ hdet (by norm_num)
    · right
      right
      right
      right
      left
      exact card_from 3 2 6 h₃ hdet (by norm_num)
  · rcases pointGroupDetHom_range_card_cases G with hdet | hdet
    · right
      right
      right
      left
      exact card_from 4 1 4 h₄ hdet (by norm_num)
    · right
      right
      right
      right
      right
      left
      exact card_from 4 2 8 h₄ hdet (by norm_num)
  · rcases pointGroupDetHom_range_card_cases G with hdet | hdet
    · right
      right
      right
      right
      left
      exact card_from 6 1 6 h₆ hdet (by norm_num)
    · right
      right
      right
      right
      right
      right
      exact card_from 6 2 12 h₆ hdet (by norm_num)

/--
Conjugation by an orientation-reversing planar isometry inverts every
orientation-preserving planar isometry.
-/
theorem planarLinearIsometry_conj_eq_inv_of_det_signs
    (s r : E 2 ≃ₗᵢ[ℝ] E 2)
    (hs :
      LinearMap.det
          (s.toLinearEquiv : E 2 →ₗ[ℝ] E 2) = -1)
    (hr :
      LinearMap.det
          (r.toLinearEquiv : E 2 →ₗ[ℝ] E 2) = 1) :
    s * r * s⁻¹ = r⁻¹ := by
  let o : Orientation ℝ (E 2) (Fin 2) :=
    (standardBasis 2).orientation
  obtain ⟨θ, hθ⟩ :=
    Orientation.exists_linearIsometryEquiv_eq_of_det_pos
      o (by rw [hr]; norm_num)
  have hmap :
      Orientation.map (Fin 2) s.toLinearEquiv o = -o := by
    apply
      (o.map_eq_neg_iff_det_neg s.toLinearEquiv
        (by
          simp only [Fintype.card_fin,
            finrank_euclideanSpace_fin])).mpr
    rw [hs]
    norm_num
  apply LinearIsometryEquiv.ext
  intro x
  rw [hθ]
  change
    s (Orientation.rotation o θ (s.symm x)) =
      (Orientation.rotation o θ).symm x
  rw [← Orientation.rotation_map o θ s x, hmap,
    Orientation.rotation_neg_orientation_eq_neg o,
    Orientation.rotation_symm o]

/-- An orientation-reversing point-group element has square one. -/
theorem orientationReversingPointGroupElement_sq
    (G : CrystallographicGroup 2)
    (s : (isometricLinearPartHom G).range)
    (hs : pointGroupDetHom G s = -1) :
    s ^ 2 = 1 := by
  have hsval := congrArg ((↑) : ℝˣ → ℝ) hs
  have hsdet :
      LinearMap.det
          (s.1.toLinearEquiv : E 2 →ₗ[ℝ] E 2) = -1 := by
    simpa only [pointGroupDetHom_apply,
      LinearEquiv.coe_det, Units.val_neg, Units.val_one] using hsval
  apply Subtype.ext
  exact
    planarLinearIsometry_sq_eq_one_of_det_eq_neg_one
      s.1 hsdet

/--
An orientation-reversing point-group element acts by inversion on the
orientation-preserving subgroup.
-/
theorem orientationReversingPointGroupElement_conj
    (G : CrystallographicGroup 2)
    (s r : (isometricLinearPartHom G).range)
    (hs : pointGroupDetHom G s = -1)
    (hr : pointGroupDetHom G r = 1) :
    s * r * s⁻¹ = r⁻¹ := by
  have hsval := congrArg ((↑) : ℝˣ → ℝ) hs
  have hrval := congrArg ((↑) : ℝˣ → ℝ) hr
  have hsdet :
      LinearMap.det
          (s.1.toLinearEquiv : E 2 →ₗ[ℝ] E 2) = -1 := by
    simpa only [pointGroupDetHom_apply,
      LinearEquiv.coe_det, Units.val_neg, Units.val_one] using hsval
  have hrdet :
      LinearMap.det
          (r.1.toLinearEquiv : E 2 →ₗ[ℝ] E 2) = 1 := by
    simpa only [pointGroupDetHom_apply,
      LinearEquiv.coe_det, Units.val_one] using hrval
  apply Subtype.ext
  exact
    planarLinearIsometry_conj_eq_inv_of_det_signs
      s.1 r.1 hsdet hrdet

/-- The determinant kernel, internally presented in the full point group, is cyclic. -/
theorem pointGroupDetKernel_isCyclic
    (G : CrystallographicGroup 2) :
    IsCyclic (pointGroupDetHom G).ker :=
  (pointGroupDetKernelEquivOrientationPreserving G).isCyclic.mpr
    (orientationPreservingPointGroup_isCyclic G)

/--
After choosing one orientation-reversing element, every point-group element
is either a power of a rotation generator or that reflection times such a
power.  The reflection is an involution and conjugates the generator to its
inverse.
-/
theorem isometricPointGroup_cyclic_or_reflectionCoset
    (G : CrystallographicGroup 2)
    (s : (isometricLinearPartHom G).range)
    (hs : pointGroupDetHom G s = -1) :
    ∃ r : (pointGroupDetHom G).ker,
      (∀ x : (isometricLinearPartHom G).range,
        (∃ k : (pointGroupDetHom G).ker,
          k ∈ Subgroup.zpowers r ∧ x = k.1) ∨
        ∃ k : (pointGroupDetHom G).ker,
          k ∈ Subgroup.zpowers r ∧ x = s * k.1) ∧
      s ^ 2 = 1 ∧
      s * r.1 * s⁻¹ = r.1⁻¹ := by
  letI : IsCyclic (pointGroupDetHom G).ker :=
    pointGroupDetKernel_isCyclic G
  obtain ⟨r, hr⟩ :=
    IsCyclic.exists_generator (α := (pointGroupDetHom G).ker)
  refine ⟨r, ?_, orientationReversingPointGroupElement_sq G s hs, ?_⟩
  · intro x
    have hsign :
        pointGroupDetHom G x = 1 ∨
          pointGroupDetHom G x = -1 := by
      rcases planarLinearIsometry_det_eq_one_or_neg_one x.1 with h | h
      · left
        apply Units.ext
        simpa only [pointGroupDetHom_apply,
          LinearEquiv.coe_det, Units.val_one] using h
      · right
        apply Units.ext
        simpa only [pointGroupDetHom_apply,
          LinearEquiv.coe_det, Units.val_neg, Units.val_one] using h
    rcases hsign with hx | hx
    · left
      let k : (pointGroupDetHom G).ker := ⟨x, hx⟩
      exact ⟨k, hr k, rfl⟩
    · right
      let k : (pointGroupDetHom G).ker :=
        ⟨s⁻¹ * x, by
          change pointGroupDetHom G (s⁻¹ * x) = 1
          rw [map_mul, map_inv, hs, hx]
          norm_num⟩
      refine ⟨k, hr k, ?_⟩
      dsimp [k]
      group
  · exact
      orientationReversingPointGroupElement_conj
        G s r.1 hs r.property

end

end Submission.Catalogue
