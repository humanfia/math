-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingCornerCollarModel.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingCornerCollarExteriorModel.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingCornerCollar.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingCornerCollarExterior.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34CrossingNeighborhoodQuadrants
import Submission.DG.Topology.PiecewiseLinear.Section34CylindricalAnnuli

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingCornerCollarModel.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

noncomputable def section34CornerBase (a b : Bool) : Set (ℝ × ℝ) :=
  ((if a then Icc (0 : ℝ) (1 / 2) else Icc (-1 / 2 : ℝ) 0) ×ˢ {0}) ∪
    ({0} ×ˢ (if b then Icc (0 : ℝ) (1 / 2) else Icc (-1 / 2 : ℝ) 0))

noncomputable def section34CornerPush (a b : Bool) (z : (ℝ × ℝ) × ℝ) : ℝ × ℝ :=
  (z.1.1 + (if a then z.2 / 2 else -z.2 / 2),
    z.1.2 + (if b then z.2 / 2 else -z.2 / 2))

theorem section34_corner_base_isPolyhedron (a b : Bool) :
    IsPolyhedron (section34CornerBase a b) := by
  cases a <;> cases b <;>
    exact (isHPolytope_Icc.isPolyhedron.prod (isHPolytope_singleton _).isPolyhedron).union
      ((isHPolytope_singleton _).isPolyhedron.prod isHPolytope_Icc.isPolyhedron)

theorem section34_corner_base_subset (a b : Bool) :
    section34CornerBase a b ⊆ section34CrossingQuadrant a b := by
  cases a <;> cases b <;> rintro ⟨x, y⟩ (⟨hx, hy⟩ | ⟨hx, hy⟩) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, mem_Icc, mem_singleton_iff] at * <;>
    rcases (by assumption : _ ∧ _) with ⟨h₀, h₁⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem section34_corner_push_zero (a b : Bool) (p : ℝ × ℝ) :
    section34CornerPush a b (p, 0) = p := by simp [section34CornerPush]

theorem section34_corner_push_injOn (a b : Bool) :
    InjOn (section34CornerPush a b) (section34CornerBase a b ×ˢ Icc (0 : ℝ) 1) := by
  intro z hz w hw hzw
  have hx := congrArg Prod.fst hzw
  have hy := congrArg Prod.snd hzw
  cases a <;> cases b <;>
    rcases hz with ⟨⟨hzx, hzy⟩ | ⟨hzx, hzy⟩, hzt⟩ <;>
    rcases hw with ⟨⟨hwx, hwy⟩ | ⟨hwx, hwy⟩, hwt⟩ <;>
    simp only [section34CornerPush, Bool.false_eq_true, ↓reduceIte] at hx hy <;>
    simp only [Bool.false_eq_true, ↓reduceIte, mem_Icc, mem_singleton_iff] at * <;>
    apply Prod.ext <;> first
    | apply Prod.ext <;> linarith
    | linarith

theorem section34_corner_push_mapsTo (a b : Bool) :
    MapsTo (section34CornerPush a b) (section34CornerBase a b ×ˢ Icc (0 : ℝ) 1)
      (section34CrossingQuadrant a b) := by
  cases a <;> cases b <;>
    rintro ⟨⟨x, y⟩, t⟩ ⟨⟨hx, hy⟩ | ⟨hx, hy⟩, ht⟩ <;>
    simp only [Bool.false_eq_true, ↓reduceIte, mem_Icc, mem_singleton_iff] at * <;>
    exact ⟨⟨by dsimp [section34CornerPush]; linarith,
      by dsimp [section34CornerPush]; linarith⟩,
      by dsimp [section34CornerPush]; linarith,
      by dsimp [section34CornerPush]; linarith⟩

theorem section34_corner_push_sheet_contacts (a b : Bool) {p : ℝ × ℝ} {t : ℝ}
    (hp : p ∈ section34CornerBase a b) (ht : t ∈ Icc (0 : ℝ) 1) :
    ((section34CornerPush a b (p, t)).1 = 0 ↔ p.1 = 0 ∧ t = 0) ∧
      ((section34CornerPush a b (p, t)).2 = 0 ↔ p.2 = 0 ∧ t = 0) := by
  cases a <;> cases b <;> rcases hp with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
    simp only [Bool.false_eq_true, ↓reduceIte, mem_Icc, mem_singleton_iff] at * <;>
    constructor <;> constructor
  all_goals first
    | intro h; constructor <;> dsimp [section34CornerPush] at h <;> linarith
    | rintro ⟨h, rfl⟩; simpa only [section34_corner_push_zero] using h

theorem section34_corner_push_isPLHomeomorphOn (a b : Bool) :
    IsPLHomeomorphOn (section34CornerPush a b)
      (section34CornerBase a b ×ˢ Icc (0 : ℝ) 1)
      (section34CornerPush a b '' (section34CornerBase a b ×ˢ Icc (0 : ℝ) 1)) := by
  let L : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ × ℝ :=
    { toFun := section34CornerPush a b
      map_add' := by
        intro z w
        cases a <;> cases b <;> ext <;> simp [section34CornerPush] <;> ring
      map_smul' := by
        intro c z
        cases a <;> cases b <;> ext <;> simp [section34CornerPush] <;> ring }
  have hP : IsPolyhedron (section34CornerBase a b ×ˢ Icc (0 : ℝ) 1) :=
    (section34_corner_base_isPolyhedron a b).prod isHPolytope_Icc.isPolyhedron
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hP
    ((isPiecewiseAffineOn_of_affine L.toAffineMap isOpen_univ).mono_of_isPolyhedron hP
      (subset_univ _)) (section34_corner_push_injOn a b).bijOn_image

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingCornerCollarModel.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingCornerCollarExteriorModel.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

noncomputable def section34CornerExteriorPush (a b : Bool) (z : (ℝ × ℝ) × ℝ) : ℝ × ℝ :=
  section34CornerPush a b (z.1, -z.2)

theorem section34_corner_exterior_push_zero (a b : Bool) (p : ℝ × ℝ) :
    section34CornerExteriorPush a b (p, 0) = p := by
  simp [section34CornerExteriorPush, section34_corner_push_zero]

theorem section34_corner_exterior_push_injOn (a b : Bool) :
    InjOn (section34CornerExteriorPush a b) (section34CornerBase a b ×ˢ Icc (0 : ℝ) 1) := by
  intro z hz w hw hzw
  have hx := congrArg Prod.fst hzw
  have hy := congrArg Prod.snd hzw
  cases a <;> cases b <;>
    rcases hz with ⟨⟨hzx, hzy⟩ | ⟨hzx, hzy⟩, hzt⟩ <;>
    rcases hw with ⟨⟨hwx, hwy⟩ | ⟨hwx, hwy⟩, hwt⟩ <;>
    simp only [section34CornerExteriorPush, section34CornerPush,
      Bool.false_eq_true, ↓reduceIte] at hx hy <;>
    simp only [Bool.false_eq_true, ↓reduceIte, mem_Icc, mem_singleton_iff] at * <;>
    apply Prod.ext <;> first
    | apply Prod.ext <;> linarith
    | linarith

theorem section34_corner_exterior_push_mapsTo (a b : Bool) :
    MapsTo (section34CornerExteriorPush a b) (section34CornerBase a b ×ˢ Icc (0 : ℝ) 1)
      spliceSquare := by
  cases a <;> cases b <;>
    rintro ⟨⟨x, y⟩, t⟩ ⟨⟨hx, hy⟩ | ⟨hx, hy⟩, ht⟩ <;>
    simp only [Bool.false_eq_true, ↓reduceIte, mem_Icc, mem_singleton_iff] at * <;>
    exact ⟨⟨by dsimp [section34CornerExteriorPush, section34CornerPush]; linarith,
      by dsimp [section34CornerExteriorPush, section34CornerPush]; linarith⟩,
      by dsimp [section34CornerExteriorPush, section34CornerPush]; linarith,
      by dsimp [section34CornerExteriorPush, section34CornerPush]; linarith⟩

theorem section34_corner_exterior_push_mem_quadrant (a b : Bool) {p : ℝ × ℝ} {t : ℝ}
    (hp : p ∈ section34CornerBase a b) (ht : t ∈ Icc (0 : ℝ) 1) :
    section34CornerExteriorPush a b (p, t) ∈ section34CrossingQuadrant a b ↔ t = 0 := by
  constructor
  · intro h
    cases a <;> cases b <;> rcases hp with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      simp only [Bool.false_eq_true, ↓reduceIte, mem_Icc, mem_singleton_iff] at * <;>
      dsimp [section34CornerExteriorPush, section34CornerPush, section34CrossingQuadrant] at h <;>
      rcases h with ⟨⟨hx₀, hx₁⟩, ⟨hy₀, hy₁⟩⟩ <;>
      linarith
  · rintro rfl
    rw [section34_corner_exterior_push_zero]
    exact section34_corner_base_subset a b hp

theorem section34_corner_exterior_push_sheet_contacts (a b : Bool) (p : ℝ × ℝ) (t : ℝ) :
    ((section34CornerExteriorPush a b (p, t)).1 = 0 ↔
      p.1 = (if a then t / 2 else -t / 2)) ∧
      ((section34CornerExteriorPush a b (p, t)).2 = 0 ↔
        p.2 = (if b then t / 2 else -t / 2)) := by
  cases a <;> cases b <;>
    simp only [section34CornerExteriorPush, section34CornerPush,
      Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> constructor <;> intro h <;> linarith

theorem section34_corner_exterior_push_isPLHomeomorphOn (a b : Bool) :
    IsPLHomeomorphOn (section34CornerExteriorPush a b)
      (section34CornerBase a b ×ˢ Icc (0 : ℝ) 1)
      (section34CornerExteriorPush a b '' (section34CornerBase a b ×ˢ Icc (0 : ℝ) 1)) := by
  let L : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ × ℝ :=
    { toFun := section34CornerExteriorPush a b
      map_add' := by
        intro z w
        cases a <;> cases b <;> ext <;>
          simp [section34CornerExteriorPush, section34CornerPush] <;> ring
      map_smul' := by
        intro c z
        cases a <;> cases b <;> ext <;>
          simp [section34CornerExteriorPush, section34CornerPush] <;> ring }
  have hP : IsPolyhedron (section34CornerBase a b ×ˢ Icc (0 : ℝ) 1) :=
    (section34_corner_base_isPolyhedron a b).prod isHPolytope_Icc.isPolyhedron
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hP
    ((isPiecewiseAffineOn_of_affine L.toAffineMap isOpen_univ).mono_of_isPolyhedron hP
      (subset_univ _)) (section34_corner_exterior_push_injOn a b).bijOn_image

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingCornerCollarExteriorModel.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingCornerCollar.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem cylinder_prod_interval
    {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : A × ℝ → E} {P : Set A} {S : Set E}
    (hf : IsCylindricalDiagram f P S) (hP : IsPolyhedron P)
    (hends : ∀ p ∈ P, f (p, 0) = f (p, 1)) :
    IsCylindricalDiagram (fun z : (A × ℝ) × ℝ => (f (z.1.1, z.2), z.1.2))
      (P ×ˢ Icc (0 : ℝ) 1) (S ×ˢ Icc (0 : ℝ) 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · let L : ((A × ℝ) × ℝ) →ₗ[ℝ] (A × ℝ) × ℝ :=
      { toFun := fun z => ((z.1.1, z.2), z.1.2)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hpoly : IsPolyhedron ((P ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1) :=
      (hP.prod isHPolytope_Icc.isPolyhedron).prod isHPolytope_Icc.isPolyhedron
    have hL := (isPiecewiseAffineOn_of_affine L.toAffineMap isOpen_univ).mono_of_isPolyhedron
      hpoly (subset_univ _)
    have hid := (isHPolytope_Icc (a := (0 : ℝ)) (b := 1)).isPolyhedron.isPLHomeomorphOn_id
    have hcomp := (hf.isPiecewiseAffineOn.prodMap hid.isPiecewiseAffineOn).comp hL
    have hmaps : MapsTo L ((P ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1)
        ((P ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1) :=
      fun _ hz => ⟨⟨hz.1.1, hz.2⟩, hz.1.2⟩
    change IsPiecewiseAffineOn (Prod.map f id ∘ L)
      (((P ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1) ∩
        L ⁻¹' ((P ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1)) at hcomp
    exact hcomp.mono_of_isPolyhedron hpoly (fun _ hz => ⟨hz, hmaps hz⟩)
  · apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨hf.image_eq ▸ mem_image_of_mem f ⟨hz.1.1, hz.2⟩, hz.1.2⟩
    · rintro ⟨y, t⟩ ⟨hy, ht⟩
      obtain ⟨⟨p, s⟩, ⟨hp, hs⟩, rfl⟩ := hf.image_eq.symm.subset hy
      exact ⟨((p, t), s), ⟨⟨hp, ht⟩, hs⟩, rfl⟩
  · apply Subset.antisymm
    · rintro _ ⟨⟨⟨p, t⟩, s⟩, ⟨⟨hp, ht⟩, hs⟩, rfl⟩
      change s = 1 at hs
      subst s
      exact ⟨((p, t), 0), ⟨⟨hp, ht⟩, rfl⟩, Prod.ext (hends p hp) rfl⟩
    · rintro _ ⟨⟨⟨p, t⟩, s⟩, ⟨⟨hp, ht⟩, hs⟩, rfl⟩
      change s = 0 at hs
      subst s
      exact ⟨((p, t), 1), ⟨⟨hp, ht⟩, rfl⟩, Prod.ext (hends p hp).symm rfl⟩
  · intro z hz w hw hzw
    have ht := congrArg Prod.snd hzw
    rcases hf.eq_or_endpoints (z.1.1, z.2) ⟨hz.1.1, hz.2⟩
        (w.1.1, w.2) ⟨hw.1.1, hw.2⟩ (congrArg Prod.fst hzw) with h | h | h
    · have hp := congrArg (fun v : A × ℝ => v.1) h
      have hs := congrArg (fun v : A × ℝ => v.2) h
      exact Or.inl (Prod.ext (Prod.ext hp ht) hs)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

theorem IsCylindricalDiagram.exists_collar_of_base_embedding
    {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : A × ℝ → E} {P L Q : Set A} {C : Set E} (hf : IsCylindricalDiagram f P C)
    (hends : ∀ p ∈ P, f (p, 0) = f (p, 1)) (hL : IsPolyhedron L) (hLP : L ⊆ P)
    {ψ : A × ℝ → A} (hψ : IsPLHomeomorphOn ψ (L ×ˢ Icc (0 : ℝ) 1) Q)
    (hQP : Q ⊆ P) (hψzero : ∀ p ∈ L, ψ (p, 0) = p) :
    ∃ ρ : E × ℝ → E,
      IsPLHomeomorphOn ρ ((f '' (L ×ˢ Icc (0 : ℝ) 1)) ×ˢ Icc (0 : ℝ) 1)
        (f '' (Q ×ˢ Icc (0 : ℝ) 1)) ∧
      (∀ y ∈ f '' (L ×ˢ Icc (0 : ℝ) 1), ρ (y, 0) = y) ∧
      (∀ p ∈ L, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        ρ (f (p, s), t) = f (ψ (p, t), s)) ∧
      f '' (Q ×ˢ Icc (0 : ℝ) 1) ⊆ C := by
  have hQ : IsPolyhedron Q := by
    rw [← hψ.image_eq]
    exact (hL.prod isHPolytope_Icc.isPolyhedron).image_of_isPiecewiseAffineOn
      hψ.isPiecewiseAffineOn hψ.bijOn.injOn
  have hmod := cylinder_prod_interval (hf.restrict_base_of_eq_ends hL hLP hends) hL
    (fun p hp => hends p (hLP hp))
  have hmove := (hf.restrict_base_of_eq_ends hQ hQP hends).precomp_base_equivalence hψ
  obtain ⟨ρ, hρ, hconj⟩ := exists_isPLHomeomorphOn_of_eq_endMap
    (hL.prod isHPolytope_Icc.isPolyhedron) hmod hmove
    (hL.prod isHPolytope_Icc.isPolyhedron).isPLHomeomorphOn_id
    (fun z hz => Prod.ext (hends z.1 (hLP hz.1)) rfl)
    (fun z hz => hends (ψ z) (hQP (hψ.bijOn.mapsTo hz)))
  refine ⟨ρ, hρ, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨p, s⟩, ⟨hp, hs⟩, rfl⟩
    have h := hconj ((p, 0), s) ⟨⟨hp, by norm_num⟩, hs⟩
    simpa only [Function.comp_apply, Prod.map_apply, id_eq, hψzero p hp] using h
  · intro p hp s hs t ht
    exact hconj ((p, t), s) ⟨⟨hp, ht⟩, hs⟩
  · exact (image_mono (prod_mono_left hQP)).trans hf.image_eq.subset

theorem IsCylindricalDiagram.exists_crossing_corner_collar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : (ℝ × ℝ) × ℝ → E} {C : Set E} (hf : IsCylindricalDiagram f spliceSquare C)
    (hends : ∀ p ∈ spliceSquare, f (p, 0) = f (p, 1)) (a b : Bool) :
    let L := section34CornerBase a b
    let B := f '' (L ×ˢ Icc (0 : ℝ) 1)
    let Q := section34CornerPush a b '' (L ×ˢ Icc (0 : ℝ) 1)
    ∃ ρ : E × ℝ → E,
      IsPLHomeomorphOn ρ (B ×ˢ Icc (0 : ℝ) 1) (f '' (Q ×ˢ Icc (0 : ℝ) 1)) ∧
      (∀ y ∈ B, ρ (y, 0) = y) ∧
      (∀ p ∈ L, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        ρ (f (p, s), t) = f (section34CornerPush a b (p, t), s)) ∧
      f '' (Q ×ˢ Icc (0 : ℝ) 1) ⊆ C := by
  dsimp only
  have hL := section34_corner_base_isPolyhedron a b
  have hLP := (section34_corner_base_subset a b).trans
    (section34_crossing_quadrant_subset_square a b)
  have hpush := section34_corner_push_isPLHomeomorphOn a b
  apply hf.exists_collar_of_base_embedding hends hL hLP hpush
  · rintro _ ⟨z, hz, rfl⟩
    exact section34_crossing_quadrant_subset_square a b (section34_corner_push_mapsTo a b hz)
  · exact fun p _ => section34_corner_push_zero a b p

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingCornerCollar.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingCornerCollarExterior.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsCylindricalDiagram.exists_crossing_corner_exterior_collar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : (ℝ × ℝ) × ℝ → E} {C : Set E} (hf : IsCylindricalDiagram f spliceSquare C)
    (hends : ∀ p ∈ spliceSquare, f (p, 0) = f (p, 1)) (a b : Bool) :
    let L := section34CornerBase a b
    let B := f '' (L ×ˢ Icc (0 : ℝ) 1)
    let Q := section34CornerExteriorPush a b '' (L ×ˢ Icc (0 : ℝ) 1)
    ∃ ρ : E × ℝ → E,
      IsPLHomeomorphOn ρ (B ×ˢ Icc (0 : ℝ) 1) (f '' (Q ×ˢ Icc (0 : ℝ) 1)) ∧
      (∀ y ∈ B, ρ (y, 0) = y) ∧
      (∀ p ∈ L, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        ρ (f (p, s), t) = f (section34CornerExteriorPush a b (p, t), s)) ∧
      f '' (Q ×ˢ Icc (0 : ℝ) 1) ⊆ C := by
  dsimp only
  have hL := section34_corner_base_isPolyhedron a b
  have hLP := (section34_corner_base_subset a b).trans
    (section34_crossing_quadrant_subset_square a b)
  apply hf.exists_collar_of_base_embedding hends hL hLP
    (section34_corner_exterior_push_isPLHomeomorphOn a b)
  · rintro _ ⟨z, hz, rfl⟩
    exact section34_corner_exterior_push_mapsTo a b hz
  · exact fun p _ => section34_corner_exterior_push_zero a b p

theorem IsCylindricalDiagram.exists_crossing_corner_collar_outside_filling
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : (ℝ × ℝ) × ℝ → E} {C X Y R : Set E}
    (hf : IsCylindricalDiagram f spliceSquare C)
    (hends : ∀ p ∈ spliceSquare, f (p, 0) = f (p, 1)) (a b : Bool)
    (hfirst : f '' (section34MarkedRibbon 0 ∪ section34MarkedRibbon 2) = C ∩ frontier X)
    (hsecond : f '' (section34MarkedRibbon 1 ∪ section34MarkedRibbon 3) = C ∩ frontier Y)
    (hpages : ∀ i : Fin 4, f '' section34MarkedRibbon i = C ∩
      ![frontier X ∩ Y, frontier Y ∩ X, frontier X \ interior Y, frontier Y \ interior X] i)
    (hX : IsClosed X) (hY : IsClosed Y) (hR : IsClosed R)
    (hquad : f '' (section34CrossingQuadrant a b ×ˢ Icc (0 : ℝ) 1) = C ∩ R)
    (hcontactX : R ∩ frontier X ⊆ frontier R)
    (hcontactY : R ∩ frontier Y ⊆ frontier R) :
    let L := section34CornerBase a b
    let B := f '' (L ×ˢ Icc (0 : ℝ) 1)
    let Q := section34CornerExteriorPush a b '' (L ×ˢ Icc (0 : ℝ) 1)
    let W := f '' (Q ×ˢ Icc (0 : ℝ) 1)
    ∃ ρ : E × ℝ → E, IsPLHomeomorphOn ρ (B ×ˢ Icc (0 : ℝ) 1) W ∧
      (∀ y ∈ B, ρ (y, 0) = y) ∧
      (∀ p ∈ L, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        ρ (f (p, s), t) = f (section34CornerExteriorPush a b (p, t), s)) ∧
      W ⊆ C ∩ closure Rᶜ ∧ W ∩ R = B ∧ W ∩ frontier R = B ∧
      ∀ p ∈ L, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        (ρ (f (p, s), t) ∈ frontier X ↔ p.2 = (if b then t / 2 else -t / 2)) ∧
        (ρ (f (p, s), t) ∈ frontier Y ↔ p.1 = (if a then t / 2 else -t / 2)) := by
  dsimp only
  let L := section34CornerBase a b
  let B := f '' (L ×ˢ Icc (0 : ℝ) 1)
  let Q := section34CornerExteriorPush a b '' (L ×ˢ Icc (0 : ℝ) 1)
  let W := f '' (Q ×ˢ Icc (0 : ℝ) 1)
  obtain ⟨ρ, hρ, hzero, hconj, hWC⟩ := hf.exists_crossing_corner_exterior_collar hends a b
  have hread := hf.crossing_neighborhood_sign_readings hends hfirst hsecond hpages hX hY
  have hXread (p) (hp : p ∈ spliceCylinder) : f p ∈ frontier X ↔ p.1.2 = 0 := by
    rw [frontier, hX.closure_eq, mem_sdiff, (hread p hp).2.1, (hread p hp).1]
    exact ⟨fun h => le_antisymm (le_of_not_gt h.2) h.1, fun h => by simp [h]⟩
  have hYread (p) (hp : p ∈ spliceCylinder) : f p ∈ frontier Y ↔ p.1.1 = 0 := by
    rw [frontier, hY.closure_eq, mem_sdiff, (hread p hp).2.2.2, (hread p hp).2.2.1]
    exact ⟨fun h => le_antisymm (le_of_not_gt h.2) h.1, fun h => by simp [h]⟩
  have hLP := (section34_corner_base_subset a b).trans
    (section34_crossing_quadrant_subset_square a b)
  have hBW : B ⊆ W := by
    rintro _ ⟨⟨p, s⟩, ⟨hp, hs⟩, rfl⟩
    exact ⟨(p, s), ⟨⟨(p, 0), ⟨hp, by norm_num⟩,
      section34_corner_exterior_push_zero a b p⟩, hs⟩, rfl⟩
  have hBR : B ⊆ R := by
    rintro _ ⟨⟨p, s⟩, ⟨hp, hs⟩, rfl⟩
    exact (hquad.subset ⟨(p, s), ⟨section34_corner_base_subset a b hp, hs⟩, rfl⟩).2
  have hBfront : B ⊆ frontier R := by
    rintro _ ⟨⟨p, s⟩, ⟨hp, hs⟩, rfl⟩
    have hRp := hBR (mem_image_of_mem f ⟨hp, hs⟩)
    have hpC : (p, s) ∈ spliceCylinder := ⟨hLP hp, hs⟩
    rcases hp with ⟨-, hp⟩ | ⟨hp, -⟩
    · exact hcontactX ⟨hRp, (hXread _ hpC).mpr hp⟩
    · exact hcontactY ⟨hRp, (hYread _ hpC).mpr hp⟩
  have hWR : W ∩ R ⊆ B := by
    rintro y ⟨⟨⟨q, s⟩, ⟨⟨⟨p, t⟩, ⟨hp, ht⟩, rfl⟩, hs⟩, rfl⟩, hyR⟩
    have hpC : (section34CornerExteriorPush a b (p, t), s) ∈ spliceCylinder :=
      ⟨section34_corner_exterior_push_mapsTo a b ⟨hp, ht⟩, hs⟩
    have hyQ := hquad.symm.subset ⟨hf.image_eq ▸ mem_image_of_mem f hpC, hyR⟩
    have hbase := (hf.mem_image_base_iff_of_equal_ends hends hpC
      (section34_crossing_quadrant_subset_square a b)).mp hyQ
    have ht0 := (section34_corner_exterior_push_mem_quadrant a b hp ht).mp hbase
    change t = 0 at ht0
    subst t
    simpa only [section34_corner_exterior_push_zero] using
      (show f (p, s) ∈ B from ⟨(p, s), ⟨hp, hs⟩, rfl⟩)
  have hWout : W ⊆ closure Rᶜ := by
    intro y hy
    by_cases hyR : y ∈ R
    · have hh : y ∈ frontier Rᶜ := (frontier_compl R).symm ▸ hBfront (hWR ⟨hy, hyR⟩)
      exact hh.1
    · exact subset_closure hyR
  refine ⟨ρ, hρ, hzero, hconj, subset_inter hWC hWout,
    Subset.antisymm hWR (subset_inter hBW hBR),
    Subset.antisymm (fun _ hy => hWR ⟨hy.1, hR.frontier_subset hy.2⟩)
      (subset_inter hBW hBfront), ?_⟩
  intro p hp s hs t ht
  rw [hconj p hp s hs t ht]
  have hpC : (section34CornerExteriorPush a b (p, t), s) ∈ spliceCylinder :=
    ⟨section34_corner_exterior_push_mapsTo a b ⟨hp, ht⟩, hs⟩
  exact ⟨(hXread _ hpC).trans (section34_corner_exterior_push_sheet_contacts a b p t).2,
    (hYread _ hpC).trans (section34_corner_exterior_push_sheet_contacts a b p t).1⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingCornerCollarExterior.lean ======
