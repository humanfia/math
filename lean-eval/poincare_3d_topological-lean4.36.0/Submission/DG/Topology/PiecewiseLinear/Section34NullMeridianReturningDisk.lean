-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34CylindricalSeamRotation.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34MeridianBigonLift.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34MeridianBigonStrip.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34MeridianReturningDisk.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34MeridianHeightSides.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34MeridianLocalHeightSides.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34MeridianBigonArc.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34NullMeridianReturningDisk.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.CylinderCut
import Submission.DG.Topology.PiecewiseLinear.CylindricalProduct
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Submission.DG.Topology.PiecewiseLinear.Section34CappedLateralAnnulus
import Submission.DG.Topology.PiecewiseLinear.Section34CurveHeightSides
import Submission.DG.Topology.PiecewiseLinear.ExistsAnnulusParametrizationOfProductCircleCut
import Submission.DG.Topology.PiecewiseLinear.CircleIntersection
import Submission.DG.Topology.PiecewiseLinear.BallUnionFrontier

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CylindricalSeamRotation.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsCylindricalDiagram.exists_seam_rotation
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × ℝ → F} {P : Set E} {S : Set F}
    (hf : IsCylindricalDiagram f P S) (hP : IsPolyhedron P)
    (hends : ∀ x ∈ P, f (x, 0) = f (x, 1)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ g : E × ℝ → F, IsCylindricalDiagram g P S ∧
      (∀ x ∈ P, g (x, 0) = f (x, r) ∧ g (x, 1) = f (x, r)) ∧
      (∀ Q ⊆ P, g '' (Q ×ˢ Icc 0 1) = f '' (Q ×ˢ Icc 0 1)) ∧
      ∀ z, g z = if z.2 ≤ 1 - r then f (z.1, z.2 + r) else f (z.1, z.2 + r - 1) := by
  classical
  let g : E × ℝ → F := fun z =>
    if z.2 ≤ 1 - r then f (z.1, z.2 + r) else f (z.1, z.2 + r - 1)
  let τ (d : ℝ) : E × ℝ →ᵃ[ℝ] E × ℝ :=
    { toFun := fun z => (z.1, z.2 + d)
      linear := LinearMap.id
      map_vadd' := by intro x y; ext <;> simp [vadd_eq_add, add_assoc] }
  let Q₀ := P ×ˢ Icc (0 : ℝ) (1 - r)
  let Q₁ := P ×ˢ Icc (1 - r) (1 : ℝ)
  have hQ₀ : IsPolyhedron Q₀ := hP.prod isHPolytope_Icc.isPolyhedron
  have hQ₁ : IsPolyhedron Q₁ := hP.prod isHPolytope_Icc.isPolyhedron
  have hcover : Q₀ ∪ Q₁ = P ×ˢ Icc (0 : ℝ) 1 := by
    ext z
    constructor
    · rintro (hz | hz)
      · exact ⟨hz.1, hz.2.1, by have := hz.2.2; linarith [hr.1]⟩
      · exact ⟨hz.1, by have := hz.2.1; linarith [hr.2], hz.2.2⟩
    · intro hz
      rcases le_total z.2 (1 - r) with h | h
      · exact Or.inl ⟨hz.1, hz.2.1, h⟩
      · exact Or.inr ⟨hz.1, h, hz.2.2⟩
  have hfirst : EqOn g (f ∘ τ r) Q₀ := by
    intro z hz
    exact ite_eq_left hz.2.2
  have hsecond : EqOn g (f ∘ τ (r - 1)) Q₁ := by
    intro z hz
    by_cases hc : z.2 ≤ 1 - r
    · have heq : z.2 = 1 - r := le_antisymm hc hz.2.1
      change (if z.2 ≤ 1 - r then _ else _) = f (z.1, z.2 + (r - 1))
      rw [ite_eq_left hc, heq]
      convert (hends z.1 hz.1).symm using 1 <;> congr 1 <;> congr 1 <;> ring
    · change (if z.2 ≤ 1 - r then _ else _) = f (z.1, z.2 + (r - 1))
      rw [ite_eq_right hc]
      congr 1
      ext <;> simp [sub_eq_add_neg, add_assoc]
  have hpa₀ : IsPiecewiseAffineOn (f ∘ τ r) Q₀ := by
    apply (hf.isPiecewiseAffineOn.comp
      (isPiecewiseAffineOn_of_affine (τ r) isOpen_univ)).mono_of_isPolyhedron hQ₀
    intro z hz
    exact ⟨mem_univ _, hz.1, by change 0 ≤ z.2 + r; linarith [hz.2.1, hr.1],
      by change z.2 + r ≤ 1; linarith [hz.2.2]⟩
  have hpa₁ : IsPiecewiseAffineOn (f ∘ τ (r - 1)) Q₁ := by
    apply (hf.isPiecewiseAffineOn.comp
      (isPiecewiseAffineOn_of_affine (τ (r - 1)) isOpen_univ)).mono_of_isPolyhedron hQ₁
    intro z hz
    exact ⟨mem_univ _, hz.1, by change 0 ≤ z.2 + (r - 1); linarith [hz.2.1],
      by change z.2 + (r - 1) ≤ 1; linarith [hz.2.2, hr.2]⟩
  have himage (Q : Set E) (hQP : Q ⊆ P) :
      g '' (Q ×ˢ Icc 0 1) = f '' (Q ×ˢ Icc 0 1) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      by_cases hc : z.2 ≤ 1 - r
      · exact ⟨(z.1, z.2 + r), ⟨hz.1, by linarith [hz.2.1, hr.1],
          by linarith⟩, (ite_eq_left hc).symm⟩
      · exact ⟨(z.1, z.2 + r - 1), ⟨hz.1, by linarith,
          by linarith [hz.2.2, hr.2]⟩, (ite_eq_right hc).symm⟩
    · rintro ⟨z, hz, rfl⟩
      by_cases hc : r ≤ z.2
      · refine ⟨(z.1, z.2 - r), ⟨hz.1, by linarith, by linarith [hz.2.2, hr.1]⟩, ?_⟩
        have hcut : z.2 - r ≤ 1 - r := by linarith [hz.2.2]
        change (if z.2 - r ≤ 1 - r then _ else _) = f z
        rw [ite_eq_left hcut, sub_add_cancel]
      · refine ⟨(z.1, z.2 - r + 1),
          ⟨hz.1, by linarith [hz.2.1, hr.2], by linarith⟩, ?_⟩
        by_cases hz0 : z.2 = 0
        · have hcut : z.2 - r + 1 ≤ 1 - r := by linarith
          change (if z.2 - r + 1 ≤ 1 - r then _ else _) = f z
          rw [ite_eq_left hcut]
          have htime : z.2 - r + 1 + r = 1 := by linarith
          rw [htime]
          have hzP : z.1 ∈ P := hQP hz.1
          exact (hends z.1 hzP).symm.trans (by congr 1; exact Prod.ext rfl hz0.symm)
        · have hzpos : 0 < z.2 := lt_of_le_of_ne hz.2.1 (Ne.symm hz0)
          have hcut : ¬z.2 - r + 1 ≤ 1 - r := by linarith
          change (if z.2 - r + 1 ≤ 1 - r then _ else _) = f z
          rw [ite_eq_right hcut]
          congr 1
          ext
          · rfl
          · dsimp
            ring
  have hend (x : E) : g (x, 0) = f (x, r) ∧ g (x, 1) = f (x, r) := by
    have hcut0 : (0 : ℝ) ≤ 1 - r := by linarith [hr.2]
    have hcut1 : ¬(1 : ℝ) ≤ 1 - r := by linarith [hr.1]
    simp [g, hcut0, hcut1, show 1 + r - 1 = r by ring]
  refine ⟨g, ⟨?_, ?_, ?_, ?_⟩, fun x _ => hend x, himage, fun _ => rfl⟩
  · rw [← hcover]
    exact (hpa₀.congr hfirst).union_of_isClosed (hpa₁.congr hsecond)
      hQ₀.isClosed hQ₁.isClosed
  · exact (himage P subset_rfl).trans hf.image_eq
  · ext y
    constructor
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      have ht' : t = 1 := ht
      subst t
      exact ⟨(x, 0), ⟨hx, rfl⟩, (hend x).1.trans (hend x).2.symm⟩
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      have ht' : t = 0 := ht
      subst t
      exact ⟨(x, 1), ⟨hx, rfl⟩, (hend x).2.trans (hend x).1.symm⟩
  · intro x hx y hy hxy
    by_cases hxc : x.2 ≤ 1 - r <;> by_cases hyc : y.2 ≤ 1 - r
    · have hfx : g x = f (x.1, x.2 + r) := ite_eq_left hxc
      have hfy : g y = f (y.1, y.2 + r) := ite_eq_left hyc
      have heq := hf.injOn_strip hr.1.le le_rfl (Or.inl hr.1)
        (x₁ := (x.1, x.2 + r)) (x₂ := (y.1, y.2 + r))
        ⟨hx.1, by linarith [hx.2.1], by linarith⟩
        ⟨hy.1, by linarith [hy.2.1], by linarith⟩ (hfx.symm.trans (hxy.trans hfy))
      exact Or.inl (Prod.ext (by simpa only using congrArg Prod.fst heq)
        (by have := congrArg Prod.snd heq; dsimp at this; linarith))
    · have hfx : g x = f (x.1, x.2 + r) := ite_eq_left hxc
      have hfy : g y = f (y.1, y.2 + r - 1) := ite_eq_right hyc
      rcases hf.eq_or_endpoints (x.1, x.2 + r)
        ⟨hx.1, by linarith [hx.2.1, hr.1], by linarith⟩
        (y.1, y.2 + r - 1) ⟨hy.1, by linarith, by linarith [hy.2.2, hr.2]⟩
        (hfx.symm.trans (hxy.trans hfy)) with heq | heq | heq
      · have he := congrArg Prod.snd heq
        dsimp at he
        exact Or.inr (Or.inl ⟨by linarith [hx.2.1, hy.2.2],
          by linarith [hx.2.1, hy.2.2]⟩)
      · have he := heq.1
        dsimp at he
        linarith [hx.2.1, hr.1]
      · have he := heq.2
        dsimp at he
        linarith
    · have hfx : g x = f (x.1, x.2 + r - 1) := ite_eq_right hxc
      have hfy : g y = f (y.1, y.2 + r) := ite_eq_left hyc
      rcases hf.eq_or_endpoints (x.1, x.2 + r - 1)
        ⟨hx.1, by linarith, by linarith [hx.2.2, hr.2]⟩
        (y.1, y.2 + r) ⟨hy.1, by linarith [hy.2.1, hr.1], by linarith⟩
        (hfx.symm.trans (hxy.trans hfy)) with heq | heq | heq
      · have he := congrArg Prod.snd heq
        dsimp at he
        exact Or.inr (Or.inr ⟨by linarith [hx.2.2, hy.2.1],
          by linarith [hx.2.2, hy.2.1]⟩)
      · have he := heq.1
        dsimp at he
        linarith
      · have he := heq.2
        dsimp at he
        linarith [hy.2.1, hr.1]
    · have hfx : g x = f (x.1, x.2 + r - 1) := ite_eq_right hxc
      have hfy : g y = f (y.1, y.2 + r - 1) := ite_eq_right hyc
      have heq := hf.injOn_strip le_rfl hr.2.le (Or.inr hr.2)
        (x₁ := (x.1, x.2 + r - 1)) (x₂ := (y.1, y.2 + r - 1))
        ⟨hx.1, by linarith, by linarith [hx.2.2]⟩
        ⟨hy.1, by linarith, by linarith [hy.2.2]⟩ (hfx.symm.trans (hxy.trans hfy))
      exact Or.inl (Prod.ext (by simpa only using congrArg Prod.fst heq)
        (by have := congrArg Prod.snd heq; dsimp at this; linarith))

theorem IsCylindricalDiagram.exists_seam_rotation_with_coordinates
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × ℝ → F} {P : Set E} {S : Set F}
    (hf : IsCylindricalDiagram f P S) (hP : IsPolyhedron P)
    (hends : ∀ x ∈ P, f (x, 0) = f (x, 1)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (e : S ≃ₜ (P × loopCircle))
    (he : ∀ (x : P) (t : Icc (0 : ℝ) 1), (e.symm (x, (t : ℝ)) : F) = f (x, t)) :
    ∃ (g : E × ℝ → F) (e' : S ≃ₜ (P × loopCircle)), IsCylindricalDiagram g P S ∧
      (∀ x ∈ P, g (x, 0) = f (x, r) ∧ g (x, 1) = f (x, r)) ∧
      (∀ Q ⊆ P, g '' (Q ×ˢ Icc 0 1) = f '' (Q ×ˢ Icc 0 1)) ∧
      (∀ (x : P) (t : Icc (0 : ℝ) 1), (e'.symm (x, (t : ℝ)) : F) = g (x, t)) ∧
      ∀ y : S, e' y = ((e y).1, (e y).2 - r) := by
  obtain ⟨g, hg, hgend, hgimage, hgformula⟩ := hf.exists_seam_rotation hP hends hr
  let e' : S ≃ₜ (P × loopCircle) :=
    e.trans ((Homeomorph.refl P).prodCongr (Homeomorph.subRight (r : loopCircle)))
  refine ⟨g, e', hg, hgend, hgimage, ?_, fun _ => rfl⟩
  intro x t
  have he' : e'.symm (x, ((t : ℝ) : loopCircle)) =
      e.symm (x, ((t : ℝ) : loopCircle) + (r : loopCircle)) := rfl
  rw [he', hgformula]
  by_cases hc : (t : ℝ) ≤ 1 - r
  · rw [ite_eq_left hc, ← AddCircle.coe_add]
    exact he x ⟨t + r, by linarith [t.2.1, hr.1], by linarith⟩
  · rw [ite_eq_right hc]
    have hcoe : ((t : ℝ) : loopCircle) + (r : loopCircle) =
        (((t : ℝ) + r - 1 : ℝ) : loopCircle) := by
      rw [AddCircle.coe_sub, AddCircle.coe_add, AddCircle.coe_period, sub_zero]
    rw [hcoe]
    exact he x ⟨t + r - 1, by linarith, by linarith [t.2.2, hr.2]⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CylindricalSeamRotation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34MeridianBigonLift.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_real_circle_lift_of_nullhomotopic {X : Type*} [TopologicalSpace X]
    {g : C(X, loopCircle)} (hg : g.Nullhomotopic) :
    ∃ l : C(X, ℝ), ∀ x, (l x : loopCircle) = g x := by
  obtain ⟨y, ⟨H⟩⟩ := hg
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective y
  have hcov : IsCoveringMap (fun t : ℝ => (t : loopCircle)) :=
    AddCircle.isCoveringMap_coe (1 : ℝ)
  have hzero : ∀ x, H.symm (0, x) = ((ContinuousMap.const X a) x : loopCircle) := by
    intro x
    exact (H.symm.apply_zero x).trans ha.symm
  let L := hcov.liftHomotopy H.symm.toContinuousMap (ContinuousMap.const X a) hzero
  refine ⟨⟨fun x => L (1, x), L.continuous.comp (continuous_const.prodMk continuous_id)⟩, ?_⟩
  intro x
  exact (congrFun (hcov.liftHomotopy_lifts H.symm.toContinuousMap
    (ContinuousMap.const X a) hzero) (1, x)).trans (H.symm.apply_one x)

theorem IsCylindricalDiagram.exists_meridian_height_lift_of_nullhomotopic
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E × ℝ → F} {P : Set E} {S J : Set F}
    (hf : IsCylindricalDiagram f P S) (hP : IsCompact P)
    (hends : ∀ x ∈ P, f (x, 0) = f (x, 1)) (hJS : J ⊆ S)
    (hnull : (⟨inclusion hJS, continuous_inclusion hJS⟩ : C(J, S)).Nullhomotopic) :
    ∃ e : S ≃ₜ (P × loopCircle),
      (∀ (x : P) (t : Icc (0 : ℝ) 1), (e.symm (x, (t : ℝ)) : F) = f (x, t)) ∧
      ∃ l : C(J, ℝ), (∀ x, (l x : loopCircle) = (e ⟨x.1, hJS x.2⟩).2) ∧
        ∀ x : J, x.1 ∈ f '' (P ×ˢ {(0 : ℝ)}) ↔ ∃ m : ℤ, l x = m := by
  obtain ⟨e, he⟩ := hf.exists_homeomorph_prod_circle_of_eq_ends hP hends
  let π : C(S, loopCircle) := ⟨fun y => (e y).2, continuous_snd.comp e.continuous⟩
  obtain ⟨l, hl⟩ := exists_real_circle_lift_of_nullhomotopic (hnull.comp_right π)
  change ∀ x : J, (l x : loopCircle) = (e ⟨x.1, hJS x.2⟩).2 at hl
  refine ⟨e, he, l, hl, ?_⟩
  intro x
  have hzero : x.1 ∈ f '' (P ×ˢ {(0 : ℝ)}) ↔ (e ⟨x.1, hJS x.2⟩).2 = 0 := by
    constructor
    · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, hxy⟩
      have ht' : t = 0 := ht
      subst t
      have hx : e.symm (⟨y, hy⟩, (0 : loopCircle)) = (⟨x.1, hJS x.2⟩ : S) := by
        apply Subtype.ext
        exact (he ⟨y, hy⟩ 0).trans hxy
      rw [← hx, e.apply_symm_apply]
    · intro hz
      have hx := he (e ⟨x.1, hJS x.2⟩).1 0
      change (e.symm ((e ⟨x.1, hJS x.2⟩).1, (0 : loopCircle)) : F) =
        f ((e ⟨x.1, hJS x.2⟩).1, 0) at hx
      have hp : ((e ⟨x.1, hJS x.2⟩).1, (0 : loopCircle)) = e ⟨x.1, hJS x.2⟩ :=
        Prod.ext rfl hz.symm
      rw [hp, e.symm_apply_apply] at hx
      exact ⟨(_, 0), ⟨(e ⟨x.1, hJS x.2⟩).1.2, rfl⟩, hx.symm⟩
  rw [hzero, ← hl x]
  simpa only [zsmul_eq_mul, mul_one, eq_comm] using
    (AddCircle.coe_eq_zero_iff (p := (1 : ℝ)) (x := l x))

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34MeridianBigonLift.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34MeridianBigonStrip.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsCylindricalDiagram.exists_upper_returning_arc_in_strip
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E × ℝ → F} {P B : Set E} {S : Set F}
    (hf : IsCylindricalDiagram f P S) (hP : IsPolyhedron P) (hBP : B ⊆ P)
    (e : S ≃ₜ (P × loopCircle))
    (he : ∀ (x : P) (t : Icc (0 : ℝ) 1), (e.symm (x, (t : ℝ)) : F) = f (x, t))
    {β : ℝ → F} (hβ : IsPLHomeomorphOn β (Icc 0 1) (β '' Icc 0 1))
    (hβside : β '' Icc 0 1 ⊆ f '' (B ×ˢ Icc 0 1)) {g : F → ℝ}
    (hlift : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ht : β t ∈ S,
      (e ⟨β t, ht⟩).2 = (g (β t) : loopCircle))
    {m : ℤ} (hzero : g (β 0) = m) (hone : g (β 1) = m)
    (hopen : ∀ t ∈ Ioo (0 : ℝ) 1, g (β t) < m) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, (m : ℝ) - δ ≤ g (β t) ∧ g (β t) ≤ m) :
    ∃ (a : ℝ) (γ : ℝ → E × ℝ), 0 < a ∧ a < 1 ∧
      IsPLHomeomorphOn γ (Icc 0 1) (γ '' Icc 0 1) ∧
      γ '' Icc 0 1 ⊆ B ×ˢ Ioc a 1 ∧
      (γ '' Icc 0 1) ∩ (B ×ˢ ({1} : Set ℝ)) = {γ 0, γ 1} ∧
      (∀ t ∈ Icc (0 : ℝ) 1, f (γ t) = β t) ∧
      f '' (γ '' Icc 0 1) = β '' Icc 0 1 := by
  classical
  let a : ℝ := (1 - δ) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have ha1 : a < 1 := by dsimp [a]; linarith
  have hgap : a < 1 - δ := by dsimp [a]; linarith
  have hstrip := hf.isPLHomeomorphOn_strip hP ha.le le_rfl (Or.inl ha)
  have hβstrip : β '' Icc 0 1 ⊆ f '' (P ×ˢ Icc a 1) := by
    rintro y ⟨t, ht, rfl⟩
    obtain ⟨⟨x, u⟩, ⟨hxB, hu⟩, hxu⟩ := hβside ⟨t, ht, rfl⟩
    have hys : β t ∈ S := hf.image_eq ▸ ⟨(x, u), ⟨hBP hxB, hu⟩, hxu⟩
    let v : ℝ := g (β t) - m + 1
    have hv : v ∈ Icc a 1 := by
      obtain ⟨hl, hu⟩ := hbound t ht
      dsimp [v]
      exact ⟨by linarith, by linarith⟩
    have hm : ((m : ℝ) : loopCircle) = 0 := by
      apply (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr
      exact ⟨m, by simp only [zsmul_eq_mul, mul_one]⟩
    have hvcoe : (v : loopCircle) = (g (β t) : loopCircle) := by
      change ((g (β t) - (m : ℝ) + 1 : ℝ) : loopCircle) = _
      rw [AddCircle.coe_add, AddCircle.coe_sub, hm, AddCircle.coe_period, sub_zero, add_zero]
    have hxu' : e.symm (⟨x, hBP hxB⟩, (u : loopCircle)) = (⟨β t, hys⟩ : S) := by
      apply Subtype.ext
      exact (he ⟨x, hBP hxB⟩ ⟨u, hu⟩).trans hxu
    have hucoe : (u : loopCircle) = (g (β t) : loopCircle) := by
      rw [← hlift t ht hys, ← hxu', e.apply_symm_apply]
    have hxv := he ⟨x, hBP hxB⟩ ⟨v, ha.le.trans hv.1, hv.2⟩
    change (e.symm (⟨x, hBP hxB⟩, (v : loopCircle)) : F) = f (x, v) at hxv
    rw [hvcoe, ← hucoe, hxu'] at hxv
    exact ⟨(x, v), ⟨hBP hxB, hv⟩, hxv.symm⟩
  let γ : ℝ → E × ℝ := Function.invFunOn f (P ×ˢ Icc a 1) ∘ β
  have hγ := hβ.trans (hstrip.symm.restrict
    ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hβ).isPolyhedron hβstrip)
  have hγimage : Function.invFunOn f (P ×ˢ Icc a 1) '' (β '' Icc 0 1) =
      γ '' Icc 0 1 := image_image _ _ _
  rw [hγimage] at hγ
  have hγmap (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : f (γ t) = β t :=
    hstrip.bijOn.invOn_invFunOn.2 (hβstrip ⟨t, ht, rfl⟩)
  have hγcoord (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (γ t).1 ∈ B ∧ (γ t).2 = g (β t) - m + 1 := by
    obtain ⟨⟨x, u⟩, ⟨hxB, hu⟩, hxu⟩ := hβside ⟨t, ht, rfl⟩
    have hγP := hstrip.symm.bijOn.mapsTo (hβstrip ⟨t, ht, rfl⟩)
    have hys : β t ∈ S := hf.image_eq ▸ ⟨(x, u), ⟨hBP hxB, hu⟩, hxu⟩
    have hγe := he ⟨(γ t).1, hγP.1⟩
      ⟨(γ t).2, ha.le.trans hγP.2.1, hγP.2.2⟩
    have hxe := he ⟨x, hBP hxB⟩ ⟨u, hu⟩
    have hex : (e ⟨β t, hys⟩).1 = ⟨x, hBP hxB⟩ := by
      have hh : e.symm (⟨x, hBP hxB⟩, (u : loopCircle)) = (⟨β t, hys⟩ : S) :=
        Subtype.ext (hxe.trans hxu)
      rw [← hh, e.apply_symm_apply]
    have heγ : e.symm (⟨(γ t).1, hγP.1⟩, ((γ t).2 : loopCircle)) =
        (⟨β t, hys⟩ : S) := Subtype.ext (hγe.trans (hγmap t ht))
    have hfst : (γ t).1 = x := by
      rw [← heγ, e.apply_symm_apply] at hex
      exact congrArg Subtype.val hex
    refine ⟨hfst ▸ hxB, ?_⟩
    have hcoe : ((γ t).2 : loopCircle) = (g (β t) : loopCircle) := by
      rw [← hlift t ht hys, ← heγ, e.apply_symm_apply]
    have hm : ((m : ℝ) : loopCircle) = 0 := by
      apply (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr
      exact ⟨m, by simp only [zsmul_eq_mul, mul_one]⟩
    apply (AddCircle.coe_eq_coe_iff_of_mem_Ioc
      (p := (1 : ℝ)) (a := 0) ⟨ha.trans_le hγP.2.1, by simpa using hγP.2.2⟩
      (show g (β t) - m + 1 ∈ Ioc (0 : ℝ) (0 + 1) from by
        obtain ⟨hl, hu⟩ := hbound t ht
        constructor <;> linarith)).mp
    rw [AddCircle.coe_add, AddCircle.coe_sub, hm, AddCircle.coe_period,
      sub_zero, add_zero]
    exact hcoe
  have hγside : γ '' Icc 0 1 ⊆ B ×ˢ Ioc a 1 := by
    rintro z ⟨t, ht, rfl⟩
    obtain ⟨hB, hheight⟩ := hγcoord t ht
    obtain ⟨hl, hu⟩ := hbound t ht
    exact ⟨hB, by rw [hheight]; linarith, by rw [hheight]; linarith⟩
  refine ⟨a, γ, ha, ha1, hγ, hγside, ?_, hγmap, ?_⟩
  · ext z
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, -, htop⟩
      rcases ht.1.eq_or_lt with ht0 | ht0
      · exact Or.inl (congrArg γ ht0.symm)
      · rcases ht.2.eq_or_lt with ht1 | ht1
        · exact Or.inr (congrArg γ ht1)
        · have hc := (hγcoord t ht).2
          have ho := hopen t ⟨ht0, ht1⟩
          have : (γ t).2 = 1 := htop
          linarith
    · rintro (rfl | rfl)
      · refine ⟨⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩,
          (hγcoord 0 ⟨le_rfl, zero_le_one⟩).1, ?_⟩
        rw [(hγcoord 0 ⟨le_rfl, zero_le_one⟩).2, hzero, sub_self, zero_add]
        rfl
      · refine ⟨⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩,
          (hγcoord 1 ⟨zero_le_one, le_rfl⟩).1, ?_⟩
        rw [(hγcoord 1 ⟨zero_le_one, le_rfl⟩).2, hone, sub_self, zero_add]
        rfl
  · rw [image_image]
    exact image_congr fun t ht => hγmap t ht

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34MeridianBigonStrip.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34MeridianReturningDisk.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsCylindricalDiagram.exists_returning_disk_of_upper_height_arc
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E × ℝ → F} {P : Set E} {S : Set F} {r : (Fin 3 → ℝ) → E}
    (hf : IsCylindricalDiagram f P S) (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) P)
    (e : S ≃ₜ (P × loopCircle))
    (he : ∀ (x : P) (t : Icc (0 : ℝ) 1), (e.symm (x, (t : ℝ)) : F) = f (x, t))
    {β : ℝ → F} (hβ : IsPLHomeomorphOn β (Icc 0 1) (β '' Icc 0 1))
    (hβside : β '' Icc 0 1 ⊆ f '' ((r '' stdSimplexBoundary 2) ×ˢ Icc 0 1))
    {g : F → ℝ} (hlift : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ht : β t ∈ S,
      (e ⟨β t, ht⟩).2 = (g (β t) : loopCircle))
    {m : ℤ} (hzero : g (β 0) = m) (hone : g (β 1) = m)
    (hopen : ∀ t ∈ Ioo (0 : ℝ) 1, g (β t) < m) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, (m : ℝ) - δ ≤ g (β t) ∧ g (β t) ≤ m) :
    ∃ (D A : Set F) (q : (Fin 3 → ℝ) → F),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ IsPLBall 1 A ∧
      D ⊆ f '' ((r '' stdSimplexBoundary 2) ×ˢ Icc 0 1) ∧
      q '' stdSimplexBoundary 2 = (β '' Icc 0 1) ∪ A ∧
      D ∩ (f '' (P ×ˢ ({0} : Set ℝ))) = A := by
  classical
  have hP : IsPLBall 2 P := ⟨r, hr⟩
  have hBP : r '' stdSimplexBoundary 2 ⊆ P :=
    (image_mono (s := stdSimplexBoundary 2)
      (t := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) fun _ hx => hx.1).trans hr.image_eq.subset
  obtain ⟨a, γ, ha, ha1, hγ, hγside, hγtop, -, hγimage⟩ :=
    hf.exists_upper_returning_arc_in_strip hP.isPolyhedron hBP e he hβ hβside hlift
      hzero hone hopen hδ hδ1 hbound
  have hγbase : Disjoint (γ '' Icc 0 1) (P ×ˢ ({a} : Set ℝ)) := by
    refine disjoint_left.mpr fun z hz hzbase => ?_
    exact (hγside hz).2.1.ne' hzbase.2
  obtain ⟨D, A, q, hq, hA, hDside, hqbd, hDtop⟩ :=
    exists_disk_of_lateral_returning_arc hr ha1 hγ
      (hγside.trans (prod_mono_right Ioc_subset_Icc_self)) hγtop hγbase
  have hDstrip : D ⊆ P ×ˢ Icc a 1 :=
    hDside.trans (prod_mono hBP Ioc_subset_Icc_self)
  have hAD : A ⊆ D := hDtop ▸ inter_subset_left
  have hAstrip := hAD.trans hDstrip
  have hstrip := hf.isPLHomeomorphOn_strip hP.isPolyhedron ha.le le_rfl (Or.inl ha)
  have hDpoly : IsPolyhedron D := (show IsPLBall 2 D from ⟨q, hq⟩).isPolyhedron
  have hDmap := hstrip.restrict hDpoly hDstrip
  refine ⟨f '' D, f '' A, f ∘ q, hq.trans hDmap,
    hA.of_isPLHomeomorphOn (hstrip.restrict hA.isPolyhedron hAstrip), ?_, ?_, ?_⟩
  · exact image_mono (hDside.trans (prod_mono_right
      (fun _ ht => ⟨ha.le.trans ht.1.le, ht.2⟩)))
  · change (fun x => f (q x)) '' stdSimplexBoundary 2 = _
    rw [← image_image f q, hqbd, image_union, hγimage]
  · rw [← hf.image_top_eq_bottom]
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, y, hy, hyx⟩
      have hystrip : y ∈ P ×ˢ Icc a 1 := ⟨hy.1, hy.2.symm ▸ ⟨ha1.le, le_rfl⟩⟩
      have hxy := hstrip.bijOn.injOn (hDstrip hx) hystrip hyx.symm
      have hxA : x ∈ A := hDtop ▸ ⟨hx, (hDside hx).1,
        (congrArg Prod.snd hxy).trans hy.2⟩
      exact ⟨x, hxA, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have hxD : x ∈ D ∩ ((r '' stdSimplexBoundary 2) ×ˢ ({1} : Set ℝ)) :=
        hDtop.symm ▸ hx
      exact ⟨⟨x, hxD.1, rfl⟩, x, ⟨hBP hxD.2.1, hxD.2.2⟩, rfl⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34MeridianReturningDisk.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34MeridianHeightSides.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem eventually_sub_eq_of_circle_lifts {X : Type*} [TopologicalSpace X]
    {Q : Set X} {g h : X → ℝ} (hg : ContinuousOn g Q) (hh : ContinuousOn h Q)
    (hcoe : ∀ y ∈ Q, (g y : loopCircle) = (h y : loopCircle)) {x : X} (hx : x ∈ Q) :
    ∀ᶠ y in 𝓝[Q] x, g y - g x = h y - h x := by
  have hcov : IsCoveringMap (fun t : ℝ => (t : loopCircle)) :=
    AddCircle.isCoveringMap_coe (1 : ℝ)
  obtain ⟨U, hU, hxU, hinj⟩ := hcov.isLocalHomeomorph.isLocallyInjective (g x)
  have ht : ContinuousWithinAt (fun y => h y + g x - h x) Q x :=
    ((hh x hx).add continuousWithinAt_const).sub continuousWithinAt_const
  have htU : ∀ᶠ y in 𝓝[Q] x, h y + g x - h x ∈ U := by
    apply ht.preimage_mem_nhdsWithin
    exact hU.mem_nhds (by simpa only [add_sub_cancel_left] using hxU)
  filter_upwards [(hg x hx).preimage_mem_nhdsWithin (hU.mem_nhds hxU), htU,
    self_mem_nhdsWithin] with y hyU hyU' hyQ
  have hycoe : (g y : loopCircle) = ((h y + g x - h x : ℝ) : loopCircle) := by
    rw [AddCircle.coe_sub, AddCircle.coe_add, hcoe y hyQ, hcoe x hx,
      add_sub_cancel_right]
  have hy := hinj hyU hyU' hycoe
  linarith

theorem mem_closure_height_sides_of_circle_lifts {X : Type*} [TopologicalSpace X]
    {Q : Set X} {g h : X → ℝ} (hg : ContinuousOn g Q) (hh : ContinuousOn h Q)
    (hcoe : ∀ y ∈ Q, (g y : loopCircle) = (h y : loopCircle)) {x : X} (hx : x ∈ Q)
    (hbelow : x ∈ closure (Q ∩ {y | h y < h x}))
    (habove : x ∈ closure (Q ∩ {y | h x < h y})) :
    x ∈ closure (Q ∩ {y | g y < g x}) ∧
      x ∈ closure (Q ∩ {y | g x < g y}) := by
  have heq := eventually_nhdsWithin_iff.mp (eventually_sub_eq_of_circle_lifts hg hh hcoe hx)
  constructor
  · apply mem_closure_iff_frequently.mpr
    apply ((mem_closure_iff_frequently.mp hbelow).and_eventually heq).mono
    rintro y ⟨⟨hyQ, hyh⟩, hyeq⟩
    change h y < h x at hyh
    exact ⟨hyQ, by change g y < g x; have := hyeq hyQ; linarith⟩
  · apply mem_closure_iff_frequently.mpr
    apply ((mem_closure_iff_frequently.mp habove).and_eventually heq).mono
    rintro y ⟨⟨hyQ, hyh⟩, hyeq⟩
    change h x < h y at hyh
    exact ⟨hyQ, by change g x < g y; have := hyeq hyQ; linarith⟩

theorem IsCylindricalDiagram.exists_lift_height_sides_of_regular_slice
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × ℝ → F} {P : Set E} {S J : Set F}
    (hf : IsCylindricalDiagram f P S) (e : S ≃ₜ (P × loopCircle))
    (he : ∀ (x : P) (t : Icc (0 : ℝ) 1), (e.symm (x, (t : ℝ)) : F) = f (x, t))
    {g : F → ℝ} (hg : ContinuousOn g J) {r : ℝ}
    (hlift : ∀ y ∈ J, ∀ hy : y ∈ S, (g y : loopCircle) = (e ⟨y, hy⟩).2 - r)
    (K : Geometry.SimplicialComplex ℝ (E × ℝ)) [Finite K.faces]
    (hcard : ∀ s ∈ K.faces, s.card ≤ 2) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hK : K.space = (P ×ˢ Icc a b) ∩ f ⁻¹' J)
    (hr : r ∉ Prod.snd '' K.vertices) {x : E × ℝ}
    (hx : x ∈ K.space ∩ {y | y.2 = r}) :
    (∃ y ∈ J, g y < g (f x)) ∧ ∃ y ∈ J, g (f x) < g y := by
  have hKP : K.space ⊆ P ×ˢ Icc (0 : ℝ) 1 := by
    rw [hK]
    exact fun _ hy => ⟨hy.1.1, ha.trans hy.1.2.1, hy.1.2.2.trans hb⟩
  have hKJ : MapsTo f K.space J := fun y hy => (hK ▸ hy).2
  have hgf : ContinuousOn (g ∘ f) K.space :=
    hg.comp (hf.isPiecewiseAffineOn.continuousOn.mono hKP) hKJ
  have hcoe (y : E × ℝ) (hy : y ∈ K.space) :
      ((g ∘ f) y : loopCircle) = ((y.2 - r : ℝ) : loopCircle) := by
    have hyP := hKP hy
    have hys : f y ∈ S := hf.image_eq ▸ ⟨y, hyP, rfl⟩
    have hye : e.symm (⟨y.1, hyP.1⟩, (y.2 : loopCircle)) = (⟨f y, hys⟩ : S) := by
      apply Subtype.ext
      exact he ⟨y.1, hyP.1⟩ ⟨y.2, hyP.2⟩
    change (g (f y) : loopCircle) = _
    rw [hlift (f y) (hKJ hy) hys, ← hye, e.apply_symm_apply, AddCircle.coe_sub]
  obtain ⟨hlo, hhi⟩ := mem_closure_height_sides_of_notMem_vertex_image K hcard
    (LinearMap.snd ℝ E ℝ) hr hx
  have hxr : x.2 = r := hx.2
  have hEqlo : K.space ∩ {y | y.2 - r < x.2 - r} = K.space ∩ {y | y.2 < r} := by
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq, hxr, sub_self, sub_lt_zero]
  have hEqhi : K.space ∩ {y | x.2 - r < y.2 - r} = K.space ∩ {y | r < y.2} := by
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq, hxr, sub_self, sub_pos]
  obtain ⟨hlo', hhi'⟩ := mem_closure_height_sides_of_circle_lifts hgf
    (continuous_snd.sub continuous_const).continuousOn hcoe hx.1
    (hEqlo.symm ▸ hlo) (hEqhi.symm ▸ hhi)
  obtain ⟨y, hyK, hy⟩ := closure_nonempty_iff.mp ⟨x, hlo'⟩
  obtain ⟨z, hzK, hz⟩ := closure_nonempty_iff.mp ⟨x, hhi'⟩
  exact ⟨⟨f y, hKJ hyK, hy⟩, f z, hKJ hzK, hz⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34MeridianHeightSides.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34MeridianLocalHeightSides.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsCylindricalDiagram.exists_lift_height_sides_of_slice_germs
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × ℝ → F} {P : Set E} {S J : Set F}
    (hf : IsCylindricalDiagram f P S) (e : S ≃ₜ (P × loopCircle))
    (he : ∀ (x : P) (t : Icc (0 : ℝ) 1), (e.symm (x, (t : ℝ)) : F) = f (x, t))
    {g : F → ℝ} (hg : ContinuousOn g J) {r : ℝ}
    (hlift : ∀ y ∈ J, ∀ hy : y ∈ S, (g y : loopCircle) = (e ⟨y, hy⟩).2 - r)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) {x : E × ℝ}
    (hx : x ∈ ((P ×ˢ Icc a b) ∩ f ⁻¹' J) ∩ {y | y.2 = r})
    (hbelow : x ∈ closure (((P ×ˢ Icc a b) ∩ f ⁻¹' J) ∩ {y | y.2 < r}))
    (habove : x ∈ closure (((P ×ˢ Icc a b) ∩ f ⁻¹' J) ∩ {y | r < y.2})) :
    (∃ y ∈ J, g y < g (f x)) ∧ ∃ y ∈ J, g (f x) < g y := by
  let Q := (P ×ˢ Icc a b) ∩ f ⁻¹' J
  have hQP : Q ⊆ P ×ˢ Icc (0 : ℝ) 1 :=
    fun _ hy => ⟨hy.1.1, ha.trans hy.1.2.1, hy.1.2.2.trans hb⟩
  have hQJ : MapsTo f Q J := fun _ hy => hy.2
  have hgf : ContinuousOn (g ∘ f) Q :=
    hg.comp (hf.isPiecewiseAffineOn.continuousOn.mono hQP) hQJ
  have hcoe (y : E × ℝ) (hy : y ∈ Q) :
      ((g ∘ f) y : loopCircle) = ((y.2 - r : ℝ) : loopCircle) := by
    have hyP := hQP hy
    have hys : f y ∈ S := hf.image_eq ▸ ⟨y, hyP, rfl⟩
    have hye : e.symm (⟨y.1, hyP.1⟩, (y.2 : loopCircle)) = (⟨f y, hys⟩ : S) := by
      apply Subtype.ext
      exact he ⟨y.1, hyP.1⟩ ⟨y.2, hyP.2⟩
    change (g (f y) : loopCircle) = _
    rw [hlift (f y) (hQJ hy) hys, ← hye, e.apply_symm_apply, AddCircle.coe_sub]
  have hxr : x.2 = r := hx.2
  have hEqlo : Q ∩ {y | y.2 - r < x.2 - r} = Q ∩ {y | y.2 < r} := by
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq, hxr, sub_self, sub_lt_zero]
  have hEqhi : Q ∩ {y | x.2 - r < y.2 - r} = Q ∩ {y | r < y.2} := by
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq, hxr, sub_self, sub_pos]
  obtain ⟨hlo, hhi⟩ := mem_closure_height_sides_of_circle_lifts hgf
    (continuous_snd.sub continuous_const).continuousOn hcoe hx.1
    (hEqlo.symm ▸ hbelow) (hEqhi.symm ▸ habove)
  obtain ⟨y, hyQ, hy⟩ := closure_nonempty_iff.mp ⟨x, hlo⟩
  obtain ⟨z, hzQ, hz⟩ := closure_nonempty_iff.mp ⟨x, hhi⟩
  exact ⟨⟨f y, hQJ hyQ, hy⟩, f z, hQJ hzQ, hz⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34MeridianLocalHeightSides.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34MeridianBigonArc.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLSphere.exists_returning_arc_of_integer_height_marks {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Q : Set E} (hQ : IsPLSphere 1 Q) {n : ℕ} (hn : 0 < n)
    (q : Fin n → E) (hq : ∀ i, q i ∈ Q) (hinj : Function.Injective q)
    {g : E → ℝ} (hg : ContinuousOn g Q)
    (hmarks : ∀ x ∈ Q, (∃ m : ℤ, g x = m) ↔ ∃ i, q i = x)
    (hcross : ∀ i, (∃ a ∈ Q, g a < g (q i)) ∧ ∃ b ∈ Q, g (q i) < g b) :
    ∃ (i j : Fin n) (m : ℤ) (β : ℝ → E), i ≠ j ∧
      IsPLHomeomorphOn β (Icc 0 1) (β '' Icc 0 1) ∧ β 0 = q i ∧ β 1 = q j ∧
      β '' Icc 0 1 ⊆ Q ∧ (∀ k, q k ∉ β '' Ioo 0 1) ∧
      g (q i) = m ∧ g (q j) = m ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, (m : ℝ) < g (β t) ∧ g (β t) < m + 1) ∧
      IsClosed (Q \ β '' Ioo 0 1) ∧
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, (m : ℝ) ≤ g (β t) ∧ g (β t) ≤ m + δ := by
  classical
  have htwo : 1 < n := by
    by_contra hnot
    have hn1 : n = 1 := by omega
    let i : Fin n := ⟨0, hn⟩
    obtain ⟨⟨a, ha, halt⟩, b, hb, hblt⟩ := hcross i
    have hane : a ≠ q i := fun heq => halt.ne (congrArg g heq)
    have hbne : b ≠ q i := fun heq => hblt.ne' (congrArg g heq)
    have hconn := (hQ.isConnected_sdiff_singleton_one (q i)).isPreconnected
    obtain ⟨x, hx, hgx⟩ := hconn.intermediate_value ⟨ha, hane⟩ ⟨hb, hbne⟩
      (hg.mono sdiff_subset) ⟨halt.le, hblt.le⟩
    obtain ⟨m, hm⟩ := (hmarks (q i) (hq i)).mpr ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := (hmarks x hx.1).mp ⟨m, hgx.trans hm⟩
    have hji : j = i := Fin.ext (by have := j.isLt; have := i.isLt; omega)
    exact hx.2 (hj.symm.trans (congrArg q hji))
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => g (q i))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨m, hm⟩ := (hmarks (q i₀) (hq i₀)).mpr ⟨i₀, rfl⟩
  have hmax' (i : Fin n) : g (q i) ≤ (m : ℝ) := hm ▸ hmax i (Finset.mem_univ i)
  obtain ⟨b, hbQ, hbg⟩ := (hcross i₀).2
  rw [hm] at hbg
  obtain ⟨r, hmr, hr⟩ := exists_between (lt_min hbg (by linarith : (m : ℝ) < m + 1))
  obtain ⟨s, hsQ, hgs⟩ := hQ.isConnected_one.isPreconnected.intermediate_value
    (hq i₀) hbQ hg ⟨hm ▸ hmr.le, (hr.trans_le (min_le_left _ _)).le⟩
  have hsr : (m : ℝ) < g s ∧ g s < m + 1 := by
    rw [hgs]
    exact ⟨hmr, hr.trans_le (min_le_right _ _)⟩
  have hsq : ∀ i, q i ≠ s := fun i heq =>
    (not_le_of_gt hsr.1) (heq ▸ hmax' i)
  obtain ⟨i, j, β, hij, hβ, hzero, hone, hβQ, hsβ, hno, hclosed⟩ :=
    hQ.exists_arc_between_adjacent_marks htwo q hq hinj hsQ hsq
  have hcont : ContinuousOn (g ∘ β) (Icc (0 : ℝ) 1) := hg.comp
    hβ.isPiecewiseAffineOn.continuousOn (fun t ht => hβQ ⟨t, ht, rfl⟩)
  have havoid (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (z : ℤ) : g (β t) ≠ z := by
    intro heq
    obtain ⟨k, hk⟩ := (hmarks (β t) (hβQ ⟨t, Ioo_subset_Icc_self ht, rfl⟩)).mp ⟨z, heq⟩
    exact hno k ⟨t, ht, hk.symm⟩
  have hpre : IsPreconnected ((g ∘ β) '' Ioo (0 : ℝ) 1) :=
    isPreconnected_Ioo.image (g ∘ β) (hcont.mono Ioo_subset_Icc_self)
  have hfront : Disjoint ((g ∘ β) '' Ioo (0 : ℝ) 1)
      (frontier (Ioo (m : ℝ) (m + 1))) := by
    rw [frontier_Ioo (by linarith : (m : ℝ) < m + 1)]
    refine disjoint_left.mpr ?_
    rintro y ⟨t, ht, rfl⟩ (heq | heq)
    · exact havoid t ht m heq
    · apply havoid t ht (m + 1)
      simpa only [Int.cast_add, Int.cast_one, mem_singleton_iff, Function.comp_apply] using heq
  have hsub : (g ∘ β) '' Ioo (0 : ℝ) 1 ⊆ Ioo (m : ℝ) (m + 1) := by
    obtain ⟨t, ht, hts⟩ := hsβ
    exact IsPreconnected.subset_of_disjoint_frontier hpre
      ⟨g s, ⟨t, ht, congrArg g hts⟩, hsr⟩ hfront
  have hcontcl : ContinuousOn (g ∘ β) (closure (Ioo (0 : ℝ) 1)) := by
    rw [closure_Ioo zero_ne_one]
    exact hcont
  have hcl := (show MapsTo (g ∘ β) (Ioo (0 : ℝ) 1) (Ioo (m : ℝ) (m + 1)) from
    fun t ht => hsub ⟨t, ht, rfl⟩).closure_of_continuousOn hcontcl
  rw [closure_Ioo zero_ne_one, closure_Ioo (by linarith : (m : ℝ) ≠ m + 1)] at hcl
  have hzero' : (m : ℝ) ≤ g (q i) := by
    simpa only [Function.comp_apply, hzero] using (hcl ⟨le_rfl, zero_le_one⟩).1
  have hone' : (m : ℝ) ≤ g (q j) := by
    simpa only [Function.comp_apply, hone] using (hcl ⟨zero_le_one, le_rfl⟩).1
  have hzeroeq := le_antisymm (hmax' i) hzero'
  have honeeq := le_antisymm (hmax' j) hone'
  obtain ⟨t₀, ht₀, hmaxβ⟩ := isCompact_Icc.exists_isMaxOn
    ⟨(0 : ℝ), le_rfl, zero_le_one⟩ hcont
  have hmaxlt : g (β t₀) < (m : ℝ) + 1 := by
    rcases ht₀.1.eq_or_lt with ht | ht
    · rw [← ht, hzero, hzeroeq]
      linarith
    · rcases ht₀.2.eq_or_lt with ht' | ht'
      · rw [ht', hone, honeeq]
        linarith
      · exact (hsub ⟨t₀, ⟨ht, ht'⟩, rfl⟩).2
  have hmaxgt : (m : ℝ) < g (β t₀) :=
    lt_of_lt_of_le (hsub ⟨1 / 2, by norm_num, rfl⟩).1
      (hmaxβ (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1))
  exact ⟨i, j, m, β, hij, hβ, hzero, hone, hβQ, hno, le_antisymm (hmax' i) hzero',
    le_antisymm (hmax' j) hone', fun t ht => hsub ⟨t, ht, rfl⟩, hclosed,
    g (β t₀) - m, sub_pos.mpr hmaxgt, by linarith,
    fun t ht => ⟨(hcl ht).1, by
      have hh : g (β t) ≤ g (β t₀) := hmaxβ ht
      linarith⟩⟩

theorem IsPLSphere.exists_upper_returning_arc_of_integer_height_marks {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Q : Set E} (hQ : IsPLSphere 1 Q) {n : ℕ} (hn : 0 < n)
    (q : Fin n → E) (hq : ∀ i, q i ∈ Q) (hinj : Function.Injective q)
    {g : E → ℝ} (hg : ContinuousOn g Q)
    (hmarks : ∀ x ∈ Q, (∃ m : ℤ, g x = m) ↔ ∃ i, q i = x)
    (hcross : ∀ i, (∃ a ∈ Q, g a < g (q i)) ∧ ∃ b ∈ Q, g (q i) < g b) :
    ∃ (i j : Fin n) (m : ℤ) (β : ℝ → E), i ≠ j ∧
      IsPLHomeomorphOn β (Icc 0 1) (β '' Icc 0 1) ∧ β 0 = q i ∧ β 1 = q j ∧
      β '' Icc 0 1 ⊆ Q ∧ (∀ k, q k ∉ β '' Ioo 0 1) ∧
      g (q i) = m ∧ g (q j) = m ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, (m : ℝ) - 1 < g (β t) ∧ g (β t) < m) ∧
      IsClosed (Q \ β '' Ioo 0 1) ∧
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, (m : ℝ) - δ ≤ g (β t) ∧ g (β t) ≤ m := by
  have hmarks' : ∀ x ∈ Q, (∃ m : ℤ, -g x = m) ↔ ∃ i, q i = x := by
    intro x hx
    rw [← hmarks x hx]
    constructor <;> rintro ⟨m, hm⟩ <;> refine ⟨-m, ?_⟩ <;> push_cast <;> linarith
  have hcross' : ∀ i, (∃ a ∈ Q, -g a < -g (q i)) ∧ ∃ b ∈ Q, -g (q i) < -g b := by
    intro i
    obtain ⟨⟨a, ha, halt⟩, b, hb, hblt⟩ := hcross i
    exact ⟨⟨b, hb, neg_lt_neg hblt⟩, a, ha, neg_lt_neg halt⟩
  obtain ⟨i, j, m, β, hij, hβ, hzero, hone, hβQ, hno, hmi, hmj, hheight,
    hclosed, δ, hδ, hδ1, hbound⟩ :=
    hQ.exists_returning_arc_of_integer_height_marks hn q hq hinj hg.neg hmarks' hcross'
  simp only [Pi.neg_apply] at hmi hmj hheight hbound
  refine ⟨i, j, -m, β, hij, hβ, hzero, hone, hβQ, hno, ?_, ?_, ?_, hclosed,
    δ, hδ, hδ1, ?_⟩
  · push_cast
    linarith
  · push_cast
    linarith
  · intro t ht
    obtain ⟨hl, hu⟩ := hheight t ht
    push_cast
    constructor <;> linarith
  · intro t ht
    obtain ⟨hl, hu⟩ := hbound t ht
    push_cast
    constructor <;> linarith

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34MeridianBigonArc.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34NullMeridianReturningDisk.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsCylindricalDiagram.exists_returning_disk_of_nullhomotopic_circle_of_height_germs
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E × ℝ → F} {P : Set E} {S J : Set F} {d : (Fin 3 → ℝ) → E}
    (hf : IsCylindricalDiagram f P S) (hd : IsPLHomeomorphOn d (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) P)
    (hends : ∀ x ∈ P, f (x, 0) = f (x, 1)) (hJ : IsPLSphere 1 J)
    (hJside : J ⊆ f '' ((d '' stdSimplexBoundary 2) ×ˢ Icc 0 1))
    (hJS : J ⊆ S)
    (hnull : (⟨inclusion hJS, continuous_inclusion hJS⟩ : C(J, S)).Nullhomotopic)
    {a b r : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hrab : r ∈ Ioo a b)
    (hfinite : (J ∩ f '' (P ×ˢ {r})).Finite)
    (hgerms : ∀ x ∈ P, f (x, r) ∈ J →
      (x, r) ∈ closure (((P ×ˢ Icc a b) ∩ f ⁻¹' J) ∩ {y | y.2 < r}) ∧
        (x, r) ∈ closure (((P ×ˢ Icc a b) ∩ f ⁻¹' J) ∩ {y | r < y.2}))
    (hne : (J ∩ f '' (P ×ˢ {r})).Nonempty) :
    ∃ (D A : Set F) (q : (Fin 3 → ℝ) → F) (β : ℝ → F),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ IsPLBall 1 A ∧
      IsPLHomeomorphOn β (Icc 0 1) (β '' Icc 0 1) ∧ β 0 ≠ β 1 ∧
      β '' Icc 0 1 ⊆ J ∧ β 0 ∈ f '' (P ×ˢ {r}) ∧ β 1 ∈ f '' (P ×ˢ {r}) ∧
      Disjoint (β '' Ioo 0 1) (f '' (P ×ˢ {r})) ∧ IsClosed (J \ β '' Ioo 0 1) ∧
      D ⊆ f '' ((d '' stdSimplexBoundary 2) ×ˢ Icc 0 1) ∧
      q '' stdSimplexBoundary 2 = (β '' Icc 0 1) ∪ A ∧
      D ∩ (f '' (P ×ˢ {r})) = A := by
  classical
  have hP : IsPLBall 2 P := ⟨d, hd⟩
  have hr01 : r ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_lt hrab.1, hrab.2.trans_le hb⟩
  obtain ⟨e, he⟩ := hf.exists_homeomorph_prod_circle_of_eq_ends hP.isPolyhedron.isCompact hends
  obtain ⟨f', e', hf', hseam, hcarriers, he', he'e⟩ :=
    hf.exists_seam_rotation_with_coordinates hP.isPolyhedron hends hr01 e he
  let π : C(S, loopCircle) := ⟨fun y => (e' y).2, continuous_snd.comp e'.continuous⟩
  obtain ⟨l, hl⟩ := exists_real_circle_lift_of_nullhomotopic (hnull.comp_right π)
  let g : F → ℝ := fun y => if hy : y ∈ J then l ⟨y, hy⟩ else 0
  have hg : ContinuousOn g J := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    convert l.continuous using 1
    ext y
    exact dite_eq_left y.2
  have hgl (y : F) (hy : y ∈ J) :
      (g y : loopCircle) = (e' ⟨y, hJS hy⟩).2 := by
    have hgval : g y = l ⟨y, hy⟩ := dite_eq_left hy
    rw [hgval]
    exact hl ⟨y, hy⟩
  have hgl' (y : F) (hy : y ∈ J) (hyS : y ∈ S) :
      (g y : loopCircle) = (e ⟨y, hyS⟩).2 - r := by
    rw [hgl y hy, he'e]
  let T := J ∩ f '' (P ×ˢ {r})
  have hTfin : T.Finite := hfinite
  let _ : Fintype T := hTfin.fintype
  let ι := Fintype.equivFin T
  let n := Fintype.card T
  let p : Fin n → F := fun i => (ι.symm i).1
  have hp (i : Fin n) : p i ∈ T := (ι.symm i).2
  have hpinj : Function.Injective p := fun i j hij =>
    ι.symm.injective (Subtype.ext hij)
  have hponto {y : F} (hy : y ∈ T) : ∃ i, p i = y := ⟨ι ⟨y, hy⟩, by simp [p]⟩
  have hn : 0 < n := by
    obtain ⟨y, hy⟩ := hne
    let _ : Nonempty T := ⟨⟨y, hy⟩⟩
    exact Fintype.card_pos
  have hmarks : ∀ y ∈ J, (∃ m : ℤ, g y = m) ↔ ∃ i, p i = y := by
    intro y hyJ
    have hzero : (g y : loopCircle) = 0 ↔ y ∈ f '' (P ×ˢ {r}) := by
      rw [hgl' y hyJ (hJS hyJ), sub_eq_zero]
      constructor
      · intro hy
        have hy' := he (e ⟨y, hJS hyJ⟩).1 ⟨r, hr01.1.le, hr01.2.le⟩
        change (e.symm ((e ⟨y, hJS hyJ⟩).1, (r : loopCircle)) : F) =
          f ((e ⟨y, hJS hyJ⟩).1, r) at hy'
        have hpair : ((e ⟨y, hJS hyJ⟩).1, (r : loopCircle)) = e ⟨y, hJS hyJ⟩ :=
          Prod.ext rfl hy.symm
        rw [hpair, e.symm_apply_apply] at hy'
        exact ⟨(_, r), ⟨(e ⟨y, hJS hyJ⟩).1.2, rfl⟩, hy'.symm⟩
      · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, hxy⟩
        have ht' : t = r := ht
        subst t
        have hy' : e.symm (⟨x, hx⟩, (r : loopCircle)) = (⟨y, hJS hyJ⟩ : S) :=
          Subtype.ext ((he ⟨x, hx⟩ ⟨r, hr01.1.le, hr01.2.le⟩).trans hxy)
        rw [← hy', e.apply_symm_apply]
    have hint : (∃ m : ℤ, g y = m) ↔ (g y : loopCircle) = 0 := by
      symm
      simpa only [zsmul_eq_mul, mul_one, eq_comm] using
        (AddCircle.coe_eq_zero_iff (p := (1 : ℝ)) (x := g y))
    rw [hint, hzero]
    exact ⟨fun hy => hponto ⟨hyJ, hy⟩, fun ⟨i, hi⟩ => hi ▸ (hp i).2⟩
  have hcross : ∀ i, (∃ y ∈ J, g y < g (p i)) ∧ ∃ y ∈ J, g (p i) < g y := by
    intro i
    obtain ⟨⟨x, t⟩, ⟨hxP, ht⟩, hxt⟩ := (hp i).2
    have ht' : t = r := ht
    subst t
    have hxJ : f (x, r) ∈ J := hxt.symm ▸ (hp i).1
    obtain ⟨hlo, hhi⟩ := hgerms x hxP hxJ
    simpa only [hxt] using hf.exists_lift_height_sides_of_slice_germs e he hg hgl'
      ha hb ⟨⟨⟨hxP, hrab.1.le, hrab.2.le⟩, hxJ⟩, rfl⟩ hlo hhi
  obtain ⟨i, j, m, β, hij, hβ, hβ0, hβ1, hβJ, havoid, hm0, hm1, hheight,
    hclosed, δ, hδ, hδ1, hbound⟩ :=
    hJ.exists_upper_returning_arc_of_integer_height_marks hn p (fun i => (hp i).1)
      hpinj hg hmarks hcross
  have hbase : d '' stdSimplexBoundary 2 ⊆ P :=
    (image_mono (s := stdSimplexBoundary 2)
      (t := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) fun _ hx => hx.1).trans hd.image_eq.subset
  have hβside : β '' Icc 0 1 ⊆ f' '' ((d '' stdSimplexBoundary 2) ×ˢ Icc 0 1) := by
    rw [hcarriers _ hbase]
    exact hβJ.trans hJside
  obtain ⟨D, A, q, hq, hA, hDside, hqbd, hDM⟩ :=
    hf'.exists_returning_disk_of_upper_height_arc hd e' he' hβ hβside
      (fun t ht _ => (hgl (β t) (hβJ ⟨t, ht, rfl⟩)).symm)
      (hβ0 ▸ hm0) (hβ1 ▸ hm1) (fun t ht => (hheight t ht).2) hδ hδ1 hbound
  have hslice : f' '' (P ×ˢ ({0} : Set ℝ)) = f '' (P ×ˢ ({r} : Set ℝ)) := by
    ext y
    constructor
    · rintro ⟨⟨x, t⟩, ⟨hxP, ht⟩, hxy⟩
      have ht' : t = 0 := ht
      subst t
      exact ⟨(x, r), ⟨hxP, rfl⟩, (hseam x hxP).1.symm.trans hxy⟩
    · rintro ⟨⟨x, t⟩, ⟨hxP, ht⟩, hxy⟩
      have ht' : t = r := ht
      subst t
      exact ⟨(x, 0), ⟨hxP, rfl⟩, (hseam x hxP).1.trans hxy⟩
  rw [hslice] at hDM
  rw [hcarriers _ hbase] at hDside
  refine ⟨D, A, q, β, hq, hA, hβ, ?_, hβJ, hβ0 ▸ (hp i).2, hβ1 ▸ (hp j).2,
    ?_, hclosed, hDside, hqbd, hDM⟩
  · rw [hβ0, hβ1]
    exact fun heq => hij (hpinj heq)
  · refine disjoint_left.mpr fun y hy hyslice => ?_
    obtain ⟨k, hk⟩ := hponto ⟨hβJ ((image_mono Ioo_subset_Icc_self) hy), hyslice⟩
    exact havoid k (hk.symm ▸ hy)

theorem IsCylindricalDiagram.exists_returning_disk_of_nullhomotopic_circle
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E × ℝ → F} {P : Set E} {S J : Set F} {d : (Fin 3 → ℝ) → E}
    (hf : IsCylindricalDiagram f P S) (hd : IsPLHomeomorphOn d (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) P)
    (hends : ∀ x ∈ P, f (x, 0) = f (x, 1)) (hJ : IsPLSphere 1 J)
    (hJside : J ⊆ f '' ((d '' stdSimplexBoundary 2) ×ˢ Icc 0 1))
    (hJS : J ⊆ S)
    (hnull : (⟨inclusion hJS, continuous_inclusion hJS⟩ : C(J, S)).Nullhomotopic)
    (K : Geometry.SimplicialComplex ℝ (E × ℝ)) [Finite K.faces]
    (hcard : ∀ s ∈ K.faces, s.card ≤ 2) {a b r : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hrab : r ∈ Ioo a b) (hK : K.space = (P ×ˢ Icc a b) ∩ f ⁻¹' J)
    (hr : r ∉ Prod.snd '' K.vertices) (hne : (J ∩ f '' (P ×ˢ {r})).Nonempty) :
    ∃ (D A : Set F) (q : (Fin 3 → ℝ) → F) (β : ℝ → F),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ IsPLBall 1 A ∧
      IsPLHomeomorphOn β (Icc 0 1) (β '' Icc 0 1) ∧ β 0 ≠ β 1 ∧
      β '' Icc 0 1 ⊆ J ∧ β 0 ∈ f '' (P ×ˢ {r}) ∧ β 1 ∈ f '' (P ×ˢ {r}) ∧
      Disjoint (β '' Ioo 0 1) (f '' (P ×ˢ {r})) ∧ IsClosed (J \ β '' Ioo 0 1) ∧
      D ⊆ f '' ((d '' stdSimplexBoundary 2) ×ˢ Icc 0 1) ∧
      q '' stdSimplexBoundary 2 = (β '' Icc 0 1) ∪ A ∧
      D ∩ (f '' (P ×ˢ {r})) = A := by
  classical
  have hfinite : (J ∩ f '' (P ×ˢ {r})).Finite := by
    apply ((finite_fiber_of_notMem_vertex_image K hcard (LinearMap.snd ℝ E ℝ) hr).image f).subset
    rintro y ⟨hyJ, z, ⟨hzP, hzr⟩, hzy⟩
    refine ⟨z, ⟨?_, hzr⟩, hzy⟩
    rw [hK]
    exact ⟨⟨hzP, hzr.symm ▸ ⟨hrab.1.le, hrab.2.le⟩⟩,
      by change f z ∈ J; rw [hzy]; exact hyJ⟩
  apply hf.exists_returning_disk_of_nullhomotopic_circle_of_height_germs hd hends hJ
    hJside hJS hnull ha hb hrab hfinite ?_ hne
  intro x hxP hxJ
  have hxK : (x, r) ∈ K.space ∩ {y | y.2 = r} := by
    rw [hK]
    exact ⟨⟨⟨hxP, hrab.1.le, hrab.2.le⟩, hxJ⟩, rfl⟩
  have hh := mem_closure_height_sides_of_notMem_vertex_image K hcard
    (LinearMap.snd ℝ E ℝ) hr hxK
  rw [hK] at hh
  exact hh

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34NullMeridianReturningDisk.lean ======
