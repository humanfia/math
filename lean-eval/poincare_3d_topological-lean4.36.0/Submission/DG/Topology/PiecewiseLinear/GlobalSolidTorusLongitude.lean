-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homology/FirstHomologyAdditiveMap.lean, DifferentialGeometry/Topology/PiecewiseLinear/PolygonalCircleCover.lean, DifferentialGeometry/Topology/PiecewiseLinear/PolygonalCircleEmbedding.lean, DifferentialGeometry/Topology/PiecewiseLinear/PolygonalTorusSlope.lean, DifferentialGeometry/Topology/PiecewiseLinear/GlobalSolidTorusLongitude.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.ContinuousMap.Algebra
import Submission.DG.Topology.PiecewiseLinear.NonseparatingPolygonHomologySummand
import Submission.DG.Topology.PiecewiseLinear.CircleAnnulusOrientation
import Submission.DG.Topology.PiecewiseLinear.PolygonalSchoenflies
import Submission.DG.Topology.PiecewiseLinear.Product
import Submission.DG.Topology.PiecewiseLinear.FourArcSphere
import Submission.DG.External.CanonicalTopology.Topology.Homology.SphereHomologyVanishing
import Submission.DG.Topology.PiecewiseLinear.SolidTorusComplementHomology

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homology/FirstHomologyAdditiveMap.lean ======
section


open scoped ContinuousMap

namespace DifferentialGeometry.Topology

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

private theorem integralFirstHomology_prod_zero_decomposition
    [Zero Y] [PathConnectedSpace Y] (a : integralSingularHomology 1 (Y × Y)) :
    integralSingularHomologyMap 1
        (⟨fun y : Y => (y, 0), continuous_id.prodMk continuous_const⟩ : C(Y, Y × Y))
        (integralSingularHomologyMap 1 ContinuousMap.fst a) +
      integralSingularHomologyMap 1
        (⟨fun y : Y => (0, y), continuous_const.prodMk continuous_id⟩ : C(Y, Y × Y))
        (integralSingularHomologyMap 1 ContinuousMap.snd a) = a := by
  let i₁ : C(Y, Y × Y) := ⟨fun y => (y, 0), continuous_id.prodMk continuous_const⟩
  let i₂ : C(Y, Y × Y) := ⟨fun y => (0, y), continuous_const.prodMk continuous_id⟩
  change integralSingularHomologyMap 1 i₁ (integralSingularHomologyMap 1 ContinuousMap.fst a) +
    integralSingularHomologyMap 1 i₂ (integralSingularHomologyMap 1 ContinuousMap.snd a) = a
  apply integralSingularHomologyOneProdEquiv.injective
  rw [integralSingularHomologyOneProdEquiv_apply,
    integralSingularHomologyOneProdEquiv_apply]
  apply Prod.ext
  · simp only [map_add, ← LinearMap.comp_apply,
      ← integralSingularHomologyMap_comp]
    change integralSingularHomologyMap 1 ContinuousMap.fst a +
      integralSingularHomologyMap 1 (ContinuousMap.const (Y × Y) 0) a = _
    rw [integralSingularHomologyMap_const 1 one_ne_zero, LinearMap.zero_apply, add_zero]
  · simp only [map_add, ← LinearMap.comp_apply,
      ← integralSingularHomologyMap_comp]
    change integralSingularHomologyMap 1 (ContinuousMap.const (Y × Y) 0) a +
      integralSingularHomologyMap 1 ContinuousMap.snd a = _
    rw [integralSingularHomologyMap_const 1 one_ne_zero, LinearMap.zero_apply, zero_add]

theorem integralSingularHomologyMap_one_add
    [AddZeroClass Y] [ContinuousAdd Y] [PathConnectedSpace Y] (f g : C(X, Y)) :
    integralSingularHomologyMap 1 (f + g) =
      integralSingularHomologyMap 1 f + integralSingularHomologyMap 1 g := by
  let s : C(Y × Y, Y) := ⟨fun p => p.1 + p.2, continuous_fst.add continuous_snd⟩
  let i₁ : C(Y, Y × Y) := ⟨fun y => (y, 0), continuous_id.prodMk continuous_const⟩
  let i₂ : C(Y, Y × Y) := ⟨fun y => (0, y), continuous_const.prodMk continuous_id⟩
  have h₁ : s.comp i₁ = ContinuousMap.id Y := by ext y; exact add_zero y
  have h₂ : s.comp i₂ = ContinuousMap.id Y := by ext y; exact zero_add y
  have hs (a : integralSingularHomology 1 (Y × Y)) :
      integralSingularHomologyMap 1 s a =
        integralSingularHomologyMap 1 ContinuousMap.fst a +
          integralSingularHomologyMap 1 ContinuousMap.snd a := by
    have ha := integralFirstHomology_prod_zero_decomposition a
    change integralSingularHomologyMap 1 i₁
        (integralSingularHomologyMap 1 ContinuousMap.fst a) +
      integralSingularHomologyMap 1 i₂
        (integralSingularHomologyMap 1 ContinuousMap.snd a) = a at ha
    conv_lhs => rw [← ha]
    simp only [map_add, ← LinearMap.comp_apply, ← integralSingularHomologyMap_comp]
    change integralSingularHomologyMap 1 ((s.comp i₁).comp ContinuousMap.fst) a +
      integralSingularHomologyMap 1 ((s.comp i₂).comp ContinuousMap.snd) a = _
    rw [h₁, h₂]
    rfl
  have hfg : s.comp (f.prodMk g) = f + g := rfl
  ext a
  rw [← hfg, integralSingularHomologyMap_comp, LinearMap.comp_apply, hs,
    ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← integralSingularHomologyMap_comp, ← integralSingularHomologyMap_comp]
  rfl

theorem integralSingularHomologyMap_one_zsmul
    [AddGroup Y] [IsTopologicalAddGroup Y] [PathConnectedSpace Y] (n : ℤ) (f : C(X, Y)) :
    integralSingularHomologyMap 1 (n • f) = n • integralSingularHomologyMap 1 f := by
  let F : C(X, Y) →+
      (integralSingularHomology 1 X →ₗ[ℤ] integralSingularHomology 1 Y) :=
    { toFun := integralSingularHomologyMap 1
      map_zero' := integralSingularHomologyMap_const 1 one_ne_zero 0
      map_add' := integralSingularHomologyMap_one_add }
  exact F.map_zsmul n f

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Homology/FirstHomologyAdditiveMap.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PolygonalCircleCover.lean ======
section


open Set Topology
open scoped ContinuousMap

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem stdTriangleLoop_endpoints : stdTriangleLoop 0 = stdTriangleLoop 1 := by
  norm_num [stdTriangleLoop]

private noncomputable def triangleCircleMap : loopCircle → (Fin 3 → ℝ) :=
  AddCircle.liftIco (1 : ℝ) 0 stdTriangleLoop

private theorem triangleCircleMap_coe {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    triangleCircleMap (t : loopCircle) = stdTriangleLoop t := by
  by_cases ht1 : t = 1
  · subst t
    rw [show ((1 : ℝ) : loopCircle) = ((0 : ℝ) : loopCircle) by
      rw [AddCircle.coe_period, AddCircle.coe_zero]]
    exact (AddCircle.liftIco_coe_apply (by norm_num : (0 : ℝ) ∈ Ico 0 (0 + 1))).trans
      stdTriangleLoop_endpoints
  · exact AddCircle.liftIco_coe_apply ⟨ht.1, by simpa using lt_of_le_of_ne ht.2 ht1⟩

private theorem triangleCircleMap_continuous : Continuous triangleCircleMap :=
  AddCircle.liftIco_continuous (by simpa using stdTriangleLoop_endpoints)
    (by simpa using continuous_stdTriangleLoop.continuousOn)

private theorem triangleCircleMap_mem (x : loopCircle) :
    triangleCircleMap x ∈ stdSimplexBoundary 2 := by
  have hx := (AddCircle.equivIco (1 : ℝ) 0 x).2
  apply stdTriangleLoop_image.subset
  exact ⟨_, ⟨hx.1, by simpa using hx.2.le⟩, rfl⟩

private theorem triangleCircleMap_bijective :
    Function.Bijective (fun x : loopCircle =>
      (⟨triangleCircleMap x, triangleCircleMap_mem x⟩ : stdSimplexBoundary 2)) := by
  refine ⟨?_, ?_⟩
  · intro x y h
    apply (AddCircle.equivIco (1 : ℝ) 0).injective
    apply Subtype.ext
    exact injOn_stdTriangleLoop
      (by simpa using (AddCircle.equivIco (1 : ℝ) 0 x).2)
      (by simpa using (AddCircle.equivIco (1 : ℝ) 0 y).2) (congrArg Subtype.val h)
  · intro x
    obtain ⟨t, ht, htx⟩ := stdTriangleLoop_image.symm.subset x.2
    exact ⟨(t : loopCircle), Subtype.ext ((triangleCircleMap_coe ht).trans htx)⟩

noncomputable def stdTriangleCircleHomeomorph : loopCircle ≃ₜ stdSimplexBoundary 2 :=
  (triangleCircleMap_continuous.subtype_mk triangleCircleMap_mem).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ triangleCircleMap_bijective)

theorem stdTriangleCircleHomeomorph_coe {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (stdTriangleCircleHomeomorph (t : loopCircle) : Fin 3 → ℝ) = stdTriangleLoop t :=
  triangleCircleMap_coe ht

private theorem triangleCircleMap_shift (k : ℤ) {t : ℝ}
    (ht : t ∈ Icc (k : ℝ) ((k : ℝ) + 1)) :
    triangleCircleMap (t : loopCircle) = stdTriangleLoop (t - k) := by
  have hk : ((k : ℝ) : loopCircle) = 0 := by
    have h := @AddCircle.coe_zsmul ℝ _ (1 : ℝ) k 1
    simpa only [zsmul_eq_mul, mul_one, AddCircle.coe_period, smul_zero] using h
  have ht' : t - k ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have heq : ((t - k : ℝ) : loopCircle) = (t : loopCircle) := by
    rw [AddCircle.coe_sub, hk, sub_zero]
  rw [← heq]
  exact triangleCircleMap_coe ht'

private theorem triangleCircleMap_piecewiseAffine_interval (k : ℤ) :
    IsPiecewiseAffineOn (fun t : ℝ => triangleCircleMap (t : loopCircle))
      (Icc (k : ℝ) ((k : ℝ) + 1)) := by
  let A : ℝ →ᵃ[ℝ] ℝ := AffineMap.lineMap (-(k : ℝ)) (1 - k)
  have hA (t : ℝ) : A t = t - k := by
    dsimp [A]
    rw [AffineMap.lineMap_apply_module]
    simp only [smul_eq_mul]
    ring
  have ha : IsPiecewiseAffineOn A (Icc (k : ℝ) ((k : ℝ) + 1)) :=
    isPiecewiseAffineOn_of_affine_of_isHPolytope A isHPolytope_Icc
  have hcomp := isPiecewiseAffineOn_stdTriangleLoop.comp ha
  have hmaps : Icc (k : ℝ) ((k : ℝ) + 1) ⊆ A ⁻¹' Icc (0 : ℝ) 1 := by
    intro t ht
    change A t ∈ Icc (0 : ℝ) 1
    rw [hA]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [inter_eq_left.mpr hmaps] at hcomp
  exact hcomp.congr fun t ht => by
    rw [triangleCircleMap_shift k ht]
    exact congrArg stdTriangleLoop (hA t).symm

theorem isPiecewiseAffineOn_stdTriangleCircleCover :
    IsPiecewiseAffineOn (fun t : ℝ =>
      (stdTriangleCircleHomeomorph (t : loopCircle) : Fin 3 → ℝ)) univ := by
  intro x hx
  let k : ℤ := ⌊x⌋
  have hleft := triangleCircleMap_piecewiseAffine_interval (k - 1)
  have hright := triangleCircleMap_piecewiseAffine_interval k
  have hcast : ((k - 1 : ℤ) : ℝ) = (k : ℝ) - 1 := by norm_cast
  rw [hcast, sub_add_cancel] at hleft
  have h := hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc
  rw [Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at h
  have hk₀ : (k : ℝ) ≤ x := Int.floor_le x
  have hk₁ : x < (k : ℝ) + 1 := Int.lt_floor_add_one x
  have hmem : Icc ((k : ℝ) - 1) ((k : ℝ) + 1) ∈ nhds x :=
    Icc_mem_nhds (by linarith) hk₁
  have hh := h x ⟨by linarith, hk₁.le⟩
  exact (show IsPiecewiseAffineWithinAt
    (fun t : ℝ => triangleCircleMap (t : loopCircle))
    (univ ∩ Icc ((k : ℝ) - 1) ((k : ℝ) + 1)) x by simpa using hh).of_inter_of_mem_nhds hmem

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PolygonalCircleCover.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PolygonalCircleEmbedding.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem isPLSphere_one_range_of_piecewiseAffine_circle {f : loopCircle → E}
    (hinj : Function.Injective f)
    (hpl : IsPiecewiseAffineOn (fun t : ℝ => f (t : loopCircle)) univ) :
    IsPLSphere 1 (range f) := by
  let A : ℝ →ᵃ[ℝ] ℝ := AffineMap.lineMap 0 (1 / 2)
  let B : ℝ →ᵃ[ℝ] ℝ := AffineMap.lineMap 1 (1 / 2)
  have hA (t : ℝ) : A t = t / 2 := by
    simp [A, AffineMap.lineMap_apply_module, smul_eq_mul, div_eq_mul_inv]
  have hB (t : ℝ) : B t = 1 - t / 2 := by
    dsimp [B]
    rw [AffineMap.lineMap_apply_module]
    simp only [smul_eq_mul]
    ring
  let γ : ℝ → E := fun t => f (A t : loopCircle)
  let δ : ℝ → E := fun t => f (B t : loopCircle)
  have hγ : IsPiecewiseAffineOn γ (Icc (0 : ℝ) 1) := by
    have h := hpl.comp (isPiecewiseAffineOn_of_affine_of_isHPolytope
      A (isHPolytope_Icc (a := 0) (b := 1)))
    simpa [γ, Function.comp_def] using h
  have hδ : IsPiecewiseAffineOn δ (Icc (0 : ℝ) 1) := by
    have h := hpl.comp (isPiecewiseAffineOn_of_affine_of_isHPolytope
      B (isHPolytope_Icc (a := 0) (b := 1)))
    simpa [δ, Function.comp_def] using h
  have hγinj : InjOn γ (Icc (0 : ℝ) 1) := by
    intro s hs t ht hst
    have heq := hinj hst
    change (A s : loopCircle) = (A t : loopCircle) at heq
    have hAs : A s ∈ Ico (0 : ℝ) (0 + 1) := by rw [hA]; constructor <;> linarith [hs.1, hs.2]
    have hAt : A t ∈ Ico (0 : ℝ) (0 + 1) := by rw [hA]; constructor <;> linarith [ht.1, ht.2]
    have h := (AddCircle.coe_eq_coe_iff_of_mem_Ico hAs hAt).mp heq
    rw [hA, hA] at h
    linarith
  have hδinj : InjOn δ (Icc (0 : ℝ) 1) := by
    intro s hs t ht hst
    have heq := hinj hst
    change (B s : loopCircle) = (B t : loopCircle) at heq
    have hBs : B s ∈ Ioc (0 : ℝ) (0 + 1) := by rw [hB]; constructor <;> linarith [hs.1, hs.2]
    have hBt : B t ∈ Ioc (0 : ℝ) (0 + 1) := by rw [hB]; constructor <;> linarith [ht.1, ht.2]
    have h := (AddCircle.coe_eq_coe_iff_of_mem_Ioc hBs hBt).mp heq
    rw [hB, hB] at h
    linarith
  have hγpl := isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
    isHPolytope_Icc.isPolyhedron hγ hγinj.bijOn_image
  have hδpl := isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
    isHPolytope_Icc.isPolyhedron hδ hδinj.bijOn_image
  have hδ0 : δ 0 = γ 0 := by
    dsimp [δ, γ]
    rw [hB, hA]
    norm_num [AddCircle.coe_period, AddCircle.coe_zero]
  have hδ1 : δ 1 = γ 1 := by
    dsimp [δ, γ]
    rw [hB, hA]
    norm_num
  have hinter : γ '' Icc (0 : ℝ) 1 ∩ δ '' Icc (0 : ℝ) 1 = {γ 0, γ 1} := by
    apply Subset.antisymm
    · rintro y ⟨⟨s, hs, rfl⟩, t, ht, hts⟩
      by_cases ht0 : t = 0
      · subst t
        exact Or.inl (hts.symm.trans hδ0)
      · have heq := hinj hts
        change (B t : loopCircle) = (A s : loopCircle) at heq
        have hBt : B t ∈ Ico (0 : ℝ) (0 + 1) := by
          rw [hB]
          constructor <;> linarith [ht.1, ht.2, lt_of_le_of_ne ht.1 (Ne.symm ht0)]
        have hAs : A s ∈ Ico (0 : ℝ) (0 + 1) := by
          rw [hA]
          constructor <;> linarith [hs.1, hs.2]
        have h := (AddCircle.coe_eq_coe_iff_of_mem_Ico hBt hAs).mp heq
        rw [hB, hA] at h
        have hs1 : s = 1 := by linarith [hs.2, ht.2]
        exact Or.inr (congrArg γ hs1)
    · rintro y (rfl | rfl)
      · exact ⟨⟨0, by norm_num, rfl⟩, ⟨0, by norm_num, hδ0⟩⟩
      · exact ⟨⟨1, by norm_num, rfl⟩, ⟨1, by norm_num, hδ1⟩⟩
  have hcover : γ '' Icc (0 : ℝ) 1 ∪ δ '' Icc (0 : ℝ) 1 = range f := by
    apply Subset.antisymm
    · rintro y (⟨t, -, rfl⟩ | ⟨t, -, rfl⟩)
      · exact ⟨(A t : loopCircle), rfl⟩
      · exact ⟨(B t : loopCircle), rfl⟩
    · rintro y ⟨x, rfl⟩
      let t : ℝ := AddCircle.equivIco (1 : ℝ) 0 x
      have ht : t ∈ Ico (0 : ℝ) 1 := by
        simpa [t] using (AddCircle.equivIco (1 : ℝ) 0 x).2
      have htx : (t : loopCircle) = x := AddCircle.coe_equivIco
      by_cases ht2 : t ≤ 1 / 2
      · refine Or.inl ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, ?_⟩
        dsimp [γ]
        rw [hA, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), htx]
      · refine Or.inr ⟨2 * (1 - t), ⟨by linarith [ht.2], by linarith⟩, ?_⟩
        dsimp [δ]
        rw [hB, show 1 - 2 * (1 - t) / 2 = t by ring, htx]
  rw [← hcover]
  exact isPLSphere_one_union_of_isPLHomeomorphOn_Icc hγpl hδpl hδ0 hδ1 hinter

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PolygonalCircleEmbedding.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PolygonalTorusSlope.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsPLHomeomorphOn.exists_polygonal_circle_product_coordinates
    {T J Q : Set E3} {f : E3 × E3 → E3} (hf : IsPLHomeomorphOn f (J ×ˢ Q) T)
    (hJ : IsPLSphere 1 J) (hQ : IsPLSphere 1 Q) :
    ∃ e : (loopCircle × loopCircle) ≃ₜ T, ∀ m n u v : ℤ, u * m + v * n = 1 →
      IsPLSphere 1 (range fun t : loopCircle => (e (m • t, n • t) : E3)) := by
  obtain ⟨α, hα⟩ := hJ
  obtain ⟨β, hβ⟩ := hQ
  let eJ := stdTriangleCircleHomeomorph.trans hα.homeomorph
  let eQ := stdTriangleCircleHomeomorph.trans hβ.homeomorph
  let e : (loopCircle × loopCircle) ≃ₜ T := (eJ.prodCongr eQ).trans
    ((Homeomorph.Set.prod J Q).symm.trans hf.homeomorph)
  refine ⟨e, fun m n u v hbez => ?_⟩
  apply isPLSphere_one_range_of_piecewiseAffine_circle
  · intro x y hxy
    have h := e.injective (Subtype.ext hxy)
    have hm := congrArg Prod.fst h
    have hn := congrArg Prod.snd h
    change m • x = m • y at hm
    change n • x = n • y at hn
    calc x = (u * m + v * n) • x := by rw [hbez, one_smul]
      _ = u • (m • x) + v • (n • x) := by rw [add_smul, mul_smul, mul_smul]
      _ = u • (m • y) + v • (n • y) := by rw [hm, hn]
      _ = (u * m + v * n) • y := by rw [add_smul, mul_smul, mul_smul]
      _ = y := by rw [hbez, one_smul]
  · let A : ℝ →ᵃ[ℝ] ℝ × ℝ := AffineMap.lineMap 0 ((m : ℝ), (n : ℝ))
    have hA (t : ℝ) : A t = ((m : ℝ) * t, (n : ℝ) * t) := by
      simp only [A, AffineMap.lineMap_apply_module]
      apply Prod.ext <;> simp [smul_eq_mul, mul_comm]
    let c : ℝ → Fin 3 → ℝ := fun t => stdTriangleCircleHomeomorph (t : loopCircle)
    have hc : IsPiecewiseAffineOn c univ := isPiecewiseAffineOn_stdTriangleCircleCover
    have hp := (hc.prodMap hc).comp (isPiecewiseAffineOn_of_affine A isOpen_univ)
    have hp' : IsPiecewiseAffineOn (fun t : ℝ =>
        (c ((m : ℝ) * t), c ((n : ℝ) * t))) univ := by
      simpa only [univ_prod_univ, preimage_univ, inter_univ, Function.comp_def,
        Prod.map_apply, hA] using hp
    let g : ℝ → (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
      fun t => (c ((m : ℝ) * t), c ((n : ℝ) * t))
    have hgmaps : univ ⊆ g ⁻¹' (stdSimplexBoundary 2 ×ˢ stdSimplexBoundary 2) :=
      fun t _ => ⟨(stdTriangleCircleHomeomorph _).2, (stdTriangleCircleHomeomorph _).2⟩
    have hαβ := (hα.prodMap hβ).isPiecewiseAffineOn.comp hp'
    change IsPiecewiseAffineOn (Prod.map α β ∘ g)
      (univ ∩ g ⁻¹' (stdSimplexBoundary 2 ×ˢ stdSimplexBoundary 2)) at hαβ
    rw [inter_eq_left.mpr hgmaps] at hαβ
    have hfmap : univ ⊆ (Prod.map α β ∘ g) ⁻¹' (J ×ˢ Q) := by
      intro t _
      exact ⟨hα.bijOn.mapsTo (hgmaps (mem_univ t)).1,
        hβ.bijOn.mapsTo (hgmaps (mem_univ t)).2⟩
    have hresult := hf.isPiecewiseAffineOn.comp hαβ
    rw [inter_eq_left.mpr hfmap] at hresult
    apply hresult.congr
    intro t _
    change f (α (stdTriangleCircleHomeomorph (m • (t : loopCircle))),
      β (stdTriangleCircleHomeomorph (n • (t : loopCircle)))) =
        f (α (stdTriangleCircleHomeomorph (((m : ℝ) * t : ℝ) : loopCircle)),
          β (stdTriangleCircleHomeomorph (((n : ℝ) * t : ℝ) : loopCircle)))
    rw [← AddCircle.coe_zsmul, ← AddCircle.coe_zsmul, zsmul_eq_mul, zsmul_eq_mul]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PolygonalTorusSlope.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/GlobalSolidTorusLongitude.lean ======
section


open Set Topology
open scoped ContinuousMap

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "C2" => Metric.sphere (0 : E2) 1

private noncomputable def boundarySphereHomeomorph (n : ℕ) :
    stdSimplexBoundary (n + 1) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  let β : stdSimplexBoundary (n + 1) ≃ₜ DifferentialGeometry.Simplex.boundary (Fin (n + 2)) :=
    { toFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
      invFun := fun z => ⟨z.1.1, z.1.2, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk fun z => z.2.1).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  exact β.trans (DifferentialGeometry.Simplex.stdSimplexNormedBoundarySphereHomeomorph
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm)

private theorem nonempty_solidTorus_firstHomology_equiv_int {S : Set E3}
    (hS : IsTopologicalSolidTorus S) :
    Nonempty (integralSingularHomology 1 S ≃ₗ[ℤ] ℤ) := by
  obtain ⟨φ⟩ := hS
  let D := Metric.closedBall (0 : E2) 1
  let p : D := ⟨0, by simp [D]⟩
  let e : S ≃ₕ C2 := φ.toHomotopyEquiv.trans
    ((Homeomorph.prodComm D C2).toHomotopyEquiv.trans
      (DifferentialGeometry.HomotopyEquiv.productConvex C2 (convex_closedBall _ _) p))
  exact ⟨(integralSingularHomologyHomotopyEquiv 1 e).trans
    (integralSphereTopHomologyEquiv 0 E2 (by simp))⟩

private theorem exists_nonseparating_polygon_of_isPLTorus {T : Set E3} (hT : IsPLTorus T) :
    ∃ G : Set E3, IsPLSphere 1 G ∧ G ⊆ T ∧ IsPreconnected (T \ G) := by
  obtain ⟨L, hLfin, hL, hLc, hLT⟩ := hT.exists_combinatorial_triangulation
  let _ : Finite L.faces := hLfin.to_subtype
  have hχ : eulerChar L ≠ 2 := by
    intro hχ
    have hs := hL.isPLSphere_two_of_faceEulerChar_eq_two L hLc hχ
    rw [hLT] at hs
    obtain ⟨r, hr⟩ := hs
    let eS := hr.homeomorph.symm.trans (boundarySphereHomeomorph 2)
    let _ := integralSphereHomology_subsingleton 2 1 E3 (by simp) one_ne_zero (by norm_num)
    let _ : Subsingleton (integralSingularHomology 1 T) :=
      (integralSingularHomologyHomotopyEquiv 1 eS.toHomotopyEquiv).toEquiv.subsingleton
    obtain ⟨e⟩ := hT.2
    let _ : PathConnectedSpace C2 := isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
    let q := integralSphereTopHomologyEquiv 0 E2 (by simp)
    let eH : integralSingularHomology 1 T ≃ₗ[ℤ] (ℤ × ℤ) :=
      (((integralSingularHomologyHomotopyEquiv 1 e.toHomotopyEquiv).toAddEquiv.trans
        integralSingularHomologyOneProdEquiv.toAddEquiv).trans
          (q.toAddEquiv.prodCongr q.toAddEquiv)).toIntLinearEquiv
    have h := congrArg eH
      (Subsingleton.elim (eH.symm (0, 0)) (eH.symm (1, 0)))
    have hz := congrArg Prod.fst h
    simp only [LinearEquiv.apply_symm_apply] at hz
    exact zero_ne_one hz
  obtain ⟨G, hG, hGL, hnonsep⟩ :=
    hL.exists_isPLSphere_one_isPreconnected_sdiff L hLc hχ
  exact ⟨G, hG, hGL.trans hLT.subset, by rwa [hLT] at hnonsep⟩

private theorem exists_product_chart_nonseparating {T G : Set E3}
    (hT : IsPLTorus T) (hG : IsPLSphere 1 G) (hGT : G ⊆ T)
    (hnonsep : IsPreconnected (T \ G)) :
    ∃ (J Q : Set E3) (f : E3 × E3 → E3) (q : E3), IsPLSphere 1 J ∧
      IsPLSphere 1 Q ∧ IsPLHomeomorphOn f (J ×ˢ Q) T ∧ q ∈ Q ∧
      f '' (J ×ˢ {q}) = G := by
  obtain ⟨L, hLfin, hL, hLc, hLT⟩ := hT.exists_combinatorial_triangulation
  let _ : Finite L.faces := hLfin.to_subtype
  have hLo := hL.isOrientable_euclidean_three L hLc
  have hβ := hT.bettiOne_le_two
  rw [← hLT] at hβ
  have hχ := hL.eulerChar_eq_two_sub_bettiOne_of_isOrientable L hLc hLo
  have hGL : G ⊆ L.space := hLT ▸ hGT
  have hnonsep' : IsPreconnected (L.space \ G) := by rwa [hLT]
  obtain ⟨R, hRfin, hR, -, hRc, hRχ, W, ρ, -, -, -, -, hρ, hzero, -, -, hRbd,
      hWR, hcover, hGm, hGp, hdisjpm⟩ :=
    hL.exists_connected_annulus_complement L hLo hG hGL hnonsep' Filter.univ_mem
  let _ : Finite R.faces := hRfin.to_subtype
  have hRbd' := hRbd.trans (show ρ '' (G ×ˢ {(-1 : ℝ), 1}) =
      ρ '' (G ×ˢ {(-1 : ℝ)}) ∪ ρ '' (G ×ˢ {(1 : ℝ)}) by
    rw [← singleton_union, prod_union, image_union])
  have hRχ0 : eulerChar R = 0 := by
    have hle := hR.eulerChar_nonpos_of_boundary_eq_union R hRc hGm hGp hdisjpm hRbd'
    omega
  obtain ⟨h, hh, hh0, hh1⟩ :=
    hR.exists_isPLHomeomorphOn_annulus_of_eulerChar_eq_zero R hRc hRχ0 hGm hGp hdisjpm hRbd'
  obtain ⟨g, hg, -, hg34⟩ :=
    exists_isCylindricalDiagram_of_annulus_bicollar hh hh0 hh1 hG.isPolyhedron hρ hzero hWR
  have hRW : R.space ∪ W = T := by rw [union_comm, hcover, hLT]
  obtain ⟨g', hg', hends, hgg'⟩ := hg.exists_eq_ends_of_isOrientable L
    hL.isCombinatorialManifoldWithBoundary hLo (hRW.trans hLT.symm).subset
    (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
  obtain ⟨J, Q, f, γ, hJ, hQ, hf, hγQ, -, hfib⟩ := hg'.exists_prod_chart_of_eq_ends hends
  refine ⟨J, Q, f, γ (3 / 4), hJ, hQ, hRW ▸ hf, hγQ _ (by norm_num), ?_⟩
  rw [hfib _ (by norm_num), image_congr (s := stdSimplexBoundary 2 ×ˢ ({3 / 4} : Set ℝ)) fun z hz =>
    hgg' z ⟨hz.1, by rw [mem_singleton_iff.mp hz.2]; norm_num⟩, hg34]

private theorem exists_primitive_polygon_coordinates {T : Set E3} (hT : IsPLTorus T) :
    ∃ e : (loopCircle × loopCircle) ≃ₜ T, ∀ m n u v : ℤ, u * m + v * n = 1 →
      IsPLSphere 1 (range fun t : loopCircle => (e (m • t, n • t) : E3)) := by
  obtain ⟨G, hG, hGT, hn⟩ := exists_nonseparating_polygon_of_isPLTorus hT
  obtain ⟨J, Q, f, -, hJ, hQ, hf, -, -⟩ :=
    exists_product_chart_nonseparating hT hG hGT hn
  exact hf.exists_polygonal_circle_product_coordinates hJ hQ

theorem IsCombinatorialSolidTorus.exists_isPLSphere_one_carriesFirstHomologyOnto_frontier
    {S : Set E3} (hS : IsCombinatorialSolidTorus S) :
    ∃ G : Set E3, IsPLSphere 1 G ∧ G ⊆ frontier S ∧ CarriesFirstHomologyOnto G S := by
  obtain ⟨e, he⟩ := exists_primitive_polygon_coordinates hS.isPLTorus_frontier
  obtain ⟨eS⟩ := nonempty_solidTorus_firstHomology_equiv_int hS.1
  let hCS := hS.isPolyhedron.isClosed.frontier_subset
  let i : C(frontier S, S) := ⟨inclusion hCS, continuous_inclusion hCS⟩
  let R : C(loopCircle × loopCircle, S) := i.comp ⟨e, e.continuous⟩
  have hi : Function.Surjective (integralSingularHomologyMap 1 i) := by
    intro a
    obtain ⟨x, hx⟩ := hS.bijective_integralSingularHomologyMap_frontier_pair.2 (a, 0)
    exact ⟨x, congrArg Prod.fst hx⟩
  have hR : Function.Surjective (integralSingularHomologyMap 1 R) := by
    change Function.Surjective (integralSingularHomologyMap 1
      (i.comp (⟨e, e.continuous⟩ : C(loopCircle × loopCircle, frontier S))))
    rw [integralSingularHomologyMap_comp]
    exact hi.comp (integralSingularHomologyHomotopyEquiv 1 e.toHomotopyEquiv).surjective
  let c := stdTriangleCircleHomeomorph.trans (boundarySphereHomeomorph 1)
  let _ : PathConnectedSpace C2 := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  let _ : PathConnectedSpace loopCircle := c.symm.surjective.pathConnectedSpace c.symm.continuous
  let eC : integralSingularHomology 1 loopCircle ≃ₗ[ℤ] ℤ :=
    (integralSingularHomologyHomotopyEquiv 1 c.toHomotopyEquiv).trans
      (integralSphereTopHomologyEquiv 0 E2 (by simp))
  let eP : integralSingularHomology 1 (loopCircle × loopCircle) ≃ₗ[ℤ] (ℤ × ℤ) :=
    (integralSingularHomologyOneProdEquiv.toAddEquiv.trans
      (eC.toAddEquiv.prodCongr eC.toAddEquiv)).toIntLinearEquiv
  let A : (ℤ × ℤ) →ₗ[ℤ] ℤ := eS.toLinearMap.comp
    ((integralSingularHomologyMap 1 R).comp eP.symm.toLinearMap)
  have hA : Function.Surjective A := eS.surjective.comp (hR.comp eP.symm.surjective)
  obtain ⟨x, hx⟩ := hA 1
  let m := x.1
  let n := x.2
  let u := A (1, 0)
  let v := A (0, 1)
  have hbez : u * m + v * n = 1 := by
    have hx' : x = m • (1, 0) + n • (0, 1) := by
      ext <;> simp [m, n]
    rw [hx', map_add, map_smul, map_smul] at hx
    simpa only [smul_eq_mul, mul_comm] using hx
  let p : C(loopCircle, loopCircle × loopCircle) :=
    ⟨fun t => (m • t, n • t),
      (continuous_id.zsmul m).prodMk (continuous_id.zsmul n)⟩
  let b := eC.symm 1
  have hp₁ : integralSingularHomologyMap 1 ContinuousMap.fst
      (integralSingularHomologyMap 1 p b) = m • b := by
    rw [← LinearMap.comp_apply, ← integralSingularHomologyMap_comp]
    change integralSingularHomologyMap 1 (m • ContinuousMap.id loopCircle) b = m • b
    rw [integralSingularHomologyMap_one_zsmul, integralSingularHomologyMap_id]
    rfl
  have hp₂ : integralSingularHomologyMap 1 ContinuousMap.snd
      (integralSingularHomologyMap 1 p b) = n • b := by
    rw [← LinearMap.comp_apply, ← integralSingularHomologyMap_comp]
    change integralSingularHomologyMap 1 (n • ContinuousMap.id loopCircle) b = n • b
    rw [integralSingularHomologyMap_one_zsmul, integralSingularHomologyMap_id]
    rfl
  have hmb : eC (m • b) = m • eC b := map_zsmul eC.toAddEquiv m b
  have hnb : eC (n • b) = n • eC b := map_zsmul eC.toAddEquiv n b
  have hpx : eP (integralSingularHomologyMap 1 p b) = x := by
    change (eC (integralSingularHomologyMap 1 ContinuousMap.fst
        (integralSingularHomologyMap 1 p b)),
      eC (integralSingularHomologyMap 1 ContinuousMap.snd
        (integralSingularHomologyMap 1 p b))) = x
    rw [hp₁, hp₂, hmb, hnb]
    simp [b, m, n]
  have hgen : integralSingularHomologyMap 1 R
      (integralSingularHomologyMap 1 p b) = eS.symm 1 := by
    apply eS.injective
    rw [LinearEquiv.apply_symm_apply]
    have hp' := congrArg eP.symm hpx
    rw [LinearEquiv.symm_apply_apply] at hp'
    rw [hp']
    exact hx
  let G : Set E3 := range fun t : loopCircle => (e (p t) : E3)
  have hG : IsPLSphere 1 G := he m n u v hbez
  have hGT : G ⊆ frontier S := by
    rintro y ⟨t, rfl⟩
    exact (e (p t)).2
  have hGS : G ⊆ S := hGT.trans hCS
  let q : C(loopCircle, G) :=
    ⟨fun t => ⟨e (p t), ⟨t, rfl⟩⟩,
      (continuous_subtype_val.comp (e.continuous.comp p.continuous)).subtype_mk _⟩
  refine ⟨G, hG, hGT, hGS, fun hsub a => ?_⟩
  let j : C(G, S) := ⟨inclusion hsub, continuous_inclusion hsub⟩
  have hj : j.comp q = R.comp p := by ext t; rfl
  have hjgen : integralSingularHomologyMap 1 j
      (integralSingularHomologyMap 1 q b) = eS.symm 1 := by
    rw [← LinearMap.comp_apply, ← integralSingularHomologyMap_comp, hj,
      integralSingularHomologyMap_comp]
    exact hgen
  refine ⟨eS a • integralSingularHomologyMap 1 q b, ?_⟩
  change integralSingularHomologyMap 1 j (eS a • integralSingularHomologyMap 1 q b) = a
  have hscale : integralSingularHomologyMap 1 j
      (eS a • integralSingularHomologyMap 1 q b) =
      eS a • integralSingularHomologyMap 1 j (integralSingularHomologyMap 1 q b) :=
    map_zsmul (integralSingularHomologyMap 1 j).toAddMonoidHom (eS a) _
  rw [hscale, hjgen]
  apply eS.injective
  have hscaleS : eS (eS a • eS.symm 1) = eS a • eS (eS.symm 1) :=
    map_zsmul eS.toAddEquiv (eS a) _
  rw [hscaleS, LinearEquiv.apply_symm_apply]
  simp

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/GlobalSolidTorusLongitude.lean ======
