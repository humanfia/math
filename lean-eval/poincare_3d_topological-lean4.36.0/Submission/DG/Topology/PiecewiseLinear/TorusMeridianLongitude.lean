-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/FundamentalGroup/CyclicProductMap.lean, DifferentialGeometry/Topology/Homology/InfiniteCyclicDegree.lean, DifferentialGeometry/Topology/PiecewiseLinear/TorusTracePrimitiveHomology.lean, DifferentialGeometry/Topology/PiecewiseLinear/SolidTorusHomologyCarrying.lean, DifferentialGeometry/Topology/PiecewiseLinear/TorusMeridianLongitude.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Algebra.Group.Equiv.TypeTags
import Submission.DG.Topology.FundamentalGroup.Nullhomotopy
import Submission.DG.Topology.FundamentalGroup.Circle
import Mathlib.Algebra.Group.Int.Units
import Submission.DG.External.CanonicalTopology.Topology.Homology.Integral
import Submission.DG.Topology.PiecewiseLinear.TorusTraceCircles
import Submission.DG.Topology.Simplex.NormedBall
import Submission.DG.Topology.PiecewiseLinear.FirstHomologyCarrying
import Submission.DG.Topology.PiecewiseLinear.SolidTorusHurewiczOne
import Submission.DG.Topology.PiecewiseLinear.BallHomotopy
import Submission.DG.Topology.PiecewiseLinear.CircleParametrization
import Submission.DG.Topology.PiecewiseLinear.SurfaceSplitLocalTrace

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/FundamentalGroup/CyclicProductMap.lean ======
section


namespace DifferentialGeometry.Topology

private theorem injective_cyclic_hom_of_surjective
    {G H : Type*} [Group G] [Group H]
    (eG : G ≃* Multiplicative ℤ) (eH : H ≃* Multiplicative ℤ)
    (f : G →* H) (hf : Function.Surjective f) : Function.Injective f := by
  let F := eH.toMonoidHom.comp (f.comp eG.symm.toMonoidHom)
  let a : ℤ →+ ℤ := MonoidHom.toAdditiveRight F
  have ha : Function.Surjective a := eH.surjective.comp (hf.comp eG.symm.surjective)
  have hlin (n : ℤ) : a n = n * a 1 := by
    conv_lhs => rw [show n = n • (1 : ℤ) by simp]
    rw [map_zsmul]
    simp
  obtain ⟨n, hn⟩ := ha 1
  have hne : a 1 ≠ 0 := by
    intro h
    rw [hlin, h, mul_zero] at hn
    exact zero_ne_one hn
  have hi : Function.Injective a := by
    intro u v huv
    rw [hlin u, hlin v] at huv
    exact mul_right_cancel₀ hne huv
  intro u v huv
  apply eG.injective
  apply Multiplicative.toAdd.injective
  apply hi
  change (eH (f (eG.symm (eG u)))).toAdd = (eH (f (eG.symm (eG v)))).toAdd
  rw [eG.symm_apply_apply, eG.symm_apply_apply, huv]

theorem surjective_fundamentalGroup_snd_of_nullhomotopic_fiber
    {X M Q T : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [TopologicalSpace Q] [TopologicalSpace T]
    (f : C(M × Q, T)) (g : C(X, M × Q)) (x : X)
    (eQ : FundamentalGroup Q (g x).2 ≃* Multiplicative ℤ)
    (eT : FundamentalGroup T (f (g x)) ≃* Multiplicative ℤ)
    (hnull : (f.comp (ContinuousMap.prodMk (ContinuousMap.id M)
      (ContinuousMap.const M (g x).2))).Nullhomotopic)
    (honto : Function.Surjective (FundamentalGroup.map (f.comp g) x)) :
    Function.Surjective (FundamentalGroup.map (ContinuousMap.snd.comp g) x) := by
  let p := g x
  let e := fundamentalGroupProdEquiv p.1 p.2
  let l : C(M, M × Q) := ContinuousMap.prodMk (ContinuousMap.id M)
    (ContinuousMap.const M p.2)
  let F := FundamentalGroup.map f p
  let L : FundamentalGroup Q p.2 →* FundamentalGroup T (f p) :=
    F.comp (e.symm.toMonoidHom.comp
      (MonoidHom.inr (FundamentalGroup M p.1) (FundamentalGroup Q p.2)))
  have hleft (a : FundamentalGroup M p.1) :
      e.symm (a, 1) = FundamentalGroup.map l p.1 a := by
    rw [fundamentalGroupProdEquiv_symm_apply]
    obtain ⟨a⟩ := a
    induction a using Path.Homotopic.Quotient.ind with
    | mk a =>
      apply CategoryTheory.End.ext
      change Path.Homotopic.Quotient.mk (a.prod (Path.refl p.2)) =
        Path.Homotopic.Quotient.mk (a.map l.continuous)
      congr 1
  have hkill (a : FundamentalGroup M p.1) : F (e.symm (a, 1)) = 1 := by
    rw [hleft]
    exact (CategoryTheory.End.ext Path.Homotopic.Quotient.map_comp).symm.trans
      (fundamentalGroup_map_eq_one_of_nullhomotopic (f.comp l) hnull p.1 a)
  have hfactor (a : FundamentalGroup (M × Q) p) :
      F a = L (FundamentalGroup.map ContinuousMap.snd p a) := by
    have hsplit : a = e.symm ((e a).1, 1) * e.symm (1, (e a).2) := by
      apply e.injective
      simp only [map_mul, MulEquiv.apply_symm_apply, Prod.mk_mul_mk, mul_one, one_mul,
        Prod.mk.eta]
    calc
      F a = F (e.symm ((e a).1, 1) * e.symm (1, (e a).2)) := congrArg F hsplit
      _ = F (e.symm (1, (e a).2)) := by rw [map_mul, hkill, one_mul]
      _ = L (FundamentalGroup.map ContinuousMap.snd p a) := rfl
  have hcomp (a : FundamentalGroup X x) :
      FundamentalGroup.map (f.comp g) x a =
        L (FundamentalGroup.map (ContinuousMap.snd.comp g) x a) := by
    exact (CategoryTheory.End.ext Path.Homotopic.Quotient.map_comp).trans
      ((hfactor (FundamentalGroup.map g x a)).trans
        (congrArg L (CategoryTheory.End.ext Path.Homotopic.Quotient.map_comp).symm))
  have hL : Function.Surjective L := by
    intro a
    obtain ⟨b, hb⟩ := honto a
    exact ⟨FundamentalGroup.map (ContinuousMap.snd.comp g) x b, (hcomp b).symm.trans hb⟩
  have hLi := injective_cyclic_hom_of_surjective eQ eT L hL
  intro a
  obtain ⟨b, hb⟩ := honto (L a)
  exact ⟨b, hLi ((hcomp b).symm.trans hb)⟩

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/FundamentalGroup/CyclicProductMap.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/InfiniteCyclicDegree.lean ======
section


namespace DifferentialGeometry.Topology

universe u

theorem integralSingularHomologyMap_generator_eq_one_or_neg_one_of_surjective
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) (f : C(X, Y))
    (hf : Function.Surjective (integralSingularHomologyMap n f))
    (eX : integralSingularHomology n X ≃ₗ[ℤ] ℤ)
    (eY : integralSingularHomology n Y ≃ₗ[ℤ] ℤ) :
    eY (integralSingularHomologyMap n f (eX.symm 1)) = 1 ∨
      eY (integralSingularHomologyMap n f (eX.symm 1)) = -1 := by
  let g : ℤ →ₗ[ℤ] ℤ :=
    eY.toLinearMap.comp ((integralSingularHomologyMap n f).comp eX.symm.toLinearMap)
  have hg : Function.Surjective g := eY.surjective.comp (hf.comp eX.symm.surjective)
  obtain ⟨z, hz⟩ := hg 1
  have hmul : z * g 1 = 1 := by
    calc
      z * g 1 = g (z • (1 : ℤ)) := by rw [map_smul]; rfl
      _ = 1 := by simpa using hz
  exact (Int.eq_one_or_neg_one_of_mul_eq_one' hmul).imp And.right And.right

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Homology/InfiniteCyclicDegree.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/TorusTracePrimitiveHomology.lean ======
section


open Set Topology
open scoped ContinuousMap

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem carriesFirstHomologyOnto_trace_circle_of_isPreconnected
    {ι : Type*} [Finite ι] {T : Set E3} {J : ι → Set E3}
    (hT : IsCombinatorialSolidTorus T) (hJ : ∀ i, IsPLSphere 1 (J i))
    (hJT : ∀ i, J i ⊆ frontier T) (hdisj : Pairwise fun i j => Disjoint (J i) (J j))
    (hcarry : CarriesFirstHomologyOnto (⋃ i, J i) T)
    (i : ι) (hi : IsPreconnected (frontier T \ J i)) :
    CarriesFirstHomologyOnto (J i) T := by
  obtain ⟨k, hksep, hkcarry⟩ := exists_surjective_trace_circle hT hJ hJT hdisj hcarry
  by_cases hik : i = k
  · simpa only [hik] using hkcarry
  · have hΘT : id '' frontier T ⊆ T := by
      simpa only [image_id] using hT.isPolyhedron.isClosed.frontier_subset
    have hkc : CarriesFirstHomologyOnto (id '' J k) T := by
      simpa only [image_id] using hkcarry
    have hc := hT.isPLTorus_frontier.carriesFirstHomologyOnto_image_of_disjoint
      (hJ k) (hJT k) (hJ i) (hJT i) (hdisj hik) hksep hi
      continuous_id.continuousOn (fun _ _ _ _ heq => heq) hΘT hkc
    simpa only [image_id] using hc

theorem CarriesFirstHomologyOnto.inclusion_generator_eq_one_or_neg_one
    {Y : Type*} [TopologicalSpace Y] {J T : Set Y}
    (h : CarriesFirstHomologyOnto J T)
    (eJ : integralSingularHomology 1 J ≃ₗ[ℤ] ℤ)
    (eT : integralSingularHomology 1 T ≃ₗ[ℤ] ℤ) (hJT : J ⊆ T) :
    eT (integralSingularHomologyMap 1
        (⟨inclusion hJT, continuous_inclusion hJT⟩ : C(J, T)) (eJ.symm 1)) = 1 ∨
      eT (integralSingularHomologyMap 1
        (⟨inclusion hJT, continuous_inclusion hJT⟩ : C(J, T)) (eJ.symm 1)) = -1 :=
  integralSingularHomologyMap_generator_eq_one_or_neg_one_of_surjective 1 _ (h.2 hJT) eJ eT

theorem IsPLSphere.nonempty_integralSingularHomology_one_equiv_int
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {J : Set E} (hJ : IsPLSphere 1 J) :
    Nonempty (integralSingularHomology 1 J ≃ₗ[ℤ] ℤ) := by
  obtain ⟨f, hf⟩ := hJ
  let β : stdSimplexBoundary 2 ≃ₜ DifferentialGeometry.Simplex.boundary (Fin 3) :=
    { toFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
      invFun := fun z => ⟨z.1.1, z.1.2, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let e : J ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    (hf.homeomorph.symm.trans β).trans
      (DifferentialGeometry.Simplex.stdSimplexNormedBoundarySphereHomeomorph
        (EuclideanSpace.equiv (Fin 2) ℝ).symm)
  exact ⟨(integralSingularHomologyHomotopyEquiv 1 e.toHomotopyEquiv).trans
    (integralSphereTopHomologyEquiv 0 (EuclideanSpace ℝ (Fin 2)) (by simp))⟩

theorem IsTopologicalSolidTorus.nonempty_integralSingularHomology_one_equiv_int
    {Y : Type} [TopologicalSpace Y] {T : Set Y} (hT : IsTopologicalSolidTorus T) :
    Nonempty (integralSingularHomology 1 T ≃ₗ[ℤ] ℤ) := by
  obtain ⟨φ⟩ := hT
  let D := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  let p : D := ⟨0, by simp [D]⟩
  let e : T ≃ₕ S := φ.toHomotopyEquiv.trans
    ((Homeomorph.prodComm D S).toHomotopyEquiv.trans
      (DifferentialGeometry.HomotopyEquiv.productConvex S (convex_closedBall _ _) p))
  exact ⟨(integralSingularHomologyHomotopyEquiv 1 e).trans
    (integralSphereTopHomologyEquiv 0 (EuclideanSpace ℝ (Fin 2)) (by simp))⟩

theorem IsPLSphere.exists_primitive_homology_coordinates
    {J T : Set E3} (hJ : IsPLSphere 1 J) (hT : IsTopologicalSolidTorus T)
    (hcarry : CarriesFirstHomologyOnto J T) :
    ∃ (eJ : integralSingularHomology 1 J ≃ₗ[ℤ] ℤ)
      (eT : integralSingularHomology 1 T ≃ₗ[ℤ] ℤ),
      eT (integralSingularHomologyMap 1
          (⟨inclusion hcarry.1, continuous_inclusion hcarry.1⟩ : C(J, T)) (eJ.symm 1)) = 1 ∨
        eT (integralSingularHomologyMap 1
          (⟨inclusion hcarry.1, continuous_inclusion hcarry.1⟩ : C(J, T)) (eJ.symm 1)) = -1 := by
  obtain ⟨eJ⟩ := hJ.nonempty_integralSingularHomology_one_equiv_int
  obtain ⟨eT⟩ := hT.nonempty_integralSingularHomology_one_equiv_int
  exact ⟨eJ, eT, hcarry.inclusion_generator_eq_one_or_neg_one eJ eT hcarry.1⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/TorusTracePrimitiveHomology.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SolidTorusHomologyCarrying.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem CarriesFirstHomologyOnto.carriesFundamentalGroupOnto_of_isTopologicalSolidTorus
    {G S : Set E3} (hH : CarriesFirstHomologyOnto G S)
    (hS : IsTopologicalSolidTorus S) (hG : IsPathConnected G) :
    CarriesFundamentalGroupOnto G S := by
  refine ⟨hH.1, fun hGS x γ => ?_⟩
  let i : C(G, S) := ⟨inclusion hGS, continuous_inclusion hGS⟩
  let _ : PathConnectedSpace G := isPathConnected_iff_pathConnectedSpace.mp hG
  obtain ⟨a, ha⟩ := hH.2 hGS (hurewiczOne (i x) γ).toAdd
  obtain ⟨β, hβ⟩ := hurewiczOne_surjective x (Multiplicative.ofAdd a)
  refine ⟨β, hS.hurewiczOne_injective (i x) ?_⟩
  apply Multiplicative.toAdd.injective
  rw [hurewiczOne_map, hβ]
  exact ha

theorem IsTopologicalSolidTorus.nonempty_fundamentalGroup_equiv_int
    {S : Set E3} (hS : IsTopologicalSolidTorus S) (x : S) :
    Nonempty (FundamentalGroup S x ≃* Multiplicative ℤ) := by
  let _ : PathConnectedSpace S := isPathConnected_iff_pathConnectedSpace.mp hS.isPathConnected
  obtain ⟨eH⟩ := hS.nonempty_integralSingularHomology_one_equiv_int
  let e : FundamentalGroup S x ≃* Multiplicative (integralSingularHomology 1 S) :=
    MulEquiv.ofBijective (hurewiczOne x)
      ⟨hS.hurewiczOne_injective x, hurewiczOne_surjective x⟩
  exact ⟨e.trans eH.toAddEquiv.toMultiplicative⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SolidTorusHomologyCarrying.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/TorusMeridianLongitude.lean ======
section


open Set Topology
open scoped ContinuousMap

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsPLSphere.nonempty_fundamentalGroup_equiv_int
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {J : Set E} (hJ : IsPLSphere 1 J) (x : J) :
    Nonempty (FundamentalGroup J x ≃* Multiplicative ℤ) := by
  obtain ⟨e⟩ := nonempty_homeomorph_loopCircle_of_isPLSphere_one hJ
  exact ⟨(fundamentalGroupMulEquivOfHomotopyEquiv e.symm.toHomotopyEquiv x (e.symm x) rfl).trans
    ((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (e.symm x) 0).trans
      fundamentalGroupUnitAddCircleEquivInt)⟩

theorem surjective_longitude_fundamentalGroup_of_meridian_disk
    {T J M Q D : Set E3} (hT : IsTopologicalSolidTorus T)
    (hJ : IsPLSphere 1 J) (hQ : IsPLSphere 1 Q)
    (φ : (M × Q) ≃ₜ frontier T) (hJT : J ⊆ frontier T)
    (hcarry : CarriesFirstHomologyOnto J T) (hD : IsPLBall 2 D) (hDT : D ⊆ T)
    (q : Q) (hfiber : ∀ m : M, (φ (m, q) : E3) ∈ D) (x : J) :
    Function.Surjective (FundamentalGroup.map
      (ContinuousMap.snd.comp ((φ.symm : C(frontier T, M × Q)).comp
        (⟨inclusion hJT, continuous_inclusion hJT⟩ : C(J, frontier T)))) x) := by
  classical
  have hclosed : IsClosed T := by
    obtain ⟨e⟩ := hT
    let _ : CompactSpace T := e.symm.compactSpace
    exact (isCompact_iff_compactSpace.mpr inferInstance).isClosed
  let i : C(frontier T, T) :=
    ⟨inclusion hclosed.frontier_subset, continuous_inclusion hclosed.frontier_subset⟩
  let f : C(M × Q, T) := i.comp (φ : C(M × Q, frontier T))
  let g : C(J, M × Q) := (φ.symm : C(frontier T, M × Q)).comp
    ⟨inclusion hJT, continuous_inclusion hJT⟩
  let a : C(M, M × Q) :=
    ContinuousMap.prodMk (ContinuousMap.id M) (ContinuousMap.const M q)
  let d : C(M, D) :=
    ⟨fun m => ⟨φ (m, q), hfiber m⟩,
      (continuous_subtype_val.comp (φ.continuous.comp
        (continuous_id.prodMk continuous_const))).subtype_mk _⟩
  let j : C(D, T) := ⟨inclusion hDT, continuous_inclusion hDT⟩
  have hfa : f.comp a = j.comp d := by
    ext m
    rfl
  have hnullq : (f.comp a).Nullhomotopic := by
    rw [hfa]
    let _ := hD.contractibleSpace
    exact ((id_nullhomotopic D).comp_left d).comp_right j
  let _ : PathConnectedSpace Q := isPathConnected_iff_pathConnectedSpace.mp hQ.isPathConnected_one
  let p : Path (g x).2 q := PathConnectedSpace.somePath _ _
  let H : ContinuousMap.Homotopy
      (f.comp (ContinuousMap.prodMk (ContinuousMap.id M)
        (ContinuousMap.const M (g x).2))) (f.comp a) :=
    { toFun := fun z => f (z.2, p z.1)
      continuous_toFun := f.continuous.comp
        (continuous_snd.prodMk (p.continuous.comp continuous_fst))
      map_zero_left := fun m => by simp only [p.source]; rfl
      map_one_left := fun m => by simp only [p.target]; rfl }
  have hnull : (f.comp (ContinuousMap.prodMk (ContinuousMap.id M)
      (ContinuousMap.const M (g x).2))).Nullhomotopic := by
    obtain ⟨c, hc⟩ := hnullq
    exact ⟨c, (show ContinuousMap.Homotopic _ _ from ⟨H⟩).trans hc⟩
  have hfg : f.comp g =
      (⟨inclusion hcarry.1, continuous_inclusion hcarry.1⟩ : C(J, T)) := by
    apply ContinuousMap.ext
    intro y
    apply Subtype.ext
    change ((φ (φ.symm ⟨y, hJT y.property⟩)) : E3) = (y : E3)
    exact congrArg Subtype.val (φ.apply_symm_apply ⟨y, hJT y.property⟩)
  have honto : Function.Surjective (FundamentalGroup.map (f.comp g) x) := by
    rw [hfg]
    exact (hcarry.carriesFundamentalGroupOnto_of_isTopologicalSolidTorus
      hT hJ.isPathConnected_one).2 hcarry.1 x
  obtain ⟨eQ⟩ := hQ.nonempty_fundamentalGroup_equiv_int (g x).2
  obtain ⟨eT⟩ := hT.nonempty_fundamentalGroup_equiv_int (f (g x))
  exact surjective_fundamentalGroup_snd_of_nullhomotopic_fiber f g x eQ eT hnull honto

theorem surjective_longitude_homology_of_meridian_disk
    {T J M Q D : Set E3} (hT : IsTopologicalSolidTorus T)
    (hJ : IsPLSphere 1 J) (hQ : IsPLSphere 1 Q)
    (φ : (M × Q) ≃ₜ frontier T) (hJT : J ⊆ frontier T)
    (hcarry : CarriesFirstHomologyOnto J T) (hD : IsPLBall 2 D) (hDT : D ⊆ T)
    (q : Q) (hfiber : ∀ m : M, (φ (m, q) : E3) ∈ D) :
    Function.Surjective (integralSingularHomologyMap 1
      (ContinuousMap.snd.comp ((φ.symm : C(frontier T, M × Q)).comp
        (⟨inclusion hJT, continuous_inclusion hJT⟩ : C(J, frontier T))))) := by
  let ρ := ContinuousMap.snd.comp ((φ.symm : C(frontier T, M × Q)).comp
    (⟨inclusion hJT, continuous_inclusion hJT⟩ : C(J, frontier T)))
  obtain ⟨y, hy⟩ := hJ.isConnected.nonempty
  let x : J := ⟨y, hy⟩
  let _ : PathConnectedSpace Q := isPathConnected_iff_pathConnectedSpace.mp hQ.isPathConnected_one
  intro a
  obtain ⟨γ, hγ⟩ := hurewiczOne_surjective (ρ x) (Multiplicative.ofAdd a)
  obtain ⟨β, hβ⟩ := surjective_longitude_fundamentalGroup_of_meridian_disk
    hT hJ hQ φ hJT hcarry hD hDT q hfiber x γ
  refine ⟨(hurewiczOne x β).toAdd, ?_⟩
  rw [← hurewiczOne_map, hβ, hγ]
  rfl

theorem longitude_generator_eq_one_or_neg_one_of_meridian_disk
    {T J M Q D : Set E3} (hT : IsTopologicalSolidTorus T)
    (hJ : IsPLSphere 1 J) (hQ : IsPLSphere 1 Q)
    (φ : (M × Q) ≃ₜ frontier T) (hJT : J ⊆ frontier T)
    (hcarry : CarriesFirstHomologyOnto J T) (hD : IsPLBall 2 D) (hDT : D ⊆ T)
    (q : Q) (hfiber : ∀ m : M, (φ (m, q) : E3) ∈ D)
    (eJ : integralSingularHomology 1 J ≃ₗ[ℤ] ℤ)
    (eQ : integralSingularHomology 1 Q ≃ₗ[ℤ] ℤ) :
    let ρ := ContinuousMap.snd.comp ((φ.symm : C(frontier T, M × Q)).comp
      (⟨inclusion hJT, continuous_inclusion hJT⟩ : C(J, frontier T)))
    eQ (integralSingularHomologyMap 1 ρ (eJ.symm 1)) = 1 ∨
      eQ (integralSingularHomologyMap 1 ρ (eJ.symm 1)) = -1 := by
  exact integralSingularHomologyMap_generator_eq_one_or_neg_one_of_surjective 1 _
    (surjective_longitude_homology_of_meridian_disk hT hJ hQ φ hJT hcarry hD hDT q hfiber) eJ eQ

theorem exists_primitive_longitude_coordinates_of_meridian_disk
    {T J M Q D : Set E3} (hT : IsTopologicalSolidTorus T)
    (hJ : IsPLSphere 1 J) (hQ : IsPLSphere 1 Q)
    (φ : (M × Q) ≃ₜ frontier T) (hJT : J ⊆ frontier T)
    (hcarry : CarriesFirstHomologyOnto J T) (hD : IsPLBall 2 D) (hDT : D ⊆ T)
    (q : Q) (hfiber : ∀ m : M, (φ (m, q) : E3) ∈ D) :
    ∃ (eJ : integralSingularHomology 1 J ≃ₗ[ℤ] ℤ)
      (eQ : integralSingularHomology 1 Q ≃ₗ[ℤ] ℤ),
      let ρ := ContinuousMap.snd.comp ((φ.symm : C(frontier T, M × Q)).comp
        (⟨inclusion hJT, continuous_inclusion hJT⟩ : C(J, frontier T)))
      eQ (integralSingularHomologyMap 1 ρ (eJ.symm 1)) = 1 ∨
        eQ (integralSingularHomologyMap 1 ρ (eJ.symm 1)) = -1 := by
  obtain ⟨eJ⟩ := hJ.nonempty_integralSingularHomology_one_equiv_int
  obtain ⟨eQ⟩ := hQ.nonempty_integralSingularHomology_one_equiv_int
  exact ⟨eJ, eQ,
    longitude_generator_eq_one_or_neg_one_of_meridian_disk hT hJ hQ φ hJT hcarry hD hDT q
      hfiber eJ eQ⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/TorusMeridianLongitude.lean ======
