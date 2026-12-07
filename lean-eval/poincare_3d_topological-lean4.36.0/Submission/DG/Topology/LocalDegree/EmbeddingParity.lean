-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/LocalDegree/InjectiveOrientationCharacter.lean, DifferentialGeometry/Topology/LocalDegree/InjectiveRelativeIso.lean, DifferentialGeometry/Topology/LocalDegree/InjectiveUnit.lean, DifferentialGeometry/Topology/LocalDegree/InjectiveCarrierSign.lean, DifferentialGeometry/Topology/LocalDegree/OpenDomain.lean, DifferentialGeometry/Topology/LocalDegree/EmbeddingComposition.lean, DifferentialGeometry/Topology/LocalDegree/EmbeddingParity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.LocalDegree.InjectiveDeterminantSign
import Submission.DG.Topology.LocalDegree.Relative
import Submission.DG.Topology.InvarianceOfDomainManifold
import Mathlib.Data.ZMod.Basic
import Submission.DG.Topology.Homology.Local.OpenGenerator

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/LocalDegree/InjectiveOrientationCharacter.lean ======
section


open Metric Set Filter
open scoped Topology

namespace DifferentialGeometry.LocalDegree

variable {d : ℕ}

theorem isLocallyConstant_euclideanLocalDegree_sub_of_injOn
    {f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {U : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hU : IsOpen U) (hf : ContinuousOn f U) (hinj : InjOn f U) :
    IsLocallyConstant (fun z : U =>
      euclideanLocalDegree (fun w => f w - f z) z
        (isolatedZero_sub_of_injOn hU hf hinj z.2)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro z
  obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds z.2)
  have hR2 : 0 < R / 2 := half_pos hR
  have hsub : closedBall (z : EuclideanSpace ℝ (Fin (d + 1))) (2 * (R / 2)) ⊆ U := by
    rw [mul_div_cancel₀ R two_ne_zero]
    exact hRU
  have hball : ∀ᶠ w : U in 𝓝 z,
      (w : EuclideanSpace ℝ (Fin (d + 1))) ∈
        ball (z : EuclideanSpace ℝ (Fin (d + 1))) (R / 2) :=
    (continuous_subtype_val.tendsto z).eventually (ball_mem_nhds _ hR2)
  filter_upwards [hball] with w hw
  exact (euclideanLocalDegree_sub_eq_of_mem_ball hf hinj hR2 hsub hw _ _).symm

theorem euclideanLocalDegree_sub_eq_of_injOn
    {f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {U : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hU : IsOpen U) (hUc : IsPreconnected U)
    (hf : ContinuousOn f U) (hinj : InjOn f U)
    {x y : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ∈ U) (hy : y ∈ U) :
    euclideanLocalDegree (fun z => f z - f x) x
        (isolatedZero_sub_of_injOn hU hf hinj hx) =
      euclideanLocalDegree (fun z => f z - f y) y
        (isolatedZero_sub_of_injOn hU hf hinj hy) := by
  have hpre : PreconnectedSpace U := Subtype.preconnectedSpace hUc
  have hD := isLocallyConstant_euclideanLocalDegree_sub_of_injOn hU hf hinj
  exact hD.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

end DifferentialGeometry.LocalDegree
end
-- ====== end DifferentialGeometry/Topology/LocalDegree/InjectiveOrientationCharacter.lean ======

-- ====== begin DifferentialGeometry/Topology/LocalDegree/InjectiveRelativeIso.lean ======
section


open CategoryTheory CategoryTheory.Limits Set Metric
open scoped Topology

namespace DifferentialGeometry.LocalDegree

open DifferentialGeometry.Homology

variable {d : ℕ}

theorem exists_relativeHomologyIso_of_isolatingRadius_injOn
    {f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {x : EuclideanSpace ℝ (Fin (d + 1))} {R : ℝ}
    (hR : IsolatingRadius f x R) (hinj : InjOn f (ball x R)) :
    ∃ i : relativeHomology (TopCat.of (ball x R))
        ({(⟨x, mem_ball_self hR.pos⟩ : ball x R)}ᶜ : Set (ball x R))
        (ModuleCat.of ℤ ℤ) (d + 1) ≅
      relativeHomology (TopCat.of (EuclideanSpace ℝ (Fin (d + 1))))
        ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1))))
        (ModuleCat.of ℤ ℤ) (d + 1),
      i.hom = hR.relativeHomologyMap (ModuleCat.of ℤ ℤ) (d + 1) := by
  classical
  let B : Set (EuclideanSpace ℝ (Fin (d + 1))) := ball x R
  let V : Set (EuclideanSpace ℝ (Fin (d + 1))) := f '' B
  have hBopen : IsOpen B := isOpen_ball
  have hfB : ContinuousOn f B := hR.continuousOn.mono ball_subset_closedBall
  have hVopen : IsOpen V :=
    DifferentialGeometry.Topology.invariance_of_domain_isOpen_image hBopen hfB hinj
  have hxB : x ∈ B := mem_ball_self hR.pos
  have hfx : f x = 0 := (hR.zero_iff x (mem_closedBall_self hR.pos.le)).2 rfl
  have hzV : (0 : EuclideanSpace ℝ (Fin (d + 1))) ∈ V := ⟨x, hxB, hfx⟩
  let g : B → EuclideanSpace ℝ (Fin (d + 1)) := B.domRestrict f
  have hgcont : Continuous g := hfB.domRestrict
  have hginj : Function.Injective g := fun a b hab => Subtype.ext (hinj a.2 b.2 hab)
  have hgopen : IsOpenMap g := by
    intro W hW
    have hWopen : IsOpen ((Subtype.val : B → EuclideanSpace ℝ (Fin (d + 1))) '' W) :=
      hBopen.isOpenMap_subtype_val W hW
    have hWB : ((Subtype.val : B → EuclideanSpace ℝ (Fin (d + 1))) '' W) ⊆ B :=
      fun _ ⟨a, _, ha⟩ => ha ▸ a.2
    have himg : g '' W = f '' ((Subtype.val : B → EuclideanSpace ℝ (Fin (d + 1))) '' W) := by
      rw [← image_comp]
      rfl
    rw [himg]
    exact DifferentialGeometry.Topology.invariance_of_domain_isOpen_image hWopen
      (hfB.mono hWB) (hinj.mono hWB)
  have hge : Topology.IsOpenEmbedding g :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hgcont hginj hgopen
  have hrange : Set.range g = V := by
    ext z
    simp only [Set.mem_range]
    exact ⟨fun ⟨a, ha⟩ => ⟨a.1, a.2, ha⟩,
      fun ⟨a, ha, haz⟩ => ⟨⟨a, ha⟩, haz⟩⟩
  let e : B ≃ₜ V := hge.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
  have he_apply (a : B) : (e a : EuclideanSpace ℝ (Fin (d + 1))) = f a := rfl
  have he_zero : e ⟨x, hxB⟩ = ⟨0, hzV⟩ := Subtype.ext (he_apply _ |>.trans hfx)
  have he : ∀ a : B,
      a ∈ ({(⟨x, hxB⟩ : B)}ᶜ : Set B) ↔
        e a ∈ ({(⟨0, hzV⟩ : V)}ᶜ : Set V) := by
    intro a
    change a ≠ ⟨x, hxB⟩ ↔ e a ≠ ⟨0, hzV⟩
    rw [← he_zero]
    exact (not_congr e.injective.eq_iff).symm
  let i₁ : relativeHomology (TopCat.of B) ({(⟨x, hxB⟩ : B)}ᶜ : Set B)
      (ModuleCat.of ℤ ℤ) (d + 1) ≅
      relativeHomology (TopCat.of V) ({(⟨0, hzV⟩ : V)}ᶜ : Set V)
        (ModuleCat.of ℤ ℤ) (d + 1) :=
    relativeHomologyIso (X := TopCat.of B) (Y := TopCat.of V)
      (s := ({(⟨x, hxB⟩ : B)}ᶜ : Set B))
      (t := ({(⟨0, hzV⟩ : V)}ᶜ : Set V)) (ModuleCat.of ℤ ℤ) e he (d + 1)
  let i₂ := puncturedNeighborhoodHomologyIso
    (TopCat.of (EuclideanSpace ℝ (Fin (d + 1)))) V 0 hzV
      (ModuleCat.of ℤ ℤ) hVopen (d + 1)
  refine ⟨i₁ ≪≫ i₂, ?_⟩
  change i₁.hom ≫ i₂.hom = hR.relativeHomologyMap (ModuleCat.of ℤ ℤ) (d + 1)
  erw [relativeHomologyIso_hom, puncturedNeighborhoodHomologyIso_hom]
  erw [← relativeHomologyMap_comp]
  rw [hR.relativeHomologyMap_eq]
  congr 1

end DifferentialGeometry.LocalDegree
end
-- ====== end DifferentialGeometry/Topology/LocalDegree/InjectiveRelativeIso.lean ======

-- ====== begin DifferentialGeometry/Topology/LocalDegree/InjectiveUnit.lean ======
section


open CategoryTheory CategoryTheory.Limits Set Metric Filter
open scoped Topology

namespace DifferentialGeometry.LocalDegree

open DifferentialGeometry.Homology

variable {d : ℕ}

theorem euclideanLocalDegree_isUnit_of_isolatingRadius_injOn
    {f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {x : EuclideanSpace ℝ (Fin (d + 1))} {R : ℝ}
    (hR : IsolatingRadius f x R) (hinj : InjOn f (ball x R)) :
    IsUnit (euclideanLocalDegree f x ⟨R, hR⟩) := by
  classical
  obtain ⟨i, hi⟩ := exists_relativeHomologyIso_of_isolatingRadius_injOn hR hinj
  let A := relativeHomology (TopCat.of (ball x R))
    ({(⟨x, mem_ball_self hR.pos⟩ : ball x R)}ᶜ : Set (ball x R))
    (ModuleCat.of ℤ ℤ) (d + 1)
  let B := relativeHomology (TopCat.of (EuclideanSpace ℝ (Fin (d + 1))))
    ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1))))
    (ModuleCat.of ℤ ℤ) (d + 1)
  let a : A ≃+ ℤ :=
    (localBallSphereHomologyIso _ x R hR.pos (ModuleCat.of ℤ ℤ) d).toLinearEquiv.toAddEquiv.trans
      (euclideanSphereTopReducedHomologyEquiv d)
  let b : B ≃+ ℤ :=
    (localEuclideanSphereHomologyIso (ModuleCat.of ℤ ℤ) (d + 1) d).toLinearEquiv.toAddEquiv.trans
      (euclideanSphereTopReducedHomologyEquiv d)
  have ha : a (euclideanBallLocalGenerator x R hR.pos) = 1 := by
    change euclideanSphereTopReducedHomologyEquiv d
      ((localBallSphereHomologyIso _ x R hR.pos (ModuleCat.of ℤ ℤ) d).hom
        (euclideanBallLocalGenerator x R hR.pos)) = 1
    simp [euclideanBallLocalGenerator, euclideanSphereTopReducedHomologyEquiv_generator]
  have hb : b (euclideanLocalGenerator d) = 1 := by
    change euclideanSphereTopReducedHomologyEquiv d
      ((localEuclideanSphereHomologyIso (ModuleCat.of ℤ ℤ) (d + 1) d).hom
        (euclideanLocalGenerator d)) = 1
    simp [euclideanLocalGenerator, euclideanSphereTopReducedHomologyEquiv_generator]
  let q : A := i.inv (euclideanLocalGenerator d)
  let m : ℤ := a q
  have hq : q = m • euclideanBallLocalGenerator x R hR.pos := by
    apply a.injective
    rw [map_zsmul, ha, smul_eq_mul, mul_one]
  have hgen := euclideanLocalDegree_relativeHomology hR
  have hmul : m * euclideanLocalDegree f x ⟨R, hR⟩ = 1 := by
    have hqi : i.hom q = euclideanLocalGenerator d := by
      exact congrArg (fun g => g (euclideanLocalGenerator d)) i.inv_hom_id
    have hqmap : hR.relativeHomologyMap (ModuleCat.of ℤ ℤ) (d + 1) q =
        euclideanLocalGenerator d := hi ▸ hqi
    rw [hq, map_zsmul, hgen, smul_smul] at hqmap
    have hbm := congrArg b hqmap
    rw [map_zsmul, hb, smul_eq_mul, mul_one] at hbm
    exact hbm
  exact isUnit_iff_dvd_one.mpr ⟨m, by
    calc
      (1 : ℤ) = m * euclideanLocalDegree f x ⟨R, hR⟩ := hmul.symm
      _ = euclideanLocalDegree f x ⟨R, hR⟩ * m := mul_comm _ _⟩

theorem euclideanLocalDegree_eq_one_or_neg_one_of_injOn
    {f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {U : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hU : IsOpen U) (hf : ContinuousOn f U) (hinj : InjOn f U)
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ∈ U) :
    euclideanLocalDegree (fun y => f y - f x) x
        (isolatedZero_sub_of_injOn hU hf hinj hx) = 1 ∨
      euclideanLocalDegree (fun y => f y - f x) x
        (isolatedZero_sub_of_injOn hU hf hinj hx) = -1 := by
  obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  have hIso := isolatingRadius_sub_of_injOn hf hinj hR hRU
  have hInj : InjOn (fun y => f y - f x) (ball x R) := by
    intro y hy z hz h
    exact hinj (hRU (ball_subset_closedBall hy))
      (hRU (ball_subset_closedBall hz)) (add_right_cancel (by simpa only [sub_eq_add_neg] using h))
  exact Int.isUnit_iff.mp (euclideanLocalDegree_isUnit_of_isolatingRadius_injOn hIso hInj)

end DifferentialGeometry.LocalDegree
end
-- ====== end DifferentialGeometry/Topology/LocalDegree/InjectiveUnit.lean ======

-- ====== begin DifferentialGeometry/Topology/LocalDegree/InjectiveCarrierSign.lean ======
section


open Set

namespace DifferentialGeometry.LocalDegree

variable {d : ℕ}
  {f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
  {U A : Set (EuclideanSpace ℝ (Fin (d + 1)))}

theorem euclideanLocalDegree_sub_eq_of_isPreconnected
    (hU : IsOpen U) (hf : ContinuousOn f U) (hinj : InjOn f U)
    (hA : IsPreconnected A) (hAU : A ⊆ U)
    {x y : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ∈ A) (hy : y ∈ A) :
    euclideanLocalDegree (fun z => f z - f x) x
        (isolatedZero_sub_of_injOn hU hf hinj (hAU hx)) =
      euclideanLocalDegree (fun z => f z - f y) y
        (isolatedZero_sub_of_injOn hU hf hinj (hAU hy)) := by
  let _ : PreconnectedSpace A := Subtype.preconnectedSpace hA
  let j : A → U := fun z => ⟨z, hAU z.2⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have hD := (isLocallyConstant_euclideanLocalDegree_sub_of_injOn hU hf hinj).comp_continuous hj
  exact hD.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

theorem exists_euclideanLocalDegree_sign_of_isConnected
    (hU : IsOpen U) (hf : ContinuousOn f U) (hinj : InjOn f U)
    (hA : IsConnected A) (hAU : A ⊆ U) :
    ∃ s : ZMod 2, ∀ x (hx : x ∈ A),
      euclideanLocalDegree (fun z => f z - f x) x
        (isolatedZero_sub_of_injOn hU hf hinj (hAU hx)) =
          if s = 0 then 1 else -1 := by
  obtain ⟨x₀, hx₀⟩ := hA.nonempty
  have hconst (x) (hx : x ∈ A) :=
    euclideanLocalDegree_sub_eq_of_isPreconnected hU hf hinj hA.isPreconnected hAU hx hx₀
  rcases euclideanLocalDegree_eq_one_or_neg_one_of_injOn hU hf hinj (hAU hx₀) with hp | hn
  · exact ⟨0, fun x hx => by simpa using (hconst x hx).trans hp⟩
  · refine ⟨1, fun x hx => ?_⟩
    simpa using (hconst x hx).trans hn

end DifferentialGeometry.LocalDegree
end
-- ====== end DifferentialGeometry/Topology/LocalDegree/InjectiveCarrierSign.lean ======

-- ====== begin DifferentialGeometry/Topology/LocalDegree/OpenDomain.lean ======
section


open CategoryTheory CategoryTheory.Limits Set Metric Filter
open scoped Topology

namespace DifferentialGeometry.LocalDegree

open DifferentialGeometry.Homology

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (d + 1))
local notation "Z" => ModuleCat.of ℤ ℤ

theorem euclideanLocalDegree_open_relativeHomology
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    {f : E → E} (hf : ContinuousOn f U) (hinj : InjOn f U)
    (hm : MapsTo f U V) {x : E} (hx : x ∈ U)
    (F : TopCat.of U ⟶ TopCat.of V) (hF : ∀ z : U, (F z : E) = f z)
    (hFp : MapsTo F ({(⟨x, hx⟩ : U)}ᶜ : Set U)
      ({(⟨f x, hm hx⟩ : V)}ᶜ : Set V)) :
    relativeHomologyMap Z F hFp (d + 1) (euclideanOpenLocalGenerator hU x hx) =
      euclideanLocalDegree (fun z => f z - f x) x
          (isolatedZero_sub_of_injOn hU hf hinj hx) •
        euclideanOpenLocalGenerator hV (f x) (hm hx) := by
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  have hrU' : ball x r ⊆ U := ball_subset_closedBall.trans hrU
  have hR := isolatingRadius_sub_of_injOn hf hinj hr hrU
  let j : TopCat.of (ball x r) ⟶ TopCat.of U :=
    TopCat.ofHom ⟨fun z => ⟨z, hrU' z.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hj : MapsTo j ({(⟨x, mem_ball_self hr⟩ : ball x r)}ᶜ : Set (ball x r))
      ({(⟨x, hx⟩ : U)}ᶜ : Set U) := by
    intro z hz heq
    apply hz
    apply Subtype.ext
    change j z = (⟨x, hx⟩ : U) at heq
    exact congrArg (fun a : U => (a : E)) heq
  let iV := puncturedNeighborhoodHomologyIso (TopCat.of E) V (f x) (hm hx) Z hV (d + 1)
  let t := localTranslationHomologyIso E (f x) Z (d + 1)
  let v : TopCat.of V ⟶ TopCat.of E :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have hvp : MapsTo v ({(⟨f x, hm hx⟩ : V)}ᶜ : Set V) ({f x}ᶜ : Set E) :=
    puncturedNeighborhood_mapsTo (TopCat.of E) V (f x) (hm hx)
  let tmap : TopCat.of E ⟶ TopCat.of E :=
    TopCat.ofHom ⟨fun z => z - f x, continuous_id.sub continuous_const⟩
  have htp : MapsTo tmap ({f x}ᶜ : Set E) ({0}ᶜ : Set E) :=
    fun z hz => sub_ne_zero.mpr hz
  have hvmap : iV.hom ≫ t.hom =
      relativeHomologyMap Z (v ≫ tmap) (htp.comp hvp) (d + 1) := by
    exact (relativeHomologyMap_comp Z v hvp tmap htp (d + 1)).symm
  have hFmap := relativeHomologyMap_comp Z F hFp (v ≫ tmap) (htp.comp hvp) (d + 1)
  have hjmap := relativeHomologyMap_comp Z j hj (F ≫ v ≫ tmap)
    ((htp.comp hvp).comp hFp) (d + 1)
  have hcomp : relativeHomologyMap Z j hj (d + 1) ≫
      relativeHomologyMap Z F hFp (d + 1) ≫ iV.hom ≫ t.hom =
        hR.relativeHomologyMap Z (d + 1) := by
    rw [hvmap, ← hFmap, ← hjmap, hR.relativeHomologyMap_eq]
    congr 1
    apply TopCat.ext
    intro z
    change (F (j z) : E) - f x = f z - f x
    rw [hF]
    rfl
  have hjgen : relativeHomologyMap Z j hj (d + 1)
      (euclideanBallLocalGenerator x r hr) = euclideanOpenLocalGenerator hU x hx := by
    rw [← euclideanOpenLocalGenerator_ball]
    exact euclideanOpenLocalGenerator_map_inclusion isOpen_ball hU hrU' x
      (mem_ball_self hr) j (fun _ => rfl) hj
  have hvgen : (iV.hom ≫ t.hom) (euclideanOpenLocalGenerator hV (f x) (hm hx)) =
      euclideanLocalGenerator d := by
    change t.hom (iV.hom (euclideanOpenLocalGenerator hV (f x) (hm hx))) = _
    rw [euclideanOpenLocalGenerator_inclusion, euclideanLocalGeneratorAt_translate]
  apply (ModuleCat.mono_iff_injective (iV.hom ≫ t.hom)).mp inferInstance
  rw [map_zsmul, hvgen]
  have heq := congrArg (fun q => q (euclideanBallLocalGenerator x r hr)) hcomp
  change (iV.hom ≫ t.hom)
    (relativeHomologyMap Z F hFp (d + 1)
      (relativeHomologyMap Z j hj (d + 1) (euclideanBallLocalGenerator x r hr))) = _ at heq
  rw [hjgen, euclideanLocalDegree_relativeHomology] at heq
  exact heq

end DifferentialGeometry.LocalDegree
end
-- ====== end DifferentialGeometry/Topology/LocalDegree/OpenDomain.lean ======

-- ====== begin DifferentialGeometry/Topology/LocalDegree/EmbeddingComposition.lean ======
section


open CategoryTheory Set

namespace DifferentialGeometry.LocalDegree

open DifferentialGeometry.Homology

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (d + 1))
local notation "Z" => ModuleCat.of ℤ ℤ

theorem euclideanLocalDegree_sub_comp_of_injOn
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    {f g : E → E} (hf : ContinuousOn f U) (hfi : InjOn f U)
    (hg : ContinuousOn g V) (hgi : InjOn g V) (hm : MapsTo f U V)
    {x : E} (hx : x ∈ U) :
    euclideanLocalDegree (fun z => g (f z) - g (f x)) x
        (isolatedZero_sub_of_injOn hU (hg.comp hf hm) (hgi.comp hfi hm) hx) =
      euclideanLocalDegree (fun z => f z - f x) x
          (isolatedZero_sub_of_injOn hU hf hfi hx) *
        euclideanLocalDegree (fun z => g z - g (f x)) (f x)
          (isolatedZero_sub_of_injOn hV hg hgi (hm hx)) := by
  let F : TopCat.of U ⟶ TopCat.of V :=
    TopCat.ofHom ⟨fun z => ⟨f z, hm z.2⟩, hf.domRestrict.subtype_mk _⟩
  let G : TopCat.of V ⟶ TopCat.of (univ : Set E) :=
    TopCat.ofHom ⟨fun z => ⟨g z, mem_univ _⟩, hg.domRestrict.subtype_mk _⟩
  have hFp : MapsTo F ({(⟨x, hx⟩ : U)}ᶜ : Set U)
      ({(⟨f x, hm hx⟩ : V)}ᶜ : Set V) := by
    intro z hz heq
    apply hz
    apply Subtype.ext
    exact hfi z.2 hx (congrArg (fun a : V => (a : E)) heq)
  have hGp : MapsTo G ({(⟨f x, hm hx⟩ : V)}ᶜ : Set V)
      ({(⟨g (f x), mem_univ _⟩ : (univ : Set E))}ᶜ : Set (univ : Set E)) := by
    intro z hz heq
    apply hz
    apply Subtype.ext
    exact hgi z.2 (hm hx) (congrArg (fun a : (univ : Set E) => (a : E)) heq)
  have hFdeg := euclideanLocalDegree_open_relativeHomology hU hV hf hfi hm hx
    F (fun _ => rfl) hFp
  have hGdeg := euclideanLocalDegree_open_relativeHomology hV isOpen_univ hg hgi
    (mapsTo_univ g V) (hm hx) G (fun _ => rfl) hGp
  have hGFdeg := euclideanLocalDegree_open_relativeHomology hU isOpen_univ
    (hg.comp hf hm) (hgi.comp hfi hm) (mapsTo_univ (g ∘ f) U) hx
    (F ≫ G) (fun _ => rfl) (hGp.comp hFp)
  have hcomp := relativeHomologyMap_comp Z F hFp G hGp (d + 1)
  have h := congrArg (fun q => q (euclideanOpenLocalGenerator hU x hx)) hcomp
  change relativeHomologyMap Z (F ≫ G) (hGp.comp hFp) (d + 1)
    (euclideanOpenLocalGenerator hU x hx) =
      relativeHomologyMap Z G hGp (d + 1)
        (relativeHomologyMap Z F hFp (d + 1) (euclideanOpenLocalGenerator hU x hx)) at h
  rw [hGFdeg, hFdeg, map_zsmul, hGdeg, smul_smul] at h
  exact euclideanOpenLocalGenerator_smul_injective isOpen_univ
    (g (f x)) (mem_univ _) h

end DifferentialGeometry.LocalDegree
end
-- ====== end DifferentialGeometry/Topology/LocalDegree/EmbeddingComposition.lean ======

-- ====== begin DifferentialGeometry/Topology/LocalDegree/EmbeddingParity.lean ======
section


open Set Filter
open scoped Topology

noncomputable section

namespace DifferentialGeometry.LocalDegree

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

def embeddingOrientationParity {U : Set E} (hU : IsOpen U)
    {f : E → E} (hf : ContinuousOn f U) (hinj : InjOn f U) (x : U) : ZMod 2 :=
  if euclideanLocalDegree (fun z => f z - f x) x
    (isolatedZero_sub_of_injOn hU hf hinj x.2) = 1 then 0 else 1

theorem embeddingOrientationParity_eq_zero_iff {U : Set E} (hU : IsOpen U)
    {f : E → E} (hf : ContinuousOn f U) (hinj : InjOn f U) (x : U) :
    embeddingOrientationParity hU hf hinj x = 0 ↔
      euclideanLocalDegree (fun z => f z - f x) x
        (isolatedZero_sub_of_injOn hU hf hinj x.2) = 1 := by
  simp [embeddingOrientationParity]

theorem embeddingOrientationParity_eq_one_iff {U : Set E} (hU : IsOpen U)
    {f : E → E} (hf : ContinuousOn f U) (hinj : InjOn f U) (x : U) :
    embeddingOrientationParity hU hf hinj x = 1 ↔
      euclideanLocalDegree (fun z => f z - f x) x
        (isolatedZero_sub_of_injOn hU hf hinj x.2) = -1 := by
  rcases euclideanLocalDegree_eq_one_or_neg_one_of_injOn hU hf hinj x.2 with hp | hn
  · simp [embeddingOrientationParity, hp]
  · simp [embeddingOrientationParity, hn]

theorem isLocallyConstant_embeddingOrientationParity {U : Set E} (hU : IsOpen U)
    {f : E → E} (hf : ContinuousOn f U) (hinj : InjOn f U) :
    IsLocallyConstant (embeddingOrientationParity hU hf hinj) :=
  (isLocallyConstant_euclideanLocalDegree_sub_of_injOn hU hf hinj).comp
    (fun k : ℤ => if k = 1 then (0 : ZMod 2) else 1)

theorem embeddingOrientationParity_eq_of_isPreconnected
    {U A : Set E} (hU : IsOpen U) {f : E → E}
    (hf : ContinuousOn f U) (hinj : InjOn f U)
    (hA : IsPreconnected A) (hAU : A ⊆ U)
    {x y : E} (hx : x ∈ A) (hy : y ∈ A) :
    embeddingOrientationParity hU hf hinj ⟨x, hAU hx⟩ =
      embeddingOrientationParity hU hf hinj ⟨y, hAU hy⟩ := by
  unfold embeddingOrientationParity
  rw [euclideanLocalDegree_sub_eq_of_isPreconnected hU hf hinj hA hAU hx hy]

theorem embeddingOrientationParity_comp
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    {f g : E → E} (hf : ContinuousOn f U) (hfi : InjOn f U)
    (hg : ContinuousOn g V) (hgi : InjOn g V) (hm : MapsTo f U V) (x : U) :
    embeddingOrientationParity hU (hg.comp hf hm) (hgi.comp hfi hm) x =
      embeddingOrientationParity hU hf hfi x +
        embeddingOrientationParity hV hg hgi ⟨f x, hm x.2⟩ := by
  unfold embeddingOrientationParity
  rw [show euclideanLocalDegree (fun z => (g ∘ f) z - (g ∘ f) x) x
      (isolatedZero_sub_of_injOn hU (hg.comp hf hm) (hgi.comp hfi hm) x.2) = _ from
    euclideanLocalDegree_sub_comp_of_injOn hU hV hf hfi hg hgi hm x.2]
  rcases euclideanLocalDegree_eq_one_or_neg_one_of_injOn hU hf hfi x.2 with hp | hn
  · rcases euclideanLocalDegree_eq_one_or_neg_one_of_injOn hV hg hgi (hm x.2) with hgp | hgn
    · simp [hp, hgp]
    · simp [hp, hgn]
  · rcases euclideanLocalDegree_eq_one_or_neg_one_of_injOn hV hg hgi (hm x.2) with hgp | hgn
    · simp [hn, hgp]
    · simp [hn, hgn, show (1 : ZMod 2) + 1 = 0 from by decide]

theorem embeddingOrientationParity_congr
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    {f g : E → E} (hf : ContinuousOn f U) (hfi : InjOn f U)
    (hg : ContinuousOn g V) (hgi : InjOn g V) {x : E}
    (hxU : x ∈ U) (hxV : x ∈ V) (hfg : f =ᶠ[𝓝 x] g) :
    embeddingOrientationParity hU hf hfi ⟨x, hxU⟩ =
      embeddingOrientationParity hV hg hgi ⟨x, hxV⟩ := by
  have hfgx : f x = g x := hfg.self_of_nhds
  have heq : (fun z => f z - f x) =ᶠ[𝓝 x] (fun z => g z - g x) := by
    filter_upwards [hfg] with z hz
    rw [hz, hfgx]
  unfold embeddingOrientationParity
  rw [euclideanLocalDegree_congr _ _ heq]

theorem embeddingOrientationParity_id {U : Set E} (hU : IsOpen U) (x : U) :
    embeddingOrientationParity hU continuousOn_id (injOn_id U) x = 0 := by
  have h := embeddingOrientationParity_comp hU hU continuousOn_id (injOn_id U)
    continuousOn_id (injOn_id U) (mapsTo_id U) x
  change embeddingOrientationParity hU continuousOn_id (injOn_id U) x =
    embeddingOrientationParity hU continuousOn_id (injOn_id U) x +
      embeddingOrientationParity hU continuousOn_id (injOn_id U) x at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)
end DifferentialGeometry.LocalDegree
end
end
-- ====== end DifferentialGeometry/Topology/LocalDegree/EmbeddingParity.lean ======
