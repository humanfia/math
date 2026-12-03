-- Adapted from this LOT tree, o001, session x0012, commit e30a052,
-- Submission/Obl/hs304_lie_of_no_padic/Newman/Orientation.lean.
import Mathlib
import Submission.Seed.HSPort.hs_newman.CyclicRigidity

/-!
# Local orientation of homeomorphisms close to the identity

A homeomorphism of an open subset of `ℝ^(k+2)` that moves every point of a closed ball by
less than half its radius preserves the standard local orientation (local homology generator)
at the center. This is the orientation input of the metric form of Newman's theorem: the
local degree of the homeomorphism at the center is `1` by the straight-line homotopy to the
identity, and the seed's relative degree formula identifies that degree with the local
orientation coordinate.

Built on the seed's degree API (`Submission.Seed.HSPort.hs_newman`, ported from the HS tree).
-/

open Set Function Topology Metric
open Submission.Seed.HSPort.hs_newman

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace Submission.Obl.hs304_newman_small_prime_orbits


variable {k : ℕ} {X : Type} [TopologicalSpace X]

def rangeLift (i : C(X, EuclideanSpace ℝ (Fin (k + 2)))) (hi : IsOpenEmbedding i)
    (S : Set (EuclideanSpace ℝ (Fin (k + 2)))) (hS : S ⊆ range i) : C(S, X) :=
  ⟨fun z => hi.isEmbedding.toHomeomorph.symm ⟨z.val, hS z.prop⟩, by fun_prop⟩

lemma apply_rangeLift (i : C(X, EuclideanSpace ℝ (Fin (k + 2)))) (hi : IsOpenEmbedding i)
    (S : Set (EuclideanSpace ℝ (Fin (k + 2)))) (hS : S ⊆ range i) (z : S) :
    i (rangeLift i hi S hS z) = z.val := by
  have h := hi.isEmbedding.toHomeomorph.apply_symm_apply ⟨z.val, hS z.prop⟩
  exact congrArg Subtype.val h

lemma homologyMap_congr {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {f f' : C(Y, Z)} (h : f = f') (U : Set Y) (V : Set Z) (hf : MapsTo f U V)
    (hf' : MapsTo f' U V) (n : ℕ) :
    Relative.homologyMap f U V hf n = Relative.homologyMap f' U V hf' n := by
  subst h; rfl

lemma rangeLift_mapsTo (i : C(X, EuclideanSpace ℝ (Fin (k + 2)))) (hi : IsOpenEmbedding i)
    (W : Set (EuclideanSpace ℝ (Fin (k + 2)))) (hW : W ⊆ range i) (x : X) :
    MapsTo (rangeLift i hi W hW) ((Subtype.val : W → _) ⁻¹' ({i x}ᶜ)) ({x}ᶜ) := by
  intro w hw hwx
  apply hw
  change w.val = i x
  rw [← apply_rangeLift i hi W hW w]
  exact congrArg i hwx

/-- The oriented support class of a point, pulled back to the source of an open embedding,
is the standard local generator there. -/
theorem rangeLift_openSupportClass [T1Space X]
    (i : C(X, EuclideanSpace ℝ (Fin (k + 2)))) (hi : IsOpenEmbedding i)
    (W : Set (EuclideanSpace ℝ (Fin (k + 2)))) (hWo : IsOpen W) (hW : W ⊆ range i)
    (x : X) (hxW : i x ∈ W) :
    Relative.homologyMap (rangeLift i hi W hW) ((Subtype.val : W → _) ⁻¹' ({i x}ᶜ)) ({x}ᶜ)
        (rangeLift_mapsTo i hi W hW x) (k + 2)
        (Relative.openSupportClass {i x} W isCompact_singleton hWo
          (singleton_subset_iff.mpr hxW) (k + 2) ((Relative.orientedEuclideanCoordinate k).symm 1)) =
      (Relative.embeddedEuclideanCoordinate k i hi x).symm 1 := by
  apply (Relative.openEmbeddingPointEquiv i hi x (k + 2)).injective
  have hs : Relative.openEmbeddingPointEquiv i hi x (k + 2)
      ((Relative.embeddedEuclideanCoordinate k i hi x).symm 1) = Relative.pointClass k (i x) := by
    apply (Relative.pointEquiv k (i x)).injective
    rw [Relative.pointEquiv_pointClass]
    exact (Relative.embeddedEuclideanCoordinate k i hi x).apply_symm_apply 1
  have hmi : MapsTo i ({x}ᶜ) ({i x}ᶜ) := fun y hy => hi.injective.ne hy
  have happ : ∀ a, Relative.openEmbeddingPointEquiv i hi x (k + 2) a =
      Relative.homologyMap i ({x}ᶜ) ({i x}ᶜ) hmi (k + 2) a :=
    fun a => Relative.openEmbeddingPointEquiv_apply i hi x (k + 2) a
  rw [hs, happ, ← LinearMap.comp_apply, Relative.homologyMap_comp]
  have hcomp : i.comp (rangeLift i hi W hW) =
      (Relative.subtypeMap W).comp (ContinuousMap.id W) := by
    refine ContinuousMap.ext fun w => ?_
    exact apply_rangeLift i hi W hW w
  let xW : W := ⟨i x, hxW⟩
  have hm1 : MapsTo (ContinuousMap.id W) ((Subtype.val : W → _) ⁻¹' ({i x}ᶜ)) ({xW}ᶜ) :=
    Relative.openSupport_point_mapsTo {i x} W xW rfl
  have hm2 : MapsTo (Relative.subtypeMap W) ({xW}ᶜ) ({i x}ᶜ) :=
    fun y hy => Subtype.val_injective.ne hy
  rw [homologyMap_congr hcomp _ _ _ ((hm2.comp hm1)), ← Relative.homologyMap_comp _ _ _ _ _ hm1 hm2,
    LinearMap.comp_apply, ← Relative.openPointEquiv_apply W hWo xW]
  exact Relative.openSupportClass_oriented k {i x} W isCompact_singleton hWo
    (singleton_subset_iff.mpr hxW) xW rfl



/-- A homeomorphism that moves every point of a closed ball (in coordinates) by less than half
its radius preserves the standard local orientation at the center. -/
theorem homeomorphPointEquiv_generator_of_close [T2Space X]
    (i : C(X, EuclideanSpace ℝ (Fin (k + 2)))) (hi : IsOpenEmbedding i) (g : X ≃ₜ X)
    (x : X) (r : ℝ) (hr : 0 < r)
    (hball : closedBall (i x) r ⊆ range i)
    (hclose : ∀ z : X, dist (i z) (i x) ≤ r → dist (i (g z)) (i z) < r / 2) :
    Relative.homeomorphPointEquiv g x (k + 2)
        ((Relative.embeddedEuclideanCoordinate k i hi x).symm 1) =
      (Relative.embeddedEuclideanCoordinate k i hi (g x)).symm 1 := by
  let W : Set (EuclideanSpace ℝ (Fin (k + 2))) := ball (i x) r
  have hWo : IsOpen W := isOpen_ball
  have hcl : closure W = closedBall (i x) r := closure_ball (i x) hr.ne'
  have hK : IsCompact (closure W) := hcl ▸ isCompact_closedBall _ _
  have hWi : W ⊆ range i := ball_subset_closedBall.trans hball
  have hcWi : closure W ⊆ range i := hcl ▸ hball
  let L : C(closure W, X) := rangeLift i hi (closure W) hcWi
  have hL : ∀ z, i (L z) = z.val := apply_rangeLift i hi (closure W) hcWi
  let f₀ : C(closure W, EuclideanSpace ℝ (Fin (k + 2))) := i.comp ((g : C(X, X)).comp L)
  let f₁ : C(closure W, EuclideanSpace ℝ (Fin (k + 2))) := Relative.subtypeMap (closure W)
  let y : EuclideanSpace ℝ (Fin (k + 2)) := i (g x)
  have hgx : dist y (i x) < r / 2 := hclose x (by rw [dist_self]; exact hr.le)
  have hyW : y ∈ W := by
    change dist y (i x) < r
    linarith
  have hcz : ∀ z : closure W, dist (z : EuclideanSpace ℝ (Fin (k + 2))) (i x) ≤ r := by
    intro z
    have hsub : closure W ⊆ closedBall (i x) r := hcl.le
    exact hsub z.property
  have hfront : ∀ z : closure W, (z : EuclideanSpace ℝ (Fin (k + 2))) ∉ W →
      dist (z : EuclideanSpace ℝ (Fin (k + 2))) (i x) = r := by
    intro z hz
    have h1 := hcz z
    have h2 : ¬ dist (z : EuclideanSpace ℝ (Fin (k + 2))) (i x) < r := hz
    linarith
  have hmove : ∀ z : closure W, dist (f₀ z) (z : EuclideanSpace ℝ (Fin (k + 2))) < r / 2 := by
    intro z
    have h := hclose (L z) (by rw [hL z]; exact hcz z)
    rw [hL z] at h
    exact h
  have hy₀ : ∀ z : closure W, (z : EuclideanSpace ℝ (Fin (k + 2))) ∉ W → f₀ z ≠ y := by
    intro z hz hzy
    have hzx : L z = x := g.injective (hi.injective hzy)
    have := hfront z hz
    rw [← hL z, hzx, dist_self] at this
    exact hr.ne this
  have hy₁ : ∀ z : closure W, (z : EuclideanSpace ℝ (Fin (k + 2))) ∉ W → f₁ z ≠ y := by
    intro z hz hzy
    apply hz
    change (z : EuclideanSpace ℝ (Fin (k + 2))) = y at hzy
    rw [hzy]
    exact hyW
  obtain ⟨D₀⟩ := nonempty_compactifiedLocalMap W hWo hK f₀ y hy₀
  obtain ⟨D₁⟩ := nonempty_compactifiedLocalMap W hWo hK f₁ y hy₁
  have hdeg₁ : D₁.degree (Relative.orientedEuclideanCoordinate k) = 1 :=
    D₁.degree_eq_one W hWo hyW subset_rfl (fun z _ => rfl) (fun z _ hz => hz) k _
  let F : C(unitInterval × closure W, EuclideanSpace ℝ (Fin (k + 2))) :=
    ⟨fun q => (1 - (q.1 : ℝ)) • f₀ q.2 + (q.1 : ℝ) • (q.2 : EuclideanSpace ℝ (Fin (k + 2))),
      by fun_prop⟩
  have havoid : ∀ (t : unitInterval) (z : closure W),
      (z : EuclideanSpace ℝ (Fin (k + 2))) ∉ W → F (t, z) ≠ (ContinuousMap.const unitInterval y) t := by
    intro t z hz hFz
    change (1 - (t : ℝ)) • f₀ z + (t : ℝ) • (z : EuclideanSpace ℝ (Fin (k + 2))) = y at hFz
    have ht0 : 0 ≤ (t : ℝ) := t.property.1
    have ht1 : (t : ℝ) ≤ 1 := t.property.2
    have hdecomp : (z : EuclideanSpace ℝ (Fin (k + 2))) - i x =
        (1 - (t : ℝ)) • ((z : EuclideanSpace ℝ (Fin (k + 2))) - f₀ z) + (y - i x) := by
      rw [← hFz]
      module
    have hnorm : dist (z : EuclideanSpace ℝ (Fin (k + 2))) (i x) < r := by
      rw [dist_eq_norm, hdecomp]
      calc ‖(1 - (t : ℝ)) • ((z : EuclideanSpace ℝ (Fin (k + 2))) - f₀ z) + (y - i x)‖
          ≤ ‖(1 - (t : ℝ)) • ((z : EuclideanSpace ℝ (Fin (k + 2))) - f₀ z)‖ + ‖y - i x‖ :=
            norm_add_le _ _
        _ = (1 - (t : ℝ)) * dist (f₀ z) (z : EuclideanSpace ℝ (Fin (k + 2))) + dist y (i x) := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith), dist_eq_norm, dist_eq_norm,
              norm_sub_rev]
        _ ≤ 1 * dist (f₀ z) (z : EuclideanSpace ℝ (Fin (k + 2))) + dist y (i x) := by
            have h0 := @dist_nonneg _ _ (f₀ z) (z : EuclideanSpace ℝ (Fin (k + 2)))
            nlinarith
        _ < r / 2 + r / 2 := by
            rw [one_mul]
            exact add_lt_add (hmove z) hgx
        _ = r := by ring
    exact hz hnorm
  have hdeg : D₀.degree (Relative.orientedEuclideanCoordinate k) =
      D₁.degree (Relative.orientedEuclideanCoordinate k) :=
    D₀.degree_homotopy D₁ hWo hK F (ContinuousMap.const unitInterval y)
      (fun z => by simp [F]) (fun z => by simp [F, f₁, Relative.subtypeMap]) rfl rfl havoid _
  have hxW : i x ∈ W := mem_ball_self hr
  have hfiber : ∀ z : closure W, z.val ∈ W → f₀ z = y → z.val ∈ ({i x} : Set _) := by
    intro z _ hzy
    have hzx : L z = x := g.injective (hi.injective hzy)
    rw [mem_singleton_iff, ← hL z, hzx]
  let j : C(W, X) := rangeLift i hi W hWi
  have hj : ∀ w, i (j w) = w.val := apply_rangeLift i hi W hWi
  have hres : Relative.closureMapRestriction f₀ (subset_refl W) = i.comp ((g : C(X, X)).comp j) := by
    refine ContinuousMap.ext fun w => ?_
    change i (g (L ⟨w.val, _⟩)) = i (g (j w))
    rfl
  have hmg : MapsTo (i.comp ((g : C(X, X)).comp j)) ((Subtype.val : W → _) ⁻¹' ({i x}ᶜ)) ({y}ᶜ) := by
    intro w hw hwy
    apply hw
    change w.val = i x
    rw [← hj w]
    exact congrArg i (g.injective (hi.injective hwy))
  have hmg' : MapsTo (Relative.closureMapRestriction f₀ (subset_refl W))
      ((Subtype.val : W → _) ⁻¹' ({i x}ᶜ)) ({y}ᶜ) := hres ▸ hmg
  have hrel := Relative.localDegree_eq_pointEquiv_pushforward k D₀ {i x} isCompact_singleton hWo
    (singleton_subset_iff.mpr hxW) (subset_refl W) hfiber hmg'
  rw [homologyMap_congr hres _ _ hmg' hmg] at hrel
  have hmj := rangeLift_mapsTo i hi W hWi x
  have hmgx : MapsTo (g : C(X, X)) ({x}ᶜ) ({g x}ᶜ) := fun z hz hzx => hz (g.injective hzx)
  have hmi : MapsTo i ({g x}ᶜ) ({y}ᶜ) := fun z hz => hi.injective.ne hz
  have hsplit : Relative.homologyMap (i.comp ((g : C(X, X)).comp j))
      ((Subtype.val : W → _) ⁻¹' ({i x}ᶜ)) ({y}ᶜ) hmg (k + 2) =
      (Relative.homologyMap i ({g x}ᶜ) ({y}ᶜ) hmi (k + 2)).comp
        ((Relative.homologyMap (g : C(X, X)) ({x}ᶜ) ({g x}ᶜ) hmgx (k + 2)).comp
          (Relative.homologyMap j ((Subtype.val : W → _) ⁻¹' ({i x}ᶜ)) ({x}ᶜ) hmj (k + 2))) := by
    rw [Relative.homologyMap_comp, Relative.homologyMap_comp]
  rw [hsplit, LinearMap.comp_apply, LinearMap.comp_apply,
    rangeLift_openSupportClass i hi W hWo hWi x hxW] at hrel
  have happ : ∀ a, Relative.openEmbeddingPointEquiv i hi (g x) (k + 2) a =
      Relative.homologyMap i ({g x}ᶜ) ({i (g x)}ᶜ) hmi (k + 2) a :=
    fun a => Relative.openEmbeddingPointEquiv_apply i hi (g x) (k + 2) a
  have hval : Relative.embeddedEuclideanCoordinate k i hi (g x)
      (Relative.homeomorphPointEquiv g x (k + 2)
        ((Relative.embeddedEuclideanCoordinate k i hi x).symm 1)) = 1 := by
    calc _ = D₀.degree (Relative.orientedEuclideanCoordinate k) := by
          rw [hrel]
          change Relative.pointEquiv k (i (g x))
            (Relative.openEmbeddingPointEquiv i hi (g x) (k + 2) _) = _
          rw [happ]
          rfl
      _ = D₁.degree (Relative.orientedEuclideanCoordinate k) := hdeg
      _ = 1 := hdeg₁
  apply (Relative.embeddedEuclideanCoordinate k i hi (g x)).injective
  rw [LinearEquiv.apply_symm_apply]
  exact hval



/-- Pointwise version of `Relative.embeddedEuclideanCoordinate_preserved`: preservation of the
standard local generator at `j x` by `gY` gives preservation at `x` by `gX`. -/
theorem generator_preserved_of_embedding {Y : Type} [TopologicalSpace Y] [T1Space Y]
    (j : C(X, Y)) (hj : IsOpenEmbedding j)
    (i : C(Y, EuclideanSpace ℝ (Fin (k + 2)))) (hi : IsOpenEmbedding i)
    (gX : X ≃ₜ X) (gY : Y ≃ₜ Y) (hc : ∀ x, gY (j x) = j (gX x)) (x : X)
    (hp : Cyclic.Relative.homeomorphPointEquiv gY (j x) (k + 2)
        ((Relative.embeddedEuclideanCoordinate k i hi (j x)).symm 1) =
      (Relative.embeddedEuclideanCoordinate k i hi (gY (j x))).symm 1) :
    Cyclic.Relative.homeomorphPointEquiv gX x (k + 2)
        ((Relative.embeddedEuclideanCoordinate k (i.comp j) (hi.comp hj) x).symm 1) =
      (Relative.embeddedEuclideanCoordinate k (i.comp j) (hi.comp hj) (gX x)).symm 1 := by
  have hcomp : j.comp (gX : C(X, X)) = (gY : C(Y, Y)).comp j := by
    ext z
    exact (hc z).symm
  have hm : MapsTo gY ({j x}ᶜ) ({j (gX x)}ᶜ) := by
    intro z hz he
    apply hz
    exact gY.injective (he.trans (hc x).symm)
  have hnat : (Relative.openEmbeddingPointEquiv j hj (gX x) (k + 2)).toLinearMap.comp
      (Cyclic.Relative.homeomorphPointEquiv gX x (k + 2)).toLinearMap =
      (Relative.homologyMap (gY : C(Y, Y)) ({j x}ᶜ) ({j (gX x)}ᶜ) hm (k + 2)).comp
        (Relative.openEmbeddingPointEquiv j hj x (k + 2)).toLinearMap := by
    ext a
    change Relative.openEmbeddingPointEquiv j hj (gX x) (k + 2)
      (Cyclic.Relative.homeomorphPointEquiv gX x (k + 2) a) =
      Relative.homologyMap (gY : C(Y, Y)) _ _ _ (k + 2)
        (Relative.openEmbeddingPointEquiv j hj x (k + 2) a)
    rw [Relative.openEmbeddingPointEquiv_apply, Relative.openEmbeddingPointEquiv_apply]
    change Relative.homologyMap j _ _ _ (k + 2)
      (Relative.homologyMap (gX : C(X, X)) ({x}ᶜ) ({gX x}ᶜ)
        (fun z hz he => hz (gX.injective he)) (k + 2) a) = _
    rw [← LinearMap.comp_apply, Relative.homologyMap_comp, ← LinearMap.comp_apply,
      Relative.homologyMap_comp]
    simp only [hcomp]
  have hgY : Relative.homologyMap (gY : C(Y, Y)) ({j x}ᶜ) ({j (gX x)}ᶜ) hm (k + 2)
      ((Relative.embeddedEuclideanCoordinate k i hi (j x)).symm 1) =
      (Relative.embeddedEuclideanCoordinate k i hi (j (gX x))).symm 1 := by
    have h2 : gY (j x) = j (gX x) := hc x
    have key : ∀ (y' : Y) (hy' : gY (j x) = y') (hm' : MapsTo gY ({j x}ᶜ) ({y'}ᶜ)),
        Relative.homologyMap (gY : C(Y, Y)) ({j x}ᶜ) ({y'}ᶜ) hm' (k + 2)
          ((Relative.embeddedEuclideanCoordinate k i hi (j x)).symm 1) =
        (Relative.embeddedEuclideanCoordinate k i hi y').symm 1 := by
      rintro y' rfl hm'
      exact hp
    exact key _ h2 hm
  apply (Relative.openEmbeddingPointEquiv j hj (gX x) (k + 2)).injective
  calc
    _ = Relative.homologyMap (gY : C(Y, Y)) ({j x}ᶜ) ({j (gX x)}ᶜ) hm (k + 2)
        (Relative.openEmbeddingPointEquiv j hj x (k + 2)
          ((Relative.embeddedEuclideanCoordinate k (i.comp j) (hi.comp hj) x).symm 1)) :=
      congrArg (fun T => T ((Relative.embeddedEuclideanCoordinate k (i.comp j) (hi.comp hj) x).symm 1)) hnat
    _ = Relative.homologyMap (gY : C(Y, Y)) ({j x}ᶜ) ({j (gX x)}ᶜ) hm (k + 2)
        ((Relative.embeddedEuclideanCoordinate k i hi (j x)).symm 1) := by
      rw [Relative.embeddedEuclideanGenerator_comp]
    _ = (Relative.embeddedEuclideanCoordinate k i hi (j (gX x))).symm 1 := hgY
    _ = _ := (Relative.embeddedEuclideanGenerator_comp k j hj i hi (gX x)).symm

end Submission.Obl.hs304_newman_small_prime_orbits
