-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Peripheral/Conclusion.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral.CornerCircles
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral.CornerCurve
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral.PeripheralFilling
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral.Region
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral.SphericalDisks

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral
section



-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.hs_spherical_corner_essential_peripheral_circle, obligation o362, Submission/Obl/hs_spherical_corner_essential_peripheral_circle.lean:17-117, lib 73afa41051ce.
open Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral Set Topology in
theorem conclusion : ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] (q : Y → EuclideanSpace ℝ (Fin 3)) (ρ : (EuclideanSpace ℝ (Fin 3)) → ℝ) (ε : ℝ) (ψ : Y → ℝ) (β : ContinuousMap Circle Y), IsLocalHomeomorph q → ContDiff ℝ (↑(⊤ : ENat)) ρ → (∀ x : EuclideanSpace ℝ (Fin 3), ρ x = 0 → fderiv ℝ ρ x ≠ 0) → (ε = 1 ∨ ε = -1) → (∀ e : OpenPartialHomeomorph (Y) (EuclideanSpace ℝ (Fin 3)), (∀ y : Y, e y = q y) → ContDiffOn ℝ (↑(⊤ : ENat)) (ψ ∘ e.symm) e.target) → (∀ e : OpenPartialHomeomorph (Y) (EuclideanSpace ℝ (Fin 3)), (∀ y : Y, e y = q y) → ∀ x ∈ e.target, ψ (e.symm x) = 0 → fderiv ℝ (ψ ∘ e.symm) x ≠ 0 ∧ (ρ x = 0 → ∀ c : ℝ, fderiv ℝ (ψ ∘ e.symm) x ≠ c • fderiv ℝ ρ x)) → IsCompact {y : Y | ψ y ≤ 0 ∧ ε * ρ (q y) ≤ 0} → (∀ x ∈ {y : Y | ψ y ≤ 0 ∧ ε * ρ (q y) ≤ 0 ∧ (ψ y = 0 ∨ ρ (q y) = 0)}, Nonempty (↥(connectedComponentIn {y : Y | ψ y ≤ 0 ∧ ε * ρ (q y) ≤ 0 ∧ (ψ y = 0 ∨ ρ (q y) = 0)} x) ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) → (∀ z : Circle, ψ (β z) ≤ 0 ∧ ρ (q (β z)) = 0) → (¬ (∃ c : ContinuousMap ↥(Metric.closedBall (0 : ℂ) 1) ↥({x : EuclideanSpace ℝ (Fin 3) | ρ x = 0}), ∀ z : Circle, (c ⟨(z : ℂ), Metric.sphere_subset_closedBall z.property⟩ : EuclideanSpace ℝ (Fin 3)) = q (β z))) → ∃ γ : ContinuousMap Circle Y, Function.Injective γ ∧ (∀ z : Circle, ψ (γ z) = 0 ∧ ρ (q (γ z)) = 0) ∧ (¬ (∃ c : ContinuousMap ↥(Metric.closedBall (0 : ℂ) 1) ↥({x : EuclideanSpace ℝ (Fin 3) | ρ x = 0}), ∀ z : Circle, (c ⟨(z : ℂ), Metric.sphere_subset_closedBall z.property⟩ : EuclideanSpace ℝ (Fin 3)) = q (γ z))) := by
  classical
  intro Y _ _ q ρ ε ψ β hq hρ hρreg hε hψ htrans hcompact hspheres hβ hnon
  by_contra hn
  have hψc : Continuous ψ := continuous_of_smooth_sheets hq hψ
  have hcorner := isCompact_cornerLocus hq.continuous hρ.continuous hψc hcompact
  have hcharts := corner_locus_chartedSpace hq hρ hρreg hψ
    (fun e he x hx hzero hrho => (htrans e he x hx hzero).2 hrho)
  let I := ConnectedComponents (cornerLocus q ρ ψ)
  letI : Finite I := finite_corner_components hcorner hcharts
  obtain ⟨c, hc, hdis, hcover⟩ := exists_corner_circle_family hcorner hcharts
  let B := regionBoundary q ρ ε ψ
  have hβB (z : Circle) : β z ∈ B := by
    exact ⟨(hβ z).1, by rw [(hβ z).2, mul_zero], Or.inr (hβ z).2⟩
  let K := connectedComponentIn B (β 1)
  have hKB : K ⊆ B := connectedComponentIn_subset B (β 1)
  obtain ⟨e⟩ : Nonempty (K ≃ₜ Sphere) := hspheres (β 1) (hβB 1)
  have hβK (z : Circle) : β z ∈ K :=
    (isPreconnected_range β.continuous).subset_connectedComponentIn (mem_range_self 1)
      (by rintro _ ⟨w, rfl⟩; exact hβB w) (mem_range_self z)
  have hcornerB : cornerLocus q ρ ψ ⊆ B := by
    intro y hy
    exact ⟨hy.1.le, by rw [hy.2, mul_zero], Or.inl hy.1⟩
  have hcB (i : I) : range (c i) ⊆ B := by
    intro y hy
    exact hcornerB (hcover.subset (mem_iUnion_of_mem i hy))
  have hcK (i : I) (hx : (range (c i) ∩ K).Nonempty) : range (c i) ⊆ K := by
    obtain ⟨x, hx, hxK⟩ := hx
    exact ((isPreconnected_range (c i).continuous).subset_connectedComponentIn hx (hcB i)).trans
      (connectedComponentIn_eq hxK).symm.subset
  let J := {i : I // range (c i) ⊆ K}
  let a : J → C(Circle, K) := fun i =>
    ⟨fun z => ⟨c i.val z, i.property (mem_range_self z)⟩,
      (c i.val).continuous.subtype_mk _⟩
  have hai (i : J) : Function.Injective (a i) :=
    fun z w h => hc i.val (congrArg Subtype.val h)
  have hpair : Pairwise (fun i j : J => Disjoint (range (a i)) (range (a j))) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro x ⟨z, rfl⟩ ⟨w, hw⟩
    exact disjoint_left.mp (hdis (fun h => hij (Subtype.ext h)))
      (mem_range_self z) ⟨w, congrArg Subtype.val hw⟩
  have haCorner : (⋃ i, range (a i)) = {x : K | x.val ∈ cornerLocus q ρ ψ} := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, z, hz⟩ := mem_iUnion.mp hx
      have h := hcover.subset (mem_iUnion_of_mem i.val (mem_range_self z))
      change x.val ∈ cornerLocus q ρ ψ
      have he : c i.val z = x.val := congrArg Subtype.val hz
      exact he ▸ h
    · intro hx
      obtain ⟨i, z, hz⟩ := mem_iUnion.mp (hcover.symm.subset hx)
      have hi : range (c i) ⊆ K := hcK i ⟨x.val, ⟨z, hz⟩, x.property⟩
      exact mem_iUnion_of_mem (⟨i, hi⟩ : J) ⟨z, Subtype.ext hz⟩
  let F : Set K := {x | ρ (q x.val) = 0}
  have hF : IsClosed F := isClosed_eq
    (hρ.continuous.comp (hq.continuous.comp continuous_subtype_val)) continuous_const
  have haF (i : J) : range (a i) ⊆ F := by
    intro x hx
    exact (haCorner.subset (mem_iUnion_of_mem i hx)).2
  have hfrontF : frontier F ⊆ ⋃ i, range (a i) := by
    intro x hx
    rw [haCorner]
    have hxF : ρ (q x.val) = 0 := hF.frontier_subset hx
    refine ⟨?_, hxF⟩
    have hxψ : ψ x.val ≤ 0 := (hKB x.property).1
    by_contra hxne
    have hxlt := lt_of_le_of_ne hxψ hxne
    have hopen : IsOpen {x : K | ψ x.val < 0} :=
      isOpen_lt (hψc.comp continuous_subtype_val) continuous_const
    have hsub : {x : K | ψ x.val < 0} ⊆ F := by
      intro y hy
      exact ((hKB y.property).2.2).resolve_left hy.ne
    exact hx.2 (interior_maximal hsub hopen hxlt)
  let S := {x : E | ρ x = 0}
  let f : C(F, S) :=
    ⟨fun x => ⟨q x.val.val, x.property⟩,
      (hq.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩
  let b : C(Circle, F) :=
    ⟨fun z => ⟨⟨β z, hβK z⟩, (hβ z).2⟩,
      (β.continuous.subtype_mk _).subtype_mk _⟩
  have hfill : ∀ d : C(Circle, F), Function.Injective d →
      (∀ z, (d z : K) ∈ ⋃ i, range (a i)) →
      ∃ g : C(Disk, S), ∀ z, g (diskCircle z) = f (d z) := by
    intro d hd hda
    let γ : C(Circle, Y) :=
      ⟨fun z => (d z).val.val,
        continuous_subtype_val.comp (continuous_subtype_val.comp d.continuous)⟩
    have hγi : Function.Injective γ :=
      Subtype.val_injective.comp (Subtype.val_injective.comp hd)
    have hγ : ∀ z, ψ (γ z) = 0 ∧ ρ (q (γ z)) = 0 :=
      fun z => haCorner.subset (hda z)
    have hge : ∃ g : C(Disk, S), ∀ z : Circle,
        (g (diskCircle z) : E) = q (γ z) := by
      by_contra hno
      exact hn ⟨γ, hγi, hγ, hno⟩
    obtain ⟨g, hg⟩ := hge
    exact ⟨g, fun z => Subtype.ext (hg z)⟩
  obtain ⟨g, hg⟩ := fill_loop_of_peripheral_fillings e a hai hpair hF haF hfrontF f b hfill
  exact hnon ⟨g, fun z => congrArg Subtype.val (hg z)⟩

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Peripheral
