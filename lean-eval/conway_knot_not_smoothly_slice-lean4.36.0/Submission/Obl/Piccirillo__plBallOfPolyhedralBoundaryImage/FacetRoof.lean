-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/FacetRoof.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Pyramid

/-! Affine coordinates on a tetrahedron over one marked facet. The other
three faces form the graph of the minimum of three barycentric coordinates. -/

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.FacetRoof

open Set LeanEval.KnotTheory Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion

noncomputable def center (b : AffineBasis (Fin 3) ℝ ModelPlane) : ModelPlane :=
  Finset.univ.centroid ℝ b

noncomputable def height (b : AffineBasis (Fin 3) ℝ ModelPlane) (u : ModelPlane) : ℝ :=
  min (b.coord 0 u) (min (b.coord 1 u) (b.coord 2 u))

theorem formulas_height (b : AffineBasis (Fin 3) ℝ ModelPlane) : Formulas (height b) :=
  (Formulas.affine (b.coord 0)).min ((Formulas.affine (b.coord 1)).min (Formulas.affine (b.coord 2)))

theorem continuous_height (b : AffineBasis (Fin 3) ℝ ModelPlane) : Continuous (height b) :=
  (b.coord 0).continuous_of_finiteDimensional.inf
    ((b.coord 1).continuous_of_finiteDimensional.inf (b.coord 2).continuous_of_finiteDimensional)

theorem le_height (b : AffineBasis (Fin 3) ℝ ModelPlane) (u : ModelPlane) (s : ℝ) :
    s ≤ height b u ↔ ∀ i, s ≤ b.coord i u := by
  simp only [height,le_min_iff]
  exact ⟨fun h i => by fin_cases i; exact h.1; exact h.2.1; exact h.2.2,
    fun h => ⟨h 0,h 1,h 2⟩⟩

theorem height_pos (b : AffineBasis (Fin 3) ℝ ModelPlane) (u : ModelPlane) :
    0 < height b u ↔ u ∈ interior (convexHull ℝ (range b)) := by
  rw [b.interior_convexHull]
  simp only [height,lt_min_iff]
  exact ⟨fun h i => by fin_cases i; exact h.1; exact h.2.1; exact h.2.2,
    fun h => ⟨h 0,h 1,h 2⟩⟩

theorem height_le_one (b : AffineBasis (Fin 3) ℝ ModelPlane) (u : ModelPlane) : height b u ≤ 1 := by
  have hh := (le_height b u (height b u)).mp le_rfl
  have hsum := b.sum_coord_apply_eq_one u
  rw [Fin.sum_univ_three] at hsum
  linarith only [hh 0,hh 1,hh 2,hsum]

private noncomputable def planar : R3 →ᵃ[ℝ] ModelPlane :=
  AffineMap.fst.comp Pyramid.pack.symm.toAffineEquiv.toAffineMap

private noncomputable def vertical : R3 →ᵃ[ℝ] ℝ :=
  (EuclideanSpace.proj (2 : Fin 3)).toLinearMap.toAffineMap

private noncomputable def flatten (b : AffineBasis (Fin 3) ℝ ModelPlane) :
    R3 →ᵃ[ℝ] (ModelPlane × ℝ) :=
  let d := AffineMap.const ℝ R3 (1 : ℝ) - vertical
  let offset := ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (center b)).toAffineMap.comp d
  (planar + offset).prod ((3 : ℝ)⁻¹ • d)

private theorem flatten_apply (b : AffineBasis (Fin 3) ℝ ModelPlane) (u : ModelPlane) (z : ℝ) :
    flatten b (Pyramid.pack (u,z)) = (u + (1-z) • center b,(3:ℝ)⁻¹ * (1-z)) := by
  change ((Pyramid.pack.symm (Pyramid.pack (u,z))).1 + (1-z) • center b,_) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

noncomputable def coords (b : AffineBasis (Fin 3) ℝ ModelPlane) :
    R3 ≃ᵃ[ℝ] (ModelPlane × ℝ) := by
  let g (p : ModelPlane × ℝ) := Pyramid.pack (p.1 - (3 * p.2) • center b,1 - 3*p.2)
  have hleft : Function.LeftInverse g (flatten b) := by
    intro x
    obtain ⟨⟨u,z⟩,rfl⟩ := Pyramid.pack.surjective x
    rw [flatten_apply]
    dsimp [g]
    rw [show 3 * ((3:ℝ)⁻¹ * (1-z)) = 1-z by ring,add_sub_cancel_right,sub_sub_cancel]
  have hright : Function.RightInverse g (flatten b) := by
    rintro ⟨u,s⟩
    dsimp only [g]
    rw [flatten_apply,sub_sub_cancel,sub_add_cancel]
    exact Prod.ext rfl (by dsimp; ring)
  exact AffineEquiv.ofBijective (φ := flatten b) ⟨hleft.injective,hright.surjective⟩

theorem coords_base (b : AffineBasis (Fin 3) ℝ ModelPlane) (u : ModelPlane) :
    coords b (linkLift u) = (u,0) := by
  change flatten b (Pyramid.pack (u,1)) = _
  simp [flatten_apply]

private theorem coords_apex (b : AffineBasis (Fin 3) ℝ ModelPlane) :
    coords b 0 = (center b,(3:ℝ)⁻¹) := by
  change flatten b 0 = _
  rw [← Pyramid.pack.map_zero]
  change flatten b (Pyramid.pack ((0:ModelPlane),0)) = _
  simp [flatten_apply]

private theorem affine_agree (b : AffineBasis (Fin 3) ℝ ModelPlane) (f g : R3 →ᵃ[ℝ] ℝ)
    (h : ∀ i, f (Pyramid.basis b i) = g (Pyramid.basis b i)) (x : R3) : f x = g x := by
  apply AffineMap.eqOn_affineSpan (s := range (Pyramid.basis b)) (f := f) (g := g)
  · rintro _ ⟨i,rfl⟩
    exact h i
  · rw [(Pyramid.basis b).tot]
    trivial

/-- In these coordinates the marked face has zero height and the tetrahedron
has a triangular roof above it. -/
theorem mem_iff (b : AffineBasis (Fin 3) ℝ ModelPlane) (x : R3) :
    x ∈ solid (Pyramid.basis b) ↔ (coords b x).2 ∈ Icc 0 (height b (coords b x).1) := by
  let f := coords b
  let v := (AffineMap.snd : ModelPlane × ℝ →ᵃ[ℝ] ℝ).comp f.toAffineMap
  let u := (AffineMap.fst : ModelPlane × ℝ →ᵃ[ℝ] ModelPlane).comp f.toAffineMap
  have h0 : (Pyramid.basis b).coord 0 x = 3 * (f x).2 :=
    affine_agree b ((Pyramid.basis b).coord 0) ((3 : ℝ) • v) (by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [(Pyramid.basis b).coord_apply_eq]
        change (1:ℝ) = 3 * (coords b (Pyramid.basis b 0)).2
        rw [Pyramid.basis_zero,coords_apex]
        norm_num
      · rw [(Pyramid.basis b).coord_apply_ne (Fin.succ_ne_zero j).symm]
        change (0:ℝ) = 3 * (coords b (Pyramid.basis b j.succ)).2
        rw [Pyramid.basis_succ,coords_base]
        simp) x
  have hs (j : Fin 3) : (Pyramid.basis b).coord j.succ x = b.coord j (f x).1 - (f x).2 :=
    affine_agree b ((Pyramid.basis b).coord j.succ) ((b.coord j).comp u - v) (by
      intro i
      refine Fin.cases ?_ (fun k => ?_) i
      · rw [(Pyramid.basis b).coord_apply_ne (Fin.succ_ne_zero j)]
        change (0:ℝ) = b.coord j (coords b (Pyramid.basis b 0)).1 - (coords b (Pyramid.basis b 0)).2
        rw [Pyramid.basis_zero,coords_apex]
        change 0 = b.coord j (Finset.univ.centroid ℝ b) - (3:ℝ)⁻¹
        rw [b.coord_apply_centroid (Finset.mem_univ j)]
        norm_num
      · rw [(Pyramid.basis b).coord_apply]
        change _ = b.coord j (coords b (Pyramid.basis b k.succ)).1 - (coords b (Pyramid.basis b k.succ)).2
        rw [Pyramid.basis_succ,coords_base]
        simp [b.coord_apply]) x
  rw [solid,(Pyramid.basis b).convexHull_eq_nonneg_coord]
  change (∀ i, 0 ≤ (Pyramid.basis b).coord i x) ↔ 0 ≤ (f x).2 ∧ (f x).2 ≤ height b (f x).1
  rw [le_height]
  exact ⟨fun h => ⟨by linarith only [h 0,h0],fun j => sub_nonneg.mp (hs j ▸ h j.succ)⟩,
    fun h i => Fin.cases (by rw [h0]; exact mul_nonneg (by norm_num) h.1) (fun j => (hs j).symm ▸ sub_nonneg.mpr (h.2 j)) i⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.FacetRoof
