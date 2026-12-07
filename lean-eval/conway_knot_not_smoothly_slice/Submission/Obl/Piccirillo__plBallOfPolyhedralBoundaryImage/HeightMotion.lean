-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/HeightMotion.lean.
-- Adapted from this LOT tree, o061/x0175, MeshIsotopy.lean at d928aaa.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SmallTrace

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

open Set Filter Geometry LeanEval.KnotTheory Submission.Lib.PolyhedralPairs Submission.Lib.PolyhedralRegions
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open scoped Topology

/-- A height-preserving ambient PL identification of two marked sets. -/
def LevelMatch {α : Type*} (l : R3 →ᵃ[ℝ] ℝ) (D : Set R3) (S : Set α) (f g : α → R3) : Prop :=
  ∃ G : R3 ≃ₜ R3, EqOn G id (interior D)ᶜ ∧ (∀ x ∈ S, G (f x) = g x) ∧
    (∀ x, l (G x) = l x) ∧ AffineCharts G

theorem LevelMatch.refl {α : Type*} (l : R3 →ᵃ[ℝ] ℝ) (D : Set R3) (S : Set α) (f : α → R3) :
    LevelMatch l D S f f :=
  ⟨Homeomorph.refl R3,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl,Formulas.id,Formulas.id⟩

theorem LevelMatch.symm {α : Type*} {l : R3 →ᵃ[ℝ] ℝ} {D : Set R3} {S : Set α}
    {f g : α → R3} (h : LevelMatch l D S f g) : LevelMatch l D S g f := by
  obtain ⟨G,hf,hg,hl,hG⟩ := h
  exact ⟨G.symm,fun _ hx => G.symm_apply_eq.mpr (hf hx).symm,
    fun _ hx => G.symm_apply_eq.mpr (hg _ hx).symm,
    fun x => by simpa only [G.apply_symm_apply] using (hl (G.symm x)).symm,hG.symm⟩

theorem LevelMatch.trans {α : Type*} {l : R3 →ᵃ[ℝ] ℝ} {D : Set R3} {S : Set α}
    {f g h : α → R3} (h₁ : LevelMatch l D S f g) (h₂ : LevelMatch l D S g h) :
    LevelMatch l D S f h := by
  obtain ⟨F,f₀,fm,fl,hF⟩ := h₁
  obtain ⟨G,g₀,gm,gl,hG⟩ := h₂
  exact ⟨F.trans G,fun x hx => (congrArg G (f₀ hx)).trans (g₀ hx),
    fun x hx => (congrArg G (fm x hx)).trans (gm x hx),fun x => (gl (F x)).trans (fl x),hF.trans hG⟩

/-- A finite family of parametrized polyhedra can move through affine embeddings
on a connected parameter space. The pieces may overlap, with their common
points tracked by the same parameter. -/
theorem extend_level_motion {X α ι : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [Finite ι] (b : AffineBasis (Fin 4) ℝ R3) (l : R3 →ᵃ[ℝ] ℝ) (V : ι → Set α) (e : X → α → R3)
    (hcont : ∀ x ∈ ⋃ i, V i, Continuous (fun t => e t x))
    (hin : ∀ t, e t '' (⋃ i, V i) ⊆ interior (solid b))
    (hjoin : ∀ t u x, x ∈ ⋃ i, V i → ∀ y ∈ ⋃ i, V i, e t x = e t y → e u x = e u y)
    (hheight : ∀ t u x, x ∈ ⋃ i, V i → l (e u x) = l (e t x))
    (hcut : ∀ t i, HasCutPlanes (e t '' V i))
    (hrel : ∀ t u i, ∃ L : R3 →ᵃ[ℝ] R3, ∀ x ∈ V i, e u x = L (e t x))
    (a z : X) : LevelMatch l (solid b) (⋃ i, V i) (e a) (e z) := by
  classical
  let S := ⋃ i, V i
  let R (t u : X) := LevelMatch l (solid b) S (e t) (e u)
  have hloc (t : X) : ∀ᶠ u in 𝓝 t, R t u := by
    let P (i : ι) := e t '' V i
    have hcov : (⋃ i, P i) = e t '' S := (image_iUnion ..).symm
    obtain ⟨W, hW, ε, hε, hsmall⟩ := extend_small_trace_preserving b l P (hcut t) (hcov ▸ hin t)
    have hclose (q : W) : ∀ᶠ u in 𝓝 t, ∀ x ∈ S, e t x = q → dist (e u x) q ≤ ε := by
      obtain ⟨x, hx, he⟩ := (show q.val ∈ e t '' S from hcov ▸ hW q.2)
      have ht := (hcont x hx).continuousAt (x := t)
      filter_upwards [ht.tendsto (Metric.ball_mem_nhds _ hε)] with u hu y hy hyq
      have hxy := hjoin t u y hy x hx (hyq.trans he.symm)
      simpa only [hxy, ← he] using (Metric.mem_ball.mp hu).le
    filter_upwards [eventually_all.mpr hclose] with u hu
    let f (y : R3) := if h : y ∈ e t '' S then e u h.choose else y
    have hf {x : α} (hx : x ∈ S) : f (e t x) = e u x := by
      have h := mem_image_of_mem (e t) hx
      simp only [f, dite_eq_left h]
      exact hjoin t u _ h.choose_spec.1 x hx h.choose_spec.2
    have hdisp (q : R3) (hq : q ∈ W) : dist (f q) q ≤ ε := by
      obtain ⟨x,hx,he⟩ := (show q ∈ e t '' S from hcov ▸ hW hq)
      exact (show f q = e u x by rw [← he, hf hx]) ▸ hu ⟨q,hq⟩ x hx he
    have hform (i : ι) : ∃ L : R3 →ᵃ[ℝ] R3, EqOn f L (P i) := by
      obtain ⟨L, hL⟩ := hrel t u i
      refine ⟨L, ?_⟩
      rintro _ ⟨x,hx,rfl⟩
      exact (hf (mem_iUnion.mpr ⟨i,hx⟩)).trans (hL x hx)
    have hl (p : R3) (hp : p ∈ W) : l (f p) = l p := by
      obtain ⟨x,hx,rfl⟩ := (show p ∈ e t '' S from hcov ▸ hW hp)
      rw [hf hx]
      exact hheight t u x hx
    obtain ⟨G,hfix,he,hG,hF⟩ := hsmall f hdisp hl hform
    exact ⟨G,hfix,fun x hx => (he (hcov.symm ▸ mem_image_of_mem _ hx)).trans (hf hx),hG,hF⟩
  let A := {t | R a t}
  have hA : IsClopen A := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro t ht
      filter_upwards [hloc t] with u hu
      exact fun hau => ht (LevelMatch.trans hau hu.symm)
    · apply isOpen_iff_mem_nhds.mpr
      intro t ht
      filter_upwards [hloc t] with u hu
      exact LevelMatch.trans ht hu
  have ha : a ∈ A := LevelMatch.refl _ _ _ _
  exact (show z ∈ A from hA.eq_univ ⟨a, ha⟩ ▸ mem_univ z)

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
