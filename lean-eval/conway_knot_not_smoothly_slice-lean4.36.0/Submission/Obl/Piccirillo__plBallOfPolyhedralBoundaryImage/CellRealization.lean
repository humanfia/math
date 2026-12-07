-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/CellRealization.lean.
-- From this LOT tree, o061/x0175, CellRealization.lean at d928aaa.
import Submission.Lib.PolyhedralRegions.Cells
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.MeshRealization

/-! A correspondence between the cells of two hyperplane arrangements
realizes a PL homeomorphism on their bounded selected regions. -/

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

open Set LeanEval.KnotTheory Geometry Submission.Lib.AffineArrangement
open Submission.Lib.PolyhedralRegions (IsUnionOfCells)

private theorem reps_antisymm {T : Arrangement} {x y : R3} (hx : x ∈ B T) (hy : y ∈ B T)
    (hxy : x ∈ Dc T y) (hyx : y ∈ Dc T x) : x = y :=
  eq_of_mem_Cc_of_mem_Cc hx hy (self_mem_Cc x)
    (fun φ hφ => ⟨hyx φ hφ, hxy φ hφ⟩)

private theorem face_reps {T : Arrangement} {P : Set R3} (hc : IsUnionOfCells T P)
    {s : Finset R3} (hs : s ∈ (complex T P).faces) : (s : Set R3) ⊆ B T ∩ P := by
  obtain ⟨_, hchain, x, hx, hsub⟩ := hs
  exact fun q hq => ⟨hchain.1 hq, hc x hx (hsub hq)⟩

private theorem map_chain_face {T S : Arrangement} {P Q : Set R3} (hc : IsUnionOfCells T P)
    {v : R3 → R3} (hv : MapsTo v (B T ∩ P) (B S ∩ Q))
    (hord : ∀ x ∈ B T ∩ P, ∀ y ∈ B T ∩ P, x ∈ Dc T y → v x ∈ Dc S (v y))
    (s : Finset R3) (hs : s ∈ (complex T P).faces) : s.image v ∈ (complex S Q).faces := by
  classical
  have hsub := face_reps hc hs
  have hc' : IsChn S (s.image v) := by
    constructor
    · intro q hq
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
      exact (hv (hsub ha)).1
    · intro a ha b hb
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
      exact (hs.2.1.2 p hp q hq).imp (hord _ (hsub hp) _ (hsub hq)) (hord _ (hsub hq) _ (hsub hp))
  have hn := hs.1.image v
  obtain ⟨z, hz, htop⟩ := exists_top hc' hn
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
  exact ⟨hn, hc', v q, (hv (hsub hq)).2, fun a ha => htop a ha⟩

/-- An incidence-preserving correspondence of relative open cells determines a
homeomorphism affine on each simplex in each direction. The relation holds at every
vertex paired by these affine formulas. -/
theorem realize_cell_correspondence (T S : Arrangement) (P Q : Set R3)
    (hP : Bornology.IsBounded P) (hQ : Bornology.IsBounded Q)
    (hcP : IsUnionOfCells T P) (hcQ : IsUnionOfCells S Q)
    (R : R3 → R3 → Prop)
    (hf : ∀ x ∈ B T ∩ P, ∃ y ∈ B S ∩ Q, R x y)
    (hg : ∀ y ∈ B S ∩ Q, ∃ x ∈ B T ∩ P, R x y)
    (hord : ∀ {x y x' y'}, R x y → R x' y' → (x ∈ Dc T x' ↔ y ∈ Dc S y')) :
    ∃ e : P ≃ₜ Q,
      (∀ s ∈ (complex T P).faces, ∃ L : R3 →ᵃ[ℝ] R3, (∀ q ∈ s, R q (L q)) ∧
        ∀ x : P, x.val ∈ convexHull ℝ (s : Set R3) → (e x).val = L x) ∧
      (∀ s ∈ (complex S Q).faces, ∃ L : R3 →ᵃ[ℝ] R3, (∀ q ∈ s, R (L q) q) ∧
        ∀ x : Q, x.val ∈ convexHull ℝ (s : Set R3) → (e.symm x).val = L x) := by
  classical
  let v (x : R3) := if hx : x ∈ B T ∩ P then (hf x hx).choose else 0
  let w (y : R3) := if hy : y ∈ B S ∩ Q then (hg y hy).choose else 0
  have hv {x} (hx : x ∈ B T ∩ P) : v x ∈ B S ∩ Q ∧ R x (v x) := by
    simpa only [v, dite_eq_left hx] using (hf x hx).choose_spec
  have hw {y} (hy : y ∈ B S ∩ Q) : w y ∈ B T ∩ P ∧ R (w y) y := by
    simpa only [w, dite_eq_left hy] using (hg y hy).choose_spec
  have hvf := map_chain_face hcP (fun _ hx => (hv hx).1)
    (fun _ hx _ hy => (hord (hv hx).2 (hv hy).2).mp)
  have hwf := map_chain_face hcQ (fun _ hx => (hw hx).1)
    (fun _ hx _ hy => (hord (hw hx).2 (hw hy).2).mpr)
  have vertices {A : Arrangement} {V : Set R3} (hc : IsUnionOfCells A V) :
      (complex A V).vertices ⊆ B A ∩ V :=
    fun p hp => face_reps hc ((complex A V).mem_vertices.mp hp) (Finset.mem_singleton_self p)
  have hwv : EqOn (w ∘ v) id (complex T P).vertices := by
    intro x hx
    have h := hv (vertices hcP hx)
    have h' := hw h.1
    exact reps_antisymm h'.1.1 (vertices hcP hx).1
      ((hord h'.2 h.2).mpr (self_mem_Dc _)) ((hord h.2 h'.2).mpr (self_mem_Dc _))
  have hvw : EqOn (v ∘ w) id (complex S Q).vertices := by
    intro y hy
    have h := hw (vertices hcQ hy)
    have h' := hv h.1
    exact reps_antisymm h'.1.1 (vertices hcQ hy).1
      ((hord h'.2 h.2).mp (self_mem_Dc _)) ((hord h.2 h'.2).mp (self_mem_Dc _))
  obtain ⟨e, he, he'⟩ := realize_mesh_equivalence (complex T P) (complex S Q)
    (faces_finite _ _) (faces_finite _ _) v w hvf hwf hwv hvw
  let a := Homeomorph.setCongr (space_eq_of_cells hP hcP)
  let b := Homeomorph.setCongr (space_eq_of_cells hQ hcQ)
  refine ⟨(a.symm.trans e).trans b, fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨L, hL, hp⟩ := he s hs
    exact ⟨L, fun q hq => hL hq ▸ (hv (face_reps hcP hs hq)).2,
      fun x hx => hp (a.symm x) hx⟩
  · obtain ⟨L, hL, hp⟩ := he' s hs
    exact ⟨L, fun q hq => hL hq ▸ (hw (face_reps hcQ hs hq)).2,
      fun x hx => hp (b.symm x) hx⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
