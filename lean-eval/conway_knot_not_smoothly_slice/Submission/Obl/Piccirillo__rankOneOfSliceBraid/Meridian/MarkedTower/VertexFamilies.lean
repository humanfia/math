-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/VertexFamilies.lean.
-- Adapted from o150/x0392 at 715ed45, VertexFamilies.lean.
import Submission.Lib.RelativeDiskApproximation

open Set Function Geometry LeanEval.KnotTheory
open Submission.Lib.RelativeDiskApproximation (interpolate_mesh)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints

/-- Affine interpolation on a fixed finite mesh is jointly continuous in the parameter
and the point, assuming only continuity of the finitely many vertex values. -/
theorem interpolate_family {T : Type*} [TopologicalSpace T] (K : SimplicialComplex ℝ R3)
    (fin : K.faces.Finite) (v : T → R3 → R3)
    (cv : ∀ i ∈ K.vertices, Continuous (fun t => v t i)) :
    ∃ g : T → R3 → R3, Continuous (fun p : T × K.space => g p.1 p.2) ∧
      ∀ t s, s ∈ K.faces → ∃ A : R3 →ᵃ[ℝ] R3, EqOn (g t) A (convexHull ℝ (s : Set R3)) ∧
        EqOn A (v t) (s : Set R3) := by
  classical
  have finiteV : K.vertices.Finite := K.vertices_eq.symm ▸ fin.biUnion (fun s _ => s.finite_toSet)
  let := finiteV.fintype
  let mark (i : K.vertices) (z : R3) : R3 := if z = i.val then EuclideanSpace.single 0 (1:ℝ) else 0
  choose h ch hh using fun i : K.vertices => interpolate_mesh K fin (mark i)
  let P := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toLinearMap.toAffineMap
  let w (i : K.vertices) (z : R3) : ℝ := P (h i z)
  have cw (i) : Continuous (fun x : K.space => w i x) :=
    P.continuous_of_finiteDimensional.comp (continuousOn_iff_continuous_domRestrict.mp (ch i))
  let g (t : T) (x : R3) := ∑ i : K.vertices, w i x • v t i
  refine ⟨g,continuous_finsetSum _ (fun i _ => ((cw i).comp continuous_snd).smul
    ((cv i i.2).comp continuous_fst)),?_⟩
  intro t s hs
  choose L hL lv using fun i : K.vertices => hh i s hs
  let part (i : K.vertices) := (AffineMap.lineMap (0 : R3) (v t i)).comp (P.comp (L i))
  let A := ∑ i : K.vertices, part i
  have ax (x : R3) : A x = ∑ i : K.vertices, P (L i x) • v t i := by
    let ev : (R3 →ᵃ[ℝ] R3) →+ R3 := ⟨⟨fun M => M x,rfl⟩,fun _ _ => rfl⟩
    change ev (∑ i, part i) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change AffineMap.lineMap (0 : R3) (v t i) (P (L i x)) = _
    simp [AffineMap.lineMap_apply_module]
  refine ⟨A,fun x hx => ?_,fun x hx => ?_⟩
  · rw [ax]
    exact Finset.sum_congr rfl (fun i _ => congrArg (fun c => P c • v t i) (hL i hx))
  · rw [ax]
    let j : K.vertices := ⟨x,K.vertices_eq.symm ▸ mem_iUnion₂.mpr ⟨s,hs,hx⟩⟩
    rw [Finset.sum_eq_single j]
    · rw [lv j hx]
      change (mark j x) 0 • v t x = v t x
      simp [mark,j]
    · intro i _ ne
      rw [lv i hx]
      have different : x ≠ i.val := fun he => ne (Subtype.ext he.symm)
      simp [mark,different,P]
    · simp

/-- Values on the vertices where they are fixed determine the value at every point of
the closed simplex, including faces shared with moving simplices. -/
theorem agree_on_fixed_face {Y : Type*} {q : Y → R3} {f : R3 → Y} {g v : R3 → R3}
    {s : Finset R3} {A B : R3 →ᵃ[ℝ] R3}
    (old : EqOn (q ∘ f) A (convexHull ℝ (s : Set R3)))
    (now : EqOn g B (convexHull ℝ (s : Set R3))) (vert : EqOn B v (s : Set R3))
    (fixed : EqOn v (q ∘ f) (s : Set R3)) : EqOn g (q ∘ f) (convexHull ℝ (s : Set R3)) :=
  now.trans (((AffineMap.eqOn_affineSpan (vert.trans (fixed.trans (old.mono (subset_convexHull ℝ _))))).mono
    (convexHull_subset_affineSpan _)).trans old.symm)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints
