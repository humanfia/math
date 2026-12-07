import Submission.Lib.RibbonBoundary.Closure

/-! Explicit planar split components on the added strands. -/

namespace Submission.Lib.RibbonBoundary

open LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Submission.Lib.BraidLee Submission.Lib.BraidBands
open Submission.Lib.OrientedBraidClosure Submission.Lib.RibbonPresentation

/-- One rectangle at fixed x. The front edge has one subdivision per crossing slab. -/
noncomputable def rectangleVertices (p : ℕ) (depth : ℕ) : List R3 :=
  ((List.range (depth+1)).map fun (j : ℕ) => mkR3 p 0 (-(j:ℝ))) ++
    [mkR3 p 100 (-(depth:ℝ)), mkR3 p 100 0]

private theorem word_unused {n p : ℕ} (h : n < p) (w : List ℤ) (hw : WordValid n w)
    (k : ℕ) (v : List R3) :
    applyWord ⟨p, v⟩ w k = ⟨p,
      v ++ (List.range w.length).map (fun (j : ℕ) => mkR3 p 0 (-((k:ℝ) + j + 1)))⟩ := by
  induction w generalizing k v with
  | nil => simp; rfl
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := wordValid_cons.mp hw
    have hp : p ≠ g.natAbs := by omega
    have hq : p ≠ g.natAbs+1 := by omega
    rw [applyWord_cons]
    delta applyCrossing
    dsimp only
    rw [ite_eq_right hp, ite_eq_right hq]
    rw [ih hw]
    simp [List.range_succ_eq_map, List.append_assoc, Function.comp_def, add_comm, add_left_comm,
      add_assoc]

theorem unused_vertices (b : KnotBraid) (d : ℕ) (i : Fin d) :
    vertices (withUnknots (.braid b) d) (Fin.natAdd b.strands i) =
      rectangleVertices (b.strands+i.val+1) b.word.length := by
  let p := b.strands + i.val + 1
  have hpass := word_unused (p := p) (by dsimp [p]; omega) b.word b.valid 0 [mkR3 p 0 0]
  have he : (strandPass b.word p).1 = p := by
    delta strandPass
    dsimp only
    rw [hpass]
  have hverts : (strandPass b.word p).2 = rectangleVertices p b.word.length := by
    delta strandPass rectangleVertices
    dsimp only
    rw [hpass]
    simp [List.range_succ_eq_map, Function.comp_def]
  change (if b.word = [] then _ else circuit b.word p (b.strands+d) p) = _
  obtain ⟨fuel, hf⟩ := Nat.exists_eq_succ_of_ne_zero (n := b.strands+d)
    (by have := strands_pos b; omega)
  rw [ite_eq_right b.nonempty, hf, circuit_next]
  simp [he, hverts, p]

private theorem first_coord (x y z : ℝ) : mkR3 x y z 0 = x := rfl

private theorem bounded_crossing {n : ℕ} (s : State) (hs : s.pos ≤ n)
    (hv : ∀ v ∈ s.vertices, v 0 ≤ (n : ℝ)) (g : ℤ) (hg : g.natAbs < n) (t u : ℝ) :
    (applyCrossing s g t u).pos ≤ n ∧ ∀ v ∈ (applyCrossing s g t u).vertices, v 0 ≤ (n:ℝ) := by
  have ha : (g.natAbs : ℝ) ≤ n := by exact_mod_cast hg.le
  have hb : (g.natAbs : ℝ) + 1 ≤ n := by exact_mod_cast hg
  delta applyCrossing
  dsimp only
  have hs' : (s.pos:ℝ) ≤ n := by exact_mod_cast hs
  split_ifs <;> simp only [List.forall_mem_append, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true, first_coord,
    true_and, hs, hs', hg.le, ha, Nat.cast_add_one, hb, Nat.succ_le_iff, hg] <;> exact hv

private theorem bounded_word {n : ℕ} (w : List ℤ) (hw : WordValid n w) (k : ℕ)
    (s : State) (hs : s.pos ≤ n) (hv : ∀ v ∈ s.vertices, v 0 ≤ (n : ℝ)) :
    (applyWord s w k).pos ≤ n ∧ ∀ v ∈ (applyWord s w k).vertices, v 0 ≤ (n:ℝ) := by
  induction w generalizing k s with
  | nil => exact ⟨hs, hv⟩
  | cons g w ih =>
    obtain ⟨hg,hw⟩ := wordValid_cons.mp hw
    have hb := bounded_crossing s hs hv g hg.2 (-(k:ℝ)) (-((k:ℝ)+1))
    exact ih hw _ _ hb.1 hb.2

private theorem bounded_pass {n : ℕ} (w : List ℤ) (hw : WordValid n w) (p : ℕ) (hp : p ≤ n) :
    (strandPass w p).1 ≤ n ∧ ∀ v ∈ (strandPass w p).2, v 0 ≤ (n:ℝ) := by
  let s : State := ⟨p, [mkR3 p 0 0]⟩
  have hw' := bounded_word w hw 0 s hp (by simp [s, first_coord, hp])
  change (applyWord s w 0).pos ≤ n ∧ _ at hw'
  change (applyWord s w 0).pos ≤ n ∧ ∀ v ∈ (applyWord s w 0).vertices ++ _, _
  refine ⟨hw'.1, ?_⟩
  rw [List.forall_mem_append]
  exact ⟨hw'.2, by simp [first_coord, s] at *; exact hw'.1⟩

private theorem bounded_circuit {n : ℕ} (w : List ℤ) (hw : WordValid n w) (a fuel p : ℕ)
    (hp : p ≤ n) :
    ∀ v ∈ circuit w a fuel p, v 0 ≤ (n:ℝ) := by
  induction fuel generalizing p with
  | zero => exact fun _ h => False.elim (List.not_mem_nil h)
  | succ fuel ih =>
    have hb := bounded_pass w hw p hp
    change ∀ v ∈ (if (strandPass w p).1 = a then (strandPass w p).2
      else (strandPass w p).2 ++ circuit w a fuel (strandPass w p).1), _
    split
    · exact hb.2
    · exact List.forall_mem_append.mpr ⟨hb.2, ih _ hb.1⟩

/-- The whole distinguished polygon lies on the opposite side of the added strands. -/
theorem knot_image_bounded (b : KnotBraid) :
    b.toPL.image ⊆ {v | v 0 ≤ (b.strands : ℝ)} := by
  apply Set.Subset.trans (Lib.PolygonPresentations.polygon_subset_convexHull b.toPL)
  apply convexHull_min
  · change ∀ ⦃p : R3⦄, p ∈ braidClosure b.strands b.word → p 0 ≤ (b.strands:ℝ)
    rw [knot_vertices]
    exact fun _ => bounded_circuit b.word b.valid 1 b.strands 1 (strands_pos b) _
  · exact convex_halfSpace_le (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).isLinear _

end Submission.Lib.RibbonBoundary
