-- Adapted from: here:o018
import Submission.Lib.KirbyMovieChecks.Regions
import Submission.Lib.KirbyMovieChecks.PolygonChecks

namespace Submission.Lib.KirbyMovieChecks

open Set Submission.Lib.KirbyBands

namespace PatchGraph

def parameter (p : Patch) (i : Fin 3) := planeVec (p i).1
def space (p : Patch) (i : Fin 3) := (p i).2

def normalized (w : Fin 3 → ℚ) := (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

def graph (ps : List Patch) : Set (Plane × Point) :=
  {z | ∃ p ∈ ps, z ∈ convexHull ℚ (range p)}

theorem parameter_sum (p : Patch) (w : Fin 3 → ℚ) :
    planeVec (∑ i, w i • p i).1 = weighted (parameter p) w := by
  ext k
  fin_cases k <;> simp [weighted, planeVec, parameter, Fin.sum_univ_succ]

theorem space_sum (p : Patch) (w : Fin 3 → ℚ) :
    (∑ i, w i • p i).2 = weighted (space p) w := by
  simp [weighted, space, Fin.sum_univ_succ]

theorem mem_graph (ps : List Patch) (z : Plane × Point) :
    z ∈ graph ps ↔ ∃ p ∈ ps, ∃ w, normalized w ∧
      weighted (parameter p) w = planeVec z.1 ∧ weighted (space p) w = z.2 := by
  constructor
  · rintro ⟨p, hp, hx⟩
    obtain ⟨w, hw, hs, rfl⟩ := (Cell.hull_weights p z).mp hx
    exact ⟨p, hp, w, ⟨hw,hs⟩, (parameter_sum _ _).symm, (space_sum _ _).symm⟩
  · rintro ⟨p,hp,w,hw,he,he'⟩
    refine ⟨p, hp, (Cell.hull_weights p z).mpr ⟨w, hw.1, hw.2, Prod.ext ?_ ?_⟩⟩
    · exact planeVec_injective ((parameter_sum _ _).trans he)
    · exact (space_sum _ _).trans he'

private def difference {d : ℕ} (f g : Fin 3 → Fin d → ℚ) (k : Fin d) : Constraint 6 :=
  ⟨.positive, 0, Fin.append (fun i => f i k) (fun j => -g j k)⟩

private theorem difference_holds {d : ℕ} {f g : Fin 3 → Fin d → ℚ} {k : Fin d} {u v : Fin 3 → ℚ}
    (h : weighted g v k < weighted f u k) : (difference f g k).Holds (Fin.append u v) := by
  simp only [weighted, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  change 0 < 0 + ∑ i : Fin (3+3), Fin.append (fun i => f i k) (fun j => -g j k) i * Fin.append u v i
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, neg_mul, Finset.sum_neg_distrib]
  simpa [mul_comm, ← sub_eq_add_neg] using sub_pos.mpr h

private def ordered {d m : ℕ} (a b : Fin 3 → Fin d → ℚ) (f g : Fin 3 → Fin m → ℚ) :=
  let A := Cell.closed a
  let B := Cell.closed b
  A.separated B || (List.finRange m).all fun k =>
    Constraint.refutes (difference f g k :: A.constraints B)

private theorem ordered_correct {d m : ℕ} {a b : Fin 3 → Fin d → ℚ} {f g : Fin 3 → Fin m → ℚ}
    {u v : Fin 3 → ℚ} (hu : normalized u) (hv : normalized v)
    (he : weighted a u = weighted b v) (ht : ordered a b f g = true) :
    weighted f u ≤ weighted g v := by
  simp only [ordered, Bool.or_eq_true] at ht
  rcases ht with h | h
  · exact False.elim (Set.disjoint_left.mp (Cell.disjoint_of_separated h)
      (show weighted a u ∈ (Cell.closed a).points from ⟨u,hu.1,hu.2,rfl⟩) ⟨v,hv.1,hv.2,he.symm⟩)
  · intro k
    by_contra! hh
    apply Constraint.refutes_sound _ (List.all_eq_true.mp h k (List.mem_finRange _)) (Fin.append u v)
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact difference_holds hh
    · exact Cell.constraints_hold (a := Cell.closed a) (b := Cell.closed b)
        hu.1 hu.2 rfl hv.1 hv.2 he.symm r hr

def functional {d m : ℕ} (ps : List Patch) (src : Patch → Fin 3 → Fin d → ℚ)
    (dst : Patch → Fin 3 → Fin m → ℚ) : Bool :=
  ps.all fun p => ps.all fun q => ordered (src p) (src q) (dst p) (dst q)

private theorem functional_eq {d m : ℕ} {ps : List Patch} {src : Patch → Fin 3 → Fin d → ℚ}
    {dst : Patch → Fin 3 → Fin m → ℚ} (h : functional ps src dst = true) {p q : Patch}
    (hp : p ∈ ps) (hq : q ∈ ps) {u v : Fin 3 → ℚ} (hu : normalized u) (hv : normalized v)
    (he : weighted (src p) u = weighted (src q) v) : weighted (dst p) u = weighted (dst q) v :=
  le_antisymm (ordered_correct hu hv he (List.all_eq_true.mp (List.all_eq_true.mp h p hp) q hq))
    (ordered_correct hv hu he.symm (List.all_eq_true.mp (List.all_eq_true.mp h q hq) p hp))

theorem fst_inj {ps : List Patch} (h : functional ps parameter space = true) :
    InjOn Prod.fst (graph ps) := by
  intro a ha b hb he
  obtain ⟨p, hp, u, hu, hau, hsu⟩ := (mem_graph _ _).mp ha
  obtain ⟨q, hq, v, hv, hbv, hsv⟩ := (mem_graph _ _).mp hb
  exact Prod.ext he (hsu.symm.trans ((functional_eq h hp hq hu hv
    (hau.trans ((congrArg planeVec he).trans hbv.symm))).trans hsv))

theorem snd_inj {ps : List Patch} (h : functional ps space parameter = true) :
    InjOn Prod.snd (graph ps) := by
  intro a ha b hb he
  obtain ⟨p, hp, u, hu, hau, hsu⟩ := (mem_graph _ _).mp ha
  obtain ⟨q, hq, v, hv, hbv, hsv⟩ := (mem_graph _ _).mp hb
  exact Prod.ext (planeVec_injective (hau.symm.trans ((functional_eq h hp hq hu hv
    (hsu.trans (he.trans hsv.symm))).trans hbv))) he

/-- A single region for the uncut planar or spatial projection. -/
def project {d : ℕ} (v : Patch → Fin 3 → Fin d → ℚ) (ps : List Patch) :=
  ps.mapM fun p => (Cell.closed (v p)).poly

private theorem project_spec {d : ℕ} {v : Patch → Fin 3 → Fin d → ℚ} {ps : List Patch}
    {r : Region d} (h : project v ps = some r) (x : Fin d → ℚ) :
    x ∈ Region.points r ↔ ∃ p ∈ ps, ∃ w, normalized w ∧ weighted (v p) w = x := by
  rw [Region.evaluated_union (toPoly := fun p => (Cell.closed (v p)).poly) (fun p _ hp =>
    Cell.poly_correct hp) h x]
  simp [Cell.points, Cell.closed, normalized, weighted, SignTest.holds, and_assoc]

theorem parameter_project {ps : List Patch} {r : Region 2} (h : project parameter ps = some r)
    (x : Plane) : planeVec x ∈ Region.points r ↔ x ∈ Prod.fst '' graph ps := by
  rw [project_spec h]
  constructor
  · rintro ⟨p,hp,w,hw,hx⟩
    exact ⟨(x,weighted (space p) w), (mem_graph _ _).mpr ⟨p,hp,w,hw,hx,rfl⟩, rfl⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨p,hp,w,hw,hx,_⟩ := (mem_graph _ _).mp hz
    exact ⟨p,hp,w,hw,hx⟩

theorem space_project {ps : List Patch} {r : Region 3} (h : project space ps = some r) :
    Region.points r = Prod.snd '' graph ps := by
  ext x
  rw [project_spec h]
  constructor
  · rintro ⟨p,hp,w,hw,hx⟩
    let z := ∑ i, w i • p i
    exact ⟨z, ⟨p,hp,(Cell.hull_weights p _).mpr ⟨w,hw.1,hw.2,rfl⟩⟩, (space_sum _ _).trans hx⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨p,hp,w,hw,_,hx⟩ := (mem_graph _ _).mp hz
    exact ⟨p,hp,w,hw,hx⟩

end PatchGraph
end Submission.Lib.KirbyMovieChecks
