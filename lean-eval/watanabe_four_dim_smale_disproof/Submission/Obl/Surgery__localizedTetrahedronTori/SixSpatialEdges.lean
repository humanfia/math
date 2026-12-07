import Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalNormals

/-! One system of four charts and six smooth chord homotopies on the
complete products of the drilled page bodies. The endpoint of each
homotopy uses the physical meridians of its tail and head. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori
namespace SixSpatialEdges

open Submission.Lib.TetrahedronIntegral LinkedSpines PageRadial PageHeights PageLimits CoreSpheres
open PageRetraction DrilledPages PhysicalNormals NormedSpace Filter Metric
open scoped ContDiff Topology

noncomputable section

private def first (t : ℝ) := endClock (2*t)
private def second (t : ℝ) := endClock (2*t-1)
private theorem smooth_first : ContDiff ℝ ∞ first := smooth_endClock.comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ ↦ 2*t))
private theorem smooth_second : ContDiff ℝ ∞ second := smooth_endClock.comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ ↦ 2*t-1))
private theorem second_mem (t : ℝ) : second t ∈ Set.Icc 0 1 := ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
private theorem first_of_second {t : ℝ} (ht : second t ≠ 0) : first t = 1 := by
  apply endClock_one
  by_contra! h
  exact ht (endClock_zero (by linarith))

private def joinPaths (P : ℝ → E → E) (g R : E → E) (u : ℝ → E → E) (t : ℝ) (x : E) : E :=
  P (first t) (g x) + (R (u (second t) x)-R (u 0 x))

def move (i : Fin 4) (j : Fin 3) (n : ℕ) : ℝ → E → E :=
  joinPaths (PagePaths.path i (centers i) j n) (rechart i) (round i j) (unitAt i j)

private theorem move_early (i : Fin 4) (j : Fin 3) (n : ℕ) {t : ℝ} (ht : second t = 0) (x : E) :
    move i j n t x = PagePaths.path i (centers i) j n (first t) (rechart i x) := by simp [move,joinPaths,ht]

private theorem move_late (i : Fin 4) (j : Fin 3) (n : ℕ) {t : ℝ} (ht : second t ≠ 0) (x : E) :
    move i j n t x = round i j (unitAt i j (second t) x) := by
  rw [move,joinPaths,first_of_second ht,PagePaths.path_finish,← unitAt_zero]
  abel

theorem move_start (i : Fin 4) (j : Fin 3) (n : ℕ) (x : E) : move i j n 0 x = (place i n).chart x := by
  rw [move_early _ _ _ (endClock_zero (by norm_num) : second 0 = 0)]
  rw [show first 0 = 0 from endClock_zero (by norm_num),PagePaths.path_start,place_apply]

theorem move_finish (i : Fin 4) (j : Fin 3) (n : ℕ) (x : E) :
    move i j n 1 x = round i j (NormedSpace.normalize (original i j x)) := by
  have ht : second 1 = 1 := endClock_one (by norm_num)
  rw [move_late i j n (ht.trans_ne one_ne_zero),ht,unitAt_one]

private theorem comp_pair {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} (f : ℝ → E → E) (a : X → ℝ) (g : X → E)
    (hf : ContDiffAt ℝ ∞ f.uncurry (a x,g x)) (ha : ContDiffAt ℝ ∞ a x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun w ↦ f (a w) (g w)) x := by
  have H := hf.comp (f := fun w : X ↦ (a w,g w)) (g := f.uncurry) x (ha.prodMk hg)
  exact H

private theorem smooth_join (P : ℝ → E → E) (g R : E → E) (u : ℝ → E → E) {z : ℝ × E}
    (hp : ContDiffAt ℝ ∞ P.uncurry (first z.1,g z.2)) (hg : ContDiff ℝ ∞ g) (hR : ContDiff ℝ ∞ R)
    (hU : ContDiffAt ℝ ∞ u.uncurry (second z.1,z.2)) (h₀ : ContDiffAt ℝ ∞ u.uncurry (0,z.2)) :
    ContDiffAt ℝ ∞ (joinPaths P g R u).uncurry z := by
  have hP := comp_pair (x := z) P (fun w ↦ first w.1) (fun w ↦ g w.2) hp
    (smooth_first.contDiffAt.comp z contDiffAt_fst) (hg.contDiffAt.comp z contDiffAt_snd)
  have hb := comp_pair (x := z) u (fun w ↦ second w.1) Prod.snd hU
    (smooth_second.contDiffAt.comp z contDiffAt_fst) contDiffAt_snd
  have hc := comp_pair (x := z) u (fun _ ↦ 0) Prod.snd h₀ contDiffAt_const contDiffAt_snd
  exact hP.add ((hR.contDiffAt.comp z hb).sub (hR.contDiffAt.comp z hc))

theorem smooth_move {i : Fin 4} {j : Fin 3} (n : ℕ) {z : ℝ × E}
    (hh : normal (leaf i j).1 (physical i j) z.2 ≠ 0) : ContDiffAt ℝ ∞ (move i j n).uncurry z := by
  unfold move
  apply smooth_join
  · exact PagePaths.path_smooth (i := i) (j := j) (c := centers i) n (z := (first z.1,rechart i z.2))
      (avoid (i := i) (j := j) hh)
  · exact smooth_rechart i
  · exact round_smooth i j
  · exact smooth_unitAt (z := (second z.1,z.2)) (second_mem z.1) hh
  · exact smooth_unitAt (z := (0,z.2)) (by norm_num : (0:ℝ) ∈ Set.Icc 0 1) hh

theorem eventually_move_apart {i i' : Fin 4} {j j' : Fin 3} (hopp : leaf i' j' = other (leaf i j))
    {K L : Set E} (hK : IsCompact K) (hL : IsCompact L)
    (hk : ∀ x ∈ K, normal (leaf i j).1 (physical i j) x ≠ 0)
    (hl : ∀ y ∈ L, normal (leaf i' j').1 (physical i' j') y ≠ 0) :
    ∀ᶠ n in atTop, ∀ t : ℝ, ∀ x ∈ K, ∀ y ∈ L, move i j n t x ≠ move i' j' n t y := by
  have H := PagePaths.eventually_apart hopp (centers i) (centers i') (center_height i) (center_height i')
    (hK.image (smooth_rechart i).continuous) (hL.image (smooth_rechart i').continuous)
    (fun _ ⟨x,hx,e⟩ ↦ e ▸ avoid (hk x hx)) (fun _ ⟨y,hy,e⟩ ↦ e ▸ avoid (hl y hy))
  filter_upwards [H] with n hn
  intro t x hx y hy
  by_cases ht : second t = 0
  · rw [move_early i j n ht,move_early i' j' n ht]
    exact hn (first t) _ ⟨_,hx,rfl⟩ _ ⟨_,hy,rfl⟩
  · rw [move_late i j n ht,move_late i' j' n ht]
    have hx' := round_block (unitAt_shell (second_mem t) (hk x hx))
    have hy' := round_block (unitAt_shell (second_mem t) (hl y hy))
    have hd : Disjoint (block (leaf i j) false) (block (leaf i' j') false) := hopp.symm ▸ opposite_blocks_disjoint _
    exact fun he ↦ Set.disjoint_left.mp hd (he ▸ hx') hy'

/-- Incidence index of a specified leaf in its own vertex page. -/
def site (l : Leaf) : Fin 3 := (leaf_of_owner (owner l) l rfl).choose
theorem leaf_site (l : Leaf) : leaf (owner l) (site l) = l := (leaf_of_owner (owner l) l rfl).choose_spec

def body (i : Fin 4) (R : Fin 4 → ℝ) (r : Fin 4 → Fin 3 → ℝ) := piece i (R i) (r i) (fun _ ↦ false)

theorem body_clear {i : Fin 4} {R : Fin 4 → ℝ} {r : Fin 4 → Fin 3 → ℝ}
    (hr : ∀ v k, 0 < r v k) {x : E} (hx : x ∈ body i R r) (j : Fin 3) :
    normal (leaf i j).1 (physical i j) x ≠ 0 := norm_pos_iff.mp ((hr i j).trans_le (hx.2.2 j rfl))

/-- The chord evolves from the actual physical chord in the four charts
to the round linked chord evaluated on two ordinary physical meridians. -/
def chord (e : Fin 6) (n : ℕ) (z : ℝ × E × E) : E :=
  move (owner (false,e)) (site (false,e)) n z.1 z.2.2 - move (owner (true,e)) (site (true,e)) n z.1 z.2.1

def coreChord (e : Fin 6) (x y : E) : E :=
  let u (l : Leaf) (p : E) := round (owner l) (site l) (NormedSpace.normalize (original (owner l) (site l) p))
  u (false,e) y - u (true,e) x

theorem chord_start (e : Fin 6) (n : ℕ) (x y : E) : chord e n (0,x,y) =
    (place (owner (false,e)) n).chart y - (place (owner (true,e)) n).chart x := by simp [chord,move_start]

theorem chord_finish (e : Fin 6) (n : ℕ) (x y : E) : chord e n (1,x,y) = coreChord e x y := by simp [chord,coreChord,move_finish]

theorem smooth_chord_of_clear (e : Fin 6) (n : ℕ) {z : ℝ × E × E}
    (hx : normal true (physical (owner (true,e)) (site (true,e))) z.2.1 ≠ 0)
    (hy : normal false (physical (owner (false,e)) (site (false,e))) z.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ (chord e n) z := by
  have H := comp_pair (x := z) (move (owner (false,e)) (site (false,e)) n) Prod.fst (fun w : ℝ × E × E ↦ w.2.2)
    (smooth_move n (by simpa only [leaf_site] using hy)) contDiffAt_fst (contDiffAt_snd.comp z contDiffAt_snd)
  have T := comp_pair (x := z) (move (owner (true,e)) (site (true,e)) n) Prod.fst (fun w : ℝ × E × E ↦ w.2.1)
    (smooth_move n (by simpa only [leaf_site] using hx)) contDiffAt_fst (contDiffAt_fst.comp z contDiffAt_snd)
  exact H.sub T

theorem smooth_chord (e : Fin 6) (n : ℕ) {z : ℝ × E × E} {R : Fin 4 → ℝ} {r : Fin 4 → Fin 3 → ℝ}
    (hr : ∀ i j, 0 < r i j) (hx : z.2.1 ∈ body (owner (true,e)) R r) (hy : z.2.2 ∈ body (owner (false,e)) R r) :
    ContDiffAt ℝ ∞ (chord e n) z := smooth_chord_of_clear e n
  (by simpa only [leaf_site] using body_clear hr hx (site (true,e)))
  (by simpa only [leaf_site] using body_clear hr hy (site (false,e)))

/-- Fill both other holes, retaining just the meridian of this incidence. -/
def enlarged (l : Leaf) (R : Fin 4 → ℝ) (r : Fin 4 → Fin 3 → ℝ) :=
  piece (owner l) (R (owner l)) (r (owner l)) (fun m ↦ decide (m ≠ l))

theorem body_subset_enlarged (l : Leaf) (R : Fin 4 → ℝ) (r : Fin 4 → Fin 3 → ℝ) :
    body (owner l) R r ⊆ enlarged l R r := fun _ h ↦ ⟨h.1,h.2.1,fun j _ ↦ h.2.2 j rfl⟩

theorem enlarged_clear {l : Leaf} {R : Fin 4 → ℝ} {r : Fin 4 → Fin 3 → ℝ}
    (hr : ∀ i j, 0 < r i j) {x : E} (hx : x ∈ enlarged l R r) :
    normal l.1 (physical (owner l) (site l)) x ≠ 0 := by
  have h := hx.2.2 (site l) (by simp [leaf_site])
  rw [leaf_site] at h
  exact norm_pos_iff.mp ((hr _ _).trans_le h)

theorem six_enlarged (R : Fin 4 → ℝ) (r : Fin 4 → Fin 3 → ℝ) (hr : ∀ i j, 0 < r i j) :
    ∀ᶠ n : ℕ in atTop, ∀ e : Fin 6, ∀ t : ℝ, ∀ x ∈ enlarged (true,e) R r,
      ∀ y ∈ enlarged (false,e) R r, chord e n (t,x,y) ≠ 0 := by
  apply Filter.eventually_all.mpr
  intro e
  have h : leaf (owner (false,e)) (site (false,e)) = other (leaf (owner (true,e)) (site (true,e))) := by
    rw [leaf_site,leaf_site]; rfl
  have hn := eventually_move_apart h
    (show IsCompact (enlarged (true,e) R r) from compact_piece ..)
    (show IsCompact (enlarged (false,e) R r) from compact_piece ..)
    (fun _ hx ↦ by simpa only [leaf_site] using enlarged_clear hr hx)
    (fun _ hy ↦ by simpa only [leaf_site] using enlarged_clear hr hy)
  exact hn.mono fun n H t x hx y hy ↦ sub_ne_zero.mpr (H t x hx y hy).symm

theorem six_edges (R : Fin 4 → ℝ) (r : Fin 4 → Fin 3 → ℝ) (hr : ∀ i j, 0 < r i j) :
    ∀ᶠ n : ℕ in atTop, ∀ e : Fin 6, ∀ t : ℝ, ∀ x ∈ body (owner (true,e)) R r,
      ∀ y ∈ body (owner (false,e)) R r, chord e n (t,x,y) ≠ 0 :=
  (six_enlarged R r hr).mono fun _ hn e t x hx y hy ↦
    hn e t x (body_subset_enlarged _ _ _ hx) y (body_subset_enlarged _ _ _ hy)

end
end SixSpatialEdges
end Submission.Obl.Surgery__localizedTetrahedronTori
