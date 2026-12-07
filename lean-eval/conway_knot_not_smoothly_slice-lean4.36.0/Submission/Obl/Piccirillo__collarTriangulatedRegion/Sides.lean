import Submission.Obl.Piccirillo__collarTriangulatedRegion.Roof

namespace Submission.Obl.Piccirillo__collarTriangulatedRegion

open Set Metric Filter LeanEval.KnotTheory Geometry
open scoped Topology

def PlaneGerm (S : Set R3) (x : R3) : Prop :=
  ∃ e : R3 ≃ₜ Coordinates, AffineCharts e ∧ e x = 0 ∧
    ∀ᶠ y in 𝓝 0, e.symm y ∈ S ↔ y.2 = 0

/-- The two open half-balls are connected, and each misses the frontier. Regular
closedness and the frontier condition put them on opposite sides of the region. -/
private theorem classify_sides {A : Set Coordinates} (hA : closure (interior A) = A)
    (h₀ : 0 ∈ frontier A) {r : ℝ} (hr : 0 < r)
    (hp : ∀ y ∈ ball 0 r, y ∈ frontier A ↔ y.2 = 0) :
    (∀ y ∈ ball 0 r, y ∈ A ↔ 0 ≤ y.2) ∨ (∀ y ∈ ball 0 r, y ∈ A ↔ y.2 ≤ 0) := by
  have hc : IsClosed A := hA ▸ isClosed_closure
  let B : Set Coordinates := ball 0 r
  let P := B ∩ {y : Coordinates | 0 < y.2}
  let N := B ∩ {y : Coordinates | y.2 < 0}
  have side {S : Set Coordinates} (hconv : Convex ℝ S) (hdis : ∀ x ∈ S, x ∉ frontier A) :
      S ⊆ A ∨ S ⊆ Aᶜ := by
    have hsub : S ⊆ interior A ∪ Aᶜ := by
      intro y hy
      by_cases ha : y ∈ A
      · left
        by_contra hn
        exact hdis y hy ⟨subset_closure ha,hn⟩
      · exact Or.inr ha
    exact (hconv.isPreconnected.subset_or_subset isOpen_interior hc.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) hsub).imp_left (·.trans interior_subset)
  have p := side (S := P) ((convex_ball ..).inter
    (convex_halfSpace_gt (LinearMap.snd ℝ Plane ℝ).isLinear 0))
    (fun x hx h => (ne_of_gt hx.2) ((hp _ hx.1).mp h))
  have n := side (S := N) ((convex_ball ..).inter
    (convex_halfSpace_lt (LinearMap.snd ℝ Plane ℝ).isLinear 0))
    (fun x hx h => (ne_of_lt hx.2) ((hp _ hx.1).mp h))
  have hplane {y : Coordinates} (hy : y ∈ B) (hz : y.2 = 0) : y ∈ A :=
    hc.frontier_subset ((hp _ hy).mpr hz)
  rcases p with pin | pout <;> rcases n with nin | nout
  · exfalso
    apply h₀.2
    apply mem_interior_iff_mem_nhds.mpr
    apply mem_of_superset (ball_mem_nhds (0 : Coordinates) hr)
    intro y hy
    rcases lt_trichotomy y.2 0 with h | h | h
    · exact nin ⟨hy,h⟩
    · exact hplane hy h
    · exact pin ⟨hy,h⟩
  · left
    intro y hy
    rcases lt_trichotomy y.2 0 with h | h | h
    · exact iff_of_false (nout ⟨hy,h⟩) (not_le.mpr h)
    · exact iff_of_true (hplane hy h) h.ge
    · exact iff_of_true (pin ⟨hy,h⟩) h.le
  · right
    intro y hy
    rcases lt_trichotomy y.2 0 with h | h | h
    · exact iff_of_true (nin ⟨hy,h⟩) h.le
    · exact iff_of_true (hplane hy h) h.le
    · exact iff_of_false (pout ⟨hy,h⟩) (not_le.mpr h)
  · exfalso
    obtain ⟨y,hy,hi⟩ := mem_closure_iff.mp (hA.symm ▸ hc.frontier_subset h₀)
      B isOpen_ball (mem_ball_self hr)
    rcases lt_trichotomy y.2 0 with h | h | h
    · exact nout ⟨hy,h⟩ (interior_subset hi)
    · exact ((hp _ hy).mpr h).2 hi
    · exact pout ⟨hy,h⟩ (interior_subset hi)

private theorem box_subset_ball {r : ℝ} (hr : 0 < r) :
    patchBox (r/3) ⊆ ball (0 : Coordinates) r := by
  rintro ⟨⟨u,v⟩,z⟩ ⟨hu,hv,hz,hz'⟩
  simp only [mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_lt_iff, abs_lt]
  simp only [abs_lt] at hu hv
  exact ⟨⟨by constructor <;> linarith [hu.1,hu.2],
    by constructor <;> linarith [hv.1,hv.2]⟩, by constructor <;> linarith⟩

theorem patch_of_planeGerm {E : Set R3} (hr : closure (interior E) = E) {p : R3}
    (hp : p ∈ frontier E) (hg : PlaneGerm (frontier E) p) :
    ∃ P : Patch E, 0 < P.height p := by
  obtain ⟨e, he, hep, h⟩ := hg
  obtain ⟨r, hr', hb⟩ := Metric.mem_nhds_iff.mp h
  let A := e '' E
  have hrA : closure (interior A) = A := by
    rw [show A = e '' E from rfl, ← e.image_interior, ← e.image_closure, hr]
  have hmem (y) : y ∈ A ↔ e.symm y ∈ E := by simp [A,e.image_eq_preimage_symm]
  have hfr (y) : y ∈ frontier A ↔ e.symm y ∈ frontier E := by
    rw [show A = e '' E from rfl, ← e.image_frontier, e.image_eq_preimage_symm]
    rfl
  have h₀ : (0 : Coordinates) ∈ frontier A := by
    rw [← hep, hfr, e.symm_apply_apply]
    exact hp
  have hB (y : Coordinates) (hy : y ∈ ball 0 r) : y ∈ frontier A ↔ y.2 = 0 :=
    (hfr y).trans (hb hy)
  have ha : 0 < r/3 := by positivity
  rcases classify_sides hrA h₀ hr' hB with pos | neg
  · let P : Patch E := ⟨e, he, r/3, ha,
      fun y hy => (hmem y).symm.trans (pos y (box_subset_ball hr' hy)),
      fun y hy => hb (box_subset_ball hr' hy)⟩
    refine ⟨P, ?_⟩
    change 0 < tent (r/3) (e p).1 (e p).2
    simp [hep, tent, ha]
  · let op := Homeomorph.neg Coordinates
    have hf : AffineCharts op := by
      have hneg := Formulas.affine (LinearEquiv.neg ℝ (M := Coordinates)).toLinearMap.toAffineMap
      exact ⟨hneg, hneg⟩
    have inball (y : Coordinates) (hy : y ∈ patchBox (r/3)) : -y ∈ ball 0 r := by
      simpa only [mem_ball, dist_zero_right, norm_neg] using box_subset_ball hr' hy
    let P : Patch E := ⟨e.trans op, he.trans hf, r/3, ha, ?_, ?_⟩
    · refine ⟨P, ?_⟩
      change 0 < tent (r/3) (-(e p)).1 (-(e p)).2
      simp [hep, tent, ha]
    · intro y hy
      change e.symm (-y) ∈ E ↔ 0 ≤ y.2
      simpa using (hmem (-y)).symm.trans (neg _ (inball y hy))
    · intro y hy
      change e.symm (-y) ∈ frontier E ↔ y.2 = 0
      simpa using hb (inball y hy)

end Submission.Obl.Piccirillo__collarTriangulatedRegion
