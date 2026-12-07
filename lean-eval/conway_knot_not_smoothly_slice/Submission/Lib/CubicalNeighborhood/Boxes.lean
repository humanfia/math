-- Adapted from: here:o042
import Submission.Lib.PolyhedralPairs

namespace Submission.Lib.CubicalNeighborhood

open Set Metric Filter
open scoped Topology

abbrev Coordinates := Fin 3 → ℝ

/-- A union of cubes in the sup norm on coordinates. -/
def boxes (C : Finset Coordinates) (r : ℝ) : Set Coordinates :=
  ⋃ c ∈ C, closedBall c r

/-- Choose the common radius after the centers. No upper face then lies in
the same coordinate plane as a lower face. -/
theorem choose_boxes {S U : Set Coordinates} (hS : IsCompact S) (hU : IsOpen U) (hSU : S ⊆ U) :
    ∃ (C : Finset Coordinates) (r : ℝ), 0 < r ∧
      (∀ a ∈ C, ∀ b ∈ C, ∀ i, a i + r ≠ b i - r) ∧
      S ⊆ interior (boxes C r) ∧ boxes C r ⊆ U := by
  classical
  obtain ⟨δ, hδ, hu⟩ := hS.exists_cthickening_subset_open hU hSU
  obtain ⟨T, hTS, hT, hcov⟩ := hS.finite_cover_balls (half_pos hδ)
  let C := hT.toFinset
  let Z := (C ×ˢ C ×ˢ (Finset.univ : Finset (Fin 3))).image
    (fun p => (p.2.1 p.2.2 - p.1 p.2.2) / 2)
  obtain ⟨r, hr, hrZ⟩ := (Ioo_infinite (half_lt_self hδ)).exists_notMem_finset Z
  refine ⟨C, r, (half_pos hδ).trans hr.1, ?_, ?_, ?_⟩
  · intro a ha b hb i he
    apply hrZ
    exact Finset.mem_image.mpr ⟨(a, b, i), by simp [ha, hb], by dsimp; linarith⟩
  · intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (hcov hx)
    have hsub : closedBall a r ⊆ boxes C r := fun _ hy =>
      mem_iUnion₂.mpr ⟨a, hT.mem_toFinset.mpr ha, hy⟩
    apply interior_mono hsub
    exact interior_maximal ball_subset_closedBall isOpen_ball (ball_subset_ball hr.1.le hxa)
  · refine iUnion₂_subset fun c hc => ?_
    exact (closedBall_subset_closedBall hr.2.le).trans
      ((closedBall_subset_cthickening (hTS (hT.mem_toFinset.mp hc)) δ).trans hu)

abbrev Wall := Fin 3 × Bool

/-- Outward normal functional of a signed coordinate face. -/
def wall (i : Wall) (x : Coordinates) : ℝ := if i.2 then x i.1 else -x i.1

theorem continuous_wall (i : Wall) : Continuous (wall i) := by
  rcases i with ⟨i, b⟩
  cases b
  · exact (continuous_apply i).neg
  · exact continuous_apply i

theorem mem_cube_iff (c x : Coordinates) (r : ℝ) :
    x ∈ closedBall c r ↔ ∀ i : Wall, wall i x ≤ wall i c + r := by
  rw [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonempty]
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  constructor
  · intro h ⟨i, s⟩
    have := h i
    cases s <;> simp [wall] <;> linarith
  · intro h i
    have h₁ := h (i, true)
    have h₂ := h (i, false)
    simp only [wall, Bool.false_eq_true, ↓reduceIte] at h₁ h₂
    constructor <;> linarith

private noncomputable def active (c p : Coordinates) (r : ℝ) : Finset Wall := by
  classical exact Finset.univ.filter fun i => wall i p = wall i c + r

private theorem active_iff {c p : Coordinates} {r : ℝ} {i : Wall} :
    i ∈ active c p r ↔ wall i p = wall i c + r := by
  classical simp [active]

/-- Inactive inequalities of a cube containing p are strict throughout some
neighborhood of p. Only the active faces constrain its germ. -/
private theorem cube_germ {c p : Coordinates} {r : ℝ} (hp : p ∈ closedBall c r) :
    ∀ᶠ x in 𝓝 p, x ∈ closedBall c r ↔ ∀ i ∈ active c p r, wall i x ≤ wall i p := by
  have he (i : Wall) : ∀ᶠ x in 𝓝 p, i ∉ active c p r → wall i x ≤ wall i c + r := by
    by_cases h : i ∈ active c p r
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    · have hs := lt_of_le_of_ne ((mem_cube_iff _ _ _).mp hp i) (mt active_iff.mpr h)
      filter_upwards [(continuous_wall i).continuousAt.eventually_lt continuousAt_const hs] with y hy
      exact fun _ => hy.le
  filter_upwards [eventually_all.mpr he] with y hy
  rw [mem_cube_iff]
  exact ⟨fun h i hi => (active_iff.mp hi).symm ▸ h i,
    fun h i => if hi : i ∈ active c p r then active_iff.mp hi ▸ h i hi else hy i hi⟩

/-- A function increasing with slope one on lines parallel to v supplies a
height coordinate for a shear. -/
private theorem height_chart (w : Coordinates → ℝ) (hw : Continuous w) (v : Coordinates)
    (hv : v 0 = 1 ∨ v 0 = -1)
    (htr : ∀ x s, w (x + s • v) = w x + s) :
    ∃ e : Coordinates ≃ₜ Coordinates, ∀ x, e x 0 = w x := by
  let a (x : Coordinates) := w x - v 0 * x 0
  have hv₂ : v 0 * v 0 = 1 := by rcases hv with h | h <;> simp [h]
  have hpar (x : Coordinates) (s : ℝ) : a (x + s • v) = a x := by
    simp only [a, htr, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -s * hv₂
  let e : Coordinates ≃ₜ Coordinates :=
    { toFun := fun x => x + a x • v
      invFun := fun y => y + (-a y) • v
      left_inv := fun x => by dsimp; rw [hpar]; simp
      right_inv := fun y => by dsimp; rw [hpar]; simp
      continuous_toFun := by dsimp [a]; fun_prop
      continuous_invFun := by dsimp [a]; fun_prop }
  have he (x : Coordinates) : e x 0 = v 0 * w x := by
    change x 0 + (w x - v 0 * x 0) * v 0 = _
    linear_combination -(x 0) * hv₂
  rcases hv with h | h
  · exact ⟨e, fun x => by simp [he, h]⟩
  · refine ⟨e.trans (Homeomorph.neg Coordinates), fun x => ?_⟩
    change -(e x 0) = w x
    rw [he, h, neg_one_mul, neg_neg]

/-- The boundary of the union of generic equal cubes is locally flat. Each
incident cube is described by its active walls. Along a common outward
diagonal all active wall heights grow at the same unit speed, including
across concave corners. -/
theorem boxes_chart (C : Finset Coordinates) (r : ℝ)
    (hsep : ∀ a ∈ C, ∀ b ∈ C, ∀ i, a i + r ≠ b i - r)
    {p : Coordinates} (hp : p ∈ frontier (boxes C r)) :
    ∃ e : Coordinates ≃ₜ Coordinates, e p = 0 ∧
      ∀ᶠ x in 𝓝 p, x ∈ boxes C r ↔ e x 0 ≤ 0 := by
  classical
  let I := C.filter fun c => p ∈ closedBall c r
  have hc (c : I) : c.val ∈ C ∧ p ∈ closedBall c.val r := Finset.mem_filter.mp c.2
  have hclosed : IsClosed (boxes C r) :=
    C.finite_toSet.isClosed_biUnion fun _ _ => isClosed_closedBall
  obtain ⟨c₀, hc₀, hp₀⟩ := mem_iUnion₂.mp (hclosed.frontier_subset hp)
  have : Nonempty I := ⟨⟨c₀, Finset.mem_filter.mpr ⟨hc₀, hp₀⟩⟩⟩
  have ha (c : I) : (active c p r).Nonempty := by
    by_contra h
    apply hp.2
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [cube_germ (hc c).2] with x hx
    exact mem_iUnion₂.mpr ⟨c, (hc c).1, hx.mpr (fun i hi => (h ⟨i, hi⟩).elim)⟩
  let v (i : Fin 3) : ℝ := if ∃ a ∈ C, p i = a i + r then 1 else -1
  have hshift (c : I) (i : Wall) (hi : i ∈ active c p r) (y : Coordinates) (s : ℝ) :
      wall i (y + s • v) = wall i y + s := by
    obtain ⟨i, b⟩ := i
    have h := active_iff.mp hi
    cases b
    · change -p i = -c.val i + r at h
      have hn : ¬ ∃ a ∈ C, p i = a i + r := by
        rintro ⟨a, ha', he⟩
        exact hsep a ha' c (hc c).1 i (by linarith)
      simp [wall, v, hn]
      ring
    · change p i = c.val i + r at h
      have hy : ∃ a ∈ C, p i = a i + r := ⟨c, (hc c).1, h⟩
      simp [wall, v, hy]
  let g (c : I) (x : Coordinates) := (active c p r).sup' (ha c) (fun i => wall i x - wall i p)
  let w (x : Coordinates) := Finset.univ.inf' Finset.univ_nonempty (fun c : I => g c x)
  have hcont : Continuous w :=
    Continuous.finset_inf'_apply _ fun c _ => Continuous.finset_sup'_apply _
      fun i _ => (continuous_wall i).sub continuous_const
  have hmove (x : Coordinates) (s : ℝ) : w (x + s • v) = w x + s := by
    dsimp only [w]
    have hi := Finset.apply_inf'_eq_inf'_comp (s := (Finset.univ : Finset I))
      (f := fun c => g c x) Finset.univ_nonempty (fun a : ℝ => a + s)
      (by intro a b; change min a b + s = min (a + s) (b + s); grind)
    refine Eq.trans ?_ hi.symm
    apply Finset.inf'_congr _ rfl
    intro c _
    dsimp only [Function.comp_apply, g]
    rw [Finset.sup'_add]
    apply Finset.sup'_congr _ rfl
    intro i hi
    rw [hshift c i hi]
    ring
  have hgerm : ∀ᶠ x in 𝓝 p, x ∈ boxes C r ↔ w x ≤ 0 := by
    have hoff (c : Coordinates) (hc' : c ∈ C) :
        ∀ᶠ x in 𝓝 p, x ∈ closedBall c r → c ∈ I := by
      by_cases h : p ∈ closedBall c r
      · exact Eventually.of_forall fun _ _ => Finset.mem_filter.mpr ⟨hc', h⟩
      · filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds h] with x hx
        exact fun hx' => (hx hx').elim
    filter_upwards [(C.eventually_all).mpr hoff,
      eventually_all.mpr (fun c : I => cube_germ (hc c).2)] with x hI hx
    simp only [w, g, Finset.inf'_le_iff, Finset.mem_univ, true_and, Finset.sup'_le_iff, sub_nonpos]
    constructor
    · intro h
      obtain ⟨c, hc', hy⟩ := mem_iUnion₂.mp h
      exact ⟨⟨c, hI c hc' hy⟩, (hx _).mp hy⟩
    · rintro ⟨c, hy⟩
      exact mem_iUnion₂.mpr ⟨c, (hc c).1, (hx c).mpr hy⟩
  obtain ⟨e, he⟩ := height_chart w hcont v (by dsimp [v]; split <;> simp) hmove
  have hp₀ : e p 0 = 0 := by simp [he, w, g]
  refine ⟨e.trans (Homeomorph.addLeft (-e p)), by simp, ?_⟩
  filter_upwards [hgerm] with x hx
  simpa [hp₀, he x] using hx

end Submission.Lib.CubicalNeighborhood
