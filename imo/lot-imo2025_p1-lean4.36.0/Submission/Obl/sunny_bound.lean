import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.sunny_bound`

Let `k ≥ 2` and suppose `k` distinct one-dimensional sunny lines cover the lattice points
`(a,b)` with `a > v`, `b > h`, `a + b + d ≤ N + 1`, where `k + v + h + d = N`.
Then `k = 3`.

The proof is the boundary count: after translating by `(−v,−h)` the region is the lattice
triangle `T_k = {(x,y) : x,y ≥ 1, x + y ≤ k + 1}`, whose three sides carry `k` lattice points
each.  A sunny line meets each side-line in at most one point, and cannot meet all three
side segments in three distinct points; hence it either misses a side or passes through a
corner.  Counting the points of each side (exactly `k` of them, exactly `k` lines, at most one
per line and side) shows every line contains an A-point, a B-point and a C-point, two of which
coincide, so every line passes through one of the three corners; each corner lies on at most
one line and each line on at least one corner, giving `k = 3`.
-/

namespace Submission.Obl.sunny_bound

open Module
open scoped Affine

/-- The plane. -/
abbrev E := EuclideanSpace ℝ (Fin 2)

/-- The lattice point `(a, b)`. -/
def pt (a b : ℕ) : E := !₂[(a : ℝ), (b : ℝ)]

/-- The lattice point `(q.1, q.2)`. -/
def ptq (q : ℕ × ℕ) : E := pt q.1 q.2

/-- The first standard basis vector. -/
def e0 : E := !₂[(1 : ℝ), 0]
/-- The second standard basis vector. -/
def e1 : E := !₂[0, (1 : ℝ)]
/-- The direction vector `(1, -1)`. -/
def em : E := !₂[(1 : ℝ), -1]

lemma pt_zero_zero : pt 0 0 = 0 := by
  ext i
  fin_cases i <;> simp [pt]

lemma pt_inj {a b a' b' : ℕ} (h : pt a b = pt a' b') : a = a' ∧ b = b' := by
  constructor
  · have h1 : ((a : ℝ)) = ((a' : ℝ)) := by
      have := congrArg (fun v : E => v 0) h
      simpa [pt] using this
    exact_mod_cast h1
  · have h1 : ((b : ℝ)) = ((b' : ℝ)) := by
      have := congrArg (fun v : E => v 1) h
      simpa [pt] using this
    exact_mod_cast h1

lemma ptq_inj {q q' : ℕ × ℕ} (h : ptq q = ptq q') : q = q' := by
  obtain ⟨h1, h2⟩ := pt_inj h
  exact Prod.ext h1 h2

lemma e0_ne : e0 ≠ 0 := by
  intro h
  have := congrArg (fun v : E => v 0) h
  simp [e0] at this

lemma e1_ne : e1 ≠ 0 := by
  intro h
  have := congrArg (fun v : E => v 1) h
  simp [e1] at this

lemma em_ne : em ≠ 0 := by
  intro h
  have := congrArg (fun v : E => v 0) h
  simp [em] at this

lemma zero_mem_xAxis : (0 : E) ∈ Imo2025P1.xAxis := by
  show (0 : E).ofLp 1 = 0
  simp

lemma zero_mem_yAxis : (0 : E) ∈ Imo2025P1.yAxis := by
  show (0 : E).ofLp 0 = 0
  simp

lemma zero_mem_linexy0 : (0 : E) ∈ Imo2025P1.linexy0 := by
  show (0 : E).ofLp 0 + (0 : E).ofLp 1 = 0
  simp

/-- The direction of the `x`-axis is spanned by `e0`. -/
lemma xAxis_direction_eq : Imo2025P1.xAxis.direction = Submodule.span ℝ {e0} := by
  apply le_antisymm
  · intro v hv
    rw [AffineSubspace.mem_direction_iff_eq_vsub (v := v) ⟨0, zero_mem_xAxis⟩] at hv
    obtain ⟨p, hp, q, hq, rfl⟩ := hv
    have hp' : p 1 = 0 := hp
    have hq' : q 1 = 0 := hq
    rw [Submodule.mem_span_singleton]
    refine ⟨(p - q) 0, ?_⟩
    ext i
    fin_cases i <;> simp [e0, hp', hq']
  · rw [Submodule.span_le]
    intro v hv
    simp only [Set.mem_singleton_iff] at hv
    subst hv
    have h : (e0 : E) = e0 - 0 := (sub_zero _).symm
    rw [h]
    refine AffineSubspace.vsub_mem_direction ?_ zero_mem_xAxis
    show (e0 : E).ofLp 1 = 0
    simp [e0]

/-- The direction of the `y`-axis is spanned by `e1`. -/
lemma yAxis_direction_eq : Imo2025P1.yAxis.direction = Submodule.span ℝ {e1} := by
  apply le_antisymm
  · intro v hv
    rw [AffineSubspace.mem_direction_iff_eq_vsub (v := v) ⟨0, zero_mem_yAxis⟩] at hv
    obtain ⟨p, hp, q, hq, rfl⟩ := hv
    have hp' : p 0 = 0 := hp
    have hq' : q 0 = 0 := hq
    rw [Submodule.mem_span_singleton]
    refine ⟨(p - q) 1, ?_⟩
    ext i
    fin_cases i <;> simp [e1, hp', hq']
  · rw [Submodule.span_le]
    intro v hv
    simp only [Set.mem_singleton_iff] at hv
    subst hv
    have h : (e1 : E) = e1 - 0 := (sub_zero _).symm
    rw [h]
    refine AffineSubspace.vsub_mem_direction ?_ zero_mem_yAxis
    show (e1 : E).ofLp 0 = 0
    simp [e1]

/-- The direction of `x + y = 0` is spanned by `em = (1,-1)`. -/
lemma linexy0_direction_eq : Imo2025P1.linexy0.direction = Submodule.span ℝ {em} := by
  apply le_antisymm
  · intro v hv
    rw [AffineSubspace.mem_direction_iff_eq_vsub (v := v) ⟨0, zero_mem_linexy0⟩] at hv
    obtain ⟨p, hp, q, hq, rfl⟩ := hv
    have hp' : p 0 + p 1 = 0 := hp
    have hq' : q 0 + q 1 = 0 := hq
    rw [Submodule.mem_span_singleton]
    refine ⟨(p - q) 0, ?_⟩
    ext i
    fin_cases i <;> simp [em] <;> linarith
  · rw [Submodule.span_le]
    intro v hv
    simp only [Set.mem_singleton_iff] at hv
    subst hv
    have h : (em : E) = em - 0 := (sub_zero _).symm
    rw [h]
    refine AffineSubspace.vsub_mem_direction ?_ zero_mem_linexy0
    show (em : E).ofLp 0 + (em : E).ofLp 1 = 0
    simp [em]

lemma xAxis_ne_bot : Imo2025P1.xAxis ≠ ⊥ := by
  intro h
  have h0 : (0 : E) ∈ Imo2025P1.xAxis := zero_mem_xAxis
  rw [h] at h0
  exact h0

lemma yAxis_ne_bot : Imo2025P1.yAxis ≠ ⊥ := by
  intro h
  have h0 : (0 : E) ∈ Imo2025P1.yAxis := zero_mem_yAxis
  rw [h] at h0
  exact h0

lemma linexy0_ne_bot : Imo2025P1.linexy0 ≠ ⊥ := by
  intro h
  have h0 : (0 : E) ∈ Imo2025P1.linexy0 := zero_mem_linexy0
  rw [h] at h0
  exact h0

/-- A one-dimensional direction containing a nonzero vector is spanned by it. -/
lemma dir_eq_span_of_finrank_one {l : AffineSubspace ℝ E}
    (hdim : Module.finrank ℝ l.direction = 1) {d : E} (hd : d ∈ l.direction) (hne : d ≠ 0) :
    l.direction = Submodule.span ℝ {d} := by
  have h1 : Submodule.span ℝ {d} ≤ l.direction := by
    rw [Submodule.span_le]
    simpa using hd
  have h2 : Module.finrank ℝ (Submodule.span ℝ {d}) = 1 := finrank_span_singleton hne
  exact (Submodule.eq_of_le_of_finrank_eq h1 (by rw [hdim, h2])).symm

lemma ne_bot_of_finrank_one {l : AffineSubspace ℝ E}
    (hdim : Module.finrank ℝ l.direction = 1) : l ≠ ⊥ := by
  intro hl
  rw [hl, AffineSubspace.direction_bot, finrank_bot] at hdim
  exact zero_ne_one hdim

/-- Affine subspaces with the same direction are parallel. -/
lemma parallel_of_direction_eq {l m : AffineSubspace ℝ E} (hl : l ≠ ⊥) (hm : m ≠ ⊥)
    (h : l.direction = m.direction) : l ∥ m := by
  rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot]
  exact ⟨h, ⟨fun h' => absurd h' hl, fun h' => absurd h' hm⟩⟩

/-- Two nonzero vectors spanning parallel directions have equal spans. -/
lemma span_eq_span_of_mem {u d : E} (hune : u ≠ 0) (hd : d ∈ Submodule.span ℝ {u})
    (hdne : d ≠ 0) : Submodule.span ℝ {d} = Submodule.span ℝ {u} := by
  have h1 : Submodule.span ℝ {d} ≤ Submodule.span ℝ {u} := by
    rw [Submodule.span_le]
    simpa using hd
  have h2 : Module.finrank ℝ (Submodule.span ℝ {d}) = 1 := finrank_span_singleton hdne
  have h3 : Module.finrank ℝ (Submodule.span ℝ {u}) = 1 := finrank_span_singleton hune
  exact Submodule.eq_of_le_of_finrank_eq h1 (by rw [h2, h3])

/-- A line whose direction is contained in the span of `u`, containing a nonzero vector of that
span, is parallel to any affine subspace with direction `span u`. -/
lemma parallel_of_dir_le {l m : AffineSubspace ℝ E}
    (hdim : Module.finrank ℝ l.direction = 1) (hl : l ≠ ⊥) (hm : m ≠ ⊥) {u d : E}
    (hune : u ≠ 0) (hm_dir : m.direction = Submodule.span ℝ {u}) (hd : d ∈ l.direction)
    (hdne : d ≠ 0) (hu : d ∈ Submodule.span ℝ {u}) : l ∥ m := by
  have h1 : l.direction = Submodule.span ℝ {d} := dir_eq_span_of_finrank_one hdim hd hdne
  have h2 : Submodule.span ℝ {d} = Submodule.span ℝ {u} := span_eq_span_of_mem hune hu hdne
  have hdir : l.direction = m.direction := by rw [h1, h2, ← hm_dir]
  exact parallel_of_direction_eq hl hm hdir

/-- A sunny line cannot contain two distinct points with the same first coordinate. -/
lemma not_two_vertical {l : AffineSubspace ℝ E}
    (hdim : Module.finrank ℝ l.direction = 1) (hsun : Imo2025P1.Sunny l)
    {p q : E} (hp : p ∈ l) (hq : q ∈ l) (hne : p ≠ q) (h : p 0 = q 0) : False := by
  have hdmem : p - q ∈ l.direction := by
    simpa using AffineSubspace.vsub_mem_direction hp hq
  have hdne : p - q ≠ 0 := by simpa [sub_eq_zero] using hne
  have hu : p - q ∈ Submodule.span ℝ {e1} := by
    rw [Submodule.mem_span_singleton]
    refine ⟨(p - q) 1, ?_⟩
    ext i
    fin_cases i <;> simp [e1, h]
  exact hsun.2.1
    (parallel_of_dir_le hdim (ne_bot_of_finrank_one hdim) yAxis_ne_bot e1_ne
      yAxis_direction_eq hdmem hdne hu)

/-- A sunny line cannot contain two distinct points with the same second coordinate. -/
lemma not_two_horizontal {l : AffineSubspace ℝ E}
    (hdim : Module.finrank ℝ l.direction = 1) (hsun : Imo2025P1.Sunny l)
    {p q : E} (hp : p ∈ l) (hq : q ∈ l) (hne : p ≠ q) (h : p 1 = q 1) : False := by
  have hdmem : p - q ∈ l.direction := by
    simpa using AffineSubspace.vsub_mem_direction hp hq
  have hdne : p - q ≠ 0 := by simpa [sub_eq_zero] using hne
  have hu : p - q ∈ Submodule.span ℝ {e0} := by
    rw [Submodule.mem_span_singleton]
    refine ⟨(p - q) 0, ?_⟩
    ext i
    fin_cases i <;> simp [e0, h]
  exact hsun.1
    (parallel_of_dir_le hdim (ne_bot_of_finrank_one hdim) xAxis_ne_bot e0_ne
      xAxis_direction_eq hdmem hdne hu)

/-- A sunny line cannot contain two distinct points with equal coordinate sums. -/
lemma not_two_diagonal {l : AffineSubspace ℝ E}
    (hdim : Module.finrank ℝ l.direction = 1) (hsun : Imo2025P1.Sunny l)
    {p q : E} (hp : p ∈ l) (hq : q ∈ l) (hne : p ≠ q) (h : p 0 + p 1 = q 0 + q 1) : False := by
  have hdmem : p - q ∈ l.direction := by
    simpa using AffineSubspace.vsub_mem_direction hp hq
  have hdne : p - q ≠ 0 := by simpa [sub_eq_zero] using hne
  have hu : p - q ∈ Submodule.span ℝ {em} := by
    rw [Submodule.mem_span_singleton]
    refine ⟨(p - q) 0, ?_⟩
    ext i
    fin_cases i <;> simp [em] <;> linarith
  exact hsun.2.2
    (parallel_of_dir_le hdim (ne_bot_of_finrank_one hdim) linexy0_ne_bot em_ne
      linexy0_direction_eq hdmem hdne hu)

/-- **Core geometric lemma.**  A sunny line cannot pass through three distinct points lying
respectively on the three side-lines `x = c1`, `y = c2`, `x + y = c3` of the lattice triangle
`{x ≥ c1, y ≥ c2, x + y ≤ c3}`. -/
lemma no_three_on_sides {l : AffineSubspace ℝ E}
    (hdim : Module.finrank ℝ l.direction = 1) (hsun : Imo2025P1.Sunny l)
    {c1 c2 c3 : ℝ} {p1 p2 p3 : E} (hp1 : p1 ∈ l) (hp2 : p2 ∈ l) (hp3 : p3 ∈ l)
    (hA : p1 0 = c1) (hB : p2 1 = c2) (hC : p3 0 + p3 1 = c3)
    (hT1 : c1 ≤ p1 0 ∧ c2 ≤ p1 1 ∧ p1 0 + p1 1 ≤ c3)
    (hT2 : c1 ≤ p2 0 ∧ c2 ≤ p2 1 ∧ p2 0 + p2 1 ≤ c3)
    (hT3 : c1 ≤ p3 0 ∧ c2 ≤ p3 1 ∧ p3 0 + p3 1 ≤ c3)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3) : False := by
  have hdmem : p2 - p1 ∈ l.direction := by
    simpa using AffineSubspace.vsub_mem_direction hp2 hp1
  have hdne : p2 - p1 ≠ 0 := by simpa [sub_eq_zero] using h12.symm
  have hdir : l.direction = Submodule.span ℝ {p2 - p1} :=
    dir_eq_span_of_finrank_one hdim hdmem hdne
  have h3mem : p3 - p1 ∈ Submodule.span ℝ {p2 - p1} := by
    rw [← hdir]
    simpa using AffineSubspace.vsub_mem_direction hp3 hp1
  obtain ⟨lam, hlam⟩ := Submodule.mem_span_singleton.mp h3mem
  have hx : lam * (p2 0 - p1 0) = p3 0 - p1 0 := by
    have h := congrArg (fun v : E => v 0) hlam
    simpa using h
  have hy : lam * (p2 1 - p1 1) = p3 1 - p1 1 := by
    have h := congrArg (fun v : E => v 1) hlam
    simpa using h
  have hdx : 0 < p2 0 - p1 0 := by
    have hle : p1 0 ≤ p2 0 := by linarith [hT2.1, hA]
    have hne : p1 0 ≠ p2 0 := by
      intro h
      exact not_two_vertical hdim hsun hp1 hp2 h12 h
    have hlt : p1 0 < p2 0 := lt_of_le_of_ne hle hne
    linarith
  have hdy : p2 1 - p1 1 < 0 := by
    have hle : p2 1 ≤ p1 1 := by linarith [hT1.2.1, hB]
    have hne : p2 1 ≠ p1 1 := by
      intro h
      exact not_two_horizontal hdim hsun hp1 hp2 h12 h.symm
    have hlt : p2 1 < p1 1 := lt_of_le_of_ne hle hne
    linarith
  have hlam0 : 0 ≤ lam := by
    have h1 : lam = (p3 0 - p1 0) / (p2 0 - p1 0) := by
      rw [eq_div_iff (ne_of_gt hdx)]; linarith
    rw [h1]
    exact div_nonneg (by linarith [hT3.1, hA]) (le_of_lt hdx)
  have hlam1 : lam ≤ 1 := by
    have h1 : lam = (p3 1 - p1 1) / (p2 1 - p1 1) := by
      rw [eq_div_iff (ne_of_lt hdy)]; linarith
    rw [h1]
    have h2 : (p2 1 - p1 1) ≤ (p3 1 - p1 1) := by linarith [hT3.2.1, hB]
    rw [div_le_iff_of_neg hdy]
    simpa using h2
  have htsum : (p2 0 - p1 0) + (p2 1 - p1 1) ≠ 0 := by
    intro hzero
    exact not_two_diagonal hdim hsun hp2 hp1 h12.symm (by linarith)
  have hA0 : 0 ≤ c3 - (p1 0 + p1 1) := by linarith [hT1.2.2]
  have hAeq : c3 - (p1 0 + p1 1) = lam * ((p2 0 - p1 0) + (p2 1 - p1 1)) := by
    linarith [hx, hy, hC]
  have hAt : (p2 0 - p1 0) + (p2 1 - p1 1) ≤ c3 - (p1 0 + p1 1) := by
    linarith [hT2.2.2]
  rcases lt_or_gt_of_ne htsum with hneg | hpos
  · have h1 : lam = (c3 - (p1 0 + p1 1)) / ((p2 0 - p1 0) + (p2 1 - p1 1)) := by
      rw [eq_div_iff (ne_of_lt hneg)]; linarith
    have h2 : (c3 - (p1 0 + p1 1)) / ((p2 0 - p1 0) + (p2 1 - p1 1)) ≤ 0 :=
      div_nonpos_iff.mpr (Or.inl ⟨hA0, le_of_lt hneg⟩)
    have hzero : lam = 0 := le_antisymm (h1 ▸ h2) hlam0
    have hz : p3 - p1 = 0 := by rw [← hlam, hzero, zero_smul]
    exact h13 (sub_eq_zero.mp hz).symm
  · have h1 : lam = (c3 - (p1 0 + p1 1)) / ((p2 0 - p1 0) + (p2 1 - p1 1)) := by
      rw [eq_div_iff (ne_of_gt hpos)]; linarith
    have h2 : 1 ≤ (c3 - (p1 0 + p1 1)) / ((p2 0 - p1 0) + (p2 1 - p1 1)) := by
      rw [le_div_iff₀ hpos]; simpa using hAt
    have hone : lam = 1 := le_antisymm hlam1 (h1 ▸ h2)
    have hz : p2 - p1 = p3 - p1 := by rw [← hlam, hone, one_smul]
    have h5 : p2 = p3 := by
      have h6 := congrArg (fun v : E => v + p1) hz
      simpa using h6
    exact h23 h5

/-- The `k` lattice points of the side `x = v + 1` of the region. -/
def sideA (v h k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc (h + 1) (h + k)).image fun b => (v + 1, b)

/-- The `k` lattice points of the side `y = h + 1` of the region. -/
def sideB (v h k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc (v + 1) (v + k)).image fun a => (a, h + 1)

/-- The `k` lattice points of the side `a + b + d = N + 1` of the region. -/
def sideC (v h k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc (v + 1) (v + k)).image fun a => (a, v + h + k + 1 - a)

lemma mem_sideA {v h k : ℕ} {q : ℕ × ℕ} :
    q ∈ sideA v h k ↔ q.1 = v + 1 ∧ h + 1 ≤ q.2 ∧ q.2 ≤ h + k := by
  constructor
  · intro hq
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
    rw [Finset.mem_Icc] at hb
    exact ⟨rfl, hb.1, hb.2⟩
  · rintro ⟨h1, h2, h3⟩
    refine Finset.mem_image.mpr ⟨q.2, ?_, ?_⟩
    · rw [Finset.mem_Icc]; exact ⟨h2, h3⟩
    · exact Prod.ext h1.symm rfl

lemma mem_sideB {v h k : ℕ} {q : ℕ × ℕ} :
    q ∈ sideB v h k ↔ q.2 = h + 1 ∧ v + 1 ≤ q.1 ∧ q.1 ≤ v + k := by
  constructor
  · intro hq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
    rw [Finset.mem_Icc] at ha
    exact ⟨rfl, ha.1, ha.2⟩
  · rintro ⟨h1, h2, h3⟩
    refine Finset.mem_image.mpr ⟨q.1, ?_, ?_⟩
    · rw [Finset.mem_Icc]; exact ⟨h2, h3⟩
    · exact Prod.ext rfl h1.symm

lemma mem_sideC {v h k : ℕ} {q : ℕ × ℕ} :
    q ∈ sideC v h k ↔ q.2 = v + h + k + 1 - q.1 ∧ v + 1 ≤ q.1 ∧ q.1 ≤ v + k := by
  constructor
  · intro hq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
    rw [Finset.mem_Icc] at ha
    exact ⟨rfl, ha.1, ha.2⟩
  · rintro ⟨h1, h2, h3⟩
    refine Finset.mem_image.mpr ⟨q.1, ?_, ?_⟩
    · rw [Finset.mem_Icc]; exact ⟨h2, h3⟩
    · exact Prod.ext rfl h1.symm

lemma card_sideA (v h k : ℕ) : (sideA v h k).card = k := by
  rw [sideA, Finset.card_image_of_injective _ (fun b1 b2 h => by simpa using h)]
  simp

lemma card_sideB (v h k : ℕ) : (sideB v h k).card = k := by
  rw [sideB, Finset.card_image_of_injective _ (fun a1 a2 h => by simpa using h)]
  simp

lemma card_sideC (v h k : ℕ) : (sideC v h k).card = k := by
  rw [sideC, Finset.card_image_of_injective _ (fun a1 a2 h => (Prod.mk.inj h).1)]
  simp

/-- **Counting lemma.**  If every element of `S` is related to some element of `L`, every
`l ∈ L` is related to at most one element of `S`, and `S` and `L` have the same cardinality,
then every `l ∈ L` is related to some element of `S`, and every element of `S` is related to at
most one element of `L`. -/
lemma exists_and_unique {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (L : Finset β) (R : α → β → Prop) (dflt : β)
    (hex : ∀ q ∈ S, ∃ l ∈ L, R q l)
    (huniq : ∀ l ∈ L, ∀ q1 ∈ S, ∀ q2 ∈ S, R q1 l → R q2 l → q1 = q2)
    (hcard : S.card = L.card) :
    (∀ l ∈ L, ∃ q ∈ S, R q l) ∧ (∀ q ∈ S, ∀ l1 ∈ L, ∀ l2 ∈ L, R q l1 → R q l2 → l1 = l2) := by
  classical
  set f : α → β := fun q => if h : ∃ l ∈ L, R q l then Classical.choose h else dflt with hf
  have hf_mem : ∀ q ∈ S, f q ∈ L := by
    intro q hq
    have h : ∃ l ∈ L, R q l := hex q hq
    simp only [hf]
    rw [dif_pos h]
    exact (Classical.choose_spec h).1
  have hf_R : ∀ q ∈ S, R q (f q) := by
    intro q hq
    have h : ∃ l ∈ L, R q l := hex q hq
    simp only [hf]
    rw [dif_pos h]
    exact (Classical.choose_spec h).2
  have hf_inj : Set.InjOn f ↑S := by
    intro q1 hq1 q2 hq2 heq
    have hmem : f q1 ∈ L := hf_mem q1 hq1
    exact huniq (f q1) hmem q1 hq1 q2 hq2 (hf_R q1 hq1) (heq ▸ hf_R q2 hq2)
  have himage : S.image f = L := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro l hl
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hl
      exact hf_mem q hq
    · rw [Finset.card_image_of_injOn hf_inj, hcard]
  have hfib : ∀ l ∈ L, ∃ q ∈ S, f q = l := by
    intro l hl
    have hmem : l ∈ S.image f := by rw [himage]; exact hl
    obtain ⟨q, hq, hq'⟩ := Finset.mem_image.mp hmem
    exact ⟨q, hq, hq'⟩
  have hsurj : ∀ l ∈ L, ∃ q ∈ S, R q l := by
    intro l hl
    obtain ⟨q, hq, hq'⟩ := hfib l hl
    exact ⟨q, hq, hq' ▸ hf_R q hq⟩
  refine ⟨hsurj, ?_⟩
  intro q hq l1 hl1 l2 hl2 h1 h2
  obtain ⟨q1, hq1, hf1⟩ := hfib l1 hl1
  obtain ⟨q2, hq2, hf2⟩ := hfib l2 hl2
  have e1 : q = q1 := huniq l1 hl1 q hq q1 hq1 h1 (hf1 ▸ hf_R q1 hq1)
  have e2 : q = q2 := huniq l2 hl2 q hq q2 hq2 h2 (hf2 ▸ hf_R q2 hq2)
  have hq12 : q1 = q2 := by rw [← e1, e2]
  rw [← hf1, ← hf2, hq12]

lemma ptq_zero (q : ℕ × ℕ) : (ptq q) 0 = (q.1 : ℝ) := by simp [ptq, pt]

lemma ptq_one (q : ℕ × ℕ) : (ptq q) 1 = (q.2 : ℝ) := by simp [ptq, pt]

end Submission.Obl.sunny_bound

open Submission.Obl.sunny_bound

theorem Submission.sunny_bound : ∀ (N v h d k : ℕ) (lines : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))), 2 ≤ k → k + v + h + d = N → lines.card = k → (∀ l ∈ lines, Module.finrank ℝ l.direction = 1) → (∀ l ∈ lines, Imo2025P1.Sunny l) → (∀ a b : ℕ, 0 < a → 0 < b → v < a → h < b → a + b + d ≤ N + 1 → ∃ l ∈ lines, !₂[(a : ℝ), (b : ℝ)] ∈ l) → k = 3 := by
  intro N v h d k lines hk hN hcard hdim hsun hcov
  classical
  let K : Finset (ℕ × ℕ) := {((v + 1, h + 1) : ℕ × ℕ), (v + 1, h + k), (v + k, h + 1)}
  -- The three corners are pairwise distinct
  have hKcard : K.card = 3 := by
    have h1 : ((v + 1, h + 1) : ℕ × ℕ) ≠ (v + 1, h + k) := by
      intro he; simp only [Prod.mk_inj] at he; omega
    have h2 : ((v + 1, h + 1) : ℕ × ℕ) ≠ (v + k, h + 1) := by
      intro he; simp only [Prod.mk_inj] at he; omega
    have h3 : ((v + 1, h + k) : ℕ × ℕ) ≠ (v + k, h + 1) := by
      intro he; simp only [Prod.mk_inj] at he; omega
    show ({((v + 1, h + 1) : ℕ × ℕ), (v + 1, h + k), (v + k, h + 1)} : Finset (ℕ × ℕ)).card = 3
    rw [Finset.card_eq_three]
    exact ⟨_, _, _, h1, h2, h3, rfl⟩
  -- Every point of each side of the region is covered by a line
  have hAex : ∀ q ∈ sideA v h k, ∃ l ∈ lines, ptq q ∈ l := by
    intro q hq
    obtain ⟨h1, h2, h3⟩ := mem_sideA.mp hq
    exact hcov q.1 q.2 (by omega) (by omega) (by omega) (by omega) (by omega)
  have hBex : ∀ q ∈ sideB v h k, ∃ l ∈ lines, ptq q ∈ l := by
    intro q hq
    obtain ⟨h1, h2, h3⟩ := mem_sideB.mp hq
    exact hcov q.1 q.2 (by omega) (by omega) (by omega) (by omega) (by omega)
  have hCex : ∀ q ∈ sideC v h k, ∃ l ∈ lines, ptq q ∈ l := by
    intro q hq
    obtain ⟨h1, h2, h3⟩ := mem_sideC.mp hq
    exact hcov q.1 q.2 (by omega) (by omega) (by omega) (by omega) (by omega)
  -- A line contains at most one point of each side
  have hAuniq : ∀ l ∈ lines, ∀ q1 ∈ sideA v h k, ∀ q2 ∈ sideA v h k,
      ptq q1 ∈ l → ptq q2 ∈ l → q1 = q2 := by
    intro l hl q1 hq1 q2 hq2 h1 h2
    by_contra hne
    obtain ⟨hq11, -, -⟩ := mem_sideA.mp hq1
    obtain ⟨hq21, -, -⟩ := mem_sideA.mp hq2
    have hpt : ptq q1 ≠ ptq q2 := fun he => hne (ptq_inj he)
    refine not_two_vertical (hdim l hl) (hsun l hl) h1 h2 hpt ?_
    rw [ptq_zero, ptq_zero, hq11, hq21]
  have hBuniq : ∀ l ∈ lines, ∀ q1 ∈ sideB v h k, ∀ q2 ∈ sideB v h k,
      ptq q1 ∈ l → ptq q2 ∈ l → q1 = q2 := by
    intro l hl q1 hq1 q2 hq2 h1 h2
    by_contra hne
    obtain ⟨hq12, -, -⟩ := mem_sideB.mp hq1
    obtain ⟨hq22, -, -⟩ := mem_sideB.mp hq2
    have hpt : ptq q1 ≠ ptq q2 := fun he => hne (ptq_inj he)
    refine not_two_horizontal (hdim l hl) (hsun l hl) h1 h2 hpt ?_
    rw [ptq_one, ptq_one, hq12, hq22]
  have hCuniq : ∀ l ∈ lines, ∀ q1 ∈ sideC v h k, ∀ q2 ∈ sideC v h k,
      ptq q1 ∈ l → ptq q2 ∈ l → q1 = q2 := by
    intro l hl q1 hq1 q2 hq2 h1 h2
    by_contra hne
    obtain ⟨hq12, hq1a, hq1b⟩ := mem_sideC.mp hq1
    obtain ⟨hq22, hq2a, hq2b⟩ := mem_sideC.mp hq2
    have hsum : q1.1 + q1.2 = q2.1 + q2.2 := by omega
    have hpt : ptq q1 ≠ ptq q2 := fun he => hne (ptq_inj he)
    refine not_two_diagonal (hdim l hl) (hsun l hl) h1 h2 hpt ?_
    rw [ptq_zero, ptq_one, ptq_zero, ptq_one]
    have hcast : ((q1.1 + q1.2 : ℕ) : ℝ) = ((q2.1 + q2.2 : ℕ) : ℝ) := by rw [hsum]
    push_cast at hcast ⊢
    linarith
  -- Counting: every line carries exactly one point of each side
  have hAcnt := exists_and_unique (sideA v h k) lines (fun q l => ptq q ∈ l) ⊥ hAex hAuniq
    (by rw [card_sideA]; exact hcard.symm)
  have hBcnt := exists_and_unique (sideB v h k) lines (fun q l => ptq q ∈ l) ⊥ hBex hBuniq
    (by rw [card_sideB]; exact hcard.symm)
  have hCcnt := exists_and_unique (sideC v h k) lines (fun q l => ptq q ∈ l) ⊥ hCex hCuniq
    (by rw [card_sideC]; exact hcard.symm)
  -- ## Every line passes through one of the three corners
  have hcorner : ∀ l ∈ lines, ∃ q ∈ K, ptq q ∈ l := by
    intro l hl
    obtain ⟨qA, hqA, hqAl⟩ := hAcnt.1 l hl
    obtain ⟨qB, hqB, hqBl⟩ := hBcnt.1 l hl
    obtain ⟨qC, hqC, hqCl⟩ := hCcnt.1 l hl
    obtain ⟨hA1, hA2, hA3⟩ := mem_sideA.mp hqA
    obtain ⟨hB1, hB2, hB3⟩ := mem_sideB.mp hqB
    obtain ⟨hC1, hC2, hC3⟩ := mem_sideC.mp hqC
    have hT1 : ((v + 1 : ℕ) : ℝ) ≤ (ptq qA) 0 ∧
        ((h + 1 : ℕ) : ℝ) ≤ (ptq qA) 1 ∧
        (ptq qA) 0 + (ptq qA) 1 ≤ ((v + h + k + 1 : ℕ) : ℝ) := by
      have e1 : (ptq qA) 0 = ((v + 1 : ℕ) : ℝ) := by rw [ptq_zero, hA1]
      have e2 : (ptq qA) 1 = (qA.2 : ℝ) := ptq_one qA
      have e2' : ((h + 1 : ℕ) : ℝ) ≤ (qA.2 : ℝ) := by exact_mod_cast hA2
      have e3 : (qA.2 : ℝ) ≤ ((h + k : ℕ) : ℝ) := by exact_mod_cast hA3
      have ekey : ((h + k : ℕ) : ℝ) + ((v + 1 : ℕ) : ℝ) = ((v + h + k + 1 : ℕ) : ℝ) := by
        push_cast; ring
      refine ⟨le_of_eq e1.symm, ?_, ?_⟩
      · rw [e2]; exact e2'
      · rw [e1, e2]; linarith
    have hT2 : ((v + 1 : ℕ) : ℝ) ≤ (ptq qB) 0 ∧
        ((h + 1 : ℕ) : ℝ) ≤ (ptq qB) 1 ∧
        (ptq qB) 0 + (ptq qB) 1 ≤ ((v + h + k + 1 : ℕ) : ℝ) := by
      have e1 : (ptq qB) 0 = (qB.1 : ℝ) := ptq_zero qB
      have e1' : ((v + 1 : ℕ) : ℝ) ≤ (qB.1 : ℝ) := by exact_mod_cast hB2
      have e2 : (ptq qB) 1 = ((h + 1 : ℕ) : ℝ) := by rw [ptq_one, hB1]
      have e3 : (qB.1 : ℝ) ≤ ((v + k : ℕ) : ℝ) := by exact_mod_cast hB3
      have ekey : ((v + k : ℕ) : ℝ) + ((h + 1 : ℕ) : ℝ) = ((v + h + k + 1 : ℕ) : ℝ) := by
        push_cast; ring
      refine ⟨?_, le_of_eq e2.symm, ?_⟩
      · rw [e1]; exact e1'
      · rw [e1, e2]; linarith
    have hT3 : ((v + 1 : ℕ) : ℝ) ≤ (ptq qC) 0 ∧
        ((h + 1 : ℕ) : ℝ) ≤ (ptq qC) 1 ∧
        (ptq qC) 0 + (ptq qC) 1 ≤ ((v + h + k + 1 : ℕ) : ℝ) := by
      have e1 : (ptq qC) 0 = (qC.1 : ℝ) := ptq_zero qC
      have e2 : (ptq qC) 1 = (qC.2 : ℝ) := ptq_one qC
      have e1' : ((v + 1 : ℕ) : ℝ) ≤ (qC.1 : ℝ) := by exact_mod_cast hC2
      have hb : h + 1 ≤ qC.2 := by omega
      have e2' : ((h + 1 : ℕ) : ℝ) ≤ (qC.2 : ℝ) := by exact_mod_cast hb
      have esum : qC.1 + qC.2 = v + h + k + 1 := by omega
      have e3 : (qC.1 : ℝ) + (qC.2 : ℝ) = ((v + h + k + 1 : ℕ) : ℝ) := by
        have hc : ((qC.1 + qC.2 : ℕ) : ℝ) = ((v + h + k + 1 : ℕ) : ℝ) := by rw [esum]
        push_cast at hc ⊢
        linarith
      refine ⟨?_, ?_, ?_⟩
      · rw [e1]; exact e1'
      · rw [e2]; exact e2'
      · rw [e1, e2]; exact le_of_eq e3
    by_cases hd1 : ptq qA = ptq qB
    · have hqAB : qA = qB := ptq_inj hd1
      have hqA2 : qA.2 = h + 1 := by rw [hqAB, hB1]
      have hq : ((v + 1, h + 1) : ℕ × ℕ) = qA := Prod.ext hA1.symm hqA2.symm
      exact ⟨(v + 1, h + 1), by simp [K], by rwa [hq]⟩
    by_cases hd2 : ptq qA = ptq qC
    · have hqAC : qA = qC := ptq_inj hd2
      have hqC1 : qC.1 = v + 1 := by rw [← hqAC]; exact hA1
      have hqA2 : qA.2 = h + k := by rw [hqAC, hC1, hqC1]; omega
      have hq : ((v + 1, h + k) : ℕ × ℕ) = qA := Prod.ext hA1.symm hqA2.symm
      exact ⟨(v + 1, h + k), by simp [K], by rwa [hq]⟩
    by_cases hd3 : ptq qB = ptq qC
    · have hqBC : qB = qC := ptq_inj hd3
      have hqC2 : qC.2 = h + 1 := by rw [← hqBC, hB1]
      have hqC1 : qC.1 = v + k := by
        have h2 : h + 1 = v + h + k + 1 - qC.1 := by rw [← hqC2]; exact hC1
        omega
      have hq : ((v + k, h + 1) : ℕ × ℕ) = qC := Prod.ext hqC1.symm hqC2.symm
      exact ⟨(v + k, h + 1), by simp [K], by rwa [hq]⟩
    · exfalso
      have hAp : (ptq qA) 0 = ((v + 1 : ℕ) : ℝ) := by rw [ptq_zero, hA1]
      have hBp : (ptq qB) 1 = ((h + 1 : ℕ) : ℝ) := by rw [ptq_one, hB1]
      have hCp : (ptq qC) 0 + (ptq qC) 1 = ((v + h + k + 1 : ℕ) : ℝ) := by
        rw [ptq_zero, ptq_one]
        have hs : qC.1 + qC.2 = v + h + k + 1 := by omega
        have h2 : ((qC.1 : ℝ) + (qC.2 : ℝ)) = ((qC.1 + qC.2 : ℕ) : ℝ) := by push_cast; ring
        rw [h2, hs]
      exact no_three_on_sides (c1 := ((v + 1 : ℕ) : ℝ)) (c2 := ((h + 1 : ℕ) : ℝ))
        (c3 := ((v + h + k + 1 : ℕ) : ℝ)) (p1 := ptq qA) (p2 := ptq qB) (p3 := ptq qC)
        (hdim l hl) (hsun l hl) hqAl hqBl hqCl hAp hBp hCp hT1 hT2 hT3 hd1 hd2 hd3
  -- Each corner lies on at most one line
  have hcorner_unique : ∀ P ∈ K, ∀ l1 ∈ lines, ∀ l2 ∈ lines, ptq P ∈ l1 → ptq P ∈ l2 → l1 = l2 := by
    intro P hP l1 hl1 l2 hl2 h1 h2
    have hP' : P = ((v + 1, h + 1) : ℕ × ℕ) ∨ P = ((v + 1, h + k) : ℕ × ℕ) ∨
        P = ((v + k, h + 1) : ℕ × ℕ) := by
      simpa [K, Finset.mem_insert, Finset.mem_singleton] using hP
    rcases hP' with rfl | rfl | rfl
    · exact hAcnt.2 _ (mem_sideA.mpr ⟨rfl, by omega, by omega⟩) l1 hl1 l2 hl2 h1 h2
    · exact hAcnt.2 _ (mem_sideA.mpr ⟨rfl, by omega, by omega⟩) l1 hl1 l2 hl2 h1 h2
    · exact hBcnt.2 _ (mem_sideB.mpr ⟨rfl, by omega, by omega⟩) l1 hl1 l2 hl2 h1 h2
  -- ## At most three lines
  have hle3 : k ≤ 3 := by
    let g : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → ℕ × ℕ := fun l =>
      if hexists : ∃ P ∈ K, ptq P ∈ l then Classical.choose hexists else (v + 1, h + 1)
    have hg_mem : ∀ l ∈ lines, g l ∈ K := by
      intro l hl
      have hexists : ∃ P ∈ K, ptq P ∈ l := hcorner l hl
      simp only [g]
      rw [dif_pos hexists]
      exact (Classical.choose_spec hexists).1
    have hg_pt : ∀ l ∈ lines, ptq (g l) ∈ l := by
      intro l hl
      have hexists : ∃ P ∈ K, ptq P ∈ l := hcorner l hl
      simp only [g]
      rw [dif_pos hexists]
      exact (Classical.choose_spec hexists).2
    have hg_inj : Set.InjOn g ↑lines := by
      intro l1 hl1 l2 hl2 heq
      have hmem : g l1 ∈ K := hg_mem l1 hl1
      exact hcorner_unique (g l1) hmem l1 hl1 l2 hl2 (hg_pt l1 hl1) (heq ▸ hg_pt l2 hl2)
    have himg_card : (lines.image g).card = lines.card := Finset.card_image_of_injOn hg_inj
    have himg_sub : lines.image g ⊆ K := by
      intro P hP
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hP
      exact hg_mem l hl
    have hstep : lines.card ≤ 3 := by
      calc lines.card = (lines.image g).card := himg_card.symm
        _ ≤ K.card := Finset.card_le_card himg_sub
        _ = 3 := hKcard
    omega
  -- ## At least three lines: the three corners are covered by pairwise distinct lines
  have hge3 : 3 ≤ k := by
    obtain ⟨l1, hl1, hq1⟩ := hcov (v + 1) (h + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    obtain ⟨l2, hl2, hq2⟩ := hcov (v + 1) (h + k) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    obtain ⟨l3, hl3, hq3⟩ := hcov (v + k) (h + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    have hq1' : ptq ((v + 1, h + 1) : ℕ × ℕ) ∈ l1 := hq1
    have hq2' : ptq ((v + 1, h + k) : ℕ × ℕ) ∈ l2 := hq2
    have hq3' : ptq ((v + k, h + 1) : ℕ × ℕ) ∈ l3 := hq3
    have hd12 : l1 ≠ l2 := by
      intro heq
      have hne : ptq ((v + 1, h + 1) : ℕ × ℕ) ≠ ptq ((v + 1, h + k) : ℕ × ℕ) := by
        intro he
        have hh := (pt_inj he).2
        omega
      exact not_two_vertical (hdim l1 hl1) (hsun l1 hl1) hq1' (heq ▸ hq2') hne
        (by rw [ptq_zero, ptq_zero])
    have hd13 : l1 ≠ l3 := by
      intro heq
      have hne : ptq ((v + 1, h + 1) : ℕ × ℕ) ≠ ptq ((v + k, h + 1) : ℕ × ℕ) := by
        intro he
        have hh := (pt_inj he).1
        omega
      exact not_two_horizontal (hdim l1 hl1) (hsun l1 hl1) hq1' (heq ▸ hq3') hne
        (by rw [ptq_one, ptq_one])
    have hd23 : l2 ≠ l3 := by
      intro heq
      have hne : ptq ((v + 1, h + k) : ℕ × ℕ) ≠ ptq ((v + k, h + 1) : ℕ × ℕ) := by
        intro he
        have hh1 := (pt_inj he).1
        have hh2 := (pt_inj he).2
        omega
      exact not_two_diagonal (hdim l2 hl2) (hsun l2 hl2) hq2' (heq ▸ hq3') hne (by
        rw [ptq_zero, ptq_one, ptq_zero, ptq_one]
        push_cast
        ring)
    have hsub : ({l1, l2, l3} : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) ⊆ lines := by
      intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl | rfl
      · exact hl1
      · exact hl2
      · exact hl3
    have hcard3 : ({l1, l2, l3} : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))).card = 3 := by
      rw [Finset.card_eq_three]
      exact ⟨l1, l2, l3, hd12, hd13, hd23, rfl⟩
    calc 3 = ({l1, l2, l3} : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))).card :=
          hcard3.symm
      _ ≤ lines.card := Finset.card_le_card hsub
      _ = k := hcard
  omega
