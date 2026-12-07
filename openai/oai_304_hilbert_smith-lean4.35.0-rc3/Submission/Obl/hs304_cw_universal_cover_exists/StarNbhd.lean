import Submission.Obl.hs304_cw_universal_cover_exists.CellTopology

/-!
# The star neighbourhood of an open cell

For an open `n`-cell `a` of a Hausdorff CW complex we build, following Hatcher (Appendix,
Prop. A.4), an open set `star n a` containing it: inside each higher cell it consists of the
radial collar `1/2 < ‖z‖` over the part of the star already built on the boundary sphere.

* `star_open`: the star is open;
* `mem_star_of_mem_openCell`: it contains the open cell;
* `map_mem_star_iff`: inside an open cell of higher dimension, the star is exactly the collar
  over its trace on the boundary;
* `eq_of_mem_star_of_le`: the star meets no other cell of dimension `≤ n`.
-/

open Set Metric Topology Filter

namespace Submission.Obl.hs304_cw_universal_cover_exists

open Topology.RelCWComplex

noncomputable section

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

/-- The part of the open `m`-cell `β`, in its chart, lying radially outside radius `1/2` over
the set `S`. -/
def collar {m : ℕ} (β : cell (univ : Set X) m) (S : Set X) : Set (Fin m → ℝ) :=
  {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 1 ∧ map m β (‖z‖⁻¹ • z) ∈ S}

variable (n : ℕ) (a : cell (univ : Set X) n)

/-- The stages of the star neighbourhood of the open cell `a`, one per dimension. -/
def starStage : ℕ → Set X
  | 0 => {y | n = 0 ∧ y ∈ openCell n a}
  | k + 1 => starStage k ∪ {y | n = k + 1 ∧ y ∈ openCell n a} ∪
      ⋃ β : cell (univ : Set X) (k + 1), map (k + 1) β '' collar β (starStage k)

/-- Hatcher's open neighbourhood of the open cell `a`. -/
def star : Set X := ⋃ k, starStage n a k

variable {n a}

omit [T2Space X] in
theorem collar_subset_ball {m : ℕ} (β : cell (univ : Set X) m) (S : Set X) :
    collar β S ⊆ ball 0 1 := fun _ hz => mem_ball_zero_iff.mpr hz.2.1

omit [T2Space X] in
theorem image_collar_subset_openCell {m : ℕ} (β : cell (univ : Set X) m) (S : Set X) :
    map m β '' collar β S ⊆ openCell m β := image_mono (collar_subset_ball β S)

omit [T2Space X] in
theorem starStage_succ_subset (k : ℕ) : starStage n a k ⊆ starStage n a (k + 1) :=
  fun _ hy => Or.inl (Or.inl hy)

omit [T2Space X] in
theorem starStage_mono {k j : ℕ} (h : k ≤ j) : starStage n a k ⊆ starStage n a j := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans (starStage_succ_subset _)

omit [T2Space X] in
theorem starStage_subset_star (k : ℕ) : starStage n a k ⊆ star n a :=
  subset_iUnion (starStage n a) k

omit [T2Space X] in
/-- Every point of a stage lies in an open cell of dimension at most the stage. -/
theorem exists_openCell_of_mem_starStage {k : ℕ} {y : X} (hy : y ∈ starStage n a k) :
    ∃ m ≤ k, ∃ β : cell (univ : Set X) m, y ∈ openCell m β := by
  induction k generalizing y with
  | zero =>
    obtain ⟨hn, hy⟩ := hy
    exact ⟨n, hn.le, a, hy⟩
  | succ k ih =>
    rcases hy with (hy | ⟨hn, hy⟩) | hy
    · obtain ⟨m, hm, β, hβ⟩ := ih hy
      exact ⟨m, hm.trans k.le_succ, β, hβ⟩
    · exact ⟨n, hn.le, a, hy⟩
    · obtain ⟨β, hβ⟩ := mem_iUnion.mp hy
      exact ⟨k + 1, le_rfl, β, image_collar_subset_openCell β _ hβ⟩

omit [T2Space X] in
/-- The stages below the dimension of `a` are empty. -/
theorem le_of_mem_starStage {k : ℕ} {y : X} (hy : y ∈ starStage n a k) : n ≤ k := by
  induction k generalizing y with
  | zero =>
    obtain ⟨hn, -⟩ := hy
    omega
  | succ k ih =>
    rcases hy with (hy | ⟨hn, -⟩) | hy
    · exact (ih hy).trans k.le_succ
    · omega
    · obtain ⟨β, z, hz, -⟩ := mem_iUnion.mp hy
      exact (ih hz.2.2).trans k.le_succ

omit [T2Space X] in
/-- Two open cells that meet are the same cell. -/
theorem sigma_eq_of_mem_openCell {m m' : ℕ} {β : cell (univ : Set X) m}
    {β' : cell (univ : Set X) m'} {y : X} (h : y ∈ openCell m β) (h' : y ∈ openCell m' β') :
    (⟨m, β⟩ : Σ k, cell (univ : Set X) k) = ⟨m', β'⟩ := by
  by_contra hne
  exact (disjoint_openCell_of_ne hne).notMem_of_mem_left h h'

omit [T2Space X] in
theorem dim_eq_of_mem_openCell {m m' : ℕ} {β : cell (univ : Set X) m}
    {β' : cell (univ : Set X) m'} {y : X} (h : y ∈ openCell m β) (h' : y ∈ openCell m' β') :
    m = m' :=
  congrArg Sigma.fst (sigma_eq_of_mem_openCell h h')

omit [T2Space X] in
theorem eq_of_mem_openCell {m : ℕ} {β β' : cell (univ : Set X) m} {y : X}
    (h : y ∈ openCell m β) (h' : y ∈ openCell m β') : β = β' :=
  eq_of_heq (Sigma.mk.inj (sigma_eq_of_mem_openCell h h')).2

omit [T2Space X] in
/-- A point of an open `m`-cell lying in stage `j ≥ k ≥ m` already lies in stage `k`. -/
theorem mem_starStage_of_mem_openCell {m k j : ℕ} {β : cell (univ : Set X) m} {y : X}
    (hyβ : y ∈ openCell m β) (hmk : m ≤ k) (hkj : k ≤ j) (hy : y ∈ starStage n a j) :
    y ∈ starStage n a k := by
  induction j with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact hy
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hkj with rfl | hlt
    · exact hy
    · apply ih (by omega)
      rcases hy with (hy | ⟨hn, hy⟩) | hy
      · exact hy
      · have := dim_eq_of_mem_openCell hyβ hy
        omega
      · obtain ⟨β', hβ'⟩ := mem_iUnion.mp hy
        have := dim_eq_of_mem_openCell hyβ (image_collar_subset_openCell β' _ hβ')
        omega

omit [T2Space X] in
/-- A point of the star in an open `m`-cell lies in stage `m`. -/
theorem mem_starStage_of_mem_star {m : ℕ} {β : cell (univ : Set X) m} {y : X}
    (hβ : y ∈ openCell m β) (hy : y ∈ star n a) : y ∈ starStage n a m := by
  obtain ⟨j, hj⟩ := mem_iUnion.mp hy
  rcases le_total j m with h | h
  · exact starStage_mono h hj
  · exact mem_starStage_of_mem_openCell hβ le_rfl h hj

omit [T2Space X] in
/-- The star only meets open cells of dimension at least `n`. -/
theorem le_dim_of_mem_star {m : ℕ} {β : cell (univ : Set X) m} {y : X}
    (hy : y ∈ star n a) (hβ : y ∈ openCell m β) : n ≤ m :=
  le_of_mem_starStage (mem_starStage_of_mem_star hβ hy)

omit [T2Space X] in
theorem mem_starStage_self {y : X} (hy : y ∈ openCell n a) : y ∈ starStage n a n := by
  cases n with
  | zero => exact ⟨rfl, hy⟩
  | succ k => exact Or.inl (Or.inr ⟨rfl, hy⟩)

omit [T2Space X] in
theorem mem_star_of_mem_openCell {y : X} (hy : y ∈ openCell n a) : y ∈ star n a :=
  starStage_subset_star n (mem_starStage_self hy)

omit [T2Space X] in
theorem mem_openCell_of_mem_starStage_self {y : X} (hy : y ∈ starStage n a n) :
    y ∈ openCell n a := by
  cases n with
  | zero => exact hy.2
  | succ k =>
    rcases hy with (hy | ⟨-, hy⟩) | hy
    · exact absurd (le_of_mem_starStage hy) (by omega)
    · exact hy
    · obtain ⟨β, z, hz, -⟩ := mem_iUnion.mp hy
      exact absurd (le_of_mem_starStage hz.2.2) (by omega)

omit [T2Space X] in
/-- The star meets no open cell of dimension `≤ n` other than `a`. -/
theorem eq_of_mem_star_of_le {m : ℕ} {β : cell (univ : Set X) m} {y : X}
    (hy : y ∈ star n a) (hβ : y ∈ openCell m β) (hm : m ≤ n) :
    (⟨m, β⟩ : Σ k, cell (univ : Set X) k) = ⟨n, a⟩ := by
  have hmn : m = n := le_antisymm hm (le_dim_of_mem_star hy hβ)
  subst hmn
  exact sigma_eq_of_mem_openCell hβ
    (mem_openCell_of_mem_starStage_self (mem_starStage_of_mem_star hβ hy))

omit [T2Space X] in
theorem mem_openCell_of_mem_star_of_le {m : ℕ} {β : cell (univ : Set X) m} {y : X}
    (hy : y ∈ star n a) (hβ : y ∈ openCell m β) (hm : m ≤ n) : y ∈ openCell n a := by
  have h := eq_of_mem_star_of_le hy hβ hm
  have hmn : m = n := congrArg Sigma.fst h
  subst hmn
  obtain rfl : β = a := eq_of_heq (Sigma.mk.inj h).2
  exact hβ

/-- Points of a boundary sphere lie in open cells of lower dimension. -/
theorem exists_openCell_lt_of_mem_cellFrontier {m : ℕ} {β : cell (univ : Set X) m} {y : X}
    (hy : y ∈ cellFrontier m β) :
    ∃ m' < m, ∃ β' : cell (univ : Set X) m', y ∈ openCell m' β' := by
  have h := cellFrontier_subset_skeletonLT m β hy
  rw [SetLike.mem_coe, CWComplex.mem_skeletonLT_iff] at h
  obtain ⟨m', hm', β', h⟩ := h
  exact ⟨m', by exact_mod_cast hm', β', h⟩

/-- Points of a closed cell lie in open cells of at most its dimension. -/
theorem exists_openCell_le_of_mem_closedCell {m : ℕ} {β : cell (univ : Set X) m} {y : X}
    (hy : y ∈ closedCell m β) :
    ∃ m' ≤ m, ∃ β' : cell (univ : Set X) m', y ∈ openCell m' β' := by
  rw [← cellFrontier_union_openCell_eq_closedCell] at hy
  rcases hy with hy | hy
  · obtain ⟨m', hm', β', h⟩ := exists_openCell_lt_of_mem_cellFrontier hy
    exact ⟨m', hm'.le, β', h⟩
  · exact ⟨m, le_rfl, β, hy⟩

/-- A boundary point of a `(k+1)`-cell lying in the star lies in stage `k`. -/
theorem mem_starStage_of_mem_cellFrontier {k : ℕ} {β : cell (univ : Set X) (k + 1)} {y : X}
    (hyβ : y ∈ cellFrontier (k + 1) β) (hy : y ∈ star n a) : y ∈ starStage n a k := by
  obtain ⟨m', hm', β', h⟩ := exists_openCell_lt_of_mem_cellFrontier hyβ
  exact starStage_mono (by omega) (mem_starStage_of_mem_star h hy)

theorem norm_inv_smul_self {m : ℕ} {z : Fin m → ℝ} (hz : z ≠ 0) : ‖‖z‖⁻¹ • z‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

/-- Inside an open cell of dimension `> n`, the star is the collar over its boundary trace. -/
theorem map_mem_star_iff {k : ℕ} (hnk : n ≤ k) (β : cell (univ : Set X) (k + 1))
    {z : Fin (k + 1) → ℝ} (hz : z ∈ ball 0 1) :
    map (k + 1) β z ∈ star n a ↔ 1 / 2 < ‖z‖ ∧ map (k + 1) β (‖z‖⁻¹ • z) ∈ star n a := by
  have hy : map (k + 1) β z ∈ openCell (k + 1) β := mem_image_of_mem _ hz
  constructor
  · intro h
    rcases mem_starStage_of_mem_star hy h with (h1 | ⟨hn, -⟩) | h1
    · obtain ⟨m, hm, β', hβ'⟩ := exists_openCell_of_mem_starStage h1
      have := dim_eq_of_mem_openCell hy hβ'
      omega
    · omega
    · obtain ⟨β', z', hz', hzz'⟩ := mem_iUnion.mp h1
      obtain rfl : β' = β :=
        eq_of_mem_openCell (image_collar_subset_openCell β' _ ⟨z', hz', hzz'⟩) hy
      have hzb : z' ∈ (map (k + 1) β').source := by
        rw [source_eq]; exact collar_subset_ball β' _ hz'
      have hzb' : z ∈ (map (k + 1) β').source := by rw [source_eq]; exact hz
      obtain rfl : z' = z := (map (k + 1) β').injOn hzb hzb' hzz'
      exact ⟨hz'.1, starStage_subset_star k hz'.2.2⟩
  · rintro ⟨h12, h⟩
    have hz0 : z ≠ 0 := by
      rintro rfl
      norm_num at h12
    have hfr : map (k + 1) β (‖z‖⁻¹ • z) ∈ cellFrontier (k + 1) β :=
      mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr (norm_inv_smul_self hz0))
    have hS := mem_starStage_of_mem_cellFrontier hfr h
    exact starStage_subset_star (k + 1)
      (Or.inr (mem_iUnion.mpr ⟨β, z, ⟨h12, mem_ball_zero_iff.mp hz, hS⟩, rfl⟩))

/-- On a closed cell of dimension `> n`, the star is the collar over its boundary trace. -/
theorem map_mem_star_iff_of_mem_closedBall {k : ℕ} (hnk : n ≤ k) (β : cell (univ : Set X) (k + 1))
    {z : Fin (k + 1) → ℝ} (hz : z ∈ closedBall 0 1) :
    map (k + 1) β z ∈ star n a ↔ 1 / 2 < ‖z‖ ∧ map (k + 1) β (‖z‖⁻¹ • z) ∈ star n a := by
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz) with hlt | heq
  · exact map_mem_star_iff hnk β (mem_ball_zero_iff.mpr hlt)
  · rw [heq, inv_one, one_smul]
    constructor
    · exact fun h => ⟨by norm_num, h⟩
    · exact fun h => h.2

/-- The star neighbourhood is relatively open along every cell. -/
theorem cellOpen_star : ∀ m (β : cell (univ : Set X) m), CellOpen (star n a) β := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro β z hz hzS
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · exfalso
    obtain ⟨m', hm', β', h'⟩ := exists_openCell_le_of_mem_closedCell (y := map m β z)
      ⟨z, hz, rfl⟩
    have := le_dim_of_mem_star hzS h'
    omega
  · have hzb : z ∈ ball 0 1 := by
      by_contra hzb
      have hzs : z ∈ sphere (0 : Fin m → ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm]
        rw [mem_ball_zero_iff, not_lt] at hzb
        exact le_antisymm (mem_closedBall_zero_iff.mp hz) hzb
      obtain ⟨m', hm', β', h'⟩ := exists_openCell_lt_of_mem_cellFrontier
        (y := map m β z) ⟨z, hzs, rfl⟩
      have := le_dim_of_mem_star hzS h'
      omega
    have hy : map m β z ∈ openCell m β := mem_image_of_mem _ hzb
    obtain rfl : β = a :=
      eq_of_mem_openCell hy (mem_openCell_of_mem_star_of_le hzS hy le_rfl)
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hzb)] with w hw
    exact mem_star_of_mem_openCell (mem_image_of_mem _ hw)
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hnk : n ≤ k := by omega
    obtain ⟨h12, hS⟩ := (map_mem_star_iff_of_mem_closedBall hnk β hz).mp hzS
    have hz0 : z ≠ 0 := by
      rintro rfl
      norm_num at h12
    have hsph := cellOpen_sphere β (fun k' hk' j => ih k' hk' j) (‖z‖⁻¹ • z)
      (mem_sphere_zero_iff_norm.mpr (norm_inv_smul_self hz0)) hS
    have hcont : ContinuousAt (fun w : Fin (k + 1) → ℝ => ‖w‖⁻¹ • w) z :=
      (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hz0)).smul continuousAt_id
    have hne : ∀ᶠ w in 𝓝 z, w ≠ 0 := isOpen_ne.mem_nhds hz0
    have hdir : Tendsto (fun w : Fin (k + 1) → ℝ => ‖w‖⁻¹ • w) (𝓝 z)
        (𝓝[sphere (0 : Fin (k + 1) → ℝ) 1] (‖z‖⁻¹ • z)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hcont, hne.mono fun w hw =>
        mem_sphere_zero_iff_norm.mpr (norm_inv_smul_self hw)⟩
    have h1 := hdir.eventually hsph
    have h2 : ∀ᶠ w in 𝓝 z, 1 / 2 < ‖w‖ :=
      continuous_norm.continuousAt.eventually (lt_mem_nhds h12)
    filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, self_mem_nhdsWithin]
      with w hw1 hw2 hwB
    exact (map_mem_star_iff_of_mem_closedBall hnk β hwB).mpr ⟨hw2, hw1⟩

/-- The star neighbourhood of an open cell is open. -/
theorem star_open : IsOpen (star n a) :=
  isOpen_of_cellOpen cellOpen_star

end

end Submission.Obl.hs304_cw_universal_cover_exists
