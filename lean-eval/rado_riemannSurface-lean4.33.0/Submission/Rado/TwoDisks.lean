import Mathlib

namespace Submission.Rado

open Metric Set TopologicalSpace

noncomputable section

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X]

private theorem isPathConnected_ball_diff_closedBall (center : ℂ) {inner outer : ℝ}
    (hinner : 0 ≤ inner) (hadii : inner < outer) :
    IsPathConnected (ball center outer \ closedBall center inner) := by
  let polar : ℂ × ℝ → ℂ := fun point => center + point.2 • point.1
  have sphere_path : IsPathConnected (sphere (0 : ℂ) 1) := by
    apply isPathConnected_sphere
    · rw [Complex.rank_real_complex]
      norm_num
    · norm_num
  have radii_path : IsPathConnected (Ioo inner outer) :=
    (convex_Ioo inner outer).isPathConnected (nonempty_Ioo.mpr hadii)
  have image_path := (sphere_path.prod radii_path).image (f := polar) (by fun_prop)
  have image_eq : polar '' (sphere (0 : ℂ) 1 ×ˢ Ioo inner outer) =
      ball center outer \ closedBall center inner := by
    ext z
    constructor
    · rintro ⟨⟨unit, radius⟩, ⟨hunit, hradius⟩, rfl⟩
      have hunit_norm : ‖unit‖ = 1 := by
        simpa [mem_sphere] using hunit
      have hradius_pos : 0 < radius := hinner.trans_lt hradius.1
      constructor
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hunit_norm, mul_one,
          Real.norm_eq_abs, abs_of_pos hradius_pos]
        exact hradius.2
      · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hunit_norm, mul_one,
          Real.norm_eq_abs, abs_of_pos hradius_pos]
        exact not_le_of_gt hradius.1
    · rintro ⟨hz_outer, hz_inner⟩
      have hdist_outer : dist z center < outer := mem_ball.mp hz_outer
      have hinner_dist : inner < dist z center :=
        lt_of_not_ge (fun h => hz_inner (mem_closedBall.mpr h))
      have hdist_pos : 0 < dist z center := hinner.trans_lt hinner_dist
      let radius : ℝ := dist z center
      let unit : ℂ := radius⁻¹ • (z - center)
      have hunit_norm : ‖unit‖ = 1 := by
        dsimp [unit, radius]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hdist_pos), ← dist_eq_norm]
        field_simp
      have hunit_sphere : unit ∈ sphere (0 : ℂ) 1 := by
        simpa [mem_sphere] using hunit_norm
      refine ⟨(unit, radius), ⟨hunit_sphere, hinner_dist, hdist_outer⟩, ?_⟩
      dsimp [polar, unit, radius]
      have hdist_ne : ((dist z center : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast hdist_pos.ne'
      have hdist_mul_inv : (dist z center : ℂ) * (((dist z center)⁻¹ : ℝ) : ℂ) = 1 := by
        norm_cast
        exact mul_inv_cancel₀ hdist_pos.ne'
      calc
        center + (dist z center : ℂ) * ((((dist z center)⁻¹ : ℝ) : ℂ) * (z - center)) =
            center + ((dist z center : ℂ) * (((dist z center)⁻¹ : ℝ) : ℂ)) *
              (z - center) := by rw [mul_assoc]
        _ = center + (z - center) := by rw [hdist_mul_inv, one_mul]
        _ = z := by ring
  rw [← image_eq]
  exact image_path

omit [T2Space X] [ChartedSpace ℂ X] in
private theorem isConnected_compl_union_of_annuli {K₀ K₁ O₀ O₁ : Set X}
    (hK₀_closed : IsClosed K₀) (hK₁_closed : IsClosed K₁)
    (hO₀_open : IsOpen O₀) (hO₁_open : IsOpen O₁)
    (hK₀O₀ : K₀ ⊆ O₀) (hK₁O₁ : K₁ ⊆ O₁) (hO_disjoint : Disjoint O₀ O₁)
    (hA₀ : IsPreconnected (O₀ \ K₀)) (hA₁ : IsPreconnected (O₁ \ K₁))
    (hA₀_nonempty : (O₀ \ K₀).Nonempty) : IsConnected ((K₀ ∪ K₁)ᶜ) := by
  let Y := (K₀ ∪ K₁)ᶜ
  have hY_open : IsOpen Y := (hK₀_closed.union hK₁_closed).isOpen_compl
  have hO₀Y : O₀ ∩ Y = O₀ \ K₀ := by
    ext x
    constructor
    · rintro ⟨hxO₀, hxY⟩
      exact ⟨hxO₀, fun hxK₀ => hxY (Or.inl hxK₀)⟩
    · rintro ⟨hxO₀, hxK₀⟩
      refine ⟨hxO₀, ?_⟩
      rintro (hxK₀' | hxK₁)
      · exact hxK₀ hxK₀'
      · exact Set.disjoint_left.1 hO_disjoint hxO₀ (hK₁O₁ hxK₁)
  have hO₁Y : O₁ ∩ Y = O₁ \ K₁ := by
    ext x
    constructor
    · rintro ⟨hxO₁, hxY⟩
      exact ⟨hxO₁, fun hxK₁ => hxY (Or.inr hxK₁)⟩
    · rintro ⟨hxO₁, hxK₁⟩
      refine ⟨hxO₁, ?_⟩
      rintro (hxK₀ | hxK₁')
      · exact Set.disjoint_left.1 hO_disjoint (hK₀O₀ hxK₀) hxO₁
      · exact hxK₁ hxK₁'
  have hA₀Y : O₀ \ K₀ ⊆ Y := by
    rw [← hO₀Y]
    exact inter_subset_right
  have hA₁Y : O₁ \ K₁ ⊆ Y := by
    rw [← hO₁Y]
    exact inter_subset_right
  refine ⟨hA₀_nonempty.mono hA₀Y, ?_⟩
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu_open hv_open hY_cover huv_empty
  have huY_open : IsOpen (u ∩ Y) := hu_open.inter hY_open
  have hvY_open : IsOpen (v ∩ Y) := hv_open.inter hY_open
  have huvY_disjoint : Disjoint (u ∩ Y) (v ∩ Y) := by
    rw [Set.disjoint_left]
    rintro x ⟨hxu, hxY⟩ ⟨hxv, -⟩
    have : x ∈ Y ∩ (u ∩ v) := ⟨hxY, hxu, hxv⟩
    rw [huv_empty] at this
    exact this
  have hY_cover' : Y ⊆ (u ∩ Y) ∪ (v ∩ Y) := by
    intro x hxY
    rcases hY_cover hxY with hxu | hxv
    · exact Or.inl ⟨hxu, hxY⟩
    · exact Or.inr ⟨hxv, hxY⟩
  have hA₀_cover : O₀ \ K₀ ⊆ (u ∩ Y) ∪ (v ∩ Y) := hA₀Y.trans hY_cover'
  have hA₁_cover : O₁ \ K₁ ⊆ (u ∩ Y) ∪ (v ∩ Y) := hA₁Y.trans hY_cover'
  obtain hA₀u | hA₀v := hA₀.subset_or_subset huY_open hvY_open huvY_disjoint hA₀_cover
  · have hO₀v : Disjoint O₀ (v ∩ Y) := by
      rw [Set.disjoint_left]
      rintro x hxO₀ ⟨hxv, hxY⟩
      have hxA₀ : x ∈ O₀ \ K₀ := by
        rw [← hO₀Y]
        exact ⟨hxO₀, hxY⟩
      exact Set.disjoint_left.1 huvY_disjoint (hA₀u hxA₀) ⟨hxv, hxY⟩
    obtain hA₁u | hA₁v := hA₁.subset_or_subset huY_open hvY_open huvY_disjoint hA₁_cover
    · have hO₁v : Disjoint O₁ (v ∩ Y) := by
        rw [Set.disjoint_left]
        rintro x hxO₁ ⟨hxv, hxY⟩
        have hxA₁ : x ∈ O₁ \ K₁ := by
          rw [← hO₁Y]
          exact ⟨hxO₁, hxY⟩
        exact Set.disjoint_left.1 huvY_disjoint (hA₁u hxA₁) ⟨hxv, hxY⟩
      have hdisjoint : Disjoint ((u ∩ Y) ∪ O₀ ∪ O₁) (v ∩ Y) :=
        (huvY_disjoint.union_left hO₀v).union_left hO₁v
      have hcover : (Set.univ : Set X) ⊆ (((u ∩ Y) ∪ O₀ ∪ O₁) ∪ (v ∩ Y)) := by
        intro x _
        by_cases hxY : x ∈ Y
        · rcases hY_cover' hxY with hx | hx
          · exact Or.inl (Or.inl (Or.inl hx))
          · exact Or.inr hx
        · have hxK : x ∈ K₀ ∪ K₁ := by
            by_contra hxK
            exact hxY hxK
          rcases hxK with hxK₀ | hxK₁
          · exact Or.inl (Or.inl (Or.inr (hK₀O₀ hxK₀)))
          · exact Or.inl (Or.inr (hK₁O₁ hxK₁))
      rcases isPreconnected_univ.subset_or_subset
          ((huY_open.union hO₀_open).union hO₁_open) hvY_open hdisjoint hcover with hleft | hright
      · exact Or.inl fun x hxY => by
          rcases hleft (mem_univ x) with (⟨hxu, -⟩ | hxO₀) | hxO₁
          · exact hxu
          · exact (hA₀u (hO₀Y ▸ ⟨hxO₀, hxY⟩)).1
          · exact (hA₁u (hO₁Y ▸ ⟨hxO₁, hxY⟩)).1
      · exact Or.inr fun x hxY => (hright (mem_univ x)).1
    · have hO₁u : Disjoint O₁ (u ∩ Y) := by
        rw [Set.disjoint_left]
        rintro x hxO₁ ⟨hxu, hxY⟩
        have hxA₁ : x ∈ O₁ \ K₁ := by
          rw [← hO₁Y]
          exact ⟨hxO₁, hxY⟩
        exact Set.disjoint_left.1 huvY_disjoint ⟨hxu, hxY⟩ (hA₁v hxA₁)
      have hdisjoint : Disjoint ((u ∩ Y) ∪ O₀) ((v ∩ Y) ∪ O₁) :=
        (huvY_disjoint.union_left hO₀v).union_right
          (hO₁u.symm.union_left hO_disjoint)
      have hcover : (Set.univ : Set X) ⊆ (((u ∩ Y) ∪ O₀) ∪ ((v ∩ Y) ∪ O₁)) := by
        intro x _
        by_cases hxY : x ∈ Y
        · rcases hY_cover' hxY with hx | hx
          · exact Or.inl (Or.inl hx)
          · exact Or.inr (Or.inl hx)
        · have hxK : x ∈ K₀ ∪ K₁ := by
            by_contra hxK
            exact hxY hxK
          rcases hxK with hxK₀ | hxK₁
          · exact Or.inl (Or.inr (hK₀O₀ hxK₀))
          · exact Or.inr (Or.inr (hK₁O₁ hxK₁))
      rcases isPreconnected_univ.subset_or_subset (huY_open.union hO₀_open)
          (hvY_open.union hO₁_open) hdisjoint hcover with hleft | hright
      · exact Or.inl fun x hxY => by
          rcases hleft (mem_univ x) with ⟨hxu, -⟩ | hxO₀
          · exact hxu
          · exact (hA₀u (hO₀Y ▸ ⟨hxO₀, hxY⟩)).1
      · exact Or.inr fun x hxY => by
          rcases hright (mem_univ x) with ⟨hxv, -⟩ | hxO₁
          · exact hxv
          · exact (hA₁v (hO₁Y ▸ ⟨hxO₁, hxY⟩)).1
  · have hO₀u : Disjoint O₀ (u ∩ Y) := by
      rw [Set.disjoint_left]
      rintro x hxO₀ ⟨hxu, hxY⟩
      have hxA₀ : x ∈ O₀ \ K₀ := by
        rw [← hO₀Y]
        exact ⟨hxO₀, hxY⟩
      exact Set.disjoint_left.1 huvY_disjoint ⟨hxu, hxY⟩ (hA₀v hxA₀)
    obtain hA₁u | hA₁v := hA₁.subset_or_subset huY_open hvY_open huvY_disjoint hA₁_cover
    · have hO₁v : Disjoint O₁ (v ∩ Y) := by
        rw [Set.disjoint_left]
        rintro x hxO₁ ⟨hxv, hxY⟩
        have hxA₁ : x ∈ O₁ \ K₁ := by
          rw [← hO₁Y]
          exact ⟨hxO₁, hxY⟩
        exact Set.disjoint_left.1 huvY_disjoint (hA₁u hxA₁) ⟨hxv, hxY⟩
      have hdisjoint : Disjoint ((u ∩ Y) ∪ O₁) ((v ∩ Y) ∪ O₀) :=
        (huvY_disjoint.union_left hO₁v).union_right
          (hO₀u.symm.union_left hO_disjoint.symm)
      have hcover : (Set.univ : Set X) ⊆ (((u ∩ Y) ∪ O₁) ∪ ((v ∩ Y) ∪ O₀)) := by
        intro x _
        by_cases hxY : x ∈ Y
        · rcases hY_cover' hxY with hx | hx
          · exact Or.inl (Or.inl hx)
          · exact Or.inr (Or.inl hx)
        · have hxK : x ∈ K₀ ∪ K₁ := by
            by_contra hxK
            exact hxY hxK
          rcases hxK with hxK₀ | hxK₁
          · exact Or.inr (Or.inr (hK₀O₀ hxK₀))
          · exact Or.inl (Or.inr (hK₁O₁ hxK₁))
      rcases isPreconnected_univ.subset_or_subset (huY_open.union hO₁_open)
          (hvY_open.union hO₀_open) hdisjoint hcover with hleft | hright
      · exact Or.inl fun x hxY => by
          rcases hleft (mem_univ x) with ⟨hxu, -⟩ | hxO₁
          · exact hxu
          · exact (hA₁u (hO₁Y ▸ ⟨hxO₁, hxY⟩)).1
      · exact Or.inr fun x hxY => by
          rcases hright (mem_univ x) with ⟨hxv, -⟩ | hxO₀
          · exact hxv
          · exact (hA₀v (hO₀Y ▸ ⟨hxO₀, hxY⟩)).1
    · have hO₁u : Disjoint O₁ (u ∩ Y) := by
        rw [Set.disjoint_left]
        rintro x hxO₁ ⟨hxu, hxY⟩
        have hxA₁ : x ∈ O₁ \ K₁ := by
          rw [← hO₁Y]
          exact ⟨hxO₁, hxY⟩
        exact Set.disjoint_left.1 huvY_disjoint ⟨hxu, hxY⟩ (hA₁v hxA₁)
      have hdisjoint : Disjoint (u ∩ Y) ((v ∩ Y) ∪ O₀ ∪ O₁) :=
        (huvY_disjoint.union_right hO₀u.symm).union_right hO₁u.symm
      have hcover : (Set.univ : Set X) ⊆ ((u ∩ Y) ∪ ((v ∩ Y) ∪ O₀ ∪ O₁)) := by
        intro x _
        by_cases hxY : x ∈ Y
        · rcases hY_cover' hxY with hx | hx
          · exact Or.inl hx
          · exact Or.inr (Or.inl (Or.inl hx))
        · have hxK : x ∈ K₀ ∪ K₁ := by
            by_contra hxK
            exact hxY hxK
          rcases hxK with hxK₀ | hxK₁
          · exact Or.inr (Or.inl (Or.inr (hK₀O₀ hxK₀)))
          · exact Or.inr (Or.inr (hK₁O₁ hxK₁))
      rcases isPreconnected_univ.subset_or_subset huY_open
          ((hvY_open.union hO₀_open).union hO₁_open) hdisjoint hcover with hleft | hright
      · exact Or.inl fun x hxY => (hleft (mem_univ x)).1
      · exact Or.inr fun x hxY => by
          rcases hright (mem_univ x) with (⟨hxv, -⟩ | hxO₀) | hxO₁
          · exact hxv
          · exact (hA₀v (hO₀Y ▸ ⟨hxO₀, hxY⟩)).1
          · exact (hA₁v (hO₁Y ▸ ⟨hxO₁, hxY⟩)).1

structure TwoDisksData (X : Type*) [TopologicalSpace X] [T2Space X]
    [ConnectedSpace X] [ChartedSpace ℂ X] where
  base : X
  radius : ℝ
  radius_pos : 0 < radius
  closedBall_subset_target :
    closedBall (chartAt ℂ base base) (4 * radius) ⊆ (chartAt ℂ base).target

namespace TwoDisksData

variable (data : TwoDisksData X)

def chart : OpenPartialHomeomorph X ℂ := chartAt ℂ data.base

def center₀ : ℂ := data.chart data.base

def center₁ : ℂ := data.center₀ + (2 * data.radius : ℝ)

def V : Set X := data.chart.source

def K₀ : Set X := data.chart.symm '' closedBall data.center₀ (data.radius / 2)

def K₁ : Set X := data.chart.symm '' closedBall data.center₁ (data.radius / 2)

def O₀ : Set X := data.chart.symm '' ball data.center₀ (3 * data.radius / 4)

def O₁ : Set X := data.chart.symm '' ball data.center₁ (3 * data.radius / 4)

def Y : Set X := (data.K₀ ∪ data.K₁)ᶜ

private theorem dist_center₀_center₁ : dist data.center₀ data.center₁ = 2 * data.radius := by
  calc
    dist data.center₀ data.center₁ = ‖((2 * data.radius : ℝ) : ℂ)‖ := by
      simp [center₁]
    _ = 2 * data.radius := by
      rw [Complex.norm_real, Real.norm_of_nonneg]
      exact mul_nonneg (by norm_num) data.radius_pos.le

private theorem closedBall_center₀_subset_target :
    closedBall data.center₀ (data.radius / 2) ⊆ data.chart.target := by
  have hsmall : closedBall data.center₀ (data.radius / 2) ⊆
      closedBall data.center₀ (4 * data.radius) :=
    closedBall_subset_closedBall (by linarith [data.radius_pos])
  exact hsmall.trans (by simpa [center₀, chart] using data.closedBall_subset_target)

private theorem closedBall_center₁_subset_target :
    closedBall data.center₁ (data.radius / 2) ⊆ data.chart.target := by
  apply Subset.trans (closedBall_subset_closedBall' (x := data.center₁) (y := data.center₀) ?_)
  · exact data.closedBall_subset_target
  · rw [dist_comm, dist_center₀_center₁]
    linarith [data.radius_pos]

private theorem ball_center₀_subset_target :
    ball data.center₀ (3 * data.radius / 4) ⊆ data.chart.target := by
  refine Subset.trans ball_subset_closedBall ?_
  have hsmall : closedBall data.center₀ (3 * data.radius / 4) ⊆
      closedBall data.center₀ (4 * data.radius) :=
    closedBall_subset_closedBall (by linarith [data.radius_pos])
  exact hsmall.trans (by simpa [center₀, chart] using data.closedBall_subset_target)

private theorem ball_center₁_subset_target :
    ball data.center₁ (3 * data.radius / 4) ⊆ data.chart.target := by
  refine Subset.trans ball_subset_closedBall ?_
  apply Subset.trans (closedBall_subset_closedBall' (x := data.center₁) (y := data.center₀) ?_)
  · exact data.closedBall_subset_target
  · rw [dist_comm, dist_center₀_center₁]
    linarith [data.radius_pos]

theorem isCompact_K₀ : IsCompact data.K₀ := by
  exact (isCompact_closedBall data.center₀ (data.radius / 2)).image_of_continuousOn
    (data.chart.continuousOn_symm.mono data.closedBall_center₀_subset_target)

theorem isCompact_K₁ : IsCompact data.K₁ := by
  exact (isCompact_closedBall data.center₁ (data.radius / 2)).image_of_continuousOn
    (data.chart.continuousOn_symm.mono data.closedBall_center₁_subset_target)

theorem K₀_subset_V : data.K₀ ⊆ data.V := by
  rintro x ⟨z, hz, rfl⟩
  exact data.chart.map_target (data.closedBall_center₀_subset_target hz)

theorem K₁_subset_V : data.K₁ ⊆ data.V := by
  rintro x ⟨z, hz, rfl⟩
  exact data.chart.map_target (data.closedBall_center₁_subset_target hz)

theorem K₀_subset_O₀ : data.K₀ ⊆ data.O₀ := by
  exact image_mono (closedBall_subset_ball (by linarith [data.radius_pos]))

theorem K₁_subset_O₁ : data.K₁ ⊆ data.O₁ := by
  exact image_mono (closedBall_subset_ball (by linarith [data.radius_pos]))

theorem disjoint_O₀_O₁ : Disjoint data.O₀ data.O₁ := by
  apply Disjoint.image
  · apply ball_disjoint_ball
    rw [data.dist_center₀_center₁]
    linarith [data.radius_pos]
  · exact data.chart.symm.injOn
  · exact data.ball_center₀_subset_target
  · exact data.ball_center₁_subset_target

theorem isOpen_O₀ : IsOpen data.O₀ := by
  exact data.chart.isOpen_image_symm_of_subset_target isOpen_ball
    data.ball_center₀_subset_target

theorem isOpen_O₁ : IsOpen data.O₁ := by
  exact data.chart.isOpen_image_symm_of_subset_target isOpen_ball
    data.ball_center₁_subset_target

private theorem image_annulus₀ :
    data.chart.symm ''
        (ball data.center₀ (3 * data.radius / 4) \ closedBall data.center₀ (data.radius / 2)) =
      data.O₀ \ data.K₀ := by
  exact (data.chart.symm.injOn.mono data.ball_center₀_subset_target).image_sdiff_subset
    (closedBall_subset_ball (by linarith [data.radius_pos]))

private theorem image_annulus₁ :
    data.chart.symm ''
        (ball data.center₁ (3 * data.radius / 4) \ closedBall data.center₁ (data.radius / 2)) =
      data.O₁ \ data.K₁ := by
  exact (data.chart.symm.injOn.mono data.ball_center₁_subset_target).image_sdiff_subset
    (closedBall_subset_ball (by linarith [data.radius_pos]))

private theorem isPathConnected_O₀_sdiff_K₀ : IsPathConnected (data.O₀ \ data.K₀) := by
  rw [← data.image_annulus₀]
  exact (isPathConnected_ball_diff_closedBall data.center₀
      (by linarith [data.radius_pos]) (by linarith [data.radius_pos])).image'
    (data.chart.continuousOn_symm.mono
      (sdiff_subset.trans data.ball_center₀_subset_target))

private theorem isPathConnected_O₁_sdiff_K₁ : IsPathConnected (data.O₁ \ data.K₁) := by
  rw [← data.image_annulus₁]
  exact (isPathConnected_ball_diff_closedBall data.center₁
      (by linarith [data.radius_pos]) (by linarith [data.radius_pos])).image'
    (data.chart.continuousOn_symm.mono
      (sdiff_subset.trans data.ball_center₁_subset_target))

theorem connectedSpace_Y : ConnectedSpace data.Y := by
  apply isConnected_iff_connectedSpace.mp
  exact isConnected_compl_union_of_annuli data.isCompact_K₀.isClosed data.isCompact_K₁.isClosed
    data.isOpen_O₀ data.isOpen_O₁ data.K₀_subset_O₀ data.K₁_subset_O₁ data.disjoint_O₀_O₁
    data.isPathConnected_O₀_sdiff_K₀.isConnected.isPreconnected
    data.isPathConnected_O₁_sdiff_K₁.isConnected.isPreconnected
    data.isPathConnected_O₀_sdiff_K₀.nonempty

theorem disjoint_K₀_K₁ : Disjoint data.K₀ data.K₁ := by
  have hballs : Disjoint (closedBall data.center₀ (data.radius / 2))
      (closedBall data.center₁ (data.radius / 2)) := by
    apply closedBall_disjoint_closedBall
    rw [data.dist_center₀_center₁]
    linarith [data.radius_pos]
  apply Set.disjoint_image_image
  intro z hz w hw hzw
  have hz_target := data.closedBall_center₀_subset_target hz
  have hw_target := data.closedBall_center₁_subset_target hw
  have : z = w := by
    rw [← data.chart.right_inv hz_target, ← data.chart.right_inv hw_target, hzw]
  subst w
  exact Set.disjoint_left.1 hballs hz hw

theorem nonempty_K₀ : data.K₀.Nonempty := by
  refine ⟨data.chart.symm data.center₀, data.center₀, ?_, rfl⟩
  exact mem_closedBall_self (by linarith [data.radius_pos])

theorem nonempty_K₁ : data.K₁.Nonempty := by
  refine ⟨data.chart.symm data.center₁, data.center₁, ?_, rfl⟩
  exact mem_closedBall_self (by linarith [data.radius_pos])

theorem nonempty_frontier_K₀ : (frontier data.K₀).Nonempty := by
  rw [nonempty_frontier_iff]
  refine ⟨data.nonempty_K₀, ?_⟩
  intro hK₀
  obtain ⟨x, hxK₁⟩ := data.nonempty_K₁
  exact Set.disjoint_left.1 data.disjoint_K₀_K₁ (hK₀ ▸ mem_univ x) hxK₁

theorem nonempty_frontier_K₁ : (frontier data.K₁).Nonempty := by
  rw [nonempty_frontier_iff]
  refine ⟨data.nonempty_K₁, ?_⟩
  intro hK₁
  obtain ⟨x, hxK₀⟩ := data.nonempty_K₀
  exact Set.disjoint_left.1 data.disjoint_K₀_K₁ hxK₀ (hK₁ ▸ mem_univ x)

theorem frontier_K₀_subset_closure_Y : frontier data.K₀ ⊆ closure data.Y := by
  intro x hx
  have hxK₀ : x ∈ data.K₀ := data.isCompact_K₀.isClosed.frontier_subset hx
  have hxO₀ : x ∈ data.O₀ := data.K₀_subset_O₀ hxK₀
  have hx_compl_closure : x ∈ closure data.K₀ᶜ := by
    apply frontier_subset_closure
    rwa [frontier_compl]
  apply closure_mono (s := data.K₀ᶜ ∩ data.O₀) (t := data.Y) ?_
    (data.isOpen_O₀.closure_inter ⟨hx_compl_closure, hxO₀⟩)
  rintro y ⟨hyK₀, hyO₀⟩ (hyK₀' | hyK₁)
  · exact hyK₀ hyK₀'
  · exact Set.disjoint_left.1 data.disjoint_O₀_O₁ hyO₀ (data.K₁_subset_O₁ hyK₁)

theorem frontier_K₁_subset_closure_Y : frontier data.K₁ ⊆ closure data.Y := by
  intro x hx
  have hxK₁ : x ∈ data.K₁ := data.isCompact_K₁.isClosed.frontier_subset hx
  have hxO₁ : x ∈ data.O₁ := data.K₁_subset_O₁ hxK₁
  have hx_compl_closure : x ∈ closure data.K₁ᶜ := by
    apply frontier_subset_closure
    rwa [frontier_compl]
  apply closure_mono (s := data.K₁ᶜ ∩ data.O₁) (t := data.Y) ?_
    (data.isOpen_O₁.closure_inter ⟨hx_compl_closure, hxO₁⟩)
  rintro y ⟨hyK₁, hyO₁⟩ (hyK₀ | hyK₁')
  · exact Set.disjoint_left.1 data.disjoint_O₀_O₁ (data.K₀_subset_O₀ hyK₀) hyO₁
  · exact hyK₁ hyK₁'

theorem isOpen_Y : IsOpen data.Y := by
  exact (data.isCompact_K₀.union data.isCompact_K₁).isClosed.isOpen_compl

theorem isOpen_V : IsOpen data.V := data.chart.open_source

theorem Y_union_V : data.Y ∪ data.V = Set.univ := by
  rw [eq_univ_iff_forall]
  intro x
  by_cases hx : x ∈ data.K₀ ∪ data.K₁
  · exact Or.inr (union_subset data.K₀_subset_V data.K₁_subset_V hx)
  · exact Or.inl hx

theorem secondCountableTopology_V : SecondCountableTopology data.V :=
  data.chart.secondCountableTopology_source

theorem exists_twoDisksData : Nonempty (TwoDisksData X) := by
  let base : X := Classical.choice (inferInstance : Nonempty X)
  obtain ⟨ε, hε, hε_target⟩ :=
    Metric.isOpen_iff.mp (chartAt ℂ base).open_target _ (mem_chart_target ℂ base)
  let radius := ε / 5
  have radius_pos : 0 < radius := by positivity
  have four_radius_lt : 4 * radius < ε := by
    dsimp [radius]
    linarith
  exact ⟨{
    base := base
    radius := radius
    radius_pos := radius_pos
    closedBall_subset_target := (closedBall_subset_ball four_radius_lt).trans hε_target
  }⟩

end TwoDisksData

end

end Submission.Rado
