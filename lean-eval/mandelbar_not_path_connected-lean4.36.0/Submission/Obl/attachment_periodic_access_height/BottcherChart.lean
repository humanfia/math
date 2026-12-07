import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.BottcherJoint

-- v4.36 port: noncomputable section
noncomputable section


/-!
# The Böttcher chart of `f_c` on `{w | green c 0 < green c w}`

`bott c w = (rpsi c w⁻¹)⁻¹`. It is a holomorphic bijection of
`bdom c = {w | green c 0 < green c w}` onto `{z | exp (green c 0) < ‖z‖}` with
`‖bott c w‖ = exp (green c w)`, `bott c (f_c w) = conj (bott c w) ^ 2` and
`bott c w / w → 1` at infinity, and it is jointly continuous in `(c, w)`.
For `c` in the Mandelbar set `bdom c` is the whole escaping set and the target is `{1 < ‖z‖}`.
-/

open Complex Filter Topology Set Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
open Submission.Obl.root_parabolic_basin_boettcher (reciprocalMap reciprocalMap_eq_inv)

namespace Submission.Obl.attachment_periodic_access_height

/-! ### The image of the reciprocal map -/

/-- A compact sublevel set of the reciprocal domain. -/
def rhull (c : ℂ) (g : ℝ) : Set ℂ := {u | u = 0 ∨ (u ≠ 0 ∧ g ≤ green c u⁻¹)}

lemma rhull_subset_rdom {c : ℂ} {g : ℝ} (hg : green c 0 < g) : rhull c g ⊆ rdom c := by
  rintro u (rfl | ⟨hu0, hu⟩)
  · exact zero_mem_rdom c
  · exact Or.inr ⟨hu0, by linarith⟩

lemma continuous_green_left (c : ℂ) : Continuous (fun w => green c w) := by
  have : (fun w => green c w) = (fun p : ℂ × ℂ => green p.1 p.2) ∘ (fun w => (c, w)) := rfl
  rw [this]
  exact continuous_green.comp (continuous_const.prodMk continuous_id)

lemma isClosed_rhull (c : ℂ) (g : ℝ) : IsClosed (rhull c g) := by
  apply isClosed_of_closure_subset
  intro u hu
  by_cases hu0 : u = 0
  · exact Or.inl hu0
  refine Or.inr ⟨hu0, ?_⟩
  by_contra hlt
  push Not at hlt
  have hcont : ContinuousAt (fun v : ℂ => green c v⁻¹) u :=
    (continuous_green_left c).continuousAt.comp (continuousAt_inv₀ hu0)
  have hev : ∀ᶠ v in 𝓝 u, green c v⁻¹ < g ∧ v ≠ 0 :=
    (hcont.eventually (gt_mem_nhds hlt)).and
      (isOpen_ne.mem_nhds (show u ∈ {y : ℂ | y ≠ 0} from hu0))
  obtain ⟨v, hv1, hv2⟩ := mem_closure_iff_nhds.mp hu _ hev
  rcases hv2 with h | ⟨_, h⟩
  · exact hv1.2 h
  · linarith [hv1.1]

lemma isBounded_rhull {c : ℂ} {g : ℝ} (hg : green c 0 < g) :
    Bornology.IsBounded (rhull c g) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    ((continuous_green_left c).continuousAt.eventually (gt_mem_nhds hg) :
      ∀ᶠ w in 𝓝 (0 : ℂ), green c w < g)
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨δ⁻¹, fun u hu => ?_⟩
  rcases hu with rfl | ⟨hu0, hu⟩
  · simp [inv_nonneg.mpr hδ.le]
  rw [mem_closedBall_zero_iff]
  by_contra hlt
  push Not at hlt
  have : u⁻¹ ∈ ball (0 : ℂ) δ := by
    rw [mem_ball_zero_iff, norm_inv]
    exact (inv_lt_comm₀ (norm_pos_iff.mpr hu0) hδ).mpr hlt
  have := hball this
  simp only [mem_ofPred_eq] at this
  linarith

lemma isCompact_rhull {c : ℂ} {g : ℝ} (hg : green c 0 < g) : IsCompact (rhull c g) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_rhull c g) (isBounded_rhull hg)

lemma continuousOn_rpsi_left (c : ℂ) : ContinuousOn (rpsi c) (rdom c) :=
  (differentiableOn_rpsi c).continuousOn

lemma exists_ne_zero_mem_rdom (c : ℂ) : ∃ u ∈ rdom c, u ≠ 0 := by
  refine ⟨Real.exp (-tlev c 0) / 2, ball_tlev_subset_rdom c ?_, ?_⟩
  · rw [mem_ball_zero_iff, Complex.norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Complex.norm_two]
    linarith [Real.exp_pos (-tlev c 0)]
  · exact div_ne_zero (by exact_mod_cast (Real.exp_pos _).ne') two_ne_zero

theorem image_rpsi (c : ℂ) : rpsi c '' rdom c = ball 0 (Real.exp (-green c 0)) := by
  apply subset_antisymm
  · rintro _ ⟨u, hu, rfl⟩
    rw [mem_ball_zero_iff]
    by_cases hu0 : u = 0
    · subst hu0; rw [rpsi_zero, norm_zero]; exact Real.exp_pos _
    rw [norm_rpsi hu hu0, Real.exp_lt_exp]
    rcases hu with h | ⟨_, h⟩
    · exact absurd h hu0
    · linarith
  -- the image is open
  have han : AnalyticOnNhd ℂ (rpsi c) (rdom c) :=
    (differentiableOn_rpsi c).analyticOnNhd (isOpen_rdom c)
  have hopen : IsOpen (rpsi c '' rdom c) := by
    rcases han.is_constant_or_isOpen (isPreconnected_rdom c) with ⟨w, hw⟩ | h
    · exfalso
      obtain ⟨u, hu, hu0⟩ := exists_ne_zero_mem_rdom c
      have h1 := hw 0 (zero_mem_rdom c)
      have h2 := hw u hu
      rw [rpsi_zero] at h1
      exact rpsi_ne_zero hu hu0 (h2.trans h1.symm)
    · exact h _ le_rfl (isOpen_rdom c)
  apply (convex_ball (0 : ℂ) _).isPreconnected.subset_of_closure_inter_subset hopen
  · exact ⟨0, mem_ball_self (Real.exp_pos _), 0, zero_mem_rdom c, rpsi_zero c⟩
  intro z ⟨hzcl, hzB⟩
  by_cases hz0 : z = 0
  · exact ⟨0, zero_mem_rdom c, by rw [rpsi_zero, hz0]⟩
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  set g := -Real.log ‖z‖
  have hzB' : ‖z‖ < Real.exp (-green c 0) := mem_ball_zero_iff.mp hzB
  have hg : green c 0 < g := by
    have := Real.log_lt_log hzpos hzB'
    rw [Real.log_exp] at this
    simp only [g]; linarith
  set g' := (g + green c 0) / 2
  have hg' : green c 0 < g' := by simp only [g']; linarith
  have hzW : z ∈ ball (0 : ℂ) (Real.exp (-g')) := by
    rw [mem_ball_zero_iff]
    have : ‖z‖ = Real.exp (-g) := by simp only [g, neg_neg, Real.exp_log hzpos]
    rw [this, Real.exp_lt_exp]
    simp only [g']; linarith
  have hsub : ball (0 : ℂ) (Real.exp (-g')) ∩ rpsi c '' rdom c ⊆ rpsi c '' rhull c g' := by
    rintro _ ⟨hW, u, hu, rfl⟩
    refine ⟨u, ?_, rfl⟩
    by_cases hu0 : u = 0
    · exact Or.inl hu0
    refine Or.inr ⟨hu0, ?_⟩
    have := mem_ball_zero_iff.mp hW
    rw [norm_rpsi hu hu0, Real.exp_lt_exp] at this
    linarith
  have hcpt : IsCompact (rpsi c '' rhull c g') :=
    (isCompact_rhull hg').image_of_continuousOn
      ((continuousOn_rpsi_left c).mono (rhull_subset_rdom hg'))
  have hz : z ∈ closure (ball (0 : ℂ) (Real.exp (-g')) ∩ rpsi c '' rdom c) :=
    isOpen_ball.inter_closure ⟨hzW, hzcl⟩
  have := closure_mono hsub hz
  rw [hcpt.isClosed.closure_eq] at this
  exact image_mono (rhull_subset_rdom hg') this

/-! ### The chart in the dynamical plane -/

/-- The Böttcher coordinate of `f_c` in the plane. -/
noncomputable def bott (c w : ℂ) : ℂ := (rpsi c w⁻¹)⁻¹

/-- Its domain `{w | green c 0 < green c w}`. -/
def bdom (c : ℂ) : Set ℂ := {w | green c 0 < green c w}

lemma ne_zero_of_mem_bdom {c w : ℂ} (hw : w ∈ bdom c) : w ≠ 0 := by
  rintro rfl; exact lt_irrefl (green c 0) hw

lemma inv_mem_rdom_of_mem_bdom {c w : ℂ} (hw : w ∈ bdom c) : w⁻¹ ∈ rdom c :=
  Or.inr ⟨inv_ne_zero (ne_zero_of_mem_bdom hw), by rw [inv_inv]; exact hw⟩

lemma mem_bdom_of_inv_mem_rdom {c u : ℂ} (hu : u ∈ rdom c) (hu0 : u ≠ 0) : u⁻¹ ∈ bdom c := by
  rcases hu with h | ⟨_, h⟩
  · exact absurd h hu0
  · exact h

lemma isOpen_bdom (c : ℂ) : IsOpen (bdom c) :=
  isOpen_lt continuous_const (continuous_green_left c)

lemma mem_bdom_iff_escapes {c w : ℂ} (hc : c ∈ Mandelbar) :
    w ∈ bdom c ↔ ¬ ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M := by
  have h0 : green c 0 = 0 := (mem_mandelbar_iff_green c).mp hc
  rw [← green_pos_iff]
  simp [bdom, h0]

lemma bott_ne_zero {c w : ℂ} (hw : w ∈ bdom c) : bott c w ≠ 0 :=
  inv_ne_zero (rpsi_ne_zero (inv_mem_rdom_of_mem_bdom hw) (inv_ne_zero (ne_zero_of_mem_bdom hw)))

theorem norm_bott {c w : ℂ} (hw : w ∈ bdom c) : ‖bott c w‖ = Real.exp (green c w) := by
  unfold bott
  rw [norm_inv, norm_rpsi (inv_mem_rdom_of_mem_bdom hw) (inv_ne_zero (ne_zero_of_mem_bdom hw)),
    inv_inv, Real.exp_neg, inv_inv]

lemma tantibar_mem_bdom {c w : ℂ} (hw : w ∈ bdom c) : Tantibar c w ∈ bdom c := by
  show green c 0 < green c (Tantibar c w)
  rw [green_tantibar]
  have := green_nonneg c 0
  have : green c 0 < green c w := hw
  linarith

/-- The Böttcher equation in the plane. -/
theorem bott_tantibar {c w : ℂ} (hw : w ∈ bdom c) :
    bott c (Tantibar c w) = conj (bott c w) ^ 2 := by
  have hu := inv_mem_rdom_of_mem_bdom hw
  have hw0 := ne_zero_of_mem_bdom hw
  have hT : Tantibar c w ≠ 0 := ne_zero_of_mem_bdom (tantibar_mem_bdom hw)
  have h := rpsi_reciprocalMap hu
  rw [reciprocalMap_eq_inv (inv_ne_zero hw0), inv_inv] at h
  unfold bott
  rw [h, map_inv₀, inv_pow]

theorem differentiableOn_bott (c : ℂ) : DifferentiableOn ℂ (bott c) (bdom c) := by
  intro w hw
  have hw0 := ne_zero_of_mem_bdom hw
  have hu := inv_mem_rdom_of_mem_bdom hw
  have hd : DifferentiableAt ℂ (rpsi c) w⁻¹ :=
    (differentiableOn_rpsi c _ hu).differentiableAt ((isOpen_rdom c).mem_nhds hu)
  exact ((hd.comp w (differentiableAt_inv hw0)).inv (rpsi_ne_zero hu (inv_ne_zero hw0)))
    |>.differentiableWithinAt

theorem injOn_bott (c : ℂ) : InjOn (bott c) (bdom c) := by
  intro w₁ h₁ w₂ h₂ he
  have := injOn_rpsi c (inv_mem_rdom_of_mem_bdom h₁) (inv_mem_rdom_of_mem_bdom h₂)
    (inv_injective he)
  exact inv_injective this

theorem image_bott (c : ℂ) : bott c '' bdom c = {z | Real.exp (green c 0) < ‖z‖} := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    show Real.exp (green c 0) < ‖bott c w‖
    rw [norm_bott hw, Real.exp_lt_exp]; exact hw
  · intro hz
    have hz' : Real.exp (green c 0) < ‖z‖ := hz
    have hz0 : z ≠ 0 := by
      intro h; rw [h, norm_zero] at hz'; linarith [Real.exp_pos (green c 0)]
    have hmem : z⁻¹ ∈ ball (0 : ℂ) (Real.exp (-green c 0)) := by
      rw [mem_ball_zero_iff, norm_inv, Real.exp_neg]
      exact inv_strictAnti₀ (Real.exp_pos _) hz'
    rw [← image_rpsi c] at hmem
    obtain ⟨u, hu, hue⟩ := hmem
    have hu0 : u ≠ 0 := by
      rintro rfl; rw [rpsi_zero] at hue; exact inv_ne_zero hz0 hue.symm
    refine ⟨u⁻¹, mem_bdom_of_inv_mem_rdom hu hu0, ?_⟩
    unfold bott
    rw [inv_inv, hue, inv_inv]

/-- The Böttcher chart of `f_c`. -/
theorem exists_bott_chart (c : ℂ) :
    ∃ b : OpenPartialHomeomorph ℂ ℂ, b.source = bdom c ∧
      b.target = {z | Real.exp (green c 0) < ‖z‖} ∧ (∀ w, b w = bott c w) ∧
      AnalyticOnNhd ℂ (fun w => b w) b.source ∧ AnalyticOnNhd ℂ (fun z => b.symm z) b.target := by
  obtain ⟨e, hs, ht, he, ha, has⟩ :=
    Submission.Obl.characteristic_basin_antiquadratic_cover.analytic_chart_of_injOn
      (isOpen_bdom c) (differentiableOn_bott c) (injOn_bott c)
  exact ⟨e, hs, ht.trans (image_bott c), he, ha, has⟩

/-- The canonical Böttcher chart. -/
noncomputable def bchart (c : ℂ) : OpenPartialHomeomorph ℂ ℂ :=
  Classical.choose (exists_bott_chart c)

lemma bchart_spec (c : ℂ) :
    (bchart c).source = bdom c ∧ (bchart c).target = {z | Real.exp (green c 0) < ‖z‖} ∧
      (∀ w, bchart c w = bott c w) ∧ AnalyticOnNhd ℂ (fun w => bchart c w) (bchart c).source ∧
      AnalyticOnNhd ℂ (fun z => (bchart c).symm z) (bchart c).target :=
  Classical.choose_spec (exists_bott_chart c)

/-- Normalization at infinity. -/
theorem tendsto_bott_div (c : ℂ) :
    Tendsto (fun w => bott c w / w) (cocompact ℂ) (𝓝 1) := by
  have hk : ContinuousAt (rkappa c) 0 :=
    ((rbott_rkappa c).diff 0 (zero_mem_rdom c)).continuousWithinAt.continuousAt
      ((isOpen_rdom c).mem_nhds (zero_mem_rdom c))
  have h1 : Tendsto (fun w : ℂ => w⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have h2 : Tendsto (fun w : ℂ => (rkappa c w⁻¹)⁻¹) (cocompact ℂ) (𝓝 1) := by
    have := (hk.tendsto.comp h1).inv₀ (by rw [(rbott_rkappa c).at_zero]; exact one_ne_zero)
    rwa [(rbott_rkappa c).at_zero, inv_one] at this
  refine h2.congr' ?_
  filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with w hw
  have hw0 : w ≠ 0 := hw
  unfold bott rpsi
  by_cases hk0 : rkappa c w⁻¹ = 0
  · simp [hk0]
  · field_simp

/-- Joint continuity of the Böttcher coordinate. -/
theorem continuousOn_bott_joint :
    ContinuousOn (fun p : ℂ × ℂ => bott p.1 p.2) {p | p.2 ∈ bdom p.1} := by
  intro p hp
  have hw0 := ne_zero_of_mem_bdom hp
  have hu := inv_mem_rdom_of_mem_bdom hp
  have hpair : ContinuousAt (fun q : ℂ × ℂ => (q.1, q.2⁻¹)) p :=
    continuous_fst.continuousAt.prodMk (continuous_snd.continuousAt.inv₀ hw0)
  have hpsi : ContinuousAt (fun q : ℂ × ℂ => rpsi q.1 q.2⁻¹) p :=
    ContinuousAt.comp (g := fun q : ℂ × ℂ => rpsi q.1 q.2) (f := fun q : ℂ × ℂ => (q.1, q.2⁻¹))
      (continuousOn_rpsi.continuousAt (isOpen_rdomSet.mem_nhds hu)) hpair
  exact (hpsi.inv₀ (rpsi_ne_zero hu (inv_ne_zero hw0))).continuousWithinAt

lemma isOpen_bdomSet : IsOpen {p : ℂ × ℂ | p.2 ∈ bdom p.1} := by
  have : {p : ℂ × ℂ | p.2 ∈ bdom p.1} = {p : ℂ × ℂ | green p.1 0 < green p.1 p.2} := rfl
  rw [this]
  exact isOpen_lt (continuous_green_zero.comp continuous_fst) continuous_green

end Submission.Obl.attachment_periodic_access_height
