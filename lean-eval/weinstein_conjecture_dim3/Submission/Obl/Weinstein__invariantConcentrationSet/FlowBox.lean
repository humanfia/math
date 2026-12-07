import Submission.Lib.MonopoleVortices

/-! # Concentration in a flow box -/

namespace Submission.Obl.Weinstein__invariantConcentrationSet

open Filter Set Submission.Lib.MonopoleVortices
open scoped Topology

variable {M : Type*} [TopologicalSpace M]

/-- Each neighborhood eventually contains a point of the indicated sublevel. -/
def concentrationSet (l : Filter ℕ) (m : ℕ → M → ℝ) (a : ℝ) : Set M :=
  {x | ∀ U ∈ 𝓝 x, ∀ᶠ n in l, ∃ p ∈ U, m n p ≤ a}

theorem isClosed_concentrationSet (l : Filter ℕ) (m : ℕ → M → ℝ) (a : ℝ) :
    IsClosed (concentrationSet l m a) := by
  apply closure_subset_iff_isClosed.mp
  intro x hx U hU
  obtain ⟨y, hyU, hy⟩ := mem_closure_iff_nhds.mp hx
    {y | U ∈ 𝓝 y} (eventually_mem_nhds_iff.mpr hU)
  exact hy U hyU

/-- The chosen witnesses of the representation and control hypotheses at one point. -/
structure FlowBox (φ : Flow ℝ M) (m : ℕ → M → ℝ) (x : M) where
  τ : ℝ
  pos : 0 < τ
  f : ℕ → BoxSpace → ℂ
  e : OpenPartialHomeomorph BoxSpace M
  source : box ⊆ e.source
  center : e (0, 0) = x
  flow_eq : ∀ p ∈ box, e p = φ (τ * p.1) (e (0, p.2))
  modulus : ∀ n p, p ∈ box → ‖f n p‖ = m n (e p)
  timeControl : TimeControl f
  diskControl : DiskControl (fun n z => f n (0, z))

variable {φ : Flow ℝ M} {m : ℕ → M → ℝ} {x : M} {l : Filter ℕ}

lemma innerDisk_subset_disk : innerDisk ⊆ disk :=
  Metric.ball_subset_ball (by norm_num)

lemma zero_mem_innerDisk : (0 : ℂ) ∈ innerDisk :=
  Metric.mem_ball_self (by norm_num)

lemma mem_box_of_mem_disk {s : ℝ} {z : ℂ} (hs : |s| < 1 / 2) (hz : z ∈ disk) :
    (s, z) ∈ box := by
  obtain ⟨hs₁, hs₂⟩ := abs_lt.mp hs
  exact ⟨⟨by linarith, by linarith⟩, Metric.ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1) hz⟩

namespace FlowBox

variable (B : FlowBox φ m x)

lemma small_times {η : ℝ} (hη : 0 < η) :
    ∀ᶠ s : ℝ in 𝓝 0, |s| < 1 / 2 ∧
      ∀ n z, z ∈ disk → ‖B.f n (s, z) - B.f n (0, z)‖ ≤ η := by
  obtain ⟨K, hK, hvar⟩ := B.timeControl.2
  have hball := Metric.ball_mem_nhds (0 : ℝ) (lt_min (by norm_num : (0 : ℝ) < 1/2)
    (div_pos hη hK))
  filter_upwards [hball] with s hs
  simp only [Metric.mem_ball, Real.dist_eq, sub_zero, lt_min_iff] at hs
  refine ⟨hs.1, fun n z hz => (hvar n s z hs.1 hz).trans ?_⟩
  simpa [mul_comm] using ((lt_div_iff₀ hK).mp hs.2).le

/-- Project a nearby sublevel point onto the central slice. The increase in its
modulus can be made smaller than any prescribed positive margin. -/
lemma project_sublevel {z₀ : ℂ} (hz₀ : z₀ ∈ innerDisk) {a b : ℝ} (hab : a < b)
    (hx : B.e (0, z₀) ∈ concentrationSet l m a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∃ z ∈ innerDisk, dist z z₀ < ε ∧ ‖B.f n (0, z)‖ ≤ b := by
  let T := {s : ℝ | |s| < 1 / 2 ∧
    ∀ n z, z ∈ disk → ‖B.f n (s, z) - B.f n (0, z)‖ ≤ b - a}
  have hT : T ∈ 𝓝 0 := B.small_times (sub_pos.mpr hab)
  have hV : innerDisk ∩ Metric.ball z₀ ε ∈ 𝓝 z₀ :=
    inter_mem (Metric.isOpen_ball.mem_nhds hz₀) (Metric.ball_mem_nhds _ hε)
  have hsrc := B.source (mem_box_of_mem_disk (s := 0) (by norm_num) (innerDisk_subset_disk hz₀))
  filter_upwards [hx _ (B.e.image_mem_nhds hsrc (prod_mem_nhds hT hV))] with n hn
  obtain ⟨_, ⟨⟨s, z⟩, ⟨hs, hz⟩, rfl⟩, hlow⟩ := hn
  have hzd := innerDisk_subset_disk hz.1
  have hmod := B.modulus n (s,z) (mem_box_of_mem_disk hs.1 hzd)
  have hnorm := norm_le_norm_add_norm_sub (B.f n (s,z)) (B.f n (0,z))
  have hdiff := hs.2 n z hzd
  exact ⟨z, hz.1, hz.2, by linarith⟩

/-- Stability of the transverse zeros applies to the entire time slice as a
perturbation. Zeros there approach the point with transverse coordinate zero. -/
lemma slice_concentrates (hl : l ≤ atTop) {a : ℝ} (ha : a < 1)
    (hx : x ∈ concentrationSet l m a) {s : ℝ} (hs : |s| < 1 / 2)
    (hvar : ∀ n z, z ∈ disk → ‖B.f n (s, z) - B.f n (0, z)‖ ≤ 1 / 4) :
    B.e (s, 0) ∈ concentrationSet l m 0 := by
  intro U hU
  have hs₀ := mem_box_of_mem_disk hs (innerDisk_subset_disk zero_mem_innerDisk)
  have hmap : ContinuousAt (fun z : ℂ => B.e (s, z)) 0 :=
    (B.e.continuousAt (B.source hs₀)).comp (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨ε, hε, hUε⟩ := Metric.mem_nhds_iff.mp (hmap.preimage_mem_nhds hU)
  let b := (a + 1) / 2
  have hab : a < b := by dsimp [b]; linarith
  have hb : b < 1 := by dsimp [b]; linarith
  have hlow := B.project_sublevel zero_mem_innerDisk hab (by rwa [B.center]) (half_pos hε)
  have hstable := (B.diskControl.2 (1 - b) (sub_pos.mpr hb) (ε/2) (half_pos hε)).filter_mono hl
  filter_upwards [hlow, hstable] with n hn hn'
  obtain ⟨z, hz, hzε, hnz⟩ := hn
  have hcont : ContinuousOn (fun w : ℂ => B.f n (s, w)) disk :=
    (B.timeControl.1 n).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hw => mem_box_of_mem_disk hs hw)
  obtain ⟨w, hw, hwε, hwzero⟩ :=
    hn' z hz (by simpa using hnz) _ hcont (hvar n)
  refine ⟨B.e (s,w), hUε ?_, ?_⟩
  · exact (dist_triangle w z 0).trans_lt (by linarith)
  · rw [← B.modulus n _ (mem_box_of_mem_disk hs hw), hwzero, norm_zero]

include B in
/-- A persistent deficit at the center forces nearby zeros for short flow times. -/
lemma propagate (hl : l ≤ atTop) {a : ℝ} (ha : a < 1) (hx : x ∈ concentrationSet l m a) :
    ∀ᶠ t in 𝓝 (0 : ℝ), φ t x ∈ concentrationSet l m 0 := by
  have ht : Tendsto (fun t : ℝ => t / B.τ) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_id.div_const B.τ).continuousAt (x := 0)).tendsto
  filter_upwards [ht.eventually (B.small_times (by norm_num : (0 : ℝ) < 1 / 4))] with t hs
  have hbox := mem_box_of_mem_disk hs.1 (innerDisk_subset_disk zero_mem_innerDisk)
  have htime : B.τ * (t / B.τ) = t := by field_simp [B.pos.ne']
  simpa only [B.flow_eq _ hbox, htime, B.center] using B.slice_concentrates hl ha hx hs.1 hs.2

end FlowBox

end Submission.Obl.Weinstein__invariantConcentrationSet
