import Submission.Obl.qsec_c1_isotopy_of_clean_crossing.Assembly
import Submission.Obl.qsec_c1_isotopy_of_clean_crossing.BoxAverage
import Submission.Seed.Quadrisecant.C1Family

open LeanEval.KnotTheory.Quadrisecant
open Submission.Seed.Quadrisecant
open scoped RealInnerProductSpace

namespace Submission.Obl.qsec_c1_isotopy_of_clean_crossing

/-- A local positive projection of increments survives box averaging. -/
theorem boxAverage_deriv_projection {f : ℝ → Space} (hf : Continuous f)
    {x ρ μ ε u : ℝ} {v : Space} (hε : 0 < ε) (hερ : ε ≤ ρ / 2)
    (hu : u ∈ Set.Icc (x - ρ / 2) (x + ρ / 2))
    (hcone : ∀ a b : ℝ, x - ρ ≤ a → a ≤ b → b ≤ x + ρ →
      μ * (b - a) ≤ ⟪v, f b - f a⟫) :
    μ ≤ ⟪v, deriv (boxAverage ε f) u⟫ := by
  have hε' : 0 < 2 * ε := by positivity
  have hc := hcone (u - ε) (u + ε) (by linarith [hu.1]) (by linarith)
    (by linarith [hu.2])
  rw [show u + ε - (u - ε) = 2 * ε by ring] at hc
  rw [deriv_boxAverage hf, inner_smul_right]
  calc
    μ = (2 * ε)⁻¹ * (μ * (2 * ε)) := by field_simp
    _ ≤ (2 * ε)⁻¹ * ⟪v, f (u + ε) - f (u - ε)⟫ :=
      mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr hε'.le)

/-- Locally separated parameters remain separated after averaging. -/
theorem boxAverage_ne_of_local_cone {f : ℝ → Space} (hf : Continuous f)
    {ρ μ ε a b : ℝ} (hμ : 0 < μ) (hε : 0 < ε) (hερ : ε ≤ ρ / 2)
    (hab : a < b) (hnear : b - a ≤ ρ / 2)
    (hcone : ∃ v : Space, ∀ u z : ℝ, a - ρ ≤ u → u ≤ z → z ≤ a + ρ →
      μ * (z - u) ≤ ⟪v, f z - f u⟫) :
    boxAverage ε f a ≠ boxAverage ε f b := by
  obtain ⟨v, hv⟩ := hcone
  let φ : ℝ → ℝ := fun t => ⟪v, boxAverage ε f t⟫
  have hφ (t : ℝ) : HasDerivAt φ ⟪v, deriv (boxAverage ε f) t⟫ t :=
    (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t
      ((differentiable_boxAverage hf ε) t).hasDerivAt
  have hinc : μ * (b - a) ≤ φ b - φ a := by
    apply (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv
      (fun t _ => (hφ t).continuousAt.continuousWithinAt)
      (fun t _ => (hφ t).differentiableAt.differentiableWithinAt)
    · intro u hu
      rw [(hφ u).deriv]
      rw [interior_Icc] at hu
      apply boxAverage_deriv_projection hf hε hερ ?_ hv
      constructor <;> linarith [hu.1, hu.2]
    · exact ⟨le_rfl, hab.le⟩
    · exact ⟨hab.le, le_rfl⟩
    · exact hab.le
  intro heq
  have hsame : φ b - φ a = 0 := by simp [φ, heq]
  rw [hsame] at hinc
  exact (not_le_of_gt (mul_pos hμ (sub_pos.mpr hab))) hinc

/-- A uniform increment-cone condition and compact separation make all sufficiently narrow
box averages regular periodic embeddings. -/
theorem exists_regular_boxAverage_family (F : ℝ → ℝ → Space)
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hslices : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Function.Periodic (fun t : ℝ => F t s) period ∧
      Set.InjOn (fun t : ℝ => F t s) (Set.Ico (0 : ℝ) period))
    (ρ μ : ℝ) (hρ : 0 < ρ) (hμ : 0 < μ)
    (hcone : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : ℝ,
      ∃ v : Space, ∀ a b : ℝ, x - ρ ≤ a → a ≤ b → b ≤ x + ρ →
        μ * (b - a) ≤ ⟪v, F b s - F a s⟫) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      FamilyData (fun t s => boxAverage ε (fun u => F u s) t) := by
  let R : ℝ := min (ρ / 2) (period / 4)
  have hR : 0 < R := lt_min (half_pos hρ) (div_pos period_pos (by norm_num))
  have hRρ : R ≤ ρ / 2 := min_le_left _ _
  have hRP : R ≤ period / 4 := min_le_right _ _
  obtain ⟨η, hη, hsep⟩ := uniform_periodic_pair_separation F period R
    period_pos hR hRP hF.continuousOn hslices
  obtain ⟨r, hr, hrP, hvar⟩ := uniform_strip_variation_radius F period (η / 4)
    period_pos (by positivity) hF.continuousOn
  refine ⟨min (ρ / 2) r, lt_min (half_pos hρ) hr, fun ε hε hε₀ => ?_⟩
  have hερ : ε ≤ ρ / 2 := (lt_of_lt_of_le hε₀ (min_le_left _ _)).le
  have hεr : ε ≤ r := (lt_of_lt_of_le hε₀ (min_le_right _ _)).le
  have hcont (s : ℝ) : Continuous (fun t => F t s) :=
    hF.comp (continuous_id.prodMk continuous_const)
  have hclose (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
      (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) period) :
      ‖boxAverage ε (fun u => F u s) x - F x s‖ ≤ η / 4 := by
    apply norm_boxAverage_sub_le (hcont s) hε
    intro u hu
    have hdist : |u - x| ≤ r := by rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
    exact (hvar s hs x hx u hdist u Set.right_mem_uIcc).le
  refine ⟨continuous_boxAverage_family hF ε,
    fun s => differentiable_boxAverage (hcont s) ε,
    continuous_deriv_boxAverage_family hF ε, ?_⟩
  intro s hs
  let g : ℝ → Space := boxAverage ε (fun u => F u s)
  have hgp : Function.Periodic g period := periodic_boxAverage (hslices s hs).1 ε
  have hnear : ∀ a b : ℝ, a < b → b - a ≤ R → g a ≠ g b := by
    intro a b hab hba
    exact boxAverage_ne_of_local_cone (hcont s) hμ hε hερ hab
      (hba.trans hRρ) (hcone s hs a)
  refine ⟨hgp, ?_, ?_⟩
  · have hordered : ∀ a ∈ Set.Ico (0 : ℝ) period,
        ∀ b ∈ Set.Ico (0 : ℝ) period, a < b → g a ≠ g b := by
      intro a ha b hb hab heq
      by_cases hnear' : b - a ≤ R
      · exact hnear a b hab hnear' heq
      · by_cases hseam : period - (b - a) ≤ R
        · have hlt : b - period < a := by linarith [ha.1, hb.2]
          have hne := hnear (b - period) a hlt (by linarith)
          apply hne
          rw [show g (b - period) = g b by
            simpa only [sub_add_cancel] using (hgp (b - period)).symm]
          exact heq.symm
        · have hfar := hsep s hs a (Set.Ico_subset_Icc_self ha)
            b (Set.Ico_subset_Icc_self hb)
            (by rw [abs_of_neg (sub_neg.mpr hab)]; linarith)
            (by rw [abs_of_neg (sub_neg.mpr hab)]; linarith)
          have htri : ‖F a s - F b s‖ ≤
              ‖g a - F a s‖ + ‖g b - F b s‖ := by
            calc
              ‖F a s - F b s‖ ≤ ‖F a s - g a‖ + ‖g a - F b s‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
              _ = ‖g a - F a s‖ + ‖g b - F b s‖ := by rw [norm_sub_rev, heq]
          have hca := hclose s hs a (Set.Ico_subset_Icc_self ha)
          have hcb := hclose s hs b (Set.Ico_subset_Icc_self hb)
          change ‖g a - F a s‖ ≤ η / 4 at hca
          change ‖g b - F b s‖ ≤ η / 4 at hcb
          linarith
    intro a ha b hb heq
    rcases lt_trichotomy a b with hab | hab | hab
    · exact (hordered a ha b hb hab heq).elim
    · exact hab
    · exact (hordered b hb a ha hab heq.symm).elim
  · intro t ht
    obtain ⟨v, hv⟩ := hcone s hs t
    have hproj := boxAverage_deriv_projection (hcont s) hε hερ
      (show t ∈ Set.Icc (t - ρ / 2) (t + ρ / 2) by constructor <;> linarith) hv
    change deriv g t = 0 at ht
    change μ ≤ ⟪v, deriv g t⟫ at hproj
    rw [ht, inner_zero_right] at hproj
    exact (not_le_of_gt hμ) hproj

/-- Strip continuity suffices: clamp time before averaging, and retain the exact averaged
endpoint curves. -/
theorem exists_boxAverage_isotopic (F : ℝ → ℝ → Space)
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2)
      {p : ℝ × ℝ | p.2 ∈ Set.Icc (0 : ℝ) 1})
    (hslices : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Function.Periodic (fun t : ℝ => F t s) period ∧
      Set.InjOn (fun t : ℝ => F t s) (Set.Ico (0 : ℝ) period))
    (ρ μ : ℝ) (hρ : 0 < ρ) (hμ : 0 < μ)
    (hcone : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : ℝ,
      ∃ v : Space, ∀ a b : ℝ, x - ρ ≤ a → a ≤ b → b ≤ x + ρ →
        μ * (b - a) ≤ ⟪v, F b s - F a s⟫) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      C1Isotopic (boxAverage ε (fun t => F t 0)) (boxAverage ε (fun t => F t 1)) := by
  let c : ℝ → ℝ := fun s => max 0 (min 1 s)
  have hc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  have hcI (s : ℝ) : c s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  let Fc : ℝ → ℝ → Space := fun t s => F t (c s)
  have hFc : Continuous (fun p : ℝ × ℝ => Fc p.1 p.2) :=
    hF.comp_continuous (continuous_fst.prodMk (hc.comp continuous_snd)) (fun p => hcI p.2)
  obtain ⟨ε₀, hε₀, hgood⟩ := exists_regular_boxAverage_family Fc hFc
    (fun s _ => hslices (c s) (hcI s)) ρ μ hρ hμ (fun s _ x => hcone (c s) (hcI s) x)
  refine ⟨ε₀, hε₀, fun ε hε hεlt => ?_⟩
  refine ⟨fun t s => boxAverage ε (fun u => Fc u s) t, hgood ε hε hεlt, ?_, ?_⟩
  · intro t
    simp [Fc, c]
  · intro t
    simp [Fc, c]

end Submission.Obl.qsec_c1_isotopy_of_clean_crossing
