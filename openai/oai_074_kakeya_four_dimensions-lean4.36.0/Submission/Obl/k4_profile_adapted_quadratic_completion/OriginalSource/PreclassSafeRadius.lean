import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.PreclassNumerics

/-! The genuine safe native grid is manufactured from full original-reference Remez bounds. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

def preclassDiscriminantConstant : ℝ := Classical.choose exists_prepared_discriminant_coefficient_bound
def preclassCoreConstant : ℝ := Classical.choose exists_actual_native_core_constant

def preclassSafeRadiusConstant : ℝ :=
  max 729 (max (3 * preclassDiscriminantConstant * 96 ^ 6) (18 * preclassCoreConstant))

theorem preclassSafeRadiusConstant_pos : 0 < preclassSafeRadiusConstant :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 729) (le_max_left _ _)

section Actual

variable {d : ProblemData} {S η : ℝ} (hd : d.Valid S η) {k : ℕ}
    {m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df 2 α e H)
    {τ loss : ℝ} {U : Finset ℝ}

include hd hp ha in
set_option maxRecDepth 4096 in
/-- Every counted point of every positive low-curvature prepared pair lies in
its actual stable native grid core. Only one uniform scalar envelope is needed. -/
theorem PreparedDensitySource.actual_safe_cores_from_envelope (hloss : 0 < loss)
    (q : PreparedDensitySource d k p a H m α S τ
      (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss) U)
    {Henv : ℝ} (hH : preclassSafeRadiusConstant ≤ Henv) (hm : 0 < m)
    (hmH : 64 * (m : ℝ) ≤ Henv) (hκH : p.κ ≤ Henv) (hαH : d.N k ^ α ≤ Henv)
    (hlossH : d.N k ^ loss ≤ Henv) (hτH : d.N k ^ τ ≤ Henv)
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α))
    (hrL : p.r (p.lev b.1) ≤ d.L) (hb : q.packetLaw b.2 b.1 univ ≠ 0)
    (hlow : originalLowCurvature p (d.N k) (d.B k) b.1) :
    ∀ z ∈ p.counted b.1, gridLabel ((Henv ^ 100)⁻¹)
      (unitBasePoint p b.1 (hp.chart b.1).1 (zero_lt_one.trans_le hp.one_le_slack) z) ∈
        nativeSafeCoreMenu (unitNativeTest p b.1 (d.B k (p.world b.1)) (p.test b.1))
          ((Henv ^ 100)⁻¹) := by
  have hH729 : 729 ≤ Henv := (le_max_left _ _).trans hH
  have hH0 : 0 < Henv := by linarith
  have hH1 : 1 ≤ Henv := by linarith
  have hCd := (Classical.choose_spec exists_prepared_discriminant_coefficient_bound).1
  have hCs := (Classical.choose_spec exists_actual_native_core_constant).1
  have hCdH : 3 * preclassDiscriminantConstant * 96 ^ 6 ≤ Henv :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hH)
  have hCsH : 18 * preclassCoreConstant ≤ Henv :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hH)
  have hN : 0 < d.N k := by linarith [hd.1 k]
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hv : 0 < (Henv ^ 14)⁻¹ := by positivity
  have hv1 : (Henv ^ 14)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hH1)
  have hbudget := nativeEntry_volume_budget hN hp.one_le_slack hm (by linarith) hmH hκH hαH hlossH hτH
  have hcoeff : ∀ n, |(unitNativeDiscriminant p b.1 (d.B k (p.world b.1))).coeff n| ≤ Henv ^ 90 := by
    intro n
    exact ((Classical.choose_spec exists_prepared_discriminant_coefficient_bound).2 hd hp ha hloss hv hv1 q b hrL hb hbudget n).trans
      (nativeEntry_discriminant_height hCd.le hH1 hκ.le hκH hCdH)
  obtain ⟨hr,hr32,hrad⟩ := nativeEntry_radius_budget hCs (by linarith) hκ hκH hCsH
  obtain ⟨Mν,Dν,hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  have hB := ((hdata k).2.2.2.1 (p.world b.1)).2.1
  exact (Classical.choose_spec exists_actual_native_core_constant).2 hp b.1 hB hlow (Henv ^ 90) ((Henv ^ 100)⁻¹) (by positivity) hr hr32 hcoeff hrad

end Actual
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
