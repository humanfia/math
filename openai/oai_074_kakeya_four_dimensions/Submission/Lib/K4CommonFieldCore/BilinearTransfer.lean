/- Adapted from: here:o250
Session x0877; original source Submission/Obl/k4_horizontal_wide_interval_return/BilinearTransfer.lean. -/
import Submission.Lib.K4CommonFieldCore.GridField
import Submission.Lib.K4CommonFieldCore.StateRowMenus

namespace Submission.Lib.K4CommonFieldCore

theorem floor_snap_abs_le {ω r B : ℝ} (hω : 0 < ω) (hr : |r| ≤ B) :
    |ω*(⌊r/ω⌋ : ℝ)| ≤ B+ω := by
  have heq : ω*(⌊r/ω⌋ : ℝ)=r-(r-ω*(⌊r/ω⌋ : ℝ)) := by ring
  calc _ = |r-(r-ω*(⌊r/ω⌋ : ℝ))| := congrArg abs heq
    _ ≤ |r|+|r-ω*(⌊r/ω⌋ : ℝ)| := abs_sub _ _
    _ ≤ B+ω := add_le_add hr (scaled_floor_error hω r)

theorem grid_coordinates_close {u v t z tq zq A γ δ : ℝ}
    (hA : 0 ≤ A) (hγ : 0 < γ) (hδ : 0 ≤ δ) (hgap : γ ≤ |u-v|)
    (hu : |u| ≤ A) (hv : |v| ≤ A) (ht : |t-tq| ≤ δ) (hz : |z-zq| ≤ δ) :
    |gridX u v t z-gridX u v tq zq| ≤ δ*(1+A)/γ ∧
      |gridY u v t z-gridY u v tq zq| ≤ δ*(1+A)/γ := by
  have hx : gridX u v t z-gridX u v tq zq=gridX u v (t-tq) (z-zq) := by unfold gridX; ring
  have hy : gridY u v t z-gridY u v tq zq=gridY u v (t-tq) (z-zq) := by unfold gridY; ring
  rw [hx,hy]
  exact grid_coordinates_bound hδ hA hγ hgap hu hv ht hz

theorem bilinearValue_lipschitz (β : Fin 4 → ℝ) {r s r' s' K B η : ℝ}
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hη : 0 ≤ η) (hβ : ∀ i, |β i| ≤ K)
    (_hr : |r| ≤ B) (hs : |s| ≤ B) (hr' : |r'| ≤ B) (_hs' : |s'| ≤ B)
    (hdr : |r-r'| ≤ η) (hds : |s-s'| ≤ η) :
    |bilinearValue β r s-bilinearValue β r' s'| ≤ 2*K*(1+B)*η := by
  have hprod : |r*s-r'*s'| ≤ 2*B*η := by
    have heq : r*s-r'*s'=(r-r')*s+r'*(s-s') := by ring
    rw [heq]
    calc _ ≤ |(r-r')*s|+|r'*(s-s')| := abs_add_le _ _
      _ ≤ η*B+B*η := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul hdr hs (abs_nonneg _) hη)
          (mul_le_mul hr' hds (abs_nonneg _) hB)
      _ = _ := by ring
  have heq : bilinearValue β r s-bilinearValue β r' s' =
      β 1*(r-r')+β 2*(s-s')+β 3*(r*s-r'*s') := by unfold bilinearValue; ring
  rw [heq]
  calc _ ≤ |β 1*(r-r')|+|β 2*(s-s')|+|β 3*(r*s-r'*s')| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ K*η+K*η+K*(2*B*η) := by
      simp only [abs_mul]
      exact add_le_add (add_le_add (mul_le_mul (hβ 1) hdr (abs_nonneg _) hK)
        (mul_le_mul (hβ 2) hds (abs_nonneg _) hK))
        (mul_le_mul (hβ 3) hprod (abs_nonneg _) hK)
    _ = _ := by ring

/-- A fit to the old state's snapped field bins gives a fit to the
actual original field at the actual grid coordinates. -/
theorem field_fit_of_snapped_state_fit {α : Type*}
    (b v : α → ℝ) (v₀ : ℝ) (f : α × ℝ → Fin 2 → ℝ)
    (β : Fin 4 → ℝ) {p : α × ℝ} {q : Fin 4 → ℤ}
    {u w δ ω e A γ K B E c E₁ : ℝ}
    (hδ : 0 < δ) (hω : 0 < ω) (he : 0 < e) (hA : 0 ≤ A) (hγ : 0 < γ)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hgap : γ ≤ |u-w|) (hu : |u| ≤ A) (hw : |w| ≤ A)
    (hq : fieldStateCode b v v₀ δ e f p=q) (hβ : ∀ i, |β i| ≤ K)
    (hr : |gridX u w p.2 (b p.1+p.2*(v p.1-v₀))| ≤ B)
    (hs : |gridY u w p.2 (b p.1+p.2*(v p.1-v₀))| ≤ B)
    (hr' : |stateSnapX u w δ ω q| ≤ B) (hs' : |stateSnapY u w δ ω q| ≤ B)
    (hfit : |e*(q 2 : ℝ)-bilinearValue β (stateSnapX u w δ ω q) (stateSnapY u w δ ω q)| ≤ E)
    (hfit₁ : |e*(q 3 : ℝ)-c| ≤ E₁) :
    |f p 0-bilinearValue β (gridX u w p.2 (b p.1+p.2*(v p.1-v₀)))
        (gridY u w p.2 (b p.1+p.2*(v p.1-v₀)))| ≤
      e+E+2*K*(1+B)*(δ*(1+A)/γ+ω) ∧ |f p 1-c| ≤ e+E₁ := by
  obtain ⟨ht,hz,hf₀,hf₁⟩ := field_state_freeze b v v₀ f hδ he hq
  obtain ⟨hxr,hyr⟩ := grid_coordinates_close hA hγ hδ.le hgap hu hw ht hz
  have hρ : 0 ≤ δ*(1+A)/γ+ω := by positivity
  have hxr' : |gridX u w p.2 (b p.1+p.2*(v p.1-v₀))-stateSnapX u w δ ω q| ≤
      δ*(1+A)/γ+ω := by
    exact (abs_sub_le _ (stateGridX u w δ q) _).trans
      (add_le_add hxr (scaled_floor_error hω (stateGridX u w δ q)))
  have hyr' : |gridY u w p.2 (b p.1+p.2*(v p.1-v₀))-stateSnapY u w δ ω q| ≤
      δ*(1+A)/γ+ω := by
    exact (abs_sub_le _ (stateGridY u w δ q) _).trans
      (add_le_add hyr (scaled_floor_error hω (stateGridY u w δ q)))
  have hmove := bilinearValue_lipschitz β hK hB hρ hβ hr hs hr' hs' hxr' hyr'
  constructor
  · calc _ ≤ |f p 0-e*(q 2 : ℝ)|+
          |e*(q 2 : ℝ)-bilinearValue β (stateSnapX u w δ ω q) (stateSnapY u w δ ω q)|+
          |bilinearValue β (stateSnapX u w δ ω q) (stateSnapY u w δ ω q)-
            bilinearValue β (gridX u w p.2 (b p.1+p.2*(v p.1-v₀)))
              (gridY u w p.2 (b p.1+p.2*(v p.1-v₀)))| :=
          (abs_sub_le _ _ _).trans (add_le_add
            (abs_sub_le _ (e*(q 2 : ℝ)) _) le_rfl)
      _ ≤ _ := add_le_add (add_le_add hf₀ hfit) (by simpa only [abs_sub_comm] using hmove)
  · exact (abs_sub_le (f p 1) (e*(q 3 : ℝ)) c).trans (add_le_add hf₁ hfit₁)

end Submission.Lib.K4CommonFieldCore
