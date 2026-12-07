import Submission.Port.RealIrreducible
import Submission.Obl.root_essential_loop_component_classification.Boettcher
import Submission.Obl.root_essential_loop_component_classification.Combinatorics
import Submission.Obl.root_essential_loop_component_classification.Sectors_Extra

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Sectors bounded by two rays landing at a common point, via winding numbers

Fix `p` and two angles `α < β ≤ α + 1` whose rays land at `p`. For `r > 0` let `C r` be the
closed curve: down the ray of angle `α` from potential `r` to `p` (continuous at `p` by
landing), up the ray of angle `β` from `p` to potential `r`, then back along the equipotential
of potential `r` from angle `β` down to angle `α` (through the arc `(α, β)`, clockwise).
For `w` off the two closed rays, `secInd c b p α β w` is minus the winding number of `C r`
around `w`, for any `r` larger than the potential of `w` (independent of `r` by homotopy);
it is the indicator of the sector of angles `(α, β)`.

Suggested facts to build (on top of path lifting through `exp`,
`Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts`, or the seed's
`Submission.Seed.MandelbrotConnected.Winding`):
* argument change `Δ(γ, w)` of a path `γ : ℝ → ℂ` avoiding `w` on `[a, b]`; additive under
  concatenation, negated by reversal, `Δ(γ·δ) = Δγ + Δδ` for products, `Δ(conj ∘ γ) = conj Δγ`,
  locally constant in `w` for closed curves, `0` for `w` in the unbounded component.
* Ω-points with angle in `(α, β)` / outside: compare `C r` with the curve `C' r` closed through
  the other arc; `C r - C' r` is the full equipotential, of winding `1` around points of
  potential `< r` (homotopic through equipotentials to a large circle since `b w / w → 1`);
  a point whose outward ray avoids the curve has winding `0`.
* `0/1` values off the rays: every component of the complement of `C r` meets `Ω`
  (a bounded open subset of `interior (Kset c)` cannot have boundary `⊆ {p}`).
* `f`-identities: `f ∘ C r = C' (2r)` for the image angles (exact reparametrisation using
  `tantibar_Bpt`), and `f v - f w = conj ((v - w) (v + w))` gives
  `wind (f ∘ C, f w) = -(wind (C, w) + wind (C, -w))`; for a long arc the image curve is the
  image-sector curve plus one full equipotential.
-/

open Complex Filter Topology Set
open scoped ComplexConjugate

namespace Submission.Obl.root_essential_loop_component_classification

open LeanEval.ComplexAnalysis

variable {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}

/-- The closed ray of angle `α`, together with its landing point `p`. -/
def rayCl (b : OpenPartialHomeomorph ℂ ℂ) (p : ℂ) (α : ℝ) : Set ℂ :=
  insert p {w | ∃ ρ : ℝ, 0 < ρ ∧ w = Bpt b ρ α}

/-- The sector indicator: `1` on the sector of angles `(α, β)` at `p`, `0` off it
(off the two closed rays). Defined as minus a winding number. -/
noncomputable def secInd (c : ℂ) (b : OpenPartialHomeomorph ℂ ℂ) (p : ℂ) (α β : ℝ) (w : ℂ) :
    ℤ := - SectorsAux.windN (fun t => SectorsAux.secC b p α β (SectorsAux.rad b w) t - w) 0 3

namespace SectorsAux

theorem rayCl_eq_rayS (b : OpenPartialHomeomorph ℂ ℂ) (p : ℂ) (α : ℝ) :
    rayCl b p α = rayS b p α := rfl

section

variable (hB : BoettcherHyp c b) {p : ℂ} {α β : ℝ} (hα : RayLands b α p) (hβ : RayLands b β p)
  (hαβ : α < β) (hβα : β ≤ α + 1)
include hB hα hβ hαβ hβα

theorem secInd_Bpt_eq_one_aux {ρ φ : ℝ} (hρ : 0 < ρ) (hφ : ∃ n : ℤ, α < φ + n ∧ φ + n < β) :
    secInd c b p α β (Bpt b ρ φ) = 1 := by
  obtain ⟨n, h1, h2⟩ := hφ
  rw [← Bpt_add_int ρ φ n]
  unfold secInd
  have := argCh_secC_inside hB hα hβ hαβ hβα (rad_pos b _) hρ (lt_rad_Bpt hB hρ (φ + n)) h1 h2
  rw [windN_eq_of_argCh (n := -1) (by rw [this]; push_cast; ring)]
  norm_num

theorem secInd_Bpt_eq_zero_aux {ρ φ : ℝ} (hρ : 0 < ρ) (hφ : ∃ n : ℤ, β < φ + n ∧ φ + n < α + 1) :
    secInd c b p α β (Bpt b ρ φ) = 0 := by
  obtain ⟨n, h1, h2⟩ := hφ
  rw [← Bpt_add_int ρ φ n]
  unfold secInd
  have := argCh_secC_outside hB hα hβ (rad_pos b (Bpt b ρ (φ + n))) hαβ.le hρ h1 h2
  rw [windN_eq_of_argCh (n := 0) (by rw [this]; simp)]
  norm_num

theorem secInd_zero_or_one_aux {w : ℂ} (hw : w ∉ rayCl b p α ∪ rayCl b p β) :
    secInd c b p α β w = 0 ∨ secInd c b p α β w = 1 := by
  have hw2 : w ∉ rayS b p α ∪ rayS b p β := hw
  have hr : 0 < rad b w := rad_pos b w
  have hwP := not_mem_potGe_rad hB w
  have hp : p ∈ Kset c := rayLands_mem_Kset hB hα
  have hγ := continuous_secC hB hα hβ hr
  have hK := isCompact_range_secC hB hα hβ hr
  have hab := secC_zero_eq_three (b := b) (p := p) (α := α) (β := β) hr
  have hwγ : w ∉ range (secC b p α β (rad b w)) := by
    rintro ⟨t, ht⟩; exact secC_ne hw2 hwP t (by rw [ht, sub_self])
  set γ := secC b p α β (rad b w) with hγdef
  set n := windN (fun t => γ t - w) 0 3 with hn
  suffices h : n = 0 ∨ n = -1 by
    unfold secInd
    rw [← hγdef, ← hn]
    rcases h with h | h
    · left; rw [h]; rfl
    · right; rw [h]; rfl
  by_contra hcon
  have hn0 : n ≠ 0 := fun h => hcon (Or.inl h)
  have hn1 : n ≠ -1 := fun h => hcon (Or.inr h)
  set V : Set ℂ := {z | z ∉ range γ ∧ windN (fun t => γ t - z) 0 3 = n} with hV
  have hVopen : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hz1, hz2⟩
    have hnot : z ∉ closure (range γ) := by rw [hK.isClosed.closure_eq]; exact hz1
    filter_upwards [argCh_sub_eventually hγ hnot hab, hK.isClosed.isOpen_compl.mem_nhds hz1]
      with z' h1 h2
    refine ⟨h2, ?_⟩
    rw [← hz2]; simp only [windN]; rw [h1]
  have hwV : w ∈ V := ⟨hwγ, rfl⟩
  have hVK : V ⊆ Kset c := by
    rintro z ⟨hz1, hz2⟩
    by_contra hzK
    obtain ⟨ρ, hρ, φ, rfl⟩ := exists_Bpt_eq hB hzK
    rcases windN_secC_Bpt hB hα hβ hαβ hβα hr hρ hz1 with h | h
    · exact hn0 (hz2 ▸ h)
    · exact hn1 (hz2 ▸ h)
  have hclK : closure V ⊆ Kset c := (isClosed_Kset c).closure_subset_iff.mpr hVK
  have hfront : ∀ z ∈ closure V, z ≠ p → z ∈ V := by
    intro z hz hzp
    by_contra hzV
    by_cases hzγ : z ∈ range γ
    · obtain ⟨t, rfl⟩ := hzγ
      have hzK := hclK hz
      rcases secC_cases (b := b) (p := p) hr hαβ.le t with h | ⟨ρ', hρ', -, h | h⟩ |
          ⟨φ, -, -, h⟩
      · exact hzp h
      · exact Bpt_not_mem_Kset hB hρ' α (h ▸ hzK)
      · exact Bpt_not_mem_Kset hB hρ' β (h ▸ hzK)
      · exact Bpt_not_mem_Kset hB hr φ (h ▸ hzK)
    · have hz2 : windN (fun t => γ t - z) 0 3 ≠ n := fun h => hzV ⟨hzγ, h⟩
      have hnot : z ∉ closure (range γ) := by rw [hK.isClosed.closure_eq]; exact hzγ
      have hev := argCh_sub_eventually hγ hnot hab
      rw [mem_closure_iff_nhds] at hz
      obtain ⟨z', hz'1, hz'2⟩ := hz _ hev
      apply hz2
      rw [← hz'2.2]
      simp only [windN]
      rw [hz'1]
  have hconn : IsPreconnected ({p}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) p).isPreconnected
  obtain ⟨M, hM⟩ := (isBounded_Kset c).exists_norm_le
  set z₀ : ℂ := ((max M ‖p‖ + 1 : ℝ) : ℂ) with hz₀
  have hz₀norm : ‖z₀‖ = max M ‖p‖ + 1 := by
    rw [hz₀, Complex.norm_real, Real.norm_eq_abs, abs_of_pos]
    have := le_max_right M ‖p‖
    linarith [norm_nonneg p]
  have hz₀V : z₀ ∉ closure V := by
    intro h
    have := hM _ (hclK h)
    rw [hz₀norm] at this
    linarith [le_max_left M ‖p‖]
  have hz₀p : z₀ ≠ p := by
    intro h
    have : ‖z₀‖ = ‖p‖ := by rw [h]
    rw [hz₀norm] at this
    linarith [le_max_right M ‖p‖]
  have hwp : w ≠ p := fun h => hw (Or.inl (by rw [h]; exact mem_insert p _))
  obtain ⟨x, hx1, hx2, hx3⟩ := hconn V (closure V)ᶜ hVopen isClosed_closure.isOpen_compl
    (fun z hz => by
      by_cases h : z ∈ closure V
      · exact Or.inl (hfront z h hz)
      · exact Or.inr h)
    ⟨w, hwp, hwV⟩ ⟨z₀, hz₀p, hz₀V⟩
  exact hx3 (subset_closure hx2)

theorem secInd_eventuallyEq_aux {w : ℂ} (hw : w ∉ rayCl b p α ∪ rayCl b p β) :
    ∀ᶠ w' in 𝓝 w, secInd c b p α β w' = secInd c b p α β w := by
  have hw2 : w ∉ rayS b p α ∪ rayS b p β := hw
  have hr : 0 < rad b w := rad_pos b w
  have hwP := not_mem_potGe_rad hB w
  have hγ := continuous_secC hB hα hβ hr
  have hK := isCompact_range_secC hB hα hβ hr
  have hab := secC_zero_eq_three (b := b) (p := p) (α := α) (β := β) hr
  have hnot : w ∉ closure (range (secC b p α β (rad b w))) := by
    rw [hK.isClosed.closure_eq]
    rintro ⟨t, ht⟩; exact secC_ne hw2 hwP t (by rw [ht, sub_self])
  have hev := argCh_sub_eventually hγ hnot hab
  have hopen1 : ∀ᶠ w' in 𝓝 w, w' ∉ rayS b p α ∪ rayS b p β :=
    ((isClosed_rayS hB hα).union (isClosed_rayS hB hβ)).isOpen_compl.mem_nhds hw2
  have hopen2 : ∀ᶠ w' in 𝓝 w, w' ∉ potGe b (rad b w) :=
    (isClosed_potGe hB hr).isOpen_compl.mem_nhds hwP
  filter_upwards [hev, hopen1, hopen2] with w' h1 h2 h3
  unfold secInd
  rw [windN_secC_eq hB hα hβ (rad_pos b w') hr h2 (not_mem_potGe_rad hB w') h3]
  simp only [windN]
  rw [h1]

theorem secInd_tantibar_short_aux (h : β - α < 1 / 2) {w : ℂ}
    (hw : w ∉ rayCl b p α ∪ rayCl b p β) (hw' : -w ∉ rayCl b p α ∪ rayCl b p β) :
    secInd c b (Tantibar c p) (-2 * β) (-2 * α) (Tantibar c w) =
      secInd c b p α β w + secInd c b p α β (-w) := by
  have hw2 : w ∉ rayS b p α ∪ rayS b p β := hw
  have hw2' : -w ∉ rayS b p α ∪ rayS b p β := hw'
  set R := max (rad b w) (rad b (-w)) with hRdef
  have hR : 0 < R := lt_of_lt_of_le (rad_pos b w) (le_max_left _ _)
  have h2R : 0 < 2 * R := by positivity
  have hwR : w ∉ potGe b R := fun h => not_mem_potGe_rad hB w (potGe_mono (le_max_left _ _) h)
  have hwR' : -w ∉ potGe b R := fun h =>
    not_mem_potGe_rad hB (-w) (potGe_mono (le_max_right _ _) h)
  have hα' := rayLands_tantibar hB hα
  have hβ' := rayLands_tantibar hB hβ
  have hW : Tantibar c w ∉ rayS b (Tantibar c p) (-2 * β) ∪ rayS b (Tantibar c p) (-2 * α) := by
    rintro (h1 | h1)
    · exact tantibar_not_mem_rayS hB (fun h => hw2 (Or.inr h)) (fun h => hw2' (Or.inr h)) h1
    · exact tantibar_not_mem_rayS hB (fun h => hw2 (Or.inl h)) (fun h => hw2' (Or.inl h)) h1
  have hWP : Tantibar c w ∉ potGe b (2 * R) := tantibar_not_mem_potGe hB hR hwR hwR'
  have core := argCh_secC_tantibar hB hα hβ hR hw2 hw2' hwR hwR'
  have swap := argCh_secC_swap hB hβ' hα' h2R hW hWP
  have key : windN (fun t => secC b (Tantibar c p) (-2 * β) (-2 * α) (2 * R) t - Tantibar c w)
      0 3 = windN (fun t => secC b p α β R t - w) 0 3 +
        windN (fun t => secC b p α β R t - -w) 0 3 := by
    apply windN_eq_of_argCh
    have := swap
    rw [core] at this
    linear_combination this
  unfold secInd
  rw [windN_secC_eq hB hβ' hα' (rad_pos b _) h2R hW (not_mem_potGe_rad hB _) hWP, key,
    windN_secC_eq hB hα hβ (rad_pos b w) hR hw2 (not_mem_potGe_rad hB w) hwR,
    windN_secC_eq hB hα hβ (rad_pos b (-w)) hR hw2' (not_mem_potGe_rad hB (-w)) hwR']
  ring

theorem secInd_tantibar_long_aux (h : 1 / 2 < β - α) {w : ℂ}
    (hw : w ∉ rayCl b p α ∪ rayCl b p β) (hw' : -w ∉ rayCl b p α ∪ rayCl b p β) :
    secInd c b (Tantibar c p) (-2 * β) (-2 * α - 1) (Tantibar c w) =
      secInd c b p α β w + secInd c b p α β (-w) - 1 := by
  have hw2 : w ∉ rayS b p α ∪ rayS b p β := hw
  have hw2' : -w ∉ rayS b p α ∪ rayS b p β := hw'
  set R := max (rad b w) (rad b (-w)) with hRdef
  have hR : 0 < R := lt_of_lt_of_le (rad_pos b w) (le_max_left _ _)
  have h2R : 0 < 2 * R := by positivity
  have hwR : w ∉ potGe b R := fun h => not_mem_potGe_rad hB w (potGe_mono (le_max_left _ _) h)
  have hwR' : -w ∉ potGe b R := fun h =>
    not_mem_potGe_rad hB (-w) (potGe_mono (le_max_right _ _) h)
  have hα' := rayLands_tantibar hB hα
  have hβ' := rayLands_tantibar hB hβ
  have hm1 : (-2 * α - 1 : ℝ) = -2 * α + ((-1 : ℤ) : ℝ) := by push_cast; ring
  have hα'' : RayLands b (-2 * α - 1) (Tantibar c p) := by
    rw [hm1]; exact rayLands_add_int hα' (-1)
  have hrS : rayS b (Tantibar c p) (-2 * α - 1) = rayS b (Tantibar c p) (-2 * α) := by
    rw [hm1]; exact rayS_add_int _ _ _
  have hrP : rayPt b (Tantibar c p) (-2 * α - 1) = rayPt b (Tantibar c p) (-2 * α) := by
    rw [hm1]; exact rayPt_add_int _ _ _
  have hW : Tantibar c w ∉ rayS b (Tantibar c p) (-2 * β) ∪ rayS b (Tantibar c p) (-2 * α) := by
    rintro (h1 | h1)
    · exact tantibar_not_mem_rayS hB (fun h => hw2 (Or.inr h)) (fun h => hw2' (Or.inr h)) h1
    · exact tantibar_not_mem_rayS hB (fun h => hw2 (Or.inl h)) (fun h => hw2' (Or.inl h)) h1
  have hW'' : Tantibar c w ∉ rayS b (Tantibar c p) (-2 * β) ∪
      rayS b (Tantibar c p) (-2 * α - 1) := by rw [hrS]; exact hW
  have hWα : Tantibar c w ∉ rayS b (Tantibar c p) (-2 * α) ∪ rayS b (Tantibar c p) (-2 * β) := by
    rwa [union_comm]
  have hWP : Tantibar c w ∉ potGe b (2 * R) := tantibar_not_mem_potGe hB hR hwR hwR'
  have core := argCh_secC_tantibar hB hα hβ hR hw2 hw2' hwR hwR'
  have d1 := argCh_secC hB hβ' hα'' h2R hW'' hWP
  have d2 := argCh_secC hB hα' hβ' h2R hWα hWP
  have ft := argCh_equi_full hB h2R hWP (-2 * α - 1)
  rw [show -2 * α - 1 + 1 = -2 * α by ring] at ft
  have hadd := argCh_add (fun φ => Bpt b (2 * R) φ - Tantibar c w) (-2 * β) (-2 * α - 1) (-2 * α)
  have hsw := argCh_swap (fun φ => Bpt b (2 * R) φ - Tantibar c w) (-2 * α) (-2 * β)
  rw [hrP] at d1
  have key : windN (fun t => secC b (Tantibar c p) (-2 * β) (-2 * α - 1) (2 * R) t -
      Tantibar c w) 0 3 = windN (fun t => secC b p α β R t - w) 0 3 +
        windN (fun t => secC b p α β R t - -w) 0 3 + 1 := by
    apply windN_eq_of_argCh
    rw [d1]
    rw [d2] at core
    push_cast at core ⊢
    linear_combination -core - hadd + ft - hsw
  unfold secInd
  rw [windN_secC_eq hB hβ' hα'' (rad_pos b _) h2R hW'' (not_mem_potGe_rad hB _) hWP, key,
    windN_secC_eq hB hα hβ (rad_pos b w) hR hw2 (not_mem_potGe_rad hB w) hwR,
    windN_secC_eq hB hα hβ (rad_pos b (-w)) hR hw2' (not_mem_potGe_rad hB (-w)) hwR']
  ring

theorem secInd_half_aux (h : β - α = 1 / 2) {w : ℂ}
    (hw : w ∉ rayCl b p α ∪ rayCl b p β) (hw' : -w ∉ rayCl b p α ∪ rayCl b p β) :
    secInd c b p α β w + secInd c b p α β (-w) = 1 := by
  have hw2 : w ∉ rayS b p α ∪ rayS b p β := hw
  have hw2' : -w ∉ rayS b p α ∪ rayS b p β := hw'
  set R := max (rad b w) (rad b (-w)) with hRdef
  have hR : 0 < R := lt_of_lt_of_le (rad_pos b w) (le_max_left _ _)
  have h2R : 0 < 2 * R := by positivity
  have hwR : w ∉ potGe b R := fun h => not_mem_potGe_rad hB w (potGe_mono (le_max_left _ _) h)
  have hwR' : -w ∉ potGe b R := fun h =>
    not_mem_potGe_rad hB (-w) (potGe_mono (le_max_right _ _) h)
  have hα' := rayLands_tantibar hB hα
  have hβ' := rayLands_tantibar hB hβ
  have hWα : Tantibar c w ∉ rayS b (Tantibar c p) (-2 * α) ∪ rayS b (Tantibar c p) (-2 * β) := by
    rintro (h1 | h1)
    · exact tantibar_not_mem_rayS hB (fun h => hw2 (Or.inl h)) (fun h => hw2' (Or.inl h)) h1
    · exact tantibar_not_mem_rayS hB (fun h => hw2 (Or.inr h)) (fun h => hw2' (Or.inr h)) h1
  have hWP : Tantibar c w ∉ potGe b (2 * R) := tantibar_not_mem_potGe hB hR hwR hwR'
  have core := argCh_secC_tantibar hB hα hβ hR hw2 hw2' hwR hwR'
  have d2 := argCh_secC hB hα' hβ' h2R hWα hWP
  have hab : -2 * α = -2 * β + 1 := by linarith
  have hrP : rayPt b (Tantibar c p) (-2 * α) = rayPt b (Tantibar c p) (-2 * β) := by
    rw [hab, rayPt_add_one]
  have ft := argCh_equi_full hB h2R hWP (-2 * β)
  rw [← hab] at ft
  have hsw := argCh_swap (fun φ => Bpt b (2 * R) φ - Tantibar c w) (-2 * α) (-2 * β)
  rw [hrP] at d2
  have k1 : windN (fun t => secC b (Tantibar c p) (-2 * α) (-2 * β) (2 * R) t - Tantibar c w)
      0 3 = 1 := by
    apply windN_eq_of_argCh
    rw [d2]
    push_cast
    linear_combination ft - hsw
  have k2 : windN (fun t => secC b (Tantibar c p) (-2 * α) (-2 * β) (2 * R) t - Tantibar c w)
      0 3 = -(windN (fun t => secC b p α β R t - w) 0 3 +
        windN (fun t => secC b p α β R t - -w) 0 3) := by
    apply windN_eq_of_argCh
    rw [core]; push_cast; ring
  unfold secInd
  rw [windN_secC_eq hB hα hβ (rad_pos b w) hR hw2 (not_mem_potGe_rad hB w) hwR,
    windN_secC_eq hB hα hβ (rad_pos b (-w)) hR hw2' (not_mem_potGe_rad hB (-w)) hwR']
  linarith [k1.symm.trans k2]

end

theorem isClosed_rayCl_aux (hB : BoettcherHyp c b) {p : ℂ} {α : ℝ} (hα : RayLands b α p) :
    IsClosed (rayCl b p α) :=
  isClosed_rayS hB hα

theorem isPreconnected_rayCl_aux (hB : BoettcherHyp c b) {p : ℂ} {α : ℝ} (hα : RayLands b α p) :
    IsPreconnected (rayCl b p α) :=
  isPreconnected_rayS hB hα

theorem rayCl_add_int_aux (p : ℂ) (α : ℝ) (n : ℤ) : rayCl b p (α + n) = rayCl b p α :=
  rayS_add_int p α n

/-- The sectors of a finite star partition the complement of the star. -/
theorem sum_secInd_aux (hB : BoettcherHyp c b) {p : ℂ} (L : Finset (ZMod 1023)) (hL : L.Nonempty)
    (hland : ∀ s ∈ L, RayLands b ((s.val : ℝ) / 1023) p) {w : ℂ}
    (hw : ∀ s ∈ L, w ∉ rayCl b p ((s.val : ℝ) / 1023)) :
    ∑ s ∈ L, secInd c b p ((s.val : ℝ) / 1023) (((s.val : ℝ) + gap L s) / 1023) w = 1 := by
  have hr : 0 < rad b w := rad_pos b w
  have hwP : w ∉ potGe b (rad b w) := not_mem_potGe_rad hB w
  have hθ' : ∀ s : ZMod 1023, ((s.val : ℝ) + gap L s) / 1023 =
      ((next L s).val : ℝ) / 1023 + (((s.val + gap L s) / 1023 : ℕ) : ℤ) := by
    intro s
    have h1 := Nat.mod_add_div (s.val + gap L s) 1023
    rw [← val_next] at h1
    have h2 : ((s.val : ℝ) + gap L s) =
        ((next L s).val : ℝ) + 1023 * (((s.val + gap L s) / 1023 : ℕ) : ℝ) := by
      exact_mod_cast h1.symm
    rw [h2, Int.cast_natCast]; ring
  have hland' : ∀ s ∈ L, RayLands b (((s.val : ℝ) + gap L s) / 1023) p := by
    intro s hs; rw [hθ' s]; exact rayLands_add_int (hland _ (next_mem hs)) _
  have hwS : ∀ s ∈ L,
      w ∉ rayS b p ((s.val : ℝ) / 1023) ∪ rayS b p (((s.val : ℝ) + gap L s) / 1023) := by
    intro s hs
    rw [hθ' s, rayS_add_int]
    rintro (h | h)
    · exact hw s hs h
    · exact hw _ (next_mem hs) h
  obtain ⟨F, hF, hFe⟩ := exists_log_real ((continuous_Bpt_angle hB hr).sub continuous_const)
    (Bpt_sub_ne hwP)
  have hE : ∀ a a', argCh (fun φ => Bpt b (rad b w) φ - w) a a' = F a' - F a :=
    fun a a' => argCh_eq hF hFe a a'
  have hF1 : ∀ φ, F (φ + 1) = F φ + 2 * Real.pi * I := by
    intro φ
    have := argCh_equi_full hB hr hwP φ
    rw [hE] at this
    linear_combination this
  have hFk : ∀ (n : ℕ) (φ : ℝ), F (φ + n) = F φ + n * (2 * Real.pi * I) := by
    intro n
    induction n with
    | zero => intro φ; simp
    | succ n ih =>
      intro φ
      rw [show φ + ((n + 1 : ℕ) : ℝ) = (φ + n) + 1 by push_cast; ring, hF1, ih]
      push_cast; ring
  have harc : ∀ s ∈ L, argCh (fun t => secC b p ((s.val : ℝ) / 1023)
      (((s.val : ℝ) + gap L s) / 1023) (rad b w) t - w) 0 3 =
      (argCh (fun ρ => rayPt b p (((next L s).val : ℝ) / 1023) ρ - w) 0 (rad b w) -
          F (((next L s).val : ℝ) / 1023)) -
        (argCh (fun ρ => rayPt b p ((s.val : ℝ) / 1023) ρ - w) 0 (rad b w) -
          F ((s.val : ℝ) / 1023)) -
        (((s.val + gap L s) / 1023 : ℕ) : ℂ) * (2 * Real.pi * I) := by
    intro s hs
    rw [argCh_secC hB (hland s hs) (hland' s hs) hr (hwS s hs) hwP, hE, hθ' s, rayPt_add_int,
      show ((((s.val + gap L s) / 1023 : ℕ) : ℤ) : ℝ) = (((s.val + gap L s) / 1023 : ℕ) : ℝ) by
        push_cast; rfl, hFk]
    ring
  have hsum_k : ∑ s ∈ L, (s.val + gap L s) / 1023 = 1 := by
    have h1 : ∑ s ∈ L, (s.val + gap L s) =
        ∑ s ∈ L, ((next L s).val + 1023 * ((s.val + gap L s) / 1023)) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [val_next]
      exact (Nat.mod_add_div _ _).symm
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_gap hL,
      sum_next (fun s => s.val), ← Finset.mul_sum] at h1
    omega
  have htotal : ∑ s ∈ L, argCh (fun t => secC b p ((s.val : ℝ) / 1023)
      (((s.val : ℝ) + gap L s) / 1023) (rad b w) t - w) 0 3 = -(2 * Real.pi * I) := by
    rw [Finset.sum_congr rfl harc, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      sum_next (fun s => argCh (fun ρ => rayPt b p ((s.val : ℝ) / 1023) ρ - w) 0 (rad b w) -
        F ((s.val : ℝ) / 1023)), ← Finset.sum_mul]
    rw [show ∑ s ∈ L, (((s.val + gap L s) / 1023 : ℕ) : ℂ) =
      ((∑ s ∈ L, (s.val + gap L s) / 1023 : ℕ) : ℂ) by push_cast; rfl, hsum_k]
    simp
  have hwind : ∀ s ∈ L, argCh (fun t => secC b p ((s.val : ℝ) / 1023)
      (((s.val : ℝ) + gap L s) / 1023) (rad b w) t - w) 0 3 =
      (windN (fun t => secC b p ((s.val : ℝ) / 1023)
        (((s.val : ℝ) + gap L s) / 1023) (rad b w) t - w) 0 3 : ℂ) * (2 * Real.pi * I) :=
    fun s hs => argCh_eq_windN
      ((continuous_secC hB (hland s hs) (hland' s hs) hr).sub continuous_const)
      (secC_ne (hwS s hs) hwP) (by simp only [Pi.sub_apply]; rw [secC_zero_eq_three hr])
  have hsumw : ∑ s ∈ L, windN (fun t => secC b p ((s.val : ℝ) / 1023)
      (((s.val : ℝ) + gap L s) / 1023) (rad b w) t - w) 0 3 = -1 := by
    have h := htotal
    rw [Finset.sum_congr rfl hwind, ← Finset.sum_mul] at h
    have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, I_ne_zero]
    have : ((∑ s ∈ L, windN (fun t => secC b p ((s.val : ℝ) / 1023)
        (((s.val : ℝ) + gap L s) / 1023) (rad b w) t - w) 0 3 : ℤ) : ℂ) = -1 := by
      push_cast
      apply mul_right_cancel₀ h2pi
      rw [h]; ring
    exact_mod_cast this
  unfold secInd
  rw [Finset.sum_neg_distrib, hsumw]
  norm_num

end SectorsAux

section

variable (hB : BoettcherHyp c b) {p : ℂ} {α β : ℝ} (hα : RayLands b α p) (hβ : RayLands b β p)
  (hαβ : α < β) (hβα : β ≤ α + 1)
include hB hα hβ hαβ hβα

theorem secInd_Bpt_eq_one {ρ φ : ℝ} (hρ : 0 < ρ) (hφ : ∃ n : ℤ, α < φ + n ∧ φ + n < β) :
    secInd c b p α β (Bpt b ρ φ) = 1 :=
  SectorsAux.secInd_Bpt_eq_one_aux hB hα hβ hαβ hβα hρ hφ

theorem secInd_Bpt_eq_zero {ρ φ : ℝ} (hρ : 0 < ρ) (hφ : ∃ n : ℤ, β < φ + n ∧ φ + n < α + 1) :
    secInd c b p α β (Bpt b ρ φ) = 0 :=
  SectorsAux.secInd_Bpt_eq_zero_aux hB hα hβ hαβ hβα hρ hφ

theorem secInd_zero_or_one {w : ℂ} (hw : w ∉ rayCl b p α ∪ rayCl b p β) :
    secInd c b p α β w = 0 ∨ secInd c b p α β w = 1 :=
  SectorsAux.secInd_zero_or_one_aux hB hα hβ hαβ hβα hw

theorem secInd_eventuallyEq {w : ℂ} (hw : w ∉ rayCl b p α ∪ rayCl b p β) :
    ∀ᶠ w' in 𝓝 w, secInd c b p α β w' = secInd c b p α β w :=
  SectorsAux.secInd_eventuallyEq_aux hB hα hβ hαβ hβα hw

theorem secInd_tantibar_short (h : β - α < 1 / 2) {w : ℂ}
    (hw : w ∉ rayCl b p α ∪ rayCl b p β) (hw' : -w ∉ rayCl b p α ∪ rayCl b p β) :
    secInd c b (Tantibar c p) (-2 * β) (-2 * α) (Tantibar c w) =
      secInd c b p α β w + secInd c b p α β (-w) :=
  SectorsAux.secInd_tantibar_short_aux hB hα hβ hαβ hβα h hw hw'

theorem secInd_tantibar_long (h : 1 / 2 < β - α) {w : ℂ}
    (hw : w ∉ rayCl b p α ∪ rayCl b p β) (hw' : -w ∉ rayCl b p α ∪ rayCl b p β) :
    secInd c b (Tantibar c p) (-2 * β) (-2 * α - 1) (Tantibar c w) =
      secInd c b p α β w + secInd c b p α β (-w) - 1 :=
  SectorsAux.secInd_tantibar_long_aux hB hα hβ hαβ hβα h hw hw'

theorem secInd_half (h : β - α = 1 / 2) {w : ℂ}
    (hw : w ∉ rayCl b p α ∪ rayCl b p β) (hw' : -w ∉ rayCl b p α ∪ rayCl b p β) :
    secInd c b p α β w + secInd c b p α β (-w) = 1 :=
  SectorsAux.secInd_half_aux hB hα hβ hαβ hβα h hw hw'

end

theorem isClosed_rayCl (hB : BoettcherHyp c b) {p : ℂ} {α : ℝ} (hα : RayLands b α p) :
    IsClosed (rayCl b p α) :=
  SectorsAux.isClosed_rayCl_aux hB hα

theorem isPreconnected_rayCl (hB : BoettcherHyp c b) {p : ℂ} {α : ℝ} (hα : RayLands b α p) :
    IsPreconnected (rayCl b p α) :=
  SectorsAux.isPreconnected_rayCl_aux hB hα

theorem rayCl_add_int (p : ℂ) (α : ℝ) (n : ℤ) : rayCl b p (α + n) = rayCl b p α :=
  SectorsAux.rayCl_add_int_aux p α n

/-- The sectors of a finite star partition the complement of the star. -/
theorem sum_secInd (hB : BoettcherHyp c b) {p : ℂ} (L : Finset (ZMod 1023)) (hL : L.Nonempty)
    (hland : ∀ s ∈ L, RayLands b ((s.val : ℝ) / 1023) p) {w : ℂ}
    (hw : ∀ s ∈ L, w ∉ rayCl b p ((s.val : ℝ) / 1023)) :
    ∑ s ∈ L, secInd c b p ((s.val : ℝ) / 1023) (((s.val : ℝ) + gap L s) / 1023) w = 1 :=
  SectorsAux.sum_secInd_aux hB L hL hland hw

end Submission.Obl.root_essential_loop_component_classification
