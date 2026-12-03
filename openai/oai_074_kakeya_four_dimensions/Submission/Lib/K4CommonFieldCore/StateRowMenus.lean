/- Adapted from: here:o250
Session x0877; original source Submission/Obl/k4_horizontal_wide_interval_return/StateRowMenus.lean. -/
import Submission.Lib.K4CommonFieldCore.StateDirections
import Submission.Lib.K4CommonFieldCore.GridGeometry
import Submission.Lib.K4CommonFieldCore.NearbyMenus

namespace Submission.Lib.K4CommonFieldCore

open MeasureTheory Set Finset
open scoped Classical

theorem scaled_floor_error {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    |x-δ*(⌊x/δ⌋ : ℝ)| ≤ δ := by
  rw [mul_comm δ,abs_of_nonneg (Int.sub_floor_div_mul_nonneg x hδ)]
  exact (Int.sub_floor_div_mul_lt x hδ).le

theorem field_state_freeze {α : Type*} (b v : α → ℝ) (v₀ : ℝ)
    (f : α × ℝ → Fin 2 → ℝ) {δ e : ℝ} (hδ : 0 < δ) (he : 0 < e)
    {p : α × ℝ} {q : Fin 4 → ℤ} (hq : fieldStateCode b v v₀ δ e f p=q) :
    |p.2-δ*(q 0 : ℝ)| ≤ δ ∧
      |b p.1+p.2*(v p.1-v₀)-δ*(q 1 : ℝ)| ≤ δ ∧
      |f p 0-e*(q 2 : ℝ)| ≤ e ∧ |f p 1-e*(q 3 : ℝ)| ≤ e := by
  have h0 : ⌊p.2/δ⌋=q 0 := by simpa [fieldStateCode] using congrFun hq 0
  have h1 : ⌊(b p.1+p.2*(v p.1-v₀))/δ⌋=q 1 := by simpa [fieldStateCode] using congrFun hq 1
  have h2 : ⌊f p 0/e⌋=q 2 := by simpa [fieldStateCode] using congrFun hq 2
  have h3 : ⌊f p 1/e⌋=q 3 := by simpa [fieldStateCode] using congrFun hq 3
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [h0] using scaled_floor_error hδ p.2
  · simpa only [h1] using scaled_floor_error hδ (b p.1+p.2*(v p.1-v₀))
  · simpa only [h2] using scaled_floor_error he (f p 0)
  · simpa only [h3] using scaled_floor_error he (f p 1)

noncomputable def stateGridX (u v δ : ℝ) (q : Fin 4 → ℤ) : ℝ :=
  gridX u v (δ*(q 0 : ℝ)) (δ*(q 1 : ℝ))
noncomputable def stateGridY (u v δ : ℝ) (q : Fin 4 → ℤ) : ℝ :=
  gridY u v (δ*(q 0 : ℝ)) (δ*(q 1 : ℝ))
noncomputable def stateSnapX (u v δ ω : ℝ) (q : Fin 4 → ℤ) : ℝ :=
  ω*(⌊stateGridX u v δ q/ω⌋ : ℝ)
noncomputable def stateSnapY (u v δ ω : ℝ) (q : Fin 4 → ℤ) : ℝ :=
  ω*(⌊stateGridY u v δ q/ω⌋ : ℝ)

theorem snapped_state_time {u v δ ω t : ℝ} {q : Fin 4 → ℤ}
    (huv : u ≠ v) (hω : 0 < ω) (hδω : δ ≤ ω)
    (htime : |t-δ*(q 0 : ℝ)| ≤ δ) :
    |t-stateSnapX u v δ ω q-stateSnapY u v δ ω q| ≤ 3*ω := by
  have hx := scaled_floor_error hω (stateGridX u v δ q)
  have hy := scaled_floor_error hω (stateGridY u v δ q)
  have heq : t-stateSnapX u v δ ω q-stateSnapY u v δ ω q =
      (t-δ*(q 0 : ℝ))+(stateGridX u v δ q-stateSnapX u v δ ω q)+
        (stateGridY u v δ q-stateSnapY u v δ ω q) := by
    have hh := grid_time huv (δ*(q 0 : ℝ)) (δ*(q 1 : ℝ))
    dsimp only [stateGridX,stateGridY]
    linarith
  rw [heq]
  calc _ ≤ |t-δ*(q 0 : ℝ)|+|stateGridX u v δ q-stateSnapX u v δ ω q|+
        |stateGridY u v δ q-stateSnapY u v δ ω q| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ δ+ω+ω := add_le_add (add_le_add htime hx) hy
    _ ≤ 3*ω := by linarith

/-- Actual first-axis witnesses give a bounded, short affine/constant
menu on each snapped row, with fits to the OLD state's field values. -/
theorem exists_state_row_menus {α : Type*}
    (b v : α → ℝ) (f : α × ℝ → Fin 2 → ℝ) (G : Set (α × ℝ))
    (keep : (Fin 4 → ℤ) → Prop) (menu : (ℤ × ℤ) → Finset (Fin 3 → ℝ))
    {u w v₀ δ ω e H A χb χv : ℝ}
    (huv : u ≠ w) (hH : 1 ≤ H) (hA : 2 ≤ A)
    (hu : |u| ≤ A) (hw : |w| ≤ A) (hδ : 0 < δ) (hω : 0 < ω) (he : 0 < e)
    (hδω : δ ≤ ω) (hωe : ω ≤ e) (hχb : 0 < χb) (hχv : 0 < χv)
    (hmeshB : 4*A*ω ≤ χb) (hmeshV : δ ≤ χv)
    (htime : ∀ p ∈ G, p.2 ∈ Icc (0 : ℝ) 1)
    (hcard : ∀ c, ((menu c).card : ℝ) ≤ H)
    (hcoeff : ∀ c, ∀ a ∈ menu c, ∀ i, |a i| ≤ H)
    (hfit : ∀ p ∈ G, ∃ a ∈ menu (⌊b p.1/χb⌋,⌊v p.1/χv⌋),
      |f p 0-a 0-a 1*p.2| ≤ H*e ∧ |f p 1-a 2| ≤ H*e)
    (hwitness : ∀ q, keep q → ∃ p ∈ G,
      fieldStateCode b v v₀ δ e f p=q ∧ |v p.1-(u+v₀)| ≤ δ) :
    ∃ rows : ℤ → Finset (Fin 3 → ℝ),
      (∀ j, (rows j).Nonempty ∧ ((rows j).card : ℝ) ≤ 37*H) ∧
      (∀ j, ∀ a ∈ rows j, ∀ i, |a i| ≤ H*(1+|ω*(j : ℝ)|)) ∧
      ∀ q, keep q → ∃ a ∈ rows ⌊stateGridY u w δ q/ω⌋,
        |e*(q 2 : ℝ)-(a 0+a 1*stateSnapX u w δ ω q)| ≤ (1+4*H)*e ∧
          |e*(q 3 : ℝ)-a 2| ≤ (1+4*H)*e := by
  classical
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hA0 : 0 ≤ A := by linarith
  have hlocal (j : ℤ) := exists_nearby_chart_menu menu
    (fun a => translatedRowModel a (ω*(j : ℝ)))
    (fun a => ∀ i, |a i| ≤ H*(1+|ω*(j : ℝ)|))
    hχb hχv (by positivity : 0 ≤ 4*A*ω) hδ.le hmeshB hmeshV hH0 hcard
    (fun c a ha => translatedRowModel_bound hH0 (hcoeff c a ha))
    ((w-u)*(ω*(j : ℝ))) (u+v₀)
  choose F hc hbound hknown using hlocal
  let rows (j : ℤ) := insert (0 : Fin 3 → ℝ) (F j)
  refine ⟨rows,?_,?_,?_⟩
  · intro j
    refine ⟨Finset.insert_nonempty _ _,?_⟩
    have hh : ((rows j).card : ℝ) ≤ (F j).card+1 := by
      exact_mod_cast Finset.card_insert_le (0 : Fin 3 → ℝ) (F j)
    linarith [hc j]
  · intro j a ha i
    rcases Finset.mem_insert.mp ha with rfl | ha
    · simp only [Pi.zero_apply,abs_zero]
      positivity
    · exact hbound j a ha i
  · intro q hq
    obtain ⟨p,hp,hpq,hvclose⟩ := hwitness q hq
    obtain ⟨ht,hz,hf₀,hf₁⟩ := field_state_freeze b v v₀ f hδ he hpq
    let j : ℤ := ⌊stateGridY u w δ q/ω⌋
    have hs : |gridY u w (δ*(q 0 : ℝ)) (δ*(q 1 : ℝ))-ω*(j : ℝ)| ≤ ω :=
      scaled_floor_error hω (stateGridY u w δ q)
    have hvc : |(v p.1-v₀)-u| ≤ δ := by
      convert hvclose using 1
      congr 1
      ring
    have hbc : |b p.1-(w-u)*(ω*(j : ℝ))| ≤ 4*A*ω :=
      grid_row_intercept_bound huv hA hδ.le hω.le hδω hu hw
        (by rw [abs_of_nonneg (htime p hp).1]; exact (htime p hp).2) hvc ht hz hs
    obtain ⟨a,ha,hfit₀,hfit₁⟩ := hfit p hp
    have hamem := hknown j (b p.1) (v p.1) hbc hvclose a ha
    refine ⟨translatedRowModel a (ω*(j : ℝ)),Finset.mem_insert_of_mem hamem,?_,?_⟩
    · exact row_fit_after_snapping (by simpa only [abs_sub_comm] using hf₀) hfit₀
        (hcoeff _ a ha 1) hH0 hω.le hωe (snapped_state_time huv hω hδω ht)
    · change |e*(q 3 : ℝ)-a 2| ≤ (1+4*H)*e
      calc _ ≤ |e*(q 3 : ℝ)-f p 1|+|f p 1-a 2| := abs_sub_le _ _ _
        _ ≤ e+H*e := add_le_add (by simpa only [abs_sub_comm] using hf₁) hfit₁
        _ ≤ (1+4*H)*e := by nlinarith

end Submission.Lib.K4CommonFieldCore
