/- Adapted from: here:o250
Session x0877; original source Submission/Obl/k4_horizontal_wide_interval_return/BilinearFromWitnesses.lean. -/
import Submission.Lib.K4CommonFieldCore.StateGridCaps
import Submission.Lib.K4CommonFieldCore.FieldFromMenus

namespace Submission.Lib.K4CommonFieldCore

open MeasureTheory Set
open scoped ENNReal

/-- Actual transverse witnesses and the original coarse local lists
produce a common bilinear/constant field on dense original mass. -/
theorem bilinear_field_of_transverse_witnesses {α : Type*} [MeasurableSpace α]
    (μ : Measure (α × ℝ)) [IsProbabilityMeasure μ]
    (b v : α → ℝ) (f : α × ℝ → Fin 2 → ℝ)
    (state : SimpleFunc (α × ℝ) (Fin 4 → ℤ)) (keep : (Fin 4 → ℤ) → Prop)
    (G : Set (α × ℝ)) (hGm : MeasurableSet G) (hGμ : μ.restrict G=μ)
    (menu : (ℤ × ℤ) → Finset (Fin 3 → ℝ))
    {u w v₀ a H A B C K γ δ ω ζ e χb χv : ℝ}
    (ha : 0 < a) (hH : 1 ≤ H) (hA : 2 ≤ A) (hB : 0 < B) (hC : 0 < C)
    (hK : 1 ≤ K) (hγ : 0 < γ) (hgap : γ ≤ |u-w|) (hu : |u| ≤ A) (hw : |w| ≤ A)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hω : 0 < ω) (hζ : 0 < ζ) (he : 0 < e)
    (hδω : δ ≤ ω) (hωe : ω ≤ e) (hωB : ω ≤ B)
    (hχb : 0 < χb) (hχv : 0 < χv) (hmeshB : 4*A*ω ≤ χb) (hmeshV : δ ≤ χv)
    (hgridB : 2*H*(1+A)/γ ≤ B) (hKmodel : H*(1+B+ω) ≤ K)
    (hmass : ENNReal.ofReal a ≤ μ {p | keep (state p)})
    (hraw : ∀ l, |b l|+|v l|+|v₀| ≤ H)
    (htime : ∀ p ∈ G, p.2 ∈ Icc (0 : ℝ) 1)
    (hstate : ∀ p ∈ G, state p=fieldStateCode b v v₀ δ e f p)
    (hcap : ∀ q : Fin 2 → ℤ,
      μ {p | (![⌊p.2/δ⌋,⌊(b p.1+p.2*(v p.1-v₀))/δ⌋] : Fin 2 → ℤ)=q} ≤
        ENNReal.ofReal (C*δ^2))
    (hcard : ∀ c, ((menu c).card : ℝ) ≤ H)
    (hcoeff : ∀ c, ∀ z ∈ menu c, ∀ i, |z i| ≤ H)
    (hfit : ∀ p ∈ G, ∃ z ∈ menu (⌊b p.1/χb⌋,⌊v p.1/χv⌋),
      |f p 0-z 0-z 1*p.2| ≤ H*e ∧ |f p 1-z 2| ≤ H*e)
    (hwitness₀ : ∀ q, keep q → ∃ p ∈ G,
      fieldStateCode b v v₀ δ e f p=q ∧ |v p.1-(u+v₀)| ≤ δ)
    (hwitness₁ : ∀ q, keep q → ∃ p ∈ G,
      fieldStateCode b v v₀ δ e f p=q ∧ |v p.1-(w+v₀)| ≤ δ)
    (hbudget : 2*(144*C*A^2)^2*(7*B)^3*4*(ζ+ω) ≤ (a/(37*H)^2)^3) :
    let E := (1+4*H)*e
    ∃ (β : Fin 4 → ℝ) (c : ℝ), (∀ i, |β i| ≤ 2*K^2/ζ) ∧ |c| ≤ K ∧
      ENNReal.ofReal ((a/(37*H)^2)^3/(2*(144*C*A^2)^2*(7*B)^4)) ≤
        μ {p | keep (state p) ∧
          |e*(state p 2 : ℝ)-bilinearValue β (stateSnapX u w δ ω (state p))
            (stateSnapY u w δ ω (state p))| ≤ 3*E+16*E*K/ζ ∧
          |e*(state p 3 : ℝ)-c| ≤ 7*E} := by
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hA0 : 0 ≤ A := by linarith
  have huv : u ≠ w := by
    intro hh
    rw [hh,sub_self,abs_zero] at hgap
    linarith
  obtain ⟨rows,hrCard,hrBound,hrFit⟩ := exists_state_row_menus b v f G keep menu huv hH hA
    hu hw hδ hω he hδω hωe hχb hχv hmeshB hmeshV htime hcard hcoeff hfit hwitness₀
  obtain ⟨cols,hcCard,hcBound,hcFit⟩ := exists_state_row_menus b v f G keep menu huv.symm hH hA
    hw hu hδ hω he hδω hωe hχb hχv hmeshB hmeshV htime hcard hcoeff hfit hwitness₁
  have hbounds (q : Fin 4 → ℤ) (hq : keep q) :
      |stateGridX u w δ q| ≤ B ∧ |stateGridY u w δ q| ≤ B := by
    obtain ⟨p,hp,hpq,_⟩ := hwitness₀ q hq
    have hh := state_grid_coordinates_bound b v v₀ f hH hA0 hγ hgap hu hw hδ hδ1 he
      (htime p hp) (hraw p.1) hpq
    exact ⟨hh.1.trans hgridB,hh.2.trans hgridB⟩
  have hBK : B+ω ≤ K := by
    calc B+ω ≤ 1+B+ω := by linarith
      _ ≤ H*(1+B+ω) := le_mul_of_one_le_left (by positivity) hH
      _ ≤ K := hKmodel
  have hrowBound (j : ℤ) (hj : |ω*(j : ℝ)| ≤ B+ω) (z : Fin 3 → ℝ) (hz : z ∈ rows j) :
      ∀ i, |z i| ≤ K := by
    intro i
    calc |z i| ≤ H*(1+|ω*(j : ℝ)|) := hrBound j z hz i
      _ ≤ H*(1+B+ω) := mul_le_mul_of_nonneg_left (by linarith) hH0
      _ ≤ K := hKmodel
  have hcolBound (j : ℤ) (hj : |ω*(j : ℝ)| ≤ B+ω) (z : Fin 3 → ℝ) (hz : z ∈ cols j) :
      ∀ i, |z i| ≤ K := by
    intro i
    calc |z i| ≤ H*(1+|ω*(j : ℝ)|) := hcBound j z hz i
      _ ≤ H*(1+B+ω) := mul_le_mul_of_nonneg_left (by linarith) hH0
      _ ≤ K := hKmodel
  have hcFit' (q : Fin 4 → ℤ) (hq : keep q) :
      ∃ z ∈ cols ⌊stateGridX u w δ q/ω⌋,
        |e*(q 2 : ℝ)-(z 0+z 1*stateSnapY u w δ ω q)| ≤ (1+4*H)*e ∧
          |e*(q 3 : ℝ)-z 2| ≤ (1+4*H)*e := by
    simpa only [stateGridY,stateGridX,stateSnapX,stateSnapY,gridY_swap huv,gridX_swap huv]
      using hcFit q hq
  exact field_of_local_grid_menus μ state keep (stateGridX u w δ) (stateGridY u w δ)
    (fun q => e*(q 2 : ℝ)) (fun q => e*(q 3 : ℝ)) rows cols ha hB hω hωB hζ
    (by positivity : 0 < 144*C*A^2) (by linarith : 1 ≤ 37*H) hK (by positivity)
    hBK hmass hbounds
    (state_grid_vertex_cap μ b v f state keep G hGm hGμ huv hδ hω he hδω hC.le
      (by linarith) hu hw hstate hcap)
    (fun j => (hrCard j).1) (fun j => (hcCard j).1)
    (fun j => (hrCard j).2) (fun j => (hcCard j).2) hrowBound hcolBound hrFit hcFit' hbudget

end Submission.Lib.K4CommonFieldCore
