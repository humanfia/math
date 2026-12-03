/- Adapted from: here:o250
Session x0877; original source Submission/Obl/k4_horizontal_wide_interval_return/StateGridCaps.lean. -/
import Submission.Lib.K4CommonFieldCore.StateRowMenus
import Submission.Lib.K4CommonFieldCore.PlanarMesh

namespace Submission.Lib.K4CommonFieldCore

open MeasureTheory Set
open scoped ENNReal

theorem state_grid_coordinates_bound {α : Type*} (b v : α → ℝ) (v₀ : ℝ)
    (f : α × ℝ → Fin 2 → ℝ) {p : α × ℝ} {q : Fin 4 → ℤ}
    {u w H A γ δ e : ℝ} (hH : 1 ≤ H) (hA : 0 ≤ A) (hγ : 0 < γ)
    (hgap : γ ≤ |u-w|) (hu : |u| ≤ A) (hw : |w| ≤ A)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (he : 0 < e)
    (htime : p.2 ∈ Icc (0 : ℝ) 1) (hraw : |b p.1|+|v p.1|+|v₀| ≤ H)
    (hq : fieldStateCode b v v₀ δ e f p=q) :
    |stateGridX u w δ q| ≤ 2*H*(1+A)/γ ∧ |stateGridY u w δ q| ≤ 2*H*(1+A)/γ := by
  obtain ⟨ht,hz,_,_⟩ := field_state_freeze b v v₀ f hδ he hq
  have htB : |p.2| ≤ 1 := by rw [abs_of_nonneg htime.1]; exact htime.2
  have hzB : |b p.1+p.2*(v p.1-v₀)| ≤ H := by
    calc _ ≤ |b p.1|+|p.2| * |v p.1-v₀| := by
          simpa only [abs_mul] using abs_add_le (b p.1) (p.2*(v p.1-v₀))
      _ ≤ |b p.1|+1*(|v p.1|+|v₀|) :=
          add_le_add le_rfl (mul_le_mul htB (abs_sub _ _) (abs_nonneg _) zero_le_one)
      _ ≤ H := by simpa only [one_mul,add_assoc] using hraw
  have hT : |δ*(q 0 : ℝ)| ≤ 2*H := by
    have hh := abs_le.mp ht
    rw [abs_le]
    constructor <;> nlinarith [htime.1,htime.2]
  have hZ : |δ*(q 1 : ℝ)| ≤ 2*H := by
    have hh := abs_le.mp hz
    have hzB' := abs_le.mp hzB
    rw [abs_le]
    constructor <;> nlinarith [hzB'.1,hzB'.2]
  exact grid_coordinates_bound (by positivity : 0 ≤ 2*H) hA hγ hgap hu hw hT hZ

/-- Original position caps give area-sized caps for any grid assigned
from the old state's position representative. Whole states are retained. -/
theorem state_grid_vertex_cap {α : Type*} [MeasurableSpace α]
    (μ : Measure (α × ℝ)) (b v : α → ℝ) (f : α × ℝ → Fin 2 → ℝ)
    (state : SimpleFunc (α × ℝ) (Fin 4 → ℤ)) (keep : (Fin 4 → ℤ) → Prop)
    (G : Set (α × ℝ)) (hGm : MeasurableSet G) (hGμ : μ.restrict G=μ)
    {u w v₀ δ ω e C A : ℝ} (huv : u ≠ w)
    (hδ : 0 < δ) (hω : 0 < ω) (he : 0 < e) (hδω : δ ≤ ω)
    (hC : 0 ≤ C) (hA : 1 ≤ A) (hu : |u| ≤ A) (hw : |w| ≤ A)
    (hstate : ∀ p ∈ G, state p=fieldStateCode b v v₀ δ e f p)
    (hcap : ∀ q : Fin 2 → ℤ,
      μ {p | (![⌊p.2/δ⌋,⌊(b p.1+p.2*(v p.1-v₀))/δ⌋] : Fin 2 → ℤ)=q} ≤
        ENNReal.ofReal (C*δ^2)) (i j : ℤ) :
    μ {p | keep (state p) ∧ (⌊stateGridX u w δ (state p)/ω⌋,
      ⌊stateGridY u w δ (state p)/ω⌋)=(i,j)} ≤ ENNReal.ofReal (144*C*A^2*ω^2) := by
  have hGae : ∀ᵐ p ∂μ, p ∈ G := by
    rw [← hGμ]
    exact ae_restrict_mem hGm
  let Z (p : α × ℝ) : Fin 2 → ℝ := ![p.2,b p.1+p.2*(v p.1-v₀)]
  let X (p : α × ℝ) : Fin 2 → ℝ :=
    ![stateGridX u w δ (state p),stateGridY u w δ (state p)]
  let condition (p : α × ℝ) := p ∈ G ∧ keep (state p)
  have hforward (p : α × ℝ) (hp : condition p) (k : Fin 2) :
      |Z p k-((0 : Fin 2 → ℝ) k+(![1,u] : Fin 2 → ℝ) k*X p 0+
        (![1,w] : Fin 2 → ℝ) k*X p 1)| ≤ δ := by
    obtain ⟨ht,hz,_,_⟩ := field_state_freeze b v v₀ f hδ he (hstate p hp.1).symm
    fin_cases k
    · change |p.2-(0+1*stateGridX u w δ (state p)+1*stateGridY u w δ (state p))| ≤ δ
      simpa only [zero_add,one_mul,stateGridX,stateGridY,grid_time huv] using ht
    · change |b p.1+p.2*(v p.1-v₀)-(0+u*stateGridX u w δ (state p)+
        w*stateGridY u w δ (state p))| ≤ δ
      simpa only [zero_add,stateGridX,stateGridY,grid_position huv] using hz
  have hcap' (q : Fin 2 → ℤ) :
      μ {p | (fun k => ⌊Z p k/δ⌋)=q ∧ condition p} ≤ ENNReal.ofReal (C*δ^2) := by
    apply le_trans (measure_mono ?_) (hcap q)
    intro p hp
    have heq : (![⌊p.2/δ⌋,⌊(b p.1+p.2*(v p.1-v₀))/δ⌋] : Fin 2 → ℤ) =
        fun k => ⌊Z p k/δ⌋ := by
      funext k
      fin_cases k <;> rfl
    exact heq.trans hp.1
  have hvecU (k : Fin 2) : |(![1,u] : Fin 2 → ℝ) k| ≤ A := by
    fin_cases k
    · change |(1 : ℝ)| ≤ A
      simpa only [abs_one] using hA
    · exact hu
  have hvecW (k : Fin 2) : |(![1,w] : Fin 2 → ℝ) k| ≤ A := by
    fin_cases k
    · change |(1 : ℝ)| ≤ A
      simpa only [abs_one] using hA
    · exact hw
  have hcell := planar_grid_cell_cap_of_approximation μ Z X condition 0 ![1,u] ![1,w]
    hδ hω hδω hC hA hvecU hvecW hforward hcap' ![i,j]
  let E : Set (α × ℝ) := {p | keep (state p) ∧
    (⌊stateGridX u w δ (state p)/ω⌋,⌊stateGridY u w δ (state p)/ω⌋)=(i,j)}
  change μ E ≤ ENNReal.ofReal (144*C*A^2*ω^2)
  calc μ E = μ (E ∩ G) := (measure_inter_conull (ae_iff.mp hGae)).symm
    _ ≤ μ {p | (fun k => ⌊X p k/ω⌋)=![i,j] ∧ condition p} := by
        apply measure_mono
        intro p hp
        refine ⟨?_,hp.2,hp.1.1⟩
        funext k
        fin_cases k
        · exact congrArg Prod.fst hp.1.2
        · exact congrArg Prod.snd hp.1.2
    _ ≤ _ := hcell

end Submission.Lib.K4CommonFieldCore
