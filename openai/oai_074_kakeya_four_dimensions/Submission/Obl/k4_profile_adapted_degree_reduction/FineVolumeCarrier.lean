import Submission.Obl.k4_profile_adapted_degree_reduction.DiscoveryBoxCells
import Submission.Obl.k4_profile_adapted_degree_reduction.OccupiedNativeCells

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4ChartLifting Submission.Lib.K4PotentialPlaneMenus
open Submission.Lib.K4PotentialStripAtlas
open ConicEngine

noncomputable section

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- Actual original MK filling constructs a finite-volume discovery
source in the engine box. Representatives belong to the genuine fine
source, and every artificial point retains that representative's
ORIGINAL native base cell. No density cap on the fine source is used. -/
theorem AtlasData.Valid.discovery_carrier_of_actual_fine_source
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hB : ∀ w, 0 ≤ B w) (hα : 0 ≤ α)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i)
    (a : Fin d.C₂) [IsFiniteMeasure (ν (γ (d.Χ a)))]
    [IsFiniteMeasure (originalLaw ν E (γ (d.Χ a)))]
    (Λ : Set Ln) (hΛm : MeasurableSet Λ) (hΛA : Λ ⊆ d.A₂ a)
    (Source : Set Ev) (hSm : MeasurableSet Source)
    (hSF : Source ⊆ d.F₂ a) (hSL : Source ⊆ Prod.fst ⁻¹' Λ)
    {mesh width Cmk effFloor : ℝ} (hmesh : 0 < mesh) (hmesh4 : mesh ≤ 1/4)
    (hwidth : 0 < width) (heff : 0 < effFloor)
    (hCmk : 0 ≤ Cmk) (hMK : Submission.Lib.K4ContinuousKakeya.FiniteMK 3 Cmk)
    (aL : ℝ) {θ : ENNReal} (hθ : θ ≤ 1/1000)
    (hb : ∀ state (normal : P2) (offset : ℝ), ‖normal‖ = 1 →
      originalLaw ν E (γ (d.Χ a))
        ((Source ∩ (d.nativeCell T j γ B aL mesh a) ⁻¹' {state}) ∩
          {x | |inner ℝ normal (CoarsePlaneAssignments.nativeVelocity (d.frameOf T j a) x.1)-offset| ≤ width}) ≤
      θ*originalLaw ν E (γ (d.Χ a)) (Source ∩ (d.nativeCell T j γ B aL mesh a) ⁻¹' {state}))
    (hpos : originalLaw ν E (γ (d.Χ a)) Source ≠ 0)
    (hprior : (ENNReal.ofReal effFloor*ENNReal.ofReal (((2 : ℝ)^T d.i)⁻¹))*
      ν (γ (d.Χ a)) Λ ≤ 2*originalLaw ν E (γ (d.Χ a)) Source) :
    let Kbox := 4*Nk^α
    let fill := (width^2/(1+4*Nk^α)^3/8)*(effFloor/4)^3
    ∃ cells : Finset (Fin 3 → ℤ), ∃ representative : (Fin 3 → ℤ) → Ev,
      (↑cells : Set (Fin 3 → ℤ)) = d.nativeCell T j γ B aL mesh a '' Source ∧
      (∀ state ∈ cells, representative state ∈ Source ∧
        d.nativeCell T j γ B aL mesh a (representative state) = state) ∧
      let Carrier := DiscoveryCells.carrier Kbox mesh cells
      MeasurableSet Carrier ∧
      Carrier ⊆ Icc (fun _ => (1:ℝ)/4) (fun _ => (3:ℝ)/4) ∧
      volume Carrier = ENNReal.ofReal ((cells.card : ℝ)*(mesh/(6*Kbox))^3) ∧
      ENNReal.ofReal (fill/((1000*Cmk)^2*(6*Kbox)^3)) ≤ volume Carrier ∧
      volume Carrier ≠ 0 ∧ volume Carrier ≠ ⊤ ∧
      IsFiniteMeasure ((volume : Measure (Fin 3 → ℝ)).restrict Carrier) ∧
      (∀ z ∈ Carrier,
        let state := fun i => ⌊DiscoveryCells.unbox Kbox z i/mesh⌋
        representative state ∈ Source ∧
        d.nativeCell T j γ B aL mesh a (representative state) = state ∧
        ∀ i, |DiscoveryCells.unbox Kbox z i-
          NativeBaseLines.base (d.frameOf T j a) (representative state) i| ≤ mesh) ∧
      ∀ E, MeasurableSet E →
        ((volume : Measure (Fin 3 → ℝ)).restrict Carrier) (Carrier ∩ E) ≤
          ENNReal.ofReal (((cells.card : ℝ)*(mesh/(6*Kbox))^3)⁻¹)*
            ((volume : Measure (Fin 3 → ℝ)).restrict Carrier) Carrier*volume E := by
  classical
  dsimp only
  let Kbox := 4*Nk^α
  let fill := (width^2/(1+4*Nk^α)^3/8)*(effFloor/4)^3
  have hkappa : 1 ≤ Nk^α := Real.one_le_rpow hN hα
  have hK : 1 ≤ Kbox := by dsimp [Kbox]; linarith
  have hK0 : 0 < Kbox := zero_lt_one.trans_le hK
  have hfill : 0 < fill := by dsimp [fill]; positivity
  obtain ⟨cells,hcells,hCount⟩ := hd.exists_occupied_native_cells hN hB hα hj a
    Λ hΛm hΛA Source hSm hSF hSL hmesh hwidth heff.le hCmk hMK aL hθ hb hpos hprior
  have hCmk0 : 0 < Cmk := by
    by_contra hn
    have heq : Cmk = 0 := le_antisymm (not_lt.mp hn) hCmk
    rw [heq] at hCount
    norm_num at hCount
    exact (not_le_of_gt hfill) hCount
  have hReps (state : Fin 3 → ℤ) : ∃ p : Ev, state ∈ cells →
      p ∈ Source ∧ d.nativeCell T j γ B aL mesh a p = state := by
    by_cases hs : state ∈ cells
    · have hh : state ∈ d.nativeCell T j γ B aL mesh a '' Source := hcells ▸ hs
      obtain ⟨p,hp,hcode⟩ := hh
      exact ⟨p,fun _ => ⟨hp,hcode⟩⟩
    · exact ⟨default,fun h => (hs h).elim⟩
  choose representative hRep using hReps
  let Carrier := DiscoveryCells.carrier Kbox mesh cells
  have hCarrier : MeasurableSet Carrier := DiscoveryCells.measurableSet_carrier Kbox mesh cells
  have hVol : volume Carrier = ENNReal.ofReal ((cells.card : ℝ)*(mesh/(6*Kbox))^3) :=
    DiscoveryCells.volume_carrier hK hmesh cells
  have hLower : fill/((1000*Cmk)^2*(6*Kbox)^3) ≤ (cells.card : ℝ)*(mesh/(6*Kbox))^3 := by
    apply (div_le_iff₀ (by positivity : 0 < (1000*Cmk)^2*(6*Kbox)^3)).mpr
    have heq : ((cells.card : ℝ)*(mesh/(6*Kbox))^3)*((1000*Cmk)^2*(6*Kbox)^3) =
        (cells.card : ℝ)*(1000*Cmk)^2*mesh^3 := by field_simp
    rw [heq]
    exact hCount
  have hVpos : 0 < (cells.card : ℝ)*(mesh/(6*Kbox))^3 :=
    (div_pos hfill (by positivity)).trans_le hLower
  have hV0 : volume Carrier ≠ 0 := by rw [hVol]; exact ne_of_gt (ENNReal.ofReal_pos.mpr hVpos)
  have hVt : volume Carrier ≠ ⊤ := by rw [hVol]; exact ENNReal.ofReal_ne_top
  have hFinite : IsFiniteMeasure ((volume : Measure (Fin 3 → ℝ)).restrict Carrier) :=
    isFiniteMeasure_restrict.mpr hVt
  have hRepresentative z (hz : z ∈ Carrier) :
      let state := fun i => ⌊DiscoveryCells.unbox Kbox z i/mesh⌋
      representative state ∈ Source ∧
      d.nativeCell T j γ B aL mesh a (representative state) = state ∧
      ∀ i, |DiscoveryCells.unbox Kbox z i-
        NativeBaseLines.base (d.frameOf T j a) (representative state) i| ≤ mesh := by
    obtain ⟨code,hcode,hzcell⟩ := by simpa only [Carrier,DiscoveryCells.carrier,mem_iUnion,exists_prop] using hz
    have heq := DiscoveryCells.unbox_code_of_mem_cell hK hmesh hzcell
    dsimp only
    rw [heq]
    refine ⟨(hRep code hcode).1,(hRep code hcode).2,?_⟩
    have hAnchor : (fun i => ⌊NativeBaseLines.base (d.frameOf T j a) (representative code) i/mesh⌋) = code := by
      simpa only [d.nativeCell_eq_baseLineCode] using (hRep code hcode).2
    exact DiscoveryCells.unbox_near_representative hK hmesh hzcell hAnchor
  have hInner : Carrier ⊆ Icc (fun _ => (1:ℝ)/4) (fun _ => (3:ℝ)/4) := by
    intro z hz
    obtain ⟨code,hcode,hzcell⟩ := by simpa only [Carrier,DiscoveryCells.carrier,mem_iUnion,exists_prop] using hz
    have hp := (hRep code hcode).1
    have hAnchor : (fun i => ⌊NativeBaseLines.base (d.frameOf T j a) (representative code) i/mesh⌋) = code := by
      simpa only [d.nativeCell_eq_baseLineCode] using (hRep code hcode).2
    have hb := hd.native_event_bounds hN hB hα hj a (representative code) (hSF hp)
    have hq : (d.frameOf T j a).q ≠ 0 := by dsimp [AtlasData.frameOf]; positivity
    have hbounds := hb.2.2.2
    change ∀ i, |TrajectoryPlaneTemplates.nativeBase (d.frameOf T j a) (representative code).1
      (((representative code).2-(d.frameOf T j a).t₀)/(d.frameOf T j a).q) i| ≤ 2*Nk^α at hbounds
    rw [PacketBaseDiameter.nativeBase_eq_baseAt _ hq] at hbounds
    change ∀ i, |NativeBaseLines.base (d.frameOf T j a) (representative code) i| ≤ 2*Nk^α at hbounds
    apply DiscoveryCells.cell_subset_inner_box hK hmesh hmesh4 hAnchor ?_ ?_ ?_ hzcell
    · exact hb.1
    · dsimp only [Kbox]
      linarith [hbounds 1]
    · dsimp only [Kbox]
      linarith [hbounds 2]
  refine ⟨cells,representative,hcells,hRep,hCarrier,hInner,hVol,?_,hV0,hVt,hFinite,hRepresentative,?_⟩
  · rw [hVol]
    exact ENNReal.ofReal_le_ofReal hLower
  · intro E hE
    rw [Measure.restrict_apply_self,hVol]
    rw [← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ hVpos.ne',ENNReal.ofReal_one,one_mul]
    exact (Measure.restrict_apply_le _ _).trans (measure_mono inter_subset_right)

end
end Submission.Obl.k4_profile_adapted_degree_reduction
