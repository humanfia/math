import Submission.Obl.k4_profile_adapted_degree_reduction.NativeAssignedFilling
import Submission.Lib.K4ListedExceptions.FrameCodes

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4PotentialPlaneMenus Submission.Lib.K4PotentialStripAtlas

noncomputable section

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- The actual occupied original native states form a finite set. The
bounding box is used only for finiteness, so its size costs no mass. -/
theorem AtlasData.Valid.finite_native_cell_image
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hB : ∀ w, 0 ≤ B w) (hα : 0 ≤ α)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i)
    (a : Fin d.C₂) (Source : Set Ev) (hSF : Source ⊆ d.F₂ a)
    {mesh : ℝ} (hmesh : 0 < mesh) (aL : ℝ) :
    (d.nativeCell T j γ B aL mesh a '' Source).Finite := by
  classical
  let Cgrid : ℕ := ⌈2*Nk^α/mesh⌉₊
  have hCgrid : 2*Nk^α ≤ (Cgrid : ℝ)*mesh :=
    (div_le_iff₀ hmesh).mp (Nat.le_ceil _)
  apply (Submission.Lib.K4ListedExceptions.integerCodeBox Cgrid (fun _ : Fin 3 => 0)).finite_toSet.subset
  rintro state ⟨x,hx,rfl⟩
  rw [d.nativeCell_eq_baseLineCode]
  have hb := (hd.native_event_bounds hN hB hα hj a x (hSF hx)).2.2.2
  have hq : (d.frameOf T j a).q ≠ 0 := by
    dsimp [AtlasData.frameOf]
    positivity
  change ∀ i, |TrajectoryPlaneTemplates.nativeBase (d.frameOf T j a) x.1
    ((x.2-(d.frameOf T j a).t₀)/(d.frameOf T j a).q) i| ≤ 2*Nk^α at hb
  rw [PacketBaseDiameter.nativeBase_eq_baseAt _ hq] at hb
  have hmem := Submission.Lib.K4ListedExceptions.floor_code_mem_integerCodeBox Cgrid
    (NativeBaseLines.base (d.frameOf T j a) x) (fun _ : Fin 3 => 0) (fun _ => mesh)
    (fun _ => hmesh) (fun i => by
      change |PacketBaseDiameter.baseAt (d.frameOf T j a) x.1 x.2 i-0| ≤ (Cgrid : ℝ)*mesh
      simpa only [sub_zero] using (hb i).trans hCgrid)
  simpa only [Finset.mem_coe,zero_div,Int.floor_zero] using hmem

/-- Exact enumeration is internal: MK filling counts precisely the cells
occupied by this actual efficient original source. -/
theorem AtlasData.Valid.exists_occupied_native_cells
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hB : ∀ w, 0 ≤ B w) (hα : 0 ≤ α)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i)
    (a : Fin d.C₂) [IsFiniteMeasure (ν (γ (d.Χ a)))]
    [IsFiniteMeasure (originalLaw ν E (γ (d.Χ a)))]
    (Λ : Set Ln) (hΛm : MeasurableSet Λ) (hΛA : Λ ⊆ d.A₂ a)
    (Source : Set Ev) (hSm : MeasurableSet Source)
    (hSF : Source ⊆ d.F₂ a) (hSL : Source ⊆ Prod.fst ⁻¹' Λ)
    {mesh width Cmk effFloor : ℝ} (hmesh : 0 < mesh) (hwidth : 0 < width) (heff : 0 ≤ effFloor)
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
    ∃ cells : Finset (Fin 3 → ℤ),
      (↑cells : Set (Fin 3 → ℤ)) = d.nativeCell T j γ B aL mesh a '' Source ∧
      (width^2/(1+4*Nk^α)^3/8)*(effFloor/4)^3 ≤
        (cells.card : ℝ)*(1000*Cmk)^2*mesh^3 := by
  classical
  let hf := hd.finite_native_cell_image hN hB hα hj a Source hSF hmesh aL
  let cells := hf.toFinset
  let code : Fin cells.card → Fin 3 → ℤ := fun i => (cells.equivFin.symm i).val
  have hcode : Function.Injective code :=
    Subtype.val_injective.comp cells.equivFin.symm.injective
  have hcover x (hx : x ∈ Source) :
      d.nativeCell T j γ B aL mesh a x ∈ Set.range code := by
    have hmem : d.nativeCell T j γ B aL mesh a x ∈ cells :=
      hf.mem_toFinset.mpr ⟨x,hx,rfl⟩
    refine ⟨cells.equivFin ⟨_,hmem⟩,?_⟩
    simp only [code,Equiv.symm_apply_apply]
  refine ⟨cells,hf.coe_toFinset,?_⟩
  exact hd.native_occupied_cells_lower hj (Real.one_le_rpow hN hα) a
    Λ hΛm hΛA Source hSm hSF hSL hmesh hwidth heff hCmk hMK aL hθ hb hpos hprior code hcode hcover

end
end Submission.Obl.k4_profile_adapted_degree_reduction
