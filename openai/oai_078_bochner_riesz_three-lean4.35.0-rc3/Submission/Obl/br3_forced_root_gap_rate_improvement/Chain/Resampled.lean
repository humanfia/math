import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.KeyLists
import Submission.Lib.BR3PacketAssembly.IncomingCredit

/-!
# The incoming credit through the faithful resampling

* `credit_entropy_bounds_of_geometry`: the four entropy inputs of the accepted
  `BR3PacketAssembly.resampling_incoming_conditional_entropy` (credit, coarse conversion,
  the two fine-bin predictions), for any finite fine type with an injective integer index,
  from the pointwise credit, literal lists of observations given the key and of keys given
  the observation, and the geometry of the key cell, the aperture strip, the incoming angle
  and the candidate velocity.
* `resampled_credit_of_geometry`: their insertion into that accepted theorem, with the
  observation `Z = (F, J)`.
* `lineCell`: the faithful line cell `F_T` of a candidate (paper: `F_T` records `C_t` and
  both columns of the candidate's line at the endpoint, at the incoming grid), a function
  of the atom and the time box (`lineCell_eq`); `lineCell_close` compares it with the
  incoming key of a site; `nearLabels` lists the grid labels near a given one.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Chain

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information

/-- Filtering a finite type by membership of an injective image in `t`. -/
theorem card_filter_injective_mem_le {W α : Type*} [Fintype W] [DecidableEq α]
    (index : W → α) (hinj : Function.Injective index) (t : Finset α) :
    (Finset.univ.filter fun b => index b ∈ t).card ≤ t.card := by
  apply Finset.card_le_card_of_injOn index
  · intro b hb; exact (Finset.mem_filter.mp hb).2
  · intro b _ b' _ h; exact hinj h

section Bounds

variable {Ω K Z D X W : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
  [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
  [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
  [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]

/-- **The four entropy inputs of the incoming credit from geometry.** -/
theorem credit_entropy_bounds_of_geometry (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hpsum : ∑ ω, p ω = 1) (T : Ω → X) (Dl : Ω → D) (Zl : Ω → Z) (Pf : Ω → K)
    (W₀ : Ω → W) (index : W → ℤ) (hinj : Function.Injective index)
    (vel : Ω → ℂ) (frame center : K → ℂ) (frameD zD : D → ℂ) (velT : X → ℂ)
    {ε w k α A R θ R' : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hw : 0 < w)
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hθ : 0 ≤ θ) (hR' : 0 ≤ R')
    (hbin : ∀ ω, 0 < p ω → index (W₀ ω) = ⌊(vel ω * frame (Pf ω)).im / w⌋)
    (hcredit : ∀ ω, 0 < p ω →
      fiberMass p (fun v => (W₀ v, Pf v)) (W₀ ω, Pf ω) ≤ ε ^ (k - α) * fiberMass p Pf (Pf ω))
    (listZ : K → Finset Z) {nZ : ℕ} (hnZ : 0 < nZ)
    (hZ : ∀ ω, 0 < p ω → Zl ω ∈ listZ (Pf ω)) (hZcard : ∀ κ, (listZ κ).card ≤ nZ)
    (listP : Z → Finset K) {nP : ℕ} (hnP : 0 < nP)
    (hP : ∀ ω, 0 < p ω → Pf ω ∈ listP (Zl ω)) (hPcard : ∀ z, (listP z).card ≤ nP)
    (hframe : ∀ κ, ‖frame κ‖ = 1) (hframeD : ∀ d, ‖frameD d‖ = 1)
    (hcell : ∀ ω, 0 < p ω → ‖vel ω - center (Pf ω)‖ ≤ R)
    (hangle : ∀ ω, 0 < p ω → |(frameD (Dl ω) / frame (Pf ω)).im| ≤ θ)
    (hnormal : ∀ ω, 0 < p ω → |((vel ω - zD (Dl ω)) * frameD (Dl ω)).im| ≤ A)
    (hcand : ∀ ω, 0 < p ω → ‖vel ω - velT (T ω)‖ ≤ R') :
    (k - α) * Real.log (1 / ε) ≤ conditional (tableMeasure p) W₀ Pf ∧
    conditional (tableMeasure p) Zl Pf ≤ Real.log nZ ∧
    conditional (tableMeasure p) W₀ (fun ω => (Dl ω, Zl ω)) ≤
      Real.log ((nP * (⌊2 * (A + 2 * R * θ) / w⌋₊ + 2) : ℕ) : ℝ) ∧
    conditional (tableMeasure p) W₀ (fun ω => (T ω, Zl ω)) ≤
      Real.log ((nP * (⌊2 * R' / w⌋₊ + 2) : ℕ) : ℝ) := by
  classical
  obtain ⟨ω₀, -, hω₀⟩ : ∃ ω ∈ Finset.univ, 0 < p ω := by
    by_contra hcon
    push Not at hcon
    have : (∑ ω, p ω) ≤ 0 := Finset.sum_nonpos (fun ω hω => hcon ω hω)
    linarith
  have : Nonempty Z := ⟨Zl ω₀⟩
  have : Nonempty W := ⟨W₀ ω₀⟩
  refine ⟨?_, Alignment.conditional_le_log_of_support p hp hpsum Zl Pf listZ hnZ hZ hZcard,
    ?_, ?_⟩
  · have h := conditional_ge_of_fiber_bound p hp hpsum W₀ Pf
      (Real.rpow_pos_of_pos hε (k - α)) hcredit
    rw [Real.log_rpow hε] at h
    rw [one_div, Real.log_inv]
    linarith
  · set E := A + 2 * R * θ with hE
    have hE0 : 0 ≤ E := by positivity
    let big : D × Z → Finset ℤ := fun dz => (listP dz.2).biUnion fun κ =>
      Finset.Icc ⌊(binCenter (center κ) (zD dz.1) (frameD dz.1) (frame κ) - E) / w⌋
        ⌊(binCenter (center κ) (zD dz.1) (frameD dz.1) (frame κ) + E) / w⌋
    apply Alignment.conditional_le_log_of_support p hp hpsum W₀ _
      (fun dz => Finset.univ.filter fun b => index b ∈ big dz) (Nat.mul_pos hnP (by omega))
    · intro ω hω
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨Pf ω, hP ω hω, ?_⟩⟩
      rw [hbin ω hω]
      exact floor_div_mem_Icc hw (abs_normal_sub_binCenter_le (hframeD _) (hframe _)
        (hnormal ω hω) (hcell ω hω) (hangle ω hω))
    · intro dz
      refine (card_filter_injective_mem_le index hinj (big dz)).trans ?_
      apply (Finset.card_biUnion_le_card_mul _ _ _ (fun κ _ => card_Icc_floor_le hw hE0)).trans
      exact Nat.mul_le_mul_right _ (hPcard _)
  · let big : X × Z → Finset ℤ := fun xz => (listP xz.2).biUnion fun κ =>
      Finset.Icc ⌊((velT xz.1 * frame κ).im - R') / w⌋ ⌊((velT xz.1 * frame κ).im + R') / w⌋
    apply Alignment.conditional_le_log_of_support p hp hpsum W₀ _
      (fun xz => Finset.univ.filter fun b => index b ∈ big xz) (Nat.mul_pos hnP (by omega))
    · intro ω hω
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨Pf ω, hP ω hω, ?_⟩⟩
      rw [hbin ω hω]
      apply floor_div_mem_Icc hw
      have h1 : (vel ω * frame (Pf ω)).im - (velT (T ω) * frame (Pf ω)).im =
          ((vel ω - velT (T ω)) * frame (Pf ω)).im := by
        rw [sub_mul, Complex.sub_im]
      rw [h1]
      calc |((vel ω - velT (T ω)) * frame (Pf ω)).im|
          ≤ ‖(vel ω - velT (T ω)) * frame (Pf ω)‖ := Complex.abs_im_le_norm _
        _ = ‖vel ω - velT (T ω)‖ := by rw [norm_mul, hframe, mul_one]
        _ ≤ R' := hcand ω hω
    · intro xz
      refine (card_filter_injective_mem_le index hinj (big xz)).trans ?_
      apply (Finset.card_biUnion_le_card_mul _ _ _ (fun κ _ => card_Icc_floor_le hw hR')).trans
      exact Nat.mul_le_mul_right _ (hPcard _)

end Bounds

section Insertion

variable {Ω XType DType G CType FType JType PType WType : Type*}
  [Fintype Ω] [Fintype XType] [Fintype DType] [Fintype G] [Fintype CType]
  [Fintype FType] [Fintype JType] [Fintype PType] [Fintype WType]
  [MeasurableSpace Ω] [MeasurableSpace XType] [MeasurableSpace DType]
  [MeasurableSpace G] [MeasurableSpace CType] [MeasurableSpace FType]
  [MeasurableSpace JType] [MeasurableSpace PType] [MeasurableSpace WType]
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass XType]
  [MeasurableSingletonClass DType] [MeasurableSingletonClass G]
  [MeasurableSingletonClass CType] [MeasurableSingletonClass FType]
  [MeasurableSingletonClass JType] [MeasurableSingletonClass PType]
  [MeasurableSingletonClass WType]

/-- **The faithful resampling with the incoming credit, from geometry.** The accepted
`resampling_incoming_conditional_entropy` with all four entropy inputs derived from the
pointwise credit, the literal key/observation lists and the geometry. -/
theorem resampled_credit_of_geometry
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hpsum : ∑ ω, p ω = 1)
    (Xl : Ω → XType) (Dl : Ω → DType) (Yl : Ω → G) (Cl : Ω → CType)
    (Fl : Ω → FType) (Jl : Ω → JType) (Pf : Ω → PType) (W₀ : Ω → WType)
    (cD : DType → CType) (cG : G → CType) (cFJ : FType × JType → CType)
    (f : XType × CType × JType → FType)
    (hCD : ∀ ω, 0 < p ω → Cl ω = cD (Dl ω))
    (hCY : ∀ ω, 0 < p ω → Cl ω = cG (Yl ω))
    (hCFJ : ∀ ω, 0 < p ω → Cl ω = cFJ (Fl ω, Jl ω))
    (hF : ∀ ω, 0 < p ω → Fl ω = f (Xl ω, Cl ω, Jl ω))
    (index : WType → ℤ) (hinj : Function.Injective index)
    (vel : Ω → ℂ) (frame center : PType → ℂ) (frameD zD : DType → ℂ) (velT : XType → ℂ)
    {ε w k α A R θ R' : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hw : 0 < w)
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hθ : 0 ≤ θ) (hR' : 0 ≤ R')
    (hbin : ∀ ω, 0 < p ω → index (W₀ ω) = ⌊(vel ω * frame (Pf ω)).im / w⌋)
    (hcredit : ∀ ω, 0 < p ω →
      fiberMass p (fun v => (W₀ v, Pf v)) (W₀ ω, Pf ω) ≤ ε ^ (k - α) * fiberMass p Pf (Pf ω))
    (listZ : PType → Finset (FType × JType)) {nZ : ℕ} (hnZ : 0 < nZ)
    (hZ : ∀ ω, 0 < p ω → (Fl ω, Jl ω) ∈ listZ (Pf ω)) (hZcard : ∀ κ, (listZ κ).card ≤ nZ)
    (listP : FType × JType → Finset PType) {nP : ℕ} (hnP : 0 < nP)
    (hP : ∀ ω, 0 < p ω → Pf ω ∈ listP (Fl ω, Jl ω)) (hPcard : ∀ z, (listP z).card ≤ nP)
    (hframe : ∀ κ, ‖frame κ‖ = 1) (hframeD : ∀ d, ‖frameD d‖ = 1)
    (hcell : ∀ ω, 0 < p ω → ‖vel ω - center (Pf ω)‖ ≤ R)
    (hangle : ∀ ω, 0 < p ω → |(frameD (Dl ω) / frame (Pf ω)).im| ≤ θ)
    (hnormal : ∀ ω, 0 < p ω → |((vel ω - zD (Dl ω)) * frameD (Dl ω)).im| ≤ A)
    (hcand : ∀ ω, 0 < p ω → ‖vel ω - velT (Xl ω)‖ ≤ R') :
    let μ := tableMeasure (Submission.Lib.BR3PacketAssembly.resampledTable p
      (fun ω => (Fl ω, Jl ω)) Yl)
    conditional μ (fun z => Xl z.1) (fun z => (Dl z.1, Jl z.1)) ≤
      conditional μ (fun z => Xl z.1) (fun z => (z.2, Jl z.1)) -
        (k - α) * Real.log (1 / ε) + Real.log nZ +
        Real.log ((nP * (⌊2 * (A + 2 * R * θ) / w⌋₊ + 2) : ℕ) : ℝ) +
        Real.log ((nP * (⌊2 * R' / w⌋₊ + 2) : ℕ) : ℝ) +
          conditional (tableMeasure p) Yl (fun ω => (Dl ω, Cl ω, Jl ω)) := by
  obtain ⟨hc, hz, hd, hx⟩ := credit_entropy_bounds_of_geometry p hp hpsum Xl Dl
    (fun ω => (Fl ω, Jl ω)) Pf W₀ index hinj vel frame center frameD zD velT hε hε1 hw
    hA hR hθ hR' hbin hcredit listZ hnZ hZ hZcard listP hnP hP hPcard hframe hframeD
    hcell hangle hnormal hcand
  have h := Submission.Lib.BR3PacketAssembly.resampling_incoming_conditional_entropy p hp hpsum
    Xl Dl Yl Cl Fl Jl Pf W₀ cD cG cFJ f hCD hCY hCFJ hF
    (k := (k - α) * Real.log (1 / ε)) (α := 0) (by simpa using hc) hz hd hx
  dsimp only at h ⊢
  linarith

end Insertion

/-! ## The faithful line cell -/

/-- **The faithful line cell** of a candidate atom with velocity `V` and root-time position
`X` (paper: `F_T` records `C_t` and both columns of the candidate's line at the endpoint):
the incoming grid label of the line through `X` with velocity `V` at the time box of `c`.
-/
noncomputable def lineCell (S : PacketSystem) (C u : ℝ) (j : Fin 16) (c : ℝ) (V X : E2) :
    ℝ × (Fin 4 → ℤ) :=
  PacketSystem.bufferedKey S C S.t u j c V (X + (c - 1 / 2) • V)

/-- The line cell depends on the time only through its box center. -/
theorem lineCell_eq (S : PacketSystem) (C u : ℝ) (j : Fin 16) (c : ℝ) (V X : E2) :
    lineCell S C u j c V X =
      (PacketSystem.earlierCenter S S.t c,
        Submission.Lib.BR3PacketCut.complexColumnGrid
          (Submission.Lib.BR3PacketCut.transportBufferWidth S.ε C S.t u) j (planeComplex V)
          (planeComplex (X + (PacketSystem.earlierCenter S S.t c - 1 / 2) • V))) := by
  unfold lineCell PacketSystem.bufferedKey PacketSystem.earlierPosition
  congr 3
  module

/-- **The line cell near the incoming key.** If the candidate's velocity is within `M`
velocity meshes of the site's and its line at the box center within `M` position meshes of
the site's transported position, the line cell has the key's time and indices within
`M + 2`. -/
theorem lineCell_close {S : PacketSystem} {C u : ℝ} (hC : 0 < C) (hε : 0 < S.ε)
    (j : Fin 16) {c : ℝ} {V X W Y : E2} {M : ℕ}
    (hv : ‖V - W‖ ≤ M * (64 * (C * S.ε ^ u)))
    (hx : ‖(X + (PacketSystem.earlierCenter S S.t c - 1 / 2) • V) -
      (Y + (PacketSystem.earlierCenter S S.t c - c) • W)‖ ≤
        M * (64 * (2 * C * S.ε ^ (S.t + u)))) :
    (lineCell S C u j c V X).1 = (PacketSystem.bufferedKey S C S.t u j c W Y).1 ∧
      ∀ i, |(lineCell S C u j c V X).2 i - (PacketSystem.bufferedKey S C S.t u j c W Y).2 i| ≤
        (M : ℤ) + 2 := by
  rw [lineCell_eq]
  refine ⟨rfl, ?_⟩
  have hj0 : (0 : ℝ) ≤ (j : ℕ) / 16 := by positivity
  have hj1 : ((j : ℕ) : ℝ) / 16 < 1 := by
    rw [div_lt_one (by norm_num)]
    exact_mod_cast (show (j : ℕ) < 16 from j.isLt)
  have hwv : 0 < 64 * (C * S.ε ^ u) := by positivity
  have hwx : 0 < 64 * (2 * C * S.ε ^ (S.t + u)) := by positivity
  set P := X + (PacketSystem.earlierCenter S S.t c - 1 / 2) • V
  set Q := PacketSystem.earlierPosition S S.t c W Y with hQ
  have hQ' : Q = Y + (PacketSystem.earlierCenter S S.t c - c) • W := rfl
  have hvv : ‖planeComplex V - planeComplex W‖ ≤ M * (64 * (C * S.ε ^ u)) := by
    rw [← map_sub, planeComplex_norm]; exact hv
  have hxx : ‖planeComplex P - planeComplex Q‖ ≤ M * (64 * (2 * C * S.ε ^ (S.t + u))) := by
    rw [← map_sub, planeComplex_norm, hQ']; exact hx
  have hre : ∀ a b : ℂ, |a.re - b.re| ≤ ‖a - b‖ := fun a b => by
    rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have him : ∀ a b : ℂ, |a.im - b.im| ≤ ‖a - b‖ := fun a b => by
    rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
  intro i
  simp only [Submission.Lib.BR3PacketCut.complexColumnGrid,
    Submission.Lib.BR3PacketCut.complexColumns, Submission.Lib.BR3PacketCut.transportBufferWidth]
  fin_cases i
  · exact abs_floor_div_sub_le hwv hj0 hj1 hj0 hj1 ((hre _ _).trans hvv)
  · exact abs_floor_div_sub_le hwv hj0 hj1 hj0 hj1 ((him _ _).trans hvv)
  · exact abs_floor_div_sub_le hwx hj0 hj1 hj0 hj1 ((hre _ _).trans hxx)
  · exact abs_floor_div_sub_le hwx hj0 hj1 hj0 hj1 ((him _ _).trans hxx)

/-- The grid labels with the same time and indices within `L` of `g`. -/
noncomputable def nearLabels (g : ℝ × (Fin 4 → ℤ)) (L : ℕ) : Finset (ℝ × (Fin 4 → ℤ)) :=
  ({g.1} : Finset ℝ) ×ˢ Fintype.piFinset (fun i => Finset.Icc (g.2 i - L) (g.2 i + L))

theorem mem_nearLabels {g g' : ℝ × (Fin 4 → ℤ)} {L : ℕ} :
    g' ∈ nearLabels g L ↔ g'.1 = g.1 ∧ ∀ i, |g'.2 i - g.2 i| ≤ L := by
  unfold nearLabels
  rw [Finset.mem_product, Finset.mem_singleton, Fintype.mem_piFinset]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  rw [Finset.mem_Icc, abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem card_nearLabels (g : ℝ × (Fin 4 → ℤ)) (L : ℕ) :
    (nearLabels g L).card = (2 * L + 1) ^ 4 := by
  unfold nearLabels
  rw [Finset.card_product, Finset.card_singleton, one_mul, Fintype.card_piFinset]
  have hc : ∀ i, (Finset.Icc (g.2 i - L) (g.2 i + L)).card = 2 * L + 1 := by
    intro i; rw [Int.card_Icc]; omega
  simp only [hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Submission.Obl.br3_forced_root_gap_rate_improvement.Chain
