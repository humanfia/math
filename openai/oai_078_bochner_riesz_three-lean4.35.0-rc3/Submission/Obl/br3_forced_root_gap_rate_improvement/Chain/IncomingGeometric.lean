import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.IncomingFactory
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricSamples
import Submission.Obl.br3_forced_root_gap_rate_improvement.PreparedWinner
import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceFaithful.PartitionLineRepayment

/-!
# The incoming-information factory on the geometric cut family

`Chain.incoming_information_factory` instantiated with the actual objects of the prepared cut:
localizers `J = (geo, aux)` of a `GeometricCutFamily` (literal label `geometricLabel`, nominal
anchor/velocity/position), local systems `winningSystem (F.localSystem geo) (prep geo) aux`, the
parent's literal `LineTransportData` with `NativeCoding`, the candidate atom `partitionAtom` and
the faithful observation `partitionCell`.  Every localizer, cell and list fact is derived from
the native coordinates; the only inputs are the chain state's incoming fields and the literal
local candidate proximities (sharp velocity `Rv ρ_t`, line displacement `K ε^-θ ε^(a+t-r)/2`).
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Chain

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3PacketAssembly

theorem geometricLabel_geometricTag (S : PacketSystem) (r b : ℝ) (O : Fin S.m) :
    Cut.geometricLabel S r b (Cut.geometricTag S r b O) =
      Cut.nominalGridLocalizerLabel S.ε r (S.ε ^ b) (S.c O) (S.W O) (S.Y O) := by
  unfold Cut.geometricLabel Cut.geometricTag
  rw [Equiv.symm_apply_apply]

section Coordinates

variable {S : PacketSystem} {B B' : ClassBounds}
  {r b floorPower C' Q E Kenergy : ℝ} {H : ℕ → ℝ}
  (F : Cut.GeometricCutFamily S B B' r b floorPower C' Q E Kenergy H)

/-- The native local coordinates of a site in its winning local system. -/
theorem winning_site_coords {q : ℕ} (prep : ∀ j : Cut.GeometricIndex S r b,
    Fin (F.localSystem j).n → Fin q) (j : Cut.GeometricIndex S r b × Fin q) (O : Fin S.m)
    (hO : Cut.geometricTag S r b O = j.1) :
    let Sj := winningSystem (F.localSystem j.1) (prep j.1) j.2
    let O' := Cut.geometricSite S r b j.1 O
    Sj.ε = S.ε ∧ Sj.t = S.t - r ∧
    Sj.c O' = (S.c O - Cut.geometricAnchor S r b j.1) / S.ε ^ r + 1 / 2 ∧
    Sj.W O' = (S.ε ^ b)⁻¹ • (S.W O - Cut.geometricVelocity S r b j.1) ∧
    Sj.Y O' = (S.ε ^ r * S.ε ^ b)⁻¹ • (S.Y O - Cut.geometricPosition S r b j.1 -
      (S.c O - Cut.geometricAnchor S r b j.1) • Cut.geometricVelocity S r b j.1) ∧
    Sj.V = (F.roots j.1).V ∧ Sj.X = (F.roots j.1).X := by
  have hrec := Cut.geometricSite_recover S r b j.1 O hO
  refine ⟨rfl, rfl, ?_, ?_, ?_, rfl, rfl⟩
  · show Cut.nominalLocalTime (S.ε ^ r) (Cut.geometricAnchor S r b j.1)
      (S.c (Cut.fiberObservation (Cut.geometricTag S r b) j.1 (Cut.geometricSite S r b j.1 O))) = _
    rw [hrec]
    rfl
  · show Cut.nominalLocalVelocity (S.ε ^ b) (Cut.geometricVelocity S r b j.1)
      (S.W (Cut.fiberObservation (Cut.geometricTag S r b) j.1 (Cut.geometricSite S r b j.1 O))) = _
    rw [hrec]
    rfl
  · show Cut.nominalLocalPosition (S.ε ^ b) (S.ε ^ r) (Cut.geometricAnchor S r b j.1)
      (Cut.geometricVelocity S r b j.1) (Cut.geometricPosition S r b j.1)
      (S.c (Cut.fiberObservation (Cut.geometricTag S r b) j.1 (Cut.geometricSite S r b j.1 O)))
      (S.Y (Cut.fiberObservation (Cut.geometricTag S r b) j.1 (Cut.geometricSite S r b j.1 O))) = _
    rw [hrec]
    rfl

end Coordinates

/-! ## From local to global proximity -/

theorem globalVel_sub_le {ε b u Rv : ℝ} (hε : 0 < ε) (VJ Vi W : E2)
    (h : ‖Vi - (ε ^ b)⁻¹ • (W - VJ)‖ ≤ Rv * ε ^ (u - b)) :
    ‖globalVel ε b VJ Vi - W‖ ≤ Rv * ε ^ u := by
  have hεb : 0 < ε ^ b := Real.rpow_pos_of_pos hε b
  have e : globalVel ε b VJ Vi - W = ε ^ b • (Vi - (ε ^ b)⁻¹ • (W - VJ)) := by
    unfold globalVel
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hεb.ne', one_smul]
    abel
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hεb]
  calc ε ^ b * ‖Vi - (ε ^ b)⁻¹ • (W - VJ)‖ ≤ ε ^ b * (Rv * ε ^ (u - b)) :=
        mul_le_mul_of_nonneg_left h hεb.le
    _ = Rv * ε ^ u := by
        rw [mul_left_comm, ← Real.rpow_add hε]; congr 2; ring

theorem globalLine_sub_le {ε r b Cr c τ L : ℝ} (hε : 0 < ε) (VJ XJ Vi Xi W Y : E2)
    (h : ‖(ε ^ r * ε ^ b)⁻¹ • (Y - XJ - (c - Cr) • VJ) - Xi -
      ((c - Cr) / ε ^ r + 1 / 2 - 1 / 2) • Vi‖ ≤ L) :
    ‖(globalPos ε r b Cr VJ XJ Vi Xi + (τ - 1 / 2) • globalVel ε b VJ Vi) -
        (Y + (τ - c) • W)‖ ≤
      ε ^ r * ε ^ b * L + |τ - c| * ‖globalVel ε b VJ Vi - W‖ := by
  have hεr : 0 < ε ^ r := Real.rpow_pos_of_pos hε r
  have hεb : 0 < ε ^ b := Real.rpow_pos_of_pos hε b
  have hrb : ε ^ (r + b) = ε ^ r * ε ^ b := Real.rpow_add hε r b
  set Yl := (ε ^ r * ε ^ b)⁻¹ • (Y - XJ - (c - Cr) • VJ) with hYl
  have hY : Y = XJ + (c - Cr) • VJ + (ε ^ r * ε ^ b) • Yl := by
    rw [hYl, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]; abel
  have e : (globalPos ε r b Cr VJ XJ Vi Xi + (τ - 1 / 2) • globalVel ε b VJ Vi) -
      (Y + (τ - c) • W) =
      -((ε ^ r * ε ^ b) • (Yl - Xi - ((c - Cr) / ε ^ r + 1 / 2 - 1 / 2) • Vi)) +
        (τ - c) • (globalVel ε b VJ Vi - W) := by
    rw [hY]
    unfold globalPos globalVel
    rw [hrb]
    have h1 : (ε ^ r * ε ^ b) * ((c - Cr) / ε ^ r + 1 / 2 - 1 / 2) = ε ^ b * (c - Cr) := by
      field_simp
      ring
    simp only [smul_sub, smul_add, smul_smul, h1]
    module
  rw [e]
  calc ‖-((ε ^ r * ε ^ b) • (Yl - Xi - ((c - Cr) / ε ^ r + 1 / 2 - 1 / 2) • Vi)) +
        (τ - c) • (globalVel ε b VJ Vi - W)‖
      ≤ ‖(ε ^ r * ε ^ b) • (Yl - Xi - ((c - Cr) / ε ^ r + 1 / 2 - 1 / 2) • Vi)‖ +
        ‖(τ - c) • (globalVel ε b VJ Vi - W)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg]
    _ ≤ ε ^ r * ε ^ b * L + |τ - c| * ‖globalVel ε b VJ Vi - W‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (by positivity : (0 : ℝ) < ε ^ r * ε ^ b)]
        exact add_le_add (mul_le_mul_of_nonneg_left h (by positivity)) le_rfl

/-- The parent's literal `(box, sourceKey)` cell of a site is the local line cell `localCellOf`
of its native local coordinates. -/
theorem sourceCell_eq_localCellOf (S' : PacketSystem) {ε t r Cr a c : ℝ} (ov ox : ℤ → E2)
    (i : Fin S'.n) (O : Fin S'.m) (hε : S'.ε = ε) (ht : S'.t = t - r)
    (hc : S'.c O = (c - Cr) / ε ^ r + 1 / 2) :
    (S'.box (S'.c O), PacketSystem.LineTransportData.sourceKey S' a ov ox i (S'.box (S'.c O))) =
      localCellOf ε t r Cr a ov ox (S'.V i) (S'.X i) c := by
  have hnt : S'.nt = TimeBoxes.exponent ε (t - r) := by
    unfold PacketSystem.nt TimeBoxes.exponent
    rw [hε, ht]
  have hbox : ∀ y, S'.box y = TimeBoxes.box (TimeBoxes.exponent ε (t - r)) y := by
    intro y
    unfold PacketSystem.box TimeBoxes.box
    rw [hnt]
  have hcenter : ∀ k, S'.boxCenter k = TimeBoxes.center (TimeBoxes.exponent ε (t - r)) k := by
    intro k
    unfold PacketSystem.boxCenter TimeBoxes.center
    rw [hnt]
  unfold localCellOf localBox PacketSystem.LineTransportData.sourceKey
  rw [hbox, hc, hcenter, hε, ht]

open scoped Submission.Obl.br3_forced_root_gap_rate_improvement.Cut in
/-- **The incoming information on the geometric cut.**  `incoming_information_factory` at the
actual objects: localizers `J = (geo, aux)` of a `GeometricCutFamily` with numerical tags in
`Fin q`, local systems `winningSystem (Fam.localSystem geo) (prep geo) aux`, the candidate atom
`partitionAtom` and the parent's faithful cell `partitionCell data tag` with its literal
`NativeCoding` at the local depth `a J = (HP - t)/2 - h - b`.  The localizer label, the decoded
cells, the local times and the global closeness are derived from the native coordinates; the
inputs are the chain state's incoming fields and the literal local candidate proximities: the
sharp velocity `‖V_i - W_O'‖ ≤ Rv ε^(a + h)` and the repayment's line displacement
`K ε^-θ ε^(a + t_loc)/2`, with `K ε^-θ + Rv ≤ 64 C M`. -/
theorem incoming_information_geometric {Tst : ScoreTest} {B : ClassBounds} {γ : ℝ}
    (hT : Tst.Valid B γ) {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (x : ExtendedLaw Tst.system Tst.aperture Ω) (j₀ : Fin 16) {Key : Type} [DecidableEq Key]
    (key : Ω → Key) (keyGeo : Key → ℝ × (Fin 4 → ℤ)) (frame : Key → ℂ) {k η h C s : ℝ}
    (hC : 1 ≤ C) {Ntag : ℕ} (hNtag : 0 < Ntag)
    (hframe : ∀ κ, ‖frame κ‖ = 1)
    (hgeo : ∀ ω, 0 < x.probability ω →
      keyGeo (key ω) = PacketSystem.bufferedKey Tst.system C Tst.system.t
        ((Tst.system.HP - Tst.system.t) / 2 - h) j₀ (Tst.system.c (x.site ω))
        (Tst.system.W (x.site ω)) (Tst.system.Y (x.site ω)))
    (hangle : ∀ ω, 0 < x.probability ω →
      |(apertureFrame (Tst.aperture (x.label ω)) / frame (key ω)).im| ≤
        C * Tst.system.ε ^ h)
    (htag : ∀ ω₀, ((Finset.univ.filter fun ω => 0 < x.probability ω ∧
      keyGeo (key ω) = keyGeo (key ω₀)).image key).card ≤ Ntag)
    (hpoint : ∀ ω, 0 < x.probability ω →
      fiberMass x.probability
          (fun v => (normalBin (frame (key v))
              (Tst.system.ε ^ ((Tst.system.HP - Tst.system.t) / 2))
              (Tst.system.W (x.site v)), key v))
          (normalBin (frame (key ω))
              (Tst.system.ε ^ ((Tst.system.HP - Tst.system.t) / 2))
              (Tst.system.W (x.site ω)), key ω) ≤
        Tst.system.ε ^ (k - η) * fiberMass x.probability key (key ω))
    (hdepth : ∀ ω, 0 < x.probability ω →
      (Tst.system.HP - Tst.system.t) / 2 - s ≤ (Tst.aperture (x.label ω)).a)
    {r b : ℝ} (hr : 0 ≤ r) (hrt : r ≤ Tst.system.t) (hb : 0 ≤ b) (hh : 0 ≤ h)
    (hbu : b ≤ (Tst.system.HP - Tst.system.t) / 2 - h)
    {B₁ B' : ClassBounds} {floorPower C' Q E Kenergy : ℝ} {H : ℕ → ℝ}
    (Fam : Cut.GeometricCutFamily Tst.system B₁ B' r b floorPower C' Q E Kenergy H)
    {q : ℕ} (hq : 0 < q)
    (prep : ∀ j : Cut.GeometricIndex Tst.system r b, Fin (Fam.localSystem j).n → Fin q)
    {Ω' : Type} [Fintype Ω'] [MeasurableSpace Ω'] [MeasurableSingletonClass Ω']
    (p' : Ω' → ℝ) (hp' : ∀ ω', 0 ≤ p' ω') (π : Ω' → Ω)
    (hmarg : ∀ ω, x.probability ω =
      ∑ ω' ∈ Finset.univ.filter (fun ω' => π ω' = ω), p' ω')
    (tag : Ω' → Cut.GeometricIndex Tst.system r b × Fin q)
    (htagged : ∀ ω', 0 < p' ω' →
      (tag ω').1 = Cut.geometricTag Tst.system r b (x.site (π ω')))
    (atom : ∀ j : Cut.GeometricIndex Tst.system r b × Fin q,
      Ω' → Fin (winningSystem (Fam.localSystem j.1) (prep j.1) j.2).n)
    (data : ∀ j : Cut.GeometricIndex Tst.system r b × Fin q,
      PacketSystem.LineTransportData (winningSystem (Fam.localSystem j.1) (prep j.1) j.2) Ω')
    (a θ : Cut.GeometricIndex Tst.system r b × Fin q → ℝ)
    (ov ox : Cut.GeometricIndex Tst.system r b × Fin q → ℤ → E2)
    (hcode : ∀ j ω', 0 < p' ω' → tag ω' = j →
      (data j).NativeCoding (fun ω' => Cut.geometricSite Tst.system r b j.1 (x.site (π ω')))
        (atom j) (a j) (ov j) (ox j))
    (ha : ∀ j ω', 0 < p' ω' → tag ω' = j →
      a j = (Tst.system.HP - Tst.system.t) / 2 - h - b)
    {Rv K : ℝ} (hRv : 0 ≤ Rv) (hK : 0 ≤ K) (M : ℕ)
    (hM : ∀ j ω', 0 < p' ω' → tag ω' = j →
      K * Tst.system.ε ^ (-θ j) + Rv ≤ 64 * C * M)
    (hfine : ∀ j ω', 0 < p' ω' → tag ω' = j →
      ‖(winningSystem (Fam.localSystem j.1) (prep j.1) j.2).V (atom j ω') -
        (winningSystem (Fam.localSystem j.1) (prep j.1) j.2).W
          (Cut.geometricSite Tst.system r b j.1 (x.site (π ω')))‖ ≤
        Rv * Tst.system.ε ^ (a j + h))
    (hmove : ∀ j ω', 0 < p' ω' → tag ω' = j →
      ‖(winningSystem (Fam.localSystem j.1) (prep j.1) j.2).Y
          (Cut.geometricSite Tst.system r b j.1 (x.site (π ω'))) -
        (winningSystem (Fam.localSystem j.1) (prep j.1) j.2).X (atom j ω') -
        ((winningSystem (Fam.localSystem j.1) (prep j.1) j.2).c
          (Cut.geometricSite Tst.system r b j.1 (x.site (π ω'))) - (1 / 2 : ℝ)) •
          (winningSystem (Fam.localSystem j.1) (prep j.1) j.2).V (atom j ω')‖ ≤
        K * (winningSystem (Fam.localSystem j.1) (prep j.1) j.2).ε ^ (-θ j) *
          ((winningSystem (Fam.localSystem j.1) (prep j.1) j.2).ε ^
            (a j + (winningSystem (Fam.localSystem j.1) (prep j.1) j.2).t) / 2)) :
    (k - η) * Real.log (1 / Tst.system.ε) -
        Real.log ((((⌊64 * C⌋₊ + 2) * (⌊64 * C⌋₊ + 2)) * ((⌊224 * C⌋₊ + 2) * (⌊224 * C⌋₊ + 2)) *
          q * (2 * (M + 2) + 1) ^ 4 : ℕ) : ℝ) -
        Real.log (((2 * (M + 2) + 1) ^ 4 * Ntag : ℕ) *
          (2 * Tst.system.ε ^ (-s) + 512 * C ^ 2 + 2)) -
        Real.log (((2 * (M + 2) + 1) ^ 4 * Ntag : ℕ) * (2 * Rv + 2)) -
        Real.log ((4 * 81 : ℕ) : ℝ) -
        Real.log ((4 * (((⌊64 * C⌋₊ + 2) * (⌊64 * C⌋₊ + 2)) *
          ((⌊384 * C⌋₊ + 2) * (⌊384 * C⌋₊ + 2))) : ℕ) : ℝ) ≤
      information (tableMeasure p')
        (Cut.partitionAtom (fun j : Cut.GeometricIndex Tst.system r b × Fin q =>
          winningSystem (Fam.localSystem j.1) (prep j.1) j.2) tag atom)
        (fun ω' => x.label (π ω')) (Cut.partitionCell data tag) := by
  classical
  have hS := hT.1
  have hε : 0 < Tst.system.ε := hS.1
  have hε1 : Tst.system.ε < 1 := hS.2.1
  have hC0 : 0 < C := by linarith
  have hcmem : ∀ O, Tst.system.c O ∈ Set.Icc (0 : ℝ) 1 :=
    fun O => (hS.2.2.2.2.2.2.2.2.2.2.2.2.2 O).1
  -- the decoded parent cell (the raw index on localizers without current mass)
  let pos : Cut.GeometricIndex Tst.system r b × Fin q → Prop :=
    fun j => ∃ ω', 0 < p' ω' ∧ tag ω' = j
  let decode : (Σ j, Fin (data j).nCell) →
      (Cut.GeometricIndex Tst.system r b × Fin q) × (ℤ × ((ℤ × ℤ) × (ℤ × ℤ))) :=
    fun f => if pos f.1 then (f.1, (data f.1).cellDecode f.2)
      else (f.1, ((f.2 : ℕ) : ℤ), (0, 0), (0, 0))
  have hdec : Function.Injective decode := by
    rintro ⟨j, c⟩ ⟨j', c'⟩ hjc
    have hj : j = j' := by
      simp only [decode] at hjc
      split_ifs at hjc <;> exact (Prod.ext_iff.mp hjc).1
    subst hj
    simp only [decode] at hjc
    split_ifs at hjc with hp
    · obtain ⟨ω', hω', hω'j⟩ := hp
      have := (hcode j ω' hω' hω'j).1 (Prod.ext_iff.mp hjc).2
      rw [this]
    · have h2 : ((c : ℕ) : ℤ) = ((c' : ℕ) : ℤ) := (Prod.ext_iff.mp (Prod.ext_iff.mp hjc).2).1
      have : c = c' := Fin.ext (by exact_mod_cast h2)
      rw [this]
  refine incoming_information_factory hT x j₀ key keyGeo frame hC hNtag hframe hgeo hangle htag
    hpoint hdepth hr hrt hb hbu p' hp' π hmarg
    (Cut.partitionAtom (fun j : Cut.GeometricIndex Tst.system r b × Fin q =>
      winningSystem (Fam.localSystem j.1) (prep j.1) j.2) tag atom)
    tag (Cut.partitionCell data tag)
    (fun j : Cut.GeometricIndex Tst.system r b × Fin q => Cut.geometricLabel Tst.system r b j.1)
    hq ?_
    (fun j : Cut.GeometricIndex Tst.system r b × Fin q => Cut.geometricAnchor Tst.system r b j.1)
    (fun j : Cut.GeometricIndex Tst.system r b × Fin q => Cut.geometricVelocity Tst.system r b j.1)
    (fun j : Cut.GeometricIndex Tst.system r b × Fin q => Cut.geometricPosition Tst.system r b j.1)
    ov ox decode hdec
    (fun ω' => (winningSystem (Fam.localSystem (tag ω').1) (prep (tag ω').1) (tag ω').2).V
      (atom (tag ω') ω'))
    (fun ω' => (winningSystem (Fam.localSystem (tag ω').1) (prep (tag ω').1) (tag ω').2).X
      (atom (tag ω') ω'))
    (fun A : (Σ j : Cut.GeometricIndex Tst.system r b × Fin q,
        Fin (winningSystem (Fam.localSystem j.1) (prep j.1) j.2).n) =>
      planeComplex (globalVel Tst.system.ε b (Cut.geometricVelocity Tst.system r b A.1.1)
        ((winningSystem (Fam.localSystem A.1.1) (prep A.1.1) A.1.2).V A.2)))
    hRv M ?_
  · -- label fibers: the geometric index is determined by its label
    intro g
    by_cases hne : (Finset.univ.filter fun J : Cut.GeometricIndex Tst.system r b × Fin q =>
        Cut.geometricLabel Tst.system r b J.1 = g).Nonempty
    · obtain ⟨J₀, hJ₀⟩ := hne
      rw [Finset.mem_filter] at hJ₀
      calc (Finset.univ.filter fun J : Cut.GeometricIndex Tst.system r b × Fin q =>
            Cut.geometricLabel Tst.system r b J.1 = g).card
          ≤ (Finset.univ.image (fun i : Fin q => (J₀.1, i))).card := by
            apply Finset.card_le_card
            intro J hJ
            rw [Finset.mem_filter] at hJ
            rw [Finset.mem_image]
            refine ⟨J.2, Finset.mem_univ _, ?_⟩
            have h1 : J.1 = J₀.1 := Cut.geometricLabel_injective _ _ _ (hJ.2.trans hJ₀.2.symm)
            rw [← h1]
        _ ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_image_le
        _ = q := by simp
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  · intro ω' hω'
    have hO : Cut.geometricTag Tst.system r b (x.site (π ω')) = (tag ω').1 :=
      (htagged ω' hω').symm
    obtain ⟨-, -, hc, hW, hY, -, -⟩ := winning_site_coords Fam prep (tag ω') (x.site (π ω')) hO
    have hpos : pos (tag ω') := ⟨ω', hω', rfl⟩
    have haj := ha (tag ω') ω' hω' rfl
    have hexp : a (tag ω') + h = (Tst.system.HP - Tst.system.t) / 2 - b := by rw [haj]; ring
    -- the sharp velocity, globally
    have hvel : ‖globalVel Tst.system.ε b (Cut.geometricVelocity Tst.system r b (tag ω').1)
        ((winningSystem (Fam.localSystem (tag ω').1) (prep (tag ω').1) (tag ω').2).V
          (atom (tag ω') ω')) - Tst.system.W (x.site (π ω'))‖ ≤
        Rv * Tst.system.ε ^ ((Tst.system.HP - Tst.system.t) / 2) := by
      have h1 := hfine (tag ω') ω' hω' rfl
      rw [hW, hexp] at h1
      exact globalVel_sub_le hε _ _ _ h1
    have hM' := hM (tag ω') ω' hω' rfl
    have hKθ : 0 ≤ K * Tst.system.ε ^ (-θ (tag ω')) :=
      mul_nonneg hK (Real.rpow_nonneg hε.le _)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · show Cut.geometricLabel Tst.system r b (tag ω').1 = _
      rw [htagged ω' hω']
      exact geometricLabel_geometricTag _ _ _ _
    · show (if pos (tag ω') then (tag ω', (data (tag ω')).cellDecode ((data (tag ω')).cell ω'))
        else _) = _
      rw [if_pos hpos, (hcode (tag ω') ω' hω' rfl).2.1 ω', haj]
      exact Prod.ext rfl (sourceCell_eq_localCellOf _ _ _ _ _ rfl rfl hc)
    · show (Tst.system.c (x.site (π ω')) - Cut.geometricAnchor Tst.system r b (tag ω').1) /
          Tst.system.ε ^ r + 1 / 2 ∈ Set.Icc (0 : ℝ) 1
      rw [← hc]
      exact ((winningSystem_inClass (Fam.valid (tag ω').1) (prep (tag ω').1)
        (tag ω').2).2.2.2.2.2.2.2.2.2.2.2.2.2 _).1
    · calc _ ≤ Rv * Tst.system.ε ^ ((Tst.system.HP - Tst.system.t) / 2) := hvel
        _ ≤ Rv * Tst.system.ε ^ ((Tst.system.HP - Tst.system.t) / 2 - h) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge hε hε1.le (by linarith)) hRv
        _ ≤ (64 * C * M) * Tst.system.ε ^ ((Tst.system.HP - Tst.system.t) / 2 - h) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hε.le _)
        _ = _ := by ring
    · have h1 := hmove (tag ω') ω' hω' rfl
      rw [hY, hc,
        show (winningSystem (Fam.localSystem (tag ω').1) (prep (tag ω').1) (tag ω').2).ε =
          Tst.system.ε from rfl,
        show (winningSystem (Fam.localSystem (tag ω').1) (prep (tag ω').1) (tag ω').2).t =
          Tst.system.t - r from rfl] at h1
      refine (globalLine_sub_le (τ := PacketSystem.earlierCenter Tst.system Tst.system.t
        (Tst.system.c (x.site (π ω')))) hε _ _ _ _ _ _ h1).trans ?_
      have he0 : 0 ≤ Tst.system.ε ^ (Tst.system.t + ((Tst.system.HP - Tst.system.t) / 2 - h)) :=
        Real.rpow_nonneg hε.le _
      have hpow : Tst.system.ε ^ r * Tst.system.ε ^ b *
          Tst.system.ε ^ (a (tag ω') + (Tst.system.t - r)) =
          Tst.system.ε ^ (Tst.system.t + ((Tst.system.HP - Tst.system.t) / 2 - h)) := by
        rw [← Real.rpow_add hε, ← Real.rpow_add hε]
        congr 1
        rw [haj]
        ring
      have hfirst : Tst.system.ε ^ r * Tst.system.ε ^ b * (K * Tst.system.ε ^ (-θ (tag ω')) *
          (Tst.system.ε ^ (a (tag ω') + (Tst.system.t - r)) / 2)) =
          K * Tst.system.ε ^ (-θ (tag ω')) / 2 *
            Tst.system.ε ^ (Tst.system.t + ((Tst.system.HP - Tst.system.t) / 2 - h)) := by
        rw [← hpow]
        ring
      have hτ := PacketSystem.earlierCenter_near (S := Tst.system) (r := Tst.system.t) hε
        (hcmem (x.site (π ω')))
      have hsecond : |PacketSystem.earlierCenter Tst.system Tst.system.t
          (Tst.system.c (x.site (π ω'))) - Tst.system.c (x.site (π ω'))| *
          ‖globalVel Tst.system.ε b (Cut.geometricVelocity Tst.system r b (tag ω').1)
            ((winningSystem (Fam.localSystem (tag ω').1) (prep (tag ω').1) (tag ω').2).V
              (atom (tag ω') ω')) - Tst.system.W (x.site (π ω'))‖ ≤
          Rv * Tst.system.ε ^ (Tst.system.t + ((Tst.system.HP - Tst.system.t) / 2 - h)) := by
        calc _ ≤ Tst.system.ε ^ Tst.system.t *
              (Rv * Tst.system.ε ^ ((Tst.system.HP - Tst.system.t) / 2)) :=
              mul_le_mul hτ hvel (norm_nonneg _) (Real.rpow_nonneg hε.le _)
          _ = Rv * Tst.system.ε ^ (Tst.system.t + (Tst.system.HP - Tst.system.t) / 2) := by
              rw [Real.rpow_add hε]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_ge hε hε1.le (by linarith)) hRv
      have hsum := add_le_add (le_of_eq hfirst) hsecond
      refine hsum.trans ?_
      have hfin : K * Tst.system.ε ^ (-θ (tag ω')) / 2 + Rv ≤ (M : ℝ) * (64 * (2 * C)) := by
        nlinarith
      calc K * Tst.system.ε ^ (-θ (tag ω')) / 2 *
            Tst.system.ε ^ (Tst.system.t + ((Tst.system.HP - Tst.system.t) / 2 - h)) +
          Rv * Tst.system.ε ^ (Tst.system.t + ((Tst.system.HP - Tst.system.t) / 2 - h))
          = (K * Tst.system.ε ^ (-θ (tag ω')) / 2 + Rv) *
            Tst.system.ε ^ (Tst.system.t + ((Tst.system.HP - Tst.system.t) / 2 - h)) := by ring
        _ ≤ ((M : ℝ) * (64 * (2 * C))) *
            Tst.system.ε ^ (Tst.system.t + ((Tst.system.HP - Tst.system.t) / 2 - h)) :=
          mul_le_mul_of_nonneg_right hfin he0
        _ = _ := by ring
    · rw [← planeComplex_norm, map_sub, norm_sub_rev] at hvel
      exact hvel

/-! ## Uniform absorption of the logarithmic costs -/

/-- The fixed part of the incoming costs (depends only on `C`, `K`, `Rv`). -/
noncomputable def incomingConst (C K Rv : ℝ) : ℝ :=
  Real.log ((((⌊64 * C⌋₊ + 2) * (⌊64 * C⌋₊ + 2)) * ((⌊224 * C⌋₊ + 2) * (⌊224 * C⌋₊ + 2)) : ℕ) :
      ℝ) +
    12 * Real.log (2 * K + 2 * Rv + 7) + Real.log (512 * C ^ 2 + 4) + Real.log (2 * Rv + 2) +
    Real.log ((4 * 81 : ℕ) : ℝ) +
    Real.log ((4 * (((⌊64 * C⌋₊ + 2) * (⌊64 * C⌋₊ + 2)) *
      ((⌊384 * C⌋₊ + 2) * (⌊384 * C⌋₊ + 2))) : ℕ) : ℝ)

theorem log_rpow_neg_eq {ε x : ℝ} (hε : 0 < ε) :
    Real.log (ε ^ (-x)) = x * Real.log (1 / ε) := by
  rw [Real.log_rpow hε, one_div, Real.log_inv]
  ring

/-- The logarithmic costs of the incoming factory with `M = ⌈K ε^-θ₀ + Rv⌉`, at most
`Ntag ≤ ε^-τ` tags and `q ≤ ε^-κ` numerical classes. -/
theorem incoming_costs_le {ε C s Rv K θ₀ τ κ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hC : 1 ≤ C)
    (hs : 0 ≤ s) (hRv : 0 ≤ Rv) (hK : 0 ≤ K) (hθ₀ : 0 ≤ θ₀) {Ntag q : ℕ} (hNtag : 0 < Ntag)
    (hq : 0 < q) (hNt : (Ntag : ℝ) ≤ ε ^ (-τ)) (hqε : (q : ℝ) ≤ ε ^ (-κ)) :
    Real.log ((((⌊64 * C⌋₊ + 2) * (⌊64 * C⌋₊ + 2)) * ((⌊224 * C⌋₊ + 2) * (⌊224 * C⌋₊ + 2)) *
          q * (2 * (⌈K * ε ^ (-θ₀) + Rv⌉₊ + 2) + 1) ^ 4 : ℕ) : ℝ) +
        Real.log (((2 * (⌈K * ε ^ (-θ₀) + Rv⌉₊ + 2) + 1) ^ 4 * Ntag : ℕ) *
          (2 * ε ^ (-s) + 512 * C ^ 2 + 2)) +
        Real.log (((2 * (⌈K * ε ^ (-θ₀) + Rv⌉₊ + 2) + 1) ^ 4 * Ntag : ℕ) * (2 * Rv + 2)) +
        Real.log ((4 * 81 : ℕ) : ℝ) +
        Real.log ((4 * (((⌊64 * C⌋₊ + 2) * (⌊64 * C⌋₊ + 2)) *
          ((⌊384 * C⌋₊ + 2) * (⌊384 * C⌋₊ + 2))) : ℕ) : ℝ) ≤
      (κ + 12 * θ₀ + 2 * τ + s) * Real.log (1 / ε) + incomingConst C K Rv := by
  set M := ⌈K * ε ^ (-θ₀) + Rv⌉₊ with hMdef
  set ℓ := Real.log (1 / ε) with hℓ
  have hE1 : 1 ≤ ε ^ (-θ₀) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1.le (by linarith)
  have hMle : (M : ℝ) ≤ K * ε ^ (-θ₀) + Rv + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ K * ε ^ (-θ₀) + Rv by positivity)
    linarith
  have hN0 : (0 : ℝ) < ((2 * (M + 2) + 1 : ℕ) : ℝ) := by positivity
  have hNle : ((2 * (M + 2) + 1 : ℕ) : ℝ) ≤ (2 * K + 2 * Rv + 7) * ε ^ (-θ₀) := by
    push_cast
    nlinarith
  have hlogN : Real.log ((2 * (M + 2) + 1 : ℕ) : ℝ) ≤
      Real.log (2 * K + 2 * Rv + 7) + θ₀ * ℓ := by
    calc _ ≤ Real.log ((2 * K + 2 * Rv + 7) * ε ^ (-θ₀)) := Real.log_le_log hN0 hNle
      _ = _ := by
        rw [Real.log_mul (by positivity) (by positivity), log_rpow_neg_eq hε]
  have hlogN4 : Real.log (((2 * (M + 2) + 1) ^ 4 : ℕ) : ℝ) =
      4 * Real.log ((2 * (M + 2) + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have hlogNt : Real.log (Ntag : ℝ) ≤ τ * ℓ := by
    calc _ ≤ Real.log (ε ^ (-τ)) := Real.log_le_log (by exact_mod_cast hNtag) hNt
      _ = _ := log_rpow_neg_eq hε
  have hlogq : Real.log (q : ℝ) ≤ κ * ℓ := by
    calc _ ≤ Real.log (ε ^ (-κ)) := Real.log_le_log (by exact_mod_cast hq) hqε
      _ = _ := log_rpow_neg_eq hε
  have hEs : 1 ≤ ε ^ (-s) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1.le (by linarith)
  have hX : Real.log (2 * ε ^ (-s) + 512 * C ^ 2 + 2) ≤ Real.log (512 * C ^ 2 + 4) + s * ℓ := by
    calc _ ≤ Real.log ((512 * C ^ 2 + 4) * ε ^ (-s)) :=
          Real.log_le_log (by positivity) (by nlinarith)
      _ = _ := by
        rw [Real.log_mul (by positivity) (by positivity), log_rpow_neg_eq hε]
  -- split the products
  have hA : (((⌊64 * C⌋₊ + 2) * (⌊64 * C⌋₊ + 2)) * ((⌊224 * C⌋₊ + 2) * (⌊224 * C⌋₊ + 2)) : ℕ)
      ≠ 0 := by positivity
  have hq0 : q ≠ 0 := hq.ne'
  have hN4 : ((2 * (M + 2) + 1) ^ 4 : ℕ) ≠ 0 := by positivity
  have hNt0 : Ntag ≠ 0 := hNtag.ne'
  have e1 : Real.log ((((⌊64 * C⌋₊ + 2) * (⌊64 * C⌋₊ + 2)) *
        ((⌊224 * C⌋₊ + 2) * (⌊224 * C⌋₊ + 2)) * q * (2 * (M + 2) + 1) ^ 4 : ℕ) : ℝ) =
      Real.log ((((⌊64 * C⌋₊ + 2) * (⌊64 * C⌋₊ + 2)) *
        ((⌊224 * C⌋₊ + 2) * (⌊224 * C⌋₊ + 2)) : ℕ) : ℝ) +
        Real.log (q : ℝ) + Real.log (((2 * (M + 2) + 1) ^ 4 : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul,
      Real.log_mul (mul_ne_zero (Nat.cast_ne_zero.mpr hA) (Nat.cast_ne_zero.mpr hq0))
        (Nat.cast_ne_zero.mpr hN4),
      Real.log_mul (Nat.cast_ne_zero.mpr hA) (Nat.cast_ne_zero.mpr hq0)]
  have hY0 : (2 * ε ^ (-s) + 512 * C ^ 2 + 2) ≠ 0 := by positivity
  have hR0 : (2 * Rv + 2) ≠ 0 := by positivity
  have e2 : Real.log (((2 * (M + 2) + 1) ^ 4 * Ntag : ℕ) * (2 * ε ^ (-s) + 512 * C ^ 2 + 2)) =
      Real.log (((2 * (M + 2) + 1) ^ 4 : ℕ) : ℝ) + Real.log (Ntag : ℝ) +
        Real.log (2 * ε ^ (-s) + 512 * C ^ 2 + 2) := by
    rw [Nat.cast_mul, Real.log_mul (mul_ne_zero (Nat.cast_ne_zero.mpr hN4)
        (Nat.cast_ne_zero.mpr hNt0)) hY0,
      Real.log_mul (Nat.cast_ne_zero.mpr hN4) (Nat.cast_ne_zero.mpr hNt0)]
  have e3 : Real.log (((2 * (M + 2) + 1) ^ 4 * Ntag : ℕ) * (2 * Rv + 2)) =
      Real.log (((2 * (M + 2) + 1) ^ 4 : ℕ) : ℝ) + Real.log (Ntag : ℝ) +
        Real.log (2 * Rv + 2) := by
    rw [Nat.cast_mul, Real.log_mul (mul_ne_zero (Nat.cast_ne_zero.mpr hN4)
        (Nat.cast_ne_zero.mpr hNt0)) hR0,
      Real.log_mul (Nat.cast_ne_zero.mpr hN4) (Nat.cast_ne_zero.mpr hNt0)]
  rw [e1, e2, e3, hlogN4]
  unfold incomingConst
  linarith

/-- For a fixed constant, `c ≤ ν log (1/ε)` once `ε` is small. -/
theorem exists_const_le_log {c ν : ℝ} (hν : 0 < ν) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → c ≤ ν * Real.log (1 / ε) := by
  refine ⟨Real.exp (-(|c| / ν)), Real.exp_pos _, fun ε hε hεε => ?_⟩
  have h1 : Real.log ε < -(|c| / ν) := by
    rw [← Real.exp_lt_exp, Real.exp_log hε]
    exact hεε
  have h2 : |c| / ν < Real.log (1 / ε) := by
    rw [one_div, Real.log_inv]
    linarith
  have h3 : |c| < ν * Real.log (1 / ε) := by
    rw [div_lt_iff₀ hν] at h2
    linarith
  linarith [le_abs_self c]

open scoped Submission.Obl.br3_forced_root_gap_rate_improvement.Cut in
/-- **The incoming information on the geometric cut, conditioned observation version.**
`incoming_information_geometric` with `M = ⌈K ε^-θ₀ + Rv⌉` (all `θ J ≤ θ₀`), transferred to any
observation `oldD` that determines the parent label (`par (oldD ω') = x.label (π ω')`, e.g. the
covered local label via `CurrentRefinement.parent`), with the logarithmic costs absorbed:
`Ntag ≤ ε^-τ`, `q ≤ ε^-κ`, and `incomingConst C K Rv ≤ ν ℓ` (true for all small `ε`, by
`exists_const_le_log`). -/
theorem incoming_information_geometric_parent {Tst : ScoreTest} {B : ClassBounds} {γ : ℝ}
    (hT : Tst.Valid B γ) {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (x : ExtendedLaw Tst.system Tst.aperture Ω) (j₀ : Fin 16) {Key : Type} [DecidableEq Key]
    (key : Ω → Key) (keyGeo : Key → ℝ × (Fin 4 → ℤ)) (frame : Key → ℂ) {k η h C s : ℝ}
    (hC : 1 ≤ C) {Ntag : ℕ} (hNtag : 0 < Ntag)
    (hframe : ∀ κ, ‖frame κ‖ = 1)
    (hgeo : ∀ ω, 0 < x.probability ω →
      keyGeo (key ω) = PacketSystem.bufferedKey Tst.system C Tst.system.t
        ((Tst.system.HP - Tst.system.t) / 2 - h) j₀ (Tst.system.c (x.site ω))
        (Tst.system.W (x.site ω)) (Tst.system.Y (x.site ω)))
    (hangle : ∀ ω, 0 < x.probability ω →
      |(apertureFrame (Tst.aperture (x.label ω)) / frame (key ω)).im| ≤
        C * Tst.system.ε ^ h)
    (htag : ∀ ω₀, ((Finset.univ.filter fun ω => 0 < x.probability ω ∧
      keyGeo (key ω) = keyGeo (key ω₀)).image key).card ≤ Ntag)
    (hpoint : ∀ ω, 0 < x.probability ω →
      fiberMass x.probability
          (fun v => (normalBin (frame (key v))
              (Tst.system.ε ^ ((Tst.system.HP - Tst.system.t) / 2))
              (Tst.system.W (x.site v)), key v))
          (normalBin (frame (key ω))
              (Tst.system.ε ^ ((Tst.system.HP - Tst.system.t) / 2))
              (Tst.system.W (x.site ω)), key ω) ≤
        Tst.system.ε ^ (k - η) * fiberMass x.probability key (key ω))
    (hdepth : ∀ ω, 0 < x.probability ω →
      (Tst.system.HP - Tst.system.t) / 2 - s ≤ (Tst.aperture (x.label ω)).a)
    {r b : ℝ} (hr : 0 ≤ r) (hrt : r ≤ Tst.system.t) (hb : 0 ≤ b) (hh : 0 ≤ h)
    (hbu : b ≤ (Tst.system.HP - Tst.system.t) / 2 - h)
    {B₁ B' : ClassBounds} {floorPower C' Q E Kenergy : ℝ} {H : ℕ → ℝ}
    (Fam : Cut.GeometricCutFamily Tst.system B₁ B' r b floorPower C' Q E Kenergy H)
    {q : ℕ} (hq : 0 < q)
    (prep : ∀ j : Cut.GeometricIndex Tst.system r b, Fin (Fam.localSystem j).n → Fin q)
    {Ω' : Type} [Fintype Ω'] [MeasurableSpace Ω'] [MeasurableSingletonClass Ω']
    (p' : Ω' → ℝ) (hp' : ∀ ω', 0 ≤ p' ω') (π : Ω' → Ω)
    (hmarg : ∀ ω, x.probability ω =
      ∑ ω' ∈ Finset.univ.filter (fun ω' => π ω' = ω), p' ω')
    (tag : Ω' → Cut.GeometricIndex Tst.system r b × Fin q)
    (htagged : ∀ ω', 0 < p' ω' →
      (tag ω').1 = Cut.geometricTag Tst.system r b (x.site (π ω')))
    (atom : ∀ j : Cut.GeometricIndex Tst.system r b × Fin q,
      Ω' → Fin (winningSystem (Fam.localSystem j.1) (prep j.1) j.2).n)
    (data : ∀ j : Cut.GeometricIndex Tst.system r b × Fin q,
      PacketSystem.LineTransportData (winningSystem (Fam.localSystem j.1) (prep j.1) j.2) Ω')
    (a θ : Cut.GeometricIndex Tst.system r b × Fin q → ℝ)
    (ov ox : Cut.GeometricIndex Tst.system r b × Fin q → ℤ → E2)
    (hcode : ∀ j ω', 0 < p' ω' → tag ω' = j →
      (data j).NativeCoding (fun ω' => Cut.geometricSite Tst.system r b j.1 (x.site (π ω')))
        (atom j) (a j) (ov j) (ox j))
    (ha : ∀ j ω', 0 < p' ω' → tag ω' = j →
      a j = (Tst.system.HP - Tst.system.t) / 2 - h - b)
    {Rv K θ₀ τ κ ν : ℝ} (hRv : 0 ≤ Rv) (hK : 0 ≤ K) (hθ₀ : 0 ≤ θ₀) (hs : 0 ≤ s)
    (hθ : ∀ j ω', 0 < p' ω' → tag ω' = j → θ j ≤ θ₀)
    (hfine : ∀ j ω', 0 < p' ω' → tag ω' = j →
      ‖(winningSystem (Fam.localSystem j.1) (prep j.1) j.2).V (atom j ω') -
        (winningSystem (Fam.localSystem j.1) (prep j.1) j.2).W
          (Cut.geometricSite Tst.system r b j.1 (x.site (π ω')))‖ ≤
        Rv * Tst.system.ε ^ (a j + h))
    (hmove : ∀ j ω', 0 < p' ω' → tag ω' = j →
      ‖(winningSystem (Fam.localSystem j.1) (prep j.1) j.2).Y
          (Cut.geometricSite Tst.system r b j.1 (x.site (π ω'))) -
        (winningSystem (Fam.localSystem j.1) (prep j.1) j.2).X (atom j ω') -
        ((winningSystem (Fam.localSystem j.1) (prep j.1) j.2).c
          (Cut.geometricSite Tst.system r b j.1 (x.site (π ω'))) - (1 / 2 : ℝ)) •
          (winningSystem (Fam.localSystem j.1) (prep j.1) j.2).V (atom j ω')‖ ≤
        K * (winningSystem (Fam.localSystem j.1) (prep j.1) j.2).ε ^ (-θ j) *
          ((winningSystem (Fam.localSystem j.1) (prep j.1) j.2).ε ^
            (a j + (winningSystem (Fam.localSystem j.1) (prep j.1) j.2).t) / 2))
    (hNt : (Ntag : ℝ) ≤ Tst.system.ε ^ (-τ)) (hqε : (q : ℝ) ≤ Tst.system.ε ^ (-κ))
    (hconst : incomingConst C K Rv ≤ ν * Real.log (1 / Tst.system.ε))
    {Dt : Type} [Fintype Dt] [MeasurableSpace Dt] [MeasurableSingletonClass Dt]
    (oldD : Ω' → Dt) (par : Dt → Fin Tst.labels)
    (hpar : ∀ ω', 0 < p' ω' → par (oldD ω') = x.label (π ω')) :
    (k - η - s - 2 * τ - κ - 12 * θ₀ - ν) * Real.log (1 / Tst.system.ε) ≤
      information (tableMeasure p')
        (Cut.partitionAtom (fun j : Cut.GeometricIndex Tst.system r b × Fin q =>
          winningSystem (Fam.localSystem j.1) (prep j.1) j.2) tag atom)
        oldD (Cut.partitionCell data tag) := by
  classical
  have hS := hT.1
  have hε : 0 < Tst.system.ε := hS.1
  have hε1 : Tst.system.ε < 1 := hS.2.1
  have hC0 : 0 < C := by linarith
  have hp'sum : ∑ ω', p' ω' = 1 := by
    rw [← x.total, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := π) (fun _ _ => Finset.mem_univ _)]
    exact Finset.sum_congr rfl (fun ω _ => (hmarg ω).symm)
  have hM : ∀ j ω', 0 < p' ω' → tag ω' = j →
      K * Tst.system.ε ^ (-θ j) + Rv ≤ 64 * C * (⌈K * Tst.system.ε ^ (-θ₀) + Rv⌉₊ : ℕ) := by
    intro j ω' hω' hj
    have h1 : Tst.system.ε ^ (-θ j) ≤ Tst.system.ε ^ (-θ₀) :=
      Real.rpow_le_rpow_of_exponent_ge hε hε1.le (by linarith [hθ j ω' hω' hj])
    have h2 : K * Tst.system.ε ^ (-θ₀) + Rv ≤ (⌈K * Tst.system.ε ^ (-θ₀) + Rv⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h3 : (0 : ℝ) ≤ (⌈K * Tst.system.ε ^ (-θ₀) + Rv⌉₊ : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h1 hK]
  have hmain := incoming_information_geometric hT x j₀ key keyGeo frame hC hNtag hframe hgeo
    hangle htag hpoint hdepth hr hrt hb hh hbu Fam hq prep p' hp' π hmarg tag htagged atom data
    a θ ov ox hcode ha hRv hK _ hM hfine hmove
  have hcost := incoming_costs_le hε hε1 hC hs hRv hK hθ₀ hNtag hq hNt hqε
  have hdp := information_le_of_function p' hp' hp'sum
    (Cut.partitionAtom (fun j : Cut.GeometricIndex Tst.system r b × Fin q =>
      winningSystem (Fam.localSystem j.1) (prep j.1) j.2) tag atom)
    oldD (fun ω' => x.label (π ω')) (Cut.partitionCell data tag) (fun d _ => par d)
    (fun ω' hω' => (hpar ω' hω').symm)
  have hgoal : (k - η - s - 2 * τ - κ - 12 * θ₀ - ν) * Real.log (1 / Tst.system.ε) ≤
      information (tableMeasure p')
        (Cut.partitionAtom (fun j : Cut.GeometricIndex Tst.system r b × Fin q =>
          winningSystem (Fam.localSystem j.1) (prep j.1) j.2) tag atom)
        (fun ω' => x.label (π ω')) (Cut.partitionCell data tag) := by
    refine le_trans ?_ hmain
    linarith
  exact hgoal.trans hdp

end Submission.Obl.br3_forced_root_gap_rate_improvement.Chain
