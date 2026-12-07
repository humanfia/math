import Submission.Obl.br3_forced_root_gap_rate_improvement.Glue
import Submission.Obl.br3_forced_root_gap_rate_improvement.ExtendedLaw
import Submission.Obl.br3_forced_root_gap_rate_improvement.NormalGeometry
import Submission.Obl.br3_forced_root_gap_rate_improvement.PhysicalBuffer

/-!
# The states of the forced repayment chain

A chain state at time `t` with accuracy `η` and incoming credit `k` is a fixed analytic
class in which, at every precision, there is an actual canonical test of the forced input
(same root window/gap) at time `t`, with deficit at most `η`, carrying incoming
fine-velocity labels `P_f, W_f` on an extended sample law of its physical table, with the
pointwise bound `P(W_f = w | P_f = p) ≤ ε^(k - η)` (paper (11.incoming-packet-credit))
and at most `C ε^(-h)` values of `W_f` over each `P_f`, for one constant `C` fixed before
the precision.

* `Attainable.start`: the forced start tests give credit `0` (trivial labels).
* `Attainable.capacity`: credit at most `h + η`, hence at most `2h + η`.
* `forcedChain_of_preparedStep`: `ForcedChainContract` follows from one physical prepared
  step between consecutive chain times.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Chain

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information (fiberMass)
open Submission.Lib.BR3PacketCut (complexColumnGrid complexColumns transportBufferWidth)

/-- Incoming credit `k` with error `η` carried by arbitrary labels with at most `C ε^(-h)`
values of `W_f` over each `P_f` (the form used for the capacity bound). -/
def HasCountedCredit (T : ScoreTest) (k η h C : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (P W : Type) (_ : DecidableEq P) (_ : DecidableEq W)
    (x : ExtendedLaw T.system T.aperture Ω) (Pf : Ω → P) (Wf : Ω → W),
    x.physicalTable = T.law ∧
    (∀ ω, 0 < x.probability ω →
      fiberMass x.probability (fun v => (Wf v, Pf v)) (Wf ω, Pf ω) ≤
        T.system.ε ^ (k - η) * fiberMass x.probability Pf (Pf ω)) ∧
    (∀ p, (((Finset.univ.filter fun ω => 0 < x.probability ω ∧ Pf ω = p).image Wf).card : ℝ)
      ≤ C * T.system.ε ^ (-h))

/-- The normal velocity component of a site along a unit frame, at mesh `w`. -/
noncomputable def normalBin (frame : ℂ) (w : ℝ) (v : E2) : ℤ :=
  ⌊(planeComplex v * frame).im / w⌋

/-- **Incoming geometric credit** (paper (11.incoming-packet-credit)). Each sample carries a
key `P_f` (it may contain old stochastic labels as tags) whose geometric part is the actual
translated buffered grid label `PacketSystem.bufferedKey` of the site at its own time `t`
and velocity depth `u - h` (`u = (H_P - t)/2`), with one shift `j` and the state's constant
`C`; at most `C ε^(-η)` keys share a geometric part. `W_f` is the actual normal component
of the site velocity along the unit frame of its key at mesh `ε^u`, every aperture of the
support has normal within `C ε^h` of that frame, and `P(W_f = w | P_f = p) ≤ ε^(k - η)`. -/
def HasGeometricCredit (T : ScoreTest) (k η h C : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (x : ExtendedLaw T.system T.aperture Ω) (j : Fin 16)
    (Key : Type) (_ : DecidableEq Key) (key : Ω → Key)
    (keyGeo : Key → ℝ × (Fin 4 → ℤ)) (frame : Key → ℂ),
    x.physicalTable = T.law ∧
    (∀ κ, ‖frame κ‖ = 1) ∧
    (∀ ω, 0 < x.probability ω →
      keyGeo (key ω) = PacketSystem.bufferedKey T.system C T.system.t
        ((T.system.HP - T.system.t) / 2 - h) j (T.system.c (x.site ω))
        (T.system.W (x.site ω)) (T.system.Y (x.site ω))) ∧
    (∀ ω, 0 < x.probability ω →
      |(apertureFrame (T.aperture (x.label ω)) / frame (key ω)).im| ≤ C * T.system.ε ^ h) ∧
    (∀ ω₀, (((Finset.univ.filter fun ω => 0 < x.probability ω ∧
      keyGeo (key ω) = keyGeo (key ω₀)).image key).card : ℝ) ≤ C * T.system.ε ^ (-η)) ∧
    (∀ ω, 0 < x.probability ω →
      fiberMass x.probability
          (fun v => (normalBin (frame (key v))
              (T.system.ε ^ ((T.system.HP - T.system.t) / 2)) (T.system.W (x.site v)), key v))
          (normalBin (frame (key ω))
              (T.system.ε ^ ((T.system.HP - T.system.t) / 2)) (T.system.W (x.site ω)), key ω) ≤
        T.system.ε ^ (k - η) * fiberMass x.probability key (key ω))

/-- The chain credit: none on the first step (`k ≤ 0`), geometric afterwards. -/
def HasCredit (T : ScoreTest) (k η h C : ℝ) : Prop :=
  k ≤ 0 ∨ HasGeometricCredit T k η h C

/-- A state of the forced chain. -/
def Attainable (γ β α κ h t η k : ℝ) : Prop :=
  ∃ B : ClassBounds, B.Valid ∧ ∃ C : ℝ, 1 ≤ C ∧ ∀ ε₀ : ℝ, 0 < ε₀ → ∃ T : ScoreTest,
    T.Valid B γ ∧ T.system.ε < ε₀ ∧ T.system.t = t ∧
    T.rootBound = PacketSystem.rootLevel T.system γ ∧ T.deficit γ β ≤ η ∧
    PacketSystem.RootGap T.system γ α κ ∧ HasCredit T k η h C

/-! ## Capacity -/

/-- The joint fibers over the values of `W` occurring at `P = p` carry the whole fiber of
`p`. -/
theorem fiberMass_le_sum_image {Ω P W : Type} [Fintype Ω] [DecidableEq P] [DecidableEq W]
    (prob : Ω → ℝ) (hprob : ∀ ω, 0 ≤ prob ω) (Pf : Ω → P) (Wf : Ω → W) (p : P) :
    fiberMass prob Pf p ≤
      ∑ w ∈ (Finset.univ.filter fun ω => 0 < prob ω ∧ Pf ω = p).image Wf,
        fiberMass prob (fun v => (Wf v, Pf v)) (w, p) := by
  classical
  set F := Finset.univ.filter fun ω => 0 < prob ω ∧ Pf ω = p with hF
  have h1 : fiberMass prob Pf p = ∑ ω ∈ F, prob ω := by
    unfold fiberMass
    rw [hF, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases hp : Pf ω = p
    · by_cases hpos : 0 < prob ω
      · simp [hp, hpos]
      · have h0 : prob ω = 0 := le_antisymm (not_lt.mp hpos) (hprob ω)
        simp [hp, h0]
    · simp [hp]
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (s := F) (t := F.image Wf) (g := Wf)
    (fun ω hω => Finset.mem_image_of_mem Wf hω)]
  apply Finset.sum_le_sum
  intro w _
  unfold fiberMass
  calc ∑ i ∈ F with Wf i = w, prob i = ∑ i ∈ F, if Wf i = w then prob i else 0 :=
        Finset.sum_filter _ _
    _ = ∑ i ∈ F, if (Wf i, Pf i) = (w, p) then prob i else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        have hpi : Pf i = p := (Finset.mem_filter.mp hi).2.2
        simp [Prod.mk.injEq, hpi]
    _ ≤ ∑ i, if (Wf i, Pf i) = (w, p) then prob i else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => by split_ifs; exact hprob i; exact le_rfl)
    _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        split_ifs <;> rfl

/-- Capacity for a family of tests with counted credit. -/
theorem capacity_of_counted {γ h η k : ℝ} (hh : 0 < h) {B : ClassBounds} {C : ℝ} (hC : 1 ≤ C)
    (hfam : ∀ ε₀ : ℝ, 0 < ε₀ → ∃ T : ScoreTest, T.Valid B γ ∧ T.system.ε < ε₀ ∧
      HasCountedCredit T k η h C) : k ≤ h + η := by
  classical
  by_contra hlt
  push Not at hlt
  set c := k - η - h with hc
  have hcpos : 0 < c := by rw [hc]; linarith
  set ε₀ := (1 / (2 * C)) ^ (1 / c) with hε₀
  have hε₀pos : 0 < ε₀ := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨T, hT, hε, Ω, _, P, W, _, _, x, Pf, Wf, -, hpoint, hcount⟩ :=
    hfam ε₀ hε₀pos
  have hS := hT.1
  have hε0 : 0 < T.system.ε := hS.1
  have hε1 : T.system.ε < 1 := hS.2.1
  -- a sample of positive probability
  obtain ⟨ω₀, -, hω₀⟩ : ∃ ω ∈ Finset.univ, 0 < x.probability ω := by
    by_contra hcon
    push Not at hcon
    have hle : (∑ ω, x.probability ω) ≤ 0 :=
      Finset.sum_nonpos (fun ω hω => hcon ω hω)
    linarith [x.total]
  set p := Pf ω₀ with hp
  set F := fiberMass x.probability Pf p with hFdef
  have hFpos : 0 < F := Submission.Lib.BR3PacketFinite.Information.fiber_mass_pos
    x.probability x.nonneg Pf ω₀ hω₀
  set S := (Finset.univ.filter fun ω => 0 < x.probability ω ∧ Pf ω = p).image Wf with hSdef
  have hsum := fiberMass_le_sum_image x.probability x.nonneg Pf Wf p
  have hterm : ∀ w ∈ S, fiberMass x.probability (fun v => (Wf v, Pf v)) (w, p) ≤
      T.system.ε ^ (k - η) * F := by
    intro w hw
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hωpos, hωp⟩ := (Finset.mem_filter.mp hω).2
    have := hpoint ω hωpos
    rw [hωp] at this
    exact this
  have hbound : F ≤ (S.card : ℝ) * (T.system.ε ^ (k - η) * F) := by
    calc F ≤ _ := hsum
      _ ≤ ∑ w ∈ S, T.system.ε ^ (k - η) * F := Finset.sum_le_sum hterm
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard := hcount p
  have hepow : 0 < T.system.ε ^ (k - η) := Real.rpow_pos_of_pos hε0 _
  have h2 : F ≤ C * T.system.ε ^ (-h) * T.system.ε ^ (k - η) * F := by
    calc F ≤ (S.card : ℝ) * (T.system.ε ^ (k - η) * F) := hbound
      _ ≤ C * T.system.ε ^ (-h) * (T.system.ε ^ (k - η) * F) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring
  have hcomb : T.system.ε ^ (-h) * T.system.ε ^ (k - η) = T.system.ε ^ c := by
    rw [← Real.rpow_add hε0, hc]
    ring_nf
  have h3 : 1 ≤ C * T.system.ε ^ c := by
    have h4 : F ≤ C * T.system.ε ^ c * F := by
      calc F ≤ _ := h2
        _ = C * (T.system.ε ^ (-h) * T.system.ε ^ (k - η)) * F := by ring
        _ = _ := by rw [hcomb]
    have := (le_mul_iff_one_le_left hFpos).mp (by linarith : F ≤ C * T.system.ε ^ c * F)
    exact this
  have h5 : T.system.ε ^ c < ε₀ ^ c := Real.rpow_lt_rpow hε0.le hε hcpos
  have h6 : ε₀ ^ c = 1 / (2 * C) := by
    rw [hε₀, ← Real.rpow_mul (by positivity), one_div_mul_cancel hcpos.ne', Real.rpow_one]
  have h7 : C * T.system.ε ^ c < C * (1 / (2 * C)) := by
    rw [← h6]; exact mul_lt_mul_of_pos_left h5 (by linarith)
  have h8 : C * (1 / (2 * C)) = 1 / 2 := by field_simp
  linarith

/-- The normal bins of the velocities in one coarse cell take at most `(2C+2) ε^(-h)`
values. -/
theorem card_normalBin_image_le {Ω : Type} [Fintype Ω] (s : Finset Ω) (v : Ω → E2)
    (frame : ℂ) (hframe : ‖frame‖ = 1) (center : E2) {C ε u h : ℝ} (hC : 0 ≤ C)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hh : 0 ≤ h)
    (hv : ∀ ω ∈ s, ‖v ω - center‖ ≤ C * ε ^ (u - h)) :
    ((s.image fun ω => normalBin frame (ε ^ u) (v ω)).card : ℝ) ≤ (2 * C + 2) * ε ^ (-h) := by
  classical
  set w := ε ^ u with hw
  have hwpos : 0 < w := Real.rpow_pos_of_pos hε _
  set c₀ := (planeComplex center * frame).im with hc₀
  set δ := C * ε ^ (u - h) with hδ
  have hδw : δ / w = C * ε ^ (-h) := by
    rw [hδ, hw, mul_div_assoc, ← Real.rpow_sub hε]
    congr 2; ring
  have hcoord : ∀ ω ∈ s, |(planeComplex (v ω) * frame).im - c₀| ≤ δ := by
    intro ω hω
    have h1 : (planeComplex (v ω) * frame).im - c₀ =
        (planeComplex (v ω - center) * frame).im := by
      rw [hc₀, map_sub, sub_mul, Complex.sub_im]
    rw [h1]
    calc |(planeComplex (v ω - center) * frame).im|
        ≤ ‖planeComplex (v ω - center) * frame‖ := Complex.abs_im_le_norm _
      _ = ‖v ω - center‖ := by rw [norm_mul, hframe, mul_one, planeComplex_norm]
      _ ≤ δ := hv ω hω
  have hsub : s.image (fun ω => normalBin frame w (v ω)) ⊆
      Finset.Icc ⌊(c₀ - δ) / w⌋ ⌊(c₀ + δ) / w⌋ := by
    intro z hz
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hz
    have hb := abs_le.mp (hcoord ω hω)
    rw [Finset.mem_Icc]
    constructor
    · apply Int.floor_mono
      exact div_le_div_of_nonneg_right (by linarith) hwpos.le
    · apply Int.floor_mono
      exact div_le_div_of_nonneg_right (by linarith) hwpos.le
  have hcard := Finset.card_le_card hsub
  rw [Int.card_Icc] at hcard
  have hfl : ((⌊(c₀ + δ) / w⌋ + 1 - ⌊(c₀ - δ) / w⌋ : ℤ) : ℝ) ≤ 2 * (δ / w) + 2 := by
    have h1 := Int.floor_le ((c₀ + δ) / w)
    have h2 := Int.lt_floor_add_one ((c₀ - δ) / w)
    have h3 : (c₀ + δ) / w - (c₀ - δ) / w = 2 * (δ / w) := by ring
    push_cast
    linarith
  have hone : 1 ≤ ε ^ (-h) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1 (by linarith)
  have hnn : (0 : ℤ) ≤ ⌊(c₀ + δ) / w⌋ + 1 - ⌊(c₀ - δ) / w⌋ := by
    have : ⌊(c₀ - δ) / w⌋ ≤ ⌊(c₀ + δ) / w⌋ := by
      apply Int.floor_mono
      have hδ0 : 0 ≤ δ := by rw [hδ]; exact mul_nonneg hC (Real.rpow_pos_of_pos hε _).le
      exact div_le_div_of_nonneg_right (by linarith) hwpos.le
    omega
  have hcard' : ((s.image fun ω => normalBin frame w (v ω)).card : ℝ) ≤
      ((⌊(c₀ + δ) / w⌋ + 1 - ⌊(c₀ - δ) / w⌋ : ℤ) : ℝ) := by
    have h1 : (((s.image fun ω => normalBin frame w (v ω)).card : ℕ) : ℤ) ≤
        ⌊(c₀ + δ) / w⌋ + 1 - ⌊(c₀ - δ) / w⌋ := by
      have := Int.toNat_of_nonneg hnn
      omega
    exact_mod_cast h1
  rw [hδw] at hfl
  nlinarith

/-- Two velocities with the same velocity columns of a translated grid of width `w` are
within `2w`. -/
theorem norm_sub_le_of_columnGrid_eq {width : Fin 4 → ℝ} {j : Fin 16} {V V' X X' : ℂ}
    {w : ℝ} (hw0 : width 0 = w) (hw1 : width 1 = w) (hw : 0 < w)
    (h : complexColumnGrid width j V X = complexColumnGrid width j V' X') :
    ‖V - V'‖ ≤ 2 * w := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [complexColumnGrid, complexColumns, hw0, hw1, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1
  have e0 := Int.abs_sub_lt_one_of_floor_eq_floor h0
  have e1 := Int.abs_sub_lt_one_of_floor_eq_floor h1
  have f0 : |V.re - V'.re| ≤ w := by
    have : V.re / w - ↑↑j / 16 - (V'.re / w - ↑↑j / 16) = (V.re - V'.re) / w := by ring
    rw [this, abs_div, abs_of_pos hw, div_lt_one hw] at e0
    exact e0.le
  have f1 : |V.im - V'.im| ≤ w := by
    have : V.im / w - ↑↑j / 16 - (V'.im / w - ↑↑j / 16) = (V.im - V'.im) / w := by ring
    rw [this, abs_div, abs_of_pos hw, div_lt_one hw] at e1
    exact e1.le
  calc ‖V - V'‖ ≤ |(V - V').re| + |(V - V').im| := Complex.norm_le_abs_re_add_abs_im _
    _ = |V.re - V'.re| + |V.im - V'.im| := by rw [Complex.sub_re, Complex.sub_im]
    _ ≤ 2 * w := by linarith

/-- Sites with the same buffered key have velocities within `128 C ε^(u - h)`. -/
theorem norm_sub_le_of_bufferedKey_eq {S : PacketSystem} {C r u : ℝ} (hC : 0 < C)
    (hε : 0 < S.ε) {j : Fin 16} {c c' : ℝ} {W W' Y Y' : E2}
    (h : PacketSystem.bufferedKey S C r u j c W Y = PacketSystem.bufferedKey S C r u j c' W' Y') :
    ‖W - W'‖ ≤ 128 * C * S.ε ^ u := by
  have h2 := congrArg Prod.snd h
  simp only [PacketSystem.bufferedKey] at h2
  have hw : 0 < 64 * (C * S.ε ^ u) := by positivity
  have := norm_sub_le_of_columnGrid_eq (w := 64 * (C * S.ε ^ u))
    (by simp [transportBufferWidth]) (by simp [transportBufferWidth]) hw h2
  rw [← map_sub, planeComplex_norm] at this
  linarith

/-- Geometric credit has counted credit. -/
theorem HasGeometricCredit.counted {T : ScoreTest} {B : ClassBounds} {γ : ℝ}
    (hT : T.Valid B γ) {k η h C : ℝ} (hC : 1 ≤ C) (hh : 0 ≤ h)
    (hg : HasGeometricCredit T k η h C) : HasCountedCredit T k η h (256 * C + 2) := by
  classical
  obtain ⟨Ω, _, x, j, Key, _, key, keyGeo, frame, hphys, hframe, hgeo, -, -, hpoint⟩ := hg
  have hS := hT.1
  refine ⟨Ω, inferInstance, Key, ℤ, inferInstance, inferInstance, x, key,
    fun ω => normalBin (frame (key ω))
      (T.system.ε ^ ((T.system.HP - T.system.t) / 2)) (T.system.W (x.site ω)),
    hphys, hpoint, ?_⟩
  intro κ
  set s := Finset.univ.filter fun ω => 0 < x.probability ω ∧ key ω = κ
  have hs : ∀ ω ∈ s, key ω = κ := fun ω hω => (Finset.mem_filter.mp hω).2.2
  have himage : s.image (fun ω => normalBin (frame (key ω))
      (T.system.ε ^ ((T.system.HP - T.system.t) / 2)) (T.system.W (x.site ω))) =
      s.image (fun ω => normalBin (frame κ)
        (T.system.ε ^ ((T.system.HP - T.system.t) / 2)) (T.system.W (x.site ω))) := by
    apply Finset.image_congr
    intro ω hω
    simp only [hs ω hω]
  rw [himage]
  rcases s.eq_empty_or_nonempty with hempty | ⟨ω₁, hω₁⟩
  · rw [hempty, Finset.image_empty, Finset.card_empty, Nat.cast_zero]
    have : 0 < T.system.ε ^ (-h) := Real.rpow_pos_of_pos hS.1 _
    positivity
  have h2 : 2 * (128 * C) + 2 = 256 * C + 2 := by ring
  rw [← h2]
  apply card_normalBin_image_le s (fun ω => T.system.W (x.site ω)) (frame κ) (hframe κ)
    (T.system.W (x.site ω₁)) (by linarith) hS.1 hS.2.1.le hh
  intro ω hω
  have hpos := (Finset.mem_filter.mp hω).2.1
  have hpos₁ := (Finset.mem_filter.mp hω₁).2.1
  have hkey : PacketSystem.bufferedKey T.system C T.system.t
      ((T.system.HP - T.system.t) / 2 - h) j (T.system.c (x.site ω))
        (T.system.W (x.site ω)) (T.system.Y (x.site ω)) =
      PacketSystem.bufferedKey T.system C T.system.t
      ((T.system.HP - T.system.t) / 2 - h) j (T.system.c (x.site ω₁))
        (T.system.W (x.site ω₁)) (T.system.Y (x.site ω₁)) := by
    rw [← hgeo ω hpos, ← hgeo ω₁ hpos₁, hs ω hω, hs ω₁ hω₁]
  have := norm_sub_le_of_bufferedKey_eq (by linarith) hS.1 hkey
  linarith

/-- **Capacity.** The credit of a state is at most `h + η`. -/
theorem Attainable.capacity {γ β α κ h t η k : ℝ} (hh : 0 < h) (hη : 0 ≤ η)
    (hA : Attainable γ β α κ h t η k) : k ≤ h + η := by
  classical
  by_cases hk : k ≤ 0
  · linarith
  obtain ⟨B, hB, C, hC, hfam⟩ := hA
  apply capacity_of_counted hh (B := B) (C := 256 * C + 2) (by linarith)
  intro ε₀ hε₀
  obtain ⟨T, hT, hε, -, -, -, -, hcredit⟩ := hfam ε₀ hε₀
  rcases hcredit with hk' | hg
  · exact absurd hk' hk
  · exact ⟨T, hT, hε, hg.counted hT hC hh.le⟩

/-! ## Start -/

/-- The trivial extended law of an endpoint table. -/
noncomputable def ofEndpointLaw {S : PacketSystem} {k : ℕ} {D : Fin k → Aperture}
    {π : Fin S.m → Fin k → ℝ} (hπ : S.EndpointLaw π D) :
    ExtendedLaw S D (Fin S.m × Fin k) where
  probability ω := π ω.1 ω.2
  site ω := ω.1
  label ω := ω.2
  nonneg ω := hπ.1 ω.1 ω.2
  total := by rw [Fintype.sum_prod_type]; exact hπ.2.1
  support ω hω := hπ.2.2 ω.1 ω.2 hω

theorem ofEndpointLaw_physicalTable {S : PacketSystem} {k : ℕ} {D : Fin k → Aperture}
    {π : Fin S.m → Fin k → ℝ} (hπ : S.EndpointLaw π D) :
    (ofEndpointLaw hπ).physicalTable = π := by
  classical
  funext O j
  change Submission.Lib.BR3Homogenization.FiniteObservations.table
    (fun ω : Fin S.m × Fin k => π ω.1 ω.2) (fun ω => ω.1) (fun ω => ω.2) O j = π O j
  unfold Submission.Lib.BR3Homogenization.FiniteObservations.table fiberMass
  rw [Finset.sum_eq_single (O, j)]
  · simp
  · intro ω _ hω
    rw [if_neg]
    intro h
    exact hω (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Every test has counted credit `0` with trivial labels. -/
theorem hasCountedCredit_zero (T : ScoreTest) {B : ClassBounds} {γ : ℝ} (hT : T.Valid B γ)
    {η h : ℝ} (hη : 0 ≤ η) (hh : 0 ≤ h) : HasCountedCredit T 0 η h 1 := by
  classical
  have hS := hT.1
  have hε0 : 0 < T.system.ε := hS.1
  have hε1 : T.system.ε ≤ 1 := hS.2.1.le
  refine ⟨Fin T.system.m × Fin T.labels, inferInstance, Unit, Unit, inferInstance,
    inferInstance, ofEndpointLaw hT.2.2, fun _ => (), fun _ => (),
    ofEndpointLaw_physicalTable hT.2.2, ?_, ?_⟩
  · intro ω _
    have hge : 1 ≤ T.system.ε ^ ((0 : ℝ) - η) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε0 hε1 (by linarith)
    have hfib : fiberMass (ofEndpointLaw hT.2.2).probability (fun v => ((), ()))
        ((), ()) = fiberMass (ofEndpointLaw hT.2.2).probability (fun _ => ()) () := by
      unfold fiberMass
      simp
    rw [hfib]
    have hnn : 0 ≤ fiberMass (ofEndpointLaw hT.2.2).probability (fun _ => ()) () :=
      Finset.sum_nonneg fun ω _ => by
        split_ifs
        · exact (ofEndpointLaw hT.2.2).nonneg ω
        · exact le_rfl
    nlinarith
  · intro p
    have hge : 1 ≤ T.system.ε ^ (-h) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε0 hε1 (by linarith)
    have hc : ((Finset.univ.filter fun ω => 0 < (ofEndpointLaw hT.2.2).probability ω ∧
        (fun _ => ()) ω = p).image (fun _ => ())).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a _ b _
      rfl
    have : (((Finset.univ.filter fun ω => 0 < (ofEndpointLaw hT.2.2).probability ω ∧
        (fun _ => ()) ω = p).image (fun _ => ())).card : ℝ) ≤ 1 := by exact_mod_cast hc
    linarith

/-- **Start.** The forced start tests are chain states of credit `0`. -/
theorem Attainable.start {γ β α κ r h : ℝ} (hh : 0 < h)
    (hstart : ForcedStartTests γ β α κ r h) {η : ℝ} (hη : 0 < η) :
    Attainable γ β α κ h r η 0 := by
  obtain ⟨B, hB, hfam⟩ := hstart η hη
  refine ⟨B, hB, 1, le_rfl, ?_⟩
  intro ε₀ hε₀
  obtain ⟨T, hT, hε, ht, hcan, hdef, hgap, -⟩ := hfam ε₀ hε₀
  exact ⟨T, hT, hε, ht, hcan, hdef, hgap, Or.inl le_rfl⟩

/-! ## The chain from one prepared step -/

/-- **The prepared step (paper Proposition 11.4).** At each chain time `r - 2ih`, every
state of credit `k` gives a state at the next earlier time with credit increased by
`(4β - 2γ) h` up to any prescribed error; the incoming accuracy is chosen after the
outgoing one. -/
def PreparedStepContract (γ β : ℝ) : Prop :=
  ∀ α κ : ℝ, 0 < α → 0 < κ → κ ≤ 3 → ∀ q : ℕ, ∃ M : ℝ, 0 ≤ M ∧
    ∀ r h : ℝ, ForcedSchedule γ α κ M q r h → ForcedStartTests γ β α κ r h →
    ∀ ε : ℝ, 0 < ε → ∀ i < q, ∀ outTol : ℝ, 0 < outTol →
      ∃ inTol : ℝ, 0 < inTol ∧ ∀ k : ℝ,
        Attainable γ β α κ h (r - 2 * (i : ℝ) * h) inTol k →
        Attainable γ β α κ h (r - 2 * ((i : ℝ) + 1) * h) outTol
          (k + (4 * β - 2 * γ) * h - ε)

/-- **The chain contract from the prepared step.** -/
theorem forcedChain_of_preparedStep {γ β : ℝ} (hP : PreparedStepContract γ β) :
    ForcedChainContract γ β := by
  intro α κ hα hκ hκ3 q
  obtain ⟨M, hM, H⟩ := hP α κ hα hκ hκ3 q
  refine ⟨M, hM, ?_⟩
  intro r h hsched hstart
  have hh : 0 < h := hsched.2.2.2.1
  refine ⟨ℝ, fun i η k => Attainable γ β α κ h (r - 2 * (i : ℝ) * h) η k, id, ?_, ?_, ?_⟩
  · intro η hη
    refine ⟨0, ?_, rfl⟩
    have := Attainable.start hh hstart hη
    simpa using this
  · intro ε hε i hi outTol hout
    obtain ⟨inTol, hin, hstep⟩ := H r h hsched hstart ε hε i hi outTol hout
    refine ⟨inTol, hin, ?_⟩
    intro s hs
    refine ⟨s + (4 * β - 2 * γ) * h - ε, ?_, le_rfl⟩
    have := hstep s hs
    simpa [Nat.cast_add, Nat.cast_one] using this
  · intro η hη s hs
    have := Attainable.capacity hh hη.le hs
    change s ≤ 2 * h + η
    linarith

end Submission.Obl.br3_forced_root_gap_rate_improvement.Chain
