-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/ArcStraighteningFinal.lean, DifferentialGeometry/Topology/PiecewiseLinear/ArcStraightening.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BoundaryBranchTubeCharts.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.ArcStraighteningEnds
import Submission.DG.Topology.PiecewiseLinear.CommonWallComplex
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.SingularSetOfCrossing

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ArcStraighteningFinal.lean ======
section


open Set Topology Metric Filter

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

theorem exists_arcStraightening_final {S Z D W Bd : Set A} {γ : ℝ → A}
    (hγc : ContinuousOn γ (Icc 0 1)) (hγi : InjOn γ (Icc 0 1))
    (hγD : ∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ D) (hγ1 : γ 1 ∈ Bd)
    {Φ : (ℝ × ℝ) × ℝ → A} {N : Set ((ℝ × ℝ) × ℝ)} {Ω : Set A} {τ s : ℝ}
    (hN : IsOpen N) (hΩ : IsOpen Ω) (hΦ : IsPLHomeomorphOn Φ N (S ∩ Ω))
    (hτ : 0 < τ) (hs0 : 0 ≤ s) (hs1 : s < 1) (hcore : coreSegment τ ⊆ N)
    (hΦcore : Φ '' coreSegment τ = γ '' Icc 0 s) (hΦtip : Φ ((0, 0), τ) = γ s)
    (hZ : ∀ p ∈ N, Φ p ∈ Z ↔ p ∈ crossPlanes ∧ 0 ≤ p.2)
    (hD : ∀ p ∈ N, Φ p ∈ D ↔ p.1 = 0 ∧ 0 ≤ p.2)
    (hW : ∀ p ∈ N, Φ p ∈ W ↔ 0 ≤ p.2) (hBd : ∀ p ∈ N, Φ p ∈ Bd ↔ p.2 = 0)
    {ψ : (ℝ × ℝ) × ℝ → A} {V : Set ((ℝ × ℝ) × ℝ)} {Ω' : Set A}
    (hV : IsOpen V) (hΩ' : IsOpen Ω') (hψ : IsPLHomeomorphOn ψ V (S ∩ Ω'))
    (hψZ : ∀ p ∈ V, ψ p ∈ Z ↔ p ∈ crossPlanes ∧ p.2 ≤ 0)
    (hψD : ∀ p ∈ V, ψ p ∈ D ↔ p.1 = 0 ∧ p.2 ≤ 0)
    (hψW : ∀ p ∈ V, ψ p ∈ W ↔ p.2 ≤ 0) (hψBd : ∀ p ∈ V, ψ p ∈ Bd ↔ p.2 = 0)
    (hcov : γ '' Icc s 1 ⊆ S ∩ Ω') :
    ∃ (Φ' : (ℝ × ℝ) × ℝ → A) (N' : Set ((ℝ × ℝ) × ℝ)) (Ω'' : Set A) (τ' : ℝ),
      IsOpen N' ∧ IsOpen Ω'' ∧ IsPLHomeomorphOn Φ' N' (S ∩ Ω'') ∧ 0 < τ' ∧
      coreSegment τ' ⊆ N' ∧ Φ' '' coreSegment τ' = γ '' Icc 0 1 ∧
      (∀ p ∈ N', Φ' p ∈ Z ↔ p ∈ crossPlanes ∧ 0 ≤ p.2 ∧ p.2 ≤ τ') ∧
      (∀ p ∈ N', Φ' p ∈ D ↔ p.1 = 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ τ') ∧
      (∀ p ∈ N', Φ' p ∈ W ↔ 0 ≤ p.2 ∧ p.2 ≤ τ') ∧
      (∀ p ∈ N', Φ' p ∈ Bd ↔ p.2 = 0 ∨ p.2 = τ') := by
  classical
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ → (ℝ × ℝ) × ℝ, w = fun r => Function.invFunOn ψ V (γ r) :=
    ⟨_, rfl⟩
  have hγSΩ : ∀ r ∈ Icc s 1, γ r ∈ S ∩ Ω' := fun r hr => hcov ⟨r, hr, rfl⟩
  have hIcc : ∀ r ∈ Icc s 1, r ∈ Icc (0 : ℝ) 1 := fun r hr => ⟨hs0.trans hr.1, hr.2⟩
  have hwV : ∀ r ∈ Icc s 1, w r ∈ V := fun r hr => by
    rw [hwdef]
    exact hψ.bijOn.surjOn.mapsTo_invFunOn (hγSΩ r hr)
  have hψw : ∀ r ∈ Icc s 1, ψ (w r) = γ r := fun r hr => by
    rw [hwdef]
    exact hψ.bijOn.invOn_invFunOn.2 (hγSΩ r hr)
  have hwax : ∀ r ∈ Icc s 1, (w r).1 = 0 ∧ (w r).2 ≤ 0 := fun r hr =>
    (hψD (w r) (hwV r hr)).mp (by rw [hψw r hr]; exact hγD r (hIcc r hr))
  have hweq : ∀ r ∈ Icc s 1, w r = ((0, 0), (w r).2) := fun r hr =>
    Prod.ext ((hwax r hr).1.trans Prod.mk_zero_zero.symm) rfl
  have hνc : ContinuousOn (fun r => (w r).2) (Icc s 1) := by
    have h1 : ContinuousOn (Function.invFunOn ψ V) (S ∩ Ω') :=
      hψ.isPiecewiseAffineOn_invFunOn.continuousOn
    have h2 : ContinuousOn γ (Icc s 1) := hγc.mono fun r hr => hIcc r hr
    rw [hwdef]
    exact continuous_snd.comp_continuousOn (h1.comp h2 fun r hr => hγSΩ r hr)
  have hνi : InjOn (fun r => (w r).2) (Icc s 1) := by
    intro r₁ hr₁ r₂ hr₂ h
    apply hγi (hIcc r₁ hr₁) (hIcc r₂ hr₂)
    rw [← hψw r₁ hr₁, ← hψw r₂ hr₂, hweq r₁ hr₁, hweq r₂ hr₂]
    exact congrArg (fun t => ψ ((0, 0), t)) h
  have hsmem : s ∈ Icc s 1 := ⟨le_rfl, hs1.le⟩
  have h1mem : (1 : ℝ) ∈ Icc s 1 := ⟨hs1.le, le_rfl⟩
  have hw1 : (w 1).2 = 0 := (hψBd (w 1) (hwV 1 h1mem)).mp (by rw [hψw 1 h1mem]; exact hγ1)
  have hlt : (w s).2 < (w 1).2 := by
    rcases (hwax s hsmem).2.lt_or_eq with h | h
    · rwa [hw1]
    · exact absurd (hνi hsmem h1mem (h.trans hw1.symm)) hs1.ne
  have hνmono : StrictMonoOn (fun r => (w r).2) (Icc s 1) :=
    hνc.strictMonoOn_of_injOn_Icc hs1.le hlt.le hνi
  set v' := (w 1).2 - (w s).2 with hv'def
  have hv' : 0 < v' := sub_pos.mpr hlt
  have hws : (w s).2 = -v' := by rw [hv'def, hw1]; ring
  have hcoreψ : ∀ v ∈ Icc (0 : ℝ) v', ∃ r ∈ Icc s 1,
      (w r).2 = (w s).2 + v ∧ w s + ((0, 0), v) = w r := by
    intro v hv
    have hmem : (w s).2 + v ∈ Icc (w s).2 (w 1).2 :=
      ⟨by linarith [hv.1], by linarith [hv.2]⟩
    obtain ⟨r, hr, hνr⟩ := intermediate_value_Icc hs1.le hνc hmem
    simp only at hνr
    refine ⟨r, hr, hνr, ?_⟩
    rw [hweq r hr, hweq s hsmem, hνr]
    ext <;> simp
  have hq₀N : ((0, 0), τ) ∈ N := hcore ⟨rfl, hτ.le, le_rfl⟩
  have hw₀eq : Function.invFunOn ψ V (Φ ((0, 0), τ)) = w s := by rw [hΦtip, hwdef]
  have hori : ∀ v : ℝ, 0 < v → v ≤ v' → ∀ u : ℝ, 0 < u → u ≤ τ →
      Φ ((0, 0), τ - u) ≠ ψ (Function.invFunOn ψ V (Φ ((0, 0), τ)) + ((0, 0), v)) := by
    intro v hv hvv u hu huτ heq
    obtain ⟨r, hr, hνr, hwr⟩ := hcoreψ v ⟨hv.le, hvv⟩
    rw [hw₀eq, hwr, hψw r hr] at heq
    have hmem : Φ ((0, 0), τ - u) ∈ γ '' Icc 0 s := by
      rw [← hΦcore]
      exact ⟨_, ⟨rfl, by linarith, by linarith⟩, rfl⟩
    obtain ⟨r₁, hr₁, hγr₁⟩ := hmem
    have hrr : r₁ = r := hγi ⟨hr₁.1, hr₁.2.trans hs1.le⟩ (hIcc r hr) (hγr₁.trans heq)
    have hrs : r ≠ s := by
      intro hrs
      rw [hrs] at hνr
      linarith
    exact hrs (le_antisymm (hrr ▸ hr₁.2) hr.1)
  obtain ⟨G, ρ, μ, hρ, hμ, hG, hballN, hGloc, hGX, hGL, hGq₀, hGhom, hGcore⟩ :=
    exists_junction hN hV hΩ hΩ' hΦ hψ
      (fun p hp hp2 => by rw [hZ p hp]; exact and_iff_left hp2.le)
      (fun p hp hp2 => by rw [hD p hp]; exact and_iff_left hp2.le)
      (c := 0) (fun p hp hp2 => by rw [hψZ p hp]; exact and_iff_left hp2.le)
      (fun p hp hp2 => by rw [hψD p hp]; exact and_iff_left hp2.le)
      hτ hq₀N (by rw [hΦtip]; exact (hγSΩ s hsmem).2) (by rw [hw₀eq]; linarith)
      hv' hτ hori
  rw [hw₀eq] at hGq₀
  set τ₁ := τ + μ * v' with hτ₁def
  have hμv : 0 < μ * v' := mul_pos hμ hv'
  have hττ₁ : τ < τ₁ := by rw [hτ₁def]; linarith
  have hGq₀' : G ((0, 0), τ) = ((0, 0), -v') := by rw [hGq₀, hweq s hsmem, hws]
  have hGqf : G ((0, 0), τ₁) = 0 := by
    rw [hτ₁def, hGcore (μ * v') hμv.le, hGq₀, mul_div_cancel_left₀ v' hμ.ne', hweq s hsmem,
      hws]
    ext <;> simp
  have hGc : Continuous G := continuousOn_univ.mp hG.isPiecewiseAffineOn.continuousOn
  obtain ⟨Wf, ρf, hρf, -, hWf, hWfG, hWfhom⟩ :=
    hG.exists_isPLHomeomorphOn_univ_homogeneous isOpen_univ isOpen_univ
      (mem_univ ((0, 0), τ₁))
  have hWfq : Wf ((0, 0), τ₁) = 0 := (hWfG (mem_ball_self hρf)).trans hGqf
  have hcyl := add_axis_of_homogeneous hμ hv' hτ₁def hρf hGhom hGq₀' hWfG hWfq hWfhom
  have hflat : ∀ p : (ℝ × ℝ) × ℝ,
      Wf p = Wf (p.1, τ₁) + ((0, 0), (p.2 - τ₁) / μ) := by
    intro p
    have h := hcyl (p.1, 0) (p.2 - τ₁)
    have e1 : ((0, 0), τ₁) + (p.1, (0 : ℝ)) = (p.1, τ₁) := by ext <;> simp
    have e2 : ((0, 0), τ₁) + (p.1, (0 : ℝ)) + ((0, 0), p.2 - τ₁) = p := by ext <;> simp
    rwa [e2, e1] at h
  set lam : ℝ × ℝ → ℝ := fun a => (Wf (a, τ₁)).2 with hlamdef
  have hlamPA : IsPiecewiseAffineOn lam univ := by
    let emb : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) × ℝ :=
      (LinearMap.inl ℝ (ℝ × ℝ) ℝ).toAffineMap + AffineMap.const ℝ (ℝ × ℝ) ((0, 0), τ₁)
    have hemb : IsPiecewiseAffineOn emb univ := isPiecewiseAffineOn_of_affine emb isOpen_univ
    have h := (hWf.isPiecewiseAffineOn.comp hemb).affine_comp
      (LinearMap.snd ℝ (ℝ × ℝ) ℝ).toAffineMap
    rw [preimage_univ, inter_univ] at h
    refine h.congr fun a _ => ?_
    simp only [hlamdef, Function.comp_apply, emb]
    congr 2
    ext <;> simp
  have hlam0 : lam 0 = 0 := by
    change (Wf ((0, 0), τ₁)).2 = 0
    rw [hWfq]
    rfl
  set cf : ℝ × ℝ → ℝ := fun a => -μ * lam a with hcfdef
  have hcfPA : IsPiecewiseAffineOn cf univ :=
    (isPiecewiseAffineOn_real_affine hlamPA (-μ) 0).congr fun a _ => by simp [hcfdef]
  have hcf0 : cf 0 = 0 := by simp [hcfdef, hlam0]
  set t₁ := τ + μ * v' / 2 with ht₁def
  set Sc := verticalClamp cf t₁ with hScdef
  have hSc : IsPLHomeomorphOn Sc univ univ := isPLHomeomorphOn_verticalClamp hcfPA t₁
  set G' := G ∘ Sc with hG'def
  have hG' : IsPLHomeomorphOn G' univ univ := hSc.trans hG
  have hG'c : Continuous G' := continuousOn_univ.mp hG'.isPiecewiseAffineOn.continuousOn
  have hScfst : ∀ p, (Sc p).1 = p.1 := fun p => rfl
  have hG'X : ∀ p, p ∈ crossPlanes ↔ G' p ∈ crossPlanes := fun p =>
    Iff.trans Iff.rfl (hGX (Sc p))
  have hG'L : ∀ p, p.1 = 0 ↔ (G' p).1 = 0 := fun p => Iff.trans Iff.rfl (hGL (Sc p))
  have hG'axis : ∀ t, G' ((0, 0), t) = G ((0, 0), t) := fun t => by
    simp only [hG'def, Function.comp_apply, hScdef, verticalClamp_axis hcf0]
  set ρ' := min ρ (μ * v' / 2) with hρ'def
  have hρ' : 0 < ρ' := lt_min hρ (by positivity)
  have hball' : ball (((0 : ℝ), (0 : ℝ)), τ) ρ' ⊆ ball ((0, 0), τ) ρ :=
    ball_subset_ball (min_le_left _ _)
  have hScball : ∀ p ∈ ball (((0 : ℝ), (0 : ℝ)), τ) ρ', Sc p = p := by
    intro p hp
    apply verticalClamp_of_le
    have h1 : dist p.2 τ < ρ' := lt_of_le_of_lt (le_max_right _ _) (mem_ball.mp hp)
    rw [Real.dist_eq] at h1
    have h2 := le_abs_self (p.2 - τ)
    have h3 : ρ' ≤ μ * v' / 2 := min_le_right _ _
    rw [ht₁def]
    linarith
  have hG'loc : ∀ p ∈ ball (((0 : ℝ), (0 : ℝ)), τ) ρ', G' p ∈ V ∧ ψ (G' p) = Φ p := by
    intro p hp
    simp only [hG'def, Function.comp_apply, hScball p hp]
    exact hGloc p (hball' hp)
  have hG'core : ∀ u : ℝ, 0 ≤ u → u ≤ μ * v' → ∃ r ∈ Icc s 1,
      G' ((0, 0), τ + u) = w r ∧ (w r).2 = (w s).2 + u / μ := by
    intro u hu huv
    have hmem : u / μ ∈ Icc (0 : ℝ) v' :=
      ⟨div_nonneg hu hμ.le, by rw [div_le_iff₀ hμ]; linarith⟩
    obtain ⟨r, hr, hνr, hwr⟩ := hcoreψ (u / μ) hmem
    exact ⟨r, hr, by rw [hG'axis, hGcore u hu, hGq₀, hwr], hνr⟩
  have hGsurj' : Function.Surjective G' := fun y => by
    obtain ⟨x, -, hx⟩ := hG'.bijOn.surjOn (mem_univ y)
    exact ⟨x, hx⟩
  have hN₂ : IsOpen (G' ⁻¹' V) := hV.preimage hG'c
  have hGimg : G' '' (G' ⁻¹' V) = V := image_preimage_eq V hGsurj'
  have hGN₂ : IsPLHomeomorphOn G' (G' ⁻¹' V) V := by
    have h := hG'.restrict_isOpen hN₂ (subset_univ _) (by rw [hGimg]; exact hV)
    rwa [hGimg] at h
  have hΞ : IsPLHomeomorphOn (ψ ∘ G') (G' ⁻¹' V) (S ∩ Ω') := hGN₂.trans hψ
  set Φ' : (ℝ × ℝ) × ℝ → A := fun p => if p.2 ≤ τ then Φ p else ψ (G' p) with hΦ'def
  set N₁ : Set ((ℝ × ℝ) × ℝ) := (N ∩ {p | p.2 < τ}) ∪ ball ((0, 0), τ) ρ' with hN₁def
  set N₃ : Set ((ℝ × ℝ) × ℝ) := G' ⁻¹' V ∩ {p | τ < p.2} with hN₃def
  have hN₁o : IsOpen N₁ :=
    (hN.inter (isOpen_lt continuous_snd continuous_const)).union isOpen_ball
  have hN₃o : IsOpen N₃ := hN₂.inter (isOpen_lt continuous_const continuous_snd)
  have hN₁N : N₁ ⊆ N := union_subset inter_subset_left fun p hp => (hballN (hball' hp)).1
  have hN₃N₂ : N₃ ⊆ G' ⁻¹' V := inter_subset_left
  have hEq₁ : EqOn Φ' Φ N₁ := by
    rintro p (hp | hp)
    · exact ite_eq_left (le_of_lt hp.2)
    · by_cases h : p.2 ≤ τ
      · exact ite_eq_left h
      · change (if p.2 ≤ τ then Φ p else ψ (G' p)) = Φ p
        rw [ite_eq_right h]
        exact (hG'loc p hp).2
  have hEq₃ : EqOn Φ' (ψ ∘ G') N₃ := fun p hp => ite_eq_right (not_le.mpr hp.2)
  have hpt : ∀ p : (ℝ × ℝ) × ℝ, p.1 = 0 → p = ((0, 0), τ + (p.2 - τ)) := fun p hp =>
    Prod.ext (hp.trans Prod.mk_zero_zero.symm) (by ring)
  have hKlow : ∀ p ∈ coreSegment τ₁, p.2 ≤ τ → p ∈ N₁ := by
    rintro p ⟨hp1, hp2, -⟩ h
    rcases lt_or_eq_of_le h with h | h
    · exact Or.inl ⟨hcore ⟨hp1, hp2, h.le⟩, h⟩
    · refine Or.inr ?_
      rw [show p = ((0, 0), τ) from Prod.ext (hp1.trans Prod.mk_zero_zero.symm) h]
      exact mem_ball_self hρ'
  have hKhigh : ∀ p ∈ coreSegment τ₁, τ < p.2 →
      p ∈ N₃ ∧ ∃ r ∈ Icc s 1, s < r ∧ Φ' p = γ r := by
    rintro p ⟨hp1, hp2, hp3⟩ h
    obtain ⟨r, hr, hGr, hνr⟩ :=
      hG'core (p.2 - τ) (by linarith) (by rw [hτ₁def] at hp3; linarith)
    have hGp : G' p = w r := by rw [hpt p hp1, hGr]
    have hrs : s < r := by
      rcases hr.1.eq_or_lt with hrs | hrs
      · exfalso
        rw [← hrs] at hνr
        have h0 : (p.2 - τ) / μ = 0 := by linarith
        rw [div_eq_zero_iff] at h0
        rcases h0 with h' | h'
        · linarith
        · exact hμ.ne' h'
      · exact hrs
    refine ⟨⟨?_, h⟩, r, hr, hrs, ?_⟩
    · change G' p ∈ V
      rw [hGp]
      exact hwV r hr
    · change (if p.2 ≤ τ then Φ p else ψ (G' p)) = γ r
      rw [ite_eq_right (not_le.mpr h), hGp, hψw r hr]
  have hKN : coreSegment τ₁ ⊆ N₁ ∪ N₃ := by
    intro p hp
    by_cases h : p.2 ≤ τ
    · exact Or.inl (hKlow p hp h)
    · exact Or.inr (hKhigh p hp (not_le.mp h)).1
  have hΦcont : ContinuousOn Φ N := hΦ.isPiecewiseAffineOn.continuousOn
  have hΞcont : ContinuousOn (ψ ∘ G') (G' ⁻¹' V) := hΞ.isPiecewiseAffineOn.continuousOn
  have hΦ'cont : ContinuousOn Φ' (N₁ ∪ N₃) := by
    refine continuousOn_of_forall_continuousAt fun p hp => ?_
    rcases hp with hp | hp
    · exact (hΦcont.continuousAt (hN.mem_nhds (hN₁N hp))).congr
        (Filter.eventuallyEq_of_mem (hN₁o.mem_nhds hp) fun q hq => (hEq₁ hq).symm)
    · exact (hΞcont.continuousAt (hN₂.mem_nhds (hN₃N₂ hp))).congr
        (Filter.eventuallyEq_of_mem (hN₃o.mem_nhds hp) fun q hq => (hEq₃ hq).symm)
  have hinj₁ : InjOn Φ' N₁ := (hΦ.bijOn.injOn.mono hN₁N).congr hEq₁.symm
  have hinj₃ : InjOn Φ' N₃ := (hΞ.bijOn.injOn.mono hN₃N₂).congr hEq₃.symm
  have hlowimg : ∀ p ∈ coreSegment τ₁, p.2 ≤ τ → Φ' p ∈ γ '' Icc 0 s := by
    intro p hp h
    rw [← hΦcore]
    exact ⟨p, ⟨hp.1, hp.2.1, h⟩, (ite_eq_left h).symm⟩
  have hinjK : InjOn Φ' (coreSegment τ₁) := by
    intro p hp q hq hpq
    by_cases hp2 : p.2 ≤ τ <;> by_cases hq2 : q.2 ≤ τ
    · exact hinj₁ (hKlow p hp hp2) (hKlow q hq hq2) hpq
    · exfalso
      obtain ⟨-, rq, hrq, hsrq, hrqeq⟩ := hKhigh q hq (not_le.mp hq2)
      obtain ⟨r₁, hr₁, hγr₁⟩ := hlowimg p hp hp2
      have := hγi ⟨hr₁.1, hr₁.2.trans hs1.le⟩ (hIcc rq hrq) (hγr₁.trans (hpq.trans hrqeq))
      linarith [hr₁.2]
    · exfalso
      obtain ⟨-, rp, hrp, hsrp, hrpeq⟩ := hKhigh p hp (not_le.mp hp2)
      obtain ⟨r₁, hr₁, hγr₁⟩ := hlowimg q hq hq2
      have := hγi ⟨hr₁.1, hr₁.2.trans hs1.le⟩ (hIcc rp hrp)
        (hγr₁.trans (hpq.symm.trans hrpeq))
      linarith [hr₁.2]
    · exact hinj₃ (hKhigh p hp (not_le.mp hp2)).1 (hKhigh q hq (not_le.mp hq2)).1 hpq
  obtain ⟨N'', hN''o, hKN'', hN''sub, hinjN''⟩ :=
    exists_isOpen_injOn_of_isCompact (hN₁o.union hN₃o) hΦ'cont (isCompact_coreSegment τ₁)
      hKN hinjK (fun p hp => by
        rcases hKN hp with h | h
        · exact ⟨N₁, hN₁o.mem_nhds h, hinj₁⟩
        · exact ⟨N₃, hN₃o.mem_nhds h, hinj₃⟩)
  have hsplit : N'' = (N'' ∩ N₁) ∪ (N'' ∩ N₃) := by
    rw [← inter_union_distrib_left, inter_eq_left.mpr hN''sub]
  obtain ⟨Ω'', hΩ''o, hΦ'PL⟩ := isPLHomeomorphOn_union_of_eqOn hΦ hΞ hΩ hΩ'
    (hN''o.inter hN₁o) (hN''o.inter hN₃o) (inter_subset_right.trans hN₁N)
    (inter_subset_right.trans hN₃N₂) (hEq₁.mono inter_subset_right)
    (hEq₃.mono inter_subset_right) (by rw [← hsplit]; exact hinjN'')
  rw [← hsplit] at hΦ'PL
  have hcase : ∀ p ∈ N'', (p.2 ≤ τ ∧ p ∈ N ∧ Φ' p = Φ p) ∨
      (τ < p.2 ∧ G' p ∈ V ∧ Φ' p = ψ (G' p)) := by
    intro p hp
    by_cases h : p.2 ≤ τ
    · refine Or.inl ⟨h, ?_, ite_eq_left h⟩
      rcases hN''sub hp with h1 | h1
      · exact hN₁N h1
      · exact absurd h1.2 (not_lt.mpr h)
    · refine Or.inr ⟨not_le.mp h, ?_, ite_eq_right h⟩
      rcases hN''sub hp with h1 | h1
      · rcases h1 with h1 | h1
        · exact absurd h1.2 (not_lt.mpr (not_le.mp h).le)
        · exact (hG'loc p h1).1
      · exact h1.1
  set δ₀ := μ * v' / 2 with hδ₀def
  have hδ₀ : 0 < δ₀ := by positivity
  have hlamc : Continuous lam := continuousOn_univ.mp hlamPA.continuousOn
  obtain ⟨r₁, hr₁, hr₁lam⟩ : ∃ r₁ > 0, ∀ a : ℝ × ℝ, ‖a‖ < r₁ →
      μ * |lam a| < min (δ₀ / 4) (ρf / 4) := by
    have hm : 0 < min (δ₀ / 4) (ρf / 4) / μ :=
      div_pos (lt_min (by positivity) (by positivity)) hμ
    obtain ⟨r, hr, hball⟩ := Metric.continuous_iff.mp hlamc 0 _ hm
    refine ⟨r, hr, fun a ha => ?_⟩
    have h := hball a (by rw [dist_zero_right]; exact ha)
    rw [Real.dist_eq, hlam0, sub_zero, lt_div_iff₀ hμ] at h
    linarith [mul_comm μ |lam a|]
  set rT := min (min (δ₀ / 2) (ρf / 2)) r₁ with hrTdef
  have hrT : 0 < rT := lt_min (lt_min (by positivity) (by positivity)) hr₁
  have hrTδ : rT ≤ δ₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hrTρ : rT ≤ ρf / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hTprop : ∀ p ∈ ball (((0 : ℝ), (0 : ℝ)), τ₁) rT, (G' p).2 = (p.2 - τ₁) / μ := by
    intro p hp
    have hd := mem_ball.mp hp
    rw [Prod.dist_eq] at hd
    have hp1 : ‖p.1‖ < rT := by
      have h := lt_of_le_of_lt (le_max_left _ _) hd
      rwa [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, dist_zero_right] at h
    have hp2 : |p.2 - τ₁| < rT := by
      have h := lt_of_le_of_lt (le_max_right _ _) hd
      rwa [Real.dist_eq] at h
    have hcfp := hr₁lam p.1 (lt_of_lt_of_le hp1 (min_le_right _ _))
    have hcfabs : |cf p.1| = μ * |lam p.1| := by
      rw [hcfdef]
      simp only
      rw [abs_mul, abs_neg, abs_of_pos hμ]
    have hc1 : μ * |lam p.1| < δ₀ / 4 := lt_of_lt_of_le hcfp (min_le_left _ _)
    have hc2 : μ * |lam p.1| < ρf / 4 := lt_of_lt_of_le hcfp (min_le_right _ _)
    have hge : 2 * |cf p.1| ≤ p.2 - t₁ := by
      rw [hcfabs, ht₁def]
      have h3 := neg_abs_le (p.2 - τ₁)
      have h4 : τ₁ = τ + 2 * δ₀ := by rw [hτ₁def, hδ₀def]; ring
      linarith
    have hSp : Sc p = (p.1, p.2 + cf p.1) := verticalClamp_of_ge hge
    have hSball : Sc p ∈ ball (((0 : ℝ), (0 : ℝ)), τ₁) ρf := by
      rw [hSp, mem_ball, Prod.dist_eq]
      apply max_lt
      · rw [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, dist_zero_right]
        linarith
      · rw [Real.dist_eq]
        calc |p.2 + cf p.1 - τ₁| = |(p.2 - τ₁) + cf p.1| := by ring_nf
          _ ≤ |p.2 - τ₁| + |cf p.1| := abs_add_le _ _
          _ < ρf := by rw [hcfabs]; linarith
    have hG'p : G' p = Wf (Sc p) := by
      simp only [hG'def, Function.comp_apply]
      exact (hWfG hSball).symm
    rw [hG'p, hflat (Sc p), hSp, Prod.snd_add]
    change lam p.1 + ((p.2 + -μ * lam p.1 - τ₁) / μ) = (p.2 - τ₁) / μ
    field_simp
    ring
  set Mset : Set ((ℝ × ℝ) × ℝ) := {p | (G' p).2 < 0 ∧ p.2 < τ₁ - rT / 2} with hMdef
  have hMo : IsOpen Mset := (isOpen_lt (continuous_snd.comp hG'c) continuous_const).inter
    (isOpen_lt continuous_snd continuous_const)
  set Nf := N'' ∩ (({p | p.2 < τ} ∪ Mset) ∪ ball (((0 : ℝ), (0 : ℝ)), τ₁) rT) with hNfdef
  have hNfo : IsOpen Nf := hN''o.inter
    (((isOpen_lt continuous_snd continuous_const).union hMo).union isOpen_ball)
  have hNfsub : Nf ⊆ N'' := inter_subset_left
  have hKNf : coreSegment τ₁ ⊆ Nf := by
    intro p hp
    refine ⟨hKN'' hp, ?_⟩
    obtain ⟨hp1, hp2, hp3⟩ := hp
    by_cases h1 : p.2 < τ
    · exact Or.inl (Or.inl h1)
    by_cases h2 : p.2 < τ₁ - rT / 2
    · refine Or.inl (Or.inr ⟨?_, h2⟩)
      obtain ⟨r, hr, hGr, hνr⟩ :=
        hG'core (p.2 - τ) (by linarith) (by rw [hτ₁def] at hp3; linarith)
      rw [hpt p hp1, hGr, hνr, hws]
      have h3 : p.2 - τ < μ * v' := by rw [hτ₁def] at h2; linarith
      have h4 : (p.2 - τ) / μ < v' := by rw [div_lt_iff₀ hμ]; linarith
      linarith
    · refine Or.inr ?_
      rw [show p = ((0, 0), p.2) from Prod.ext (hp1.trans Prod.mk_zero_zero.symm) rfl,
        mem_ball, dist_corePoint, abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
  have hheight : ∀ p ∈ Nf, τ < p.2 →
      ((G' p).2 ≤ 0 ↔ p.2 ≤ τ₁) ∧ ((G' p).2 = 0 ↔ p.2 = τ₁) := by
    rintro p ⟨-, hp⟩ hpτ
    rcases hp with (hp | hp) | hp
    · exact absurd hp (not_lt.mpr hpτ.le)
    · have h3 : p.2 < τ₁ := by linarith [hp.2]
      exact ⟨iff_of_true hp.1.le h3.le, iff_of_false hp.1.ne h3.ne⟩
    · rw [hTprop p hp]
      refine ⟨?_, ?_⟩
      · rw [div_le_iff₀ hμ, zero_mul]
        constructor <;> intro h <;> linarith
      · rw [div_eq_zero_iff, sub_eq_zero]
        exact ⟨fun h => h.resolve_right hμ.ne', Or.inl⟩
  obtain ⟨O₃, hO₃, himg₃⟩ := hΦ'PL.exists_image_eq_inter hNfo
  rw [inter_eq_right.mpr hNfsub] at himg₃
  have hΦ'Nf := hΦ'PL.restrict_of_image_eq_inter hNfo hNfsub hO₃ (by rw [himg₃, inter_assoc])
  rw [inter_assoc] at hΦ'Nf
  refine ⟨Φ', Nf, Ω'' ∩ O₃, τ₁, hNfo, hΩ''o.inter hO₃, hΦ'Nf, by linarith, hKNf, ?_, ?_, ?_,
    ?_, ?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨p, hp, rfl⟩
      by_cases h : p.2 ≤ τ
      · exact image_mono (Icc_subset_Icc le_rfl hs1.le) (hlowimg p hp h)
      · obtain ⟨-, r, hr, -, heq⟩ := hKhigh p hp (not_le.mp h)
        exact ⟨r, ⟨hs0.trans hr.1, hr.2⟩, heq.symm⟩
    · rintro _ ⟨r, hr, rfl⟩
      by_cases hrs : r ≤ s
      · have hmem : γ r ∈ Φ '' coreSegment τ := by
          rw [hΦcore]
          exact ⟨r, ⟨hr.1, hrs⟩, rfl⟩
        obtain ⟨p, hp, hpeq⟩ := hmem
        exact ⟨p, ⟨hp.1, hp.2.1, hp.2.2.trans hττ₁.le⟩, by rw [← hpeq]; exact ite_eq_left hp.2.2⟩
      · rw [not_le] at hrs
        have hrmem : r ∈ Icc s 1 := ⟨hrs.le, hr.2⟩
        have hv : 0 < (w r).2 - (w s).2 := sub_pos.mpr (hνmono hsmem hrmem hrs)
        have hvle : (w r).2 - (w s).2 ≤ v' := by
          have h1 := hνmono.monotoneOn hrmem h1mem hr.2
          rw [hv'def]
          linarith
        obtain ⟨r', hr', hGr', hνr'⟩ :=
          hG'core (μ * ((w r).2 - (w s).2)) (by positivity)
            (mul_le_mul_of_nonneg_left hvle hμ.le)
        have hr'r : r' = r := by
          apply hνi hr' hrmem
          simp only
          rw [hνr', mul_div_cancel_left₀ _ hμ.ne']
          ring
        have hmem : ((0, 0), τ + μ * ((w r).2 - (w s).2)) ∈ coreSegment τ₁ :=
          ⟨rfl, by nlinarith, by rw [hτ₁def]; nlinarith⟩
        refine ⟨_, hmem, ?_⟩
        change (if τ + μ * ((w r).2 - (w s).2) ≤ τ then Φ _ else ψ (G' _)) = γ r
        rw [ite_eq_right (by nlinarith), hGr', hr'r, hψw r hrmem]
  · intro p hp
    rcases hcase p (hNfsub hp) with ⟨h, hpN, heq⟩ | ⟨h, hGV, heq⟩
    · rw [heq, hZ p hpN]
      exact ⟨fun ⟨a, b⟩ => ⟨a, b, by linarith⟩, fun ⟨a, b, _⟩ => ⟨a, b⟩⟩
    · rw [heq, hψZ _ hGV, ← hG'X p, (hheight p hp h).1]
      exact ⟨fun ⟨a, b⟩ => ⟨a, by linarith, b⟩, fun ⟨a, _, b⟩ => ⟨a, b⟩⟩
  · intro p hp
    rcases hcase p (hNfsub hp) with ⟨h, hpN, heq⟩ | ⟨h, hGV, heq⟩
    · rw [heq, hD p hpN]
      exact ⟨fun ⟨a, b⟩ => ⟨a, b, by linarith⟩, fun ⟨a, b, _⟩ => ⟨a, b⟩⟩
    · rw [heq, hψD _ hGV, ← hG'L p, (hheight p hp h).1]
      exact ⟨fun ⟨a, b⟩ => ⟨a, by linarith, b⟩, fun ⟨a, _, b⟩ => ⟨a, b⟩⟩
  · intro p hp
    rcases hcase p (hNfsub hp) with ⟨h, hpN, heq⟩ | ⟨h, hGV, heq⟩
    · rw [heq, hW p hpN]
      exact ⟨fun a => ⟨a, by linarith⟩, fun ⟨a, _⟩ => a⟩
    · rw [heq, hψW _ hGV, (hheight p hp h).1]
      exact ⟨fun b => ⟨by linarith, b⟩, fun ⟨_, b⟩ => b⟩
  · intro p hp
    rcases hcase p (hNfsub hp) with ⟨h, hpN, heq⟩ | ⟨h, hGV, heq⟩
    · rw [heq, hBd p hpN]
      exact ⟨Or.inl, fun h' => h'.resolve_right (by linarith)⟩
    · rw [heq, hψBd _ hGV, (hheight p hp h).2]
      exact ⟨Or.inr, fun h' => h'.resolve_left (by linarith)⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ArcStraighteningFinal.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ArcStraightening.lean ======
section


open Set Topology Metric Filter

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

theorem exists_arcStraightening {S Z D W Bd : Set A} {γ : ℝ → A}
    (hγc : ContinuousOn γ (Icc 0 1)) (hγi : InjOn γ (Icc 0 1))
    (hγS : ∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ S) (hγD : ∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ D)
    (hγ1 : γ 1 ∈ Bd)
    {ψ₀ : (ℝ × ℝ) × ℝ → A} {V₀ : Set ((ℝ × ℝ) × ℝ)} {Ω₀ : Set A} (hV₀ : IsOpen V₀)
    (hΩ₀ : IsOpen Ω₀) (hψ₀ : IsPLHomeomorphOn ψ₀ V₀ (S ∩ Ω₀))
    (h0V₀ : (0 : (ℝ × ℝ) × ℝ) ∈ V₀) (hψ₀0 : ψ₀ 0 = γ 0)
    (hψ₀Z : ∀ p ∈ V₀, ψ₀ p ∈ Z ↔ p ∈ crossPlanes ∧ 0 ≤ p.2)
    (hψ₀D : ∀ p ∈ V₀, ψ₀ p ∈ D ↔ p.1 = 0 ∧ 0 ≤ p.2)
    (hψ₀W : ∀ p ∈ V₀, ψ₀ p ∈ W ↔ 0 ≤ p.2) (hψ₀Bd : ∀ p ∈ V₀, ψ₀ p ∈ Bd ↔ p.2 = 0)
    {ψ₁ : (ℝ × ℝ) × ℝ → A} {V₁ : Set ((ℝ × ℝ) × ℝ)} {Ω₁ : Set A} (hV₁ : IsOpen V₁)
    (hΩ₁ : IsOpen Ω₁) (hψ₁ : IsPLHomeomorphOn ψ₁ V₁ (S ∩ Ω₁)) (hγ1Ω₁ : γ 1 ∈ Ω₁)
    (hψ₁Z : ∀ p ∈ V₁, ψ₁ p ∈ Z ↔ p ∈ crossPlanes ∧ p.2 ≤ 0)
    (hψ₁D : ∀ p ∈ V₁, ψ₁ p ∈ D ↔ p.1 = 0 ∧ p.2 ≤ 0)
    (hψ₁W : ∀ p ∈ V₁, ψ₁ p ∈ W ↔ p.2 ≤ 0) (hψ₁Bd : ∀ p ∈ V₁, ψ₁ p ∈ Bd ↔ p.2 = 0)
    (hint : ∀ r ∈ Ioo (0 : ℝ) 1, ∃ (ψ : (ℝ × ℝ) × ℝ → A) (V : Set ((ℝ × ℝ) × ℝ))
      (Ω : Set A), IsOpen V ∧ IsOpen Ω ∧ IsPLHomeomorphOn ψ V (S ∩ Ω) ∧ γ r ∈ Ω ∧
        (∀ p ∈ V, ψ p ∈ Z ↔ p ∈ crossPlanes) ∧ (∀ p ∈ V, ψ p ∈ D ↔ p.1 = 0) ∧
        (∀ p ∈ V, ψ p ∈ W) ∧ ∀ p ∈ V, ψ p ∉ Bd) :
    ∃ (Φ : (ℝ × ℝ) × ℝ → A) (N : Set ((ℝ × ℝ) × ℝ)) (Ω : Set A) (τ : ℝ),
      IsOpen N ∧ IsOpen Ω ∧ IsPLHomeomorphOn Φ N (S ∩ Ω) ∧ 0 < τ ∧ coreSegment τ ⊆ N ∧
      Φ '' coreSegment τ = γ '' Icc 0 1 ∧
      (∀ p ∈ N, Φ p ∈ Z ↔ p ∈ crossPlanes ∧ 0 ≤ p.2 ∧ p.2 ≤ τ) ∧
      (∀ p ∈ N, Φ p ∈ D ↔ p.1 = 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ τ) ∧
      (∀ p ∈ N, Φ p ∈ W ↔ 0 ≤ p.2 ∧ p.2 ≤ τ) ∧
      (∀ p ∈ N, Φ p ∈ Bd ↔ p.2 = 0 ∨ p.2 = τ) := by
  classical
  obtain ⟨s₀, τ₀, hs₀, hs₀1, hτ₀, hcore₀, hcoreimg₀, htip₀⟩ :=
    exists_arcStraightening_base hγc hγi hγS hγD hΩ₀ hψ₀ h0V₀ hψ₀0 hψ₀D
  have hmem1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨u₁, hu₁, hu₁eq⟩ := continuousOn_iff'.mp hγc Ω₁ hΩ₁
  have h1u₁ : (1 : ℝ) ∈ u₁ := by
    have h : (1 : ℝ) ∈ γ ⁻¹' Ω₁ ∩ Icc 0 1 := ⟨hγ1Ω₁, hmem1⟩
    rw [hu₁eq] at h
    exact h.1
  obtain ⟨δ₁, hδ₁, hδ₁u⟩ := Metric.isOpen_iff.mp hu₁ 1 h1u₁
  set sb := max s₀ (1 - δ₁ / 2) with hsbdef
  have hsb1 : sb < 1 := max_lt hs₀1 (by linarith)
  have hs₀sb : s₀ ≤ sb := le_max_left _ _
  have hcov₁ : γ '' Icc sb 1 ⊆ S ∩ Ω₁ := by
    rintro _ ⟨r, hr, rfl⟩
    have hr01 : r ∈ Icc (0 : ℝ) 1 := ⟨hs₀.le.trans (hs₀sb.trans hr.1), hr.2⟩
    refine ⟨hγS r hr01, ?_⟩
    have hsbr : 1 - δ₁ / 2 ≤ r := (le_max_right _ _).trans hr.1
    have hru : r ∈ u₁ := hδ₁u (by
      rw [mem_ball, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hr.2])]
      linarith)
    have h : r ∈ u₁ ∩ Icc 0 1 := ⟨hru, hr01⟩
    rw [← hu₁eq] at h
    exact h.1
  have hint' : ∀ r : Icc s₀ sb, ∃ (ψ : (ℝ × ℝ) × ℝ → A) (V : Set ((ℝ × ℝ) × ℝ)) (Ω : Set A),
      IsOpen V ∧ IsOpen Ω ∧ IsPLHomeomorphOn ψ V (S ∩ Ω) ∧ γ r ∈ Ω ∧
        (∀ p ∈ V, ψ p ∈ Z ↔ p ∈ crossPlanes) ∧ (∀ p ∈ V, ψ p ∈ D ↔ p.1 = 0) ∧
        (∀ p ∈ V, ψ p ∈ W) ∧ ∀ p ∈ V, ψ p ∉ Bd := fun r =>
    hint r ⟨hs₀.trans_le r.2.1, r.2.2.trans_lt hsb1⟩
  choose ψf Vf Ωf hVf hΩf hψf hγf hZf hDf hWf hBdf using hint'
  have hU : ∀ r : Icc s₀ sb, ∃ U : Set ℝ, IsOpen U ∧ γ ⁻¹' Ωf r ∩ Icc 0 1 = U ∩ Icc 0 1 :=
    fun r => continuousOn_iff'.mp hγc (Ωf r) (hΩf r)
  choose U hUo hUeq using hU
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := s₀) (b := sb))
    hUo (fun x hx => by
      refine mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
      have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨hs₀.le.trans hx.1, hx.2.trans hsb1.le⟩
      have h : x ∈ γ ⁻¹' Ωf ⟨x, hx⟩ ∩ Icc 0 1 := ⟨hγf ⟨x, hx⟩, hx01⟩
      rw [hUeq] at h
      exact h.1)
  have hchain : ∀ n : ℕ, ∃ (Φ : (ℝ × ℝ) × ℝ → A) (N : Set ((ℝ × ℝ) × ℝ)) (Ω : Set A)
      (τ : ℝ), IsOpen N ∧ IsOpen Ω ∧ IsPLHomeomorphOn Φ N (S ∩ Ω) ∧ 0 < τ ∧
        coreSegment τ ⊆ N ∧ Φ '' coreSegment τ = γ '' Icc 0 (min (s₀ + n * (δ / 2)) sb) ∧
        Φ ((0, 0), τ) = γ (min (s₀ + n * (δ / 2)) sb) ∧
        (∀ p ∈ N, Φ p ∈ Z ↔ p ∈ crossPlanes ∧ 0 ≤ p.2) ∧
        (∀ p ∈ N, Φ p ∈ D ↔ p.1 = 0 ∧ 0 ≤ p.2) ∧
        (∀ p ∈ N, Φ p ∈ W ↔ 0 ≤ p.2) ∧ ∀ p ∈ N, Φ p ∈ Bd ↔ p.2 = 0 := by
    intro n
    induction n with
    | zero =>
      have h0 : min (s₀ + ((0 : ℕ) : ℝ) * (δ / 2)) sb = s₀ := by
        rw [Nat.cast_zero, zero_mul, add_zero, min_eq_left hs₀sb]
      rw [h0]
      exact ⟨ψ₀, V₀, Ω₀, τ₀, hV₀, hΩ₀, hψ₀, hτ₀, hcore₀, hcoreimg₀, htip₀, hψ₀Z, hψ₀D,
        hψ₀W, hψ₀Bd⟩
    | succ n ih =>
      obtain ⟨Φ, N, Ω, τ, hN, hΩ, hΦ, hτ, hcore, hcoreimg, htip, hZ, hD, hW, hBd⟩ := ih
      set a := s₀ + (n : ℝ) * (δ / 2) with hadef
      have ha' : s₀ + ((n + 1 : ℕ) : ℝ) * (δ / 2) = a + δ / 2 := by
        rw [hadef]
        push_cast
        ring
      rw [ha']
      set s := min a sb with hsdef
      set s' := min (a + δ / 2) sb with hs'def
      have hs₀a : s₀ ≤ a := by
        rw [hadef]
        have : (0 : ℝ) ≤ n * (δ / 2) := by positivity
        linarith
      have hss' : s ≤ s' := min_le_min_right _ (by linarith)
      rcases hss'.lt_or_eq with hlt | heq
      · have hsmem : s ∈ Icc s₀ sb := ⟨le_min hs₀a hs₀sb, min_le_right _ _⟩
        obtain ⟨r, hr⟩ := hleb s hsmem
        have hdiff : s' - s ≤ δ / 2 := by
          rcases le_total a sb with h | h
          · rw [hsdef, min_eq_left h]
            linarith [min_le_left (a + δ / 2) sb]
          · rw [hsdef, min_eq_right h]
            linarith [min_le_right (a + δ / 2) sb]
        have hs'1 : s' ≤ 1 := (min_le_right _ _).trans hsb1.le
        have hs0 : 0 ≤ s := hs₀.le.trans hsmem.1
        have hcov : γ '' Icc s s' ⊆ S ∩ Ωf r := by
          rintro _ ⟨r', hr', rfl⟩
          have hr'01 : r' ∈ Icc (0 : ℝ) 1 := ⟨hs0.trans hr'.1, hr'.2.trans hs'1⟩
          refine ⟨hγS r' hr'01, ?_⟩
          have hr'U : r' ∈ U r := hr (by
            rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hr'.1])]
            linarith [hr'.2])
          have h : r' ∈ U r ∩ Icc 0 1 := ⟨hr'U, hr'01⟩
          rw [← hUeq] at h
          exact h.1
        obtain ⟨Φ', N', Ω', τ', hN', hΩ', hΦ', hττ', hcore', hcoreimg', htip', hZ', hD', hW',
          hBd', -⟩ := exists_arcStraightening_step hγc hγi hγD hN hΩ hΦ hτ hs0 hcore hcoreimg
            htip hZ hD hW hBd (hVf r) (hΩf r) (hψf r) (hZf r) (hDf r) (hWf r) (hBdf r) hlt hs'1
            hcov
        exact ⟨Φ', N', Ω', τ', hN', hΩ', hΦ', hτ.trans hττ', hcore', hcoreimg', htip', hZ',
          hD', hW', hBd'⟩
      · rw [← heq]
        exact ⟨Φ, N, Ω, τ, hN, hΩ, hΦ, hτ, hcore, hcoreimg, htip, hZ, hD, hW, hBd⟩
  obtain ⟨n, hn⟩ := exists_nat_ge ((sb - s₀) / (δ / 2))
  obtain ⟨Φ, N, Ω, τ, hN, hΩ, hΦ, hτ, hcore, hcoreimg, htip, hZ, hD, hW, hBd⟩ := hchain n
  have hmin : min (s₀ + n * (δ / 2)) sb = sb := by
    apply min_eq_right
    rw [div_le_iff₀ (by positivity)] at hn
    linarith
  rw [hmin] at hcoreimg htip
  exact exists_arcStraightening_final hγc hγi hγD hγ1 hN hΩ hΦ hτ (hs₀.le.trans hs₀sb) hsb1
    hcore hcoreimg htip hZ hD hW hBd hV₁ hΩ₁ hψ₁ hψ₁Z hψ₁D hψ₁W hψ₁Bd hcov₁

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ArcStraightening.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BoundaryBranchTubeCharts.lean ======
section


open Set Topology Metric Filter

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem isPLHomeomorphOn_linearEquiv_image {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (T : F ≃ₗ[ℝ] G) {V : Set F} (hV : IsOpen V) :
    IsOpen ((fun x => T x) '' V) ∧ IsPLHomeomorphOn (fun x => T x) V ((fun x => T x) '' V) := by
  have hopen : IsOpen ((fun x => T x) '' V) := by
    have h := T.toContinuousLinearEquiv.toHomeomorph.isOpenMap V hV
    simpa using h
  refine ⟨hopen, T.injective.injOn.bijOn_image,
    (isPiecewiseAffineOn_of_affine T.toLinearMap.toAffineMap hV).congr fun _ _ => rfl, ?_⟩
  refine (isPiecewiseAffineOn_of_affine T.symm.toLinearMap.toAffineMap hopen).congr
    fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := hy
  change Function.invFunOn (fun x => T x) V (T x) = T.symm (T x)
  rw [T.injective.injOn.leftInvOn_invFunOn hx, LinearEquiv.symm_apply_apply]

open Classical in
theorem isPiecewiseAffineOn_val_symm_of_mem_maximalAtlas (L : Geometry.SimplicialComplex ℝ E)
    [Finite L.faces] (hL : IsCombinatorialManifold 3 L) :
    letI := combinatorialChartedSpace L hL
    ∀ {e : OpenPartialHomeomorph L.space (EuclideanSpace ℝ (Fin 3))},
      e ∈ (plGroupoid 3).maximalAtlas L.space →
        IsPiecewiseAffineOn (fun x => (e.symm x : E)) e.target := by
  let _ := combinatorialChartedSpace L hL
  intro e he
  refine isPiecewiseAffineOn_of_locally fun x hx => ?_
  set ev := chartAt (EuclideanSpace ℝ (Fin 3)) (e.symm x) with hev
  have hT : e.symm.trans ev ∈ plGroupoid 3 :=
    StructureGroupoid.compatible_of_mem_maximalAtlas_left he
  have hxT : x ∈ (e.symm.trans ev).source := by
    rw [OpenPartialHomeomorph.trans_source, e.symm_source]
    exact ⟨hx, mem_chart_source (EuclideanSpace ℝ (Fin 3)) (e.symm x)⟩
  refine ⟨(e.symm.trans ev).source, (e.symm.trans ev).open_source, hxT, ?_⟩
  obtain ⟨p, hp, hevp⟩ := mem_combinatorialChartedSpace_atlas L hL (chart_mem_atlas _ (e.symm x))
  have hsymm := isPiecewiseAffineOn_vertexChart_symm L hp (hL.isPLSphere_link hp)
  rw [← hevp] at hsymm
  have hTpa : IsPiecewiseAffineOn (e.symm.trans ev) (e.symm.trans ev).source :=
    (mem_plGroupoid_iff.mp hT).1
  have hcomp := hsymm.comp hTpa
  have hsub : (e.symm.trans ev).source ⊆ (e.symm.trans ev) ⁻¹' ev.target := fun z hz => by
    have h := (e.symm.trans ev).map_source hz
    rw [OpenPartialHomeomorph.trans_target] at h
    exact h.1
  rw [inter_eq_left.mpr hsub] at hcomp
  have hsrc : (e.symm.trans ev).source ⊆ e.target := fun z hz => by
    rw [OpenPartialHomeomorph.trans_source, e.symm_source] at hz
    exact hz.1
  rw [inter_eq_right.mpr hsrc]
  refine hcomp.congr fun z hz => ?_
  have hz' := hz
  rw [OpenPartialHomeomorph.trans_source, e.symm_source] at hz'
  change ((e.symm z : L.space) : E) = ((ev.symm (ev (e.symm z)) : L.space) : E)
  rw [ev.left_inv hz'.2]

open Classical in
theorem exists_isPLHomeomorphOn_val_symm_of_mem_maximalAtlas (L : Geometry.SimplicialComplex ℝ E)
    [Finite L.faces] (hL : IsCombinatorialManifold 3 L) :
    letI := combinatorialChartedSpace L hL
    ∀ {e : OpenPartialHomeomorph L.space (EuclideanSpace ℝ (Fin 3))},
      e ∈ (plGroupoid 3).maximalAtlas L.space →
        ∀ {U₀ : Set (EuclideanSpace ℝ (Fin 3))}, IsOpen U₀ → U₀ ⊆ e.target →
          ∃ Ω : Set E, IsOpen Ω ∧ Subtype.val ⁻¹' Ω = e.symm '' U₀ ∧
            IsPLHomeomorphOn (fun x => (e.symm x : E)) U₀ (L.space ∩ Ω) := by
  let _ := combinatorialChartedSpace L hL
  intro e he U₀ hU₀ hU₀t
  have himgopen : IsOpen (e.symm '' U₀) := e.symm.isOpen_image_of_subset_source hU₀ (by
    rw [e.symm_source]
    exact hU₀t)
  obtain ⟨Ω, hΩ, hΩeq⟩ := isOpen_induced_iff.mp himgopen
  have himg : (fun x => (e.symm x : E)) '' U₀ = L.space ∩ Ω := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(e.symm x).2, ?_⟩
      have : e.symm x ∈ Subtype.val ⁻¹' Ω := by rw [hΩeq]; exact ⟨x, hx, rfl⟩
      exact this
    · rintro ⟨hqL, hqΩ⟩
      have : (⟨q, hqL⟩ : L.space) ∈ Subtype.val ⁻¹' Ω := hqΩ
      rw [hΩeq] at this
      obtain ⟨x, hx, hxq⟩ := this
      exact ⟨x, hx, congrArg Subtype.val hxq⟩
  have hinj : InjOn (fun x => (e.symm x : E)) U₀ := fun x hx z hz hxz =>
    e.symm.injOn (by rw [e.symm_source]; exact hU₀t hx) (by rw [e.symm_source]; exact hU₀t hz)
      (Subtype.ext hxz)
  refine ⟨Ω, hΩ, hΩeq, himg ▸ hinj.bijOn_image,
    (isPiecewiseAffineOn_val_symm_of_mem_maximalAtlas L hL he).mono hU₀ hU₀t, ?_⟩
  have hfwd := isPiecewiseAffineOn_val_of_mem_maximalAtlas L hL he
  have hsub : L.space ∩ Ω ⊆ Subtype.val '' e.source := by
    intro q hq
    rw [← himg] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    exact ⟨e.symm x, e.map_target (hU₀t hx), rfl⟩
  have hseteq : Subtype.val '' e.source ∩ Ω = L.space ∩ Ω := by
    refine Subset.antisymm (fun z hz => ⟨?_, hz.2⟩) fun z hz => ⟨hsub hz, hz.2⟩
    obtain ⟨w, -, hw⟩ := hz.1
    rw [← hw]
    exact w.2
  have hpa : IsPiecewiseAffineOn (fun q => if h : q ∈ L.space then e ⟨q, h⟩ else 0)
      (L.space ∩ Ω) := by
    intro q hq
    have h := (hfwd q (hsub hq)).inter_of_mem_nhds (hΩ.mem_nhds hq.2)
    rwa [hseteq] at h
  refine hpa.congr fun q hq => ?_
  rw [← himg] at hq
  obtain ⟨x, hx, rfl⟩ := hq
  rw [hinj.leftInvOn_invFunOn hx]
  beta_reduce
  rw [dite_eq_left (e.symm x).2, Subtype.coe_eta, e.right_inv (hU₀t hx)]

def crossNormalFormEquiv : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) × ℝ where
  toFun x := ((x.2.1, x.2.2), x.1)
  invFun p := (p.2, p.1.1, p.1.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

open Classical in
theorem exists_straighteningChart_of_notMem_boundary (L : Geometry.SimplicialComplex ℝ E)
    [Finite L.faces] (hL : IsCombinatorialManifold 3 L) :
    letI := combinatorialChartedSpace L hL
    ∀ {D : SingularTwoCell L.space} {BdM B : Set L.space}, NormalSingularCellData D BdM B →
      ∀ {y : L.space}, y ∈ doublePointSet D D.domain → y ∉ BdM →
        ∀ {O : Set L.space}, IsOpen O → y ∈ O →
          ∃ (ψ : (ℝ × ℝ) × ℝ → E) (V : Set ((ℝ × ℝ) × ℝ)) (Ω : Set E),
            IsOpen V ∧ IsOpen Ω ∧ IsPLHomeomorphOn ψ V (L.space ∩ Ω) ∧ (y : E) ∈ Ω ∧
              (∀ p ∈ V, ψ p ∈ Subtype.val '' (D '' D.domain) ↔ p ∈ crossPlanes) ∧
              (∀ p ∈ V, ψ p ∈ Subtype.val '' doublePointSet D D.domain ↔ p.1 = 0) ∧
              ∀ p ∈ V, ψ p ∈ Subtype.val '' O := by
  let _ := combinatorialChartedSpace L hL
  have _ : HasGroupoid L.space (plGroupoid 3) := combinatorialChartedSpace_hasGroupoid L hL
  intro D BdM B hD y hy hyBd O hO hyO
  obtain ⟨e, he, hye, hcross⟩ := hD.hasPLTwoSidedDoubleCrossingAt_of_notMem_boundary hy hyBd
  have hemax : e ∈ (plGroupoid 3).maximalAtlas L.space :=
    StructureGroupoid.subset_maximalAtlas _ he
  obtain ⟨a, b, A, B', haA, hbB, hfa, hfb, hAP, hBP, hdisj, hAn, hBn, hfA, hfB, htwo,
    hfiber⟩ := hcross
  obtain ⟨U, V₁, h, Lq, hU, hV₁, heyU, hh, hh0, hnear⟩ := htwo.exists_linearEquiv_normalForm
  have hOnhds : e.symm ⁻¹' O ∈ 𝓝 (e y) :=
    (e.continuousAt_symm (e.map_source hye)).preimage_mem_nhds
      (by rw [e.left_inv hye]; exact hO.mem_nhds hyO)
  have hev : ∀ᶠ z in 𝓝 (e y),
      ((z ∈ (e ∘ D) '' A ↔ (Lq (h z)).2.2 = 0) ∧ (z ∈ (e ∘ D) '' B' ↔ (Lq (h z)).2.1 = 0)) ∧
        (D.domain ∩ D ⁻¹' e.source) ∩ (e ∘ D) ⁻¹' {z} ⊆ A ∪ B' ∧ z ∈ U ∧ z ∈ e.target ∧
          e.symm z ∈ O := by
    filter_upwards [hnear, hfiber, hU.mem_nhds heyU, e.open_target.mem_nhds (e.map_source hye),
      hOnhds] with z h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨U₀, hU₀sub, hU₀o, heyU₀⟩ := _root_.mem_nhds_iff.mp hev
  have hU₀U : U₀ ⊆ U := fun z hz => (hU₀sub hz).2.2.1
  have hU₀t : U₀ ⊆ e.target := fun z hz => (hU₀sub hz).2.2.2.1
  have hhU₀o : IsOpen (h '' U₀) := hh.isOpen_image_of_isOpen hV₁ hU₀o hU₀U
  have hhU₀ : IsPLHomeomorphOn h U₀ (h '' U₀) := hh.restrict_isOpen hU₀o hU₀U hhU₀o
  obtain ⟨hLo, hLq⟩ := isPLHomeomorphOn_linearEquiv_image Lq hhU₀o
  obtain ⟨hσo, hσ⟩ := isPLHomeomorphOn_linearEquiv_image crossNormalFormEquiv hLo
  set V := (fun x => crossNormalFormEquiv x) '' ((fun x => Lq x) '' (h '' U₀)) with hVdef
  set k : EuclideanSpace ℝ (Fin 3) → (ℝ × ℝ) × ℝ := fun z => crossNormalFormEquiv (Lq (h z))
    with hkdef
  have hk : IsPLHomeomorphOn k U₀ V := (hhU₀.trans hLq).trans hσ
  obtain ⟨Ω, hΩ, hΩeq, hvalPL⟩ :=
    exists_isPLHomeomorphOn_val_symm_of_mem_maximalAtlas (E := E) L hL hemax hU₀o hU₀t
  set ψ : (ℝ × ℝ) × ℝ → E :=
    (fun x => ((e.symm x : L.space) : E)) ∘ Function.invFunOn k U₀ with hψdef
  have hψ : IsPLHomeomorphOn ψ V (L.space ∩ Ω) := hk.symm.trans hvalPL
  have hyΩ : (y : E) ∈ Ω := by
    have h1 : y ∈ Subtype.val ⁻¹' Ω := by
      rw [hΩeq]
      exact ⟨e y, heyU₀, e.left_inv hye⟩
    exact h1
  have hZz : ∀ z ∈ U₀, e.symm z ∈ D '' D.domain ↔ z ∈ (e ∘ D) '' A ∨ z ∈ (e ∘ D) '' B' := by
    intro z hz
    have hzt := hU₀t hz
    constructor
    · rintro ⟨x, hx, hxz⟩
      have hxP : x ∈ D.domain ∩ D ⁻¹' e.source := ⟨hx, by
        change D x ∈ e.source
        rw [hxz]
        exact e.map_target hzt⟩
      have hfx : (e ∘ D) x = z := by
        change e (D x) = z
        rw [hxz, e.right_inv hzt]
      rcases (hU₀sub hz).2.1 ⟨hxP, hfx⟩ with hxA | hxB
      · exact Or.inl ⟨x, hxA, hfx⟩
      · exact Or.inr ⟨x, hxB, hfx⟩
    · rintro (⟨x, hx, hxz⟩ | ⟨x, hx, hxz⟩)
      · have hxP := hAP hx
        refine ⟨x, hxP.1, ?_⟩
        rw [← hxz]
        exact (e.left_inv hxP.2).symm
      · have hxP := hBP hx
        refine ⟨x, hxP.1, ?_⟩
        rw [← hxz]
        exact (e.left_inv hxP.2).symm
  have hDz : ∀ z ∈ U₀, e.symm z ∈ doublePointSet D D.domain ↔
      z ∈ (e ∘ D) '' A ∧ z ∈ (e ∘ D) '' B' := by
    intro z hz
    have hzt := hU₀t hz
    rw [← mem_inter_iff, ← mem_doublePointSet_iff_mem_image_inter_of_injOn (e ∘ D) hAP hBP hdisj
      hfA.bijOn.injOn hfB.bijOn.injOn (hU₀sub hz).2.1,
      doublePointSet_comp_openPartialHomeomorph D D.domain e]
    constructor
    · intro h1
      exact ⟨e.symm z, ⟨h1, e.map_target hzt⟩, e.right_inv hzt⟩
    · rintro ⟨w, ⟨hw, hwe⟩, hwz⟩
      rw [← hwz, e.left_inv hwe]
      exact hw
  have hpt : ∀ p ∈ V, Function.invFunOn k U₀ p ∈ U₀ ∧ k (Function.invFunOn k U₀ p) = p :=
    fun p hp => ⟨hk.bijOn.surjOn.mapsTo_invFunOn hp, hk.bijOn.invOn_invFunOn.2 hp⟩
  refine ⟨ψ, V, Ω, hσo, hΩ, hψ, hyΩ, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨hz, hkz⟩ := hpt p hp
    set z := Function.invFunOn k U₀ p
    have hsh := (hU₀sub hz).1
    change ((e.symm z : L.space) : E) ∈ Subtype.val '' (D '' D.domain) ↔ p ∈ crossPlanes
    rw [Subtype.val_injective.mem_set_image, hZz z hz, hsh.1, hsh.2, ← hkz]
    change _ ↔ (Lq (h z)).2.1 = 0 ∨ (Lq (h z)).2.2 = 0
    exact or_comm
  · obtain ⟨hz, hkz⟩ := hpt p hp
    set z := Function.invFunOn k U₀ p
    have hsh := (hU₀sub hz).1
    change ((e.symm z : L.space) : E) ∈ Subtype.val '' doublePointSet D D.domain ↔ p.1 = 0
    rw [Subtype.val_injective.mem_set_image, hDz z hz, hsh.1, hsh.2, ← hkz]
    change _ ↔ ((Lq (h z)).2.1, (Lq (h z)).2.2) = ((0 : ℝ), (0 : ℝ))
    rw [Prod.mk.injEq]
    exact and_comm
  · obtain ⟨hz, -⟩ := hpt p hp
    exact ⟨_, (hU₀sub hz).2.2.2.2, rfl⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/BoundaryBranchTubeCharts.lean ======
