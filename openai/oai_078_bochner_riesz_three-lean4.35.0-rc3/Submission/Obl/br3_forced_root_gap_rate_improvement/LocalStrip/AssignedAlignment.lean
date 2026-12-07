import Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip.BiasedSource
import Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip.SourceGeometry
import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceAlignment.AlignmentGeometry
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.AssignedGeometry
import Submission.Obl.br3_forced_root_gap_rate_improvement.NormalComponent

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip

open scoped BigOperators Classical
open Submission.Lib.BR3PacketFinite.Information

set_option maxHeartbeats 600000

/-- Alignment of the prechosen assigned frames on an actual biased
candidate law. Both source entropy lower bounds are derived from the
native score comparison and geometry; neither is an input assumption. -/
theorem exists_assigned_candidate_alignment_precision (B : ClassBounds) (hB : B.Valid)
    {C Cp h η : ℝ} (hC : 0 < C) (hCp : 0 ≤ Cp) (hh : 0 < h) (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : PacketSystem, S.InClass B → S.ε < min ε₀ 1 →
      ∀ γ g e jb la δ ξ : ℝ,
      γ < 1 → 0 ≤ jb → jb ≤ e → jb ≤ S.HP / 2 →
      0 ≤ e - 2 * h - η → e - 2 * h - η ≤ S.HP / 2 →
      e ≤ la → la ≤ e + h + η → S.t = 2 * h → S.ρt ≤ S.ε ^ e →
      (∀ (U : E2 →ₗᵢ[ℝ] E2) (z w : E2) (b a : ℝ),
        0 ≤ b → b ≤ a → a ≤ S.HP / 2 →
        ((PacketSystem.activeRootCap S U z w b a).card : ℝ) ≤
          (1 / S.ε) ^ (g - apWeight γ b a)) →
      ∀ {nm ng : ℕ} (co : Fin S.n → ℂ)
        (M : FiniteCut.GreedyCoefficientClasses S.V S.X co Finset.univ S.ε S.ℓ γ
          (S.HP / 2) ξ nm ng) (G : M.AssignedGeometry) (tag : Fin nm × Fin ng),
      g = (tag.2.val : ℝ) * ξ + 2 * ξ →
      ∀ (shift : Fin 16) (off : Fin 4 → ℝ) (ret : Finset (Fin S.n)) (Rc : ℝ)
        (normals : (Fin 4 → ℤ) → ℂ),
      (∀ q, ‖normals q‖ = 1) → ret ⊆ M.whole tag →
      (∀ i ∈ ret, S.co i ≠ 0) →
      (∀ i ∈ ret, (G.aperture (G.assignment i)).b = jb ∧
        (G.aperture (G.assignment i)).a = la) →
      (∀ i ∈ ret, S.ε ^ h ≤
        |(G.normal i / normals (atomCell S (C * S.ρt) shift off i)).im|) →
      ∀ {k : ℕ} (D : Fin k → Aperture) {Ω : Type} [Fintype Ω]
        [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (p : ExtendedLaw S D Ω)
        (hne : ∀ ω, 0 < p.probability ω →
          (candidates S (C * S.ρt) shift off Rc ret
            (query S (C * S.ρt) shift off (p.site ω))).Nonempty),
      (∀ ω, 0 < p.probability ω → e ≤ (D (p.label ω)).a) →
      (∀ ω, 0 < p.probability ω →
        apWeight γ (D (p.label ω)).b (D (p.label ω)).a ≤ (1 - γ) * e + 2 * η) →
      (∀ ω, 0 < p.probability ω →
        |(apertureFrame (D (p.label ω)) /
          normals (query S (C * S.ρt) shift off (p.site ω)).1).im| ≤ Cp * S.ε ^ (4 * h)) →
      ∀ (mass : Fin S.m → ℝ), (∀ O, 0 ≤ mass O) →
      ∀ Cm Ca m : ℝ, 0 < Cm → 0 < Ca → 0 < m →
      (∀ ω, 0 < p.probability ω → S.mass (p.site ω) ≤ Cm * mass (p.site ω)) →
      (∀ q, (∑ O ∈ Finset.univ.filter (fun O => query S (C * S.ρt) shift off O = q), mass O) ≤
        Ca * ((candidates S (C * S.ρt) shift off Rc ret q).card : ℝ) * m) →
      ∀ n : ℕ, (Rc + S.ρ0) / S.ρ0 + 1 ≤ n →
      Real.log 2 + 3 * Real.log (2 * n + 1 : ℕ) +
        (3 / 2 : ℝ) * (Real.log Cm + Real.log Ca) ≤ η * S.ℓ →
      Real.log (ret.card : ℝ) + (3 / 2 : ℝ) * Real.log m + (g / 2 - δ) * S.ℓ ≤ p.score γ →
      2 * γ * (e - jb) ≤ Real.log (((M.whole tag).card : ℝ) / ret.card) / S.ℓ +
        3 * δ + 10 * h + 11 * η + 3 * ξ + (1 - γ) * (h + η) := by
  have hR : 0 ≤ B.R := zero_le_one.trans hB.2.2.2.2.1
  obtain ⟨εE, hεE, Hentropy⟩ := exists_biased_source_entropy_precision B hB hC hη
  obtain ⟨εA, hεA, Halign⟩ := PacketSystem.exists_alignment_geometry_precision
    (R := B.R) (Cstrip := 4 * C + 2) (Cpredict := Cp) hR (by positivity) hCp hh hη
  refine ⟨min εE εA, lt_min hεE hεA, ?_⟩
  intro S hS hsmall γ g e jb la δ ξ hγ hj hje hjHP he heHP hela hla ht hscale hcounts
    nm ng co M G tag hg shift off ret Rc normals hnormals hsub hsource hdepth hfar
    k D Ω _ _ _ p hne ha hweight hclose mass hm Cm Ca m hCm hCa hmpos hdom hagg n hn hcost hlower
  have hεE' : S.ε < min εE 1 := lt_min
    ((hsmall.trans_le (min_le_left _ _)).trans_le (min_le_left _ _))
    (hsmall.trans_le (min_le_right _ _))
  have hεA' : S.ε < min εA 1 := lt_min
    ((hsmall.trans_le (min_le_left _ _)).trans_le (min_le_right _ _))
    (hsmall.trans_le (min_le_right _ _))
  have he0 : 0 ≤ e := by linarith only [he, hh, hη]
  let query' := fun ω => query S (C * S.ρt) shift off (p.site ω)
  let cand := candidates S (C * S.ρt) shift off Rc ret
  let pc := p.candidateExtension query' cand hne
  have hsupport (z : Ω × Fin S.n) (hz : 0 < pc.probability z) :
      0 < p.probability z.1 ∧ z.2 ∈ ret ∧
        z.2 ∈ cand (query' z.1) := by
    obtain ⟨hp, hi⟩ := p.candidateExtension_support query' cand hne hz
    exact ⟨hp, (Finset.mem_filter.mp hi).1, hi⟩
  obtain ⟨ω₀, _, hω₀⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun ω _ => p.nonneg ω)).mp (show (0 : ℝ) < ∑ ω, p.probability ω by rw [p.total]; norm_num)
  have heHP0 : e ≤ S.HP / 2 := by
    have hd := (p.support ω₀ hω₀).1.2.2
    have htime0 : 0 ≤ S.t := by rw [ht]; positivity
    linarith only [ha ω₀ hω₀, hd, htime0]
  have hent := Hentropy S hS hεE' γ g e h δ he0 hh.le ht hscale
    (fun U z w => hcounts U z w 0 e (by norm_num) he0 heHP0)
    shift off ret Rc hsource (finiteMenu (query S (C * S.ρt) shift off))
    (finiteMenu (fun O : Fin S.m => S.box (S.c O))) D p hne ha hweight mass hm
    Cm Ca m hCm hCa hmpos hdom hagg n hn hcost hlower
  have hfloor (i : Fin S.n) (hi : i ∈ ret) :
      (g - ((1 + γ) * jb + (1 - γ) * la) - 3 * ξ) * S.ℓ ≤
        Real.log (((M.whole tag).filter (fun i' => G.assignment i' = G.assignment i)).card : ℝ) := by
    have hprof := G.fiber_profile tag i (hsub hi)
    rw [(hdepth i hi).1, (hdepth i hi).2] at hprof
    have hℓ := PacketSystem.logPrecision_pos hS
    have hp := (lt_div_iff₀ hℓ).mp hprof
    rw [hg]
    dsimp only [apWeight] at hp
    nlinarith only [hp]
  have hroot (i : Fin S.n) : ‖S.V i‖ ≤ B.R ∧ ‖S.X i‖ ≤ B.R := by
    have hi := hS.2.2.2.2.2.2.2.2.2.2.1 i
    exact ⟨hi.1, hi.2.1⟩
  have hstrips (z : Ω × Fin S.n) (hz : 0 < pc.probability z) :
      |((planeComplex (S.V z.2) - planeComplex (D (p.label z.1)).z) *
          apertureFrame (D (p.label z.1))).im| ≤ (4 * C + 2) * S.ε ^ e ∧
      |((planeComplex (S.V z.2) - planeComplex (G.aperture (G.assignment z.2)).z) *
          apertureFrame (G.aperture (G.assignment z.2))).im| ≤ (4 * C + 2) * S.ε ^ e ∧
      |((planeComplex (S.X z.2) - planeComplex ((D (p.label z.1)).w +
          ((1 : ℝ) / 2 - S.boxCenter (D (p.label z.1)).k) • (D (p.label z.1)).z)) *
          apertureFrame (D (p.label z.1))).im| ≤ (4 * C + 2) * S.ε ^ e ∧
      |((planeComplex (S.X z.2) - planeComplex (G.aperture (G.assignment z.2)).w) *
          apertureFrame (G.aperture (G.assignment z.2))).im| ≤ (4 * C + 2) * S.ε ^ e := by
    obtain ⟨hp, hi, hc⟩ := hsupport z hz
    have hd := candidate_root_normal_strips hS (by rw [ht]; positivity) hC shift off
      (p.support z.1 hp).2.1 (ha z.1 hp) hscale hc
    have hg' := G.geometry z.2
    have hl : S.ε ^ (G.aperture (G.assignment z.2)).a ≤ (4 * C + 2) * S.ε ^ e := by
      rw [(hdepth z.2 hi).2]
      have hl := Real.rpow_le_rpow_of_exponent_ge hS.1 hS.2.1.le hela
      nlinarith only [hl, Real.rpow_pos_of_pos hS.1 e, hC]
    simp only [apertureFrame_normal_component]
    exact ⟨hd.1, hg'.1.2.trans hl, hd.2, hg'.2.2.trans hl⟩
  have hfinal := Halign S hS.1 hεA' γ g e jb la δ (2 * h + 3 * η)
    (4 * h + 4 * η) (3 * ξ) hγ hj hje hjHP he heHP hla hcounts
    pc.probability Prod.snd (fun z => p.label z.1) G.assignment (M.whole tag) ret G.aperture
    (fun a => apertureFrame (D a)) (fun a => planeComplex (D a).z)
    (fun a => planeComplex ((D a).w + ((1 : ℝ) / 2 - S.boxCenter (D a).k) • (D a).z))
    (fun a => apertureFrame (G.aperture a)) (fun a => planeComplex (G.aperture a).z)
    (fun a => planeComplex (G.aperture a).w)
    (fun z => normals (atomCell S (C * S.ρt) shift off z.2))
    pc.nonneg pc.total hsub (fun z hz => ⟨(hsupport z hz).2.1, hsource z.2 (hsupport z hz).2.1⟩)
    hfloor (by simpa only [add_assoc] using hent.1) hent.2 (fun a => apertureFrame_norm _) (fun a => apertureFrame_norm _)
    (fun z _ => hnormals _) (fun z _ => hroot z.2)
    (fun z hz => ⟨(hdepth z.2 (hsupport z hz).2.1).1.ge,
      (G.shape (G.assignment z.2)).2.1⟩)
    (fun z _ => G.geometry z.2) hstrips (fun z hz => hfar z.2 (hsupport z hz).2.1)
    (fun z hz => by
      obtain ⟨hp, _, hc⟩ := hsupport z hz
      have hcell := (Finset.mem_filter.mp hc).2.1
      rw [hcell]
      exact hclose z.1 hp)
  linarith only [hfinal]

end Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip
