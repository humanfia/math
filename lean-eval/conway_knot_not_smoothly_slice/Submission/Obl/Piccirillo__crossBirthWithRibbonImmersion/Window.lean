import Submission.Obl.Piccirillo__crossBirthWithRibbonImmersion.CapGerm
import Submission.Lib.MarkedSuperlevels

namespace Submission.Obl.Piccirillo__crossBirthWithRibbonImmersion

open Function Set Filter Metric LeanEval.KnotTheory
open Lib.RibbonSurface Lib.MarkedSuperlevels
open scoped ContDiff Topology

/-- Across a single birth the exterior is transported by a marked superlevel
match. The remaining compact component lies in a ball missing the exterior marking. -/
structure BirthWindow (D : Set Plane) (F : Plane → R3 × ℝ) (p : Plane) (r : ℝ) where
  exterior : Set Plane
  cap : Set Plane
  radius : ℝ
  radius_pos : 0 < radius
  compact_exterior : IsCompact exterior
  compact_cap : IsCompact cap
  exterior_sub : exterior ⊆ D
  upper : {x ∈ D | (F p).2 + r ≤ (F x).2} = {x ∈ exterior | (F p).2 + r ≤ (F x).2}
  lower : {x ∈ D | (F p).2 - r ≤ (F x).2} = {x ∈ exterior | (F p).2 - r ≤ (F x).2} ∪ cap
  separate : Disjoint exterior cap
  transport : SuperlevelMatch exterior F ((F p).2 + r) ((F p).2 - r)
  inj_cap : InjOn (Prod.fst ∘ F) cap
  imm_cap : ∀ x ∈ cap, Injective (fderiv ℝ (Prod.fst ∘ F) x)
  small_cap : MapsTo (Prod.fst ∘ F) cap (closedBall (F p).1 (radius/2))
  clear_level : ∀ x ∈ exterior, (F x).2 = (F p).2 - r → (F x).1 ∉ ball (F p).1 radius

theorem exists_birth_window {D : Set Plane} (compact : IsCompact D) {F : Plane → R3 × ℝ}
    (sF : ContDiff ℝ ∞ F) (jF : InjOn F D) (imF : ∀ x ∈ D, Injective (fderiv ℝ F x))
    (side : ∀ x ∈ D, 0 < (F x).2 → D ∈ 𝓝 x)
    {p : Plane} (hp : p ∈ D) (pos : 0 < (F p).2)
    (unique : ∀ x ∈ D, (F x).2 = (F p).2 → fderiv ℝ (Prod.snd ∘ F) x = 0 → x = p)
    {ρ : ℝ} (hρ : 0 < ρ) (inj : InjOn (Prod.fst ∘ F) (closedBall p ρ))
    (cap_reg : ∀ x ∈ closedBall p ρ, Injective (fderiv ℝ (Prod.fst ∘ F) x) ∧
      (x ≠ p → (F x).2 < (F p).2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r ∈ Ioo (0 : ℝ) ε, Nonempty (BirthWindow D F p r) := by
  let h := Prod.snd ∘ F
  let X := Prod.fst ∘ F
  let c := h p
  let E := D \ ball p ρ
  have cE : IsCompact E := compact.diff isOpen_ball
  have sub : E ⊆ D := sdiff_subset
  have ep : p ∉ E := fun he => he.2 (mem_ball_self hρ)
  have missed : F p ∉ F '' E := by
    rintro ⟨x,hx,eq⟩
    exact ep (jF (sub hx) hp eq ▸ hx)
  obtain ⟨R,hR,away⟩ := Metric.mem_nhds_iff.mp
    ((cE.image sF.continuous).isClosed.isOpen_compl.mem_nhds missed)
  let crit := E ∩ (fderiv ℝ h) ⁻¹' {0}
  have cc : IsCompact crit := cE.inter_right (isClosed_singleton.preimage
    (sF.snd.continuous_fderiv (by decide)))
  have noc : c ∉ h '' crit := by
    rintro ⟨x,hx,e⟩
    exact ep (unique _ (sub hx.1) e hx.2 ▸ hx.1)
  obtain ⟨δ,hδ,reg⟩ := nhds_basis_closedBall.mem_iff.mp
    ((cc.image sF.snd.continuous).isClosed.isOpen_compl.mem_nhds noc)
  have small : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ closedBall p ρ, c-t ≤ h x →
      x ∈ ball p ρ ∧ X x ∈ ball (X p) (R/2) := by
    apply (isCompact_closedBall p ρ).eventually_forall_of_forall_eventually
    intro x hx
    by_cases e : x = p
    · subst x
      have inP := continuous_snd.continuousAt (x := ((0:ℝ),p)) (ball_mem_nhds p hρ)
      have inX := (sF.fst.continuous.comp continuous_snd).continuousAt (x := ((0:ℝ),p))
        (ball_mem_nhds (X p) (half_pos hR))
      filter_upwards [inP,inX] with z hz hxz using fun _ => ⟨hz,hxz⟩
    · have strict := (cap_reg x hx).2 e
      have n : ∀ᶠ z : ℝ × Plane in 𝓝 (0,x), h z.2 < c-z.1 :=
        (isOpen_lt (sF.snd.continuous.comp continuous_snd)
          (continuous_const.sub continuous_fst)).mem_nhds (by
            change h x < c - 0
            rwa [sub_zero])
      filter_upwards [n] with z hz using fun ge => (hz.not_ge ge).elim
  obtain ⟨η,hη,shrink⟩ := Metric.mem_nhds_iff.mp small
  obtain ⟨r,hr,bound⟩ := exists_between (lt_min (lt_min hε pos) (lt_min hδ (lt_min hR hη)))
  have eps := (lt_min_iff.mp (lt_min_iff.mp bound).1).1
  have rc : r < c := (lt_min_iff.mp (lt_min_iff.mp bound).1).2
  have rd := (lt_min_iff.mp (lt_min_iff.mp bound).2).1
  have rR := (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp bound).2).2).1
  have rη := (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp bound).2).2).2
  have hsm := shrink (show r ∈ ball (0:ℝ) η by simpa [Real.dist_eq, abs_of_pos hr] using rη)
  have transport : SuperlevelMatch E F (c+r) (c-r) := by
    apply match_regular_superlevels (a := c-r) (b := c+r) cE sF (jF.mono sub) (fun x hx => imF x (sub hx))
    · rintro x ⟨hx,hJ⟩ critical
      have hball : h x ∈ closedBall c δ := by
        rw [mem_closedBall,Real.dist_eq,abs_le]
        exact ⟨by linarith [hJ.1],by linarith [hJ.2]⟩
      exact reg hball ⟨x,⟨hx,critical⟩,rfl⟩
    · intro x hx
      by_cases low : h x < c-r
      · filter_upwards [(isOpen_lt sF.snd.continuous continuous_const).mem_nhds low]
          with y hy using fun ge => (hy.not_ge ge).elim
      · have high := le_of_not_gt low
        have outside : x ∉ closedBall p ρ := fun hx' => hx.2 (hsm x hx' high).1
        filter_upwards [side x (sub hx) (lt_of_lt_of_le (sub_pos.mpr rc) high),
          isClosed_closedBall.isOpen_compl.mem_nhds outside] with y hy he using
            fun _ => ⟨hy,fun hit => he (ball_subset_closedBall hit)⟩
    · exact right_mem_Icc.mpr (by linarith)
    · exact left_mem_Icc.mpr (by linarith)
  let B := {x ∈ D ∩ closedBall p ρ | c-r ≤ h x}
  have cB : IsCompact B := (compact.inter_right isClosed_closedBall).inter_right
    (isClosed_le continuous_const sF.snd.continuous)
  refine ⟨r,⟨hr,eps⟩,⟨⟨E,B,R,hR,cE,cB,sub,?_,?_,?_,transport,inj.mono (fun _ hx => hx.1.2),
    fun x hx => (cap_reg x hx.1.2).1,fun x hx => ball_subset_closedBall (hsm x hx.1.2 hx.2).2,?_⟩⟩⟩
  · ext x
    constructor
    · intro ⟨hd,high⟩
      refine ⟨⟨hd,fun mem => ?_⟩,high⟩
      rcases eq_or_ne x p with rfl | ne
      · linarith
      · linarith [(cap_reg x (ball_subset_closedBall mem)).2 ne]
    · exact fun hx => ⟨sub hx.1,hx.2⟩
  · ext x
    constructor
    · rintro ⟨hd,hx⟩
      by_cases hb : x ∈ ball p ρ
      · exact Or.inr ⟨⟨hd,ball_subset_closedBall hb⟩,hx⟩
      · exact Or.inl ⟨⟨hd,hb⟩,hx⟩
    · rintro (he | hb)
      · exact ⟨sub he.1,he.2⟩
      · exact ⟨hb.1.1,hb.2⟩
  · exact Set.disjoint_left.mpr fun x he hb => he.2 (hsm x hb.1.2 hb.2).1
  · intro x hx eq inside
    apply away (a := F x) _ (mem_image_of_mem F hx)
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    refine ⟨inside,?_⟩
    rw [Real.dist_eq,eq]
    simpa [sub_sub_cancel_left,abs_of_pos hr] using rR

end Submission.Obl.Piccirillo__crossBirthWithRibbonImmersion
