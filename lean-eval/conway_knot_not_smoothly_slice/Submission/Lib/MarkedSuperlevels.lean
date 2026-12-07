import Submission.Lib.RibbonLevelTransport
import Submission.Lib.MarkedSuperlevels.Extension

/-! Simultaneous ambient diffeomorphisms of compact marked movie superlevels. -/

-- Adapted from: here:o072

namespace Submission.Lib.MarkedSuperlevels

open Function Set Filter Topology Metric LeanEval.KnotTheory
open Lib.RibbonSurface Lib.RibbonLevelTransport
open scoped Topology ContDiff Manifold

/-- Extend a short height shift to a compactly supported variation of the entire
plane. The exact height equation holds on a neighborhood of the marked set. -/
theorem compact_height_shift {h : Plane → ℝ} (hs : ContDiff ℝ ∞ h)
    {K : Set Plane} (hk : IsCompact K) (reg : ∀ x ∈ K, fderiv ℝ h x ≠ 0) :
    ∃ P : ℝ × Plane → Plane, ContDiff ℝ ∞ P ∧ (∀ x, P (0,x) = x) ∧
      (∃ L : Set Plane, IsCompact L ∧ ∀ t x, x ∉ L → P (t,x) = x) ∧
      ∀ x ∈ K, ∀ᶠ z in 𝓝 ((0 : ℝ),x), h (P z) = h z.2 + z.1 := by
  have oreg : IsOpen {x : Plane | fderiv ℝ h x ≠ 0} :=
    isOpen_ne_fun (hs.continuous_fderiv (by decide)) continuous_const
  obtain ⟨A,ca,kA,ar⟩ := exists_compact_between hk oreg reg
  obtain ⟨T,ident,trans,sT,_⟩ := regular_level_transport hs ca (fun x hx => ar hx)
  let v (z : ℝ × Plane) := (T z).2 - z.2
  have chart : ({0} : Set ℝ) ×ˢ A ⊆ T.source := by
    rintro ⟨r,x⟩ ⟨rfl,hx⟩
    exact (ident x hx).1
  obtain ⟨w,sw,cw,_,agree⟩ := compact_germ_extension (f := v) (isCompact_singleton.prod ca)
    T.open_source chart (fun z hz => ((sT z hz).snd.sub contDiffAt_snd).contDiffWithinAt)
  let P (z : ℝ × Plane) := z.2 + (w z - w (0,z.2))
  have start (x : Plane) : P (0,x) = x := by simp [P]
  have sP : ContDiff ℝ ∞ P := contDiff_snd.add (sw.sub (sw.comp (contDiff_const.prodMk contDiff_snd)))
  have van (x : Plane) (hx : x ∈ A) : w (0,x) = 0 := by
    rw [(agree (0,x) ⟨rfl,hx⟩).eq_of_nhds]
    simp [v,(ident _ hx).2]
  refine ⟨P,sP,start,⟨_,cw.image continuous_snd,?_⟩,?_⟩
  · intro t x outside
    have zero (s : ℝ) : w (s,x) = 0 := notMem_support.mp (fun h => outside ⟨(s,x),subset_closure h,rfl⟩)
    simp [P,zero]
  · intro x hx
    have xa := interior_subset (kA hx)
    filter_upwards [agree (0,x) ⟨rfl,xa⟩,T.open_source.mem_nhds (ident x xa).1,
      continuous_snd.continuousAt (x := ((0:ℝ),x)) (isOpen_interior.mem_nhds (kA hx))]
      with z he hz ha
    have eq : P z = (T z).2 := by simp [P,he,v,van _ (interior_subset ha)]
    exact eq ▸ (trans z hz).2

/-- A change of parameter on a movie induces one ambient diffeomorphism on
each nearby level, with a uniform interval of validity over compact heights. -/
theorem spatial_level_extension {D : Set Plane} (hc : IsCompact D)
    {F : Plane → R3 × ℝ} (sF : ContDiff ℝ ∞ F) (jF : InjOn F D)
    (imF : ∀ x ∈ D, Injective (fderiv ℝ F x)) {P : ℝ × Plane → Plane}
    (sP : ContDiff ℝ ∞ P) (base : ∀ x, P (0,x) = x) {J : Set ℝ} (hJ : IsCompact J) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ c ∈ J, ∃ H : R3 ≃ₘ[ℝ] R3, ∀ x ∈ D, (F x).2 = c →
      H (F x).1 = (F (P (t,x))).1 := by
  obtain ⟨L,sL,recover⟩ := compact_left_inverse sF hc jF imF
  let X := Prod.fst ∘ F
  have cx : IsCompact (X '' D) := hc.image sF.fst.continuous
  obtain ⟨B,cB,sub,_⟩ := exists_compact_between cx isOpen_univ (subset_univ _)
  obtain ⟨β,sβ,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior cx.isClosed sub
  let π (z : (ℝ × ℝ) × R3) := L (z.2,z.1.2)
  let m (z : (ℝ × ℝ) × R3) := z.2 + β z.2 • (X (P (z.1.1,π z)) - X (π z))
  have sπ : ContDiff ℝ ∞ π := sL.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  have sm : ContDiff ℝ ∞ m := contDiff_snd.add ((sβ.comp contDiff_snd).smul
    ((sF.fst.comp (sP.comp ((contDiff_fst.comp contDiff_fst).prodMk sπ))).sub (sF.fst.comp sπ)))
  have out (z : ℝ × ℝ) (y : R3) (hy : y ∉ B) : m (z,y) = y := by
    have hβ : β y = 0 := notMem_support.mp (supp ▸ fun he => hy (interior_subset he))
    simp [m,hβ]
  apply hJ.eventually_forall_of_forall_eventually
  intro c _
  have near := eventually_diffeomorph sm (a₀ := (0,c)) (fun y => by simp [m,base]) cB out
  filter_upwards [near] with z ⟨H,hH⟩
  refine ⟨H,fun x hx h => ?_⟩
  have back : π (z,(F x).1) = x := by
    change L ((F x).1, z.2) = x
    rw [← h]
    exact recover hx
  have hβ : β (F x).1 = 1 := (one _).mp (mem_image_of_mem X hx)
  simp [hH,m,back,hβ,X]

private theorem parameter_matching {D : Set Plane} (hc : IsCompact D) {h : Plane → ℝ}
    (sh : ContDiff ℝ ∞ h) {a b : ℝ} {P : ℝ × Plane → Plane}
    (sP : ContDiff ℝ ∞ P) (base : ∀ x, P (0,x) = x) {S : Set Plane}
    (cS : IsCompact S) (out : ∀ t x, x ∉ S → P (t,x) = x)
    (shift : ∀ x ∈ D ∩ h ⁻¹' Icc a b, ∀ᶠ z in 𝓝 ((0:ℝ),x), h (P z) = h z.2 + z.1)
    (side : ∀ x ∈ D, ∀ᶠ y in 𝓝 x, a ≤ h y → y ∈ D) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ c ∈ Icc a b, c+t ∈ Icc a b → ∀ x,
      ((x ∈ D ∧ c ≤ h x) ↔ (P (t,x) ∈ D ∧ c+t ≤ h (P (t,x)))) ∧
      ((x ∈ D ∧ h x = c) ↔ (P (t,x) ∈ D ∧ h (P (t,x)) = c+t)) := by
  let Good (t : ℝ) (x : Plane) := ∀ c ∈ Icc a b, c+t ∈ Icc a b →
    ((x ∈ D ∧ c ≤ h x) ↔ (P (t,x) ∈ D ∧ c+t ≤ h (P (t,x)))) ∧
    ((x ∈ D ∧ h x = c) ↔ (P (t,x) ∈ D ∧ h (P (t,x)) = c+t))
  have near : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ D ∪ S, Good t x := by
    apply (hc.union cS).eventually_forall_of_forall_eventually
    intro x _
    have tend : Tendsto P (𝓝 (0,x)) (𝓝 x) := by
      simpa only [base x] using sP.continuous.continuousAt (x := (0,x)) |>.tendsto
    have src : Tendsto Prod.snd (𝓝 ((0:ℝ),x)) (𝓝 x) := continuous_snd.continuousAt
    by_cases xd : x ∈ D
    · by_cases hJ : h x ∈ Icc a b
      · filter_upwards [shift x ⟨xd,hJ⟩,src.eventually (side x xd),tend.eventually (side x xd)]
          with z hz hsrc htgt
        intro c cJ ctJ
        have cpos := cJ.1
        have ctpos := ctJ.1
        exact ⟨⟨fun e => ⟨htgt (by linarith [e.2]),by linarith [e.2]⟩,
            fun e => ⟨hsrc (by linarith [e.2]),by linarith [e.2]⟩⟩,
          ⟨fun e => ⟨htgt (by linarith [e.2]),by linarith [e.2]⟩,
            fun e => ⟨hsrc (by linarith [e.2]),by linarith [e.2]⟩⟩⟩
      · by_cases low : h x < a
        · have n := (isOpen_lt sh.continuous continuous_const).mem_nhds low
          filter_upwards [src.eventually n,tend.eventually n] with z h₁ h₂
          intro c cJ ctJ
          have h₃ : h z.2 < c := lt_of_lt_of_le h₁ cJ.1
          have h₄ : h (P z) < c+z.1 := lt_of_lt_of_le h₂ ctJ.1
          simp [h₃.not_ge,h₄.not_ge,h₃.ne,h₄.ne]
        · have high : b < h x := lt_of_not_ge (fun e => hJ ⟨le_of_not_gt low,e⟩)
          have n := (isOpen_lt continuous_const sh.continuous).mem_nhds high
          filter_upwards [src.eventually n,tend.eventually n,src.eventually (side x xd),
            tend.eventually (side x xd)] with z h₁ h₂ sd td
          intro c cJ ctJ
          have h₃ : c < h z.2 := lt_of_le_of_lt cJ.2 h₁
          have h₄ : c+z.1 < h (P z) := lt_of_le_of_lt ctJ.2 h₂
          simp [h₃.le,h₄.le,h₃.ne',h₄.ne',sd (cJ.1.trans h₃.le),
            td (ctJ.1.trans h₄.le)]
    · have n := hc.isClosed.isOpen_compl.mem_nhds xd
      filter_upwards [src.eventually n,tend.eventually n] with z h₁ h₂
      exact fun c _ _ => by simp [(h₁ : z.2 ∉ D),(h₂ : P z ∉ D)]
  filter_upwards [near] with t ht
  intro c cJ ctJ x
  by_cases mem : x ∈ D ∪ S
  · exact ht x mem c cJ ctJ
  · simp [out t x (fun e => mem (Or.inr e)),show x ∉ D from fun e => mem (Or.inl e)]

/-- Ambient diffeomorphisms in the parameter plane and in space that identify
two superlevels while preserving the parametrization on their level curves. -/
def SuperlevelMatch (D : Set Plane) (F : Plane → R3 × ℝ) (c e : ℝ) : Prop :=
  ∃ (p : Plane ≃ₘ[ℝ] Plane) (H : R3 ≃ₘ[ℝ] R3),
    p '' {x ∈ D | c ≤ (F x).2} = {x ∈ D | e ≤ (F x).2} ∧
    p '' {x ∈ D | (F x).2 = c} = {x ∈ D | (F x).2 = e} ∧
    ∀ x ∈ D, (F x).2 = c → H (F x).1 = (F (p x)).1

theorem SuperlevelMatch.refl (D : Set Plane) (F : Plane → R3 × ℝ) (c : ℝ) :
    SuperlevelMatch D F c c :=
  ⟨Diffeomorph.refl ..,Diffeomorph.refl ..,image_id _,image_id _,fun _ _ _ => rfl⟩

theorem SuperlevelMatch.trans {D : Set Plane} {F : Plane → R3 × ℝ} {c e f : ℝ}
    (h : SuperlevelMatch D F c e) (k : SuperlevelMatch D F e f) : SuperlevelMatch D F c f := by
  obtain ⟨p,H,ph,pe,he⟩ := h
  obtain ⟨r,G,rh,re,ge⟩ := k
  refine ⟨p.trans r,H.trans G,(image_comp r p _).trans ?_,(image_comp r p _).trans ?_,?_⟩
  · rw [ph,rh]
  · rw [pe,re]
  · intro x hx eq
    have hy : p x ∈ {x ∈ D | (F x).2 = e} := pe ▸ mem_image_of_mem p ⟨hx,eq⟩
    exact (congrArg G (he x hx eq)).trans (ge _ hy.1 hy.2)

/-- Transport the entire marked superlevel over an interval without critical
points. The plane and spatial diffeomorphisms can subsequently transport an
arbitrary spatial ribbon immersion and its double arcs. -/
theorem match_regular_superlevels {D : Set Plane} (hc : IsCompact D)
    {F : Plane → R3 × ℝ} (sF : ContDiff ℝ ∞ F) (jF : InjOn F D)
    (imF : ∀ x ∈ D, Injective (fderiv ℝ F x)) {a b : ℝ}
    (reg : ∀ x ∈ D ∩ (Prod.snd ∘ F) ⁻¹' Icc a b, fderiv ℝ (Prod.snd ∘ F) x ≠ 0)
    (side : ∀ x ∈ D, ∀ᶠ y in 𝓝 x, a ≤ (F y).2 → y ∈ D)
    {c e : ℝ} (ch : c ∈ Icc a b) (eh : e ∈ Icc a b) : SuperlevelMatch D F c e := by
  let h := Prod.snd ∘ F
  have cK : IsCompact (D ∩ h ⁻¹' Icc a b) := hc.inter_right (isClosed_Icc.preimage sF.snd.continuous)
  obtain ⟨P,sP,p0,⟨S,cS,out⟩,shift⟩ := compact_height_shift (h := h) sF.snd cK reg
  have pm := parameter_matching hc sF.snd sP p0 cS out shift side
  have phe := eventually_diffeomorph sP p0 cS out
  have spat := spatial_level_extension hc sF jF imF sP p0 (isCompact_Icc (a := a) (b := b))
  have step : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ c ∈ Icc a b, c+t ∈ Icc a b → SuperlevelMatch D F c (c+t) := by
    filter_upwards [pm,phe,spat] with t hpm ⟨p,hp⟩ hs
    intro u hu huv
    obtain ⟨H,hh⟩ := hs u hu
    have maps {A B : Set Plane} (mem : ∀ x, x ∈ A ↔ P (t,x) ∈ B) : p '' A = B := by
      ext y
      obtain ⟨x,rfl⟩ := p.surjective y
      have ji : Injective (p : Plane → Plane) := p.injective
      change p x ∈ p '' A ↔ p x ∈ B
      rw [ji.mem_set_image, hp]
      exact mem x
    exact ⟨p,H,maps (fun x => (hpm u hu huv x).1),maps (fun x => (hpm u hu huv x).2),
      fun x hx eq => hp x ▸ hh x hx eq⟩
  obtain ⟨δ,hδ,sd⟩ := Metric.mem_nhds_iff.mp step
  obtain ⟨N,hN⟩ := exists_nat_gt (max 0 (|e-c|/δ))
  have pos : 0 < (N : ℝ) := (le_max_left ..).trans_lt hN
  have bound := (div_lt_iff₀ hδ).mp ((le_max_right ..).trans_lt hN)
  let t := (e-c)/(N : ℝ)
  have sm : t ∈ ball (0:ℝ) δ := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_div,abs_of_pos pos,div_lt_iff₀ pos]
    linarith
  have finish : c + (N : ℝ)*t = e := by dsimp [t]; field_simp; ring
  have mid {n : ℕ} (hn : n ≤ N) : c + (n:ℝ)*t ∈ Icc a b := by
    have nn := Nat.cast_nonneg (α := ℝ) n
    have le : (n:ℝ) ≤ N := by exact_mod_cast hn
    rcases le_total 0 t with ht | ht
    · exact ⟨by linarith [ch.1,mul_nonneg nn ht], by linarith [eh.2,mul_le_mul_of_nonneg_right le ht]⟩
    · exact ⟨by linarith [eh.1,mul_le_mul_of_nonpos_right le ht], by linarith [ch.2,mul_nonpos_of_nonneg_of_nonpos nn ht]⟩
  suffices carry : ∀ n ≤ N, SuperlevelMatch D F c (c+(n:ℝ)*t) by simpa only [finish] using carry N le_rfl
  intro n
  induction n with
  | zero => exact fun _ => by simpa using SuperlevelMatch.refl D F c
  | succ n ih =>
    intro hn
    have prev := Nat.le_of_succ_le hn
    have eq : c + ((n+1 : ℕ) : ℝ)*t = c+(n:ℝ)*t+t := by push_cast; ring
    rw [eq]
    exact (ih prev).trans (sd sm _ (mid prev) (eq ▸ mid hn))

end Submission.Lib.MarkedSuperlevels
