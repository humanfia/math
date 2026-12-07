import Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands.VerticalArcs
import Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands.MorseProjection
import Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands.Rims
import Submission.Lib.RibbonImmersion

namespace Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands

open Function Filter Set Topology
open Submission.Lib.RibbonSurface Submission.Lib.BandedUnlink
open scoped ContDiff Manifold

noncomputable section

private abbrev I := Icc (0 : ℝ) 1
private abbrev mid : ℝ := 1/2

theorem diffeo_reg (e : Plane ≃ₘ[ℝ] Plane) (x : Plane) :
    Injective (fderiv ℝ e x) := by
  have eq : (⇑e.symm ∘ e) = id := funext e.symm_apply_apply
  have h := fderiv_comp x (e.symm.contMDiff.contDiff.differentiable (by decide) _)
    (e.contMDiff.contDiff.differentiable (by decide) _)
  rw [eq,fderiv_id] at h
  exact Injective.of_comp (show Injective ((fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x)) from h ▸ injective_id)

private theorem vertical_eq {v : Plane} (h : v.1 = 0) : v = v.2 • ((0,1) : Plane) := by
  ext <;> simp [h]

private theorem plane_basis (v : Plane) : v = v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane) := by
  ext <;> simp

private theorem mid_mem : mid ∈ I := ⟨by norm_num,by norm_num⟩

/-- A vertical core has transverse rim endpoints: its strip's other
coordinate is tangent to the rim and its two velocities are independent. -/
private theorem transverse {K R : Set Plane} {p : Plane} (hp : DefiningAt K R p)
    {A : Plane → Plane} (sA : ContDiff ℝ ∞ A) {t : ℝ} (ht : t ∈ I)
    (atp : A (mid,t) = p) (rA : Injective (fderiv ℝ A (mid,t)))
    (edge : ∀ s ∈ I, A (s,t) ∈ R) (vertical : ∀ s ∈ I, (A (mid,s)).1 = p.1)
    {r : ℝ → Plane} (sr : ContDiff ℝ ∞ r) {u : ℝ} (rr : Injective (fderiv ℝ r u))
    (ru : r u = p) (onR : ∀ s, r s ∈ R) : deriv (Prod.fst ∘ r) u ≠ 0 := by
  obtain ⟨F,sF,_,reg,germ⟩ := hp
  let H := fderiv ℝ F p
  let D := fderiv ℝ A (mid,t)
  have dD := (sA.differentiable (by decide) (mid,t)).hasFDerivAt
  have dH := (sF.differentiable (by decide) p).hasFDerivAt
  have hh := (hasDerivAt_id mid).prodMk (hasDerivAt_const mid t)
  have hv := (hasDerivAt_const t mid).prodMk (hasDerivAt_id t)
  have dh := dD.comp_hasDerivAt mid hh
  have dv := dD.comp_hasDerivAt t hv
  have ep : ∀ᶠ s in 𝓝 mid, A (s,t) ∈ R ↔ F (A (s,t)) = 0 := by
    have cv : Tendsto (fun s => A (s,t)) (𝓝 mid) (𝓝 p) := atp ▸ dh.continuousAt
    exact (cv.eventually germ).mono fun _ h => h.2
  have eq : (fun s => F (A (s,t))) =ᶠ[𝓝 mid] fun _ => 0 := by
    filter_upwards [ep,Icc_mem_nhds (by norm_num : 0 < mid) (by norm_num : mid < 1)] with s hs hi
    exact hs.mp (edge s hi)
  have Hd : H (D (1,0)) = 0 := by
    have der := (atp ▸ dH : HasFDerivAt F H (A (mid,t))).comp_hasDerivAt mid dh
    exact der.deriv.symm.trans (eq.deriv_eq.trans (deriv_const _ _))
  have vert : (D (0,1)).1 = 0 := by
    have der : HasDerivAt (fun s => (A (mid,s)).1) (D (0,1)).1 t := dv.fst
    have con := (hasDerivAt_const t p.1).hasDerivWithinAt (s := I)
    have same := con.congr vertical (vertical t ht)
    exact (der.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one _ ht)).symm.trans
      (same.derivWithin (uniqueDiffOn_Icc_zero_one _ ht))
  have ny : H (0,1) ≠ 0 := by
    intro hz
    have Hv : H (D (0,1)) = 0 := by
      rw [vertical_eq vert,map_smul,hz,smul_zero]
    apply reg
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨v,rv⟩ := LinearMap.surjective_of_injective (f := D.toLinearMap) rA w
    change D v = w at rv
    rw [← rv]
    change H (D v) = 0
    conv_lhs => rw [plane_basis v]
    simp only [map_add,map_smul,Hd,Hv,smul_zero,add_zero]
  have rF : (F ∘ r) =ᶠ[𝓝 u] fun _ => 0 := by
    have cv : Tendsto r (𝓝 u) (𝓝 p) := ru ▸ sr.continuous.continuousAt
    exact (cv.eventually germ).mono fun s h => h.2.mp (onR s)
  have dr := (sr.differentiable (by decide) u).hasFDerivAt
  let v := fderiv ℝ r u 1
  have vn : v ≠ 0 := fun h => one_ne_zero (rr (h.trans (map_zero _).symm))
  have Hv : H v = 0 := by
    have der := (ru ▸ dH : HasFDerivAt F H (r u)).comp_hasDerivAt u dr.hasDerivAt
    exact der.deriv.symm.trans (rF.deriv_eq.trans (deriv_const _ _))
  intro bad
  have hx : v.1 = 0 := dr.fst.hasDerivAt.deriv.symm.trans bad
  have hy : v.2 ≠ 0 := fun h => vn (Prod.ext hx h)
  rw [vertical_eq hx,map_smul,smul_eq_mul] at Hv
  exact mul_ne_zero hy ny Hv

/-- One coordinate change puts the core markings on distinct vertical lines,
makes every rim turn simple, and keeps every turn off all marked lines. -/
theorem sweep_coordinates {d n : ℕ} (q : Bool → Fin n → Plane → Plane)
    (sq : ∀ b i, ContDiff ℝ ∞ (q b i))
    (rq : ∀ b i, ∀ p ∈ strip, Injective (fderiv ℝ (q b i) p))
    (iq : Injective (fun p : (Bool × Fin n) × ↥strip => q p.1.1 p.1.2 p.2))
    (loc : ∀ b i, ∀ p ∈ strip, q b i p ∈ domain d ∧
      (q b i p ∈ frontier (domain d) ↔ b = true ∧ (p.2 = 0 ∨ p.2 = 1))) :
    ∃ (e : Plane ≃ₘ[ℝ] Plane) (z : Bool × Fin n → ℝ), Injective z ∧
      (∀ b i t, t ∈ I → (e (q b i (mid,t))).1 = z (b,i)) ∧
      MorseClocks (fun j : Option (Fin d) => e ∘ clock j) ∧
      InjOn Prod.fst (turnSites (fun j : Option (Fin d) => e ∘ clock j)) ∧
      Disjoint (Prod.fst '' turnSites (fun j : Option (Fin d) => e ∘ clock j)) (range z) := by
  let arc (k : Bool × Fin n) (t : ℝ) := q k.1 k.2 (mid,t)
  have sa (k) : ContDiff ℝ ∞ (arc k) := (sq _ _).comp (contDiff_const.prodMk contDiff_id)
  let ins (p : (Bool × Fin n) × ↥I) : (Bool × Fin n) × ↥strip := (p.1,⟨(mid,p.2),mid_mem,p.2.2⟩)
  have ai : Injective (fun p : (Bool × Fin n) × ↥I => arc p.1 p.2) := by
    intro p v e
    have eq := iq (a₁ := ins p) (a₂ := ins v) e
    exact Prod.ext (congrArg (fun w : (Bool × Fin n) × ↥strip => w.1) eq) (Subtype.ext (congrArg (fun w : (Bool × Fin n) × ↥strip => w.2.val.2) eq))
  have ar (k) (t) (ht : t ∈ I) : Injective (fderiv ℝ (arc k) t) := by
    change Injective (fderiv ℝ (q k.1 k.2 ∘ (fun s => (mid,s))) t)
    have der := hasFDerivAt_prodMk_right mid t (𝕜 := ℝ)
    rw [fderiv_comp t ((sq _ _).differentiable (by decide) _) der.differentiableAt,der.fderiv]
    exact (rq _ _ _ ⟨mid_mem,ht⟩).comp (fun _ _ eq => congrArg Prod.snd eq)
  obtain ⟨e,z,zi,ez⟩ := vertical_arcs arc sa ai ar
  let M := ⋃ k, (e ∘ arc k) '' I
  have cm : IsClosed M := isClosed_iUnion_of_finite fun k =>
    (isCompact_Icc.image (e.continuous.comp (sa k).continuous)).isClosed
  let r (j : Option (Fin d)) := e ∘ clock j
  have sr (j) : ContDiff ℝ ∞ (r j) := e.contMDiff.contDiff.comp (clock_smooth j)
  have rr (j) (t : ℝ) : Injective (fderiv ℝ (r j) t) := by
    dsimp only [r]
    rw [fderiv_comp t (e.contMDiff.contDiff.differentiable (by decide) _) ((clock_smooth _).differentiable (by decide) _)]
    exact (diffeo_reg _ _).comp (clock_reg _ _)
  have clear : Disjoint (turnSites r) M := by
    apply disjoint_left.mpr
    rintro _ hx hm
    obtain ⟨j,u,hu,rfl⟩ := mem_iUnion.mp hx
    obtain ⟨⟨b,i⟩,t,ht,he⟩ := mem_iUnion.mp hm
    have orig := e.injective he
    have onrim : q b i (mid,t) ∈ rim d := by change arc (b,i) t ∈ rim d; rw [orig]; exact clock_mem j u
    have bound := ((loc b i _ ⟨mid_mem,ht⟩).2).mp (frontier_rim d ▸ onrim)
    obtain ⟨rfl,endpt⟩ := bound
    let A := e ∘ q true i
    have atp : A (mid,t) = r j u := he
    have Areg : Injective (fderiv ℝ A (mid,t)) := by
      change Injective (fderiv ℝ (e ∘ _) (mid,t))
      rw [fderiv_comp _ (e.contMDiff.contDiff.differentiable (by decide) _) ((sq _ _).differentiable (by decide) _)]
      exact (diffeo_reg e _).comp (rq _ _ _ ⟨mid_mem,ht⟩)
    apply transverse (p := r j u) ((defined_rim (clock_mem j u)).map e)
      (e.contMDiff.contDiff.comp (sq true i)) ht atp Areg _ _ (sr j) (rr j u) rfl _ hu.2
    · intro s hs
      apply mem_image_of_mem
      rw [← frontier_rim]
      exact (loc true i _ ⟨hs,ht⟩).2.mpr ⟨rfl,endpt⟩
    · intro s hs
      exact (ez (true,i) s hs).trans ((ez (true,i) t ht).symm.trans (congrArg Prod.fst atp))
    · exact fun v => mem_image_of_mem e (clock_mem j v)
  obtain ⟨f,fixf,nd⟩ := morse_projection r sr rr cm clear
  let s := fun j => f ∘ r j
  have ss (j) : ContDiff ℝ ∞ (s j) := f.contMDiff.contDiff.comp (sr j)
  have clear' : Disjoint (turnSites s) M := by
    apply disjoint_left.mpr
    rintro _ hx hm
    obtain ⟨j,t,ht,rfl⟩ := mem_iUnion.mp hx
    have fix := (fixf _ hm).self_of_nhds
    have he : s j t = r j t := f.injective fix
    have old := he ▸ hm
    have eq := (fixf _ old).comp_tendsto ((sr j).continuous.continuousAt (x := t))
    have dx : clockX s j =ᶠ[𝓝 t] clockX r j := eq.mono fun _ h => congrArg Prod.fst h
    exact disjoint_left.mp clear (mem_iUnion_of_mem j ⟨t,⟨ht.1,dx.deriv_eq ▸ ht.2⟩,rfl⟩) old
  obtain ⟨k,fixk,nk,ik,zk⟩ := separate_turns s ss nd cm clear' (range z) (finite_range _)
  refine ⟨(e.trans f).trans k,z,zi,?_,nk,ik,zk⟩
  intro b i t ht
  have hm : e (arc (b,i) t) ∈ M := mem_iUnion_of_mem (b,i) (mem_image_of_mem _ ht)
  change (k (f (e (arc (b,i) t)))).1 = _
  rw [(fixf _ hm).self_of_nhds, id_eq,fixk hm]
  exact ez _ _ ht

end
end Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands
