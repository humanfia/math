import Submission.Obl.Clifford__gaussianProfile.Division

/-! # An implicit graph estimate on jets at a single point -/
open Filter Set Metric
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordElliptic
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Orbit

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : I → E → ℝ} {V : I → E × ℝ → ℝ} {n : ℕ}

theorem reciprocal (h : UJ {0} n u) {B : ℝ} (hb : ∀ i, 1 ≤ B * |u i 0|) :
    UJ {0} n (fun i x => (u i x)⁻¹) := by
  obtain ⟨C,hC⟩ := uj_value h
  let D := Icc (-C) C ∩ {x : ℝ | 1 ≤ B * |x|}
  have hd : IsCompact D :=
    isCompact_Icc.inter_right (isClosed_le continuous_const (continuous_const.mul continuous_id.abs))
  have hs (x : ℝ) (hx : x ∈ D) : ContDiffAt ℝ ∞ (fun x : ℝ => x⁻¹) x := by
    apply contDiffAt_id.inv
    change x ≠ 0
    intro he
    have hh := hx.2
    norm_num [he] at hh
  have hm (i : I) : MapsTo (u i) {0} D := by
    rintro x (rfl : x = 0)
    exact ⟨abs_le.mp (hC i),hb i⟩
  exact UJ.comp h (UJ.fixed I n hd hs) hm

def graph (u : I → E → ℝ) (i : I) (x : E) := (x,u i x)
def vertical (V : I → E × ℝ → ℝ) (u : I → E → ℝ) (i : I) (x : E) :=
  dir (0,1) (V i) (graph u i x)

theorem graph_derivative {i : I} {x : E} (hu : ContDiffAt ℝ ∞ (u i) x)
    (hv : ContDiffAt ℝ ∞ (V i) (graph u i x)) (he : V i ∘ graph u i =ᶠ[𝓝 x] fun _ => 0)
    (hn : vertical V u i x ≠ 0) (v : E) :
    diff u v i x = -(vertical V u i x)⁻¹ * dir (v,0) (V i) (graph u i x) := by
  have hg : HasFDerivAt (graph u i) ((ContinuousLinearMap.id ℝ E).prod
      (fderiv ℝ (u i) x)) x := (hasFDerivAt_id x).prodMk
    (hu.differentiableAt (by simp)).hasFDerivAt
  have hh := ((hv.differentiableAt (by simp)).hasFDerivAt.comp x hg).fderiv
  rw [he.fderiv_eq,fderiv_fun_const] at hh
  have hw := DFunLike.congr_fun hh v
  change 0 = fderiv ℝ (V i) (graph u i x) (v,diff u v i x) at hw
  rw [show (v,diff u v i x) = (v,(0:ℝ)) + diff u v i x • ((0,1) : E × ℝ)
    by ext <;> simp,map_add,map_smul,smul_eq_mul] at hw
  change 0 = dir (v,0) (V i) (graph u i x) + diff u v i x * vertical V u i x at hw
  field_simp
  linarith

theorem implicit_bounds [FiniteDimensional ℝ E] (hu : Smooth u) (hv : Smooth V)
    (hz : ∀ i, u i 0 = 0) (he : ∀ i, V i ∘ graph u i =ᶠ[𝓝 0] fun _ => 0)
    {B : ℝ} (hb : ∀ i, 1 ≤ B * |dir (0,1) (V i) 0|) (h : UJ {0} n V) :
    UJ {0} n u := by
  have h0 (i : I) : graph u i 0 = 0 := by simp [graph,hz]
  have hbase := uj_zero hu (B := 0) fun i => by simp [hz]
  induction n with
  | zero => exact hbase
  | succ n ih =>
    apply uj_succ hbase
    intro v
    have hg : UJ {0} n (graph u) :=
      (UJ.fixed I n isCompact_singleton (p := id) (fun _ _ => contDiffAt_id)).pair (ih (h.mono (Nat.le_succ _)))
    have hd (w : E × ℝ) : UJ {0} n (fun i => dir w (V i) ∘ graph u i) :=
      UJ.comp hg (h.dir le_rfl w)
        (by rintro i x (rfl : x = 0); exact h0 i)
    have hδ : UJ {0} n (vertical V u) := hd (0,1)
    have hl (i : I) : 1 ≤ B * |vertical V u i 0| := by simpa [vertical,h0] using hb i
    apply (UJ.mul (uj_const_mul (reciprocal hδ hl) (-1)) (hd (v,0))).congr
    rintro i x (rfl : x = 0)
    have ht : Tendsto (graph u i) (𝓝 0) (𝓝 0) := by
      rw [← h0 i]
      exact tendsto_id.prodMk_nhds (hu i).self_of_nhds.continuousAt
    have hn : vertical V u i 0 ≠ 0 := by
      intro he'
      have hh := hl i
      norm_num [he'] at hh
    have hc := (hδ.sm i 0 rfl).continuousAt.eventually (isOpen_compl_singleton.mem_nhds hn)
    filter_upwards [hu i,ht.eventually (hv i),(he i).eventually_nhds,hc] with x hx hy hh hw
    rw [graph_derivative hx hy hh hw v,neg_one_mul,Function.comp_apply]

abbrev Triple := ℝ × ℝ × ℝ

def blocks (p : Triple) : Triple := (p.1^2,p.2.1^2,p.2.2)

theorem blocks_sm : ContDiff ℝ ∞ blocks := by unfold blocks; fun_prop

theorem blocks_zero : blocks 0 = 0 := by ext <;> simp [blocks]

theorem blocks_diff (x v : Triple) :
    fderiv ℝ blocks x v = (2*x.1*v.1,2*x.2.1*v.2.1,v.2.2) := by
  let a := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let b := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let c := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have ha := a.hasFDerivAt (x := x)
  have hb := b.hasFDerivAt (x := x)
  have hc := c.hasFDerivAt (x := x)
  have hh := DFunLike.congr_fun ((ha.mul ha).prodMk ((hb.mul hb).prodMk hc)).fderiv v
  unfold blocks
  simp only [sq]
  rw [show fderiv ℝ (fun z : Triple => (z.1*z.1,z.2.1*z.2.1,z.2.2)) x v = _ from hh]
  ext <;> simp [a,b,c] <;> ring

theorem unsquare_two {g : I → Triple → ℝ} (hg : Smooth g)
    (hp : UJ {0} (2*n) (fun i => g i ∘ blocks)) : UJ {0} n g := by
  have ht : Tendsto blocks (𝓝 0) (𝓝 0) := by
    simpa only [blocks_zero] using blocks_sm.continuous.tendsto 0
  induction n generalizing g with
  | zero =>
    obtain ⟨B,hB⟩ := uj_value hp
    exact uj_zero hg (B := B) fun i => by simpa only [Function.comp_apply,blocks_zero] using hB i
  | succ n ih =>
    let a := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
    let b := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    let p : Triple := (1,0,0)
    let q : Triple := (0,1,0)
    let r : Triple := (0,0,1)
    have hd (w : Triple) : UJ {0} (2*n+1) (diff (fun i => g i ∘ blocks) w) :=
      hp.dir (by omega) w
    have hc (w : Triple) : Smooth (fun i => diff g w i ∘ blocks) := by
      exact fun i => (ht.eventually ((hg.diff w) i)).mono
        fun x hx => hx.comp _ blocks_sm.contDiffAt
    have hp₁ : UJ {0} (2*n) (fun i => diff g p i ∘ blocks) := by
      apply divide (L := a) (e := p) (by rfl) (hc p)
      apply (uj_const_mul (hd p) (1/2)).congr
      rintro i x (rfl : x = 0)
      filter_upwards [ht.eventually (hg i)] with y hy
      simp only [Function.comp_apply,diff,dir]
      rw [fderiv_comp y (hy.differentiableAt (by simp))
        (blocks_sm.differentiable (by simp) y), ContinuousLinearMap.comp_apply,blocks_diff,
        show (2*y.1*p.1,2*y.2.1*p.2.1,p.2.2) = (2*y.1) • p by ext <;> simp [p],
        map_smul,smul_eq_mul]
      change y.1 * _ = _
      ring
    have hp₂ : UJ {0} (2*n) (fun i => diff g q i ∘ blocks) := by
      apply divide (L := b) (e := q) (by rfl) (hc q)
      apply (uj_const_mul (hd q) (1/2)).congr
      rintro i x (rfl : x = 0)
      filter_upwards [ht.eventually (hg i)] with y hy
      simp only [Function.comp_apply,diff,dir]
      rw [fderiv_comp y (hy.differentiableAt (by simp))
        (blocks_sm.differentiable (by simp) y), ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,blocks_diff,
        show (2*y.1*q.1,2*y.2.1*q.2.1,q.2.2) = (2*y.2.1) • q by ext <;> simp [q],
        map_smul,smul_eq_mul]
      change y.2.1 * _ = _
      ring
    have hp₃ : UJ {0} (2*n) (fun i => diff g r i ∘ blocks) := by
      apply ((hd r).mono (Nat.le_succ _)).congr
      rintro i x (rfl : x = 0)
      filter_upwards [ht.eventually (hg i)] with y hy
      simp only [Function.comp_apply,diff,dir]
      rw [fderiv_comp y (hy.differentiableAt (by simp))
        (blocks_sm.differentiable (by simp) y), ContinuousLinearMap.comp_apply,blocks_diff]
      simp [r]
    obtain ⟨B,hB⟩ := uj_value hp
    apply uj_succ (uj_zero hg (B := B) fun i => by
      simpa only [Function.comp_apply,blocks_zero] using hB i)
    intro w
    apply ih (hg.diff w)
    apply (((uj_const_mul hp₁ w.1).sub (uj_const_mul hp₂ (-w.2.1))).sub
      (uj_const_mul hp₃ (-w.2.2))).congr
    rintro i x (rfl : x = 0)
    filter_upwards with y
    simp only [Function.comp_apply,diff,dir]
    nth_rw 1 [show w = w.1 • p + w.2.1 • q + w.2.2 • r by ext <;> simp [p,q,r]]
    rw [map_add,map_add,map_smul,map_smul,map_smul]
    simp only [smul_eq_mul]
    ring

def split (p : (ℝ × ℝ) × ℝ) : Triple :=
  ((p.1.1 - p.2)/2,(p.1.1 + p.2)/2,p.1.2)

theorem split_sm : ContDiff ℝ ∞ split := by unfold split; fun_prop

theorem split_zero : split 0 = 0 := by ext <;> simp [split]

theorem recover {g : I → Triple → ℝ} {f : I → (ℝ × ℝ) → ℝ} (hg : Smooth g)
    (hf : Smooth f) (hz : ∀ i, f i 0 = 0)
    (hr : ∀ i, (g i ∘ split) ∘ graph f i =ᶠ[𝓝 0] fun _ => 0)
    {B : ℝ} (hb : ∀ i, 1 ≤ B * |dir (0,1) (g i ∘ split) 0|)
    (hp : UJ {0} (2*n) (fun i => g i ∘ blocks)) : UJ {0} n f := by
  have ht : Tendsto split (𝓝 0) (𝓝 0) := by
    simpa only [split_zero] using split_sm.continuous.tendsto 0
  have hs : Smooth (fun i => g i ∘ split) := by
    intro i
    filter_upwards [ht.eventually (hg i)] with x hx using hx.comp _ split_sm.contDiffAt
  apply implicit_bounds hf hs hz hr hb
  exact UJ.comp (UJ.fixed I n isCompact_singleton (p := split)
    (fun _ _ => split_sm.contDiffAt)) (unsquare_two hg hp) (by
      rintro _ x (rfl : x = 0)
      exact split_zero)

end Submission.Obl.Clifford__gaussianProfile.Orbit
