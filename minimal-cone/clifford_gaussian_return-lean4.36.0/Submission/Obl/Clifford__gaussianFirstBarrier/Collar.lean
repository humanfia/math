import Submission.Obl.Clifford__gaussianFirstBarrier.Replace

/-! ## Attainment of a maximum in the outer rectangle -/
open Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular (Function2 Jet jet dr dt)
open Submission.Lib.CliffordTriangle.Cylinder (radial jet_congr jet_prod)
open Submission.Lib.CliffordStripPrincipal (P)
open Submission.Lib.CliffordStripCommute (dt_at)
open Submission.Lib.CliffordStripVariation (line jet_line jet_const)
open Submission.Lib.CliffordStripMaximum (region drift diffusion)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Angle

abbrev Zone := Icc (0.93:ℝ) 1 ×ˢ Icc (0:ℝ) 1
def probe (σ : ℝ) (W : Function2) : Function2 :=
  ((fun _ => 0) + σ • (dt W + (-10^8:ℝ) • W)) +
  (10^23:ℝ) • (fun p => W p * W p)

variable {W : Function2} {σ r z : ℝ} {y : ℝ × ℝ}

theorem probe_regular (h : ContDiffAt ℝ ∞ W y) (σ : ℝ) :
    ContDiffAt ℝ ∞ (probe σ W) y :=
  (contDiffAt_const.add (contDiffAt_const.smul ((dt_at h).add (contDiffAt_const.smul h)))).add
    (contDiffAt_const.smul (h.mul h))

theorem narrow (hs : |σ| = 1) (hw : |W y| ≤ 1/10^16) :
    |probe σ W y - σ*dt W y| ≤ 1.1/10^8 := by
  have he : probe σ W y - σ*dt W y = -10^8*σ*W y + 10^23*(W y)^2 := by
    simp [probe]
    ring
  rw [he]
  apply (abs_add_le ..).trans
  simp only [abs_mul,hs,abs_neg,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<10)]
  calc
    _ ≤ 10^8*1*(1/10^16)+10^23*(1/(10:ℝ)^16)^2 := by gcongr
    _ ≤ _ := by norm_num

structure Peak (r z : ℝ) (g : Jet) : Prop where
  radius : r ∈ Ioc (0.93:ℝ) 1
  angle : z ∈ Ioc (0:ℝ) 1
  dr : r = 1 ∨ g.a = 0
  dt : z = 1 ∨ g.b = 0
  positive_r : 0 ≤ g.a
  positive_z : 0 ≤ g.b
  test : ∀ p, 0 ≤ P z p → action r z p g ≤ 0

theorem peak {F : Function2} (hr : r ∈ Ioc (0.93:ℝ) 1) (hz : z ∈ Ioc (0:ℝ) 1)
    (hf : ContDiffAt ℝ ∞ F (r,z)) (hm : IsMaxOn F Zone (r,z)) :
    Peak r z (jet F (r,z)) := by
  let V : Function2 := fun q => F (q.1,|q.2|)
  have he : V =ᶠ[𝓝 (r,z)] F := by
    filter_upwards [continuousAt_snd (p := (r,z)) (Ioi_mem_nhds hz.1)] with q hq
    show F (q.1,|q.2|) = F q
    rw [abs_of_pos hq]
  have hV : IsMaxOn V (region 0.93) (r,z) := by
    intro q hq
    exact (hm (show (q.1,|q.2|) ∈ Zone from ⟨hq.1,abs_nonneg _,abs_le.mpr hq.2⟩)).trans_eq
      he.self_of_nhds.symm
  have hs : ContDiffAt ℝ ∞ V (r,z) := hf.congr_of_eventuallyEq he
  have hp : (r,z) ∈ region 0.93 := ⟨⟨hr.1.le,hr.2⟩,by linarith [hz.1],hz.2⟩
  have h₀ := drift hs hp hr.1 hV (d := -1) (e := 0) (by norm_num) (by simp) (by simp)
  have h₁ := drift hs hp hr.1 hV (d := 0) (e := -1) (by simp) (by intro; linarith [hz.1]) (by norm_num)
  rw [← jet_congr he]
  refine ⟨hr,hz,?_,?_,by change 0 ≤ dr V (r,z); linarith only [h₀],
    by change 0 ≤ dt V (r,z); linarith only [h₁],?_⟩
  · by_cases h : r = 1
    · exact .inl h
    right
    have hh := drift hs hp hr.1 hV (d := 1) (e := 0) (fun he => (h he).elim) (by simp) (by simp)
    change dr V (r,z) = 0
    linarith only [hh,h₀]
  · by_cases h : z = 1
    · exact .inl h
    right
    have hh := drift hs hp hr.1 hV (d := 0) (e := 1) (by simp) (by norm_num) (fun he => (h he).elim)
    change dt V (r,z) = 0
    linarith only [hh,h₁]
  · exact fun _ ha => diffusion hs hp hr.1 hV (Drive.Outer.radial_nn r)
      (by intro h; rw [h]; norm_num [radial]) ha

theorem choose_peak (hW : ∀ y ∈ Zone, ContDiffAt ℝ ∞ W y)
    (hw : ∀ y ∈ Zone, |W y| ≤ 1/10^16)
    (ha : ∀ r ∈ Icc (0.93:ℝ) 1, dt W (r,0) = 0)
    (hb : ∀ z ∈ Icc (0:ℝ) 1, |dt W (0.93,z)| ≤ 2.7/10^8)
    (hy : y ∈ Zone) (hh : 5/10^8 ≤ |dt W y|) :
    ∃ r z σ : ℝ, |σ| = 1 ∧ (r,z) ∈ Zone ∧ 2.8/10^8 ≤ σ*dt W (r,z) ∧
      Peak r z (jet (probe σ W) (r,z)) := by
  obtain ⟨σ,hs,he⟩ : ∃ σ : ℝ, |σ| = 1 ∧ |dt W y| = σ*dt W y := by
    rcases le_total 0 (dt W y) with hl|hl
    · exact ⟨1,by norm_num,by rw [one_mul,abs_of_nonneg hl]⟩
    · exact ⟨-1,by norm_num,by rw [neg_one_mul,abs_of_nonpos hl]⟩
  have hc : IsCompact Zone := isCompact_Icc.prod isCompact_Icc
  have hd : ContinuousOn (probe σ W) Zone :=
    fun x hx => (probe_regular (hW x hx) _).continuousAt.continuousWithinAt
  obtain ⟨⟨r,z⟩,hp,hm⟩ := hc.exists_isMaxOn ⟨y,hy⟩ hd
  have h : 2.8/10^8 ≤ σ*dt W (r,z) := by
    linarith only [(abs_le.mp (narrow hs (hw _ hp))).2, (abs_le.mp (narrow hs (hw _ hy))).1,
      hh, he,show probe σ W y ≤ probe σ W (r,z) from hm hy]
  have hr : 0.93 < r := by
    rcases (show 0.93 ≤ r from hp.1.1).eq_or_lt with hh|hh
    · subst r
      have ht := h.trans (le_abs_self _)
      rw [abs_mul,hs,one_mul] at ht
      linarith only [ht,hb z hp.2]
    · exact hh
  have hz : 0 < z := by
    rcases (show 0 ≤ z from hp.2.1).eq_or_lt with hh|hh
    · subst z; rw [ha r hp.1,mul_zero] at h; norm_num at h
    · exact hh
  exact ⟨r,z,σ,hs,hp,h,peak ⟨hr,hp.1.2⟩ ⟨hz,hp.2.2⟩ (probe_regular (hW _ hp) _) hm⟩

def price (σ w : ℝ) : ℝ := 10^8 - σ*penalty*w

def trial (σ : ℝ) (p q : Jet) : Jet :=
  let k := price σ p.y
  ⟨σ*(q.y-10^8*p.y)+10^23*p.y^2,σ*(q.a-k*p.a),σ*(q.b-k*p.b),
   σ*(q.c-k*p.c)+penalty*p.a^2,σ*(q.d-k*p.d)+2*penalty*p.a*p.b,
   σ*(q.e-k*p.e)+penalty*p.b^2⟩

theorem probe_jet (h : ContDiffAt ℝ ∞ W y) (hs : σ^2 = 1) :
    jet (probe σ W) y = trial σ (jet W y) (jet (dt W) y) := by
  have hd := dt_at h
  have he : ContDiffAt ℝ ∞ (dt W + (-10^8:ℝ) • W) y :=
    hd.add (contDiffAt_const.smul h)
  have h₀ : ContDiffAt ℝ ∞ (fun _ : ℝ × ℝ => (0:ℝ)) y := contDiffAt_const
  have hσ : ContDiffAt ℝ ∞ ((fun _ => 0) + σ • (dt W + (-10^8:ℝ) • W)) y :=
    h₀.add (contDiffAt_const.smul he)
  rw [probe,jet_line hσ (h.mul h),
    jet_line h₀ he,jet_const,jet_line hd h,jet_prod h h]
  simp only [trial,line,Submission.Lib.CliffordTriangle.Cylinder.prod,price,Jet.mk.injEq]
  refine ⟨by ring,?_,?_,?_,?_,?_⟩
  all_goals unfold penalty; ring_nf; rw [hs]; ring

structure Consistent (p q : Jet) : Prop where
  height : q.y = p.b
  mixed : p.d = 2*q.a
  second : q.b = p.e

theorem consistent (h : ContDiffAt ℝ ∞ W y) : Consistent (jet W y) (jet (dt W) y) := by
  refine ⟨rfl,?_,rfl⟩
  change dt (dr W) y + dr (dt W) y = 2*dr (dt W) y
  rw [Submission.Lib.CliffordStripCommute.swap h,two_mul]

theorem jet_dt_sub {U V : Function2} (hu : ∀ᶠ p in 𝓝 y, ContDiffAt ℝ ∞ U p)
    (hv : ∀ᶠ p in 𝓝 y, ContDiffAt ℝ ∞ V p) :
    jet (dt (U-V)) y = Drive.Outer.sub (jet (dt U) y) (jet (dt V) y) := by
  have he : dt (U-V) =ᶠ[𝓝 y] dt U - dt V := by
    filter_upwards [hu,hv] with p hp hq
    rw [Pi.sub_apply]
    exact congrArg Jet.b (Drive.Outer.jet_sub hp hq)
  rw [jet_congr he,Drive.Outer.jet_sub (dt_at hu.self_of_nhds) (dt_at hv.self_of_nhds)]

def lifted (p q : Jet) (k : ℝ) : Jet :=
  ⟨0,0,0,q.c-k*p.c,q.d-k*p.d,q.e-k*p.e⟩

theorem peak_action {p q t : Jet} (hm : Peak r z (trial σ p q)) (hp : 0 ≤ P z t) :
    σ*action r z t (lifted p q (price σ p.y)) ≤
      -penalty*Submission.Lib.CliffordStripPrincipal.form (radial 0 r) z t p.a p.b := by
  have hh := hm.test t hp
  unfold action trial at hh
  simp only [action,lifted,Submission.Lib.CliffordStripPrincipal.form]
  linarith only [hh]

end Submission.Obl.Clifford__gaussianFirstBarrier.Angle
