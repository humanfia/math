import Submission.Obl.Configuration__existsPoweredPairDirection.Powers

namespace Submission.Obl.Configuration__existsPoweredPairDirection

open Submission.Lib TetrahedronIntegral TetrahedronDegree
open Submission.Obl.Configuration__existsClutchingPropagator
open NormedSpace Set Metric Filter Topology
open scoped ContDiff

noncomputable section

abbrev SphereOf (V : Type*) [NormedAddCommGroup V] := ↥(sphere (0 : V) 1)
abbrev BallOf (V : Type*) [NormedAddCommGroup V] := ↥(closedBall (0 : V) 1)

def antipode {V : Type*} [NormedAddCommGroup V] (u : SphereOf V) : SphereOf V :=
  ⟨-u.val, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, mem_sphere_zero_iff_norm.mp u.prop])⟩

def ballIncl {V : Type*} [NormedAddCommGroup V] (x : SphereOf V) : BallOf V :=
  ⟨x.val, sphere_subset_closedBall x.prop⟩

abbrev Core := BallOf TruncationSpace × SphereOf E
abbrev Rim := SphereOf TruncationSpace × SphereOf E

/-- A topological extension problem on the compact ball, with antipodal symmetry
in the auxiliary sphere. -/
def PowerFilling : Prop :=
  ∀ f : C(Rim, SphereOf E), (∀ a u, f (a, antipode u) = f (a, u)) →
    ∃ k : ℕ, 0 < k ∧ ∃ g : C(Core, SphereOf E),
      (∀ a u, g (a, antipode u) = g (a, u)) ∧
      ∀ a u, (g (ballIncl a, u)).val = rawPower k (f (a, u)).val

def corePoint (z : Core) : DirectionChart := (unpack z.1.val, z.2.val)

theorem continuous_corePoint : Continuous corePoint :=
  (smooth_unpack.continuous.comp (continuous_subtype_val.comp continuous_fst)).prodMk
    (continuous_subtype_val.comp continuous_snd)

theorem corePoint_injective : Function.Injective corePoint := by
  rintro ⟨a,u⟩ ⟨b,w⟩ h
  have hv := congrArg (fun z : DirectionChart ↦ pack z.1) h
  simp only [corePoint, pack_unpack] at hv
  exact Prod.ext (Subtype.ext hv) (Subtype.ext (congrArg Prod.snd h))

theorem corePoint_bounds (z : Core) :
    (corePoint z).1.1 ∈ square ∧ 0 ≤ (corePoint z).1.2.2 := by
  have h := mem_closedBall_zero_iff.mp z.1.prop
  rw [← pack_unpack z.1.val] at h
  exact ⟨((pack_norm_le _).mp h).1, ((pack_norm_le _).mp h).2.2.1⟩

theorem continuous_coreVector (p : SmoothLoop) :
    Continuous (fun z : Core ↦ boundaryVector p (corePoint z).1 (corePoint z).2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (smoothAt_boundaryVector p (corePoint_bounds z).1).continuousAt.comp continuous_corePoint.continuousAt

def rimPoint (z : Rim) : Core := (ballIncl z.1, z.2)

theorem continuous_rimPoint : Continuous rimPoint :=
  (continuous_subtype_val.subtype_mk _ |>.comp continuous_fst).prodMk continuous_snd

theorem rim_nonzero (p : SmoothLoop) (z : Rim) :
    boundaryVector p (corePoint (rimPoint z)).1 (corePoint (rimPoint z)).2 ≠ 0 := by
  obtain ⟨hq,hr⟩ := corePoint_bounds (rimPoint z)
  apply nonzero_on_forced p hq hr (mem_sphere_zero_iff_norm.mp z.2.prop)
  apply (forced_iff _ hq hr).mpr
  change ¬ ‖pack (unpack z.1.val)‖ < 1
  rw [pack_unpack, mem_sphere_zero_iff_norm.mp z.1.prop]
  exact lt_irrefl _

def rimMap (p : SmoothLoop) : C(Rim, SphereOf E) where
  toFun z := ⟨poweredDirection 2 (boundaryVector p (corePoint (rimPoint z)).1 (corePoint (rimPoint z)).2),
    mem_sphere_zero_iff_norm.mpr (poweredDirection_norm (rim_nonzero p z))⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (smooth_rawPower 2).continuous.continuousAt.comp
      ((smooth_normalize (rim_nonzero p z)).continuousAt.comp (f := fun w : Rim ↦
          boundaryVector p (corePoint (rimPoint w)).1 (corePoint (rimPoint w)).2)
        (((continuous_coreVector p).comp continuous_rimPoint).continuousAt))

theorem rimMap_even (p : SmoothLoop) (a : SphereOf TruncationSpace) (u : SphereOf E) :
    rimMap p (a, antipode u) = rimMap p (a, u) := by
  apply Subtype.ext
  change poweredDirection 2 (boundaryVector p (unpack a.val) (-u.val)) =
    poweredDirection 2 (boundaryVector p (unpack a.val) u.val)
  have hq : (unpack a.val).1 ∈ square := (corePoint_bounds (ballIncl a, u)).1
  rw [boundaryVector_reverse p hq,
    poweredDirection_eq, normalize_neg, rawPower_neg 2 (by decide), ← poweredDirection_eq]

/-- A continuous correction that vanishes at the boundary of the truncation.
It is defined on the compact core before smoothing. -/
theorem exists_core_correction (hfill : PowerFilling) (p : SmoothLoop) :
    ∃ d : ℕ, 0 < d ∧ Even d ∧ ∃ D : C(Core, E),
      (∀ a u, D (a, antipode u) = D (a, u)) ∧ (∀ a u, D (ballIncl a, u) = 0) ∧
      ∀ z : Core, rawPower d (boundaryVector p (corePoint z).1 (corePoint z).2) + D z ≠ 0 := by
  obtain ⟨k,hk,g,hge,hgb⟩ := hfill (rimMap p) (rimMap_even p)
  let d := 2*k
  have he : Even d := ⟨k, by dsimp [d]; omega⟩
  let v (z : Core) := boundaryVector p (corePoint z).1 (corePoint z).2
  let w (z : Core) := ‖v z‖ ^ d + (1 - ‖z.1.val‖)
  have hw : Continuous w := ((continuous_coreVector p).norm.pow d).add
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst).norm)
  let D : C(Core, E) := ⟨fun z ↦ w z • (g z).val - rawPower d (v z),
    (hw.smul (continuous_subtype_val.comp g.continuous)).sub
      ((smooth_rawPower d).continuous.comp (continuous_coreVector p))⟩
  refine ⟨d, by dsimp [d]; omega, he, D, ?_, ?_, ?_⟩
  · intro a u
    have hv : v (a, antipode u) = -v (a,u) := boundaryVector_reverse p (corePoint_bounds (a,u)).1 _
    simp only [D, ContinuousMap.coe_mk, w, hv, hge, norm_neg, rawPower_neg _ he]
  · intro a u
    have hv := rim_nonzero p (a,u)
    have h : (g (ballIncl a,u)).val = normalize (rawPower d (v (ballIncl a,u))) := by
      rw [hgb, normalize_rawPower, poweredDirection_eq]
      change rawPower k (rawPower 2 _) = _
      rw [rawPower_mul]
      rfl
    change (‖v _‖ ^ d + (1 - ‖a.val‖)) • (g _).val - rawPower d (v _) = 0
    rw [mem_sphere_zero_iff_norm.mp a.prop, sub_self, add_zero, h, ← norm_rawPower, norm_smul_normalize, sub_self]
  · intro z
    have hz := mem_closedBall_zero_iff.mp z.1.prop
    have hpos : 0 < w z := by
      rcases eq_or_lt_of_le hz with h|h
      · have hn := rim_nonzero p (⟨z.1.val, mem_sphere_zero_iff_norm.mpr h⟩, z.2)
        have hv : 0 < ‖v z‖ := norm_pos_iff.mpr hn
        simp only [w,h,sub_self,add_zero]
        positivity
      · exact add_pos_of_nonneg_of_pos (by positivity) (sub_pos.mpr h)
    change rawPower d (v z) + (w z • (g z).val - rawPower d (v z)) ≠ 0
    rw [add_sub_cancel]
    apply smul_ne_zero hpos.ne'
    intro h
    have hunit := mem_sphere_zero_iff_norm.mp (g z).prop
    simp [h] at hunit

theorem smooth_residual (D : C(Core, E)) (hbd : ∀ a u, D (ballIncl a, u) = 0)
    (hD : ∀ a u, D (a, antipode u) = D (a, u)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : DirectionChart → E, ContDiff ℝ ∞ C ∧
      (∀ v u, C (v, -u) = C (v, u)) ∧
      (∀ v u, ¬ ‖pack v‖ < 1 → C (v, u) = 0) ∧
      ∀ z : Core, ‖C (corePoint z) - D z‖ < ε := by
  classical
  let U (z : Core) : Set DirectionChart := if D z = 0 then univ else {w | ‖pack w.1‖ < 1}
  have ho (z : Core) : IsOpen (U z) := by
    dsimp [U]
    split
    · exact isOpen_univ
    · exact isOpen_lt (smooth_pack.continuous.comp continuous_fst).norm continuous_const
  have hu (z : Core) : corePoint z ∈ U z := by
    dsimp only [U]
    split
    · trivial
    · rename_i hz
      change ‖pack (unpack z.1.val)‖ < 1
      rw [pack_unpack]
      refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp z.1.prop) ?_
      intro he
      exact hz (hbd ⟨z.1.val, mem_sphere_zero_iff_norm.mpr he⟩ z.2)
  obtain ⟨T,w,hw,hs,_,ha⟩ :=
    Submission.Obl.Disk__smoothFramedLoopRepresentative.finiteApproximation
      corePoint continuous_corePoint corePoint_injective D D.continuous
      (ball_mem_nhds (0:E) hε) (convex_ball (0:E) ε) U ho hu
  let A (z : DirectionChart) : E := ∑ i : T, w i z • D i.val
  have hA : ContDiff ℝ ∞ A := ContDiff.sum fun i _ ↦ (hw i).smul contDiff_const
  have hv (v : TruncationSpace) (u : E) (h : ¬ ‖pack v‖ < 1) : A (v,u) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hD' : D i.val = 0
    · rw [hD', smul_zero]
    · suffices w i (v,u) = 0 by rw [this, zero_smul]
      by_contra hne
      exact h (by simpa [U,hD'] using hs i (v,u) hne)
  let flip (z : DirectionChart) : DirectionChart := (z.1,-z.2)
  let C (z : DirectionChart) : E := (1/2:ℝ) • (A z + A (flip z))
  have hf : ContDiff ℝ ∞ flip := contDiff_fst.prodMk contDiff_snd.neg
  refine ⟨C, (contDiff_const (c := (1/2:ℝ))).smul (hA.add (hA.comp hf)), ?_, ?_, ?_⟩
  · intro v u
    dsimp only [C, flip]
    rw [neg_neg, add_comm (A (v,-u)) (A (v,u))]
  · intro v u h
    simp [C,flip,hv v _ h]
  · intro z
    have h₁ : ‖A (corePoint z) - D z‖ < ε := mem_ball_zero_iff.mp (ha z)
    have h₂ : ‖A (flip (corePoint z)) - D z‖ < ε := by
      have h := mem_ball_zero_iff.mp (ha (z.1,antipode z.2))
      rwa [hD] at h
    have eqn : C (corePoint z) - D z = (1/2:ℝ) •
        ((A (corePoint z) - D z) + (A (flip (corePoint z)) - D z)) := by dsimp [C]; module
    rw [eqn,norm_smul]
    norm_num
    linarith [norm_add_le (A (corePoint z) - D z) (A (flip (corePoint z)) - D z)]

structure SmoothField (p : SmoothLoop) where
  degree : ℕ
  positive : 0 < degree
  even : Even degree
  map : DirectionChart → E
  smooth : ∀ z, z.1.1 ∈ square → ContDiffAt ℝ ∞ map z
  nonzero : ∀ v u, v.1 ∈ square → 0 ≤ v.2.2 → ‖u‖ = 1 → map (v,u) ≠ 0
  symmetric : ∀ v u, v.1 ∈ square → map (v,-u) = map (v,u)
  boundary : ∀ v u, v.1 ∈ square → 0 ≤ v.2.2 → forced v →
    map (v,u) = rawPower degree (boundaryVector p v u)

theorem smoothField_of_filling (hfill : PowerFilling) (p : SmoothLoop) :
    Nonempty (SmoothField p) := by
  classical
  obtain ⟨d,hd,he,D,hs,hbd,hn⟩ := exists_core_correction hfill p
  let B (z : DirectionChart) := rawPower d (boundaryVector p z.1 z.2)
  have hc : Continuous (fun z : Core ↦ ‖B (corePoint z) + D z‖) :=
    (((smooth_rawPower d).continuous.comp (continuous_coreVector p)).add D.continuous).norm
  have hne : (univ : Set Core).Nonempty :=
    ⟨(⟨0, by simp⟩, ⟨coord 1, mem_sphere_zero_iff_norm.mpr (coord.norm_map 1 |>.trans norm_one)⟩), trivial⟩
  obtain ⟨z₀,_,hmin⟩ := isCompact_univ.exists_isMinOn hne hc.continuousOn
  let ε := ‖B (corePoint z₀) + D z₀‖
  have hε : 0 < ε := norm_pos_iff.mpr (hn z₀)
  obtain ⟨C,hC,hCe,hC₀,hClose⟩ := smooth_residual D hbd hs hε
  refine ⟨⟨d,hd,he,fun z ↦ B z + C z, fun z hz ↦
    ((smooth_rawPower d).contDiffAt.comp z (smoothAt_boundaryVector p hz)).add hC.contDiffAt,
    ?_, ?_, ?_⟩⟩
  · intro v u hq hr hu
    by_cases h : ‖pack v‖ < 1
    · let z : Core := (⟨pack v, mem_closedBall_zero_iff.mpr h.le⟩,
                         ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩)
      have hz : corePoint z = (v,u) := Prod.ext (unpack_pack _) rfl
      have hs' := hClose z
      have hl : ε ≤ ‖B (corePoint z) + D z‖ := hmin (mem_univ z)
      rw [hz] at hs' hl
      intro hzero
      have hh : C (v,u) - D z = -(B (v,u) + D z) := by
        change B (v,u) + C (v,u) = 0 at hzero
        rw [eq_neg_of_add_eq_zero_right hzero]
        abel
      rw [hh, norm_neg] at hs'
      exact hs'.not_ge hl
    · rw [hC₀ v u h, add_zero]
      intro hb
      have hnorm : ‖B (v,u)‖ ≠ 0 := by
        change ‖rawPower d (boundaryVector p v u)‖ ≠ 0
        rw [norm_rawPower]
        exact pow_ne_zero _ (norm_ne_zero_iff.mpr (nonzero_on_forced p hq hr hu ((forced_iff v hq hr).mpr h)))
      exact hnorm (by rw [hb,norm_zero])
  · intro v u hq
    simp only [B,hCe,boundaryVector_reverse p hq, rawPower_neg d he]
  · intro v u hq hr hf
    rw [hC₀ v u ((forced_iff v hq hr).mp hf), add_zero]


end
end Submission.Obl.Configuration__existsPoweredPairDirection
