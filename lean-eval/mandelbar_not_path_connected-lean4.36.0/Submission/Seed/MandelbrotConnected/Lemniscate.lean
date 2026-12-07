import Submission.Port.RealIrreducible
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Submission.Seed.MandelbrotConnected.Topology

-- v4.36 port: noncomputable section
noncomputable section


open Polynomial Set Topology
open scoped unitInterval

namespace Submission.Seed.MandelbrotConnected.Lemniscate

/-- The straight-line radial homotopy from a point outside the radius-`R`
circle to that circle. -/
noncomputable def radialHomotopy (R : ℝ) :
    I × {w : ℂ // R ≤ ‖w‖} → ℂ :=
  fun tw ↦
    ((1 - (tw.1 : ℝ)) + (tw.1 : ℝ) * (R / ‖(tw.2 : ℂ)‖)) • (tw.2 : ℂ)

theorem radialHomotopy_zero (R : ℝ) (w : {w : ℂ // R ≤ ‖w‖}) :
    radialHomotopy R (0, w) = w := by
  simp [radialHomotopy]

theorem radialHomotopy_norm (R : ℝ) (hR : 0 < R)
    (t : I) (w : {w : ℂ // R ≤ ‖w‖}) :
    ‖radialHomotopy R (t, w)‖ =
      (1 - (t : ℝ)) * ‖(w : ℂ)‖ + (t : ℝ) * R := by
  have hn : 0 < ‖(w : ℂ)‖ := hR.trans_le w.2
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hcoeff :
      0 ≤ (1 - (t : ℝ)) + (t : ℝ) * (R / ‖(w : ℂ)‖) := by
    positivity
  rw [radialHomotopy, norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff]
  field_simp

theorem radialHomotopy_norm_ge (R : ℝ) (hR : 0 < R)
    (t : I) (w : {w : ℂ // R ≤ ‖w‖}) :
    R ≤ ‖radialHomotopy R (t, w)‖ := by
  rw [radialHomotopy_norm R hR]
  have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have hw : 0 ≤ ‖(w : ℂ)‖ - R := sub_nonneg.mpr w.2
  nlinarith [mul_nonneg ht1 hw]

theorem radialHomotopy_one_norm (R : ℝ) (hR : 0 < R)
    (w : {w : ℂ // R ≤ ‖w‖}) :
    ‖radialHomotopy R (1, w)‖ = R := by
  simp [radialHomotopy_norm R hR]

theorem radialHomotopy_of_norm_eq (R : ℝ) (hR : 0 < R)
    (t : I) (w : {w : ℂ // R ≤ ‖w‖}) (hw : ‖(w : ℂ)‖ = R) :
    radialHomotopy R (t, w) = w := by
  have hcoeff :
      (1 - (t : ℝ)) + (t : ℝ) * (R / ‖(w : ℂ)‖) = 1 := by
    rw [hw, div_self hR.ne']
    ring
  rw [radialHomotopy, hcoeff, one_smul]

theorem continuous_radialHomotopy (R : ℝ) (hR : 0 < R) :
    Continuous (radialHomotopy R) := by
  refine Continuous.smul
    (f := fun x : I × {w : ℂ // R ≤ ‖w‖} ↦
      (1 - (x.1 : ℝ)) + (x.1 : ℝ) * (R / ‖(x.2 : ℂ)‖))
    (g := fun x : I × {w : ℂ // R ≤ ‖w‖} ↦ (x.2 : ℂ)) ?_ ?_
  · have ht :
        Continuous fun x : I × {w : ℂ // R ≤ ‖w‖} ↦ (x.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have hw :
        Continuous fun x : I × {w : ℂ // R ≤ ‖w‖} ↦ (x.2 : ℂ) :=
      continuous_subtype_val.comp continuous_snd
    have hn : ∀ x : I × {w : ℂ // R ≤ ‖w‖}, ‖(x.2 : ℂ)‖ ≠ 0 :=
      fun x ↦ (hR.trans_le x.2.2).ne'
    exact (continuous_const.sub ht).add
      (ht.mul (continuous_const.div₀ hw.norm hn))
  · exact continuous_subtype_val.comp continuous_snd

def criticalValues (p : ℂ[X]) : Set ℂ :=
  p.eval '' {z : ℂ | p.derivative.eval z = 0}

def regularValues (p : ℂ[X]) : Set ℂ :=
  (criticalValues p)ᶜ

abbrev OuterDomain (p : ℂ[X]) (R : ℝ) :=
  {z : ℂ // R ≤ ‖p.eval z‖}

theorem isCoveringMapOn_regularValues (p : ℂ[X]) :
    IsCoveringMapOn p.eval (regularValues p) := by
  simpa [regularValues, criticalValues] using p.isCoveringMapOn_eval

theorem eval_mem_regularValues_of_mem_outer (p : ℂ[X]) (R : ℝ)
    (hcrit : ∀ z : ℂ, p.derivative.eval z = 0 → ‖p.eval z‖ < R)
    (z : OuterDomain p R) :
    p.eval (z : ℂ) ∈ regularValues p := by
  rw [regularValues, mem_compl_iff]
  rintro ⟨c, hc, heq⟩
  have hlt := hcrit c hc
  have hzlt : ‖p.eval (z : ℂ)‖ < R := by
    calc
      ‖p.eval (z : ℂ)‖ = ‖p.eval c‖ :=
        (congrArg norm heq).symm
      _ < R := hlt
  exact (not_lt_of_ge z.2) hzlt

def outerStart (p : ℂ[X]) (R : ℝ)
    (hcrit : ∀ z : ℂ, p.derivative.eval z = 0 → ‖p.eval z‖ < R) :
    C(OuterDomain p R, p.eval ⁻¹' regularValues p) where
  toFun z := ⟨z, eval_mem_regularValues_of_mem_outer p R hcrit z⟩
  continuous_toFun := by fun_prop

def outerEval (p : ℂ[X]) (R : ℝ) :
    OuterDomain p R → {w : ℂ // R ≤ ‖w‖} :=
  fun z ↦ ⟨p.eval z, z.2⟩

theorem continuous_outerEval (p : ℂ[X]) (R : ℝ) :
    Continuous (outerEval p R) := by
  exact (p.continuous.comp continuous_subtype_val).subtype_mk _

noncomputable def baseRadialHomotopy (p : ℂ[X]) (R : ℝ) :
    I × OuterDomain p R → ℂ :=
  fun tz ↦ radialHomotopy R (tz.1, outerEval p R tz.2)

theorem continuous_baseRadialHomotopy (p : ℂ[X]) (R : ℝ) (hR : 0 < R) :
    Continuous (baseRadialHomotopy p R) := by
  apply (continuous_radialHomotopy R hR).comp
  exact continuous_fst.prodMk ((continuous_outerEval p R).comp continuous_snd)

theorem baseRadialHomotopy_norm_ge (p : ℂ[X]) (R : ℝ) (hR : 0 < R)
    (tz : I × OuterDomain p R) :
    R ≤ ‖baseRadialHomotopy p R tz‖ :=
  radialHomotopy_norm_ge R hR tz.1 (outerEval p R tz.2)

noncomputable def regularRadialHomotopy (p : ℂ[X]) (R : ℝ) (hR : 0 < R)
    (hcrit : ∀ z : ℂ, p.derivative.eval z = 0 → ‖p.eval z‖ < R) :
    C(I × OuterDomain p R, regularValues p) where
  toFun tz :=
    ⟨baseRadialHomotopy p R tz, by
      rw [regularValues, mem_compl_iff]
      rintro ⟨c, hc, heq⟩
      have hge := baseRadialHomotopy_norm_ge p R hR tz
      have hlt := hcrit c hc
      rw [← heq] at hge
      exact (not_lt_of_ge hge) hlt⟩
  continuous_toFun := by
    exact (continuous_baseRadialHomotopy p R hR).subtype_mk _

theorem regularRadialHomotopy_zero (p : ℂ[X]) (R : ℝ) (hR : 0 < R)
    (hcrit : ∀ z : ℂ, p.derivative.eval z = 0 → ‖p.eval z‖ < R)
    (z : OuterDomain p R) :
    regularRadialHomotopy p R hR hcrit (0, z) =
      (regularValues p).restrictPreimage p.eval (outerStart p R hcrit z) := by
  apply Subtype.ext
  exact radialHomotopy_zero R (outerEval p R z)

noncomputable def liftedRadialHomotopy (p : ℂ[X]) (R : ℝ) (hR : 0 < R)
    (hcrit : ∀ z : ℂ, p.derivative.eval z = 0 → ‖p.eval z‖ < R) :
    C(I × OuterDomain p R, p.eval ⁻¹' regularValues p) :=
  (isCoveringMapOn_regularValues p).isCoveringMap_restrictPreimage.liftHomotopy
    (regularRadialHomotopy p R hR hcrit) (outerStart p R hcrit)
    (regularRadialHomotopy_zero p R hR hcrit)

noncomputable def outerRetraction (p : ℂ[X]) (R : ℝ) (hR : 0 < R)
    (hcrit : ∀ z : ℂ, p.derivative.eval z = 0 → ‖p.eval z‖ < R) :
    OuterDomain p R → ℂ :=
  fun z ↦ liftedRadialHomotopy p R hR hcrit (1, z)

theorem continuous_outerRetraction (p : ℂ[X]) (R : ℝ) (hR : 0 < R)
    (hcrit : ∀ z : ℂ, p.derivative.eval z = 0 → ‖p.eval z‖ < R) :
    Continuous (outerRetraction p R hR hcrit) := by
  exact continuous_subtype_val.comp
    ((liftedRadialHomotopy p R hR hcrit).continuous.comp
      (continuous_const.prodMk continuous_id))

theorem liftedRadialHomotopy_lifts (p : ℂ[X]) (R : ℝ) (hR : 0 < R)
    (hcrit : ∀ z : ℂ, p.derivative.eval z = 0 → ‖p.eval z‖ < R) :
    (regularValues p).restrictPreimage p.eval ∘
        liftedRadialHomotopy p R hR hcrit =
      regularRadialHomotopy p R hR hcrit := by
  exact
    (isCoveringMapOn_regularValues p).isCoveringMap_restrictPreimage.liftHomotopy_lifts
      (regularRadialHomotopy p R hR hcrit) (outerStart p R hcrit)
      (regularRadialHomotopy_zero p R hR hcrit)

theorem eval_outerRetraction (p : ℂ[X]) (R : ℝ) (hR : 0 < R)
    (hcrit : ∀ z : ℂ, p.derivative.eval z = 0 → ‖p.eval z‖ < R)
    (z : OuterDomain p R) :
    p.eval (outerRetraction p R hR hcrit z) =
      radialHomotopy R (1, outerEval p R z) := by
  have h :=
    congrFun (liftedRadialHomotopy_lifts p R hR hcrit) (1, z)
  exact congrArg Subtype.val h

theorem norm_eval_outerRetraction (p : ℂ[X]) (R : ℝ) (hR : 0 < R)
    (hcrit : ∀ z : ℂ, p.derivative.eval z = 0 → ‖p.eval z‖ < R)
    (z : OuterDomain p R) :
    ‖p.eval (outerRetraction p R hR hcrit z)‖ = R := by
  rw [eval_outerRetraction p R hR hcrit z]
  exact radialHomotopy_one_norm R hR (outerEval p R z)

theorem liftedRadialHomotopy_zero (p : ℂ[X]) (R : ℝ) (hR : 0 < R)
    (hcrit : ∀ z : ℂ, p.derivative.eval z = 0 → ‖p.eval z‖ < R)
    (z : OuterDomain p R) :
    liftedRadialHomotopy p R hR hcrit (0, z) = outerStart p R hcrit z := by
  exact
    (isCoveringMapOn_regularValues p).isCoveringMap_restrictPreimage.liftHomotopy_zero
      (regularRadialHomotopy p R hR hcrit) (outerStart p R hcrit)
      (regularRadialHomotopy_zero p R hR hcrit) z

theorem outerRetraction_of_norm_eq (p : ℂ[X]) (R : ℝ) (hR : 0 < R)
    (hcrit : ∀ z : ℂ, p.derivative.eval z = 0 → ‖p.eval z‖ < R)
    (z : OuterDomain p R) (hz : ‖p.eval (z : ℂ)‖ = R) :
    outerRetraction p R hR hcrit z = z := by
  let cov :=
    (isCoveringMapOn_regularValues p).isCoveringMap_restrictPreimage
  have hcont :
      Continuous fun t : I ↦ liftedRadialHomotopy p R hR hcrit (t, z) :=
    (liftedRadialHomotopy p R hR hcrit).continuous.comp
      (continuous_id.prodMk continuous_const)
  have hproj :
      ∀ t t' : I,
        (regularValues p).restrictPreimage p.eval
            (liftedRadialHomotopy p R hR hcrit (t, z)) =
          (regularValues p).restrictPreimage p.eval
            (liftedRadialHomotopy p R hR hcrit (t', z)) := by
    intro t t'
    rw [show
        (regularValues p).restrictPreimage p.eval
            (liftedRadialHomotopy p R hR hcrit (t, z)) =
          regularRadialHomotopy p R hR hcrit (t, z) from
        congrFun (liftedRadialHomotopy_lifts p R hR hcrit) (t, z)]
    rw [show
        (regularValues p).restrictPreimage p.eval
            (liftedRadialHomotopy p R hR hcrit (t', z)) =
          regularRadialHomotopy p R hR hcrit (t', z) from
        congrFun (liftedRadialHomotopy_lifts p R hR hcrit) (t', z)]
    apply Subtype.ext
    change radialHomotopy R (t, outerEval p R z) =
      radialHomotopy R (t', outerEval p R z)
    rw [radialHomotopy_of_norm_eq R hR t (outerEval p R z) hz,
      radialHomotopy_of_norm_eq R hR t' (outerEval p R z) hz]
  have hconst :
      liftedRadialHomotopy p R hR hcrit (1, z) =
        liftedRadialHomotopy p R hR hcrit (0, z) :=
    cov.const_of_comp hcont hproj 1 0
  calc
    outerRetraction p R hR hcrit z =
        (liftedRadialHomotopy p R hR hcrit (1, z) :
          p.eval ⁻¹' regularValues p) := rfl
    _ = liftedRadialHomotopy p R hR hcrit (0, z) :=
      congrArg Subtype.val hconst
    _ = outerStart p R hcrit z :=
      congrArg Subtype.val
        (liftedRadialHomotopy_zero p R hR hcrit z)
    _ = z := rfl

noncomputable def lemniscateRetraction (p : ℂ[X]) (R : ℝ) (hR : 0 < R)
    (hcrit : ∀ z : ℂ, p.derivative.eval z = 0 → ‖p.eval z‖ < R) :
    ℂ → ℂ :=
  fun z ↦
    if hz : ‖p.eval z‖ ≤ R then z
    else outerRetraction p R hR hcrit ⟨z, (lt_of_not_ge hz).le⟩

theorem lemniscateRetraction_of_mem (p : ℂ[X]) (R : ℝ) (hR : 0 < R)
    (hcrit : ∀ z : ℂ, p.derivative.eval z = 0 → ‖p.eval z‖ < R)
    {z : ℂ} (hz : ‖p.eval z‖ ≤ R) :
    lemniscateRetraction p R hR hcrit z = z := by
  simp [lemniscateRetraction, hz]

theorem lemniscateRetraction_eq_outer (p : ℂ[X]) (R : ℝ) (hR : 0 < R)
    (hcrit : ∀ z : ℂ, p.derivative.eval z = 0 → ‖p.eval z‖ < R)
    (z : OuterDomain p R) :
    lemniscateRetraction p R hR hcrit z =
      outerRetraction p R hR hcrit z := by
  rw [lemniscateRetraction]
  split_ifs with hz
  · exact (outerRetraction_of_norm_eq p R hR hcrit z
      (le_antisymm hz z.2)).symm
  · apply congrArg (outerRetraction p R hR hcrit)
    exact Subtype.ext rfl

theorem continuous_lemniscateRetraction (p : ℂ[X]) (R : ℝ) (hR : 0 < R)
    (hcrit : ∀ z : ℂ, p.derivative.eval z = 0 → ‖p.eval z‖ < R) :
    Continuous (lemniscateRetraction p R hR hcrit) := by
  let K : Set ℂ := {z : ℂ | ‖p.eval z‖ ≤ R}
  let L : Set ℂ := {z : ℂ | R ≤ ‖p.eval z‖}
  have hK : IsClosed K :=
    isClosed_le p.continuous.norm continuous_const
  have hL : IsClosed L :=
    isClosed_le continuous_const p.continuous.norm
  have hinner : ContinuousOn (lemniscateRetraction p R hR hcrit) K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq :
        (K.domRestrict (lemniscateRetraction p R hR hcrit)) =
          (fun z : K ↦ (z : ℂ)) := by
      funext z
      exact lemniscateRetraction_of_mem p R hR hcrit z.2
    rw [heq]
    exact continuous_subtype_val
  have houter : ContinuousOn (lemniscateRetraction p R hR hcrit) L := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq :
        (L.domRestrict (lemniscateRetraction p R hR hcrit)) =
          outerRetraction p R hR hcrit := by
      funext z
      exact lemniscateRetraction_eq_outer p R hR hcrit z
    rw [heq]
    exact continuous_outerRetraction p R hR hcrit
  rw [← continuousOn_univ]
  have hcover : K ∪ L = Set.univ := by
    ext z
    simp only [K, L, mem_union, mem_setOf_eq, mem_univ, iff_true]
    exact le_total ‖p.eval z‖ R
  rw [← hcover]
  exact hinner.union_of_isClosed houter hK hL

theorem image_lemniscateRetraction (p : ℂ[X]) (R : ℝ) (hR : 0 < R)
    (hcrit : ∀ z : ℂ, p.derivative.eval z = 0 → ‖p.eval z‖ < R) :
    lemniscateRetraction p R hR hcrit '' Set.univ =
      {z : ℂ | ‖p.eval z‖ ≤ R} := by
  apply Subset.antisymm
  · rintro z ⟨w, -, rfl⟩
    by_cases hw : ‖p.eval w‖ ≤ R
    · rw [lemniscateRetraction_of_mem p R hR hcrit hw]
      exact hw
    · rw [lemniscateRetraction_eq_outer p R hR hcrit
        ⟨w, (lt_of_not_ge hw).le⟩]
      exact (norm_eval_outerRetraction p R hR hcrit
        ⟨w, (lt_of_not_ge hw).le⟩).le
  · intro z hz
    exact ⟨z, mem_univ z,
      lemniscateRetraction_of_mem p R hR hcrit hz⟩

/-- A polynomial lemniscate is connected when every critical value is
strictly inside its defining disk. -/
theorem isConnected_lemniscate_of_criticalValue_lt (p : ℂ[X]) (R : ℝ)
    (hR : 0 < R)
    (hcrit : ∀ z : ℂ, p.derivative.eval z = 0 → ‖p.eval z‖ < R) :
    IsConnected {z : ℂ | ‖p.eval z‖ ≤ R} := by
  rw [← image_lemniscateRetraction p R hR hcrit]
  exact isConnected_univ.image (lemniscateRetraction p R hR hcrit)
    (continuous_lemniscateRetraction p R hR hcrit).continuousOn

theorem isClosed_lemniscate (p : ℂ[X]) (R : ℝ) :
    IsClosed {z : ℂ | ‖p.eval z‖ ≤ R} :=
  isClosed_le p.continuous.norm continuous_const

theorem isCompact_lemniscate (p : ℂ[X]) (R : ℝ) (hdegree : 0 < p.degree) :
    IsCompact {z : ℂ | ‖p.eval z‖ ≤ R} := by
  have heq :
      {z : ℂ | ‖p.eval z‖ ≤ R} =
        p.eval ⁻¹' Metric.closedBall (0 : ℂ) R := by
    ext z
    simp [Metric.mem_closedBall, dist_eq_norm]
  rw [heq]
  exact (p.isProperMap_eval hdegree).isCompact_preimage
    (isCompact_closedBall (0 : ℂ) R)

/-- The weak critical-value criterion follows by intersecting the connected
lemniscates at radii `R + 1/(n+1)`. -/
theorem isConnected_lemniscate_of_criticalValue_le (p : ℂ[X]) (R : ℝ)
    (hR : 0 < R) (hdegree : 0 < p.degree)
    (hcrit : ∀ z : ℂ, p.derivative.eval z = 0 → ‖p.eval z‖ ≤ R) :
    IsConnected {z : ℂ | ‖p.eval z‖ ≤ R} := by
  let K : ℕ → Set ℂ :=
    fun n ↦ {z : ℂ | ‖p.eval z‖ ≤ R + 1 / (n + 1 : ℝ)}
  have hdecr : ∀ n : ℕ, K (n + 1) ⊆ K n := by
    intro n z hz
    change ‖p.eval z‖ ≤ R + 1 / ((n + 1 : ℕ) + 1 : ℝ) at hz
    change ‖p.eval z‖ ≤ R + 1 / (n + 1 : ℝ)
    have hfrac :
        1 / ((n + 1 : ℕ) + 1 : ℝ) ≤ 1 / (n + 1 : ℝ) := by
      apply one_div_le_one_div_of_le
      · positivity
      · norm_num
    linarith
  have hconn : ∀ n : ℕ, IsConnected (K n) := by
    intro n
    apply isConnected_lemniscate_of_criticalValue_lt p
    · have : 0 < 1 / (n + 1 : ℝ) := by positivity
      linarith
    · intro z hz
      have hzle := hcrit z hz
      have hpos : 0 < 1 / (n + 1 : ℝ) := by positivity
      linarith
  have hcompact : IsCompact (K 0) := by
    simpa [K] using
      (isCompact_lemniscate p (R + 1 / (0 + 1 : ℝ)) hdegree)
  have hclosed : ∀ n : ℕ, IsClosed (K n) := by
    intro n
    simpa [K] using
      (isClosed_lemniscate p (R + 1 / (n + 1 : ℝ)))
  have hintersection :
      (⋂ n : ℕ, K n) = {z : ℂ | ‖p.eval z‖ ≤ R} := by
    ext z
    simp only [mem_iInter, K, mem_setOf_eq]
    constructor
    · intro hz
      by_contra hle
      have hdelta : 0 < ‖p.eval z‖ - R :=
        sub_pos.mpr (lt_of_not_ge hle)
      obtain ⟨n : ℕ, hn⟩ :=
        exists_nat_gt (1 / (‖p.eval z‖ - R))
      have hn' :
          1 < (n : ℝ) * (‖p.eval z‖ - R) := by
        exact (div_lt_iff₀ hdelta).mp hn
      have hden : 0 < (n + 1 : ℝ) := by positivity
      have hone :
          1 / (n + 1 : ℝ) < ‖p.eval z‖ - R := by
        rw [div_lt_iff₀ hden]
        nlinarith
      have hzn := hz n
      linarith
    · intro hz n
      have hnonneg : 0 ≤ 1 / (n + 1 : ℝ) := by positivity
      linarith
  rw [← hintersection]
  exact Submission.Seed.MandelbrotConnected.Topology.isConnected_iInter_of_sequence
    K hdecr hconn hcompact hclosed

end Submission.Seed.MandelbrotConnected.Lemniscate
