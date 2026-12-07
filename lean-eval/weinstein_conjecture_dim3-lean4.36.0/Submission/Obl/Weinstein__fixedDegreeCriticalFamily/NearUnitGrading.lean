import Submission.Obl.Weinstein__fixedDegreeCriticalFamily.GaugeGrading
import Submission.Obl.Weinstein__fixedDegreeCriticalFamily.FamilyReduction
import Submission.Obl.Weinstein__fixedDegreeCriticalFamily.NearUnitGap

/-! # Reduction of the fixed grading deficit to transport of spectral bands -/

namespace Submission.Obl.Weinstein__fixedDegreeCriticalFamily

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Set SpectralWindows NearUnit
open scoped Manifold ContDiff

noncomputable section

namespace WindowData

/-- With a single empty window throughout an interval, all choices of
subdivision and cutoff give index zero. -/
theorem index_zero_of_empty {p : ℝ → WindowData} (h : Transport p) {d : ℤ} (hd : HasIndex p d)
    {w : ℝ} (hw : ∀ x ∈ Icc (0:ℝ) 1, (p x).gap w ∧ (p x).rank w = 0) : d = 0 := by
  obtain ⟨P,rfl⟩ := hd
  have hnode (j : Fin (P.n+1)) : P.node j ∈ Icc (0:ℝ) 1 :=
    ⟨P.first.symm.le.trans (P.mono (Fin.zero_le j)), (P.mono (Fin.le_last j)).trans P.last.le⟩
  apply Finset.sum_eq_zero
  intro j _
  let a := P.node j.castSucc
  let b := P.node j.succ
  have hab : a ≤ b := P.mono j.castSucc_le_succ
  have hval := h a b (P.width j) w hab fun t ht =>
    ⟨P.gaps j t ht,(hw t ⟨(hnode _).1.trans ht.1,ht.2.trans (hnode _).2⟩).1⟩
  exact hval.trans (by change (p b).rank w - (p a).rank w = 0; rw [(hw b (hnode _)).2, (hw a (hnode _)).2, sub_self])

theorem RegularSquare.index_iff_of_empty_top {F : ℝ → ℝ → WindowData} (h : RegularSquare F)
    (bottom : ∀ x ∈ Icc (0:ℝ) 1, ∀ w, (F x 0).rank w = (F 0 0).rank w)
    (top : ∃ w, ∀ x ∈ Icc (0:ℝ) 1, (F x 1).gap w ∧ (F x 1).rank w = 0) (d : ℤ) :
    HasIndex (F 0) d ↔ HasIndex (F 1) d := by
  obtain ⟨b,t,l,r,⟨B,rfl⟩,ht,hl,hr,heq⟩ := h.indices
  have hb : B.index (fun x => (F x 0).rank) = 0 := index_zero_of_constant B bottom
  obtain ⟨w,hw⟩ := top
  have hz := index_zero_of_empty (h.horizontal 1 (right_mem_Icc.mpr zero_le_one)) ht hw
  rw [hb,hz,sub_self] at heq
  have eq := sub_eq_zero.mp heq.symm
  have hleft := h.vertical 0 (left_mem_Icc.mpr zero_le_one)
  have hright := h.vertical 1 (right_mem_Icc.mpr zero_le_one)
  exact ⟨fun m => ((index_eq hleft m hl).trans eq.symm).symm ▸ hr,
    fun m => ((index_eq hright m hr).trans eq).symm ▸ hl⟩

end WindowData

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

theorem windowRank_zero_of_inGap (r : ℝ) (u : Configuration I M) (t w : ℝ)
    (h : ∀ ev ∈ Ico 0 w, inGap g r u t ev) : windowRank g r u t w = 0 := by
  have hz : Submodule.span ℝ {v | ∃ ev ∈ Ico 0 w, Eigen g r u t ev v} = ⊥ := by
    apply Submodule.span_eq_bot.mpr
    rintro v ⟨ev,hev,hv⟩
    exact h ev hev v hv
  exact (congrArg (fun V : Submodule ℝ (M → Variation) => Module.finrank ℝ V) hz).trans (by simp)

/-- The two-parameter Hessian compares the actual solution at scale s with
the zero-connection contact spinor at one fixed scale k. At its top edge the
effective mass runs from k to s. -/
def nearUnitSquare (σ : M → Spinor) (k s : ℝ) (u : Configuration I M) (x y : ℝ) : WindowData :=
  hessianWindow g (s^2) (interpolate σ u x) (y*((1-x)*(k/s)+x))

/-- Data needed from the compact-resolvent spectral theory, confined to the
two specific smooth coefficient families used in this comparison. -/
structure NearUnitTransport : Prop where
  gauge : ∀ (r : ℝ) (u : Configuration I M), ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor →
    ∀ (q : M → ℂ) (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q), (∀ x, q x * star (q x) = 1) →
      WindowData.RegularSquare (gaugeSquareWindow g hq r u)
  compare : ∀ (σ : M → Spinor), ContactLift g σ → ∀ (k s : ℝ) (u : Configuration I M),
    0 < k → k ≤ s → ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor →
      WindowData.RegularSquare (nearUnitSquare g σ k s u)

theorem nearUnitSquare_edges (σ : M → Spinor) {k s : ℝ} (hk : 0 < k) (hks : k ≤ s)
    (u ref : Configuration I M) :
    nearUnitSquare g σ k s u 0 = hessianWindow g (k^2) (interpolate σ ref 0) ∧
    nearUnitSquare g σ k s u 1 = hessianWindow g (s^2) u := by
  have hs := hk.trans_le hks
  have hsqrt {a : ℝ} (ha : 0 ≤ a) : Real.sqrt (2*a^2) = Real.sqrt 2 * a := by
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (2:ℝ)), Real.sqrt_sq ha]
  constructor
  · funext y
    rw [nearUnitSquare, interpolate_zero_independent σ u ref]
    apply hessianWindow_rescale
    · intro x j
      change _*(0*_) = y*(0*_)
      simp
    · intro x
      congr 1
      rw [hsqrt hs.le, hsqrt hk.le]
      field_simp
      ring
  · funext y
    simp [nearUnitSquare]

/-- On the rescaled rectangle the reference edge is constant and the
terminal edge has a single empty window, uniformly over the interpolation. -/
theorem nearUnitSquare_empty_top (σ : M → Spinor) {k s C : ℝ} (hk : 0 < k)
    (hks : k ≤ s) (hC : 2+C < k) (u : Configuration I M)
    (hgap : ∀ x ∈ Icc (0:ℝ) 1, ∀ t ≥ (0:ℝ), ∀ ev : ℝ, 2*|ev|+C < t*s →
      inGap g (s^2) (interpolate σ u x) t ev) :
    (∀ x w, (nearUnitSquare g σ k s u x 0).rank w = (nearUnitSquare g σ k s u 0 0).rank w) ∧
    (∀ x ∈ Icc (0:ℝ) 1, (nearUnitSquare g σ k s u x 1).gap 1 ∧
      (nearUnitSquare g σ k s u x 1).rank 1 = 0) := by
  refine ⟨?_, ?_⟩
  · intro x w
    apply congrArg (fun W : WindowData => W.rank w)
    apply hessianWindow_rescale <;> intro <;> simp
  · intro x hx
    let t := (1-x)*(k/s)+x
    have hs := hk.trans_le hks
    have ht : 0 ≤ t := add_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) (div_nonneg hk.le hs.le)) hx.1
    have heq : t*s = (1-x)*k + x*s := by dsimp [t]; field_simp
    have hbig : k ≤ t*s := by rw [heq]; nlinarith only [mul_nonneg hx.1 (sub_nonneg.mpr hks)]
    have hsmall (ev : ℝ) (hev : |ev| ≤ 1) : inGap g (s^2) (interpolate σ u x) t ev :=
      hgap x hx t ht ev (by linarith)
    change (0 < (1:ℝ) ∧ inGap _ _ _ (1*t) 1 ∧ inGap _ _ _ (1*t) (-1)) ∧
      (windowRank g (s^2) (interpolate σ u x) (1*t) 1 : ℤ) = 0
    rw [one_mul]
    refine ⟨⟨zero_lt_one,hsmall _ (by norm_num),hsmall _ (by norm_num)⟩,?_⟩
    exact_mod_cast windowRank_zero_of_inGap g (s^2) (interpolate σ u x) t 1 fun ev hev =>
      hsmall ev ((abs_of_nonneg hev.1).trans_le hev.2.le)

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [Nonempty M]
  [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [BorelSpace M]
  {da : TwoForm I (M := M)} {R : (x : M) → TangentSpace I x}

/-- A smooth lift need only be used in the topologically trivial case.
Every near-unit solution then has one fixed reference degree, regardless of
its scale or the winding of its aligning phase. -/
theorem gradingDeficit_of_spectral_transport (h : OneForm I (M := M))
    (ha : IsContactForm3 I a da) (hR : IsReebVectorField I a da R)
    (hc : ∀ i : Fin c.size, ∃ τ > (0 : ℝ), ReebChart I R τ (c.chart i))
    (transport : NearUnitTransport g) : GradingDeficit g h := by
  classical
  by_cases lifts : ∃ σ, ContactLift g σ
  swap
  · refine ⟨0,1,0,by norm_num,?_⟩
    intro r u d _ hu _ _
    by_contra! hnear
    exact lifts (exists_contact_lift g u hu.1 (fun x => ne_of_gt (by simpa using hnear x)))
  obtain ⟨σ,lift⟩ := lifts
  have hσ := lift.smooth
  obtain ⟨U,L,hL,bounds⟩ := Submission.Lib.FramedWeitzenbock.framed_spinor_bounds g h
  obtain ⟨δ,S,C,hδ,_,hS,hC,gap⟩ := near_unit_homotopy_gap g h ha hR hc hL lift
  let k := max S (3+C)
  have hk : 0 < k := (zero_lt_one.trans_le hS).trans_le (le_max_left ..)
  have hCk : 2+C < k := lt_of_lt_of_le (by linarith : 2+C < 3+C) (le_max_right ..)
  let seed : Configuration I M := ⟨a,da,σ⟩
  have regular := transport.compare σ lift k k seed hk le_rfl hσ
  obtain ⟨_,_,d₀,_,_,_,href,_,_⟩ := regular.indices
  have hedge := (nearUnitSquare_edges g σ hk le_rfl seed seed).1
  have huniq := regular.vertical 0 (left_mem_Icc.mpr zero_le_one)
  rw [hedge] at href huniq
  refine ⟨d₀.natAbs,δ,max U (k^2),hδ,?_⟩
  intro r u d hr hu hd hlarge
  by_contra! hnear
  have hkr : k^2 ≤ r := (le_max_right ..).trans hr
  have hr₀ := (sq_nonneg k).trans hkr
  let s := Real.sqrt r
  have hs : s^2 = r := Real.sq_sqrt hr₀
  have hks : k ≤ s := (Real.le_sqrt hk.le hr₀).mpr hkr
  have hus : Solves g h (s^2) u := hs ▸ hu
  have hpt := bounds r u ((le_max_left ..).trans hr) hu
  obtain ⟨q,hq,h1,hgap⟩ := gap s u ((le_max_left ..).trans hks) hus (hs ▸ hpt)
    (fun x => (hnear x).le)
  let u' := gaugeChange hq u
  have dg : HasGrading g (s^2) u' d :=
    (hasGrading_gaugeChange g hq h1 (s^2) u (transport.gauge _ _ hu.1 q hq h1) d).mpr (hs ▸ hd)
  have hc' := transport.compare σ lift k s u' hk hks (solves_gaugeChange g hq h1 hus).1
  obtain ⟨base,top⟩ := nearUnitSquare_empty_top g σ hk hks hCk u' hgap
  have cmp := hc'.index_iff_of_empty_top (fun x _ => base x) ⟨1,top⟩ d
  obtain ⟨left,right⟩ := nearUnitSquare_edges g σ hk hks u' seed
  rw [left,right] at cmp
  have d_eq := WindowData.index_eq huniq (cmp.mpr ((hasGrading_iff_windowIndex g _ _ _).mp dg)) href
  rw [d_eq,Int.natCast_natAbs] at hlarge
  exact lt_irrefl _ hlarge

end
end Submission.Obl.Weinstein__fixedDegreeCriticalFamily
