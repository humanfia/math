-- Adapted from o046/x0235, commit e16d62d, Submission/Obl/Piccirillo__braidRibbonSurface/PiercingCharts.lean.
import Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion.PiercingArcs
import Submission.Lib.TraceGluing

namespace Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion

open Set Function Filter Topology Metric LeanEval.KnotTheory Submission.Lib.RibbonSurface
open scoped ContDiff Topology

/-- Extend an immersed plane arc germ in the transverse direction. -/
private theorem arc_chart {a : ℝ → Plane} (sa : ContDiff ℝ ∞ a) (nz : deriv a 0 ≠ 0) :
    ∃ Q : Plane → Plane, ContDiff ℝ ∞ Q ∧ Injective (fderiv ℝ Q 0) ∧ ∀ s, Q (0,s) = a s := by
  obtain ⟨L,hL⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ)
    (show ((0,1) : Plane) ≠ 0 by simp) nz
  let Q (p : Plane) := L (p.1,0) + a p.2
  let D₁ := (L.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ ℝ ℝ)).comp
    (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have d₁ : HasFDerivAt (fun p : Plane => L (p.1,0)) D₁ 0 := D₁.hasFDerivAt
  have d₂ := ((sa.differentiable (by decide) (0 : Plane).2).hasDerivAt.hasFDerivAt.comp
    (0 : Plane) (hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : Plane))))
  have eq : fderiv ℝ Q 0 = L.toContinuousLinearMap := by
    rw [show fderiv ℝ Q 0 = _ from (d₁.add d₂).fderiv]
    apply ContinuousLinearMap.ext
    intro p
    change L (p.1,0) + p.2 • deriv a 0 = L p
    rw [← hL, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  exact ⟨Q,(L.contDiff.comp (contDiff_fst.prodMk contDiff_const)).add (sa.comp contDiff_snd),
    eq ▸ L.injective,fun s => by simp [Q]⟩

/-- Simultaneously restrict finitely many full-rank chart germs with different
centers to a common closed square. Their images can be confined to specified
open sets. -/
private theorem disjoint_charts {m : ℕ} {Q : Fin m → Plane → Plane}
    (hQ : ∀ i, ContDiff ℝ ∞ (Q i)) (reg : ∀ i, Injective (fderiv ℝ (Q i) 0))
    (centers : Injective fun i => Q i 0)
    {O : Set Plane} (oO : IsOpen O) (inside : ∀ i, Q i 0 ∈ O) :
    ∃ r > 0, (∀ i, ∀ p ∈ closedBall (0 : Plane) r,
      Q i p ∈ O ∧ Injective (fderiv ℝ (Q i) p)) ∧
      ∀ i j, ∀ p ∈ closedBall (0 : Plane) r, ∀ q ∈ closedBall (0 : Plane) r,
        Q i p = Q j q → i = j ∧ p = q := by
  have rangeReg (i : Fin m) : ∀ᶠ p in 𝓝 (0 : Plane),
      Q i p ∈ O ∧ Injective (fderiv ℝ (Q i) p) :=
    (((hQ i).continuous.continuousAt).eventually (oO.mem_nhds (inside i))).and
      ((ContinuousLinearMap.isOpen_injective.preimage ((hQ i).continuous_fderiv (by decide))).mem_nhds (reg i))
  have separate (i j : Fin m) : ∀ᶠ z : Plane × Plane in 𝓝 (0,0),
      Q i z.1 = Q j z.2 → i = j ∧ z.1 = z.2 := by
    by_cases h : i = j
    · subst j
      obtain ⟨L,_,inv⟩ := Submission.Lib.TraceGluing.local_left_inverse (hQ i).contDiffAt (reg i)
      filter_upwards [(continuous_fst.continuousAt (x := ((0:Plane),(0:Plane)))).eventually inv,
        (continuous_snd.continuousAt (x := ((0:Plane),(0:Plane)))).eventually inv] with z h₁ h₂
      exact fun eq => ⟨rfl,h₁.symm.trans ((congrArg L eq).trans h₂)⟩
    · have ne : Q i 0 ≠ Q j 0 := fun e => h (centers e)
      have hn : ∀ᶠ z : Plane × Plane in 𝓝 (0,0), Q i z.1 ≠ Q j z.2 :=
        (isOpen_ne_fun ((hQ i).continuous.comp continuous_fst) ((hQ j).continuous.comp continuous_snd)
        |>.mem_nhds (x := ((0:Plane),(0:Plane))) ne)
      exact hn.mono fun _ hne eq => (hne eq).elim
  obtain ⟨r,hr,hrB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (eventually_all.mpr rangeReg)
  obtain ⟨s,hs,hsB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (eventually_all.mpr fun i => eventually_all.mpr (separate i))
  refine ⟨min r s,lt_min hr hs, fun i p hp => hrB (closedBall_subset_closedBall (min_le_left ..) hp) i,?_⟩
  intro i j p hp q hq he
  apply hsB (a := (p,q)) _ i j he
  rw [mem_closedBall,Prod.dist_eq,max_le_iff]
  exact ⟨hp.trans (min_le_right ..),hq.trans (min_le_right ..)⟩

/-- Local charts for the intersections of an old surface with a thin new band.
The second band coordinate is the full transverse width, and the central
lines of the chart pairs give all mixed double points. -/
theorem paired_piercing_charts {K O : Set Plane} {J : Set ℝ}
    (hK : IsCompact K) (hJ : IsCompact J) (hO : IsOpen O)
    {f B : Plane → R3} (hf : ContDiff ℝ ∞ f) (hB : ContDiff ℝ ∞ B)
    (core : InjOn (fun t => B (t,0)) J)
    (single : ∀ x ∈ K, ∀ y ∈ K, ∀ t ∈ J, f x = B (t,0) → f y = B (t,0) → x = y)
    (reg : ∀ x ∈ K, ∀ t ∈ J, f x = B (t,0) →
      x ∈ interior K ∩ O ∧ t ∈ interior J ∧
      Bijective (fderiv ℝ (fun p : Plane × ℝ => f p.1 - B (p.2,0)) (x,t)) ∧
      Injective (fderiv ℝ B (t,0))) :
    ∃ (m : ℕ) (ε : ℝ) (Q R : Fin m → Plane → Plane), 0 < ε ∧
      (∀ i, ContDiff ℝ ∞ (Q i) ∧ ContDiff ℝ ∞ (R i)) ∧
      (∀ i, ∀ p ∈ closedBall (0 : Plane) ε, Q i p ∈ interior K ∩ O ∧ (R i p).1 ∈ interior J ∧
        (R i p).2 = p.2 ∧ Injective (fderiv ℝ (Q i) p) ∧ Injective (fderiv ℝ (R i) p)) ∧
      (∀ i j, ∀ p ∈ closedBall (0 : Plane) ε, ∀ q ∈ closedBall (0 : Plane) ε,
        Q i p = Q j q ∨ R i p = R j q → i = j ∧ p = q) ∧
      ∀ s ∈ Icc (-ε) ε, ∀ x ∈ K, ∀ t ∈ J,
        f x = B (t,s) ↔ ∃ i, Q i (0,s) = x ∧ R i (0,s) = (t,s) := by
  obtain ⟨m,a,b,smooth,covers⟩ := piercing_arcs hK hJ hf hB (fun x hx t ht he =>
    ⟨(reg x hx t ht he).1.1,(reg x hx t ht he).2⟩)
  choose Q sQ dQ axis using fun i => arc_chart (smooth i).1 (smooth i).2.2
  let R (i : Fin m) (p : Plane) : Plane := (p.1 + b i p.2,p.2)
  have sR (i : Fin m) : ContDiff ℝ ∞ (R i) :=
    (contDiff_fst.add ((smooth i).2.1.comp contDiff_snd)).prodMk contDiff_snd
  have axisR (i : Fin m) (s : ℝ) : R i (0,s) = (b i s,s) := by simp [R]
  have dR (i : Fin m) : Injective (fderiv ℝ (R i) 0) := by
    let S (p : Plane) : Plane := (p.1 - b i p.2,p.2)
    have sS : ContDiff ℝ ∞ S := (contDiff_fst.sub ((smooth i).2.1.comp contDiff_snd)).prodMk contDiff_snd
    have eq : S ∘ R i = id := by ext p <;> simp [S,R]
    have der := ((sS.differentiable (by decide) (R i 0)).hasFDerivAt.comp 0
      ((sR i).differentiable (by decide) 0).hasFDerivAt).fderiv
    rw [eq, fderiv_id] at der
    intro p q he
    change ContinuousLinearMap.id ℝ Plane p = ContinuousLinearMap.id ℝ Plane q
    rw [der]
    exact congrArg (fderiv ℝ S (R i 0)) he
  have at0 := covers.self_of_nhds
  have mid (i : Fin m) := at0.mapsTo (mem_univ i)
  have centerQ : Injective fun i => Q i 0 := by
    intro i j eq
    change Q i (0,0) = Q j (0,0) at eq
    rw [axis,axis] at eq
    apply at0.injOn (mem_univ i) (mem_univ j)
    have e := (mid i).2.symm.trans ((congrArg f eq).trans (mid j).2)
    exact Prod.ext eq (core (mid i).1.2 (mid j).1.2 e)
  have centerR : Injective fun i => R i 0 := by
    intro i j eq
    have e : b i 0 = b j 0 := by simpa [R] using congrArg Prod.fst eq
    apply at0.injOn (mem_univ i) (mem_univ j)
    exact Prod.ext (single _ (mid i).1.1 _ (mid j).1.1 _ (mid i).1.2 (mid i).2
      (e ▸ (mid j).2)) e
  obtain ⟨r,hr,qr,qinj⟩ := disjoint_charts sQ dQ centerQ (isOpen_interior.inter hO)
    (fun i => (axis i 0) ▸ (reg _ (mid i).1.1 _ (mid i).1.2 (mid i).2).1)
  obtain ⟨u,hu,ru,rinj⟩ := disjoint_charts sR dR centerR (isOpen_interior.preimage continuous_fst)
    (fun i => by simpa [R] using (reg _ (mid i).1.1 _ (mid i).1.2 (mid i).2).2.1)
  obtain ⟨v,hv,vB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp covers
  let ε := min (min r u) v
  have leR : ε ≤ r := (min_le_left ..).trans (min_le_left ..)
  have leU : ε ≤ u := (min_le_left ..).trans (min_le_right ..)
  refine ⟨m,ε,Q,R,lt_min (lt_min hr hu) hv,fun i => ⟨sQ i,sR i⟩,?_,?_,?_⟩
  · intro i p hp
    obtain ⟨h₁,h₂⟩ := qr i p (closedBall_subset_closedBall leR hp)
    obtain ⟨h₃,h₄⟩ := ru i p (closedBall_subset_closedBall leU hp)
    exact ⟨h₁,h₃,rfl,h₂,h₄⟩
  · intro i j p hp q hq
    exact fun h => h.elim (qinj i j p (closedBall_subset_closedBall leR hp) q (closedBall_subset_closedBall leR hq))
      (rinj i j p (closedBall_subset_closedBall leU hp) q (closedBall_subset_closedBall leU hq))
  · intro s hs x hx t ht
    have sv : s ∈ closedBall (0 : ℝ) v := by
      rw [mem_closedBall, Real.dist_eq, sub_zero]
      exact (abs_le.mpr hs).trans (min_le_right ..)
    have marks := vB sv
    constructor
    · intro eq
      obtain ⟨i,_,hi⟩ := marks.surjOn (a := (x,t)) ⟨⟨hx,ht⟩,eq⟩
      exact ⟨i,(axis i s).trans (congrArg Prod.fst hi),
        (axisR i s).trans (Prod.ext (congrArg Prod.snd hi) rfl)⟩
    · rintro ⟨i,hi,hi'⟩
      rw [axis] at hi
      rw [axisR] at hi'
      have hb : b i s = t := congrArg Prod.fst hi'
      exact hi ▸ hb ▸ (marks.mapsTo (mem_univ i)).2

end Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion
