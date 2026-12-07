import Submission.Lib.MarkedSuperlevels.Extension
import Submission.Lib.CompactChartMotion
import Submission.Lib.PolygonMotion

/-! Smooth ambient extensions of displacements prescribed on periodic curves. -/

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Function Filter Metric LeanEval.KnotTheory
open scoped Topology ContDiff NNReal

noncomputable section

private abbrev turn := 2 * Real.pi

private theorem arc_readout (J : Knot) (a b : ℝ) (len : b < a + turn) :
    ∃ X : R3 → ℝ, ContDiff ℝ ∞ X ∧ LeftInvOn X J.curve (Icc a b) := by
  apply Submission.Lib.MarkedSuperlevels.compact_left_inverse J.smooth (isCompact_Icc (a := a) (b := b))
  · have inj : InjOn J.curve (Ico a (a+turn)) :=
      Submission.Lib.PolygonMotion.injOn_shift (mul_pos two_pos Real.pi_pos) J.periodic J.injOn a
    apply inj.mono
    intro x hx
    exact ⟨hx.1,hx.2.trans_lt len⟩
  · intro x _ y z eq
    simpa only [fderiv_eq_smul_deriv, smul_left_inj (J.immersion x)] using eq

/-- Two smooth ambient real clocks recover any periodic data on a knot.
The cutoff chooses a valid clock wherever either chart wraps around. -/
theorem smooth_clock_cover (J : Knot) :
    ∃ X Y β : R3 → ℝ, ContDiff ℝ ∞ X ∧ ContDiff ℝ ∞ Y ∧ ContDiff ℝ ∞ β ∧
      ∀ (v : ℝ → R3), Periodic v turn → ∀ s : ℝ, let x := J.curve s
        β x • v (X x) + (1-β x) • v (Y x) = v s := by
  let p := turn
  have pos : 0 < p := mul_pos two_pos Real.pi_pos
  obtain ⟨X,sX,rX⟩ := arc_readout J (-p/3) (p/3) (by change _ < _ + p; linarith)
  obtain ⟨Y,sY,rY⟩ := arc_readout J (p/6) (5*p/6) (by change _ < _ + p; linarith)
  let front := J.curve '' Icc (-p/6) (p/6)
  let back := J.curve '' Icc (p/3) (2*p/3)
  have closedF : IsClosed front := (isCompact_Icc.image J.smooth.continuous).isClosed
  have closedB : IsClosed back := (isCompact_Icc.image J.smooth.continuous).isClosed
  have sub : front ⊆ backᶜ := by
    rintro _ ⟨s,hs,rfl⟩ ⟨u,hu,eq⟩
    have inj : InjOn J.curve (Ico (-p/6) (-p/6+p)) := Submission.Lib.PolygonMotion.injOn_shift pos J.periodic J.injOn (-p/6)
    have h := inj (x₁ := u) (x₂ := s)
      ⟨by linarith [hu.1],by linarith [hu.2]⟩ ⟨hs.1,by linarith [hs.2]⟩ eq
    linarith [hs.2,hu.1]
  obtain ⟨β,sβ,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    closedB.isOpen_compl closedF sub
  refine ⟨X,Y,β,sX,sY,sβ,?_⟩
  intro v per s
  have pair : Periodic (fun t => (J.curve t,v t)) p := fun t => Prod.ext (J.periodic t) (per t)
  obtain ⟨z,hz,heq⟩ := pair.exists_mem_Ico pos s (-p/3)
  obtain ⟨ej,ev⟩ := Prod.mk.inj heq
  dsimp only
  rw [ej,ev]
  have xy : z ∈ Icc (-p/3) (p/3) ∨ J.curve z ∈ back := by
    rcases le_total z (p/3) with h | h
    · exact Or.inl ⟨hz.1,h⟩
    · exact Or.inr ⟨z,⟨h,by linarith [hz.2]⟩,rfl⟩
  have yz : v (Y (J.curve z)) = v z ∨ J.curve z ∈ front := by
    by_cases h : z < -p/6
    · have mem : z+p ∈ Icc (p/6) (5*p/6) := ⟨by linarith [hz.1],by linarith⟩
      exact Or.inl (by rw [← J.periodic z,rY mem,per z])
    by_cases h' : p/6 < z
    · exact Or.inl (congrArg v (rY ⟨h'.le,by linarith [hz.2]⟩))
    · exact Or.inr ⟨z,⟨le_of_not_gt h,le_of_not_gt h'⟩,rfl⟩
  rcases xy with h | h
  · rw [rX h]
    rcases yz with eq | f
    · rw [eq,← add_smul]; simp
    · simp [(one _).mp f]
  · have bz : β (J.curve z) = 0 := notMem_support.mp (supp ▸ (fun hd => hd h))
    rcases yz with eq | f
    · simp [bz,eq]
    · exact (sub f h).elim


variable {A : Type*} [TopologicalSpace A]

/-- Smooth spatial slices with continuous dependence of the spatial first jet.
No differentiability in the time parameter is needed for this condition. -/
structure SmoothSlices (F : A → R3 → R3) : Prop where
  smooth : ∀ t, ContDiff ℝ ∞ (F t)
  value : Continuous (uncurry F)
  derivative : Continuous (fun p : A × R3 => fderiv ℝ (F p.1) p.2)

private theorem SmoothSlices.weight {F : A → R3 → R3} (h : SmoothSlices F)
    (b : R3 → ℝ) (hb : ContDiff ℝ ∞ b) : SmoothSlices (fun t x => b x • F t x) := by
  refine ⟨fun t => hb.smul (h.smooth t), (hb.continuous.comp continuous_snd).smul h.value,?_⟩
  simp_rw [fderiv_fun_smul (hb.differentiable (by simp) _) ((h.smooth _).differentiable (by simp) _)]
  apply Continuous.add ((hb.continuous.comp continuous_snd).smul h.derivative)
  let B := ContinuousLinearMap.smulRightL ℝ R3 R3
  exact (B.continuous.comp ((hb.continuous_fderiv (by simp)).comp continuous_snd)).clm_apply h.value

private theorem SmoothSlices.add {F G : A → R3 → R3} (h : SmoothSlices F) (g : SmoothSlices G) :
    SmoothSlices (fun t x => F t x + G t x) := by
  refine ⟨fun t => (h.smooth t).add (g.smooth t),h.value.add g.value,?_⟩
  simp_rw [fderiv_fun_add ((h.smooth _).differentiable (by simp) _) ((g.smooth _).differentiable (by simp) _)]
  exact h.derivative.add g.derivative

private theorem SmoothSlices.sub_base {F : A → R3 → R3} (h : SmoothSlices F) (a : A) :
    SmoothSlices (fun t x => F t x - F a x) := by
  refine ⟨fun t => (h.smooth t).sub (h.smooth a),h.value.sub ((h.smooth a).continuous.comp continuous_snd),?_⟩
  simp_rw [fderiv_fun_sub ((h.smooth _).differentiable (by simp) _) ((h.smooth a).differentiable (by simp) _)]
  exact h.derivative.sub ((h.smooth a).continuous_fderiv (by simp) |>.comp continuous_snd)

private theorem read_family (J : A → Knot) (X : R3 → ℝ) (sX : ContDiff ℝ ∞ X)
    (hc : Continuous (fun p : A × ℝ => (J p.1).curve p.2))
    (hd : Continuous (fun p : A × ℝ => deriv (J p.1).curve p.2)) :
    SmoothSlices (fun t => (J t).curve ∘ X) := by
  let P (z : A × R3) := (z.1,X z.2)
  have cP : Continuous P := continuous_fst.prodMk (sX.continuous.comp continuous_snd)
  refine ⟨fun t => (J t).smooth.comp sX, hc.comp cP,?_⟩
  have der (t : A) (x : R3) := (((J t).smooth.differentiable (by simp) (X x)).hasDerivAt.hasFDerivAt.comp
    x ((sX.differentiable (by simp) x).hasFDerivAt)).fderiv
  simp_rw [der]
  let B := ContinuousLinearMap.smulRightL ℝ ℝ R3 (ContinuousLinearMap.id ℝ ℝ)
  exact (B.continuous.comp (hd.comp cP)).clm_comp ((sX.continuous_fderiv (by simp)).comp continuous_snd)

theorem compact_knot_range (J : Knot) : IsCompact (range J.curve) := by
  rw [← Periodic.image_Icc J.periodic (mul_pos two_pos Real.pi_pos) 0]
  exact isCompact_Icc.image J.smooth.continuous

/-- Extend every displacement from a fixed time slice of a knot family to
a common compact subset of a prescribed open region. -/
theorem extend_knot_displacements (J : A → Knot) (a : A)
    (hc : Continuous (fun p : A × ℝ => (J p.1).curve p.2))
    (hd : Continuous (fun p : A × ℝ => deriv (J p.1).curve p.2))
    {O : Set R3} (ho : IsOpen O) (hin : range (J a).curve ⊆ O) :
    ∃ (D : A → R3 → R3) (K : Set R3), SmoothSlices D ∧ IsCompact K ∧ K ⊆ O ∧
      (∀ t, EqOn (D t) 0 Kᶜ) ∧ (∀ x, D a x = 0) ∧
      ∀ t s, D t ((J a).curve s) = (J t).curve s - (J a).curve s := by
  obtain ⟨X,Y,β,sX,sY,sβ,read⟩ := smooth_clock_cover (J a)
  let R (t : A) (x : R3) := β x • (J t).curve (X x) + (1-β x) • (J t).curve (Y x)
  have sr : SmoothSlices R := ((read_family J X sX hc hd).weight β sβ).add
    ((read_family J Y sY hc hd).weight _ (contDiff_const.sub sβ))
  have action (t : A) (s : ℝ) : R t ((J a).curve s) = (J t).curve s :=
    read (J t).curve (J t).periodic s
  obtain ⟨K,hK,inK,KO⟩ := exists_compact_between (compact_knot_range (J a)) ho hin
  obtain ⟨b,sb,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior (compact_knot_range (J a)).isClosed inK
  refine ⟨_,K,(sr.sub_base a).weight b sb,hK,KO,?_,by simp,?_⟩
  · intro t x hx
    have bx : b x = 0 := notMem_support.mp (supp ▸ (fun h => hx (interior_subset h)))
    simp [bx]
  · intro t s
    simp [(one _).mp (mem_range_self s),action]

/-- Members close to a zero displacement act by smooth diffeomorphisms. -/
theorem SmoothSlices.eventually_diffeomorphism {D : A → R3 → R3} (h : SmoothSlices D)
    {K : Set R3} (ck : IsCompact K) (out : ∀ t, EqOn (D t) 0 Kᶜ)
    {a : A} (base : ∀ x, D a x = 0) :
    ∀ᶠ t in 𝓝 a, ∃ e : R3 ≃ₜ R3, ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      ∀ x, e x = x + D t x := by
  have small : ∀ᶠ t in 𝓝 a, ∀ x ∈ K, ‖fderiv ℝ (D t) x‖ < 1/2 := by
    apply ck.eventually_forall_of_forall_eventually
    intro x _
    apply h.derivative.norm.continuousAt.eventually_lt_const
    change ‖fderiv ℝ (D a) x‖ < 1/2
    rw [show D a = 0 from funext base]
    simp
  filter_upwards [small] with t ht
  have lip : LipschitzWith (1/2 : ℝ≥0) (D t) := by
    apply lipschitzWith_of_nnNorm_fderiv_le ((h.smooth t).differentiable (by simp))
    intro x
    by_cases hx : x ∈ K
    · exact_mod_cast (ht x hx).le
    · have hz : D t =ᶠ[𝓝 x] (0 : R3 → R3) := (out t).eventuallyEq_of_mem (ck.isClosed.isOpen_compl.mem_nhds hx)
      simp [hz.fderiv_eq]
  obtain ⟨e,eq,se,si⟩ := Submission.Lib.CompactChartMotion.smooth_displacement
    (by norm_num : (1/2 : ℝ≥0) < 1) lip (h.smooth t)
  exact ⟨e,se,si,eq⟩


variable {ι : Type*}

/-- A compactly supported smooth floor map carrying every labelled parameter.
The open set specifies where the floor may change. -/
def CompactLinkMove (O : Set R3) (f g : ι → ℝ → R3) : Prop :=
  ∃ (e : R3 ≃ₜ R3) (K : Set R3), ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
    IsCompact K ∧ K ⊆ O ∧ EqOn e id Kᶜ ∧ ∀ i s, e (f i s) = g i s

theorem CompactLinkMove.trans {O : Set R3} {f g k : ι → ℝ → R3}
    (h : CompactLinkMove O f g) (h' : CompactLinkMove O g k) : CompactLinkMove O f k := by
  obtain ⟨e,K,se,si,ck,ko,fix,act⟩ := h
  obtain ⟨d,L,sd,di,cl,lo,fix',act'⟩ := h'
  refine ⟨e.trans d,K ∪ L,sd.comp se,si.comp di,ck.union cl,union_subset ko lo,?_,?_⟩
  · intro x hx
    change d (e x) = x
    rw [fix (fun hk => hx (Or.inl hk))]
    exact fix' (fun hl => hx (Or.inr hl))
  · exact fun i s => (congrArg d (act i s)).trans (act' i s)

theorem CompactLinkMove.symm {O : Set R3} {f g : ι → ℝ → R3}
    (h : CompactLinkMove O f g) : CompactLinkMove O g f := by
  obtain ⟨e,K,se,si,ck,ko,fix,act⟩ := h
  exact ⟨e.symm,K,si,se,ck,ko,fun _ hx => e.symm_apply_eq.mpr (fix hx).symm,
    fun i s => e.symm_apply_eq.mpr (act i s).symm⟩

private theorem slices_sum [Fintype ι] (D : ι → A → R3 → R3) (h : ∀ i, SmoothSlices (D i)) :
    SmoothSlices (fun t x => ∑ i, D i t x) := by
  refine ⟨fun t => ContDiff.sum (fun i _ => (h i).smooth t),continuous_finsetSum _ (fun i _ => (h i).value),?_⟩
  simp_rw [fderiv_fun_sum (fun i _ => ((h i).smooth _).differentiable (by simp) _)]
  exact continuous_finsetSum _ (fun i _ => (h i).derivative)

/-- A connected C¹ family of disjoint smooth knots has a single compactly
supported smooth ambient identification of any two slices, in any open
neighborhood of its track. The identification respects every parameter. -/
theorem compact_link_move_of_family [Fintype ι] [PreconnectedSpace A] (J : A → ι → Knot)
    {O : Set R3} (ho : IsOpen O) (inside : ∀ t i, range (J t i).curve ⊆ O)
    (apart : ∀ t, Pairwise fun i j => Disjoint (range (J t i).curve) (range (J t j).curve))
    (hc : ∀ i, Continuous (fun p : A × ℝ => (J p.1 i).curve p.2))
    (hd : ∀ i, Continuous (fun p : A × ℝ => deriv (J p.1 i).curve p.2)) (a b : A) :
    CompactLinkMove O (fun i => (J a i).curve) (fun i => (J b i).curve) := by
  classical
  let f (t : A) (i : ι) := (J t i).curve
  let P (t s : A) := CompactLinkMove O (f t) (f s)
  apply isPreconnected_univ.induction₂ P _ (fun _ _ _ _ _ _ h k => h.trans k)
    (fun _ _ _ _ h => h.symm) (mem_univ a) (mem_univ b)
  intro t _
  let others (i : ι) := ⋃ j : {j : ι // j ≠ i}, range (f t j)
  have closed (i : ι) : IsClosed (others i) := isClosed_iUnion_of_finite fun j =>
    (compact_knot_range (J t j)).isClosed
  have inO (i : ι) : range (f t i) ⊆ O \ others i := by
    intro x hx
    refine ⟨inside t i hx,?_⟩
    rintro hj
    obtain ⟨j,hj⟩ := mem_iUnion.mp hj
    exact disjoint_left.mp (apart t j.property.symm) hx hj
  choose D K smooth ck sub out base act using fun i => extend_knot_displacements
    (fun s => J s i) t (hc i) (hd i) (ho.sdiff (closed i)) (inO i)
  let L := ⋃ i, K i
  have cL : IsCompact L := isCompact_iUnion ck
  have support (s : A) : EqOn (fun x => ∑ i, D i s x) 0 Lᶜ := by
    intro x hx
    exact Finset.sum_eq_zero (fun i _ => out i s (fun h => hx (mem_iUnion_of_mem i h)))
  filter_upwards [((slices_sum D smooth).eventually_diffeomorphism cL support
    (fun x => Finset.sum_eq_zero (fun i _ => base i x))).filter_mono nhdsWithin_le_nhds] with s e
  obtain ⟨e,se,si,eq⟩ := e
  refine ⟨e,L,se,si,cL,iUnion_subset fun i => (sub i).trans sdiff_subset,?_,?_⟩
  · intro x hx
    simp [eq,support s hx]
  · intro i u
    rw [eq,Finset.sum_eq_single i]
    · change (J t i).curve u + D i s ((J t i).curve u) = _
      rw [act]
      abel
    · intro j _ ji
      exact out j s (fun h => (sub j h).2 (mem_iUnion.mpr ⟨⟨i,ji.symm⟩,mem_range_self u⟩))
    · simp

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
