import Mathlib

namespace Submission.Lib.MarkedSuperlevels

open Set Function Filter Topology
open scoped Topology ContDiff Manifold

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A compact embedded parametrized set has a smooth parameter recovery map
on ambient space. Only the values at points of the set are prescribed. -/
theorem compact_left_inverse {b : E → V} (smooth : ContDiff ℝ ∞ b)
    {K : Set E} (compact : IsCompact K) (inj : InjOn b K)
    (reg : ∀ x ∈ K, Injective (fderiv ℝ b x)) :
    ∃ L : V → E, ContDiff ℝ ∞ L ∧ LeftInvOn L b K := by
  let C (y : V) := {v : E | ∀ x ∈ K, b x = y → v = x}
  have convex (y : V) : Convex ℝ (C y) := by
    intro v hv w hw a d _ _ had x hx eq
    rw [hv x hx eq,hw x hx eq,← add_smul,had,one_smul]
  have localInv (y : V) : ∃ U ∈ 𝓝 y, ∃ f : V → E, ContDiffOn ℝ ∞ f U ∧ ∀ z ∈ U, f z ∈ C z := by
    by_cases hy : y ∈ b '' K
    · obtain ⟨x,hx,rfl⟩ := hy
      obtain ⟨P,hP⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional (reg x hx)
      let g := P ∘ b
      have sg : ContDiff ℝ ∞ g := P.contDiff.comp smooth
      have dg : HasFDerivAt g (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) x :=
        (P.hasFDerivAt.comp x (smooth.differentiable (by decide) x).hasFDerivAt).congr_fderiv
          (ContinuousLinearMap.ext hP)
      let e := sg.contDiffAt.toOpenPartialHomeomorph g dg (by decide)
      let A := e.source ∩ {p : E | Injective (fderiv ℝ g p)}
      have oa : IsOpen A := e.open_source.inter
        (ContinuousLinearMap.isOpen_injective.preimage (sg.continuous_fderiv (by decide)))
      have xa : x ∈ A := ⟨sg.contDiffAt.mem_toOpenPartialHomeomorph_source dg (by decide),
        show Injective (fderiv ℝ g x) from dg.fderiv ▸ (ContinuousLinearEquiv.refl ℝ E).injective⟩
      have im := e.isOpen_image_of_subset_source oa (show A ⊆ e.source from inter_subset_left)
      let U := P ⁻¹' (e '' A) \ b '' (K \ A)
      have ou : IsOpen U := (im.preimage P.continuous).sdiff ((compact.diff oa).image smooth.continuous).isClosed
      have yu : b x ∈ U := by
        refine ⟨mem_image_of_mem e xa,?_⟩
        rintro ⟨p,⟨hp,hp'⟩,eq⟩
        exact hp' (inj hp hx eq ▸ xa)
      refine ⟨U,ou.mem_nhds yu,e.symm ∘ P,?_,?_⟩
      · intro z hz
        obtain ⟨w,hw,eq⟩ := hz.1
        let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ g w) (LinearMap.ker_eq_bot.mpr hw.2)
          (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hw.2))
        have der : HasFDerivAt e (L : E →L[ℝ] E) w := (sg.differentiable (by decide) w).hasFDerivAt
        have sw : ContDiffAt ℝ ∞ e.symm (e w) := e.contDiffAt_symm (e.map_source hw.1)
          (by simpa only [e.left_inv hw.1] using der)
          (by rw [e.left_inv hw.1]; exact sg.contDiffAt)
        exact ((eq ▸ sw : ContDiffAt ℝ ∞ e.symm (P z)).comp z P.contDiff.contDiffAt).contDiffWithinAt
      · intro z hz p hp bp
        have ha : p ∈ A := by by_contra hn; exact hz.2 ⟨p,⟨hp,hn⟩,bp⟩
        exact bp ▸ e.left_inv ha.1
    · refine ⟨(b '' K)ᶜ, (compact.image smooth.continuous).isClosed.isOpen_compl.mem_nhds hy,
        fun _ => 0,contDiffOn_const,?_⟩
      exact fun z hz x hx eq => (hz ⟨x,hx,eq⟩).elim
  obtain ⟨L,hL⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ,V) (n := ⊤) convex
    (fun y => by obtain ⟨U,hU,f,sf,hf⟩ := localInv y; exact ⟨U,hU,f,sf.contMDiffOn,hf⟩)
  exact ⟨L,L.contMDiff.contDiff,fun x hx => hL (b x) x hx rfl⟩

omit [FiniteDimensional ℝ V] in
/-- A smooth germ along a compact set extends with compact support in the
given open neighborhood. -/
theorem compact_germ_extension {f : E → V} {K U : Set E}
    (hc : IsCompact K) (ho : IsOpen U) (sub : K ⊆ U) (hs : ContDiffOn ℝ ∞ f U) :
    ∃ F : E → V, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ tsupport F ⊆ U ∧
      ∀ x ∈ K, F =ᶠ[𝓝 x] f := by
  obtain ⟨A,hA,kA,aU⟩ := exists_compact_between hc ho sub
  obtain ⟨B,hB,aB,bU⟩ := exists_compact_between hA ho aU
  obtain ⟨β,sβ,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior hA.isClosed aB
  have out {x : E} (hx : x ∉ B) : β x = 0 := notMem_support.mp (supp ▸ fun hi => hx (interior_subset hi))
  have ts : tsupport (β • f) ⊆ B := closure_minimal (fun x hx => by
    by_contra hn; exact hx (by simp [out hn])) hB.isClosed
  refine ⟨β • f,contDiff_iff_contDiffAt.mpr (fun x => ?_),hB.of_isClosed_subset (isClosed_tsupport _) ts,
    ts.trans bU,fun x hx => ?_⟩
  · by_cases h : x ∈ U
    · exact sβ.contDiffAt.smul (hs.contDiffAt (ho.mem_nhds h))
    · apply (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq
      filter_upwards [hB.isClosed.isOpen_compl.mem_nhds (show x ∉ B from fun hb => h (bU hb))]
        with y hy using by simp [out hy]
  · filter_upwards [isOpen_interior.mem_nhds (kA hx)] with y hy using by simp [(one y).mp (interior_subset hy)]

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- A compactly supported smooth variation of the identity consists of
diffeomorphisms at all sufficiently close parameters. -/
theorem eventually_diffeomorph [Nontrivial V] {m : A × V → V} (sm : ContDiff ℝ ∞ m)
    {a₀ : A} (fix : ∀ x, m (a₀,x) = x) {K : Set V} (hc : IsCompact K)
    (out : ∀ a x, x ∉ K → m (a,x) = x) :
    ∀ᶠ a in 𝓝 a₀, ∃ e : V ≃ₘ[ℝ] V, ∀ x, e x = m (a,x) := by
  let f (a : A) (x : V) := m (a,x)
  let I := ContinuousLinearMap.id ℝ V
  let d (z : A × V) := fderiv ℝ m z ∘L ContinuousLinearMap.inr ℝ A V
  have cd : Continuous d := (sm.continuous_fderiv (by decide)).clm_comp continuous_const
  have dx (a : A) (x : V) : HasFDerivAt (f a) (d (a,x)) x :=
    (sm.differentiable (by decide) (a,x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right a x)
  let U := {z : A × V | ‖d z - I‖ < 1/2} ∩ {z | Injective (d z)}
  have ou : IsOpen U := (isOpen_lt (cd.sub continuous_const).norm continuous_const).inter
    (ContinuousLinearMap.isOpen_injective.preimage cd)
  have atId {z : A × V} (hz : d z = I) : z ∈ U := by
    exact ⟨by simp [hz],show Injective (d z) from hz ▸ (injective_id : Injective (id : V → V))⟩
  have good : ∀ᶠ a in 𝓝 a₀, ∀ x ∈ K, (a,x) ∈ U := by
    apply hc.eventually_forall_of_forall_eventually
    intro x _
    apply ou.mem_nhds (atId ?_)
    have e : f a₀ = id := funext fix
    rw [← (dx a₀ x).fderiv,e,fderiv_id]
  filter_upwards [good] with a ha
  have all (x : V) : (a,x) ∈ U := by
    by_cases h : x ∈ K
    · exact ha x h
    · have eq : f a =ᶠ[𝓝 x] id := by
        filter_upwards [hc.isClosed.isOpen_compl.mem_nhds h] with p hp using out a p hp
      apply atId
      rw [← (dx a x).fderiv,eq.fderiv_eq,fderiv_id]
  have ds : ContDiff ℝ ∞ (f a) := sm.comp (contDiff_const.prodMk contDiff_id)
  have lip : LipschitzWith (1/2) (f a - id) := by
    apply lipschitzWith_of_nnNorm_fderiv_le (ds.differentiable (by decide) |>.sub differentiable_id)
    intro x
    rw [fderiv_sub (dx a x).differentiableAt differentiableAt_id,fderiv_id,(dx a x).fderiv]
    exact_mod_cast (all x).1.le
  let L := ContinuousLinearEquiv.refl ℝ V
  have approx : ApproximatesLinearOn (f a) (L : V →L[ℝ] V) univ (1/2) :=
    ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith.mpr lip.lipschitzOnWith
  have small : (1/2 : NNReal) < ‖(L.symm : V →L[ℝ] V)‖₊⁻¹ := by
    change (1/2 : NNReal) < ‖ContinuousLinearMap.id ℝ V‖₊⁻¹
    rw [ContinuousLinearMap.nnNorm_id]
    norm_num
  let H := approx.toHomeomorph _ (Or.inr small)
  let D (x : V) := ContinuousLinearEquiv.ofBijective (d (a,x)) (LinearMap.ker_eq_bot.mpr (all x).2)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp (all x).2))
  have inv := H.contDiff_symm (f₀' := D) (fun x => dx a x) ds
  exact ⟨⟨H.toEquiv,ds.contMDiff,inv.contMDiff⟩,fun _ => rfl⟩

end Submission.Lib.MarkedSuperlevels
