import Submission.Obl.Clifford__continueProfile.Series

-- From x0007 on o002, 024df54, Submission/Obl/Clifford__continueProfile/Nets.lean.
/-! # Finite approximations for smooth profiles -/
open CliffordGaussianReturn Filter Set Metric
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__continueProfile
open Submission.Lib.CliffordProfile

def Tagged {S : Type} (P : S → S → Prop) : Prop :=
  ∃ (I : Type) (_ : Finite I) (a : S → I), ∀ f g, a f = a g → P f g

variable {S : Type} {P Q : S → S → Prop}

theorem tagged_trivial (h : ∀ f g, P f g) : Tagged P :=
  ⟨Unit,inferInstance,fun _ => (),fun f g _ => h f g⟩

theorem Tagged.mono (h : Tagged P) (h' : ∀ f g, P f g → Q f g) : Tagged Q := by
  obtain ⟨I,i,a,ha⟩ := h
  exact ⟨I,i,a,fun f g hfg => h' f g (ha f g hfg)⟩

theorem Tagged.and (h : Tagged P) (g : Tagged Q) :
    Tagged (fun a b => P a b ∧ Q a b) := by
  obtain ⟨I,i,a,ha⟩ := h
  obtain ⟨J,j,b,hb⟩ := g
  exact ⟨I × J,inferInstance,fun x => (a x,b x),
    fun x y e => ⟨ha _ _ (congrArg Prod.fst e),hb _ _ (congrArg Prod.snd e)⟩⟩

theorem Tagged.approx (h : Tagged P) :
    ∃ f : S → S, (range f).Finite ∧ ∀ x, P (f x) x := by
  classical
  obtain ⟨I,i,a,ha⟩ := h
  rcases isEmpty_or_nonempty S with he|he
  · exact ⟨id,finite_range _,isEmptyElim⟩
  let b := Function.invFun a
  refine ⟨b ∘ a,(finite_range b).subset ?_,fun x => ha _ _ (Function.invFun_eq ⟨x,rfl⟩)⟩
  rintro _ ⟨x,rfl⟩
  exact ⟨a x,rfl⟩

theorem finite_jets (j : ℕ) : FiniteDimensional ℝ (Pt [×j]→L[ℝ] ℝ) := by
  induction j with
  | zero => exact (continuousMultilinearCurryFin0 ℝ Pt ℝ).symm.toLinearEquiv.finiteDimensional
  | succ j ih =>
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => Pt) ℝ).symm.toLinearEquiv.finiteDimensional

variable {u : S → Profile} {K : Set Pt} {ε : ℝ}

def AmbientJetBounds (u : S → Profile) : Prop :=
  ∀ K : Set Pt, IsCompact K → 0 ∉ K → ∀ j : ℕ,
    ∃ C : ℝ, ∀ f, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (u f) x‖ ≤ C

theorem equiJet (hc : ∀ f, ContDiffOn ℝ ∞ (u f) {0}ᶜ) (hb : AmbientJetBounds u)
    (j : ℕ) {x : Pt} (hx : x ≠ 0) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ f, dist (iteratedFDeriv ℝ j (u f) y)
      (iteratedFDeriv ℝ j (u f) x) < ε := by
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_compl_singleton.mem_nhds hx)
  obtain ⟨C,hC⟩ := hb _ (isCompact_closedBall x r) (fun h => hs h rfl) (j+1)
  have h : ContinuousAt (fun y => C * ‖y-x‖) x := by fun_prop
  filter_upwards [closedBall_mem_nhds x hr, h.eventually_lt continuousAt_const
    (show C * ‖x-x‖ < ε by simpa)] with y hy hε' f
  have d (z : Pt) (hz : z ∈ closedBall x r) :
      DifferentiableAt ℝ (iteratedFDeriv ℝ j (u f)) z :=
    (((hc f).contDiffAt (isOpen_compl_singleton.mem_nhds (hs hz))).iteratedFDeriv_right
      (i := j) (m := ∞) (by simp)).differentiableAt (by simp)
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (Convex.norm_image_sub_le_of_norm_fderiv_le d ?_
      (convex_closedBall x r) (mem_closedBall_self hr.le) hy) hε'
  intro z hz
  rw [fderiv_iteratedFDeriv,Function.comp_apply,LinearIsometryEquiv.norm_map]
  exact hC f z hz

theorem tag_jet (hc : ∀ f, ContDiffOn ℝ ∞ (u f) {0}ᶜ) (hb : AmbientJetBounds u)
    (hk : IsCompact K) (h0 : 0 ∉ K) (j : ℕ) (hε : 0 < ε) :
    Tagged (fun f g => ∀ x ∈ K,
      dist (iteratedFDeriv ℝ j (u f) x) (iteratedFDeriv ℝ j (u g) x) ≤ ε) := by
  have hd : 0 < ε/4 := by positivity
  have := finite_jets j
  have := FiniteDimensional.proper ℝ (Pt [×j]→L[ℝ] ℝ)
  obtain ⟨C,hC⟩ := hb _ hk h0 j
  obtain ⟨T,_,ht,hcover⟩ := (isCompact_closedBall (0 : Pt [×j]→L[ℝ] ℝ) C).finite_cover_balls hd
  have : Finite T := ht
  let J (p : Pt) (f : S) := iteratedFDeriv ℝ j (u f) p
  refine hk.induction_on (p := fun L => Tagged (fun f g =>
    ∀ x ∈ L, dist (J x f) (J x g) ≤ ε)) (tagged_trivial (by simp)) ?_ ?_ ?_
  · exact fun _ _ h hg => hg.mono fun _ _ h' x hx => h' x (h hx)
  · intro s t hs ht'
    exact (hs.and ht').mono fun _ _ h x hx => hx.elim (h.1 x) (h.2 x)
  intro x hx
  have he := equiJet hc hb j (x := x) (fun h => h0 (h ▸ hx)) hd
  have cover (f : S) : ∃ c : T, dist (J x f) c.val < ε / 4 := by
    have hx' : J x f ∈ closedBall 0 C := by
      rw [mem_closedBall,dist_zero_right]
      exact hC f x hx
    obtain ⟨y,hy⟩ := mem_iUnion.mp (hcover hx')
    obtain ⟨hy',hy''⟩ := mem_iUnion.mp hy
    exact ⟨⟨y,hy'⟩,hy''⟩
  choose a ha using cover
  refine ⟨_,mem_nhdsWithin_of_mem_nhds he,T,inferInstance,a,?_⟩
  intro f g h y hy
  have h₁ : dist (J y f) (J x f) < ε/4 := hy f
  have h₂ : dist (J y g) (J x g) < ε/4 := hy g
  have h₃ := ha f
  rw [h] at h₃
  have h₄ := ha g
  calc
    dist (J y f) (J y g) ≤ dist (J y f) (a g) + dist (J y g) (a g) :=
      dist_triangle_right _ _ _
    _ ≤ ε := by linarith [dist_triangle (J y f) (J x f) (a g),
      dist_triangle (J y g) (J x g) (a g)]

theorem finite_approx (hc : ∀ f, ContDiffOn ℝ ∞ (u f) {0}ᶜ) (hb : AmbientJetBounds u)
    (hk : IsCompact K) (h0 : 0 ∉ K) (m : ℕ) (hε : 0 < ε) :
    ∃ f : S → S, (range f).Finite ∧ ∀ x, ∀ j ≤ m, ∀ p ∈ K,
      dist (iteratedFDeriv ℝ j (u (f x)) p) (iteratedFDeriv ℝ j (u x) p) ≤ ε := by
  apply Tagged.approx (P := fun x y => ∀ j ≤ m, ∀ p ∈ K,
    dist (iteratedFDeriv ℝ j (u x) p) (iteratedFDeriv ℝ j (u y) p) ≤ ε)
  induction m with
  | zero =>
    refine (tag_jet hc hb hk h0 0 hε).mono fun _ _ h j hj => ?_
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact h
  | succ m ih =>
    refine (ih.and (tag_jet hc hb hk h0 (m+1) hε)).mono fun _ _ h j hj => ?_
    rcases hj.eq_or_lt with he|he
    · subst j
      exact h.2
    · exact h.1 j (by omega)


theorem exhaustion :
    ∃ C : ℕ → Set Pt, (∀ n, IsCompact (C n) ∧ 0 ∉ C n) ∧
      ∀ K : Set Pt, IsCompact K → 0 ∉ K → ∀ᶠ n in atTop, K ⊆ C n := by
  let O : Set Pt := {0}ᶜ
  let h : LocallyCompactSpace O := (show IsOpen O from isOpen_compl_singleton).locallyCompactSpace
  let L := CompactExhaustion.choice O
  refine ⟨fun n => Subtype.val '' L n,fun n =>
    ⟨(L.isCompact n).image continuous_subtype_val,?_⟩,?_⟩
  · rintro ⟨x,_,hx⟩
    exact x.property hx
  intro K hk h0
  let T : Set O := Subtype.val ⁻¹' K
  have eq : Subtype.val '' T = K := by
    refine Subset.antisymm (image_preimage_subset _ _) fun x hx => ?_
    exact ⟨⟨x,show x ≠ 0 from fun e => h0 (e ▸ hx)⟩,hx,rfl⟩
  have ht : IsCompact T :=
    Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (eq.symm ▸ hk)
  obtain ⟨n,hn⟩ := L.exists_superset_of_isCompact ht
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [← eq]
  exact image_mono (hn.trans (L.subset hm))

/-- Geometrically accurate finite approximations, simultaneously on every
compact subset away from zero and in each finite derivative order. -/
theorem approximate (hc : ∀ f, ContDiffOn ℝ ∞ (u f) {0}ᶜ) (hb : AmbientJetBounds u) :
    ∃ f : ℕ → S → S, (∀ n, (range (f n)).Finite) ∧
      ∀ K : Set Pt, IsCompact K → 0 ∉ K → ∀ j : ℕ, ∀ᶠ n in atTop, ∀ x, ∀ p ∈ K,
        dist (iteratedFDeriv ℝ j (u (f n x)) p) (iteratedFDeriv ℝ j (u x) p) ≤
          (1/4:ℝ)^(n+1) := by
  obtain ⟨C,hC,hK⟩ := exhaustion
  choose f hf he using fun n => finite_approx hc hb (hC n).1 (hC n).2 n
    (show (0:ℝ) < (1/4:ℝ)^(n+1) by positivity)
  refine ⟨f,hf,fun K hk h0 j => ?_⟩
  filter_upwards [hK K hk h0,eventually_ge_atTop j] with n hn hnj x p hp
  exact he n x j hnj p (hn hp)

theorem increments (hc : ∀ f, ContDiffOn ℝ ∞ (u f) {0}ᶜ) (hb : AmbientJetBounds u) :
    ∃ F : ℕ → S → Profile, F 0 = 0 ∧
      (∀ n, (range (F n)).Finite) ∧
      (∀ n x, ContDiffOn ℝ ∞ (F n x) {0}ᶜ) ∧
      (∀ x, ∀ p : Pt, p ≠ 0 → Tendsto (fun n => F n x p) atTop (𝓝 (u x p))) ∧
      ∀ K : Set Pt, IsCompact K → 0 ∉ K → ∀ j : ℕ, ∀ᶠ n in atTop, ∀ x, ∀ p ∈ K,
        (2:ℝ)^n * ‖iteratedFDeriv ℝ j (F (n+1) x - F n x) p‖ ≤ 4*(1/2:ℝ)^n := by
  obtain ⟨f,hf,he⟩ := approximate hc hb
  let F : ℕ → S → Profile
    | 0 => 0
    | n+1 => fun x => u (f n x)
  refine ⟨F,rfl,?_,?_,?_,?_⟩
  · rintro (_|n)
    · exact (finite_singleton 0).subset fun _ ⟨_,e⟩ => e.symm
    · exact ((hf n).image u).subset fun _ ⟨x,e⟩ => ⟨f n x,mem_range_self _,e⟩
  · rintro (_|n) x
    · exact contDiffOn_const
    · exact hc _
  · intro x p hp
    rw [← tendsto_add_atTop_iff_nat 1, tendsto_iff_dist_tendsto_zero]
    have lim : Tendsto (fun n : ℕ => (1/4 : ℝ)^(n+1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
        (by norm_num)).comp (tendsto_add_atTop_nat 1)
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ lim
    filter_upwards [he {p} isCompact_singleton (Ne.symm hp) 0] with n hn
    have h := hn x p (mem_singleton p)
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply] at h
    rw [(continuousMultilinearCurryFin0 ℝ (X × ℝ) ℝ).symm.isometry.dist_eq] at h
    exact h
  · intro K hk h0 j
    have he' := he K hk h0 j
    obtain ⟨N,hN⟩ := eventually_atTop.mp he'
    apply eventually_atTop.mpr
    refine ⟨N+1,?_⟩
    rintro (_|n) hn0
    · omega
    have hn := hN n (by omega)
    have hn' := hN (n+1) (by omega)
    intro x p hp
    have cp (i : ℕ) : ContDiffAt ℝ (j : ℕ∞ω) (u (f i x)) p :=
      ((hc _).contDiffAt (isOpen_compl_singleton.mem_nhds
        (show p ≠ 0 from fun e => h0 (e ▸ hp)))).of_le (by simp)
    change 2^(n+1) * ‖iteratedFDeriv ℝ j (u (f (n+1) x) - u (f n x)) p‖ ≤ _
    rw [iteratedFDeriv_sub_apply (cp (n+1)) (cp n), ← dist_eq_norm]
    refine (mul_le_mul_of_nonneg_left ((dist_triangle_right _ _ _).trans
      (add_le_add (hn' x p hp) (hn x p hp))) (by positivity)).trans ?_
    calc
      _ = ((2:ℝ)*(1/4))^(n+1) * (1/4+1) := by rw [mul_pow, pow_succ (1/4:ℝ) (n+1)]; ring
      _ ≤ _ := by norm_num; linarith [pow_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) (n+1)]


/-- A uniformly smooth family on the punctured ambient space is contained
in a compact part of a Banach family with smooth joint evaluation. -/
theorem realize (hc : ∀ f, ContDiffOn ℝ ∞ (u f) {0}ᶜ) (hb : AmbientJetBounds u)
    (h0 : ∀ f, u f 0 = 0) :
    ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : NormedSpace ℝ B) (_ : CompleteSpace B)
      (A : B → Profile) (z : S → B),
      (∀ b p, p ≠ 0 → ContDiffAt ℝ ∞ (Function.uncurry A) (b,p)) ∧
      A 0 = 0 ∧ (∀ b, A b 0 = 0) ∧ (∀ f, A (z f) = u f) ∧ IsCompact (closure (range z)) := by
  classical
  obtain ⟨F,hz,hfin,hc',hlim,hb'⟩ := increments hc hb
  let d (n : ℕ) (f : S) := F (n+1) f - F n f
  have hd (n : ℕ) : (range (d n)).Finite := by
    refine (((hfin (n+1)).prod (hfin n)).image (fun y => y.1 - y.2)).subset ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨(F (n+1) x, F n x),⟨mem_range_self _,mem_range_self _⟩,rfl⟩
  let ι (n : ℕ) := ↥(range (d n))
  let : ∀ n, Fintype (ι n) := fun n => (hd n).fintype
  let D (n : ℕ) (i : ι n) := i.val
  let k (f : S) (n : ℕ) : ι n := ⟨d n f,mem_range_self _⟩
  have c (n : ℕ) (i : ι n) : ContDiffOn ℝ ∞ (D n i) {0}ᶜ := by
    obtain ⟨v,f,rfl⟩ := i
    exact (hc' _ f).sub (hc' _ f)
  obtain ⟨cs,su⟩ := decode_smooth c (by
    intro K hK hK' j
    filter_upwards [hb' K hK hK' j] with n hn i
    obtain ⟨v,f,rfl⟩ := i
    exact hn f)
  let A (b : Space ι) (p : Pt) := if p = 0 then (0:ℝ) else decode ι D b p
  refine ⟨Space ι, inferInstance, inferInstance, inferInstance, A, fun f => code ι (k f),
    ?_,?_,fun b => ite_eq_left rfl,?_,?_⟩
  · intro b p hp
    apply (cs b p hp).congr_of_eventuallyEq
    filter_upwards [(continuous_snd.continuousAt (x := (b,p))).eventually_ne hp] with z h
    exact ite_eq_right h
  · funext p
    simp [A,decode]
  · intro f
    funext p
    by_cases hp : p = 0
    · subst p
      simp [A,h0]
    rw [show A (code ι (k f)) p = decode ι D (code ι (k f)) p from ite_eq_right hp]
    let L := ContinuousLinearMap.apply ℝ ℝ (code ι (k f))
    have ht := ((su p hp).hasSum.mapL L).tendsto_sum_nat
    have ht' : Tendsto (fun n => F n f p) atTop (𝓝 (decode ι D (code ι (k f)) p)) := by
      refine ht.congr' (Eventually.of_forall fun n => ?_)
      change ∑ i ∈ Finset.range n, layer ι D i p (code ι (k f)) = F n f p
      simp only [digit_cancel]
      change ∑ i ∈ Finset.range n, (F (i+1) f p - F i f p) = F n f p
      rw [Finset.sum_range_sub (fun m => F m f p)]
      simp [hz]
    exact tendsto_nhds_unique ht' (hlim f p hp)
  · exact (compact_codes ι).of_isClosed_subset isClosed_closure
      (closure_minimal (by rintro _ ⟨x,rfl⟩; exact ⟨k x,rfl⟩) (compact_codes ι).isClosed)

end Submission.Obl.Clifford__continueProfile
